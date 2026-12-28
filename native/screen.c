// deui's screen, native (SDL3, WebGPU and ThorVG)
// =================================================
//
// The effects in Deui/Screen.lean. SDL3 gives the window and its events,
// wgpu-native gives WebGPU on Vulkan (or Metal, or DirectX), and ThorVG's
// WebGPU engine draws onto the window's surface. The three are opened with
// dlopen on first use; their headers only supply the types. Text is drawn
// as its outlines, shaped by HarfBuzz (text.c).
//
// One window at a time. Events cross into Lean as words; the scene and its
// edits are read as Lean values, laid out as lean.h says: a constructor's
// object fields first, then its scalars, a UInt32 as 4 bytes.
//
// Lean's coordinates are the display's pixels: the scene is drawn as it
// is, the pointer and the window's size are reported in pixels, and Lean is
// told how many pixels the system's unit is, to scale the lengths it states.
//
// The screen keeps a copy of the scene, set once and then changed only by
// the scene's edits, as SceneEdit.apply makes them, and ThorVG keeps a paint
// for each part of it that's drawn. A frame only asks ThorVG to draw what it
// keeps.

#include <lean/lean.h>
#include <dlfcn.h>
#include <pthread.h>
#include "wake_gate.h"
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <SDL3/SDL.h>
#ifdef __APPLE__
#include <SDL3/SDL_metal.h>
#include <sys/resource.h>
#endif
#include <webgpu/webgpu.h>
#include <thorvg-1/thorvg_capi.h>
#include "text.h"
#include "delim.h"

#ifdef __APPLE__
// Lean 4.34 runs main on an lthread by default. Cocoa's video device
// refuses that thread. For window-capable targets Lake selects this LC_MAIN
// entry, before Lean's generated C main chooses its execution thread.
// The actual compiler subprocesses are headless and keep Lean's ordinary
// large-stack worker. Keep the OS main stack at the platform's normal limit.
extern int main(int argc, char** argv);
static char* ds_previous_main_thread_env;
static bool ds_main_thread_env_changed;

static int ds_run_gui_main(int argc, char** argv) {
  const char* previous = getenv("LEAN_MAIN_USE_THREAD");
  if (!previous || strcmp(previous, "0") != 0) {
    if (previous && !(ds_previous_main_thread_env = strdup(previous))) {
      fprintf(stderr, "screen: cannot save Lean startup environment\n");
      return EXIT_FAILURE;
    }
    if (setenv("LEAN_MAIN_USE_THREAD", "0", 1) != 0) {
      perror("screen: cannot select the macOS main thread");
      free(ds_previous_main_thread_env);
      return EXIT_FAILURE;
    }
    ds_main_thread_env_changed = true;
  }
  return main(argc, argv);
}

int deui_macos_main(int argc, char** argv) {
  if ((argc == 5 && strcmp(argv[1], "--trusted-source-worker") == 0) ||
      (argc == 4 && strcmp(argv[1], "--trusted-check-worker") == 0))
    return main(argc, argv);
  return ds_run_gui_main(argc, argv);
}

// Integrity's save/path checks are headless. Only its optional private
// clipboard display needs to be on the original process thread.
int deui_macos_integrity_main(int argc, char** argv) {
  if (argc == 2 && strcmp(argv[1], "private-display") == 0)
    return ds_run_gui_main(argc, argv);
  return main(argc, argv);
}

// Restore the caller's environment as soon as Lean reaches the GUI entry,
// before it can spawn compiler subprocesses. This is not a shell or global
// environment setting. No change is made to headless executable entry.
static const char* ds_check_entry(void) {
  if (!pthread_main_np())
    return "screen: Cocoa windows require the macOS process main thread (native GUI entry not selected)";
  if (ds_main_thread_env_changed) {
    int rc = ds_previous_main_thread_env
      ? setenv("LEAN_MAIN_USE_THREAD", ds_previous_main_thread_env, 1)
      : unsetenv("LEAN_MAIN_USE_THREAD");
    if (rc != 0) return "screen: cannot restore Lean startup environment";
    free(ds_previous_main_thread_env);
    ds_previous_main_thread_env = NULL;
    ds_main_thread_env_changed = false;
  }
  return NULL;
}
#else
static const char* ds_check_entry(void) { return NULL; }
#endif

typedef uint32_t u32;
typedef uint64_t u64;

// The libraries, opened
// ---------------------

static __typeof__(SDL_Init)* ds_SDL_Init;
static __typeof__(SDL_Quit)* ds_SDL_Quit;
static __typeof__(SDL_GetError)* ds_SDL_GetError;
static __typeof__(SDL_CreateWindow)* ds_SDL_CreateWindow;
static __typeof__(SDL_DestroyCursor)* ds_SDL_DestroyCursor;
static __typeof__(SDL_GetDefaultCursor)* ds_SDL_GetDefaultCursor;
static __typeof__(SDL_GetCursor)* ds_SDL_GetCursor;
static __typeof__(SDL_SetCursor)* ds_SDL_SetCursor;
static __typeof__(SDL_CreateSystemCursor)* ds_SDL_CreateSystemCursor;
static __typeof__(SDL_DestroyWindow)* ds_SDL_DestroyWindow;
#ifdef __APPLE__
static __typeof__(SDL_GetNumVideoDrivers)* ds_SDL_GetNumVideoDrivers;
static __typeof__(SDL_GetVideoDriver)* ds_SDL_GetVideoDriver;
static __typeof__(SDL_Metal_CreateView)* ds_SDL_Metal_CreateView;
static __typeof__(SDL_Metal_GetLayer)* ds_SDL_Metal_GetLayer;
static __typeof__(SDL_Metal_DestroyView)* ds_SDL_Metal_DestroyView;
#endif
static __typeof__(SDL_GetWindowProperties)* ds_SDL_GetWindowProperties;
static __typeof__(SDL_GetPointerProperty)* ds_SDL_GetPointerProperty;
static __typeof__(SDL_GetNumberProperty)* ds_SDL_GetNumberProperty;
static __typeof__(SDL_GetCurrentVideoDriver)* ds_SDL_GetCurrentVideoDriver;
static __typeof__(SDL_GetWindowSizeInPixels)* ds_SDL_GetWindowSizeInPixels;
static __typeof__(SDL_GetWindowPixelDensity)* ds_SDL_GetWindowPixelDensity;
static __typeof__(SDL_GetWindowDisplayScale)* ds_SDL_GetWindowDisplayScale;
static __typeof__(SDL_GetPrimaryDisplay)* ds_SDL_GetPrimaryDisplay;
static __typeof__(SDL_GetDisplayUsableBounds)* ds_SDL_GetDisplayUsableBounds;
static __typeof__(SDL_GetDisplayContentScale)* ds_SDL_GetDisplayContentScale;
static __typeof__(SDL_StartTextInput)* ds_SDL_StartTextInput;
static __typeof__(SDL_SetTextInputArea)* ds_SDL_SetTextInputArea;
static __typeof__(SDL_SetHint)* ds_SDL_SetHint;
static __typeof__(SDL_WaitEventTimeout)* ds_SDL_WaitEventTimeout;
static __typeof__(SDL_PollEvent)* ds_SDL_PollEvent;
static __typeof__(SDL_free)* ds_SDL_free;
static __typeof__(SDL_SetClipboardText)* ds_SDL_SetClipboardText;
static __typeof__(SDL_GetClipboardText)* ds_SDL_GetClipboardText;
static __typeof__(SDL_HasClipboardData)* ds_SDL_HasClipboardData;
static __typeof__(SDL_GetClipboardData)* ds_SDL_GetClipboardData;
static __typeof__(SDL_SetClipboardData)* ds_SDL_SetClipboardData;
// These five may be missing from an older SDL3: the dialogs then say they
// can't be asked, and the title stays as it was.
static __typeof__(SDL_ShowOpenFileDialog)* ds_SDL_ShowOpenFileDialog;
static __typeof__(SDL_ShowSaveFileDialog)* ds_SDL_ShowSaveFileDialog;
static __typeof__(SDL_ShowMessageBox)* ds_SDL_ShowMessageBox;
static __typeof__(SDL_SetWindowTitle)* ds_SDL_SetWindowTitle;
static __typeof__(SDL_GetModState)* ds_SDL_GetModState;
static __typeof__(SDL_PushEvent)* ds_SDL_PushEvent;
static __typeof__(wgpuCreateInstance)* ds_wgpuCreateInstance;
static __typeof__(wgpuInstanceCreateSurface)* ds_wgpuInstanceCreateSurface;
static __typeof__(wgpuInstanceRequestAdapter)* ds_wgpuInstanceRequestAdapter;
static __typeof__(wgpuAdapterRequestDevice)* ds_wgpuAdapterRequestDevice;
static __typeof__(wgpuInstanceProcessEvents)* ds_wgpuInstanceProcessEvents;
static __typeof__(wgpuSurfacePresent)* ds_wgpuSurfacePresent;
static __typeof__(wgpuSurfaceRelease)* ds_wgpuSurfaceRelease;
static __typeof__(wgpuDeviceRelease)* ds_wgpuDeviceRelease;
static __typeof__(wgpuAdapterRelease)* ds_wgpuAdapterRelease;
static __typeof__(wgpuInstanceRelease)* ds_wgpuInstanceRelease;
static __typeof__(tvg_engine_init)* ds_tvg_engine_init;
static __typeof__(tvg_engine_term)* ds_tvg_engine_term;
static __typeof__(tvg_wgcanvas_create)* ds_tvg_wgcanvas_create;
static __typeof__(tvg_wgcanvas_set_target_with_context)* ds_tvg_wgcanvas_set_target_with_context;
static __typeof__(tvg_canvas_destroy)* ds_tvg_canvas_destroy;
static __typeof__(tvg_canvas_add)* ds_tvg_canvas_add;
static __typeof__(tvg_canvas_remove)* ds_tvg_canvas_remove;
static __typeof__(tvg_paint_rel)* ds_tvg_paint_rel;
static __typeof__(tvg_shape_reset)* ds_tvg_shape_reset;
static __typeof__(tvg_canvas_update)* ds_tvg_canvas_update;
static __typeof__(tvg_scene_remove)* ds_tvg_scene_remove;
static __typeof__(tvg_scene_insert)* ds_tvg_scene_insert;
static __typeof__(tvg_scene_add)* ds_tvg_scene_add;
static __typeof__(tvg_scene_new)* ds_tvg_scene_new;
static __typeof__(tvg_canvas_draw)* ds_tvg_canvas_draw;
static __typeof__(tvg_canvas_sync)* ds_tvg_canvas_sync;
static __typeof__(tvg_shape_new)* ds_tvg_shape_new;
static __typeof__(tvg_picture_new)* ds_tvg_picture_new;
static __typeof__(tvg_picture_load_raw)* ds_tvg_picture_load_raw;
static __typeof__(tvg_paint_set_transform)* ds_tvg_paint_set_transform;
static __typeof__(tvg_shape_append_rect)* ds_tvg_shape_append_rect;
static __typeof__(tvg_shape_append_path)* ds_tvg_shape_append_path;
static __typeof__(tvg_shape_set_fill_color)* ds_tvg_shape_set_fill_color;
static __typeof__(tvg_shape_set_stroke_width)* ds_tvg_shape_set_stroke_width;
static __typeof__(tvg_shape_set_stroke_color)* ds_tvg_shape_set_stroke_color;
static __typeof__(tvg_paint_translate)* ds_tvg_paint_translate;
static __typeof__(tvg_paint_set_clip)* ds_tvg_paint_set_clip;
static __typeof__(tvg_paint_get_clip)* ds_tvg_paint_get_clip;

// Opens the libraries and finds every function, once; false if any is
// missing.
#ifdef __APPLE__
// Report the exact missing library, not a Linux SONAME. Keep the handles
// process-lived, like the native Linux backend: function pointers outlive windows.
static void* ds_open_dylib(const char* name) {
  void* lib = dlopen(name, RTLD_NOW | RTLD_GLOBAL);
  if (!lib) fprintf(stderr, "screen: %s: %s\n", name, dlerror());
  return lib;
}
#endif
static bool ds_load(void) {
  static int state = 0;
  if (state != 0) {
    return state == 1;
  }
#ifdef __APPLE__
  void* libsdl = ds_open_dylib("libSDL3.0.dylib");
  void* libwgpu = ds_open_dylib("libwgpu_native.dylib");
  void* libtvg = ds_open_dylib("libthorvg-1.1.dylib");
#else
  void* libsdl = dlopen("libSDL3.so.0", RTLD_NOW | RTLD_GLOBAL);
  void* libwgpu = dlopen("libwgpu_native.so", RTLD_NOW | RTLD_GLOBAL);
  void* libtvg = dlopen("libthorvg-1.so.1", RTLD_NOW | RTLD_GLOBAL);
#endif
  bool ok = libsdl != NULL && libwgpu != NULL && libtvg != NULL;
  if (libsdl != NULL) {
    ds_SDL_ShowOpenFileDialog = (__typeof__(SDL_ShowOpenFileDialog)*)dlsym(libsdl, "SDL_ShowOpenFileDialog");
    ds_SDL_ShowSaveFileDialog = (__typeof__(SDL_ShowSaveFileDialog)*)dlsym(libsdl, "SDL_ShowSaveFileDialog");
    ds_SDL_ShowMessageBox = (__typeof__(SDL_ShowMessageBox)*)dlsym(libsdl, "SDL_ShowMessageBox");
    ds_SDL_SetWindowTitle = (__typeof__(SDL_SetWindowTitle)*)dlsym(libsdl, "SDL_SetWindowTitle");
    ds_SDL_GetModState = (__typeof__(SDL_GetModState)*)dlsym(libsdl, "SDL_GetModState");
    ds_SDL_PushEvent = (__typeof__(SDL_PushEvent)*)dlsym(libsdl, "SDL_PushEvent");
  }
  ok = ok && (ds_SDL_Init = (__typeof__(SDL_Init)*)dlsym(libsdl, "SDL_Init"));
  ok = ok && (ds_SDL_Quit = (__typeof__(SDL_Quit)*)dlsym(libsdl, "SDL_Quit"));
  ok = ok && (ds_SDL_GetError = (__typeof__(SDL_GetError)*)dlsym(libsdl, "SDL_GetError"));
  ok = ok && (ds_SDL_CreateWindow = (__typeof__(SDL_CreateWindow)*)dlsym(libsdl, "SDL_CreateWindow"));
  ok = ok && (ds_SDL_DestroyCursor = (__typeof__(SDL_DestroyCursor)*)dlsym(libsdl, "SDL_DestroyCursor"));
  ok = ok && (ds_SDL_GetDefaultCursor = (__typeof__(SDL_GetDefaultCursor)*)dlsym(libsdl, "SDL_GetDefaultCursor"));
  ok = ok && (ds_SDL_GetCursor = (__typeof__(SDL_GetCursor)*)dlsym(libsdl, "SDL_GetCursor"));
  ok = ok && (ds_SDL_SetCursor = (__typeof__(SDL_SetCursor)*)dlsym(libsdl, "SDL_SetCursor"));
  ok = ok && (ds_SDL_CreateSystemCursor = (__typeof__(SDL_CreateSystemCursor)*)dlsym(libsdl, "SDL_CreateSystemCursor"));
  ok = ok && (ds_SDL_DestroyWindow = (__typeof__(SDL_DestroyWindow)*)dlsym(libsdl, "SDL_DestroyWindow"));
#ifdef __APPLE__
  ok = ok && (ds_SDL_GetNumVideoDrivers = (__typeof__(SDL_GetNumVideoDrivers)*)dlsym(libsdl, "SDL_GetNumVideoDrivers"));
  ok = ok && (ds_SDL_GetVideoDriver = (__typeof__(SDL_GetVideoDriver)*)dlsym(libsdl, "SDL_GetVideoDriver"));
  ok = ok && (ds_SDL_Metal_CreateView = (__typeof__(SDL_Metal_CreateView)*)dlsym(libsdl, "SDL_Metal_CreateView"));
  ok = ok && (ds_SDL_Metal_GetLayer = (__typeof__(SDL_Metal_GetLayer)*)dlsym(libsdl, "SDL_Metal_GetLayer"));
  ok = ok && (ds_SDL_Metal_DestroyView = (__typeof__(SDL_Metal_DestroyView)*)dlsym(libsdl, "SDL_Metal_DestroyView"));
#endif
  ok = ok && (ds_SDL_GetWindowProperties = (__typeof__(SDL_GetWindowProperties)*)dlsym(libsdl, "SDL_GetWindowProperties"));
  ok = ok && (ds_SDL_GetPointerProperty = (__typeof__(SDL_GetPointerProperty)*)dlsym(libsdl, "SDL_GetPointerProperty"));
  ok = ok && (ds_SDL_GetNumberProperty = (__typeof__(SDL_GetNumberProperty)*)dlsym(libsdl, "SDL_GetNumberProperty"));
  ok = ok && (ds_SDL_GetCurrentVideoDriver = (__typeof__(SDL_GetCurrentVideoDriver)*)dlsym(libsdl, "SDL_GetCurrentVideoDriver"));
  ok = ok && (ds_SDL_GetWindowSizeInPixels = (__typeof__(SDL_GetWindowSizeInPixels)*)dlsym(libsdl, "SDL_GetWindowSizeInPixels"));
  ok = ok && (ds_SDL_GetWindowPixelDensity = (__typeof__(SDL_GetWindowPixelDensity)*)dlsym(libsdl, "SDL_GetWindowPixelDensity"));
  ok = ok && (ds_SDL_GetWindowDisplayScale = (__typeof__(SDL_GetWindowDisplayScale)*)dlsym(libsdl, "SDL_GetWindowDisplayScale"));
  ok = ok && (ds_SDL_GetPrimaryDisplay = (__typeof__(SDL_GetPrimaryDisplay)*)dlsym(libsdl, "SDL_GetPrimaryDisplay"));
  ok = ok && (ds_SDL_GetDisplayUsableBounds = (__typeof__(SDL_GetDisplayUsableBounds)*)dlsym(libsdl, "SDL_GetDisplayUsableBounds"));
  ok = ok && (ds_SDL_GetDisplayContentScale = (__typeof__(SDL_GetDisplayContentScale)*)dlsym(libsdl, "SDL_GetDisplayContentScale"));
  ok = ok && (ds_SDL_StartTextInput = (__typeof__(SDL_StartTextInput)*)dlsym(libsdl, "SDL_StartTextInput"));
  ok = ok && (ds_SDL_SetTextInputArea = (__typeof__(SDL_SetTextInputArea)*)dlsym(libsdl, "SDL_SetTextInputArea"));
  ok = ok && (ds_SDL_SetHint = (__typeof__(SDL_SetHint)*)dlsym(libsdl, "SDL_SetHint"));
  ok = ok && (ds_SDL_WaitEventTimeout = (__typeof__(SDL_WaitEventTimeout)*)dlsym(libsdl, "SDL_WaitEventTimeout"));
  ok = ok && (ds_SDL_PollEvent = (__typeof__(SDL_PollEvent)*)dlsym(libsdl, "SDL_PollEvent"));
  ok = ok && (ds_SDL_free = (__typeof__(SDL_free)*)dlsym(libsdl, "SDL_free"));
  ok = ok && (ds_SDL_SetClipboardText = (__typeof__(SDL_SetClipboardText)*)dlsym(libsdl, "SDL_SetClipboardText"));
  ok = ok && (ds_SDL_GetClipboardText = (__typeof__(SDL_GetClipboardText)*)dlsym(libsdl, "SDL_GetClipboardText"));
  ok = ok && (ds_SDL_HasClipboardData = (__typeof__(SDL_HasClipboardData)*)dlsym(libsdl, "SDL_HasClipboardData"));
  ok = ok && (ds_SDL_GetClipboardData = (__typeof__(SDL_GetClipboardData)*)dlsym(libsdl, "SDL_GetClipboardData"));
  ok = ok && (ds_SDL_SetClipboardData = (__typeof__(SDL_SetClipboardData)*)dlsym(libsdl, "SDL_SetClipboardData"));
  ok = ok && (ds_wgpuCreateInstance = (__typeof__(wgpuCreateInstance)*)dlsym(libwgpu, "wgpuCreateInstance"));
  ok = ok && (ds_wgpuInstanceCreateSurface = (__typeof__(wgpuInstanceCreateSurface)*)dlsym(libwgpu, "wgpuInstanceCreateSurface"));
  ok = ok && (ds_wgpuInstanceRequestAdapter = (__typeof__(wgpuInstanceRequestAdapter)*)dlsym(libwgpu, "wgpuInstanceRequestAdapter"));
  ok = ok && (ds_wgpuAdapterRequestDevice = (__typeof__(wgpuAdapterRequestDevice)*)dlsym(libwgpu, "wgpuAdapterRequestDevice"));
  ok = ok && (ds_wgpuInstanceProcessEvents = (__typeof__(wgpuInstanceProcessEvents)*)dlsym(libwgpu, "wgpuInstanceProcessEvents"));
  ok = ok && (ds_wgpuSurfacePresent = (__typeof__(wgpuSurfacePresent)*)dlsym(libwgpu, "wgpuSurfacePresent"));
  ok = ok && (ds_wgpuSurfaceRelease = (__typeof__(wgpuSurfaceRelease)*)dlsym(libwgpu, "wgpuSurfaceRelease"));
  ok = ok && (ds_wgpuDeviceRelease = (__typeof__(wgpuDeviceRelease)*)dlsym(libwgpu, "wgpuDeviceRelease"));
  ok = ok && (ds_wgpuAdapterRelease = (__typeof__(wgpuAdapterRelease)*)dlsym(libwgpu, "wgpuAdapterRelease"));
  ok = ok && (ds_wgpuInstanceRelease = (__typeof__(wgpuInstanceRelease)*)dlsym(libwgpu, "wgpuInstanceRelease"));
  ok = ok && (ds_tvg_engine_init = (__typeof__(tvg_engine_init)*)dlsym(libtvg, "tvg_engine_init"));
  ok = ok && (ds_tvg_engine_term = (__typeof__(tvg_engine_term)*)dlsym(libtvg, "tvg_engine_term"));
  ok = ok && (ds_tvg_wgcanvas_create = (__typeof__(tvg_wgcanvas_create)*)dlsym(libtvg, "tvg_wgcanvas_create"));
  ok = ok && (ds_tvg_wgcanvas_set_target_with_context = (__typeof__(tvg_wgcanvas_set_target_with_context)*)dlsym(libtvg, "tvg_wgcanvas_set_target_with_context"));
  ok = ok && (ds_tvg_canvas_destroy = (__typeof__(tvg_canvas_destroy)*)dlsym(libtvg, "tvg_canvas_destroy"));
  ok = ok && (ds_tvg_canvas_add = (__typeof__(tvg_canvas_add)*)dlsym(libtvg, "tvg_canvas_add"));
  ok = ok && (ds_tvg_canvas_remove = (__typeof__(tvg_canvas_remove)*)dlsym(libtvg, "tvg_canvas_remove"));
  ok = ok && (ds_tvg_paint_rel = (__typeof__(tvg_paint_rel)*)dlsym(libtvg, "tvg_paint_rel"));
  ok = ok && (ds_tvg_shape_reset = (__typeof__(tvg_shape_reset)*)dlsym(libtvg, "tvg_shape_reset"));
  ok = ok && (ds_tvg_canvas_update = (__typeof__(tvg_canvas_update)*)dlsym(libtvg, "tvg_canvas_update"));
  ok = ok && (ds_tvg_scene_remove = (__typeof__(tvg_scene_remove)*)dlsym(libtvg, "tvg_scene_remove"));
  ok = ok && (ds_tvg_scene_insert = (__typeof__(tvg_scene_insert)*)dlsym(libtvg, "tvg_scene_insert"));
  ok = ok && (ds_tvg_scene_add = (__typeof__(tvg_scene_add)*)dlsym(libtvg, "tvg_scene_add"));
  ok = ok && (ds_tvg_scene_new = (__typeof__(tvg_scene_new)*)dlsym(libtvg, "tvg_scene_new"));
  ok = ok && (ds_tvg_canvas_draw = (__typeof__(tvg_canvas_draw)*)dlsym(libtvg, "tvg_canvas_draw"));
  ok = ok && (ds_tvg_canvas_sync = (__typeof__(tvg_canvas_sync)*)dlsym(libtvg, "tvg_canvas_sync"));
  ok = ok && (ds_tvg_shape_new = (__typeof__(tvg_shape_new)*)dlsym(libtvg, "tvg_shape_new"));
  ok = ok && (ds_tvg_picture_new = (__typeof__(tvg_picture_new)*)dlsym(libtvg, "tvg_picture_new"));
  ok = ok && (ds_tvg_picture_load_raw = (__typeof__(tvg_picture_load_raw)*)dlsym(libtvg, "tvg_picture_load_raw"));
  ok = ok && (ds_tvg_paint_set_transform = (__typeof__(tvg_paint_set_transform)*)dlsym(libtvg, "tvg_paint_set_transform"));
  ok = ok && (ds_tvg_shape_append_rect = (__typeof__(tvg_shape_append_rect)*)dlsym(libtvg, "tvg_shape_append_rect"));
  ok = ok && (ds_tvg_shape_append_path = (__typeof__(tvg_shape_append_path)*)dlsym(libtvg, "tvg_shape_append_path"));
  ok = ok && (ds_tvg_shape_set_fill_color = (__typeof__(tvg_shape_set_fill_color)*)dlsym(libtvg, "tvg_shape_set_fill_color"));
  ok = ok && (ds_tvg_shape_set_stroke_width = (__typeof__(tvg_shape_set_stroke_width)*)dlsym(libtvg, "tvg_shape_set_stroke_width"));
  ok = ok && (ds_tvg_shape_set_stroke_color = (__typeof__(tvg_shape_set_stroke_color)*)dlsym(libtvg, "tvg_shape_set_stroke_color"));
  ok = ok && (ds_tvg_paint_translate = (__typeof__(tvg_paint_translate)*)dlsym(libtvg, "tvg_paint_translate"));
  ok = ok && (ds_tvg_paint_set_clip = (__typeof__(tvg_paint_set_clip)*)dlsym(libtvg, "tvg_paint_set_clip"));
  ok = ok && (ds_tvg_paint_get_clip = (__typeof__(tvg_paint_get_clip)*)dlsym(libtvg, "tvg_paint_get_clip"));
#ifdef __APPLE__
  if (!ok && libsdl && libwgpu && libtvg) {
    const char* missing = dlerror();
    fprintf(stderr, "screen: required symbol missing: %s\n", missing ? missing : "unknown");
  }
#endif
  state = ok ? 1 : 2;
  return ok;
}



// The window
// ----------

struct DsNode;

static struct {
  bool           open;
  SDL_Window*    window;
#ifdef __APPLE__
  SDL_MetalView  metal_view;
#endif
  SDL_Cursor*    horizontal;
  WGPUInstance   instance;
  WGPUSurface    surface;
  WGPUAdapter    adapter;
  WGPUDevice     device;
  Tvg_Canvas     canvas;
  Tvg_Paint      background;  // a shape filling the window, below the scene
  Tvg_Paint      base;        // a scene holding the kept scene's paint
  struct DsNode* root;        // the kept scene
  int            width;       // the canvas's target, in pixels
  int            height;
} ds;

// Background-reply wake is separate from the existing file dialog wake
// (SDL_EVENT_USER, code zero). No Lean event/model edit is generated.
#define DS_BACKGROUND_WAKE_CODE 0x50524752
static DsWakeGate ds_background_wake = DS_WAKE_GATE_INIT;

static bool ds_enqueue_background_wake(void* ignored) {
  (void)ignored;
  if (ds_SDL_PushEvent == NULL) return false;
  SDL_Event ev;
  memset(&ev, 0, sizeof ev);
  ev.type = SDL_EVENT_USER;
  ev.user.code = DS_BACKGROUND_WAKE_CODE;
  return ds_SDL_PushEvent(&ev);
}

lean_obj_res deui_window_wake(lean_obj_arg world) {
  ds_wake_gate_notify(&ds_background_wake, ds_enqueue_background_wake, NULL);
  return lean_io_result_mk_ok(lean_box(0));
}

static lean_obj_res ds_fail(const char* msg) {
  return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(msg)));
}

static lean_obj_res ds_sdl_fail(const char* what) {
  char msg[512];
  snprintf(msg, sizeof msg, "screen: %s: %s", what, ds_SDL_GetError());
  return ds_fail(msg);
}

static lean_obj_res ds_unit(void) {
  return lean_io_result_mk_ok(lean_box(0));
}

// Called at the native application's Lean entry, before launching workers;
// also checked by every actual window-open path.
lean_obj_res deui_screen_check_entry(void) {
  const char* error = ds_check_entry();
  return error ? ds_fail(error) : ds_unit();
}

lean_obj_res deui_screen_entry_report(void) {
  const char* error = ds_check_entry();
  if (error) return ds_fail(error);
#ifdef __APPLE__
  struct rlimit limit;
  if (getrlimit(RLIMIT_STACK, &limit) != 0)
    return ds_fail("screen: cannot inspect the macOS main stack limit");
  char report[256];
  snprintf(report, sizeof report,
           "macOS process main thread verified; pthread stack %zu bytes; RLIMIT_STACK %llu bytes",
           pthread_get_stacksize_np(pthread_self()), (unsigned long long)limit.rlim_cur);
  return lean_io_result_mk_ok(lean_mk_string(report));
#else
  return lean_io_result_mk_ok(lean_mk_string("Native entry verified"));
#endif
}

static const char* ds_video_driver_error(void) {
#ifdef __APPLE__
  int n = ds_SDL_GetNumVideoDrivers();
  for (int i = 0; i < n; ++i) {
    const char* driver = ds_SDL_GetVideoDriver(i);
    if (driver && strcmp(driver, "cocoa") == 0) return NULL;
  }
  return "screen: loaded SDL3 has no Cocoa video driver";
#else
  return NULL;
#endif
}

static lean_obj_res ds_dependency_failure(void) {
#ifdef __APPLE__
  return ds_fail("screen: SDL3, wgpu-native and ThorVG (libSDL3.0.dylib, libwgpu_native.dylib, libthorvg-1.1.dylib) not all found or compatible");
#else
  return ds_fail("screen: SDL3, wgpu-native and ThorVG (libSDL3.so.0, libwgpu_native.so, libthorvg-1.so.1) not all found");
#endif
}

// Headless diagnostic: run the *same* loader as opening a window, without
// creating SDL's video context, requesting a GPU or opening a display.
lean_obj_res deui_screen_check_dependencies(void) {
  if (!ds_load()) return ds_dependency_failure();
  const char* error = ds_video_driver_error();
  return error ? ds_fail(error) : ds_unit();
}

static void* ds_mem(void* p) {
  if (p == NULL) {
    fprintf(stderr, "screen: out of memory\n");
    abort();
  }
  return p;
}

// The window's WebGPU surface, from its native Metal, Wayland or X11 handles.
static WGPUSurface ds_surface(void) {
  SDL_PropertiesID props = ds_SDL_GetWindowProperties(ds.window);
  const char* driver = ds_SDL_GetCurrentVideoDriver();
  WGPUSurfaceDescriptor desc = { 0 };
#ifdef __APPLE__
  if (driver && strcmp(driver, "cocoa") == 0) {
    ds.metal_view = ds_SDL_Metal_CreateView(ds.window);
    if (!ds.metal_view) return NULL;
    WGPUSurfaceSourceMetalLayer metal = { 0 };
    metal.chain.sType = WGPUSType_SurfaceSourceMetalLayer;
    metal.layer = ds_SDL_Metal_GetLayer(ds.metal_view);
    if (!metal.layer) return NULL;
    desc.nextInChain = &metal.chain;
    return ds_wgpuInstanceCreateSurface(ds.instance, &desc);
  }
#endif
  WGPUSurfaceSourceWaylandSurface wayland = { 0 };
  WGPUSurfaceSourceXlibWindow xlib = { 0 };
  if (driver && strcmp(driver, "wayland") == 0) {
    wayland.chain.sType = WGPUSType_SurfaceSourceWaylandSurface;
    wayland.display = ds_SDL_GetPointerProperty(props, SDL_PROP_WINDOW_WAYLAND_DISPLAY_POINTER, NULL);
    wayland.surface = ds_SDL_GetPointerProperty(props, SDL_PROP_WINDOW_WAYLAND_SURFACE_POINTER, NULL);
    desc.nextInChain = &wayland.chain;
  } else if (driver && strcmp(driver, "x11") == 0) {
    xlib.chain.sType = WGPUSType_SurfaceSourceXlibWindow;
    xlib.display = ds_SDL_GetPointerProperty(props, SDL_PROP_WINDOW_X11_DISPLAY_POINTER, NULL);
    xlib.window = (uint64_t)ds_SDL_GetNumberProperty(props, SDL_PROP_WINDOW_X11_WINDOW_NUMBER, 0);
    desc.nextInChain = &xlib.chain;
  } else {
    return NULL;
  }
  return ds_wgpuInstanceCreateSurface(ds.instance, &desc);
}

static void ds_adapter_got(WGPURequestAdapterStatus status, WGPUAdapter adapter,
  WGPUStringView message, void* out, void* unused) {
  *(WGPUAdapter*)out = status == WGPURequestAdapterStatus_Success ? adapter : NULL;
}

static void ds_device_got(WGPURequestDeviceStatus status, WGPUDevice device,
  WGPUStringView message, void* out, void* unused) {
  *(WGPUDevice*)out = status == WGPURequestDeviceStatus_Success ? device : NULL;
}

// The GPU for the window's surface, and a device on it. wgpu-native answers
// these requests at once; the events are processed in case it doesn't.
static const char* ds_gpu(void) {
  ds.instance = ds_wgpuCreateInstance(NULL);
  if (ds.instance == NULL) {
    return "wgpuCreateInstance";
  }
  ds.surface = ds_surface();
  if (ds.surface == NULL) {
#ifdef __APPLE__
    return "the window's Metal surface";
#else
    return "the window's surface (Wayland or X11 only)";
#endif
  }
  WGPURequestAdapterOptions options = { 0 };
  options.compatibleSurface = ds.surface;
  options.powerPreference = WGPUPowerPreference_HighPerformance;
  WGPURequestAdapterCallbackInfo on_adapter = { 0 };
  on_adapter.mode = WGPUCallbackMode_AllowSpontaneous;
  on_adapter.callback = ds_adapter_got;
  on_adapter.userdata1 = &ds.adapter;
  ds_wgpuInstanceRequestAdapter(ds.instance, &options, on_adapter);
  for (int i = 0; i < 100 && ds.adapter == NULL; i += 1) {
    ds_wgpuInstanceProcessEvents(ds.instance);
  }
  if (ds.adapter == NULL) {
    return "a WebGPU adapter";
  }
  WGPURequestDeviceCallbackInfo on_device = { 0 };
  on_device.mode = WGPUCallbackMode_AllowSpontaneous;
  on_device.callback = ds_device_got;
  on_device.userdata1 = &ds.device;
  ds_wgpuAdapterRequestDevice(ds.adapter, NULL, on_device);
  for (int i = 0; i < 100 && ds.device == NULL; i += 1) {
    ds_wgpuInstanceProcessEvents(ds.instance);
  }
  return ds.device == NULL ? "a WebGPU device" : NULL;
}

static void ds_gpu_release(void) {
  if (ds.device) ds_wgpuDeviceRelease(ds.device);
  if (ds.adapter) ds_wgpuAdapterRelease(ds.adapter);
  if (ds.surface) ds_wgpuSurfaceRelease(ds.surface);
  if (ds.instance) ds_wgpuInstanceRelease(ds.instance);
  ds.device = NULL;
  ds.adapter = NULL;
  ds.surface = NULL;
  ds.instance = NULL;
#ifdef __APPLE__
  // The GPU's surface retains the CAMetalLayer. Release it first, then
  // destroy SDL's view while its owning window is still alive.
  if (ds.metal_view) ds_SDL_Metal_DestroyView(ds.metal_view);
  ds.metal_view = NULL;
#endif
}



static void ds_close(void);

// A window is a Lean object whose finalizer closes it, if it's still open.
static lean_external_class* ds_window_class = NULL;

static void ds_window_finalize(void* p) {
  if (ds.open) {
    ds_close();
  }
}

static void ds_no_foreach(void* p, b_lean_obj_arg f) {
}

// How many pixels the window has to SDL's unit, never none.
static float ds_pixel_density(void) {
  float d = ds_SDL_GetWindowPixelDensity(ds.window);
  return d > 0.0f ? d : 1.0f;
}

// How many pixels the system's unit is in the window, in 480ths: a
// system says it in 96ths or in 120ths, and both are whole 480ths.
static u32 ds_density(void) {
  float s = ds_SDL_GetWindowDisplayScale(ds.window);
  s = s > 0.0f ? s : 1.0f;
  return (u32)(s * 480.0f + 0.5f);
}

// A window of the given size in the system's units, taking text input,
// with a WebGPU device for its surface and a ThorVG canvas drawing onto
// it.
lean_obj_res deui_window_open(b_lean_obj_arg title, uint32_t width, uint32_t height, uint8_t composition) {
  const char* entry_error = ds_check_entry();
  if (entry_error) return ds_fail(entry_error);
  if (!ds_load()) {
    return ds_dependency_failure();
  }
  const char* driver_error = ds_video_driver_error();
  if (driver_error) return ds_fail(driver_error);
  if (ds.open || width < 1 || height < 1 || width > 16384 || height > 16384) {
    return ds_fail("screen: one window at a time, and of a sensible size");
  }
  if (composition) ds_SDL_SetHint(SDL_HINT_IME_IMPLEMENTED_UI, "composition");
  if (!ds_SDL_Init(SDL_INIT_VIDEO)) {
    return ds_sdl_fail("SDL_Init");
  }
  // SDL's unit is the system's where a window has more pixels than units,
  // and a pixel where it hasn't: there the display says how much larger
  // things are to be, and the size asked for is scaled by that, as what's
  // drawn will be.
  SDL_DisplayID display = ds_SDL_GetPrimaryDisplay();
  float content = ds_SDL_GetDisplayContentScale(display);
  content = content > 0.0f ? content : 1.0f;
  int w = (int)((float)width * content + 0.5f);
  int h = (int)((float)height * content + 0.5f);
  // The scaled request can exceed the desktop on a small HiDPI display.
  // Leave some height for the title bar when the window needs shrinking.
  SDL_Rect usable;
  if (ds_SDL_GetDisplayUsableBounds(display, &usable) && usable.w > 0 && usable.h > 0) {
    if (w > usable.w) w = usable.w;
    if (h > usable.h) h = usable.h - usable.h / 20;
  }
  SDL_WindowFlags flags = SDL_WINDOW_RESIZABLE | SDL_WINDOW_HIGH_PIXEL_DENSITY;
#ifdef __APPLE__
  flags |= SDL_WINDOW_METAL;
#endif
  ds.window = ds_SDL_CreateWindow(lean_string_cstr(title), w, h, flags);
  if (ds.window == NULL) {
#ifdef __APPLE__
    lean_obj_res result = ds_sdl_fail("SDL_CreateWindow");
    ds_SDL_Quit();
    return result;
#else
    return ds_sdl_fail("SDL_CreateWindow");
#endif
  }
  const char* missing = ds_gpu();
  if (missing != NULL) {
    char msg[256];
    snprintf(msg, sizeof msg, "screen: no %s", missing);
    ds_gpu_release();
    ds_SDL_DestroyWindow(ds.window);
#ifdef __APPLE__
    ds.window = NULL;
    ds_SDL_Quit();
#endif
    return ds_fail(msg);
  }
  Tvg_Result engine = ds_tvg_engine_init(0);
  if (engine != TVG_RESULT_SUCCESS
    || (ds.canvas = ds_tvg_wgcanvas_create(TVG_ENGINE_OPTION_DEFAULT)) == NULL) {
#ifdef __APPLE__
    if (engine == TVG_RESULT_SUCCESS) ds_tvg_engine_term();
#endif
    ds_gpu_release();
    ds_SDL_DestroyWindow(ds.window);
#ifdef __APPLE__
    ds.window = NULL;
    ds_SDL_Quit();
#endif
    return ds_fail("screen: ThorVG's WebGPU engine didn't start");
  }
  ds.background = ds_tvg_shape_new();
  ds.base = ds_tvg_scene_new();
  ds_tvg_canvas_add(ds.canvas, ds.background);
  ds_tvg_canvas_add(ds.canvas, ds.base);
  ds.root = NULL;
  ds.horizontal = ds_SDL_CreateSystemCursor(SDL_SYSTEM_CURSOR_EW_RESIZE);
  ds_SDL_StartTextInput(ds.window);
  ds.width = 0;
  ds.height = 0;
  ds.open = true;
  ds_wake_gate_open(&ds_background_wake);
  if (ds_window_class == NULL) {
    ds_window_class = lean_register_external_class(ds_window_finalize, ds_no_foreach);
  }
  return lean_io_result_mk_ok(lean_alloc_external(ds_window_class, NULL));
}

lean_obj_res deui_horizontal_cursor(b_lean_obj_arg w, uint8_t active) {
  if (ds.open && ds.horizontal) {
    SDL_Cursor* cursor = active ? ds.horizontal : ds_SDL_GetDefaultCursor();
    if (cursor && cursor != ds_SDL_GetCursor()) ds_SDL_SetCursor(cursor);
  }
  return ds_unit();
}

lean_obj_res deui_input_area(b_lean_obj_arg w, uint32_t x, uint32_t y, uint32_t height) {
  if (ds.open) {
    float scale = ds_pixel_density();
    SDL_Rect rect = {(int)(x/scale), (int)(y/scale), 1, (int)(height/scale)};
    ds_SDL_SetTextInputArea(ds.window, &rect, 0);
  }
  return ds_unit();
}

// The clipboard
// -------------

// SDL owns this copy until another program takes the clipboard.
// The private format is length-delimited, even for embedded NUL bytes.
typedef struct {
  size_t size;
  char bytes[];
} ClipboardData;

static const void* SDLCALL provide_clip(void* data, const char* type, size_t* size) {
  if (!type) return NULL;
  ClipboardData* clip = data;
  *size = clip->size;
  return clip->bytes;
}

static void SDLCALL release_clip(void* data) {
  free(data);
}

lean_obj_res deui_clipboard_offer(b_lean_obj_arg type, b_lean_obj_arg text) {
  if (!ds.open) return ds_fail("screen: the window is closed");
  const char* types[] = {lean_string_cstr(type), "text/plain;charset=utf-8", "text/plain", "UTF8_STRING"};
  size_t size = lean_string_size(text);
  ClipboardData* data = ds_mem(malloc(sizeof(ClipboardData) + size));
  data->size = size - 1;
  memcpy(data->bytes, lean_string_cstr(text), size);
  if (!ds_SDL_SetClipboardData(provide_clip, release_clip, data, types, 4))
    return ds_sdl_fail("the clipboard");
  return ds_unit();
}

lean_obj_res deui_clipboard_data(b_lean_obj_arg type) {
  if (!ds.open) return ds_fail("screen: the window is closed");
  const char* mime = lean_string_cstr(type);
  if (!ds_SDL_HasClipboardData(mime)) return lean_io_result_mk_ok(lean_box(0));
  size_t size = 0;
  void* data = ds_SDL_GetClipboardData(mime, &size);
  if (!data) return ds_sdl_fail("reading the clipboard");
  lean_object* bytes = lean_alloc_sarray(1, size, size);
  memcpy(lean_sarray_cptr(bytes), data, size);
  ds_SDL_free(data);
  lean_object* some = lean_alloc_ctor(1, 1, 0);
  lean_ctor_set(some, 0, bytes);
  return lean_io_result_mk_ok(some);
}

// Puts text on the clipboard.
lean_obj_res deui_clipboard_set(b_lean_obj_arg text, lean_obj_arg world) {
  if (!ds.open) {
    return ds_fail("screen: the window is closed");
  }
  if (strlen(lean_string_cstr(text)) != lean_string_size(text) - 1)
    return ds_fail("screen: embedded NUL requires a length-delimited clipboard format");
  if (!ds_SDL_SetClipboardText(lean_string_cstr(text))) {
    return ds_sdl_fail("the clipboard");
  }
  return ds_unit();
}

// The clipboard's text: empty when it holds none.
lean_obj_res deui_clipboard_get(lean_obj_arg world) {
  if (!ds.open) {
    return ds_fail("screen: the window is closed");
  }
  char* text = ds_SDL_GetClipboardText();
  lean_obj_res s = lean_mk_string(text != NULL ? text : "");
  if (text != NULL) {
    ds_SDL_free(text);
  }
  return lean_io_result_mk_ok(s);
}

// The platform's dialogs
// ----------------------

// The window's title.
lean_obj_res deui_window_title(b_lean_obj_arg title, lean_obj_arg world) {
  if (ds.open && ds_SDL_SetWindowTitle != NULL) {
    if (!ds_SDL_SetWindowTitle(ds.window, lean_string_cstr(title))) {
      fprintf(stderr, "screen: the title: %s\n", ds_SDL_GetError());
    }
  }
  return ds_unit();
}

// What the last file dialog asked came to, till it's taken: nothing yet
// (0), a file (1, its path), none chosen (2), or it couldn't be asked (3,
// and why). SDL may answer from another thread, so it's kept under a lock;
// and an answer to a dialog asked before the last one is dropped.
static struct {
  pthread_mutex_t lock;
  int             state;
  char*           text;
  intptr_t        asked;       // how many dialogs have been asked
  char*           kind;        // the last one's filter, which SDL reads
  char*           pattern;     // till it answers
  SDL_DialogFileFilter filter;
} ds_dialog = { PTHREAD_MUTEX_INITIALIZER, 0, NULL, 0, NULL, NULL, { NULL, NULL } };

static void SDLCALL ds_dialog_done(void* asked, const char* const* files, int filter) {
  (void)filter;
  pthread_mutex_lock(&ds_dialog.lock);
  if ((intptr_t)asked == ds_dialog.asked) {
    free(ds_dialog.text);
    ds_dialog.text = NULL;
    if (files == NULL) {
      ds_dialog.state = 3;
      ds_dialog.text = strdup(ds_SDL_GetError());
    } else if (files[0] == NULL || files[0][0] == 0) {
      // No file, or one with no name, which is how some SDLs say a dialog
      // was left.
      ds_dialog.state = 2;
    } else {
      ds_dialog.state = 1;
      ds_dialog.text = strdup(files[0]);
    }
  }
  pthread_mutex_unlock(&ds_dialog.lock);
  // Wakes the wait for events, so the answer is taken now.
  SDL_Event ev;
  memset(&ev, 0, sizeof ev);
  ev.type = SDL_EVENT_USER;
  ds_SDL_PushEvent(&ev);
}

// Asks the platform for a file, to save to or to open, of one kind (its
// name, and its extension), starting from a folder or file if one's given.
// The answer comes later, by deui_dialog_answer. False if there's no
// asking: no window, or an SDL without dialogs.
lean_obj_res deui_dialog_file(uint8_t saving, b_lean_obj_arg kind, b_lean_obj_arg pattern,
                              b_lean_obj_arg from, lean_obj_arg world) {
  if (!ds.open || ds_SDL_ShowOpenFileDialog == NULL || ds_SDL_ShowSaveFileDialog == NULL ||
      ds_SDL_PushEvent == NULL) {
    return lean_io_result_mk_ok(lean_box(0));
  }
  pthread_mutex_lock(&ds_dialog.lock);
  ds_dialog.asked += 1;
  ds_dialog.state = 0;
  intptr_t asked = ds_dialog.asked;
  free(ds_dialog.kind);
  free(ds_dialog.pattern);
  ds_dialog.kind = strdup(lean_string_cstr(kind));
  ds_dialog.pattern = strdup(lean_string_cstr(pattern));
  ds_dialog.filter.name = ds_dialog.kind;
  ds_dialog.filter.pattern = ds_dialog.pattern;
  pthread_mutex_unlock(&ds_dialog.lock);
  const char* start = lean_string_cstr(from);
  if (start[0] == 0) {
    start = NULL;
  }
  if (saving) {
    ds_SDL_ShowSaveFileDialog(ds_dialog_done, (void*)asked, ds.window, &ds_dialog.filter, 1, start);
  } else {
    ds_SDL_ShowOpenFileDialog(ds_dialog_done, (void*)asked, ds.window, &ds_dialog.filter, 1, start, false);
  }
  return lean_io_result_mk_ok(lean_box(1));
}

// The last file dialog's answer, taken: empty if there's none yet; else a
// letter and the rest: "p" and the path chosen, "c" if none was, "e" and
// why it couldn't be asked.
lean_obj_res deui_dialog_answer(lean_obj_arg world) {
  char* out = NULL;
  pthread_mutex_lock(&ds_dialog.lock);
  if (ds_dialog.state != 0) {
    const char* text = ds_dialog.text != NULL ? ds_dialog.text : "";
    out = ds_mem(malloc(strlen(text) + 2));
    out[0] = ds_dialog.state == 1 ? 'p' : ds_dialog.state == 2 ? 'c' : 'e';
    strcpy(out + 1, text);
    ds_dialog.state = 0;
    free(ds_dialog.text);
    ds_dialog.text = NULL;
  }
  pthread_mutex_unlock(&ds_dialog.lock);
  lean_obj_res s = lean_mk_string(out != NULL ? out : "");
  free(out);
  return lean_io_result_mk_ok(s);
}

// Asks a question with two answers, in the platform's message box, and
// waits for one: 1 for the one that goes on, which Return gives; 0 for the
// other, which Escape gives; 2 if the box couldn't be shown.
lean_obj_res deui_message_ask(b_lean_obj_arg title, b_lean_obj_arg message, b_lean_obj_arg accept,
                              b_lean_obj_arg cancel, lean_obj_arg world) {
  if (!ds.open || ds_SDL_ShowMessageBox == NULL) {
    return lean_io_result_mk_ok(lean_box(2));
  }
  SDL_MessageBoxButtonData buttons[2];
  memset(buttons, 0, sizeof buttons);
  buttons[0].flags = SDL_MESSAGEBOX_BUTTON_ESCAPEKEY_DEFAULT;
  buttons[0].buttonID = 0;
  buttons[0].text = lean_string_cstr(cancel);
  buttons[1].flags = SDL_MESSAGEBOX_BUTTON_RETURNKEY_DEFAULT;
  buttons[1].buttonID = 1;
  buttons[1].text = lean_string_cstr(accept);
  SDL_MessageBoxData box;
  memset(&box, 0, sizeof box);
  box.flags = SDL_MESSAGEBOX_WARNING;
  box.window = ds.window;
  box.title = lean_string_cstr(title);
  box.message = lean_string_cstr(message);
  box.numbuttons = 2;
  box.buttons = buttons;
  int chosen = 0;
  if (!ds_SDL_ShowMessageBox(&box, &chosen)) {
    return lean_io_result_mk_ok(lean_box(2));
  }
  // A box that's closed without an answer gives -1: that's the other.
  return lean_io_result_mk_ok(lean_box(chosen == 1 ? 1 : 0));
}

// Events
// ------

typedef struct {
  u32* w;
  u32  n;
  u32  cap;
} DsWords;

static void ds_put(DsWords* b, u32 x) {
  if (b->n == b->cap) {
    b->cap = b->cap ? b->cap * 2 : 256;
    b->w = ds_mem(realloc(b->w, b->cap * sizeof(u32)));
  }
  b->w[b->n++] = x;
}

// A coordinate, as a Float's 64 bits, high word first.
static void ds_float(DsWords* b, double x) {
  u64 u;
  memcpy(&u, &x, 8);
  ds_put(b, (u32)(u >> 32));
  ds_put(b, (u32)u);
}

// SDL's key as Base's Key code: a key's character in lower case (Return 13,
// Tab 9, Escape 27, Space 32), Backspace 127, the arrows from 63232, the
// function keys from 63236, Insert, Delete, Home, End and the Page keys in
// the private-use area, the modifiers as 65536 + their Mac key code; any
// other key, 131072 + its SDL scancode.
// The modifiers held, as App.Mods has them.
static u32 ds_mods(SDL_Keymod mod) {
  return ((mod & SDL_KMOD_SHIFT) ? 1 : 0) | ((mod & SDL_KMOD_CTRL) ? 2 : 0) | ((mod & SDL_KMOD_ALT) ? 4 : 0)
    | ((mod & SDL_KMOD_GUI) ? 8 : 0);
}

static u32 ds_key(SDL_Keycode k, SDL_Scancode sc) {
  switch (k) {
    case SDLK_BACKSPACE: return 127;
    case SDLK_UP: return 63232;
    case SDLK_DOWN: return 63233;
    case SDLK_LEFT: return 63234;
    case SDLK_RIGHT: return 63235;
    case SDLK_INSERT: return 63271;
    case SDLK_DELETE: return 63272;
    case SDLK_HOME: return 63273;
    case SDLK_END: return 63275;
    case SDLK_PAGEUP: return 63276;
    case SDLK_PAGEDOWN: return 63277;
    case SDLK_RGUI: return 65590;
    case SDLK_LGUI: return 65591;
    case SDLK_LSHIFT: return 65592;
    case SDLK_CAPSLOCK: return 65593;
    case SDLK_LALT: return 65594;
    case SDLK_LCTRL: return 65595;
    case SDLK_RSHIFT: return 65596;
    case SDLK_RALT: return 65597;
    case SDLK_RCTRL: return 65598;
  }
  if (k >= SDLK_F1 && k <= SDLK_F12) {
    return 63236 + (u32)(k - SDLK_F1);
  }
  if (k < 0x40000000u) {
    return (u32)k;
  }
  return 131072 + (u32)sc;
}

// SDL's mouse button as W3C's: 0 the main one, 1 the middle, 2 the right,
// 3 back, 4 forward.
static u32 ds_button(Uint8 b) {
  switch (b) {
    case SDL_BUTTON_LEFT: return 0;
    case SDL_BUTTON_MIDDLE: return 1;
    case SDL_BUTTON_RIGHT: return 2;
    case SDL_BUTTON_X1: return 3;
    case SDL_BUTTON_X2: return 4;
  }
  return b;
}

// UTF-8 as code points, each put as a word.
static void ds_text(DsWords* b, const char* s) {
  const unsigned char* p = (const unsigned char*)s;
  while (*p) {
    u32 c = *p;
    int k = c < 0x80 ? 0 : c < 0xE0 ? 1 : c < 0xF0 ? 2 : 3;
    c = k == 0 ? c : c & (0x3F >> k);
    p += 1;
    for (int i = 0; i < k && (*p & 0xC0) == 0x80; i += 1, p += 1) {
      c = (c << 6) | (*p & 0x3F);
    }
    ds_put(b, c);
  }
}


// One event's words, after a word for their count, as Screen.lean reads
// them; nothing for the rest.
static void ds_event(DsWords* b, SDL_Event* ev, u32 mods) {
  u32 at = b->n;
  // The pointer is where SDL says, in its units: in pixels, that many
  // times the pixels to a unit.
  double k = (double)ds_pixel_density();
  ds_put(b, 0);
  switch (ev->type) {
    case SDL_EVENT_MOUSE_BUTTON_DOWN:
    case SDL_EVENT_MOUSE_BUTTON_UP:
      ds_put(b, 1);
      ds_float(b, ev->button.x * k);
      ds_float(b, ev->button.y * k);
      ds_put(b, ds_button(ev->button.button));
      ds_put(b, ev->button.down ? 1 : 0);
      ds_put(b, ev->button.clicks);
      ds_put(b, mods);
      break;
    case SDL_EVENT_MOUSE_MOTION:
      ds_put(b, 2);
      ds_float(b, ev->motion.x * k);
      ds_float(b, ev->motion.y * k);
      break;
    case SDL_EVENT_KEY_DOWN:
    case SDL_EVENT_KEY_UP:
      ds_put(b, 3);
      ds_put(b, ds_key(ev->key.key, ev->key.scancode));
      ds_put(b, ev->key.down ? 1 : 0);
      ds_put(b, mods);
      break;
    case SDL_EVENT_TEXT_EDITING:
      ds_put(b, 11);
      ds_put(b, ev->edit.start < 0 ? 0 : (u32)ev->edit.start);
      ds_put(b, ev->edit.length < 0 ? 0 : (u32)ev->edit.length);
      ds_text(b, ev->edit.text ? ev->edit.text : "");
      break;
    case SDL_EVENT_TEXT_INPUT:
      ds_put(b, 4);
      ds_text(b, ev->text.text);
      break;
    case SDL_EVENT_MOUSE_WHEEL:
      ds_put(b, 5);
      ds_float(b, ev->wheel.mouse_x * k);
      ds_float(b, ev->wheel.mouse_y * k);
      ds_float(b, -ev->wheel.x);
      ds_float(b, ev->wheel.y);
      break;
    case SDL_EVENT_WINDOW_CLOSE_REQUESTED:
    case SDL_EVENT_QUIT:
      ds_put(b, 6);
      break;
    case SDL_EVENT_WINDOW_MOUSE_LEAVE:
      ds_put(b, 7);
      break;
    case SDL_EVENT_WINDOW_FOCUS_GAINED:
    case SDL_EVENT_WINDOW_FOCUS_LOST:
      ds_put(b, 8);
      ds_put(b, ev->type == SDL_EVENT_WINDOW_FOCUS_GAINED ? 1 : 0);
      break;
    case SDL_EVENT_WINDOW_PIXEL_SIZE_CHANGED:
      // The window's size in pixels.
      ds_put(b, 9);
      ds_put(b, (u32)ev->window.data1);
      ds_put(b, (u32)ev->window.data2);
      break;
    case SDL_EVENT_WINDOW_DISPLAY_SCALE_CHANGED:
      ds_put(b, 10);
      ds_put(b, ds_density());
      break;
    default:
      b->n = at;
      return;
  }
  b->w[at] = b->n - at - 1;
}

// Waits up to ms milliseconds (4294967295: for as long as it takes) for an
// event, then takes every event waiting.
lean_obj_res deui_window_wait(b_lean_obj_arg w, uint32_t ms, lean_obj_arg world) {
  if (!ds.open) {
    return ds_fail("screen: the window is closed");
  }
  DsWords b = { 0 };
  // Pumping events can advance SDL's modifier state past a queued click.
  // Start before the pump and follow the keys in this batch in order.
  u32 mods = ds_mods(ds_SDL_GetModState != NULL ? ds_SDL_GetModState() : 0);
  SDL_Event ev;
  bool any = ds_SDL_WaitEventTimeout(&ev, ms == 4294967295u ? -1 : (Sint32)ms);
  while (any) {
    if (ev.type == SDL_EVENT_USER && ev.user.code == DS_BACKGROUND_WAKE_CODE) {
      ds_wake_gate_consume(&ds_background_wake);
    }
    if (ev.type == SDL_EVENT_KEY_DOWN || ev.type == SDL_EVENT_KEY_UP) {
      mods = ds_mods(ev.key.mod);
    } else if (ev.type == SDL_EVENT_WINDOW_FOCUS_LOST) {
      mods = 0;
    }
    ds_event(&b, &ev, mods);
    any = ds_SDL_PollEvent(&ev);
  }
  lean_object* arr = lean_alloc_array(b.n, b.n);
  for (u32 i = 0; i < b.n; i += 1) {
    lean_array_set_core(arr, i, lean_box_uint32(b.w[i]));
  }
  free(b.w);
  return lean_io_result_mk_ok(arr);
}

// Headless check on the same real SDL event API used by the editor. No
// video device, window, GPU or ThorVG canvas is initialized. The event
// wait really blocks the original process main thread until a worker
// pushes a coalesced wake. Keep a broad timing bound for loaded CI.
static void* ds_wake_test_worker(void* ignored) {
  (void)ignored;
  struct timespec delay = { 0, 20*1000*1000 };
  nanosleep(&delay, NULL);
  ds_wake_gate_notify(&ds_background_wake, ds_enqueue_background_wake, NULL);
  return NULL;
}

static bool ds_test_take_background_wake(void) {
  SDL_Event ev;
  const int max_unrelated = 100;
  for (int i=0;i<max_unrelated;++i) {
    if (!ds_SDL_WaitEventTimeout(&ev, 300)) return false;
    if (ev.type == SDL_EVENT_USER && ev.user.code == DS_BACKGROUND_WAKE_CODE) {
      ds_wake_gate_consume(&ds_background_wake);
      return true;
    }
  }
  return false;
}

lean_obj_res deui_native_wake_check(lean_obj_arg world) {
  if (ds.open) return ds_fail("wake check requires no open window");
  if (!ds_load()) return ds_dependency_failure();
  if (!ds_SDL_Init(SDL_INIT_EVENTS)) return ds_sdl_fail("SDL_Init events");
  ds_wake_gate_open(&ds_background_wake);
  bool ok = ds_wake_gate_notify(&ds_background_wake,ds_enqueue_background_wake,NULL);
  for (unsigned i=0;i<64;++i) {
    if (ds_wake_gate_notify(&ds_background_wake,ds_enqueue_background_wake,NULL)) ok=false;
  }
  if (!ds_test_take_background_wake()) ok=false;
  pthread_t worker;
  if (pthread_create(&worker,NULL,ds_wake_test_worker,NULL)==0) {
    if (!ds_test_take_background_wake()) ok=false;
    pthread_join(worker,NULL);
  } else ok=false;
  ds_wake_gate_close(&ds_background_wake);
  if (ds_wake_gate_notify(&ds_background_wake,ds_enqueue_background_wake,NULL)) ok=false;
  ds_SDL_Quit();
  if (!ok) return ds_fail("SDL background wake check failed");
  return lean_io_result_mk_ok(lean_mk_string("SDL headless cross-thread wake and coalescing PASS"));
}

// The kept scene
// --------------

// A part of the scene, at (x, y) in its group. A shape or a group has a
// paint, in its group's; a target has none. A group's paint is a ThorVG
// scene holding its children's, in order. A shape's points are its own,
// and its (x, y) is how far it's been moved.
enum { DS_TARGET = 0, DS_GROUP = 1, DS_SHAPE = 2, DS_CLIP = 3 };

typedef struct DsNode {
  int             kind;
  float           x, y;
  Tvg_Paint       paint;
  struct DsNode** kids;
  u32             len, cap;
} DsNode;

// Frees a part and everything in it; its paints are ThorVG's to free.
static void ds_free(DsNode* n) {
  if (n == NULL) {
    return;
  }
  for (u32 i = 0; i < n->len; i += 1) {
    ds_free(n->kids[i]);
  }
  free(n->kids);
  free(n);
}

static void ds_place(DsNode* n) {
  if (n->paint) {
    ds_tvg_paint_translate(n->paint, n->x, n->y);
    // ThorVG places a clip in the parent's coordinates.
    if (n->kind == DS_CLIP) {
      ds_tvg_paint_translate(ds_tvg_paint_get_clip(n->paint), n->x, n->y);
    }
  }
}

// A constructor's scalar field: a UInt32, the k-th 4-byte scalar after its
// `objs` object fields.
static u32 ds_u32(b_lean_obj_arg o, unsigned objs, unsigned k) {
  return lean_ctor_get_uint32(o, objs * sizeof(void*) + 4 * k);
}

// A Nat, as a position: past what a u32 holds, past every end.
static u32 ds_nat(b_lean_obj_arg n) {
  if (lean_is_scalar(n)) {
    size_t v = lean_unbox(n);
    return v > 0xFFFFFFFFu ? 0xFFFFFFFFu : (u32)v;
  }
  return 0xFFFFFFFFu;
}

static void ds_rgb(u32 rgb, uint8_t* r, uint8_t* g, uint8_t* b) {
  *r = (uint8_t)(rgb >> 16);
  *g = (uint8_t)(rgb >> 8);
  *b = (uint8_t)rgb;
}

// An Int, as a coordinate: past what a float holds apart, far off.
static float ds_int(b_lean_obj_arg n) {
  if (lean_is_scalar(n)) {
    return (float)lean_scalar_to_int64(n);
  }
  return lean_int_big_nonneg(n) ? 1e9f : -1e9f;
}

// An outline, read from its Lean value, a List Segment, as ThorVG's path:
//   move (to : Point)                  tag 0; 1 object
//   line (to : Point)                  tag 1; 1 object
//   curve (bend1 bend2 to : Point)     tag 2; 3 objects
//   close                              tag 3; no object: a scalar
// A Point is two objects, each an Int: an Offset is its count.
typedef struct {
  Tvg_Path_Command* cmds;
  Tvg_Point*        pts;
  u32               ncmds, npts, capcmds, cappts;
} DsPath;

static void ds_path_cmd(DsPath* p, Tvg_Path_Command c) {
  if (p->ncmds == p->capcmds) {
    p->capcmds = p->capcmds ? p->capcmds * 2 : 16;
    p->cmds = ds_mem(realloc(p->cmds, p->capcmds * sizeof(Tvg_Path_Command)));
  }
  p->cmds[p->ncmds++] = c;
}

static void ds_path_pt(DsPath* p, b_lean_obj_arg pt) {
  if (p->npts == p->cappts) {
    p->cappts = p->cappts ? p->cappts * 2 : 32;
    p->pts = ds_mem(realloc(p->pts, p->cappts * sizeof(Tvg_Point)));
  }
  p->pts[p->npts].x = ds_int(lean_ctor_get(pt, 0));
  p->pts[p->npts].y = ds_int(lean_ctor_get(pt, 1));
  p->npts += 1;
}

static void ds_outline(Tvg_Paint paint, b_lean_obj_arg segments) {
  DsPath p = { 0 };
  for (; !lean_is_scalar(segments); segments = lean_ctor_get(segments, 1)) {
    b_lean_obj_arg seg = lean_ctor_get(segments, 0);
    unsigned tag = lean_obj_tag(seg);
    if (tag == 0) {
      ds_path_cmd(&p, TVG_PATH_COMMAND_MOVE_TO);
      ds_path_pt(&p, lean_ctor_get(seg, 0));
    } else if (tag == 1) {
      ds_path_cmd(&p, TVG_PATH_COMMAND_LINE_TO);
      ds_path_pt(&p, lean_ctor_get(seg, 0));
    } else if (tag == 2) {
      ds_path_cmd(&p, TVG_PATH_COMMAND_CUBIC_TO);
      ds_path_pt(&p, lean_ctor_get(seg, 0));
      ds_path_pt(&p, lean_ctor_get(seg, 1));
      ds_path_pt(&p, lean_ctor_get(seg, 2));
    } else {
      ds_path_cmd(&p, TVG_PATH_COMMAND_CLOSE);
    }
  }
  if (p.ncmds > 0) {
    ds_tvg_shape_append_path(paint, p.cmds, p.ncmds, p.pts, p.npts);
  }
  free(p.cmds);
  free(p.pts);
}

// A shape's paint, read from its Lean value:
//   fill (outline) (color : UInt32)             tag 0; 1 object; 1 scalar
//   stroke (outline) (thick : Pixels) (color)   tag 1; 2 objects; 1 scalar
//   text (start : Point) (font) (size : Pixels) (color) (text)
//                                               tag 2; 3 objects: start,
//                                               size, text; the color, then
//                                               the font's byte
//   delimiter (start : Point) (delim) (closing) (size ascent descent : Pixels) (color)
//                                               tag 3; 4 objects: start,
//                                               size, ascent, descent; the
//                                               color, then a byte each for
//                                               the delimiter and closing
// A Pixels is its count, a Nat.
// Shape.raster (tag 4): start, device width, device height, Raster.
// Raster data: source columns, rows, compact RGBA byte array; proofs erased.
static Tvg_Paint ds_raster(b_lean_obj_arg s) {
  b_lean_obj_arg image = lean_ctor_get(s, 3);
  u32 cols = ds_nat(lean_ctor_get(image, 0)), rows = ds_nat(lean_ctor_get(image, 1));
  u32 width = ds_nat(lean_ctor_get(s, 1)), height = ds_nat(lean_ctor_get(s, 2));
  b_lean_obj_arg rgba = lean_ctor_get(image, 2);
  if (!cols || !rows || !width || !height || cols > 4096 || rows > 4096 ||
      lean_sarray_size(rgba) != (size_t)4 * cols * rows) return NULL;
  // Convert RGBA bytes explicitly, independent of machine byte order.
  const uint8_t* src = lean_sarray_cptr(rgba);
  size_t len = (size_t)cols * rows;
  uint32_t* data = ds_mem(malloc(len * sizeof(uint32_t)));
  for (size_t i = 0; i < len; ++i) {
    const uint8_t* b = src + 4*i;
    data[i] = (uint32_t)b[0] | ((uint32_t)b[1] << 8) |
      ((uint32_t)b[2] << 16) | ((uint32_t)b[3] << 24);
  }
  Tvg_Paint picture = ds_tvg_picture_new();
  // TVG copies before the source array expires. Explicit straight-alpha color.
  Tvg_Result result = ds_tvg_picture_load_raw(picture, data, cols, rows, TVG_COLORSPACE_ABGR8888S, true);
  free(data);
  if (result != TVG_RESULT_SUCCESS) { ds_tvg_paint_rel(picture); return NULL; }
  // A non-square target extent is allowed. Unlike picture_set_size (which
  // keeps aspect ratio), this transform scales axes independently.
  Tvg_Matrix matrix = { (float)width / cols, 0, 0, 0, (float)height / rows, 0, 0, 0, 1 };
  ds_tvg_paint_set_transform(picture, &matrix);
  // The outer paint receives the ordinary scene translation; independent
  // image scale is retained in the child without translating it twice.
  Tvg_Paint group = ds_tvg_scene_new();
  ds_tvg_scene_add(group, picture);
  return group;
}
static Tvg_Paint ds_shape(b_lean_obj_arg s) {
  unsigned tag = lean_ptr_tag(s);
  if (tag == 4) return ds_raster(s);
  Tvg_Paint paint = ds_tvg_shape_new();
  // The high byte is transparency, so plain RGB is opaque.
  const u32 color = ds_u32(s, lean_ctor_num_objs(s), 0);
  const uint8_t alpha = 255 - (color >> 24);
  uint8_t r, g, b;
  ds_rgb(color, &r, &g, &b);
  if (tag == 0) {
    ds_outline(paint, lean_ctor_get(s, 0));
    ds_tvg_shape_set_fill_color(paint, r, g, b, alpha);
  } else if (tag == 1) {
    ds_outline(paint, lean_ctor_get(s, 0));
    ds_tvg_shape_set_stroke_width(paint, (float)ds_nat(lean_ctor_get(s, 1)));
    ds_tvg_shape_set_stroke_color(paint, r, g, b, alpha);
  } else if (tag == 3) {
    // The delimiter's outline (delim.c), the left end of its baseline at
    // its start.
    b_lean_obj_arg start = lean_ctor_get(s, 0);
    DeuiOutline o = { 0 };
    deui_delim_outline(lean_ctor_get_uint8(s, 4 * sizeof(void*) + 4), lean_ctor_get_uint8(s, 4 * sizeof(void*) + 5),
                       (float)ds_nat(lean_ctor_get(s, 1)), (float)ds_nat(lean_ctor_get(s, 2)),
                       (float)ds_nat(lean_ctor_get(s, 3)), ds_int(lean_ctor_get(start, 0)),
                       ds_int(lean_ctor_get(start, 1)), &o);
    if (o.ncmds > 0) {
      ds_tvg_shape_append_path(paint, o.cmds, o.ncmds, (const Tvg_Point*)o.pts, o.npts);
    }
    deui_outline_free(&o);
    ds_tvg_shape_set_fill_color(paint, r, g, b, alpha);
  } else {
    // The text's outlines, as HarfBuzz shapes it (text.c): the left end of
    // its baseline at its start.
    b_lean_obj_arg start = lean_ctor_get(s, 0);
    uint8_t font = lean_ctor_get_uint8(s, 3 * sizeof(void*) + 4);
    DeuiOutline o = { 0 };
    deui_text_outline(font, (float)ds_nat(lean_ctor_get(s, 1)), lean_string_cstr(lean_ctor_get(s, 2)),
                      ds_int(lean_ctor_get(start, 0)), ds_int(lean_ctor_get(start, 1)), &o);
    if (o.ncmds > 0) {
      ds_tvg_shape_append_path(paint, o.cmds, o.ncmds, (const Tvg_Point*)o.pts, o.npts);
    }
    deui_outline_free(&o);
    ds_tvg_shape_set_fill_color(paint, r, g, b, alpha);
  }
  return paint;
}

static void ds_kid_put(DsNode* g, u32 i, DsNode* kid);

// A scene, read from its Lean value:
//   target (at : Point) (width height : Pixels) (tag : UInt32)
//                                          tag 0; 3 objects; 1 scalar
//   group (at : Point) (children : List Scene)
//                                          tag 1; 2 objects
//   shape (s : Shape)                      tag 2; 1 object
//   clip (at : Point) (children : List Scene) (width height : Pixels)
//                                          tag 3; 4 objects
// A Point is two objects, each an Int.
static DsNode* ds_read(b_lean_obj_arg s) {
  DsNode* n = ds_mem(calloc(1, sizeof(DsNode)));
  n->kind = lean_ptr_tag(s);
  if (n->kind == DS_SHAPE) {
    b_lean_obj_arg shape = lean_ctor_get(s, 0);
    n->paint = ds_shape(shape);
    if (lean_ptr_tag(shape) == 4) {
      b_lean_obj_arg at = lean_ctor_get(shape, 0);
      n->x = ds_int(lean_ctor_get(at, 0));
      n->y = ds_int(lean_ctor_get(at, 1));
    }
  } else {
    b_lean_obj_arg at = lean_ctor_get(s, 0);
    n->x = ds_int(lean_ctor_get(at, 0));
    n->y = ds_int(lean_ctor_get(at, 1));
    if (n->kind == DS_GROUP || n->kind == DS_CLIP) {
      n->paint = ds_tvg_scene_new();
      if (n->kind == DS_CLIP) {
        Tvg_Paint box = ds_tvg_shape_new();
        float width = (float)ds_nat(lean_ctor_get(s, 2));
        float height = (float)ds_nat(lean_ctor_get(s, 3));
        ds_tvg_shape_append_rect(box, 0, 0, width, height, 0, 0, true);
        ds_tvg_paint_set_clip(n->paint, box);
      }
      for (b_lean_obj_arg cs = lean_ctor_get(s, 1); !lean_is_scalar(cs); cs = lean_ctor_get(cs, 1)) {
        ds_kid_put(n, n->len, ds_read(lean_ctor_get(cs, 0)));
      }
    }
  }
  ds_place(n);
  return n;
}

// Puts kid at position i among a group's children, its paint before the
// next paint after it.
static void ds_kid_put(DsNode* g, u32 i, DsNode* kid) {
  if (g->len == g->cap) {
    g->cap = g->cap ? g->cap * 2 : 8;
    g->kids = ds_mem(realloc(g->kids, g->cap * sizeof(DsNode*)));
  }
  memmove(g->kids + i + 1, g->kids + i, (g->len - i) * sizeof(DsNode*));
  g->kids[i] = kid;
  g->len += 1;
  if (kid->paint) {
    Tvg_Paint before = NULL;
    for (u32 j = i + 1; j < g->len && before == NULL; j += 1) {
      before = g->kids[j]->paint;
    }
    if (before) {
      ds_tvg_scene_insert(g->paint, kid->paint, before);
    } else {
      ds_tvg_scene_add(g->paint, kid->paint);
    }
  }
}

static void ds_translate(DsNode* n, float dx, float dy) {
  n->x += dx;
  n->y += dy;
  ds_place(n);
}

// An edit, read from its Lean value, applied to n as SceneEdit.apply does,
// which leaves a part an edit doesn't fit as it is:
//   translate (by : Point)                 tag 0; 1 object
//   insert (i : Nat) (child : Scene)       tag 1; 2 objects
//   delete (i : Nat)                       tag 2; 1 object
//   update (i : Nat) (e : SceneEdit)       tag 3; 2 objects
//   shift (i : Nat) (by : Point)           tag 4; 2 objects
static void ds_apply(DsNode* n, b_lean_obj_arg e) {
  unsigned tag = lean_ptr_tag(e);
  if (tag == 0) {
    b_lean_obj_arg by = lean_ctor_get(e, 0);
    ds_translate(n, ds_int(lean_ctor_get(by, 0)), ds_int(lean_ctor_get(by, 1)));
    return;
  }
  if (n->kind != DS_GROUP && n->kind != DS_CLIP) {
    return;
  }
  u32 i = ds_nat(lean_ctor_get(e, 0));
  if (tag == 1) {
    ds_kid_put(n, i < n->len ? i : n->len, ds_read(lean_ctor_get(e, 1)));
  } else if (tag == 2) {
    if (i < n->len) {
      DsNode* kid = n->kids[i];
      memmove(n->kids + i, n->kids + i + 1, (n->len - i - 1) * sizeof(DsNode*));
      n->len -= 1;
      if (kid->paint) {
        ds_tvg_scene_remove(n->paint, kid->paint);
      }
      ds_free(kid);
    }
  } else if (tag == 3) {
    if (i < n->len) {
      ds_apply(n->kids[i], lean_ctor_get(e, 1));
    }
  } else if (tag == 4) {
    b_lean_obj_arg by = lean_ctor_get(e, 1);
    float dx = ds_int(lean_ctor_get(by, 0)), dy = ds_int(lean_ctor_get(by, 1));
    for (u32 j = i; j < n->len; j += 1) {
      ds_translate(n->kids[j], dx, dy);
    }
  }
}

// Sets the kept scene, replacing the one before.
lean_obj_res deui_window_set_scene(b_lean_obj_arg w, b_lean_obj_arg s, lean_obj_arg world) {
  if (!ds.open) {
    return ds_fail("screen: the window is closed");
  }
  if (ds.root) {
    if (ds.root->paint) {
      ds_tvg_scene_remove(ds.base, ds.root->paint);
    }
    ds_free(ds.root);
  }
  ds.root = ds_read(s);
  if (ds.root->paint) {
    ds_tvg_scene_add(ds.base, ds.root->paint);
  }
  return ds_unit();
}

// Applies a run of edits to the kept scene, in order.
lean_obj_res deui_window_edit(b_lean_obj_arg w, b_lean_obj_arg es, lean_obj_arg world) {
  if (!ds.open || ds.root == NULL) {
    return ds_fail("screen: the window is closed, or has no scene");
  }
  for (; !lean_is_scalar(es); es = lean_ctor_get(es, 1)) {
    ds_apply(ds.root, lean_ctor_get(es, 0));
  }
  return ds_unit();
}

// Draws the kept scene on a background of 0xRRGGBB, at the window's size
// in pixels, and presents it.
lean_obj_res deui_window_draw(b_lean_obj_arg w, uint32_t rgb, lean_obj_arg world) {
  if (!ds.open) {
    return ds_fail("screen: the window is closed");
  }
  int pw = 0, ph = 0;
  ds_SDL_GetWindowSizeInPixels(ds.window, &pw, &ph);
  if (pw != ds.width || ph != ds.height) {
    Tvg_WgContext ctx = { ds.instance, ds.adapter, ds.device };
    ds_tvg_wgcanvas_set_target_with_context(ds.canvas, &ctx, ds.surface, (uint32_t)pw,
      (uint32_t)ph, TVG_COLORSPACE_ABGR8888S, 0);
    ds.width = pw;
    ds.height = ph;
  }
  uint8_t r, g, b;
  ds_rgb(rgb, &r, &g, &b);
  ds_tvg_shape_reset(ds.background);
  ds_tvg_shape_append_rect(ds.background, 0, 0, (float)pw, (float)ph, 0, 0, true);
  ds_tvg_shape_set_fill_color(ds.background, r, g, b, 255);
  ds_tvg_canvas_update(ds.canvas);
  ds_tvg_canvas_draw(ds.canvas, true);
  ds_tvg_canvas_sync(ds.canvas);
  ds_wgpuSurfacePresent(ds.surface);
  return ds_unit();
}

// How many pixels the system's unit is in the window, in 480ths.
lean_obj_res deui_window_density(b_lean_obj_arg w, lean_obj_arg world) {
  return lean_io_result_mk_ok(lean_box_uint32(ds.open ? ds_density() : 480));
}

// The window's size in pixels: its width in the high half, its height in
// the low.
lean_obj_res deui_window_size(b_lean_obj_arg w, lean_obj_arg world) {
  int pw = 0, ph = 0;
  if (ds.open) {
    ds_SDL_GetWindowSizeInPixels(ds.window, &pw, &ph);
  }
  return lean_io_result_mk_ok(lean_box_uint64(((uint64_t)(uint32_t)pw << 32) | (uint64_t)(uint32_t)ph));
}

static void ds_close(void) {
  ds_wake_gate_close(&ds_background_wake);
  ds_free(ds.root);
  ds.root = NULL;
  ds_tvg_canvas_destroy(ds.canvas);
  ds_tvg_engine_term();
  ds_gpu_release();
  if (ds.horizontal) ds_SDL_DestroyCursor(ds.horizontal);
  ds_SDL_DestroyWindow(ds.window);
  ds_SDL_Quit();
  ds.open = false;
}

lean_obj_res deui_window_close(b_lean_obj_arg w, lean_obj_arg world) {
  if (ds.open) {
    ds_close();
  }
  return ds_unit();
}

// Headless native outline cost: walks a Scene and runs the same HarfBuzz text
// shaping and delimiter outline generation that `ds_shape` executes, without
// touching SDL, Vulkan, or ThorVG. Returns total path commands produced.
static uint64_t ds_measure_outline_segs(b_lean_obj_arg segs) {
  uint64_t cmds = 0;
  for (b_lean_obj_arg cur = segs; !lean_is_scalar(cur); cur = lean_ctor_get(cur, 1)) {
    cmds += 1;
  }
  return cmds;
}

static uint64_t ds_measure_scene(b_lean_obj_arg s) {
  unsigned kind = lean_ptr_tag(s);
  if (kind == DS_SHAPE) {
    b_lean_obj_arg sh = lean_ctor_get(s, 0);
    unsigned tag = lean_ptr_tag(sh);
    if (tag == 4) return 0; // raster, no vector path commands
    if (tag == 0 || tag == 1) {
      return ds_measure_outline_segs(lean_ctor_get(sh, 0));
    } else if (tag == 3) {
      b_lean_obj_arg start = lean_ctor_get(sh, 0);
      DeuiOutline o = { 0 };
      deui_delim_outline(lean_ctor_get_uint8(sh, 4 * sizeof(void*) + 4),
                         lean_ctor_get_uint8(sh, 4 * sizeof(void*) + 5),
                         (float)ds_nat(lean_ctor_get(sh, 1)), (float)ds_nat(lean_ctor_get(sh, 2)),
                         (float)ds_nat(lean_ctor_get(sh, 3)), ds_int(lean_ctor_get(start, 0)),
                         ds_int(lean_ctor_get(start, 1)), &o);
      uint64_t n = o.ncmds;
      deui_outline_free(&o);
      return n;
    } else {
      b_lean_obj_arg start = lean_ctor_get(sh, 0);
      uint8_t font = lean_ctor_get_uint8(sh, 3 * sizeof(void*) + 4);
      DeuiOutline o = { 0 };
      deui_text_outline(font, (float)ds_nat(lean_ctor_get(sh, 1)), lean_string_cstr(lean_ctor_get(sh, 2)),
                        ds_int(lean_ctor_get(start, 0)), ds_int(lean_ctor_get(start, 1)), &o);
      uint64_t n = o.ncmds;
      deui_outline_free(&o);
      return n;
    }
  } else if (kind == DS_GROUP || kind == DS_CLIP) {
    uint64_t total = 0;
    for (b_lean_obj_arg cs = lean_ctor_get(s, 1); !lean_is_scalar(cs); cs = lean_ctor_get(cs, 1)) {
      total += ds_measure_scene(lean_ctor_get(cs, 0));
    }
    return total;
  }
  return 1;
}

lean_obj_res deui_scene_measure(b_lean_obj_arg s, lean_obj_arg world) {
  return lean_io_result_mk_ok(lean_box_uint64(ds_measure_scene(s)));
}
