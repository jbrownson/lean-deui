// Headless test-only native timed event wait. Unlike sleeping Lean Tasks,
// this blocks the caller without consuming a worker from the render pool.
#include <lean/lean.h>
#include <pthread.h>
#include <stdbool.h>
#include <time.h>
#include <errno.h>

static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t ready = PTHREAD_COND_INITIALIZER;
static bool pending;

lean_obj_res progred_wake_test_notify(lean_obj_arg world) {
  (void)world;
  pthread_mutex_lock(&lock);
  if (!pending) {
    pending = true;
    pthread_cond_signal(&ready);
  }
  pthread_mutex_unlock(&lock);
  return lean_io_result_mk_ok(lean_box(0));
}

lean_obj_res progred_wake_test_clear(lean_obj_arg world) {
  (void)world;
  pthread_mutex_lock(&lock);
  pending = false;
  pthread_mutex_unlock(&lock);
  return lean_io_result_mk_ok(lean_box(0));
}

lean_obj_res progred_wake_test_wait(uint8_t wake, lean_obj_arg world) {
  (void)world;
  if (!wake) {
    struct timespec delay = { 0, 16 * 1000 * 1000 };
    while (nanosleep(&delay, &delay) != 0 && errno == EINTR) { }
    pthread_mutex_lock(&lock);
    pending = false;
    pthread_mutex_unlock(&lock);
    return lean_io_result_mk_ok(lean_box(0));
  }
  struct timespec end;
  clock_gettime(CLOCK_REALTIME,&end);
  end.tv_nsec += 16 * 1000 * 1000;
  if (end.tv_nsec >= 1000 * 1000 * 1000) {
    end.tv_sec++;
    end.tv_nsec -= 1000 * 1000 * 1000;
  }
  pthread_mutex_lock(&lock);
  while (!pending)
    if (pthread_cond_timedwait(&ready,&lock,&end) != 0) break;
  bool got = pending;
  pending = false;
  pthread_mutex_unlock(&lock);
  return lean_io_result_mk_ok(lean_box(got));
}
