#ifndef DEUI_WAKE_GATE_H
#define DEUI_WAKE_GATE_H
#include <stdbool.h>
#include <pthread.h>

// One pending host wake at most. Publication happens before notify. A
// consumer clears pending only on consuming the wake from its queue;
// publication racing a drain either rides that wake or queues another.
// Closing serializes with enqueue, so no background callback calls the
// native event API after its owner starts tearing it down.
typedef struct {
  pthread_mutex_t lock;
  bool ready;
  bool pending;
} DsWakeGate;

#define DS_WAKE_GATE_INIT { PTHREAD_MUTEX_INITIALIZER, false, false }

static inline void ds_wake_gate_open(DsWakeGate* gate) {
  pthread_mutex_lock(&gate->lock);
  gate->ready = true;
  gate->pending = false;
  pthread_mutex_unlock(&gate->lock);
}

static inline void ds_wake_gate_close(DsWakeGate* gate) {
  pthread_mutex_lock(&gate->lock);
  gate->ready = false;
  gate->pending = false;
  pthread_mutex_unlock(&gate->lock);
}

typedef bool (*DsWakeEnqueue)(void*);

// Returns true only when a new event was successfully queued. A failed
// enqueue must not set pending; bounded normal polling is the fallback.
static inline bool ds_wake_gate_notify(DsWakeGate* gate, DsWakeEnqueue enqueue, void* arg) {
  bool pushed = false;
  pthread_mutex_lock(&gate->lock);
  if (gate->ready && !gate->pending && enqueue(arg)) {
    gate->pending = true;
    pushed = true;
  }
  pthread_mutex_unlock(&gate->lock);
  return pushed;
}

static inline void ds_wake_gate_consume(DsWakeGate* gate) {
  pthread_mutex_lock(&gate->lock);
  gate->pending = false;
  pthread_mutex_unlock(&gate->lock);
}
#endif
