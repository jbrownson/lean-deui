#define _POSIX_C_SOURCE 200809L
#include "wake_gate.h"
#include <stdatomic.h>
#include <assert.h>
#include <stdio.h>
#include <time.h>
#include <errno.h>

static DsWakeGate gate = DS_WAKE_GATE_INIT;
static pthread_mutex_t queue_lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t queue_cv = PTHREAD_COND_INITIALIZER;
static bool queued, allow = true;
static unsigned enqueued;
static atomic_uint published;

static bool enqueue(void* ignored) {
  (void)ignored;
  pthread_mutex_lock(&queue_lock);
  if (!allow) { pthread_mutex_unlock(&queue_lock); return false; }
  assert(!queued);
  queued = true;
  ++enqueued;
  pthread_cond_signal(&queue_cv);
  pthread_mutex_unlock(&queue_lock);
  return true;
}

static void consume(void) {
  pthread_mutex_lock(&queue_lock);
  assert(queued);
  queued = false;
  pthread_mutex_unlock(&queue_lock);
  ds_wake_gate_consume(&gate);
}

static void* publish(void* ignored) {
  (void)ignored;
  for (unsigned i=0; i<10000; ++i) {
    atomic_fetch_add_explicit(&published, 1, memory_order_release);
    ds_wake_gate_notify(&gate, enqueue, NULL);
  }
  return NULL;
}

int main(void) {
  assert(!ds_wake_gate_notify(&gate, enqueue, NULL));
  ds_wake_gate_open(&gate);
  assert(ds_wake_gate_notify(&gate, enqueue, NULL));
  for (unsigned i=0;i<1000;++i) assert(!ds_wake_gate_notify(&gate, enqueue, NULL));
  assert(enqueued==1);
  consume();
  allow=false;
  assert(!ds_wake_gate_notify(&gate,enqueue,NULL));
  allow=true;
  assert(ds_wake_gate_notify(&gate,enqueue,NULL));
  consume();
  assert(enqueued==2);
  ds_wake_gate_close(&gate);
  assert(!ds_wake_gate_notify(&gate,enqueue,NULL));
  ds_wake_gate_open(&gate);
  pthread_t threads[4];
  for (unsigned i=0;i<4;++i) assert(!pthread_create(&threads[i],NULL,publish,NULL));
  unsigned seen=0;
  while(seen<40000) {
    struct timespec end;
    clock_gettime(CLOCK_REALTIME,&end);
    end.tv_sec+=2;
    pthread_mutex_lock(&queue_lock);
    while(!queued) assert(pthread_cond_timedwait(&queue_cv,&queue_lock,&end)==0);
    pthread_mutex_unlock(&queue_lock);
    consume();
    // A publication that rides an already queued event occurs before
    // the consumer clears pending and reads its mailbox.
    seen=atomic_load_explicit(&published,memory_order_acquire);
  }
  for(unsigned i=0;i<4;++i) assert(!pthread_join(threads[i],NULL));
  // A last redundant wake can race the drain; close discards it and
  // forbids touching the event API after the owner begins teardown.
  ds_wake_gate_close(&gate);
  assert(!ds_wake_gate_notify(&gate,enqueue,NULL));
  printf("Wake gate: 40000 publications observed, %u queued events; closed/failed enqueue/coalesce/drain race PASS\n", enqueued);
  return 0;
}
