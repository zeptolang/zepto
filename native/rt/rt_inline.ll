;;%struct.Buf
%struct.Buf = type { ptr, i64, i64 }
;;%struct.ByIdScan
%struct.ByIdScan = type { [11 x ptr], [11 x i32], i32, i32 }
;;%struct.ColKey
%struct.ColKey = type { i64, i64 }
;;%struct.Ev
%struct.Ev = type { ptr, i64, i64, i64, i64, i32, i8 }
;;%struct.Holder
%struct.Holder = type { ptr, ptr, ptr, [104 x i8] }
;;%struct.Part
%struct.Part = type { i64, ptr, i64, i64, i32, i32, i32, i32, i8, ptr, ptr }
;;%struct.Peer %struct.Buf
%struct.Peer = type { i64, ptr, ptr, %struct.Buf, %struct.Buf, %struct.Buf, i64 }
;;%struct.Record
%struct.Record = type { i64, i64, i64, i64 }
;;%struct.SFields
%struct.SFields = type { i64, i64, ptr }
;;%struct.Str
%struct.Str = type { i64, ptr }
;;%struct.Words
%struct.Words = type { i64, i64, i64, i64, i64, i64, i8, i8, i64, [64 x i8], i64, [120 x i8], i64, [120 x i8] }
;;%struct.anon.3
%struct.anon.3 = type { ptr, i8, i8 }
;;@J
@J = external hidden global [8 x i8], align 8
;;@P
@P = external hidden global [1152 x i8], align 8
;;@add_days_
declare hidden ptr @add_days_(ptr, i64) nounwind
;;@address
declare hidden ptr @address(i64, ptr readonly) nounwind
;;@allOf
declare hidden i64 @allOf(ptr readonly) nofree norecurse nosync nounwind memory(read, inaccessiblemem: none)
;;@all_tables
@all_tables = external hidden global [8 x i8], align 8
;;@alloc_slow
declare hidden ptr @alloc_slow(i64, i32) nounwind
;;@anyOf
declare hidden i64 @anyOf(ptr readonly) nofree norecurse nosync nounwind memory(read, inaccessiblemem: none)
;;@append_file
declare hidden void @append_file(ptr, ptr) nounwind
;;@ar_base
@ar_base = external hidden global [8 x i8], align 8
;;@area
@area = external hidden global [8 x i8], align 8
;;@args_ @list_new @list_push @rec_args @rec_on @rt_argc @rt_argv @str_c
define available_externally hidden ptr @args_() #0 {
  %1 = load i64, ptr @rec_on, align 8
  %2 = icmp eq i64 %1, 2
  br i1 %2, label %3, label %5

3:                                                ; preds = %0
  %4 = call ptr @rec_args() nobuiltin nomerge nounwind
  br label %19

5:                                                ; preds = %0
  %6 = call ptr @list_new(i64 0, i64 8, i32 0) nobuiltin nomerge nounwind
  %7 = load i64, ptr @rt_argc, align 8
  %8 = icmp sgt i64 %7, 1
  br i1 %8, label %9, label %19

9:                                                ; preds = %9, %5
  %10 = phi i64 [ %16, %9 ], [ 1, %5 ]
  %11 = load ptr, ptr @rt_argv, align 8
  %12 = getelementptr inbounds ptr, ptr %11, i64 %10
  %13 = load ptr, ptr %12, align 8
  %14 = call ptr @str_c(ptr %13) nobuiltin nomerge nounwind
  %15 = ptrtoint ptr %14 to i64
  call void @list_push(ptr %6, i64 %15) nobuiltin nomerge nounwind
  %16 = add nuw nsw i64 %10, 1
  %17 = load i64, ptr @rt_argc, align 8
  %18 = icmp slt i64 %16, %17
  br i1 %18, label %9, label %19

19:                                               ; preds = %9, %5, %3
  %20 = phi ptr [ %4, %3 ], [ %6, %5 ], [ %6, %9 ]
  ret ptr %20
}
;;@assertFail
declare hidden void @assertFail(ptr readonly, ptr readonly, i64, ptr, ptr, i64) noreturn nounwind
;;@at
@at = external hidden global [8 x i8], align 8
;;@at_index @rt.33fbb9c42255 @rt_sprintf
define available_externally hidden ptr @at_index(i64 %0, ptr %1) #0 {
  %3 = call ptr (ptr, ...) @rt_sprintf(ptr nonnull @rt.33fbb9c42255, i64 %0, ptr %1) nobuiltin nomerge nounwind
  ret ptr %3
}
;;@badIndex @failf @rt.7b9b5237e255 @rt.e9b01d8adada
define available_externally hidden void @badIndex(i64 %0, i64 %1) noreturn #0 {
  %3 = icmp slt i64 %0, 0
  br i1 %3, label %4, label %5

4:                                                ; preds = %2
  call void (ptr, ...) @failf(ptr nonnull @rt.7b9b5237e255, i64 %0) nobuiltin nomerge noreturn
  unreachable

5:                                                ; preds = %2
  call void (ptr, ...) @failf(ptr nonnull @rt.e9b01d8adada, i64 %0, i64 %1) nobuiltin nomerge noreturn
  unreachable
}
;;@base64_decode_
declare hidden ptr @base64_decode_(ptr readonly, i64) nounwind
;;@base64_encode_
declare hidden ptr @base64_encode_(ptr readonly, i64) nounwind
;;@bells
@bells = external hidden global [1024 x i8], align 8
;;@best
declare hidden i64 @best(ptr readonly, i64, ptr) nounwind
;;@bestByKeys
declare hidden i64 @bestByKeys(ptr readonly, i64, ptr readonly) nounwind
;;@bestOr @best
define available_externally hidden i64 @bestOr(ptr readonly %0, i64 %1, ptr %2, i64 %3) #0 {
  %5 = load i64, ptr %0, align 8
  %6 = icmp eq i64 %5, 0
  br i1 %6, label %9, label %7

7:                                                ; preds = %4
  %8 = call i64 @best(ptr nonnull %0, i64 %1, ptr %2) nobuiltin nomerge
  br label %9

9:                                                ; preds = %7, %4
  %10 = phi i64 [ %8, %7 ], [ %3, %4 ]
  ret i64 %10
}
;;@bigAbs
declare hidden ptr @bigAbs(ptr) nounwind
;;@bigAdd
declare hidden ptr @bigAdd(ptr readonly, ptr readonly) nounwind
;;@bigAnd
declare hidden ptr @bigAnd(ptr readonly, ptr readonly) nounwind
;;@bigBase
declare hidden ptr @bigBase(ptr readonly, i64) nounwind
;;@bigDiv
declare hidden ptr @bigDiv(ptr, ptr) nounwind
;;@bigDivMod @bigDiv @bigMod @rt_alloc
define available_externally hidden ptr @bigDivMod(ptr %0, ptr %1) #0 {
  %3 = call ptr @rt_alloc(i64 16, i32 0) nobuiltin nomerge nounwind
  %4 = call ptr @bigDiv(ptr %0, ptr %1) nobuiltin nomerge nounwind
  %5 = ptrtoint ptr %4 to i64
  store i64 %5, ptr %3, align 8
  %6 = call ptr @bigMod(ptr %0, ptr %1) nobuiltin nomerge nounwind
  %7 = ptrtoint ptr %6 to i64
  %8 = getelementptr inbounds i8, ptr %3, i64 8
  store i64 %7, ptr %8, align 8
  ret ptr %3
}
;;@bigDiv_at
declare hidden ptr @bigDiv_at(ptr writeonly, ptr, ptr) nounwind
;;@bigGCD
declare hidden ptr @bigGCD(ptr, ptr) nounwind
;;@bigHash
declare hidden i64 @bigHash(ptr readonly) nofree norecurse nosync nounwind memory(argmem: read)
;;@bigLCM
declare hidden ptr @bigLCM(ptr, ptr) nounwind
;;@bigLit
declare hidden ptr @bigLit(ptr readonly) nounwind
;;@bigMod
declare hidden ptr @bigMod(ptr, ptr) nounwind
;;@bigMod_at
declare hidden ptr @bigMod_at(ptr writeonly, ptr, ptr) nounwind
;;@bigMul
declare hidden ptr @bigMul(ptr readonly, ptr readonly) nounwind
;;@bigMul_at
declare hidden ptr @bigMul_at(ptr writeonly, ptr, ptr) nounwind
;;@bigNeg
declare hidden ptr @bigNeg(ptr) nounwind
;;@bigNeg_at
declare hidden ptr @bigNeg_at(ptr writeonly, ptr) nounwind
;;@bigNot
declare hidden ptr @bigNot(ptr readonly) nounwind
;;@bigOf @rt_alloc
define available_externally hidden ptr @bigOf(i64 %0) #0 {
  %2 = icmp slt i64 %0, 0
  br i1 %2, label %3, label %6

3:                                                ; preds = %1
  %4 = sub i64 0, %0
  %5 = call ptr @rt_alloc(i64 24, i32 1) nobuiltin nomerge nounwind
  store i64 1, ptr %5, align 8
  br label %11

6:                                                ; preds = %1
  %7 = icmp ne i64 %0, 0
  %8 = zext i1 %7 to i64
  %9 = select i1 %7, i64 24, i64 16
  %10 = call ptr @rt_alloc(i64 %9, i32 1) nobuiltin nomerge nounwind
  store i64 %8, ptr %10, align 8
  br i1 %7, label %11, label %17

11:                                               ; preds = %6, %3
  %12 = phi ptr [ %5, %3 ], [ %10, %6 ]
  %13 = phi i64 [ 1, %3 ], [ 0, %6 ]
  %14 = phi i64 [ %4, %3 ], [ %0, %6 ]
  %15 = getelementptr inbounds i8, ptr %12, i64 8
  store i64 %13, ptr %15, align 8
  %16 = getelementptr inbounds i8, ptr %12, i64 16
  store i64 %14, ptr %16, align 8
  br label %17

17:                                               ; preds = %11, %6
  %18 = phi ptr [ %10, %6 ], [ %12, %11 ]
  ret ptr %18
}
;;@bigOf_at @bigOf @llvm.abs.i64
define available_externally hidden ptr @bigOf_at(ptr writeonly %0, i64 %1) #0 {
  %3 = icmp eq ptr %0, null
  br i1 %3, label %12, label %4

4:                                                ; preds = %2
  %5 = call i64 @llvm.abs.i64(i64 %1, i1 false)
  %6 = lshr i64 %1, 63
  %7 = icmp ne i64 %1, 0
  %8 = zext i1 %7 to i64
  store i64 %8, ptr %0, align 8
  %9 = getelementptr inbounds i8, ptr %0, i64 8
  store i64 %6, ptr %9, align 8
  %10 = getelementptr inbounds i8, ptr %0, i64 16
  store i64 %5, ptr %10, align 8
  %11 = getelementptr inbounds i8, ptr %0, i64 24
  store i64 0, ptr %11, align 8
  br label %14

12:                                               ; preds = %2
  %13 = call ptr @bigOf(i64 %1) nobuiltin nomerge nounwind
  br label %14

14:                                               ; preds = %12, %4
  %15 = phi ptr [ %0, %4 ], [ %13, %12 ]
  ret ptr %15
}
;;@bigOr
declare hidden ptr @bigOr(ptr readonly, ptr readonly) nounwind
;;@bigPow
declare hidden ptr @bigPow(ptr, ptr readonly) nounwind
;;@bigPowMod
declare hidden ptr @bigPowMod(ptr, ptr readonly, ptr) nounwind
;;@bigQuo
declare hidden ptr @bigQuo(ptr, ptr) nounwind
;;@bigRem
declare hidden ptr @bigRem(ptr, ptr) nounwind
;;@bigRoundTo
declare hidden ptr @bigRoundTo(ptr, i64) nounwind
;;@bigShl
declare hidden ptr @bigShl(ptr, i64) nounwind
;;@bigShr
declare hidden ptr @bigShr(ptr, i64) nounwind
;;@bigSign
define available_externally hidden i64 @bigSign(ptr readonly %0) nofree norecurse nosync  willreturn memory(argmem: read) #0 {
  %2 = load i64, ptr %0, align 8
  %3 = icmp eq i64 %2, 0
  br i1 %3, label %9, label %4

4:                                                ; preds = %1
  %5 = getelementptr inbounds i8, ptr %0, i64 8
  %6 = load i64, ptr %5, align 8
  %7 = icmp eq i64 %6, 0
  %8 = select i1 %7, i64 1, i64 -1
  br label %9

9:                                                ; preds = %4, %1
  %10 = phi i64 [ %8, %4 ], [ 0, %1 ]
  ret i64 %10
}
;;@bigSqrt
declare hidden ptr @bigSqrt(ptr) nounwind
;;@bigSub
declare hidden ptr @bigSub(ptr readonly, ptr readonly) nounwind
;;@bigText
declare hidden ptr @bigText(ptr, i64) nounwind
;;@bigToFloat
declare hidden double @bigToFloat(ptr readonly) nofree norecurse nosync nounwind memory(argmem: read)
;;@bigToInt @failc @rt.493c782e6982
define available_externally hidden i64 @bigToInt(ptr readonly %0) #0 {
  %2 = load i64, ptr %0, align 8
  switch i64 %2, label %15 [
    i64 0, label %16
    i64 1, label %3
  ]

3:                                                ; preds = %1
  %4 = getelementptr inbounds i8, ptr %0, i64 16
  %5 = load i64, ptr %4, align 8
  %6 = getelementptr inbounds i8, ptr %0, i64 8
  %7 = load i64, ptr %6, align 8
  %8 = icmp eq i64 %7, 0
  %9 = icmp sgt i64 %5, -1
  %10 = select i1 %8, i1 %9, i1 false
  br i1 %10, label %16, label %11

11:                                               ; preds = %3
  %12 = icmp ugt i64 %5, -9223372036854775808
  %13 = select i1 %8, i1 true, i1 %12
  %14 = sub i64 0, %5
  br i1 %13, label %15, label %16

15:                                               ; preds = %11, %1
  call void @failc(ptr nonnull @rt.493c782e6982) nobuiltin nomerge noreturn nounwind
  unreachable

16:                                               ; preds = %11, %3, %1
  %17 = phi i64 [ %14, %11 ], [ %2, %1 ], [ %5, %3 ]
  ret i64 %17
}
;;@bigXor
declare hidden ptr @bigXor(ptr readonly, ptr readonly) nounwind
;;@big_own
declare hidden ptr @big_own(ptr) nounwind
;;@big_ret
declare hidden ptr @big_ret(ptr, ptr, i64, ptr writeonly) nounwind
;;@bin
declare hidden ptr @bin(i64) nounwind
;;@boolInt
define available_externally hidden i64 @boolInt(i64 %0) nofree norecurse nosync  willreturn memory(none) #0 {
  %2 = icmp ne i64 %0, 0
  %3 = zext i1 %2 to i64
  ret i64 %3
}
;;@buf_add
declare hidden void @buf_add(ptr, ptr, i64) nounwind
;;@buf_c @buf_add
define available_externally hidden void @buf_c(ptr %0, ptr %1) #0 {
  br label %3

3:                                                ; preds = %3, %2
  %4 = phi i64 [ 0, %2 ], [ %8, %3 ]
  %5 = getelementptr inbounds i8, ptr %1, i64 %4
  %6 = load i8, ptr %5, align 1
  %7 = icmp eq i8 %6, 0
  %8 = add i64 %4, 1
  br i1 %7, label %9, label %3

9:                                                ; preds = %3
  call void @buf_add(ptr %0, ptr nonnull %1, i64 %4) nobuiltin nomerge
  ret void
}
;;@buf_done @rt.55be21a98b62 @rt_alloc
define available_externally hidden ptr @buf_done(ptr readonly %0) #0 {
  %2 = call ptr @rt_alloc(i64 16, i32 0) nobuiltin nomerge nounwind
  %3 = getelementptr inbounds i8, ptr %0, i64 8
  %4 = load i64, ptr %3, align 8
  store i64 %4, ptr %2, align 8
  %5 = load ptr, ptr %0, align 8
  %6 = icmp eq ptr %5, null
  %7 = select i1 %6, ptr @rt.55be21a98b62, ptr %5
  %8 = getelementptr inbounds i8, ptr %2, i64 8
  store ptr %7, ptr %8, align 8
  ret ptr %2
}
;;@buf_str @buf_add
define available_externally hidden void @buf_str(ptr %0, ptr readonly %1) #0 {
  %3 = getelementptr inbounds i8, ptr %1, i64 8
  %4 = load ptr, ptr %3, align 8
  %5 = load i64, ptr %1, align 8
  call void @buf_add(ptr %0, ptr %4, i64 %5) nobuiltin nomerge
  ret void
}
;;@bump
@bump = external hidden global [1856 x i8], align 8
;;@byid_all
declare hidden void @byid_all(ptr readonly, ptr) nounwind
;;@byid_check
declare hidden ptr @byid_check(ptr readonly, ptr, ptr) nofree nosync nounwind memory(readwrite, inaccessiblemem: none)
;;@byid_free
declare hidden void @byid_free(ptr, ptr readonly, i64, ptr readonly, ptr) nounwind
;;@byid_get
declare hidden ptr @byid_get(ptr readonly, i64) nofree norecurse nosync nounwind memory(read, inaccessiblemem: none)
;;@byid_next
declare hidden ptr @byid_next(ptr) nofree norecurse nosync nounwind memory(read, argmem: readwrite, inaccessiblemem: none)
;;@byid_place
declare hidden i1 @byid_place(ptr readonly, i64) nofree norecurse nosync nounwind memory(read, inaccessiblemem: none)
;;@byid_room
declare hidden void @byid_room(ptr, ptr, i64) nounwind
;;@byid_scan
declare hidden void @byid_scan(ptr, ptr readonly, i64) nofree norecurse nosync nounwind memory(read, argmem: readwrite, inaccessiblemem: none)
;;@byid_set
declare hidden void @byid_set(ptr, ptr, i64, ptr) nounwind
;;@byid_trim
declare hidden void @byid_trim(ptr, ptr, i64) nounwind
;;@byteAt @rt.bad_index_i64
define available_externally hidden i64 @byteAt(ptr readonly %0, i64 %1) #0 {
  %3 = load i64, ptr %0, align 8
  %4 = icmp ult i64 %1, %3
  br i1 %4, label %6, label %5, !prof !{!"branch_weights", i32 2000, i32 1}

5:                                                ; preds = %2
  call void @rt.bad_index_i64(i64 %1, i64 %3) nobuiltin nomerge cold
  unreachable

6:                                                ; preds = %2
  %7 = getelementptr inbounds i8, ptr %0, i64 8
  %8 = load ptr, ptr %7, align 8
  %9 = getelementptr inbounds i8, ptr %8, i64 %1
  %10 = load i8, ptr %9, align 1
  %11 = zext i8 %10 to i64
  ret i64 %11
}
;;@bytes_
declare hidden ptr @bytes_(ptr readonly) nounwind
;;@byval_add
declare hidden i32 @byval_add(ptr, ptr, i64, i64, ptr writeonly) nounwind
;;@byval_check
declare hidden ptr @byval_check(ptr readonly, ptr, ptr) nofree nosync nounwind memory(readwrite, inaccessiblemem: none)
;;@byval_cut
declare hidden i1 @byval_cut(ptr, ptr, i64, i64) nounwind
;;@byval_find %struct.SFields
declare hidden void @byval_find(ptr noalias writable writeonly sret(%struct.SFields) align 8, ptr readonly, i64) nofree norecurse nosync nounwind memory(read, argmem: readwrite, inaccessiblemem: none)
;;@byval_free
declare hidden void @byval_free(ptr, ptr, i64) nounwind
;;@byval_single @llvm.ctpop.i64
define available_externally hidden i1 @byval_single(ptr readonly %0) nofree nosync  memory(read, inaccessiblemem: none) #0 {
  %2 = icmp eq ptr %0, null
  br i1 %2, label %22, label %3

3:                                                ; preds = %1
  %4 = getelementptr inbounds i8, ptr %0, i64 16
  %5 = load i64, ptr %4, align 8
  %6 = icmp eq i64 %5, 0
  br i1 %6, label %7, label %22

7:                                                ; preds = %3
  %8 = getelementptr inbounds i8, ptr %0, i64 24
  %9 = load i64, ptr %8, align 8
  %10 = call i64 @llvm.ctpop.i64(i64 %9)
  %11 = getelementptr inbounds i8, ptr %0, i64 32
  %12 = icmp eq i64 %9, 0
  br i1 %12, label %22, label %13

13:                                               ; preds = %13, %7
  %14 = phi i64 [ %19, %13 ], [ 0, %7 ]
  %15 = getelementptr inbounds %union.anon, ptr %11, i64 %14
  %16 = load ptr, ptr %15, align 8
  %17 = call i1 @byval_single(ptr %16) nobuiltin nomerge
  %18 = xor i1 %17, true
  %19 = add nuw nsw i64 %14, 1
  %20 = icmp eq i64 %19, %10
  %21 = select i1 %18, i1 true, i1 %20
  br i1 %21, label %22, label %13

22:                                               ; preds = %13, %7, %3, %1
  %23 = phi i1 [ false, %3 ], [ true, %1 ], [ true, %7 ], [ %17, %13 ]
  ret i1 %23
}
;;@charCmp
declare hidden i64 @charCmp(i64, i64) nofree norecurse nosync nounwind willreturn memory(none)
;;@char_code
declare hidden i64 @char_code(i64) nounwind
;;@char_in
define available_externally hidden i64 @char_in(i64 %0, i64 %1, i64 %2, i64 %3) nofree norecurse nosync  willreturn memory(none) #0 {
  %5 = icmp ult i64 %0, 128
  br i1 %5, label %6, label %12

6:                                                ; preds = %4
  %7 = icmp ult i64 %0, 64
  %8 = select i1 %7, i64 %1, i64 %2
  %9 = and i64 %0, 63
  %10 = lshr i64 %8, %9
  %11 = and i64 %10, 1
  br label %15

12:                                               ; preds = %4
  %13 = icmp slt i64 %0, 0
  %14 = select i1 %13, i64 %3, i64 0
  br label %15

15:                                               ; preds = %12, %6
  %16 = phi i64 [ %11, %6 ], [ %14, %12 ]
  ret i64 %16
}
;;@char_ord
declare hidden i64 @char_ord(i64) nounwind
;;@char_str %struct.Str @char_str_long @rt_str_init_one @rt_str_tab
define available_externally hidden ptr @char_str(i64 %0) #0 {
  %2 = icmp ult i64 %0, 256
  br i1 %2, label %3, label %11

3:                                                ; preds = %1
  %4 = load i64, ptr @rt_str_tab, align 8
  %5 = icmp eq i64 %4, 0
  br i1 %5, label %6, label %9, !prof !{!"branch_weights", i32 1, i32 2000}

6:                                                ; preds = %3
  %7 = trunc i64 %0 to i8
  %8 = call ptr @rt_str_init_one(i8 zeroext %7) nobuiltin nomerge cold
  br label %13

9:                                                ; preds = %3
  %10 = getelementptr inbounds %struct.Str, ptr @rt_str_tab, i64 %0
  br label %13

11:                                               ; preds = %1
  %12 = call ptr @char_str_long(i64 %0) nobuiltin nomerge
  br label %13

13:                                               ; preds = %11, %9, %6
  %14 = phi ptr [ %12, %11 ], [ %8, %6 ], [ %10, %9 ]
  ret ptr %14
}
;;@char_str_long
declare hidden ptr @char_str_long(i64) nounwind
;;@charged
@charged = external hidden global [8 x i8], align 8
;;@check_password_
declare hidden i64 @check_password_(ptr, ptr) nounwind
;;@chr
declare hidden ptr @chr(i64) nounwind
;;@class_of
@class_of = external hidden global [1025 x i8], align 4
;;@clock_before
declare hidden void @clock_before() nounwind
;;@clock_done @least @most @words @worker_me
define available_externally hidden void @clock_done() nofree norecurse  willreturn memory(readwrite, inaccessiblemem: none) #0 {
  %1 = load i64, ptr @least, align 8
  %2 = icmp eq i64 %1, 9223372036854775807
  br i1 %2, label %9, label %3

3:                                                ; preds = %0
  store i64 9223372036854775807, ptr @least, align 8
  store i64 -9223372036854775808, ptr @most, align 8
  %4 = load i64, ptr @worker_me, align 8
  %5 = icmp eq i64 %4, 0
  br i1 %5, label %6, label %9

6:                                                ; preds = %3
  %7 = load ptr, ptr @words, align 8
  %8 = getelementptr inbounds i8, ptr %7, i64 128
  store atomic i64 9223372036854775807, ptr %8 release, align 128
  br label %9

9:                                                ; preds = %6, %3, %0
  ret void
}
;;@clock_latest
declare hidden i64 @clock_latest() nounwind
;;@clock_told
declare hidden void @clock_told(i64, i64) nounwind
;;@cmpBig
declare hidden i64 @cmpBig(ptr readonly, ptr readonly) nofree norecurse nosync nounwind memory(argmem: read)
;;@commit_back
declare hidden i1 @commit_back(i64, ptr readonly, ptr) nounwind
;;@commit_begin
declare hidden ptr @commit_begin(ptr writeonly) nounwind
;;@commit_drop
declare hidden i1 @commit_drop(ptr, i64) nounwind
;;@commit_part
declare hidden ptr @commit_part(ptr, i64, i64) nounwind
;;@commit_publish
declare hidden i1 @commit_publish(ptr) nounwind
;;@commit_sound
declare hidden i1 @commit_sound() nounwind
;;@commit_undo
declare hidden void @commit_undo() nounwind
;;@cookie_
declare hidden ptr @cookie_(ptr, ptr) nounwind
;;@copyWords @memcpy @rt_alloc
define available_externally hidden ptr @copyWords(ptr %0, i64 %1, i64 %2) #0 {
  %4 = trunc i64 %2 to i32
  %5 = call ptr @rt_alloc(i64 %1, i32 %4) nobuiltin nomerge nounwind
  %6 = call ptr @memcpy(ptr %5, ptr %0, i64 %1) nobuiltin nomerge nounwind
  ret ptr %5
}
;;@coro_cur
@coro_cur = external hidden global [8 x i8], align 8
;;@cpath @memcpy @rt_alloc
define available_externally hidden ptr @cpath(ptr readonly %0) #0 {
  %2 = load i64, ptr %0, align 8
  %3 = icmp sgt i64 %2, 0
  br i1 %3, label %4, label %15

4:                                                ; preds = %1
  %5 = getelementptr inbounds i8, ptr %0, i64 8
  %6 = load ptr, ptr %5, align 8
  br label %10

7:                                                ; preds = %10
  %8 = add nuw nsw i64 %11, 1
  %9 = icmp eq i64 %8, %2
  br i1 %9, label %15, label %10

10:                                               ; preds = %7, %4
  %11 = phi i64 [ 0, %4 ], [ %8, %7 ]
  %12 = getelementptr inbounds i8, ptr %6, i64 %11
  %13 = load i8, ptr %12, align 1
  %14 = icmp eq i8 %13, 0
  br i1 %14, label %22, label %7

15:                                               ; preds = %7, %1
  %16 = add i64 %2, 1
  %17 = call ptr @rt_alloc(i64 %16, i32 1) nobuiltin nomerge nounwind
  %18 = getelementptr inbounds i8, ptr %0, i64 8
  %19 = load ptr, ptr %18, align 8
  %20 = load i64, ptr %0, align 8
  %21 = call ptr @memcpy(ptr %17, ptr %19, i64 %20) nobuiltin nomerge nounwind
  br label %22

22:                                               ; preds = %15, %10
  %23 = phi ptr [ %17, %15 ], [ null, %10 ]
  ret ptr %23
}
;;@csv_rows_
declare hidden ptr @csv_rows_(ptr readonly) nounwind
;;@csv_text_
declare hidden ptr @csv_text_(ptr readonly) nounwind
;;@data_check
declare hidden void @data_check(ptr) nounwind
;;@data_close @journal @jproc_close @jproc_settle @sys_close @sys_fsync
define available_externally hidden void @data_close() #0 {
  %1 = load i8, ptr @journal, align 8
  %2 = trunc i8 %1 to i1
  br i1 %2, label %3, label %7

3:                                                ; preds = %0
  call void @jproc_settle() nobuiltin nomerge nounwind
  call void @jproc_close() nobuiltin nomerge nounwind
  store i8 0, ptr @journal, align 8
  %4 = load i64, ptr getelementptr inbounds (i8, ptr @journal, i64 8), align 8
  %5 = call i64 @sys_fsync(i64 %4) nobuiltin nomerge
  %6 = load i64, ptr getelementptr inbounds (i8, ptr @journal, i64 8), align 8
  call void @sys_close(i64 %6) nobuiltin nomerge nounwind
  br label %7

7:                                                ; preds = %3, %0
  ret void
}
;;@data_fd @journal @jproc_fd
define available_externally hidden i64 @data_fd() #0 {
  %1 = load i8, ptr @journal, align 8
  %2 = trunc i8 %1 to i1
  br i1 %2, label %3, label %5

3:                                                ; preds = %0
  %4 = call i64 @jproc_fd() nobuiltin nomerge nounwind
  br label %5

5:                                                ; preds = %3, %0
  %6 = phi i64 [ %4, %3 ], [ -1, %0 ]
  ret i64 %6
}
;;@data_fits
declare hidden void @data_fits() nounwind
;;@data_in_doubt @journal
define available_externally hidden i1 @data_in_doubt() nofree norecurse nosync  willreturn memory(read, argmem: none, inaccessiblemem: none) #0 {
  %1 = load i8, ptr getelementptr inbounds (i8, ptr @journal, i64 96), align 8
  %2 = trunc i8 %1 to i1
  ret i1 %2
}
;;@data_is_open
@data_is_open = external hidden global [1 x i8], align 1
;;@data_losses @journal
define available_externally hidden i64 @data_losses() nofree norecurse nosync  willreturn memory(read, argmem: none, inaccessiblemem: none) #0 {
  %1 = load i64, ptr getelementptr inbounds (i8, ptr @journal, i64 104), align 8
  ret i64 %1
}
;;@data_lost @journal
define available_externally hidden i1 @data_lost(i64 %0) nofree norecurse nosync  willreturn memory(read, argmem: none, inaccessiblemem: none) #0 {
  %2 = load i64, ptr getelementptr inbounds (i8, ptr @journal, i64 80), align 8
  %3 = icmp sgt i64 %0, %2
  %4 = load i64, ptr getelementptr inbounds (i8, ptr @journal, i64 88), align 8
  %5 = icmp sle i64 %0, %4
  %6 = select i1 %3, i1 %5, i1 false
  ret i1 %6
}
;;@data_news @jproc_news
define available_externally hidden void @data_news() #0 {
  call void @jproc_news() nobuiltin nomerge nounwind
  ret void
}
;;@data_not_mine @folders @journal @jproc_not_mine @nfolders @sys_close
define available_externally hidden void @data_not_mine() #0 {
  %1 = load i8, ptr @journal, align 8
  %2 = trunc i8 %1 to i1
  br i1 %2, label %3, label %16

3:                                                ; preds = %0
  call void @jproc_not_mine() nobuiltin nomerge nounwind
  %4 = load i64, ptr getelementptr inbounds (i8, ptr @journal, i64 8), align 8
  call void @sys_close(i64 %4) nobuiltin nomerge nounwind
  %5 = load i64, ptr @nfolders, align 8
  %6 = icmp eq i64 %5, 0
  br i1 %6, label %15, label %7

7:                                                ; preds = %7, %3
  %8 = phi i64 [ %13, %7 ], [ %5, %3 ]
  %9 = load ptr, ptr @folders, align 8
  %10 = add i64 %8, -1
  store i64 %10, ptr @nfolders, align 8
  %11 = getelementptr inbounds i64, ptr %9, i64 %10
  %12 = load i64, ptr %11, align 8
  call void @sys_close(i64 %12) nobuiltin nomerge nounwind
  %13 = load i64, ptr @nfolders, align 8
  %14 = icmp eq i64 %13, 0
  br i1 %14, label %15, label %7

15:                                               ; preds = %7, %3
  store i8 0, ptr @journal, align 8
  br label %16

16:                                               ; preds = %15, %0
  ret void
}
;;@data_open
declare hidden void @data_open(ptr) nounwind
;;@data_rest @journal @jproc_rest @jproc_turn
define available_externally hidden i1 @data_rest() #0 {
  %1 = load i8, ptr @journal, align 8
  %2 = trunc i8 %1 to i1
  call void @jproc_turn(i1 zeroext %2) nobuiltin nomerge nounwind
  %3 = call i1 @jproc_rest() nobuiltin nomerge nounwind
  ret i1 %3
}
;;@data_settle @jproc_settle
define available_externally hidden void @data_settle() #0 {
  call void @jproc_settle() nobuiltin nomerge nounwind
  ret void
}
;;@data_sync
declare hidden i64 @data_sync() nounwind
;;@data_wait
declare hidden i1 @data_wait(ptr writeonly) nounwind
;;@days_between_
declare hidden i64 @days_between_(ptr readonly, ptr readonly) nounwind
;;@dns_lookup
declare hidden i64 @dns_lookup(ptr, i64, ptr, ptr writeonly) nounwind
;;@enough
@enough = external hidden global [8 x i8], align 8
;;@enumerate
declare hidden ptr @enumerate(ptr readonly, i64) nounwind
;;@env_
declare hidden ptr @env_(ptr) nounwind
;;@env_add
declare hidden void @env_add(ptr, ptr, ptr) nounwind
;;@env_def
declare hidden ptr @env_def(ptr readonly, ptr) nounwind
;;@eqMap
declare hidden i64 @eqMap(ptr readonly, ptr readonly, ptr) nounwind
;;@eqSet
declare hidden i64 @eqSet(ptr readonly, ptr readonly) nofree nounwind memory(read)
;;@errno_darwin
@errno_darwin = external hidden constant [5350 x i8], align 1
;;@errno_linux
@errno_linux = external hidden constant [6700 x i8], align 1
;;@escapeHTML
declare hidden ptr @escapeHTML(ptr readonly) nounwind
;;@exit_
declare hidden void @exit_(i64) noreturn nounwind
;;@fail
declare hidden void @fail(ptr) noreturn nounwind
;;@failStatus @fail @rt_fail_has @rt_fail_status
define available_externally hidden void @failStatus(i64 %0, ptr %1) noreturn #0 {
  store i64 %0, ptr @rt_fail_status, align 8
  store i64 1, ptr @rt_fail_has, align 8
  call void @fail(ptr %1) nobuiltin nomerge noreturn nounwind
  unreachable
}
;;@failc @fail @str_c
define available_externally hidden void @failc(ptr %0) noreturn #0 {
  %2 = call ptr @str_c(ptr %0) nobuiltin nomerge nounwind
  call void @fail(ptr %2) nobuiltin nomerge noreturn
  unreachable
}
;;@failf
declare hidden void @failf(ptr readonly, ...) noreturn nounwind
;;@fake_fetch_
declare hidden void @fake_fetch_(ptr, ptr readonly, i64, ptr readonly, ptr) nounwind
;;@fakes
@fakes = external hidden global [8 x i8], align 8
;;@fdiv @failc @rt.143b04d3d0ad
define available_externally hidden double @fdiv(double %0, double %1) #0 {
  %3 = fcmp oeq double %1, 0.000000e+00
  br i1 %3, label %4, label %5

4:                                                ; preds = %2
  call void @failc(ptr nonnull @rt.143b04d3d0ad) nobuiltin nomerge noreturn
  unreachable

5:                                                ; preds = %2
  %6 = fdiv double %0, %1
  ret double %6
}
;;@fetch_
declare hidden ptr @fetch_(ptr, ptr, ptr, ptr, double, i64) nounwind
;;@fetch_now
declare hidden ptr @fetch_now(ptr, ptr, ptr readonly, ptr, double, i1 zeroext) nounwind
;;@ffloorDiv
declare hidden double @ffloorDiv(double, double) nounwind
;;@file_exists
declare hidden i64 @file_exists(ptr) nounwind
;;@flat_best @best
define available_externally hidden i64 @flat_best(ptr %0, i64 %1, ptr %2) #0 {
  %4 = call i64 @best(ptr %0, i64 %1, ptr %2) nobuiltin nomerge nounwind
  ret i64 %4
}
;;@flat_bestOr @best
define available_externally hidden i64 @flat_bestOr(ptr %0, i64 %1, ptr %2, i64 %3) #0 {
  %5 = load i64, ptr %0, align 8
  %6 = icmp eq i64 %5, 0
  br i1 %6, label %9, label %7

7:                                                ; preds = %4
  %8 = call i64 @best(ptr nonnull %0, i64 %1, ptr %2) nobuiltin nomerge nounwind
  br label %9

9:                                                ; preds = %7, %4
  %10 = phi i64 [ %8, %7 ], [ %3, %4 ]
  ret i64 %10
}
;;@flat_for @list_for
define available_externally hidden ptr @flat_for(i64 %0, i64 %1, i32 %2, i64 %3) #0 {
  %5 = call ptr @list_for(i64 %0, i64 %1, i32 %2, i64 %3) nobuiltin nomerge nounwind
  ret ptr %5
}
;;@flat_for_at
declare hidden ptr @flat_for_at(ptr returned, i64, i64, i32, i64) nounwind
;;@flat_get
declare hidden ptr @flat_get(ptr readonly, i64) nofree norecurse nosync nounwind memory(read, inaccessiblemem: none)
;;@flat_heapify
declare hidden void @flat_heapify(ptr readonly, ptr) nounwind
;;@flat_heappop
declare hidden ptr @flat_heappop(ptr, ptr) nounwind
;;@flat_heappop2
declare hidden ptr @flat_heappop2(ptr) nounwind
;;@flat_heappush
declare hidden void @flat_heappush(ptr, ptr, i64, i64, i64, i64) nounwind
;;@flat_heappush2
declare hidden void @flat_heappush2(ptr, i64, i64) nounwind
;;@flat_insert
declare hidden void @flat_insert(ptr, i64, i64, i64, i64, i64) nounwind
;;@flat_is @failf @rt.e4db0cc22bb0
define available_externally hidden void @flat_is(ptr readonly %0, i64 %1) #0 {
  %3 = getelementptr inbounds i8, ptr %0, i64 24
  %4 = load i32, ptr %3, align 8
  %5 = sext i32 %4 to i64
  %6 = icmp eq i64 %1, %5
  br i1 %6, label %8, label %7

7:                                                ; preds = %2
  call void (ptr, ...) @failf(ptr nonnull @rt.e4db0cc22bb0, i32 %4, i64 %1) nobuiltin nomerge noreturn nounwind
  unreachable

8:                                                ; preds = %2
  ret void
}
;;@flat_leave
declare hidden void @flat_leave(ptr) nounwind
;;@flat_new @list_new
define available_externally hidden ptr @flat_new(i64 %0, i64 %1, i32 %2) #0 {
  %4 = call ptr @list_new(i64 %0, i64 %1, i32 %2) nobuiltin nomerge nounwind
  ret ptr %4
}
;;@flat_new_at @list_new_far @llvm.memset.p0.i64
define available_externally hidden ptr @flat_new_at(ptr %0, i64 %1, i64 %2, i32 %3) #0 {
  %5 = mul i64 %2, %1
  %6 = icmp sgt i64 %5, 128
  br i1 %6, label %7, label %9, !prof !{!"branch_weights", i32 1, i32 2000}

7:                                                ; preds = %4
  %8 = call ptr @list_new_far(ptr %0, i64 %1, i64 %2, i32 %3) nobuiltin nomerge nounwind
  br label %20

9:                                                ; preds = %4
  store i64 %1, ptr %0, align 8
  %10 = trunc i64 %2 to i32
  %11 = getelementptr inbounds i8, ptr %0, i64 24
  store i32 %10, ptr %11, align 8
  %12 = getelementptr inbounds i8, ptr %0, i64 28
  store i32 %3, ptr %12, align 4
  %13 = getelementptr inbounds i8, ptr %0, i64 32
  %14 = getelementptr inbounds i8, ptr %0, i64 16
  store ptr %13, ptr %14, align 8
  %15 = icmp eq i64 %2, 16
  %16 = icmp eq i64 %2, 24
  %17 = select i1 %16, i64 5, i64 4
  %18 = select i1 %15, i64 8, i64 %17
  %19 = getelementptr inbounds i8, ptr %0, i64 8
  store i64 %18, ptr %19, align 8
  call void @llvm.memset.p0.i64(ptr nonnull align 8 dereferenceable(128) %13, i8 0, i64 128, i1 false)
  br label %20

20:                                               ; preds = %9, %7
  %21 = phi ptr [ %8, %7 ], [ %0, %9 ]
  ret ptr %21
}
;;@flat_place
define available_externally hidden i64 @flat_place(ptr readonly %0, i64 %1) nofree norecurse nosync  willreturn memory(argmem: read) #0 {
  %3 = getelementptr inbounds i8, ptr %0, i64 16
  %4 = load ptr, ptr %3, align 8
  %5 = ptrtoint ptr %4 to i64
  %6 = sub i64 %1, %5
  %7 = load i64, ptr %0, align 8
  %8 = getelementptr inbounds i8, ptr %0, i64 24
  %9 = load i32, ptr %8, align 8
  %10 = sext i32 %9 to i64
  %11 = mul i64 %7, %10
  %12 = icmp ult i64 %6, %11
  br i1 %12, label %13, label %15

13:                                               ; preds = %2
  %14 = udiv i64 %6, %10
  br label %15

15:                                               ; preds = %13, %2
  %16 = phi i64 [ %14, %13 ], [ -1, %2 ]
  ret i64 %16
}
;;@flat_pop @failc @rt.5787dadd138d
define available_externally hidden ptr @flat_pop(ptr %0, i64 %1) #0 {
  %3 = load i64, ptr %0, align 8
  %4 = add i64 %3, -1
  %5 = icmp slt i64 %4, 0
  br i1 %5, label %6, label %7, !prof !{!"branch_weights", i32 1, i32 2000}

6:                                                ; preds = %2
  call void @failc(ptr nonnull @rt.5787dadd138d) nobuiltin nomerge noreturn nounwind
  unreachable

7:                                                ; preds = %2
  store i64 %4, ptr %0, align 8
  %8 = getelementptr inbounds i8, ptr %0, i64 16
  %9 = load ptr, ptr %8, align 8
  %10 = mul i64 %4, %1
  %11 = getelementptr inbounds i8, ptr %9, i64 %10
  ret ptr %11
}
;;@flat_popAt
declare hidden ptr @flat_popAt(ptr, i64) nounwind
;;@flat_popFront
declare hidden ptr @flat_popFront(ptr, i64) nounwind
;;@flat_reverse
declare hidden void @flat_reverse(ptr readonly) nofree norecurse nosync nounwind memory(readwrite, inaccessiblemem: none)
;;@flat_room @flat_room_grow
define available_externally hidden ptr @flat_room(ptr %0, i64 %1) alwaysinline #0 {
  %3 = load i64, ptr %0, align 8
  %4 = getelementptr inbounds i8, ptr %0, i64 8
  %5 = load volatile i64, ptr %4, align 8
  %6 = icmp eq i64 %3, %5
  br i1 %6, label %7, label %8, !prof !{!"branch_weights", i32 1, i32 2000}

7:                                                ; preds = %2
  call void @flat_room_grow(ptr nonnull %0) nobuiltin nomerge
  br label %8

8:                                                ; preds = %7, %2
  %9 = add i64 %3, 1
  store i64 %9, ptr %0, align 8
  %10 = getelementptr inbounds i8, ptr %0, i64 16
  %11 = load ptr, ptr %10, align 8
  %12 = mul i64 %3, %1
  %13 = getelementptr inbounds i8, ptr %11, i64 %12
  ret ptr %13
}
;;@flat_room_grow
declare hidden void @flat_room_grow(ptr) nounwind
;;@flat_sort
declare hidden void @flat_sort(ptr, ptr, ptr, i64) nounwind
;;@flat_spoil
declare hidden void @flat_spoil(ptr, i64) nounwind
;;@floatToBig
declare hidden ptr @floatToBig(double) nounwind
;;@floatToInt @failf @rt.791fb9329f0c @showFloat
define available_externally hidden i64 @floatToInt(double %0) #0 {
  %2 = fcmp oge double %0, 0xC3E0000000000000
  %3 = fcmp olt double %0, 0x43E0000000000000
  %4 = and i1 %2, %3
  br i1 %4, label %7, label %5

5:                                                ; preds = %1
  %6 = call ptr @showFloat(double %0) nobuiltin nomerge nounwind
  call void (ptr, ...) @failf(ptr nonnull @rt.791fb9329f0c, ptr %6) nobuiltin nomerge noreturn
  unreachable

7:                                                ; preds = %1
  %8 = fptosi double %0 to i64
  ret i64 %8
}
;;@flushOut
declare hidden void @flushOut() nounwind
;;@fmod @failc @llvm.copysign.f64 @math_Floor @math_Mod @rt.143b04d3d0ad
define available_externally hidden double @fmod(double %0, double %1) #0 {
  %3 = fcmp oeq double %1, 0.000000e+00
  br i1 %3, label %4, label %5

4:                                                ; preds = %2
  call void @failc(ptr nonnull @rt.143b04d3d0ad) nobuiltin nomerge noreturn
  unreachable

5:                                                ; preds = %2
  %6 = call double @math_Mod(double %0, double %1) nobuiltin nomerge nounwind
  %7 = fsub double %0, %6
  %8 = fdiv double %7, %1
  %9 = fcmp une double %6, 0.000000e+00
  br i1 %9, label %10, label %17

10:                                               ; preds = %5
  %11 = fcmp olt double %1, 0.000000e+00
  %12 = fcmp uge double %6, 0.000000e+00
  %13 = xor i1 %11, %12
  br i1 %13, label %19, label %14

14:                                               ; preds = %10
  %15 = fadd double %1, %6
  %16 = fadd double %8, -1.000000e+00
  br label %19

17:                                               ; preds = %5
  %18 = call double @llvm.copysign.f64(double 0.000000e+00, double %1)
  br label %19

19:                                               ; preds = %17, %14, %10
  %20 = phi double [ %15, %14 ], [ %6, %10 ], [ %18, %17 ]
  %21 = phi double [ %16, %14 ], [ %8, %10 ], [ %8, %17 ]
  %22 = fcmp une double %21, 0.000000e+00
  br i1 %22, label %23, label %25

23:                                               ; preds = %19
  %24 = call double @math_Floor(double %21) nobuiltin nomerge nounwind
  br label %25

25:                                               ; preds = %23, %19
  ret double %20
}
;;@fmtBig
declare hidden ptr @fmtBig(ptr, ptr, i64, i64, i64) nounwind
;;@fmtFloat
declare hidden ptr @fmtFloat(double, ptr, i64, i64, i64) nounwind
;;@fmtInt
declare hidden ptr @fmtInt(i64, ptr, i64, i64, i64) nounwind
;;@fmtInt_at
declare hidden ptr @fmtInt_at(ptr, i64, ptr, i64, i64, i64) nounwind
;;@fmtStr
declare hidden ptr @fmtStr(ptr, ptr, i64, i64, i64) nounwind
;;@fmtStr_at
declare hidden ptr @fmtStr_at(ptr, ptr, ptr, i64, i64, i64) nounwind
;;@folder_of
declare hidden ptr @folder_of(ptr readonly) nounwind
;;@folders
@folders = external hidden global [8 x i8], align 8
;;@formatFloat
declare hidden ptr @formatFloat(double, i64, i64) nounwind
;;@fpow
declare hidden double @fpow(double, double) nounwind
;;@fsqrt @failc @llvm.sqrt.f64 @rt.bb0a056da19c
define available_externally hidden double @fsqrt(double %0) #0 {
  %2 = fcmp olt double %0, 0.000000e+00
  br i1 %2, label %3, label %4

3:                                                ; preds = %1
  call void @failc(ptr nonnull @rt.bb0a056da19c) nobuiltin nomerge noreturn
  unreachable

4:                                                ; preds = %1
  %5 = call double @llvm.sqrt.f64(double %0)
  ret double %5
}
;;@gc_debt
@gc_debt = external hidden global [8 x i8], align 8
;;@gc_ended
@gc_ended = external hidden global [8 x i8], align 8
;;@gc_stacks
@gc_stacks = external hidden global [8 x i8], align 8
;;@grow_add
declare hidden void @grow_add(ptr, ptr) nounwind
;;@grow_char
declare hidden void @grow_char(ptr, i64) nounwind
;;@grow_clear @grow_end
define available_externally hidden void @grow_clear(ptr %0) nofree norecurse nosync  willreturn memory(argmem: readwrite) #0 {
  %2 = getelementptr inbounds i8, ptr %0, i64 32
  %3 = load i64, ptr %2, align 8
  %4 = and i64 %3, 15
  %5 = icmp eq i64 %4, 0
  br i1 %5, label %8, label %6

6:                                                ; preds = %1
  call void @grow_end(ptr nonnull %0) nobuiltin nomerge
  %7 = load i64, ptr %2, align 8
  br label %8

8:                                                ; preds = %6, %1
  %9 = phi i64 [ %7, %6 ], [ %3, %1 ]
  %10 = getelementptr inbounds i8, ptr %0, i64 24
  %11 = load ptr, ptr %10, align 8
  store ptr %11, ptr %0, align 8
  %12 = and i64 %9, -16
  %13 = getelementptr inbounds i8, ptr %11, i64 %12
  %14 = getelementptr inbounds i8, ptr %0, i64 8
  store ptr %13, ptr %14, align 8
  %15 = getelementptr inbounds i8, ptr %0, i64 16
  store ptr null, ptr %15, align 8
  ret void
}
;;@grow_end
declare hidden void @grow_end(ptr) nofree norecurse nosync nounwind willreturn memory(argmem: readwrite)
;;@grow_int
declare hidden void @grow_int(ptr, i64) nounwind
;;@grow_len
define available_externally hidden i64 @grow_len(ptr readonly %0) nofree norecurse nosync  willreturn memory(read, inaccessiblemem: none) #0 {
  %2 = getelementptr inbounds i8, ptr %0, i64 16
  %3 = load ptr, ptr %2, align 8
  %4 = icmp eq ptr %3, null
  br i1 %4, label %7, label %5

5:                                                ; preds = %1
  %6 = load i64, ptr %3, align 8
  br label %14

7:                                                ; preds = %1
  %8 = load ptr, ptr %0, align 8
  %9 = getelementptr inbounds i8, ptr %0, i64 24
  %10 = load ptr, ptr %9, align 8
  %11 = ptrtoint ptr %8 to i64
  %12 = ptrtoint ptr %10 to i64
  %13 = sub i64 %11, %12
  br label %14

14:                                               ; preds = %7, %5
  %15 = phi i64 [ %6, %5 ], [ %13, %7 ]
  ret i64 %15
}
;;@grow_new
define available_externally hidden void @grow_new(ptr %0) nofree norecurse nosync  willreturn memory(argmem: write) #0 {
  %2 = getelementptr inbounds i8, ptr %0, i64 40
  store ptr %2, ptr %0, align 8
  %3 = getelementptr inbounds i8, ptr %0, i64 24
  store ptr %2, ptr %3, align 8
  %4 = getelementptr inbounds i8, ptr %0, i64 120
  %5 = getelementptr inbounds i8, ptr %0, i64 8
  store ptr %4, ptr %5, align 8
  %6 = getelementptr inbounds i8, ptr %0, i64 32
  store i64 80, ptr %6, align 8
  %7 = getelementptr inbounds i8, ptr %0, i64 16
  store ptr null, ptr %7, align 8
  ret void
}
;;@grow_parts
declare hidden void @grow_parts(ptr, ptr readonly, i64) nounwind
;;@grow_set @grow_end
define available_externally hidden void @grow_set(ptr %0, ptr %1) nofree norecurse nosync  willreturn memory(argmem: readwrite) #0 {
  %3 = getelementptr inbounds i8, ptr %0, i64 32
  %4 = load i64, ptr %3, align 8
  %5 = and i64 %4, 15
  %6 = icmp eq i64 %5, 0
  br i1 %6, label %8, label %7

7:                                                ; preds = %2
  call void @grow_end(ptr nonnull %0) nobuiltin nomerge
  br label %8

8:                                                ; preds = %7, %2
  %9 = getelementptr inbounds i8, ptr %0, i64 24
  %10 = load ptr, ptr %9, align 8
  %11 = getelementptr inbounds i8, ptr %0, i64 8
  store ptr %10, ptr %11, align 8
  store ptr %10, ptr %0, align 8
  %12 = getelementptr inbounds i8, ptr %0, i64 16
  store ptr %1, ptr %12, align 8
  %13 = load i64, ptr %1, align 8
  %14 = icmp sgt i64 %13, 255
  br i1 %14, label %15, label %18

15:                                               ; preds = %8
  %16 = load i64, ptr %3, align 8
  %17 = or i64 %16, 2
  store i64 %17, ptr %3, align 8
  br label %18

18:                                               ; preds = %15, %8
  ret void
}
;;@grow_text
declare hidden ptr @grow_text(ptr) nounwind
;;@grow_word
declare hidden void @grow_word(ptr, i64, i64) nounwind
;;@hash_of @rt_hash
define available_externally hidden i64 @hash_of(ptr %0, i64 %1) #0 {
  %3 = load i64, ptr %0, align 8
  %4 = icmp eq i64 %3, 10
  br i1 %4, label %5, label %19

5:                                                ; preds = %16, %2
  %6 = phi i64 [ %17, %16 ], [ %1, %2 ]
  %7 = phi ptr [ %11, %16 ], [ %0, %2 ]
  %8 = icmp eq i64 %6, 0
  br i1 %8, label %23, label %9

9:                                                ; preds = %5
  %10 = getelementptr inbounds i8, ptr %7, i64 16
  %11 = load ptr, ptr %10, align 8
  %12 = load i64, ptr %11, align 8
  switch i64 %12, label %16 [
    i64 1, label %13
    i64 2, label %13
    i64 3, label %13
    i64 10, label %13
  ]

13:                                               ; preds = %9, %9, %9, %9
  %14 = inttoptr i64 %6 to ptr
  %15 = load i64, ptr %14, align 8
  br label %16

16:                                               ; preds = %13, %9
  %17 = phi i64 [ %15, %13 ], [ %6, %9 ]
  %18 = icmp eq i64 %12, 10
  br i1 %18, label %5, label %19

19:                                               ; preds = %16, %2
  %20 = phi ptr [ %0, %2 ], [ %11, %16 ]
  %21 = phi i64 [ %1, %2 ], [ %17, %16 ]
  %22 = call i64 @rt_hash(ptr nonnull %20, i64 %21) nobuiltin nomerge nounwind
  br label %23

23:                                               ; preds = %19, %5
  %24 = phi i64 [ %22, %19 ], [ -7046029254386353131, %5 ]
  ret i64 %24
}
;;@hash_password_
declare hidden ptr @hash_password_(ptr) nounwind
;;@hash_seed @make_seed @seed
define available_externally hidden void @hash_seed() #0 {
  %1 = load i64, ptr getelementptr inbounds (i8, ptr @seed, i64 8), align 8
  %2 = icmp eq i64 %1, 0
  br i1 %2, label %3, label %4

3:                                                ; preds = %0
  call void @make_seed() nobuiltin nomerge
  br label %4

4:                                                ; preds = %3, %0
  ret void
}
;;@head
@head = external hidden global [8 x i8], align 8
;;@heapify
declare hidden void @heapify(ptr, ptr) nounwind
;;@heappop
declare hidden i64 @heappop(ptr, ptr) nounwind
;;@heappush
declare hidden void @heappush(ptr, i64, ptr) nounwind
;;@hex
declare hidden ptr @hex(i64) nounwind
;;@iDivMod @idiv @imod @rt_alloc
define available_externally hidden ptr @iDivMod(i64 %0, i64 %1) #0 {
  %3 = call ptr @rt_alloc(i64 16, i32 1) nobuiltin nomerge nounwind
  %4 = call i64 @idiv(i64 %0, i64 %1) nobuiltin nomerge nounwind
  store i64 %4, ptr %3, align 8
  %5 = call i64 @imod(i64 %0, i64 %1) nobuiltin nomerge nounwind
  %6 = getelementptr inbounds i8, ptr %3, i64 8
  store i64 %5, ptr %6, align 8
  ret ptr %3
}
;;@iGCD @overflow
define available_externally hidden i64 @iGCD(i64 %0, i64 %1) #0 {
  br label %3

3:                                                ; preds = %6, %2
  %4 = phi i64 [ %1, %2 ], [ %7, %6 ]
  %5 = phi i64 [ %0, %2 ], [ %4, %6 ]
  switch i64 %4, label %8 [
    i64 0, label %10
    i64 -1, label %6
  ]

6:                                                ; preds = %8, %3
  %7 = phi i64 [ %9, %8 ], [ 0, %3 ]
  br label %3

8:                                                ; preds = %3
  %9 = srem i64 %5, %4
  br label %6

10:                                               ; preds = %3
  %11 = icmp slt i64 %5, 0
  br i1 %11, label %12, label %17

12:                                               ; preds = %10
  %13 = icmp eq i64 %5, -9223372036854775808
  br i1 %13, label %14, label %15

14:                                               ; preds = %12
  call void @overflow() nobuiltin nomerge noreturn
  unreachable

15:                                               ; preds = %12
  %16 = sub nsw i64 0, %5
  br label %17

17:                                               ; preds = %15, %10
  %18 = phi i64 [ %16, %15 ], [ %5, %10 ]
  ret i64 %18
}
;;@iLCM
declare hidden i64 @iLCM(i64, i64) nounwind
;;@iQuo @failc @overflow @rt.143b04d3d0ad
define available_externally hidden i64 @iQuo(i64 %0, i64 %1) #0 {
  %3 = icmp eq i64 %0, -9223372036854775808
  %4 = icmp eq i64 %1, -1
  %5 = and i1 %3, %4
  br i1 %5, label %6, label %7

6:                                                ; preds = %2
  call void @overflow() nobuiltin nomerge noreturn
  unreachable

7:                                                ; preds = %2
  %8 = icmp eq i64 %1, 0
  br i1 %8, label %9, label %10

9:                                                ; preds = %7
  call void @failc(ptr nonnull @rt.143b04d3d0ad) nobuiltin nomerge noreturn
  unreachable

10:                                               ; preds = %7
  %11 = sdiv i64 %0, %1
  ret i64 %11
}
;;@iRem @failc @rt.143b04d3d0ad
define available_externally hidden i64 @iRem(i64 %0, i64 %1) #0 {
  switch i64 %1, label %4 [
    i64 0, label %3
    i64 -1, label %6
  ]

3:                                                ; preds = %2
  call void @failc(ptr nonnull @rt.143b04d3d0ad) nobuiltin nomerge noreturn
  unreachable

4:                                                ; preds = %2
  %5 = srem i64 %0, %1
  br label %6

6:                                                ; preds = %4, %2
  %7 = phi i64 [ %5, %4 ], [ 0, %2 ]
  ret i64 %7
}
;;@iabs @overflow
define available_externally hidden i64 @iabs(i64 %0) #0 {
  %2 = icmp slt i64 %0, 0
  br i1 %2, label %3, label %8

3:                                                ; preds = %1
  %4 = icmp eq i64 %0, -9223372036854775808
  br i1 %4, label %5, label %6

5:                                                ; preds = %3
  call void @overflow() nobuiltin nomerge noreturn
  unreachable

6:                                                ; preds = %3
  %7 = sub nsw i64 0, %0
  br label %8

8:                                                ; preds = %6, %1
  %9 = phi i64 [ %7, %6 ], [ %0, %1 ]
  ret i64 %9
}
;;@iadd @llvm.sadd.with.overflow.i64 @overflow
define available_externally hidden i64 @iadd(i64 %0, i64 %1) #0 {
  %3 = call { i64, i1 } @llvm.sadd.with.overflow.i64(i64 %0, i64 %1)
  %4 = extractvalue { i64, i1 } %3, 1
  br i1 %4, label %5, label %6

5:                                                ; preds = %2
  call void @overflow() nobuiltin nomerge noreturn
  unreachable

6:                                                ; preds = %2
  %7 = extractvalue { i64, i1 } %3, 0
  ret i64 %7
}
;;@idiv @iQuo
define available_externally hidden i64 @idiv(i64 %0, i64 %1) #0 {
  %3 = icmp sgt i64 %0, -1
  %4 = icmp sgt i64 %1, 0
  %5 = and i1 %3, %4
  br i1 %5, label %6, label %8, !prof !{!"branch_weights", i32 2000, i32 1}

6:                                                ; preds = %2
  %7 = udiv i64 %0, %1
  br label %19

8:                                                ; preds = %2
  %9 = call i64 @iQuo(i64 %0, i64 %1) nobuiltin nomerge
  %10 = icmp eq i64 %1, -1
  br i1 %10, label %19, label %11

11:                                               ; preds = %8
  %12 = srem i64 %0, %1
  %13 = icmp ne i64 %12, 0
  %14 = xor i64 %1, %0
  %15 = icmp slt i64 %14, 0
  %16 = and i1 %15, %13
  %17 = sext i1 %16 to i64
  %18 = add i64 %9, %17
  br label %19

19:                                               ; preds = %11, %8, %6
  %20 = phi i64 [ %7, %6 ], [ %18, %11 ], [ %9, %8 ]
  ret i64 %20
}
;;@ids_after
declare hidden ptr @ids_after(ptr, i64, i1 zeroext) nounwind
;;@ids_all
declare hidden void @ids_all(ptr, i64, ptr) nounwind
;;@ids_free
declare hidden void @ids_free(ptr) nounwind
;;@ids_place
declare hidden i1 @ids_place(ptr, i64) nounwind
;;@ids_room
declare hidden i1 @ids_room(ptr, i64) nounwind
;;@ids_set
declare hidden void @ids_set(ptr, i64, ptr) nounwind
;;@ids_trim
declare hidden void @ids_trim(ptr, i64) nounwind
;;@imod @failc @rt.143b04d3d0ad
define available_externally hidden i64 @imod(i64 %0, i64 %1) #0 {
  %3 = icmp sgt i64 %0, -1
  %4 = icmp sgt i64 %1, 0
  %5 = and i1 %3, %4
  br i1 %5, label %6, label %8, !prof !{!"branch_weights", i32 2000, i32 1}

6:                                                ; preds = %2
  %7 = urem i64 %0, %1
  br label %18

8:                                                ; preds = %2
  switch i64 %1, label %10 [
    i64 0, label %9
    i64 -1, label %18
  ]

9:                                                ; preds = %8
  call void @failc(ptr nonnull @rt.143b04d3d0ad) nobuiltin nomerge noreturn
  unreachable

10:                                               ; preds = %8
  %11 = srem i64 %0, %1
  %12 = icmp eq i64 %11, 0
  br i1 %12, label %18, label %13

13:                                               ; preds = %10
  %14 = xor i64 %11, %1
  %15 = icmp slt i64 %14, 0
  %16 = select i1 %15, i64 %1, i64 0
  %17 = add i64 %16, %11
  br label %18

18:                                               ; preds = %13, %10, %8, %6
  %19 = phi i64 [ %7, %6 ], [ 0, %10 ], [ %17, %13 ], [ 0, %8 ]
  ret i64 %19
}
;;@imul @llvm.smul.with.overflow.i64 @overflow
define available_externally hidden i64 @imul(i64 %0, i64 %1) #0 {
  %3 = call { i64, i1 } @llvm.smul.with.overflow.i64(i64 %0, i64 %1)
  %4 = extractvalue { i64, i1 } %3, 1
  br i1 %4, label %5, label %6

5:                                                ; preds = %2
  call void @overflow() nobuiltin nomerge noreturn
  unreachable

6:                                                ; preds = %2
  %7 = extractvalue { i64, i1 } %3, 0
  ret i64 %7
}
;;@in_commit
@in_commit = external hidden global [1 x i8], align 1
;;@in_test
@in_test = external hidden global [1 x i8], align 1
;;@index_add
declare hidden i1 @index_add(ptr, i64, ptr) nounwind
;;@index_add_in
declare hidden i1 @index_add_in(ptr, ptr, i64, ptr readonly) nounwind
;;@index_cut
declare hidden void @index_cut(ptr, i64, ptr) nounwind
;;@index_cut_in
declare hidden void @index_cut_in(ptr, ptr, i64, ptr readonly) nounwind
;;@index_free
declare hidden void @index_free(ptr) nounwind
;;@index_new
declare hidden ptr @index_new(ptr, i64, ptr) nounwind
;;@index_rows
declare hidden void @index_rows(ptr, i64, ptr) nounwind
;;@index_single @byval_single @view_on
define available_externally hidden i1 @index_single(ptr readonly %0, i64 %1) #0 {
  %3 = load i8, ptr @view_on, align 1
  %4 = trunc i8 %3 to i1
  br i1 %4, label %5, label %9

5:                                                ; preds = %2
  %6 = getelementptr inbounds i8, ptr %0, i64 24
  %7 = load ptr, ptr %6, align 8
  %8 = call i1 @byval_single(ptr %7) nobuiltin nomerge nounwind
  br label %13

9:                                                ; preds = %2
  %10 = getelementptr inbounds i8, ptr %0, i64 32
  %11 = load i64, ptr %10, align 8
  %12 = icmp eq i64 %11, %1
  br label %13

13:                                               ; preds = %9, %5
  %14 = phi i1 [ %8, %5 ], [ %12, %9 ]
  ret i1 %14
}
;;@ineg @overflow
define available_externally hidden i64 @ineg(i64 %0) #0 {
  %2 = icmp eq i64 %0, -9223372036854775808
  br i1 %2, label %3, label %4

3:                                                ; preds = %1
  call void @overflow() nobuiltin nomerge noreturn
  unreachable

4:                                                ; preds = %1
  %5 = sub nsw i64 0, %0
  ret i64 %5
}
;;@input_
declare hidden ptr @input_() nounwind
;;@intBase
declare hidden i64 @intBase(ptr, i64) nounwind
;;@io_calls
@io_calls = external hidden global [8 x i8], align 8
;;@ipow
declare hidden i64 @ipow(i64, i64) nounwind
;;@ipowMod
declare hidden i64 @ipowMod(i64, i64, i64) nounwind
;;@is_dir
declare hidden i64 @is_dir(ptr) nounwind
;;@ishl @failc @overflow @rt.ed39e90f6c10
define available_externally hidden i64 @ishl(i64 %0, i64 %1) #0 {
  %3 = icmp slt i64 %1, 0
  br i1 %3, label %4, label %5

4:                                                ; preds = %2
  call void @failc(ptr nonnull @rt.ed39e90f6c10) nobuiltin nomerge noreturn
  unreachable

5:                                                ; preds = %2
  %6 = icmp eq i64 %0, 0
  br i1 %6, label %14, label %7

7:                                                ; preds = %5
  %8 = icmp ugt i64 %1, 63
  br i1 %8, label %13, label %9

9:                                                ; preds = %7
  %10 = shl i64 %0, %1
  %11 = ashr exact i64 %10, %1
  %12 = icmp eq i64 %11, %0
  br i1 %12, label %14, label %13

13:                                               ; preds = %9, %7
  call void @overflow() nobuiltin nomerge noreturn
  unreachable

14:                                               ; preds = %9, %5
  %15 = phi i64 [ 0, %5 ], [ %10, %9 ]
  ret i64 %15
}
;;@ishr @failc @llvm.umin.i64 @rt.ed39e90f6c10
define available_externally hidden i64 @ishr(i64 %0, i64 %1) #0 {
  %3 = icmp slt i64 %1, 0
  br i1 %3, label %4, label %5

4:                                                ; preds = %2
  call void @failc(ptr nonnull @rt.ed39e90f6c10) nobuiltin nomerge noreturn
  unreachable

5:                                                ; preds = %2
  %6 = call i64 @llvm.umin.i64(i64 %1, i64 63)
  %7 = ashr i64 %0, %6
  ret i64 %7
}
;;@iso_time_
declare hidden ptr @iso_time_(i64) nounwind
;;@isqrt @failc @llvm.sqrt.f64 @rt.1a83bad481e1
define available_externally hidden i64 @isqrt(i64 %0) #0 {
  %2 = icmp slt i64 %0, 0
  br i1 %2, label %3, label %4

3:                                                ; preds = %1
  call void @failc(ptr nonnull @rt.1a83bad481e1) nobuiltin nomerge noreturn
  unreachable

4:                                                ; preds = %1
  %5 = uitofp i64 %0 to double
  %6 = call double @llvm.sqrt.f64(double %5)
  %7 = fptosi double %6 to i64
  br label %8

8:                                                ; preds = %8, %4
  %9 = phi i64 [ %7, %4 ], [ %14, %8 ]
  %10 = icmp sgt i64 %9, 3037000499
  %11 = mul i64 %9, %9
  %12 = icmp sgt i64 %11, %0
  %13 = or i1 %10, %12
  %14 = add i64 %9, -1
  br i1 %13, label %8, label %15

15:                                               ; preds = %18, %8
  %16 = phi i64 [ %19, %18 ], [ %9, %8 ]
  %17 = icmp eq i64 %16, 3037000499
  br i1 %17, label %22, label %18

18:                                               ; preds = %15
  %19 = add nsw i64 %16, 1
  %20 = mul i64 %19, %19
  %21 = icmp sgt i64 %20, %0
  br i1 %21, label %22, label %15

22:                                               ; preds = %18, %15
  ret i64 %16
}
;;@isub @llvm.ssub.with.overflow.i64 @overflow
define available_externally hidden i64 @isub(i64 %0, i64 %1) #0 {
  %3 = call { i64, i1 } @llvm.ssub.with.overflow.i64(i64 %0, i64 %1)
  %4 = extractvalue { i64, i1 } %3, 1
  br i1 %4, label %5, label %6

5:                                                ; preds = %2
  call void @overflow() nobuiltin nomerge noreturn
  unreachable

6:                                                ; preds = %2
  %7 = extractvalue { i64, i1 } %3, 0
  ret i64 %7
}
;;@joinHtml
declare hidden ptr @joinHtml(ptr readonly) nounwind
;;@journal
@journal = external hidden global [152 x i8], align 8
;;@journal_compact
declare hidden void @journal_compact() nounwind
;;@journal_end @buf_c @rt.7e3f9833c904
define available_externally hidden void @journal_end(ptr %0) #0 {
  call void @buf_c(ptr %0, ptr nonnull @rt.7e3f9833c904) nobuiltin nomerge nounwind
  ret void
}
;;@journal_init @program
define available_externally hidden void @journal_init(ptr %0) nofree norecurse nosync  willreturn memory(write, argmem: none, inaccessiblemem: none) #0 {
  store ptr %0, ptr @program, align 8
  ret void
}
;;@journal_kill
define available_externally hidden void @journal_kill(ptr readnone %0) nofree norecurse nosync  willreturn memory(none) #0 {
  ret void
}
;;@journal_last @journal
define available_externally hidden i64 @journal_last() nofree norecurse nosync  willreturn memory(read, argmem: none, inaccessiblemem: none) #0 {
  %1 = load i64, ptr getelementptr inbounds (i8, ptr @journal, i64 56), align 8
  ret i64 %1
}
;;@journal_open @journal
define available_externally hidden i1 @journal_open() nofree norecurse nosync  willreturn memory(read, argmem: none, inaccessiblemem: none) #0 {
  %1 = load i8, ptr @journal, align 8
  %2 = trunc i8 %1 to i1
  ret i1 %2
}
;;@journal_peek @journal
define available_externally hidden void @journal_peek(ptr writeonly %0, ptr writeonly %1, ptr writeonly %2) nofree norecurse nosync  willreturn memory(readwrite, argmem: write, inaccessiblemem: none) #0 {
  %4 = load i64, ptr getelementptr inbounds (i8, ptr @journal, i64 40), align 8
  %5 = load i64, ptr getelementptr inbounds (i8, ptr @journal, i64 32), align 8
  %6 = sub i64 %5, %4
  store i64 %6, ptr getelementptr inbounds (i8, ptr @journal, i64 32), align 8
  store i64 0, ptr getelementptr inbounds (i8, ptr @journal, i64 40), align 8
  %7 = load i8, ptr @journal, align 8
  %8 = trunc i8 %7 to i1
  %9 = load ptr, ptr getelementptr inbounds (i8, ptr @journal, i64 16), align 8
  %10 = select i1 %8, ptr %9, ptr null
  store ptr %10, ptr %0, align 8
  %11 = load i64, ptr getelementptr inbounds (i8, ptr @journal, i64 24), align 8
  store i64 %11, ptr %1, align 8
  store ptr getelementptr inbounds (i8, ptr @journal, i64 32), ptr %2, align 8
  ret void
}
;;@journal_read
declare hidden ptr @journal_read(ptr, i64, ptr readonly, ptr, ptr) nounwind
;;@journal_refuse
declare hidden void @journal_refuse(ptr) noreturn nounwind
;;@journal_refuse_damaged @journal_refuse @rt.b7059f0dc13f @rt_sprintf
define available_externally hidden void @journal_refuse_damaged(ptr %0, ptr %1, ptr %2) noreturn #0 {
  %4 = call ptr (ptr, ...) @rt_sprintf(ptr nonnull @rt.b7059f0dc13f, ptr %0, ptr %2, ptr %1) nobuiltin nomerge nounwind
  call void @journal_refuse(ptr %4) nobuiltin nomerge noreturn
  unreachable
}
;;@journal_row @buf_c @buf_str @json_add_at @json_add_str @rt.1b328fb526d9 @rt.31957e4d0573 @rt.36d1d06ffd68 @rt.550af451d753 @rt.c03c21f03464 @rt_sprintf
define available_externally hidden void @journal_row(ptr %0, ptr readonly %1, i64 %2, ptr %3) #0 {
  %5 = getelementptr inbounds i8, ptr %0, i64 8
  %6 = load i64, ptr %5, align 8
  %7 = icmp eq i64 %6, 0
  %8 = select i1 %7, ptr @rt.1b328fb526d9, ptr @rt.c03c21f03464
  call void @buf_c(ptr %0, ptr nonnull %8) nobuiltin nomerge nounwind
  %9 = getelementptr inbounds i8, ptr %1, i64 8
  %10 = load ptr, ptr %9, align 8
  call void @json_add_str(ptr %0, ptr %10) nobuiltin nomerge nounwind
  call void @buf_c(ptr %0, ptr nonnull @rt.31957e4d0573) nobuiltin nomerge nounwind
  %11 = icmp eq ptr %3, null
  br i1 %11, label %16, label %12

12:                                               ; preds = %4
  %13 = getelementptr inbounds i8, ptr %1, i64 32
  %14 = load ptr, ptr %13, align 8
  %15 = ptrtoint ptr %3 to i64
  call void @json_add_at(ptr nonnull %0, ptr %14, i64 %15, i64 2) nobuiltin nomerge nounwind
  br label %18

16:                                               ; preds = %4
  %17 = call ptr (ptr, ...) @rt_sprintf(ptr nonnull @rt.550af451d753, i64 %2) nobuiltin nomerge nounwind
  call void @buf_str(ptr nonnull %0, ptr %17) nobuiltin nomerge nounwind
  br label %18

18:                                               ; preds = %16, %12
  call void @buf_c(ptr nonnull %0, ptr nonnull @rt.36d1d06ffd68) nobuiltin nomerge nounwind
  ret void
}
;;@journal_skip @journal
define available_externally hidden i64 @journal_skip() nofree norecurse nosync  willreturn memory(readwrite, argmem: none, inaccessiblemem: none) #0 {
  %1 = load i64, ptr getelementptr inbounds (i8, ptr @journal, i64 56), align 8
  %2 = add i64 %1, 1
  store i64 %2, ptr getelementptr inbounds (i8, ptr @journal, i64 56), align 8
  ret i64 %2
}
;;@journal_sync_fd @sys_fsync
define available_externally hidden i64 @journal_sync_fd(i64 %0) #0 {
  %2 = call i64 @sys_fsync(i64 %0) nobuiltin nomerge
  ret i64 %2
}
;;@journal_take
declare hidden ptr @journal_take(ptr, i64) nounwind
;;@journal_warn_edited
declare hidden void @journal_warn_edited(ptr readonly) nounwind
;;@journal_why @journal
define available_externally hidden ptr @journal_why() nofree norecurse nosync  willreturn memory(read, argmem: none, inaccessiblemem: none) #0 {
  %1 = load ptr, ptr getelementptr inbounds (i8, ptr @journal, i64 112), align 8
  ret ptr %1
}
;;@journal_write
declare hidden i64 @journal_write(ptr readonly) nounwind
;;@jproc_close
declare hidden void @jproc_close() nounwind
;;@jproc_cut @P
define available_externally hidden void @jproc_cut(i64 %0) nofree norecurse nosync  willreturn memory(write, argmem: none, inaccessiblemem: none) #0 {
  store i64 %0, ptr getelementptr inbounds (i8, ptr @P, i64 48), align 8
  ret void
}
;;@jproc_done
declare hidden i64 @jproc_done(ptr writeonly, ptr writeonly, ptr writeonly) nofree norecurse nounwind memory(readwrite, inaccessiblemem: none)
;;@jproc_ends @J
define available_externally hidden void @jproc_ends(i64 %0, i64 %1) nofree norecurse  willreturn memory(readwrite, inaccessiblemem: none) #0 {
  %3 = load ptr, ptr @J, align 8
  %4 = icmp eq ptr %3, null
  br i1 %4, label %8, label %5

5:                                                ; preds = %2
  %6 = getelementptr inbounds i8, ptr %3, i64 392
  %7 = getelementptr inbounds i64, ptr %6, i64 %0
  store atomic i64 %1, ptr %7 release, align 8
  br label %8

8:                                                ; preds = %5, %2
  ret void
}
;;@jproc_fd @P
define available_externally hidden i64 @jproc_fd() nofree norecurse nosync  willreturn memory(read, argmem: none, inaccessiblemem: none) #0 {
  %1 = load i64, ptr @P, align 8
  %2 = icmp eq i64 %1, 0
  %3 = load i64, ptr getelementptr inbounds (i8, ptr @P, i64 8), align 8
  %4 = select i1 %2, i64 -1, i64 %3
  ret i64 %4
}
;;@jproc_forget %struct.ColKey @P @kept.1 @kept.3
define available_externally hidden void @jproc_forget() nofree norecurse nosync  memory(readwrite, argmem: none, inaccessiblemem: none) #0 {
  %1 = load i64, ptr getelementptr inbounds (i8, ptr @P, i64 88), align 8
  %2 = icmp eq i64 %1, 0
  br i1 %2, label %14, label %3

3:                                                ; preds = %0
  %4 = load i64, ptr getelementptr inbounds (i8, ptr @P, i64 96), align 8
  br label %5

5:                                                ; preds = %5, %3
  %6 = phi i64 [ %9, %5 ], [ %4, %3 ]
  %7 = getelementptr inbounds %struct.ColKey, ptr getelementptr inbounds (i8, ptr @P, i64 104), i64 %6
  store i64 0, ptr %7, align 8
  %8 = add i64 %6, 1
  %9 = srem i64 %8, 64
  %10 = load i64, ptr getelementptr inbounds (i8, ptr @P, i64 88), align 8
  %11 = add i64 %10, -1
  store i64 %11, ptr getelementptr inbounds (i8, ptr @P, i64 88), align 8
  %12 = icmp eq i64 %11, 0
  br i1 %12, label %13, label %5

13:                                               ; preds = %5
  store i64 %9, ptr getelementptr inbounds (i8, ptr @P, i64 96), align 8
  br label %14

14:                                               ; preds = %13, %0
  %15 = load i64, ptr getelementptr inbounds (i8, ptr @P, i64 1136), align 8
  store i64 %15, ptr getelementptr inbounds (i8, ptr @P, i64 40), align 8
  store i64 0, ptr getelementptr inbounds (i8, ptr @P, i64 72), align 8
  store i64 0, ptr @kept.3, align 8
  store i64 0, ptr @kept.1, align 8
  ret void
}
;;@jproc_go
declare hidden void @jproc_go(i64) nounwind
;;@jproc_grown @P @llvm.smax.i64
define available_externally hidden void @jproc_grown(i64 %0) nofree norecurse nosync  willreturn memory(readwrite, argmem: none, inaccessiblemem: none) #0 {
  %2 = load i64, ptr getelementptr inbounds (i8, ptr @P, i64 48), align 8
  %3 = call i64 @llvm.smax.i64(i64 %2, i64 %0)
  store i64 %3, ptr getelementptr inbounds (i8, ptr @P, i64 48), align 8
  ret void
}
;;@jproc_keep
declare hidden i64 @jproc_keep(ptr, i64, i64) nounwind
;;@jproc_leave
declare hidden void @jproc_leave() nounwind
;;@jproc_let_go
declare hidden void @jproc_let_go() nounwind
;;@jproc_news
declare hidden void @jproc_news() nounwind
;;@jproc_not_mine @P @kept.1 @sys_close
define available_externally hidden void @jproc_not_mine() #0 {
  %1 = load i64, ptr @P, align 8
  %2 = icmp eq i64 %1, 0
  br i1 %2, label %5, label %3

3:                                                ; preds = %0
  %4 = load i64, ptr getelementptr inbounds (i8, ptr @P, i64 8), align 8
  call void @sys_close(i64 %4) nobuiltin nomerge nounwind
  br label %5

5:                                                ; preds = %3, %0
  store i64 0, ptr @P, align 8
  store i64 0, ptr @kept.1, align 8
  ret void
}
;;@jproc_open
declare hidden void @jproc_open(ptr, i64, i64, i64) nounwind
;;@jproc_put
declare hidden i64 @jproc_put(ptr, i64) nounwind
;;@jproc_rest
declare hidden i1 @jproc_rest() nofree norecurse nounwind willreturn
;;@jproc_settle
declare hidden void @jproc_settle() nounwind
;;@jproc_start
declare hidden i1 @jproc_start() nounwind
;;@jproc_stop
declare hidden void @jproc_stop() nounwind
;;@jproc_turn @P @kept.0 @kept.1 @kept.2 @kept.3 @write_fully
define available_externally hidden void @jproc_turn(i1 zeroext %0) #0 {
  %2 = load i8, ptr @kept.2, align 8
  %3 = trunc i8 %2 to i1
  %4 = select i1 %0, i1 %3, i1 false
  br i1 %4, label %18, label %5

5:                                                ; preds = %1
  %6 = load i64, ptr @kept.3, align 8
  %7 = icmp eq i64 %6, 0
  %8 = load i64, ptr @kept.1, align 8
  %9 = icmp ne i64 %8, 0
  %10 = select i1 %7, i1 %9, i1 false
  br i1 %10, label %11, label %18

11:                                               ; preds = %5
  %12 = load i64, ptr getelementptr inbounds (i8, ptr @P, i64 24), align 8
  %13 = load ptr, ptr @kept.0, align 8
  %14 = call i64 @write_fully(i64 %12, ptr %13, i64 %8) nobuiltin nomerge nounwind
  %15 = icmp slt i64 %14, 0
  br i1 %15, label %16, label %17

16:                                               ; preds = %11
  store i64 %14, ptr @kept.3, align 8
  br label %18

17:                                               ; preds = %11
  store i64 0, ptr @kept.1, align 8
  br label %18

18:                                               ; preds = %17, %16, %5, %1
  %19 = zext i1 %0 to i8
  store i8 %19, ptr @kept.2, align 8
  ret void
}
;;@jproc_write @P @kept.0 @kept.1 @kept.3 @write_fully
define available_externally hidden i64 @jproc_write() #0 {
  %1 = load i64, ptr @kept.3, align 8
  %2 = icmp eq i64 %1, 0
  %3 = load i64, ptr @kept.1, align 8
  %4 = icmp ne i64 %3, 0
  %5 = select i1 %2, i1 %4, i1 false
  br i1 %5, label %6, label %13

6:                                                ; preds = %0
  %7 = load i64, ptr getelementptr inbounds (i8, ptr @P, i64 24), align 8
  %8 = load ptr, ptr @kept.0, align 8
  %9 = call i64 @write_fully(i64 %7, ptr %8, i64 %3) nobuiltin nomerge nounwind
  %10 = icmp slt i64 %9, 0
  br i1 %10, label %11, label %12

11:                                               ; preds = %6
  store i64 %9, ptr @kept.3, align 8
  br label %13

12:                                               ; preds = %6
  store i64 0, ptr @kept.1, align 8
  br label %13

13:                                               ; preds = %12, %11, %0
  %14 = phi i64 [ %1, %0 ], [ %9, %12 ], [ %9, %11 ]
  ret i64 %14
}
;;@json_add
declare hidden void @json_add(ptr, ptr readonly, i64, i1 zeroext) nounwind
;;@json_add_at
declare hidden void @json_add_at(ptr, ptr readonly, i64, i64) nounwind
;;@json_add_str
declare hidden void @json_add_str(ptr, ptr readonly) nounwind
;;@json_broken
declare hidden void @json_broken(ptr readonly, ptr) noreturn nounwind
;;@json_conv
declare hidden i64 @json_conv(ptr, ptr readonly) nounwind
;;@json_field
declare hidden ptr @json_field(ptr readonly, ptr readonly) nofree norecurse nosync nounwind memory(read, inaccessiblemem: none)
;;@json_int
declare hidden i64 @json_int(ptr) nounwind
;;@json_missing
declare hidden void @json_missing(ptr readonly, ptr) noreturn nounwind
;;@json_object
declare hidden ptr @json_object(ptr readonly returned) nounwind
;;@json_parse
declare hidden i64 @json_parse(ptr readonly, ptr readonly) nounwind
;;@json_peek
declare hidden i8 @json_peek(ptr) nounwind
;;@json_request
declare hidden ptr @json_request(ptr readonly, i1 zeroext, ptr readonly, ptr readonly) nounwind
;;@json_row
declare hidden i1 @json_row(ptr, ptr readonly, ptr writeonly, ptr) nounwind
;;@json_space
declare hidden void @json_space(ptr) nofree norecurse nosync nounwind memory(read, argmem: readwrite, inaccessiblemem: none)
;;@json_str
declare hidden ptr @json_str(ptr readonly) nounwind
;;@json_value
declare hidden ptr @json_value(ptr, ptr) nounwind
;;@json_write
declare hidden ptr @json_write(ptr readonly, i64, i64) nounwind
;;@kept.0
@kept.0 = external hidden global [8 x i8], align 8
;;@kept.1
@kept.1 = external hidden global [8 x i8], align 8
;;@kept.2
@kept.2 = external hidden global [1 x i8], align 8
;;@kept.3
@kept.3 = external hidden global [8 x i8], align 8
;;@kill_it
declare hidden void @kill_it(i64) nounwind
;;@least
@least = external hidden global [8 x i8], align 8
;;@link_
@link_ = external hidden global [8 x i8], align 8
;;@listAtCheck @failf @rt.e9b01d8adada
define available_externally hidden i64 @listAtCheck(i64 returned %0, i64 %1) #0 {
  %3 = icmp sgt i64 %0, -1
  %4 = icmp slt i64 %0, %1
  %5 = and i1 %3, %4
  br i1 %5, label %7, label %6

6:                                                ; preds = %2
  call void (ptr, ...) @failf(ptr nonnull @rt.e9b01d8adada, i64 %0, i64 %1) nobuiltin nomerge noreturn
  unreachable

7:                                                ; preds = %2
  ret i64 %0
}
;;@listConcat
declare hidden ptr @listConcat(ptr readonly, ptr readonly) nounwind
;;@listCount
declare hidden i64 @listCount(ptr, i64, ptr) nounwind
;;@listFind
declare hidden i64 @listFind(ptr, i64, ptr) nounwind
;;@listHas
declare hidden i64 @listHas(ptr, i64, ptr) nounwind
;;@listIndex
declare hidden i64 @listIndex(ptr, i64, ptr) nounwind
;;@listRemove
declare hidden void @listRemove(ptr, i64, ptr) nounwind
;;@listRepeat
declare hidden ptr @listRepeat(ptr readonly, i64) nounwind
;;@listSlice
declare hidden ptr @listSlice(ptr readonly, i64, i64, i64, i64, i64) nounwind
;;@list_clear
declare hidden void @list_clear(ptr) nounwind
;;@list_copy
declare hidden ptr @list_copy(ptr readonly) nounwind
;;@list_cut
define available_externally hidden void @list_cut(ptr writeonly %0, i64 %1) nofree norecurse nosync  willreturn memory(argmem: write) #0 {
  store i64 %1, ptr %0, align 8
  ret void
}
;;@list_dir
declare hidden ptr @list_dir(ptr) nounwind
;;@list_drop @list_drop_full
define available_externally hidden void @list_drop(ptr %0) #0 {
  %2 = getelementptr inbounds i8, ptr %0, i64 8
  %3 = load i64, ptr %2, align 8
  %4 = icmp eq i64 %3, 0
  br i1 %4, label %6, label %5

5:                                                ; preds = %1
  call void @list_drop_full(ptr nonnull %0) nobuiltin nomerge
  br label %6

6:                                                ; preds = %5, %1
  ret void
}
;;@list_drop_full
declare hidden void @list_drop_full(ptr) nounwind
;;@list_extend
declare hidden void @list_extend(ptr, ptr readonly) nounwind
;;@list_first_room
declare hidden void @list_first_room(ptr, i64, i64) nounwind
;;@list_for @llvm.ctlz.i64 @llvm.umin.i64 @rt_alloc
define available_externally hidden ptr @list_for(i64 %0, i64 %1, i32 %2, i64 %3) #0 {
  %5 = call ptr @rt_alloc(i64 32, i32 0) nobuiltin nomerge nounwind
  %6 = trunc i64 %1 to i32
  %7 = getelementptr inbounds i8, ptr %5, i64 24
  store i32 %6, ptr %7, align 8
  %8 = getelementptr inbounds i8, ptr %5, i64 28
  store i32 %2, ptr %8, align 4
  %9 = icmp ult i64 %0, %3
  br i1 %9, label %10, label %20

10:                                               ; preds = %4
  %11 = add i64 %0, -1
  %12 = or i64 %11, 7
  %13 = call i64 @llvm.ctlz.i64(i64 %12, i1 true)
  %14 = xor i64 %13, 63
  %15 = shl i64 2, %14
  %16 = lshr i64 %15, 2
  %17 = sub i64 %15, %16
  %18 = icmp ult i64 %0, %17
  %19 = select i1 %18, i64 %0, i64 %15
  br label %20

20:                                               ; preds = %10, %4
  %21 = phi i64 [ %19, %10 ], [ %3, %4 ]
  %22 = icmp eq i64 %0, 0
  br i1 %22, label %29, label %23

23:                                               ; preds = %20
  %24 = shl i64 %1, 32
  %25 = ashr exact i64 %24, 32
  %26 = mul i64 %21, %25
  %27 = call ptr @rt_alloc(i64 %26, i32 %2) nobuiltin nomerge nounwind
  %28 = getelementptr inbounds i8, ptr %5, i64 16
  store ptr %27, ptr %28, align 8
  br label %29

29:                                               ; preds = %23, %20
  %30 = call i64 @llvm.umin.i64(i64 %0, i64 %3)
  store i64 %30, ptr %5, align 8
  %31 = getelementptr inbounds i8, ptr %5, i64 8
  store i64 %21, ptr %31, align 8
  ret ptr %5
}
;;@list_for_at
declare hidden ptr @list_for_at(ptr returned, i64, i64, i32, i64) nounwind
;;@list_insert
declare hidden void @list_insert(ptr, i64, i64) nounwind
;;@list_more
declare hidden void @list_more(ptr, i64, i64) nounwind
;;@list_new @rt_alloc
define available_externally hidden ptr @list_new(i64 %0, i64 %1, i32 %2) #0 {
  %4 = call ptr @rt_alloc(i64 32, i32 0) nobuiltin nomerge nounwind
  %5 = getelementptr inbounds i8, ptr %4, i64 8
  store i64 %0, ptr %5, align 8
  store i64 %0, ptr %4, align 8
  %6 = trunc i64 %1 to i32
  %7 = getelementptr inbounds i8, ptr %4, i64 24
  store i32 %6, ptr %7, align 8
  %8 = getelementptr inbounds i8, ptr %4, i64 28
  store i32 %2, ptr %8, align 4
  %9 = icmp sgt i64 %0, 0
  br i1 %9, label %10, label %14

10:                                               ; preds = %3
  %11 = mul i64 %1, %0
  %12 = call ptr @rt_alloc(i64 %11, i32 %2) nobuiltin nomerge nounwind
  %13 = getelementptr inbounds i8, ptr %4, i64 16
  store ptr %12, ptr %13, align 8
  br label %14

14:                                               ; preds = %10, %3
  ret ptr %4
}
;;@list_new_at @rt_alloc
define available_externally hidden void @list_new_at(ptr writeonly %0, i64 %1, i64 %2, i32 %3) #0 {
  %5 = getelementptr inbounds i8, ptr %0, i64 8
  store i64 %1, ptr %5, align 8
  store i64 %1, ptr %0, align 8
  %6 = trunc i64 %2 to i32
  %7 = getelementptr inbounds i8, ptr %0, i64 24
  store i32 %6, ptr %7, align 8
  %8 = getelementptr inbounds i8, ptr %0, i64 28
  store i32 %3, ptr %8, align 4
  %9 = icmp sgt i64 %1, 0
  br i1 %9, label %10, label %14

10:                                               ; preds = %4
  %11 = mul i64 %2, %1
  %12 = call ptr @rt_alloc(i64 %11, i32 %3) nobuiltin nomerge nounwind
  %13 = getelementptr inbounds i8, ptr %0, i64 16
  store ptr %12, ptr %13, align 8
  br label %14

14:                                               ; preds = %10, %4
  ret void
}
;;@list_new_far
declare hidden ptr @list_new_far(ptr returned writeonly, i64, i64, i32) nounwind
;;@list_new_in @list_new_far @llvm.memset.p0.i64
define available_externally hidden ptr @list_new_in(ptr returned %0, i64 %1, i64 %2, i32 %3) #0 {
  %5 = mul i64 %2, %1
  %6 = icmp sgt i64 %5, 64
  br i1 %6, label %7, label %9, !prof !{!"branch_weights", i32 1, i32 2000}

7:                                                ; preds = %4
  %8 = call ptr @list_new_far(ptr %0, i64 %1, i64 %2, i32 %3) nobuiltin nomerge
  br label %18

9:                                                ; preds = %4
  store i64 %1, ptr %0, align 8
  %10 = trunc i64 %2 to i32
  %11 = getelementptr inbounds i8, ptr %0, i64 24
  store i32 %10, ptr %11, align 8
  %12 = getelementptr inbounds i8, ptr %0, i64 28
  store i32 %3, ptr %12, align 4
  %13 = getelementptr inbounds i8, ptr %0, i64 32
  %14 = getelementptr inbounds i8, ptr %0, i64 16
  store ptr %13, ptr %14, align 8
  %15 = icmp eq i64 %2, 8
  %16 = select i1 %15, i64 8, i64 64
  %17 = getelementptr inbounds i8, ptr %0, i64 8
  store i64 %16, ptr %17, align 8
  call void @llvm.memset.p0.i64(ptr nonnull align 8 dereferenceable(64) %13, i8 0, i64 64, i1 false)
  br label %18

18:                                               ; preds = %9, %7
  ret ptr %0
}
;;@list_pop @failc @rt.5787dadd138d
define available_externally hidden i64 @list_pop(ptr %0) #0 {
  %2 = load i64, ptr %0, align 8
  %3 = add i64 %2, -1
  %4 = icmp slt i64 %3, 0
  br i1 %4, label %5, label %6, !prof !{!"branch_weights", i32 1, i32 2000}

5:                                                ; preds = %1
  call void @failc(ptr nonnull @rt.5787dadd138d) nobuiltin nomerge noreturn nounwind
  unreachable

6:                                                ; preds = %1
  %7 = getelementptr inbounds i8, ptr %0, i64 24
  %8 = load i32, ptr %7, align 8
  %9 = icmp eq i32 %8, 8
  %10 = getelementptr inbounds i8, ptr %0, i64 16
  %11 = load ptr, ptr %10, align 8
  br i1 %9, label %12, label %15, !prof !{!"branch_weights", i32 2000, i32 1}

12:                                               ; preds = %6
  %13 = getelementptr inbounds i64, ptr %11, i64 %3
  %14 = load i64, ptr %13, align 8
  store i64 0, ptr %13, align 8
  br label %19

15:                                               ; preds = %6
  %16 = getelementptr inbounds i8, ptr %11, i64 %3
  %17 = load i8, ptr %16, align 1
  %18 = zext i8 %17 to i64
  store i8 0, ptr %16, align 1
  br label %19

19:                                               ; preds = %15, %12
  %20 = phi i64 [ %14, %12 ], [ %18, %15 ]
  store i64 %3, ptr %0, align 8
  ret i64 %20
}
;;@list_popAt
declare hidden i64 @list_popAt(ptr, i64) nounwind
;;@list_popFront
declare hidden i64 @list_popFront(ptr) nounwind
;;@list_push @list_push_grow
define available_externally hidden void @list_push(ptr %0, i64 %1) alwaysinline #0 {
  %3 = load i64, ptr %0, align 8
  %4 = getelementptr inbounds i8, ptr %0, i64 8
  %5 = load volatile i64, ptr %4, align 8
  %6 = icmp eq i64 %3, %5
  br i1 %6, label %7, label %8, !prof !{!"branch_weights", i32 1, i32 2000}

7:                                                ; preds = %2
  call void @list_push_grow(ptr nonnull %0, i64 %1) nobuiltin nomerge
  br label %22

8:                                                ; preds = %2
  %9 = add i64 %3, 1
  store i64 %9, ptr %0, align 8
  %10 = getelementptr inbounds i8, ptr %0, i64 24
  %11 = load i32, ptr %10, align 8
  %12 = icmp eq i32 %11, 8
  br i1 %12, label %13, label %17, !prof !{!"branch_weights", i32 2000, i32 1}

13:                                               ; preds = %8
  %14 = getelementptr inbounds i8, ptr %0, i64 16
  %15 = load ptr, ptr %14, align 8
  %16 = getelementptr inbounds i64, ptr %15, i64 %3
  store i64 %1, ptr %16, align 8
  br label %22

17:                                               ; preds = %8
  %18 = trunc i64 %1 to i8
  %19 = getelementptr inbounds i8, ptr %0, i64 16
  %20 = load ptr, ptr %19, align 8
  %21 = getelementptr inbounds i8, ptr %20, i64 %3
  store i8 %18, ptr %21, align 1
  br label %22

22:                                               ; preds = %17, %13, %7
  ret void
}
;;@list_push_grow
declare hidden void @list_push_grow(ptr, i64) nounwind
;;@list_put @llvm.memcpy.p0.p0.i64
define available_externally hidden void @list_put(ptr writeonly %0, ptr readonly %1) nofree norecurse nosync  willreturn memory(argmem: readwrite) #0 {
  call void @llvm.memcpy.p0.p0.i64(ptr nonnull align 8 dereferenceable(32) %0, ptr nonnull align 8 dereferenceable(32) %1, i64 32, i1 false)
  ret void
}
;;@list_reverse
declare hidden void @list_reverse(ptr) nounwind
;;@list_rows
declare hidden i32 @list_rows(ptr, ptr readonly, ptr) nounwind
;;@list_scan
define available_externally hidden void @list_scan(ptr writeonly %0, ptr %1) nofree norecurse nosync  willreturn memory(argmem: write) #0 {
  %3 = getelementptr inbounds i8, ptr %0, i64 168
  store i32 0, ptr %3, align 8
  store ptr %1, ptr %0, align 8
  %4 = getelementptr inbounds i8, ptr %0, i64 112
  store i32 0, ptr %4, align 8
  ret void
}
;;@llvm.abs.i64
declare i64 @llvm.abs.i64(i64, i1 immarg)
;;@llvm.ceil.f64
declare double @llvm.ceil.f64(double)
;;@llvm.copysign.f64
declare double @llvm.copysign.f64(double, double)
;;@llvm.ctlz.i64
declare i64 @llvm.ctlz.i64(i64, i1 immarg)
;;@llvm.ctpop.i64
declare i64 @llvm.ctpop.i64(i64)
;;@llvm.fabs.f64
declare double @llvm.fabs.f64(double)
;;@llvm.floor.f64
declare double @llvm.floor.f64(double)
;;@llvm.memcpy.p0.p0.i64
declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly , ptr noalias readonly , i64, i1 immarg)
;;@llvm.memset.p0.i64
declare void @llvm.memset.p0.i64(ptr writeonly , i8, i64, i1 immarg)
;;@llvm.sadd.with.overflow.i64
declare { i64, i1 } @llvm.sadd.with.overflow.i64(i64, i64)
;;@llvm.smax.i64
declare i64 @llvm.smax.i64(i64, i64)
;;@llvm.smin.i64
declare i64 @llvm.smin.i64(i64, i64)
;;@llvm.smul.with.overflow.i64
declare { i64, i1 } @llvm.smul.with.overflow.i64(i64, i64)
;;@llvm.sqrt.f64
declare double @llvm.sqrt.f64(double)
;;@llvm.ssub.with.overflow.i64
declare { i64, i1 } @llvm.ssub.with.overflow.i64(i64, i64)
;;@llvm.trunc.f64
declare double @llvm.trunc.f64(double)
;;@llvm.umin.i64
declare i64 @llvm.umin.i64(i64, i64)
;;@mac_status
@mac_status = external hidden global [8 x i8], align 8
;;@make_dir
declare hidden void @make_dir(ptr) nounwind
;;@make_dirs
declare hidden void @make_dirs(ptr, i64) nounwind
;;@make_executable
declare hidden void @make_executable(ptr) nounwind
;;@make_seed
declare hidden void @make_seed() nounwind
;;@mapItems
declare hidden ptr @mapItems(ptr readonly) nounwind
;;@map_at @map_at_fail @map_find_other @map_find_str @map_find_word
define available_externally hidden i64 @map_at(ptr readonly %0, i64 %1) #0 {
  %3 = getelementptr inbounds i8, ptr %0, i64 30
  %4 = load i8, ptr %3, align 2
  switch i8 %4, label %9 [
    i8 0, label %5
    i8 1, label %7
  ], !prof !{!"branch_weights", i32 1, i32 4002000, i32 2000}

5:                                                ; preds = %2
  %6 = call ptr @map_find_word(ptr nonnull readonly %0, i64 %1) nobuiltin nomerge
  br label %11

7:                                                ; preds = %2
  %8 = call ptr @map_find_str(ptr nonnull readonly %0, i64 %1) nobuiltin nomerge nounwind willreturn
  br label %11

9:                                                ; preds = %2
  %10 = call ptr @map_find_other(ptr nonnull readonly %0, i64 %1) nobuiltin nomerge nounwind willreturn
  br label %11

11:                                               ; preds = %9, %7, %5
  %12 = phi ptr [ %6, %5 ], [ %8, %7 ], [ %10, %9 ]
  %13 = icmp eq ptr %12, null
  br i1 %13, label %14, label %15, !prof !{!"branch_weights", i32 1, i32 2000}

14:                                               ; preds = %11
  call void @map_at_fail(ptr nonnull %0, i64 %1) nobuiltin nomerge noreturn
  unreachable

15:                                               ; preds = %11
  %16 = load i64, ptr %12, align 8
  ret i64 %16
}
;;@map_at_fail
declare hidden void @map_at_fail(ptr readonly, i64) noreturn nounwind
;;@map_bits
declare hidden i64 @map_bits(ptr readonly, i64, i64) nofree norecurse nosync nounwind willreturn memory(read, inaccessiblemem: none)
;;@map_clear
declare hidden void @map_clear(ptr) nounwind
;;@map_copy
declare hidden ptr @map_copy(ptr) nounwind
;;@map_drop @map_drop_full
define available_externally hidden void @map_drop(ptr %0) #0 {
  %2 = getelementptr inbounds i8, ptr %0, i64 24
  %3 = load i64, ptr %2, align 8
  %4 = icmp ult i64 %3, 576460752303423488
  br i1 %4, label %6, label %5

5:                                                ; preds = %1
  call void @map_drop_full(ptr nonnull %0) nobuiltin nomerge
  br label %6

6:                                                ; preds = %5, %1
  ret void
}
;;@map_drop_full
declare hidden void @map_drop_full(ptr) nounwind
;;@map_empty @rt_alloc
define available_externally hidden ptr @map_empty(ptr %0, i64 %1) #0 {
  %3 = call ptr @rt_alloc(i64 32, i32 0) nobuiltin nomerge nounwind
  %4 = ptrtoint ptr %0 to i64
  %5 = or i64 %1, %4
  %6 = getelementptr inbounds i8, ptr %3, i64 24
  store i64 %5, ptr %6, align 8
  ret ptr %3
}
;;@map_empty_at
define available_externally hidden ptr @map_empty_at(ptr returned %0, ptr %1, i64 %2) nofree norecurse nosync  willreturn memory(argmem: write) #0 {
  store i64 0, ptr %0, align 8
  %4 = getelementptr inbounds i8, ptr %0, i64 32
  %5 = getelementptr inbounds i8, ptr %0, i64 8
  store ptr %4, ptr %5, align 8
  %6 = getelementptr inbounds i8, ptr %0, i64 16
  store i64 0, ptr %6, align 8
  %7 = ptrtoint ptr %1 to i64
  %8 = or i64 %2, %7
  %9 = getelementptr inbounds i8, ptr %0, i64 24
  store i64 %8, ptr %9, align 8
  ret ptr %0
}
;;@map_empty_in
define available_externally hidden void @map_empty_in(ptr writeonly %0, ptr %1, i64 %2) nofree norecurse nosync  willreturn memory(argmem: write) #0 {
  %4 = ptrtoint ptr %1 to i64
  %5 = or i64 %2, %4
  %6 = getelementptr inbounds i8, ptr %0, i64 24
  store i64 %5, ptr %6, align 8
  ret void
}
;;@map_find @map_find_other @map_find_str @map_find_word
define available_externally hidden ptr @map_find(ptr readonly %0, i64 %1) nofree  memory(read) #0 {
  %3 = getelementptr inbounds i8, ptr %0, i64 30
  %4 = load i8, ptr %3, align 2
  switch i8 %4, label %9 [
    i8 0, label %5
    i8 1, label %7
  ], !prof !{!"branch_weights", i32 1, i32 4002000, i32 2000}

5:                                                ; preds = %2
  %6 = call ptr @map_find_word(ptr nonnull %0, i64 %1) nobuiltin nomerge
  br label %11

7:                                                ; preds = %2
  %8 = call ptr @map_find_str(ptr nonnull %0, i64 %1) nobuiltin nomerge nounwind willreturn
  br label %11

9:                                                ; preds = %2
  %10 = call ptr @map_find_other(ptr nonnull %0, i64 %1) nobuiltin nomerge nounwind willreturn
  br label %11

11:                                               ; preds = %9, %7, %5
  %12 = phi ptr [ %6, %5 ], [ %8, %7 ], [ %10, %9 ]
  ret ptr %12
}
;;@map_find_other
declare hidden ptr @map_find_other(ptr readonly, i64) nofree nounwind willreturn memory(read)
;;@map_find_pair
declare hidden ptr @map_find_pair(ptr readonly, i64) nofree norecurse nosync nounwind memory(read, inaccessiblemem: none)
;;@map_find_str
declare hidden ptr @map_find_str(ptr readonly, i64) nofree nounwind willreturn memory(read)
;;@map_find_word
declare hidden ptr @map_find_word(ptr readonly, i64) nofree nounwind memory(read, inaccessiblemem: none)
;;@map_getOr @map_find_other @map_find_str @map_find_word
define available_externally hidden i64 @map_getOr(ptr readonly %0, i64 %1, i64 %2) nofree  memory(read) #0 {
  %4 = getelementptr inbounds i8, ptr %0, i64 30
  %5 = load i8, ptr %4, align 2
  switch i8 %5, label %10 [
    i8 0, label %6
    i8 1, label %8
  ], !prof !{!"branch_weights", i32 1, i32 4002000, i32 2000}

6:                                                ; preds = %3
  %7 = call ptr @map_find_word(ptr nonnull readonly %0, i64 %1) nobuiltin nomerge
  br label %12

8:                                                ; preds = %3
  %9 = call ptr @map_find_str(ptr nonnull readonly %0, i64 %1) nobuiltin nomerge nounwind willreturn
  br label %12

10:                                               ; preds = %3
  %11 = call ptr @map_find_other(ptr nonnull readonly %0, i64 %1) nobuiltin nomerge nounwind willreturn
  br label %12

12:                                               ; preds = %10, %8, %6
  %13 = phi ptr [ %7, %6 ], [ %9, %8 ], [ %11, %10 ]
  %14 = icmp eq ptr %13, null
  br i1 %14, label %17, label %15

15:                                               ; preds = %12
  %16 = load i64, ptr %13, align 8
  br label %17

17:                                               ; preds = %15, %12
  %18 = phi i64 [ %16, %15 ], [ %2, %12 ]
  ret i64 %18
}
;;@map_has @map_find_other @map_find_str @map_find_word @set_find_str @set_find_word
define available_externally hidden i64 @map_has(ptr readonly %0, i64 %1) nofree  memory(read) #0 {
  %3 = getelementptr inbounds i8, ptr %0, i64 31
  %4 = load i8, ptr %3, align 1
  %5 = and i8 %4, 1
  %6 = icmp eq i8 %5, 0
  %7 = getelementptr inbounds i8, ptr %0, i64 30
  %8 = load i8, ptr %7, align 2
  br i1 %6, label %16, label %9

9:                                                ; preds = %2
  switch i8 %8, label %14 [
    i8 0, label %10
    i8 1, label %12
  ], !prof !{!"branch_weights", i32 1, i32 4002000, i32 2000}

10:                                               ; preds = %9
  %11 = call ptr @map_find_word(ptr nonnull readonly %0, i64 %1) nobuiltin nomerge
  br label %23

12:                                               ; preds = %9
  %13 = call ptr @map_find_str(ptr nonnull readonly %0, i64 %1) nobuiltin nomerge nounwind willreturn
  br label %23

14:                                               ; preds = %9
  %15 = call ptr @map_find_other(ptr nonnull readonly %0, i64 %1) nobuiltin nomerge nounwind willreturn
  br label %23

16:                                               ; preds = %2
  switch i8 %8, label %21 [
    i8 0, label %17
    i8 1, label %19
  ], !prof !{!"branch_weights", i32 1, i32 4002000, i32 2000}

17:                                               ; preds = %16
  %18 = call ptr @set_find_word(ptr nonnull %0, i64 %1) nobuiltin nomerge
  br label %23

19:                                               ; preds = %16
  %20 = call ptr @set_find_str(ptr nonnull %0, i64 %1) nobuiltin nomerge nounwind willreturn
  br label %23

21:                                               ; preds = %16
  %22 = call ptr @map_find_other(ptr nonnull %0, i64 %1) nobuiltin nomerge nounwind willreturn
  br label %23

23:                                               ; preds = %21, %19, %17, %14, %12, %10
  %24 = phi ptr [ %15, %14 ], [ %11, %10 ], [ %13, %12 ], [ %18, %17 ], [ %20, %19 ], [ %22, %21 ]
  %25 = icmp ne ptr %24, null
  %26 = zext i1 %25 to i64
  ret i64 %26
}
;;@map_is_gone
declare hidden i1 @map_is_gone(ptr readonly, i64) nofree norecurse nosync nounwind memory(read, inaccessiblemem: none)
;;@map_key
define available_externally hidden i64 @map_key(ptr readonly %0, i64 %1) nofree norecurse nosync  willreturn memory(read, inaccessiblemem: none) #0 {
  %3 = getelementptr inbounds i8, ptr %0, i64 8
  %4 = load ptr, ptr %3, align 8
  %5 = getelementptr inbounds i8, ptr %0, i64 24
  %6 = load i64, ptr %5, align 8
  %7 = and i64 %6, 2
  %8 = icmp eq i64 %7, 0
  %9 = select i1 %8, ptr %4, ptr %3
  %10 = lshr i64 %6, 56
  %11 = and i64 %10, 1
  %12 = shl i64 %1, %11
  %13 = getelementptr inbounds i64, ptr %9, i64 %12
  %14 = load i64, ptr %13, align 8
  ret i64 %14
}
;;@map_keys
declare hidden ptr @map_keys(ptr) nounwind
;;@map_new @map_bits @rt_alloc
define available_externally hidden ptr @map_new(ptr %0, i64 %1, i64 %2) #0 {
  %4 = call i64 @map_bits(ptr %0, i64 %1, i64 %2) nobuiltin nomerge
  %5 = call ptr @rt_alloc(i64 32, i32 0) nobuiltin nomerge nounwind
  %6 = ptrtoint ptr %0 to i64
  %7 = or i64 %4, %6
  %8 = getelementptr inbounds i8, ptr %5, i64 24
  store i64 %7, ptr %8, align 8
  ret ptr %5
}
;;@map_next @map_next_live @rt.changed
define available_externally hidden i64 @map_next(ptr readonly %0, i64 %1, i64 %2) #0 {
  %4 = load i32, ptr %0, align 8
  %5 = zext i32 %4 to i64
  %6 = icmp eq i64 %2, %5
  br i1 %6, label %8, label %7, !prof !{!"branch_weights", i32 2000, i32 1}

7:                                                ; preds = %3
  call void @rt.changed() nobuiltin nomerge noreturn
  unreachable

8:                                                ; preds = %3
  %9 = getelementptr inbounds i8, ptr %0, i64 4
  %10 = load i32, ptr %9, align 4
  %11 = icmp eq i32 %10, 0
  br i1 %11, label %14, label %12, !prof !{!"branch_weights", i32 2000, i32 1}

12:                                               ; preds = %8
  %13 = call i64 @map_next_live(ptr nonnull %0, i64 %1) nobuiltin nomerge
  br label %17

14:                                               ; preds = %8
  %15 = icmp slt i64 %1, %2
  %16 = select i1 %15, i64 %1, i64 -1
  br label %17

17:                                               ; preds = %14, %12
  %18 = phi i64 [ %13, %12 ], [ %16, %14 ]
  ret i64 %18
}
;;@map_next_live
declare hidden i64 @map_next_live(ptr readonly, i64) nofree norecurse nosync nounwind memory(read, inaccessiblemem: none)
;;@map_pack
declare hidden void @map_pack(ptr, ptr) nounwind
;;@map_packed
declare hidden i64 @map_packed(ptr readonly) nofree norecurse nosync nounwind memory(argmem: read)
;;@map_pop
declare hidden i64 @map_pop(ptr, i64) nounwind
;;@map_popOr
declare hidden i64 @map_popOr(ptr, i64, i64) nounwind
;;@map_put @map_put_full
define available_externally hidden void @map_put(ptr writeonly %0, ptr %1) #0 {
  %3 = getelementptr inbounds i8, ptr %1, i64 24
  %4 = load i64, ptr %3, align 8
  %5 = icmp ult i64 %4, 576460752303423488
  br i1 %5, label %7, label %6

6:                                                ; preds = %2
  call void @map_put_full(ptr %0, ptr nonnull %1) nobuiltin nomerge
  br label %9

7:                                                ; preds = %2
  %8 = getelementptr inbounds i8, ptr %0, i64 24
  store i64 %4, ptr %8, align 8
  br label %9

9:                                                ; preds = %7, %6
  ret void
}
;;@map_put_full
declare hidden void @map_put_full(ptr writeonly, ptr) nounwind
;;@map_room
declare hidden void @map_room(ptr, i64) nounwind
;;@map_set @map_set_other @map_set_str @map_set_word @set_add
define available_externally hidden void @map_set(ptr %0, i64 %1, i64 %2) #0 {
  %4 = getelementptr inbounds i8, ptr %0, i64 30
  %5 = load i8, ptr %4, align 2
  %6 = getelementptr inbounds i8, ptr %0, i64 31
  %7 = load i8, ptr %6, align 1
  %8 = and i8 %7, 1
  %9 = icmp eq i8 %8, 0
  br i1 %9, label %10, label %17, !prof !{!"branch_weights", i32 1, i32 2000}

10:                                               ; preds = %3
  %11 = getelementptr inbounds i8, ptr %0, i64 24
  %12 = load i64, ptr %11, align 8
  %13 = icmp ult i64 %12, 576460752303423488
  br i1 %13, label %15, label %14

14:                                               ; preds = %10
  call void @set_add(ptr nonnull %0, i64 %1) nobuiltin nomerge
  br label %21

15:                                               ; preds = %10
  %16 = or disjoint i8 %7, 1
  store i8 %16, ptr %6, align 1
  br label %17

17:                                               ; preds = %15, %3
  switch i8 %5, label %20 [
    i8 0, label %18
    i8 1, label %19
  ], !prof !{!"branch_weights", i32 1, i32 4002000, i32 2000}

18:                                               ; preds = %17
  call void @map_set_word(ptr nonnull %0, i64 %1, i64 %2) nobuiltin nomerge
  br label %21

19:                                               ; preds = %17
  call void @map_set_str(ptr nonnull %0, i64 %1, i64 %2) nobuiltin nomerge
  br label %21

20:                                               ; preds = %17
  call void @map_set_other(ptr nonnull %0, i64 %1, i64 %2) nobuiltin nomerge
  br label %21

21:                                               ; preds = %20, %19, %18, %14
  ret void
}
;;@map_set_other
declare hidden void @map_set_other(ptr, i64, i64) nounwind
;;@map_set_pair
declare hidden void @map_set_pair(ptr, i64, i64) nounwind
;;@map_set_str
declare hidden void @map_set_str(ptr, i64, i64) nounwind
;;@map_set_word
declare hidden void @map_set_word(ptr, i64, i64) nounwind
;;@map_setdefault
declare hidden i64 @map_setdefault(ptr, i64, i64) nounwind
;;@map_spread
declare hidden void @map_spread(ptr, ptr, i64) nounwind
;;@map_update
declare hidden void @map_update(ptr, ptr readonly) nounwind
;;@map_val
define available_externally hidden i64 @map_val(ptr readonly %0, i64 %1) nofree norecurse nosync  willreturn memory(read, inaccessiblemem: none) #0 {
  %3 = getelementptr inbounds i8, ptr %0, i64 8
  %4 = load ptr, ptr %3, align 8
  %5 = getelementptr inbounds i8, ptr %0, i64 24
  %6 = load i64, ptr %5, align 8
  %7 = and i64 %6, 2
  %8 = icmp eq i64 %7, 0
  %9 = select i1 %8, ptr %4, ptr %3
  %10 = lshr i64 %6, 56
  %11 = and i64 %10, 1
  %12 = shl i64 %1, %11
  %13 = getelementptr inbounds i64, ptr %9, i64 %12
  %14 = getelementptr inbounds i64, ptr %13, i64 %11
  %15 = load i64, ptr %14, align 8
  ret i64 %15
}
;;@map_values
declare hidden ptr @map_values(ptr, i64) nounwind
;;@mathResult
declare hidden double @mathResult(double returned, ptr, i64, double, double) nounwind
;;@math_Abs @llvm.fabs.f64
define available_externally hidden double @math_Abs(double %0) nofree norecurse nosync  willreturn memory(none) #0 {
  %2 = call double @llvm.fabs.f64(double %0)
  ret double %2
}
;;@math_Acos
declare hidden double @math_Acos(double) nofree norecurse nosync nounwind willreturn memory(none)
;;@math_Asin
declare hidden double @math_Asin(double) nofree norecurse nosync nounwind willreturn memory(none)
;;@math_Atan
declare hidden double @math_Atan(double) nofree norecurse nosync nounwind willreturn memory(none)
;;@math_Atan2
declare hidden double @math_Atan2(double, double) nofree norecurse nosync nounwind willreturn memory(none)
;;@math_Ceil @llvm.ceil.f64
define available_externally hidden double @math_Ceil(double %0) nofree norecurse nosync  willreturn memory(none) #0 {
  %2 = call double @llvm.ceil.f64(double %0)
  ret double %2
}
;;@math_Cos
declare hidden double @math_Cos(double) nofree norecurse nosync nounwind willreturn memory(none)
;;@math_Exp
declare hidden double @math_Exp(double) nofree norecurse nosync nounwind willreturn memory(none)
;;@math_Floor @llvm.floor.f64
define available_externally hidden double @math_Floor(double %0) nofree norecurse nosync  willreturn memory(none) #0 {
  %2 = call double @llvm.floor.f64(double %0)
  ret double %2
}
;;@math_Log
declare hidden double @math_Log(double) nofree norecurse nosync nounwind willreturn memory(none)
;;@math_Log10
declare hidden double @math_Log10(double) nofree norecurse nosync nounwind willreturn memory(none)
;;@math_Log2
declare hidden double @math_Log2(double) nofree norecurse nosync nounwind willreturn memory(none)
;;@math_Mod
declare hidden double @math_Mod(double, double) nofree norecurse nosync nounwind memory(none)
;;@math_Pow
declare hidden double @math_Pow(double, double) nofree norecurse nosync nounwind memory(none)
;;@math_Round
declare hidden double @math_Round(double) nofree norecurse nosync nounwind willreturn memory(none)
;;@math_RoundToEven
declare hidden double @math_RoundToEven(double) nofree norecurse nosync nounwind willreturn memory(none)
;;@math_Sin
declare hidden double @math_Sin(double) nofree norecurse nosync nounwind willreturn memory(none)
;;@math_Sqrt @llvm.sqrt.f64
define available_externally hidden double @math_Sqrt(double %0) nofree norecurse nosync  willreturn memory(none) #0 {
  %2 = call double @llvm.sqrt.f64(double %0)
  ret double %2
}
;;@math_Tan
declare hidden double @math_Tan(double) nofree norecurse nosync nounwind willreturn memory(none)
;;@math_Trunc @llvm.trunc.f64
define available_externally hidden double @math_Trunc(double %0) nofree norecurse nosync  willreturn memory(none) #0 {
  %2 = call double @llvm.trunc.f64(double %0)
  ret double %2
}
;;@may_come
@may_come = external hidden global [8 x i8], align 8
;;@media_type_of
declare hidden ptr @media_type_of(ptr readonly, ptr writeonly) nounwind
;;@memcmp
declare hidden i32 @memcmp(ptr readonly, ptr readonly, i64) nofree norecurse nosync nounwind memory(argmem: read)
;;@memcpy
declare hidden ptr @memcpy(ptr returned writeonly, ptr readonly, i64) nofree norecurse nosync nounwind memory(argmem: readwrite)
;;@memmove
declare hidden ptr @memmove(ptr returned, ptr, i64) nofree norecurse nosync nounwind memory(argmem: readwrite)
;;@memory_next
declare hidden void @memory_next() nounwind
;;@memory_rung
declare hidden void @memory_rung() nounwind
;;@memory_turn
declare hidden void @memory_turn(i1 zeroext) nounwind
;;@memset
declare hidden ptr @memset(ptr returned writeonly, i32, i64) nofree norecurse nosync nounwind memory(argmem: write)
;;@most
@most = external hidden global [8 x i8], align 8
;;@most_notes
@most_notes = external hidden global [8 x i8], align 8
;;@multipart_form
declare hidden i1 @multipart_form(ptr readonly, ptr, i64, ptr, ptr, ptr, ptr) nounwind
;;@nans
@nans = external hidden global [8 x i8], align 8
;;@net_close
declare hidden void @net_close(i64) nounwind
;;@net_connect
declare hidden i64 @net_connect(i64, ptr, i64) nounwind
;;@net_connected
declare hidden i64 @net_connected(i64) nounwind
;;@net_local
declare hidden ptr @net_local(i64) nounwind
;;@net_parse_ip
declare hidden i64 @net_parse_ip(ptr readonly, i64, ptr) nounwind
;;@net_pending @rt_os
define available_externally hidden i1 @net_pending(i64 %0) nofree norecurse nosync  willreturn memory(read, argmem: none, inaccessiblemem: none) #0 {
  %2 = load i64, ptr @rt_os, align 8
  %3 = icmp eq i64 %2, 0
  %4 = select i1 %3, i64 -115, i64 -36
  %5 = icmp eq i64 %0, %4
  %6 = icmp eq i64 %0, -4
  %7 = or i1 %6, %5
  ret i1 %7
}
;;@net_refused
declare hidden ptr @net_refused(ptr, i1 zeroext) nounwind
;;@net_remote
declare hidden ptr @net_remote(i64) nounwind
;;@net_send
declare hidden i64 @net_send(i64, ptr, i64) nounwind
;;@net_show
declare hidden ptr @net_show(ptr readonly, i64) nounwind
;;@net_socket
declare hidden i64 @net_socket(i64, i1 zeroext) nounwind
;;@net_wait @rt_now @rt_wait
define available_externally hidden i64 @net_wait(ptr %0, i64 %1, i64 %2) #0 {
  %4 = call i64 @rt_now() nobuiltin nomerge nounwind
  %5 = icmp sgt i64 %2, %4
  br i1 %5, label %6, label %10

6:                                                ; preds = %3
  %7 = add i64 %2, 999999
  %8 = sub i64 %7, %4
  %9 = sdiv i64 %8, 1000000
  br label %10

10:                                               ; preds = %6, %3
  %11 = phi i64 [ %9, %6 ], [ 0, %3 ]
  %12 = call i64 @rt_wait(ptr %0, i64 %1, i64 %11) nobuiltin nomerge nounwind
  %13 = icmp slt i64 %12, 0
  %14 = select i1 %13, i64 -200002, i64 %12
  ret i64 %14
}
;;@net_would_block @rt_os
define available_externally hidden i1 @net_would_block(i64 %0) nofree norecurse nosync  willreturn memory(read, argmem: none, inaccessiblemem: none) #0 {
  %2 = load i64, ptr @rt_os, align 8
  %3 = icmp eq i64 %2, 0
  %4 = select i1 %3, i64 -11, i64 -35
  %5 = icmp eq i64 %0, %4
  ret i1 %5
}
;;@next_run
declare hidden ptr @next_run(i64, i64) nounwind
;;@nfolders
@nfolders = external hidden global [8 x i8], align 8
;;@now
@now = external hidden global [1 x i8], align 1
;;@now_
declare hidden i64 @now_() nounwind
;;@now_ms_
declare hidden i64 @now_ms_() nounwind
;;@nspare
@nspare = external hidden global [8 x i8], align 8
;;@ntables
@ntables = external hidden global [8 x i8], align 8
;;@oct
declare hidden ptr @oct(i64) nounwind
;;@open_file @cpath @rec_io @sys_open
define available_externally hidden i64 @open_file(ptr %0, i64 %1) #0 {
  %3 = call ptr @cpath(ptr %0) nobuiltin nomerge nounwind
  %4 = icmp eq ptr %3, null
  br i1 %4, label %8, label %5

5:                                                ; preds = %2
  %6 = call i64 @sys_open(ptr nonnull %3, i64 %1, i64 384) nobuiltin nomerge nounwind
  %7 = call i64 @rec_io(i64 %6) nobuiltin nomerge nounwind
  br label %8

8:                                                ; preds = %5, %2
  %9 = phi i64 [ %7, %5 ], [ -22, %2 ]
  ret i64 %9
}
;;@ord
declare hidden i64 @ord(ptr readonly) nounwind
;;@out_n
@out_n = external hidden global [8 x i8], align 8
;;@overflow @failc @rt.3976d2a6984e
define available_externally hidden void @overflow() noreturn #0 {
  call void @failc(ptr nonnull @rt.3976d2a6984e) nobuiltin nomerge noreturn
  unreachable
}
;;@parse_float
declare hidden ptr @parse_float(ptr) nounwind
;;@parse_int
declare hidden ptr @parse_int(ptr) nounwind
;;@parts_apart
declare hidden void @parts_apart(ptr, ptr readonly, i64, ptr, ptr readonly, ptr readonly) nounwind
;;@parts_back
declare hidden i64 @parts_back(ptr readonly, i64, i64) nounwind
;;@parts_drop
declare hidden void @parts_drop(ptr) nounwind
;;@parts_keep
define available_externally hidden ptr @parts_keep(ptr returned %0) nofree norecurse nosync  willreturn memory(argmem: readwrite) #0 {
  %2 = icmp eq ptr %0, null
  br i1 %2, label %7, label %3

3:                                                ; preds = %1
  %4 = getelementptr inbounds i8, ptr %0, i64 8
  %5 = load i64, ptr %4, align 8
  %6 = add i64 %5, 1
  store i64 %6, ptr %4, align 8
  br label %7

7:                                                ; preds = %3, %1
  ret ptr %0
}
;;@parts_of
declare hidden ptr @parts_of(ptr readonly, i64, ptr readonly) nounwind
;;@parts_ready
declare hidden void @parts_ready(ptr, i64, i64) nounwind
;;@parts_roots %struct.Part @rt_gc_scan
define available_externally hidden void @parts_roots(ptr %0) #0 {
  %2 = icmp eq ptr %0, null
  br i1 %2, label %7, label %3

3:                                                ; preds = %1
  %4 = getelementptr inbounds i8, ptr %0, i64 48
  %5 = load i64, ptr %0, align 8
  %6 = getelementptr inbounds %struct.Part, ptr %4, i64 %5
  call void @rt_gc_scan(ptr nonnull %4, ptr nonnull %6) nobuiltin nomerge nounwind
  br label %7

7:                                                ; preds = %3, %1
  ret void
}
;;@parts_share
declare hidden ptr @parts_share(ptr, ptr) nounwind
;;@peer_fd %struct.Peer @peers
define available_externally hidden i64 @peer_fd(i64 %0) nofree norecurse nosync  willreturn memory(read, inaccessiblemem: none) #0 {
  %2 = load ptr, ptr @peers, align 8
  %3 = getelementptr inbounds %struct.Peer, ptr %2, i64 %0
  %4 = load i64, ptr %3, align 8
  ret i64 %4
}
;;@peer_flush
declare hidden void @peer_flush(i64) nounwind
;;@peer_gone
declare hidden void @peer_gone(i64) nounwind
;;@peer_has_all %struct.Peer @peers
define available_externally hidden i1 @peer_has_all(i64 %0) nofree norecurse nosync  willreturn memory(read, inaccessiblemem: none) #0 {
  %2 = load ptr, ptr @peers, align 8
  %3 = getelementptr inbounds %struct.Peer, ptr %2, i64 %0
  %4 = load i64, ptr %3, align 8
  %5 = icmp slt i64 %4, 0
  br i1 %5, label %14, label %6

6:                                                ; preds = %1
  %7 = getelementptr inbounds i8, ptr %3, i64 8
  %8 = load ptr, ptr %7, align 8
  %9 = icmp eq ptr %8, null
  br i1 %9, label %10, label %14

10:                                               ; preds = %6
  %11 = getelementptr inbounds i8, ptr %3, i64 32
  %12 = load i64, ptr %11, align 8
  %13 = icmp eq i64 %12, 0
  br label %14

14:                                               ; preds = %10, %6, %1
  %15 = phi i1 [ true, %1 ], [ false, %6 ], [ %13, %10 ]
  ret i1 %15
}
;;@peer_new
declare hidden void @peer_new(i64, i64) nounwind
;;@peer_next
declare hidden i1 @peer_next(i64, ptr, ptr writeonly, ptr writeonly) nounwind
;;@peer_read
declare hidden i1 @peer_read(i64) nounwind
;;@peer_send
declare hidden void @peer_send(i64, ptr, i64, ptr) nounwind
;;@peer_waits %struct.Peer @peers
define available_externally hidden i1 @peer_waits(i64 %0) nofree norecurse nosync  willreturn memory(read, inaccessiblemem: none) #0 {
  %2 = load ptr, ptr @peers, align 8
  %3 = getelementptr inbounds %struct.Peer, ptr %2, i64 %0
  %4 = getelementptr inbounds i8, ptr %3, i64 8
  %5 = load ptr, ptr %4, align 8
  %6 = icmp ne ptr %5, null
  ret i1 %6
}
;;@peers
@peers = external hidden global [8 x i8], align 8
;;@piece_slow
declare hidden ptr @piece_slow(ptr, ptr, i64, i64) nounwind
;;@pl
@pl = external hidden global [3712 x i8], align 8
;;@places_empty @llvm.memset.p0.i64
define available_externally hidden void @places_empty(ptr writeonly %0, i64 %1) nofree norecurse nosync  willreturn memory(argmem: write) #0 {
  %3 = shl i64 %1, 3
  call void @llvm.memset.p0.i64(ptr align 8 %0, i8 0, i64 %3, i1 false)
  ret void
}
;;@play_again
declare hidden i1 @play_again() nounwind
;;@play_next
declare hidden void @play_next(ptr) nounwind
;;@play_ready %struct.Ev @pl
define available_externally hidden i1 @play_ready(i64 %0) nofree norecurse nosync  willreturn memory(read, inaccessiblemem: none) #0 {
  %2 = icmp sgt i64 %0, -1
  br i1 %2, label %3, label %14

3:                                                ; preds = %1
  %4 = load ptr, ptr getelementptr inbounds (i8, ptr @pl, i64 208), align 8
  %5 = getelementptr inbounds i8, ptr %4, i64 %0
  %6 = load i8, ptr %5, align 1
  %7 = zext i8 %6 to i32
  %8 = load ptr, ptr getelementptr inbounds (i8, ptr @pl, i64 8), align 8
  %9 = load i64, ptr getelementptr inbounds (i8, ptr @pl, i64 24), align 8
  %10 = getelementptr inbounds %struct.Ev, ptr %8, i64 %9
  %11 = getelementptr inbounds i8, ptr %10, i64 40
  %12 = load i32, ptr %11, align 8
  %13 = icmp eq i32 %12, %7
  br label %14

14:                                               ; preds = %3, %1
  %15 = phi i1 [ false, %1 ], [ %13, %3 ]
  ret i1 %15
}
;;@play_req_info
declare hidden void @play_req_info(i64, ptr readonly, ptr readonly, ptr readonly) nounwind
;;@play_step
declare hidden i64 @play_step(ptr readonly) nounwind
;;@play_unbegun
declare hidden ptr @play_unbegun(i64) nounwind
;;@play_unsynced
declare hidden i1 @play_unsynced(i64, i1 zeroext) nofree norecurse nosync nounwind memory(read, inaccessiblemem: none)
;;@program
@program = external hidden global [8 x i8], align 8
;;@program.1155
@program.1155 = external hidden global [8 x i8], align 8
;;@pw_again
define available_externally hidden void @pw_again(ptr writeonly %0) nofree norecurse nosync  willreturn memory(argmem: write) #0 {
  %2 = getelementptr inbounds i8, ptr %0, i64 8
  store i64 0, ptr %2, align 8
  ret void
}
;;@pw_begin_check
declare hidden ptr @pw_begin_check(ptr readonly, ptr readonly) nounwind
;;@pw_begin_hash
declare hidden ptr @pw_begin_hash(ptr readonly) nounwind
;;@pw_check
declare hidden i64 @pw_check(ptr readonly) nofree norecurse nosync nounwind willreturn memory(argmem: read)
;;@pw_finish
declare hidden void @pw_finish(ptr) nounwind
;;@pw_hash
declare hidden ptr @pw_hash(ptr readonly, ptr readonly returned) nounwind
;;@pw_hash_room @str_buf
define available_externally hidden ptr @pw_hash_room() #0 {
  %1 = alloca ptr, align 8
  %2 = call ptr @str_buf(i64 118, ptr nonnull %1) nobuiltin nomerge nounwind
  ret ptr %2
}
;;@pw_keep_token
declare hidden void @pw_keep_token(ptr) nounwind
;;@pw_token
declare hidden ptr @pw_token(i64) nofree norecurse nosync nounwind willreturn memory(readwrite, inaccessiblemem: none)
;;@quote
declare hidden ptr @quote(ptr readonly) nounwind
;;@quote_url_
declare hidden ptr @quote_url_(ptr readonly) nounwind
;;@random_bytes
declare hidden void @random_bytes(ptr, i64) nounwind
;;@random_token_
declare hidden ptr @random_token_(i64) nounwind
;;@rangeCount @failc @rt.0b6bfa6141d9
define available_externally hidden i64 @rangeCount(i64 %0, i64 %1, i64 %2) #0 {
  %4 = icmp sgt i64 %2, 0
  %5 = icmp slt i64 %0, %1
  %6 = and i1 %5, %4
  br i1 %6, label %7, label %12

7:                                                ; preds = %3
  %8 = xor i64 %0, -1
  %9 = add i64 %1, %8
  %10 = udiv i64 %9, %2
  %11 = add i64 %10, 1
  br label %25

12:                                               ; preds = %3
  %13 = icmp slt i64 %2, 0
  %14 = icmp sgt i64 %0, %1
  %15 = and i1 %14, %13
  br i1 %15, label %16, label %22

16:                                               ; preds = %12
  %17 = xor i64 %1, -1
  %18 = add i64 %0, %17
  %19 = sub i64 0, %2
  %20 = udiv i64 %18, %19
  %21 = add i64 %20, 1
  br label %25

22:                                               ; preds = %12
  %23 = icmp eq i64 %2, 0
  br i1 %23, label %24, label %25

24:                                               ; preds = %22
  call void @failc(ptr nonnull @rt.0b6bfa6141d9) nobuiltin nomerge noreturn nounwind
  unreachable

25:                                               ; preds = %22, %16, %7
  %26 = phi i64 [ %11, %7 ], [ %21, %16 ], [ 0, %22 ]
  ret i64 %26
}
;;@rangeList
declare hidden ptr @rangeList(i64, i64, i64) nounwind
;;@read_all_
declare hidden ptr @read_all_() nounwind
;;@read_def
declare hidden ptr @read_def(ptr) nounwind
;;@read_file
declare hidden ptr @read_file(ptr) nounwind
;;@read_line_
declare hidden ptr @read_line_() nounwind
;;@read_lines_
declare hidden ptr @read_lines_() nounwind
;;@read_type
declare hidden ptr @read_type(ptr) nounwind
;;@reader
@reader = external hidden global [8 x i8], align 8
;;@reader_alone %struct.Peer %struct.Words @jproc_ends @peers @view_reader_gone @words
define available_externally hidden void @reader_alone(i64 %0) #0 {
  %2 = load ptr, ptr @peers, align 8
  %3 = getelementptr inbounds %struct.Peer, ptr %2, i64 %0
  %4 = load i64, ptr %3, align 8
  %5 = icmp slt i64 %4, 0
  br i1 %5, label %6, label %10

6:                                                ; preds = %1
  call void @view_reader_gone(i64 %0) nobuiltin nomerge nounwind
  %7 = load ptr, ptr @words, align 8
  %8 = getelementptr inbounds %struct.Words, ptr %7, i64 %0
  store atomic i64 1073741824, ptr %8 monotonic, align 128
  %9 = getelementptr inbounds i8, ptr %8, i64 16
  store atomic i64 0, ptr %9 monotonic, align 16
  call void @jproc_ends(i64 %0, i64 0) nobuiltin nomerge nounwind
  br label %10

10:                                               ; preds = %6, %1
  ret void
}
;;@reader_gone %struct.Words @view_reader_gone @words
define available_externally hidden void @reader_gone(i64 %0) #0 {
  call void @view_reader_gone(i64 %0) nobuiltin nomerge nounwind
  %2 = load ptr, ptr @words, align 8
  %3 = getelementptr inbounds %struct.Words, ptr %2, i64 %0
  store atomic i64 1073741824, ptr %3 monotonic, align 128
  %4 = getelementptr inbounds i8, ptr %3, i64 16
  store atomic i64 0, ptr %4 monotonic, align 16
  ret void
}
;;@rec_again
declare hidden void @rec_again() nounwind
;;@rec_answer
declare hidden void @rec_answer(i64, i64, ptr readonly) nounwind
;;@rec_answering
declare hidden void @rec_answering(i64) nofree norecurse nosync nounwind memory(readwrite, argmem: read, inaccessiblemem: none)
;;@rec_args
declare hidden ptr @rec_args() nounwind
;;@rec_bytes
declare hidden void @rec_bytes(ptr, i64) nounwind
;;@rec_compact
declare hidden i1 @rec_compact() nofree norecurse nosync nounwind memory(readwrite, inaccessiblemem: none)
;;@rec_compacted
declare hidden void @rec_compacted(ptr) nounwind
;;@rec_date @pl @rec_on @w
define available_externally hidden void @rec_date(ptr %0) nofree norecurse nosync  willreturn memory(readwrite, inaccessiblemem: none) #0 {
  %2 = load i64, ptr @rec_on, align 8
  switch i64 %2, label %13 [
    i64 1, label %3
    i64 2, label %5
  ]

3:                                                ; preds = %1
  %4 = load i64, ptr %0, align 8
  store i64 %4, ptr getelementptr inbounds (i8, ptr @w, i64 42040), align 8
  br label %13

5:                                                ; preds = %1
  %6 = load i64, ptr getelementptr inbounds (i8, ptr @pl, i64 192), align 8
  %7 = icmp eq i64 %6, 0
  br i1 %7, label %8, label %11

8:                                                ; preds = %5
  %9 = load i64, ptr getelementptr inbounds (i8, ptr @pl, i64 168), align 8
  %10 = sdiv i64 %9, 1000
  br label %11

11:                                               ; preds = %8, %5
  %12 = phi i64 [ %10, %8 ], [ %6, %5 ]
  store i64 %12, ptr %0, align 8
  br label %13

13:                                               ; preds = %11, %3, %1
  ret void
}
;;@rec_done
declare hidden void @rec_done(i64, ptr readonly, i1 zeroext) nounwind
;;@rec_enter
declare hidden void @rec_enter(i64) nofree norecurse nosync nounwind willreturn memory(readwrite, argmem: read, inaccessiblemem: none)
;;@rec_env
declare hidden i1 @rec_env(ptr, ptr writeonly) nounwind
;;@rec_env_put
declare hidden void @rec_env_put(ptr readonly, ptr readonly) nounwind
;;@rec_every
declare hidden i64 @rec_every(i64) nounwind
;;@rec_failed
declare hidden void @rec_failed(ptr readonly) nounwind
;;@rec_fault
declare hidden i1 @rec_fault(i64) nounwind
;;@rec_fetch
declare hidden ptr @rec_fetch(ptr, ptr, ptr, ptr, double, i1 zeroext) nounwind
;;@rec_file
declare hidden i1 @rec_file(i32, ptr, ptr readonly, ptr writeonly) nounwind
;;@rec_file_put
declare hidden void @rec_file_put(i32, ptr, i64, ptr readonly, i64) nounwind
;;@rec_finish
declare hidden void @rec_finish() nounwind
;;@rec_hash
declare hidden i64 @rec_hash(ptr readonly, i64) nofree norecurse nosync nounwind memory(argmem: read)
;;@rec_io
declare hidden i64 @rec_io(i64) nounwind
;;@rec_known
declare hidden ptr @rec_known(i32) nounwind
;;@rec_leave @io_calls @pl @rec_on @rec_run @rt_limit @rt_limit_grow @rt_limit_one @rt_limit_words
define available_externally hidden void @rec_leave() nofree norecurse nosync  willreturn memory(readwrite, argmem: none, inaccessiblemem: none) #0 {
  store i64 0, ptr @io_calls, align 8
  store i64 0, ptr @rec_run, align 8
  %1 = load i64, ptr @rec_on, align 8
  %2 = icmp eq i64 %1, 2
  br i1 %2, label %3, label %16

3:                                                ; preds = %0
  %4 = load i8, ptr @pl, align 8
  %5 = trunc i8 %4 to i1
  %6 = load i64, ptr getelementptr inbounds (i8, ptr @pl, i64 120), align 8
  %7 = load i64, ptr getelementptr inbounds (i8, ptr @pl, i64 128), align 8
  %8 = load i64, ptr getelementptr inbounds (i8, ptr @pl, i64 136), align 8
  %9 = select i1 %5, i64 %6, i64 %8
  %10 = select i1 %5, i64 %7, i64 %8
  store i64 %9, ptr @rt_limit, align 8
  store i64 %10, ptr @rt_limit_one, align 8
  %11 = lshr i64 %9, 3
  %12 = sub i64 %9, %11
  store i64 %12, ptr @rt_limit_grow, align 8
  %13 = load ptr, ptr getelementptr inbounds (i8, ptr @pl, i64 152), align 8
  %14 = load ptr, ptr getelementptr inbounds (i8, ptr @pl, i64 160), align 8
  %15 = select i1 %5, ptr %13, ptr %14
  store ptr %15, ptr @rt_limit_words, align 8
  br label %16

16:                                               ; preds = %3, %0
  ret void
}
;;@rec_left
declare hidden void @rec_left(i1 zeroext) nounwind
;;@rec_loop
declare hidden void @rec_loop() nounwind
;;@rec_loop_end
declare hidden void @rec_loop_end() nounwind
;;@rec_memory
declare hidden ptr @rec_memory(ptr readonly, ptr) nounwind
;;@rec_on
@rec_on = external hidden global [8 x i8], align 8
;;@rec_op
@rec_op = external hidden global [4 x i8], align 4
;;@rec_opened
declare hidden void @rec_opened() nounwind
;;@rec_path
@rec_path = external hidden global [8 x i8], align 8
;;@rec_path_fail @rt.path_fail
define available_externally hidden void @rec_path_fail(ptr %0, i64 %1) noreturn #0 {
  call void @rt.path_fail(ptr %0, i64 %1) nobuiltin nomerge noreturn
  unreachable
}
;;@rec_req
declare hidden i64 @rec_req(i64, ptr, i64, ptr, i64, i64) nounwind
;;@rec_room
declare hidden void @rec_room() nounwind
;;@rec_run
@rec_run = external hidden global [8 x i8], align 8
;;@rec_salt
declare hidden void @rec_salt(ptr) nounwind
;;@rec_sent
declare hidden void @rec_sent(ptr readonly) nounwind
;;@rec_serve
declare hidden ptr @rec_serve(ptr) nounwind
;;@rec_sha
declare hidden ptr @rec_sha(ptr readonly, ptr readonly) nounwind
;;@rec_start
declare hidden void @rec_start() nounwind
;;@rec_step
declare hidden void @rec_step(i64) nounwind
;;@rec_stop
declare hidden void @rec_stop() nounwind
;;@rec_stored
declare hidden void @rec_stored(ptr, i64) nounwind
;;@rec_sync
declare hidden void @rec_sync(i1 zeroext) nounwind
;;@rec_table_all
declare hidden ptr @rec_table_all(ptr, i64, ptr) nounwind
;;@rec_table_count
declare hidden i64 @rec_table_count(ptr, i64, ptr) nounwind
;;@rec_table_find
declare hidden ptr @rec_table_find(ptr, i64, ptr) nounwind
;;@rec_table_get
declare hidden ptr @rec_table_get(ptr, i64) nounwind
;;@rec_table_list
declare hidden ptr @rec_table_list(ptr) nounwind
;;@rec_table_next
declare hidden ptr @rec_table_next(ptr, ptr) nounwind
;;@rec_table_part
declare hidden ptr @rec_table_part(ptr, i64, ptr, ptr) nounwind
;;@rec_table_slice
declare hidden ptr @rec_table_slice(ptr, i64, i64, i64, i64, i64) nounwind
;;@rec_text
declare hidden void @rec_text(i32, ptr readonly) nounwind
;;@rec_time
declare hidden void @rec_time(ptr, ptr) nounwind
;;@rec_token
declare hidden ptr @rec_token(i64) nounwind
;;@rec_turn
declare hidden void @rec_turn(i1 zeroext) nounwind
;;@rec_unbegun
declare hidden void @rec_unbegun(i64, ptr readonly) nounwind
;;@rec_wrote
declare hidden void @rec_wrote(ptr, i64) nounwind
;;@refill
declare hidden ptr @refill(i32, i32) nounwind
;;@reflexive
declare hidden i1 @reflexive(ptr, i64) nounwind
;;@remove_file
declare hidden void @remove_file(ptr) nounwind
;;@rest_a_moment
declare hidden void @rest_a_moment() nounwind
;;@reversed
declare hidden ptr @reversed(ptr readonly) nounwind
;;@roots_read
declare hidden i64 @roots_read(ptr readonly, ptr writeonly) nounwind
;;@roots_stamp
declare hidden i64 @roots_stamp() nounwind
;;@roots_system
declare hidden i1 @roots_system() nofree norecurse nosync nounwind memory(read, inaccessiblemem: none)
;;@roots_system_check
declare hidden i32 @roots_system_check(ptr readonly, i64, ptr readonly) nounwind
;;@roots_system_open
declare hidden i1 @roots_system_open(ptr readonly, ptr writeonly) nounwind
;;@roots_system_status @mac_status
define available_externally hidden i64 @roots_system_status() nofree norecurse nosync  willreturn memory(read, argmem: none, inaccessiblemem: none) #0 {
  %1 = load i64, ptr @mac_status, align 8
  ret i64 %1
}
;;@roundInt @failf @math_RoundToEven @rt.791fb9329f0c @showFloat
define available_externally hidden i64 @roundInt(double %0) #0 {
  %2 = call double @math_RoundToEven(double %0) nobuiltin nomerge nounwind
  %3 = fcmp oge double %2, 0xC3E0000000000000
  %4 = fcmp olt double %2, 0x43E0000000000000
  %5 = and i1 %3, %4
  br i1 %5, label %8, label %6

6:                                                ; preds = %1
  %7 = call ptr @showFloat(double %2) nobuiltin nomerge nounwind
  call void (ptr, ...) @failf(ptr nonnull @rt.791fb9329f0c, ptr %7) nobuiltin nomerge noreturn
  unreachable

8:                                                ; preds = %1
  %9 = fptosi double %2 to i64
  ret i64 %9
}
;;@roundIntTo
declare hidden i64 @roundIntTo(i64, i64) nounwind
;;@roundTo
declare hidden double @roundTo(double, i64) nounwind
;;@rows_copy
declare hidden void @rows_copy(ptr, ptr) nounwind
;;@rows_hold
declare hidden i1 @rows_hold(ptr readonly, ptr readonly) nofree norecurse nosync nounwind memory(read, inaccessiblemem: none)
;;@rt.020840743ad0
@rt.020840743ad0 = private unnamed_addr constant [16 x i8] c"is out of range\00", align 1
;;@rt.05fd38b02b1d
@rt.05fd38b02b1d = private unnamed_addr constant [23 x i8] c" must be true or false\00", align 1
;;@rt.0b6bfa6141d9
@rt.0b6bfa6141d9 = private unnamed_addr constant [30 x i8] c"the step of range cannot be 0\00", align 1
;;@rt.143b04d3d0ad
@rt.143b04d3d0ad = private unnamed_addr constant [17 x i8] c"division by zero\00", align 1
;;@rt.18540ed4e1da
@rt.18540ed4e1da = private unnamed_addr constant [7 x i8] c"[%s]%s\00", align 1
;;@rt.1a83bad481e1
@rt.1a83bad481e1 = private unnamed_addr constant [27 x i8] c"isqrt of a negative number\00", align 1
;;@rt.1b328fb526d9
@rt.1b328fb526d9 = private unnamed_addr constant [3 x i8] c"[[\00", align 1
;;@rt.1b55098d0ad5
@rt.1b55098d0ad5 = private unnamed_addr constant [9 x i8] c"a string\00", align 1
;;@rt.20fb8ff86bbc
@rt.20fb8ff86bbc = private unnamed_addr constant [49 x i8] c"empty separator (use list(s) for the characters)\00", align 1
;;@rt.2f814e290ebc
@rt.2f814e290ebc = private unnamed_addr constant [19 x i8] c"must be at most %s\00", align 1
;;@rt.31957e4d0573
@rt.31957e4d0573 = private unnamed_addr constant [3 x i8] c", \00", align 1
;;@rt.33fbb9c42255
@rt.33fbb9c42255 = private unnamed_addr constant [8 x i8] c"[%d] %s\00", align 1
;;@rt.349d6732efdb
@rt.349d6732efdb = private unnamed_addr constant [2 x i8] c" \00", align 1
;;@rt.36d1d06ffd68
@rt.36d1d06ffd68 = private unnamed_addr constant [2 x i8] c"]\00", align 1
;;@rt.3976d2a6984e
@rt.3976d2a6984e = private unnamed_addr constant [45 x i8] c"integer overflow (use big for larger values)\00", align 1
;;@rt.493c782e6982
@rt.493c782e6982 = private unnamed_addr constant [33 x i8] c"the value does not fit in an int\00", align 1
;;@rt.550af451d753
@rt.550af451d753 = private unnamed_addr constant [3 x i8] c"%d\00", align 1
;;@rt.55be21a98b62
@rt.55be21a98b62 = private unnamed_addr constant [1 x i8] zeroinitializer, align 1
;;@rt.5787dadd138d
@rt.5787dadd138d = private unnamed_addr constant [23 x i8] c"pop from an empty list\00", align 1
;;@rt.5eb7c5a7b154
@rt.5eb7c5a7b154 = private unnamed_addr constant [20 x i8] c"must be at least %s\00", align 1
;;@rt.63235355a14f
@rt.63235355a14f = private unnamed_addr constant [10 x i8] c"an object\00", align 1
;;@rt.634d6c02a960
@rt.634d6c02a960 = private unnamed_addr constant [57 x i8] c"The program did not start and the data was not changed.\0A\00", align 1
;;@rt.6aef9f35e7ac
@rt.6aef9f35e7ac = private unnamed_addr constant [7 x i8] c"%s: %s\00", align 1
;;@rt.6e53f5b067ef
@rt.6e53f5b067ef = private unnamed_addr constant [28 x i8] c"chr: %d is not a code point\00", align 1
;;@rt.73a6ebdea97c
@rt.73a6ebdea97c = private unnamed_addr constant [29 x i8] c"JSON: line %d, column %d: %c\00", align 1
;;@rt.791fb9329f0c
@rt.791fb9329f0c = private unnamed_addr constant [25 x i8] c"cannot convert %s to int\00", align 1
;;@rt.7b9b5237e255
@rt.7b9b5237e255 = private unnamed_addr constant [24 x i8] c"index out of range [%d]\00", align 1
;;@rt.7e3f9833c904
@rt.7e3f9833c904 = private unnamed_addr constant [3 x i8] c"]\0A\00", align 1
;;@rt.7e6f2af894b7
@rt.7e6f2af894b7 = private unnamed_addr constant [75 x i8] c"The program did not start, but the data has been written in its new form.\0A\00", align 1
;;@rt.7efac2ce1859
@rt.7efac2ce1859 = private unnamed_addr constant [22 x i8] c"must be from %s to %s\00", align 1
;;@rt.843fe3a596de
@rt.843fe3a596de = private unnamed_addr constant [18 x i8] c"the value is none\00", align 1
;;@rt.8da3826ed90b
@rt.8da3826ed90b = private unnamed_addr constant [31 x i8] c"JSON: line %d, column %d: %c%s\00", align 1
;;@rt.913f49cf1f44
@rt.913f49cf1f44 = private unnamed_addr constant [6 x i8] c"%d MB\00", align 1
;;@rt.950a6b27eb3c
@rt.950a6b27eb3c = private unnamed_addr constant [12 x i8] c" is missing\00", align 1
;;@rt.9788ebfb7682
@rt.9788ebfb7682 = private unnamed_addr constant [6 x i8] c"false\00", align 1
;;@rt.9bea430be722
@rt.9bea430be722 = private unnamed_addr constant [22 x i8] c"the body is too large\00", align 1
;;@rt.9c8c2dd49c72
@rt.9c8c2dd49c72 = private unnamed_addr constant [72 x i8] c"the map or set changed size during the loop (loop over a copy: list(m))\00", align 1
;;@rt.af4e0a7d2475
@rt.af4e0a7d2475 = private unnamed_addr constant [46 x i8] c"the file name has a character with the code 0\00", align 1
;;@rt.b69d65198a6e
@rt.b69d65198a6e = private unnamed_addr constant [5 x i8] c"none\00", align 1
;;@rt.b7059f0dc13f
@rt.b7059f0dc13f = private unnamed_addr constant [109 x i8] c"%s: %s\0A    `zepto repair %s` writes a copy without the lines that cannot be read and says what it left out.\0A\00", align 1
;;@rt.b94f4f898edd
@rt.b94f4f898edd = private unnamed_addr constant [5 x i8] c"HEAD\00", align 1
;;@rt.bad_index @failf @rt.e9b01d8adada
define internal void @rt.bad_index(i64 %0, i64 %1) noreturn #0 {
  call void (ptr, ...) @failf(ptr nonnull @rt.e9b01d8adada, i64 %0, i64 %1) nobuiltin nomerge noreturn nounwind
  unreachable
}
;;@rt.bad_index_i64 @rt.bad_index
define internal void @rt.bad_index_i64(i64 %0, i64 %1) cold noreturn #0 {
  call void @rt.bad_index(i64 %0, i64 %1) nobuiltin nomerge noreturn
  unreachable
}
;;@rt.bad_index_str @rt.bad_index
define internal void @rt.bad_index_str(i64 %0, i64 %1) cold noreturn #0 {
  call void @rt.bad_index(i64 %0, i64 %1) nobuiltin nomerge noreturn
  unreachable
}
;;@rt.bb0a056da19c
@rt.bb0a056da19c = private unnamed_addr constant [26 x i8] c"sqrt of a negative number\00", align 1
;;@rt.by_id_of_view @byid_get @flat_get @rt.own_of_view @view_on
define internal ptr @rt.by_id_of_view(ptr %0, i64 %1) #0 {
  %3 = getelementptr inbounds i8, ptr %0, i64 40
  %4 = load i64, ptr %3, align 8
  %5 = icmp sgt i64 %1, %4
  br i1 %5, label %14, label %6

6:                                                ; preds = %2
  %7 = getelementptr inbounds i8, ptr %0, i64 8
  %8 = load i8, ptr @view_on, align 1
  %9 = trunc i8 %8 to i1
  br i1 %9, label %10, label %12, !prof !{!"branch_weights", i32 1, i32 2000}

10:                                               ; preds = %6
  %11 = call ptr @byid_get(ptr nonnull %7, i64 %1) nobuiltin nomerge nounwind
  br label %14

12:                                               ; preds = %6
  %13 = call ptr @flat_get(ptr nonnull %7, i64 %1) nobuiltin nomerge nounwind
  br label %14

14:                                               ; preds = %12, %10, %2
  %15 = phi ptr [ null, %2 ], [ %11, %10 ], [ %13, %12 ]
  %16 = call ptr @rt.own_of_view(ptr nonnull %0, ptr %15) nobuiltin nomerge
  ret ptr %16
}
;;@rt.c03c21f03464
@rt.c03c21f03464 = private unnamed_addr constant [4 x i8] c", [\00", align 1
;;@rt.c2cfa11f236f
@rt.c2cfa11f236f = private unnamed_addr constant [29 x i16] [i16 16, i16 16, i16 24, i16 32, i16 40, i16 48, i16 56, i16 64, i16 80, i16 96, i16 112, i16 128, i16 160, i16 192, i16 224, i16 256, i16 320, i16 384, i16 448, i16 512, i16 640, i16 768, i16 1024, i16 1360, i16 2048, i16 2720, i16 4096, i16 5456, i16 8192], align 2
;;@rt.c3d24b5e0a39
@rt.c3d24b5e0a39 = private unnamed_addr constant [12 x i8] c"unreachable\00", align 1
;;@rt.cc908e781a50
@rt.cc908e781a50 = private unnamed_addr constant [7 x i8] c"[%d]%s\00", align 1
;;@rt.ce6245b502b3
@rt.ce6245b502b3 = private unnamed_addr constant [27 x i8] c"expected %d values, got %d\00", align 1
;;@rt.changed @failc @rt.9c8c2dd49c72
define internal void @rt.changed() noreturn #0 {
  call void @failc(ptr nonnull @rt.9c8c2dd49c72) nobuiltin nomerge noreturn nounwind
  unreachable
}
;;@rt.d428402e0676
@rt.d428402e0676 = private unnamed_addr constant [14 x i8] c"out of memory\00", align 1
;;@rt.df370b759a4a
@rt.df370b759a4a = private unnamed_addr constant [5 x i8] c"true\00", align 1
;;@rt.drop.1418 @shared_base @shared_bytes @store_free
define internal void @rt.drop.1418(ptr readnone %0, ptr %1) #0 {
  %3 = load ptr, ptr @shared_base, align 8
  %4 = ptrtoint ptr %1 to i64
  %5 = ptrtoint ptr %3 to i64
  %6 = sub i64 %4, %5
  %7 = load i64, ptr @shared_bytes, align 8
  %8 = icmp ult i64 %6, %7
  br i1 %8, label %10, label %9

9:                                                ; preds = %2
  call void @store_free(ptr %1) nobuiltin nomerge nounwind
  br label %10

10:                                               ; preds = %9, %2
  ret void
}
;;@rt.e03326edbe53
@rt.e03326edbe53 = private unnamed_addr constant [68 x i8] c" is missing in the query string (a field of the form is read with `\00", align 1
;;@rt.e07e6784ac9a
@rt.e07e6784ac9a = private unnamed_addr constant [26 x i8] c"the file name is too long\00", align 1
;;@rt.e3cb9f1f5539
@rt.e3cb9f1f5539 = private unnamed_addr constant [9 x i8] c"errno %d\00", align 1
;;@rt.e4db0cc22bb0
@rt.e4db0cc22bb0 = private unnamed_addr constant [57 x i8] c"internal error: a list with elements of %d bytes, not %d\00", align 1
;;@rt.e9b01d8adada
@rt.e9b01d8adada = private unnamed_addr constant [39 x i8] c"index out of range [%d] with length %d\00", align 1
;;@rt.ed39e90f6c10
@rt.ed39e90f6c10 = private unnamed_addr constant [21 x i8] c"negative shift count\00", align 1
;;@rt.ee08f2692f7b
@rt.ee08f2692f7b = private unnamed_addr constant [6 x i8] c"%d GB\00", align 1
;;@rt.ee1e7a69d7e0
@rt.ee1e7a69d7e0 = private unnamed_addr constant [17 x i8] c"bad query string\00", align 1
;;@rt.errno_text @errno_darwin @errno_linux @rt.55be21a98b62 @rt.e3cb9f1f5539 @rt_os @rt_sprintf @str_c
define internal ptr @rt.errno_text(i64 %0) #0 {
  %2 = load i64, ptr @rt_os, align 8
  %3 = icmp eq i64 %2, 0
  %4 = add i64 %0, -1
  %5 = icmp ult i64 %4, 133
  %6 = and i1 %5, %3
  %7 = getelementptr inbounds [50 x i8], ptr @errno_linux, i64 %0
  %8 = select i1 %6, ptr %7, ptr @rt.55be21a98b62
  %9 = icmp ne i64 %2, 0
  %10 = icmp ult i64 %4, 106
  %11 = and i1 %10, %9
  %12 = getelementptr inbounds [50 x i8], ptr @errno_darwin, i64 %0
  %13 = select i1 %11, ptr %12, ptr %8
  %14 = load i8, ptr %13, align 1
  %15 = icmp eq i8 %14, 0
  br i1 %15, label %16, label %18

16:                                               ; preds = %1
  %17 = call ptr (ptr, ...) @rt_sprintf(ptr nonnull @rt.e3cb9f1f5539, i64 %0) nobuiltin nomerge nounwind
  br label %20

18:                                               ; preds = %1
  %19 = call ptr @str_c(ptr nonnull %13) nobuiltin nomerge nounwind
  br label %20

20:                                               ; preds = %18, %16
  %21 = phi ptr [ %19, %18 ], [ %17, %16 ]
  ret ptr %21
}
;;@rt.f09f3b3678b9
@rt.f09f3b3678b9 = private unnamed_addr constant [44 x i8] c"native: this program was linked without TLS\00", align 1
;;@rt.f10cc3ad8a10
@rt.f10cc3ad8a10 = private unnamed_addr constant [13 x i8] c": T = body`)\00", align 1
;;@rt.f88bc66d7847
@rt.f88bc66d7847 = private unnamed_addr constant [24 x i8] c"negative slice bound %d\00", align 1
;;@rt.own_of_view @rt_no_memory @shared_base @shared_bytes @view_direct @view_own
define internal ptr @rt.own_of_view(ptr %0, ptr %1) #0 {
  %3 = icmp eq ptr %1, null
  br i1 %3, label %18, label %4

4:                                                ; preds = %2
  %5 = load ptr, ptr @shared_base, align 8
  %6 = ptrtoint ptr %1 to i64
  %7 = ptrtoint ptr %5 to i64
  %8 = sub i64 %6, %7
  %9 = load i64, ptr @shared_bytes, align 8
  %10 = icmp uge i64 %8, %9
  %11 = load i8, ptr @view_direct, align 1
  %12 = trunc i8 %11 to i1
  %13 = select i1 %10, i1 true, i1 %12
  br i1 %13, label %18, label %14

14:                                               ; preds = %4
  %15 = call ptr @view_own(ptr %0, ptr nonnull %1) nobuiltin nomerge nounwind
  %16 = icmp eq ptr %15, null
  br i1 %16, label %17, label %18

17:                                               ; preds = %14
  call void @rt_no_memory() nobuiltin nomerge noreturn nounwind
  unreachable

18:                                               ; preds = %14, %4, %2
  %19 = phi ptr [ null, %2 ], [ %15, %14 ], [ %1, %4 ]
  ret ptr %19
}
;;@rt.path_fail @failStatus @failf @rec_file_put @rec_op @rec_path @rec_run @rt.6aef9f35e7ac @rt.af4e0a7d2475 @rt.e07e6784ac9a @rt.errno_text @rt_in_route @rt_os @str_new
define internal void @rt.path_fail(ptr %0, i64 %1) noreturn #0 {
  %3 = load i64, ptr @rec_run, align 8
  %4 = icmp ne i64 %3, 0
  %5 = load ptr, ptr @rec_path, align 8
  %6 = icmp ne ptr %5, null
  %7 = select i1 %4, i1 %6, i1 false
  br i1 %7, label %8, label %12

8:                                                ; preds = %2
  %9 = load i32, ptr @rec_op, align 4
  %10 = icmp eq ptr %0, %5
  %11 = select i1 %10, ptr null, ptr %0
  call void @rec_file_put(i32 %9, ptr nonnull %5, i64 %1, ptr %11, i64 0) nobuiltin nomerge nounwind
  br label %12

12:                                               ; preds = %8, %2
  %13 = load i8, ptr @rt_in_route, align 1
  %14 = trunc i8 %13 to i1
  br i1 %14, label %15, label %38

15:                                               ; preds = %12
  %16 = load i64, ptr @rt_os, align 8
  %17 = icmp eq i64 %16, 0
  %18 = select i1 %17, i64 36, i64 63
  %19 = icmp eq i64 %1, %18
  br i1 %19, label %26, label %20

20:                                               ; preds = %15
  %21 = load i64, ptr %0, align 8
  %22 = icmp sgt i64 %21, 0
  br i1 %22, label %23, label %38

23:                                               ; preds = %20
  %24 = getelementptr inbounds i8, ptr %0, i64 8
  %25 = load ptr, ptr %24, align 8
  br label %31

26:                                               ; preds = %15
  %27 = call ptr @str_new(ptr nonnull @rt.e07e6784ac9a, i64 25) nobuiltin nomerge nounwind
  call void @failStatus(i64 400, ptr %27) nobuiltin nomerge noreturn nounwind
  unreachable

28:                                               ; preds = %31
  %29 = add nuw nsw i64 %32, 1
  %30 = icmp eq i64 %29, %21
  br i1 %30, label %38, label %31

31:                                               ; preds = %28, %23
  %32 = phi i64 [ 0, %23 ], [ %29, %28 ]
  %33 = getelementptr inbounds i8, ptr %25, i64 %32
  %34 = load i8, ptr %33, align 1
  %35 = icmp eq i8 %34, 0
  br i1 %35, label %36, label %28

36:                                               ; preds = %31
  %37 = call ptr @str_new(ptr nonnull @rt.af4e0a7d2475, i64 45) nobuiltin nomerge nounwind
  call void @failStatus(i64 400, ptr %37) nobuiltin nomerge noreturn nounwind
  unreachable

38:                                               ; preds = %28, %20, %12
  %39 = call ptr @rt.errno_text(i64 %1) nobuiltin nomerge
  call void (ptr, ...) @failf(ptr nonnull @rt.6aef9f35e7ac, ptr %0, ptr %39) nobuiltin nomerge noreturn nounwind
  unreachable
}
;;@rt.ready.1419 @nspare @spare.1420 @store_alloc
define internal i1 @rt.ready.1419(ptr readnone %0, i64 %1) #0 {
  %3 = load i64, ptr @nspare, align 8
  %4 = icmp slt i64 %3, %1
  br i1 %4, label %5, label %13

5:                                                ; preds = %10, %2
  %6 = call ptr @store_alloc(i64 1088) nobuiltin nomerge nounwind
  %7 = load i64, ptr @nspare, align 8
  %8 = getelementptr inbounds ptr, ptr @spare.1420, i64 %7
  store ptr %6, ptr %8, align 8
  %9 = icmp ne ptr %6, null
  br i1 %9, label %10, label %13

10:                                               ; preds = %5
  %11 = add i64 %7, 1
  store i64 %11, ptr @nspare, align 8
  %12 = icmp slt i64 %11, %1
  br i1 %12, label %5, label %13

13:                                               ; preds = %10, %5, %2
  %14 = phi i1 [ true, %2 ], [ %9, %10 ], [ %9, %5 ]
  ret i1 %14
}
;;@rt.rnum
define internal void @rt.rnum(ptr nonnull %0) nofree norecurse nosync  memory(read, argmem: readwrite, inaccessiblemem: none) #0 {
  %2 = getelementptr inbounds i8, ptr %0, i64 8
  %3 = load ptr, ptr %2, align 8
  %4 = load ptr, ptr %0, align 8
  %5 = icmp ult ptr %4, %3
  br i1 %5, label %11, label %17

6:                                                ; preds = %11
  %7 = add nuw nsw i64 %12, 7
  %8 = icmp ult ptr %14, %3
  %9 = icmp ult i64 %12, 57
  %10 = select i1 %8, i1 %9, i1 false
  br i1 %10, label %11, label %17

11:                                               ; preds = %6, %1
  %12 = phi i64 [ %7, %6 ], [ 0, %1 ]
  %13 = phi ptr [ %14, %6 ], [ %4, %1 ]
  %14 = getelementptr inbounds i8, ptr %13, i64 1
  store ptr %14, ptr %0, align 8
  %15 = load i8, ptr %13, align 1
  %16 = icmp slt i8 %15, 0
  br i1 %16, label %6, label %17

17:                                               ; preds = %11, %6, %1
  ret void
}
;;@rt.take.1417 @nspare @rt_gc_dead @spare.1420 @store_alloc @store_alloc_now
define internal ptr @rt.take.1417(ptr readnone %0, i64 %1) #0 {
  %3 = load ptr, ptr @rt_gc_dead, align 8
  %4 = icmp eq ptr %3, null
  br i1 %4, label %7, label %5

5:                                                ; preds = %2
  %6 = call ptr @store_alloc_now(i64 %1) nobuiltin nomerge nounwind
  br label %9

7:                                                ; preds = %2
  %8 = call ptr @store_alloc(i64 %1) nobuiltin nomerge nounwind
  br label %9

9:                                                ; preds = %7, %5
  %10 = phi ptr [ %6, %5 ], [ %8, %7 ]
  %11 = icmp eq ptr %10, null
  br i1 %11, label %12, label %17

12:                                               ; preds = %9
  %13 = load i64, ptr @nspare, align 8
  %14 = add i64 %13, -1
  store i64 %14, ptr @nspare, align 8
  %15 = getelementptr inbounds ptr, ptr @spare.1420, i64 %14
  %16 = load ptr, ptr %15, align 8
  store ptr null, ptr %15, align 8
  br label %17

17:                                               ; preds = %12, %9
  %18 = phi ptr [ %10, %9 ], [ %16, %12 ]
  ret ptr %18
}
;;@rt_alloc %struct.Record @alloc_slow @bump @class_of @next_run @refill @rt_arena_on @runs
define available_externally hidden ptr @rt_alloc(i64 %0, i32 %1) #0 {
  %3 = add i64 %0, -1
  %4 = lshr i64 %3, 3
  %5 = load i8, ptr @rt_arena_on, align 1
  %6 = zext nneg i8 %5 to i32
  %7 = icmp ugt i64 %3, 63
  %8 = zext i1 %7 to i32
  %9 = or i32 %6, %8
  %10 = icmp eq i32 %9, 0
  br i1 %10, label %23, label %11, !prof !{!"branch_weights", i32 2000, i32 1}

11:                                               ; preds = %2
  %12 = icmp ugt i64 %3, 8191
  %13 = zext i1 %12 to i32
  %14 = or i32 %6, %13
  %15 = icmp eq i32 %14, 0
  br i1 %15, label %18, label %16, !prof !{!"branch_weights", i32 2000, i32 1}

16:                                               ; preds = %11
  %17 = call ptr @alloc_slow(i64 %0, i32 %1) nobuiltin nomerge
  br label %49

18:                                               ; preds = %11
  %19 = getelementptr inbounds i8, ptr @class_of, i64 %4
  %20 = getelementptr inbounds i8, ptr %19, i64 1
  %21 = load i8, ptr %20, align 1
  %22 = zext i8 %21 to i64
  br label %23

23:                                               ; preds = %18, %2
  %24 = phi i64 [ %22, %18 ], [ %4, %2 ]
  %25 = icmp ne i32 %1, 0
  %26 = zext i1 %25 to i32
  %27 = zext i1 %25 to i64
  %28 = getelementptr inbounds [2 x %struct.Record], ptr @bump, i64 %24
  %29 = getelementptr inbounds %struct.Record, ptr %28, i64 %27
  %30 = load i64, ptr %29, align 8
  %31 = getelementptr inbounds i8, ptr %29, i64 16
  %32 = load i64, ptr %31, align 8
  %33 = add i64 %32, %30
  %34 = getelementptr inbounds i8, ptr %29, i64 8
  %35 = load volatile i64, ptr %34, align 8
  %36 = icmp ugt i64 %33, %35
  br i1 %36, label %39, label %37, !prof !{!"branch_weights", i32 1, i32 2000}

37:                                               ; preds = %23
  store i64 %33, ptr %29, align 8
  %38 = inttoptr i64 %30 to ptr
  br label %49

39:                                               ; preds = %23
  %40 = getelementptr inbounds [2 x ptr], ptr @runs, i64 %24
  %41 = getelementptr inbounds ptr, ptr %40, i64 %27
  %42 = load ptr, ptr %41, align 8
  %43 = icmp eq ptr %42, null
  br i1 %43, label %46, label %44

44:                                               ; preds = %39
  %45 = call ptr @next_run(i64 %24, i64 %27) nobuiltin nomerge
  br label %49

46:                                               ; preds = %39
  %47 = trunc i64 %24 to i32
  %48 = call ptr @refill(i32 %47, i32 %26) nobuiltin nomerge
  br label %49

49:                                               ; preds = %46, %44, %37, %16
  %50 = phi ptr [ %17, %16 ], [ %38, %37 ], [ %45, %44 ], [ %48, %46 ]
  ret ptr %50
}
;;@rt_arena_begin
declare hidden i64 @rt_arena_begin() nounwind
;;@rt_arena_end
declare hidden void @rt_arena_end(i64) nounwind
;;@rt_arena_on
@rt_arena_on = external hidden global [1 x i8], align 1
;;@rt_argc
@rt_argc = external hidden global [8 x i8], align 8
;;@rt_argv
@rt_argv = external hidden global [8 x i8], align 8
;;@rt_assert_fail
declare hidden void @rt_assert_fail(ptr, ptr, i64, ptr, ptr, i64) noreturn nounwind
;;@rt_bad_bound @failf @rt.f88bc66d7847
define available_externally hidden void @rt_bad_bound(i64 %0) noreturn #0 {
  call void (ptr, ...) @failf(ptr nonnull @rt.f88bc66d7847, i64 %0) nobuiltin nomerge noreturn nounwind
  unreachable
}
;;@rt_bad_index @badIndex
define available_externally hidden void @rt_bad_index(ptr readonly %0, i64 %1) noreturn #0 {
  %3 = load i64, ptr %0, align 8
  call void @badIndex(i64 %1, i64 %3) nobuiltin nomerge noreturn nounwind
  unreachable
}
;;@rt_begins
declare hidden ptr @rt_begins(ptr) nofree norecurse nosync nounwind memory(read, inaccessiblemem: none)
;;@rt_bounds
declare hidden void @rt_bounds(i64, i64, i64, i64, i64, i64, ptr writeonly, ptr writeonly) nounwind
;;@rt_box @rt_alloc
define available_externally hidden ptr @rt_box(i64 %0) #0 {
  %2 = call ptr @rt_alloc(i64 8, i32 0) nobuiltin nomerge nounwind
  store i64 %0, ptr %2, align 8
  ret ptr %2
}
;;@rt_carry
declare hidden void @rt_carry(ptr, ptr, i64, i64) nounwind
;;@rt_cat
declare hidden ptr @rt_cat(ptr readonly, ptr readonly) nounwind
;;@rt_cat_at @strCat_at
define available_externally hidden ptr @rt_cat_at(ptr %0, ptr %1, ptr %2) #0 {
  %4 = call ptr @strCat_at(ptr %0, ptr %1, ptr %2) nobuiltin nomerge
  ret ptr %4
}
;;@rt_cat_forget
declare hidden void @rt_cat_forget(ptr readnone, ptr readnone) nofree norecurse nosync nounwind willreturn memory(readwrite, argmem: none, inaccessiblemem: none)
;;@rt_cat_swap
declare hidden void @rt_cat_swap(ptr) nofree norecurse nosync nounwind willreturn memory(readwrite, inaccessiblemem: none)
;;@rt_catch_alrm
declare hidden void @rt_catch_alrm() nounwind
;;@rt_catch_overflow
declare hidden void @rt_catch_overflow() nounwind
;;@rt_clock_linux
declare hidden void @rt_clock_linux(i64, ptr) nounwind
;;@rt_cmp
declare hidden i64 @rt_cmp(ptr readonly, i64, i64) nounwind
;;@rt_coro_prep
declare hidden ptr @rt_coro_prep(ptr writeonly, ptr, ptr) nounwind memory(argmem: write)
;;@rt_eq
declare hidden i64 @rt_eq(ptr readonly, i64, i64) nounwind
;;@rt_err_str
declare hidden void @rt_err_str(ptr readonly) nounwind
;;@rt_errno_name @errno_darwin @errno_linux @rt.55be21a98b62 @rt_os
define available_externally hidden ptr @rt_errno_name(i64 %0) nofree norecurse nosync  willreturn memory(read, argmem: none, inaccessiblemem: none) #0 {
  %2 = load i64, ptr @rt_os, align 8
  %3 = icmp eq i64 %2, 0
  %4 = add i64 %0, -1
  %5 = icmp ult i64 %4, 133
  %6 = and i1 %5, %3
  %7 = getelementptr inbounds [50 x i8], ptr @errno_linux, i64 %0
  %8 = select i1 %6, ptr %7, ptr @rt.55be21a98b62
  %9 = icmp ne i64 %2, 0
  %10 = icmp ult i64 %4, 106
  %11 = and i1 %10, %9
  %12 = getelementptr inbounds [50 x i8], ptr @errno_darwin, i64 %0
  %13 = select i1 %11, ptr %12, ptr %8
  ret ptr %13
}
;;@rt_errno_text @errno_darwin @errno_linux @rt.55be21a98b62 @rt.e3cb9f1f5539 @rt_os @rt_sprintf @str_c
define available_externally hidden ptr @rt_errno_text(i64 %0) #0 {
  %2 = load i64, ptr @rt_os, align 8
  %3 = icmp eq i64 %2, 0
  %4 = add i64 %0, -1
  %5 = icmp ult i64 %4, 133
  %6 = and i1 %5, %3
  %7 = getelementptr inbounds [50 x i8], ptr @errno_linux, i64 %0
  %8 = select i1 %6, ptr %7, ptr @rt.55be21a98b62
  %9 = icmp ne i64 %2, 0
  %10 = icmp ult i64 %4, 106
  %11 = and i1 %10, %9
  %12 = getelementptr inbounds [50 x i8], ptr @errno_darwin, i64 %0
  %13 = select i1 %11, ptr %12, ptr %8
  %14 = load i8, ptr %13, align 1
  %15 = icmp eq i8 %14, 0
  br i1 %15, label %16, label %18

16:                                               ; preds = %1
  %17 = call ptr (ptr, ...) @rt_sprintf(ptr nonnull @rt.e3cb9f1f5539, i64 %0) nobuiltin nomerge nounwind
  br label %20

18:                                               ; preds = %1
  %19 = call ptr @str_c(ptr nonnull %13) nobuiltin nomerge nounwind
  br label %20

20:                                               ; preds = %18, %16
  %21 = phi ptr [ %19, %18 ], [ %17, %16 ]
  ret ptr %21
}
;;@rt_extend
declare hidden i1 @rt_extend(ptr, i64, i64) nounwind
;;@rt_fail_has
@rt_fail_has = external hidden global [8 x i8], align 8
;;@rt_fail_status
@rt_fail_status = external hidden global [8 x i8], align 8
;;@rt_fetch_changed
@rt_fetch_changed = external hidden global [8 x i8], align 8
;;@rt_fetch_test @fakes @in_test
define available_externally hidden void @rt_fetch_test() nofree norecurse nosync  willreturn memory(write, argmem: none, inaccessiblemem: none) #0 {
  store i1 true, ptr @in_test, align 1
  store ptr null, ptr @fakes, align 8
  ret void
}
;;@rt_fork
declare hidden i64 @rt_fork() nounwind
;;@rt_free_block
declare hidden void @rt_free_block(ptr, i64) nounwind
;;@rt_gc
declare hidden void @rt_gc()
;;@rt_gc_dead
@rt_gc_dead = external hidden global [8 x i8], align 8
;;@rt_gc_for @went_on @who
define available_externally hidden void @rt_gc_for(i32 %0) nofree norecurse nosync  willreturn memory(write, argmem: none, inaccessiblemem: none) #0 {
  store i32 %0, ptr @who, align 4
  %2 = icmp ne i32 %0, 1
  %3 = zext i1 %2 to i8
  store i8 %3, ptr @went_on, align 1
  ret void
}
;;@rt_gc_from
declare hidden void @rt_gc_from(ptr) nounwind
;;@rt_gc_init
declare hidden void @rt_gc_init(ptr, ptr, ptr, ptr, ptr) nounwind
;;@rt_gc_owe @since_gc
define available_externally hidden void @rt_gc_owe(i64 %0) nofree norecurse nosync  willreturn memory(readwrite, argmem: none, inaccessiblemem: none) #0 {
  %2 = load i64, ptr @since_gc, align 8
  %3 = add i64 %2, %0
  store i64 %3, ptr @since_gc, align 8
  ret void
}
;;@rt_gc_poll @rt_gc @since_gc @threshold
define available_externally hidden void @rt_gc_poll() #0 {
  %1 = load i64, ptr @since_gc, align 8
  %2 = load i64, ptr @threshold, align 8
  %3 = icmp ult i64 %1, %2
  br i1 %3, label %5, label %4

4:                                                ; preds = %0
  call void @rt_gc() nobuiltin nomerge nounwind
  br label %5

5:                                                ; preds = %4, %0
  ret void
}
;;@rt_gc_scan
declare hidden void @rt_gc_scan(ptr, ptr) nounwind
;;@rt_gc_set_stack @stack_top
define available_externally hidden void @rt_gc_set_stack(ptr %0) nofree norecurse nosync  willreturn memory(write, argmem: none, inaccessiblemem: none) #0 {
  store ptr %0, ptr @stack_top, align 8
  ret void
}
;;@rt_gc_stack_add @gc_stacks
define available_externally hidden void @rt_gc_stack_add(ptr %0) nofree norecurse nosync  willreturn memory(readwrite, argmem: write, inaccessiblemem: none) #0 {
  %2 = getelementptr inbounds i8, ptr %0, i64 16
  store ptr null, ptr %2, align 8
  %3 = load ptr, ptr @gc_stacks, align 8
  %4 = getelementptr inbounds i8, ptr %0, i64 24
  store ptr %3, ptr %4, align 8
  %5 = icmp eq ptr %3, null
  br i1 %5, label %8, label %6

6:                                                ; preds = %1
  %7 = getelementptr inbounds i8, ptr %3, i64 16
  store ptr %0, ptr %7, align 8
  br label %8

8:                                                ; preds = %6, %1
  store ptr %0, ptr @gc_stacks, align 8
  ret void
}
;;@rt_gc_stack_del
declare hidden void @rt_gc_stack_del(ptr) nofree norecurse nosync nounwind willreturn memory(readwrite, inaccessiblemem: none)
;;@rt_gc_stats
declare hidden void @rt_gc_stats() nounwind
;;@rt_gc_try @gc_debt @gc_ended @rt_gc @rt_limit @rt_now @since_gc
define available_externally hidden void @rt_gc_try() #0 {
  %1 = load i64, ptr @since_gc, align 8
  %2 = load i64, ptr @rt_limit, align 8
  %3 = lshr i64 %2, 5
  %4 = icmp ult i64 %1, %3
  br i1 %4, label %5, label %12

5:                                                ; preds = %0
  %6 = load i64, ptr @gc_debt, align 8
  %7 = call i64 @rt_now() nobuiltin nomerge nounwind
  %8 = load i64, ptr @gc_ended, align 8
  %9 = sub i64 %6, %7
  %10 = add i64 %9, %8
  %11 = icmp sgt i64 %10, 1000000000
  br i1 %11, label %13, label %12

12:                                               ; preds = %5, %0
  call void @rt_gc() nobuiltin nomerge nounwind
  br label %13

13:                                               ; preds = %12, %5
  ret void
}
;;@rt_gives @class_of @rt.c2cfa11f236f @rt_arena_on
define available_externally hidden i64 @rt_gives(i64 %0) nofree norecurse nosync  willreturn memory(read, argmem: none, inaccessiblemem: none) #0 {
  %2 = load i8, ptr @rt_arena_on, align 1
  %3 = trunc i8 %2 to i1
  br i1 %3, label %18, label %4

4:                                                ; preds = %1
  %5 = icmp ult i64 %0, 8193
  br i1 %5, label %6, label %15

6:                                                ; preds = %4
  %7 = add nuw nsw i64 %0, 7
  %8 = lshr i64 %7, 3
  %9 = getelementptr inbounds i8, ptr @class_of, i64 %8
  %10 = load i8, ptr %9, align 1
  %11 = zext i8 %10 to i64
  %12 = getelementptr inbounds i16, ptr @rt.c2cfa11f236f, i64 %11
  %13 = load i16, ptr %12, align 2
  %14 = zext i16 %13 to i64
  br label %18

15:                                               ; preds = %4
  %16 = add i64 %0, 16383
  %17 = and i64 %16, -16384
  br label %18

18:                                               ; preds = %15, %6, %1
  %19 = phi i64 [ %17, %15 ], [ %14, %6 ], [ %0, %1 ]
  ret i64 %19
}
;;@rt_globals_zero
declare hidden void @rt_globals_zero() nofree norecurse nosync nounwind memory(readwrite, argmem: write, inaccessiblemem: none)
;;@rt_go_quote
declare hidden ptr @rt_go_quote(ptr readonly) nounwind
;;@rt_hash
declare hidden i64 @rt_hash(ptr readonly, i64) nounwind
;;@rt_held
@rt_held = external hidden global [8 x i8], align 8
;;@rt_http_date
declare hidden ptr @rt_http_date() nounwind
;;@rt_in_arena @ar_base
define available_externally hidden i1 @rt_in_arena(ptr %0) nofree norecurse nosync  willreturn memory(read, argmem: none, inaccessiblemem: none) #0 {
  %2 = load ptr, ptr @ar_base, align 8
  %3 = icmp ne ptr %2, null
  %4 = ptrtoint ptr %0 to i64
  %5 = ptrtoint ptr %2 to i64
  %6 = sub i64 %4, %5
  %7 = icmp ult i64 %6, 4294967296
  %8 = select i1 %3, i1 %7, i1 false
  ret i1 %8
}
;;@rt_in_route
@rt_in_route = external hidden global [1 x i8], align 1
;;@rt_is_no_memory @memcmp @rt.d428402e0676
define available_externally hidden i1 @rt_is_no_memory(ptr readonly %0) #0 {
  %2 = load i64, ptr %0, align 8
  %3 = icmp sgt i64 %2, 12
  br i1 %3, label %4, label %9

4:                                                ; preds = %1
  %5 = getelementptr inbounds i8, ptr %0, i64 8
  %6 = load ptr, ptr %5, align 8
  %7 = call i32 @memcmp(ptr %6, ptr nonnull @rt.d428402e0676, i64 13) nobuiltin nomerge nounwind
  %8 = icmp eq i32 %7, 0
  br label %9

9:                                                ; preds = %4, %1
  %10 = phi i1 [ false, %1 ], [ %8, %4 ]
  ret i1 %10
}
;;@rt_is_time
declare hidden i64 @rt_is_time(ptr readonly, i64) nofree norecurse nosync nounwind willreturn memory(read, argmem: readwrite, inaccessiblemem: none)
;;@rt_limit
@rt_limit = external hidden global [8 x i8], align 8
;;@rt_limit_grow
@rt_limit_grow = external hidden global [8 x i8], align 8
;;@rt_limit_init
declare hidden void @rt_limit_init() nounwind
;;@rt_limit_is_off @rt_limit
define available_externally hidden i1 @rt_limit_is_off() nofree norecurse nosync  willreturn memory(read, argmem: none, inaccessiblemem: none) #0 {
  %1 = load i64, ptr @rt_limit, align 8
  %2 = icmp ugt i64 %1, 1152921504606846975
  ret i1 %2
}
;;@rt_limit_look
declare hidden i1 @rt_limit_look() nounwind
;;@rt_limit_one
@rt_limit_one = external hidden global [8 x i8], align 8
;;@rt_limit_text
declare hidden ptr @rt_limit_text() nounwind
;;@rt_limit_words
@rt_limit_words = external hidden global [8 x i8], align 8
;;@rt_line_end
declare hidden i64 @rt_line_end(ptr readonly, i64, ptr writeonly) nofree nounwind memory(read, argmem: readwrite)
;;@rt_made @since_gc @st_allocated
define available_externally hidden i64 @rt_made() nofree norecurse nosync  willreturn memory(read, argmem: none, inaccessiblemem: none) #0 {
  %1 = load i64, ptr @st_allocated, align 8
  %2 = load i64, ptr @since_gc, align 8
  %3 = add i64 %2, %1
  ret i64 %3
}
;;@rt_make_room
declare hidden void @rt_make_room() nounwind
;;@rt_mark @rt_seen
define available_externally hidden void @rt_mark() nofree norecurse nosync  willreturn memory(write, argmem: none, inaccessiblemem: none) #0 {
  store i8 1, ptr @rt_seen, align 1
  ret void
}
;;@rt_no_memory
declare hidden void @rt_no_memory() noreturn nounwind
;;@rt_none @failc @rt.843fe3a596de
define available_externally hidden void @rt_none() noreturn #0 {
  call void @failc(ptr nonnull @rt.843fe3a596de) nobuiltin nomerge noreturn
  unreachable
}
;;@rt_none_check @failc @rt.843fe3a596de
define available_externally hidden i64 @rt_none_check(i64 returned %0) #0 {
  %2 = icmp eq i64 %0, 0
  br i1 %2, label %3, label %4

3:                                                ; preds = %1
  call void @failc(ptr nonnull @rt.843fe3a596de) nobuiltin nomerge noreturn nounwind
  unreachable

4:                                                ; preds = %1
  ret i64 %0
}
;;@rt_now
declare hidden i64 @rt_now() nounwind
;;@rt_os
@rt_os = external hidden global [8 x i8], align 8
;;@rt_others
@rt_others = external hidden global [8 x i8], align 8
;;@rt_out
declare hidden void @rt_out(ptr, i64) nounwind
;;@rt_out_bool
declare hidden void @rt_out_bool(i64) nounwind
;;@rt_out_float
declare hidden void @rt_out_float(double) nounwind
;;@rt_out_hook
@rt_out_hook = external hidden global [8 x i8], align 8
;;@rt_out_int
declare hidden void @rt_out_int(i64) nounwind
;;@rt_out_parts
declare hidden void @rt_out_parts(ptr, i64, i64) nounwind
;;@rt_out_str
declare hidden void @rt_out_str(ptr readonly) nounwind
;;@rt_pad
declare hidden ptr @rt_pad(ptr, ptr readonly, i64, i64) nounwind
;;@rt_parse_float
declare hidden i64 @rt_parse_float(ptr readonly, i64, ptr writeonly) nofree norecurse nosync nounwind memory(argmem: readwrite)
;;@rt_plenty
declare hidden i1 @rt_plenty(i64) nounwind
;;@rt_read_to_end
declare hidden ptr @rt_read_to_end(i64, i64, ptr writeonly) nounwind
;;@rt_regex
declare hidden i64 @rt_regex(ptr readonly, ptr readonly) nounwind
;;@rt_reserve @saying
define available_externally hidden i1 @rt_reserve(i1 zeroext %0) nofree norecurse nosync  willreturn memory(readwrite, argmem: none, inaccessiblemem: none) #0 {
  %2 = zext i1 %0 to i8
  %3 = load i8, ptr @saying, align 1
  %4 = trunc i8 %3 to i1
  store i8 %2, ptr @saying, align 1
  ret i1 %4
}
;;@rt_room
declare hidden i1 @rt_room(i64) nounwind
;;@rt_room_to_answer @rt_held @rt_limit @rt_others
define available_externally hidden i1 @rt_room_to_answer() #0 {
  %1 = load ptr, ptr @rt_others, align 8
  %2 = icmp eq ptr %1, null
  br i1 %2, label %4, label %3

3:                                                ; preds = %0
  call void %1(i64 0) nounwind
  br label %4

4:                                                ; preds = %3, %0
  %5 = load i64, ptr @rt_held, align 8
  %6 = load i64, ptr @rt_limit, align 8
  %7 = lshr i64 %6, 3
  %8 = add i64 %6, 4194304
  %9 = add i64 %8, %7
  %10 = icmp ule i64 %5, %9
  ret i1 %10
}
;;@rt_room_to_grow
declare hidden i1 @rt_room_to_grow() nounwind
;;@rt_room_to_grow.seen
@rt_room_to_grow.seen = external hidden global [8 x i8], align 8
;;@rt_room_to_serve
declare hidden i1 @rt_room_to_serve() nounwind
;;@rt_route_trace
@rt_route_trace = external hidden global [8 x i8], align 8
;;@rt_run_tests
declare hidden void @rt_run_tests(ptr) noreturn nounwind
;;@rt_runecount
declare hidden i64 @rt_runecount(ptr readonly) nofree nounwind memory(read)
;;@rt_same_bytes
declare hidden i1 @rt_same_bytes(ptr readonly, ptr readonly, i64) nofree norecurse nosync nounwind memory(argmem: read)
;;@rt_seen
@rt_seen = external hidden global [1 x i8], align 1
;;@rt_short_float
declare hidden i1 @rt_short_float(ptr readonly, i64, ptr writeonly) nofree norecurse nosync nounwind memory(argmem: readwrite)
;;@rt_show
declare hidden ptr @rt_show(ptr, i64) nounwind
;;@rt_show_map
declare hidden void @rt_show_map(ptr, ptr readonly, i64, ptr readonly) nounwind
;;@rt_show_optstr @rt.b69d65198a6e @str_new
define available_externally hidden ptr @rt_show_optstr(ptr readnone %0) #0 {
  %2 = icmp eq ptr %0, null
  br i1 %2, label %3, label %5

3:                                                ; preds = %1
  %4 = call ptr @str_new(ptr nonnull @rt.b69d65198a6e, i64 4) nobuiltin nomerge nounwind
  br label %5

5:                                                ; preds = %3, %1
  %6 = phi ptr [ %4, %3 ], [ %0, %1 ]
  ret ptr %6
}
;;@rt_shrink
@rt_shrink = external hidden global [8 x i8], align 8
;;@rt_since_gc @since_gc
define available_externally hidden i64 @rt_since_gc() nofree norecurse nosync  willreturn memory(read, argmem: none, inaccessiblemem: none) #0 {
  %1 = load i64, ptr @since_gc, align 8
  ret i64 %1
}
;;@rt_size_text @rt.913f49cf1f44 @rt.ee08f2692f7b @rt_sprintf
define available_externally hidden ptr @rt_size_text(i64 %0) #0 {
  %2 = icmp ult i64 %0, 10737418240
  %3 = select i1 %2, i64 524288, i64 536870912
  %4 = select i1 %2, i64 20, i64 30
  %5 = select i1 %2, ptr @rt.913f49cf1f44, ptr @rt.ee08f2692f7b
  %6 = add i64 %0, %3
  %7 = lshr i64 %6, %4
  %8 = call ptr (ptr, ...) @rt_sprintf(ptr nonnull %5, i64 %7) nobuiltin nomerge nounwind
  ret ptr %8
}
;;@rt_sprintf
declare hidden ptr @rt_sprintf(ptr readonly, ...) nounwind
;;@rt_stack_hi
@rt_stack_hi = external hidden global [8 x i8], align 8
;;@rt_stack_lo
@rt_stack_lo = external hidden global [8 x i8], align 8
;;@rt_stack_overflow
declare hidden void @rt_stack_overflow() noreturn nounwind
;;@rt_start
declare hidden void @rt_start(i64, ptr, ptr, ptr readonly) noreturn nounwind
;;@rt_str_init_empty
declare hidden ptr @rt_str_init_empty() cold nofree norecurse nosync nounwind memory(write, inaccessiblemem: none)
;;@rt_str_init_one
declare hidden ptr @rt_str_init_one(i8 zeroext) cold nofree norecurse nosync nounwind memory(write, inaccessiblemem: none)
;;@rt_str_tab
@rt_str_tab = external hidden global [4368 x i8], align 8
;;@rt_tls_link @link_
define available_externally hidden void @rt_tls_link(ptr %0) nofree norecurse nosync  willreturn memory(write, argmem: none, inaccessiblemem: none) #0 {
  store ptr %0, ptr @link_, align 8
  ret void
}
;;@rt_try_leave @rt_try_top
define available_externally hidden void @rt_try_leave(ptr readonly %0) nofree norecurse nosync  willreturn memory(write, argmem: read, inaccessiblemem: none) #0 {
  %2 = load ptr, ptr %0, align 8
  store ptr %2, ptr @rt_try_top, align 8
  ret void
}
;;@rt_try_top
@rt_try_top = external hidden global [8 x i8], align 8
;;@rt_unreachable @failc @rt.c3d24b5e0a39
define available_externally hidden void @rt_unreachable() noreturn #0 {
  call void @failc(ptr nonnull @rt.c3d24b5e0a39) nobuiltin nomerge noreturn
  unreachable
}
;;@rt_wait @rt_wait_loop @rt_wait_poll
define available_externally hidden i64 @rt_wait(ptr %0, i64 %1, i64 %2) #0 {
  %4 = load ptr, ptr @rt_wait_loop, align 8
  %5 = icmp eq ptr %4, null
  br i1 %5, label %8, label %6

6:                                                ; preds = %3
  %7 = call i64 %4(ptr %0, i64 %1, i64 %2) nounwind
  br label %10

8:                                                ; preds = %3
  %9 = call i64 @rt_wait_poll(ptr %0, i64 %1, i64 %2) nobuiltin nomerge
  br label %10

10:                                               ; preds = %8, %6
  %11 = phi i64 [ %7, %6 ], [ %9, %8 ]
  ret i64 %11
}
;;@rt_wait_loop
@rt_wait_loop = external hidden global [8 x i8], align 8
;;@rt_wait_poll
declare hidden i64 @rt_wait_poll(ptr, i64, i64) nounwind
;;@rt_write_all
declare hidden void @rt_write_all(i64, ptr, i64) nounwind
;;@rule_at @rt.cc908e781a50 @rt_sprintf
define available_externally hidden ptr @rule_at(i64 %0, ptr %1) #0 {
  %3 = call ptr (ptr, ...) @rt_sprintf(ptr nonnull @rt.cc908e781a50, i64 %0, ptr %1) nobuiltin nomerge nounwind
  ret ptr %3
}
;;@rule_big @cmpBig @rt.020840743ad0 @str_new
define available_externally hidden ptr @rule_big(ptr %0, ptr %1, ptr %2) #0 {
  %4 = icmp eq ptr %1, null
  br i1 %4, label %8, label %5

5:                                                ; preds = %3
  %6 = call i64 @cmpBig(ptr %0, ptr nonnull %1) nobuiltin nomerge nounwind
  %7 = icmp slt i64 %6, 0
  br i1 %7, label %13, label %8

8:                                                ; preds = %5, %3
  %9 = icmp eq ptr %2, null
  br i1 %9, label %15, label %10

10:                                               ; preds = %8
  %11 = call i64 @cmpBig(ptr %0, ptr nonnull %2) nobuiltin nomerge nounwind
  %12 = icmp sgt i64 %11, 0
  br i1 %12, label %13, label %15

13:                                               ; preds = %10, %5
  %14 = call ptr @str_new(ptr nonnull @rt.020840743ad0, i64 15) nobuiltin nomerge nounwind
  br label %15

15:                                               ; preds = %13, %10, %8
  %16 = phi ptr [ %14, %13 ], [ null, %10 ], [ null, %8 ]
  ret ptr %16
}
;;@rule_key @rt.18540ed4e1da @rt_sprintf
define available_externally hidden ptr @rule_key(ptr %0, ptr %1) #0 {
  %3 = call ptr (ptr, ...) @rt_sprintf(ptr nonnull @rt.18540ed4e1da, ptr %0, ptr %1) nobuiltin nomerge nounwind
  ret ptr %3
}
;;@rule_one_of
declare hidden ptr @rule_one_of(ptr, ptr readonly) nounwind
;;@rule_pattern @rt_regex
define available_externally hidden ptr @rule_pattern(ptr readonly %0, ptr readonly %1, ptr readnone %2) #0 {
  %4 = call i64 @rt_regex(ptr %1, ptr %0) nobuiltin nomerge
  %5 = icmp eq i64 %4, 0
  %6 = select i1 %5, ptr %2, ptr null
  ret ptr %6
}
;;@rule_range_float @formatFloat @rt.2f814e290ebc @rt.5eb7c5a7b154 @rt.7efac2ce1859 @rt_sprintf
define available_externally hidden ptr @rule_range_float(i64 %0, i64 %1, i64 %2, i64 %3, i64 %4) #0 {
  %6 = bitcast i64 %0 to double
  %7 = bitcast i64 %2 to double
  %8 = bitcast i64 %4 to double
  %9 = icmp ne i64 %1, 0
  %10 = fcmp ult double %6, %7
  %11 = and i1 %9, %10
  br i1 %11, label %16, label %12

12:                                               ; preds = %5
  %13 = icmp ne i64 %3, 0
  %14 = fcmp ugt double %6, %8
  %15 = and i1 %13, %14
  br i1 %15, label %16, label %27

16:                                               ; preds = %12, %5
  %17 = call ptr @formatFloat(double %7, i64 103, i64 -1) nobuiltin nomerge nounwind
  %18 = icmp eq i64 %3, 0
  %19 = call ptr @formatFloat(double %8, i64 103, i64 -1) nobuiltin nomerge nounwind
  br i1 %18, label %20, label %22

20:                                               ; preds = %16
  %21 = call ptr (ptr, ...) @rt_sprintf(ptr nonnull @rt.5eb7c5a7b154, ptr %17) nobuiltin nomerge nounwind
  br label %27

22:                                               ; preds = %16
  br i1 %9, label %25, label %23

23:                                               ; preds = %22
  %24 = call ptr (ptr, ...) @rt_sprintf(ptr nonnull @rt.2f814e290ebc, ptr %19) nobuiltin nomerge nounwind
  br label %27

25:                                               ; preds = %22
  %26 = call ptr (ptr, ...) @rt_sprintf(ptr nonnull @rt.7efac2ce1859, ptr %17, ptr %19) nobuiltin nomerge nounwind
  br label %27

27:                                               ; preds = %25, %23, %20, %12
  %28 = phi ptr [ null, %12 ], [ %26, %25 ], [ %24, %23 ], [ %21, %20 ]
  ret ptr %28
}
;;@rule_range_int @rt.2f814e290ebc @rt.5eb7c5a7b154 @rt.7efac2ce1859 @rt_sprintf @showInt
define available_externally hidden ptr @rule_range_int(i64 %0, i64 %1, i64 %2, i64 %3, i64 %4) #0 {
  %6 = icmp ne i64 %1, 0
  %7 = icmp slt i64 %0, %2
  %8 = and i1 %6, %7
  br i1 %8, label %13, label %9

9:                                                ; preds = %5
  %10 = icmp ne i64 %3, 0
  %11 = icmp sgt i64 %0, %4
  %12 = and i1 %10, %11
  br i1 %12, label %13, label %24

13:                                               ; preds = %9, %5
  %14 = call ptr @showInt(i64 %2) nobuiltin nomerge nounwind
  %15 = icmp eq i64 %3, 0
  %16 = call ptr @showInt(i64 %4) nobuiltin nomerge nounwind
  br i1 %15, label %17, label %19

17:                                               ; preds = %13
  %18 = call ptr (ptr, ...) @rt_sprintf(ptr nonnull @rt.5eb7c5a7b154, ptr %14) nobuiltin nomerge nounwind
  br label %24

19:                                               ; preds = %13
  br i1 %6, label %22, label %20

20:                                               ; preds = %19
  %21 = call ptr (ptr, ...) @rt_sprintf(ptr nonnull @rt.2f814e290ebc, ptr %16) nobuiltin nomerge nounwind
  br label %24

22:                                               ; preds = %19
  %23 = call ptr (ptr, ...) @rt_sprintf(ptr nonnull @rt.7efac2ce1859, ptr %14, ptr %16) nobuiltin nomerge nounwind
  br label %24

24:                                               ; preds = %22, %20, %17, %9
  %25 = phi ptr [ null, %9 ], [ %23, %22 ], [ %21, %20 ], [ %18, %17 ]
  ret ptr %25
}
;;@rule_size
declare hidden ptr @rule_size(i64, i64, i64, ptr) nounwind
;;@rule_time @rt_is_time
define available_externally hidden ptr @rule_time(ptr %0, i64 %1, ptr readnone %2) #0 {
  %4 = call i64 @rt_is_time(ptr %0, i64 %1) nobuiltin nomerge nounwind
  %5 = icmp eq i64 %4, 0
  %6 = select i1 %5, ptr %2, ptr null
  ret ptr %6
}
;;@runs
@runs = external hidden global [464 x i8], align 16
;;@saying
@saying = external hidden global [1 x i8], align 1
;;@schema_change
declare hidden i64 @schema_change(ptr) nounwind
;;@schema_declared
declare hidden ptr @schema_declared() nounwind
;;@schema_text
declare hidden ptr @schema_text(ptr readonly) nounwind
;;@seed
@seed = external hidden global [16 x i8], align 16
;;@seen
@seen = external hidden global [8 x i8], align 8
;;@send_
declare hidden void @send_(ptr readonly, ptr) nounwind
;;@serving
@serving = external hidden global [1 x i8], align 1
;;@setFrom @map_bits @rt_alloc @set_update
define available_externally hidden ptr @setFrom(ptr readonly %0, ptr %1, i64 %2) #0 {
  %4 = call i64 @map_bits(ptr %1, i64 %2, i64 1) nobuiltin nomerge
  %5 = call ptr @rt_alloc(i64 32, i32 0) nobuiltin nomerge nounwind
  %6 = ptrtoint ptr %1 to i64
  %7 = or i64 %4, %6
  %8 = getelementptr inbounds i8, ptr %5, i64 24
  store i64 %7, ptr %8, align 8
  call void @set_update(ptr %5, ptr %0) nobuiltin nomerge
  ret ptr %5
}
;;@set_add @map_set @map_set_other @set_add_str @set_add_word
define available_externally hidden void @set_add(ptr %0, i64 %1) #0 {
  %3 = getelementptr inbounds i8, ptr %0, i64 30
  %4 = load i8, ptr %3, align 2
  %5 = getelementptr inbounds i8, ptr %0, i64 31
  %6 = load i8, ptr %5, align 1
  %7 = and i8 %6, 1
  %8 = icmp eq i8 %7, 0
  br i1 %8, label %16, label %9, !prof !{!"branch_weights", i32 2000, i32 1}

9:                                                ; preds = %2
  %10 = getelementptr inbounds i8, ptr %0, i64 24
  %11 = load i64, ptr %10, align 8
  %12 = icmp ult i64 %11, 576460752303423488
  br i1 %12, label %14, label %13

13:                                               ; preds = %9
  call void @map_set(ptr nonnull %0, i64 %1, i64 0) nobuiltin nomerge
  br label %20

14:                                               ; preds = %9
  %15 = and i8 %6, -2
  store i8 %15, ptr %5, align 1
  br label %16

16:                                               ; preds = %14, %2
  switch i8 %4, label %19 [
    i8 0, label %17
    i8 1, label %18
  ], !prof !{!"branch_weights", i32 1, i32 4002000, i32 2000}

17:                                               ; preds = %16
  call void @set_add_word(ptr nonnull %0, i64 %1) nobuiltin nomerge
  br label %20

18:                                               ; preds = %16
  call void @set_add_str(ptr nonnull %0, i64 %1) nobuiltin nomerge
  br label %20

19:                                               ; preds = %16
  call void @map_set_other(ptr nonnull %0, i64 %1, i64 0) nobuiltin nomerge
  br label %20

20:                                               ; preds = %19, %18, %17, %13
  ret void
}
;;@set_add_str
declare hidden void @set_add_str(ptr, i64) nounwind
;;@set_add_word
declare hidden void @set_add_word(ptr, i64) nounwind
;;@set_cookie_
declare hidden void @set_cookie_(ptr, ptr, ptr, ptr readonly) nounwind
;;@set_copy @map_copy
define available_externally hidden ptr @set_copy(ptr %0) #0 {
  %2 = call ptr @map_copy(ptr %0) nobuiltin nomerge
  ret ptr %2
}
;;@set_difference
declare hidden ptr @set_difference(ptr readonly, ptr readonly) nounwind
;;@set_discard
declare hidden void @set_discard(ptr, i64) nounwind
;;@set_find_str
declare hidden ptr @set_find_str(ptr readonly, i64) nofree nounwind willreturn memory(read)
;;@set_find_word
declare hidden ptr @set_find_word(ptr readonly, i64) nofree nounwind memory(read, inaccessiblemem: none)
;;@set_intersection
declare hidden ptr @set_intersection(ptr readonly, ptr readonly) nounwind
;;@set_issubset
declare hidden i64 @set_issubset(ptr readonly, ptr readonly) nofree nounwind memory(read)
;;@set_issuperset
declare hidden i64 @set_issuperset(ptr readonly, ptr readonly) nofree nounwind memory(read)
;;@set_pop
declare hidden i64 @set_pop(ptr) nounwind
;;@set_remove
declare hidden void @set_remove(ptr, i64) nounwind
;;@set_symmetric
declare hidden ptr @set_symmetric(ptr readonly, ptr readonly) nounwind
;;@set_union
declare hidden ptr @set_union(ptr, ptr readonly) nounwind
;;@set_update
declare hidden void @set_update(ptr, ptr readonly) nounwind
;;@sha256_
declare hidden ptr @sha256_(ptr) nounwind
;;@shared_area @head
define available_externally hidden ptr @shared_area() nofree norecurse nosync  willreturn memory(read, argmem: none, inaccessiblemem: none) #0 {
  %1 = load ptr, ptr @head, align 8
  %2 = getelementptr inbounds i8, ptr %1, i64 16384
  ret ptr %2
}
;;@shared_base
@shared_base = external hidden global [8 x i8], align 8
;;@shared_begin
declare hidden void @shared_begin(i64) nounwind
;;@shared_busy @head @most_notes
define available_externally hidden i1 @shared_busy() nofree norecurse nosync  willreturn memory(read, inaccessiblemem: none) #0 {
  %1 = load ptr, ptr @head, align 8
  %2 = getelementptr inbounds i8, ptr %1, i64 16
  %3 = load i64, ptr %2, align 8
  %4 = load i64, ptr @most_notes, align 8
  %5 = lshr i64 %4, 1
  %6 = icmp ugt i64 %3, %5
  ret i1 %6
}
;;@shared_bytes
@shared_bytes = external hidden global [8 x i8], align 8
;;@shared_check
declare hidden ptr @shared_check(ptr readonly, ptr) nounwind
;;@shared_close
declare hidden void @shared_close() nounwind
;;@shared_done
declare hidden void @shared_done() nounwind
;;@shared_free
declare hidden i64 @shared_free() nofree norecurse nosync nounwind memory(read, inaccessiblemem: none)
;;@shared_give
declare hidden i1 @shared_give(ptr) nounwind
;;@shared_held @head
define available_externally hidden i64 @shared_held() nofree norecurse nosync  willreturn memory(read, inaccessiblemem: none) #0 {
  %1 = load ptr, ptr @head, align 8
  %2 = getelementptr inbounds i8, ptr %1, i64 40
  %3 = load i64, ptr %2, align 8
  %4 = getelementptr inbounds i8, ptr %1, i64 48
  %5 = load i64, ptr %4, align 8
  %6 = sub i64 %3, %5
  %7 = shl i64 %6, 14
  ret i64 %7
}
;;@shared_in_commit @in_commit
define available_externally hidden i1 @shared_in_commit() nofree norecurse nosync  willreturn memory(read, argmem: none, inaccessiblemem: none) #0 {
  %1 = load i1, ptr @in_commit, align 1
  ret i1 %1
}
;;@shared_most @may_come
define available_externally hidden void @shared_most(i64 %0) nofree norecurse nosync  willreturn memory(write, argmem: none, inaccessiblemem: none) #0 {
  %2 = lshr i64 %0, 14
  store i64 %2, ptr @may_come, align 8
  ret void
}
;;@shared_note
declare hidden i1 @shared_note(ptr) nounwind
;;@shared_only_read
declare hidden void @shared_only_read() nounwind
;;@shared_open
declare hidden i1 @shared_open(i64) nounwind
;;@shared_repair
declare hidden void @shared_repair(i64) nounwind
;;@shared_shrink
declare hidden void @shared_shrink(i64) nounwind
;;@shared_size
declare hidden i64 @shared_size(ptr) nounwind
;;@shared_take
declare hidden ptr @shared_take(i64) nounwind
;;@shared_used @head
define available_externally hidden i64 @shared_used() nofree norecurse nosync  willreturn memory(read, inaccessiblemem: none) #0 {
  %1 = load ptr, ptr @head, align 8
  %2 = getelementptr inbounds i8, ptr %1, i64 24
  %3 = load i64, ptr %2, align 8
  ret i64 %3
}
;;@showBig
declare hidden ptr @showBig(ptr) nounwind
;;@showBool @rt.9788ebfb7682 @rt.df370b759a4a @showBool.bool_strs
define available_externally hidden ptr @showBool(i64 %0) nofree norecurse nosync  willreturn memory(readwrite, argmem: none, inaccessiblemem: none) #0 {
  %2 = icmp eq i64 %0, 0
  br i1 %2, label %7, label %3

3:                                                ; preds = %1
  %4 = load ptr, ptr getelementptr inbounds (i8, ptr @showBool.bool_strs, i64 24), align 8
  %5 = icmp eq ptr %4, null
  br i1 %5, label %6, label %11

6:                                                ; preds = %3
  store i64 4, ptr getelementptr inbounds (i8, ptr @showBool.bool_strs, i64 16), align 8
  store ptr @rt.df370b759a4a, ptr getelementptr inbounds (i8, ptr @showBool.bool_strs, i64 24), align 8
  br label %11

7:                                                ; preds = %1
  %8 = load ptr, ptr getelementptr inbounds (i8, ptr @showBool.bool_strs, i64 8), align 8
  %9 = icmp eq ptr %8, null
  br i1 %9, label %10, label %11

10:                                               ; preds = %7
  store i64 5, ptr @showBool.bool_strs, align 8
  store ptr @rt.9788ebfb7682, ptr getelementptr inbounds (i8, ptr @showBool.bool_strs, i64 8), align 8
  br label %11

11:                                               ; preds = %10, %7, %6, %3
  %12 = phi ptr [ getelementptr inbounds (i8, ptr @showBool.bool_strs, i64 16), %3 ], [ getelementptr inbounds (i8, ptr @showBool.bool_strs, i64 16), %6 ], [ @showBool.bool_strs, %10 ], [ @showBool.bool_strs, %7 ]
  ret ptr %12
}
;;@showBool.bool_strs
@showBool.bool_strs = external hidden global [32 x i8], align 8
;;@showFloat
declare hidden ptr @showFloat(double) nounwind
;;@showInt
declare hidden ptr @showInt(i64) nounwind
;;@showInt_at
declare hidden ptr @showInt_at(ptr, i64) nounwind
;;@signal_does
declare hidden void @signal_does(i64, i64) nounwind
;;@since_gc
@since_gc = external hidden global [8 x i8], align 8
;;@sleep_
declare hidden void @sleep_(double) nounwind
;;@slice_cut
declare hidden ptr @slice_cut(ptr readonly, i64, i64) nounwind
;;@slice_step
declare hidden ptr @slice_step(ptr readonly, i64, i64, i64, i64, i64) nounwind
;;@slice_step_at
declare hidden ptr @slice_step_at(ptr, ptr, i64, i64, i64, i64, i64) nounwind
;;@sortByKeys
declare hidden void @sortByKeys(ptr, ptr, ptr, i64) nounwind
;;@sortList
declare hidden void @sortList(ptr, ptr, i64) nounwind
;;@sort_by_cols
declare hidden i1 @sort_by_cols(ptr readonly, ptr readonly, ptr, i64) nounwind
;;@sorted
declare hidden ptr @sorted(ptr readonly, ptr, i64) nounwind
;;@space_here @rt.drop.1418 @rt.ready.1419 @rt.take.1417 @space_here.s
define available_externally hidden ptr @space_here() nofree norecurse nosync  willreturn memory(readwrite, argmem: none, inaccessiblemem: none) #0 {
  %1 = load ptr, ptr getelementptr inbounds (i8, ptr @space_here.s, i64 24), align 8
  %2 = icmp eq ptr %1, null
  br i1 %2, label %3, label %4

3:                                                ; preds = %0
  store ptr @rt.take.1417, ptr getelementptr inbounds (i8, ptr @space_here.s, i64 24), align 8
  store ptr @rt.drop.1418, ptr getelementptr inbounds (i8, ptr @space_here.s, i64 32), align 8
  store ptr @rt.ready.1419, ptr getelementptr inbounds (i8, ptr @space_here.s, i64 40), align 8
  br label %4

4:                                                ; preds = %3, %0
  ret ptr @space_here.s
}
;;@space_here.s
@space_here.s = external hidden global [48 x i8], align 8
;;@space_view @rt.drop.1418 @rt.ready.1419 @rt.take.1417 @space_view.s
define available_externally hidden ptr @space_view() nofree norecurse nosync  willreturn memory(readwrite, argmem: none, inaccessiblemem: none) #0 {
  %1 = load ptr, ptr getelementptr inbounds (i8, ptr @space_view.s, i64 24), align 8
  %2 = icmp eq ptr %1, null
  br i1 %2, label %3, label %4

3:                                                ; preds = %0
  store ptr @rt.take.1417, ptr getelementptr inbounds (i8, ptr @space_view.s, i64 24), align 8
  store ptr @rt.drop.1418, ptr getelementptr inbounds (i8, ptr @space_view.s, i64 32), align 8
  store ptr @rt.ready.1419, ptr getelementptr inbounds (i8, ptr @space_view.s, i64 40), align 8
  br label %4

4:                                                ; preds = %3, %0
  ret ptr @space_view.s
}
;;@space_view.s
@space_view.s = external hidden global [48 x i8], align 8
;;@spare.1420
@spare.1420 = external hidden global [320 x i8], align 8
;;@splitCheck @failf @rt.ce6245b502b3
define available_externally hidden void @splitCheck(i64 %0, i64 %1) #0 {
  %3 = icmp eq i64 %0, %1
  br i1 %3, label %5, label %4

4:                                                ; preds = %2
  call void (ptr, ...) @failf(ptr nonnull @rt.ce6245b502b3, i64 %1, i64 %0) nobuiltin nomerge noreturn nounwind
  unreachable

5:                                                ; preds = %2
  ret void
}
;;@split_drop
declare hidden void @split_drop(ptr) nounwind
;;@st_allocated
@st_allocated = external hidden global [8 x i8], align 8
;;@st_carries
declare hidden i1 @st_carries(ptr readonly, ptr readonly, ptr, ptr) nounwind
;;@st_empty
declare hidden i64 @st_empty(ptr) nounwind
;;@st_fits
declare hidden i1 @st_fits(ptr, ptr readonly, ptr) nounwind
;;@st_given
@st_given = external hidden global [8 x i8], align 8
;;@st_inexact
declare hidden ptr @st_inexact(ptr readonly, ptr readonly, ptr readonly, ptr, ptr, ptr) nounwind
;;@st_infer
declare hidden ptr @st_infer(ptr readonly) nounwind
;;@st_json @env_def
define available_externally hidden i1 @st_json(ptr readonly %0, ptr %1) #0 {
  %3 = load i64, ptr %0, align 8
  %4 = icmp eq i64 %3, 78
  br i1 %4, label %5, label %13

5:                                                ; preds = %2
  %6 = getelementptr inbounds i8, ptr %0, i64 8
  %7 = load ptr, ptr %6, align 8
  %8 = call ptr @env_def(ptr %1, ptr %7) nobuiltin nomerge nounwind
  %9 = icmp eq ptr %8, null
  br i1 %9, label %13, label %10

10:                                               ; preds = %5
  %11 = load i64, ptr %8, align 8
  %12 = icmp eq i64 %11, 106
  br label %13

13:                                               ; preds = %10, %5, %2
  %14 = phi i1 [ false, %5 ], [ %12, %10 ], [ false, %2 ]
  ret i1 %14
}
;;@st_known
declare hidden ptr @st_known(ptr readonly) nounwind
;;@st_mapped.1021
@st_mapped.1021 = external hidden global [8 x i8], align 8
;;@st_named
define available_externally hidden i1 @st_named(ptr readonly %0) nofree nosync  memory(read, inaccessiblemem: none) #0 {
  %2 = getelementptr inbounds i8, ptr %0, i64 16
  %3 = load i64, ptr %2, align 8
  %4 = icmp sgt i64 %3, 0
  br i1 %4, label %5, label %16

5:                                                ; preds = %1
  %6 = getelementptr inbounds i8, ptr %0, i64 32
  %7 = load ptr, ptr %6, align 8
  br label %11

8:                                                ; preds = %11
  %9 = add nuw nsw i64 %12, 1
  %10 = icmp eq i64 %9, %3
  br i1 %10, label %16, label %11

11:                                               ; preds = %8, %5
  %12 = phi i64 [ 0, %5 ], [ %9, %8 ]
  %13 = getelementptr inbounds ptr, ptr %7, i64 %12
  %14 = load ptr, ptr %13, align 8
  %15 = call i1 @st_named(ptr %14) nobuiltin nomerge
  br i1 %15, label %19, label %8

16:                                               ; preds = %8, %1
  %17 = load i64, ptr %0, align 8
  %18 = icmp eq i64 %17, 78
  br label %19

19:                                               ; preds = %16, %11
  %20 = phi i1 [ %18, %16 ], [ true, %11 ]
  ret i1 %20
}
;;@st_spell
declare hidden ptr @st_spell(ptr, ptr readonly) nounwind
;;@st_text
declare hidden ptr @st_text(ptr readonly) nounwind
;;@st_unify
declare hidden ptr @st_unify(ptr, ptr) nounwind
;;@st_unseen @rt.55be21a98b62 @rt_alloc @str_new
define available_externally hidden ptr @st_unseen() #0 {
  %1 = call ptr @str_new(ptr nonnull @rt.55be21a98b62, i64 0) nobuiltin nomerge nounwind
  %2 = call ptr @rt_alloc(i64 40, i32 0) nobuiltin nomerge nounwind
  store i64 117, ptr %2, align 8
  %3 = getelementptr inbounds i8, ptr %2, i64 8
  store ptr %1, ptr %3, align 8
  %4 = getelementptr inbounds i8, ptr %2, i64 16
  store i64 0, ptr %4, align 8
  ret ptr %2
}
;;@st_used
@st_used = external hidden global [8 x i8], align 8
;;@stack_top
@stack_top = external hidden global [8 x i8], align 8
;;@store_alloc
declare hidden ptr @store_alloc(i64) nounwind
;;@store_alloc_now @now @store_alloc
define available_externally hidden ptr @store_alloc_now(i64 %0) #0 {
  store i1 true, ptr @now, align 1
  %2 = call ptr @store_alloc(i64 %0) nobuiltin nomerge
  store i1 false, ptr @now, align 1
  ret ptr %2
}
;;@store_block
declare hidden ptr @store_block(ptr readonly, i64) nofree norecurse nosync nounwind memory(read, inaccessiblemem: none)
;;@store_clone
declare hidden i1 @store_clone(ptr readonly, i64, ptr writeonly) nounwind
;;@store_dying
declare hidden i1 @store_dying(ptr) nounwind
;;@store_free
declare hidden void @store_free(ptr) nounwind
;;@store_held @st_given @st_mapped.1021 @store_shared
define available_externally hidden i64 @store_held() nofree norecurse nosync  willreturn memory(read, argmem: none, inaccessiblemem: none) #0 {
  %1 = load i64, ptr @st_mapped.1021, align 8
  %2 = load i64, ptr @st_given, align 8
  %3 = sub i64 %1, %2
  %4 = load i64, ptr @store_shared, align 8
  %5 = add i64 %3, %4
  ret i64 %5
}
;;@store_holes @st_given @st_mapped.1021 @st_used @store_shared_free
define available_externally hidden i64 @store_holes() nofree norecurse nosync  willreturn memory(read, argmem: none, inaccessiblemem: none) #0 {
  %1 = load i64, ptr @st_mapped.1021, align 8
  %2 = load i64, ptr @st_given, align 8
  %3 = load i64, ptr @st_used, align 8
  %4 = load i64, ptr @store_shared_free, align 8
  %5 = add i64 %2, %3
  %6 = sub i64 %1, %5
  %7 = add i64 %6, %4
  ret i64 %7
}
;;@store_keep
declare hidden void @store_keep(ptr) nounwind
;;@store_mark
declare hidden i1 @store_mark(ptr, i64, ptr writeonly, ptr writeonly) nofree norecurse nosync nounwind willreturn memory(read, argmem: readwrite, inaccessiblemem: none)
;;@store_pack
declare hidden i1 @store_pack(ptr readonly, i64, ptr writeonly) nounwind
;;@store_pack_row
declare hidden i1 @store_pack_row(ptr readonly, ptr, i64, ptr readonly, ptr readonly, i64, ptr, ptr writeonly) nounwind
;;@store_release
declare hidden void @store_release() nounwind
;;@store_retire
declare hidden void @store_retire(ptr) nounwind
;;@store_room
declare hidden i64 @store_room(ptr) nounwind
;;@store_same
declare hidden i1 @store_same(ptr readonly, i64, i64) nounwind
;;@store_shared
@store_shared = external hidden global [8 x i8], align 8
;;@store_shared_free
@store_shared_free = external hidden global [8 x i8], align 8
;;@store_size
declare hidden i64 @store_size(i64) nofree norecurse nosync nounwind memory(readwrite, argmem: none, inaccessiblemem: none)
;;@store_stats
declare hidden void @store_stats() nounwind
;;@store_sweep
declare hidden void @store_sweep() nounwind
;;@store_took
@store_took = external hidden global [8 x i8], align 8
;;@store_used @st_used
define available_externally hidden i64 @store_used() nofree norecurse nosync  willreturn memory(read, argmem: none, inaccessiblemem: none) #0 {
  %1 = load i64, ptr @st_used, align 8
  ret i64 %1
}
;;@strAt %struct.Str @rt.bad_index_str @rt_str_init_one @rt_str_tab
define available_externally hidden ptr @strAt(ptr readonly %0, i64 %1) #0 {
  %3 = load i64, ptr %0, align 8
  %4 = icmp ult i64 %1, %3
  br i1 %4, label %6, label %5, !prof !{!"branch_weights", i32 2000, i32 1}

5:                                                ; preds = %2
  call void @rt.bad_index_str(i64 %1, i64 %3) nobuiltin nomerge cold
  unreachable

6:                                                ; preds = %2
  %7 = getelementptr inbounds i8, ptr %0, i64 8
  %8 = load ptr, ptr %7, align 8
  %9 = getelementptr inbounds i8, ptr %8, i64 %1
  %10 = load i8, ptr %9, align 1
  %11 = load i64, ptr @rt_str_tab, align 8
  %12 = icmp eq i64 %11, 0
  br i1 %12, label %13, label %15, !prof !{!"branch_weights", i32 1, i32 2000}

13:                                               ; preds = %6
  %14 = call ptr @rt_str_init_one(i8 zeroext %10) nobuiltin nomerge cold
  br label %18

15:                                               ; preds = %6
  %16 = zext i8 %10 to i64
  %17 = getelementptr inbounds %struct.Str, ptr @rt_str_tab, i64 %16
  br label %18

18:                                               ; preds = %15, %13
  %19 = phi ptr [ %17, %15 ], [ %14, %13 ]
  ret ptr %19
}
;;@strBack %struct.Str @rt.bad_index_str @rt_str_init_one @rt_str_tab
define available_externally hidden ptr @strBack(ptr readonly %0, i64 %1) #0 {
  %3 = load i64, ptr %0, align 8
  %4 = add i64 %3, %1
  %5 = icmp ult i64 %4, %3
  br i1 %5, label %7, label %6, !prof !{!"branch_weights", i32 2000, i32 1}

6:                                                ; preds = %2
  call void @rt.bad_index_str(i64 %4, i64 %3) nobuiltin nomerge cold
  unreachable

7:                                                ; preds = %2
  %8 = getelementptr inbounds i8, ptr %0, i64 8
  %9 = load ptr, ptr %8, align 8
  %10 = getelementptr inbounds i8, ptr %9, i64 %4
  %11 = load i8, ptr %10, align 1
  %12 = load i64, ptr @rt_str_tab, align 8
  %13 = icmp eq i64 %12, 0
  br i1 %13, label %14, label %16, !prof !{!"branch_weights", i32 1, i32 2000}

14:                                               ; preds = %7
  %15 = call ptr @rt_str_init_one(i8 zeroext %11) nobuiltin nomerge cold
  br label %19

16:                                               ; preds = %7
  %17 = zext i8 %11 to i64
  %18 = getelementptr inbounds %struct.Str, ptr @rt_str_tab, i64 %17
  br label %19

19:                                               ; preds = %16, %14
  %20 = phi ptr [ %18, %16 ], [ %15, %14 ]
  ret ptr %20
}
;;@strCat
declare hidden ptr @strCat(ptr readonly, ptr readonly) nounwind
;;@strCatN
declare hidden ptr @strCatN(ptr, i64) nounwind
;;@strCatN_at
declare hidden ptr @strCatN_at(ptr, ptr, i64) nounwind
;;@strCat_at
declare hidden ptr @strCat_at(ptr, ptr, ptr) nounwind
;;@strCharAt
declare hidden i64 @strCharAt(ptr readonly, i64) nofree norecurse nosync nounwind memory(read, inaccessiblemem: none)
;;@strChars
declare hidden ptr @strChars(ptr readonly) nounwind
;;@strCmp
declare hidden i64 @strCmp(ptr readonly, ptr readonly) nofree norecurse nosync nounwind memory(read, inaccessiblemem: none)
;;@strConcatN
declare hidden ptr @strConcatN(ptr, i64) nounwind
;;@strConcatN_at
declare hidden ptr @strConcatN_at(ptr, ptr, i64) nounwind
;;@strEq @rt_same_bytes
define available_externally hidden i64 @strEq(ptr readonly %0, ptr readonly %1) nofree norecurse nosync  memory(read, inaccessiblemem: none) #0 {
  %3 = icmp eq ptr %0, %1
  br i1 %3, label %23, label %4

4:                                                ; preds = %2
  %5 = load i64, ptr %0, align 8
  %6 = load i64, ptr %1, align 8
  %7 = icmp eq i64 %5, %6
  br i1 %7, label %8, label %23

8:                                                ; preds = %4
  switch i64 %5, label %17 [
    i64 1, label %9
    i64 0, label %23
  ]

9:                                                ; preds = %8
  %10 = getelementptr inbounds i8, ptr %0, i64 8
  %11 = load ptr, ptr %10, align 8
  %12 = load i8, ptr %11, align 1
  %13 = getelementptr inbounds i8, ptr %1, i64 8
  %14 = load ptr, ptr %13, align 8
  %15 = load i8, ptr %14, align 1
  %16 = icmp eq i8 %12, %15
  br label %23

17:                                               ; preds = %8
  %18 = getelementptr inbounds i8, ptr %0, i64 8
  %19 = load ptr, ptr %18, align 8
  %20 = getelementptr inbounds i8, ptr %1, i64 8
  %21 = load ptr, ptr %20, align 8
  %22 = call i1 @rt_same_bytes(ptr %19, ptr %21, i64 %5) nobuiltin nomerge
  br label %23

23:                                               ; preds = %17, %9, %8, %4, %2
  %24 = phi i1 [ true, %2 ], [ false, %4 ], [ %16, %9 ], [ true, %8 ], [ %22, %17 ]
  %25 = zext i1 %24 to i64
  ret i64 %25
}
;;@strHas
declare hidden i64 @strHas(ptr readonly, ptr readonly) nofree nounwind memory(read)
;;@strHasChar
declare hidden i64 @strHasChar(ptr readonly, i64) nounwind
;;@strHasLower
declare hidden i64 @strHasLower(ptr, ptr readonly) nounwind
;;@strIs2
define available_externally hidden i64 @strIs2(ptr readonly %0, i64 %1, i64 %2) nofree norecurse nosync  willreturn memory(read, inaccessiblemem: none) #0 {
  %4 = getelementptr inbounds i8, ptr %0, i64 8
  %5 = load ptr, ptr %4, align 8
  %6 = load i16, ptr %5, align 1
  %7 = getelementptr inbounds i8, ptr %5, i64 %1
  %8 = getelementptr inbounds i8, ptr %7, i64 -2
  %9 = load i16, ptr %8, align 1
  %10 = zext i16 %9 to i64
  %11 = shl nuw nsw i64 %10, 16
  %12 = zext i16 %6 to i64
  %13 = or disjoint i64 %11, %12
  %14 = icmp eq i64 %13, %2
  %15 = zext i1 %14 to i64
  ret i64 %15
}
;;@strIs4
define available_externally hidden i64 @strIs4(ptr readonly %0, i64 %1, i64 %2) nofree norecurse nosync  willreturn memory(read, inaccessiblemem: none) #0 {
  %4 = getelementptr inbounds i8, ptr %0, i64 8
  %5 = load ptr, ptr %4, align 8
  %6 = load i32, ptr %5, align 1
  %7 = getelementptr inbounds i8, ptr %5, i64 %1
  %8 = getelementptr inbounds i8, ptr %7, i64 -4
  %9 = load i32, ptr %8, align 1
  %10 = zext i32 %9 to i64
  %11 = shl nuw i64 %10, 32
  %12 = zext i32 %6 to i64
  %13 = or disjoint i64 %11, %12
  %14 = icmp eq i64 %13, %2
  %15 = zext i1 %14 to i64
  ret i64 %15
}
;;@strIsChar @char_str_long @strEq
define available_externally hidden i64 @strIsChar(ptr %0, i64 %1) #0 {
  %3 = icmp ult i64 %1, 256
  br i1 %3, label %4, label %14

4:                                                ; preds = %2
  %5 = load i64, ptr %0, align 8
  %6 = icmp eq i64 %5, 1
  br i1 %6, label %7, label %17

7:                                                ; preds = %4
  %8 = getelementptr inbounds i8, ptr %0, i64 8
  %9 = load ptr, ptr %8, align 8
  %10 = load i8, ptr %9, align 1
  %11 = zext i8 %10 to i64
  %12 = icmp eq i64 %1, %11
  %13 = zext i1 %12 to i64
  br label %17

14:                                               ; preds = %2
  %15 = call ptr @char_str_long(i64 %1) nobuiltin nomerge
  %16 = call i64 @strEq(ptr %0, ptr %15) nobuiltin nomerge nounwind
  br label %17

17:                                               ; preds = %14, %7, %4
  %18 = phi i64 [ %16, %14 ], [ 0, %4 ], [ %13, %7 ]
  ret i64 %18
}
;;@strRepeat
declare hidden ptr @strRepeat(ptr readonly, i64) nounwind
;;@strRepeat_at
declare hidden ptr @strRepeat_at(ptr, ptr, i64) nounwind
;;@strRuneLen
declare hidden i64 @strRuneLen(ptr readonly, i64) nofree norecurse nosync nounwind memory(read, inaccessiblemem: none)
;;@strSlice @llvm.smax.i64 @llvm.smin.i64 @rt_bad_bound @slice_cut @slice_step
define available_externally hidden ptr @strSlice(ptr %0, i64 %1, i64 %2, i64 %3, i64 %4, i64 %5) #0 {
  %7 = icmp eq i64 %5, 1
  br i1 %7, label %10, label %8, !prof !{!"branch_weights", i32 2000, i32 1}

8:                                                ; preds = %6
  %9 = call ptr @slice_step(ptr %0, i64 %1, i64 %2, i64 %3, i64 %4, i64 %5) nobuiltin nomerge
  br label %35

10:                                               ; preds = %6
  %11 = load i64, ptr %0, align 8
  switch i64 %2, label %14 [
    i64 0, label %21
    i64 2, label %12
  ]

12:                                               ; preds = %10
  %13 = add i64 %11, %1
  br label %17

14:                                               ; preds = %10
  %15 = icmp slt i64 %1, 0
  br i1 %15, label %16, label %17, !prof !{!"branch_weights", i32 1, i32 2000}

16:                                               ; preds = %14
  call void @rt_bad_bound(i64 %1) nobuiltin nomerge noreturn
  unreachable

17:                                               ; preds = %14, %12
  %18 = phi i64 [ %13, %12 ], [ %1, %14 ]
  %19 = call i64 @llvm.smax.i64(i64 %18, i64 0)
  %20 = call i64 @llvm.smin.i64(i64 %19, i64 %11)
  br label %21

21:                                               ; preds = %17, %10
  %22 = phi i64 [ %20, %17 ], [ %2, %10 ]
  switch i64 %4, label %25 [
    i64 0, label %32
    i64 2, label %23
  ]

23:                                               ; preds = %21
  %24 = add i64 %11, %3
  br label %28

25:                                               ; preds = %21
  %26 = icmp slt i64 %3, 0
  br i1 %26, label %27, label %28, !prof !{!"branch_weights", i32 1, i32 2000}

27:                                               ; preds = %25
  call void @rt_bad_bound(i64 %3) nobuiltin nomerge noreturn
  unreachable

28:                                               ; preds = %25, %23
  %29 = phi i64 [ %24, %23 ], [ %3, %25 ]
  %30 = call i64 @llvm.smax.i64(i64 %29, i64 0)
  %31 = call i64 @llvm.smin.i64(i64 %30, i64 %11)
  br label %32

32:                                               ; preds = %28, %21
  %33 = phi i64 [ %31, %28 ], [ %11, %21 ]
  %34 = call ptr @slice_cut(ptr nonnull %0, i64 %22, i64 %33) nobuiltin nomerge
  br label %35

35:                                               ; preds = %32, %8
  %36 = phi ptr [ %9, %8 ], [ %34, %32 ]
  ret ptr %36
}
;;@strSlice_at @llvm.smax.i64 @llvm.smin.i64 @piece_slow @rt_bad_bound @rt_stack_hi @rt_stack_lo @slice_step_at
define available_externally hidden ptr @strSlice_at(ptr %0, ptr %1, i64 %2, i64 %3, i64 %4, i64 %5, i64 %6) #0 {
  %8 = icmp eq i64 %6, 1
  br i1 %8, label %11, label %9, !prof !{!"branch_weights", i32 2000, i32 1}

9:                                                ; preds = %7
  %10 = call ptr @slice_step_at(ptr %0, ptr %1, i64 %2, i64 %3, i64 %4, i64 %5, i64 %6) nobuiltin nomerge
  br label %59

11:                                               ; preds = %7
  %12 = load i64, ptr %1, align 8
  switch i64 %3, label %15 [
    i64 0, label %22
    i64 2, label %13
  ]

13:                                               ; preds = %11
  %14 = add i64 %12, %2
  br label %18

15:                                               ; preds = %11
  %16 = icmp slt i64 %2, 0
  br i1 %16, label %17, label %18, !prof !{!"branch_weights", i32 1, i32 2000}

17:                                               ; preds = %15
  call void @rt_bad_bound(i64 %2) nobuiltin nomerge noreturn nounwind
  unreachable

18:                                               ; preds = %15, %13
  %19 = phi i64 [ %14, %13 ], [ %2, %15 ]
  %20 = call i64 @llvm.smax.i64(i64 %19, i64 0)
  %21 = call i64 @llvm.smin.i64(i64 %20, i64 %12)
  br label %22

22:                                               ; preds = %18, %11
  %23 = phi i64 [ %21, %18 ], [ %3, %11 ]
  switch i64 %5, label %26 [
    i64 0, label %33
    i64 2, label %24
  ]

24:                                               ; preds = %22
  %25 = add i64 %12, %4
  br label %29

26:                                               ; preds = %22
  %27 = icmp slt i64 %4, 0
  br i1 %27, label %28, label %29, !prof !{!"branch_weights", i32 1, i32 2000}

28:                                               ; preds = %26
  call void @rt_bad_bound(i64 %4) nobuiltin nomerge noreturn nounwind
  unreachable

29:                                               ; preds = %26, %24
  %30 = phi i64 [ %25, %24 ], [ %4, %26 ]
  %31 = call i64 @llvm.smax.i64(i64 %30, i64 0)
  %32 = call i64 @llvm.smin.i64(i64 %31, i64 %12)
  br label %33

33:                                               ; preds = %29, %22
  %34 = phi i64 [ %32, %29 ], [ %12, %22 ]
  %35 = icmp sgt i64 %34, %23
  %36 = sub i64 %34, %23
  %37 = select i1 %35, i64 %36, i64 0
  %38 = getelementptr inbounds i8, ptr %1, i64 8
  %39 = load ptr, ptr %38, align 8
  %40 = icmp eq ptr %0, null
  br i1 %40, label %54, label %41, !prof !{!"branch_weights", i32 1, i32 2000}

41:                                               ; preds = %33
  %42 = ptrtoint ptr %39 to i64
  %43 = load ptr, ptr @rt_stack_lo, align 8
  %44 = ptrtoint ptr %43 to i64
  %45 = sub i64 %42, %44
  %46 = load ptr, ptr @rt_stack_hi, align 8
  %47 = ptrtoint ptr %46 to i64
  %48 = sub i64 %47, %44
  %49 = icmp ult i64 %45, %48
  br i1 %49, label %54, label %50, !prof !{!"branch_weights", i32 1, i32 2000}

50:                                               ; preds = %41
  %51 = icmp eq i64 %37, %12
  %52 = icmp slt i64 %37, 2
  %53 = or i1 %52, %51
  br i1 %53, label %54, label %56, !prof !{!"branch_weights", i32 1, i32 2000}

54:                                               ; preds = %50, %41, %33
  %55 = call ptr @piece_slow(ptr %0, ptr nonnull %1, i64 %23, i64 %37) nobuiltin nomerge
  br label %59

56:                                               ; preds = %50
  %57 = getelementptr inbounds i8, ptr %39, i64 %23
  store i64 %37, ptr %0, align 8
  %58 = getelementptr inbounds i8, ptr %0, i64 8
  store ptr %57, ptr %58, align 8
  br label %59

59:                                               ; preds = %56, %54, %9
  %60 = phi ptr [ %10, %9 ], [ %55, %54 ], [ %0, %56 ]
  ret ptr %60
}
;;@strSub
declare hidden ptr @strSub(ptr readonly, i64, i64) nounwind
;;@strSub_at @piece_slow @rt_stack_hi @rt_stack_lo
define available_externally hidden ptr @strSub_at(ptr %0, ptr %1, i64 %2, i64 %3) #0 {
  %5 = getelementptr inbounds i8, ptr %1, i64 8
  %6 = load ptr, ptr %5, align 8
  %7 = icmp eq ptr %0, null
  br i1 %7, label %22, label %8, !prof !{!"branch_weights", i32 1, i32 2000}

8:                                                ; preds = %4
  %9 = ptrtoint ptr %6 to i64
  %10 = load ptr, ptr @rt_stack_lo, align 8
  %11 = ptrtoint ptr %10 to i64
  %12 = sub i64 %9, %11
  %13 = load ptr, ptr @rt_stack_hi, align 8
  %14 = ptrtoint ptr %13 to i64
  %15 = sub i64 %14, %11
  %16 = icmp ult i64 %12, %15
  br i1 %16, label %22, label %17, !prof !{!"branch_weights", i32 1, i32 2000}

17:                                               ; preds = %8
  %18 = load i64, ptr %1, align 8
  %19 = icmp eq i64 %3, %18
  %20 = icmp slt i64 %3, 2
  %21 = or i1 %20, %19
  br i1 %21, label %22, label %24, !prof !{!"branch_weights", i32 1, i32 2000}

22:                                               ; preds = %17, %8, %4
  %23 = call ptr @piece_slow(ptr %0, ptr nonnull %1, i64 %2, i64 %3) nobuiltin nomerge
  br label %27

24:                                               ; preds = %17
  %25 = getelementptr inbounds i8, ptr %6, i64 %2
  store i64 %3, ptr %0, align 8
  %26 = getelementptr inbounds i8, ptr %0, i64 8
  store ptr %25, ptr %26, align 8
  br label %27

27:                                               ; preds = %24, %22
  %28 = phi ptr [ %23, %22 ], [ %0, %24 ]
  ret ptr %28
}
;;@strToBig @bigBase
define available_externally hidden ptr @strToBig(ptr readonly %0) #0 {
  %2 = call ptr @bigBase(ptr %0, i64 10) nobuiltin nomerge
  ret ptr %2
}
;;@strToFloat
declare hidden double @strToFloat(ptr) nounwind
;;@strToInt
declare hidden i64 @strToInt(ptr) nounwind
;;@strToIntBase
declare hidden i64 @strToIntBase(ptr) nounwind
;;@str_buf @rt_alloc
define available_externally hidden ptr @str_buf(i64 %0, ptr writeonly %1) alwaysinline #0 {
  %3 = add i64 %0, 16
  %4 = call ptr @rt_alloc(i64 %3, i32 1) nobuiltin nomerge nounwind
  store i64 %0, ptr %4, align 8
  %5 = getelementptr inbounds i8, ptr %4, i64 16
  %6 = getelementptr inbounds i8, ptr %4, i64 8
  store ptr %5, ptr %6, align 8
  store ptr %5, ptr %1, align 8
  ret ptr %4
}
;;@str_bytes
declare hidden ptr @str_bytes(ptr readonly) nounwind
;;@str_c
declare hidden ptr @str_c(ptr) nounwind
;;@str_capitalize
declare hidden ptr @str_capitalize(ptr) nounwind
;;@str_center
declare hidden ptr @str_center(ptr, i64) nounwind
;;@str_center_
declare hidden ptr @str_center_(ptr, i64, ptr readonly) nounwind
;;@str_count
declare hidden i64 @str_count(ptr readonly, ptr readonly) nofree nounwind memory(read)
;;@str_endswith
declare hidden i64 @str_endswith(ptr readonly, ptr readonly) nounwind
;;@str_find
declare hidden i64 @str_find(ptr readonly, ptr readonly) nofree nounwind memory(read)
;;@str_find_
declare hidden i64 @str_find_(ptr readonly, ptr readonly, i64) nounwind
;;@str_isalnum
define available_externally hidden i64 @str_isalnum(ptr readonly %0) nofree norecurse nosync  memory(read, inaccessiblemem: none) #0 {
  %2 = load i64, ptr %0, align 8
  %3 = icmp sgt i64 %2, 0
  br i1 %3, label %4, label %20

4:                                                ; preds = %1
  %5 = getelementptr inbounds i8, ptr %0, i64 8
  %6 = load ptr, ptr %5, align 8
  br label %10

7:                                                ; preds = %10
  %8 = add nuw nsw i64 %11, 1
  %9 = icmp eq i64 %8, %2
  br i1 %9, label %20, label %10

10:                                               ; preds = %7, %4
  %11 = phi i64 [ 0, %4 ], [ %8, %7 ]
  %12 = getelementptr inbounds i8, ptr %6, i64 %11
  %13 = load i8, ptr %12, align 1
  %14 = and i8 %13, -33
  %15 = add i8 %14, -91
  %16 = icmp ult i8 %15, -26
  %17 = add i8 %13, -58
  %18 = icmp ult i8 %17, -10
  %19 = and i1 %18, %16
  br i1 %19, label %23, label %7

20:                                               ; preds = %7, %1
  %21 = icmp ne i64 %2, 0
  %22 = zext i1 %21 to i64
  br label %23

23:                                               ; preds = %20, %10
  %24 = phi i64 [ %22, %20 ], [ 0, %10 ]
  ret i64 %24
}
;;@str_isalpha
define available_externally hidden i64 @str_isalpha(ptr readonly %0) nofree norecurse nosync  memory(read, inaccessiblemem: none) #0 {
  %2 = load i64, ptr %0, align 8
  %3 = icmp sgt i64 %2, 0
  br i1 %3, label %4, label %17

4:                                                ; preds = %1
  %5 = getelementptr inbounds i8, ptr %0, i64 8
  %6 = load ptr, ptr %5, align 8
  br label %10

7:                                                ; preds = %10
  %8 = add nuw nsw i64 %11, 1
  %9 = icmp eq i64 %8, %2
  br i1 %9, label %17, label %10

10:                                               ; preds = %7, %4
  %11 = phi i64 [ 0, %4 ], [ %8, %7 ]
  %12 = getelementptr inbounds i8, ptr %6, i64 %11
  %13 = load i8, ptr %12, align 1
  %14 = and i8 %13, -33
  %15 = add i8 %14, -91
  %16 = icmp ult i8 %15, -26
  br i1 %16, label %20, label %7

17:                                               ; preds = %7, %1
  %18 = icmp ne i64 %2, 0
  %19 = zext i1 %18 to i64
  br label %20

20:                                               ; preds = %17, %10
  %21 = phi i64 [ %19, %17 ], [ 0, %10 ]
  ret i64 %21
}
;;@str_isdigit
define available_externally hidden i64 @str_isdigit(ptr readonly %0) nofree norecurse nosync  memory(read, inaccessiblemem: none) #0 {
  %2 = load i64, ptr %0, align 8
  %3 = icmp sgt i64 %2, 0
  br i1 %3, label %4, label %16

4:                                                ; preds = %1
  %5 = getelementptr inbounds i8, ptr %0, i64 8
  %6 = load ptr, ptr %5, align 8
  br label %10

7:                                                ; preds = %10
  %8 = add nuw nsw i64 %11, 1
  %9 = icmp eq i64 %8, %2
  br i1 %9, label %16, label %10

10:                                               ; preds = %7, %4
  %11 = phi i64 [ 0, %4 ], [ %8, %7 ]
  %12 = getelementptr inbounds i8, ptr %6, i64 %11
  %13 = load i8, ptr %12, align 1
  %14 = add i8 %13, -58
  %15 = icmp ult i8 %14, -10
  br i1 %15, label %19, label %7

16:                                               ; preds = %7, %1
  %17 = icmp ne i64 %2, 0
  %18 = zext i1 %17 to i64
  br label %19

19:                                               ; preds = %16, %10
  %20 = phi i64 [ %18, %16 ], [ 0, %10 ]
  ret i64 %20
}
;;@str_islower
declare hidden i64 @str_islower(ptr readonly) nofree norecurse nosync nounwind memory(read, inaccessiblemem: none)
;;@str_isspace
define available_externally hidden i64 @str_isspace(ptr readonly %0) nofree norecurse nosync  memory(read, inaccessiblemem: none) #0 {
  %2 = load i64, ptr %0, align 8
  %3 = icmp sgt i64 %2, 0
  br i1 %3, label %4, label %14

4:                                                ; preds = %1
  %5 = getelementptr inbounds i8, ptr %0, i64 8
  %6 = load ptr, ptr %5, align 8
  br label %7

7:                                                ; preds = %11, %4
  %8 = phi i64 [ 0, %4 ], [ %12, %11 ]
  %9 = getelementptr inbounds i8, ptr %6, i64 %8
  %10 = load i8, ptr %9, align 1
  switch i8 %10, label %17 [
    i8 32, label %11
    i8 13, label %11
    i8 12, label %11
    i8 11, label %11
    i8 10, label %11
    i8 9, label %11
  ]

11:                                               ; preds = %7, %7, %7, %7, %7, %7
  %12 = add nuw nsw i64 %8, 1
  %13 = icmp eq i64 %12, %2
  br i1 %13, label %14, label %7

14:                                               ; preds = %11, %1
  %15 = icmp ne i64 %2, 0
  %16 = zext i1 %15 to i64
  br label %17

17:                                               ; preds = %14, %7
  %18 = phi i64 [ %16, %14 ], [ 0, %7 ]
  ret i64 %18
}
;;@str_isupper
declare hidden i64 @str_isupper(ptr readonly) nofree norecurse nosync nounwind memory(read, inaccessiblemem: none)
;;@str_join
declare hidden ptr @str_join(ptr readonly, ptr readonly) nounwind
;;@str_ljust
declare hidden ptr @str_ljust(ptr, i64) nounwind
;;@str_ljust_
declare hidden ptr @str_ljust_(ptr, i64, ptr readonly) nounwind
;;@str_ljust_at
declare hidden ptr @str_ljust_at(ptr, ptr, i64) nounwind
;;@str_lower
declare hidden ptr @str_lower(ptr) nounwind
;;@str_lstrip
declare hidden ptr @str_lstrip(ptr readonly) nounwind
;;@str_lstrip_
declare hidden ptr @str_lstrip_(ptr readonly, ptr readonly) nounwind
;;@str_new
declare hidden ptr @str_new(ptr, i64) nounwind
;;@str_next_line
declare hidden ptr @str_next_line(ptr readonly, ptr) nounwind
;;@str_next_line_at
declare hidden ptr @str_next_line_at(ptr, ptr, ptr) nounwind
;;@str_partition
declare hidden ptr @str_partition(ptr, ptr) nounwind
;;@str_removeprefix
declare hidden ptr @str_removeprefix(ptr readonly, ptr readonly) nounwind
;;@str_removesuffix
declare hidden ptr @str_removesuffix(ptr readonly, ptr readonly) nounwind
;;@str_replace @str_replace_
define available_externally hidden ptr @str_replace(ptr %0, ptr readonly %1, ptr readonly %2) #0 {
  %4 = call ptr @str_replace_(ptr %0, ptr %1, ptr %2, i64 -1) nobuiltin nomerge
  ret ptr %4
}
;;@str_replace_
declare hidden ptr @str_replace_(ptr readonly, ptr readonly, ptr readonly, i64) nounwind
;;@str_rfind
declare hidden i64 @str_rfind(ptr readonly, ptr readonly) nofree nounwind memory(read)
;;@str_rjust
declare hidden ptr @str_rjust(ptr, i64) nounwind
;;@str_rjust_
declare hidden ptr @str_rjust_(ptr, i64, ptr readonly) nounwind
;;@str_rjust_at
declare hidden ptr @str_rjust_at(ptr, ptr, i64) nounwind
;;@str_rstrip
declare hidden ptr @str_rstrip(ptr readonly) nounwind
;;@str_rstrip_
declare hidden ptr @str_rstrip_(ptr readonly, ptr readonly) nounwind
;;@str_split
declare hidden ptr @str_split(ptr) nounwind
;;@str_split_
declare hidden ptr @str_split_(ptr, ptr readonly) nounwind
;;@str_split__
declare hidden ptr @str_split__(ptr, ptr readonly, i64) nounwind
;;@str_split___at
declare hidden ptr @str_split___at(ptr, ptr, ptr readonly, i64) nounwind
;;@str_split__at
declare hidden ptr @str_split__at(ptr, ptr, ptr readonly) nounwind
;;@str_split_at
declare hidden ptr @str_split_at(ptr, ptr) nounwind
;;@str_split_part
declare hidden ptr @str_split_part(ptr, ptr) nounwind
;;@str_split_part_
declare hidden ptr @str_split_part_(ptr, ptr readonly, ptr) nounwind
;;@str_splitlines
declare hidden ptr @str_splitlines(ptr) nounwind
;;@str_splitlines_part
declare hidden ptr @str_splitlines_part(ptr, ptr) nounwind
;;@str_startswith @rt_same_bytes
define available_externally hidden i64 @str_startswith(ptr readonly %0, ptr readonly %1) #0 {
  %3 = load i64, ptr %1, align 8
  %4 = load i64, ptr %0, align 8
  %5 = icmp slt i64 %4, %3
  br i1 %5, label %21, label %6

6:                                                ; preds = %2
  %7 = icmp eq i64 %3, 0
  br i1 %7, label %21, label %8

8:                                                ; preds = %6
  %9 = getelementptr inbounds i8, ptr %0, i64 8
  %10 = load ptr, ptr %9, align 8
  %11 = load i8, ptr %10, align 1
  %12 = getelementptr inbounds i8, ptr %1, i64 8
  %13 = load ptr, ptr %12, align 8
  %14 = load i8, ptr %13, align 1
  %15 = icmp eq i8 %11, %14
  br i1 %15, label %16, label %21

16:                                               ; preds = %8
  %17 = icmp eq i64 %3, 1
  br i1 %17, label %21, label %18

18:                                               ; preds = %16
  %19 = call i1 @rt_same_bytes(ptr nonnull %10, ptr nonnull %13, i64 %3) nobuiltin nomerge nounwind
  %20 = zext i1 %19 to i64
  br label %21

21:                                               ; preds = %18, %16, %8, %6, %2
  %22 = phi i64 [ 1, %6 ], [ 0, %2 ], [ 0, %8 ], [ 1, %16 ], [ %20, %18 ]
  ret i64 %22
}
;;@str_strip
declare hidden ptr @str_strip(ptr) nounwind
;;@str_strip_
declare hidden ptr @str_strip_(ptr readonly, ptr readonly) nounwind
;;@str_strip_at
declare hidden ptr @str_strip_at(ptr, ptr) nounwind
;;@str_trim_space
declare hidden ptr @str_trim_space(ptr readonly) nounwind
;;@str_upper
declare hidden ptr @str_upper(ptr) nounwind
;;@str_zfill
declare hidden ptr @str_zfill(ptr, i64) nounwind
;;@sumBig @bigAdd @bigOf
define available_externally hidden ptr @sumBig(ptr readonly %0) #0 {
  %2 = call ptr @bigOf(i64 0) nobuiltin nomerge nounwind
  %3 = load i64, ptr %0, align 8
  %4 = icmp sgt i64 %3, 0
  br i1 %4, label %5, label %7

5:                                                ; preds = %1
  %6 = getelementptr inbounds i8, ptr %0, i64 16
  br label %9

7:                                                ; preds = %9, %1
  %8 = phi ptr [ %2, %1 ], [ %15, %9 ]
  ret ptr %8

9:                                                ; preds = %9, %5
  %10 = phi i64 [ 0, %5 ], [ %16, %9 ]
  %11 = phi ptr [ %2, %5 ], [ %15, %9 ]
  %12 = load ptr, ptr %6, align 8
  %13 = getelementptr inbounds ptr, ptr %12, i64 %10
  %14 = load ptr, ptr %13, align 8
  %15 = call ptr @bigAdd(ptr %11, ptr %14) nobuiltin nomerge nounwind
  %16 = add nuw nsw i64 %10, 1
  %17 = load i64, ptr %0, align 8
  %18 = icmp slt i64 %16, %17
  br i1 %18, label %9, label %7
}
;;@sumFloat
declare hidden double @sumFloat(ptr readonly) nofree norecurse nosync nounwind memory(read, inaccessiblemem: none)
;;@sumFloatFrom
declare hidden double @sumFloatFrom(ptr readonly, double) nofree norecurse nosync nounwind memory(read, inaccessiblemem: none)
;;@sumInt @iadd
define available_externally hidden i64 @sumInt(ptr readonly %0) #0 {
  %2 = load i64, ptr %0, align 8
  %3 = icmp sgt i64 %2, 0
  br i1 %3, label %4, label %6

4:                                                ; preds = %1
  %5 = getelementptr inbounds i8, ptr %0, i64 16
  br label %8

6:                                                ; preds = %8, %1
  %7 = phi i64 [ 0, %1 ], [ %14, %8 ]
  ret i64 %7

8:                                                ; preds = %8, %4
  %9 = phi i64 [ 0, %4 ], [ %15, %8 ]
  %10 = phi i64 [ 0, %4 ], [ %14, %8 ]
  %11 = load ptr, ptr %5, align 8
  %12 = getelementptr inbounds i64, ptr %11, i64 %9
  %13 = load i64, ptr %12, align 8
  %14 = call i64 @iadd(i64 %10, i64 %13) nobuiltin nomerge nounwind
  %15 = add nuw nsw i64 %9, 1
  %16 = load i64, ptr %0, align 8
  %17 = icmp slt i64 %15, %16
  br i1 %17, label %8, label %6
}
;;@sys_close
declare hidden void @sys_close(i64) nounwind
;;@sys_fsync
declare hidden i64 @sys_fsync(i64) nounwind
;;@sys_open
declare hidden i64 @sys_open(ptr, i64, i64) nounwind
;;@sys_rename
declare hidden i64 @sys_rename(ptr, ptr) nounwind
;;@sys_rmdir
declare hidden i64 @sys_rmdir(ptr) nounwind
;;@sys_unlink
declare hidden i64 @sys_unlink(ptr) nounwind
;;@table_add
declare hidden ptr @table_add(ptr readonly, ptr readonly) nounwind
;;@table_after
declare hidden void @table_after(ptr readonly, ptr readnone) nounwind
;;@table_all
declare hidden ptr @table_all(ptr readonly, i64, ptr readonly) nounwind
;;@table_before
declare hidden void @table_before(ptr readonly, ptr) nounwind
;;@table_before_held
declare hidden i64 @table_before_held(ptr readonly, ptr) nounwind
;;@table_broken
declare hidden i1 @table_broken(ptr readonly, ptr writeonly, ptr writeonly, ptr writeonly) nounwind
;;@table_collisions
declare hidden i64 @table_collisions(ptr readonly, ptr writeonly, i1 zeroext) nounwind
;;@table_count
declare hidden i64 @table_count(ptr readonly, i64, ptr readonly) nounwind
;;@table_delete
declare hidden void @table_delete(ptr readonly, ptr) nounwind
;;@table_doubles
declare hidden void @table_doubles(ptr readonly, i1 zeroext) nounwind
;;@table_doubles_done
declare hidden void @table_doubles_done(ptr readonly) nounwind
;;@table_drop
declare hidden void @table_drop(ptr readonly, i64) nounwind
;;@table_find
declare hidden ptr @table_find(ptr readonly, i64, ptr readonly) nounwind
;;@table_get
declare hidden ptr @table_get(ptr readonly, i64) nounwind
;;@table_give_up
declare hidden void @table_give_up(i64) nounwind
;;@table_hold
declare hidden void @table_hold(ptr readonly, ptr) nounwind
;;@table_last
define available_externally hidden i64 @table_last(ptr readonly %0) nofree norecurse nosync  willreturn memory(read, inaccessiblemem: none) #0 {
  %2 = load ptr, ptr %0, align 8
  %3 = getelementptr inbounds i8, ptr %2, i64 40
  %4 = load i64, ptr %3, align 8
  ret i64 %4
}
;;@table_let_go
declare hidden void @table_let_go(ptr readonly, ptr readnone) nounwind
;;@table_list
declare hidden ptr @table_list(ptr readonly) nounwind
;;@table_load
declare hidden void @table_load(ptr readonly, ptr) nounwind
;;@table_may_double
declare hidden void @table_may_double(ptr readonly, i64, i1 zeroext) nofree nosync nounwind memory(readwrite, inaccessiblemem: none)
;;@table_next
declare hidden ptr @table_next(ptr readonly, ptr) nounwind
;;@table_part
declare hidden ptr @table_part(ptr readonly, i64, ptr readonly, ptr) nounwind
;;@table_read
declare hidden i1 @table_read(ptr readonly, ptr, i1 zeroext) nounwind
;;@table_row @flat_get @rt.by_id_of_view @view_on
define available_externally hidden ptr @table_row(ptr readonly %0, i64 %1) #0 {
  %3 = load ptr, ptr %0, align 8
  %4 = load i8, ptr @view_on, align 1
  %5 = trunc i8 %4 to i1
  br i1 %5, label %6, label %8, !prof !{!"branch_weights", i32 1, i32 2000}

6:                                                ; preds = %2
  %7 = call ptr @rt.by_id_of_view(ptr %3, i64 %1) nobuiltin nomerge
  br label %15

8:                                                ; preds = %2
  %9 = getelementptr inbounds i8, ptr %3, i64 40
  %10 = load i64, ptr %9, align 8
  %11 = icmp sgt i64 %1, %10
  br i1 %11, label %15, label %12

12:                                               ; preds = %8
  %13 = getelementptr inbounds i8, ptr %3, i64 8
  %14 = call ptr @flat_get(ptr nonnull %13, i64 %1) nobuiltin nomerge nounwind
  br label %15

15:                                               ; preds = %12, %8, %6
  %16 = phi ptr [ %7, %6 ], [ null, %8 ], [ %14, %12 ]
  ret ptr %16
}
;;@table_set_last
define available_externally hidden void @table_set_last(ptr readonly %0, i64 %1) nofree norecurse nosync  willreturn memory(readwrite, inaccessiblemem: none) #0 {
  %3 = load ptr, ptr %0, align 8
  %4 = getelementptr inbounds i8, ptr %3, i64 40
  %5 = load i64, ptr %4, align 8
  %6 = icmp sgt i64 %1, %5
  br i1 %6, label %7, label %8

7:                                                ; preds = %2
  store i64 %1, ptr %4, align 8
  br label %8

8:                                                ; preds = %7, %2
  ret void
}
;;@table_size
define available_externally hidden i64 @table_size(ptr readonly %0) nofree norecurse nosync  willreturn memory(read, inaccessiblemem: none) #0 {
  %2 = load ptr, ptr %0, align 8
  %3 = getelementptr inbounds i8, ptr %2, i64 32
  %4 = load i64, ptr %3, align 8
  ret i64 %4
}
;;@table_slice
declare hidden ptr @table_slice(ptr readonly, i64, i64, i64, i64, i64) nounwind
;;@table_stored @ids_after
define available_externally hidden ptr @table_stored(ptr readonly %0, i64 %1, i1 zeroext %2) #0 {
  %4 = load ptr, ptr %0, align 8
  %5 = getelementptr inbounds i8, ptr %4, i64 8
  %6 = call ptr @ids_after(ptr nonnull %5, i64 %1, i1 zeroext %2) nobuiltin nomerge nounwind
  ret ptr %6
}
;;@tables_back
declare hidden i64 @tables_back(i64) nounwind
;;@tables_changing @tx
define available_externally hidden i64 @tables_changing() nofree norecurse nosync  willreturn memory(read, argmem: none, inaccessiblemem: none) #0 {
  %1 = load i64, ptr getelementptr inbounds (i8, ptr @tx, i64 56), align 8
  %2 = load i64, ptr getelementptr inbounds (i8, ptr @tx, i64 32), align 8
  %3 = add i64 %2, %1
  ret i64 %3
}
;;@tables_empty
declare hidden void @tables_empty() nounwind
;;@tables_go_on @tx
define available_externally hidden void @tables_go_on(i64 %0) nofree norecurse nosync  willreturn memory(write, argmem: none, inaccessiblemem: none) #0 {
  %2 = icmp sgt i64 %0, 0
  br i1 %2, label %3, label %4

3:                                                ; preds = %1
  store i64 %0, ptr getelementptr inbounds (i8, ptr @tx, i64 56), align 8
  br label %4

4:                                                ; preds = %3, %1
  ret void
}
;;@tables_init
declare hidden void @tables_init(ptr) nounwind
;;@tables_opened @data_is_open
define available_externally hidden void @tables_opened() nofree norecurse nosync  willreturn memory(write, argmem: none, inaccessiblemem: none) #0 {
  store i1 true, ptr @data_is_open, align 1
  ret void
}
;;@tables_reset
declare hidden void @tables_reset() nounwind
;;@tables_serving @serving
define available_externally hidden void @tables_serving(i1 zeroext %0) nofree norecurse nosync  willreturn memory(write, argmem: none, inaccessiblemem: none) #0 {
  %2 = zext i1 %0 to i8
  store i8 %2, ptr @serving, align 1
  ret void
}
;;@tables_share
declare hidden void @tables_share(i64) nounwind
;;@tables_shared
declare hidden void @tables_shared() nounwind
;;@tables_start @program.1155 @tables_init @tables_start.none
define available_externally hidden void @tables_start() #0 {
  %1 = load ptr, ptr @program.1155, align 8
  %2 = icmp eq ptr %1, null
  br i1 %2, label %3, label %4

3:                                                ; preds = %0
  call void @tables_init(ptr nonnull @tables_start.none) nobuiltin nomerge
  br label %4

4:                                                ; preds = %3, %0
  ret void
}
;;@tables_start.none
@tables_start.none = external hidden global [72 x i8], align 8
;;@tables_sync @data_sync @view_on @view_synced
define available_externally hidden i64 @tables_sync() #0 {
  %1 = call i64 @data_sync() nobuiltin nomerge nounwind
  %2 = load i8, ptr @view_on, align 1
  %3 = trunc i8 %2 to i1
  %4 = icmp sgt i64 %1, -1
  %5 = select i1 %3, i1 %4, i1 false
  br i1 %5, label %6, label %7

6:                                                ; preds = %0
  call void @view_synced(i64 %1) nobuiltin nomerge nounwind
  br label %7

7:                                                ; preds = %6, %0
  ret i64 %1
}
;;@tables_wait
declare hidden i64 @tables_wait() nounwind
;;@text_own
declare hidden ptr @text_own(ptr) nounwind
;;@text_ret
declare hidden ptr @text_ret(ptr, ptr, i64, ptr) nounwind
;;@threshold
@threshold = external hidden global [8 x i8], align 8
;;@tls_wire
declare hidden void @tls_wire(ptr writeonly) nounwind
;;@today_
declare hidden ptr @today_() nounwind
;;@told
@told = external hidden global [1 x i8], align 1
;;@told.1401
@told.1401 = external hidden global [8 x i8], align 8
;;@two_sockets
declare hidden i1 @two_sockets(ptr) nounwind
;;@tx
@tx = external hidden global [64 x i8], align 8
;;@tx_changed @tx
define available_externally hidden i1 @tx_changed() nofree norecurse nosync  willreturn memory(read, argmem: none, inaccessiblemem: none) #0 {
  %1 = load ptr, ptr getelementptr inbounds (i8, ptr @tx, i64 8), align 8
  %2 = icmp ne ptr %1, null
  ret i1 %2
}
;;@tx_commit
declare hidden i64 @tx_commit() nounwind
;;@tx_undo
declare hidden void @tx_undo() nounwind
;;@unix_time_
declare hidden i64 @unix_time_(ptr) nounwind
;;@valid_utf8_str
declare hidden i1 @valid_utf8_str(ptr readonly) nofree norecurse nosync nounwind memory(read, inaccessiblemem: none)
;;@value_changes
declare hidden i1 @value_changes(ptr) nounwind
;;@value_copy
declare hidden i64 @value_copy(ptr, i64) nounwind
;;@version_forward %struct.Holder @area
define available_externally hidden ptr @version_forward(i64 %0) nofree norecurse #0 {
  %2 = load ptr, ptr @area, align 8
  %3 = getelementptr inbounds i8, ptr %2, i64 512
  %4 = getelementptr inbounds %struct.Holder, ptr %3, i64 %0
  %5 = load atomic i64, ptr %2 acquire, align 8
  %6 = inttoptr i64 %5 to ptr
  %7 = getelementptr inbounds i8, ptr %4, i64 16
  br label %8

8:                                                ; preds = %8, %1
  %9 = phi ptr [ %6, %1 ], [ %12, %8 ]
  %10 = ptrtoint ptr %9 to i64
  store atomic i64 %10, ptr %7 release, align 16
  fence seq_cst
  %11 = load atomic i64, ptr %2 acquire, align 8
  %12 = inttoptr i64 %11 to ptr
  %13 = icmp eq ptr %9, %12
  br i1 %13, label %14, label %8

14:                                               ; preds = %8
  %15 = getelementptr inbounds i8, ptr %4, i64 8
  store atomic i64 %10, ptr %15 release, align 8
  ret ptr %9
}
;;@version_hold %struct.Holder @area
define available_externally hidden ptr @version_hold(i64 %0, i1 zeroext %1) nofree norecurse #0 {
  %3 = load ptr, ptr @area, align 8
  %4 = getelementptr inbounds i8, ptr %3, i64 512
  %5 = getelementptr inbounds %struct.Holder, ptr %4, i64 %0
  %6 = select i1 %1, i64 0, i64 128
  %7 = getelementptr inbounds i8, ptr %3, i64 %6
  %8 = load atomic i64, ptr %7 acquire, align 8
  %9 = inttoptr i64 %8 to ptr
  %10 = getelementptr inbounds i8, ptr %5, i64 16
  br label %11

11:                                               ; preds = %11, %2
  %12 = phi ptr [ %9, %2 ], [ %15, %11 ]
  %13 = ptrtoint ptr %12 to i64
  store atomic i64 %13, ptr %10 release, align 16
  fence seq_cst
  %14 = load atomic i64, ptr %7 acquire, align 8
  %15 = inttoptr i64 %14 to ptr
  %16 = icmp eq ptr %12, %15
  br i1 %16, label %17, label %11

17:                                               ; preds = %11
  %18 = getelementptr inbounds i8, ptr %5, i64 8
  store atomic i64 %13, ptr %18 release, align 8
  store atomic i64 %13, ptr %5 release, align 128
  ret ptr %12
}
;;@version_leave %struct.Holder @area
define available_externally hidden void @version_leave(i64 %0) nofree norecurse  willreturn memory(readwrite, inaccessiblemem: none) #0 {
  %2 = load ptr, ptr @area, align 8
  %3 = getelementptr inbounds i8, ptr %2, i64 512
  %4 = getelementptr inbounds %struct.Holder, ptr %3, i64 %0
  store atomic i64 0, ptr %4 release, align 128
  %5 = getelementptr inbounds i8, ptr %4, i64 8
  store atomic i64 0, ptr %5 release, align 8
  %6 = getelementptr inbounds i8, ptr %4, i64 16
  store atomic i64 0, ptr %6 release, align 16
  ret void
}
;;@version_lost %struct.ColKey
define available_externally hidden i1 @version_lost(ptr readonly %0, i64 %1) nofree norecurse nosync  memory(read, inaccessiblemem: none) #0 {
  %3 = getelementptr inbounds i8, ptr %0, i64 40
  %4 = load ptr, ptr %3, align 8
  %5 = icmp eq ptr %4, null
  br i1 %5, label %9, label %6

6:                                                ; preds = %2
  %7 = getelementptr inbounds i8, ptr %4, i64 8
  %8 = load i64, ptr %7, align 8
  br label %9

9:                                                ; preds = %6, %2
  %10 = phi i64 [ 0, %2 ], [ %8, %6 ]
  br label %11

11:                                               ; preds = %20, %9
  %12 = phi i64 [ %13, %20 ], [ %10, %9 ]
  %13 = add i64 %12, -1
  %14 = icmp eq i64 %12, 0
  br i1 %14, label %23, label %15

15:                                               ; preds = %11
  %16 = getelementptr %struct.ColKey, ptr %4, i64 %12
  %17 = getelementptr inbounds i8, ptr %16, i64 8
  %18 = load i64, ptr %17, align 8
  %19 = icmp ugt i64 %1, %18
  br i1 %19, label %23, label %20

20:                                               ; preds = %15
  %21 = load i64, ptr %16, align 8
  %22 = icmp ugt i64 %21, %1
  br i1 %22, label %11, label %23

23:                                               ; preds = %20, %15, %11
  %24 = phi i1 [ false, %15 ], [ false, %11 ], [ true, %20 ]
  ret i1 %24
}
;;@versions_blocks
declare hidden void @versions_blocks(ptr readonly, ptr) nounwind
;;@versions_clean
declare hidden void @versions_clean() nounwind
;;@versions_open
declare hidden i1 @versions_open(i64, i64) nounwind
;;@versions_repair
declare hidden void @versions_repair() nounwind
;;@versions_synced
declare hidden void @versions_synced(i64, i64) nofree norecurse nounwind
;;@vids_after %struct.ByIdScan @byid_next @byid_scan
define available_externally hidden ptr @vids_after(ptr %0, i64 %1) #0 {
  %3 = alloca %struct.ByIdScan, align 8
  call void @byid_scan(ptr nonnull %3, ptr %0, i64 %1) nobuiltin nomerge nounwind
  %4 = call ptr @byid_next(ptr nonnull %3) nobuiltin nomerge nounwind
  ret ptr %4
}
;;@vids_room
declare hidden i1 @vids_room(ptr, i64) nounwind
;;@vids_set @byid_set @nspare @rt.drop.1418 @rt.ready.1419 @rt.take.1417 @space_view.s @spare.1420 @store_alloc @view_lame
define available_externally hidden void @vids_set(ptr %0, i64 %1, ptr %2) #0 {
  %4 = load i64, ptr @nspare, align 8
  %5 = icmp slt i64 %4, 40
  br i1 %5, label %6, label %15

6:                                                ; preds = %11, %3
  %7 = call ptr @store_alloc(i64 1088) nobuiltin nomerge nounwind
  %8 = load i64, ptr @nspare, align 8
  %9 = getelementptr inbounds ptr, ptr @spare.1420, i64 %8
  store ptr %7, ptr %9, align 8
  %10 = icmp eq ptr %7, null
  br i1 %10, label %14, label %11

11:                                               ; preds = %6
  %12 = add i64 %8, 1
  store i64 %12, ptr @nspare, align 8
  %13 = icmp slt i64 %12, 40
  br i1 %13, label %6, label %15

14:                                               ; preds = %6
  store i8 1, ptr @view_lame, align 1
  br label %20

15:                                               ; preds = %11, %3
  %16 = load ptr, ptr getelementptr inbounds (i8, ptr @space_view.s, i64 24), align 8
  %17 = icmp eq ptr %16, null
  br i1 %17, label %18, label %19

18:                                               ; preds = %15
  store ptr @rt.take.1417, ptr getelementptr inbounds (i8, ptr @space_view.s, i64 24), align 8
  store ptr @rt.drop.1418, ptr getelementptr inbounds (i8, ptr @space_view.s, i64 32), align 8
  store ptr @rt.ready.1419, ptr getelementptr inbounds (i8, ptr @space_view.s, i64 40), align 8
  br label %19

19:                                               ; preds = %18, %15
  call void @byid_set(ptr nonnull @space_view.s, ptr %0, i64 %1, ptr %2) nobuiltin nomerge nounwind
  br label %20

20:                                               ; preds = %19, %14
  ret void
}
;;@view_back
declare hidden i1 @view_back() nounwind
;;@view_clean
declare hidden void @view_clean() nounwind
;;@view_close @charged @rt_held @rt_shrink @shared_close @store_shared @store_shared_free
define available_externally hidden void @view_close() #0 {
  store ptr null, ptr @rt_shrink, align 8
  call void @shared_close() nobuiltin nomerge nounwind
  %1 = load i64, ptr @charged, align 8
  %2 = load i64, ptr @rt_held, align 8
  %3 = sub i64 %2, %1
  store i64 %3, ptr @rt_held, align 8
  store i64 0, ptr @store_shared_free, align 8
  store i64 0, ptr @store_shared, align 8
  store i64 0, ptr @charged, align 8
  ret void
}
;;@view_commit
declare hidden ptr @view_commit(ptr readonly) nounwind
;;@view_direct
@view_direct = external hidden global [1 x i8], align 1
;;@view_forget @byid_place @byid_set @byid_trim @space_here
define available_externally hidden void @view_forget(ptr %0, i64 %1) #0 {
  %3 = getelementptr inbounds i8, ptr %0, i64 160
  %4 = call i1 @byid_place(ptr nonnull %3, i64 %1) nobuiltin nomerge nounwind
  br i1 %4, label %5, label %8

5:                                                ; preds = %2
  %6 = call ptr @space_here() nobuiltin nomerge nounwind
  call void @byid_set(ptr %6, ptr nonnull %3, i64 %1, ptr null) nobuiltin nomerge nounwind
  %7 = call ptr @space_here() nobuiltin nomerge nounwind
  call void @byid_trim(ptr %7, ptr nonnull %3, i64 %1) nobuiltin nomerge nounwind
  br label %8

8:                                                ; preds = %5, %2
  ret void
}
;;@view_has @at @byid_get
define available_externally hidden i1 @view_has(ptr readonly %0, i64 %1) #0 {
  %3 = load ptr, ptr @at, align 8
  %4 = getelementptr inbounds i8, ptr %3, i64 56
  %5 = getelementptr inbounds i8, ptr %0, i64 136
  %6 = load i64, ptr %5, align 8
  %7 = getelementptr inbounds ptr, ptr %4, i64 %6
  %8 = load ptr, ptr %7, align 8
  %9 = icmp eq ptr %8, null
  br i1 %9, label %14, label %10

10:                                               ; preds = %2
  %11 = getelementptr inbounds i8, ptr %8, i64 24
  %12 = call ptr @byid_get(ptr nonnull %11, i64 %1) nobuiltin nomerge nounwind
  %13 = icmp ne ptr %12, null
  br label %14

14:                                               ; preds = %10, %2
  %15 = phi i1 [ false, %2 ], [ %13, %10 ]
  ret i1 %15
}
;;@view_has_index %struct.anon.3 @at
define available_externally hidden i1 @view_has_index(ptr readonly %0, i64 %1) nofree norecurse nosync  willreturn memory(read, inaccessiblemem: none) #0 {
  %3 = load ptr, ptr @at, align 8
  %4 = getelementptr inbounds i8, ptr %3, i64 56
  %5 = getelementptr inbounds i8, ptr %0, i64 136
  %6 = load i64, ptr %5, align 8
  %7 = getelementptr inbounds ptr, ptr %4, i64 %6
  %8 = load ptr, ptr %7, align 8
  %9 = getelementptr %struct.anon.3, ptr %8, i64 %1
  %10 = getelementptr i8, ptr %9, i64 56
  %11 = load i8, ptr %10, align 8
  %12 = trunc i8 %11 to i1
  ret i1 %12
}
;;@view_hold
declare hidden void @view_hold(ptr readonly, ptr) nounwind
;;@view_index
declare hidden ptr @view_index(ptr, i64, ptr readonly, i64) nounwind
;;@view_lame
@view_lame = external hidden global [1 x i8], align 1
;;@view_latest @at
define available_externally hidden i64 @view_latest() nofree norecurse  willreturn memory(readwrite, inaccessiblemem: none) #0 {
  %1 = load ptr, ptr @at, align 8
  %2 = getelementptr inbounds i8, ptr %1, i64 24
  %3 = load atomic i64, ptr %2 acquire, align 8
  ret i64 %3
}
;;@view_leave @reader @version_leave
define available_externally hidden void @view_leave() #0 {
  %1 = load i64, ptr @reader, align 8
  call void @version_leave(i64 %1) nobuiltin nomerge nounwind
  ret void
}
;;@view_let_go
declare hidden i1 @view_let_go(ptr) nounwind
;;@view_look
declare hidden void @view_look() nounwind
;;@view_loosen
declare hidden void @view_loosen(ptr readonly, ptr) nounwind
;;@view_may_grow
declare hidden i1 @view_may_grow() nounwind
;;@view_on
@view_on = external hidden global [1 x i8], align 1
;;@view_open
declare hidden i1 @view_open(i64) nounwind
;;@view_own
declare hidden ptr @view_own(ptr, ptr readonly) nounwind
;;@view_reader @reader @rt_shrink @seen @shared_only_read
define available_externally hidden void @view_reader(i64 %0) #0 {
  %2 = add i64 %0, 1
  store i64 %2, ptr @reader, align 8
  store i64 0, ptr @seen, align 8
  call void @shared_only_read() nobuiltin nomerge nounwind
  store ptr null, ptr @rt_shrink, align 8
  ret void
}
;;@view_reader_gone @version_leave
define available_externally hidden void @view_reader_gone(i64 %0) #0 {
  %2 = add i64 %0, 1
  call void @version_leave(i64 %2) nobuiltin nomerge nounwind
  ret void
}
;;@view_remember @byid_set @space_here
define available_externally hidden void @view_remember(ptr %0, ptr %1) #0 {
  %3 = call ptr @space_here() nobuiltin nomerge nounwind
  %4 = getelementptr inbounds i8, ptr %0, i64 160
  %5 = load i64, ptr %1, align 8
  call void @byid_set(ptr %3, ptr nonnull %4, i64 %5, ptr nonnull %1) nobuiltin nomerge nounwind
  ret void
}
;;@view_reset
declare hidden void @view_reset() nounwind
;;@view_room_for @byid_place @byid_room @space_here
define available_externally hidden i1 @view_room_for(ptr %0, i64 %1) #0 {
  %3 = call ptr @space_here() nobuiltin nomerge nounwind
  %4 = getelementptr inbounds i8, ptr %0, i64 160
  %5 = call i1 @byid_place(ptr nonnull %4, i64 %1) nobuiltin nomerge nounwind
  br i1 %5, label %11, label %6

6:                                                ; preds = %2
  %7 = getelementptr inbounds i8, ptr %3, i64 40
  %8 = load ptr, ptr %7, align 8
  %9 = call i1 %8(ptr %3, i64 40) nounwind
  br i1 %9, label %10, label %11

10:                                               ; preds = %6
  call void @byid_room(ptr nonnull %3, ptr nonnull %4, i64 %1) nobuiltin nomerge nounwind
  br label %11

11:                                               ; preds = %10, %6, %2
  %12 = phi i1 [ true, %2 ], [ true, %10 ], [ false, %6 ]
  ret i1 %12
}
;;@view_synced @told.1401 @versions_synced
define available_externally hidden void @view_synced(i64 %0) #0 {
  %2 = load i64, ptr @told.1401, align 8
  %3 = icmp eq i64 %0, %2
  br i1 %3, label %5, label %4

4:                                                ; preds = %1
  store i64 %0, ptr @told.1401, align 8
  call void @versions_synced(i64 1, i64 %0) nobuiltin nomerge nounwind
  br label %5

5:                                                ; preds = %4, %1
  ret void
}
;;@view_tables
declare hidden void @view_tables(ptr, i64) nounwind
;;@view_take
declare hidden i1 @view_take(ptr, ptr readonly) nounwind
;;@view_version @at
define available_externally hidden i64 @view_version() nofree norecurse nosync  willreturn memory(read, inaccessiblemem: none) #0 {
  %1 = load ptr, ptr @at, align 8
  %2 = load i64, ptr %1, align 8
  ret i64 %2
}
;;@vindex_cut @index_cut_in @nspare @rt.drop.1418 @rt.ready.1419 @rt.take.1417 @space_view.s @spare.1420 @store_alloc @view_lame
define available_externally hidden void @vindex_cut(ptr %0, i64 %1, ptr readonly %2) #0 {
  %4 = load i64, ptr @nspare, align 8
  %5 = icmp slt i64 %4, 40
  br i1 %5, label %6, label %15

6:                                                ; preds = %11, %3
  %7 = call ptr @store_alloc(i64 1088) nobuiltin nomerge nounwind
  %8 = load i64, ptr @nspare, align 8
  %9 = getelementptr inbounds ptr, ptr @spare.1420, i64 %8
  store ptr %7, ptr %9, align 8
  %10 = icmp eq ptr %7, null
  br i1 %10, label %14, label %11

11:                                               ; preds = %6
  %12 = add i64 %8, 1
  store i64 %12, ptr @nspare, align 8
  %13 = icmp slt i64 %12, 40
  br i1 %13, label %6, label %15

14:                                               ; preds = %6
  store i8 1, ptr @view_lame, align 1
  br label %20

15:                                               ; preds = %11, %3
  %16 = load ptr, ptr getelementptr inbounds (i8, ptr @space_view.s, i64 24), align 8
  %17 = icmp eq ptr %16, null
  br i1 %17, label %18, label %19

18:                                               ; preds = %15
  store ptr @rt.take.1417, ptr getelementptr inbounds (i8, ptr @space_view.s, i64 24), align 8
  store ptr @rt.drop.1418, ptr getelementptr inbounds (i8, ptr @space_view.s, i64 32), align 8
  store ptr @rt.ready.1419, ptr getelementptr inbounds (i8, ptr @space_view.s, i64 40), align 8
  br label %19

19:                                               ; preds = %18, %15
  call void @index_cut_in(ptr nonnull @space_view.s, ptr %0, i64 %1, ptr %2) nobuiltin nomerge
  br label %20

20:                                               ; preds = %19, %14
  ret void
}
;;@vindex_free @byval_free @rt.drop.1418 @rt.ready.1419 @rt.take.1417 @space_view.s @store_free
define available_externally hidden void @vindex_free(ptr %0) #0 {
  %2 = load ptr, ptr getelementptr inbounds (i8, ptr @space_view.s, i64 24), align 8
  %3 = icmp eq ptr %2, null
  br i1 %3, label %4, label %5

4:                                                ; preds = %1
  store ptr @rt.take.1417, ptr getelementptr inbounds (i8, ptr @space_view.s, i64 24), align 8
  store ptr @rt.drop.1418, ptr getelementptr inbounds (i8, ptr @space_view.s, i64 32), align 8
  store ptr @rt.ready.1419, ptr getelementptr inbounds (i8, ptr @space_view.s, i64 40), align 8
  br label %5

5:                                                ; preds = %4, %1
  %6 = getelementptr inbounds i8, ptr %0, i64 24
  %7 = load ptr, ptr %6, align 8
  call void @byval_free(ptr nonnull @space_view.s, ptr %7, i64 0) nobuiltin nomerge nounwind
  call void @store_free(ptr %0) nobuiltin nomerge nounwind
  ret void
}
;;@vindex_new @llvm.memset.p0.i64 @store_alloc
define available_externally hidden ptr @vindex_new(ptr %0, i64 %1, ptr %2) #0 {
  %4 = call ptr @store_alloc(i64 40) nobuiltin nomerge nounwind
  %5 = icmp eq ptr %4, null
  br i1 %5, label %12, label %6

6:                                                ; preds = %3
  store ptr %0, ptr %4, align 8
  %7 = getelementptr inbounds i8, ptr %4, i64 8
  store i64 %1, ptr %7, align 8
  %8 = getelementptr inbounds i8, ptr %4, i64 16
  store ptr %2, ptr %8, align 8
  %9 = getelementptr inbounds i8, ptr %4, i64 24
  store ptr null, ptr %9, align 8
  %10 = getelementptr inbounds i8, ptr %4, i64 32
  store i8 0, ptr %10, align 8
  %11 = getelementptr inbounds i8, ptr %4, i64 33
  call void @llvm.memset.p0.i64(ptr nonnull align 1 dereferenceable(7) %11, i8 0, i64 7, i1 false)
  br label %12

12:                                               ; preds = %6, %3
  ret ptr %4
}
;;@vindex_rows
declare hidden void @vindex_rows(ptr, i64, ptr writeonly) nounwind
;;@vrows_copy
declare hidden void @vrows_copy(ptr readonly, ptr) nounwind
;;@vwalk @list_scan
define available_externally hidden void @vwalk(ptr %0) #0 {
  %2 = getelementptr inbounds i8, ptr %0, i64 40
  store i32 0, ptr %2, align 8
  %3 = load i64, ptr %0, align 8
  %4 = icmp ne i64 %3, 0
  %5 = getelementptr inbounds i8, ptr %0, i64 24
  %6 = load ptr, ptr %5, align 8
  %7 = icmp eq ptr %6, null
  %8 = and i1 %4, %7
  %9 = zext i1 %8 to i32
  %10 = getelementptr inbounds i8, ptr %0, i64 44
  store i32 %9, ptr %10, align 4
  %11 = getelementptr inbounds i8, ptr %0, i64 8
  %12 = load ptr, ptr %11, align 8
  %13 = getelementptr inbounds i8, ptr %0, i64 224
  store ptr %12, ptr %13, align 8
  %14 = icmp eq ptr %6, null
  br i1 %14, label %17, label %15

15:                                               ; preds = %1
  %16 = getelementptr inbounds i8, ptr %0, i64 48
  call void @list_scan(ptr nonnull %16, ptr nonnull %6) nobuiltin nomerge nounwind
  br label %17

17:                                               ; preds = %15, %1
  ret void
}
;;@vwalk_next
declare hidden ptr @vwalk_next(ptr) nounwind
;;@w
@w = external hidden global [42064 x i8], align 16
;;@walk_next
declare hidden ptr @walk_next(ptr) nounwind
;;@wall_ms
declare hidden i64 @wall_ms() nounwind
;;@web_answer @rt_alloc
define available_externally hidden ptr @web_answer(i64 %0, ptr %1, ptr %2, ptr %3) #0 {
  %5 = call ptr @rt_alloc(i64 64, i32 0) nobuiltin nomerge nounwind
  store i64 %0, ptr %5, align 8
  %6 = getelementptr inbounds i8, ptr %5, i64 8
  store ptr %1, ptr %6, align 8
  %7 = getelementptr inbounds i8, ptr %5, i64 16
  store ptr %2, ptr %7, align 8
  %8 = getelementptr inbounds i8, ptr %5, i64 24
  store ptr %3, ptr %8, align 8
  ret ptr %5
}
;;@web_bad_param @failStatus @rt.349d6732efdb @rt_cat @str_new
define available_externally hidden void @web_bad_param(ptr %0, ptr %1) noreturn #0 {
  %3 = call ptr @str_new(ptr nonnull @rt.349d6732efdb, i64 1) nobuiltin nomerge nounwind
  %4 = call ptr @rt_cat(ptr %0, ptr %3) nobuiltin nomerge nounwind
  %5 = call ptr @rt_cat(ptr %4, ptr %1) nobuiltin nomerge nounwind
  call void @failStatus(i64 400, ptr %5) nobuiltin nomerge noreturn
  unreachable
}
;;@web_body @failStatus @rt.9bea430be722 @str_new
define available_externally hidden ptr @web_body(ptr readonly %0) #0 {
  %2 = getelementptr inbounds i8, ptr %0, i64 96
  %3 = load i8, ptr %2, align 8
  %4 = trunc i8 %3 to i1
  br i1 %4, label %5, label %7

5:                                                ; preds = %1
  %6 = call ptr @str_new(ptr nonnull @rt.9bea430be722, i64 21) nobuiltin nomerge nounwind
  call void @failStatus(i64 413, ptr %6) nobuiltin nomerge noreturn
  unreachable

7:                                                ; preds = %1
  %8 = getelementptr inbounds i8, ptr %0, i64 88
  %9 = load ptr, ptr %8, align 8
  ret ptr %9
}
;;@web_call
declare hidden ptr @web_call(ptr, ptr, ptr, ptr, ptr, ptr, ptr, ptr) nounwind
;;@web_call_reset @coro_cur @rt_fetch_changed @rt_gc_for @rt_in_route
define available_externally hidden void @web_call_reset() #0 {
  store ptr null, ptr @coro_cur, align 8
  store i8 0, ptr @rt_in_route, align 1
  call void @rt_gc_for(i32 0) nobuiltin nomerge nounwind
  store ptr null, ptr @rt_fetch_changed, align 8
  ret void
}
;;@web_check_query @failStatus @rt.ee1e7a69d7e0 @str_new
define available_externally hidden void @web_check_query(ptr readonly %0) #0 {
  %2 = getelementptr inbounds i8, ptr %0, i64 99
  %3 = load i8, ptr %2, align 1
  %4 = trunc i8 %3 to i1
  br i1 %4, label %5, label %7

5:                                                ; preds = %1
  %6 = call ptr @str_new(ptr nonnull @rt.ee1e7a69d7e0, i64 16) nobuiltin nomerge nounwind
  call void @failStatus(i64 400, ptr %6) nobuiltin nomerge noreturn
  unreachable

7:                                                ; preds = %1
  ret void
}
;;@web_check_size @failStatus @rt.9bea430be722 @str_new
define available_externally hidden void @web_check_size(ptr readonly %0) #0 {
  %2 = getelementptr inbounds i8, ptr %0, i64 96
  %3 = load i8, ptr %2, align 8
  %4 = trunc i8 %3 to i1
  br i1 %4, label %5, label %7

5:                                                ; preds = %1
  %6 = call ptr @str_new(ptr nonnull @rt.9bea430be722, i64 21) nobuiltin nomerge nounwind
  call void @failStatus(i64 413, ptr %6) nobuiltin nomerge noreturn
  unreachable

7:                                                ; preds = %1
  ret void
}
;;@web_events_begin @coro_cur @rt.b94f4f898edd @strEq @str_new
define available_externally hidden i64 @web_events_begin(ptr readonly %0) #0 {
  %2 = load ptr, ptr @coro_cur, align 8
  %3 = icmp eq ptr %2, null
  br i1 %3, label %6, label %4

4:                                                ; preds = %1
  %5 = getelementptr inbounds i8, ptr %2, i64 221
  store i8 1, ptr %5, align 1
  br label %6

6:                                                ; preds = %4, %1
  %7 = load ptr, ptr %0, align 8
  %8 = call ptr @str_new(ptr nonnull @rt.b94f4f898edd, i64 4) nobuiltin nomerge nounwind
  %9 = call i64 @strEq(ptr %7, ptr %8) nobuiltin nomerge nounwind
  %10 = icmp ne i64 %9, 0
  %11 = zext i1 %10 to i64
  ret i64 %11
}
;;@web_inside
define available_externally hidden void @web_inside(ptr writeonly %0, i64 %1) nofree norecurse nosync  willreturn memory(argmem: write) #0 {
  %3 = icmp ne i64 %1, 0
  %4 = getelementptr inbounds i8, ptr %0, i64 98
  %5 = zext i1 %3 to i8
  store i8 %5, ptr %4, align 2
  ret void
}
;;@web_json
declare hidden ptr @web_json(ptr) nounwind
;;@web_missing_form_param @failStatus @rt.e03326edbe53 @rt.f10cc3ad8a10 @rt_cat @str_new
define available_externally hidden void @web_missing_form_param(ptr %0) noreturn #0 {
  %2 = call ptr @str_new(ptr nonnull @rt.e03326edbe53, i64 67) nobuiltin nomerge nounwind
  %3 = call ptr @str_new(ptr nonnull @rt.f10cc3ad8a10, i64 12) nobuiltin nomerge nounwind
  %4 = call ptr @rt_cat(ptr %0, ptr %3) nobuiltin nomerge nounwind
  %5 = call ptr @rt_cat(ptr %2, ptr %4) nobuiltin nomerge nounwind
  %6 = call ptr @rt_cat(ptr %0, ptr %5) nobuiltin nomerge nounwind
  call void @failStatus(i64 400, ptr %6) nobuiltin nomerge noreturn
  unreachable
}
;;@web_missing_param @failStatus @rt.950a6b27eb3c @rt_cat @str_new
define available_externally hidden void @web_missing_param(ptr %0) noreturn #0 {
  %2 = call ptr @str_new(ptr nonnull @rt.950a6b27eb3c, i64 11) nobuiltin nomerge nounwind
  %3 = call ptr @rt_cat(ptr %0, ptr %2) nobuiltin nomerge nounwind
  call void @failStatus(i64 400, ptr %3) nobuiltin nomerge noreturn
  unreachable
}
;;@web_object @json_object @web_json
define available_externally hidden ptr @web_object(ptr %0) #0 {
  %2 = call ptr @web_json(ptr %0) nobuiltin nomerge
  %3 = call ptr @json_object(ptr %2) nobuiltin nomerge nounwind
  ret ptr %3
}
;;@web_param
declare hidden ptr @web_param(ptr readonly, ptr) nounwind
;;@web_path_int
declare hidden i64 @web_path_int(ptr readonly, ptr) nounwind
;;@web_path_str
declare hidden ptr @web_path_str(ptr readonly, ptr) nounwind
;;@web_query_bool @failStatus @memcmp @rt.05fd38b02b1d @rt.9788ebfb7682 @rt.df370b759a4a @rt_cat @str_new
define available_externally hidden i64 @web_query_bool(ptr %0, ptr readonly %1) #0 {
  %3 = load i64, ptr %1, align 8
  %4 = icmp eq i64 %3, 4
  br i1 %4, label %5, label %12

5:                                                ; preds = %2
  %6 = getelementptr inbounds i8, ptr %1, i64 8
  %7 = load ptr, ptr %6, align 8
  %8 = call i32 @memcmp(ptr %7, ptr nonnull @rt.df370b759a4a, i64 4) nobuiltin nomerge nounwind
  %9 = icmp eq i32 %8, 0
  br i1 %9, label %23, label %10

10:                                               ; preds = %5
  %11 = load i64, ptr %1, align 8
  br label %12

12:                                               ; preds = %10, %2
  %13 = phi i64 [ %11, %10 ], [ %3, %2 ]
  %14 = icmp eq i64 %13, 5
  br i1 %14, label %15, label %20

15:                                               ; preds = %12
  %16 = getelementptr inbounds i8, ptr %1, i64 8
  %17 = load ptr, ptr %16, align 8
  %18 = call i32 @memcmp(ptr %17, ptr nonnull @rt.9788ebfb7682, i64 5) nobuiltin nomerge nounwind
  %19 = icmp eq i32 %18, 0
  br i1 %19, label %23, label %20

20:                                               ; preds = %15, %12
  %21 = call ptr @str_new(ptr nonnull @rt.05fd38b02b1d, i64 22) nobuiltin nomerge nounwind
  %22 = call ptr @rt_cat(ptr %0, ptr %21) nobuiltin nomerge nounwind
  call void @failStatus(i64 400, ptr %22) nobuiltin nomerge noreturn
  unreachable

23:                                               ; preds = %15, %5
  %24 = phi i64 [ 1, %5 ], [ 0, %15 ]
  ret i64 %24
}
;;@web_query_float
declare hidden i64 @web_query_float(ptr, ptr) nounwind
;;@web_query_int
declare hidden i64 @web_query_int(ptr, ptr readonly) nounwind
;;@web_request
declare hidden i64 @web_request(ptr, ptr) nounwind
;;@web_serve
declare hidden void @web_serve(i64, ptr, i64, ptr, ptr, ptr) nounwind
;;@web_upload
declare hidden i64 @web_upload(ptr, ptr, i64) nounwind
;;@weekday_
declare hidden i64 @weekday_(ptr) nounwind
;;@went_on
@went_on = external hidden global [1 x i8], align 1
;;@who
@who = external hidden global [4 x i8], align 4
;;@words
@words = external hidden global [8 x i8], align 8
;;@worker_me
@worker_me = external hidden global [8 x i8], align 8
;;@workers_bell @bells @worker_me
define available_externally hidden i64 @workers_bell() nofree norecurse nosync  willreturn memory(read, argmem: none, inaccessiblemem: none) #0 {
  %1 = load i64, ptr @worker_me, align 8
  %2 = getelementptr inbounds [2 x i64], ptr @bells, i64 %1
  %3 = load i64, ptr %2, align 8
  ret i64 %3
}
;;@workers_end
declare hidden void @workers_end() nounwind
;;@workers_hello
declare hidden void @workers_hello() nounwind
;;@workers_least %struct.Words @words @worker_me @workers_n
define available_externally hidden i1 @workers_least() nofree norecurse  memory(readwrite, inaccessiblemem: none) #0 {
  %1 = load i64, ptr @worker_me, align 8
  %2 = load ptr, ptr @words, align 8
  %3 = getelementptr inbounds %struct.Words, ptr %2, i64 %1
  %4 = load atomic i64, ptr %3 monotonic, align 128
  %5 = load i64, ptr @workers_n, align 8
  %6 = icmp slt i64 %5, 1
  br i1 %6, label %15, label %7

7:                                                ; preds = %7, %0
  %8 = phi i64 [ %12, %7 ], [ 0, %0 ]
  %9 = getelementptr inbounds %struct.Words, ptr %2, i64 %8
  %10 = load atomic i64, ptr %9 monotonic, align 128
  %11 = icmp sge i64 %10, %4
  %12 = add nuw nsw i64 %8, 1
  %13 = icmp ne i64 %12, %5
  %14 = select i1 %11, i1 %13, i1 false
  br i1 %14, label %7, label %15

15:                                               ; preds = %7, %0
  %16 = phi i1 [ true, %0 ], [ %11, %7 ]
  ret i1 %16
}
;;@workers_left %struct.Peer @peers @workers_n
define available_externally hidden i1 @workers_left() nofree norecurse nosync  memory(read, inaccessiblemem: none) #0 {
  %1 = load i64, ptr @workers_n, align 8
  %2 = icmp sgt i64 %1, 0
  br i1 %2, label %3, label %13

3:                                                ; preds = %0
  %4 = load ptr, ptr @peers, align 8
  br label %5

5:                                                ; preds = %5, %3
  %6 = phi i64 [ 0, %3 ], [ %10, %5 ]
  %7 = getelementptr inbounds %struct.Peer, ptr %4, i64 %6
  %8 = load i64, ptr %7, align 8
  %9 = icmp sgt i64 %8, -1
  %10 = add nuw nsw i64 %6, 1
  %11 = icmp eq i64 %10, %1
  %12 = select i1 %9, i1 true, i1 %11
  br i1 %12, label %13, label %5

13:                                               ; preds = %5, %0
  %14 = phi i1 [ false, %0 ], [ %9, %5 ]
  ret i1 %14
}
;;@workers_long %struct.Words @words @workers_n
define available_externally hidden i1 @workers_long(i64 %0) nofree norecurse  willreturn memory(readwrite, inaccessiblemem: none) #0 {
  %2 = and i64 %0, 63
  %3 = shl nuw i64 1, %2
  %4 = load ptr, ptr @words, align 8
  %5 = ashr i64 %0, 6
  %6 = load i64, ptr @workers_n, align 8
  %7 = srem i64 %5, %6
  %8 = getelementptr inbounds %struct.Words, ptr %4, i64 %7
  %9 = getelementptr inbounds i8, ptr %8, i64 256
  %10 = load atomic i64, ptr %9 monotonic, align 8
  %11 = and i64 %10, %3
  %12 = icmp eq i64 %11, 0
  ret i1 %12
}
;;@workers_n
@workers_n = external hidden global [8 x i8], align 8
;;@workers_reader
declare hidden i64 @workers_reader(i1 zeroext) nofree norecurse nounwind memory(readwrite, inaccessiblemem: none)
;;@workers_run %struct.Words @words @worker_me
define available_externally hidden void @workers_run(i1 zeroext %0) nofree norecurse  willreturn memory(readwrite, inaccessiblemem: none) #0 {
  %2 = load ptr, ptr @words, align 8
  %3 = load i64, ptr @worker_me, align 8
  %4 = getelementptr inbounds %struct.Words, ptr %2, i64 %3
  %5 = getelementptr inbounds i8, ptr %4, i64 32
  %6 = load atomic i64, ptr %5 monotonic, align 32
  %7 = or i64 %6, 1
  %8 = add i64 %7, 2
  %9 = and i64 %6, -2
  %10 = select i1 %0, i64 %8, i64 %9
  store atomic i64 %10, ptr %5 monotonic, align 32
  ret void
}
;;@workers_start
declare hidden void @workers_start(ptr readonly) nounwind
;;@workers_stop
declare hidden void @workers_stop() nounwind
;;@workers_took %struct.Words @words @workers_n
define available_externally hidden void @workers_took(i64 %0, i64 %1) nofree norecurse  willreturn memory(readwrite, inaccessiblemem: none) #0 {
  %3 = and i64 %0, 63
  %4 = shl nuw i64 1, %3
  %5 = load ptr, ptr @words, align 8
  %6 = ashr i64 %0, 6
  %7 = load i64, ptr @workers_n, align 8
  %8 = srem i64 %6, %7
  %9 = getelementptr inbounds %struct.Words, ptr %5, i64 %8
  %10 = getelementptr inbounds i8, ptr %9, i64 256
  %11 = load atomic i64, ptr %10 monotonic, align 8
  %12 = and i64 %11, %4
  %13 = icmp eq i64 %12, 0
  %14 = icmp slt i64 %1, 5000001
  %15 = select i1 %14, i1 %13, i1 false
  br i1 %15, label %16, label %18

16:                                               ; preds = %2
  %17 = atomicrmw or ptr %10, i64 %4 monotonic, align 8
  br label %23

18:                                               ; preds = %2
  %19 = or i1 %14, %13
  br i1 %19, label %23, label %20

20:                                               ; preds = %18
  %21 = xor i64 %4, -1
  %22 = atomicrmw and ptr %10, i64 %21 monotonic, align 8
  br label %23

23:                                               ; preds = %20, %18, %16
  ret void
}
;;@workers_wanted
declare hidden i64 @workers_wanted() nounwind
;;@wrap64
define available_externally hidden i64 @wrap64(ptr readonly %0) nofree norecurse nosync  willreturn memory(argmem: read) #0 {
  %2 = load i64, ptr %0, align 8
  %3 = icmp eq i64 %2, 0
  br i1 %3, label %12, label %4

4:                                                ; preds = %1
  %5 = getelementptr inbounds i8, ptr %0, i64 8
  %6 = load i64, ptr %5, align 8
  %7 = icmp eq i64 %6, 0
  %8 = getelementptr inbounds i8, ptr %0, i64 16
  %9 = load i64, ptr %8, align 8
  %10 = sub i64 0, %9
  %11 = select i1 %7, i64 %9, i64 %10
  br label %12

12:                                               ; preds = %4, %1
  %13 = phi i64 [ 0, %1 ], [ %11, %4 ]
  ret i64 %13
}
;;@write_file
declare hidden void @write_file(ptr, ptr) nounwind
;;@write_fully
declare hidden i64 @write_fully(i64, ptr, i64) nounwind
;;@zip2
declare hidden ptr @zip2(ptr readonly, ptr readonly) nounwind
;;@zip3
declare hidden ptr @zip3(ptr readonly, ptr readonly, ptr readonly) nounwind
