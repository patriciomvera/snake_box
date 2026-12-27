import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib
namespace Q7.Orbit123444
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert123444
namespace Q7.Orbit123444
open Cert123444
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s1679243 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3162391) (lf 286739) (lf 286739)) (node (lf 10920940896786848227336) (lf 136352327729216) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 7121298999747529801888) (lf 9445746396616225063072)) (node (node (lf 82814444134824463330082835) (lf 3408215) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1466419) (lf 6376005711) (lf 13577380161132323209296)) (node (node (lf 101715094462613) (lf 12080021509) (lf 101715094462613) (lf 101715094462613)) (lf 35737953443865) (lf 999917878962176198) (lf 8523833403)) (node (node (lf 12819095707) (lf 16912449553) (lf 12819095707) (lf 12819095707)) (lf 139101174472891) (lf 139103053766861) (lf 70926889525345))) (node (node (node (lf 1122439) (lf 3211553) (lf 1122439) (lf 1122439)) (node (lf 102816082649251) (lf 128657893703776) (lf 102816082649251) (lf 102816082649251)) (lf 14430036163) (lf 13355992209000575549482)) (node (node (lf 86321931657363) (lf 3473761) (lf 86321931657363) (lf 86321931657363)) (lf 12550824099) (lf 16040714439) (lf 974947)) (node (node (lf 10404368998033204142098) (lf 11275395112) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136902151184565) (lf 136904298930391) (lf 68727329235005)) (node (node (lf 106113677910169) (lf 139648178307096) (lf 106113677910169) (lf 106113677910169)) (lf 35738356211743) (lf 69825498701855) (lf 141304358772929))) (node (node (node (lf 1679517) (lf 3391797) (lf 1679517) (lf 1679517)) (lf 4228243499) (lf 14497218696) (lf 2072817)) (node (node (lf 47832447000599) (lf 3539313) (lf 47832447000599) (lf 47832447000599)) (lf 93696104730989123407855638) (lf 5839151123) (lf 8389566517)) (node (node (lf 1946378261) (lf 16107044871) (lf 1946378261) (lf 1946378261)) (lf 94905178124558541550665770) (lf 52233044189211) (lf 115457138711704186634616894)) (node (node (lf 11476983971) (lf 117659824472116) (lf 11476983971) (lf 11476983971)) (lf 106115691405471) (lf 140202699612375) (lf 9482761497348356702400))) (node (node (node (lf 927837191354318982) (lf 3309887) (lf 927837191354318982) (lf 927837191354318982)) (lf 8781505959783715651750) (lf 129207314768067) (lf 16175194319)) (node (node (lf 6715326495144419672198) (lf 3375485) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35737953558581) (lf 14765719762) (lf 113643749955258445950812216)) (node (node (lf 14832607389) (lf 12482723857) (lf 14832607389) (lf 14832607389)) (lf 35738222026781) (lf 1810525) (lf 1153061708313116862)) (node (node (lf 11745435815) (lf 138550679928886) (lf 11745435815) (lf 11745435815)) (lf 9371810785588751548574) (lf 53332690018337) (lf 3195149)))) (node (node (node (node (lf 1335431) (lf 3375385) (lf 1335431) (lf 1335431)) (node (lf 101716168335497) (lf 123159664394326) (lf 101716168335497) (lf 101716168335497)) (lf 9445602264933327044768) (lf 1949894)) (node (node (lf 14161191059) (lf 3539287) (lf 14161191059) (lf 14161191059)) (lf 3557187603) (lf 6375989319) (lf 13577380161131920359472)) (node (node (lf 101715094446217) (lf 14362001413) (lf 101715094446217) (lf 101715094446217)) (lf 106115288719541) (lf 999917328870719638) (lf 17114833147)) (node (node (lf 14966841503) (lf 92369177608216) (lf 14966841503) (lf 14966841503)) (lf 106115557138589) (lf 15101304989) (lf 70926621089857))) (node (node (node (lf 1122313) (lf 3227943) (lf 1122313) (lf 1122313)) (node (lf 102266259726498) (lf 139653010145376) (lf 102266259726498) (lf 102266259726498)) (lf 1761479) (lf 109412288176132714901618730)) (node (node (lf 12147925139) (lf 3391851) (lf 12147925139) (lf 12147925139)) (lf 11363464596172608782356) (lf 62128917192781) (lf 1007699)) (node (node (lf 102814874558611) (lf 12214919222) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184553) (lf 136903762043033) (lf 14020102025499227422780)) (node (node (lf 123708011454621) (lf 105564391079976) (lf 123708011454621) (lf 123708011454621)) (lf 34638576148527) (lf 69825364451407) (lf 141304224686305))) (node (node (node (lf 647185) (lf 3359031) (lf 647185) (lf 647185)) (lf 7449600047) (lf 50033081278531) (lf 138554573144268)) (node (node (lf 84022336846697872777953286) (lf 3506547) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 101717107957927) (lf 1794259) (lf 8121147447)) (node (node (lf 4093911069) (lf 16912449543) (lf 4093911069) (lf 4093911069)) (lf 105016045559963) (lf 104576584825608357357961242) (lf 141304358985951)) (node (node (lf 1482915) (lf 131953475846196) (lf 1482915) (lf 1482915)) (lf 140200686117047) (lf 140202699579599) (lf 3219847))) (node (node (node (lf 401425) (lf 3440961) (lf 401425) (lf 401425)) (lf 62126769446959) (lf 1679437) (lf 17114718443)) (node (node (lf 1253401) (lf 3473789) (lf 1253401) (lf 1253401)) (lf 35737953558569) (lf 14765719700) (lf 17181909208)) (node (node (lf 2214846487) (lf 14362001425) (lf 2214846487) (lf 2214846487)) (lf 68723570860085) (lf 68725718605901) (lf 70927023841393)) (node (node (lf 12282290339) (lf 119859250413626) (lf 12282290339) (lf 12282290339)) (lf 35738356260913) (lf 106390194929471084095471648) (lf 3162383)))) (node (node (node (node (lf 1597603) (lf 3162395) (lf 1597603) (lf 1597603)) (node (lf 828759099802173576) (lf 138552827412566) (lf 828759099802173576) (lf 828759099802173576)) (lf 6644359235) (lf 15973531814)) (node (node (lf 12013756563) (lf 3440987) (lf 12013756563) (lf 12013756563)) (lf 3959840787) (lf 14027448523) (lf 17248952529)) (node (node (lf 7969822186296669536392) (lf 16643981317) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288719529) (lf 66526426882073) (lf 17114816747)) (node (node (lf 53328528793625) (lf 105563317338136) (lf 53328528793625) (lf 53328528793625)) (lf 864795044787683484) (lf 9298167940976811278492) (lf 141304359002353))) (node (node (node (lf 756688309946753158) (lf 3162411) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 4094009387) (lf 139653681234026) (lf 4094009387) (lf 4094009387)) (lf 14430101703) (lf 15772246187)) (node (node (lf 12147990677) (lf 3285391) (lf 12147990677) (lf 12147990677)) (lf 11363716799950764785684) (lf 132506252353743) (lf 679987)) (node (node (lf 120407194820755) (lf 12886007872) (lf 120407194820755) (lf 120407194820755)) (lf 9150449853405433594008) (lf 2040025) (lf 16980598973)) (node (node (lf 8265006124671624773776) (lf 128654135607336) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 69823216705567) (lf 123710025195727) (lf 141303956250817))) (node (node (node (lf 1302673) (lf 3506487) (lf 1302673) (lf 1302673)) (lf 12819243183) (lf 12175328513094859710530) (lf 62129856929839)) (node (node (lf 100615582834835) (lf 3408249) (lf 100615582834835) (lf 100615582834835)) (lf 100617327796375) (lf 14430134467) (lf 2039929)) (node (node (lf 10537361557) (lf 10200743953) (lf 10537361557) (lf 10537361557)) (lf 9224227824150620029098) (lf 122610379350171) (lf 141304358756543)) (node (node (lf 25841275035683) (lf 102266795671606) (lf 25841275035683) (lf 25841275035683)) (lf 105015911309471) (lf 9371954918371161194654) (lf 3416479))) (node (node (node (lf 1450129) (lf 3227975) (lf 1450129) (lf 1450129)) (lf 62126769446953) (lf 14027432139) (lf 140203773485231)) (node (node (lf 48930482233353) (lf 3383707) (lf 48930482233353) (lf 48930482233353)) (lf 66524279136297) (lf 103366625961301253300994070) (lf 140754200232120)) (node (node (lf 6375596059) (lf 15033171985) (lf 6375596059) (lf 6375596059)) (lf 68723839311925) (lf 12839492372788972978204) (lf 70927023808609)) (node (node (lf 57728185999399) (lf 136351925076026) (lf 57728185999399) (lf 57728185999399)) (lf 96718788228421268288241696) (lf 141302345490653) (lf 3293455)))) (node (node (node (node (lf 73735) (lf 3408159) (lf 73735) (lf 73735)) (node (lf 58827831894059) (lf 131956025983066) (lf 58827831894059) (lf 58827831894059)) (lf 115462278529219) (lf 61030076801099)) (node (node (lf 29138736029715) (lf 3318163) (lf 29138736029715) (lf 29138736029715)) (lf 12148170899) (lf 13893198023) (lf 958563)) (node (node (lf 50031738724379) (lf 1187975) (lf 50031738724379) (lf 50031738724379)) (lf 136901614297257) (lf 1777879) (lf 16846250171)) (node (node (lf 53330676293657) (lf 128653061865496) (lf 53330676293657) (lf 53330676293657)) (lf 35738356244535) (lf 69825498701915) (lf 141304358969569))) (node (node (node (lf 630829) (lf 3522861) (lf 630829) (lf 630829)) (node (lf 3288719399) (lf 138555109113976) (lf 3288719399) (lf 3288719399)) (lf 118761216065672) (lf 16175161549)) (node (node (lf 30238247673875) (lf 3441009) (lf 30238247673875) (lf 30238247673875)) (lf 846777897163571348) (lf 8855446076609906966672) (lf 1728691)) (node (node (lf 981871590655615122) (lf 14630838362) (lf 981871590655615122) (lf 981871590655615122)) (lf 1531963) (lf 15101272217) (lf 2089087)) (node (node (lf 10699552943005631823907) (lf 139649252048936) (lf 10699552943005631823907) (lf 10699552943005631823907)) (lf 96114251527134608588390430) (lf 123710025162911) (lf 9482770506747171700928))) (node (node (node (lf 1695879) (lf 3440955) (lf 1695879) (lf 1695879)) (lf 16040452267) (lf 129207314784459) (lf 69826438324271)) (node (node (lf 100615985488019) (lf 3506553) (lf 100615985488019) (lf 100615985488019)) (lf 828762948696850582) (lf 14832836819) (lf 70926621024345)) (node (node (lf 12684894365) (lf 12080021521) (lf 12684894365) (lf 12684894365)) (lf 9224227823600260169882) (lf 9224371956933029675162) (lf 140203773386943)) (node (node (lf 10846928735012479320070) (lf 123157516910646) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 140200551833775) (lf 1843297) (lf 3383707))) (node (node (node (lf 1812111379) (lf 3178833) (lf 1812111379) (lf 1812111379)) (lf 132504104607919) (lf 1810637) (lf 1974385)) (node (node (lf 84628054252200188107210760) (lf 3506559) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 66524816023605) (lf 103367511432038389123694614) (lf 8389615707)) (node (node (lf 10805829783) (lf 16107044881) (lf 10805829783) (lf 10805829783)) (lf 68723570810909) (lf 123709890977949) (lf 70927023611969)) (node (node (lf 10920940896786848227366) (lf 119859653066816) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 141300197744825) (lf 8302034753247350751392) (lf 3178773))))) (node (node (node (node (node (lf 548883) (lf 3211543) (lf 548883) (lf 548883)) (node (lf 11879653543) (lf 138551351017536) (lf 11879653543) (lf 11879653543)) (lf 9445602264933595545776) (lf 7181459523)) (node (node (lf 10134659219) (lf 3424599) (lf 10134659219) (lf 10134659219)) (lf 3691421747) (lf 7449747535) (lf 13577380161132323209264)) (node (node (lf 101715094462601) (lf 12214255621) (lf 101715094462601) (lf 101715094462601)) (lf 66524816023593) (lf 999917878962176150) (lf 8255266907)) (node (node (lf 14966579355) (lf 16912621692) (lf 14966579355) (lf 14966579355)) (lf 103916399665309) (lf 139103053766813) (lf 70926889525313))) (node (node (node (lf 1237127) (lf 3277089) (lf 1237127) (lf 1237127)) (node (lf 129204361715875) (lf 131956428636256) (lf 129204361715875) (lf 129204361715875)) (lf 1630403) (lf 13355938164155175485482)) (node (node (lf 10268876947) (lf 3490145) (lf 10268876947) (lf 10268876947)) (lf 12550824083) (lf 16040845519) (lf 974931)) (node (node (lf 87421711769747) (lf 12080021511) (lf 87421711769747) (lf 87421711769747)) (lf 136901614280873) (lf 123709622509721) (lf 14020102025499227619420)) (node (node (lf 123705863954585) (lf 98967321215016) (lf 123705863954585) (lf 123705863954585)) (lf 69823350956087) (lf 52232909938767) (lf 141304224751857))) (node (node (node (lf 13691486352) (lf 3424565) (lf 13691486352) (lf 13691486352)) (lf 7449468971) (lf 1663051) (lf 1974477)) (node (node (lf 47830836371475) (lf 3359091) (lf 47830836371475) (lf 47830836371475)) (lf 93696104703966975552176150) (lf 6107586627) (lf 1675407239156768820)) (node (node (lf 4093878299) (lf 16107233392) (lf 4093878299) (lf 4093878299)) (lf 94905178124558541550665754) (lf 51133398278219) (lf 115457138711704186097745982)) (node (node (lf 12013854883) (lf 119858847760436) (lf 12013854883) (lf 12013854883)) (lf 140200686117051) (lf 122610245099679) (lf 3162371))) (node (node (node (lf 1187857) (lf 3350935) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 981897982156300482) (lf 16175194287)) (node (node (lf 7895918115861830975622) (lf 3391869) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 31339772813353) (lf 120960776290452) (lf 113643749955258445145505848)) (node (node (lf 8117414157133615939732) (lf 12483436602) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723839311931) (lf 53332555817037) (lf 1148555359906676926)) (node (node (lf 12282306727) (lf 139650191573046) (lf 12282306727) (lf 12282306727)) (lf 9371810785588483047582) (lf 53332555800657) (lf 3244301)))) (node (node (node (node (lf 1597575) (lf 3424537) (lf 1597575) (lf 1597575)) (node (lf 12416589993) (lf 128657222615126) (lf 12416589993) (lf 12416589993)) (lf 9445602263833815416992) (lf 1949862)) (node (node (lf 10403111059) (lf 3227993) (lf 10403111059) (lf 10403111059)) (lf 3959873587) (lf 7449731143) (lf 17248952559)) (node (node (lf 6789122479188201341064) (lf 14630469637) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107974313) (lf 1777753) (lf 16980599019)) (node (node (lf 8191210140627843104918) (lf 98966247473176) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139101174472885) (lf 139103322218653) (lf 70926620958785))) (node (node (node (lf 9739988966106397196292) (lf 3424553) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 128654538793122) (lf 131957099724906) (lf 128654538793122) (lf 128654538793122)) (lf 118211393151171) (lf 16846282987)) (node (node (lf 99516339658901) (lf 3441003) (lf 99516339658901) (lf 99516339658901)) (lf 11363716799950966136882) (lf 12396716465226540220432) (lf 1007667)) (node (node (lf 120407060603027) (lf 12482723847) (lf 120407060603027) (lf 120407060603027)) (lf 136902151184537) (lf 1843417) (lf 14020088513050675216444)) (node (node (lf 123708011454617) (lf 117659019165736) (lf 123708011454617) (lf 123708011454617)) (lf 34638576148511) (lf 69825364451359) (lf 141304224686273))) (node (node (node (lf 385055) (lf 3408183) (lf 385055) (lf 385055)) (lf 91277957943850287122169894) (lf 58829174300739) (lf 1957999)) (node (node (lf 84023517438318590189256710) (lf 3342709) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 105015777091751) (lf 1728707) (lf 8523800663)) (node (node (lf 6241394717) (lf 16912539772) (lf 6241394717) (lf 6241394717)) (lf 103916399648923) (lf 104576584825608357357895706) (lf 141304358985919)) (node (node (lf 1482921) (lf 136351522422836) (lf 1482921) (lf 1482921)) (lf 140200686117039) (lf 140202699579551) (lf 3227907))) (node (node (node (lf 663569) (lf 3522881) (lf 663569) (lf 663569)) (lf 35737416605737) (lf 5436448843) (lf 16040943823)) (node (node (lf 18143619768341) (lf 3506557) (lf 18143619768341) (lf 18143619768341)) (lf 35737953558553) (lf 1761367) (lf 17181909176)) (node (node (lf 4228128799) (lf 14362484822) (lf 4228128799) (lf 4228128799)) (lf 68723570860077) (lf 68725718605853) (lf 70927023841377)) (node (node (lf 12282355879) (lf 123157785346106) (lf 12282355879) (lf 12282355879)) (lf 35738222010417) (lf 106390194929471083827036192) (lf 3211535)))) (node (node (node (node (lf 106663500726406) (lf 3195163) (lf 106663500726406) (lf 106663500726406)) (node (lf 1400875) (lf 139652339056726) (lf 1400875) (lf 1400875)) (lf 6644392003) (lf 15973531814)) (node (node (lf 14161240211) (lf 3490139) (lf 14161240211) (lf 14161240211)) (lf 12282405043) (lf 14027448519) (lf 1153054011731607728)) (node (node (lf 7969822190145161576584) (lf 16912449541) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288719513) (lf 66526963769369) (lf 17114816731)) (node (node (lf 53330676293663) (lf 117657945423896) (lf 53330676293663) (lf 53330676293663)) (lf 1135011022429913244) (lf 1826911) (lf 141304359002337))) (node (node (node (lf 237585) (lf 3195179) (lf 237585) (lf 237585)) (node (lf 4094042157) (lf 136355548954736) (lf 4094042157) (lf 4094042157)) (lf 14564335815) (lf 1126030764498567338)) (node (node (lf 810733705035423890) (lf 3309935) (lf 810733705035423890) (lf 810733705035423890)) (lf 11363716799950966136852) (lf 15101206733) (lf 111830139851395718072385586)) (node (node (lf 120409073901723) (lf 14362001415) (lf 120409073901723) (lf 120409073901723)) (lf 9150418326558640242840) (lf 1777817) (lf 17249050845)) (node (node (lf 8265006124671624741008) (lf 131952670539816) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 69823216672815) (lf 140202833862875) (lf 141303956119745))) (node (node (node (lf 1433745) (lf 3522871) (lf 1433745) (lf 1433745)) (lf 16040468655) (lf 120410416455883) (lf 69826572574799)) (node (node (lf 100615985504407) (lf 3424633) (lf 100615985504407) (lf 100615985504407)) (lf 105015642742935) (lf 14430134419) (lf 66528440295513)) (node (node (lf 12684861595) (lf 10201735192) (lf 12684861595) (lf 12684861595)) (lf 9224227824150620029082) (lf 122610245066907) (lf 140204578824415)) (node (node (lf 30239321546787) (lf 105565330604086) (lf 30239321546787) (lf 30239321546787)) (lf 140200551866551) (lf 9371954918371161129118) (lf 3449251))) (node (node (node (lf 1712273) (lf 3342663) (lf 1712273) (lf 1712273)) (lf 91882494582086001678942224) (lf 1679563) (lf 17114718415)) (node (node (lf 84626873552489231146975240) (lf 3408255) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 66524279136281) (lf 103367511432038939215151126) (lf 2056315)) (node (node (lf 4228112407) (lf 15033573472) (lf 4228112407) (lf 4228112407)) (lf 68723839311917) (lf 15101305051) (lf 70927023808577)) (node (node (lf 57727112241161) (lf 138550948364346) (lf 57727112241161) (lf 57727112241161)) (lf 96718788228421268288176160) (lf 141302345490649) (lf 3326223)))) (node (node (node (node (lf 188423) (lf 3490079) (lf 188423) (lf 188423)) (node (lf 58827831861283) (lf 136354072559706) (lf 58827831861283) (lf 58827831861283)) (lf 1630279) (lf 61030076801067)) (node (node (lf 29139004497941) (lf 3375457) (lf 29139004497941) (lf 29139004497941)) (lf 12550856883) (lf 14966972619) (lf 958547)) (node (node (lf 50031738740763) (lf 10200743943) (lf 50031738740763) (lf 50031738740763)) (lf 136901614297241) (lf 16711885015) (lf 16846119099)) (node (node (lf 87045020344130017658339344) (lf 131951596797976) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738356244527) (lf 53332690001999) (lf 141304358969537))) (node (node (node (lf 9887797121271134814212) (lf 3522863) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 4228259887) (lf 139654620758136) (lf 4228259887) (lf 4228259887)) (lf 13960265864) (lf 2072811)) (node (node (lf 47830433718291) (lf 3457393) (lf 47830433718291) (lf 47830433718291)) (lf 1499191) (lf 1728595) (lf 16778936498)) (node (node (lf 981886983952621714) (lf 15033171975) (lf 981886983952621714) (lf 981886983952621714)) (lf 34638710399019) (lf 136904298930329) (lf 69826438225983)) (node (node (lf 1368227) (lf 100067638165556) (lf 1368227) (lf 1368227)) (lf 96114251522628260181950494) (lf 140202833862863) (lf 9482770506747171569856))) (node (node (node (lf 1433759) (lf 3522875) (lf 1433759) (lf 1433759)) (lf 12819226791) (lf 120410416439491) (lf 13503521126143666798638)) (node (node (lf 118208171532435) (lf 3539321) (lf 118208171532435) (lf 118208171532435)) (lf 855785096552431766) (lf 14564352149) (lf 66527500640313)) (node (node (lf 14832378013) (lf 12080783412) (lf 14832378013) (lf 14832378013)) (lf 1548349) (lf 9224371956933029609626) (lf 1153061709118554334)) (node (node (lf 100616656707747) (lf 128655075131446) (lf 100616656707747) (lf 100616656707747)) (lf 140200551833759) (lf 53332690051161) (lf 3178761))) (node (node (node (lf 5570207763) (lf 3211601) (lf 5570207763) (lf 5570207763)) (lf 132504104607913) (lf 1695823) (lf 62129856913489)) (node (node (lf 84628054252200188107194376) (lf 3539327) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 31339638497305) (lf 122610110881943) (lf 8389615675)) (node (node (lf 12819112095) (lf 16107315312) (lf 12819112095) (lf 12819112095)) (lf 95507501207548606221221916) (lf 14832853197) (lf 70926889590897)) (node (node (lf 10920940892388331929608) (lf 123158187999296) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 141300197744801) (lf 9445746397716005191840) (lf 3195157))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3227927) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12416524455) (lf 139650862661696) (lf 12416524455) (lf 12416524455)) (lf 9445602264933595545760) (lf 7181459491)) (node (node (lf 10403094675) (lf 3473751) (lf 10403094675) (lf 10403094675)) (lf 3959857203) (lf 5302214727) (lf 13577380161132323012656)) (node (node (lf 88520954912905) (lf 12482723845) (lf 88520954912905) (lf 88520954912905)) (lf 66524816023577) (lf 972895731106496662) (lf 8255266875)) (node (node (lf 12819095703) (lf 17046683665) (lf 12819095703) (lf 12819095703)) (lf 139100906021045) (lf 15101305037) (lf 70926889394241))) (node (node (node (lf 1368199) (lf 3391779) (lf 1368199) (lf 1368199)) (node (lf 129205167055019) (lf 136354475212896) (lf 129205167055019) (lf 129205167055019)) (lf 14430101703) (lf 13355992209000575352874)) (node (node (lf 99516339626131) (lf 3514795) (lf 99516339626131) (lf 99516339626131)) (lf 6863008549520194945170) (lf 1712209) (lf 974899)) (node (node (lf 102815008792731) (lf 12080701492) (lf 102815008792731) (lf 102815008792731)) (lf 136901614280857) (lf 16711885015) (lf 14020102025499227619388)) (node (node (lf 123708011454623) (lf 100066832859176) (lf 123708011454623) (lf 123708011454623)) (lf 69823350956079) (lf 69825364451415) (lf 141304224751841))) (node (node (node (lf 253969) (lf 3506485) (lf 253969) (lf 253969)) (lf 4228243495) (lf 50032947060803) (lf 16980517069)) (node (node (lf 47832446984211) (lf 3391859) (lf 47832446984211) (lf 47832446984211)) (lf 93696104730989123407757334) (lf 6107586579) (lf 8523817079)) (node (node (lf 6241361947) (lf 16643981319) (lf 6241361947) (lf 6241361947)) (lf 94905178124557991190806554) (lf 51133398212635) (lf 115457138711701987074490430)) (node (node (lf 12148088995) (lf 123157382692916) (lf 12148088995) (lf 12148088995)) (lf 106115691372719) (lf 140202699612367) (lf 3187075))) (node (node (node (lf 139273) (lf 3375425) (lf 139273) (lf 139273)) (lf 35737416622121) (lf 1053955576194228418) (lf 140203907735759)) (node (node (lf 7896026202252887867526) (lf 3416479) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 31339772813337) (lf 14497235092) (lf 113643749955257345633878072)) (node (node (lf 1302559) (lf 12885426193) (lf 1302559) (lf 1302559)) (lf 33539064504365) (lf 68725987057755) (lf 2105473)) (node (node (lf 100617059360931) (lf 105565599039546) (lf 100617059360931) (lf 100617059360931)) (lf 9371806279240076607646) (lf 106390194929471084095537232) (lf 3260685)))) (node (node (node (node (lf 1335443) (lf 3490073) (lf 1335443) (lf 1335443)) (node (lf 11879653513) (lf 131955757547606) (lf 11879653513) (lf 11879653513)) (lf 1597507) (lf 15973531814)) (node (node (lf 12013723795) (lf 3359067) (lf 12013723795) (lf 12013723795)) (lf 3691405347) (lf 7449862223) (lf 16175194321)) (node (node (lf 7969714099905612644488) (lf 15033171973) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107974297) (lf 66526963769431) (lf 16980599003)) (node (node (lf 1318945) (lf 100065759117336) (lf 1318945) (lf 1318945)) (lf 139101174472861) (lf 16980353229) (lf 70926084087873))) (node (node (node (lf 9740061023700435124228) (lf 3457321) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 128655344099490) (lf 136355146301546) (lf 128655344099490) (lf 128655344099490)) (lf 13893165251) (lf 16040943819)) (node (node (lf 10537345173) (lf 3457387) (lf 10537345173) (lf 10537345173)) (lf 93091568025198314593337364) (lf 14027448525) (lf 811091)) (node (node (lf 120409073885339) (lf 12483354682) (lf 120409073885339) (lf 120409073885339)) (lf 136901614182553) (lf 16711950553) (lf 14020102025498824769596)) (node (node (lf 7084274890716363292816) (lf 119858042454056) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 69823216705591) (lf 69825364418591) (lf 141304224555201))) (node (node (node (lf 647199) (lf 3424567) (lf 647199) (lf 647199)) (lf 11879702699) (lf 58829979639883) (lf 69826572574827)) (node (node (lf 84023517546408279781031942) (lf 3252619) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 105015777091735) (lf 1728659) (lf 8523800631)) (node (node (lf 6241361941) (lf 17046683655) (lf 6241361941) (lf 6241361941)) (lf 102816351084699) (lf 104576584816600607743361050) (lf 141304358887647)) (node (node (lf 12080971938) (lf 138550545711156) (lf 12080971938) (lf 12080971938)) (lf 140200686117023) (lf 9371954918371161194702) (lf 3326211))) (node (node (node (lf 1187977) (lf 3547567) (lf 1187977) (lf 1187977)) (lf 62125695672361) (lf 6241755211) (lf 16040943791)) (node (node (lf 31338296188951) (lf 3539325) (lf 31338296188951) (lf 31338296188951)) (lf 66524816023607) (lf 48934106488855) (lf 140754200232120)) (node (node (lf 2080595991) (lf 14630469649) (lf 2080595991) (lf 2080595991)) (lf 68723570860061) (lf 68725987057741) (lf 70927023841345)) (node (node (lf 6715398561535624495238) (lf 128655343566906) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 96716463925156082222497824) (lf 106390194929469984315408416) (lf 3244303)))) (node (node (node (node (lf 73733) (lf 3244315) (lf 73733) (lf 73733)) (node (lf 32438613270563) (lf 123159932829786) (lf 32438613270563) (lf 32438613270563)) (lf 13624729795) (lf 66528037642281)) (node (node (lf 7748434236364146507923) (lf 3178845) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550840499) (lf 14966989007) (lf 974965)) (node (node (lf 7969822190145161560200) (lf 17046683653) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136902151184567) (lf 1549304248956297240) (lf 17114816699)) (node (node (lf 53328528777241) (lf 119856968712216) (lf 53328528777241) (lf 53328528777241)) (lf 1135012671898681500) (lf 53332690034775) (lf 141304359002305))) (node (node (node (lf 368657) (lf 3309867) (lf 368657) (lf 368657)) (node (lf 1351112876781576234) (lf 138554572243056) (lf 1351112876781576234) (lf 1351112876781576234)) (lf 14564253833) (lf 1974507)) (node (node (lf 1237015) (lf 3375473) (lf 1237015) (lf 1237015)) (lf 12148170901) (lf 16174948557) (lf 2056403)) (node (node (lf 120409073868947) (lf 14362402902) (lf 120409073868947) (lf 120409073868947)) (lf 9150449853405433495704) (lf 16711884953) (lf 17249050813)) (node (node (lf 1335331) (lf 136350717116456) (lf 1335331) (lf 1335331)) (lf 69823216672799) (lf 123710025162959) (lf 141303419248833))) (node (node (node (lf 1695889) (lf 3359035) (lf 1695889) (lf 1695889)) (lf 11745452199) (lf 120410282221763) (lf 69826572574767)) (node (node (lf 118208171548823) (lf 3449251) (lf 118208171548823) (lf 118208171548823)) (lf 855785096552530086) (lf 14698569923) (lf 70926621122617)) (node (node (lf 14832345243) (lf 11274616849) (lf 14832345243) (lf 14832345243)) (lf 9224227824150619963546) (lf 9224371956933029675210) (lf 140204578824383)) (node (node (lf 30239724216359) (lf 117659958689846) (lf 30239724216359) (lf 30239724216359)) (lf 140200551866543) (lf 9371954918370892693662) (lf 3482023))) (node (node (node (lf 1204243) (lf 3195211) (lf 1204243) (lf 1204243)) (lf 106114751783081) (lf 14832771277) (lf 17114718383)) (node (node (lf 84628054252200188107210772) (lf 3441023) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 35737953542185) (lf 103367511405016791359471638) (lf 8523849851)) (node (node (lf 86441664369572614550798358) (lf 15704342545) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723839311901) (lf 123709890977997) (lf 70927023743073)) (node (node (lf 57727649128457) (lf 139650460008506) (lf 57727649128457) (lf 57727649128457)) (lf 96718788228421268019740704) (lf 141302345474257) (lf 3358995)))) (node (node (node (node (lf 319495) (lf 3522847) (lf 319495) (lf 319495)) (node (lf 10994520702001000833058) (lf 138553095848026) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1468216364241534982) (lf 61030076604459)) (node (node (lf 10182728842672787832836) (lf 3408225) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12282388643) (lf 16040714443) (lf 958515)) (node (node (lf 50031738707987) (lf 10201653272) (lf 50031738707987) (lf 50031738707987)) (lf 106115288703145) (lf 14564384921) (lf 9372081034554964132026)) (node (node (lf 87046200935750735069642768) (lf 136349643374616) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738356244511) (lf 69825498701911) (lf 141304358904033))) (node (node (node (lf 1286289) (lf 3309873) (lf 1286289) (lf 1286289)) (node (lf 7449485359) (lf 139654889193596) (lf 7449485359) (lf 7449485359)) (lf 14497136776) (lf 1925325)) (node (node (lf 30238650343447) (lf 3482023) (lf 30238650343447) (lf 30238650343447)) (lf 93694038668630720082395158) (lf 6107619411) (lf 8389599349)) (node (node (lf 1286173) (lf 15033491552) (lf 1286173) (lf 1286173)) (lf 34638710399003) (lf 16711884953) (lf 115457138711704186634747998)) (node (node (lf 1400995) (lf 102266661453876) (lf 1400995) (lf 1400995)) (lf 106115691405495) (lf 140202833862815) (lf 9482770506746634698944))) (node (node (node (lf 1695903) (lf 3277117) (lf 1695903) (lf 1695903)) (lf 16040452263) (lf 129206509461699) (lf 16175194347)) (node (node (lf 118209782145171) (lf 3187075) (lf 118209782145171) (lf 118209782145171)) (lf 855784546461073558) (lf 14832787605) (lf 113643749955258445950943320)) (node (node (lf 12684861589) (lf 12214255633) (lf 12684861589) (lf 12684861589)) (lf 35738222026805) (lf 9224362949183415074970) (lf 1153061709118554302)) (node (node (lf 11342766243) (lf 131953610063926) (lf 11342766243) (lf 11342766243)) (lf 7084410014100092207262) (lf 53332690051153) (lf 3227913))) (node (node (node (lf 1812127763) (lf 3342673) (lf 1812127763) (lf 1812127763)) (lf 1080961229026295952) (lf 5436465227) (lf 62129856913457)) (node (node (lf 88520954929301) (lf 1187845) (lf 88520954929301) (lf 88520954929301)) (lf 66524279119913) (lf 122609976631447) (lf 8523833451)) (node (node (lf 14966595743) (lf 16643981329) (lf 14966595743) (lf 14966595743)) (lf 106115557187765) (lf 16980353243) (lf 70926889590881)) (node (node (lf 10920940896786378440712) (lf 128655746220096) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 106115557171361) (lf 9445746397716005126304) (lf 3227925))))) (node (node (node (node (node (lf 1204359) (lf 3277079) (lf 1204359) (lf 1204359)) (node (lf 11342766217) (lf 119861129461846) (lf 11342766217) (lf 11342766217)) (lf 9445602264933595480224) (lf 16040648871)) (node (node (lf 12013707411) (lf 3490135) (lf 12013707411) (lf 12013707411)) (lf 3557187619) (lf 7449731147) (lf 111225898279995991730552880)) (node (node (lf 101715631349909) (lf 12885426181) (lf 101715631349909) (lf 101715631349909)) (lf 66524279021593) (lf 999917878962077846) (lf 8255135803)) (node (node (lf 14966579351) (lf 17046839422) (lf 14966579351) (lf 14966579351)) (lf 139100906021021) (lf 16980386013) (lf 70926621089889))) (node (node (node (lf 1630343) (lf 3457315) (lf 1630343) (lf 1630343)) (node (lf 129205167022243) (lf 138553498501216) (lf 129205167022243) (lf 129205167022243)) (lf 1695943) (lf 13355992207350703931434)) (node (node (lf 10537312403) (lf 3359083) (lf 10537312403) (lf 10537312403)) (lf 1482805) (lf 62128917192783) (lf 1007715)) (node (node (lf 120407194837147) (lf 12214255623) (lf 120407194837147) (lf 120407194837147)) (lf 106115288604825) (lf 14564384921) (lf 114852675792889672658288700)) (node (node (lf 106113677893785) (lf 102265856147496) (lf 106113677893785) (lf 106113677893785)) (lf 69823350956063) (lf 52232909938719) (lf 141304224751809))) (node (node (node (lf 385041) (lf 3522869) (lf 385041) (lf 385041)) (lf 7449468967) (lf 58829979623499) (lf 2072781)) (node (node (lf 47832447049751) (lf 3424627) (lf 47832447049751) (lf 47832447049751)) (lf 93696104730988573316399126) (lf 1761491) (lf 8121147479)) (node (node (lf 2214830101) (lf 16644104312) (lf 2214830101) (lf 2214830101)) (lf 105016045559979) (lf 104576584825608357357961290) (lf 141304358985967)) (node (node (lf 1384611) (lf 128654940913716) (lf 1384611) (lf 1384611)) (lf 106115691372703) (lf 140202699612319) (lf 3195139))) (node (node (node (lf 270353) (lf 3408193) (lf 270353) (lf 270353)) (lf 62125695688745) (lf 1053962173398221003) (lf 140203907735727)) (node (node (lf 7896026205551489900678) (lf 3441021) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 66524279136309) (lf 14765670548) (lf 141303956054201)) (node (node (lf 2214846491) (lf 12886089792) (lf 2214846491) (lf 2214846491)) (lf 33539064504349) (lf 53332555816989) (lf 70927023841401)) (node (node (lf 11745419427) (lf 117660227125306) (lf 11745419427) (lf 11745419427)) (lf 1581121) (lf 106390194929471084095537184) (lf 3326221)))) (node (node (node (node (lf 1597587) (lf 3522841) (lf 1597587) (lf 1597587)) (node (lf 12416524425) (lf 136353804124246) (lf 12416524425) (lf 12416524425)) (lf 5033746499) (lf 1622182)) (node (node (lf 14161207443) (lf 3391835) (lf 14161207443) (lf 14161207443)) (lf 3691405331) (lf 100949364644900102929465414) (lf 16175194289)) (node (node (lf 7969822190145161576596) (lf 15704342533) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614297269) (lf 53332287348761) (lf 16980598971)) (node (node (lf 35736342749209) (lf 102264782405656) (lf 35736342749209) (lf 35736342749209)) (lf 139100905971869) (lf 16980353181) (lf 141304359002361))) (node (node (node (lf 11342651529) (lf 3522857) (lf 11342651529) (lf 11342651529)) (node (lf 3288703019) (lf 138554169589866) (lf 3288703019) (lf 3288703019)) (lf 14430036163) (lf 16846250187)) (node (node (lf 12147957909) (lf 3539307) (lf 12147957909) (lf 12147957909)) (lf 11363716797751741530132) (lf 15101206735) (lf 811059)) (node (node (lf 102815008776339) (lf 12885426183) (lf 102815008776339) (lf 102815008776339)) (lf 7084382990303170461848) (lf 15101272217) (lf 17249050875)) (node (node (lf 8264866511433774596240) (lf 123156577386536) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 69823216705583) (lf 123710025195735) (lf 141303956250849))) (node (node (node (lf 9961593105864873607174) (lf 3473719) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879702695) (lf 58829979607107) (lf 62129856929871)) (node (node (lf 87421443301523) (lf 3375481) (lf 87421443301523) (lf 87421443301523)) (lf 101717107859607) (lf 14698602707) (lf 7986667575)) (node (node (lf 10805813403) (lf 17046757502) (lf 10805813403) (lf 10805813403)) (lf 7010609527555859234970) (lf 104576584825607806998102042) (lf 141304358887615)) (node (node (lf 1368103) (lf 139650057355316) (lf 1368103) (lf 1368103)) (lf 105015911309487) (lf 8265145767599913156766) (lf 3350935))) (node (node (node (lf 1319057) (lf 3211591) (lf 1319057) (lf 1319057)) (lf 62126769446957) (lf 6241787981) (lf 140203773485263)) (node (node (lf 48930482233365) (lf 3359103) (lf 48930482233365) (lf 48930482233365)) (lf 31339772715033) (lf 103367511432038939215151174) (lf 16711876792)) (node (node (lf 4228112411) (lf 14630920282) (lf 4228112411) (lf 4228112411)) (lf 35738221977645) (lf 68725987057693) (lf 70927023808625)) (node (node (lf 1384489) (lf 131953878499386) (lf 1384489) (lf 1384489)) (lf 96718788228421268288241712) (lf 123710025212121) (lf 3260687)))) (node (node (node (node (lf 172037) (lf 3277083) (lf 172037) (lf 172037)) (node (lf 58827831877675) (lf 128657491050586) (lf 58827831877675) (lf 58827831877675)) (lf 14161600707) (lf 1925227)) (node (node (lf 1220629) (lf 3342685) (lf 1220629) (lf 1220629)) (lf 12148170915) (lf 16040730831) (lf 1007733)) (node (node (lf 1269787) (lf 1187847) (lf 1269787) (lf 1269787)) (lf 101717107875993) (lf 15101272279) (lf 16846250203)) (node (node (lf 53330676293661) (lf 123155503644696) (lf 53330676293661) (lf 53330676293661)) (lf 1564735) (lf 53332690034767) (lf 141304358969585))) (node (node (node (lf 630801) (lf 3457325) (lf 630801) (lf 630801)) (node (lf 1433647) (lf 139654083887216) (lf 1433647) (lf 1433647)) (lf 14497218758) (lf 16980517099)) (node (node (lf 17044108140563) (lf 3408241) (lf 17044108140563) (lf 17044108140563)) (lf 12416622741) (lf 16175079633) (lf 2056371)) (node (node (lf 837756402579759250) (lf 14630469639) (lf 837756402579759250) (lf 837756402579759250)) (lf 9150449853405299277976) (lf 16711950553) (lf 1153060609606779068)) (node (node (lf 2886000675) (lf 138549740404776) (lf 2886000675) (lf 2886000675)) (lf 96111964126363120197550110) (lf 140202833862871) (lf 9482770506747171700960))) (node (node (node (lf 1302663) (lf 3391803) (lf 1302663) (lf 1302663)) (lf 12819226795) (lf 129206375243971) (lf 69826438324303)) (node (node (lf 118209782161559) (lf 3473785) (lf 118209782161559) (lf 118209782161559)) (lf 855785096552530070) (lf 14698569875) (lf 66528306077785)) (node (node (lf 10805813397) (lf 11275477032) (lf 10805813397) (lf 10805813397)) (lf 9224218816401005428890) (lf 8191345281055680184474) (lf 140204578693311)) (node (node (lf 10846892702916925472774) (lf 119858981978166) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 140200551866527) (lf 9371950412022486253726) (lf 3547567))) (node (node (node (lf 1543675923) (lf 3457359) (lf 1543675923) (lf 1543675923)) (lf 132503030849705) (lf 1712333) (lf 9372026984762365821102)) (node (node (lf 84628054252196339615170568) (lf 3473791) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 35737953542169) (lf 103367511432038939215052822) (lf 8389615723)) (node (node (lf 10805829787) (lf 15704662122) (lf 10805829787) (lf 10805829787)) (lf 68723570810925) (lf 139103322218715) (lf 70927023743041)) (node (node (lf 10920724719606218145800) (lf 117660629778496) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 96718788228420168508112928) (lf 9445746397716005191888) (lf 3424531)))) (node (node (node (node (lf 581639) (lf 3178785) (lf 581639) (lf 581639)) (node (lf 10994736874783114616866) (lf 139652607492186) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13893165251) (lf 13355992209000575549514)) (node (node (lf 10182836931262867980292) (lf 3440993) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12282388627) (lf 14966972615) (lf 1007735)) (node (node (lf 10404224882845128286226) (lf 11274616839) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115288703129) (lf 15101272279) (lf 2072701)) (node (node (lf 106113677910173) (lf 138548666662936) (lf 106113677910173) (lf 106113677910173)) (lf 69823350956091) (lf 69825498701903) (lf 141304358904001))) (node (node (node (lf 1679505) (lf 3375413) (lf 1679505) (lf 1679505)) (lf 3154468903) (lf 118761216065672) (lf 16980467917)) (node (node (lf 47830836387863) (lf 3506545) (lf 47830836387863) (lf 47830836387863)) (lf 93696104730989123407855654) (lf 5839151171) (lf 8121131061)) (node (node (lf 2214830107) (lf 15704342535) (lf 2214830107) (lf 2214830107)) (lf 67624193466427) (lf 1794139) (lf 115457138711704186634747966)) (node (node (lf 1466531) (lf 105565196386356) (lf 1466531) (lf 1466531)) (lf 106115691405487) (lf 122610245099727) (lf 9482770504547611443392))) (node (node (node (lf 1695919) (lf 3162431) (lf 1695919) (lf 1695919)) (lf 16040583343) (lf 129207314800843) (lf 17114734831)) (node (node (lf 118209782210711) (lf 3219847) (lf 118209782210711) (lf 118209782210711)) (lf 1515577) (lf 14832836757) (lf 113643749955258445950943288)) (node (node (lf 14832345237) (lf 12215001142) (lf 14832345237) (lf 14832345237)) (lf 35738222026797) (lf 9224371956382669815962) (lf 1153061709118423230)) (node (node (lf 100617059377319) (lf 136351656640566) (lf 100617059377319) (lf 100617059377319)) (lf 9371810785588751548590) (lf 53332690051105) (lf 3178765))) (node (node (node (lf 5570224147) (lf 3359063) (lf 5570224147) (lf 5570224147)) (lf 1080969475564880016) (lf 5436465223) (lf 62129454063665)) (node (node (lf 84122774184073) (lf 11274616837) (lf 84122774184073) (lf 84122774184073)) (lf 66524279119897) (lf 122609976533143) (lf 8523833435)) (node (node (lf 10671579287) (lf 16644186232) (lf 10671579287) (lf 10671579287)) (lf 106115557187741) (lf 14832853149) (lf 70926889590849)) (node (node (lf 89464347826477860678582280) (lf 131954281152576) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 141300197728441) (lf 9445746397715736690848) (lf 3277077))))))
set_option maxRecDepth 524288 in
private def p1679243 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20b61b187268fab1f54416458d86c61c9222bc58d08ad2b9e19486ea849b297c200834f0e3209340de822a95cb204c46f880295c7197c3ae4ae191a22b7e47288e295bb148456dc7b30dd12b661948ad095af0a141574ad58f360aca569c4290a0d2b4628d86ee959f10a42824acd86421baa565c4c70a092b2628d8aa4958f1c541e18a5e958b1c342ac4ac3816a29fa560c771157f16643a04abd8b26140a55dc29306120b5a54bca9710592ae62e18508956f192c3054ab58b6e2ace26385170a052abe2648aae9563108c5274aaf8ae61562423c7d7108d2ab613d821095572344554c8e510820aba553c29306160b62552c3230ddd2a8e2638aa18b0e138254fc8cf153b23c44774a9b91a6235445c4a998aca1c9a54bc8bd11ad2a562c58a9388f2010a548c52d0dd120a646688288567146c37442a985521a741594a8f8f4e1baa42ac7d910a92a3629886e89517220c46a88f495130c84543c7b10dd52a163f68871919a21c2541c64b0c3d2a06277841b0c1d29fe2148a7d898e14642824a6194c2210253dc38b081529e63d786e894eb10a43074a698852149421e4a63850a0da41554a4b8ece1b7a453c4c70a36140a1a5c4a1069519be33a84a100c1160e11386328aa71974319445f8ece1176362873e88a723c4453434b84be01821a4c6c106e21db43924225844a28843818a15069204b437b8a69144d0d261128a210dfa28a4379834b14c6160c1a4845f0e0628544b9893d0ab2156c1a9835708ba29d40e084990c250d261a58a630b06089451086fd14521bdc5138703142a1bcc4b9893d070e010c1a4855b08a629d43b14349844a28841a58a630dfa28a437983490ec5117e1a58583044a28843818a150de629f453c434b8cde117c1a58a4a88bf08945108703142a19bc2a9845e949708945108703142a19bc2c186f7144e1bcc525466f844a288437e8a29127a25cc3818a150cde0f543798a7b0d721174110835894f7089451086fd145225cc3798703142a160c531893d0cde0f543ae855d044a288437b8a270dfa28a43798703142a24f44b9866f07aa1714531873508e60d542328255082a184a531c22514421bf4514893d12e61c0c50a8a630cea19ba531c583044a288437e8a290dee289c3818a150de625cc49e8a630e9e29d424e855b06921cda531c583044a28843818a1514c629ea53ec6b90696156253dc22514421bf451486f7144e1bcc3af8735044a28843818a150de625cc49e8a7906a20d4c12c813300c129e62c1822514421bdc5138703142a1bcc35c8a4b0ab1160e1128a210dee289c3818a1512e616062c0858294eb0f5c1ea806094e319943c8875a94c323944684a5794ae0012318c3d70b961d8a22bc58f0085089622b86310449157e04b82ae844b115c113893d044a117453d434d81820b02112c457044a0d3422fc6f30d75089637982250abe29ea112c457044a089c53d86f312e624f42ae866f14521bd4513845f0b07160c021466f8b8e1714030445f8b02157422ec4d709aa004a22bc66f0de625cc49e8a61145229f453a863308ae0d5c1aa82a10546117400944578de624f44b98a61145229f453a86330cde29c422b8a270df2285422f806107aa29e41ac4a7d94c228a433786f312e624f41eb835506b21ae415082a30026115c5388a270df228542e3855e94e30e1c31f445792e6118422b8a150df2289c1c3804294c319bc3798973127a1bd437f8a27142a29842308a7106ae29e615082a3002529c637a8a27070e29e2530c63f070e160c1ab86b90ab919be3798973127a19bc0a98a61026629dc53a8a290dea29c253bca650c652986337815312e62982337c9730cde04d40948a61942a1be4538466f8de625cc49e8a7b026604b453b801305420d4433786330c7e117c51380610dea298253dca150df218ec5134a778de625cc49e8133025a118431f8633144e1bd453b445d92e624f4230845d142a018437f8a6187aa28a2337c18112e624f412f80610cde28a437a86ff144e298450a4a7992e61bfc50a8459008529de5148a758ce219bc0304a738fd61f2601d87c90fc129c631f8a268f871f0c0024a6f800a00ec3e188dd0fbd29b646e87c294d723c44244a6992e6299e323804294971bf45148135026625cc49e84c914c6018439b83d50f2a1e443c789fb1446289453385550b2617045048a4b119e1f6443f8a69069a1aea534c6a90d3e24f41a882a100261064270841b0a1613ba533c973025a2996239804294c71324379897314c6117c24d84531442156438289eb025a010a531c4c90de625cc2ae85550b8a28a438086fd0dea27ac5108a2714c304b431fc63f0085297e14a837d06a5297635f82aa94b71b341d6873e94b30dc4392445b8852140220fc41f08b6106252bc04f0f8e237c3f54a558f92294e3f5804e8dcb1f4c47346e38dca1a543714a5183ba183a527c1e30c1d292e49e87650d8e292c52784cb099a004c52886df0c2a071c4d74a518d7e07244e24a4f927a0c0c17c89af138a132c26681c50025292e52582ed05f227644e28a4d85261aea525c6c70eca292c30a89af149a1b843998a44949b1afc0e589c494971b1c36f86e30d7e27142858511132e292605784e4948f0be44e94a458a161382521ca4113a60be44dd4a4185ce0bb44df4a3f810a054409b80510085) (ReplayFast.packedGroup 6 0x21044af83c906122d0420480e30e92022c52f4841980225ac2f78c1f13061af461289670872210458289531752233c3ec887f11a61f4c47385930ac230bc5ee4a5f80e201bc1e4830914be10044b1835b0df61c9a5d4c07100da309c1798307175130a6038806f08021d442054b05887230944b3806f00da02bc18f853302292106037806d0a1614444a980af063e045221ccc0112d6256c42089730a1a10e2420cc2512ce306c2b08c1f130617bc35e8c2911a21f444718c2d12c60f0c038806f0ae617c44b784070df20d6c3934439984a259c60d8561183e260c2f786bd12b630a446887d111c630ac46987d3113e210446787d910fe30044b586c70b26015402889730b9e179c2a88b0512be10e4617c6a90e4510e6600896b0b2601cc03684ef17ba106c4a9853308712c164c1895b185a258c582831312a62c4c1ad87270d521aac27980eb055930b637d83690e4d2c161e4898300e201bc01e8409160a1002615c95b185223443e888e3119e1f6443f8c2512ce307c4c186bd180225ac36385ef1836164c2b0807100de0154028803d05be0b9c5de895f0be21d444b985cf080214342a88b0586b60e4c3938b050d5202d42794c29984a259c60f89830d7a30044b585ef00e201b461382e705fa2ea64af8ba912ad309e039806d15fa142c2204c25984e238c3e888d1183e260c35e8c0112d617bc6124c27983e260c35e85ef0ac21c8c60d8561183e260c2f786bd180225ac36385930df225bc2d984c912e62f944a985330e5a0dc4524895a905b1bec4164c2580e601b4220850b0a662bf4182895298472d8c44d45ef983e260c60e897f0efa25cc2f78c14984307041154c1d8a62307260fcc0100aa01442be85870b9d30763b286e894db0014536881e9837300402a80510baa15cc2eb4c1991da211c15548ef91de23c445a4c17852a0d4a60ac07300da1102609c0af022930465b98726981f2dcc39e4c0d8fa2238c3914c0b885e1412604c8ef0fb223843914c078e321aea5fdcbfb12fd301656f889c98071bbc18a87bc976b01c4037879517693006039806d0a3211025ffc28305552f962898be497fb197c03980710e661a4a5ecc6fd17b12a16542804e97f701cc0368bf98852149421f4bf78332179a5fac77707462da45f9c2bf17e323d4426c8d510992fbe037806d01ae0c4c0894a7b80e201bc16f82ed14f6259a5f6c0d702252fae0a385e697d3221c452885097cf220447288c4976f01c403782df05e62eda5f2c30503321b842f38b339666234a5eec6cf17b92f8e13881fe97c32d8c4674bdf80a200f4049813897bb03042794bdb84e21a0a5ecc64d0e792dae3bc8b6a97af15f42aa4bd5862a257a5e9c3230dd52f460c885ea8fc301c403682df05e61f825e7c1e90c1d2f362328554957f1c3c386896312de21ae1cf8abe8faf1f5c4354bcb8b3a1cf25e4c7150eb92f1e0608952978b0a2c1604bc3872e0eb4203838112c51f1e46f87c694e729cc0274bc185060b025dfc19307420fd25dec07100de0be41738bb712cd2eee04d82ac97730d741f84a5585f20a141ae8a5c8fbf1f7c01d47e18422078c4af47c594aa1f823e1c7c50f852ede4af8bb5879210225d9c217043615242a38119023a113c2238a6e976313242ac4baf8f562eb43228ba6975b1cdc2c78b4297570d6c2054ba98622078c1084ba7871a010a5d2c6631747079c3054ba18352162c2fd4b9f8eb61d7c1e6834a96f710c45bd4b9d802210bc304860f0cc607b25cdc6630d252e5e3238b96973319145cbc581172b010c5c9c38d0e6d2e4628d8a12971f1c243868a3b0b32286a5c6c7810eea28e43848a3a97170f24384875e971314e42ff4b87884e1822565c51d15952e1635f82f90f162bf25c1c6ff16d12e060ed82d896ff1ae416b4b7d96421b725bdc6610c112de62c384e896ef197c3054b75839e182a5b9ca9d11c12dc629a86e896df1ccc2704b6d8fb223bc59e4b6b8b3a2da636683a30e812d9e54584ee96cb23544414b6391e221fa5b0c32516bf14d43774b5d864a1bba294c5290ddd184621286730c212d6e40088dd103d2cb61b18342890312045964b598162139a5abc429087d1fce28c85028f9f013c3e787f296ab0c543754b5386d22bdc5314b51862a1bba594c4cf16512d3e2b084e0969b190c0214b4b87161cda417c7d7105d20ae46a882a96930c643774b478dca1c9a5a2c59f0e892d0e322804296830f2455d46e58dca210a57fc3bd15fd2cfe0f1860a96270a6c1e98b12967b1674365874095db17245764ad7802e1afc56b4b3b8852182259cc1e3154d2cde54e889a966b096c0304b338fa6227a598cb2b10cd2cbe3b8859f0bd62cb6241873c965723944204b298b5e140a593c8d9101b22944064b2590922c8e478886496431f4c469481191ba204258fc8d311aa21a258ec50b0dd12c6e364877f162d2c663648b16891b1d04246873e962f1af43704b15852a2c4e38a83529623013c09087eb1027237c4094b0f8d7e1b82586c29b07020d4a585c315160d2c262658418960f14c43774b0585361c5416b83ff06a52c0e3d98a90960309ec2044aff85360b5a57ec6c70dc12bee18786ec95f30c3c3774af790861f4c473872495eb0c3c3754af38dc22bc64688aef8fa2238c3924aed8ce61d6a575c7a515212ba6149830f05ad)) (q (ReplayFast.packedGroup 6 0x329e2db875e994b15bc1bc872699471c94391837906ee15b401d42478492091c15f43b5876a32862d087408137026c1bc82ac993f05341564c9d8b4a12f42774c9b8dee1c9264cc4770d25325e14186cf01820b941618be909ed325637a87248f8f1f1c0024239847608e415f4c93812e0ab2648c6b117b9323e325873b09ee323620d860c991700bc0854c89838607041a84c8788361822642cbcb190723bc3414c818df231fe2b2872298fb2a2c5ee4c7b896617e263cc6b50a052f7e2cc8bde984f089c1a84b27964e03e2469c7b5096e1a4a43fc8cf11e221fc46988d511ea309c39e4c778d061c9456f88b694ef0d641a8815314ed31d60f182d498e7296c39f8c71873e274a637cc6f0d9a1b3c5094c6f93aa1b2c4f14c6d8d8e1b244ea4c6b83d20b72634c4c90afa299639b8bb10aaa054c53243e1884e183a1efc3e100b60f7a591c2eb03322f741f88b2310fd319e57e8be109ed0526473889f0ade1c9c0a485e698cb0ed4631c5ad0e8131864d78a23145227ac138839f07dd317e1e8834a98bb1a7c35586e10b37298452e447f8b3617ac23f84ee98b71e5c3744c59878e034c16b4c578e261c6c4fa4c558f0a2c3a629c28b18a30e6415f48c5918a1aca59ac0251669313e33383d50eb93136142828313a1312e263851b09c531264a38060988f1134223821914e51fa646e87e8988b14c450d4c4382ba2d0a5f3c6b317ce13ba403c04f01921fbc4588806976b0a1415548798f2a0b7c43c8bb512bd3106141834c97971bd45e54c3f8dea1c8a61ec2710d1130ee2988c14987319a43ad4c3796ca13ba405c8d5101530c61418b0f05c230c261ac0b309c92ef65de896a976f14645db4c338ae625ca618c8e7185f2134160485390da214a5dec5191779307e37e873e9837014401e8091026d304e2be87e097fb1e4432f8a7a97bf1bfc3b886dd17ab2a7c39e4bc380e201bc1cb8bc317aa10225e1c07100de2f0a5e3cae10dbd2ef621c8bb7898e116a5c5c295180d2c7616f86ee961f0dc4360872695f70d8c3944a7b8e121d6a45dc8bd11751f863f08c1494bf1ea42ff48e3898e1402451c39f0e7d220e06082eb17ba0e8c5f482c090f30b7c5de8a7b12b51fb63f6804e8fd71be439147e18a5625bc01e803f0b2214cc3f0853112fd1f864b987e10f0e19044bd47e18fd6261c4a989730a1610e4038806f0ac2220c4bd87e10a3225ac25e85950d8e21e442088d512b6227c2f3819912ce1e545db838b0dc6102c30a831d12ad1f8628587e091071fac5fe89868fc31f8428c896a8fc3233c478887f11a6235444f84bd0b2a2f742f3895f03321f823f5c5610a321b144b9859912a6142c4b584bd10f2235444f88f50fd521e6039806d110613bc20d843a8fd71bfc3b88b3d0d8a166439e8249097a245c03185e70bca0644240804f0fd61fa446f88dd10ea21e445188d1119e2394478888f10fe151c277846b081e12ac5ec845091471dc42f3819912ce179459e83970d8a1cf4038806f1082228c4ad895f07160bcc20386e30f5619ec4bd48a38d9601c40378771167a179c42083970332256c4b3838b06121002420c2ff161d1f863e889668fb30c1c3f089568fa7023435d47d18f2a2e2a2f7c8a51145154637b87228873158402889190b2630044b58c1b0bde10e44bf884112ce1f4c4af8551061e0a4c58e895315f617c43a8897315d2143c5e380b501c6226c44e80a90fb21f4415c887f11c6297c34a869b09e52bee3e9895f0aa20a4c21c897f1836300402a805115f614b426c85cf0e261aea2a8c7d312be210460d8c1f007a256c1ca8c1312c62c4c14d855117be30ae38a86ba9827307c4c1884112ce1b043e9895f087225fc2f78c0112d6164c2b0882d11c61f4444e8c1312e614b42f886e89827304c2f3819912a6309629888489827142c287895310930c6c37747d39082259c21c897f0bde307c4c18c1b180225ac2c9856100aa014442485f10ea21d244b985cf0aa21f4c2878953163a256c360837105060b8460c872c8fa7259c4c187d3178e226c44e87d90fa221fc4718b1d12a62f7434d86a9105a1c9c4b1835b182d2c76037806d16392f1e037806d0bce06644a98b1d8a620c9460947d38d9e259c4c1807300de01b44ad86c106e20a0c170872d11c2238c47387d90fa21f4c43f889d1086179c1568199012e254c298843f021a106c05a84f6909330044b586cf1082259c60d843912fe17bc60f89830b26158402a8051184a2c7437486eb0a6a14b45e382df12a625cc2e786a90d6203040cc87130aa2179c44d889d0fb21f4442488e3058220b4393839712c60d6c1b88c1712b530a625e8bdc984f1aa42794b1d88722c744bf4c258d362c743748bc78a6a14b44a98973175306645ee8c230bcd210660d843912fe307c4c1879b10821b04566895a9083306c21c897f1082257c3cd85ef183e260c600896b0ac22ea41cb83c312c61bec1458bc7185a1c9c4ad835b064230a25e3c8e10fb221245e385310dd92f1e36782df06562f1c1604ba9983610e44bf884112be1e6c038806f0812101c16f832106b6256c1418c1914bd2c163e988430555297e1ad85ef183e260c2b0872c90831e6c038806f07920c5420444398bde307c4c18c1b180225ac2b0807100de014448c86bd184a259c21c8b0512a62ea446987d311ce) (ReplayFast.packedGroup 6 0x1ace14284bd10ae23cc3a0839f0d66209440e8819107e226c68a8be696db2db44674d1f92fe34445164d159a2a13ca68ec6ed062a0c6c4c84a6f823a29ba68dcbd91365346629a8d0e9a2b05cc689801f075e1cf424587e50fd21ffc4118d190a92179c08c8d149a330a142b385630fbe0d941588bb500ee0bec00b4d17930e28c46888a049a2b0cf40cd82fb17692a1600f83af0e7a122c542841c9a2701ac03385ea9a23341c2c7863e90eb25bc0058007001221d2687c32b0dd9343641b84531766188267cccf9023d342e18d86ea9a131c043838a1e9a0f1c2c39b838d0c7d201e1d788069a0b20143f64d03990a215c4794b5b82d2046408e819b16b60322680c7cd104521ce00f8485000b1074002887299ff270c2ca89c099fb19a45054cfb903e066a67cc81314a533de25e84f299eb33d418182f9134533d64d482fd137d33ce67982f105fa26ea679c9a305ce2692678c7010dfe27a2677ccef19e228542d28a0899e316642ce8a0699df28a45098595143d2e3e5c78a2498e30a2c15f494f98e2253a676ca250aca286a24ac5c90b96002a21fc495093e10fa675c39906c60fba53bc22714ed33a64888a25128a25f4519899d0bce17940ca819119cf12a42538a7299cb02c41c482b899c7030427b4ce199c22694183898c99c30bcc178898899bf28a42b28a1e99bb05f40d74cdb83ce184a66cc9df13e2321451d443989ce10e42bf8b4c99af017c24d8cd5845218ca669c6fb0dee27b2668cc6d0db9333e24f849b0831333601380230a09332e0c380e6999306642f44cc78df21bdc50b4cc5873e0eb44e94c718e8232146384cc3990a27745ec89da9983060c09b4ca580aa01442ea494f93ca2da44e849438e2e250c4a74c858d9a0eb43a04bcb80b617522e8c2970d7517362e8805d0b992e6637d86f513e92c3626586ba957f061c071492d926a24b2525c97f008504ee05684e302c6133409d494f89921184273855d0c7a28fa4a5c9950182275a49ec565141124d649a8a090a22265a3f5c9390fd624f4391415f89ca057c27049478532133435d4943887223562bd88d4927b1c941b489c50aca270a49cc6f90df627a249ac50d0a26264a498c8990a1a230a496ca25141e143c4ce4929938a270428689ca924b0a94011802505b5248601380250c2524760de81cc9233185436386de91e3262c18d89ba91ab15fc02147eb91aa1fac4f448e587320ba41f748df83320c041fb48dd964a0fba46ac9eb0aca27a2466c6cb1909232e3bc8abe91931c345cc48c78ed62f2a462c6bd149501861de8b0c80570194015402d80ca00b2015c019005500b600c802c8017002c030400980120182003c00700c1004e4a18012918724d400948bd9262004a458c929002522964a58012913324f40094893928e004a447c94f0025223649280129117247400948879242004a43bc92d002521d649c801290c72464009405780ae004a013c02700250096012801280430084009405980b2004a011c023002500ee431803a800b218c002404f9132013a3f2c8b10fc91f3645887cc8f9723343e5486d919a222a402c8cd10091ff646687fc8fbb23343ee485f91be21d2419c8df10651fee46f87fa90b7237442f483191ba20c2400c8dd1001206e46a881a81032354040485791ca23123fac8e50fe920ee472888e9073239442b481991e220623f3c8f10fcd20de478888c849721b4125423590da08d20bac86d02e9209e436885a901f21b440747f1914a1fc2412c8a5112520764528886891f22f424747f7917a1fda0dcc8bd03711b0e46586c28d672324359481b918e1aca40cc8c30d65123e43b848e849720ec1254235907208d23fbc837046906e641381b88feb20940dc4175903a05d23f8c81b02e91fbe40c817481031fdc04047e78fea0202027c7f1009d1f963f7804e80771f9c01d47e38fc600ea3e6c7e5007500163e680048f971f2c00245838e32160a647c6cb191d2ece3828bb2990b1dac6424a778e3229da441c6cf11052fd63668bf4957f1bcc55f4b9d80162e72597c6c5165d21fe365887e97bf1b145ef4be58f162f925cfc027173d2e663d58b9881371b0404d43b58d9a0ed2632c6cd18c931ae3608ca497971b2c5e54a4b8d8a292a62fc02718bd316614e8c6a985b0c4c62c4ba18d8230b25c2c7ad17412c6e2868b84961b1c3c5864a6385da2c6a337c6c114c509ce013866e8197006c065419d80d209ca0cdc06703350276033819c802f005c04e409f802e027a52dc70114b5033600d80cc8193006c06441d7803a075a0ecc01d03b1107600f841c94e31c24538402b802a00aa255c06b095500b600a802c997f1c4435d43498dea0d2222fc6f508bd2e363c38b8c8c631c5431844b980e612e213ec07104f906b603781ac836701bc0d94031804200c20d7c06f035d0d2e013834a81c3008c07040e38046038a073c02301cd039601180e483db00940f6427f80e209fa0d8c06f036132f62888bdc99770a6c63a4cb983320bdc1f84113805e044a65bc4310c2532d625184950d252cde59b85ea915b22f44564cb3840e10ea658cb210dc104560178114995f233c54e8bd89087235442148a991ca22a2656c14f08091f1637a86570f8932ae0c183528c7318e40214ca38dea194c32a83b50f8b1f146514ca9829a1c9a3f4c7e9009d))) (q (q (ReplayFast.packedGroup 6 0x120647a889f104212045294d8d9a82362e53086e0890312040cd85ea9b13066c23f4d87850a0da4121834117be21626bbc5e70e7a17940c68483080a1fa440f8393027a066a0dcc59f1aed00f60dc803d12b632944e64d3b8c2a34ea660c70d0afa1cdc2648cc114c936164e3864d139100f60dc803d144e25cc6524d8384c61022403c3b1100d2af642588f305821d0405a8abc9b0328141cc89e29aff035c6be45bf899e35ec0f485090b7e35626bec527159d35ee0f484311ab135e603280690401108614e829f08422492682c2c1048e34140654d77890217926bac32b062a26326b9c36517692e5e3868b9684cf1a0c340826719cd00f601e87010e0a2f0e51e88c98c7628c201ec1b9007a23245e18a3c9ae305f42034d598016001c0124bc39ab216745e14d6f855a05041a14d6d976e28426acc9b71472132417e80ff1a7b233c68eca9d0e7a192c68dc60b1a2f06ec0e640ff8dc2142c2868513142203fc4cf4d11967a1d045e1cd59142104fe46888db165620e43eb813e91930ce438688c9130e13242be8737172e2f0a634c19b0bd104fe142839f06ba04fa464c70d119231a417e82f512fe2e5c5004c698e1a15f426483391a22345c2c98c69176200fc51f84e69a2f1c3419c8d17172e18ec320897717b225ea68bc70d0afa1cdc2648bc397860e42688c70d0afa1cdc1ad8d1691931c342be873706b61324142833912ae26d453288c911ea347467a8cc1871a2e9c239855d1982139a464c57d0992255c53285930e820e7c4d48d111192346c4d84d1d90862c8415686e1012e142c271403d837214fc01e8a3d1a3a16741598a109a3b26dc68e8d6d1a79347617182f51a3935b614288f5109a0acc508816714062d544f083ad05823464060899e82cf23ec3eb88f3107223d44218285073e0d740b34d1d85f627844cf85351a3935ae48989810bce17ac23788978076225c2b8403d807a261c65247fd84862c4209fc2ad06860fbc65c83f100f204fc13280170ffa1fb2532c70d14c9349603c8d24807b0a14264857d194a35a401e4ca58e1a15f439b84c90c8e010c5e1c15d09cd00f6386857d0e6e0d6c19c803d12d632941c88bb11786045c59e8d65068533060428cc09ad3146c2704d678cba18226b2c82711f5350617e82851a81358e2c980b5114d131626287ca900b03e43f688050199358628989891abf035c53f4d5d99e6269436f8a9f1909356e46f88e513420c6c4f14d598b262eda6abc4c70a3a355606b85029aa7180c26188569aa3066c2f64bd597aa1b7a691c6df0c2a348a0dccd4f037103fe53f842909ca03fc21e4d2b898e14646954d4f976e29fc59d84a3030e174a6a6c2fd0dc1352e39e8d498c962cea6a3c9b51a5228ca6a2c27107dd350e06b82d69a830d9452e4d3f84e2237a69ec741190a0e7c4f08b55140534ee32089c89a7321644488d3797660d0269ac741190a0e7c4dd8b55137d34ce545873c83732a340dc4d318fae23ea697c39f06ba0bd4696cd170e8134ae0af8a669a5309c417a83ee82cf0ab41a18cb907e204fc03c81671a4b048400b87fd102934861d682c09a2f23d45efc84317692db631d89fc837333bc68481b9143a289c4e68a39142226dc51e84bd050a0bf428686e111a2233c595883b10ae2a7448541b99a1206e44e789a3138a272c4e1892913822f7c4df8cf5073e2db43704bdf92b634444e38641139218543268bde837333bc68481b9147628a44dc8a13143e0bf428686e111a22cac52a84bd050a26e417e8a290a1a1b844688857119e2d8c277841109e6261c5028d171a2218143208d158836253448a86090c1e097433b847b093a2c240028075018a223c0f489e297cf1044245861917ce05b42a74be78c0a18643288be6837333bc68481b9141e26ac17e8d1511ea2c8436f8615149534564b58741073e27dc6888a0b17b2292e3208a0c837333bc68481b90d5a292c4d78957136a143468a88f516ca2c842778b1b1082106c4d489891a221824307825d0c8219dc24b8533086d34564ab8741073e26a468889b117b219044d94a4b99de06e46848d1511ea2c845258a2505fa24646914a4b91ea2c8452582fd0a1a1b82525cd251656292c68fc2f506ba2ed2525c97f0d5a280468f86030c0a3484285892d0c8e292c22b8d27815a13a2690ca0111ea2d94426828509de13cc05a8d210836183c0e78d27179e277c17182be9a4f106c307860904ba25fc68889451222190433b847b093a2c2444980750009348620d897f1a2225f44a28911072e0ec41d683af13be3164307860903d6190433b847b093a1fb43e580751612224a68acd091a4a20ec59586ad0e821cf41cf864b1a420bf468a8a150a1a2bf44678b63190f321c2774d1585fa2b5c3a0839f075e0ec439e86ad121624ec4b8897313f6344451086030c0a186432b8be78a9e1fb408e87ca92170bf456b8741073e1ab42868afd119e23645b185ef1a2a13ba0dcc2851a1206e44d789b5135a143425e8be710ae106c479873d0c9618220dcc2851a12349442b84bd097e130450a890b126e25b44b78a1b0a1a0bf437088d7119e2a743a0873d07620ebc1cf864b13f2344450b86570fda1f2c305821b039e06e2692c8d111e61d041cf8d2105fa1b8448c850d1a4719045114d219402347c5ec8641146520961d883af14e5) (ReplayFast.packedGroup 6 0x2b7c3f540bd939627144e185990aca1c7c19c8c850e8226ec1d883af073e376c47388eb164217bc09889bf0e820e5c4ac8923138a262c1898deb1aed02e6260803d06722e644e78959124624044e289a30a7e049c31c88f511e623ec4268adf107222a4606856d0ade342c4dd828b075a378c3e487df102220c459682ef058231c405e80b91baa074c0ea83450f86294c10f86030cae112c30f4b2d9bc6262c29a898b075a15bc2b6895912021f7c40886f105160b7c19582c1137e37545964d0b8fae342c4c58da50dd5377e1d883af14a5369616f8315029226fa31cc4c1007a0ce45cc89cf024e271469a859d056627022a9c28b1a4105261cf8dce824f130401e8339173227144d189cb024e23d44798b2115be1c8c2b08da5131604c618385130dc1049e26089cb007a0ce45cc89cf12b2248c48089c51346377c1838513162e234446788d916422b7c5b185ef1bd232143a0814913760ec41d7839f137e1c8c2b0856d1bca273c5cc873d0e820e5c4e2847b165e122c32b8653031a271c4e4812706b61c92093c71712b6101c13c888d0262270427b80b518b208a42a9863908c2049c02b80a702c504c638b84c90b86037c2aa8bb118b2118409880569bd3164c2ce8bb7138137966f28a529bbf272c26489591246271438f83391316377c4758adf0bde37a4642874113760e5c1d883af073e26fc1898deb1aee15846f6c53309c137ae21089289bd3164c2ce89c10a3a355c4dd8cf305160eb455e4ddf9316272c2648959124624044e287230ac215b42b78ddf190a1d0439e83b1075e0e7c4018929138212046f2c7c91bc70dac3924ddf8b2616742ed89c10a3a355c4dd8cf305160eb437088cf14d6375e16080b50a05373e1b1819907e122364ad8007001600244464db398e226ea260c03d098236cc4dc8dd706d2337c6ef4dbd8a1a284a6d9c4c1067200f45cc871f1b9e0b7c6de89af135a15942cc8dd917420e5c1d883ad075e0e7c47388e111d626945b28a9d0bde36cc4da8d0b13121bb4285851b0bce26ac0768cf69b6726a44d789ad0b32247c4aa82df05fe26246d98d769b7b373c260803d05c60bf417d8dbd1bc637926f3cadf1741378e19c8b991bb2378c50d4dbd9b9e0bec17e82e31b7a37964ec8a251a16265a6decdcf05be1bac6de4de393ae342c4ca4dbd9b9e0b7c17a82e305fa0bec01e84c11b7a0ebc1d88397050a0ce45cc871f143633b44a2897d13be28044ce8ba111ce23844758b65106e2a742f7873d1aee142c6058a0f097a206c2a38549090e104c08e87ed100e21c46f0c41d09f1302e26380d705ae0a7414f8c0b1249211e42388ed1b2533ee68981b90bce1fa40a38cfa9bbf36545d04ddd86d236546edc3390fd537662b2859917422dcc3a044c1898226e46e78dd785c60bf417d89e31476342c4d04dd582da01f40904dd19ba2211c47688db17421b842b08a449ba30da414282ad012e37445d088e716421ff43704dd186d20a1415680970ac2139a6e7c03d1b470da46ca8da29b0f05cc0b580f8898314fc19c803d173213044d784c91b9e2c4417e82f505f628946e889fa962325c449d828506d2364c47388e11086215454e82ad06861cfc3a0848d028201e46c381711621374e156884310b1373e1cf89fb1b9e0bf417d8a251ba334644cb4dcf873e27ec1d689d91b8e2d545124dc7850a0da46c988e710862c8415686e11b87025c3fec50b09c9130629f803d06d20ce45cc84c11b861ff46e38dcd8e82372e57788f29b9300244434dc785be371437589b49b8b33cc17f8db713111ff61b48d2d1ade247c4aa828506d216842cf8d9311ce23844218855153a0ab41a183410e7e01e43fe4dc386722e645a982df05c60bf417d8dbd0e8223cc56f8da29b8313244014dbf8012224a6dec59d1b3e36643764d9f93be367c4ce4d6f850a0da46b74db58a2621026b7cc6b11ce238442188551add026e63586e50135369e2cf85a1050a0da46c988e711c2210c42a8a9d055a0d0c1a0873f01321ff2260c339007a2e641d6839f1b4e26944d484c116aa26d23e7c8eb0bde179a260c3ad134a0e5c19c8db505be0bfc4c48db3075a26944c48db709920e7c4d4891f12aa0ebc1d883970e3e0ce46c988e711c223ac5b28b21153a17bc36e873d1aee15842b6856f100626ac064c7cf165e122c0cd84f709de207c260880101911f3e1cf83af07621f943e7882310fa066c2f5867b0955200e28e84e08903200c2408a5316ca36ee2458db989ee13bc03f80c89b6f164c2ce8d57135536d61d689a5073e0e5c1b48db50a262bca6dac9a9067226241898db11b6714344d5842181ae2b2c21082d69b630da45794da7867200f45cc8b531b4e0b7c3754daf80ee13042794da7807a0ce45cc8b531b4e36b417e8daa9b5b142c6d04dab92fe23526d4c42f0049369e01e833917322d4c17e83ad13be0bec4ce8d9f073e28044be894505be0ebc1d883970e3e368c47088eb153a17bc6bb85611b4b14cc6d04da386722e646c94da1899213826cfc5930b3a355c5074d9d862a1bb26cdc0971895366628d85351325365e4738d929b2b2f7c4734d9386d21c9203dc017133a01ec03b851d09e6283a422c845101a03da6c7c39f075e0ec46c74c67803e006c4a2850d18cd3646260807d09e5363e37088d1165635cc3e48a530b3e)) (q (ReplayFast.packedGroup 6 0x302a554c4c7073e0ebc1d887e510462d3c30d463785fa0a146e182ac8c37339c63445c39236249c1898420817b0bf430a86df11a22cac6a08ad711b217bc264857d017a2914098cd130c3502f648d8803165902e601e8001048e152c3808741073e321405c80bd0262357c2e641b985fa1c043a0839f075e0ec46a688d111b22c8459585ef0e76363c2b185e70372122e0cd847b8fca208a098c4c90afa29143808741073e04c417e83af076232146a688d1119e23645908b2b16c617bc56b873b1a26363c23d87e51046066c2f5846f0bcd11ee05e873d08f6122c597819b103e20046dc88b30b8618da2a5c2fd0e021d041cf85131082049c46888d9165620ec2f78ad70982344c55481311b1a35446f48ddf0f92158c2f2846b0a960cf45da4de98b9a11ec2e9818714fd18de386864b0cae37a43d5863713f937a64bd86bb053e0a74009842f001637960f586129b4b13dc07582ae9b1b144c2be84c905fa21044688b2b050a34162af84e695530bf4289884111a22cac2608ad711b217bc46b87d5024e1c0439e87410c2a2f643298aa91a0a006400e81fc9a1714642704aa9850a2aa404b865a921718ec50544bf81761f1c25f8857082213ba32dc4c90afa139a123c2fd0e0200043a0839f050a00f432d8d0b1b1a091c6a8850d15fa12f44688857165620ec4854d8d8e02321417e8d8d0c2a1b7c46888d9165617bc6a08da512a225746898d570a1a25a26d2cad70e021cf43298bd90e820e7c1d783b11bbe1f9430d88230a1a2edc4b58a0b140e36946edc13d0c7d369667387c90336158c2f44d8d9236249c6ab8b2c9a171c043a0839f007a342c6a887010e820e7c69a8bb7116535de0f282d49aa327e43d58a189a6b144c42088d110762cac3808285097a242c42b4d0b85fa144c42088d11656130456b88d90bde049c380873d0e822f643298d05176e2cb2682cd13075e0ec46738ddf0bca1f242b18c678c76285a32dc4c90e1a15f45d8865b181303a45ddc4e71573054404280b2916727dc3d58a0c8cb70bf432d88b312d2143455c8afc91670bf432d8b2d1166185436f88d111b22cac2f78ad71a8201f4285861a965b319c499461b8e021cf43298741073e0ebc1d8861a91671c043a0839f017220ce299807c8e771c043a0839f075e0ec41428367150a33ec156465b85fa1c043a0839f075e0ec439e84eb048e185432986df11a2236459585ef15ae350403e850b0a3a344c48d861b965a1f945428823124900062c9859d000216fe5db8a0e84870a141ae8cb90686087e41c8866819b166450d859d141e267428e807c800316742c98d6d0b3a166400089ad1356146403e400180020bfc28986e111a2164c3808127019a1cfc03f88390b3a164c38082850e1a15f403e8bb1022e0d1410f851912d1087e12185930afa13243868555176216742cf85a10a3224cc4b58a530c8220cc506864d1416087c230863f036a04ac461413192821eac49740cd8a26049c17f86e111a22cac2608ad711ae22ec2ce85a10b3200f41d6839f0e760334098893713f21eac50c861504cd04c617f84c115ae16fc03e40cd8a260bfc37088d9101a019c01b8065026203ec07c85710132225440080cc8b7f1cec1cf859d0b3e146449989f71bbe1eac3e48a0d0952185434040bd93a61eac4ee40018b3a164c0008d6d0a1602f2123c39f177502f62c9807d00ff2edc677407d899215f427040018b3a167c2d085930e020a1401e8001129226044db87b7133e284417e8d4d0cf2355c46888cf13c220e453583ad14b6091c68282c1009e01fc03e88b310ae0d1430d865a800302f42b08599050a00f40008cef135a2654263851d05fa353427188d1027f025c55440018ac21674264813f000225444018968827f13242ce8d0a800316742c9828505fa35344678a6b18120bf46a688d116562a1446b88bb1072049c2c985610e1a2ec408b85dd0b3a167c2d08701050a04fc2df873f068a090c52987fb1066190464f864d043e000400b82ae8b7f164c5dd86150b7d2eee1d680b917761eac4fb8d5719892a161428a84817b16742cf85a10b32164c142803d026202f46778937135a26546ab82fd1a9a275c46888cf075a296c5958a6b1a0a0b0403b82ae817b16742c98285099202f44db899f14220bf46a68d570a3a233c4f08a6b075a375a05ec4c90262164c2be870d1762045c05e413180d6019c0988954817b167405e8d0b9356200c4c440bd8b3a164c14282fd1a9a233c53580bd1813006c00e891b12660b0c6ab8926817b0bf46a688d116562b5c46c85ef1072049c2ce859f0b42164c3808285027e302439f8343068a0d9c12187e5104602f43208c9f976e2832604c59d0b3e16842c983ad075e1f944118c09181b274c4c88d5713ed30263d58bbb017a0d9c5da4bbb817227746ab8a0c96ff035c5bf8d54965b1c043a083af07621cf432987e510460e7c142892519f60d9c1564ab991b217bc6894a8586ce327a492c19b19ce17aa418c7010e820ec441f8b6310322046277863988222a122dfc73b0d01130614283671775112e26780d705ae0b6c62c829f03d624942df842f157104c62f68b331a99049e17e8d8c817b339c6a840b9933e26443d5899a807b0ce401e8b990982273c4e280b91386159405e8c09138a270c2cc8d34817b268c19c80bd11e6) (ReplayFast.packedGroup 6 0x1c046cf8741075e0ec439e897d128a0f9c1b482851b2e12044218b650ff60ac403d8da08193000406489af05fa377417e87010992371a064c19b05fe0bf44c4891f19e60b7c01e80010e3e1eec1f383690e020ce46e280c9135a15946ec8ba1072e239c47088eb0842210c54e85ef1356143424740c986d21c046e582fd1b8a0bfc48f82e706d203245d088e711d6210c59085ef091e1b6c400448f8e021d041d783b108970a1467d82b081931c043a083b10e7a13244c4891f12aa15842b6856f100626ac2868d9311ce23ac5b28b210bde032436e4003800623d2209c70106d22bc20cdc00101ff1c045a940cd8aca01de5d0804d91ce000e421866e8003000447a8b210006289c4d78a2505fa348a002c4d7053e1aea001c0030b26166407f8a39171e286c264857d019a30242ac40038002000c07f8a39136a23d4421803d000a1eac68f8a00800b00144ce89b511ea2134142803d0f7e28cc0268a0f098e01dc26389b505c635fc4ef40779afa35fc359404d933a0f9c50d804d0a16066c17189df00ee2dba0cdc70111e620ec50d84bd01720f9c4ce804d0a160a1442b897d128a244447a88431ae62dbc26684cb00ee224c4ef81b502d102e62b380b882d312f447c85ef11e620ec47a884d11ee1c041d682bf0582075427680c5018e339c0b485630a8e186c2098a6c82d31f243ef8a530f86194c224848e80ef133426588930d7225fc1898c2d03d20b541e283e10011013638088f3050a12f442b899d12fa25fc48888f516ca13cc27780b50822013416f82e313be01dc22b8dec80ef1ae426684cb00ee0b62026c8f516ca12f427784f311f217bc4218d73089605a42b187c9104221bc20e88f90bde23d45b2804d1b1105a62f385e502d2066c2548d00800b00144da46b3816a34844ef400585f603a450d8945122223e42f788f516ca210c4798701050a353c507892d0c7612f451686b3055e13cc2778d530c0a0264075847f00091cee1cf82d186ba32e207fc003000223d459080ff136e35342868d4f142103fe00088f51642000c6da80ff007a0b4439d48018e02357436e850d1ac226aa39dc9570a661ccc2a5c6471a4e010a168c00111ea2c84421803d05fa353436f850d1a9e185452a88b281ff26246a68d4f1269000e00088f51642132400189b714720bf407f40038002000c16888331339059e38082f502cd112e47c85ef11ea210c1428367150a2fac15642d18002000c4da88f5109a0a1417d844b05a2277c1d6845195860b02225c001000626d417d88f5109a0a1450782d113be0eb41a642d189921c3416844398c7628b2168c6bb03730a740e640038afa132447a8b21000636d46f68988800723d459084c90afa29146a640018002289c0018593017a01fc4cb8833144d04c62be8dac817b164c05e807e824f0a7435d40bd81d21324386857d00732eec2ac4003944a26bc17e897312e2243449d8701007a0ce464287410e7a27641cb83b1075e0e7c32589fb0f56288c30a8bd90ca61b7c5108ddf0fda23444678871165620ec5b18d410072265c18981b90842285450484bd00062a1405cc1190a91000e25e87fb050a1f2400182ad067a1524236854e80730a1419c80bd024e28545db80e9141224b425e84ef10ae104420e40018e0200f419c80010e821cf41cb839f0c9602e451c891112fe25144be8cd914021eac5198bd9145a04c44ce83130372286c2108a0f1bb600e4285845709c21ae426684cb05aa01de0f488928007005c00180771bc100e638087410e7a194c25e8ddf10be1fec5ec8c85050a0b44418803906ca0ac400b8003023a36bc22888811076153a168c4bd07620ebc3f288231bbe0e7c38089250f92227c44e856316ca20ec2a484f3023a201a0dcc70b099215f422581270d760a7c14e82d1124104c619c870119b21cf401e8741073e28043d58a3317b228b438589b50c9602f40938a1b0372131c35d829f053a04c449041b985f603a44be8285141e24b425e8439037220c46b94439850a20c426041b9941e12f4074892d0e021d044a2897d0e7a28cc3298ddf12220ebc1d887c90ac633a444f8b651022206a093c70b099215f435d8555053e0a742308920817b1c2c09385cd098e02f2093c70b09921aec14f829d1286248205cc7010002321401e80b91292260448989b70f76278421c899f0626152c6ab8a110a1a06e4093454b933e1c0464289e1136e1d041cb83390a96267c3808c8513c2260c3a08397067214fc093844b1421049e17e898112921c043a0839f075e0ec439e8c850a1a2bf409388d1119e23645958b630bde1cec6b5819b103e20046dd87e8887302e44db800108722b5c50e8d351552284256bcd6d136e0bf4289884111a22cac26088d90bde049c29f8d6b119e2d8c380873d05fa2cac32582850c12106c6d24439800210e42e68aa98e02352a05ec6bb053e0a7405e8920887302e44db851310822344595803d0f6e0a1426482fd0abe10e231bcab90ab902e638080010e820e7c01e80b913521eac4d98bd90b8718ec4d8454b88421732168ccd708c21754123c1830ab904c6217850905a2184a05ec42f0c1102e638080010e820e5c39e8c85007a0ce417e82470a9602e433c86150ca61efc36f88d111b22cac2f78ad71a8202f42e684c70b8604c4285863706ce2aa44a8895d0626)))) (q (q (q (ReplayFast.packedGroup 6 0xa140018a5c80f713242734003800226e417e86150dbe2344595883b147a0a1419f833d0006268403d853300fa287c2a484bb0abe139204cc4c90afa138a03dc001000626e417e86150dbe23445958d4111ae1f5445d88cf147a26144a68915145201ec464833b067a0cfc1b388a9050a02642b1809b0fc6150c3ee882910321814133804b0756076401581fc8133225c236862480f70004001836706b626e417e86150dbe23445958d4111b217bc4678b6311ae22ec12489a1072e26e430a8a3d130a253448a8a29067218ec518864f00f6158c3e48a53075605cc4f183130842284c2868cf680f715844d0839707ce261c4c2894d122a287c44b84c908d211bc3448263008602b40d384e30802142c189848b0756278a001c36713720bf430a86df11a22cac6a088d90bde235c45d8985129a245451485130006179c2f2819110de092413340039452144c19d833d067e0d9c4dc82fd0c2a1b7c4688b2b1a82233c46b88bb147a261448a82850006158c1218985122a158c3f1887116c6253431d8a311aa601ec04d8543103218143e58267013205cc3f3409b915220ec2a786ad0c5101ee4c2894d0c9609243278a5302e6107459d84f71425000e2b082fd0c2a1b7c4688285143e132409f84e6800300f4000807b135e026c51381d70f62000c4fd409d88f60272001c2f5073e0da43808003162214fc677873b00ed000e17a839f0e02000c3a041d780f600f4000809b144e26bc3de81d710460b7c17d8b5f132d208e240886b06d21c041428b110a7e33bc28d873b17422b7c55e8b5113b11cee14285610a82312c1a180971ba5168642182ac89030da4123c7011b99075e000803d00f6026c3de83ad1616276204dc9af06721e9c3d189fb06ba0bd4630808d97be21a203dc09b00f60da40008701050a00f439d8dd9135a02344d987b1135212043a08b3d0b2626ac45380b503ae26246db89a505c20b046188a6b0bbe21941f841d785ee373c12388670ac2379a046c7011bb226b4264891f11fe2554142881f0e822cf4246873f0b2616844d586550c9a146c47188a70fda26c421780b510521c5c35d808d110e06d414e81d7134a0b1c6518adf10951cee04d8001073e26a41d68b0b1349032e37282ac813701ec1b480010e020a14065873b0b2616642d0859d1046026c4868d6f1b26239c470884310aa0ab46928342921b0bd41718c0c81371c0404d8d9290d7131c2648cee81371c0414282fb0136166447687d71b9e25944978da690470e7c66289f913ee132428d8d57114e091c06e857f18691cee380873b10460e7c6628c251321208e3a0881f91e62b7c6c940cb800201ec40f859d0b4216641b48701050a1cec411886b05c6364c6b788e711c2210c4268855055a0b041a1807901962b946ea486b9aea16744354823875a208a459c8bb0d0920c62b28ba0819b033450c481f800201ec1b48701103e372c418486f80d6339a435cd990ddd20c63808c85104735d4583448b9a26122c2f5481f80f61cee40f88430e75207e17d866e8e771c046cb407b800201ec4db83390e76164c2cc859d135a26ac264870d0afa146c453855909c605fc0458ab9015a04da39dc07b007a00044db87a713520e7c380874111ea23ec42187d70e76262440f8c251349207e1ae82e1176905a663889d282cf149422d407b8e02059c0b48a1d0b3201ec6978a0280f700040b38169007a287403d8822902320dc44d407b903e23d442682fb050a01ec1d68810903f16643808c8500f5090e17d84c11ae61f220b4c001007a1e9c3d18243103e23d447d88430fae20c40b4885f873e206e1ae8d2882d31e9c3d188f5108620c4426828513f226446128cc513a60b8c16082bf1ae602d40e781d30b3224bc4b2890711e620ec47a8b650e0229fc4fb84bd103602e40b48a809063347c4ff481f848600f400087a30f4e1c04142881f10620e7c1ae82f504e21d041f785930b3233bc4348995114e21346ab80b50582275a418c03d00021e9c1218701067227e44c88599184a253a40fc701143221ac4ff4801873e1d02121c03d00021e8c3d380e9048623ec3eb873b12ce00c436dc5310925186625284408927110421e84770593124c25c424385f61e8c3d3824305923312121c701050a1d0439f848d0b32168449b896d13f228641ae873b0486195443487e51086205c26082ad01320482164c7a30f4e1c041cf89f913fe16645ec873d13fa192c3858b070c160b240f486bb161a13340124167800214fc30c86db100223d40b3884d1406207c411c99f10430cac583481f850a0bec58589e110230b0405a80c114fe2842403cb75057d20063808d108db713b400046b3865e2c1a30dc26d0d05186601e8001073e0eb42768a0300f701ec58344ed899215f4247c53109c1091e28d8da08193091c2aa407b862a1e9c4f04001819226d4000803d0e3e03fc17189df05f6267416f8a250f6e1c0414283391b3e01ec50d8ced1bb22e841cb88e1084220dc54e8a0f0e7a12f440c85470c3218d4516407b800201ec240c8f308972b7c0cdc7011b2501ee06489b5000200f438f87bb01fe0b8c51282fb1b3e0f9c1b4807b1742239c47588430bde066c6d58dac83371c043a083af07622514225407b8ac236b4064803d00021c7c3dd89b501fe0b8c17d899d0ac237045078a250ade) (ReplayFast.packedGroup 6 0xc54453863f01fa17ea31fc7a50b0e0c5445385fb0106055c059408d873e0d7417a808c872315dc38685fb0e6e05641c845c3899215cc271458b8b161cda2afc2f50abd13063d286e880571c0401589b7136a26cc26089a9073e18fc39f864d0b8518fe47a884314a9130601589b70982000a31ccd070b1618fa314c5b90b6a3562260c7ad12ae193a046c08d103111be03580690d0d0d9e38083af0caa1cfa18ac58702d3131c271402b800600ac23d8169146a280c1b3839f163e20620b4c47b02d211ec18a8a330abe280218ac47b017a157c19d88cf153a0c5205ec70113fe0e7c3a088f5108611ba015c02b0006130400180bd0b2614ac3fd8b8512d6299a05ec5930b4a02f22a5c01f003613d205ec52b0c522e144b78a66807b2e14533402b817a1c04001854b0c7225244c08a3906ce0bf430a88d111ae233c3ea8b63153a1d04642873d072e0ec41d789e10c96194c3f68a530fba00f44cf802b03560c4c6c182008c73000c31c87aa8f7300ec43e46398e020bf431c47ab92fe193e295858709c2191c35a8b948c7334f419d454b8e0228cc51a897b0c721d0447a8b211a9a142c327899b0b0e152a327c5110ff6283231cc97b072e0eb44ee8639133606ac29c8313080a2e9c54a84b30c0118e6380863911a223cc6a6873d0a22192c59d8a0c8c7325ec31c8d2b141918e61d889790e020a1419c85111a9a233c5b18a9d0c9e13bc31c88568c9f25ec25e8cc11431157e380839f1032150e6988740817b000c05e85430f7205a423dc2fd05ea28020b4c55f0f56193c2c987010fce05a439f88f511f62c843eb833b08f505a6325864d02d20cec21c4169919e236c53587d7103226444fb85390852184c28381cf01ae05a23f3c55f0f56193c38087e70e7e23d447d8b210fae246423d47e78b4a157c32687f48c9f164c1cf8cc5132214e432789f701ae2b4a3d5c55f05f61eac3f888030dbe1f9a401c701119e2a7439f864d0fea1694401481986ba3512401c90b0ff7147c55147f58c52319a3f8c2fb0c2a1f9e500847b06ba02323d5c593073e193c39dcbb713ed193e1cf85a513f218a6295807c8abf164c2af899b0a7228cc17e89ff073e164c38082850c52283459d84290c96141c39f80b501ae23d461789dc8c5316942458a188abf28cc2af8d4d0a22327a2afc8d1165611ba2a1c7ad0983164c6b685a5143a12fe295848b8ae6368222dc51f08b502f638080bd0e8223d447d884316421f5c1b387ad08f60bf436f861508dd11ee500835d1a8d11be5198a5513fd02f61cf80bd11ea2c841b387ad140233d419d89fe86cf28e451a82fd0677185436f40bd873e02f450189ff062b2f645b640bd8e021cf432583af075a0ec41cb82850f5a25244c08a39146a278417e86150ca61b7c6ef87ed11a2235c46787dd16561f545b1803d133e00ac0d5853906260804131840106b60ab404b810f0c16182406881e90846229201ec9131292182c30481cf083600f459d8a10807b2cac17e82850a2213bc27b86ad097e1fd419d8a5c800700f400189cf138a02f4208831506ce1ec44df8247873e0d8c12341498602052218ac4110006273c4e28367062910862b7836d0e4d107614e8d76862b00f405e871f0f7a000c20889cf0e0210743a088f5109a2c1c16f832b062a10844c589bb039e0a2c160860f018210a44e0442185be0c546d9441d875a2c2c4dd4411817a1c7c01e87b703b31a2c68d40bd8006273c4e2803d139a07643d387a3139202f41b3c5930b3216744e189c1099e059a05ec9a3137e271405e89bf05be27141cf82710e021d0447d87d7067e2d7c4c540bd873e1c043a088fb0fae268c13883f503260fbc1af8361067e23dc45d80bd04e21c044ac892312022c1c478828b17ea1a140ea8ce6867f0c040cc83f483b3000c0ec89cc817b193405e42438ff6027a0ecc0031396268c4e7803d048633d43d589c90c2a1ccc4e589c503b204fc47a892916f9090e00189cf007a1ccc4e589c503b204fc47a892919610766380813f1382167459e839f137e1eac4e48bd9017b18ec4e340038002000c4dc80bd1476368c0ebc2fb13420b7c5af4197980a17a20a6c7cf174102f617e807705fa337c2648dd080070004514803d147a02f400140e98fba1f8a05ec9b90f4e28143d18a3704e20d7405e8b2b10ce237c6ad8b5f134102f64dc87a71a3e2812001c001147a1904001407f832e05342f34003800228f400180bd10d6164c0008a3b13720bf451b86150dbe233c535828500fe26840eb8cef0a3a355c6eb89e280ff00f439980e910d6164c2738ab9158a01fa05ec001147628f405e803d0e66000451489b9146e26840eb82fd0c2a1b7c46782430a1a0762121c001143e34244d082431426131c401424396c60a1425e881909e613bc31d84111462181468a41d78afa13244c38647008602b427340bd800228a44dc8a371476185417e86df0a26234459580031a8223642f78a3d050a02f40eb811b03221fc42f380bf0ac2076609f8a1283af234459584c1130e115c48a898511ae1c1c4678b631176234441d894d050a18ec518813f142612f4277881909e62f9c133413f898e342a05ec9b9147628f417e8a1f013713242be8d048007000451d803d0f7e28dc0018593147a02f403f88331341000e00089b905fa185436f88d11656)) (q (ReplayFast.packedGroup 6 0x1af41bc82a918ba32a23dcc7b9095534661ad82a89a2b2b0c1f847d3991207b2047c08f0fa534461cb87409a1b02bc271424d877a0c24685815102ae0932685c3090571341e18c86ea968b1c445a24d018ede1cf267dc7d707dd33ae3c18cea843f087c1a04cf98706010a67bc323064a00c2674c4c71ad1131623c81610085130e26184c499cf0a546064cd9829e04e266bca9519a9153e2a7854702de051467c4cd58e1e1cdc1c38b4299831a6434b84470c3d32e625b852b0bed216e0f0860a876f0da41bb83b710b61f7a658c3cd0ebd328e3ca8709193f19d41e5875c98d31e6c5734c678e063432630c95f0012001c00588b098972edc53f818701c130d630a81cb1349178641388ae8bb71af42f087270bbe176c1f88b1f162d178647388ed16421f5c37085e107e130c66178a030ee628f2617c7670efe281260bca0313e631444f04c0d815e0ae2605c4b70f6a1802604c60b0c12108c0f480268937132424d8bb0980b023c55f488b92a60024005800711152fae14182e1057d2f9e0ae80b297bf1d7c55f82dc977709bc5394bb980a6014402a84bb099213bc2ca887496a72d4c32386410d72009c010805909c214ac25c843a973f1bfc2d2873c972b14cc0594b85804a009c3074b7f8d6e0ae25bcc157080d2dd60ad81ae96db055409c459b85ce1b24141859b0dbd2d4e431845696a319a4309448989ea12242794b4f87920c4416d40f5818203d25a2c6690eb92cbe3c8875c965b05fc09c4b298b4a2f6258ec68d0bf905d608d839d02e92c4606f82dc961b12f42d284f296171bfc2d2874095ef1c243c8875e95cb12f42ca84f295bb0f2463a4ad781ae148c5944ad38d8209c41b88c76958b1c94561cadf10cd2abe18981ab08012a8e3cf8aa295531afc6d84aa387921d7254dc36f05552a1637c8c5494e3097c1f14a6d86e20a0c1708b0511e90e86367828305c20e8406382c094bb0b841cc8bb89443193460f496f8e1e1cda4a1c7b10de1249636080cb0e49246632b87e8921b0ddc392490b962e2f8427a485d8d6a1d6a1bdc7cd10ba0dea47fc5bd0ebd23c61e1838106a12396129827c87631c041d88ca091c71e545cf48a38ca62d1244cc79314f5225e3d687369127077c1e282da90e30e8c15f486d8e02228a423c6f5161d21162dd8a7090671824307866303d920a642282ae904709c4472481f8d9e0d32401c43d0592110224dc49b0ab91ffe35e830715f91fee28b81688feb18f402147f18d8229621c7c38f00851f9e096855c8fbb054c1ca423f82aa0d5a10ec68115361b7a0dbc23f036e08723d5cc1706ae095c1154639858209141d087e887fb161c39b8639008611dc2fb860107fa05f40d6463982ba2de2112c2250e0e27aa2afc6fb044a27aa2a0c9730012001c44c424585820914161451599ca010a245c02f0879120635b8cd48897002400580228827197430543918a5a29e20cdc083016505c6320898080571ea439b4017800600ac01e89b30722005c285852f0a5a26244da84131081005e48f895506d21c04142848b136a120422588f306ce12340cd88e711c2210c42a834302e21f943ff866f05620b7c03c8141002e1bb417b87b31351122e1b48701050a207c3a0873f0b2619344d8819b11ce238442188550686045c52e8cf305fe26246ab89ab0b4a14544d64391873e26a458189b50a8214ac2c983ad134a0e5c1c882df05fe26245bf89ab0b4a122c4d645418e02066c68e88e0875f16242c2804287230da4142819b017b239c4218a5c807b00ac00180bd007903fe3d98d18817b14b458e80fe809b1ecc6ce403d8056000c01e80bd0722157c05e839112fe164c1d7804d05be0bec171847b133a277c2a085a5141e2dfc6aa80d7078e0f1426984d10a0e224c21280088a8302f41c8859306d21c041428a1b0336238442a8a9d06861cfc08b864d145a145638b8aae809b0ebc05e839112fa25144888515009a16ac2d483690e020a145d08de30a8215a42b583430f92209c52988fb06cd145605e839106d20a1450d819b11ce210c15680970b850ebe05e83910b260e5c1d689df01fe0b7c17d899d16fe283c2d280bd0722122c50d439186d21c0417e8390817b0da43808a33017a142c1d740bd8e02211c51982fd050a0da415680970b8628642d28a0d098e139201ec02b000602f401e85150abf03fc17d85391339145617e80fe875f2bc46a640bd88f602f42af83af140100f601583690e0200f46e68397075a03fc16f82fd05f6283c4ef899d01ae0b5c16d86b9053a0a7c6d48504875f0da4380839195e20cea01ec003005600f41b4870101fe0bf417d899d035637341b4870115ee03fc17e82fb133a25f44a2891105be0da438085d90916286c6e584bd075e0ec4380873d0ca61fb44368391012e043c05a851509e6220456f8ba11bc603f21c8c369050a0ac207ec5690ad62092046c82711d900f651982fd0cde1c0468e883e8057000c015808d136e18e429685930f4a0ce401e8391135a169407e89aa807b255c2c9803c8c7f06ac2fd46398a5a1e9432789b30c7226a41ae839f0e0234b231cc52d0f4a0a146ce89a5075a18e456e89aa8c731e946ce89a512ae18e44d88bd911ea213431f82c10c9f0b7c376463f8f4a36744d280c11a1e2622046c02b00062c0c5758a35011a280a07ec7a50b0e) (ReplayFast.packedGroup 6 0x258e3808c728e5b1b2c39640718f0601c24afc6c51a0116b636585ac90031c0440048718d9a21c24adc6cf1881228e3ba88a2921b1b04486459b8d7e166a4abc2f51535254e37d8de28fff14443ff40b98e0e02e248bc6bf1a9921ce207887291e31c0c6a9406f8df601ba465c66310b522f638a88f091271b2c58548798d962c32423c76d108d218e3808c8488231c54627438b8622224a18ac517062905a601f8009000e002c45e406d970e018e01f800700160024490405586360c5c4d586c71369014e01f8b3480a300246ac403f9a3e0e2c0318983007e0154029805102d222346198973182a01b4600850b083625ac3638b1b11a2233c5958a9d16c629544318d2b12c60ede14d86ba871700fc02a805300a205a4446895f05c230ec4bf86bf186625cc3c58bfb182a142c37088cf16c62344595828300c6260c0368c13083634ac682403f807e347a15ac38112dd00fe4b3805500a601440b4888d186625cc01f86bf182a01b460085330a16106c4b5895308220edc36382ff12f625dc324878715fa304c46888cf16562a745b1872d1a56261c27387950e12025c68c873682d30ad461d897f0396255c0b4830312cd05a661d897f0396255c48b896b0d8e0ad40b48c3312e600fc20883b712f625dc32488cb0f0e21e41c58987119e2a743964917987625fc15a82f1060e257c4a9852717dd0ad661d897f056a261c6198973180225ac2ce87710d8e05a44658411076e1b8c4bd8caf12ed0ad615a8967007e10441db864918262d2a15acd1f02d20ad447a8b21186625cc3c586e3119710440e58d1b12f5218e61989730e12232c4c342b59876018c4c1886318261ae415a84e682d3347c61989730a2605a44a9486392fe304c09f896b0d8e30cc4b9878b08220edc4bd89770e5a261c38486bb128e132c0e4886291fb1b0443ac3710fc30b845ff47d985421aea3e9c6c114d91f1648e83508e5b16745ec438b8dc60b7c181830705e2259c4a9895f07160a4c60643b78c760eda2eec29b07a60b522cfc29301ae0c3416c4421801a02ca208c641076f018c4c141f98d8a167c3298d0083871bd45b541738ed630fa048c6fb06d22492038c363104501be3608d9280c701bc619897300c6014c02888fd00aa30ec60a806d085225fc28585330396106c211896b0d7a1df44a981c7111a1b1c3ec88631b6a133446888cf15be2cac1bc8a9d16c619bc4b182a31856261c37a859d187e231c59e834915e613dc671856d049205cc1db406f986625cc029805100aa00fc4ab806f187625fc35e877d0c2a25ec60a806d085218d428585330836108c4b5897712a6119436386f70ffe23444678adf16c61c8c5dc85610aca139c43a80710aba024435d40719866014402a803f0e261c6c2ea8a3f0aad01be61d897f038607e4038806f07630a7414981cc80e330cc4b9877d0d7a3484263872312d6239c363850d16f901be619897312fe1df435e8957122e01c4037806311fa1aec2ee89630e5a1c4c38b898712ee1b1420887c50dba23444678adf153a1c94391858d08420ec41ad836b0ada259c3e4830908020e5c22e848d0cb2294a3e2cbbd14891cb661989730efa1af4029805100aa21d43f085650e46239c5908a450dc61b7418382fd06061b14363895312b6259c6a389868bbb30cc4b9877d0d7a014c02880550e2a1c6c4c388750fc21b142b28c3f11ce2c8452286dc83f3014c02880550dee1be437d897710ea258c264829b180d070e6198973187625fc3be86bd12ae014c028805512be1b2417886df11a22b7c0fc898703861cb4391835b0de61bdc37c86fb12ee21d44b184c9180e177414a896706e222320e1c71f186625cc0fc89870f8a014c02880550aca348443a87130d76070c30547c5807e19a432f86488387070c0f645dd80a60f0c15182a10fa6218c2118b5083f330ec4bf86bd12ae257c1788c3312e61df436486df119e2a7446b88bb11a22b7c38f891700e201bc03188fd0e721bd461f83b50e4a15b42b7835b03f225ec3db8d230766294c3e4826d06e61a244b385dd1a22101a0fcc05100a6015461989730aca21d4690856f0ada15844bf86bd12ae257c178877d0d921b7c4678a9d0dea0ed45b188d70faa234456f891700c623f431a897714b6192c32c86570f8a294c4a987c90a2608cc0fc8b3b1a4a073c4b58c8f1679296e31a86f512be30cc4b98055007e231c39e8a5b12d6164c4b18b9d0e362f323e2cc3312e625fc3be86bd122e018c47e86590f8a34f44ad4d0f8f62343a6a3c96b01ae2d026a0c53309c534f62b08d211a6b02bc2734169986625cc285850d177a25ac05781689a5f076c16a4bc587322f12690cc3312e6014c02880550aca34825a5c7090f2a2d2a696c283058534ae6198973098e2ee44b54d298f2a1c2439b4bfb8d9e1b245fd896a9a4b02d40608a7f12d5348e3628771094e194c10e4d21899221d25c1c7790b322e0a68fcc3b12fd052e0a583f09a3b1b041b88283055915ae2b585690f91346e30a895697770bb4162426984d22eea32ac3c90ebd117e26a86ba876719541d9845e8b5b02fc2d684f298370c4463a4afd8fb22bf2048c09118360a84431458d8df61632654c37307dd0d361d1834c98bb11842aa4c338a563052039c7930e6d01b6039806d08752ef63f08bbd0a1a30ca1bccb2b15be))) (q (q (ReplayFast.packedGroup 6 0x16f4004414f8da2131c2648a07165a23444678adf16562a742c1822114261bfc362814f06b6166c1a38ac11179166e3688b2d11a22cac4678a9d098e160c1108a130d8a053c1ad84c9140e1bfc56f859b070e22f63928a108b371b4459688d11656233c54e84c70b06088450986c5029e0d6c2648d05099a132c46186b90d6a06f41ac813902fe06ec0e482dd13822ffc4ea414f898e284c26684cb1186132435c86b5029e166c50386ff072e1cfc325893d06ae060409c414f898e13245038a130dfe133426588c30d721ad445e83970e7e1d04325859310d6335c1d78a11127a0d5c0c0814f0376071c0e489c1141600241e783bf13aa21d44fb4a0b898e133435c805f096217e42fe852f0f6a038c19b82d907c524f60e0860a917b131c26684cb11861ae435a859b837a0d42110c583098e2cb4468883b099a132c46184c9140e1ae435a84bb0c86166c02188bd06a20d4c1108227022e05540928a0b19aa00243818a110cca1d8c2c985bb127a152245ec4c70b061ad435c84c9099a132c461859b165a234459583d3078627544fb81c916da270466a87e106e228422cdc35b098e160c59688d115be13245038b4d070e284437c87248b07131c59688d115be133426588c309921ae435a8a0d0b0622f42cd8a109a970dfc021459b940e06ec0de81c7039226ac4e086151a9627dc1e1835106b20d6c1bf81390b3605fc16e89d49a971be43f848bd8b06131c5068b2d11ae22ec26684cb11861ae46a588bd13ee06ec0e389ab0c2a09c455b86829aa7161c6a8c7371a9f0e1c5334d4b898e133426581bd1185160e2638a0d165a233c54e88d115be133426588c314261b142c18a0b0c9a307c0de8d4a9a9b111c5394d4b872e131c2648a070dfe1ae435a835106b20d6c0a9872514ce28422c1c4c714261b142648a070dfe2cb44678a9d099a132c46186b90d6a352c1cb873f0c96160c31e8bbd1a8e184a6a5c8c3044e0d441ac81530fe92b062638a130d8a132450386ff099a132c46186b90d6a2ebc66b89f7141233bc5b48ac113aa0e5c1a88359070e04e40bf8c589a7b115c66ac79119a9335e3d48cd6965b131c6a384cb1a7a2cb46368d05099a230c35c86b5037a071c1a883591356054c19d8b4d1419351e26384cd099606ec4614d3d872e131c5968c6d13aa133426588c30992281c35c86b50c16183c325834b07820f5c0c089f714261bfc39f88f5108606f41ab835b0fc234960e489c0965b131c26684cb118607a45e7860b18be131c26684cb1186132435c86b518b206f41a8835902a62cb25efc313125a1e845ef4d05898e34144ea82e71a4a2702682c2df098e133426588c30d7234144e082fd05f226ac4fb81db1a570ef416a4d0585be131c26684cb11861ae40dd82d905aa0ef44fb8d05060626aa692c2df05da0bcc4fb899306fa339a691c4c70d6a1d9c3b78773142228345d789f695330ba414681d310e1131629f8939153100fe01f84c499ef00fc67b4cd7807e335a66ac03f19a9238e01f88e28a2b00fc28a438f807e0e3a314c03f0c51112e01f844a8feb00fc3fa43fd807e0ff2532c03f14c9329601f8ca49a4300fc6bd4a77807e29da004c03f0011001e01f8006801700fc0054495807e125222bc03f08ad2d3601f8b4c98bf00fc62f4a95807e2a525cbc03f172d310e01f8c42975b00fc5d64b43807e2d0a5d7c03f175d299e01f8a66974f00fc5d34581807e1602139c03f04e500c601f8030869700fc1a54043807e010a5b6c00d037a0d5c0c08b6c9a3f198468dc4270c19346650e889314792fb618b8bec91ab00fc46a4d11898e14742724d05899613340e280229a030c1428886e29877131c14d8715156a16dc28b80dd01be1d8c28084a1092230ec12c835902a604e267cc3171a85338e01f800b1b7d312601f85c50b8e3122661c03f08ae1922657ca37074627fa655c69d0d2a0e8c1604c8f8d82005a642c03f19f11ee6561858c80ff179403f87b898e700fc21d84370a7a00c258ec68b1639313e01f800b1b9128fe01f82d90c1e28fc3054c4198821dec3be8a22988328943c08a32987f1dec3bf89fe98771c541ea835104b21d8a619c1891955305632f8b3a9827183c304825d03d90ebe01f83ae981f15ec2ae4c0187461d12441c6ab0d5216744414bfb97f628f437c8a1e97f71bd437f8a1c97df28d437a8a3690ef00fc0048007001621da114c25704512f366188a38952700fc270815f1525250e1948942977b126420a84629773037416e4b9d8cea1d8a536c17f14d92df62128500969707a402c4b3585e626ea591c3db07b22232586c1ab0bfd2c2e332875a858f0eb414582c695fb1bd461f86cd181d2bce109862095a721b45b9858c955307ac3054a9b937a0a2c4dd4a6d811604da52dc03f0ebe28fc3ad4a45937e26ec4c589bd05d60e644b34491807e001c22541b3892211c425c41b1836206cc0ab802f022119c61ec86710eb9229601f80090016001c4524a3f830a0d2a4c3c25d00a1260e06f850280a300fc028403d83de00f200bc739002d00061538000869b0bac1a6472d8eea1cb24adc2e512b525fe01f8151008500f639c803c92f7143c59149778f062b4a4b9c6fb1551242e363890a92df1af45794017854e005a000c739000125ae3808cc2869b1b2c1a641498ef205224b3c7851b9d) (ReplayFast.packedGroup 6 0x28241828b39135635ac506849b0cbe1d2c3ab8b4b0b522842627c00b000e00244614b4b860a279c6b48a070b8a018a3a5c9e70d2a29ec3ad8a110e2635a4503449b860a1b1c4f383970d4a1a5434f874f0ea21d2c5fe8a1106c6259c6b48867140e2b7c41c882d0686158408b849b00c51d666b783d91a7a1d643a7875100c610c4692850909a62d2c30947598d8e34f45a08d6f07b212541cb859f052635d416c8aa705be1d6442e834b0ce6197c6928541000e05a46278009111635ac00947599ade0f643ac85c900c512563b28d731aee21742e484950a821e2c0b44d77869619cc32f8d250a82001c00487870025217642e85090862018a6bac0530ce6172442e8d6c9ae727dc3c58a089adf0a4c69e82dd03d60144339806c9adb07ac690850886c30d84437444b8f3e112c3b04d6b8a26185458f83469ad30d8c4b3886715be1312225c6670cca112a13fc27f042135660f58d210c112bc657886e29a7b351c69e84271552124269ecd471bca01b2565c7091499167e149830d0b3e2b2c69e80d31a8e356c2258d5900b207a43054d618a5e0ebc2714d5f8eca1dfc6aeca7b1421356669e80d315960a4c186859f1ab6112c2168d589ab707ac1ec82d49ab3167c69e80d30c12351e3398675092134f6565859f061a0a4c16c82d703d20f6c0128d3700a5349624a84d10a112c7e58f86e29597167c186829301a20b6416b83db00a6109c0688293061a0b6416b83db1a4a014a2cfc6c50d8e284c2cf81e9159600942698d7e95971b143638a1301ae10bc5654d37885a349633986089a4726e40e589ce9a0b0f4c38a8762994f093c13e4bdf880a056c02149198cb224625e3c31315fd2db61e6875c80031dc40004b3181560ae2596c1e305b12c661c4804295831324525cbb10aaa04b422c80429417239c1a4497b87de2cc4155495386360c6401840738b0e1c24039493d8e121e4c65348ff8a622d22471c83113220bb44c64831860a0bcc4e94823941e267450d8a33140227c44ef8a25073216543c6897a8bb71c1438189e88b5308845d6459b8f0a20c22b5c6b705a90d9e0d183db01a6062a10ec6bd0ef6185410e43478f1a09c419f42218c8a0e3a0a7c14f11a22b7c2b5414f898e166c50683471426348c362822114221324503814f13ce1c1c26684cb11860d9c58b8d470a16182c5d2864b0cc200242b588e1153a21b439e89f70b2621ac3da84b7034a17fa2b5c4c709960d1c5098d23044228440a789e7099a230c0378d2486cf131c35c82df104627541b38d47147d0d9e263882313aa0b7c26684cb11861ae447f40fd8d8a1af438388d1119e2b7c54e836701fa194c2d4895e81fb254c38380fd0e450d9e4678a9d06ce234456f89530e0e1d0424685ab14a615ac391459b8cf2131c1a38a131a461b141108a11029e279c26684cb1186166c4e081c7191d166e26384cd099607244614347898e088450886bd099a132c46186b90d6a176c2cd834711ce2c845258a0d1632238c16f882313aa0f2447fc1bb05a9238e36886df0dc631b41e481e917be0b522cdc77d0ef628242cd8a0c9047131c26684cb11860b9c17888e28b371e7c35a859b0cce199400483cd11fd0d1e2ed84c7099a132c461834707960f34004882314121e84339859a9047131c1108a110d7a13246408a06868f176c263822114221af42648a07099a132c4618347190228221a3c6b50f42166c3af84a30b7a0d1c00445db898e088450889f70bb6208c3ce8a0d1632282c3bf86bd127a2f1c560493d898e176c411879d141a2c6456088e7108624f258cc4c7099a132c4618615038e26aa560c4c7044228444fb877f029e279c1b186bd0992281c3838724927b131c1108a1113ee133426588c318da176c411879d141a053c4f384c9140e1c1c560877f06c61af43258c7704e224f2560c4cd1811208e2ed82210da2292c3e045db898e27dc50582211422053c26684cb1186132435a84bb1046281c4fb877f13ce0d8c35e8a09098a238441b88550aca1c1c4b4893312122b043af875b072e097c67e867300120f6c4ea8c6d0516176c69b4ac193ee279c5038ac10b9e017c339849f0eba184c0f483dc9583164c3838969126624240c381890eba316467e89d517660a2c1cc83409047131c1108a11029e279c2648a070e0e133426588c3075e292c4118a0c9497351c5bb4a0b898e133426588c305f20c0c471c9c1038a26aa411c9f70efe0d8c35e86b50e4a239c476884316421f5c47185bb0b7a00241a3800907b22754411893d8b0626aa471c9f70ebe1d6c12f88e30ce60022471c77f07b605ec4ea85fb05da142c58c422384460022110c4c71496131c11087650d6a1e1c3c48a0913ee161c39b88bd871a299a2cdc6b510ba1d740c485bb079600222c1c1c514aa2702110c221098e053c4f384cd0996230c35c86b508ae07244e081c703761b44320860b0c1e160c3628c6d142609cc1ed8c5905aa061c06988e3066d160e4d58a0d0c2a0bf400b86df142623445958bb514aa0d6c4fb87950e6d0d1e35a82b58cea1d72110c4c7099a132c15a88c2829f131c26684cb118608840a782b58d7e3492110c4c70eca088450687870f121dec50489f71422161c15a4221898e348c50984cd0996230c35a82211a7a2842110c76508221df43bf8a0913ee0f0c5e4875f0cca)) (q (ReplayFast.packedGroup 6 0x5a603186c7141a1d2424a86750ce6313c0b2864b00aa26ac30a81f50e8e03744e082fd126625a4484869f141205a43e88a110ea6217637187fd8a16053c549475391a2235c56f88bb18d624341334169892a1b1c03186750ce6313c1ed805501ba1b440b4829d03d2316416a80d3066d1d4611583588e93125436380630cea19cc62783db030e31640b447478eca1d1c33986750cbe313c50683db0f0e1d7c2de8a088e8f1d943ae875b07b20f241ed8d730b76313a0fac0630d8e125438a89e70e12284435a8055135603744e082fd0d4a07d432f8a0d0c2a1dec037809111ce025c59087fd0dc507d60fa860a85a71ad4100c50b152507d60f4816981ba01540e6406380aa125406e80130d6a1adc0b4806303ea0f641ed875510ba126c1698ace83eb1d8458882dd040235b2031c5cb0b921d5c3a9806282d3125406e805500261d1c0fa8aa902d107d624a80dd00aa004c3a481f48e9726bc30a8a2282d3037424a805500261d1c24d874b0c11004e00985cb0b9205a43a8874d00c7018c40cc5cb0b9220640f58877053a2c54309487783d60b7457884ff19b5206614f800703d62ee20b4c0130b92172c0b488058eba0f640314169802617242e582731671004e40281690eb6197c0094805801a201440c83d907b61d2a40cc805053e1d8c3038bb882d305a43b18b9d1622316458a85091a4a1ae401282dc82d30f641ed874f09361d2c03180591a360b4c309401398362bb432a875f0eb62d3c67a839707a60f641ed8b2316220d2c43b849b000e05a42838887002620642858615163d306e3b28aed0caa1d7c3ad8b4f07b20f6c32f849b000e31e260ac29d00ad2cbe3848667165d2df628c8b7c969f0f641ed800a918713940af80b28be7077c16d40558d8e1fcc02a829f053a2ac446145f18be617c255fc3171829296e33a84230c2517c62f884e08b0716ec44c4055892a078c02a860f167e09cc67e842300ad015636384950fe6078c0f78d3d00aa0b741ed8cfb189d01560f18055059a28fa02acbcf001a125469087f303de31d402a8abf0d8e306c4fb814f1ad228440f18b77169e1b4434f8d5f0f821fc452d88e70e2a210c2c189e69ad31c2435d4d5f8d8e35760a78d598a562a4a69ec00d00b60f646ad8c5900aa038a690c0dd0d8e1fcc4e04acf959e2bc41ec87550e96184a68dc00b0856349267ec3db01b20b7267dc6731a3531e60b4878900252d3e3b28b4f07b20f241ed89f71ae6313c3bf86730b7635725a7c1e3169e2ddc5064b4f8eca078c3bd87890f0e28444fb8a090e121f445a7875d0b7a351a63bc49f0ec530561ed80d305b52c5621780269623037c6a34af1959e0b745dc8d4715e2008a567c3db1621125636286c71426131c36286c71426125456780df162a07ac690805101e21402567c4950d8a1b1c5678a1296970dc41f844958d8a1b1c509849509f61b143638bb714252ce64c3860e962b183c36286c70852284a579c8d90bde17aa578c42f0c252b861de8352905b078c1888a3f18351b4e3bd8a36892b1b1457040f18946182206ec6c50d8e03c450984290d8a03c43638a13105a125444780dd14fd125624a86c70d8a03c45098af1030e20b43698ccf001607ac3074af18d8a03c4570c6c714fe284a110c221005520b636280f10d8e284c2148bce900b037426985088fe7078c53a44958d8a03c43638a13092a10a414984c70a120b341698a3e892b1b1407886c7142612542638a4c8da7134c268888e892b1b1407886c714261ad40fa84950852142406e86d3059e183a3dcc66d0cd61242369c29305aa261c0f48059093a10622cfca050f1228da24ac6c501e21b1c509860b1ab207d635a80df0fe503c6149849507b603c406f82dd168207d42cf83db0b96037c36882010ec21d8c3e0851f18f1167e14983db01be0b742e587090ec608062e580df07b6016c62c86071a4a1424269805683eb3054078c2930d8e03c45088709029e1aea078c49507b61b1c3ac859f052603c44fb8abb0612061c0bc82d503ea0d6c2cb8a0d0ef608022cbc65f0f3e1d82100c6c7132626ac18386d10d2a1a7c5068ca70c2a10243d0892d15e107d620284010f3e329a078c6c7092a0f6c3ac89ab0b3e264c14986d10d2a1a7c3bf81f501e2164c0c185bd0b8e24b45048a07033215942f3889d15be20b439389e706b62c520fac77f0d8e1a8434a869f0c96197c67e8a0d0c2a09c463b868306b60d8c45b89e711521c54579835081e31dfc2cf86c713260c1424a83db0eb226ac499896902ca1b2434a87610ec6341438989e7140e0d8c3dc839b01e21b4c30a8a0d0f3a30245048075033213142b288e711d623b440585ef0fae179c1fb859703ea2012078c6c713ce264c182877f06c61b4434a80f1141a1e744968a090dc62b8426240f18efe0c1434a869f0e4a09c447388ed10562c843eb86e307ee03c410047b993ce0d8c34a869f1ad228243ce8a0d0e4a09c467d88ec8eb30a4c1858c74892b167c36386951a7a2d046b7839707a60f6424a8759132627dc4f38c4f16720c1433985bb1356357c44c8a1106c62d2c3dc83ee969719cc1318271141a1e7425886928eb312546b783d91a7a16dc24d874b0a3e141a3a5c42f0862001c013449b83d2184400444959ade0f641e983971a7a2d042cf86c70d2a12543ac899313ee) (q (ReplayFast.packedGroup 6 0x2f646574db383be09826d8c2ed05e226a26d7c9fd16d2276a613c2a1184d089e15082269163276c1d189fc85b7008c01282df05ce0b6c4584c8397b219346414dad946a193451e4caf995e2772113c22706b136ae14a837d16192f2e02f8bca9b5307ac16a4da7947a27d44e786c100052f364848bcc9b4b1f5c40d4da39a0a364c4de4b3193ea2cc44e740ef81de1aea6cec2d502020b72686c52f1a1925ae4b58d9d13d936864f780171391022e04580229b0336044fa4d9f8746279249ac935147536765ec89ee9b3328ec35e8a3c9b2f27ac2ce89e683cb1ae416e805103ca00926c9c37113c932b60a98cac83cb1ae40f282dc914b1df44524b7982ba2de26c7cd1312e1363604180229b170b9c17f898c982b0a7c60a46138cea07843094bd580aa2f526c4c9e507462742666cb1f0005313628280831999060e2aa81830ab92a6e6268a9a9b0b0b5c16a802303ca12420c1c183026d360e1d689de9afb27cc1d689e09af727cc1cf8a029aef0cd415c4a45948a27126bacd6f144e28e43c58a029ae728444e689e112b6267a6b7cd6f14021e145124d6f8efa1dfc4fd4d6d830a1242635cc6b142535ae35d85d10532015a6afcd5f1ad6288c3bb89fa9ad71dd43bc89fe9abf28a451b878d140934f65198775144934963b9876f13fd15e62bc804296db255c5b649778da625da1f2c05d07c934864f380c1131d346e5128a330f1a280261fcd1b187e28cc3c18a009a37280c51c8789146934161b48363137d33f667e8a270ef2280a67ec76d0ed627ea1f2c05f07c9336e513850d142133464ee89ff0fa62722667c9f1147201bc4e54b3980aa2ce451d4b1593e228ec58a89b48da71b4c51e8a390ede28d263cc9f3147a005c4e64c6d9b0a273a4bbc9f3147a28e44db89cd00aa00f24abc97712ae1e0c5024c6b93ce323c4e04c61814a025262ec28506ba0d0a627c05f07b930f64f182e7139d291e4f780911391242648489ff0f0a288a520ca4113be0b845004a419482291a619c771144530be51b8a290f0e28ea02cc4d509ae016260dc055183628ea369c6d314761da45194137810a04da60dc6cb141d2f3651a8a030f1a289a5c4ccd313e61c14517497b92f628f451a8775144d2db651e8a350eee280a369c7670da52d3e5a78b538d7a1b044e54b4f94721afc4e64b3980aa1b344ef49578ed225da2adc9570ab52c5601e89ca8ab72c5451e45578aae1ad42ad413782a204da58fca6f14762c7c51e4b318d7e000a591c6bd19a12c7e3be8a28962b1bd437e8a2e94df2c445378a3896231d9c3b88a26961b0c7c6064af18e8e2f32567ccf50dc529be3b58a2494b728f4508859d144d295651b8a0d0b3a288a4bdc97b146e1dac511497b8ed21e045144977946e1db44ff49578dea1bdc5184935941e1674512490d945236f451d49098f061e044fd4887988228d451c8787144d21de4ad8a0e90c301544ef86cf141d21760c2817f06b10b1e36682c68f8301041c947538f6a2c321d5c71709aa31721d4c3a90756294a2c5c7ad0b16299a3a4c2750d930f14204416b8d7e015427384e1012e142c6c582ac80ab0154364816a8e8f30bc500876d147511c621d847108311b1e0218b1916611b1625b8b888d4712f42ca850d09dd172661a89ba82d705ac3628c6d13c617245db441d8cd210722e4c5c90b9631822d4c4d301b6142224ac51d1a19120e28085030862035424843b9809e21841dc43bb90c20eea20ec7110ec507d60578d1082d71b2402a8c6d0d8a278c33a8b3a82d30464537414784b607b206ecbb7013b29fc2e585c9092101fe38487910b51018e2db8bfc80ab1b1c35286a30d2a1a7c06e849500aa018c4e0890912d226ac17e81f50e8e027433c865f028e164c55189f702d21d743c8879d142228241b8860b0c1207ac24f8c4f0b8e281c2b28b0f11ce23844758843106e17bc4ab82ad0a8e1ff42f2846b08fa01fa0b4c65f07b20f6c627849f0c11051e24a809d0cbe07d43b183d907b601b204ec6c7092a018c0fa874700aa26ac06e89c105fa1a9434a8a0d02d202743b18d05072e0f244f389f706ba09c44bd409d82d22aa4363814f0d8e015403189ab01ba270417e849503ea1d1c5068615013a284420e86e311a22cac0b48d69053e0a7414d8b5313ce295466789f7189e1e545b640ef853e0a745a9409d82d6239c3638063013a282424a81f50e8e03744e080ef028d107636387fc82d71b1c02a80631356283430a849503ea1d1c06e89c105fa2c8442e41478d2a1a7c03787251902279c1ad8a07053630cc2e28c4e81df1c7c04e81690d8e015403189ab141a185424a81f50e8e03744e082fd0da21a5434f805f00b607ac1ec85cf0eba1f0407786e311a22b7c037872513ce0d6c14d85dd16260b74189813501c503be1ec81eb126a0c4c6ad841d053e296c490409d82d21b1c02a80631356283430a849503ea1d1c06e89c105fa24cc4b486a50d3e17643a487530b76313c11b83d90eba1e4c3d08a1113ee0dc413887f112ee249447388e911da2c8445d87d70dc630f41f783f70906051c077816b01391d4e34f875b0ec6341444c87a1072e279c50889f71036219c56f87f08e930f6c2de876282d31b1c02a80631356283430a81f501ba270424a869f0c9619cc33a8c4f07b61d243af81690f261e84508897713ed) (ReplayFast.packedGroup 6 0x37b401c418391aa060a312c4f31421060e264871300f618946f3886f1c52060a65ec69b0d7a28444cf8cbd13c121be2648625052a30aa312c07b0992138429987131572157471485c7194a1d34311c60b037621ba014c02911c503ee31186248053236440688d11656290c108802901f633644e0898b018203da66cc6bf055d21be305806d03c207320c8c19110dd2e56211841894cb00c421d43c3899213845ca807a81f727644c680fb13a500e6264803882671d9453282a51aea221c66c871307861d843328133114918fe297863e94ef0a943cf8cd90e260f0c3b0866514ed05ae50189cd02d627ca452c8a50a81346e2e28713025a05742ae82571c4a1192613cb210dc105ae142835d05f205aa353cc271a35188e35386229c5338340f248e391c61b82713c791175930de44f869b186d0a9629884c91525021e04382a4856b0f6415a4e258b8a171c0054e23800e002c0104e218992060c2714e1f8a622a92168c9f31406289c4f0899f139a0b445084b2585822c945a540cb8d82032a059cb79016538760f18319147e31d25cec3d5173910b621686089c37040c0184e19909a2f0270bc05b00ae0a8c3a84e15974a0022608c6f518221cf2709ca0307462782078c49f01e1093e129824f0c15096612a82590c1531ce50989cf13c6256c4d044af895e31ca708c7d30e7d35165028d451371373624e80530696182a65dc25f0ced31ce2138c7296e72dcc64d4c138c1e182412e86769803108c60949878b3a261a5b3c3191975261e5b38c00893b183c4c386088933127424c86089a9f353c6e64dfb9b7a37ea1cace0d072937360e6891d05420d422bac6f51b9911562ba845483cb11cc021405989aa016401181e4921f243c49f897514e5383e23c864884af095c1ab4abd95be2af2294c32d0a51367e16085531b3d0ba617082e913452f061708bc09703035c5c04bf397e61cfa065c0cb0e4d383602086489a7f0dc469f4e0b984a2782600c59d180138261eb875e874b0e9c1d24e07832a179a700c6fb0e0228f2681c7010516340a585c79f0e26381c5858c490af23802703c7130f3e1d7c58585789c0b2f745f48de28be70c5c2f94e0394261da45064e018cce1d726fdc2f7131937c623b84b89bcb21bc2f54de18e1a162a1fec7a507f929663c18a5890330f6440c40018bb2000242fc77710bd115638d8454977319d46f246718e2219c245ec29f177109361c1824c8b1722f42c546f18a7a1bc2255cd13095516363b6858c84cf11bc1334d398e0634e255ec6cd157936be39c8dae81fb1dec07e48dd85c22372669ccd30e450ff629683fc9acb1c046b24dc380aa370a52cc6f714b133365a78ccc966301545984977969e25da40cc6751031087602a821c8003015400042478eda091a4b9c05512e525be02a896e8f570a543d5403d854e00f2609c011182530ee1e98c3a81230a1404848838a1e220a19dc05506752f9602a8be4996316f46584b0b8e262c2a351c0550d450d9e2de836696fb131c5be474986221d22661c4791985303e2648c0e8aa71b342a9424d852609326dac0551b69245e02a8916908301544204b1780aa2c5a370c0550dc11b7e02a86de8dbb015436e4dbf867236fa6dec3e71bf533663cf8de0984f37c46de4c058e32309a113c719044d29061538a4082ef05dc66c44fd89fa30126ffc06700d20fda13fcbb103b60f6413f4d65873e21b46b28c5c85a30b44592895a9bfb1e6c37548498a762122378c32d0de137ee6fb82eb131520be41788c09bf30cb45af4de385160bac6f14df785c20b944c845a18b42282a5f5c647071d237646e8bea9beb13242b98df38a5a1382012c1bb004903ee0cc80fa95a71db45694a65899215f45324df18f121e2c5114dbd9b7a27ea6f7c9e10efa27626f5c2e3139537a642c8c5c8af30f2c1e685789bcf338c53340f593d627944e889e701ea263a627c05d189d378e1cc881e99631e846584de18cce0f2c3b04dcb8df6372a1eec05d00be19941ee87609bbf0f643ae40f5833203d26eec1a90bf915661938408826f13243898559026e139a6edc3cd0b8e1d826ecc18300f5375e4e2851313150e961d2886e9ae313246a04d2f82ae056415c4c43831235c212bc25706a52eb6386857d175a310c03d454180161502654c35d05f20fba5e8c9eb050a27122f6c06b00ce17b25d8c29d1a5d1f9e23088d50fcd2b064de8801137d21ee38b8ac08bd321ec2f44a778af204ce0998bb090fb0a8453b44ab80761f2443e8a5309562f421dfc3bf078215e22f4ca530956064c2f44ac191aa2b02525c06700d20fd20a5c8db0fae234456f837502961c9a2c0c7170b02292a2bbc26b195108863868577044137562b98cb89ba702a403d4dd18a6629226e7c0d1004529262648a4899c713240588ce29b970da414283409a1b13242b98d0c9b93352c570c29b15c12ec646a8bb09b8f21345f54b0b8b8a2c2a6e2c3d1079e0022671c8d509cd115626a85590aaa04b422a80428d8f0c7c3634579800e338a2bac5750af1370e36e86e30d7a26dc183899e9b8328041b889ca9b7f33146c04c338ede30ca6dec78713fd36ee251867699fb33f451e8a290f0a2812692c59f147628cc3bb8a008b3f34942cf4db99b6e28ec5008779144936de6db87730ee227ea6dbca290f1628126d7c7411b5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x264e06d8af517a6108c419460791ea23e45b285ef0b5213bc27b84bd129516a64c98a0917ee27da12dcdbf18e1036e06d8a8c8257093c5cd40db970a251c5c281cb0d6a036c02d8b4d0b5203640f6868b0c15036e5c2812b04b6036c5a6425b8c160f84331800682571824330849c81b72e1405286b50f2e1e8c06d829904b60c3c19280e7012a04a409586350e39096e30380a50d6a0a6415c8153012a2d8403680e704b636a206dcb8516f629d406d842909390e0e1c1834e81b7072c02d80db167516a614c812318c1036e06d860703da16a40c48ae8924b02446c9892496172da41d18e1911e914a64ec859913ad020e28d82b30f1e1e9437785290632020a556c865153a21a442686cd129e358c6cf4637995e27fc4e48bc113b9174e37e86ff142d10fe04c857d0e1a18da104c0c10d9e143c5724083989629fc5db808301b602642e9843f0946082430545d59c0a278a2e7ca3b185e2cc22d0c53109d2025c154455986de0bdc1fb826f146e23fc29886e913c61e8c3f086c1147910663d886e8882b159c70341a186e21682085c41509321192050c8d111e61d1451d8c3d0dc10146211843a804b00bc1938b89155a0144017827b064e2ab420c81a100860284012842308761a442ac840b030a057408540a1864e0284585441980822d3202bc53300ad044635c841880af015c193802f015e0442245c5cf00521752067c5af14662e3451240578a660c9c0178b8900ae1244213848a80af00bc0e28533019e015c211843c9713078413a8210895b109c256843a9617033c0d08c8a960b1ad453bc42308e1292635b8c7503c628fa498c26507360cfa452c52d0dd21d943d987f11409223e298815f0392223626584cd111d222e14a82b90162010a437c5d909d6287c677856517511e0e1b886c1160a282a3a6c02913d11b5e4f880911395199e3a6874f0315188e03985f182ba299a04dc02901361b4c2f88a3b14661dd43bb8a251bc228022f8c02901361b4c3b28b970b3d16be6198c2e813700a459c85af13be28cc2c98a2d1472379c4e5807d0a1600a451d8bd911ea2d9404d869b0a3214cc3118a0e81370a0c0148a3b17b223d44218a3900fa14cc4ce82e5013516be2f885af146a00a451b8a2b0dfa27742c98de713920b9c35f866711ea2c8409886e08ccf1c340148b3912d61d041c0839714ce04b41aa83530542096612c822a8be312fc2c980291672199c51e855b145e27845138bd911ea2c8436b8b4f0be21854389c1cb136d17c66e8899f0a2617c236bc9e109921b5c30a89b70b8e072c38946d7805228f43268bd50dba0b9c179850b139a29244cf46678992164c0148b390cce1e0c34d86bf1bce271c4dd886f17b21b5c47a8b651526146429989c117ba262a437c4c90b26379c4e389bb17b223d4590871304021b8a40dc2f30dc11e0e264859300522ce46f381310f06276c4dd8bd9152623d42998b211b161b823c1c4c90e261b8446888cf16562a745ec89c70506026a389c2e705e6262c382c5331525199e01489e30992379c61e89cf0d7e0a0c549809b0a160cc2311cbdd133917c617986e28b8b309c47a45af8b5e171451a45af8b2600a459c85c5147a28e42ad89e1140636bc17688f5109a2d9459085f10b5e13242e38b4f1a1a32f22f8c2ed005228f41d18a2f0c9a156c26485c70d361a746558bf3016a073c53f8a27147a2f2c5088cdb1b7632344c345c784021b822e2c029099232942f887be8b8327cc4f7878313c908c6118837a8ab306842ac45b38cce377a09bc1371419150641c8c5c896b07745bb4459838207b21e1c00b0785087e1ae82850e0a0e6c10c821f10350f0e0038009004e0144307433194c21b820c1c4030812352c58c816b82b20e4a09bc6cf13b900a60c180290b661e746ea4029805218d40c14029830605ac32f8028826703e44a84029805204cc0c18e27054a04dc6ba41338306389c15281331ae905ae0c18e27054a00a46ba85c50b8e2c2c0b58667114905ae2e385c50306389c1528d750eca1c4c585875d07962292099c13314ed00a646a816b19c61324389802903ca155209bc1830f3e376c46a813684ef078c67d416b91aa00a4389886e805300a446a816a845b33d4370416b830601ec0538b4c81eb07ac5bb40298052338c5a681828053171c2e285c10b26060c15284c90e2600a46248e250a8200244468931004e388c21e843b0a66129425a888b08ca210446c85ef0bca15842ae83c30167054403d40298b8a060c26487131526190c2858533169a235403d8ab917ce15742328011039a09dc014879f079602ca014c5c511aa1c4c264807b157215742328011012e0a940c18e27169e17040148b89045a0cc454d8ded01ea05aa198c66707b2116207aca4311c625bc46c8d05101a03d2014c18304ee2ae404b82a51c4e2d3c2e084c90e260f545898d1b06aa0cc41408255005228b44e58a391b82290437b892488b309dc6d9418391aa188c0c184c90e26155422c8dd319c6010a6e9c71310de188e46a8622966b290452189ca9243362c59a898a8c47060c26487130cd238b43118dd30ba22482311c5c70c4538b62308b948c47060c33486229bdb272c51c8dc1148224920c1c1831bda13243898e290ba22e54715c947170937b66f3818383061c4c46a886e82270c9c089486f8992) (ReplayFast.packedGroup 6 0x30428782e10506253448a8a1f19de12f41048ba9110222245b285671656214c3eb889f048a0e842ac8de493230e5c5b343e386ae0d440c083e2920f14b44834963814e2e12130c7b51bb9088e26684cb17cd079e1e181e7044619b4130495b885e253e28085b509ff141427f8500920f0ebc27048f19526215e26684cb03922e1224ec0f1093918a62398bbd0c51201e1e083508f9f28ec507800b1435135e30583e10ced135626b84d517091cee678873c8a2b1934519431d863a1452362ca3b133a286c4ef89f1141e169425e8c7d10c519865fd88d1119e2b7c54e87231a322842314c62d0c11184e01f84e68b47133426581c5170915465f086e08a9f352c1e08406822706ac29c811287bb198c33083c281bb10a430980dc86971eb45d3840485a710146568392851b1e6c5aa4221943228344e4899b144628d428785950332159437c87cf161d068e2888c2881fb35d43848db881571ad40d180fd13ca1c64387871b13fa280c4fc86bd044203f44f2871b13f21c644fe8715140a02ac4ff81a30d6a1bcc02a88e1153a36bc59485930b320d2c4fb4221940615446408561044103f605589ff0346341414686bd0d7e280c4df8709140a03f416986e30c2a072c4d4428d8346341435a828d14061c2450280fd0b8d0a360d18d050d6a0a341008b16851b0ce40d186b511a203f456f8a0500521c444fc8cd30ac21594110c9fb035b14ac27040fd998a02ac4ff81a300aa25944978907119e2a7451089fd0e161c5c50180fd13f102ae05589f70e7629fc07884fe8157274c05589f90e362794145870d14061af40148993140a068c68286b500aa080437088cf153a29ac4b1864b100d02ae0d681a31a0a274c35a86f300aa25944978907097a08840558a050e121c543888a0313ca27f4145885711e2181432f860908360804370890b119e03145358b630f8e201c27785a3075102ae11084bd035a20ec0d189d30d6a1bcc02a8965125e241c2d280ab06721c6438789fd14060f7447a889318ca2e7c12486570fda0a3442b8ce71ab227ea146c28d051e1f2c227854e87bb068c68286b51642171a055c5a5044212f427581a313a61ad4379805513ca253c68188f51ab202aa110c6bd0c82280a0d6c1a311e606b435e8a030e1e1c34384899313f2224c50241ad8346341446886b50b8d068e68d81ad0da21c2461f8d75034616f42dd83c3119638540e641a38eca088438486d1187e35d438a83dd0cbe1d846e681a30d8917de595866e8443088436887091aea167e35a8d588443274c0d689bf132228146188db70b3e335c4c9870d13f208844fb84b70a3e17dc4d486b5119629d422d81dd0c5117de0f7803116ad088628880c10bee256a0d6c7651a0a274c3688a431322072c19a8d2d140a167c6db8c310442335c4fc89e513260a2c0d689f70a22030440f85f797d221e20d6c4b70d6a147c0d685f70b72297c0bc85028bef0f0c2da85f6835b016c0d68a950c0106b635b8d2f035917de52f8bd50bed34b636881cb0eca1c2461f8d75096e2ddc0958d0c9a37167c3208c309a1b06ec0f64a4394861b443848d75182b1ad45f6c0af1ac1290e35a8db718621ab6057852f18910d2e22d89fa84ef224c545887883630f641ed8277078505f60178d5501ae2fb40be81b084bb2cfc45e81e3149e0d2c0c282d9085e3052055c9fb16422d9435686a10d3227dc2ce850d0dba1b8427784f305be106c05a86090c1e097452189a919ea36c430a830713a627fc4c882930cc2190c16b83c3008605ec0558533021d290e590869913f627dc2868b650d5a167435084ef0836183c37081e30396290a682c9d31486072c6d84ce78aca1a6456f817284531c44014863d177a08a43194cdf91aa3762461c6b91185324600d801d1a5a249a124c73d04921d02580c3271601323628685e699171c3c6a94c7b93c627546378b9e98eb2c1c5468cf7088217d415b84e898e3144458b4c618a421302627c3db0785234e627875d09461d7a445c05f07c51eae2878ba88e8b143c25e8ba88dcf1d143d5838514ce191c058888b0dce13a23a2c7330f551d0e1928ce68d3f1d1434f87428f570e1438787370c76299c0aa81c90f5521fe2cc88008fdf167443f4581899e16022a0c709175d063e13d88d2804f1e6437440218e0e046c0c7839d0b4e02fc2a087ee80171b2c43c85a51a6500260ae8736800f00240058007004e0084298843c95d316745744c4b8d820b8414181a09893161c2714aa18a562a82619c7b115192a262ec8a11133e143c67e8a8886ab14bc270434f86aa1adc1a74c278b0a31ea60bcc1713e60a2c4f044ff89fe061c24e4bf984fa10025fbc42917f22cec24b8c1297e700c422048bd949e10bc0f188bd17cf071c5c24bd582b606b25e0c14f09c52e6e4b6802913092e2637c8b88972f16742ca8b8993c600a44eb4b7b8a5a170a574c50f15d12cc610c834095132a244cf486f897a21ba544ca031512278257accdf14792ba653881c2951328f452d888316d229c647a884d16ca32441a64a0986ae0d440c08a70932736046df8d889067275c1d189f881b7072406d46078846072c41940db93261ebc3cb87a30eca036c54486430996010c31a815f0162338c447855b0d16142c28d86e70a6a139c67786090ac200fc20d888b05720a4c6378607129d)) (q (ReplayFast.packedGroup 6 0x12440e78871109a23d45c18b6b143201f426489a88923182c3078a930c96106c25d8986876f2dc43b281eb146e04dc1108a0d13de3684380869b07a61e945118a5516d623d44268b651486314216bc53503d628dc26485c30e36025c62583b713b907ae5b880290eca1e6c3c7879913fe174c29e83d305ae0c6c0f543d3946a1b045ae89c885af277450c8a351446159437c82d711ce210c5b0887513910b5e587872713920d6c3a141eb8e2a177414d83d303d60b5c0698d47092231dc30445d38a7a1e3c51a89ef005228643cc8a230aca1d9429286ef05be01da292cb6113910dfe5a382aa851b15846cd41898312373209bc055146604dc51b86cb141a08862638060826f1ce402a8a33044204dc29282b314420dfc5528765144628d42e989c8826f088402a8a3311fe04da110c055146614c4583822114d2386c53f422180aa28cc09b828d13fe00a437480270dde2be43b2878f063608822eac0830b75174e29886ef005228643608c8111ce210c16f8329063227fc4ee837117fd16ee28d82b30dde0ca43de45b39512289a1fec3fd131a26ec17b89d28b6326fc1d189ce8ad727645cb89d480c3018459d45538fe20dc46fd8c1889ff102c201817b16e911563668b0a81271324247407d8a62024c014807d0ab5107e4e386fd139d024e0498257083e1152251c5eb18462f7220fc78f08bd095e663841f145d08ae1ab82570455117e22b838088ab174c5188703143d112e35c8e1c885b1f741ac441f8e0628721fecdbd1bee26fa1c0c70f1aa10dfe159878f0ab10d2e2268d4c85b714b41fe86ec84fb202c07c425393aa12f44eb41c1942612f450f41b993ea26842ea8a0482ef268c4e189c1137626f44c584bd0aa5059e1d6881e829b211406c85b3189d025604a8b8481b32cbc4468af681a31d740c48a7a8047036401140938bb627b43838a1680c314942148167094613fa02cc1ab0f6a102a009ccf319ea07044fb81c113460bfc4c482e705f21afc67a8cf305be015402c8061135a024c4d38003079203444d58d430d6e004a068c9af00aa14340688815136d034625e85950e0e15940a68ba111ce23845b2883715ca2d6c2a4409399e633d41de82df13460bfc4c4829b00b2024c6d48c2d05aa0f0c1ee81e9085a0b6a049c0d105ad01860e0802919e633d402a89a30d7e000c4d383bd05361c6c3e281c1005233d402a89a30d7e000c4d3805906fe2d3202cc1c105be33cc67a89a305fe2624030802900aa1afc2258003134e0a6c6d48c2d178e0b541e180d103d20b6c02c841e80c301544d186bf0896018406b8d43178e1adc4d38013000501860dc89af135a26ac2ca850d00aa268c35f844b04a6227c13e89b7010a000c4d3838100c102163ca87090fa230b4461875c80c326b42ca850d00c20d2c0c681770bce024c04285611a8109f6473889f0aca1be42f38727174206341ad834b134d094e286805516ca2b9405a82d6838301544d186bf04a633d416f8cf305fe09f43d689b70f6a26cc3d089b9002e269c22589890536350c4d581ab06960d6c2b5837f185a2f1c16a80d1038204e422f89b11936238454e8bd90b2611540f48b8488bf16c414d845f1b0916c62d8887a83830d640e082550ea20b6c1e187b9085915ae38d8719135a26c45b98b288697100414d8ca705a909f64c481ab13461afc02a834b0896102402a86bf089609f44728ca70b7626e42b5875c8b77015435f844b002e269c14d8da888970f241de89b9002e269a1a5c989075e14e40d58c0a84a7268c17f898919ea06ac67982df0eca094c4dc87670ede26dc4d982790696112c1e1434b83560f1c322834a84f309e4364444b99ea268c17f89890eca1d9c4db876f13662a54258860084a706ac3b283c90812094c4db877b136609e410a86b7185a0b5c1e180d10b76112a10ac65519620852129c3c90e121f44658875d0b76094c1e149f7935e1df43b88787136e26e44d988158e12197c5514601835614e4300436187360e741af8360867f0e7c43f8d31067d1f362ca89f68323179c0c885e4842b16ec1e141218d3a1a5434b8343068236440908815102e1f2c10a87cc94bf270467f859d0052273a2a9c0c105de2f745f485529487073c5404a218a42009a4fbc78d17510a663bb886c852f0a5c14c8b8492af1a6434b82170c4102960528b84911b16ec446453b864a14ec37748c98e12162a461c4a3091522963d98acc84a31014205825104f922362de83c285470a8c5c241d783ae1f9e2988a9283af22340e389f50992342414289b90c7628f436083690c6a1f9c473884303ae0aaa3f3ca3d0d821c94452897a87f3185c3f38bc302a70a9c4d484c9111a287c16f86f902a614c41fc4153940a0dc431a87f5146e255c3f888ed0fae35141cb8c0502a6089a3f3c719054e185c6fc8319065226844f18a0513ee1f6460382a3170a230c2968b9111921fd45148a3d0fce21ba4fbc1c7111926a638c87d9039921be50f87850a1e21ba250c00d179e3024250867692971e9c546417982f605e416e488b80ba222a48ac8e716421b7a319c66b196d118e319847308c5134e26984d117091e8e27784f50b2a252a1ffcab906a50fe637486ef07f20ffc6024559960e387c4e788ff13c614c437487a7140a1e8c51b8765010631bc575832d134201f451481991426) (ReplayFast.packedGroup 6 0x27d44c989e5087e26f4625809716f61fec4f489e70fa6224a21fc31b07df14b463a43a595220c6e18d89ef13d619041d289f2863727ac1f789f5087e0c6c2b189e90ada13b44f9443f8ade159c4f984ed13d10fbe4f5802913d215944f9878f15190c6e18d89e507de252c4f943ef93d60e962b289e90992158424743a186522c1a18dc7390cf227ac1f385310dd21ef418d898f0742269c47f85d511a627421d0c9eb131e06641f387390cf214c437487bd160e1dd4482892b03de09c40188a6913ce143c2ce86cb1106274418789bd07420e9425281b30bd61a1421f889f0c9627a45b284bd190d0e962988440874309c40cc8775117e23042f787d70bd6237c1a3836f07490c6e58382df07ce1dd439c8df916c20c6c4d389bd153627444c982710d9a0e841f784a70ca6228c2b8c8b311ed0fbe6fc89a704e21c7c3ba890512c224ac2b883f507de177c1b784ed0f9233c452981d517e915c64348865109a2a744388b8303aa15c21d0cbbf10d2213443883a1039e29d44f34907899e0182469c9e71107220c5b5850f0b3a29c244ac1ab06261022300c9f30c0200a449c45718fd222542b848c383c6133416e474d8e9a27d2188c3c90622100a0a6c70902991c161d38c628cf722343af42bb8e122ff457188d3031107c643a81f0811b02346e5423190e6181431041f183e228ec384871104620ce435a8e290576333c5ca8e0f039202a427342bb8576277c0f88a3b0052286c50786b50cf6356451243a985161f2c3e387ed07522cc233dc8e716ca1ad4104870513390aee5078a3303e228ec3848a390e2228b40148a1b04620ce4488894512fa1ad43798e2905762a4c6ac850b0a662e543248e0f144a33b4018847709ce10ec20d867b199e21fe0e480a88cf7165425e88e711d223844758b65115a20dc2f784ef17661794350867b0c410aee0f88a3b0e1228e4118833914920aec16f830b1b46272c5a78d95199d147e35a84290a3e253a317cc490b8702b453341f18d6a07c443d8a0e83e307c451687170e7208c419c86b509d61b2c549850b0a661b1431587f50c5e1ad4549852b0e161adc5ca8b3f0c162aa466681e90b8602c4011c0230246025215dc311149107c639c86b510ea283c0f88d59126907c6519864d0c2e1ce435a86cb17b223d44798b6503e2277c549850b0a66267466184e70576072c0e480b1006202a45828042857722a456f84eb04620ce4488894512fa1bcc667870d14ce286c3e7813d097a02fc277841b05761a644ab8621188e187a15dca4f162907c651986cb17b223cc56f88f5109a08c419c82bb14361c3466786b5152614cc4ce81cb0182059c4da81f1058d0aee15d84eb0e720ce435a853f1526142c29986c4846328cc43a886f13e21c64516871b14361c5451d8a0f0f9a23e42f788f30b4a1c3c51c86f30a1622a456f864d143624444be85330a5626745128ced1902179c20a8ce70e521b0466081990462188243dc519152521d628c886f8d6a2a4a422c5231aa91de615d8aac83431b040d04553854e154a050cb390141181e1418b2482770f4c09d437f8d820dfa251c50f09450cfe3bc833e8023004430348159c0631aa3f3c29f120d1f762648cde8fa32ba44374637826e18da12dc2bb04b5174e2e9888682cf0a2c0b347cd8d962ca23dcc6fb15f510fe264843e8ea31de443f429d853a2e02097c12f1c2d1d0e2698c4c87a713241e944d189a2256a399c6cb173d0e0e14a83828ddb1b0452c40018d7e0002364c029187516be26584e08a0f1b442d744cd956204e214fc4cb053d04e614e8138815302a45c2412982522e12091c123170904be0978b848147028c5c24135826a2e12044c08917090a7e2668b8482730a7c5c2407580ea2e12007c00f02710036006813881c3003407040e3801a038a072c00d01c9109621285270a0d19ae02a8bba842b19c438882148b1302b42c484e88c8b287451385951421174e3b28ae717990fe61fc85d28ba3088c3f341d783d6266a0a9c63b147a2c1c0a981d68b63384c51e44618b6226ea1daca27140606644cf4227824a089a1d9c9391b461ca2047c08f01c907e628787cc821b02b429a810c825b251c2e8400583962552001c00319c61fd2001c0290c7618d409682a5000619144bb4003899204b42308005005218ec31a84bf12f62d3c59c81f913d6191400141f991aa1fd40fc80ad1ae107e601484c9025a11840028b390c762d3c31a84bf12f618043fa813d0c8a369c2ed8b15199a36842898ce1120a258449589bd134e274419d896f11a2233c1bb8adf153a1c8c1da81f9076615b45394645838e04b423088d509921fd4053cb85014e139a002c717000a049c5c245d18ba22e12300ce01173227ca2eeccf51b4625ba2edc98b191e263a230c4c90e2e118466f45d383ae273a096c7f5025a1c5c26488d50aba1184151cc0705430a8415145c3878619ac036452588f22f7a1e9c0ad0afe138a1dbca350df22fbc0148a1883d72dc41db850b03d628d416bc7331a4e299a0f5cdf916e207ac38f88210f7a0edc28583d313fe1d9451b8137044228345b088491392368465782d6892320843de43b78a4a20844ff82a716e21d940f58a37026e088450685351bf21bbc16f831b13ba32bc14183b70922288c2608a3505af334416b88931431124637782df141a))) (q (q (ReplayFast.packedGroup 6 0x2c0c502456987de1536244854d0ab32a3458387bd065210fa2a6c48909222a32276cad10212344205fc0bf0176295a244c4ed1296122411081c0891315642448c25087d122611084888a1333dc53444899452284c6778489160e0b5c19744898dce2d840dc445f85060dfa222c79b151910c64a986da8373268428781b8883f192c20ec60b068f14c454982bd83760a7a145c27107320a2c15e884d10d233ac1a38a2687d30dc41bf43d58b2a1d121dbc2950e2a131c35d438b864237f2198c321160d075e3658705151616b20d0c0b51681005e00b830f1391059e06b86531aae0e2c2da83c2826f1dec64d40eb8f42327c33d40cd851e30fa00bc1f9002e1f4c51182df051e033200bc1f9050a1b04153871f076e27fc0eb82df051e04dc51b80171416068418c884d13ba18dc0b380eb141a1de452e422b8e2a08aa174c6bd0d7e280c0d189be851f1c7c5b687d3121106de1508c2a8347115c0a5c85716b2299a098c29508be215c3208d690f7d018e35f83310551014e35989cb00aa262c4dd89bf05d2268c4ac890112461aac0318053139a2d3c3bf86f9083e234446788db15be20ec54e87d7026227040d189cf08c22a642c68b69170616ac246814b0aee164c4e28ab3016a0b0416286b1051e07543f28a53102e1f243e3811f0ad211142a641a39376268c4df82e913161acc4e586ab00c6014c4e68b4f0efe107c09889c111b61f5c02a81a3137a29145e280b51569068e4df898b0d66272c3558053139a2d3c4dd89a305d2018c3bf841f026227040db88d711760f5405a81a287ab1c545ce89a307aa18c41e18431098e14221eac77f0c96197c1ea41a38e2a26fc4e589cd169e04c44e081b7173a236c3eb88d7117623444548adf0df21dfc02a89591202248c1f489c703460b04162814b0aee1abc0e781d50c220f0c0b2863106962a0a1f4c715173a19a420e8631072e0f0c16281cf0c6506de2c985b7138a15945f241a38852273437c89bf13961dfc5a781a30c12192c32f81b71391068e3bf83e90e4904c64678b6311ae22ec3bf80550a22030425e8de31216068c10485a7091221e44de841b0b2627144e7871502620e5c3af87630f3a192c1eac9c904e206de30a86828263378c06088db0fae234445486f912b22404491881f058a052c2bb86af039e07545a8804f138e20d41a581b70c4d014e03186ab0d66272c4c589bf1376014c4e085110182378c4de8131139e11843b9827682631c3c09889c50f260f54339867504b7223470483c28263270425e80c10a2201544df89a30f16297c57287ab103a158446c8cd5159e18544e440538d66272c4df89a300a6272430a87890262096c6eb8acf11ae22ec3c486151a922f6a12dc7090f2624f42db8aed11321dd455a4131937e1acc4e589bb05d21602029c0630d561acc4e5898b137626fc1748053139e04c42e589bb00aa192c4e287a90c16322c0e7825b1379172e4df87731346144c5c188f5164234ec56740538e122ff432f879115da2b8c2e580530c15018e35586b31396262c4df89bb0e0227043fd87890efe1e2c4e489cd138a018c3b989ce8ff726ec4c586b313961aac38089c110a6236c4d1841f169e131c69d8201159d1c0642988db10a220744df89a30a22068c53185930b4a27344e78bfd139218543c48ace8d57262c4dd89bf138600a44e786ab110612fc4e246ab9386270435989cb137626fc17480290b03273c6a4813193161ce423089bf13761dcc098845d11ea2134590841f0d3a32ac40f80b514fe270220fc98b11c614446ae8dd6826326ec39c8461137e1dcc4c586970d561bd437f8701083e27344e189bd0262233c54e8a6b0d3e207c2c98581138104c609888e28fcf0a0c37a83a3157a1fc23e9c52d004d1e661ad836906a207e23bac25f1ad90f5638a8bc90eb60f5444645838eb6377c44640d18e12160c0688804811b02345d0476197b623bc39945a7897a169c05f84f28e9b0e9c65046918b6a2df2329c5b913050c361868c0c8b7b345439345058f3a1c54208888d0eb514062de817e885f1b2c64e43c78ece14344638a9f162d09363b38c71153e1cca005c64b001505fe1e6859682730c5c09c40d582fe141428080d5093905fe52884d28273035c5278b2d085e04e2045c3c5078e0f0a007c88d0ec100361be8295049a0c241de8aff05aa00341a7825518410036007817f0019003e045817f001d175651f82d48b5716ac1d387408adf300c37443a595a229a4194803083f314c42e883a503f200c418dc6e90d2211020fcc3a5131e07e44de856f13ca0bdc18d85d513d614b40138aeb13ea27cc4238da311ce210c2efc3af0b4117561d285d10062176436d45c184462a4a16dc7a505b515be1d08c3316060e9421fc0310db50e966128df9134e07e44de831b13a22a6c1718a8d10421d9416b89f30c02368c1bf42d7951a14d416b41f996c20fbc583832113ca33dc1d289d103f2036c4f741f9931e27ac18d81f914d2279a0fcc8830e9a12f40fc43a5861e2c1a18dc31b0a5a0e9457c85610ade10fc67489e68adf2bac18d443f86360e9458189f31b4614b453c85c1137a009c4fa843f0ade12fc4f4456f8e66192c30581e90fcd10fe18d8b0313ca10fc4c782f70ac223d442185a0887f0c6c42483a5863615844e883a50eca1e943cc87b313e6) (ReplayFast.packedGroup 6 0x1c3b48685116e2b7c2d68c9512c20d6c40342a58d820bf43bd82978c2a0cec54b8d7884f30bc44ae426183ea25a20dcc985042a25c20c1c511015e25420b5c9370e6624ca009c6bd00260bf446886de826f0a4c685410f852e0c72075c8d50191024e2e8809281a70e44049853101a61224552839481a7024c2988943084a28143208a3d054a2fec57a80eb1342034c4e782f711fe0dc422f89e281d737e404940d3812614c44a18ac915f206e2037c03f00b314ac605401381d616b459583690d821c7c1538339176a0b7c03785cb0eca1d1c58f801301a6267417282fb13be26d413d8059196a12c45a683af04c1034e07585ad050a0da43608b2b176a0ac404b806f0b96004c38f8b1f0e8e1d9416f81ab026e26d408782e313be09e406983c3096214bc3a9849f086d04de38f80eb0b5a172c58f828506d21b0459582b1012e071c14f8d60821f14e4087405984f6022c0c140138e3e2c7c3a3876505be0a9c17e82ff0ece004c61e89a104f604dc0d58059011612c43498cb5007e2c7209bc27b0f6a2252037c0eb0b5a2b7c38f86d300dd03ae2d68adf0e3e18440758c3f00dd03ae2d6813702d61bec1b483390bee0b7c3d08adf0d821c7c153872b01d6158435a86b705a626740d5863f0a5e1d5c2718405015a0e4a169c2df05ca0bec4ef8add136903ae3d080eb062219cc2bc42158e221e843348310826f05ac3088b2b15be1bec1b48137042a19ba13accb1078508563d086c1054e0b7c17e82e705fe004c10a877b0e4e0b4c44683cb04ea10240d589990ce2362a169c56105fe1e8416987110caa18fc6c542d38ac218fc4cc42158f4228ac10a89dc826f05ac3d0861115be0da4360871f054e0ce409b85f705be0bf417382ff136627744cd83c903560b4c202874906ce0e4c44683c3001e058424b85fc8807175c4a2418388061f040c1461182d61e74308888d096e04aa308c16b0d822b7c1b486fb0e5615843ce8cb88bbf25144888a568baf1dfc49743118eba1d6c1e5888c82d716b4595871f0b9631046ba85d7144a1d941b486c10e3e0a9c19c8bb505fa0b9c17f80131bde265c13d83c9062205ac58045d78b5a00a42e585d715be1bec1b486c10aca1caa2ebca1b0efa2852078c0f1031116b62988adf0dd21d94037428f965619bc2d6828f0f6614b4327428f8bae2b7c147806e8baf0e442d6c5d70b5a177c61989fa8bbf2b7c3b5806e8baf1ce456f871f12f601ba2d6cadf0691166e37784e305be324a2c0cadf0b0225f42d68965069226145cd87d30b3625c22d6c58112fa2cac2eb85ad0cdd175e2c0897d12f2172c3c087690b61172e56f806e8b6326143e989708b5b0b7c543458d80ce01ac2ce850d166e231a262c77d098916065958adf00de1d943b3877f0efa1dec4c2896512e225e433782fd05ce0bfc4aa895d12a209ec1e4889488e700a449b4187922a1c8a076c4cd105903865db8a7f030e038203dc07b147a36646178a3b145211cc50f8c8111ce23ac5b28b210bde1604285850d121a053c09f815f01da16422c0ca29146e28ec6178d99147a11cc50f8c8111ce2c8447585ef16ca01ec58b86dd0c2a26e469180ed0086088c17f858102bd03b650f8a3d147601546178a2908f211dc09f8a1319de24343518ae50bce2c5c20d80ed086e160629989a088e701ec51e8d99147630bc51484c9000611cc2ad857b0e46138409f88e70a66284c59089a10ffe36d469144738006192203dcaf5000619242b08af509921384299813f00f611cc23b8581181e15540648ab9093e072c53245818ac22bd451e871b09921384299807b185e28ec5ca858103de21fc2e740c98192122c2aa458193421324270850b00f626e469181cb05fe25cc55c8c570ab915a62638a928a9b215c22b8d348a47148c26986528a7b022c55744b382ba010a257c9630cb501860308429179e134a1b7c4b30881054e30d836f1172210c154409382a6024c2a6431b8c761242049c093139e223c5a64093812630cc502409382a6190451e8a290f0a18d403e831b13c60a0c049431b960e14c44a9831a83830a4c60082968373268450989e3140a28a467781c10fa206e43738a3c884b33f43208d5e87f3066418080f8872b273c1fc86ee82a714dc0a98c75139d054e1c88153091107ae1a883d1079e0f0a081c109088103fe02f805b0bad024e07f856101262bd207fc37105c20dfa038c48903d6107c612853d092203fc0388a0316da16c47058a2f0d9a31d45838c1f139a0cb447d89b70fae2a4c20e84af10be1092038c49101fe12240f5841f184a14f403e876918ea2c1c196856902061a5436089bb137e11844d18c1f1526107425788fb072a1ad435c8cbb123a1f5c1a8807103f115a64ed89fd1162271c1f1c6cd1c21040e583832d097e14f463a848903d61da407f841f184a0f8c4eb89d313761bb44708103153a31ea1f1cc7509121da43668569191e07e454981cd0d6a1ae41ca81bd07c628245d1456998ea122420f89bf15a62a4c20e84af084b07e41ca86b50d7232ec3e2410388522fdc609810301e21092244c56915d612222bbc7b315cd15a62488569139e28f4360857711ce210c2968adb140a0dc42c08a3d0a5a2b6c502837113720bd42ef458196921f844f14491951a12442ac45778a9a2bac2a68a31146e28f42b489cf0dda)) (q (ReplayFast.packedGroup 6 0x2d459d8969014a03644b88951022625940ef81fb130a26044468898806b001c0ed895480670aac00389550092011c0228037006600d40d4896502e218d4320890f13021bdc35e81b906e20bea0d4c275169a01661d781a900b105c64b2877f02e1077e01281cf01ae257402a81df0746371c4344275800e25544b883110c82260435e80a512d22d3412dc5190446057a0efc0d712ba0aac034806707460fd2099c52f0c5d029628682b7063500960128971014a01543078a75083625a428682b71b1e30dc18d4025814a01a40358133004a25e4305864b03be22cc46b41df8556001c4aa86e103b7142c2e04025826600940d6c3dd0c1504ce35e81331301009601a8049006e011c01980450826243c5bb8985014a00943da8965156e06b2012c035009200dc0238033008a001c4aa8413121e2ddc4c286fd096e0294155805500ca019c305864b035a259401281a512a2076c37088cf11b22a74406873d01b203e42c98969016a2aca0edc50b0a2217fc2dc8968835b035c4ae82ab00aa0e8c5258d31183d02960528311130a25c467d81ad16ee25e20d6c77b0f1226044b28709194609d20bec7150f3a1414208866504b504ce00389550b0e14ac079c22309c1009668f802481b3035c4ae82ab00ca019c15840d7855601a4033800512b21afc153896501e6035c37088d911b620343eb8dff07ea0d741cb896105360364003895500ca019c16a82dd062e04ca06cc00703c6255206bc00712aa035c4b4851112a20c5c06c86b9053e076c51f8bb081e705f415389650eca1dcc3bf8789130a26040a6897881b335640be40d78a1605f41538965000a2564155800712aa019403380d712a2131c34886530786077c06c896105360f3c36482dd130a02d43b9828510d2219c4058adf01e6025c18a8981108e15840d6428592b237fc0fd835b1302312438783fe81b305f41538965000a256435f82ab00d2019c1ae82851bfe0fb43b9877f0f120e5c4c2898101b225e2142c28510d2219c4218581055a260404b8c4881af05f41538965055601540038955062e035c56b829d12da134c29188450b2616dc2da898507861dcc37f85f3072e150c525417d854e001c4aa8971063e142c289850d12a225a418b84c702f90c7e15389650f1600144ac86bf0556001c4aa806900ce1b8418d88d911b60adc2f787d712d217b46ff83f503f615841ad835d072e26044b0829b0e1e0d4c67c8ab9098e139a18dc2ab00ce01ac57986e086231e1c3be812c826702d409942b78b2a16745cd42ab8556259417c82b685f7072c4ac42f588ae1cda155c2a705550ade4ac8005800e00120cbc6f500ce01ac2cc8565032e1c9a155c95d05ce0bcc176895912a22594003805712a90a9e00380ed12a90a5e2d18bec84f30ebc1aa424d853634aa0fdc3711bfd001e0fd800703de06fc0e641fb800e07bc0e0412d825a2602052c21504f225e2003c1ef000e0294130897d0c12183c1ee865f0cc606ec4c28d0d03f625a4320829f1ab229bc12641fb81be29f2052c0a512fa0d1c30740a592f2185410a806900ca183c30481cf0c9607ec417846e800f02944bc842912d2001c034806b19860a5c4be841f151a2c1c20e8531091e1d9416f84e90d6a132414f8685056e25b40de88b9116a25644218a9d0b421ccc4c2878f0e9e1e644c04297814a25e4213806900d6185414b882b11721a2410ac77b0f121dbc3c3821513010a5e03480651af207ec16f82f10606073c4ae896501160b5213cc76702e10296052897d04c32a34345841c814b19044c08261169a19044c0842912d2108c20d81ef049a26145cd8b77097a06ec0e680a5053e139427382790a16055448580b5012909363208981049a142c295853312e225442ce8d13060e2ccc638424d969a19044c08a9309920a7c4b681c90376256430582fd0c9609342c689510b1225c213cc2df06060ae41c4896484c31df44b884b70eca1d9c3bf898512ca04ae32f8501025601b210ac965130a23244b841ff8f0a1db42d841b9958a37fa0c1c7770f1a16c2096c64112f1001e31d898103de001c0dc8297054e0bd44be86bd00d201940968215130a060c36e88d7119e22ec3ea8b6304c2106c0e0842912d210bc4b687170d761354155860b039e07a413c81fe855701a4035864b0cba1a1c4bc42619ace182415589788307142c4be81c104c225a40c1851112a20c7c6068b190b0a13a2130c4d10852131c5db851f1ad61272096c971025a144c286826112a104b64b886bd0dba23642f78d8f0bda164c2b0856512da1c5c26483ab02590bd6034806b06420e2c06d88a50dde25e417188a111761a22171c50b12e226146c7859d0a3625a2153c297000e0a9c4be88a505c50a9e30a82a68563030407c42978c76001c0dc898112ca0ac44be86bd06060a5c15342b185620b8e00380db05a71074334831a85630fbc00341b9930206e44b280cd0efe036c4be41b98eca2b344be877d0ece06e2155c64b08dd0a9617e833a800f07bc48e863b13022564360806900ca019c003896506e20bd431a8979019a0a941fb897d10d2219c41588430b5a07dc47e82ab12c2073c4ae82810e32182c1f0860f03d6317c2164007800e0a9e31a8978800f25640f7891d0c762604360806900d60a944be81cd1a2e06fc30583e10c9619a4336862b0126) (ReplayFast.packedGroup 6 0x1542a5881d11b2245c03340a5808e12ec0128945029e0154288854b16c60a7c005894d096a25043c480a4811300944a28047029e01542868061103a236458d806790ae248a023c00b129a00944a280471236019c16f830305f2247c49181e305262a9c55f8d5b038a0f0c69b8dce80cf011c48d80671266002c4a68089004a251402a8279127614343c5855100c1011e005894d005224dc0338933097a02241f38025128a0154182851100ca152c49d881d11b21b843b2804680cf002c4a68089004a2514033893b01aa246c182806481ab14746ab88190029022601289450d7a1afc4a48acb1245019e00580671299002e0128945001601ae0a7887b1265002e012894500d6247c181877300aa006400d800b12761434030859d11122d9440e880f11ea23641fc8801122e2c5c48d892b1246252414d83850619002e0448025128a1dcc00d852b097e24dc06a86ff00150226035891f0a16022432580d595260af43054089804a2514288891b0a161dcc25f8589169a24dc4a086150ec101ae59f864b00d6246c09c81cb1266248c044893b0a5e1702044c025128a1dcc00d850d0fde2c6a035c025128a1dcc02a806b0a2202945b1808900c224ea052c025128a233c420809d8396248a044c025128a01ac2758b3f0c961dcc54e84bf02d501ae0128945060a078c1f08933029e097445e830b059a062449185030d7e145c032893a80cf16dc214845b15662ee426980df09350126214852701a9011e2018789129205344a0402580ce24ec0128b63009224cc00d801f011225340148937097a011c27884f90a1e1b3c035891a81132c1c16f8067127600945b18a6b009224cc00e801b003e1b2c2ce806109f2143c358891b058601ae612892680cf2a343b287d3129a009454e8049097e1074325816a804b019c4978b0300ce24bc2228067125e00941988922804b019c4978049126624ec4a6859d003a007c5468c330a6220843d3856f123600944934067901223840248933003a006c00f8067124e1b3c035893b0112246c5b0892305060b841618851109a207447a8a8d013a25342ce8b6b0d5213e204ec0290f1e24dc4a485651509018600d801f09ee2b942ce80608113006400d819905d6143c07c406b8fa614dc260894d129201a463a892280d323841a44067901201244998019003623fc2988c25123e2be448d892300ce24ec28783f880cf2c1c16f883f11c21f4c575894d12920dc442385610b410186239894c8093018415980491292318449d8907126e249c00d87650f1e1e9c4a6892f0dfe019c2cc8455124501264838937124e2b4416f8069124601244a686cd1922212c56f8b2b0a361ba43b2806b125e0cac1d2406b8df22c3c1468d1c809301243cb82b280932b543e9893b12821e040248927120e24dc37c806912460a0c56882df07d224ba034c71f15a20b7c00e801b01b60c9419083231282246c497891f00ce25343e983b7051624aa033cad10646247c06d8941064224bc13882df003a006400d86cd07460b1442787d503ed019600c801b0a261e2c0cc8b270dc1012601487d3126e159449d40478b4a165404987d312750116285856912661434288893b123635642c48223053e2d3448f81c912820a9449140378c221dfc4338ca904c61a4a01ac9390e0e2872019c669083900962878c96802b02742414007800a0054074802c800b00144be800712aa00cc01a8025130207fc2bb8964804b00cc3b28025000a25f400389550c822b9c4bc877712c900d601980250e72001c4aa800512fa25c4212876b06522a3c4c04033804a1ce40038955000a25f401989810dea00d44b486cb008a2564552832317a6036c2858979008e25c417187bd056e00dc44d8397153a1d645ec873d12ba25d432583ad12c218245c5829506fa21f420b80890571011e002897d000e255402289590a6e2a92022c00712aa00144be804512ba2d2429b800512fa001c4aa804512ba2d24285803512d2009401989810dea1ce44b882e3006e22741cb828f16ce2582022c03512d2009439c800712aa00144be806500ce01144b283291bf22c0c37789510a160b8c06082e504fa227a022c025006a25a43658033130200144be800712aa019c1d18045018237e44a84035804a00cc4c0800712aa00144be803512e214845a48aa512ba25646fc8b03098e0ff43f38964808b0b843034035800e2554002897d006a2b644b24035804a00cc4c086f5000e2554002897d00ce00d45a48aa512ba256414183a305c21b040fd837110d2065c2de884312da1584267859a806b001428d897c806700cc01a403780ce01ac15b8b37167900ce012800712aa00144be806900ce0b7c191832d06520c644ac895112ca25741d1828307ea21a4426834d010625a2012c00712aa00144be806700d626145cd87d312e2009401989810f1e1bc43758951063225741598969056e12f42514033806625944c28025000a25f43e9897117361be42b28035000a25f4003895505be0c8c4ac81fb1586315201ac005160e25f2019c985000a25f40038c6912a90096002897d0fa625c40038955004a31a44b24025800a25f40c18785025900160198979042a00940e780d712ba0aac02a800712aa01a4035800512b21afc14181e1006a1b8446b88cf11b2236c45d8a6b101a1f5c34282c30c96)))) (q (q (q (ReplayFast.packedGroup 6 0x13e00280010fd101260008005009d00ee002803a808f00143f14045800a1f2201bc0050fbd00d600080051765007e16c801f05a900960558a00803f0f6c071401d8c82278200dc0350c01006602f83e517f10056299800f815e215c272400b8dea2e22000c025128a002c4978019002a000449382f105e6247c02b891a8003005400c8025128a000448d83070396247a000c0150526003c01289450002252435e800b125e015400d801f03ea14cc0578dab061a24cc1ad8b191ba224dc27484bd0b0a13d449d888115be131200ac019001624bc012894512460bf4173891f01da249a007c01905be002c4978025128a142c00789330a1a144449d891b0356005449182fd05ce247c4938115099a078c51f8d9c802b00944a2800f1266144448d850d1276142c05783af09d1003e00c8025128a003c49d8015124607d448d830705e6247c3f98926801f131c00c8025128a144c48d81f5001e35fc6794019806e006449d8045119e2d8c012894500aa14340304019808a233c5b18a6b11ae1f544688adf004a251400089490d7a002c4978055003a006400d801f0a56011c48f8037152612fc25d829f126e13d40e481bb0df207f40fb86d90a22248c1f0872504c6246c648835b0a79011e29585c0808b00944a2800112921af4023891f009224ec02c89410ef6011437040598a56002c497827b0f6a12dc0c783dd034a01bc62185fe8093011c48f8025128a00044a486bd0efa1b84289800f1235011e0238025128a00044a486bd0c2a250401b8b4d009224ec3be850d0dc101260058059125d011e01289450002252435e800b125e231436f894d0eca1dec3be8941127612dc0954015804a251417e891f0a2e131c005892f004a251417382ff124e059c48d4001802a24ec005892f004a251402a86410c76250449f80010f2a2534023893709922a4c01b850b00c22a2c39640478c82250431d893f001624bc0008795129a00944a2801512761e1c02a801f0b322f6447a8b650d4600de012806b128900060128945002a24ec32089410f0e002c4978647174e18ec49f845700aa007400d8ca507021cdc49b892b0d6e1c244a6859917b223d442682c7124e20b400081a312450056005892f0b3e162a007c025128a143401b400b804a251402a801b07ce002c49382ed001e00546488bc5124624ac02381311291011e012894500aa002c49382ed002a3244491800f1276007400d82c30d3a019448d80af0cd60e8c4a68029126e1e2c0248d11126500560128945001e24ec3c5800b124e213c42987d511b6011c4a0864112921af4033400f8016249c1f38025128a00544a486bd0806003c42988db00cf0114531400f802a25240078941004a2514005892705da015400e801b0cd62f141d1892b02fa2532007c02507ce100c4a286bd001e002c49382ed06762a5c0234015804a2514005892705da015400e801b00d2213c3ea8015008f003c01289450016249c176801d003218545f140158c822502007c025128a002c49382ed07ce247c007891b002a25240238065127601cc42988db00ce1d943b98789129a25040be82ba80e700944a2800b124e0bb448f800f1236011c032893b002a252402a801d003601a6648866b178a248c1d1892b129a0e140394067802a252401289450016249c176891f001e246c02380651276161c370850b0a222f040338932808f247c01289450d7e027200ac025128a002c49382ed123e003c48d83e70806005401289450036007c25d814f0a22242a00ac025128a002c49382ed001e246c35e806512760f9c2018015008e214c46d86e118e2142c49984e300cf038421484d10e85011e01289450016249c1768055003a006c33582c3178a0e8c140892b1856253200ac025128a002c49382ed001e246c35e8065075e24ea007c025128a002c49382ed07ce003c4918015129a00a449b80471292100c03382971275019e01b8049804a251400d801f0a1a12f44854047802a25340148937001e248c1118025128a002c49382ed00aa007400d801f0d5a07d449d89330f1614343518889103a214c46c82c30d3a1b8200ac00f124602bc0058927004a251402a801d00360e8c3358851109a207447a801512762e0c49b8047129207d404c89330a160182023c015127600944a2800b124e007400d83a30cd6213447a81c3006f01244994015801e0a5c491400f8446011c4a0800f129a01240058927074600944a2877300aa0bb4648885311b6213447a8a6b12662c6c449893b00d224dc4a487a91759003e1118047128200944a280550016249c1768c9110a2207400f8029126e197c5bb81e100ce142c00a89330d4624ec099817d0f3a003c25b894912560e5c01b4067804a251402a800b124e0bb4648885311b61afc3708a630f162524099893a808f00944a280550016249c1768c9110a6236c35f87890b8d002e0128945008e002c18182f9123e168c491400b81aa011c14f81e9004a25140a7800b129a0f9c00e801900ce144448d8b771282022448f86150c162f8c325882b11722f6a044c02f062e09fa033c0d5011224ec023829f03d200944a2814f0d6a12ec005894d0036007c033890b123e2524052879301a2246c15a8673157e0f0a06ac0891276011c35a800b129a00944a287650f12160c32f894080cf00944a284bb029e) (ReplayFast.packedGroup 6 0x52e1d782d31985047629888f081670f64627402d805a1b445a78139005a1b445a788f1005a1af4513811d0da22d3c059853f0a1614642998a110c8a052c0b181cb136e05a41da816b0c2a215c51a816f89ce02c45a6416b8062370c46788d916c617bc35185eb0836129421d41698d7a26dc3688b4f05261a541848ce50fea2d345178a350c2a370c4678a9d16c61cb457281a11b31058e35e899f14221b445a7869d0d2a278465e82f30182222440e880f10a6236416186e310ae139c04b80f703e61c4a0a5c0b30a7e00b435e85190c8a2844299850b144e04743688b4f0886158423c84df09b200fc2c8813d02aa058c0e5813719c2052a0b1c6bd133e289c3688b4f0d2a280c1da83d5191a278444f829316ca1a8c57281c901d3106c05a80e882971af4016899f14221b445a780b30d7e1a7434d86950d2e072c4db813713c232f4060888111122d9440e883b101e214c44f88d90a920b0412282c30bca1b8c0b781f308fa03dc02c80790485047635e802d0da22d3c059853f0daa052c0b184e709ca158423c803f0a3214ac2998887163e35d432285910c6a072c0aa8a2f136e2b1c227844d13e604dc35e899f1422244c34e869b0d2a1a5c4f08cbd0182220444488391076214c2a482c102270b0c08d811d067a074c089416390ae2d3a0a5cb4f01622d34443813990ae3562074cb09012900b605986bf0da200b40d189c50b0e2a8429586b5029e088c27486410b16268c31d8623139231b44df8d251a761d844e74067907220ec45481170c4100b6016850d029e142c22b84e0805b1afc01681a31382299c2c7813e805b068c221869b0166165434a802d16ca13bc20d8b0916421afc53386470c8227243c380e9174e019a074c6bf0c8227243c3863b138e299c2c7813d0c8e2404221869b0166165434a802d16ca13bc20d8b09081e12142798b210bb21b4434c869701d2273c63687cd11e620e441d88a90c42084c08b89bd0e1e0e0415083510f7e0d5c1de897f137613a406085331315045e223869b12ae00d42a280c281d31afc2c787090e6e1e54033c58f00ce34ec30789a303ba258c0a640678da22b3c3718a4f166900b605985950d7e1a5447a802d05d2068c533863b0c82163c1c689c713921e1c5ec8d29139d00b60168beb005a019c2b086bf0f160f9c47a80b30b2a13ac34a8a6702ba0e1c08b80e8805b02cc033856708da15843c588f5113e165427586bf0c76299c320814b138e272422687cd139e045c056898b033200b42f540e99582273a016c63b0f1623d443488590b2a13ac35f869b0d2a299c320814b1202271c4e487cd139e045c0a880ad13160c1401689bb162626f40b4816701d220741fa88d90271045e1f386bf0da2139c0a684e90d720a7c299833700a607a400f40678f16227c44880b30b2a1afc34d86970a92179c08b818d0332019c4c584570c8e0e3c53380b102c5019e3c5859511221a6c34b8549022e0f9c47a88ab0d7e1a7434c86950a9a24040b5835b14ce18ec39a8731070e271c4de8ac1006a019c4e78621072e192c3ae416b913e1e2c2f3818d08ae299c037c0ad02c500b60cc869d0d2a0bb4060820911122074407885311b203e403782c31a021f6c0f9802c82d32244434819901720fc41fb839d01ad059e2d383050332035c1fa80e907ed04e634e86970cfe035c371839d02360fac1a140c38d3a1a5c01b8069068a086410d804f0186018209ac3430682151401a40b3826a1afc05981a3138502ce22184c90e1a15f42ae80b314cd04d635e8a1d097e110c09a86bd000628bc3688029169e04e40b38dac82731b440148d99162223540018b4f0d2e117447a8b650272059e6718b4c82731b4401486bd09922d3c34d869509c234d409f850b09ce284452d84ef03960724324841b006211c40544135826a1b445a781390da200a46cc86970d7a000c5178b4f19c62d346d68a3512be23d45b2839709921a6c34a8d7b1afa19242bd87dd09c2059c2858abb016a13ec31241358da22d3c67185930da200a46cc84c90d7a2d3c5a6813502cf0e5c014871b1af635f41848abb14da155c2b9803f0f6e1492099c41f0265053611184e682730a54264871b0d7504d646a855482671454516412f8fb20a8c09741318e36135409a855c811b289450789350b2a00a450d406b8bb233b433c81f112221bcc01b804f043204c445b868300d608ec4da808d0396272a098c8a915be33b439186990c4104b650d86f3115220e42ec867903e2244435b870f0e122e3c4f88a3b025a129c2548a670c4204f435086af0c0618140958c8304da09bc11989b514020d044168d8282570274095412d8bb22e3c3848a3b0e1e1bcc33c81f10d0222dc45a88a9153a1884350873a825700dc03480610d3e0a444798839068900065078911133a24b400087ce8243055c056833304a102fe67989b51bd6277a002c0050bbd00060008005017d044e0008005075103b60028001069503a6000836081bf00040c840d98002001409040d78002001413440d5800a0dea068c001000a17a2055c00109550296002800107710276000800502d10266000800512310226000800518cd01ce00084c280df0014000863880d700041334069800a00044124067800a000469c406580021f2a030c0010f850166000800514a5015e00080050fd9)) (q (ReplayFast.packedGroup 6 0x286c50789b50c16192c01084e90a6614ac4ce8a250d4e08245ed88bb1109008609e8457005a244400a809712fe12cc056873706ae26743b289f10042087c0a980ec808b011c5a784430d762e54022400180020196263887a808b299c22b81bf014d0006032802d008e01145a7858b175e1a5c32d8a670c76115c50d838d145a139c274844f089a1cdc14f87650f2a06d40dd85330c1612843258237000101960168047008a2d3c2c5808d141e2ebc519891108861a6434b8a670c8e18ec22b897f027a02b41c68a2d1b9224b439b89f10fba1d943ca8a1b1476113c22681330f9a1f3c03388f2808b2d3c4ef80650b1602345d78a6708ae02b41c680450e6d01964ef8b4f0b1602345d78a6708ae0e3427487370a6601163ca8044808f072c0e088570d7501165128a33141e28ec34d899d125a2f745b288f50e5a10e200fc1cb169d005600a8a67008a007c397873501a2071c0df81bb037a011c6a78357024a0f846e64047805a005431d8641018e299c2c78047147604cc022813f141e06d400f872f0e6a1d94516813d01a2272c48884430d321a5c4f887dd1436113c22684470e66027c47987ad115218844ab8219000203b40d3853302ca04ea023c02d018e01140e389b5037a06ec0df80150c8228cc533801f0e5e1cd43b2863b145a04f406889cb122200a43ca8a1b1402182c30782710c961d3c139835102ca27c41ae821f00c9011600a801f0e6a299c2c7802d018e18ec221829f008a011c4f880cf04562e541504047805a031c00f8015008a1e5450087650c8228cc06889cb0d2a0d74023864b0cfa182c0e7806f13be0e6446e406f967e0732023c02d018e03444e5801f002a01143ca8a0106ba18ec51680291436111c2268a670c8228cc09e8911008e0e741cd80d700cb03b44ab8217046a22ba023c02d018e03444e5801f002a01143ca8a0106ba18ec516869d0d321a5c02386210bc20d02023c02d018e005431d8a2d008a00a450d8447003e1e545008a6700ca03444e589110d2e085c10d8047013a37a2022c02d018e0a7c51d8045018e0054320801f15421efa022c02d002a18ec3208133053e007c39787350eca031c5198a2d14ce163c06889cb08861a6434a86970f5a28940228bd911ea23cc47c884d115217bc3108213010227c40678ae1069e0d5c4ef839707f60efc150806f161226742158876819f0a7c0a884e6810300b406380150c7628b434b86990c42299c032801f0e5e1d942c784430672255c023846d088e11ac50d85e50a163882032ca2d081a113c2578a1a808f0054533813d005a031c48880470c7628b410d821906720a7c00f872f0b1e110c34e869b00ca1f742738a1b012e02b4076809d010202dc4ce409f940228b4488869514763494099886d1aca23cc04e88a912ad007e01680c7002a299c2c78641003e057439b86b50e1207c455080ce803f0054533858f005a031c31d8a2d194a286c223838113e2190432380d10d3613a427386b50d720a7c2638737038e06ec1ad8ba70a5614cc04f8823066e007c51d40d183460052063c015018e14c4546822316dd031e00a8aeb0c82031c21f40cd88ae13a2063c2d70029031627686da813f00b44ce8a01073e1ce450789110d3a1a6c34a8697144a36e4046892d03322cf40eb88f511e623e45b288390bde13bc1a185e7081e15140a280d8808b28942c98599171e2f5c50d4015805a011400a810316a623c42958857013e02c45a68c4103e2293204fc02d008a040c5a988f10a6626742958519011a283c2858857002a139c0e488d500eb15840168a2516a60a4c221869b0d2a00fc23c81370b2228046b781550332179c44f8b6509de03a42794015820601145a9801500e9001634e8695057e0b040e981d5018a031c0024075805a01144ef810316a61b044ce80cd136a0bbc016891108861a7434d869511e2146429588570a16283c512808d01822f74444880f10a6207c161824503a607cc6c380f901ee2e540ca80970392139c03a88d5013e286c3fc804f08920182066c103008a072c5a9404582e2072c0818171074203342988df90d82262c4df8391138a06643c28679120207bc34e86950d2e1bbc5a48c5b05be26ec23080d3110627040b4884d195602d4453859316d223e447d85ef0fae0fd41f8823906e60dd43908cc908d611f402280d082d31e1434a869710d223d41fa83f10e9a1cfc246823d06e6012441e819c819b05c46fc81030d82262c1d089bf019a05a43e9852d01262d244dd846102fa27041d784c71be505f601684430d3a1a5434b834d109a23d45b488930e7e164c4e18133099215cc38b855482d3033436089bf138a05f44e78029138615940c18df9027e096c23c8168830737e44c589c107aa23fc4dd417d938a37e44c589bf0e7216ec3de89c11a0e2ba44dd41718a62040c36086e90dde1d940b887d3160629e404988f1097e268c4e489bf138609c42b4841d1382192c0a5873309d223dc45d8685094a1104084803082e31bbc130816b8db600c40a5810909d105a62ac80290b21040e0168a390206047601685d11471040e29882610dde26dc08e81cd123a052c27481630c92383423b81030841058e54984c9143a107432586b90d6a08845088a350dd21d944e687f50cd20e54169815d02a21ccc581835711f6280c6bd8da513e5) (ReplayFast.packedGroup 6 0x35843638a2514021d444798adf00c1005635a8aa0801b10842734005809e000435a8201005a03140008617000a19e400a813314761c544f8800d147200a46768b4f144a2e3435b8697003e267401b88e10f721ca4500835b161900de01b802d018a000430b80050cf200540998a3b0e2a27c40068a39005233b450d8651007602345128a0f12221a6c34a869716c620dc5728549017205b40764037805a03140068b4f039626d40008617000a19e400a813314761c544f88a39005233b430e8a25171a1a5c1b5826d0e521fdc474401f805a03140008617000a19e400a813314761c544f8800d147200a46768a1b0ca2121c5128b8d0076023450789110d361a5434b8035003e0dac39488e711c223ac5b288550bde169c10480370bce066405240358172204420a401f81da037c61185a6802b001401680c5001a28e45a78001144a2e3401d808d12221adc34d86990d2e00540148715143633b44f8844d088e0224470889b0f721ca4500835b06da0dac586806b133a24b402580de802b001401680c5001a2d3c0008a250076023450789110d321a5c51d872d11ea23cc5b288a90c42005438d8dd113e22674496821b008d0056002802d018a003451c8001144a2e3400a803b141e28ec39688f711761a0423588cd0d2e1a6447988a90c4208bc41d8adf0d822d3c046861712221a6c50d871d19da0ce439485490286072c06a87611369003600280c5000200b45128b8d007602345078911002a1a6c386870f0e12286c4f88a3b089a113c223864d0f9a23cc47b8839107622a409688bb0172255c01a8069022e1a042f18276800b000443a802d018a00344f88a0f003e2804519891100021adc35a869d0d361a5434b86410c8628e45a78a93169a1b1c2cf831d0a163394671899d19da023403a89b505be286c4ef844d089e03045ee8881111220e441d88530a92044c002400d818a00b4507801f140228cc30b80010d6a1c3c38a871b169e28ec50d8dab001a0df44ce89df0182167c5a68a6f125a0724058827709ce0e5c0aa809984b20d3a00fc02d018a28cc1f3801f13e200ec50780c500021c3c5a7871b0d6e1ad4321859f15262d3464280750a66072c0588d76807721d4000401f805a03145198001003e0e641cf8a3b0b3e00b4062802900021c244ef803b00eb00b40628a1b144a16545a78a3900021ad45498b4d0a1614cc0e480b1133a01d4273403b805a03140008875141d007e01680c50002007c51d80290e12286c51c8363006e209c476803b00c203140008709182a2d3a030c3e701fa33b43dc403b805a031400f8a3b00762672027c59f000100ee062802d00021c2451c8b4f0052286c1b180371072219c027803b1449013e4b38301039626d201dc0c500021c2409c8b4e803f00b40628a3300021ad400f803b0e1a15cc0b78b4e80771ce419c802d018a28cc30b80010c821c7201bc02d018a244434e869706860d0408c811b0432085c076401f807600b40628037003e26d201dc02d018a000451287390672185c488869b0d2a286c38e84470b321d4438f88f3107220ec05c804f06be0d7401d86c2809f00b406289110d3a1a6c34b8134803f0314000870d003d00de06283e7000203f4016803714361c3451c8363009e1a7434a869710ce219441c8a9d0682187439f404f818a00043868b4f005a28e451281491ba2267201bc0c507ce000407e802d144a244434e869b0d2a1a5c226844f088e16643a888f311f620e441d87d7017201844ce80b7018600dc10b835f068100de01b804f0132086412581d10255030e06283e7000203f40168a250d6e1a5c0c9811b07ea0fcc62e82df06b630344e540b78d36166434a875111e620ec05c883911f6111c227844d005a031448880010d6a1a5c132826b01da064c08d817518ba152406189cb0ac2125450740618d3603140168a250b321a543a888f3107602e447d87d71072111c22783e7000203f4488869d0d2e0cfc0cc893104d603b401b811b02ea0d1405b821b00c10316000853110dd029e4ca8595132d027e2c9855719dd027634e8695069a2fc414c408593c21b044dd40838106190457586db018a00c2040c79514ce163c5c9406f974e1cda033c10f02220c72032c6b90f2a0f2432a808509fa3162023c69b0d2a13cc27780bb10e500865b687d317990006023802100020054037809f0fa62c0c032852d14f22db405386c114220474501809d0a5a29e403387d3012612fc20e80810c961d82053c021000201bc04f852d14f2019c3e98b0316da01940498015138226fc25f841d0b82020432587610139027e51386c11389020650e86c1138501be0008261004202042ec800100de047436089c300521242040c5d900020204010800104c2176408e85d30d8215940328183074226fa04ec9b70d82268a040c26100df14c40b58b0680cf28d436089c8804300040d184570042123c14f81c7160e0b5c022c94b065d00865758641184a0084225843e8043115c24740018886011c5a7804500022e540774001808a00b40238b4f0c8228cc31d8a2d08ae191c53380011402272c35c829f0992131c0e381e9037a286c507860b136a192c23d802109d214cc19b85d4808b00b40238b4f0c8228cc31d8a2d08ae191c53380011402272c00a89df1482011435c829f0992131c0e381bb037a))) (q (q (ReplayFast.packedGroup 6 0x1a8c22989db0e061ce448180090f2a274c41888e303322f9446c88db0ace158c2f787d708fe17ac06b816707ea01243288241046203ea024c0490775002600589df0052275c5b186a308361c240d18cc314ce183c68b80090299007600e806b13b2275400589df0052275c5b186a3083620dc2b5825300b22634381856517ca151c4e984430f3e012c3ff8841134a26ec13d80670cbe3262035c00b13be1af435f89e100fe26ea030c00b13be1af44e9877f11c501664ec800b13be1e2c6f7878713a615044ee404b91a22b7c640403b8016277c35e801f13c1009e299852b13b2263401d89a50e2200a44eb850b0016277c33480dd13aa1824013860b0836108c3b281dd0d46207446c88411c5626ea01dc6350052275c4ee800b13be18540f7850b0a6614ac28c8ce113b215ac3c386e311a2233c56f8b630016277c31d89e1197a3202013c7110075002e0138b030015009e0138679009501160228b06801714b400585d100c22c1a025c5d1001610fa013c26113b9002e29a86ef065614d437482d7001600a46fa87bd0a6a0f4c5a6400b85ae14d4025800b004e01c42c487f480170c944dd832b13a60b5c4f0800b0096275c1b880850a6a1ba43b282df13b2159439388e71086052c2d0404b8c82278429a89d70016240c6878b5f0dd2316c4e982df064a1d943d789e3137602144ec85290aca016447388e110862a7441b837106fe01dc15486b10d4a0a1c2a4854718220504243804a80bf28e44f0881b133d00e632f860b028e07b401c859680af1af43b886fd1b6a0bfc46888d912de0f1c56f83790bde0ddc32c86570c9a01ac055404b908e238441b86f50e820e9c12483710096015c40980730a92017c0658289023d01ae2b6817280d31b3c3d1405f80f2050408f4059937631544e9404b8b56092402c402f809600bc2988261160e170401e8491136e31d41d7891d065e13a40b18070809700bc583831912a60c3c4db853104c212441b783af123a19240b184e8807b2c0c20c8490805f00f46128df9005e011e01486690e22182c30484270846118c12a8458805f2a343cb87d3005d00f6546879b183a1f4c51380290066267c1da803d008e191450884bd1c3e14c40188af913c2186425140478a122b4201ecb070a622a343cd803d0b820cba01ecb07151a1e5c3e98430805f2c1c36d85310062042470784e8805724840314015801e161c01587650be2005439b402b8be2003c2c3850b005600bc0a7851114ce02b40798988805f2a84007402b801e188c2c3805515421ad435c814f053e215c0158511037a299c0568151131626841ab803d131d003e28586d1125a003c009c5c30199003e36887fd0a1a011c01781ef0e96003c49482fd0d7e24b42858cdb110e004c36f89eb11a22b7c025805f0506276403484dd152501a62d784e101461ad42af87f10e4a27ec1ad8313077a3224126405f8d7e012c04b86df11a22cac66c404b8abe13a42b08186808f011c265850b02be2d32023c02f0da2003c49487fd0a1a24b428580470096336c02f8b4d0abe00fc2b082fd0d7e02b40aa806913d60da405e872a80d307bc15084e50d6a24741ab405f8da2011c01f800f12521ff4286850b05020a0c5e889d9169a05540af86b5053e07a41f08dc506a5012e2c78b42808f011c368892d015a2d32023c50b09d100be3fe850d0a1626bc07986d1001e24a43fe850d125a00bc18b89d905060c9c4fd82df0ac2235422b8a1519b635d411283e8805f1b44496802f0a16011c02184750881011e056815b0229003e368892d0a16003a019ca8d006627e43d987a70f361ec42484033951a1b4402380930fa61e5c01989c316c2012c0188c450925013e220804f08ee1922027c441087a18f4164404b8066072c4e14033808e024c025803300f9012e0238093151a1e3c50e804b13ae0dc436087650fe2239c42187e080972a3402380930f2e28643e98a150f1e28743b28c25132a1fc417b819911ce23b442187d70cde34fc5a581f9132226b2023ca8d0096011c50c80db03b1011e023873907ce2a3433c87bd083e013c0238a1d0e722fec1f38a8d0eca14ec42489c313ae20cc1f1404f809e14b4377804b07ce017c030cc75065d017e027852d0dde012c4d68a8d132a0c040188047143a0c3c4e183710692239c42185a10bea1102027c0470e720f9c54682610f79012e0238a1d1bf2265470f89c305ee23fc4eb82830f05011e0418a07008e37e454687a5142a265444188ff13ad011e54687a50c821b6c16b8030807730e40788b448073017c02d848a806f1c243ca82f4805b30bc2838d3c803f1c2404040018d7e31b44e789c70d7a1b440008cc313861c3404d80388003000434c8697039a038430f89c1115a23dc39940058cea182a000c69d0d2a1a5c0168001018a0014516870b0e221c6438b8a39147627c450d801f14022bc41cf8363006e20044798adf10720d0c2a287b8806f28b438b8a1b0e2228ec2c985a50b7d007e027802d018a00040028a2d0e162d3c0e589b5003e267438b8a1b0e3227c43888a3b0d3a1a545128b1f0b3200dc4ef83ad10c623d44268b650412283c1778450806f03140168001000a28b43858b4f0d6e0c2467287f4803f00b40628001000a28b43858b4f015e1c5c50d871913e21c4451d8a390d6e1ad434a87f50082) (ReplayFast.packedGroup 6 0x6fc48e815709662ae422b81210e5e0d5c00c85cf005a218405f84650192027c0bb86c512d61afc2e2400d800a2a4c2998031002614c46ac800d038207240078cbf0fea002c3db80b109ce00fc0ad81550572025430582cf028e329c2038334802700146ac805103662e52007c1c9000a330c70684e703ca2e54054400d800a2a4c2998d17039a06fc0078cc31c1a0032007c0050c16002e31586ba800b088c42b84c91a2e2474305864b000a003c00d800b019a13a41d7814b198611e42c886690025002e00d800f0446215c68b860b0c96183c20d891d098e132435a84bb0a1614c4295853309b202fc430801d0c8e18ec019800b13be283c50d899d145a008406087030f9d002e35a801b0a6214ac26c822310ae247468b860f0c16003c00e8647006618ec2638861017e14cc285841b099212ec0a78001005e27640058b630f45000600f800080671d9403786a6803f1afc00f80528043283c04689cb133a13bc14180c11112214c40f83971a9e27c45e28a01174e00da00ec4c70a62218405f85330a56142c325841b09921ae435a8b4f110e0074023800904e6095c010835b005e28e467689cb00ee370440389f0805f132425d814f0dc2233c5b184ef09ea03040534021969e132425d8021029e1b844b788cf144e2d8c0344021947233b422f89ca803b221c26384c909762fec435807b0e7a23d45b28b2109de1b84507401b801e001411188571a2e182c32583e1123a131c264829f0d721ad4320865d0c862d341308b771c2a2d3c12b8861002613a4285852b0a6621ac6668b1f002e04941ab835906b6352c1cb85b315de028200bc9f113ea26f44f989ed13ce263c4f5890500ad004e2638861169e1ae435a8561075e00fc0aa886b199a2c7c1ab89f513e62bf44e8400f800a088c42b8d170c160f8448e84c709920a7c35c86b50076004c320865d0c8609845bb8e150d161a343478257183605e400784e908820ebc01f8031199a2c7c0f5831313e2012c4f9400f98362d3c16f852b0a66333458f83370116153c00789f280271ae401d82df000a088c42b8d170c1e106c1f0891d098e132414f86b5002600c400b850b0a6214ac19b808b05ba038c42e805b003618ec03284a080372d3c443801b001e28e45088a1d144e1b845f086a2801f003c67689cb00ee27c200bc0cd09d20ebc02740138d7200ec002822310ae345c305864b07c2247426386b5184a14cc18980cd09d230fc5a78561075e330c01f866903d6306c4bb886b00f6368c60840058446215c68b860b07c21ae426d8013000a005c0568d9d0fea02cc65d40178d72088c42b8d170c16136c00980050076137404b860f08360f8448e84c709920a7c35a84bb0062108455c844102ba0d5c2528df1002e0b6c44b8336802f0b7c3258e0d0cd200f40268093005e008401981f9002e024400e89c1137e1ccc1388570807b0b7c5a783370da6306c4bb8b150116205416e80b5121614442ed89a080272d3434680ad17e5001626d822310ae345c305864b123a131c35c86b5000a004c323804500622ae440180bf10c201241ac858b0c462a6c02980150d7e277c51d8a0f146626744f8809d140100566928097162a0abc00a8a610459001626d80970446215c48e84c709921ae435a8005009e00c40848b5f015a01243fa8054800b136c42b8223000a1f4c01e8b0700b20cbc0848107020204343fa40058446215c68b860b11ca136c04b83e1098e132414f86b90d6a02fc4308049169e00143698bfb00b218f43fa81e7096602b40ab822706662a6c63c8401124a014a02cc4db0446215c68b860b07c2131c264829f0cee383432480ff08420dbc0828c26800b025c48e8d17008e00147068649084211dc220810500aa2234613405584ae2d3c05f888700aa003c4ef8a1b144a272c63f82830dca0aba007c00f0dc225bc468835b15be0d443f54055969e02fc4f08a39139a26dc66d82831556245a024c4db09ba025c11188571a2e182c1f080bf098e132435a80f11b9a097c0bd8049088217e40188013015a2d343fa888704ae19dc1e683d700aa28e450189cd19b627cc1ae806280ab1b5c025c00f0bb901260bd81810eea025c3258861017e247425284770d1a12e425985fb06ae1d943338a9b07be225c5a78c79162a291c10e89b9003a269a013c3e11b9a05ec0c0860b04be0e5c325860f084610a458386bb1ab22a4c379862b0eaa142c29984350cee19043218b4d0d161a3c58f810b0422009c5a7804909ce027c25980a108162b7c01285b30fe2014a024cb4f163e1bcc2b0857f02c213fc33080250b66014c03082830aa5009e0e480a9004d00ee2ea81e303d2345c14f8a4d152614cc0188027016202a453b8042804f184c5bf401d9356268c3658c8e8017233c285800b13be14cc4c688411376007435e81a313c10076467850b0016277c299898d108200ec4dd40098a16002c4ef802913ae009c299852b0a32276402c800911c2233c00e89e10d7a320200ec98d0016277c42089bb00fe277400e803b8dc2072c670401d8016277c42089bb007630d441886e2801315ac02c89d913b6002c4ef8b63003a002435f8cbd034626ea004c9dd0052094c4ea898d13ae276c381800b13be00244f08c7f11ce2c8459188410b9100264ee898d0016277c02a802913ae2d8c57280bb0b4e)) (q (ReplayFast.packedGroup 5 0x62010c0010846004c103860c800f00040e581c70022330c0a68017000e006200bc4cd010d001e0008011198605340e38005000e003e0208e0d12c61c340078b94800f001454985330002072c0088cc3029a2ae404b81ef0a62142c6ac887b00860794533819b072611a44438b4f11862a6c00b80290012007451c89cd1422267c51389f3143a19144908063097a0304414803506ca001a00ec01d11ce1faa00ecb65164200744908a0f14362894104899c803b1b8436b401b880a082c203401790c22d3c38e809f0f6e01ec2ab801701362f2c66e824709ae009410284048033001435d4015963e2d3c2b0857f19de198402f872311ce23844268a9d0e8231ca008c01500022d340068005152614c40e58641169e190c0e385330a16356443d86bb1196006414084cd0022106c21384230866042c047896302460a84075814d0ac2056c00d865f163e1734362818b12421b841cb8660803721845a7850b0c16073c10182050d261d9400e839701e2006c0bf86c50cc2007e49086e080371d942858b350f76006c15f8008803b2184285818b0802164c2e68b3500120074690801b182e314c03b89be80372d3c00d401d8586214440e85ef09ee16a200ac001169a00340028a930a62072c3208b4f0c86071c299850b1ab221ec35b82591196004400a80190846258c0918023029a02544308a9b0ac215fc05a8ccb030a1c7432f860b0012165c0e78d75166a0b0c00dc84b10a62b7c46d83b300bd006600086090c1e1a3465940158d6e1c6c0078b9512c604a404a8185069d00461ee806c801f1264233400d82ba00fc0a64001800a2a4c29985310a16356443d80010c82190c5a68635001a218400781c9037a06ec0df80e506662ddc68f8011002a1c6c0138e150b9a04941a781590315005600a84e7007e08fa00acab909660d5a008cccd163e369c6cb8016801f0034000800510f6356454985310a6607340e08b4d0162139c01f82b9066a00e40aa8ce30c6a190412c80110d76025438e80e707820e0a006c001169a00141d8803b001e003432f80f5039a18245c383c30162108c011400f800218d45a68641000a00ec35d800d039a02c467184e70e3a055412c838305960f440d6400d80022d340028a930a6614c40e481e9174a0cdc3058d1f0786022c0cf868b0d1e2de43098406800300145498533006214c4009800d0c8e18ec533845709ce02c44b184b302ae06fc6b480010076049c25083370e5e093c1e284068003001443d8a930a6221840068a6708ae139c05880bf0c76191c29980310026142c6ac802d001e014c3df8381194a2a6c36280010029003e058833312c6) (q (ReplayFast.packedGroup 4 0x19a40db82290c1100364308bfb0029002e00880090002001c3fa800d0c6a18ec0e58005152614cc298850b1ab221ec00587b7001d00460038635000a2e543168020801f000c5fd8861038e258c0a6815b002a006c15189928017001c31a8005000600040e38cbf0e2219a4314885b00da008409784808013001c0008005099a002c59f40078002071c0e58005152614cc298850b1ab221ec0088cc3029a025c55c80070012258c6c681b703ca299c60d802d0ab6027c03d8b4f001e230c04c835b002628e401589cc80271c944708a9d0e7a04cc490896e801f001454985310002072c0088cc3029a071c004896314ce2d3c00381e5026235640db807b10f614cc55c809f0ab600b460d850b072e1d0447a88f3109a2c8456f800f19762cfc6b98723003e33b2007c00510f62a4c2988007001206dc60d8d5900220004661814d038e258c533807b0ab600b40f2853303962ae404f83970e8223d44268b4f0f6e010c02e8427095a06bc527820f041a35cc4458bab0ae9002600080110846004c103860e800f00040088cc3029a071c0028017001e001c00b80f1072e001454985330002072c0088cc3029a2ae404b85310a16356443d81e514ce155c4438b4f0e3a1d540d8885b00da00241e6801d05a1005e00081cb038e0044661814d002e) (ReplayFast.packedGroup 1 0xa21ec6ac8a930a1614c429980010396071c003863b00061fd4004801112c605340058397001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1679243 : (runProg 6 (evenMask 217) (s1679243,get4 s1679243 0) p1679243).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h100 h106 h114 h115 h123
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u98 := (R u114 (R u106 (R u100 Z1733 100) 106) 114)
  have u36 := (R u100 Z1799 100)
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u116 := (R u115 (R u114 (R u100 Z2676 100) 114) 115)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have u118 := (R (R (R u114 (R (R Z2588 u98 98) u113 113) 114) u116 116) u122 122)
  have u82 := (R (R (R u114 (R (R Z2591 u98 98) u113 113) 114) u116 116) u122 122)
  have u54 := (R u118 Z2753 118)
  have u66 := (R u82 (R u70 (R u65 Z67 65) 70) 82)
  have u18 := (R u82 Z845 82)
  have u86 := (R u118 (R u82 (R u70 Z1102 70) 82) 118)
  have good : Claims4 f s1679243 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3422,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z977 u18 18),Z4099,(R Z977 u18 18),(R Z977 u18 18)⟩,Z1634,Z2487⟩,⟨⟨Z391,Z3718,Z391,Z391⟩,Z1216,(R u7 Z1967 7),(R Z2880 u54 54)⟩,⟨⟨Z556,Z3907,Z556,Z556⟩,Z1392,(R Z2217 u123 123),(R u57 Z3118 57)⟩,⟨⟨(R u71 Z726 71),Z4011,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1511,Z2363,Z3278⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3470,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1041,Z4142,Z1041,Z1041⟩,(R u100 Z1774 100),(R Z2722 u54 54)⟩,⟨⟨Z448,Z3761,Z448,Z448⟩,(R u121 Z1260 121),(R u71 Z2003 71),(R u57 Z2920 57)⟩,⟨⟨(R Z602 u5 5),Z3946,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1414,Z2255,Z3177⟩,⟨⟨Z771,Z4031,Z771,Z771⟩,Z1540,Z2392,Z3300⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3564,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1124 7),(R (R u100 (R Z1851 u98 98) 100) u116 116),(R u118 (R u114 Z2790 114) 118)⟩,⟨⟨Z484,Z3832,Z484,Z484⟩,Z1345,(R u57 Z2080 57),(R u57 Z2953 57)⟩,⟨⟨(R u6 Z638 6),Z3971,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1450,Z2280,Z3234⟩,⟨⟨(R u65 Z830 65),Z4053,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1563,Z2420,Z3316⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3611,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1158,Z1895,(R u115 Z2838 115)⟩,⟨⟨Z521,Z3873,Z521,Z521⟩,Z1376,(R (R u106 (R Z2164 u98 98) 106) u122 122),Z3075⟩,⟨⟨(R u70 Z679 70),Z3987,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1484,Z2329,(R Z3262 u123 123)⟩,⟨⟨(R u115 Z931 115),Z4075,(R u115 Z931 115),(R u115 Z931 115)⟩,Z1583,Z2442,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3432,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z985,Z4124,Z985,Z985⟩,Z1638,(R (R (R u115 (R Z2641 u113 113) 115) u116 116) u123 123)⟩,⟨⟨(R u65 Z403 65),Z3724,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u57 Z1226 57),(R u7 Z1976 7),(R Z2885 u54 54)⟩,⟨⟨Z567,Z3919,Z567,Z567⟩,Z1402,(R Z2222 u123 123),(R u121 Z3132 121)⟩,⟨⟨(R u71 Z732 71),Z4015,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1519,(R u106 Z2368 106),Z3282⟩⟩,⟨⟨⟨Z141,Z3501,Z141,Z141⟩,⟨(R (R Z1051 u69 69) u86 86),Z4146,(R (R Z1051 u69 69) u86 86),(R (R Z1051 u69 69) u86 86)⟩,(R u115 (R u100 Z1780 100) 115),Z2726⟩,⟨⟨(R u106 Z457 106),Z3803,(R u106 Z457 106),(R u106 Z457 106)⟩,(R Z1290 u18 18),Z2025,(R u57 Z2924 57)⟩,⟨⟨Z612,Z3950,Z612,Z612⟩,Z1419,Z2259,(R Z3182 u54 54)⟩,⟨⟨Z781,Z4035,Z781,Z781⟩,Z1545,Z2396,Z3304⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3572,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1130 7),Z1863,(R u118 (R Z2803 u86 86) 118)⟩,⟨⟨Z495,Z3840,Z495,Z495⟩,Z1350,(R u121 (R u106 Z2096 106) 121),(R u57 Z3003 57)⟩,⟨⟨(R u6 Z647 6),Z3975,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1457,Z2299,Z3240⟩,⟨⟨(R u114 (R u82 Z880 82) 114),Z4059,(R u114 (R u82 Z880 82) 114),(R u114 (R u82 Z880 82) 114)⟩,Z1567,Z2425,Z3320⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3616,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1172,Z1905,(R u115 Z2843 115)⟩,⟨⟨Z527,Z3877,Z527,Z527⟩,Z1380,(R (R u106 (R Z2169 u98 98) 106) u122 122),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨(R u7 Z691 7),Z3995,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1488,Z2337,Z3266⟩,⟨⟨(R u115 Z939 115),Z4081,(R u115 Z939 115),(R u115 Z939 115)⟩,Z1589,Z2459,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3441,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1002 u116 116),Z4130,(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R u1 Z1656 1),(R (R (R u115 Z2645 115) u116 116) u123 123)⟩,⟨⟨(R u65 Z411 65),Z3737,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u57 Z1235 57),(R u71 Z1988 71),(R u118 Z2899 118)⟩,⟨⟨Z577,Z3933,Z577,Z577⟩,Z1406,Z2233,(R u121 Z3142 121)⟩,⟨⟨Z746,Z4019,Z746,Z746⟩,(R Z1528 u86 86),Z2379,Z3292⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3517,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u6 Z1065 6),Z4161,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u115 Z1789 115),(R u118 Z2736 118)⟩,⟨⟨(R u106 Z466 106),Z3823,(R u106 Z466 106),(R u106 Z466 106)⟩,(R Z1294 u18 18),Z2045,(R u57 Z2928 57)⟩,⟨⟨Z619,Z3954,Z619,Z619⟩,Z1424,(R u106 (R u100 Z2263 100) 106),(R u118 Z3193 118)⟩,⟨⟨Z789,Z4043,Z789,Z789⟩,Z1550,Z2410,Z3308⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3578,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1144 71),(R Z1875 u5 5),Z2810⟩,⟨⟨Z503,Z3859,Z503,Z503⟩,Z1362,(R u121 Z2104 121),Z3052⟩,⟨⟨(R u70 Z664 70),Z3979,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1476,Z2306,Z3247⟩,⟨⟨Z899,Z4063,Z899,Z899⟩,Z1572,Z2431,Z3331⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3645,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1181,(R u70 Z1935 70),Z2847⟩,⟨⟨Z545,Z3881,Z545,Z545⟩,Z1384,Z2192,(R (R Z3104 u116 116) u122 122)⟩,⟨⟨(R u7 Z701 7),Z3999,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1494,(R Z2354 u42 42),Z3270⟩,⟨⟨Z960,Z4087,Z960,Z960⟩,Z1610,Z2464,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3462,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1019,Z4136,Z1019,Z1019⟩,(R (R Z1687 u98 98) u113 113),Z2712⟩,⟨⟨Z424,Z3756,Z424,Z424⟩,(R u121 Z1252 121),(R u71 Z1997 71),(R u57 Z2916 57)⟩,⟨⟨Z590,Z3942,Z590,Z590⟩,Z1410,(R u106 (R u100 Z2251 100) 106),(R u121 Z3149 121)⟩,⟨⟨Z758,Z4027,Z758,Z758⟩,Z1535,Z2385,Z3296⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3534,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u7 Z1116 7),Z4165,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 (R Z1847 u98 98) 100),(R u118 Z2782 118)⟩,⟨⟨Z477,Z3828,Z477,Z477⟩,(R Z1318 u122 122),Z2061,(R u121 Z2944 121)⟩,⟨⟨(R Z628 u69 69),Z3962,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1428,(R u100 Z2267 100),Z3211⟩,⟨⟨(R Z814 u18 18),Z4047,(R Z814 u18 18),(R Z814 u18 18)⟩,Z1559,Z2415,Z3312⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3593,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1152 71),Z1886,Z2821⟩,⟨⟨Z512,Z3863,Z512,Z512⟩,(R Z1372 u123 123),(R u106 Z2144 106),Z3069⟩,⟨⟨(R u70 Z673 70),Z3983,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1480,Z2325,Z3257⟩,⟨⟨(R Z924 u51 51),Z4069,(R Z924 u51 51),(R Z924 u51 51)⟩,Z1578,Z2435,Z3341⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3689,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1198,(R u118 (R u70 Z1951 70) 118),Z2859⟩,⟨⟨Z552,Z3885,Z552,Z552⟩,Z1388,Z2196,(R u57 Z3111 57)⟩,⟨⟨(R u71 Z717 71),Z4007,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1500,Z2359,Z3274⟩,⟨⟨(R Z973 u18 18),Z4093,(R Z973 u18 18),(R Z973 u18 18)⟩,Z1620,Z2483,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3424,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z978 82),Z4100,(R u82 Z978 82),(R u82 Z978 82)⟩,Z1635,(R u57 Z2505 57)⟩,⟨⟨(R u65 Z396 65),Z3719,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1220 57),(R u7 Z1968 7),(R Z2881 u54 54)⟩,⟨⟨Z561,Z3909,Z561,Z561⟩,Z1393,(R Z2219 u123 123),(R u57 Z3122 57)⟩,⟨⟨(R u71 Z727 71),Z4012,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1513,Z2365,Z3279⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3472,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1043,Z4143,Z1043,Z1043⟩,(R u115 (R u100 Z1775 100) 115),(R Z2723 u54 54)⟩,⟨⟨(R u106 Z451 106),Z3762,(R u106 Z451 106),(R u106 Z451 106)⟩,(R u121 Z1261 121),(R u71 Z2004 71),(R u57 Z2921 57)⟩,⟨⟨Z607,Z3947,Z607,Z607⟩,Z1416,Z2256,(R Z3179 u54 54)⟩,⟨⟨Z772,Z4032,Z772,Z772⟩,Z1541,Z2393,Z3301⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86),Z3566,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86)⟩,(R u7 Z1126 7),Z1852,(R u118 (R u114 Z2791 114) 118)⟩,⟨⟨Z487,Z3833,Z487,Z487⟩,Z1346,(R u57 Z2081 57),(R (R Z2972 u42 42) u50 50)⟩,⟨⟨(R u6 Z641 6),Z3972,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1451,Z2281,Z3235⟩,⟨⟨(R u65 Z832 65),Z4054,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1564,Z2421,Z3317⟩⟩,⟨⟨⟨Z315,Z3613,Z315,Z315⟩,Z1163,(R Z1900 u69 69),(R u115 Z2839 115)⟩,⟨⟨Z522,Z3874,Z522,Z522⟩,Z1377,(R (R u106 Z2166 106) u122 122),Z3077⟩,⟨⟨Z682,Z3988,Z682,Z682⟩,Z1485,Z2331,(R Z3263 u123 123)⟩,⟨⟨(R u115 Z933 115),Z4076,(R u115 Z933 115),(R u115 Z933 115)⟩,Z1585,Z2446,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3434,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z988 82),Z4127,(R u82 Z988 82),(R u82 Z988 82)⟩,Z1639,(R (R (R u115 (R Z2642 u113 113) 115) u116 116) u123 123)⟩,⟨⟨(R u65 Z405 65),Z3727,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1229 57),(R u7 Z1977 7),(R u118 Z2887 118)⟩,⟨⟨Z574,Z3921,Z574,Z574⟩,Z1403,Z2223,(R u121 Z3136 121)⟩,⟨⟨Z735,Z4016,Z735,Z735⟩,Z1520,Z2371,Z3283⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3510,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1053 u69 69) u86 86),Z4158,(R (R Z1053 u69 69) u86 86),(R (R Z1053 u69 69) u86 86)⟩,Z1783,(R u118 Z2728 118)⟩,⟨⟨Z459,Z3805,Z459,Z459⟩,(R Z1291 u18 18),(R Z2034 u36 36),(R u57 Z2925 57)⟩,⟨⟨Z613,Z3951,Z613,Z613⟩,Z1420,(R u106 (R u100 Z2260 100) 106),(R Z3183 u54 54)⟩,⟨⟨Z784,Z4038,Z784,Z784⟩,Z1546,Z2398,Z3305⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3574,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1132,Z1864,Z2806⟩,⟨⟨Z496,Z3849,Z496,Z496⟩,Z1353,(R u121 (R u106 Z2098 106) 121),(R u57 Z3011 57)⟩,⟨⟨(R u6 Z648 6),Z3976,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1460,Z2300,Z3241⟩,⟨⟨(R u114 (R u82 Z886 82) 114),Z4060,(R u114 (R u82 Z886 82) 114),(R u114 (R u82 Z886 82) 114)⟩,Z1569,Z2427,Z3321⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3619,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1174,(R u6 Z1909 6),(R u115 Z2844 115)⟩,⟨⟨Z528,Z3878,Z528,Z528⟩,Z1381,Z2170,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨(R u7 Z694 7),Z3996,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1490,Z2339,Z3267⟩,⟨⟨(R u115 Z942 115),Z4082,(R u115 Z942 115),(R u115 Z942 115)⟩,Z1598,Z2460,Z3384⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3443,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1004,Z4131,Z1004,Z1004⟩,(R u1 Z1659 1),(R (R u115 (R Z2646 u113 113) 115) u123 123)⟩,⟨⟨(R u65 Z412 65),Z3739,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u121 Z1246 121),(R u71 Z1991 71),(R Z2910 u116 116)⟩,⟨⟨Z578,Z3935,Z578,Z578⟩,Z1407,Z2242,(R u121 Z3143 121)⟩,⟨⟨Z749,Z4022,Z749,Z749⟩,(R Z1532 u86 86),Z2382,Z3293⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3519,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u6 Z1071 6),Z4162,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1830 100),(R Z2752 u113 113)⟩,⟨⟨(R Z468 u66 66),Z3824,(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1295 u18 18),(R u100 Z2048 100),(R u57 Z2929 57)⟩,⟨⟨Z622,Z3959,Z622,Z622⟩,Z1425,(R u106 (R u100 Z2264 100) 106),(R u118 Z3198 118)⟩,⟨⟨Z790,Z4044,Z790,Z790⟩,Z1552,Z2411,Z3309⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3579,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1146 71),Z1880,Z2814⟩,⟨⟨Z506,Z3860,Z506,Z506⟩,Z1365,(R u121 Z2106 121),Z3060⟩,⟨⟨(R u70 Z667 70),Z3980,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1477,Z2315,Z3251⟩,⟨⟨Z900,Z4064,Z900,Z900⟩,Z1573,Z2432,Z3333⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3651,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1186,(R u118 (R u70 Z1941 70) 118),(R u115 Z2849 115)⟩,⟨⟨Z548,Z3882,Z548,Z548⟩,Z1385,Z2193,Z3105⟩,⟨⟨(R u7 Z703 7),Z4000,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1496,(R u106 Z2356 106),Z3271⟩,⟨⟨Z961,Z4088,Z961,Z961⟩,Z1611,Z2467,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3465,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1022,Z4137,Z1022,Z1022⟩,Z1746,Z2713⟩,⟨⟨Z433,Z3758,Z433,Z433⟩,(R u121 Z1255 121),(R u71 Z1999 71),(R u57 Z2917 57)⟩,⟨⟨Z596,Z3943,Z596,Z596⟩,Z1411,(R u106 Z2252 106),(R u121 Z3150 121)⟩,⟨⟨Z760,Z4028,Z760,Z760⟩,Z1536,Z2387,Z3297⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3543,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u7 Z1118 7),Z4166,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R u100 (R Z1848 u98 98) 100) u116 116),(R u118 (R u114 Z2784 114) 118)⟩,⟨⟨Z478,Z3829,Z478,Z478⟩,Z1322,Z2064,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123)⟩,⟨⟨(R Z632 u69 69),Z3963,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1430,Z2268,Z3231⟩,⟨⟨(R u82 (R u65 Z821 65) 82),Z4048,(R u82 (R u65 Z821 65) 82),(R u82 (R u65 Z821 65) 82)⟩,Z1560,Z2416,Z3313⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3596,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1153 71),Z1889,(R Z2829 u51 51)⟩,⟨⟨Z513,Z3864,Z513,Z513⟩,(R Z1373 u123 123),(R u106 Z2147 106),Z3072⟩,⟨⟨(R u70 Z674 70),Z3984,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1481,Z2326,(R Z3258 u123 123)⟩,⟨⟨Z926,Z4072,Z926,Z926⟩,Z1579,Z2436,Z3351⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3690,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1207,Z1958,Z2865⟩,⟨⟨Z553,Z3886,Z553,Z553⟩,Z1389,Z2203,(R u57 Z3112 57)⟩,⟨⟨(R u71 Z720 71),Z4008,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1502,(R u106 Z2360 106),Z3275⟩,⟨⟨(R Z974 u18 18),Z4094,(R Z974 u18 18),(R Z974 u18 18)⟩,Z1623,Z2484,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3425,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u82 Z979 82),Z4101,(R u82 Z979 82),(R u82 Z979 82)⟩,Z1636,(R u57 Z2506 57)⟩,⟨⟨(R u65 Z399 65),Z3721,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1223 57),(R u7 Z1971 7),(R Z2883 u54 54)⟩,⟨⟨Z564,Z3911,Z564,Z564⟩,Z1394,(R Z2220 u123 123),(R u57 Z3123 57)⟩,⟨⟨(R u71 Z729 71),Z4013,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1514,(R u106 Z2366 106),Z3280⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3479,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1045,Z4144,Z1045,Z1045⟩,(R u100 Z1777 100),(R Z2724 u54 54)⟩,⟨⟨Z453,Z3763,Z453,Z453⟩,Z1263,Z2011,(R u57 Z2922 57)⟩,⟨⟨Z609,Z3948,Z609,Z609⟩,Z1417,(R u100 Z2257 100),(R Z3180 u54 54)⟩,⟨⟨Z775,Z4033,Z775,Z775⟩,Z1543,Z2394,Z3302⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3569,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1127 7),Z1857,(R u118 Z2793 118)⟩,⟨⟨Z490,Z3835,Z490,Z490⟩,Z1347,(R u57 Z2083 57),(R u57 Z3000 57)⟩,⟨⟨(R u6 Z642 6),Z3973,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1454,Z2285,Z3236⟩,⟨⟨(R u82 Z873 82),Z4055,(R u82 Z873 82),(R u82 Z873 82)⟩,Z1565,Z2422,Z3318⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3614,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1168,(R Z1901 u69 69),Z2840⟩,⟨⟨Z524,Z3875,Z524,Z524⟩,Z1378,(R (R u106 (R Z2167 u98 98) 106) u122 122),Z3078⟩,⟨⟨Z686,Z3989,Z686,Z686⟩,Z1486,Z2332,Z3264⟩,⟨⟨Z935,Z4077,Z935,Z935⟩,Z1586,Z2456,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3437,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z989 82),Z4128,(R u82 Z989 82),(R u82 Z989 82)⟩,Z1640,(R (R u115 (R Z2643 u113 113) 115) u116 116)⟩,⟨⟨(R u65 Z408 65),Z3733,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u57 Z1231 57),(R u7 Z1978 7),(R u118 Z2888 118)⟩,⟨⟨Z575,Z3923,Z575,Z575⟩,Z1404,Z2229,(R u121 Z3137 121)⟩,⟨⟨Z739,Z4017,Z739,Z739⟩,Z1523,(R u106 Z2372 106),Z3284⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3512,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1055 u69 69) u86 86),Z4159,(R (R Z1055 u69 69) u86 86),(R (R Z1055 u69 69) u86 86)⟩,(R u115 Z1784 115),(R u118 Z2729 118)⟩,⟨⟨(R u106 Z460 106),Z3806,(R u106 Z460 106),(R u106 Z460 106)⟩,Z1292,(R u100 Z2038 100),(R u57 Z2926 57)⟩,⟨⟨Z616,Z3952,Z616,Z616⟩,Z1421,(R u106 Z2261 106),(R Z3184 u54 54)⟩,⟨⟨Z786,Z4039,Z786,Z786⟩,Z1547,Z2401,Z3306⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3575,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1139 71),Z1866,Z2808⟩,⟨⟨Z500,Z3854,Z500,Z500⟩,Z1354,(R u121 (R u106 Z2100 106) 121),(R u57 Z3012 57)⟩,⟨⟨(R u6 Z651 6),Z3977,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1471,Z2301,Z3245⟩,⟨⟨(R (R u82 (R Z892 u66 66) 82) u86 86),Z4061,(R (R u82 (R Z892 u66 66) 82) u86 86),(R (R u82 (R Z892 u66 66) 82) u86 86)⟩,Z1570,Z2429,Z3327⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3620,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1176,(R u6 Z1914 6),(R u115 Z2845 115)⟩,⟨⟨Z533,Z3879,Z533,Z533⟩,Z1382,Z2179,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u7 Z697 7),Z3997,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1491,Z2343,Z3268⟩,⟨⟨Z945,Z4085,Z945,Z945⟩,Z1608,Z2461,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3445,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1009,Z4132,Z1009,Z1009⟩,(R u65 Z1679 65),Z2665⟩,⟨⟨Z417,Z3742,Z417,Z417⟩,(R u121 Z1249 121),(R u71 Z1993 71),(R u57 Z2914 57)⟩,⟨⟨Z579,Z3937,Z579,Z579⟩,Z1408,(R (R Z2249 u36 36) u42 42),(R u121 Z3144 121)⟩,⟨⟨Z752,Z4023,Z752,Z752⟩,(R Z1533 u86 86),Z2383,Z3294⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3524,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R (R Z1079 u18 18) u54 54),Z4163,(R (R Z1079 u18 18) u54 54),(R (R Z1079 u18 18) u54 54)⟩,(R u100 Z1834 100),(R u118 (R u114 Z2780 114) 118)⟩,⟨⟨Z474,Z3826,Z474,Z474⟩,(R u82 Z1303 82),(R u100 Z2049 100),(R u121 Z2940 121)⟩,⟨⟨Z625,Z3960,Z625,Z625⟩,Z1426,(R u106 Z2265 106),(R u118 Z3199 118)⟩,⟨⟨Z792,Z4045,Z792,Z792⟩,Z1553,Z2413,Z3310⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3589,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1148 71),Z1883,Z2815⟩,⟨⟨Z507,Z3861,Z507,Z507⟩,(R Z1370 u123 123),(R u121 Z2107 121),Z3065⟩,⟨⟨(R u70 Z668 70),Z3981,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1478,Z2323,Z3252⟩,⟨⟨Z903,Z4067,Z903,Z903⟩,Z1575,Z2433,Z3335⟩⟩,⟨⟨⟨Z368,Z3663,Z368,Z368⟩,Z1194,(R u70 Z1946 70),(R u115 Z2850 115)⟩,⟨⟨Z550,Z3883,Z550,Z550⟩,Z1386,Z2194,(R u57 Z3106 57)⟩,⟨⟨Z709,Z4005,Z709,Z709⟩,Z1497,Z2357,Z3272⟩,⟨⟨Z970,Z4089,Z970,Z970⟩,Z1612,Z2475,Z3401⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3467,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1025 u5 5),Z4138,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1769 u36 36) u51 51),Z2716⟩,⟨⟨(R Z443 u42 42),Z3759,(R Z443 u42 42),(R Z443 u42 42)⟩,(R u121 Z1257 121),(R u71 Z2000 71),(R u57 Z2918 57)⟩,⟨⟨Z599,Z3944,Z599,Z599⟩,Z1412,(R u106 Z2253 106),Z3155⟩,⟨⟨Z761,Z4029,Z761,Z761⟩,Z1537,Z2388,Z3298⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3550,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u7 Z1120 7),Z4167,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R u100 (R Z1849 u98 98) 100) u116 116),(R u118 (R u114 Z2785 114) 118)⟩,⟨⟨Z480,Z3830,Z480,Z480⟩,Z1343,(R u57 Z2076 57),(R u57 Z2947 57)⟩,⟨⟨Z633,Z3964,Z633,Z633⟩,Z1431,(R u100 Z2269 100),Z3232⟩,⟨⟨(R u82 (R u65 Z824 65) 82),Z4049,(R u82 (R u65 Z824 65) 82),(R u82 (R u65 Z824 65) 82)⟩,Z1561,Z2418,Z3314⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3602,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1155 71),Z1890,(R u115 Z2833 115)⟩,⟨⟨Z516,Z3866,Z516,Z516⟩,(R Z1374 u123 123),(R u106 Z2150 106),Z3073⟩,⟨⟨(R u70 Z676 70),Z3985,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1482,Z2327,(R Z3259 u123 123)⟩,⟨⟨(R u115 Z928 115),Z4073,(R u115 Z928 115),(R u115 Z928 115)⟩,Z1581,Z2437,Z3353⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3696,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1212 u86 86),(R u7 Z1962 7),Z2866⟩,⟨⟨Z554,Z3900,Z554,Z554⟩,Z1390,Z2209,(R u57 Z3116 57)⟩,⟨⟨(R u71 Z721 71),Z4009,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1508,(R u106 Z2361 106),Z3276⟩,⟨⟨(R Z975 u18 18),Z4097,(R Z975 u18 18),(R Z975 u18 18)⟩,Z1625,Z2485,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3427,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z980 82),Z4123,(R u82 Z980 82),(R u82 Z980 82)⟩,Z1637,(R u115 Z2639 115)⟩,⟨⟨(R u65 Z402 65),Z3722,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u57 Z1225 57),(R u7 Z1974 7),Z2884⟩,⟨⟨Z565,Z3913,Z565,Z565⟩,Z1395,(R Z2221 u123 123),(R u57 Z3124 57)⟩,⟨⟨(R u71 Z730 71),Z4014,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1517,(R u106 Z2367 106),Z3281⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3483,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1048,Z4145,Z1048,Z1048⟩,(R u115 (R u100 Z1778 100) 115),(R Z2725 u54 54)⟩,⟨⟨(R u106 Z454 106),Z3801,(R u106 Z454 106),(R u106 Z454 106)⟩,Z1269,Z2019,(R u57 Z2923 57)⟩,⟨⟨Z610,Z3949,Z610,Z610⟩,Z1418,(R u100 Z2258 100),Z3181⟩,⟨⟨Z777,Z4034,Z777,Z777⟩,Z1544,Z2395,Z3303⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3570,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1129 7),Z1860,(R u118 (R u114 Z2796 114) 118)⟩,⟨⟨Z493,Z3837,Z493,Z493⟩,Z1348,(R u121 (R u106 Z2093 106) 121),(R u57 Z3002 57)⟩,⟨⟨(R u6 Z644 6),Z3974,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1456,Z2297,Z3239⟩,⟨⟨(R u114 (R u82 Z875 82) 114),Z4058,(R u114 (R u82 Z875 82) 114),(R u114 (R u82 Z875 82) 114)⟩,Z1566,Z2424,Z3319⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3615,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1170,(R Z1902 u69 69),Z2841⟩,⟨⟨Z525,Z3876,Z525,Z525⟩,Z1379,(R (R u106 (R Z2168 u98 98) 106) u122 122),Z3097⟩,⟨⟨(R u7 Z688 7),Z3990,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1487,Z2333,Z3265⟩,⟨⟨(R u115 Z937 115),Z4080,(R u115 Z937 115),(R u115 Z937 115)⟩,Z1587,Z2458,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3439,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z991 82),Z4129,(R u82 Z991 82),(R u82 Z991 82)⟩,(R u1 Z1653 1),(R (R (R u115 (R Z2644 u113 113) 115) u116 116) u123 123)⟩,⟨⟨(R u65 Z409 65),Z3735,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u57 Z1232 57),Z1979,(R u118 Z2889 118)⟩,⟨⟨Z576,Z3929,Z576,Z576⟩,Z1405,Z2230,(R u121 Z3138 121)⟩,⟨⟨Z745,Z4018,Z745,Z745⟩,Z1526,(R u106 Z2374 106),Z3291⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3515,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u6 Z1060 6),Z4160,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u115 Z1786 115),(R u118 Z2734 118)⟩,⟨⟨(R u106 Z463 106),Z3809,(R u106 Z463 106),(R u106 Z463 106)⟩,(R Z1293 u18 18),(R u100 Z2042 100),(R u57 Z2927 57)⟩,⟨⟨Z618,Z3953,Z618,Z618⟩,Z1422,(R u106 Z2262 106),(R u118 Z3186 118)⟩,⟨⟨Z787,Z4040,Z787,Z787⟩,Z1549,Z2409,Z3307⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3577,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1142 71),Z1869,Z2809⟩,⟨⟨Z501,Z3858,Z501,Z501⟩,Z1356,(R u121 Z2102 121),(R u57 Z3015 57)⟩,⟨⟨(R u70 Z661 70),Z3978,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1475,Z2302,Z3246⟩,⟨⟨Z898,Z4062,Z898,Z898⟩,Z1571,Z2430,Z3328⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3644,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1178,(R u6 Z1920 6),Z2846⟩,⟨⟨Z540,Z3880,Z540,Z540⟩,Z1383,Z2191,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨(R u7 Z700 7),Z3998,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1492,Z2345,Z3269⟩,⟨⟨Z951,Z4086,Z951,Z951⟩,Z1609,Z2462,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3446,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1013,Z4135,Z1013,Z1013⟩,(R u65 Z1681 65),Z2700⟩,⟨⟨Z421,Z3749,Z421,Z421⟩,(R u121 Z1251 121),(R u71 Z1994 71),(R u57 Z2915 57)⟩,⟨⟨Z580,Z3940,Z580,Z580⟩,Z1409,(R u106 Z2250 106),(R u121 Z3148 121)⟩,⟨⟨Z755,Z4024,Z755,Z755⟩,Z1534,Z2384,Z3295⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3531,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1110,Z4164,Z1110,Z1110⟩,(R (R u100 (R Z1846 u98 98) 100) u116 116),(R u118 Z2781 118)⟩,⟨⟨Z475,Z3827,Z475,Z475⟩,(R u82 Z1309 82),(R u100 Z2054 100),(R u121 Z2941 121)⟩,⟨⟨(R Z627 u69 69),Z3961,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1427,(R u100 Z2266 100),(R Z3207 u122 122)⟩,⟨⟨(R u1 Z804 1),Z4046,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1555,Z2414,Z3311⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3591,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1150 71),Z1884,Z2820⟩,⟨⟨Z510,Z3862,Z510,Z510⟩,(R Z1371 u123 123),(R u121 Z2109 121),Z3066⟩,⟨⟨(R u70 Z670 70),Z3982,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1479,Z2324,Z3253⟩,⟨⟨(R Z921 u51 51),Z4068,(R Z921 u51 51),(R Z921 u51 51)⟩,Z1576,Z2434,Z3339⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3684,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1196,(R u118 (R u70 Z1947 70) 118),Z2856⟩,⟨⟨Z551,Z3884,Z551,Z551⟩,Z1387,Z2195,(R u57 Z3110 57)⟩,⟨⟨(R u71 Z714 71),Z4006,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1499,Z2358,Z3273⟩,⟨⟨(R Z972 u18 18),Z4092,(R Z972 u18 18),(R Z972 u18 18)⟩,Z1613,Z2482,Z3405⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3469,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1027 u5 5),Z4139,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u100 Z1773 100),(R Z2721 u54 54)⟩,⟨⟨(R Z446 u42 42),Z3760,(R Z446 u42 42),(R Z446 u42 42)⟩,(R u121 Z1258 121),(R u71 Z2002 71),(R u57 Z2919 57)⟩,⟨⟨(R Z601 u5 5),Z3945,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1413,(R u100 Z2254 100),Z3158⟩,⟨⟨Z768,Z4030,Z768,Z768⟩,Z1538,Z2390,Z3299⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3563,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1122 7),(R (R u100 Z1850 100) u116 116),(R u118 Z2787 118)⟩,⟨⟨Z481,Z3831,Z481,Z481⟩,Z1344,(R u57 Z2078 57),(R u57 Z2950 57)⟩,⟨⟨(R u6 Z635 6),Z3969,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1432,Z2276,Z3233⟩,⟨⟨(R u82 (R u65 Z826 65) 82),Z4050,(R u82 (R u65 Z826 65) 82),(R u82 (R u65 Z826 65) 82)⟩,Z1562,Z2419,Z3315⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3606,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1156 71),Z1892,(R u115 Z2837 115)⟩,⟨⟨Z519,Z3868,Z519,Z519⟩,Z1375,(R u106 Z2156 106),Z3074⟩,⟨⟨(R u70 Z677 70),Z3986,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1483,Z2328,(R Z3260 u123 123)⟩,⟨⟨Z929,Z4074,Z929,Z929⟩,Z1582,Z2439,Z3372⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3716,(R u1 Z383 1),(R u1 Z383 1)⟩,(R Z1213 u86 86),(R u7 Z1965 7),Z2878⟩,⟨⟨Z555,Z3905,Z555,Z555⟩,Z1391,Z2214,(R u57 Z3117 57)⟩,⟨⟨(R u71 Z723 71),Z4010,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1510,(R u106 Z2362 106),Z3277⟩,⟨⟨Z976,Z4098,Z976,Z976⟩,Z1626,Z2486,Z3417⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1679243 ok1679243)
