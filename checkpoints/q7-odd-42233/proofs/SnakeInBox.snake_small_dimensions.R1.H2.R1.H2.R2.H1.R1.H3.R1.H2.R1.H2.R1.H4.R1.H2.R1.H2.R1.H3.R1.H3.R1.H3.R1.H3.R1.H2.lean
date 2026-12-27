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
private def s1679241 : Store4 := (node (node (node (node (node (lf 286739) (lf 69823216705591) (lf 3227907) (lf 286739)) (node (lf 86321931657363) (lf 5839151171) (lf 3178845) (lf 86321931657363)) (node (lf 87045020344130017658339344) (lf 69825498701903) (lf 15033491552) (lf 87045020344130017658339344)) (node (lf 11363716799950764785684) (lf 958547) (lf 12080300084) (lf 11363716799950764785684))) (node (node (lf 1122439) (lf 9445602264933595480224) (lf 3260687) (lf 1122439)) (node (lf 1253401) (lf 66526426882073) (lf 3375481) (lf 1253401)) (node (lf 11745435815) (lf 106390194929471083827036192) (lf 12080783412) (lf 11745435815)) (node (lf 66524279136281) (lf 8389615723) (lf 1032246) (lf 66524279136281))) (node (node (lf 647185) (lf 58829979623499) (lf 3195179) (lf 647185)) (node (lf 120407060603027) (lf 122060556427418) (lf 3383707) (lf 120407060603027)) (node (lf 58827831861283) (lf 16040943787) (lf 983057) (lf 58827831861283)) (node (lf 34638710399003) (lf 14093889002893577404478) (lf 138551351017536) (lf 34638710399003))) (node (node (lf 401425) (lf 6376005711) (lf 3375425) (lf 401425)) (node (lf 12684861589) (lf 16980353243) (lf 10201653272) (lf 12684861589)) (node (lf 16040583343) (lf 69826572574767) (lf 10201579544) (lf 16040583343)) (node (lf 68723839311917) (lf 70926889590881) (lf 131956428636256) (lf 68723839311917)))) (node (node (node (lf 1597575) (lf 69823216672799) (lf 3482023) (lf 1597575)) (node (lf 12147957909) (lf 14765719700) (lf 3514795) (lf 12147957909)) (node (lf 123708011454617) (lf 69825364451359) (lf 16107233392) (lf 123708011454617)) (node (lf 11437260579666835947542) (lf 811091) (lf 131953475846196) (lf 11437260579666835947542))) (node (node (lf 9740061023700435124228) (lf 6644359235) (lf 3277077) (lf 9740061023700435124228)) (node (lf 84628054252200188107210760) (lf 15101272217) (lf 3473785) (lf 84628054252200188107210760)) (node (lf 10920940896786848227366) (lf 9445746397716005191840) (lf 12885426193) (lf 10920940896786848227366)) (node (lf 31339638497305) (lf 8523833435) (lf 123157785346106) (lf 31339638497305))) (node (node (lf 1433745) (lf 120410416439491) (lf 3522869) (lf 1433745)) (node (lf 837756402579759250) (lf 53332555817037) (lf 3506559) (lf 837756402579759250)) (node (lf 102266259726498) (lf 2072811) (lf 1032209) (lf 102266259726498)) (node (lf 104466222637226) (lf 2105473) (lf 15704342614) (lf 104466222637226))) (node (node (lf 1450129) (lf 7449862223) (lf 3547567) (lf 1450129)) (node (lf 2080595991) (lf 15101305037) (lf 12080701492) (lf 2080595991)) (node (lf 62126769446953) (lf 16175194287) (lf 105564391079976) (lf 62126769446953)) (node (lf 106115557187741) (lf 70926621089857) (lf 131957099724906) (lf 106115557187741)))) (node (node (node (lf 106663500726406) (lf 105015844126878) (lf 3178765) (lf 106663500726406)) (node (lf 47830836387863) (lf 52232775720983) (lf 3375473) (lf 47830836387863)) (node (lf 1400995) (lf 123160269373646) (lf 16912539772) (lf 1400995)) (node (lf 35737953558581) (lf 8121131061) (lf 12482723894) (lf 35737953558581))) (node (node (lf 368657) (lf 13893165251) (lf 3522841) (lf 368657)) (node (lf 7969822186296669536392) (lf 52233044189211) (lf 3219847) (lf 7969822186296669536392)) (node (lf 11342766217) (lf 7181459491) (lf 14630469649) (lf 11342766217)) (node (lf 66524816023577) (lf 2072701) (lf 138550948364346) (lf 66524816023577))) (node (node (lf 1695879) (lf 1053955576194228418) (lf 3506487) (lf 1695879)) (node (lf 2214830101) (lf 68725718605853) (lf 12080021509) (lf 2214830101)) (node (lf 7449468971) (lf 1974477) (lf 10200989720) (lf 7449468971)) (node (lf 104466155389082) (lf 70927023841345) (lf 1032278) (lf 104466155389082))) (node (node (lf 82814444134824463330082835) (lf 14966972615) (lf 3359063) (lf 82814444134824463330082835)) (node (lf 86441664369572614550798358) (lf 16980353229) (lf 12483354682) (lf 86441664369572614550798358)) (node (lf 3691421747) (lf 13577380161132323209264) (lf 128654135607336) (lf 3691421747)) (node (lf 106115557138589) (lf 141304224555201) (lf 16107110512) (lf 106115557138589)))) (node (node (node (lf 73735) (lf 96718788228421268019740704) (lf 3326221) (lf 73735)) (node (lf 47832447049751) (lf 12617996333166656798742) (lf 3359091) (lf 47832447049751)) (node (lf 1482921) (lf 53332690051153) (lf 10201735192) (lf 1482921)) (node (lf 35737953558553) (lf 13872528070710125199416) (lf 15704342582) (lf 35737953558553))) (node (node (lf 1679517) (lf 13960265864) (lf 3211553) (lf 1679517)) (node (lf 50031738740763) (lf 104576584825607806998102042) (lf 3441021) (lf 50031738740763)) (node (lf 828759099802173576) (lf 61030076801099) (lf 15704342545) (lf 828759099802173576)) (node (lf 106115288604825) (lf 17249050845) (lf 123158187999296) (lf 106115288604825))) (node (node (lf 927837191354318982) (lf 1712333) (lf 3440955) (lf 927837191354318982)) (node (lf 12684861595) (lf 15101305051) (lf 1032197) (lf 12684861595)) (node (lf 11879702695) (lf 1957999) (lf 123155503644696) (lf 11879702695)) (node (lf 33539064504349) (lf 70927023743073) (lf 14630715482) (lf 33539064504349))) (node (node (lf 29138736029715) (lf 12396716465226540220432) (lf 3539287) (lf 29138736029715)) (node (lf 14966579351) (lf 53332690034775) (lf 1106006) (lf 14966579351)) (node (lf 11363464596172608782356) (lf 17248952497) (lf 11275321384) (lf 11363464596172608782356)) (node (lf 1564735) (lf 3162371) (lf 1032312) (lf 1564735))))) (node (node (node (node (lf 9518817198302440767492) (lf 69823216705583) (lf 3326211) (lf 9518817198302440767492)) (node (lf 10537312403) (lf 5839151123) (lf 3375457) (lf 10537312403)) (node (lf 106113677910169) (lf 69825498701855) (lf 15704342535) (lf 106113677910169)) (node (lf 11363716799950966136852) (lf 958515) (lf 119858847760436) (lf 11363716799950966136852))) (node (node (lf 1237127) (lf 9445602264933327044768) (lf 3358995) (lf 1237127)) (node (lf 18143619768341) (lf 66526963769369) (lf 3408249) (lf 18143619768341)) (node (lf 783718705347707014) (lf 106390194929469984315408416) (lf 442385) (lf 783718705347707014)) (node (lf 35737953542185) (lf 8389615707) (lf 105565599039546) (lf 35737953542185))) (node (node (lf 647199) (lf 58829979607107) (lf 3375413) (lf 647199)) (node (lf 120409073885339) (lf 120960977551514) (lf 3408255) (lf 120409073885339)) (node (lf 10994736874783114616866) (lf 15772246187) (lf 1187960) (lf 10994736874783114616866)) (node (lf 94905178124558541550665770) (lf 14093889002893577273406) (lf 12885934144) (lf 94905178124558541550665770))) (node (node (lf 663569) (lf 7449747535) (lf 3408193) (lf 663569)) (node (lf 14832345237) (lf 14832853149) (lf 11274616839) (lf 14832345237)) (node (lf 35737416622121) (lf 69826438324303) (lf 98967321215016) (lf 35737416622121)) (node (lf 68723570810925) (lf 70926889590849) (lf 15033368672) (lf 68723570810925)))) (node (node (node (lf 1335443) (lf 96111964126363120197550110) (lf 3547567) (lf 1335443)) (node (lf 12147990677) (lf 1769620) (lf 3391851) (lf 12147990677)) (node (lf 1335331) (lf 69825364418639) (lf 983047) (lf 1335331)) (node (lf 11437233557518980268054) (lf 679987) (lf 12080578612) (lf 11437233557518980268054))) (node (node (lf 11342651529) (lf 13557612739) (lf 3162391) (lf 11342651529)) (node (lf 84628054252200188107194376) (lf 1777817) (lf 3506553) (lf 84628054252200188107194376)) (node (lf 89464347826477860678582280) (lf 9445746397715736690848) (lf 12886089792) (lf 89464347826477860678582280)) (node (lf 66524279119913) (lf 8523833403) (lf 128655343566906) (lf 66524279119913))) (node (node (lf 1695889) (lf 129206509461699) (lf 3359031) (lf 1695889)) (node (lf 1286173) (lf 68725987057755) (lf 3539327) (lf 1286173)) (node (lf 128654538793122) (lf 1925325) (lf 1187966) (lf 128654538793122)) (node (lf 104466222637210) (lf 70927023841401) (lf 16107044950) (lf 104466222637210))) (node (node (lf 1712273) (lf 14027448523) (lf 3211591) (lf 1712273)) (node (lf 4228112411) (lf 16980386013) (lf 442375) (lf 4228112411)) (node (lf 106114751783081) (lf 16040943823) (lf 11274993704) (lf 106114751783081)) (node (lf 139101174472891) (lf 70926620958785) (lf 15704457322) (lf 139101174472891)))) (node (node (node (lf 73733) (lf 1581121) (lf 3195149) (lf 73733)) (node (lf 47832447000599) (lf 52232641470487) (lf 3441009) (lf 47832447000599)) (node (lf 12148088995) (lf 123160269373598) (lf 1032199) (lf 12148088995)) (node (lf 31339772813353) (lf 8389566517) (lf 12885426230) (lf 31339772813353))) (node (node (lf 630801) (lf 1630403) (lf 3195163) (lf 630801)) (node (lf 7969822190145161576584) (lf 51133398212635) (lf 3375485) (lf 7969822190145161576584)) (node (lf 12416589993) (lf 1958087) (lf 14630920282) (lf 12416589993)) (node (lf 66524279021593) (lf 14020102025499227619420) (lf 12483280954) (lf 66524279021593))) (node (node (lf 1433759) (lf 1053962173398221003) (lf 3522871) (lf 1433759)) (node (lf 6241394717) (lf 68725987057741) (lf 12482723845) (lf 6241394717)) (node (lf 4228243495) (lf 16980517069) (lf 102264782405656) (lf 4228243495)) (node (lf 1548349) (lf 70927023808625) (lf 123159932829786) (lf 1548349))) (node (node (lf 10403094675) (lf 16040845519) (lf 3408215) (lf 10403094675)) (node (lf 14966595743) (lf 16980353181) (lf 12885426183) (lf 14966595743)) (node (lf 3959857203) (lf 13577380161131920359472) (lf 131952670539816) (lf 3959857203)) (node (lf 139101174472861) (lf 141303419248833) (lf 138554572243056) (lf 139101174472861)))) (node (node (node (lf 188423) (lf 96718788228420168508112928) (lf 3162383) (lf 188423)) (node (lf 84023517546408279781031942) (lf 1777753) (lf 3391859) (lf 84023517546408279781031942)) (node (lf 12080971938) (lf 106390194929471084095537232) (lf 11274616849) (lf 12080971938)) (node (lf 66524816023607) (lf 13872528070710125068344) (lf 16107044918) (lf 66524816023607))) (node (node (lf 13691486352) (lf 14497136776) (lf 3244321) (lf 13691486352)) (node (lf 50031738707987) (lf 121510733373595) (lf 3506557) (lf 50031738707987)) (node (lf 1400875) (lf 13355992209000575549514) (lf 15704662122) (lf 1400875)) (node (lf 101716906541208) (lf 140754468700348) (lf 128655746220096) (lf 101716906541208))) (node (node (lf 1187857) (lf 1810637) (lf 3522875) (lf 1187857)) (node (lf 14832345243) (lf 123709890977997) (lf 1187847) (lf 14832345243)) (node (lf 12819226795) (lf 69826572574827) (lf 131951596797976) (lf 12819226795)) (node (lf 68723570860085) (lf 70927023743041) (lf 138553095848026) (lf 68723570860085))) (node (node (lf 29139004497941) (lf 16175079633) (lf 3227993) (lf 29139004497941)) (node (lf 14966841503) (lf 69825498701915) (lf 14630469639) (lf 14966841503)) (node (lf 11363716799950966136882) (lf 1153054011731607728) (lf 12080037940) (lf 11363716799950966136882)) (node (lf 35738356244535) (lf 3187075) (lf 16912466044) (lf 35738356244535))))) (node (node (node (node (lf 1204359) (lf 69823216705567) (lf 3416479) (lf 1204359)) (node (lf 12147925139) (lf 6107586627) (lf 3440993) (lf 12147925139)) (node (lf 123708011454623) (lf 69825364451415) (lf 15704580202) (lf 123708011454623)) (node (lf 103366442524820) (lf 1007699) (lf 123157382692916) (lf 103366442524820))) (node (node (lf 1368199) (lf 9445602263833815416992) (lf 3195157) (lf 1368199)) (node (lf 31338296188951) (lf 1549304248956297240) (lf 3424633) (lf 31338296188951)) (node (lf 1384489) (lf 141302345490653) (lf 1187894) (lf 1384489)) (node (lf 35737953542169) (lf 8389615675) (lf 12482953274) (lf 35737953542169))) (node (node (lf 9961593105864873607174) (lf 120410282221763) (lf 3391797) (lf 9961593105864873607174)) (node (lf 120409073901723) (lf 122060489179290) (lf 3441023) (lf 120409073901723)) (node (lf 129205167055019) (lf 130857655943338) (lf 16912449553) (lf 129205167055019)) (node (lf 94905178124558541550665754) (lf 14093889002892771967038) (lf 14630469718) (lf 94905178124558541550665754))) (node (node (lf 1187977) (lf 5302214727) (lf 3440961) (lf 1187977)) (node (lf 14832607389) (lf 139103053766861) (lf 11275395112) (lf 14832607389)) (node (lf 62125695688745) (lf 69826438324271) (lf 11274731560) (lf 62125695688745)) (node (lf 68723570810909) (lf 70926889525345) (lf 138553498501216) (lf 68723570810909)))) (node (node (node (lf 1597587) (lf 106115691405487) (lf 3383707) (lf 1597587)) (node (lf 810733705035423890) (lf 1802388) (lf 3457387) (lf 810733705035423890)) (node (lf 2886000675) (lf 123710025195727) (lf 1106040) (lf 2886000675)) (node (lf 11437260579666835849238) (lf 13651140117477859147826) (lf 138550545711156) (lf 11437260579666835849238))) (node (node (lf 756688309946753158) (lf 1630279) (lf 3375385) (lf 756688309946753158)) (node (lf 6789122479188201341064) (lf 15101272217) (lf 3539321) (lf 6789122479188201341064)) (node (lf 10920940896786848227336) (lf 9445746396616225063072) (lf 704529) (lf 10920940896786848227336)) (node (lf 66524279119897) (lf 8255266875) (lf 131953878499386) (lf 66524279119897))) (node (node (lf 1302663) (lf 129207314768067) (lf 3424567) (lf 1302663)) (node (lf 2214830107) (lf 53332555816989) (lf 1105925) (lf 2214830107)) (node (lf 128655344099490) (lf 16980467917) (lf 92369177608216) (lf 128655344099490)) (node (lf 855787295844155546) (lf 70927023841393) (lf 983126) (lf 855787295844155546))) (node (node (lf 1543675923) (lf 14966972619) (lf 3342663) (lf 1543675923)) (node (lf 6375596059) (lf 15101304989) (lf 1105974) (lf 6375596059)) (node (lf 132504104607913) (lf 1080995317913600174) (lf 119858042454056) (lf 132504104607913)) (node (lf 103916399665309) (lf 141304224686305) (lf 138554169589866) (lf 103916399665309)))) (node (node (node (lf 172037) (lf 96718788228421268288241712) (lf 3244301) (lf 172037)) (node (lf 47830836371475) (lf 12617996333166656897094) (lf 3457393) (lf 47830836371475)) (node (lf 1384611) (lf 123160269275294) (lf 1106046) (lf 1384611)) (node (lf 31339772813337) (lf 66528306077785) (lf 14630469686) (lf 31339772813337))) (node (node (lf 9887797121271134814212) (lf 1695943) (lf 3490079) (lf 9887797121271134814212)) (node (lf 1269787) (lf 104576584825608357357961290) (lf 3391869) (lf 1269787)) (node (lf 11879653513) (lf 15973531814) (lf 15033171985) (lf 11879653513)) (node (lf 106115288703145) (lf 14020102025499227619388) (lf 12885606464) (lf 106115288703145))) (node (node (lf 1695903) (lf 14027432139) (lf 3359035) (lf 1695903)) (node (lf 6241361941) (lf 68725987057693) (lf 15704342533) (lf 6241361941)) (node (lf 7449600047) (lf 2072781) (lf 105563317338136) (lf 7449600047)) (node (lf 35738222026805) (lf 70927023808609) (lf 128657491050586) (lf 35738222026805))) (node (node (lf 84672462880915) (lf 62128917192783) (lf 3424599) (lf 84672462880915)) (node (lf 14966579355) (lf 9298167940976811278492) (lf 12886007872) (lf 14966579355)) (node (lf 3959873587) (lf 17248952559) (lf 11275272232) (lf 3959873587)) (node (lf 864795044787683484) (lf 141304157569248) (lf 16107159664) (lf 864795044787683484)))) (node (node (node (lf 319495) (lf 7121298999747529801888) (lf 3211535) (lf 319495)) (node (lf 87421443301523) (lf 66526963769431) (lf 3506547) (lf 87421443301523)) (node (lf 1368103) (lf 106390194929471084095537184) (lf 11275477032) (lf 1368103)) (node (lf 31339772715033) (lf 13872528070709319761976) (lf 983094) (lf 31339772715033))) (node (node (lf 253969) (lf 14497218696) (lf 3277089) (lf 253969)) (node (lf 10404368998033204142098) (lf 122060556427466) (lf 3539325) (lf 10404368998033204142098)) (node (lf 58827831877675) (lf 13355992209000575549482) (lf 16107044881) (lf 58827831877675)) (node (lf 105565532782744) (lf 69826438225983) (lf 131954281152576) (lf 105565532782744))) (node (node (lf 139273) (lf 5436465227) (lf 3162431) (lf 139273)) (node (lf 10805813397) (lf 123709890977949) (lf 1105937) (lf 10805813397)) (node (lf 16040452267) (lf 62129856929839) (lf 10201530392) (lf 16040452267)) (node (lf 68723570860077) (lf 70927023611969) (lf 14630764634) (lf 68723570860077))) (node (node (lf 10182728842672787832836) (lf 8855446076609906966672) (lf 3391835) (lf 10182728842672787832836)) (node (lf 53328528793625) (lf 53332690001999) (lf 14630838362) (lf 53328528793625)) (node (lf 93091568025198314593337364) (lf 1007733) (lf 102266661453876) (lf 93091568025198314593337364)) (node (lf 69823350956091) (lf 3195139) (lf 69823350956091) (lf 69823350956091))))) (node (node (node (node (lf 1335431) (lf 69823216672815) (lf 3449251) (lf 1335431)) (node (lf 10537345173) (lf 1802456) (lf 3490145) (lf 10537345173)) (node (lf 123708011454621) (lf 69825364451407) (lf 16107044871) (lf 123708011454621)) (node (lf 11437260579666835947558) (lf 1007667) (lf 128654940913716) (lf 11437260579666835947558))) (node (node (lf 1630343) (lf 5033746499) (lf 3227925) (lf 1630343)) (node (lf 84628054252196339615170568) (lf 1843417) (lf 3449251) (lf 84628054252196339615170568)) (node (lf 57727112241161) (lf 141302345490649) (lf 12482723857) (lf 57727112241161)) (node (lf 66524816023605) (lf 8523833451) (lf 119859250413626) (lf 66524816023605))) (node (node (lf 1302673) (lf 129207314784459) (lf 3424565) (lf 1302673)) (node (lf 120409073868947) (lf 1810525) (lf 3473791) (lf 120409073868947)) (node (lf 129205167022243) (lf 1974507) (lf 16912621692) (lf 129205167022243)) (node (lf 94905178124557991190806554) (lf 14093884496544365527102) (lf 15033172054) (lf 94905178124557991190806554))) (node (node (lf 1319057) (lf 7449731143) (lf 3522881) (lf 1319057)) (node (lf 2214846487) (lf 139103053766813) (lf 12080021511) (lf 2214846487)) (node (lf 62125695672361) (lf 16175194319) (lf 102265856147496) (lf 62125695672361)) (node (lf 106115557187765) (lf 70926621089889) (lf 15033417824) (lf 106115557187765)))) (node (node (node (lf 1597603) (lf 106115691405471) (lf 3227913) (lf 1597603)) (node (lf 1237015) (lf 14765719700) (lf 3285391) (lf 1237015)) (node (lf 1368227) (lf 123710025195679) (lf 16912449543) (lf 1368227)) (node (lf 1515577) (lf 8389599349) (lf 12080627764) (lf 1515577))) (node (node (lf 237585) (lf 1468216364241534982) (lf 3490073) (lf 237585)) (node (lf 7969822190145161576596) (lf 1794139) (lf 3187075) (lf 7969822190145161576596)) (node (lf 12416524455) (lf 7181459523) (lf 1187926) (lf 12416524455)) (node (lf 66524816023593) (lf 8255135803) (lf 12483231802) (lf 66524816023593))) (node (node (lf 1433735) (lf 981897982156300482) (lf 3473719) (lf 1433735)) (node (lf 1946378261) (lf 68725718605901) (lf 1187845) (lf 1946378261)) (node (lf 4094042157) (lf 2072817) (lf 98966247473176) (lf 4094042157)) (node (lf 103366643761306) (lf 70927023841377) (lf 16912449622) (lf 103366643761306))) (node (node (lf 1812111379) (lf 16040714443) (lf 3342673) (lf 1812111379)) (node (lf 4228112407) (lf 139103322218653) (lf 12482723847) (lf 4228112407)) (node (lf 1080961229026295952) (lf 13577380161132323209296) (lf 123156577386536) (lf 1080961229026295952)) (node (lf 139100906021021) (lf 141304224686273) (lf 15704506474) (lf 139100906021021)))) (node (node (node (lf 1105927) (lf 96718788228421268288241696) (lf 3260685) (lf 1105927)) (node (lf 47832446984211) (lf 12617996333166656897046) (lf 3482023) (lf 47832446984211)) (node (lf 1482915) (lf 1843297) (lf 10200743953) (lf 1482915)) (node (lf 66524279136309) (lf 13872528070710125199448) (lf 15033172022) (lf 66524279136309))) (node (node (lf 1679505) (lf 14497218758) (lf 3178785) (lf 1679505)) (node (lf 50031738724379) (lf 104576584825608357357961242) (lf 3416479) (lf 50031738724379)) (node (lf 12416524425) (lf 66528037642281) (lf 15033573472) (lf 12416524425)) (node (lf 106115288703129) (lf 114852675792889672658288700) (lf 119859653066816) (lf 106115288703129))) (node (node (lf 1695919) (lf 1679563) (lf 3391803) (lf 1695919)) (node (lf 10537361557) (lf 12839492372788972978204) (lf 983045) (lf 10537361557)) (node (lf 11879702699) (lf 138554573144268) (lf 10201251864) (lf 11879702699)) (node (lf 33539064504365) (lf 70927023808577) (lf 131956025983066) (lf 33539064504365))) (node (node (lf 1220629) (lf 62128917192781) (lf 3490135) (lf 1220629)) (node (lf 12819095703) (lf 1826911) (lf 704519) (lf 12819095703)) (node (lf 1482805) (lf 17248952529) (lf 138549740404776) (lf 1482805)) (node (lf 1135012671898681500) (lf 141303352131776) (lf 16912449656) (lf 1135012671898681500)))) (node (node (node (lf 581639) (lf 9445602264933595545760) (lf 3244303) (lf 581639)) (node (lf 86871620378758) (lf 53332287348761) (lf 3252619) (lf 86871620378758)) (node (lf 30239724216359) (lf 106390194929471084095471648) (lf 12080021521) (lf 30239724216359)) (node (lf 66524279136297) (lf 8523849851) (lf 16912449590) (lf 66524279136297))) (node (node (lf 385041) (lf 1663051) (lf 3457321) (lf 385041)) (node (lf 120407194837147) (lf 999920078253801626) (lf 3359103) (lf 120407194837147)) (node (lf 58827831894059) (lf 16040943819) (lf 16107315312) (lf 58827831894059)) (node (lf 1531963) (lf 14093889002893577404510) (lf 12885884992) (lf 1531963))) (node (node (lf 270353) (lf 5436465223) (lf 3350935) (lf 270353)) (node (lf 14832378013) (lf 14832853197) (lf 10200743943) (lf 14832378013)) (node (lf 12819226791) (lf 69826572574799) (lf 138548666662936) (lf 12819226791)) (node (lf 68723839311925) (lf 70926889590897) (lf 128657893703776) (lf 68723839311925))) (node (node (lf 10182836931262867980292) (lf 6107619411) (lf 3490139) (lf 10182836931262867980292)) (node (lf 53330676293657) (lf 69825498701911) (lf 15033171975) (lf 53330676293657)) (node (lf 11363716797751741530132) (lf 958563) (lf 105565196386356) (lf 11363716797751741530132)) (node (lf 69823350956087) (lf 3219847) (lf 69823350956087) (lf 69823350956087))))))
set_option maxRecDepth 524288 in
private def p1679241 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x14cc0048005000e11ea34bc3ab075e1772236c3bb03e60d32201c4030879000e117800308d906be21b807c834f1a5c0d781a70ac51a5e2b481ab0afd1a5634a819f035615ea34ac563032e15922e3c6950d2e174c18285c68d2f0bec17f85c48d2b179c2e882f90bb919c62f182cb0bb1197e13b82750c1107c604581f10309197604982988c4318842b281b30aa118860d0819f0a99169e2f382cb0bb9155e2ce85af0a0217e228ac27104da08aa288c1fd0402164a286c5010b3619442cc450981ea0322282c04b008e0c52280c20107850c4e029831486230c4c02a831089fb0e941cf85b289db13c427644f98a8600ea278c4f10b8e0a842ac44cd89ea133427c83b281c70a2c071828689bb0b7c26e44f9876a076c2c282cb0b0513d61d183a50b4d13c614e82a30aad13b62f185cd053e1572274c5850b020a742c544e58222046a270c33707311376171803a899b133433885a6899b16a416585a688970f3c2254059871e1882014c05d003200a2004c00900b1001e0038058800b001402c40118a120042260c4f9002112de27a8010896313b400844af8a22004224fc5010021127628680108937145400844998a0a0042247c4e900211226270801088ff1394008447d89e2004223dc4fd002111de26e8010809f013c008404d809a0042013c027002100960128010804300840084017802e004222fc4cd0021014602880108047008c008403588be00d2001c45f0005011624780448807123c2014401893e1002234c49f08f5109e24f8426881f127c207444189621102212c4b108491176257845c885712bc215445b896e126a22bc4b708f910d625b8456882f130420b4071898201c2218c46908b5108e234843081e312240784421891211fa20cc48908ed0e3624e838c882f12641c640f1886a03c2038c42300e101162108044806b106401a4415882a00d2201c4170069000e2018002880310040014243875a090a32bc3ef0cbd188e1d58656897f0e4c25f432987e20ca230fc29d0cb910ce0cd843282030e4c311407d80be040200ac01500f901fe00a807e84930eac124409b8036026a117c01f045d09e603182788053004c01442e7873e0b9a24bc39f0c3d09f6035827c82df01a40b7402d804200b204fc023013d048e0128122834b0a8433240ff81fe069410b40b3805602ca246c4970919129e31e839a888f129c223448b896e122a1dbc39f06c60eda1fcc0f503950ede1fc869481ab03541db441b8836011234ac3b5076607940f182d300691a4e104830307851a4606a817c87fb0ff4001438b87161992347c359077a0a64346c22d06691a2e01580ac892312441b8468987460b2c1d946878c4a199233bc2fb0ced0dee1f9827b06f5183617080d987760b0415e80d90c19199e1cd8667053105760ae814a8d0b0e1c1cd82fd8c3a182a12fc2fd0642097c14a449b89360e32321c0250c851a0e0b981710b21106e257841a8d03038432344a5871a129414a467f82e605ea33ec1710c2d112e1cf844a8cf70e7c1d9445388d2114a33cc3a7078119de1d483d5072e19d631683be892b125c24a46738126066433281ff0cd2062220fc41f008919c61d183b28c7306b431c44878912121a25fc3a503b60eda248c4bf0982124211ec06b00ca08f2328c3a70ca119be0c3866d898a1136253844c8cd7034418e466988ee122422844a588e612dc24d4407880e1292095c1690255199e13184a08ccb024c14b465186b60efa30ac3dd0ca1184e07e832088cf0684292440b8816119a225c2ff077d10b622584c108590ff625883fc8c131854022441382e2062203dc07b02f910460d3817303aa182a1fdc41100690fe63048412856b0fec1fc4243827a050415b82b5016e02ec12182410c250d4e1f7866306a61982331c3bb05e6191a330c1f300750ca608382ef06510b961aa82e48cbf0d4c172c2e5007607cc1dd465d8722069c1f5839a8cb70ea432746598c7a0e5a32bc2010c89195631584b28ca70ee4143440d881a12fc322465185fe193e0ff83c288eb189414a4471894e11d2131c4c108e1098613082628c9b022c146464b83b6186c311464986a200ea323c3530075191617f83c28c6700541c886328c87057c02c4407880e1212320c44508c5098e13183be888b12dc222442f891210ba31fc44b0982118231ec407094918ee25284a708c910ce1f1841c84d30f0c13483c0883b0e3c1cd40bd808a02f420e84b1086518e61c8839a8c6f05b4111461b888e101c25c83b4896b0e6c21fc4a3080b101425a83b48813102421f42f185e2186a31ac4b7096918ce0b9817e8c5318a421f444988161122318c16d027118be17582868c5b1284315c4c1097d124e25284a7092518a624b84a88c4f0bbc0c1c25b007505e60bc83830305115620684548c4b11d425384c48c3b1874222462382e6076c0bd462187960e6230fc3cb07810b9e1c981df07a20ed2172c2e505cd187625b84a28c370bcc01d461980ee05fa30bc09303110b9e173803a8c2b10741ffc03507fe104a1fcc3f90005184e001803507f212bc20846118982112a307c3550075183612b803a869b0d3401d460b872205ea124c201078108c61188249045518261ff8607883a0112302c0890515180e0d385928c030a6c14345ff832e066c2bf45fd80e6035c06480470075) (q (ReplayFast.packedGroup 6 0xcdc20345658402166c1f785b488ab05cc2b24443817a171c17f85cf06460bdc17082c1016a110a191c06300be0c8c28d444385fe15ac17f84f70356174c25184450c6612ac2438435091e0bfc1808303075605cc0668655078207140e381d902a2011421e84550885195618083030402080c022843d0b260fbc2cd845503b219fa068c3ab0786080c10283bf06be011421e81fd02e6142406881d902f915b625584870d3915960ec86908a1301f432f8320880f0ef41b7407b82e6076403d43238646101c2e9448f8356142222ac65f0ce90ce62af855507de156a134c2050406181a069c175067102f605e80d3037e13f42c285630b1609a426284c30c7a18d41d982c70cce153c0d982a3073509a605e80d3037e13f42c7858504c214042bd426783ba0ed2130c2ff0b01033e29080050012001c24740bd81a602f4067857904c2076c2d38266835f0a742e840cf817a06fc06984fd019e15bc2b6826904021592067c6a1019d036622484bd0c19034634e80d9063a106c06881ae84cf099c25f426985960bec25f8655078502f605e8579019e09860c985a081db03b422484bd095a12fc1cd82c70c0103b60ed817302fa01dc07684bf097218f4351839a81db076c0b9817d00ee0b1c14640cf81a6076c1338656817b0abc0df80d309fa19dc2b786ab017a064c2cb40bd8a6a13fc0b981db0c1a12e4259844708aa18ac0be81c507820f0c13480cf00de098407680bc8d5708042cb46a982e6076c30684b9088e18f40be839b00ee1a8e14d828a8cef034c0ed81bf09fa19dc35186a50d4f0f0c202c40509851a9617f856a8d4706fc27e864b0d43064c0d5859c893b001c24e469b854618e233bc2010aca034c0df84fd0c9606ac2ca466785560a1a32bc1bf09fa1832133c267097118360ed83b48bfb007c00d850b053a199a284c43708b318741cd437180fa097a130c17303b605440e1826708b10366180826081a7034c06c85210d3e163215cc58706b6162206cc0d301b2179429b869e83f7170c0fd85a0825b0174030812c84c3098418d41d783ae19fa0b2c37106de059432f40d981b20eac1d685fb069217ba06cc0d301b20ae42fd40f381e60882213c009000a009215cc2b905fe173a15cc5770bee06ac0b181f5894218ac280859e8383043c08d4163873603fe14e85ce819b128c2568445086a102c06640d9837e03642a582e107760b940b140cd82e607f40ea80cc81b3036407f81ab0346150c17285be81ff0b840df80ff03820bdc30682c1006e17f414641c1837e07041728349069e14ec328853e83830b841dd81638cee07d207fc2e10776074c15c40d985c20eec0e98173037e14742ba80d902c6131407f81a703e6198412b82c30a120a320b1c2e10a3a036417b83c303fa15a434d8657038215c207fc4470c7a05f41cd807705360a22066c17d038a085407f821700de03340b18015084e107a34fc2e107760d5401d867781c20a32284c0730a1110de0d58173086d0a16197828508b519d603e83228bbf19d41cc45d383560e6a1aec57506ba17c227cc169042910de0eb860a885318941df440d8816132a1aec1690346085219cc20103110ae62628267888e19fa074c3490b75034e2e3869701a6176c2f2858d0bee173c2bb85fb04fe05cc0d5829d0736128c250844508ae116c315806c81a71a5c069858f0ac616142c5858309d21604074857f034e07f4206839a81d3148434d8587069e162419b835b0ced034e2e38697085217e42f385790ba217740d5829d0736128c222841104fe05cc2bc81ab0bce0a741cd84a308b61284131829504520a5c25584870a26136434f8331069e17d42d081a50132025c15a8003086e034a05dc22904ce0ce405d80e9057102ee198833906ba02ea214c5c70d2e10a42e6856b035613e4262863d07320cdc22144f98a5e0f0c0fe85b50d3617243288443869e172a214c5c70d2e10a42b78575053a110c262863d0d41110e28e83c303fa15a434d85710ca20d3c2b944298b8e174c34b8443098a18f421484838bc606ac27084828853131431e84290356129614e839a8853129422284290877068c0ea867e8853150c1c485bf08520cbc198843b053613b41aa84f905e216e6043828e887716fc2a0850b0a86135c2648487098a11c42268173052e16541a9859d0be2064c3328099012e061c200811f0876107c069c27504be0c6c069807c8b2b08042ce44438d2e129422b8445078614040fe84430b2a06ac31983c303fa080c10283bf071201b427f85350a6e16e434d85df065e0cc419c836301770ae420f80bb080101b60d58633078607f41c4829d073612842558263090e01b414a45d382e61a5c2e9856f0aea15b414e827f08b6128c350c6950735174e0b98697094a116c13f85d30bb20a740d5839b094218ac2808594894b128c26183c303fa110c0d5839b09c20a74241c34f0bc1110e2df84290ca20d3c2f84421840a080c304438d82e609fc22d84c3078607f41c684210832105c221848300da1292206c40d094110a62a1869b0bd501b60368296838319442b9406d81de1a7400f8203077e099c022841b085210f403682b7063a02dc0e0406d82e60b3416483fb03ae060433f806d0352005234fc54b0bde1a6c2e141c1838201f40d4867e8d3b018c02f83208d3711b4179834c8d33) (ReplayFast.packedGroup 6 0xf0426284cb0c7a102c27080a081d30c14060835b01d103b60ea84f881d30c8c068c2a700290306060855b055a172c18280b90bad03062f880c10ba60a842e540c18946111404840bd8b9e0c142ed80bb854e02e616c8286814316fc0ea835c812317c420885bc80ff17dc2f981ab09c1011632880e880030114000858f0b0a098403f83ab0786131431e858b09d21a5420e407f840215ea022c001008a163203ec42500fd0116000858b0ac6163c05e807d034e0fbc2c483370b16161402284c509d2196203ec0010b1e02f42c58585008a131427484a6808b0eac2c082ff0c8a07f42bf83ef0b1219441a485868003000402285790bf206ac076407b881e1052022c0010bf60d3c00085fb008a000406080bd0772028417b828d05ae0b042e34045800217e405e83f70bf601ec00085e70af217d42b0809103560cdc1cc84a3088a10dc255848708ae12840d780010bba1a5c10985e70ba2098c2fa854909b205cc13f8045082e0a5c14a807d059210541a482290a2613642f783310802025c2d0409185c2152c1aa803b010f021c146407b8002179c2bc85f50bf20cdc0d583990546128c22280d1086e12ac2fd8173021601ec05c80fd01e202442e8407b8946111403d84d90a9212a41d784a104c6125425184570a2605cc1a485ef0ba209fc14a8417052e02ec0b2410b8af217e42fd81ab0bba01b6170806c81a300042fc85f501a217ec08580c18b8e03042b040d1800215e40d583370732128c22281730c1600042bc81ab066e0e64251844502e603442b082ab0c320a2a0b1c2e1051103460ec857903560cdc1cc84a3088a10dc2558487095212542a4851309b2179c15180d1063a0c6c07e816302aa0592068c579058e06ac19b80d10731058e031865e816f07f41e140ab81560af2000c0b70aea0004051809a82a30eac30640e783560eac35440b78d2a000404dc3ab0c95010e25f80038972111c08040018002131431e80030bca120c2b740038006054404d4003800202dc0a885f70aea131422380bd00060fbc21d85be8007000c2ba80bd07ee17c42e685d90426010c14d8652808b0b3402240438756130c0b9827f08b6150426b84c508e20a5411480430147064c2ce4043898a11c413f8295052e1324243844703ae0c7c03e82c907fe10e4235822f0992121c262847100860dc203ec31d0636039c03e82770805000e2ba81a90142176428584d70992121c2628471088e130c1d581730b9a13b41a4827f0bd60e340bf8297052a0a1419880790146097c00141518002131431e815102c615da0a8c001098a18f434d8311017a054428e82ab07720d542dc803a82a30004262863d088e02f40d585d307320a7419b841102a10c462a684f10ba502de00084c50c7a02dc2bb85f702c706ac0b140b7800202dc18880c10ab90c7e2648487098a111c0b981d908aa19ac0be4311800202dc2ba81a9098a11340b985cd0b3a080430b4303869217aa05bc2e1098a18f405b869b0cce153205bc4c50c7a0b8430085d2800300042f280b70216171c2ac80c10bc909a6170860082170bdc2e380a105c2033618182c0816f0eac2808596808b02dc15b4001875606fc000855707560004280859f075600041e181fd017a01142b483ef0ae619441a48570815703d416140458002011413480cd062206ac19b83990946111421b86330956121c170810b0c021a7405540cd817a00041d583c303fa1404066426986220a8c17081ab0c720346251844502e601b630c828c808b06ac1d58001078607f40b980bd01a20ce4022840708560a741cd827f0946116c222845700d901161d58501035613ac19b8399094612ac2228487086e148c31983ab077e0d7c32883c303fa080c1028269008a02ac21e829d0a5e17242e2831f01960d3218fc65f07fe01f4164831e86730eac1e181fd017a0ce421583ab078607f41de8150885716dc1f785d6877b0a8c31c84a308ae11141d5817304fe01b422d433983560a8c31c84a3088a01ec31984ab090e123c1d583bf078619441af810b0d3a080c102865f04d20c6c1ff82c906470d242ea40d185c20b0406880a106070a3416bc0d700e602320a8c5b507de172a068c1ab01a214b414e81438ada0e6a068c1ab0216034419b8399094612ac22284870c6610dc00a829b0155042e2fe84f681570eac1df835f078607f41018205015503461d583c303fa0ce4060c2ab002902ae068804508aa10f4284400185fe00042e6409b85fe1732000c2ff0b9e0bfc2b58001035a0a8c1cd84a30756123c04d83c10b8e10d417f82f7075605cc17082c1016a071c296815105ee0b8415e82c105fe0c0418184f70a5e181c1a784410b960d6c2e48143049a0d3408580c10981026e151848f035a0e6c251844500f612a424a82ff06060bec05e8201013606b403d86330779026e15181ad073612ac217805f0066017419180ab01520b5c03c84810856026a1dec3bd03fa0bfc18084f70b6a09a41f783ff0b9609dc19b836e819b164c1f7859a80030bfc00085cf05360332203c1fd0ac903362e3801585c20a1a000c2ff0b9e110c05e85c705fe1a9429682ff09ee06ac2e984a3088a11542548495086a123c17b82c7058202d418c82ff06020c0c1d58173019a101c1e081c702a2181c2128441069e172c1ad8143000200540bf44078aca))) (q (ReplayFast.packedGroup 6 0x7cc17e41e983d200ea18bc1ef0075082e1dd81ef05f9080e1f68202806f00dc1054205806e0812101c0370405028601b80a0814700dc05140e7806e039a188c0370d3d001e01b8006800b00dc0024009806e0022178c03705e10c2601b864885cb00dc1724307806e1a02181c0370cc50c0601b835285fb00dc30742fb806e1982016c037005900ee01b803a85df0d9c11a833485db176c0b285fa85d700dc02480050012001c174c02706690b5601b84dc85a300dc004849c859f00dc1788356859717d40ff85bc85930e4c02241ed806e07b2142c28507be0f842f042858bc60f942f8427581f60fe203fc03700fd09ae16f82c284cf07fc1e24261870e0e1417f86728497092c2fd83a30bb9092e1cf83a90bb5060e01b828701c6060a11ec00f0496052a0f2c0c3039d07860d0857a82eb15f40ba857a804700dc002802283b709ac12a827c833300dc0038009000a12ba024c0370091000e0928002830306640f240ef87b203ba0b3c1950cf9055601b80d70075053e1c784b4808b05dc02241298756143205bc3ab016d03a61c8818081830a84074405b874a016a046c3ab0a0101ae01b8007000a002425b404b806e190a024c007084d00de01b8542808f07ac1dd403780960124023808d019e01ac29b8391047a0aac14d852f0a32030401b853f0a760f9c0aa8266811b150c08c851d0a5e04a40358537018200dc29f853b029e0f9c04681558a96128431580ee829f030408c82850a7d04a6164854281df0bfc328408d873a067c2924037869200da005c00b011903061a78037806e151a034c30106be08ba033c39f0c2901961e7867a80b70e4c3064037806e01ac29b805b0092011c267804b047a01942a1829b05560464116852f071e0f8428c80cf08ce1a6c25184a10c6a035431582630a960e7c17f867b0896191417384b505321974169815501de076a01bc06b0a6e0124023804b006e14740338543071e0f8419b853f047a01941a3829b055608cc29d851904a20e8407484a30c6a0ecc16382cb0d32141415e40678a96150c1c7851d0a4a067c035853707c20e64250862b0952125425186350762136c034806700b6133c1cf867b0d260ed416982d503a604a429f83f5018209dc30383ff02ce07841b9852b06320984110412980d614dc16a82d30a860e3c28e8525033e0f841cc84a10c560e7c349826309521024251863509b6016c26783470a760b441b28363059e181c28c83ff0546053c0948275023a14bc347864485a301ac29b844b0a5d0b3e03585370a860f841c784db00b6133c1b283b70a420b1c166c08905190b260358537053a14ba158c171031509d6049852e81830f5413a835f01810036006808c854b0f7417d865a850b0cdc28e418d8336063213bc361040e125a133c467073507960ff861680d70a9c11e406580d6019411c40d5888a18d41c781e502f21a1406a426183f20f0a12fc089051108be1e983be83db07b401d4205840a072a114c161042201541b6420b84b60816072803a8407189c1dd81ef0c8d076e0ed81e3041611741fd41f58a4a001c0028009096107c61e583e30b850766044818483af09ec1f9832c81db03b416041c58a32001c0048005091106ce0b88191030d06ae13e823883530ea418283be83470cdc08c847e8303065c0b882fd073102861f880a082fb0c14328417384fe0c1414b416587520c141e1415784fe0be414b4153876a18d4231415186b619e2080c1ff030d03f607d80f5039903b613682c281d30e3c0d9839a81cf0d2c01d40d981b6073a060c36f09260e6205ec1cb039e056c0a540b98a6e001c002849e815f06240a9818a814707c401d409b805608ea011c0070012008a048c34f0a89011602280030aea076c0b981510972111c34a860a80ff0bb4174803a800701140008091015e02e404d80af0172028c05e80af0172150428584d70182000c184830703b60eac0b984bf04ce0ac416782d1038a0ffc2188607099601fa060c0af0172076c0b985d902a212e4223817d00ee034205ec0af0b2a02e60ed83ab035602e2057c1db075617c4057829b017902be1d580d90be206ac0b981db02fa01dc06885d7060a172a048c0450002024405780e70137026c0d482ad0ab902f621f85d28123030404880bd01d216fa057c045015e026c0d585cc81d3076c1d580b9887e1382057c001008a03a40ed83ab013606ac0d4855d02121a9c0ed83ab0c36026c0d581a90aba150428584d7031e076c1d5831701721764202827f040608141d583bf06be107c23480fd00ee02bc04782a5052e11cc31a84bf04ce03b207ec1db02e60602076c2cf05a21082074c5f10356040422484bd097e0b1c14340d185b20a2205ec1a301d1011602280fd0aed028623682ef069901fe1d5820306c20f02022c001017a030402285f30b8201fc0fe863b01d9011606080a1018201142f880e90b7d0116060809101d21384250862b008902461d585bd03fa0f0c2628447012102f60ab8001017a0004068816483ab0bac1dd416585ee0a9c194852f0c1d034617b8305054e034419485330c1d055e1d580fd03ea01fa085c15702dd03f600080f1854e18ba074c3ab03fa03b420683c2818306ac0d185be8143030428883ab01d202841ad80f109c20c0a078c4ad081603b42da40e9818214441d580e90143) (q (ReplayFast.packedGroup 6 0x124002811f040e11fc1e0816707a60f5c0e283ad00d606e4318410d874e05bc22d810d0c0e081c0578293078d05be140832f08b50436245845b067a0a0c08683fc82d70c8c225813986b20baa090c2a9050d044e0b7821c820718ac32740f78b4e17ea056c4c5089a11c405640b1898a113406940ad8716060204ec1f90392026e0fd8191079902062fc83a3071900ae1198238804b00ac0dc81210c620124015816d037218c404d810300760204012823304720ddc111822501ee038405640818372020412f409b80720c22011c2ab004606e401580890161008e15581b90056048404e8023046a026a04ec02b02260aac04e804d046608ea090c12102d604e212fc09d02061a2a07fc59100b615ea00ac015019203fc2fc85f107b20f6c2f181d50b7d03fe00a80c907920b94194406d87520e8a00ac0ff0b3a17c417b85eb0bee104c2c58015053617e432884c508e201b41c082ab04ce1732036c1710bf2194426284470bee0054155855d032a01b207fc25f01fe17cc2fa85e9074e166c17b84130b12065c1c88273098a18f4134839a84e704a41e181eb03f20bf406181ca84bf02ec17b82730bf60dbc2f6859f0bca1944262863d064a0e1412f8337072b04642bb425f880e157c151825e864b167c1ca83370aee10e408c8324872b17ec1ad85df072e065c0d0829b0b1a18142af427385ee09cc1d283810722104c2c3857b07a219441ca84c508e2060c15585810cca153a1e8c2f70826161c2bd8651098a18f4192832707390ebe0d0839a874b0bdc2098269074a16642bd865103061314155863d07a20e6a1d2c3250736128c25084450c5619442c3817100d90c960cb81a10a9e0b2e155818284e7168420983af0b1e0e440b8818300da0a6c22c42678cca157212fc1a10739082625384c48133082404c830681ff03fc19285f281ff0bdc19285fb0bee0dbc2cf85c10596066c26284710c7a03fc21c838504be069207fc19b0bf607fc2f6835b06de10e41c08383074a04742f285fb0626173c07f82730d1a099a21cc32707350c96188832507ed0eb600483ac886f002400280070931088e081822282d305a42bb41a7834e0e6a218c0d7051907861e881e10a9d02ce0dc80b28857199c066442784ae09420d2c381071e173c2af81a50b3d08ae119822a884b00b411c41b183620e6a1e7c3cf0b5108c61188008883f0014004802086db062431f821685b717442c785a102ce15820b0c16106d9099e17f847504cd085613c82db0429105e1cf86a6882b095c01d43f985ba08521d5c4d50a0614e4304415b82b6073a1d2c66f07810b3e01c835683cb0d2c0f2426785fe099a13ec3a5075617ea0f9c25904f907560f981d4806b1a7401a4175870a05d2001c3850005098614f8260837f096c1674191837e0fe20bbc177032108f602b823c8437017c030821a875b001c1d64025821e00920c9c1930b15104e20282fc844706e4111440d80e60a32183c197082503ce07d80f282b7056c0e5430385c20c0c183828c8173002405c43ff8afa02dc2bf427983d210320f2c1e5007500d601a83ff08de181c13c861288230b5410a440f80be018410c440d8396030c01d440785561812202c08b0809097e16c825e880310042fc42c185aa0b020d9c44d0365101616a828c88070b0415e80c3048a00ea168c00505a10b7616d82dc87f314440fd43a987a60ea2139c27306d90ede19485f90be20f6c2df4329876e0ca2165c3c307f2194416544018b3a07fc2df43f98b76193c2cc43f18ca20d6c24843ef8be60d6c2fd42cb8596166a0a3c14703a10c4e02b8312872717ec2d9858f072600021c6c5b3071a163a12fc2a904bd04a609483ef0b5501162d680450b1107ee0fd85b286c30d842fc43ef8ca216b21f2c5f9071e17ea1eec5a905fe16921e8c197035a15421e7c05b0b090f362d181ff0b2105d61b9800080e70af403982c281eb1a0c0ba407381ea01ca1e2c5b10402167a1dec5cf0b1a167c0b3855e877317c41ec85e2876f0f5c1e985bc85bb0b7401d40038192000a108c05500ae084207fc0ff0bc90ec63168496870f16bc2fc83870ae9032606485fb0bee0f4c2f942b98572163a001c5b10bf615dc001858c875f16840cb858e875b00140084191875a16740c885be875b17fc30143a987aa17821d1c5f50bce0f9c2fc433986720eac1d385aa867316cc1d685ee81930ce42fc83cd0be101ce03980c886730f2c19c4385870a0e3c1c9858a870b17dc1c8858c86df0dbc1c243878006162a1c2c3850bf5032606b80c886e70dcc2fc83870bf50e361c88000870f0f842f34385873e0e9c2f6437383b20dcc2fb41d987960f542f241b7836e07621b9c3cf0bc50dc62fd85cf05fe17921b7c39f074217ba1b0c5cd05fe178a0d7c5e7035e17e2142c2850be617dc1f385e486bf030c07081ce83cb07b40f241d587e20752196c007065907c60f885bf07a217e212ac23904aa08aa1aec27f05f20a7414a415f82be048a1a9c14b03a10c9e14d8182864b0c9c1928286869b0a9c0c1421783be085a19cc3df0be90cb6002800909350ca62e183e90be90c8e0048005000e1302144c2a900fe0a2218fc5790232163a0acc15902dd0c6610f80df0075085616082bd0186091c01d417b842a19040bd41b1836215540cd8550836306c40d0859283e7) (ReplayFast.packedGroup 6 0x12ac09185490a46030428d81ff0a5206e41e483cb008e1512091c1390182146c0a4839a80c7018c2a4405d8a4604e402e805f0245048601c80e680c7121c02f8063024214d41ea832102a614b2090c1210153148c09c805d00be145c05480930a59050e09c814281ef0f9c1f080f682a70bfc2a44149872204f608c851e8007030400141398a46065c0d0819b0a3e145c29480c10046146a090c07f024103de07b854482130e3c04840c1818215042a485230a5a04e40cf8109069a14d2084c05f00c60a7417f8321090a18f4084841d0a8903062a0853d0a5a00c40208033007e00bc01e80c107560cdc09e414587a6152209ec53d00c20d342a4853500da0bfc1f8413987960242096c153043504261ce833701ef0d3c29e40c18692151406081090a820e3c291819f01ed04262a083370211048e04980a881ef03dc1cc40c18a8a03042a04109868e14f207bc629025903b601b80e9854e075a058c50b07c613ca046c19501620232071c5410c6a016c060c3cb0a9102960d785e70bea17e41d183e50bf603042ee8689097218f425d848708e203a420e8397066e0c7c052803b035a03b407140a58bba17ec2fc83a30bce09642e885c7035e0d740ab831d083a08b4052823701db0aac2b040c181d217ec1f285f90746179c00080ed06de0b7c1d9828709720aac2e8863d0ac2030434d831e81db00041ab40e981ee00041ab82c701ee0a1c155828d04ae096413582bd01ca0b5c13881190849039605583150579025e07280e1012e093408740d181c200ea063c2f10c9a0bf2061c39108b205e2022c0c30b16153c2bf857b0b020a84049858f008a0f5c01040c38a9e15ec2bf85830b1e160404280bb0b0902b61e5829d089618b420e404b80d6012c19a40878cda188a004c10907e60022042c2610c2a0a7c17f80ac810705c41b6404d810a013203ac0c7009901a62ed85e505f2173a022c1390af5005e27a83b28007046428d400180021014073400186920d1c0248001002e000a000c04906920d1c05d8285070a01142d480170001011616a80e7010e01241a48385068e02ec14280c301ce032c00b839300ea0e1c0ba804505461884269852709de15f42b3859109c2053c25184a103c618d431583b30d2601a413b82d30c11005e08a8049002e0b54073804d01060a32061c27d09fa16c203ac54f0592154a00bc24d002d0126208804901ce030c1a48347019203b416e830f061a00140a282c3049a056c1af81d3024617d42fc858f0b4203a402680d100e903a608a80e9066e15e2091c41101da0c3c18680e701860b7400282c3049a05141a5815b03d2074c1af804906920e141a380c905ee04f42f9858d0b3e17040bb80d100ea013408a816902450346068809e827b0d0c0e881cf03f2074c20b40ed8822039c06182d5058603b41a181d101f60c52024c0e7018607941a182c503ca0d0407380c3069607b40ad8275000a09c408c80490669011e0f5804704b60c6209cc57f03fe163a091c17103fe0f6c0bd411f8ac6160c2c0857b0afa153c13f810c821f01d402640bf84b600dc05f410d81260674332866901a504061bf837d027a0cf2067c34504ae093a05fc1cb01b600ea051c083009902662fc85cd01321762027c35b0be10136026804e80a306d4051404f80a2013c00240b98bf215742ec859d0b5e1734182827f0d0e0232059c24b0946128431a862b07660bb42e74097817e0b0a03cc053029207a4107822080e3042415680b280d70da41b380048093043c091402781120a22010c1650c4a05ca00bc2d50819004600d801d056213aa004c1b90c6d001e150841c800b0cb4168807105a2008403c819900221284315839f000a01240038009002e04341ac82e8802f0b44010807903320044013806b027207d400b82d080d701e40cc839f05a2008400884a10c5604e41df82f7020207e408f806b0012001c0028323089606a405c821508f5009e168802100f2066400884a10c560e7c0038009000a009c024809700d6047c06781e700120b44010807903320044250862b073e001c00281f905d60d641df82f702d6072419180b9035211ec1fc814a823f0024003800508fa047c10084b0823f0024002800705a2008403c819900221284315839f004e012404bc097078101e60048007000a01e2086c3c103fe12c2080c2d100420ec400840b582da0dea04cc173060a10a2010c005000e0024013829b004208ea008c38f083a004404c806a80230e5c0c78009000e00140108049016a11fc31880110346033c0cb84b0816b00240038005033e12c204cc009000e001421984b0812f0d6419a4079804e008403c82a7047501e61a7835500a2009c01081aa80e30f5c0b3806a802f0c8c21b83a70012001c00284a10c56005c18583bf045e0f1c1ea83cb075a080405c84af040611f200bc3230942184404c862b086e0e9c1c88171094605bc0cb8005000e002423b845f002e01c40c581870202025c103806b0c0e0ff4198845b0526059c1df40718646128430880990c5610dc1d3839102e2128c0b78197000a001c004847708be005c08683890662047c30383fd012e0c1c06981f903fe11f40358353016a01c403b8079038a059c1df830505fe11ec05c80d1855203420b3c009000e00141e983cb075a0c04257411f8c2218ac003841f0012)))) (q (q (ReplayFast.packedGroup 6 0x1ca002c0030b3a17342fc823f06fa0bf41a4834f05e617c401782cb0aba024c0c180f1051a0a6c2f180d707b20b0c04c4003869a060c001838f00260014157829b055601a400c838f0abe173c1c283830b3e06940d0809308f2106421184530956062c1ce828d00ee029c0938394803300141578003071e01a4155829b0bca004c1c282c704b60bd406581190c420e3c001855f0b9e0e14002839107060e041be81190aee167c0d2809308e611e4238841908ae108c229848509560adc0c480af03160c6c1ce80eb024e0974053801d00de01f2009c00300260a2c153837280270e1404583090191000e1c88003018e03c42c2400380060a6c178828680070e4400180c70b01000e0638381000a0be400d8471052a0a5c113826507220bf41aa8349069e032c2c483e70026074c17d81ef072215f42bf858709a200141c1837d0b1e0ae400c81fd098610d422b848b0006070a009c391069e16241f383490b0e0bf417980cb06aa13441c0800505f2006c2388295044e099414b837f06fa163c15c817d098610d422b848b067a04ec001857d039e05542bd828f01260aac2a7400384820e0408080130566000a00dc00505f20e4426280c706920d3c2c3858907ce19442c7401987fe163a001c38306fa006400181c7027e050400d8095003d001600283910062031c2c14031847e0b84161843105f900161c785db017608fc002838f000217b41c2803100660fba018c3e503b20b54000838506fa0f042628471006200ce202830880630e3c1c28381050e0b3414d828d0b9e0dc414a8119022e0d5c116802d04aa0132002c031071e00042f6838507ca101418483ef0be607e41bf837d045e130c245833d027600cc0e48005006e0af2019c3e5071e0f12018c2f700650016002826d05aa009e01881170049001601380048063009c0188515000b001405d8312806300c4019c2d5057900c616082bb080500be02785ea804f031402a8027005e0b5416080ab01f2109c06281cb048e051c04b803a805f01240078027018a014c1a94029801e014c16a814b01560a3407e8245062e03840f481f6804f031407d82c0804b01d416140238d2a15d40c9859c800f001c01a40038006001c210401f800e0ad200ec0070006181a00dc003000e106a00cc00307f5004e00380030485004602b82110225001e285800709e6004400984eb033e0684271802309bd004e008850b09ce065c275401189ee0d3427f80110942098c285829d003d004628580190a1e0e3c00d84e3002213fc00e850707be004c1cd401d854e001c279816d07e609ec05a806b020a03b4079832a8023142c00c850f071e0f84008839a8037006c28580190a1e0e3c19b850709ee0c2400e84ff07c2129200ec00700c613ca00dc50b0032143c02c85128033006427f834f0692141c2818513030613dc14d801f0c4a03ba00cc00703aa13ca008c50b053a13da003c4eb0a160044003850e8023142c275801d003600942278409004e004428584eb0336007400c83370255009e1a785068023142c0138453095a00441eb85128023142c275819b0022137c014839b054213da014c4e30a160e4401440078336004426f82130162009c22984ad000e13da013c50b09d6007400d8025831a07fc28940118a260044273808909d6142c00e801b03fe0634228844d0832131401284ff054a13ec013850f02c613dc14d801e804f009427f850b09d6007400d81ff031a1134262806709ed0096008802709cd004601785070a2613ac0ff850b07ae066c0088453095a1134262861109ee187c0b284ff004a13ec28783ed060500be28584eb0336004422984ad07220fa421c40298232139a00fc01b003e0a6417f8512804b12cc173401389ee0a741a684fe8013000c009807b0051000e2a0802f0a7a0514004811d0a4604e4060851b0006147c1c88171064e0e6c25084ab0c2210bc0c5808f0a5a009402e85350a2e01c429480470a9100be09c80c10a36010401f803d006600bc018805f0a5201841a3834f075615141d0838f025a077c09e405f80be0c24031c07f020e03a2030c52907c60242023c009023a148c02381ff0366119202fc53501ee0d3c2a2838f004a14b2023c5230272018402f81ff0431009614e8153028500262a4800907aa0f5c1e58535015214a2004c5230012149c2a482010a5a04e40128529081e011c2328461089a18ac0698291016d00960048527064e030428d85230a9208042968139004a1314124862306b214d405a853d02a214e40508545083a128c071813c8013010401f803d006600bc018800903f20c9c0318529041a083c002854902b608d419a802506b20dac26286790755018e02383eb07c60fa40ab40478272103c01284648013011c09c806100be152429680090a7a0f4c193802508ca131410c816502a214a42988539024209e2012c63d024500262968549008e148c09c80c10a36017c177810900c6009414e82a10a6a145c1018009004e1514294851f042e020c1cf84610522040a031c3d5079614d41018544804b030428d813900c2017c1cd84ab095a10bc205805d0432145c0128528808f0c9c031842f0956011c28b85490a4607fc0a4852882b70f541e583d302af14d42a282030a790526060851b0232147c31c83d5079614d4054c1d50a89018e03180a9008f) (q (ReplayFast.packedGroup 5 0xaac14d834d069e0c241c2800b06e60dbc00880090b8e007c0e5801b800e006c00e401f81b610c200dc14d01720784013400980220d3c1b7834d03060dcc00183090016032c08c8385022a0494155829b05aa10ac14682f7062601dc05180dd029608cc1188029000e0074004809d003e05b4110812f06ea0cd2004c0f5002e0ed41d9805b01fe0f3c0ee82d30b1616042a7800903c2024c00d401d8b3e16342e7855f0bf6024c0464011869e0dbc18483510006045408c818305560a6c1a681f900320a34051823304560044025825301f610aa008c211047a004200cc373070a0b1c17185c7016600841d98017897212cc226862b07860b6a007c1e10735002e07080370519000e0c182ab05360d34001834f06a20c241a3800b022e0444007801180220a3401b80d880230b5c06881ce801f05d41b9839307ba001a005c003068e0c241a8834f03060aac14d834d0236022c202828d058e00dc06d8185031e0dcc2e380bd0172007425c800f0b3e173c2af80930015003e1c780168017167c2e785e50bf600642d840038306002c17e82f1051a022c011834906aa0aac016802b05360d34009800f008a0fdc105831101ea02e40018030801f022c0dd84e501ba034416b82f1039e00440408013004609440728005023e02e409483910411002e0c182ab005a00ac1a6800b022e003c073834b07ea022c146803701be036c0c2810f006a00cc08581bd00f2027a01ac15f02b208840de402b869a00ac0ed822a801f045c0df82cf051a1054115804c8017060c155802d0382046c272800f006606fc167800a80670d340008033066a08d4067403386d607cc1998238800f16bc2d9857d0b6216ac2d285530b52134c0034027804e19c42c580430b5d00c61db8077070e05fc193861d034d009e193839b029e128c0e9863503921332010c5f70b3e0ebc2af401d88e218f40d2839b036201443104007871e0f541d3869b035a128c255814f015a18d406a848703c60d941b1835b003a001a00fc21d06f2087a00ec2d300c9006e0c4842d014d006604380d2802b07840614013874601b41dc400387220ae42c78587071e000c0df8583002a0332001c00306fe0df419d8581091a131c0d4400b80160a32002c2f7057e171a001c0030bf217342ce80050bee0e140098019023215d403f8361003600dc0db401b87060e042ae8327033a043433285af08f2114c30b81f9017d0066001859d0b9a17e42df81f108020b2c2ae83270126021401085e305b21762009c005070a0b34009864d0075004e00185cd0b3a15740498005070a0c9c2fc823f06fa00e41a880e7051a03240178099004e) (ReplayFast.packedGroup 3 0x3405182fd070a001c20a8025069a029415582d7000a0dbc009829b03f20f0c26284c3089a18f431a83bd0766003c338400d800e060c1558003023200240df828d05ae0454115800d0042002c0ae826f02c20732003c01103f2000c08c8115001206fc146833903060aac16b829b069a004c1148021014600ec20a82fd04d600141c28007002e133400e4021800608cc01581310669006e10f81330441004619c81830556000c08c8009037e0a3416b811505360d3400980110076105417e826b000a0e1400d4011800600240df828d022a0d34167800b014603741dd802b07ee04dc09a821c8013000c08a81190306))) (q (ReplayFast.packedGroup 2 0x26002834704560cfc01040078002092c00f811501460a3406f80190036081404d40058006045408c818305560a6c1a68009037e0a3403b82d7000e0034051841505fa004c1b78005014a0e1400781cb03a600442fb80150b1900461da84b30c560efc01781e1029d003e0c18003023200240df828d022a) (q (ReplayFast.packedGroup 1 0xa6c15580030232045400283490002039c00480a3051a001c0fc824b0031001e0048003000a039c005834706960d2408c818305560a6c1a683f5000d) (ReplayFast.packedGroup 0 0x34d0306)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1679241 : (runProg 5 (evenMask 217) (s1679241,get4 s1679241 0) p1679241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u98 := (R u114 (R u106 (R u100 Z1733 100) 106) 114)
  have u36 := (R u100 Z1799 100)
  have u42 := (R u106 Z2117 106)
  have u51 := (R u115 Z2594 115)
  have u116 := (R u115 (R u114 (R u100 Z2676 100) 114) 115)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u115 Z3027 115) 121) 123)
  have u127 := (R u123 (R u121 (R u115 Z3036 115) 121) 123)
  have u107 := (R u123 (R u121 (R u115 Z3039 115) 121) 123)
  have u91 := (R u123 (R u121 (R u115 Z3040 115) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u118 := (R (R (R u114 (R (R Z2588 u98 98) u113 113) 114) u116 116) u122 122)
  have u82 := (R (R (R u114 (R (R Z2591 u98 98) u113 113) 114) u116 116) u122 122)
  have u54 := (R u118 Z2753 118)
  have u66 := (R u82 (R u70 (R u65 Z67 65) 70) 82)
  have u18 := (R u82 Z845 82)
  have u86 := (R u118 (R u82 (R u70 Z1102 70) 82) 118)
  have good : Claims4 f s1679241 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1547,Z3321,(R u1 Z15 1)⟩,⟨Z448,(R u57 Z2078 57),Z3742,Z448⟩,⟨Z760,Z2390,Z3964,Z760⟩,⟨(R Z1294 u18 18),(R u57 Z2917 57),(R Z4053 u107 107),(R Z1294 u18 18)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1637,Z3386,(R u71 (R u65 Z115 65) 71)⟩,⟨Z527,Z2233,Z3858,Z527⟩,⟨(R u115 Z931 115),Z2460,Z3984,(R u115 Z931 115)⟩,⟨Z1385,(R u57 Z3110 57),(R (R Z4076 u91 91) u127 127),Z1385⟩⟩,⟨⟨(R u7 Z287 7),Z1860,Z3519,(R u7 Z287 7)⟩,⟨Z613,(R (R Z2325 u105 105) u125 125),Z3881,Z613⟩,⟨Z1022,(R u118 Z2730 118),(R Z4009 u124 124),Z1022⟩,⟨Z1431,(R Z3233 u59 59),Z4100,Z1431⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u7 Z1967 7),Z3614,(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z676 70),(R u106 Z2361 106),Z3944,(R u70 Z676 70)⟩,⟨(R u71 Z1156 71),Z2815,(R Z4031 u127 127),(R u71 Z1156 71)⟩,⟨Z1496,Z3276,Z4143,Z1496⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1553,Z3335,(R u65 Z27 65)⟩,⟨(R u106 Z463 106),(R (R u106 (R Z2166 u105 105) 106) u122 122),Z3763,(R u106 Z463 106)⟩,⟨Z784,Z2398,Z3972,Z784⟩,⟨(R Z1345 u59 59),(R u57 Z2926 57),Z4059,(R Z1345 u59 59)⟩⟩,⟨⟨(R Z164 u36 36),(R u1 Z1656 1),Z3417,(R Z164 u36 36)⟩,⟨Z552,(R u106 Z2262 106),Z3862,Z552⟩,⟨(R Z973 u18 18),Z2484,Z3989,(R Z973 u18 18)⟩,⟨Z1389,(R u57 Z3117 57),Z4082,Z1389⟩⟩,⟨⟨(R u71 Z302 71),Z1889,Z3570,(R u71 Z302 71)⟩,⟨(R Z627 u69 69),Z2331,Z3885,(R Z627 u69 69)⟩,⟨(R (R Z1051 u69 69) u86 86),(R u118 (R u114 Z2784 114) 118),(R Z4013 u127 127),(R (R Z1051 u69 69) u86 86)⟩,⟨(R (R Z1476 u89 89) u125 125),Z3264,(R Z4127 u107 107),(R (R Z1476 u89 89) u125 125)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u7 Z1978 7),Z3620,(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z697 7),(R u106 Z2366 106),Z3948,(R u7 Z697 7)⟩,⟨Z1181,(R u115 Z2839 115),Z4035,Z1181⟩,⟨Z1510,Z3282,Z4158,Z1510⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R (R Z1586 u91 91) u127 127),Z3372,(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z481,Z2177,Z3826,Z481⟩,⟨(R u82 (R u65 Z824 65) 82),(R (R Z2429 u107 107) u127 127),Z3976,(R u82 (R u65 Z824 65) 82)⟩,⟨Z1376,(R u57 Z2950 57),(R Z4063 u91 91),Z1376⟩⟩,⟨⟨(R u6 Z256 6),(R u100 Z1773 100),Z3439,(R u6 Z256 6)⟩,⟨Z577,Z2280,Z3868,Z577⟩,⟨(R u82 Z980 82),(R u57 Z2506 57),Z3997,(R u82 Z980 82)⟩,⟨Z1394,Z3158,Z4088,Z1394⟩⟩,⟨⟨(R u71 Z310 71),(R Z1901 u69 69),Z3578,(R u71 Z310 71)⟩,⟨(R u6 Z644 6),Z2339,Z3907,(R u6 Z644 6)⟩,⟨(R u7 Z1126 7),(R u118 (R u114 Z2791 114) 118),(R Z4017 u91 91),(R u7 Z1126 7)⟩,⟨(R (R Z1480 u89 89) u125 125),Z3268,(R (R Z4131 u107 107) u127 127),(R (R Z1480 u89 89) u125 125)⟩⟩,⟨⟨Z391,(R u71 Z2002 71),Z3716,Z391⟩,⟨Z709,(R u106 Z2372 106),Z3952,Z709⟩,⟨(R u57 Z1220 57),(R Z2881 u54 54),Z4043,(R u57 Z1220 57)⟩,⟨Z1519,Z3306,(R Z4162 u124 124),Z1519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1612,Z3380,(R u7 (R u1 Z89 1) 7)⟩,⟨Z493,(R Z2195 u59 59),Z3833,Z493⟩,⟨(R u114 (R u82 Z886 82) 114),Z2437,Z3980,(R u114 (R u82 Z886 82) 114)⟩,⟨Z1381,(R Z3074 u59 59),(R Z4072 u91 91),Z1381⟩⟩,⟨⟨(R u70 Z278 70),(R (R u100 (R Z1848 u98 98) 100) u116 116),Z3470,(R u70 Z278 70)⟩,⟨Z596,Z2302,Z3876,Z596⟩,⟨(R Z1002 u116 116),Z2712,Z4005,(R Z1002 u116 116)⟩,⟨Z1418,(R u118 Z3198 118),Z4094,Z1418⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u118 (R u70 Z1947 70) 118),Z3593,(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z667 70),(R u106 Z2356 106),(R Z3937 u127 127),(R u70 Z667 70)⟩,⟨(R u71 Z1142 71),Z2806,Z4024,(R u71 Z1142 71)⟩,⟨Z1487,Z3272,(R Z4137 u124 124),Z1487⟩⟩,⟨⟨Z424,(R Z2034 u36 36),Z3724,Z424⟩,⟨(R u71 Z730 71),Z2383,(R Z3960 u107 107),(R u71 Z730 71)⟩,⟨(R Z1290 u18 18),(R u118 Z2900 118),(R Z4047 u127 127),(R Z1290 u18 18)⟩,⟨Z1534,Z3317,(R (R Z4166 u124 124) u127 127),Z1534⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1549,Z3327,(R (R u1 Z18 1) u5 5)⟩,⟨(R u106 Z454 106),(R u57 Z2080 57),Z3758,(R u106 Z454 106)⟩,⟨Z771,Z2392,Z3969,Z771⟩,⟨(R Z1295 u18 18),(R u57 Z2918 57),Z4054,(R Z1295 u18 18)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1638,Z3401,(R u71 (R u65 Z125 65) 71)⟩,⟨Z528,Z2242,Z3859,Z528⟩,⟨(R Z945 u91 91),Z2461,(R Z3985 u91 91),(R Z945 u91 91)⟩,⟨Z1386,(R u57 Z3111 57),Z4077,Z1386⟩⟩,⟨⟨(R u7 Z296 7),Z1869,Z3563,(R u7 Z296 7)⟩,⟨Z616,(R (R Z2327 u105 105) u125 125),Z3882,Z616⟩,⟨(R Z1027 u5 5),(R u118 Z2736 118),(R Z4010 u124 124),(R Z1027 u5 5)⟩,⟨Z1450,(R Z3234 u59 59),(R Z4101 u127 127),Z1450⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u7 Z1968 7),Z3615,(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z677 70),(R u106 Z2362 106),Z3945,(R u70 Z677 70)⟩,⟨Z1168,Z2820,Z4032,Z1168⟩,⟨Z1499,Z3277,(R Z4144 u124 124),Z1499⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1555,Z3339,(R u65 Z31 65)⟩,⟨(R u106 Z466 106),(R (R u106 (R (R Z2167 u98 98) u105 105) 106) u122 122),Z3803,(R u106 Z466 106)⟩,⟨Z792,Z2399,(R Z3973 u124 124),Z792⟩,⟨(R Z1346 u59 59),(R u57 Z2928 57),(R Z4060 u124 124),(R Z1346 u59 59)⟩⟩,⟨⟨(R u100 Z187 100),(R (R (R Z1687 u98 98) u105 105) u113 113),Z3422,(R u100 Z187 100)⟩,⟨Z553,(R u106 (R u100 Z2264 100) 106),Z3863,Z553⟩,⟨Z976,Z2486,Z3990,Z976⟩,⟨Z1390,(R u57 Z3118 57),Z4085,Z1390⟩⟩,⟨⟨(R u71 Z303 71),Z1890,Z3572,(R u71 Z303 71)⟩,⟨Z633,Z2332,Z3886,Z633⟩,⟨(R (R Z1053 u69 69) u86 86),(R u118 (R u114 Z2785 114) 118),(R Z4014 u127 127),(R (R Z1053 u69 69) u86 86)⟩,⟨(R (R Z1477 u89 89) u125 125),Z3265,(R Z4128 u107 107),(R (R Z1477 u89 89) u125 125)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u71 Z1988 71),Z3644,(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z700 7),(R u106 Z2367 106),(R Z3949 u91 91),(R u7 Z700 7)⟩,⟨Z1194,(R u115 Z2844 115),(R Z4038 u107 107),Z1194⟩,⟨Z1511,Z3283,(R Z4159 u124 124),Z1511⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1587,Z3373,(R u6 (R u1 Z36 1) 6)⟩,⟨Z484,Z2183,Z3828,Z484⟩,⟨(R u82 Z873 82),(R (R Z2431 u107 107) u127 127),(R Z3977 u127 127),(R u82 Z873 82)⟩,⟨Z1377,(R u57 Z2953 57),(R Z4064 u91 91),Z1377⟩⟩,⟨⟨(R u6 Z257 6),(R u115 (R u100 Z1775 100) 115),Z3443,(R u6 Z257 6)⟩,⟨Z578,Z2285,Z3873,Z578⟩,⟨(R u82 Z988 82),(R u123 (R u115 Z2637 115) 123),Z3998,(R u82 Z988 82)⟩,⟨Z1395,(R Z3179 u54 54),(R Z4089 u127 127),Z1395⟩⟩,⟨⟨(R u71 Z311 71),(R Z1902 u69 69),Z3579,(R u71 Z311 71)⟩,⟨(R u6 Z648 6),Z2343,Z3911,(R u6 Z648 6)⟩,⟨(R u7 Z1127 7),(R u118 Z2793 118),Z4018,(R u7 Z1127 7)⟩,⟨Z1481,Z3269,Z4132,Z1481⟩⟩,⟨⟨(R u65 Z399 65),(R u71 Z2004 71),Z3718,(R u65 Z399 65)⟩,⟨(R u71 Z721 71),(R u106 Z2374 106),Z3953,(R u71 Z721 71)⟩,⟨(R u57 Z1223 57),(R Z2885 u54 54),Z4044,(R u57 Z1223 57)⟩,⟨Z1523,Z3310,Z4163,Z1523⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1613,Z3382,(R u7 (R u1 Z99 1) 7)⟩,⟨Z500,Z2223,Z3835,Z500⟩,⟨(R (R u82 (R Z892 u66 66) 82) u86 86),Z2456,Z3981,(R (R u82 (R Z892 u66 66) 82) u86 86)⟩,⟨Z1382,(R Z3075 u59 59),(R Z4073 u91 91),Z1382⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86),(R (R u100 (R Z1849 u98 98) 100) u116 116),Z3471,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86)⟩,⟨Z599,Z2311,Z3878,Z599⟩,⟨Z1004,(R Z2721 u54 54),Z4006,Z1004⟩,⟨(R (R Z1425 u91 91) u124 124),(R (R Z3207 u122 122) u125 125),Z4097,(R (R Z1425 u91 91) u124 124)⟩⟩,⟨⟨Z315,(R u118 (R u70 Z1951 70) 118),Z3596,Z315⟩,⟨(R u70 Z668 70),Z2357,Z3940,(R u70 Z668 70)⟩,⟨(R u71 Z1150 71),Z2808,Z4028,(R u71 Z1150 71)⟩,⟨Z1488,Z3273,Z4138,Z1488⟩⟩,⟨⟨Z433,(R u100 Z2054 100),Z3727,Z433⟩,⟨(R u71 Z732 71),Z2385,Z3961,(R u71 Z732 71)⟩,⟨(R Z1291 u18 18),(R Z2910 u116 116),(R Z4048 u91 91),(R Z1291 u18 18)⟩,⟨Z1535,Z3318,(R Z4167 u127 127),Z1535⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1550,Z3331,(R u65 Z25 65)⟩,⟨(R u106 Z457 106),(R u57 Z2081 57),Z3760,(R u106 Z457 106)⟩,⟨Z775,Z2394,Z3970,Z775⟩,⟨(R (R Z1318 u89 89) u122 122),(R u57 Z2924 57),Z4055,(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1639,Z3413,(R u71 (R u65 Z126 65) 71)⟩,⟨Z533,(R (R Z2249 u36 36) u42 42),Z3860,Z533⟩,⟨Z951,Z2464,(R Z3986 u91 91),Z951⟩,⟨Z1387,(R u57 Z3112 57),(R Z4080 u107 107),Z1387⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1883,Z3564,(R u7 (R Z298 u5 5) 7)⟩,⟨Z622,(R (R Z2328 u105 105) u125 125),Z3883,Z622⟩,⟨Z1045,(R (R Z2752 u113 113) u125 125),Z4011,Z1045⟩,⟨Z1451,(R Z3236 u59 59),(R Z4123 u107 107),Z1451⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u7 Z1971 7),Z3616,(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z679 70),Z2363,Z3946,(R u70 Z679 70)⟩,⟨Z1170,Z2821,(R Z4033 u91 91),Z1170⟩,⟨Z1500,Z3278,Z4145,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1562,Z3341,(R u65 Z32 65)⟩,⟨(R Z468 u66 66),(R (R u106 (R (R Z2168 u98 98) u105 105) 106) u122 122),Z3806,(R Z468 u66 66)⟩,⟨(R u1 Z804 1),Z2410,(R Z3974 u124 124),(R u1 Z804 1)⟩,⟨(R Z1347 u59 59),(R (R u57 Z2929 57) u59 59),Z4061,(R Z1347 u59 59)⟩⟩,⟨⟨(R Z188 u66 66),Z1746,Z3432,(R Z188 u66 66)⟩,⟨Z574,(R u100 Z2267 100),Z3864,Z574⟩,⟨(R Z977 u18 18),Z2487,(R Z3995 u107 107),(R Z977 u18 18)⟩,⟨Z1391,(R u57 Z3123 57),Z4086,Z1391⟩⟩,⟨⟨(R u71 Z308 71),Z1895,Z3575,(R u71 Z308 71)⟩,⟨(R u6 Z635 6),Z2333,Z3896,(R u6 Z635 6)⟩,⟨(R (R Z1055 u69 69) u86 86),(R u118 Z2787 118),Z4015,(R (R Z1055 u69 69) u86 86)⟩,⟨(R Z1478 u125 125),Z3266,(R (R Z4129 u107 107) u124 124),(R Z1478 u125 125)⟩⟩,⟨⟨(R u1 Z370 1),(R u71 Z1999 71),Z3651,(R u1 Z370 1)⟩,⟨(R u7 Z701 7),(R u106 Z2368 106),(R Z3950 u91 91),(R u7 Z701 7)⟩,⟨Z1207,(R Z2856 u127 127),Z4039,Z1207⟩,⟨Z1513,Z3304,Z4160,Z1513⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1609,Z3375,(R u6 (R u1 Z40 1) 6)⟩,⟨Z487,(R Z2191 u59 59),Z3829,Z487⟩,⟨(R u114 (R u82 Z875 82) 114),(R (R Z2433 u107 107) u127 127),(R Z3978 u127 127),(R u114 (R u82 Z875 82) 114)⟩,⟨Z1378,Z3066,(R Z4068 u91 91),Z1378⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u115 (R u100 Z1778 100) 115),Z3465,(R u6 (R Z264 u5 5) 6)⟩,⟨Z580,Z2297,Z3874,Z580⟩,⟨(R u82 Z989 82),(R (R u115 (R Z2643 u113 113) 115) u116 116),Z3999,(R u82 Z989 82)⟩,⟨Z1412,(R Z3180 u54 54),(R Z4092 u107 107),Z1412⟩⟩,⟨⟨(R u71 Z312 71),(R u70 Z1935 70),Z3589,(R u71 Z312 71)⟩,⟨(R u6 Z651 6),Z2345,Z3929,(R u6 Z651 6)⟩,⟨(R u7 Z1130 7),(R u118 (R u114 Z2796 114) 118),Z4019,(R u7 Z1130 7)⟩,⟨Z1482,Z3270,Z4135,Z1482⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z2019,Z3719,(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z727 71),Z2379,Z3954,(R u71 Z727 71)⟩,⟨(R u57 Z1229 57),(R u118 Z2887 118),(R Z4045 u124 124),(R u57 Z1229 57)⟩,⟨(R Z1528 u86 86),(R (R Z3311 u124 124) u127 127),(R Z4164 u127 127),(R Z1528 u86 86)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1634,Z3384,(R u7 (R u1 Z100 1) 7)⟩,⟨Z501,Z2229,Z3840,Z501⟩,⟨Z898,Z2458,Z3982,Z898⟩,⟨Z1383,(R Z3077 u59 59),(R (R Z4074 u91 91) u124 124),Z1383⟩⟩,⟨⟨(R u7 Z285 7),(R (R u100 (R Z1851 u98 98) 100) u116 116),Z3472,(R u7 Z285 7)⟩,⟨(R Z602 u5 5),(R (R Z2323 u105 105) u125 125),Z3879,(R Z602 u5 5)⟩,⟨Z1013,(R Z2722 u54 54),Z4007,Z1013⟩,⟨(R (R Z1426 u91 91) u124 124),Z3231,Z4098,(R (R Z1426 u91 91) u124 124)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u7 Z1962 7),Z3606,(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z670 70),Z2359,Z3941,(R u70 Z670 70)⟩,⟨(R u71 Z1152 71),Z2810,(R Z4029 u124 124),(R u71 Z1152 71)⟩,⟨Z1490,Z3274,(R Z4139 u127 127),Z1490⟩⟩,⟨⟨(R Z443 u42 42),Z2061,Z3735,(R Z443 u42 42)⟩,⟨Z746,Z2387,Z3962,Z746⟩,⟨Z1292,(R u57 Z2915 57),Z4049,Z1292⟩,⟨Z1538,Z3319,Z1538,Z1538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1552,Z3333,(R u65 Z26 65)⟩,⟨(R u106 Z460 106),(R (R u106 (R (R Z2164 u98 98) u105 105) 106) u122 122),Z3762,(R u106 Z460 106)⟩,⟨Z781,Z2396,Z3971,Z781⟩,⟨(R Z1344 u59 59),(R u57 Z2925 57),Z4058,(R Z1344 u59 59)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u1 Z1653 1),Z3415,(R u71 (R u65 Z127 65) 71)⟩,⟨Z551,(R u106 (R u100 Z2260 100) 106),Z3861,Z551⟩,⟨Z961,Z2467,Z3987,Z961⟩,⟨Z1388,(R u57 Z3116 57),Z4081,Z1388⟩⟩,⟨⟨(R u71 Z301 71),Z1886,Z3566,(R u71 Z301 71)⟩,⟨Z625,Z2329,Z3884,Z625⟩,⟨Z1048,(R u118 (R u114 Z2780 114) 118),Z4012,Z1048⟩,⟨Z1454,(R Z3237 u59 59),(R Z4124 u107 107),Z1454⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u7 Z1977 7),Z3619,(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z691 7),Z2365,Z3947,(R u7 Z691 7)⟩,⟨Z1176,(R u115 Z2838 115),Z4034,Z1176⟩,⟨Z1508,Z3281,(R Z4146 u127 127),Z1508⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1563,Z3353,(R u65 Z33 65)⟩,⟨Z474,(R (R u106 (R Z2169 u98 98) 106) u122 122),Z3823,Z474⟩,⟨(R u82 (R u65 Z821 65) 82),Z2412,Z3975,(R u82 (R u65 Z821 65) 82)⟩,⟨Z1375,(R u57 Z2947 57),(R Z4062 u127 127),Z1375⟩⟩,⟨⟨(R u6 Z255 6),(R (R Z1769 u36 36) u51 51),Z3437,(R u6 Z255 6)⟩,⟨Z576,Z2276,Z3866,Z576⟩,⟨(R u82 Z979 82),(R u57 Z2505 57),(R Z3996 u107 107),(R u82 Z979 82)⟩,⟨Z1393,(R u57 Z3124 57),(R Z4087 u124 124),Z1393⟩⟩,⟨⟨(R u71 Z309 71),(R Z1900 u69 69),Z3577,(R u71 Z309 71)⟩,⟨(R u6 Z638 6),Z2337,Z3900,(R u6 Z638 6)⟩,⟨(R u6 Z1071 6),(R u118 (R u114 Z2790 114) 118),Z4016,(R u6 Z1071 6)⟩,⟨(R (R Z1479 u89 89) u125 125),Z3267,(R Z4130 u107 107),(R (R Z1479 u89 89) u125 125)⟩⟩,⟨⟨(R u1 Z373 1),(R u71 Z2000 71),Z3696,(R u1 Z373 1)⟩,⟨(R u7 Z703 7),Z2371,Z3951,(R u7 Z703 7)⟩,⟨(R Z1212 u86 86),(R Z2880 u54 54),Z4040,(R Z1212 u86 86)⟩,⟨Z1517,Z3305,(R Z4161 u127 127),Z1517⟩⟩⟩,⟨⟨⟨Z88,Z1610,Z3376,Z88⟩,⟨Z490,(R Z2193 u59 59),Z3830,Z490⟩,⟨(R u114 (R u82 Z880 82) 114),Z2435,Z3979,(R u114 (R u82 Z880 82) 114)⟩,⟨Z1379,(R Z3073 u59 59),(R Z4069 u91 91),Z1379⟩⟩,⟨⟨(R u70 Z273 70),(R (R u100 (R Z1846 u98 98) 100) u116 116),Z3469,(R u70 Z273 70)⟩,⟨Z590,Z2299,Z3875,Z590⟩,⟨(R u82 Z991 82),Z2665,Z4000,(R u82 Z991 82)⟩,⟨Z1413,Z3181,Z4093,Z1413⟩⟩,⟨⟨(R u71 Z313 71),(R u118 (R u70 Z1941 70) 118),Z3591,(R u71 Z313 71)⟩,⟨(R u70 Z664 70),(R Z2354 u42 42),(R Z3933 u124 124),(R u70 Z664 70)⟩,⟨(R u71 Z1139 71),(R u118 (R Z2803 u86 86) 118),(R Z4022 u107 107),(R u71 Z1139 71)⟩,⟨Z1486,Z3271,Z4136,Z1486⟩⟩,⟨⟨Z421,Z2025,Z3722,Z421⟩,⟨(R u71 Z729 71),Z2382,(R Z3959 u107 107),(R u71 Z729 71)⟩,⟨Z1269,(R u118 Z2899 118),Z4046,Z1269⟩,⟨(R Z1533 u86 86),(R (R Z3315 u124 124) u127 127),(R Z4165 u124 124),(R Z1533 u86 86)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1636,Z3385,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z525 u91 91) u107 107),Z2230,Z3854,(R (R Z525 u91 91) u107 107)⟩,⟨Z903,Z2459,Z3983,Z903⟩,⟨Z1384,(R u57 Z3106 57),(R Z4075 u91 91),Z1384⟩⟩,⟨⟨(R u7 Z286 7),Z1852,Z3512,(R u7 Z286 7)⟩,⟨Z610,(R Z2324 u105 105),Z3880,Z610⟩,⟨Z1019,(R u118 Z2729 118),Z4008,Z1019⟩,⟨Z1428,(R Z3232 u59 59),(R Z4099 u124 124),Z1428⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u7 Z1965 7),Z3613,(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z674 70),(R u106 Z2360 106),Z3943,(R u70 Z674 70)⟩,⟨(R u71 Z1153 71),Z2814,Z4030,(R u71 Z1153 71)⟩,⟨Z1494,Z3275,Z4142,Z1494⟩⟩,⟨⟨(R Z446 u42 42),(R u57 Z2076 57),Z3739,(R Z446 u42 42)⟩,⟨Z758,Z2388,Z3963,Z758⟩,⟨(R Z1293 u18 18),(R u57 Z2916 57),Z4050,(R Z1293 u18 18)⟩,⟨Z1541,Z3320,Z1541,Z1541⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1679241 ok1679241)
