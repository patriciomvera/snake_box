import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s1691866 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 66524279021593) (lf 139103053717661) (lf 3162407)) (node (lf 83418980840616371454885892) (lf 4765294659) (lf 130857454813382) (lf 1187845)) (node (lf 2617548835) (lf 5436448837) (lf 1974511) (lf 131957099724906)) (node (lf 16040452267) (lf 999917878962176198) (lf 136905641238745) (lf 16040452267))) (node (node (lf 1122439) (lf 136901614280857) (lf 14967038111) (lf 3342661)) (node (lf 100615582834835) (lf 55531042021443) (lf 16175145189) (lf 16912523388)) (node (lf 99517145063587) (lf 14027448523) (lf 958515) (lf 99517145063587)) (node (lf 12282405043) (lf 14564384981) (lf 114852675792889672121417788) (lf 12282405043))) (node (node (lf 1695889) (lf 68723570860085) (lf 15772459235) (lf 3375461)) (node (lf 7969822190145161576584) (lf 13893181639) (lf 109412288167125515646877738) (lf 16644104312)) (node (lf 22542605918217) (lf 5839151123) (lf 2007157) (lf 22542605918217)) (node (lf 103916265447603) (lf 16711885001) (lf 15973728446) (lf 103916265447603))) (node (node (lf 10134659219) (lf 12819292335) (lf 107598678076773038304034852) (lf 3424633)) (node (lf 12684861595) (lf 8560262138234951729288) (lf 139104396091627) (lf 109962437656616)) (node (lf 129205167055019) (lf 102762974726248130400518164) (lf 16980549845) (lf 129205167055019)) (node (lf 105015777091735) (lf 68725718605909) (lf 3383707) (lf 105015777091735)))) (node (node (node (lf 1335443) (lf 136901614297269) (lf 52232909938719) (lf 3375413)) (node (lf 117110136316053) (lf 13356277955) (lf 130857051930790) (lf 11275378728)) (node (lf 11476983971) (lf 7315628109) (lf 1958063) (lf 11476983971)) (node (lf 62125695688745) (lf 999917328870719638) (lf 136905573990584) (lf 62125695688745))) (node (node (lf 40134926082057) (lf 9150418326558640242840) (lf 122060556402896) (lf 3391829)) (node (lf 7895918115861830975622) (lf 55531042086981) (lf 16712081641) (lf 10201653272)) (node (lf 6641602578041397330052) (lf 16040714439) (lf 1007667) (lf 6641602578041397330052)) (node (lf 12550856883) (lf 14564384969) (lf 139104664395965) (lf 12550856883))) (node (node (lf 1433759) (lf 16980091067) (lf 1859747) (lf 3506533)) (node (lf 120409073885339) (lf 14430101703) (lf 1071986469458690250) (lf 12080783412)) (node (lf 101716168335525) (lf 14698586323) (lf 8121131061) (lf 101716168335525)) (node (lf 103916265447573) (lf 9150562459341049888920) (lf 3187075) (lf 103916265447573))) (node (node (lf 12013723795) (lf 1564831) (lf 134705812644037) (lf 3187075)) (node (lf 4228128799) (lf 58829979623499) (lf 139104396091621) (lf 102266661453876)) (node (lf 3288703013) (lf 121510599237781) (lf 16443416757) (lf 3288703013)) (node (lf 828762948696850582) (lf 68725718556749) (lf 3326221) (lf 828762948696850582)))) (node (node (node (lf 1089541) (lf 101717107875993) (lf 14967070879) (lf 3359031)) (node (lf 7822230220957683957892) (lf 13624729795) (lf 62129454227497) (lf 13422862408)) (node (lf 29139809902627) (lf 15906480331) (lf 111225898279994892218925104) (lf 29139809902627)) (node (lf 1466419) (lf 48934106603545) (lf 8389615675) (lf 1466419))) (node (node (lf 1679505) (lf 105016045559963) (lf 122060287901856) (lf 3359063)) (node (lf 84628054252200188107210772) (lf 125908377215173) (lf 16712016041) (lf 12483354682)) (node (lf 10846892702916925472774) (lf 14027432137) (lf 111830139851395718072385586) (lf 10846892702916925472774)) (node (lf 12550824083) (lf 119311441666201) (lf 139104597278908) (lf 12550824083))) (node (node (lf 1187857) (lf 16980091053) (lf 59930162520133) (lf 3457393)) (node (lf 837756402579759250) (lf 40136939708425) (lf 1071985919098699946) (lf 14228267092)) (node (lf 8560118005452542083208) (lf 14698569923) (lf 7852564565) (lf 8560118005452542083208)) (node (lf 9002857885867424759956) (lf 122610379350227) (lf 3293443) (lf 9002857885867424759956))) (node (node (lf 1220629) (lf 12819292335) (lf 9003074085041039229092) (lf 3416479)) (node (lf 10671579287) (lf 129207314784459) (lf 139104127590573) (lf 138550948364346)) (node (lf 15906250925) (lf 9002984002601856041108) (lf 7986667575) (lf 15906250925)) (node (lf 31339772813337) (lf 121510733455565) (lf 3326223) (lf 31339772813337)))) (node (node (node (lf 1220741) (lf 12416622745) (lf 14967070935) (lf 3359035)) (node (lf 47830836387863) (lf 8338874188302428700867) (lf 66528037642313) (lf 15301910628)) (node (lf 55528357437477) (lf 15906480325) (lf 1085497268139327664) (lf 55528357437477)) (node (lf 3557187603) (lf 66526426865737) (lf 2072701) (lf 3557187603))) (node (node (lf 918828892453732484) (lf 846779546229620890) (lf 6778806307) (lf 3359067)) (node (lf 119309428007061) (lf 8412670172895966150788) (lf 132506789159081) (lf 14630838362)) (node (lf 11745419427) (lf 6107603027) (lf 1859795) (lf 11745419427)) (node (lf 93091568025198314593337364) (lf 14564368537) (lf 1949918) (lf 93091568025198314593337364))) (node (node (lf 1712273) (lf 1564735) (lf 107598678076773038304280612) (lf 3473779)) (node (lf 4093878293) (lf 128107132035269) (lf 68726792478821) (lf 15704662122)) (node (lf 10994520702001000833058) (lf 102762974726248130400632900) (lf 16712114405) (lf 10994520702001000833058)) (node (lf 93696104730989123407855654) (lf 990912328639266970) (lf 3416479) (lf 93696104730989123407855654))) (node (node (lf 29139004497941) (lf 855787295642878112) (lf 15638225095) (lf 3383707)) (node (lf 1318945) (lf 981897982156300482) (lf 9298240007367613317292) (lf 128658162139236)) (node (lf 7449485359) (lf 103367511432038939215151174) (lf 113643749955258445950812216) (lf 7449485359)) (node (lf 66524279136281) (lf 16980353237) (lf 3178785) (lf 66524279136281))))) (node (node (node (node (lf 1204359) (lf 12416639157) (lf 9298154428528259072156) (lf 3309863)) (node (lf 117108257235091) (lf 5033730115) (lf 130857454813350) (lf 1089553)) (node (lf 3422855203) (lf 6241787981) (lf 1958123) (lf 138554169589866)) (node (lf 12819226791) (lf 999917878962176150) (lf 136904835801273) (lf 12819226791))) (node (node (lf 1237127) (lf 12416524441) (lf 14967087321) (lf 3162443)) (node (lf 118209782161559) (lf 46734412161093) (lf 16712016101) (lf 1187847)) (node (lf 125905424130211) (lf 13893198023) (lf 974931) (lf 125905424130211)) (node (lf 12550840499) (lf 119311441764553) (lf 114852565098911132447113276) (lf 12550840499))) (node (node (lf 1302663) (lf 68723570860077) (lf 15369789603) (lf 3391845)) (node (lf 7969822190145161560200) (lf 14430052551) (lf 131407546245347) (lf 16912539772)) (node (lf 89464347826474012186542088) (lf 6107586627) (lf 8389599349) (lf 89464347826474012186542088)) (node (lf 101716973740197) (lf 14564270233) (lf 15973728446) (lf 101716973740197))) (node (node (lf 10403094675) (lf 12819292319) (lf 128108474425541) (lf 3449251)) (node (lf 14832345243) (lf 8560262142083443769480) (lf 139104127639781) (lf 125355600674856)) (node (lf 129205167022243) (lf 117112149942421) (lf 16980549813) (lf 129205167022243)) (node (lf 105015642841239) (lf 51133398294557) (lf 3178765) (lf 105015642841239)))) (node (node (node (lf 1597587) (lf 12416639145) (lf 1576312102422429726) (lf 3391797)) (node (lf 117110136348821) (lf 13624713411) (lf 1908841) (lf 12080685108)) (node (lf 12013854883) (lf 100344827939109294114947140) (lf 1974385) (lf 12013854883)) (node (lf 62125695672361) (lf 1777753) (lf 136904768684216) (lf 62125695672361))) (node (node (lf 9887797121271134814212) (lf 33539064487963) (lf 999920078052524192) (lf 3424597)) (node (lf 7896026205551489900678) (lf 97926681079912863791333380) (lf 16175145161) (lf 11275395112)) (node (lf 8412490009117514285188) (lf 16040845519) (lf 811091) (lf 8412490009117514285188)) (node (lf 12282388643) (lf 16711885015) (lf 139104127525053) (lf 12282388643))) (node (node (lf 1695903) (lf 139100906021045) (lf 15772442819) (lf 3359083)) (node (lf 120407194820755) (lf 7896134315035445444742) (lf 1071986469458690218) (lf 12215001142)) (node (lf 128105521160359) (lf 14295916739) (lf 8389566565) (lf 128105521160359)) (node (lf 103915996881045) (lf 1794139) (lf 3195139) (lf 103915996881045))) (node (node (lf 14161207443) (lf 12819325111) (lf 128108474179749) (lf 3219847)) (node (lf 6375612447) (lf 12175328513094859710530) (lf 139104396091597) (lf 102266795671606)) (node (lf 4094009381) (lf 9003002018649834406084) (lf 9298276040562678857908) (lf 4094009381)) (node (lf 855785096552431766) (lf 68725718556701) (lf 3162383) (lf 855785096552431766)))) (node (node (node (lf 303109) (lf 136901614297257) (lf 1827031) (lf 3408183)) (node (lf 7822230220957885309060) (lf 14161600707) (lf 66527500738633) (lf 14228168788)) (node (lf 55528088969251) (lf 14027432133) (lf 8892402629997261095088) (lf 55528088969251)) (node (lf 3691421747) (lf 66526426882121) (lf 8255266907) (lf 3691421747))) (node (node (lf 1417373) (lf 105015911276699) (lf 120960776274080) (lf 3408215)) (node (lf 84628054252196339615170568) (lf 7822338331541218279556) (lf 15638012073) (lf 13422878792)) (node (lf 11342766243) (lf 16174948553) (lf 2007267) (lf 11342766243)) (node (lf 1482805) (lf 136903762043033) (lf 139104060407996) (lf 1482805))) (node (node (lf 1187977) (lf 16980091037) (lf 57731139018789) (lf 3482023)) (node (lf 981871590655615122) (lf 119310502125765) (lf 1941613) (lf 14362484822)) (node (lf 8560118009301034123400) (lf 14698569875) (lf 7852564533) (lf 8560118009301034123400)) (node (lf 9002839869819446395028) (lf 999920078253867210) (lf 3318163) (lf 9002839869819446395028))) (node (node (lf 29138736029715) (lf 12819292319) (lf 9003056068993060733092) (lf 3441021)) (node (lf 12819095707) (lf 120410416439491) (lf 8855504637150434525356) (lf 125357748158536)) (node (lf 12684992677) (lf 9003002017000365523092) (lf 2039929) (lf 12684992677)) (node (lf 66524279136309) (lf 139103053766869) (lf 3178773) (lf 66524279136309)))) (node (node (node (lf 1351813) (lf 16711622837) (lf 14967070927) (lf 3391803)) (node (lf 47832447000599) (lf 1613893) (lf 66528037642281) (lf 15704563818)) (node (lf 55528894308389) (lf 15906611405) (lf 974965) (lf 55528894308389)) (node (lf 3959873587) (lf 48933972287513) (lf 114852675792889672658419804) (lf 3959873587))) (node (node (lf 9961593105864873607174) (lf 855786745484361882) (lf 7181459523) (lf 3391835)) (node (lf 6789122479188201341064) (lf 1630279) (lf 9150666052578913616040) (lf 15301927012)) (node (lf 12282290339) (lf 5704933443) (lf 1859763) (lf 12282290339)) (node (lf 93091568007182266614972436) (lf 136903762026697) (lf 1949886) (lf 93091568007182266614972436))) (node (node (lf 1204243) (lf 34638576148511) (lf 107598382910851810972958756) (lf 3252619)) (node (lf 6241624093) (lf 128107668906181) (lf 59930565189709) (lf 16107315312)) (node (lf 129204361732267) (lf 102762089264516544363790356) (lf 16712114389) (lf 129204361732267)) (node (lf 93696104730989123407855638) (lf 999919527894007962) (lf 3449251) (lf 93696104730989123407855638))) (node (node (lf 46731190542357) (lf 104466222547104) (lf 16040927431) (lf 1105925)) (node (lf 1297054836638056464) (lf 1053955576194228418) (lf 1957999) (lf 131956697071716)) (node (lf 7449468971) (lf 103367511432038939215151126) (lf 113643491687329514818043960) (lf 7449468971)) (node (lf 31339638497305) (lf 16980353229) (lf 3211553) (lf 31339638497305))))) (node (node (node (node (lf 1335431) (lf 101717107974313) (lf 1826911) (lf 3457321)) (node (lf 117110136283283) (lf 5033746499) (lf 127558517047462) (lf 1187973)) (node (lf 6644097059) (lf 6241755205) (lf 16040943791) (lf 138555109113976)) (node (lf 16040452263) (lf 972895731106496662) (lf 136905574121688) (lf 16040452263))) (node (node (lf 1368199) (lf 16711622825) (lf 14967087265) (lf 3457357)) (node (lf 118209782145171) (lf 55530505183301) (lf 15638241481) (lf 1105937)) (node (lf 125906229436579) (lf 14966972619) (lf 974899) (lf 125906229436579)) (node (lf 12148170915) (lf 136903762043093) (lf 114852675792886373586534460) (lf 12148170915))) (node (node (lf 1433735) (lf 68723570860061) (lf 1925347) (lf 3424613)) (node (lf 1269787) (lf 13893165251) (lf 131407546245291) (lf 10201735192)) (node (lf 89464347826477860678582280) (lf 6107586579) (lf 8121131109) (lf 89464347826477860678582280)) (node (lf 103915996995733) (lf 16711884953) (lf 70926889590897) (lf 103915996995733))) (node (node (lf 14161191059) (lf 1564855) (lf 130307766132933) (lf 3473785)) (node (lf 12684861589) (lf 8560262142083443753096) (lf 139104127639757) (lf 131952670539816)) (node (lf 837765199746654370) (lf 121510599237829) (lf 16443547861) (lf 837765199746654370)) (node (lf 855785096552530086) (lf 68725718605901) (lf 3195149) (lf 855785096552530086)))) (node (node (node (lf 1597603) (lf 12416639129) (lf 14967070935) (lf 3473717)) (node (lf 6641530511650192507012) (lf 14161584323) (lf 66528037642341) (lf 12214902838)) (node (lf 8338730055520019054755) (lf 13758980293) (lf 111225898279995991999184976) (lf 8338730055520019054755)) (node (lf 16174686377) (lf 48934106603593) (lf 8389615723) (lf 16174686377))) (node (node (lf 1286289) (lf 94905178124558541550665770) (lf 122060556402848) (lf 3473749)) (node (lf 7896026205551422750854) (lf 125908377182403) (lf 16175145129) (lf 12080701492)) (node (lf 1368103) (lf 62127843434569) (lf 811059) (lf 1368103)) (node (lf 12282388627) (lf 14564384921) (lf 139104597410012) (lf 12282388627))) (node (node (lf 1695919) (lf 139100906021037) (lf 15772442787) (lf 3391851)) (node (lf 120409073901723) (lf 1646665) (lf 1071986469458493610) (lf 12483436602)) (node (lf 6789194545579406164104) (lf 14295916691) (lf 8389566549) (lf 6789194545579406164104)) (node (lf 6936804533563976614036) (lf 104576584825608357357961290) (lf 3219847) (lf 6936804533563976614036))) (node (node (lf 12013756563) (lf 12819325103) (lf 130307497435301) (lf 3375485)) (node (lf 2080595991) (lf 120410416455883) (lf 139104396091565) (lf 117659958689846)) (node (lf 7315365933) (lf 8117540287063797563540) (lf 8121147479) (lf 7315365933)) (node (lf 855784546461073558) (lf 14832853205) (lf 3211535) (lf 855784546461073558)))) (node (node (node (lf 565253) (lf 136901614297241) (lf 1827023) (lf 3506487)) (node (lf 1237015) (lf 15235342531) (lf 66527500738601) (lf 14362386518)) (node (lf 55528894275619) (lf 15906513101) (lf 1085498367919390896) (lf 55528894275619)) (node (lf 3959857203) (lf 48934106505241) (lf 8255266875) (lf 3959857203))) (node (node (lf 1679517) (lf 855787295844221098) (lf 1859683) (lf 3490135)) (node (lf 84628054252200188107210760) (lf 8412634141899923931268) (lf 132506789388489) (lf 14228185172)) (node (lf 12282306727) (lf 1728595) (lf 2007251) (lf 12282306727)) (node (lf 93089501971846011145191444) (lf 14564368585) (lf 1139544861982818492) (lf 93089501971846011145191444))) (node (node (lf 1319057) (lf 139100905971869) (lf 59930162274341) (lf 3359091)) (node (lf 4093878299) (lf 128106595147973) (lf 62129722712165) (lf 14630920282)) (node (lf 8560118009301034107016) (lf 8043744303020015894674) (lf 7852433461) (lf 8560118009301034107016)) (node (lf 9002857884217955877012) (lf 999920078253867162) (lf 3326211) (lf 9002857884217955877012))) (node (node (lf 46730922074131) (lf 12819341497) (lf 9003074083391570215076) (lf 3473789)) (node (lf 12819095703) (lf 129207314800843) (lf 9298240007368015970476) (lf 131954818023496)) (node (lf 15906218149) (lf 9003002018649834291348) (lf 113643749955258445950943320) (lf 15906218149)) (node (lf 31339772715033) (lf 121510733455517) (lf 3375385) (lf 31339772715033)))) (node (node (node (lf 1613957) (lf 101716973658265) (lf 14967070879) (lf 3350935)) (node (lf 47832446984211) (lf 46734143692867) (lf 62129453998121) (lf 16107217008)) (node (lf 55528894341157) (lf 5302214727) (lf 958563) (lf 55528894341157)) (node (lf 3691405347) (lf 66526426865689) (lf 114852675792889672658419772) (lf 3691405347))) (node (node (lf 1302673) (lf 1548349) (lf 7181459491) (lf 3342687)) (node (lf 7969714099905612644488) (lf 47833655337027) (lf 58830516477995) (lf 15704580202)) (node (lf 1384489) (lf 6107619411) (lf 1728691) (lf 1384489)) (node (lf 93091568025196665124454420) (lf 119311307448473) (lf 1818814) (lf 93091568025196665124454420))) (node (node (lf 1543675923) (lf 12819325111) (lf 107598678058756990325784612) (lf 3375481)) (node (lf 10805813403) (lf 7969930299079227113608) (lf 68727060930661) (lf 16644186232)) (node (lf 129205167038635) (lf 102762974726248130400632852) (lf 16712114357) (lf 129205167038635)) (node (lf 93696104703966975552176150) (lf 1810525) (lf 3482023) (lf 93696104703966975552176150))) (node (node (lf 46732801155093) (lf 104465954111648) (lf 16040878279) (lf 1089543)) (node (lf 10805813401) (lf 1053962173398221003) (lf 16175194347) (lf 136354743648356)) (node (lf 4228243495) (lf 103367511405016791359471638) (lf 113643749955258445145505848) (lf 4228243495)) (node (lf 66524279119913) (lf 16980353181) (lf 3178789) (lf 66524279119913))))) (node (node (node (node (lf 1597575) (lf 101717107974297) (lf 52232909938767) (lf 3162411)) (node (lf 117108525703317) (lf 6644392003) (lf 130857454583974) (lf 10201636888)) (node (lf 12013838499) (lf 7315497029) (lf 1958095) (lf 12013838499)) (node (lf 16040583343) (lf 999917878962077846) (lf 136905574121656) (lf 16040583343))) (node (node (lf 1630343) (lf 16711622809) (lf 14832771233) (lf 3375445)) (node (lf 6715326495144419672198) (lf 55531042054213) (lf 15638241449) (lf 1187975)) (node (lf 125906229469349) (lf 16040714443) (lf 1007699) (lf 125906229469349)) (node (lf 12148170899) (lf 119311441764505) (lf 139104664527037) (lf 12148170899))) (node (node (lf 1695879) (lf 12685107381) (lf 1859779) (lf 3457381)) (node (lf 120407060603027) (lf 14430036163) (lf 129207851638955) (lf 11275477032)) (node (lf 89464347826477860678565896) (lf 14430150867) (lf 8121131093) (lf 89464347826477860678565896)) (node (lf 103916265447589) (lf 136903761928345) (lf 3162371) (lf 103916265447589))) (node (node (lf 10403111059) (lf 1564847) (lf 130307766132901) (lf 3506553)) (node (lf 14832345237) (lf 1663051) (lf 139104127639725) (lf 100067638165556)) (node (lf 1053937981860438178) (lf 134705007239381) (lf 16443547829) (lf 1053937981860438178)) (node (lf 855785096552530070) (lf 68725718605853) (lf 3244301) (lf 855785096552530070)))) (node (node (node (lf 873787397950718084) (lf 16711622839) (lf 1827035) (lf 3506485)) (node (lf 7822122132367603810436) (lf 15235326147) (lf 62129454227529) (lf 12483338298)) (node (lf 1351717) (lf 14832738507) (lf 111225898279995991999184944) (lf 1351717)) (node (lf 8855234388183685070992) (lf 66526426882133) (lf 8389615707) (lf 8855234388183685070992))) (node (node (lf 1417361) (lf 94905178124558541550665754) (lf 122060556337312) (lf 3490133)) (node (lf 1253401) (lf 117111747322053) (lf 16712016073) (lf 12214919222)) (node (lf 30239724216359) (lf 14027448521) (lf 679987) (lf 30239724216359)) (node (lf 12550824099) (lf 136903762043081) (lf 139104597409980) (lf 12550824099))) (node (node (lf 927837191354318982) (lf 16980091061) (lf 1876069) (lf 3441009)) (node (lf 120409073868947) (lf 44535120453701) (lf 1062978719843958954) (lf 13422960712)) (node (lf 8560081976655523119240) (lf 14698602707) (lf 8389566517) (lf 8560081976655523119240)) (node (lf 9002857885867424759972) (lf 104576584825608357357961242) (lf 3227907) (lf 9002857885867424759972))) (node (node (lf 14161240211) (lf 12819325087) (lf 9003074085041039229124) (lf 3391869)) (node (lf 6375858207) (lf 120410282221763) (lf 139104127590605) (lf 128655343566906)) (node (lf 15906218155) (lf 9003002018649834406036) (lf 8121147447) (lf 15906218155)) (node (lf 1515577) (lf 16980353243) (lf 3244303) (lf 1515577)))) (node (node (node (lf 1122437) (lf 12416622761) (lf 1826975) (lf 3522871)) (node (lf 47830433718291) (lf 14161633475) (lf 57731139051561) (lf 14630821978)) (node (lf 29140078370853) (lf 14832738501) (lf 1085498367650955440) (lf 29140078370853)) (node (lf 3557187619) (lf 66526426882073) (lf 8255135803) (lf 3557187619))) (node (node (lf 1679533) (lf 855787295844221082) (lf 7181475939) (lf 3539287)) (node (lf 88520954912905) (lf 8412670170696942895236) (lf 136905372803273) (lf 14362402902)) (node (lf 100617059360931) (lf 5839167571) (lf 2007219) (lf 100617059360931)) (node (lf 93091568025198314593337380) (lf 16711885013) (lf 16040845503) (lf 93091568025198314593337380))) (node (node (lf 1450129) (lf 9298010295745849426076) (lf 107598678076773038304280644) (lf 3391859)) (node (lf 2214830101) (lf 128107668906183) (lf 68727060930667) (lf 15302008932)) (node (lf 1400875) (lf 1744981) (lf 16980582645) (lf 1400875)) (node (lf 9002857885867424645268) (lf 999920078253801626) (lf 3350935) (lf 9002857885867424645268))) (node (node (lf 46732801122323) (lf 12819308705) (lf 16040927459) (lf 3506557)) (node (lf 14966841503) (lf 129207314768067) (lf 9298226494919463764140) (lf 136353669906516)) (node (lf 15906349229) (lf 1761367) (lf 113643749955258445950943288) (lf 15906349229)) (node (lf 66524279136297) (lf 139103053766813) (lf 3490073) (lf 66524279136297)))) (node (node (node (lf 1105927) (lf 136901614280873) (lf 14967038159) (lf 3547567)) (node (lf 47832447049751) (lf 55530236715075) (lf 66527500509225) (lf 16644087928)) (node (lf 88253503491431971867082756) (lf 6375989319) (lf 958547) (lf 88253503491431971867082756)) (node (lf 3691405331) (lf 66526426767385) (lf 114852675792889672658288700) (lf 3691405331))) (node (node (lf 1433745) (lf 33539064504365) (lf 1876195) (lf 3514795)) (node (lf 7969822186296669536392) (lf 47834058006599) (lf 109412288176133265261609034) (lf 16107233392)) (node (lf 31338833174565) (lf 5839151171) (lf 134155586912434) (lf 31338833174565)) (node (lf 93091568025198314593222676) (lf 136903762026649) (lf 15973728446) (lf 93091568025198314593222676))) (node (node (lf 1812127763) (lf 1564859) (lf 107598678076771388835266596) (lf 3408249)) (node (lf 10537361557) (lf 8560226109437932765320) (lf 68727060930605) (lf 16912621692)) (node (lf 129204361715875) (lf 102762974708232082422267924) (lf 16980549861) (lf 129204361715875)) (node (lf 105015777091751) (lf 51133398294605) (lf 3514795) (lf 105015777091751))) (node (node (lf 46732801187861) (lf 103366442483872) (lf 15235342503) (lf 1106053)) (node (lf 1319065) (lf 7315497035) (lf 16175194347) (lf 138553766936676)) (node (lf 12819226795) (lf 103367511432038939215052822) (lf 113643749955257345633878072) (lf 12819226795)) (node (lf 66524279119897) (lf 139103053717709) (lf 3227941) (lf 66524279119897))))))
set_option maxRecDepth 524288 in
private def p1691866 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x158c36485570f6a1b723e9c1ef07161f4632e87b580b2015c13286cb0ade1d1c245848d0f85192e2ca87b487ef097c13285b90d9a1b2c0ca856f0e8214c436a833708321b4a1d8c4d505af140436d42298c86182c36e86cb0ade10dc32a86c90d9a06543a086d50a620cdc369864b0c22015c029803d097e05ec17386cf07621b1403e81f103b206ec096810f0452053c16b83f68f9f015c02a827a8afb15f433047c982a604d436547c5866e01f41ae43e789660804363417b89260a9c22b415982f605620e6c6df0a820e2c36c8057039a1b742ad855d0b0215641d583c1078a1b4436487a30dae1b4c36786c50db610dc26c82a7066e123c03e83678ebe115a0e6c36700b2015421787ad039a1f242b286d1066e0f9a33bc2bb05360b7a1f3c1cd0f921594368848b06ce016402a842f0dbe0e2c02b840f0daa0f8433b86c507861f1436741cd86ce016402a842f080a1b6436f858d0a820e2c351868100a207343688565074215a41dc83b50dae1b4c36486c50d9e10dc26c856d03fe1d1c32e865f0bc2176431886430cde115c22c87b7053e045408e840f0daa0cf41f3837b0bc6025c38dc5c90e3507361b3805900aa10bc36c86df039a1f061f087b3881e1b520e6c405039a1eb620986d28c571b5c2b386c8839b16342a0838b00b2015c0e686c507861b3c3d886d70f82134c26b86db094214620e6c56d066e16342a085370f7e1f3c364865d0cbe159c2f085d90dae18c431486430cde10dc26c837b06ba11642d1809b00e2043c11e86cb040607321b3c6d90dbe16342a0838b0d461a0402883dd06ce1b4421187ad0dba1ecc36783a907861b4c36283370ada19dc3df86c90ace1b5c21b84d90c560d641ae82a9054201ec03a87cf0cba197c2f085d90caa190c337853108b2168c081816b0e311f3e02b80550af61f360f781f90f7518ae02b80550c5218ac2ec85db0cbe19cc2bd85a303de08f413f47bf8f7e01f43e3c7c70ccd19de36c86df0b1a150402c805709161f242b386c90cee134c26b87cb8a321b6a3e4c48b00ae1b5c3d1848d0db519de3db807d0cee1f1e3b0835c8f67016402b87b309161f1624c87c38e961b6a3d9c6d90b1a15041c587b30f621f0436b47ad86ce1b443d283370f591f062a0838b0ab2159c36e86c90f6e19bc33985d90bb6197c31587bf0a4615b41ae86d300fa0eb436247bf80ae01543a381ef0f7b07cc3ddc6cb0f73099413e47b780ae01542d1823d048209ec3dac25f0d991ece36c805900ae134c26b86db0a3215041c586d90b021b743d884a10dad1ec62c6805700aa10dc26c82a708ae190c32286470bb2176c2ee865f0ce618b42d18359047a148c3d7c57b03de09fa3d6c3670da215041c586d900ae0f742ab85810ab21b7c36b87a30782136421b86db0d9e123c15384570eba0d621f3c3e507ce00aa3aac75508b11dce145830d057113ae1a483d4814f1584053876309d61dca053c5610b6216bc200876880d301a405347ab84161ea609a81528ec7094c3b146f38de61e9e1fd84ef0b591bce27885ad0b5e0ff43b146e58b7216f413483288dc70c5c15946e1862e0ae224ec6e5093a1b8424886f2893b127424786e28f4b015402c86d3075610c23d1c02f0062016427b85188dcb1b9437d46f5887e11ca372c6f5092e1b921fbc34f07b60f4c1c4806707ee03423d0c2650b791e7e111879d81fe03023cdc6810cf61424283804e884f1cbc2ba4375884e0dd23ccc7570cbd1e5e2ef86668f2b157411085888c7b19e431845f18346091c0e745d78c7a00ec2eb85f08f0b0d3c3c24793849e16c23c0c75f0e891da6275878088c309943b4445b88b614742304791835209ac11b441f883e1e3e28385b88307060c027478d895216123c5c2090aba16223c4c55d043616223c3c6710c151e1620683828f0719c4321478189da00e23bfc63f0bed147e2ed866086b70d6c28f83608efb150c2bc477b8ada15e23bcc5dd0c0913c627880388eef12c411285868eeb14042dd477387fe16b23b8c65f0edf19c4337476d8bb219bc2cf476b8436161a386c25f0e191da60d0820303cd1d9e1a383a108260e0a3b2c34907da0f523b1c25100711d862ef862e8ebf0d7c3aec6470ca618b23adc62f0eb318fc30747578ce218a23aac7290c19198e33086630c9d148620c8388837f06b40d5800e836b06d429081be8ea70b0c1d1475185620b923a7c2030e910e8e1a383a307091d3621f84a509091d2e28085168e5b1cb43054749849e09fa3a3c5490af51d162a882a708b91d0e1e285888e83164c19c85308e670c3c399473788e611c418c82b286530ca439b473f8a120ca4027473d8a8e15d239dc6290c860d7c22e8071021e075239cc43709b212fa39bc187009d1cd6224800e8e670c442d647318abe110c29f472f8c861cb6338865e884309bc21085c28e57033c1ea47298bba191a393c09b03b51c8e1bd835d0e4618c2392c4450a7d1c8e2f086268e2f000408e87168e430d4c1a8800e8e3f132c2688177062200e238ec02b0b9a179238dc5c700011c6600087178056171c38ac6690bc51c4e33485c68e2319e430844e589ce139401c470f85ea106c1e9470d8346091c11b470b8a9206da384c2f3053117b601d85cb0cd617b22bfc5ed007515f62cd85db0ce5146e2bf851b0af91c1e2a2848d0aed) (q (ReplayFast.packedGroup 6 0x43c02b80550102035c36381010ade1b2c10587b88203151408081ef0af604c6245848d033d040602b805500a60554245857b04fe093c30586c881af151402b805502361254364824f0f5e093c02b80550ade1b2c101827e8103043c227805700aa00c401786df09ee035c363811b01021b242b780eb8d960994101827c81af015c02980d70ade04c206bc5450762015c029857b0aea07bc2e28155095a1b6a040c54500ae015424a857b03de07dc3dd405b8db210dc0e686430cae19bc08086c702361b241d286dd0a8a125426d856d00b603ac040823d0392080c12782470d961b7c366858d09b20a7c22b85a3066a1302040c1010d8e03ac08d86c9010208643624081874a1b742a2838b09b615b408086c7092a03ac0f7857b0cce177c2fb865d0bc2184402d835702361b240898657021e1b6421b81cd0d461a041ad81d5032206840d186cb067e0d0404d81dd0002092c0a085c7016a172406b808086b70e9436e85450716136c2b681010d8e125407581ef0af6199c2ef85f700b6046c36480710496026c10186ca849707bc1c580b300520ed436740eb80b60e9436e84db0ada0ddc08086c7092a151408d86c9021e07341c580eb0d8a08042bd865d0cce17842ef86110bee092c0e781d70322068403886cb013607740a080b284970e9436e854502021b1c33786d9047a092c1ad86df0b1a13642d1435b82360cee12786c8849708f408086c702361b241d286dd0cde0f7412780b881d70154029803d0d4e02240e980bb034e068405640b98a8a113c36c805900ae0154018802f0dbe13dc2c684530b8a1b6c217827d0b6e145202dc3a50dba136c08086c7092a151408d86c90226046432b86430c52043c36c8437039a0e2c36883370346016c25f81cf054e1b3c1e186c50402092a02dc6d9039a18a432b81010d8e0464089811b0d920e9426d86430dba151424a86d106b610dc19b81a30ada043c1c586a30d0201440208031005a1a140f780eb0dbe02e4362833b07ba0fac0ea873b011e0a84005805b00ca018c00082fb0b8e17242f1802b07c60f6436a433b86b60cec1ae82a100e90fae36c86290c86040436381190226046c36483a50dba125426d81ef049703ac12786de81d715141c5856d0af6199c2ef85f70cba178431886d106b60cdc21b86a30d02014426c845702f60a8436783c30d8a01d41ae83eb0056178c2f285c90b9a171c2fd8001012e0dec05880eb01f502e605c820703aa092c36544db8da60eb432183a502021b1c08c81130da6136c36886290d8a1b1c36e84950a8a1b641c5805900aa0ea436782a706760f74209842e89b70e8436944c187ba0a6c1b9445389b216720d2c1a5034e003a1adc43709b60aa422b433b886e115c1ad835909b60cea1d2c1010d8e046c36481130232195c3218629021e1b6421b81cd0716114c10d84c10da60ebc1d983a50d9e1b1436884970aa2115c26984d909b61b7c2d683dd06b60d6419dc33b00e913060e6838b0db20b4425fc4370aa20cdc0d1835f00e2074a229c45308ab0f0436741a38342068c2b886ca80eb1a8c340805100ea01ec38c4453854e0b461db86d0854b12a4117424b84961b3414fc5950507066c29841a38322068c29885950d990406087805700a6040436e8159896208940aa41018c861b642a2810102b205a40cfc22f0db505e602c805709a614620b4c545086e1354246845682b310dc24584ad08ae135436d4101821e1b6402b80530e16067c36d810102631b2c09a820b0299040e33585ca82030e2c22985450ade15d433385df0bee19842ed864f0cba1784318861108aa04f43268643086e1a8c340815909661b3c0bd82a5053e1b441dc83a10d8a1b4c0fc809b02020774297819306fa040c16781690a21040604d86a30d020144080828306fa0b3c16885110a1a02cc05a816902f2035c098802b0e2a1802141c6a30d0214bc1a081db000205f42e881310ba6180a0acc29b021e0e2c02c805700a6053c0aa812d02b1067e087829b08a61c2c1c5805900ae014c256814f02aa04b409a81ef0d96146c2b7865d0bc2184431881598be60a9c36783c307520b7c36286d305760cdc04d837c820714a4081819b033e047c2fe85c90b8e181c0008283097e056426045f38da207bc1dc83a10d8a1b4c04d81dd0326085c36440818be60202385c6570e161b6c256822e8e17151436c8437089e0734018802f0a16171427986df0b5e16b4127824907f20fbc21186c90d9a1b4436a87a1032a1b2c2b787408c17015c02a87bc8b530654366422f80b2015c3a542298a0214520e6c1cd0ac21b442af86d70ac61b242ab86dd07161b64114823d0b52169c12486cd076208ba1fbc5e3005508be2ca84370a8208bc2dd826507ee1b2c32a81f30bc21f42117c1950a8214d402b80550f5a197c2ec860b045e096438547ad8a821eb413287b503e61b2a3d6c05700aa09f42de81ef0af6186e2b687ac8763016402b848b091a1f2a117c1950b2a10dc02b80550c16186c32b822f018a0ec4385c27d03de06e4385807d02361b14325c2230d8d0ec613285b70d960f542b787410da908a636c81cd0abe1b5c21b85610da2158c36485570dba15041c5805700aa1f3c12c864b04fe07bc3e985e10caa1f5432f85d904be09941fb84fb0b6e0ec411447d7880a10ba3eac55f0dae) (ReplayFast.packedGroup 6 0x1b14313865d01860d640f7829b0e8e122c17286cf093e192a032c6d107ba10140378065007a1a9c018802d012202ac05481ad081e100c2ab85850a7e162423b81e10b75024602a8053005a1a140d380a1042a024406141a780aa014c01e86a7015a018411380c280df0154029803d0d4e01bc0d386dd0f1602ac11080c2834f0254369833700b20154029803d0d4e151c2b6838f06f618c42f086270cba0d6414d81a70156030c0f7821d03bd069e14d86d3071e15b42a381c9034e02843628205040e1b3c15386d70ace074c09386c704021732103c6d30ada016402982e509160f9c2bd420580b2014c0f7820503bf15ec363848b093e0b9436741c980aa014c01e86a7015202b410380c280df0254369803d0d4e01c403080ad0f161b741c7806b866e151c2b6872280cb1b443698337080a0f7402c805500a600f43538031005a1a1429a83d1080612dc211806f039216bc03281df012a01ac056845f001e0a4c14682dd0d9e0e341048795040e1b74061856d00e21c8a104c6d1071a0cdc02a80530d92138406181ef0422085436386dd093e15b43a3837b0c7a19720efc5350b5e0194368805500a6077c1c783910dba1b1405e879509c1019629e85350da200b434285470aaa154436e86c90dae16143ca846703aa019404741df8da213040f7805900aa014c353868503be1b1405e807100ca13841b4800f0f2a0874104862905260a3436e86c70bb20b7432f86cf0b9b127c2bd41df8da214d429e84c100ae01542e6836900e201f436481d504f608240f785350b5e14f4202803f005e09642db81df0c6218d42f085df0c82197430a85d10d96026c0ed852d0ba6066c0b382390d99174e08784d3005e1a141f584e30db61b5c0958459043e123436e45d183de00bc342878b040a1b74363812b0af6126c27486da8b9b13043e786270bc218c420285b703be15b42b886dd0b97083c36541df8a721b4419b837b06f2026c15d86cb03be1222260c05700aa09fa213c1d10d9107261e8806f006200b42118403096e14f436886d3080a0f7402b80550b56109c0e486c504fa16ec11e84c1067508262b685710dba082436545c989361b6a260c3910aaa01f41b4875b098101be01e802d00de034a288c09b06f5130601f802f03de06e40ca86cd0476140c0b3447585c61b3a22fc03d0d4e01ac05441c98a7214d436886d3066e016402a8053007a1a9c017868503921b2427080bd0186025403580ad03de003c108821505260a3409486dd05ba11d42b6838f0d9e1b5c1bd84930c6a1e5c3a341c98da60154029803d0d4e1e5436e85470ada0e3c0e480bd018601ac10380ac83930cdc02a805300e20722213c5350da21b4c19b840500aa014c21386c508be1b742a3856d071e144403884e103930da40e486270182178404a84c08a230154029803d0d4e02f406181e100d602b2270c02d0d0a01940484427897e109c36e44db8ae2026c2f084c18c620dea25fc391047a151c2b68265049e1b2c36481f90136064c03e837b027f04fc0dc44b7801a00241e8841306a9117e2ab842784ea16221f5c05900ae13fc270851487670e2c02c8055078210bc36783dd054e0d62109c4550db210dc02d82130dbe136422c86470bba18b41c5805900aa0edc3688337054e0d641d2c3dd07c21b54168c40f085d084e02d86d9086e084c22c84d50db612dc367874505a1084e25486470bba18b422781cd071600c401784f30b5a0f741e083b70d9e1b441538179866e0d62057c3c1015d056602b805304261ea209fc63d0c1102e615d82de815f016c36c838b0d9e0b4421b80b88127016c36c8437071601c404986c507721b442a880af07660f1c36986cf01730cdc153835f0c5a1774323845f027e1d12057c6d900b6024c36283b90da21544038843707161b741d683c30da61b3c19b8493054e1e02049c07100b61b6421b838b012602bc0ac817901721b721b4c33706b90d6e02b84a90f4505e636f8031005e113c27b805900ae05e413cc5c504521b6a0bcc54b02f107d621384588397015c02981ef03f21f220bcc6d9086e04c402b805508b2190c2ec865f0aea146c2b781ef0d96099413c4159889e024c0e68031005e16bc2d884f30a02108c2dc415587de16c2080c48b05bd02e61d583b702021b4a057c093039a1b6426984d90b5e1b7a049c6d90172136436f824f0db202e426c86df09a602bc0e6802d0d0a024c1b485ac827f135436d848b02f102e609f86dd0a8a08f4038805b0db210dc05c86c903fe06d430685dd0c8e04c422c40b98a8a08f436c8437039607240aa84590c8a176c339824f01721b7c1ee858d0b45055602b8053091612540aa86c6827f050436c805900ae04fc26984d50db612a428c413f80e2016c36c8437076e040608085510da104061c583c1076e1b3c3688337054e1d7c22f405b81021b7402d822504361b1c08d86c880b70734087805b0bb2020436e810102b21b1c08d86c90be21b34309805700aa09f412c813f03ea0d0613286ca83eb066c0ec81f504970f14362413f84b204fc13283ab078a1b2c36986c50347026c0cd81da82b3015c02981a28203020436e810f00ae014c08086c90236056436341a389620552080c21b020205061d586d28203015c02a85710f75020602d85d90cbe0e2c04040d780ae014c09a814c8103))) (q (q (ReplayFast.packedGroup 6 0xe2c032805500a60f743bd865f0cca197433886530cf218a4328863106f20dec04a805f07f21b441b4835900e202841e180bb0d9e0a9c08282cf0dae157c2dc85bd09f6140436d850d09a609d42d740a18da20e2c2b6865d0cf218c41bd8095034d017e36a833d071615b432e86790c620dec1bc865f0ce2195c31d866f00d6095c3518051005a1a0401883dd0dbe100c2c783b90b36167c1e683cf0d8a0bfc11e80d502da0c7414280c500be01bc01586cb0bc61e4433486cd0b8e188c115800105d610f4298406b8daa0cf402c8057052603b4245806b0dbe17143e1406b89160e2c032805700aa014c1ee83f9020a072c36886cf0db60f0c24d86c50d8e1eac2de86cb097e026c13f806b042e0282149c1ef0c161b241038287805a00c413ec403077202a436240ed84ae15b436a833d0716019401680310af6197433c863101da1b7c20185c507721b6c362806f0d96140413285c081db0cf41c5856d04ae15ec32e86790c620dec04a83790c22197c33886570c7618a403283dd07f21b441b4835900e2017414080ed0d9e0f0c0d3c1a70d8903b604a856d0ae60cf41bb86a300aa014c0288681059a0afc1e480bb0b7216f428182590db2164c1e7821904461e8412f80ed0d921b1c36586cd0326077c0ec8001025e17b212bc5430a8e1b7c1fc86d0845b15bc3d086ca83c715ec3a385450d921b5c12784e90b5d072e02c80570353122c3a54069807a1a9c0f18068833f08040e586c6820b122c24c819e81f7163426b859a81d7135422c40e9855a11bc23d829880e7137436b406580ca01cc36e407980ae0154132820f04f9019602b8055035203ac03284130da603a407d86db00f21b7c2a181a9045a095c36281050cba178431886110cc2176c339856d080a0f7402b805500de07e404d85270a5e167c0ed823d04b209ea082c56d00ae014c082857503f2080424586cb0f561b1a12bc1a900ca015402980890432108c061422d80aa014c1c583970d8a022410c80c283531b241ee80790dbe03a42a181a90cbe176433782210d9a097c032805700aa0fb436a827b0b1e08f42cf42218b2209042cf41a980f21b7c2a184130da603ec36d80e900ca04140abc1ef0c1504162b6805900a61dec383857707160e4c36b848b052503ee074807908261b4c03283dd0dbe016402b8055020a1b2c0ab80fb04fa09fc2db825f047a145c28a86cd09a616442d0866f0bb2197c0d484a90db906a624585710a8615d42bb839303ee1b3c25c86c681f7086c07d86dc82af041436586df00b2015c02a802f005a1dd42db825f0a2e095c13f80fb0dba156c2c1878c81f7101407d87b2820b1b7c02b805504ca09f413d81ef041e083411e86dd0d8a16ec2a1839709fe1dec36c865f0b1a1db2074c0790dbe104c3698065080a0f7402b8055005e00b403986dd0ada150c2e286db07da108c36a833d0b1e03a408285e10c6218e41e780c501f61b2c10682650d8a09ec1cb837b012a055c101825682af00fc01781a90b7608ec27f81ed0212059a07dc58f067a03ea082c1ef0a8615b402c80570cba19b408286c90f6e134c28c8515091613fc2bd86d90726136436784b50dad04160f7856d0432085c36286c7072e15ec24f82210d9d03ee0f785430ada016402b85010a2e03ec24584ab0c621b3c2f083930cba15ea07dc1ef0a8615b402c80570a2e145424584d309561b3c1c9857b00de197c36285d9043219bc3db86c881d3163c202805900ae015413e827f04b216dc12f8265047a145436686cb09a6066c2d1866d0bc2186431c8655045a0f342988157097a0b9c21a84d10db101ce032855b00e602d61db858880e701e436f8065076e01ca03cc3f900c901ce20986d300e615c42e5407380ca156c2c284130da610141ee83ed0daa172c2c781ef044a1e2411386c70d921b142a78073095e1b3a039c09b03260cf4351868100a20e54014837b0c6218cc31a85e10bb2177c2fa863b0cae185405980b5079a14c40ee81db00e601e40748287020a03ec00087130bf10a7e2a1870709ba15f2149c7510d9d088602c80530916125417282b10dad087602a805303de07cc0fc86c90d8a0e9c04480c2842b0974366421380ae01543dc406588260192108c05900a60b0c25783af05c508262a3839d00fa1f1c2bd420580aa014c0f781ff0409081e02b805503de1d22102c6c5014603020f0c05700aa1d3a0efc43d053d041e0178685020e04a20e4c6350c7e18520d6c48b0425028603e86c881231a9c34284470e69019621186d10da6024436e838f0ada151c032840507ba015c02a8031005a028436281a7081e02a4201857b035a1b2403e806b06d2026c31786cb0bbe0994307827b047a09242d481b8835b122c02c805700aa093c13f827b042e16dc36385170b91069e1c78547066e197432f85e10bb218c4314806f06d21b2c03e80ab88c21b22054c05700aa1f32050c38f0ada151c19b805900aa014c06080bd0432088c0f780710d921b1c1b486270c5217842ec86310cbe0de43a382bb0916127c23a4091812200c401685890aae103c20140918da61b4420283dd0122089c362409184361b242aa8337072201f41b486270bc218c42e5806f8ae21442032c0950da21b4c19b840507ba016402a805300de1b242aa80650dba15b41c7837b00d618c4038807d0bc2) (ReplayFast.packedGroup 6 0xb2e00e86e0856f009c165408d803a0ada00cc0190119023e00c808e831f015c0c742b9804e0ca2056c02301590ace00e82b2856b007415c412b803a0ad200dc01b025504a600d8128836f0c340db42c3803a1dca14ec2f507a506fe0df85788527197c338864c837f0a4c32f415d82ba08d201dc1bf007507c620985bc8393064c2b8809b03e207740e4837e8207040c00042978abe1bca149c6710cde1672144c4190b850a1e1998516850b08ec11a80e10e3d0a0e2b6856f0dd909f609d81ec84eb00d401984f284d70f4c0bb80e10e6600e212ec40107fe00e211cc3fb07fa00e20e7c1d3039e0394047422b8e6e00742394221832214fa10ec6570a61060e0128182840f06540c986ea840b0a9c3a084570e5219620e1c3d507ae0a5c17d41bf8cd217aa0dbc28b05f506b600c80e50ed1069e12b86df02421b7403281a70b8a0b5c2dc41a7835a017412b86df02421b7436b80a30ada01941ee83ed0da20cdc1c781a70b22163436686d90a06097c2e141ad8dae04840d4c1310db9069e2a285750352197c15386710d9e19bc2cd84dd0db612ac11541a5832a06da0a4c3590eba1172092c26b03d9048e2c684d90b350486090806501ad04860d3805d07de0194090843f0dae028c36f854b076e1b4419b81230b71048605182570dbe048425186d70a9606b2090c2570dbe0734032802f0062161c11784f50b7204842a5854d0dae1b441b2846e824301740518065005e1a143538031076e1b4419b83c102461b5c237847105660484006828902520524242412387821b3c0d1875d076504860e181250e4214fa051c0a30dba01943d240a38da6028c36d80650459028e02e83ed00ba0fbc05140b3898e08e2052c6850d4e06fa051c6d101460e2c02e834f00ca0f7436f83a9075a1b3c36281230932151c05986c9014a1b5c3d88120814b10fc05240b3893217142a381ff00fa146c32f86710c5219bc1ae836101f6148c15386d90dae111405941238d9e171436885470d9615bc06281218db2035e28185b88167151c2ba865f0ce219bc02b8055014a1b243df82210a4e1b342cf823d04ba09ea052c1a10ace14fa051c21d00ca01741a7838301461b1405280950702095c36f85c50a86081c2b986850d4e0f7416182c701221b3c007839f027606ac06b851b0cbe199c338863f0c8618a433785f701f61b6429f81210d9208843668163021a0fb436486d10ad601f409180b300521b1a090c543034a15a436b86d1054e13741ac852b02f5035e0f7820504021b24363812101ad087612b86df0b8a150c103805d069e01941ee86cb0ade09d41c082c30d9e09f42ba857707320874368427d869e0e0416186cf058e1b2c2e2854300aa014c32f865d0ce219e4314866f0c2203ec36c844504fa07bc10e81f903e61b4436286c90732030c0d280710dae0a9c1b0427d8b8a150c07d86d9012a09f436541a58d0a1a9c2b381a50a7d09f62b785c50a06170c12c81db0a5206440c9829f0c561c9213ac05d069e01941c1425787de0172103c499040e1b3a116c5010b7108ae02c805709a6136428984fd0db1081e02c80530916078616182e283bf194c32841a98e7a1e641ac405d80ba069e032814780b201542184069868e0e0202ec6d500ca00b4018805d0da61e941d086dd080606a428083dd07160e8436883a90d9e0eb4362825700ca0ce405081a70dae16f4082855f0db6077c2d584e30db2164c21f82070d9208ac32f86650ce2194c31486570c0a0d641ae829b05460a74038822d04ea1b1c0f08029028e043c23981d508f614f4034838883c3062c03a81e104be10f436582830d9909d621f8127094e11ca115c22d0af5081e116820883bf0ea436781050abe0eb436280a107421b441c585af047a077c364807d04120d7429281e38c5e1d640dc41df8abe093c2d741a980ca16e20d3c38b054e0d6431686530c8e15442dc81a38a02140c36d86d900b6123c02fc4d5025d017602e86dd006200b41db84030da2017c2aa81a30d91017e02e86dd078a1b14018802d076e100c368838b00ca0f742de825900f21b2c0d186c903e2017a0d1c05700aa086c3a440d5801200341aa405f813615c403e819306d2076c388862680bb1b54032802d00620f7412b805f080e102406a805d0805020636c84d5010204be21b845880bb16e4368833d0716068c1e1806b0d9e04142b686a300aa014c02886810af6197c32e86710cf218a432b861106d20d64038829d0a0616f43d086d904b2097c36586cd0336077c0ed81d9012a017405d80010446173c363865b025e17bc01d41a38da215cc19e83770d8a0f24050856d0716016402b805303521b6c0d3848b09361b1c3d585bd0d96068c04d86130c2e19c430f86290c6e0d6433b837c834f02842b6805700aa08240d3857a835302842b6838b00ae01541f581cb039a08240f181a78d921974127867904f618440d140d58daa095c1c5806500b2015c1ee83b507720fe436286df0b1e035414385c50db606a42b6857b0cba19e430881a30a0216fa0d1c25904ca097c36581a30d9903562b6805900ae035428085170a2a122c26980ed8afa15d206ac5b90ada1b3c36d80c50a061b62062c49901f61dc42ba40a183f207fc36581e10d91017e016803100be09f4035c1ef0c16081c364405f80d6095c2b686d5067a)) (q (ReplayFast.packedGroup 6 0x774000410180b2014c31983290eae199c1af857b05360402072c041007a00fc24a833d00ca10140ab838b0ada152402b805305760de431983290f0e199c2bd848b020a123424d86cf0dae1b1c1da83c305a61eac2af86d10d8a1bd436585b100fa043c0c9823d03790066027853b004a009c242804f04aa09d41fc81d70a7a14dc1b285b100320b6c1b981ad01ca13940e240198a6e0fe42d8825504ea075c29e83b904f60dcc072801884f70c640954255809e09d41fc81d70a7a14dc1b2836b063204ac12a876909ca07142d8425587f214f429b825506dd09d602783f903ae0d94277853d0a6e14ec0128027090a11941b983f90a6e095607285b0838b05dc29e853709e609d4157836b06e60ef400cc1c50031075e1fc81d684330ef405e41d78a6e16b20c7c04f0a760094013848b0909038607080d082e3126c246839f024e0e9a073c04f0552158c12780450432039c10b818f02e216ba073c04f04320aa42b1824f008a0d9413e85af04aa05c418d818f007213cc073812703ad08662b1824f0b62013c127821904fe158c1b2831f077e0aa42d784ef063613cc0ba81d701fe0fe40474219809e158c1278365063e0efc1e8827b0552003c0f7821b042e086410183e7073e0ebc1ff856f093616bc27783a7086e151412f838d033616540aa83f906fe100419c839d084b087432f857a863f013c1b28033047209f213dc24f04f609f421285bc8553158c12782a909da16ba154c563049e16c4027836504710a86222848884ab013c1b284e504aa139c2b182390b6107460e881d5043e006a128c04f04a1077615482a103b903e61be831f06f502c61bd80f90161045626985ac81b30cdc1af811b022a0a840dd81b50a5a066406c8459053e05b417545cb887e1212092c04f004a008c0c88193032a0ffc092838c822b04540cb81ba8b93099410581ea84a701f412944978a0616ea129c553092e0a9c3af811b04a614b43a240b58ab602d22e3c38f0ef5170613285ba8a57151c153817b0a560d7a07cc0f90fad16ae19c83e106b916a60b0826d0475076e04f81da84a7046c24b82528acf0c8c244442d86920dca027c42d0ace16ec1338269082a013a216c5670b7109de13b842c8b47089c3a145678ace168613484170b79017e248805e8b1309a42de45678a12159a2bec31d0cb915ae12f82490469159e283804e86030c04181817881b3036c06c83688a9f097c298c40f0b7914be13480d08a4f104c3d044518ede166c3ab821d08a20d62292c2650ee9094e15385550e8a06ec2958252827f155419b839100fa04fc037452384be16f2289c32507b1078e19b839100fa078c1af450d86660b8a185c50d0cc615da02fc553086e0c2c02f45118aa20a9c19c830b08ad077608a871682fb076c0be81dc89ff0014003802289fb1cb40dc44bd871e12f2278c49100bd0ff61fe85b080bf046c02f42538eb60d7a128c25307fa0942185c7290615028e02a8059014610ba277c4ef09e1051e0a3805500b20194219425184a60efc128823889bf0f7c38c44bf876a0fb41a484be867f0a2c186812a857b0af419f83788317062c26f850e89c3037c031801887671b240018007000a0eca263c005073d130600283e6897f1594158836a847f069411f81110e3108fe11f8117034912f619b837a8973001c0018024896f046c22d426b8b6216b413583d4877f13942d74345868a0a7a1a5c1fd0af104a6239846f02ea04a214cc34b055a0a6214ac55b077e0a5225ac4af0b09125636a8007000600141bf4001802a00043104295844e1622129c5ad0b62094c272415b82b61332142c471052a0e120b1c163050911ee09c8488809b013419284d102de059223ac5910b1a1bba238c02700460e12233c0930dad114e229870109b21bea22fc2af05b9114e26b84dd0df110c634f86dd0071108e01a80d0880f009c012848883a713240b784f882e7074c0e88173003505be264816f09a108162a88204818b171406240e98aca03a2040c48d01010aae2c682aa801f1a7400744038d2a108a200c693080d0ffe346840287f71a8420043e78d3e0ffa1e8c69b07f50f3e34883e687671a2c1e843af8d0e0f3a1d3c69907650e7e34483ae871b1a3c1d3437f8d2e0e7a027c685009d0d96342838c80431a0c1bf4017802e008200fc67d003d00460088364809f19fc0274007800e013a002c005009d000e001804e801f1afc00744238d6e003a203c6b5001d100e357800e88031b0c00743ff8d82003a1fdc6bd001d0f9e359800e87a31ab400743cf8d52003a1d9c6bb001d0ebe355800e874f1ac4007439f8d72003a1c6c6a7001d0dfe352800e808b011400740438086003a013c027001d0096012800e80430084007401f803e003a1b2c67b001d011e023800e8047008c007402b8c3a00aa000c61d00010a7e32d829e86c3196c2ff421d8ce208721aac6710c750c7633c831c865318fc31a42ff8ca60bfa18ec6550a610c2e32c853085ff1894185402b8bd200aa175c5e7005500062ea8000853f173c0004205886e0812062c543018903a622380e8829315440a440818a8a0202104c5c5053d07fe0ff820885af009c372417b8aa205ea155c54b08a509f62b18792835706ac13e411f804e1cfa009c013023d005600a82aa859f163439c401d803a1b8a0acc4b102b1) (ReplayFast.packedGroup 6 0x1b2c127812d057607241d9407384ae01cc36e85570b5901ce2b9805900aa095c2178405028e0e2c0308053007e00f402085ad01b2028c2a085610abe158c0e684950ada0cf436886d707660fac1d881570e8e1b6c32f865d000200b4072863d0d9e0dec1bc8065012a01c428180bb091212040a584ba80c3051c222843f0dae016c1c5803100c2069436880af0dba15140a4843500b2015c02980810da615b404186cf00e607d4245848d05be1b6c23e851680e701cc36f82570a660452041c493054e024a040c37701450186030844501050186299853900e61b7c21f825701d60dbc018808102ce02bc36e856d0da602440308752810703ac018843f0102059c02c805301061b4c0f080830da614cc29c80730dbe10fc12b80eb06de00c4040816705aa0e8c030809081071b64056843f0dae02bc36e80eb026200c40408167053615140a480830956197c36d878302d102b605786dd01d60ddc21f8081051e0a6c36b8149045e02b404586da81d700c421f8081076a059a049c5450aea1cbc22e408180e61b7c21f82570dae14e4299837306d61114049407380e610fc0d3407380b201540398081085502ce26c8458810310fc22280810dae0e2c05786dd0a86052429d8533086a1b64233805b09b2116439486650cea146c15581ef047a07f421340818dae02bc0d440738b3201cc0178031088a10fc27b4073828201cc36d805900ae08a2039c5390a660164029808106d61b4403986cf05ca11e416e40738f8202bc36e839900e5020629c8533007e00f4020838b01021b3c039840f092a0f843688373088a10fc2334073815e1b7424c8543029201cc339851f0c3615d2039c0af0dba150c0a480fb0db2110403980b2810303ac05786dd08261b4c2b6838b0a86052401f803d0082123426e85750cbe1e0c3b780810166103c1da813b092902ce225844d06ca02bc36e8543029214ec29c803f007a01042cd85a50b1e164411e84950d9a033c05983d88283104c1478031087e1b5c09581d10db612ac0a041d1815e1b74369856d0536150c0a48435091a137422b87290cca15d41c581468283016402b8518815f02bc075c43f0dad02be05782a50db502be227814700b2015c029803101d6122c24784910d9e1b1c2228211078e0eec36986c50da206942a882df015e11fc03e8153043e1b22075c1410d92142c22781470242052429d8533086a00bc018844508921b642798467046a0744368823d0aa203ac3948675055616b436f4141828e10d42a98141088a03ae36c805b01d505060a38455028e092c0188121028e113c10a82350da20a9c32487610aa60e2c03e835f066e050211ac5390a660eec0b38372842b113c0a3844508cd069614782b4832b033c1ec4167851e04aa0a4c44502921b7c29981670dba04842d6802f0062065421f84f2832b059c15286dc82cf052436f8533086a00fc01e802f008200c40b3806b028e028c1c5856d087e1b5c12b8545026216c42d6827d01b215ec12484f309860ecc24a865d0d9a16ec0ca833d0b2e0c720b3c1490dbe072c1f5853b0a6610d402c8057007e00f40178041087e112411785010dae069c0b384ad0a2a15142d886c709a608f4035827d0ad60ecc366811b0eaa06920a4c05900ae00bc0188599088a10fc27b814904f21b720a4c43f034e1b5c22285990a6610d401f803d008208543bb8147076e0f0405180d90716016c36886cf093a125419b82a707c20522051c6d30826028a10ac445087e0d6a0cac193032a085436541fd805e112421f8445007e059c0d38533047a07f42d886de83fb14ec11e82410d9a097c11a413b87c21b42061c53f069a0d92056c05700aa014c01f803d008207bc0cf86c50182030c03080ad01120d9409d83b302a607f4363425d8ad202241b7425588ba14b40dd408386ee015c02a8053007e00f402085770aea07bc1c7839707261b4436286cf018603040448083076602b40fe86c709661eaa11cc3430689084e19c8399043a197c3a3420b86660ed421441ff8a12099c2dd41dd8d960014001800707fd075e1cc852a81171c1c3978168810b021404580d2839f0d2428984ea829f1b14002800700060eba0a6c05700a6053c2c1814c809f013c27f41c5809e09aa0dec04f0971058e0278162808b013c0224043809e010a011c04f0045011e0278046804b013c01241b9809e11c2013c04f004d06b602784068333013c1424197809e097208bc04f0471040602781ce814f013c05340b9809e0a5a058c04f0ec500e602780388003051c333877f0cba18f432f8757066e0e3c0ab856d0a92016402a8053007e00f402083c30d8a01f43e2835f07ba0a6c06c842f01621254202809706f2000405c40658eae0da419b835f060a0a0414d83dd0f0e0a9c36b80650daa036602c805505a1019621f83dd0d46014434085ab07c61b7c2af85b1047a06e40da8199032e043c14f847305d6129c08b86c6805b0d5c018802f005a10c40728041007a00fc24a833d00ca10140ab838b0ada15241bb805900a60f24362807d02020de4037837b0d96025c00082df05360d7c3ab865f0af6126c363820b0425000603e82cd067a055c2b685490d460144340848b0af607fc32f83df07c61e0c3ab878706be0a04000823d0b62157c36b80d909661b1a000c6a300a21a040dc81b5032e)))) (q (q (q (ReplayFast.packedGroup 6 0x170a03cc0f100f1024607b80f307a9020e1d5838081031ba40cd86e680ff0c3c17d407d8a6a01ee1ed83d301c6034203cc06701a101ce00085bd00e616e2027c0010006013a03bc001000a001c00183fa80eb0b841718313056901ce07a82b880df0614017c001005d014e2a5805280cb154c27840618aaa084a02ec55304a9014e2e2805280b7150c0df40598a920d2a026c32b0099015e29c819880ab152c09140518a8e171a020c44908f500fe28182a0807b00040018007000a06b2018c001030500be00281bc805706bc29f4029869e148200ac48d0a8a10dc26a81f48003015c02c8055085e103c00a86d1028e0e8436983b70dba15b400086df0a860ed436783b90d8a016402a8057085e10141c5805d0d46014401f803d0d02010424a833d00561b6c02d84990cca19743bc863d00de0dec1bc82bd0d96025404c8097057e00bc09681350d8e08040148143028a0624230857f07660444081402f802a1b440a383a100b2015402b842f008200f41dc86c507161b4c01f8495067a101400086df076e1b742a1805d0ada00ac02d865d0c7a01bc365837905760ed4367837b012a197c3c18061005e00c424485b70a06068c0f684f505fa1b5c29e80e9014900ae00a86d1028e0e84369803d007e010424a833d00021b7c02c805500ae10bc1db86dd0ada150c1dc86c5080a0e2c02e81cb0aea197431e802a80bb015c00a86d100021b7c02c8055007e00f4020814707160edc1dc83a10dba1b1436985430ada171436d80a9039615ec32e863d01b210bc24a8405067a00aa02bc0150da20fb402e402b80de14943654015802a000436f854d028e028c1c583c507860cdc36e86cf0ada00ac02b86db0b8a126406285750db2197c3b7835500021b7c030803f007a010428185b9080a103c24a858f079a166c17384d30991015e01580a3002a051c1e286dd0ada0f0c367838b00021b7c2a6805900ae00bc018822f0916140425084ad0a2a1b5c27b86c7054e125c0bc87570cbe15ec13281f70d9500ae00086df00b201541d2401586ae000436f805701460ddc00a814700561b741e485c50db612ac28082868057051c05186c500021b7c02c805502420f0421786cf080a0cdc1c8854d0f8201e4365806f0c661d5c1ac87c5054e1b2436b855d09461daa00ac0a3002a15b42b880650db9005636280a30722000436f854d002a00ac36e80a90ef500ae0a380a3066e1b141c880010dbe016402a803f007a010409083c1085e036436784050f821254015863300de019603c86ca8057163c19b83910a9a01843ab876f06b21f142cd829b054e1b2426986d70aba128c237401580b201540398405085e048400086df0a9a197c3b78073080a016402a842f07ba01743d086cb01460cdc3ab86c507220d6432e863d0f8a1b2403b837d05020d7403d83cb0e22051c1bb835700a21a0436e83c9059a07e4032859f0b360c1c0b6802b00ea18840ce8451002901de04a809b08c21b2a039c65d0c7a197c3ab80a3066e1b141c880010dbe153402c805500de0dec365809500ee10bc1ee807280ef1d5c36280a30722000436f854d0f8201ce3e280aa80b715d4245805a80d70d4c39540658a521a8c028809b00de05f439380f901de175c205405b833e1dea029c4dd091a03b2016c2f707a5000603e86dd00e6134c02c805504ae10bc202814707161a8c028803f007a1a0402080d9014612542b6802d0b6215042b0855f0ac61b4436b83b30262055c3a380010cbe197436787830eae18f4153817b03ae116c0bc82bd087201dc03f811d09bd00b6051803d007e010412b80d9092a0cf402c8055085e01f436e807309a6051c016806b0dae04c42a2856d080a0e2c2bd865f0cba1e0c388863d06f20aec02986d900b604ba029c4970a060a84096826504b200fc01e80410d96093c0ec8193076500b603985a7014600f401f804104ae036424a833d00fa1b742b6805900aa10bc20281470716018401884e909c61b6c17e802d07720ed436286cf0142041412783b301ca1d1c14c865d0c7a01bc1bd86cb012a099405281ab018500b603984e30db213a436d807d0dba028c2b6803d007e010412b80d9092a016402a842f09a610140a3838b0da2151c01683c30d9e041402983290cce01ac2bd4053867a15b425e8379057a01ac04a81050a8e08f42b686a300aa014c028803f007a1a04020857b0cbe1e1c12783b300ca01c403b807f0176020411186c7047e092436640818cbe1d5c332830105d20f7c15182fe805b1b44016833a80fb01cc02c805504ae10bc20281470716155c1d583b707820f1436280d90b62020411e82a50db6093c36886d3066e1b3c269803f007a01041d9855500fa020c36b82a7091e0d9a041c6d1008200fc01e83b30aaa1b4c2ab80610946161c0f7808308e608ac14d828d0442078a041c4a30da2010401f803d076601f436983370aae043c2368091036a056430484db0d95020611e86c50d9e1b44369855709a6018401f803d0082147429680810dae128c2c381ef01060ecc0f1813f05361b2c37a815901230184094810701aa1cc2041c1c7038211cc115828d0a7d020636883370d8a0e2c15384370db20fac24b85030db6123c04086410c7a01bc1a040818d8a116c08780810d8e12dc19d40818716018401f803d008212c40ac814d0902) (ReplayFast.packedGroup 6 0x960128027090904e61628708826f001c0028022823b04740954109890604e4084813701650636242806f090105fe1938323090105660a780a5022e0404096810d07660cdc0ac417582c211bc188803882c311cc0ba846e8047009c01183888057110c015407f87b601fc1ea40e5806a00cc27a40cf81ca06c406785a881cb14140b080e508960bdc268410d8006001c086412d8006001c00283ce821b001420040f7809e04b205cc55f01721e9c05840958a0616e42078445082a16ec07b8031091200f40bf84d1021a0c4404a40c5823e0312030c11f00c104b6017812c81bf080c06f40ed823e03b2077c11f01dd023e027808e80a3047c028405b823e016a0acc39b02b1005608f80148117047c0454053823e014a0c3c11f0411039628280e4827f04fc0354069874201a2005c00b005902e62af80b881530c6c0544059823e01620c2c11f0e8d060e08f877c8303047c2bd4179823e15e20b7c11f0aed05b608f857480e710340394083881e16e2039c34f07560e0c039808282d30f14113858a82cb15743b5415983f6094a03ec5350006001c03e8165006a0c3c06883d4829300140a441178006056206fc1a1022e037a0b3c26704d2058c0028003000e171400740e986920fcc2b080e881470f4c05183da82cb0c9c17d4157860a055a0b1c26704d201da0afc06306d905761d982410135056e275842d01e6018a057c2f5015d05660028007074d039613680e5008902be0b780ae820f0ef412e4047808e0bea072c44d035e0392057c0af020d029600180a482af0c2422b414d86920ed40a6414b87da082a025c04b0822070a09ac34907da04d20a3c14b028d03261a883d507a6032417780388157000c0554153800a001c001810107260f3a0a6c3ed06d5052e1798046828b0bcc003414386a2001c06683da818b003c1e780c507a105060138023070d04fe20e81b1019e16a40a14137819a08ea09ac3b904b9045626b850e801300242984013822a004a095c03d008206b2076c54909fa15da071c0e3008901a6206806881c7113407684ca8103081c04040df83ce07940118137009d01361d08784806f0cfc095831707a5007600180d08013097c004400b86a2002c17b80368013103c004801d00160d441458036803b00241f6804d0012129400e404d80120fb402640a1886a1222036c1350dfa152c3824037806e0f6a026c00905960b0c005803706a2103c1ed403781c614ba004c25f009a04fc036803708c60024156840f021a02840128096809b103c036803708c60024016804d05b60b6421440a186a60a74001404d828202841594037809a00240368037027e0d243878031000e000c04bc027007d01360368445021900de161810b0296037c0a283d3009a0cac0d28037012d037e16180df000e0f6415a8539014300dc050414b830e056c04b406d84be01b20a1c003064a0d4c0ca4141861a0a2c159406d828200240a183490282118c234800900d9050e0a6846308d201b41a883530296103c0a183d680db103c036414d809606dc085406d8a7e0f541e9806d029706dc14580468283103c0a0834907a606dc19385b88283097c0a041498006003a0a0c00904ce0b0c08582c3028e037c0a0414788360f4c0a2c35106a6011a0a0c40f07ad037e003800308460ad2031c06301bd04ee23a86f10b2a1c0a06ec4530b39002606e8009027e04ec002413f81ee03cc27540ad8a9602b209dc13b089a043209dc0dd00120d240db840f07a5002606e8009011b09b413780048013037400484a5011904360c3817f099503ae2a1854d0ded023606e82c3021603aa004c00d011a0acc221846b006a0c34004810b81ee03cc1eb40098012001401880d102fe0f6429e810c81bf037c06840dd82760d2412f804b0012106c1e981cf05da0c8c193832101a2037408582db0855042e1a4800d0256110c2348489021614fa09dc00d027e04ec1768140827704fc12f804b001a002409d814381a200d40a0c4a5056504fe12f804b001a002415a82c3006a034409dc41b07ad04d62a185450dfd04c611885b4825f106c3c7412d83de07cc0f481dc805b0d4401640b987fa02e2094c313062e10ca090c18d095a054a08fc11f0ade0482091c5030b850486141812103e209a420f81dc8243099c08f85090506104c2df411f824615b4293811f0b7210540908100823f09cc08f41238ada149c2838509020209cc2de856d0a4e142428384170201048613885ba823f105c2e1411d80de121208bc263006206841018261009e07a208ac36105d504060038003000a100a047c0b3007a11e429c83888037040404780330035044609a81e8820f0d2427583d301920bc401c4105849a0572081c3f90ac216c2077c5430b8a126c18540ed82be0012075c2670009021604281d48003000412840e980020712072c00102c5001600080048007000400140078002001a06cc001022d029e00080a68173000405c40d580020b5a058c0010161030e000811e8177000415c4039800200e2028c3370a8e15f402840b3800200bc0018007000a009c24340af80020fd41f88038815b10dc05940ab8002001c26040a98002065c27a40a58002001c26340a381c601e2050c4cf099206040b2409b8002001400180070719025e26484cd089a05fc0b2409586460a4417c40938a12)) (q (ReplayFast.packedGroup 6 0x494076823d02ba097c11b404782060fe40bb85ac808b00140018007001e14d400e8027002e013c017829b05620d8c1d380bf03de022c01dc03f008500d6198845e803b001c00280030b8a0fec08183f901fe0074058400d800a000c003802b001e02ac1c5800d0b8a0fec0dc8101071e0e5c200814f0ac2040c1fc80ff016204a41b5400d800a000c003838b004e013c1c280ab006a001400180070056003c01b838b004e005c027810102a60e3c1cb8401029e011c1d9854902de00ec07f865f014a030410c87830f0e083403881dd008a064c170800d0236129408b4047800e00140018107026a15a404483dd07f212541b880770b1e0ac40c383a6808b0a6c15883a70236017201ac38b000a001c0018027009e00d41cf838500770e2c00380050006005c0278101072e1e7c0a7403583de0e2c00280070006005c02782010f3a053a015c0ab000a001c0018035005610041cc84ab025900ae055838b000a001c0018027009e00ac1a38384806b02ac1c58005000e000c013804f005e00ec01a815280770e2c00280070006009c00b850c806f122c1c58005000e000c013803707ce04742998584806f000c0178005009e001c013838b091600d4080801702a600ac1c782e1001e100424682b1022d00d602b84848063150c0c1816d091607bc00380050006005c027802f00620e7c0908151001e05c40c783b303e604441ff4031800e0014001805903ee0ecc06f83fe805700140038003004e005c0a9833309560b8a00ec5ad062a10ca004c01d081e16e4004812f005601cc04a854f032e0354018806f0006001403e80250a7214f424287770b4612bc0ac821b0035007620780d7003900ce0038148803b04bc00e80370b4202aa00ec12f006e103c019834f03e2007401a4033806e00cc2d080428063103c0038005006100ce01b8045006600ea022c40f0f4100ee2d081008067002401b8045081e16f401d85990b7214040b3854f027603ac19b838f0b42026c0038003000a1e6c0ee819b0042007c0078031006600b429c81f7022e02ec25380a4808b16840864043800e000c00283d0807700ec207812f02c616f201dc03b07de020c01b840f025e153c001807d02aa03841eb8733038500ee20785bd07de0244079810b0a6a1ccc0254037881e00aa018c00300fe01ec001803105f500a621f84a1090100761a780f501e600740144035800604da019c4d703360cdc08f817900a2016c32f865d087610f412282430ede1c4431e80fb07d200cc12d81da805b047c21b848d0059002e003800a80670bac1fb829f006602740be403380761c6c04e80f8805b087432f816c804b128c21f818c8017000c00283d10b1a009c017850b00a603143a6811680130024005840f0295007601b83da803314042558486801700641a4840f07da1d943878025018e04fc065800b0039009600c840f0eca002425f80e906920fb4387802d004a16840178005012d009602485050066011422680248067012406780d0804b00d401981d309f20bdc071401980120d241f6840f076a0f4c00c81b7065e10a200cc349081e0fb40048765076a0db400c85a100c500662078765019a00241da83ed06920db40a6856909c214cc1e98093004a006417d832f058210ac05b82dc8033103c04982ed0662006401e403786460a4403f4031806a0bbc02180d08033024c0618005033e0b72006c5490375002e13385050b7d002600680190062106400583ed0aca048c22283490e1e0f540ad80f3001202ea005c019001a1064091803100160d2401b83ed009a1d941d080f502bd00c628184450832024c0578421011d00660068419069201343b2806900ce03c416482c70186009c03c808d051100361a4800d07da103c3b2870f005a048c07982b7006200fa006c349081e003400c8565045a0fb407483d3087e05fc0db846f01ca05d200cc00d081e00641a483ed07a60cfc2de834907a6056c023853302fd011e1a483d502b603cc29980ba801b0fb400680090aca103c00c815b0b7900262328008801b103c11683ed016a103c1a483d307aa03a4006802b8a1216e2006c4bb091604bc2dc85bd08ee03cc001800c803300642228503019e00ac057812304de00f2015c41b083a00f200cc0190a02020a012c4470272001a00cc40f0032159421f83ed069214fc1ea82330b79006601280b50976103c049848b06920fb43b283d300d603340a28019001a11dc2dc400d828a0b9c015800d0266141c2b3402b828e003c1e7840307a20f9c0d6839309f601b200cc561003214fc2248477008e170c1888130803306bc00c40258692028c012840f015100962b2843f055a00ac012853e8153024c01b833f0152050a051c40f045a028a054c4470329028e20780a9012602d41a483ed0eca0f4c03580cd05ce05140518109025a02cc08080ab022e05cc17d83d1001e124c27d83930a661ccc036c117015601b403b82cf0b8a0a4c0b640a98692159421f802b08de058429f80a9019200960d88024814705fc224814680f3028c17d807f006a01e20cfc003000e005a05ac3ed076e103c2988277016906662548040832f10742c44173856e063200dc01b02e5010628080b2801b003400282b70a120102084c449035e001404685090211024e1368092832b141c16284808177063401880bb0905) (ReplayFast.packedGroup 5 0x10c2c9801701ce029c2e0825f076610040408060802f0004052801b0156013c0038005005e000c00b4013800e000c002819b071a04941d981910012004c1238084802f07bc0fb802b07fd004e0038005000604940cd83b30e1a0e32000c001003a00ca000c0130202006c0558025025a126401a811f001a013c0038005005e000c20985c90002005c0a0802303ba148c1d68335071a053c0cd81f9084900d600d80ab000e001400185430a920fec016c0e70765009600280070006009c02783a9006d004e00d80ab023e003400380050006013c01780090b9212540ee833d003a003c00983b30a9204940f98001002a061432f821d002f10d400280070006009c017803f090a010c2538437074d005600d80ab000a001c0018027005e122c24685cb022d00060048495000e001400185970b1e164c1c683fb0086097c12480010a6e16ec2b58105098a03642d94013800a000c003800f0012125419e804f005e17240ee80170366039c10b8077004a054400d80ab001a00140018007001e1714018865f0ede002424a858f0a8604f40138021002200bc01f84a70086002c06e83a7005a036c1f28015033a05ac0094025803602ac00685c5000a001c0018027005e043c09383a7002a00ea00ec4ad0081006e0278007000a00bc001801b0f120ecc01284b1014a007401a83fe804b00e400280070006009c00b81690b16161411285590ab601d40ac401b808a16042c1803902020edc1e083c5009e00bc01581dd0ae2002424a848b025a00140038003080200e40cc800f004e00bc01f80250962010c1d3815909aa006c0c88204808b00140038003076e10041e0804f005e00d401c810103ba15c40968007000a000c0b283b3024a002424a80050006001c0cc800f004e00bc01f8025090a010c1d3843509aa164c2478510803b064c01c81010ae2001c0028003004e00941d38199001e00bc004803f092a010c19e801c80730eac00280070006009c027803788260e1a01ac20f005709940f5401d8b26017a006c01d001a00ac0968003000a001c1c5803502020e5414a814e806b0d1c0dc402b801a00742ad838b096900761c58005000e000c00b804f080200740808391029e1e740028003000e0034200801d02020e44113814e803b001c1c58003000a0072006c38b000e0014001800d003b104c0a0400d800a000c00380ab0716005c0278101071e0e5c200814f001a021c07e80bc801b0e2c05580050006001c015800f001a14d4080838f08020e5c0a7801d002e009c0a98035069214f401b804f01a600e402282dd008e01dc0248375017901260038005000601c404483b301ee))) (q (q (ReplayFast.packedGroup 3 0x4052801b0156047c00680210022007c0278545086e13540c0865f0f061dbc03284590766043c08c8113003a01dc2e280550556036c0ab83e105d6100411c8569043a118400981dc803b00040528005000e000c013802f007e010c00c800f002a006c0558545002e00340c0865f0f0601940164019803602ac00080a5005e00140038003004e0064096849f002e00342808029074e15140c0865f0f0600f4299803f0142002424a80430b26047c2dc801d00ee02b426c8413021e05ec08085c108020cf40ee80130439007628085bb0a02006c0558001014a00bc00280070006009c00c812d093e00fc0508009092a) (ReplayFast.packedGroup 2 0x540048495005e00fc0218593002e0004052801b0156047c00680210022007c02785c50062135c00580ef00b6199432e80db07c20c0c19681df0c7a10040c581150ece1c740c481010afe0cf4204837b013e02641ff814f041a00aa009c0050006001c00c800f002a002424a8027005e00fc0218593002e)) (q (ReplayFast.packedGroup 1 0x141c00040038b7616e41338415082e00060098117000a001c001800101720fea000c013022e001c0018005004e10fc08e84a5025a04ac27d8019001e) (ReplayFast.packedGroup 0 0xff85a10006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1691866 : (runProg 5 (evenMask 217) (s1691866,get4 s1691866 0) p1691866).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h96 h112 h115 h125 h127
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u48 := (R u112 Z2435 112)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u121 (R u115 Z3036 115) 121) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1691866 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1395,Z2374,Z3498⟩,⟨Z446,(R u1 Z1644 1),(R (R u115 Z2641 115) u123 123),Z3900⟩,⟨(R u1 Z795 1),(R u6 Z1918 6),(R u127 (R u115 Z2837 115) 127),Z4158⟩,⟨(R u71 Z1152 71),(R Z2217 u123 123),Z3092,(R u71 Z1152 71)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1417,(R u127 Z2427 127),Z3641⟩,⟨Z503,Z1701,(R u115 Z2674 115),Z3936⟩,⟨Z873,(R u71 Z1988 71),(R u57 Z2918 57),Z873⟩,⟨(R u121 Z1246 121),(R u112 Z2250 112),Z3182,(R u121 Z1246 121)⟩⟩,⟨⟨(R u71 Z303 71),Z1488,(R u121 Z2519 121),Z3775⟩,⟨Z578,(R u115 Z1778 115),Z2725,Z3974⟩,⟨Z954,(R u57 Z2080 57),Z2946,Z954⟩,⟨Z1296,(R u112 Z2266 112),(R (R u127 (R Z3262 u123 123) 127) u128 128),Z1296⟩⟩,⟨⟨(R u65 Z396 65),(R u96 Z1565 96),Z2567,Z3860⟩,⟨(R u70 Z667 70),Z1849,Z2781,Z4036⟩,⟨Z1045,Z2143,(R u121 Z2978 121),Z1045⟩,⟨Z1354,Z2335,Z3341,Z1354⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1405,Z2395,Z3563⟩,⟨Z463,(R u65 Z1670 65),(R (R u115 Z2646 115) u123 123),Z3906⟩,⟨(R u65 Z830 65),(R u6 Z1925 6),(R u127 (R u115 Z2850 115) 127),(R u65 Z830 65)⟩,⟨Z1170,(R Z2222 u123 123),(R (R Z3101 u123 123) u128 128),Z1170⟩⟩,⟨⟨Z161,Z1425,(R (R u112 Z2482 112) u128 128),Z3708⟩,⟨Z522,Z1710,(R u115 Z2678 115),Z3944⟩,⟨Z892,(R u71 Z2003 71),(R u57 Z2925 57),Z892⟩,⟨(R u121 Z1255 121),(R u112 Z2254 112),Z3203,(R u121 Z1255 121)⟩⟩,⟨⟨(R u71 Z311 71),(R u96 Z1511 96),(R u121 (R u115 Z2529 115) 121),Z3782⟩,⟨Z616,(R u115 Z1789 115),(R Z2747 u125 125),Z3984⟩,⟨Z979,(R u121 Z2096 121),(R u57 Z2950 57),Z979⟩,⟨Z1307,Z2273,Z3318,Z1307⟩⟩,⟨⟨(R u65 Z408 65),(R u127 (R u96 Z1570 96) 127),Z2581,Z3866⟩,⟨(R u7 Z694 7),Z1860,Z2790,Z4049⟩,⟨(R u6 Z1069 6),Z2156,(R u121 Z2982 121),(R u6 Z1069 6)⟩,⟨(R Z1372 u123 123),Z2346,Z3380,(R Z1372 u123 123)⟩⟩⟩,⟨⟨⟨Z35,Z1409,(R u112 Z2412 112),Z3572⟩,⟨Z472,(R u65 Z1679 65),Z2660,Z3916⟩,⟨Z847,(R u70 Z1941 70),Z2885,Z847⟩,⟨Z1216,Z2227,(R u57 Z3112 57),Z1216⟩⟩,⟨⟨(R u70 Z273 70),Z1457,(R (R u112 Z2486 112) u128 128),Z3716⟩,⟨Z550,Z1733,(R u115 Z2682 115),Z3952⟩,⟨(R Z921 u51 51),(R u112 Z2048 112),(R u57 Z2929 57),(R Z921 u51 51)⟩,⟨(R u121 Z1261 121),Z2258,(R (R Z3207 u125 125) u128 128),(R u121 Z1261 121)⟩⟩,⟨⟨Z315,(R u96 Z1522 96),Z2547,Z3829⟩,⟨(R Z627 u69 69),Z1803,(R Z2752 u125 125),Z3994⟩,⟨Z1001,(R u121 Z2107 121),(R u57 Z2954 57),Z1001⟩,⟨Z1318,Z2303,Z3325,Z1318⟩⟩,⟨⟨Z421,(R u127 Z1578 127),Z2589,Z3875⟩,⟨(R u71 Z723 71),Z1886,Z2797,Z4088⟩,⟨(R u70 Z1099 70),Z2167,(R u57 Z3015 57),(R u70 Z1099 70)⟩,⟨Z1378,Z2360,Z3390,Z1378⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u96 Z1413 96),(R u127 Z2420 127),Z3589⟩,⟨Z481,Z1687,Z2664,Z3926⟩,⟨Z858,(R u70 Z1950 70),(R Z2911 u128 128),Z858⟩,⟨(R u57 Z1226 57),Z2237,Z3158,(R u57 Z1226 57)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R Z1479 u125 125),(R u57 Z2497 57),Z3733⟩,⟨Z569,Z1744,Z2692,Z3962⟩,⟨(R u115 Z937 115),(R u57 Z2070 57),(R u121 Z2942 121),(R u115 Z937 115)⟩,⟨Z1292,(R u112 Z2262 112),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z1292⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1534,Z2563,Z3839⟩,⟨(R u6 Z650 6),Z1837,Z2758,Z4006⟩,⟨(R Z1025 u5 5),Z2138,(R u121 Z2974 121),(R Z1025 u5 5)⟩,⟨Z1344,(R Z2327 u125 125),Z3331,Z1344⟩⟩,⟨⟨Z433,(R u96 Z1634 96),(R u115 Z2623 115),Z3881⟩,⟨Z739,(R Z1900 u69 69),Z2805,Z4148⟩,⟨(R u7 Z1120 7),Z2191,Z3075,(R u7 Z1120 7)⟩,⟨Z1385,(R u112 Z2367 112),Z3469,Z1385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z1402 96),Z2380,Z3505⟩,⟨Z451,(R u1 Z1647 1),(R (R u115 Z2642 115) u123 123),Z3901⟩,⟨(R u1 Z800 1),(R u6 Z1920 6),(R u127 (R u115 Z2843 115) 127),Z4160⟩,⟨(R u71 Z1153 71),(R Z2219 u123 123),Z3098,(R u71 Z1153 71)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u96 Z1418 96),(R u112 Z2462 112),Z3661⟩,⟨Z510,Z1704,(R u115 Z2675 115),Z3940⟩,⟨Z875,(R u71 Z1997 71),(R u57 Z2921 57),Z875⟩,⟨(R u121 Z1249 121),Z2251,Z3183,(R u121 Z1249 121)⟩⟩,⟨⟨(R u71 Z308 71),Z1490,(R u121 Z2523 121),Z3776⟩,⟨Z579,(R u115 Z1780 115),Z2727,Z3976⟩,⟨Z975,(R u57 Z2081 57),(R u57 Z2947 57),Z975⟩,⟨Z1297,(R u112 Z2267 112),(R u127 (R (R Z3263 u123 123) u125 125) 127),Z1297⟩⟩,⟨⟨(R u65 Z399 65),(R u96 Z1566 96),Z2570,Z3861⟩,⟨(R u70 Z668 70),Z1850,Z2784,Z4041⟩,⟨Z1048,Z2152,(R u121 Z2979 121),Z1048⟩,⟨Z1360,Z2336,Z3372,Z1360⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1406 96),(R (R Z2406 u48 48) u63 63),Z3564⟩,⟨Z466,(R u65 Z1673 65),Z2647,Z3908⟩,⟨(R u65 Z832 65),Z1926,Z2859,(R u65 Z832 65)⟩,⟨Z1176,Z2223,(R (R Z3103 u123 123) u128 128),Z1176⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1434,(R u112 Z2483 112),Z3710⟩,⟨Z525,Z1716,(R u115 Z2679 115),Z3946⟩,⟨Z894,(R u71 Z2004 71),(R u57 Z2926 57),Z894⟩,⟨(R u121 Z1257 121),(R u112 Z2255 112),Z3204,(R u121 Z1257 121)⟩⟩,⟨⟨(R u71 Z312 71),Z1514,(R u121 Z2531 121),Z3801⟩,⟨Z619,Z1794,(R Z2748 u125 125),Z3986⟩,⟨Z986,(R u121 Z2098 121),(R u57 Z2951 57),Z986⟩,⟨Z1312,Z2276,Z3319,Z1312⟩⟩,⟨⟨(R u65 Z409 65),(R u127 Z1573 127),Z2583,Z3868⟩,⟨(R u7 Z695 7),(R Z1875 u5 5),Z2793,Z4063⟩,⟨(R u6 Z1074 6),Z2164,Z2998,(R u6 Z1074 6)⟩,⟨(R Z1373 u123 123),Z2348,Z3382,(R Z1373 u123 123)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1410,(R u127 (R u112 Z2414 112) 127),Z3574⟩,⟨Z473,(R u65 Z1681 65),Z2661,Z3918⟩,⟨Z849,(R u70 Z1944 70),Z2908,Z849⟩,⟨(R u57 Z1220 57),Z2231,(R u57 Z3122 57),(R u57 Z1220 57)⟩⟩,⟨⟨(R u70 Z277 70),Z1466,(R (R u112 Z2487 112) u128 128),Z3718⟩,⟨Z551,Z1741,(R u115 Z2683 115),Z3956⟩,⟨(R u115 Z928 115),(R u112 Z2054 112),(R u121 Z2932 121),(R u115 Z928 115)⟩,⟨Z1269,Z2259,(R (R Z3208 u125 125) u128 128),Z1269⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u96 Z1523 96),Z2557,Z3830⟩,⟨(R Z628 u69 69),Z1827,Z2753,Z3996⟩,⟨Z1002,(R u121 Z2109 121),(R u57 Z2955 57),Z1002⟩,⟨Z1319,(R Z2323 u125 125),Z3326,Z1319⟩⟩,⟨⟨Z424,(R u127 Z1579 127),Z2591,Z3876⟩,⟨(R u71 Z726 71),Z1889,Z2802,Z4106⟩,⟨(R u70 Z1100 70),Z2168,Z3052,(R u70 Z1100 70)⟩,⟨Z1379,Z2361,Z3412,Z1379⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u96 Z1414 96),(R u127 Z2422 127),Z3591⟩,⟨Z484,Z1693,Z2665,Z3930⟩,⟨Z860,(R u70 Z1951 70),(R u57 Z2914 57),Z860⟩,⟨(R u57 Z1229 57),Z2238,Z3179,(R u57 Z1229 57)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z1480 u125 125),(R u57 Z2505 57),Z3735⟩,⟨Z574,Z1746,Z2699,Z3966⟩,⟨(R u115 Z939 115),(R u57 Z2072 57),(R u121 Z2943 121),(R u115 Z939 115)⟩,⟨Z1293,Z2263,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z1293⟩⟩,⟨⟨Z368,Z1546,Z2564,Z3854⟩,⟨(R u6 Z653 6),Z1839,Z2759,Z4008⟩,⟨Z1034,Z2139,(R u121 Z2975 121),Z1034⟩,⟨Z1345,(R Z2328 u125 125),Z3333,Z1345⟩⟩,⟨⟨Z434,(R (R u96 Z1637 96) u128 128),(R u115 Z2626 115),Z3896⟩,⟨(R (R Z763 u32 32) u48 48),(R Z1901 u69 69),Z2806,Z4149⟩,⟨(R u7 Z1126 7),Z2193,Z3076,(R u7 Z1126 7)⟩,⟨Z1389,(R u112 Z2369 112),Z3470,Z1389⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1403,Z2382,Z3512⟩,⟨Z457,(R u1 Z1653 1),(R (R u115 Z2644 115) u123 123),Z3902⟩,⟨(R u1 Z808 1),(R u6 Z1923 6),(R u127 Z2847 127),Z4165⟩,⟨(R u71 Z1155 71),(R Z2220 u123 123),(R (R Z3099 u123 123) u128 128),(R u71 Z1155 71)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u96 Z1419 96),(R u112 Z2465 112),Z3675⟩,⟨Z516,Z1705,(R u115 Z2676 115),Z3941⟩,⟨Z880,(R u71 Z1999 71),(R u57 Z2922 57),Z880⟩,⟨(R u121 Z1251 121),Z2252,Z3184,(R u121 Z1251 121)⟩⟩,⟨⟨(R u71 Z309 71),Z1491,(R u121 (R u115 Z2525 115) 121),Z3778⟩,⟨Z580,(R u115 Z1784 115),Z2730,Z3980⟩,⟨Z976,(R u57 Z2083 57),(R u57 Z2948 57),Z976⟩,⟨Z1301,(R u112 Z2268 112),Z3275,Z1301⟩⟩,⟨⟨(R u65 Z403 65),(R u127 (R u96 Z1567 96) 127),Z2579,Z3862⟩,⟨(R u70 Z676 70),Z1851,Z2787,Z4044⟩,⟨(R Z1051 u69 69),Z2154,(R u121 Z2980 121),(R Z1051 u69 69)⟩,⟨(R Z1370 u123 123),Z2337,Z3373,(R Z1370 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u96 Z1407 96),(R u112 Z2409 112),Z3568⟩,⟨Z468,(R u65 Z1675 65),Z2658,Z3910⟩,⟨Z840,(R u70 Z1938 70),Z2880,Z840⟩,⟨(R u96 Z1207 96),Z2225,(R u57 Z3110 57),(R u96 Z1207 96)⟩⟩,⟨⟨(R u70 Z271 70),Z1450,(R (R u112 Z2484 112) u128 128),Z3712⟩,⟨Z526,Z1727,(R u115 Z2680 115),Z3948⟩,⟨Z898,Z2017,(R u57 Z2927 57),Z898⟩,⟨(R u121 Z1258 121),(R u112 Z2256 112),(R (R Z3205 u125 125) u128 128),(R u121 Z1258 121)⟩⟩,⟨⟨(R u71 Z313 71),Z1516,(R u121 Z2532 121),Z3803⟩,⟨Z622,Z1799,(R Z2750 u125 125),Z3988⟩,⟨Z998,(R u121 Z2100 121),(R u57 Z2952 57),Z998⟩,⟨Z1316,Z2297,Z3320,Z1316⟩⟩,⟨⟨(R u65 Z411 65),(R u127 Z1575 127),Z2586,Z3873⟩,⟨(R u7 Z697 7),Z1880,Z2794,Z4067⟩,⟨(R u6 Z1077 6),Z2165,(R u57 Z3002 57),(R u6 Z1077 6)⟩,⟨(R Z1374 u123 123),(R u112 Z2356 112),Z3384,(R Z1374 u123 123)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1411,(R u127 (R u112 Z2416 112) 127),Z3578⟩,⟨Z474,(R u65 Z1682 65),Z2662,Z3920⟩,⟨Z854,(R u70 Z1947 70),(R Z2909 u128 128),Z854⟩,⟨(R u57 Z1223 57),Z2232,(R u57 Z3123 57),(R u57 Z1223 57)⟩⟩,⟨⟨(R u70 Z278 70),(R Z1476 u125 125),Z2488,Z3722⟩,⟨Z552,Z1742,Z2685,Z3958⟩,⟨(R u115 Z933 115),Z2064,(R u121 Z2933 121),(R u115 Z933 115)⟩,⟨Z1290,(R u112 Z2260 112),(R Z3209 u125 125),Z1290⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1526,Z2560,Z3833⟩,⟨(R u6 Z641 6),Z1828,Z2754,Z3998⟩,⟨Z1003,Z2112,(R u57 Z2956 57),Z1003⟩,⟨Z1320,(R Z2325 u125 125),Z3327,Z1320⟩⟩,⟨⟨Z425,(R u96 Z1614 96),Z2592,Z3877⟩,⟨(R u71 Z729 71),Z1892,Z2803,Z4109⟩,⟨(R u70 Z1102 70),Z2169,Z3073,(R u70 Z1102 70)⟩,⟨Z1383,Z2362,Z3432,Z1383⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z1415,(R u127 Z2424 127),Z3613⟩,⟨Z490,Z1695,Z2666,Z3932⟩,⟨Z863,(R u7 Z1971 7),(R u57 Z2916 57),Z863⟩,⟨(R u57 Z1231 57),Z2239,Z3180,(R u57 Z1231 57)⟩⟩,⟨⟨(R u71 Z301 71),Z1481,(R u57 Z2506 57),Z3757⟩,⟨Z575,Z1748,Z2719,Z3970⟩,⟨Z951,(R u57 Z2076 57),(R u121 Z2944 121),Z951⟩,⟨Z1294,Z2264,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z1294⟩⟩,⟨⟨(R u1 Z370 1),(R u96 Z1561 96),Z2565,Z3858⟩,⟨(R u70 Z661 70),Z1847,Z2764,Z4010⟩,⟨Z1039,Z2140,(R u121 Z2976 121),Z1039⟩,⟨Z1346,Z2329,Z3335,Z1346⟩⟩,⟨⟨Z437,(R (R u96 Z1638 96) u128 128),(R u115 Z2632 115),Z3897⟩,⟨(R u112 Z778 112),(R Z1902 u69 69),(R u115 Z2833 115),Z4150⟩,⟨(R u7 Z1127 7),Z2194,Z3077,(R u7 Z1127 7)⟩,⟨Z1390,(R u112 Z2371 112),Z3488,Z1390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1404,Z2393,Z3517⟩,⟨Z460,(R u1 Z1659 1),(R (R u115 Z2645 115) u123 123),Z3904⟩,⟨(R u65 Z826 65),(R u6 Z1924 6),(R u127 (R u115 Z2849 115) 127),(R u65 Z826 65)⟩,⟨(R u71 Z1156 71),(R Z2221 u123 123),(R (R Z3100 u123 123) u128 128),(R u71 Z1156 71)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u96 Z1420 96),(R u112 Z2476 112),Z3707⟩,⟨Z521,Z1707,(R u115 Z2677 115),Z3942⟩,⟨Z886,(R u71 Z2000 71),(R u57 Z2924 57),Z886⟩,⟨(R u121 Z1252 121),Z2253,Z3202,(R u121 Z1252 121)⟩⟩,⟨⟨(R u71 Z310 71),(R u96 Z1508 96),(R u121 (R u115 Z2528 115) 121),Z3780⟩,⟨Z613,(R u115 Z1786 115),Z2745,Z3982⟩,⟨Z977,(R u121 Z2093 121),(R u57 Z2949 57),Z977⟩,⟨Z1306,Z2269,Z3317,Z1306⟩⟩,⟨⟨(R u65 Z405 65),(R u127 (R u96 Z1569 96) 127),Z2580,Z3863⟩,⟨(R u70 Z677 70),Z1852,Z2788,Z4048⟩,⟨(R Z1053 u69 69),Z2155,(R u121 Z2981 121),(R Z1053 u69 69)⟩,⟨(R Z1371 u123 123),Z2339,Z3375,(R Z1371 u123 123)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u96 Z1408 96),(R u127 (R u112 Z2411 112) 127),Z3569⟩,⟨Z469,(R u65 Z1676 65),Z2659,Z3912⟩,⟨Z845,(R u70 Z1940 70),Z2881,Z845⟩,⟨Z1212,Z2226,(R u57 Z3111 57),Z1212⟩⟩,⟨⟨(R u70 Z272 70),Z1451,(R (R u112 Z2485 112) u128 128),Z3713⟩,⟨Z527,Z1730,(R u115 Z2681 115),Z3950⟩,⟨Z903,(R u112 Z2042 112),(R u57 Z2928 57),Z903⟩,⟨(R u121 Z1260 121),Z2257,(R (R Z3206 u125 125) u128 128),(R u121 Z1260 121)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u96 Z1520 96),Z2541,Z3828⟩,⟨Z625,Z1800,(R Z2751 u125 125),Z3992⟩,⟨Z1000,(R u121 Z2102 121),(R u57 Z2953 57),Z1000⟩,⟨Z1317,Z2299,Z3321,Z1317⟩⟩,⟨⟨(R u65 Z412 65),(R u127 Z1576 127),Z2588,Z3874⟩,⟨(R u7 Z706 7),Z1883,Z2796,Z4085⟩,⟨(R u70 Z1093 70),Z2166,(R u57 Z3003 57),(R u70 Z1093 70)⟩,⟨Z1375,(R u112 Z2358 112),Z3385,Z1375⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u96 Z1412 96),(R u127 (R u112 Z2418 112) 127),Z3579⟩,⟨Z478,(R u65 Z1684 65),Z2663,Z3922⟩,⟨Z856,(R u70 Z1949 70),(R Z2910 u128 128),Z856⟩,⟨(R u57 Z1225 57),Z2233,(R u57 Z3124 57),(R u57 Z1225 57)⟩⟩,⟨⟨(R u70 Z279 70),(R Z1477 u125 125),(R u57 Z2493 57),Z3724⟩,⟨Z564,Z1743,Z2690,Z3960⟩,⟨Z935,(R u57 Z2067 57),(R u121 Z2934 121),Z935⟩,⟨Z1291,(R u112 Z2261 112),(R u127 Z3257 127),Z1291⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1532,Z2562,Z3835⟩,⟨(R u6 Z644 6),Z1833,Z2755,Z4002⟩,⟨Z1004,Z2117,(R u121 Z2973 121),Z1004⟩,⟨Z1321,(R Z2326 u125 125),Z3328,Z1321⟩⟩,⟨⟨Z431,(R u96 Z1619 96),(R u115 Z2621 115),Z3878⟩,⟨(R u71 Z732 71),Z1895,Z2804,Z4120⟩,⟨(R u70 Z1103 70),Z2170,Z3074,(R u70 Z1103 70)⟩,⟨Z1384,Z2365,Z3437,Z1384⟩⟩⟩,⟨⟨⟨Z88,Z1416,(R u127 Z2425 127),Z3620⟩,⟨Z493,Z1696,Z2667,Z3934⟩,⟨Z866,(R u7 Z1976 7),(R u57 Z2917 57),Z866⟩,⟨(R u57 Z1232 57),Z2243,Z3181,(R u57 Z1232 57)⟩⟩,⟨⟨(R u71 Z302 71),Z1486,(R u121 (R u115 Z2516 115) 121),Z3763⟩,⟨Z577,Z1751,Z2721,Z3972⟩,⟨Z953,(R u57 Z2078 57),(R (R (R u121 Z2945 121) u123 123) u125 125),Z953⟩,⟨Z1295,Z2265,(R (R u127 (R Z3261 u125 125) 127) u128 128),Z1295⟩⟩,⟨⟨(R u1 Z379 1),(R u127 (R u96 Z1564 96) 127),Z2566,Z3859⟩,⟨(R u70 Z664 70),Z1848,Z2768,Z4012⟩,⟨Z1043,Z2141,(R u121 Z2977 121),Z1043⟩,⟨Z1353,Z2334,Z3337,Z1353⟩⟩,⟨⟨Z440,(R (R u96 Z1639 96) u128 128),(R u115 Z2636 115),Z3898⟩,⟨(R u112 (R u96 Z784 96) 112),(R u6 Z1915 6),(R u127 Z2834 127),Z4151⟩,⟨(R u71 Z1150 71),Z2195,Z3078,(R u71 Z1150 71)⟩,⟨Z1391,Z2372,Z3491,Z1391⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1691866 ok1691866)
