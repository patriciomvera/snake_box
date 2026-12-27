import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s2293138 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3277079) (lf 155655) (lf 155655)) (lf 56628003282983) (lf 5033746499) (lf 122610245099679)) (node (node (lf 647215) (lf 3285391) (lf 647215) (lf 647215)) (lf 1417261) (lf 119311039013063) (lf 136905372803303)) (node (node (lf 100615985488019) (lf 13422960712) (lf 100615985488019) (lf 100615985488019)) (lf 3691405347) (lf 7449862223) (lf 132507057873069)) (node (node (lf 2214846487) (lf 138550948364346) (lf 2214846487) (lf 2214846487)) (lf 103916399583387) (lf 999917878962077846) (lf 679987))) (node (node (node (lf 873787397950718084) (lf 3195179) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875298467) (lf 6778593349) (lf 6778806307)) (node (node (lf 663569) (lf 14630821978) (lf 663569) (lf 663569)) (lf 12684992677) (lf 58829979623499) (lf 9150666052579048063176)) (node (node (lf 101715631349911) (lf 16644186232) (lf 101715631349911) (lf 101715631349911)) (lf 32989107224596) (lf 53331750395977) (lf 1957999)) (node (node (lf 12819095703) (lf 136353804124246) (lf 12819095703) (lf 12819095703)) (lf 12685107373) (lf 423388398255423514) (lf 8389492796))) (node (node (node (lf 9740061028098951421958) (lf 3309887) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 128104447402149) (lf 56630151028807) (lf 15906709733)) (node (node (lf 10403111059) (lf 12214919222) (lf 10403111059) (lf 10403111059)) (lf 11879702695) (lf 1679437) (lf 495454789460115498)) (node (node (lf 102814874558611) (lf 100066832859176) (lf 102814874558611) (lf 102814874558611)) (lf 101167352037526) (lf 745555) (lf 132507192090831)) (node (node (lf 6644080675) (lf 128658162139236) (lf 6644080675) (lf 6644080675)) (lf 12819325103) (lf 6241869853) (lf 7382745150))) (node (node (node (lf 1679505) (lf 3178833) (lf 1679505) (lf 1679505)) (lf 58827831894059) (lf 127008023109831) (lf 56631426072614)) (node (node (lf 47830433718291) (lf 15704580202) (lf 47830433718291) (lf 47830433718291)) (lf 97318524526761) (lf 14832771277) (lf 59930565189677)) (node (node (lf 6241394717) (lf 12214599734) (lf 6241394717) (lf 6241394717)) (lf 16711622839) (lf 6174572564) (lf 508967238280806448)) (node (lf 55528357437477) (lf 12685025441) (lf 138553297830044) (lf 3227913)))) (node (node (node (node (lf 548883) (lf 3277083) (lf 548883) (lf 548883)) (lf 56628540203047) (lf 6644392003) (lf 122609909481630)) (node (node (lf 1695889) (lf 3187075) (lf 1695889) (lf 1695889)) (lf 3288703013) (lf 128106595147913) (lf 136904835915945)) (node (node (lf 6715326495144419672198) (lf 14630920282) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3825623061) (lf 16040730831) (lf 139104127639757)) (node (node (lf 4228112411) (lf 125357748158536) (lf 4228112411) (lf 4228112411)) (lf 855787295844155546) (lf 136903762043033) (lf 2072805))) (node (node (node (lf 1613957) (lf 3211569) (lf 1613957) (lf 1613957)) (lf 8486322021408760414342) (lf 125907571876035) (lf 7181459523)) (node (node (lf 1712273) (lf 15704563818) (lf 1712273) (lf 1712273)) (lf 1433647) (lf 113813212455107) (lf 9150666052578913616040)) (node (node (lf 6789122479188201341064) (lf 100065759117336) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 34638307680279) (lf 101553310987325458780586000) (lf 62129856897103)) (node (node (lf 1318945) (lf 126458467762266) (lf 1318945) (lf 1318945)) (lf 139100906021021) (lf 122610245001371) (lf 17249050845))) (node (node (node (lf 6198790635083801870468) (lf 3227973) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 128104447402121) (lf 98530627489893313900199942) (lf 128108474179749)) (node (node (lf 1677893651) (lf 13422878792) (lf 1677893651) (lf 1677893651)) (lf 12819226795) (lf 7315497035) (lf 131407411765419)) (node (node (lf 120407194820755) (lf 119858042454056) (lf 120407194820755) (lf 120407194820755)) (lf 3825655849) (lf 5839151171) (lf 131407411994831)) (node (node (lf 6644129827) (lf 128658296356966) (lf 6644129827) (lf 6644129827)) (lf 105015911309487) (lf 8389402717) (lf 141304157634800))) (node (node (node (lf 1417373) (lf 3195229) (lf 1417373) (lf 1417373)) (lf 10994736881380318609451) (lf 1646665) (lf 131407277777063)) (node (node (lf 47830836371475) (lf 16644104312) (lf 47830836371475) (lf 47830836371475)) (lf 132503030849705) (lf 15906611405) (lf 62129722662989)) (node (node (lf 10805813403) (lf 131953610063926) (lf 10805813403) (lf 10805813403)) (lf 12416524441) (lf 52232641372183) (lf 141303419363561)) (node (lf 95119098552483) (lf 17248428193) (lf 53332690001999) (lf 3260685)))) (node (node (node (node (lf 1335429) (lf 3277089) (lf 1335429) (lf 1335429)) (lf 96218610196643) (lf 111063963566275) (lf 53332622934096)) (node (node (lf 1433759) (lf 1089553) (lf 1433759) (lf 1433759)) (lf 7315234853) (lf 128107668906121) (lf 132506789388457)) (node (node (lf 1253401) (lf 15302008932) (lf 1253401) (lf 1253401)) (lf 4094107685) (lf 14966972615) (lf 132507057823917)) (node (node (lf 6375858207) (lf 136352864600136) (lf 6375858207) (lf 6375858207)) (lf 4094124077) (lf 136354006220952) (lf 17249018073))) (node (node (node (lf 319495) (lf 3227961) (lf 319495) (lf 319495)) (lf 2066251531580122365960) (lf 8412634141899923931268) (lf 59930162520133)) (node (node (lf 3422724115) (lf 1187847) (lf 3422724115) (lf 3422724115)) (lf 3154468903) (lf 129206375243971) (lf 61030211084331)) (node (node (lf 7969822190145161576584) (lf 119856968712216) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 279253966913945622) (lf 132505178595533) (lf 7449960551)) (node (node (lf 10625756950164884652048) (lf 138553095848026) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1564735) (lf 120960977551514) (lf 16980353213))) (node (node (node (lf 368657) (lf 3227975) (lf 368657) (lf 368657)) (lf 6789194545579406164104) (lf 118210990497987) (lf 1062977070777794724)) (node (node (lf 1946361877) (lf 14630838362) (lf 1946361877) (lf 1946361877)) (lf 16040583343) (lf 6241755205) (lf 129758144315562)) (node (node (lf 981871590655615122) (lf 128654135607336) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279136281) (lf 6241804357) (lf 1080995317913600174)) (node (node (lf 11476983971) (lf 131957099724906) (lf 11476983971) (lf 11476983971)) (lf 12819341489) (lf 8389369933) (lf 3219847))) (node (node (node (lf 253969) (lf 3342687) (lf 253969) (lf 253969)) (lf 129204227498147) (lf 44535120437257) (lf 130857454854310)) (node (node (lf 84023517438318590189256710) (lf 10201735192) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16174686381) (lf 5436465223) (lf 68726792429645)) (node (node (lf 10805813397) (lf 117660227125306) (lf 10805813397) (lf 10805813397)) (lf 1116994424628641944) (lf 51682885550102) (lf 9445818464107210014928)) (node (lf 774711505958748292) (lf 1153025970829394080) (lf 6510338079) (lf 3211535)))) (node (node (node (node (lf 1597575) (lf 3309861) (lf 1597575) (lf 1597575)) (lf 127005338443943) (lf 5167947843) (lf 53332488618016)) (node (node (lf 1187857) (lf 12214902838) (lf 1187857) (lf 1187857)) (lf 12684992683) (lf 8560262138234951729288) (lf 136905372803273)) (node (node (lf 252215324504653832) (lf 15704662122) (lf 252215324504653832) (lf 252215324504653832)) (lf 32989107339300) (lf 1712209) (lf 9298240007368016167084)) (node (node (lf 14966595743) (lf 125358687682646) (lf 14966595743) (lf 14966595743)) (lf 68723570860061) (lf 51133398278171) (lf 1153058409375531192))) (node (node (node (lf 1368199) (lf 3309885) (lf 1368199) (lf 1368199)) (lf 252227970163589128) (lf 1630279) (lf 59380406698052)) (node (node (lf 5570224147) (lf 10201653272) (lf 5570224147) (lf 5570224147)) (lf 7449468967) (lf 129207314800843) (lf 495455339820105802)) (node (node (lf 10404224882845128286226) (lf 128653061865496) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101717107859607) (lf 1080978823360118928) (lf 7449927759)) (node (node (lf 725166411895472272) (lf 16107044960) (lf 725166411895472272) (lf 725166411895472272)) (lf 4228309039) (lf 53332555817037) (lf 901214))) (node (node (node (lf 630829) (lf 3244363) (lf 630829) (lf 630829)) (lf 8560118009301034123400) (lf 127008023060679) (lf 56631493189671)) (node (node (lf 85771907383428) (lf 15301927012) (lf 85771907383428) (lf 85771907383428)) (lf 62125695672361) (lf 13758980293) (lf 68727060930667)) (node (node (lf 4093878299) (lf 102266795671606) (lf 4093878299) (lf 4093878299)) (lf 66524279021593) (lf 6174687300) (lf 62129856946257)) (node (node (lf 2751766563) (lf 138554572243056) (lf 2751766563) (lf 2751766563)) (lf 12819243169) (lf 139103053766813) (lf 3326211))) (node (node (node (lf 385031) (lf 3178861) (lf 385031) (lf 385031)) (lf 129205167055019) (lf 43985364615176) (lf 132506789404901)) (node (node (lf 118207768879251) (lf 12215001142) (lf 118207768879251) (lf 118207768879251)) (lf 483379) (lf 6375989323) (lf 110016824881924623227781164)) (node (node (lf 14832345237) (lf 126456320278586) (lf 14832345237) (lf 14832345237)) (lf 279256166205636650) (lf 122609976533143) (lf 9445818464106941382832)) (node (lf 1368103) (lf 4765294659) (lf 6376054863) (lf 3326223))))) (node (node (node (node (node (lf 286727) (lf 3162395) (lf 286727) (lf 286727)) (lf 56628540153895) (lf 5570617411) (lf 122610177982670)) (node (node (lf 9961593105864873607174) (lf 3309935) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3020251173) (lf 114912455614601) (lf 132506789404873)) (node (node (lf 118208171532435) (lf 14362001425) (lf 118208171532435) (lf 118208171532435)) (lf 3691405331) (lf 14027448523) (lf 139104127639781)) (node (node (lf 4228128799) (lf 117661166649416) (lf 4228128799) (lf 4228128799)) (lf 105015911211163) (lf 122060220711062) (lf 6577340466))) (node (node (node (lf 1122437) (lf 3244331) (lf 1122437) (lf 1122437)) (lf 127005875364007) (lf 6778626117) (lf 7181492323)) (node (node (lf 1187977) (lf 1089632) (lf 1187977) (lf 1187977)) (lf 15906218149) (lf 58829979607107) (lf 9150666052579048063144)) (node (node (lf 119307817394327) (lf 16912449553) (lf 119307817394327) (lf 119307817394327)) (lf 1499191) (lf 62127843418185) (lf 62129856929895)) (node (node (lf 14966579351) (lf 138552827412566) (lf 14966579351) (lf 14966579351)) (lf 12685107357) (lf 122610379350219) (lf 8389361724))) (node (node (node (lf 9740205143287027277830) (lf 3350935) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 97318121824393) (lf 56630687899719) (lf 130307766132933)) (node (node (lf 84672462880915) (lf 12482723847) (lf 84672462880915) (lf 84672462880915)) (lf 12819243183) (lf 5436448843) (lf 131407546245323)) (node (node (lf 120407060603027) (lf 102265856147496) (lf 120407060603027) (lf 120407060603027)) (lf 855785096552431766) (lf 680003) (lf 132507192090799)) (node (node (lf 2886000675) (lf 131956697071716) (lf 2886000675) (lf 2886000675)) (lf 12819325087) (lf 68725718605901) (lf 17249050873))) (node (node (node (lf 1286277) (lf 3211601) (lf 1286277) (lf 1286277)) (lf 58827831861283) (lf 7896134315035445444742) (lf 60480052314150)) (node (node (lf 30238650343447) (lf 16107044871) (lf 30238650343447) (lf 30238650343447)) (lf 11879702701) (lf 15906513101) (lf 68726792478797)) (node (node (lf 4093878293) (lf 125356540198966) (lf 4093878293) (lf 4093878293)) (lf 101717107875993) (lf 1761367) (lf 508967238280806448)) (node (lf 6778331173) (lf 17248526513) (lf 1826911) (lf 3178765)))) (node (node (node (node (lf 548899) (lf 3178785) (lf 548899) (lf 548899)) (lf 88858040197222780681601030) (lf 13356277955) (lf 53332690051153)) (node (node (lf 1302663) (lf 3219847) (lf 1302663) (lf 1302663)) (lf 4094042157) (lf 128107132035269) (lf 128108608430249)) (node (node (lf 7895918115861830975622) (lf 786449) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4094058533) (lf 13893198023) (lf 139104127639725)) (node (node (lf 6375596059) (lf 126457259802696) (lf 6375596059) (lf 6375596059)) (lf 103366643761306) (lf 136903761928345) (lf 16913465572))) (node (node (node (lf 1105927) (lf 3309873) (lf 1105927) (lf 1105927)) (lf 8486322024707362447494) (lf 125907840311491) (lf 7181459491)) (node (node (lf 1204243) (lf 16107217008) (lf 1204243) (lf 1204243)) (lf 3288719399) (lf 120410416455883) (lf 1925227)) (node (node (lf 7969714099905612644488) (lf 102264782405656) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 30239992635415) (lf 101553901283135817486237712) (lf 62129856897071)) (node (node (lf 53328528793625) (lf 128657491050586) (lf 53328528793625) (lf 53328528793625)) (lf 16980091053) (lf 122060556427466) (lf 17249050813))) (node (node (node (lf 7379382255801213173892) (lf 3342661) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 128104984289445) (lf 98531217785703672605851654) (lf 15906676933)) (node (node (lf 1946329107) (lf 14362001415) (lf 1946329107) (lf 1946329107)) (lf 16040452267) (lf 5436448837) (lf 130857723322570)) (node (node (lf 120409073901723) (lf 11275075624) (lf 120409073901723) (lf 120409073901723)) (lf 3825655833) (lf 5839151123) (lf 131407411994799)) (node (node (lf 3615787041520735256611) (lf 131956831289446) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 105015911309471) (lf 6510321693) (lf 3162371))) (node (node (node (lf 1679517) (lf 3342685) (lf 1679517) (lf 1679517)) (lf 102816082665643) (lf 44535120453701) (lf 128108608413863)) (node (node (lf 47832446984211) (lf 16912449543) (lf 47832446984211) (lf 47832446984211)) (lf 16174686383) (lf 8707854109071898132676) (lf 62129722662957)) (node (node (lf 10537361557) (lf 136351656640566) (lf 10537361557) (lf 10537361557)) (lf 16711622825) (lf 51682885648454) (lf 141303419363537)) (node (lf 125905424130211) (lf 855787295642878112) (lf 6510338135) (lf 3293453)))) (node (node (node (node (lf 1597573) (lf 3293473) (lf 1597573) (lf 1597573)) (lf 100616656707747) (lf 1613893) (lf 53332622934048)) (node (node (lf 1695903) (lf 1187973) (lf 1695903) (lf 1695903)) (lf 7315365933) (lf 8560262142083443769540) (lf 136904835899593)) (node (node (lf 18143619768341) (lf 15435874321) (lf 18143619768341) (lf 18143619768341)) (lf 4094107669) (lf 16040714439) (lf 139104396091597)) (node (node (lf 10805829787) (lf 138551887888456) (lf 10805829787) (lf 10805829787)) (lf 4094124061) (lf 136354006106264) (lf 16712016089))) (node (node (node (lf 581639) (lf 3277113) (lf 581639) (lf 581639)) (lf 252227970163589156) (lf 1026930679425286276) (lf 59930162520101)) (node (node (lf 5570207763) (lf 1105937) (lf 5570207763) (lf 5570207763)) (lf 4228243499) (lf 129207314784459) (lf 59930565173291)) (node (node (lf 7969822190145161560200) (lf 10201333784) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 252231819058266134) (lf 132505178595529) (lf 61030076833839)) (node (node (lf 10805829789) (lf 15301640288) (lf 10805829789) (lf 10805829789)) (lf 4228341815) (lf 122060489179290) (lf 139104127525053))) (node (node (node (lf 630801) (lf 3342663) (lf 630801) (lf 630801)) (lf 8560118009301034123428) (lf 127007083520195) (lf 1892455)) (node (node (lf 204821) (lf 786439) (lf 204821) (lf 204821)) (lf 8781505959783715651750) (lf 7315497029) (lf 130857655943338)) (node (node (lf 1286173) (lf 131952670539816) (lf 1286173) (lf 1286173)) (lf 3825541145) (lf 6241804309) (lf 1080995317645164718)) (node (node (lf 93469629776035) (lf 136355146301546) (lf 93469629776035) (lf 93469629776035)) (lf 12819341473) (lf 8389369885) (lf 3227907))) (node (node (node (lf 385041) (lf 3195235) (lf 385041) (lf 385041)) (lf 129205167038635) (lf 43985364631620) (lf 1071984270166769830)) (node (node (lf 84023517546408279781031942) (lf 11274616849) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16174686377) (lf 6376005711) (lf 68726792429613)) (node (node (lf 12684894365) (lf 119859250413626) (lf 12684894365) (lf 12684894365)) (lf 1531963) (lf 423386199232135190) (lf 9445818464107210014896)) (node (lf 1026913085091496068) (lf 1153025970560958624) (lf 6376087639) (lf 3244303)))) (node (node (node (node (lf 1335443) (lf 3227943) (lf 1335443) (lf 1335443)) (lf 127005875314855) (lf 55530505150531) (lf 6913040483)) (node (node (lf 139273) (lf 12483338298) (lf 139273) (lf 139273)) (lf 15906218155) (lf 8560262142083443769480) (lf 136905372803241)) (node (node (lf 252219172996694024) (lf 16107044881) (lf 252219172996694024) (lf 252219172996694024)) (lf 32989107339284) (lf 53331750412361) (lf 9298240007368015970476)) (node (node (lf 10671579287) (lf 126458199326806) (lf 10671579287) (lf 10671579287)) (lf 8389107757) (lf 423388948615282762) (lf 2072701))) (node (node (node (lf 1630343) (lf 3162431) (lf 1630343) (lf 1630343)) (lf 252227970163572744) (lf 47833655337027) (lf 59380406698020)) (node (node (lf 5570256915) (lf 11274616839) (lf 5570256915) (lf 5570256915)) (lf 7449600047) (lf 129207314768067) (lf 495455339820105770)) (node (node (lf 10404368998033204142098) (lf 131951596797976) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015642742935) (lf 1080978823360086160) (lf 7449927727)) (node (node (lf 1335331) (lf 16643981408) (lf 1335331) (lf 1335331)) (lf 4228309023) (lf 68725987057755) (lf 901182))) (node (node (node (lf 1207006484530167824) (lf 3260747) (lf 1207006484530167824) (lf 1207006484530167824)) (lf 8560118009301034107016) (lf 118211393151171) (lf 61029808136231)) (node (node (lf 85772108734596) (lf 15435874311) (lf 85772108734596) (lf 85772108734596)) (lf 11215841098488869093392) (lf 14832738507) (lf 62129722712109)) (node (node (lf 6241361947) (lf 109963377180726) (lf 6241361947) (lf 6241361947)) (lf 11511308765289750265880) (lf 6174687252) (lf 62129856946225)) (node (node (lf 55528088969251) (lf 138555109113976) (lf 55528088969251) (lf 55528088969251)) (lf 17248542897) (lf 138553297944780) (lf 3350935))) (node (node (node (lf 647175) (lf 3309933) (lf 647175) (lf 647175)) (lf 129205167022243) (lf 114912455614661) (lf 136904835916005)) (node (node (lf 100615985504407) (lf 12482723857) (lf 100615985504407) (lf 100615985504407)) (lf 417827) (lf 7449731147) (lf 132507057873125)) (node (node (lf 14832607389) (lf 128655343566906) (lf 14832607389) (lf 14832607389)) (lf 279256166205636634) (lf 122060287959238) (lf 9445818463007429755056)) (node (lf 30239321546787) (lf 5033730115) (lf 6376054815) (lf 3162391))))) (node (node (node (node (node (lf 548871) (lf 3195163) (lf 548871) (lf 548871)) (lf 56628003266595) (lf 6644359235) (lf 122610177982622)) (node (node (lf 1302673) (lf 3342703) (lf 1302673) (lf 1302673)) (lf 4094009387) (lf 128107668906183) (lf 132506789404841)) (node (node (lf 118209782145171) (lf 14362484822) (lf 118209782145171) (lf 118209782145171)) (lf 3959840803) (lf 14027448519) (lf 130307900350669)) (node (node (lf 6375612447) (lf 119860189937736) (lf 6375612447) (lf 6375612447)) (lf 104466222637226) (lf 136903762043081) (lf 2072825))) (node (node (node (lf 1220741) (lf 3309867) (lf 1220741) (lf 1220741)) (lf 6715398561535624495238) (lf 11953940561512800755778) (lf 6913024067)) (node (node (lf 1319057) (lf 15301910628) (lf 1319057) (lf 1319057)) (lf 15906349229) (lf 12175256455500821782594) (lf 9150634525732254580904)) (node (node (lf 119307280507017) (lf 16912621692) (lf 119307280507017) (lf 119307280507017)) (lf 34638441930775) (lf 62128917192781) (lf 7584211051)) (node (node (lf 14966841503) (lf 14630518874) (lf 14966841503) (lf 14966841503)) (lf 16980091067) (lf 122610379350171) (lf 68726725247036))) (node (node (node (lf 9740205152083120300038) (lf 3178821) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 128104984289447) (lf 56630687883331) (lf 15638241477)) (node (node (lf 1220629) (lf 12483354682) (lf 1220629) (lf 1220629)) (lf 16040468655) (lf 5167996997) (lf 131407546245291)) (node (node (lf 120409073885339) (lf 109962437656616) (lf 120409073885339) (lf 120409073885339)) (lf 104465886920854) (lf 679955) (lf 132507192058063)) (node (node (lf 3422871587) (lf 136354743648356) (lf 3422871587) (lf 3422871587)) (lf 12819292335) (lf 68725718605853) (lf 17249050865))) (node (node (node (lf 1417349) (lf 3293521) (lf 1417349) (lf 1417349)) (lf 10994520702001000833058) (lf 8486430125394151096454) (lf 495452590436827174)) (node (node (lf 47830836387863) (lf 16107233392) (lf 47830836387863) (lf 47830836387863)) (lf 132503030849709) (lf 14832738501) (lf 68726792478765)) (node (node (lf 6241361941) (lf 126456051843126) (lf 6241361941) (lf 6241361941)) (lf 136901614297257) (lf 52232641470535) (lf 62129789599792)) (node (lf 6778363941) (lf 17248526497) (lf 53332690034775) (lf 3195149)))) (node (node (node (node (lf 1161964990027153414) (lf 3211553) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 88859811084653856798556166) (lf 13624713411) (lf 53332690051105)) (node (node (lf 1433735) (lf 1089543) (lf 1433735) (lf 1433735)) (lf 7315267629) (lf 128107668906181) (lf 136905372803301)) (node (node (lf 7896026205551489900678) (lf 1187936) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 4094058517) (lf 14966972619) (lf 139104396091621)) (node (node (lf 4228112407) (lf 128656283091016) (lf 4228112407) (lf 4228112407)) (lf 104466155389082) (lf 136354006221000) (lf 2039929))) (node (node (node (lf 73735) (lf 3326257) (lf 73735) (lf 73735)) (lf 8486322024707295297670) (lf 125907840344261) (lf 106993846205060452603936802)) (node (node (lf 1543675923) (lf 16644087928) (lf 1543675923) (lf 1543675923)) (lf 4228259887) (lf 129206509478091) (lf 61030211084387)) (node (node (lf 7969822190145161576596) (lf 109961363914776) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34638307581975) (lf 101553901350691461298487312) (lf 7584211023)) (node (node (lf 53328528777241) (lf 131956025983066) (lf 53328528777241) (lf 53328528777241)) (lf 16980091037) (lf 999920078253801626) (lf 141304224653533))) (node (node (node (lf 7379454313395251101828) (lf 3162439) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 128105521160357) (lf 98531217821735768159698950) (lf 15906676901)) (node (node (lf 172051) (lf 14362402902) (lf 172051) (lf 172051)) (lf 12819226791) (lf 6241787981) (lf 130857723322538)) (node (node (lf 120409073868947) (lf 125355600674856) (lf 120409073868947) (lf 120409073868947)) (lf 8120639543) (lf 6107586627) (lf 1080995317913796814)) (node (node (lf 11208532131) (lf 136354877866086) (lf 11208532131) (lf 11208532131)) (lf 860289795624386718) (lf 68725987057741) (lf 3187075))) (node (node (node (lf 1679533) (lf 3277151) (lf 1679533) (lf 1679533)) (lf 129204361732267) (lf 40136939708425) (lf 131407143297191)) (node (node (lf 47832447049751) (lf 16912539772) (lf 47832447049751) (lf 47832447049751)) (lf 11879686313) (lf 1695823) (lf 68727060930637)) (node (node (lf 12684861595) (lf 138550679928886) (lf 12684861595) (lf 12684861595)) (lf 16711622809) (lf 51682885648406) (lf 132507057856689)) (node (lf 125905692565667) (lf 1153025970829459632) (lf 53332690001951) (lf 3326221)))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 1204359) (lf 1204359)) (lf 127004935774371) (lf 4899512387) (lf 436900847076114464)) (node (node (lf 1695919) (lf 10201636888) (lf 1695919) (lf 1695919)) (lf 11879686315) (lf 7969930299079227113608) (lf 136904835899561)) (node (node (lf 18143619768329) (lf 15436226662) (lf 18143619768329) (lf 18143619768329)) (lf 3825508373) (lf 16040845519) (lf 139104396091565)) (node (node (lf 10805829783) (lf 119861129461846) (lf 10805829783) (lf 10805829783)) (lf 8389107771) (lf 1794139) (lf 16712016057))) (node (node (node (lf 1122439) (lf 3178813) (lf 1122439) (lf 1122439)) (lf 216195324652584968) (lf 1026932878448541828) (lf 55531981545509)) (node (node (lf 1812127763) (lf 1187975) (lf 1812127763) (lf 1812127763)) (lf 7449468971) (lf 120410416439491) (lf 61030076801099)) (node (node (lf 1269787) (lf 125354526933016) (lf 1269787) (lf 1269787)) (lf 279253966913847318) (lf 132505178579145) (lf 7449960527)) (node (node (lf 10805829785) (lf 15435874400) (lf 10805829785) (lf 10805829785)) (lf 4228341807) (lf 1810525) (lf 1153060608667254972))) (node (node (node (lf 368669) (lf 3162443) (lf 368669) (lf 368669)) (lf 8560081976655523119240) (lf 118211393167559) (lf 61029808365639)) (node (node (lf 237589) (lf 1106016) (lf 237589) (lf 237589)) (lf 1450033) (lf 7315628109) (lf 1941613)) (node (node (lf 2214830107) (lf 136350717116456) (lf 2214830107) (lf 2214830107)) (lf 8120639529) (lf 5570600981) (lf 1076488969238724782)) (node (node (lf 1351717) (lf 138554169589866) (lf 1351717) (lf 1351717)) (lf 12819308721) (lf 105181121531399715726917660) (lf 3260675))) (node (node (node (lf 647185) (lf 3228003) (lf 647185) (lf 647185)) (lf 102816082649251) (lf 40136872591368) (lf 127558852591782)) (node (node (lf 87421443301523) (lf 11275477032) (lf 87421443301523) (lf 87421443301523)) (lf 8855234388183685070992) (lf 7449747535) (lf 110016382146554406048989228)) (node (node (lf 14832378013) (lf 12483035194) (lf 14832378013) (lf 14832378013)) (lf 34638710399019) (lf 122610110881991) (lf 8892402629997261095088)) (node (lf 1026915284114751620) (lf 1153024871049330848) (lf 52232909938719) (lf 3260687)))) (node (node (node (node (lf 1597587) (lf 3309863) (lf 1597587) (lf 1597587)) (lf 100617059360931) (lf 6778560579) (lf 7181475939)) (node (node (lf 270353) (lf 13422862408) (lf 270353) (lf 270353)) (lf 12685025453) (lf 8560262142083443753096) (lf 132506789159081)) (node (node (lf 252219172996677640) (lf 16107315312) (lf 252219172996677640) (lf 252219172996677640)) (lf 30789681315860) (lf 62127843434569) (lf 9298226494919463764140)) (node (node (lf 12819095707) (lf 128657222615126) (lf 12819095707) (lf 12819095707)) (lf 8389107741) (lf 423388948615282714) (lf 68726792364093))) (node (node (node (lf 1122313) (lf 3244351) (lf 1122313) (lf 1122313)) (lf 97318121824421) (lf 56629748359235) (lf 55531914428452)) (node (node (lf 10134659219) (lf 11275395112) (lf 10134659219) (lf 10134659219)) (lf 4058562945784431853606) (lf 981897982156300482) (lf 495455339819909162)) (node (node (lf 102815008792731) (lf 136349643374616) (lf 102815008792731) (lf 102815008792731)) (lf 104465954168998) (lf 1080978823225868432) (lf 110620845065368920025317422)) (node (node (lf 2617548835) (lf 16912449632) (lf 2617548835) (lf 2617548835)) (lf 11732412989545260630046) (lf 6241869901) (lf 770110))) (node (node (node (lf 1286289) (lf 3293515) (lf 1286289) (lf 1286289)) (lf 1400875) (lf 127007486173379) (lf 60480052543558)) (node (node (lf 1237015) (lf 15436144742) (lf 1237015) (lf 1237015)) (lf 11216124826914795126800) (lf 15906480331) (lf 68726792478821)) (node (node (lf 2214830101) (lf 117659958689846) (lf 2214830101) (lf 2214830101)) (lf 12416639145) (lf 5503483924) (lf 62129789829200)) (node (lf 6778298403) (lf 17248542881) (lf 121510666272924) (lf 3178761))) (node (node (node (lf 385055) (lf 3342701) (lf 385055) (lf 385055)) (lf 837765199746654370) (lf 128106595147973) (lf 128108608659657)) (node (node (lf 118208171548823) (lf 12483436602) (lf 118208171548823) (lf 118208171548823)) (lf 417811) (lf 6375989319) (lf 139104396091627)) (node (node (lf 8117414157133615939732) (lf 131953878499386) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 270248416591036442) (lf 122060287959190) (lf 811091)) (node (lf 56627600613411) (lf 5570601027) (lf 105784551419033653416149022) (lf 3211543))))) (node (node (node (node (node (lf 286739) (lf 3244315) (lf 286739) (lf 286739)) (lf 56628540137507) (lf 5570650179) (lf 122610177917086)) (node (node (lf 1433745) (lf 3252619) (lf 1433745) (lf 1433745)) (lf 7315234859) (lf 119310502125705) (lf 136904835915977)) (node (node (lf 118209782210711) (lf 14630469649) (lf 118209782210711) (lf 118209782210711)) (lf 3825623077) (lf 14966989007) (lf 130307900350637)) (node (node (lf 2080595991) (lf 13422559304) (lf 2080595991) (lf 2080595991)) (lf 104466222637210) (lf 119311441666201) (lf 2040037))) (node (node (node (lf 1351813) (lf 3178801) (lf 1351813) (lf 1351813)) (lf 8486285992611741450374) (lf 112713432342723) (lf 6913024035)) (node (node (lf 1450129) (lf 15436128358) (lf 1450129) (lf 1450129)) (lf 8707709976289488486564) (lf 12175328513094859710530) (lf 9150666052579047833768)) (node (node (lf 119309428007063) (lf 92369177608216) (lf 119309428007063) (lf 119309428007063)) (lf 34638307680295) (lf 62128917192777) (lf 7584211047)) (node (node (lf 8191210140627843104918) (lf 125358956118106) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021037) (lf 121510733373595) (lf 17249050861))) (node (node (node (lf 110512261243017) (lf 3195205) (lf 110512261243017) (lf 110512261243017)) (lf 128105521160359) (lf 56630687948871) (lf 15638241445)) (node (node (lf 1677893651) (lf 13422362631) (lf 1677893651) (lf 1677893651)) (lf 11745452199) (lf 6241755211) (lf 130307900137643)) (node (node (lf 102815008776339) (lf 117659019165736) (lf 102815008776339) (lf 102815008776339)) (lf 1515577) (lf 6107619411) (lf 132507192058031)) (node (node (lf 6644097059) (lf 138553766936676) (lf 6644097059) (lf 6644097059)) (lf 12819292319) (lf 6510321741) (lf 17249018097))) (node (node (node (lf 1679493) (lf 3342673) (lf 1679493) (lf 1679493)) (lf 10994736874783114616866) (lf 8486466157489704943750) (lf 131407277777095)) (node (node (lf 47832447000599) (lf 16643981319) (lf 47832447000599) (lf 47832447000599)) (lf 11879702697) (lf 15906480325) (lf 68727060930661)) (node (node (lf 6241624093) (lf 128655075131446) (lf 6241624093) (lf 6241624093)) (lf 136901614297241) (lf 52232641470487) (lf 62129655382064)) (node (lf 10773348923201055662114) (lf 17248493745) (lf 6510338139) (lf 3244301)))) (node (node (node (node (lf 1204357) (lf 3244321) (lf 1204357) (lf 1204357)) (lf 88859811120685952352403462) (lf 13624729795) (lf 53332689952801)) (node (node (lf 1695879) (lf 1106053) (lf 1695879) (lf 1695879)) (lf 4094009381) (lf 128107668971721) (lf 132506789388489)) (node (node (lf 7896026205551422750854) (lf 15301640209) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3422855189) (lf 16040714443) (lf 132507057823949)) (node (node (lf 6375596055) (lf 131954818023496) (lf 6375596055) (lf 6375596055)) (lf 1548349) (lf 119311374549144) (lf 17249018089))) (node (node (node (lf 188423) (lf 3178809) (lf 188423) (lf 188423)) (lf 1384489) (lf 918844288368394372) (lf 1876069)) (node (node (lf 1812111379) (lf 16912523388) (lf 1812111379) (lf 1812111379)) (lf 7449485359) (lf 120410282221763) (lf 61030211084363)) (node (node (lf 7969822186296669536392) (lf 117657945423896) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 279253966913945638) (lf 114912858317001) (lf 7584210991)) (node (node (lf 10625473221738958618640) (lf 136354072559706) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1135011022429847708) (lf 122060556427418) (lf 16980484317))) (node (node (node (lf 237585) (lf 3211591) (lf 237585) (lf 237585)) (lf 128105521225897) (lf 113812943986883) (lf 15369543845)) (node (node (lf 1946361877) (lf 14630469639) (lf 1946361877) (lf 1946361877)) (lf 16040452263) (lf 7315529805) (lf 1071986469458493610)) (node (node (lf 837756402579759250) (lf 126455112319016) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279136297) (lf 6107586579) (lf 1080995317913796782)) (node (node (lf 11476967587) (lf 138553901154406) (lf 11476967587) (lf 11476967587)) (lf 12819341497) (lf 68725987057693) (lf 3195139))) (node (node (node (lf 918828892453732484) (lf 3318163) (lf 918828892453732484) (lf 918828892453732484)) (lf 102815948431523) (lf 44535120453641) (lf 130857454854342)) (node (node (lf 84022336846697872777953286) (lf 10200743953) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 132503030833321) (lf 5436465227) (lf 68727060930605)) (node (node (lf 14832345243) (lf 109963645616186) (lf 14832345243) (lf 14832345243)) (lf 136901614182553) (lf 47834259308566) (lf 141303419314353)) (node (lf 125905692598437) (lf 1153025970829459616) (lf 6510338127) (lf 3162383)))) (node (node (node (node (lf 1335431) (lf 3227941) (lf 1335431) (lf 1335431)) (lf 100617059377319) (lf 55530236715075) (lf 53332622835744)) (node (node (lf 927837191354318982) (lf 11275378728) (lf 927837191354318982) (lf 927837191354318982)) (lf 11611234469) (lf 8560226109437932765320) (lf 128108474212521)) (node (node (lf 252219172996694036) (lf 15704342545) (lf 252219172996694036) (lf 252219172996694036)) (lf 4093943829) (lf 8781650092566125297862) (lf 9298240007368016167116)) (node (node (lf 12819112095) (lf 14362083414) (lf 12819112095) (lf 12819112095)) (lf 68723570860077) (lf 52233044189259) (lf 141303956185273))) (node (node (node (lf 1237127) (lf 3277117) (lf 1237127) (lf 1237127)) (lf 252224121671548936) (lf 1026932878649892996) (lf 59930162274341)) (node (node (lf 3422740499) (lf 10200743943) (lf 3422740499) (lf 3422740499)) (lf 4228243495) (lf 129206509461699) (lf 61030076801067)) (node (node (lf 32437539397651) (lf 126454038577176) (lf 32437539397651) (lf 32437539397651)) (lf 279253416822489110) (lf 941365585509941392) (lf 7449960495)) (node (node (lf 10805813401) (lf 15704342624) (lf 10805813401) (lf 10805813401)) (lf 4228341791) (lf 6510321755) (lf 7449862207))) (node (node (node (lf 630813) (lf 3195211) (lf 630813) (lf 630813)) (lf 8560118005452542083208) (lf 127007486189767) (lf 61029808365607)) (node (node (lf 86321931657363) (lf 15301640199) (lf 86321931657363) (lf 86321931657363)) (lf 62125695688745) (lf 14027432139) (lf 62129722712165)) (node (node (lf 1946378261) (lf 138549740404776) (lf 1946378261) (lf 1946378261)) (lf 8120639513) (lf 6241689621) (lf 1974385)) (node (node (lf 24741763391523) (lf 136355548954736) (lf 24741763391523) (lf 24741763391523)) (lf 17248542905) (lf 139103053766861) (lf 3293443))) (node (node (node (lf 253959) (lf 3309923) (lf 253959) (lf 253959)) (lf 129204361715875) (lf 43985364631560) (lf 130857387475110)) (node (node (lf 100615582834835) (lf 12214255633) (lf 100615582834835) (lf 100615582834835)) (lf 450611) (lf 5302214727) (lf 110016824881924623630434348)) (node (node (lf 12684861589) (lf 125356808634426) (lf 12684861589) (lf 12684861589)) (lf 34638710399003) (lf 122610110881943) (lf 9445818464107209818288)) (node (lf 1026915284316102788) (lf 1597507) (lf 6376087631) (lf 3293455)))) (node (node (node (node (lf 1597603) (lf 3162411) (lf 1597603) (lf 1597603)) (lf 127005338427555) (lf 5167980613) (lf 6778806339)) (node (node (lf 401425) (lf 14362386518) (lf 401425) (lf 401425)) (lf 15906250925) (lf 1663051) (lf 136904835670185)) (node (node (lf 88520954929289) (lf 16643981329) (lf 88520954929289) (lf 88520954929289)) (lf 32988704571412) (lf 62128917192783) (lf 9298240007367613317292)) (node (node (lf 14966579355) (lf 131955757547606) (lf 14966579355) (lf 14966579355)) (lf 11658900734477227884572) (lf 423388948615217178) (lf 8389492828))) (node (node (node (lf 40134926082057) (lf 3277119) (lf 40134926082057) (lf 40134926082057)) (lf 101716168335525) (lf 47834058006599) (lf 59380406452260)) (node (node (lf 10403094675) (lf 12214255623) (lf 10403094675) (lf 10403094675)) (lf 11879702699) (lf 1053955576194228418) (lf 486447590205374506)) (node (node (lf 120407194837147) (lf 138548666662936) (lf 120407194837147) (lf 120407194837147)) (lf 104465954168982) (lf 712787) (lf 132507192090855)) (node (node (lf 2885984291) (lf 126459138850916) (lf 2885984291) (lf 2885984291)) (lf 12819325111) (lf 8389369947) (lf 7382745150))) (node (node (node (lf 1417361) (lf 3342667) (lf 1417361) (lf 1417361)) (lf 32438613270563) (lf 127008023044291) (lf 60480052543526)) (node (node (lf 30238247673875) (lf 15704342535) (lf 30238247673875) (lf 30238247673875)) (lf 11216124826914660876304) (lf 14027432133) (lf 59930565189709)) (node (node (lf 4093911069) (lf 119858981978166) (lf 4093911069) (lf 4093911069)) (lf 12416639129) (lf 50583038361620) (lf 62129789829168)) (node (lf 3020234789) (lf 12685090993) (lf 138553297944732) (lf 3211529))) (node (node (node (lf 647199) (lf 3162479) (lf 647199) (lf 647199)) (lf 1053937981860438178) (lf 110514274869385) (lf 128108608659625)) (node (node (lf 118209782161559) (lf 13422362641) (lf 118209782161559) (lf 118209782161559)) (lf 3959873587) (lf 7449731143) (lf 132507057873101)) (node (node (lf 1302559) (lf 136351925076026) (lf 1302559) (lf 1302559)) (lf 279255615845777434) (lf 118761685827734) (lf 811059)) (node (lf 30239724216359) (lf 6644342851) (lf 122610245099727) (lf 3227927))))))
set_option maxRecDepth 524288 in
private def p2293138 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46406e857e8fc7078c51847cd95fe178c030805d121a17742d18b83123a1f3437e80a9014e1f8c5698776970f078c31e47e38fc61bf43b486ca8fc72b4c5c247cd923216d445880990f721ef439082bb0e6a1cc448a86130306020c3f787cd0fc62e1433c86831222240430e8b31084228cc57a85610522057402d4b858152029c3bc87ad0ee92e0e57f806100ba17742d185e316a224643d78b8195a61b2a5bfc7270f712df636a863896f71124520ca4101052de60ea8b7781a60c725bac61b16e7080c32f4b718a4e18425b7c2f70f052db605280a316d703fc5b4c35f02612d9e05280a3068e0d5c47880ff02612d9629f8b0096c704c44784b61871e1e8a5afc1e306412d7629f856c96b7039c2b64b59884215625abc7210ee92d5629f855896a71c8432e4b518e4a1ee25a7c5eb0c212d3629f855a9697016c25288550fc52d261108676968f088433a4b45897e16ca5a1c725167d2d063908b3f8bd61ee252bc42114ad2cf6293875c9677149c3b34b39814e028c10d8250966f0ec41d983f1074a23f259ac5e30b552cce2a1854513ed2cc630e86df084618e2597c6dd0f412cb6390866e96570d1c594c2f706652c9e30e8b258dae18e2591c3b106891f3e44587ce964302a4051868b08b2125a502ca0501052c7e36086bb0992129258ec0cf063529d60698a7496371cc432f4b199162026406f80e3142d2c5e36b8af4962b14fc585c5eb0ad52c16345866e8f972c2c3c48911123222c405380a501322c141c787b10f560e9447e82f90f960d1c1f983b105f224643c489110c3a0dec517813512121ef42f185ae8f9718743c1831b063215142a1855501aa07740f2800d0c721f2c36f87cd16271f8c02d4b0592322c2c58287891222029c0528b1116260fd43e2872512392c4e390861d0152029c1eb87310e4a245448e87770ef21b543418af696230ec43dd4b058f12244430e80a7014a0fc43d487c5121a247436b87250d721ee424f85e30bce2c12587c0a7014a0d1c1a683eb077e23e2585c90d15fe246449285c916162c3c48089190152029c044808700c2017c3cf87a30daa1b641c78395123a23f434787750e421eec3dc83b10bc6179c1c2890904fe16ac00f84be961f24343c3809908d2164c3cf87a30daa1b6437186e5071e0e7448e805b0fc61f343f780a9014e2c3c39087310eea19e448a4b0f9162029c05280990f761ee41d881910bde0fac041835f077223e2586c6dd0f3d2c2e492891912221b74584c90d160f17243cf4b058b562422581c2fd13fb1f344fe4b01888615aa57fc06100ba178257ec53f15f7034c2ad4af981a60c6a57bc90115eb108431c4af381061cf43fb886f11052156444885495e3103426c843495df0d74576c21b04b129661d68a5895d71d1c10f867095d30d7419e4acd88c22b32573c45f15ce19bc2c187470e8a041c04b4ae7803e117c33786750e8e0892572c4e508692b8e1a98ae1807e047256fc57d0902160a56ec19503420fc2506c5d914192b6e22d841095b3143c281877895af115c3374ad58bc62b4e39087b895a30bcc1f64acf84260d02566c7450cdd2b2e53d8344959311642bf4ac78d0a1dd2562c1f90ced2b0e1d98a7e907f020c1de87f5110220fa560c1f90cc52afe3118abd8886197227ac4f309e92aee17383ea8ff321c43edc0830fb61fe255cc39506f52ade2938616956b178c2c14ab38bc62ac621c8582955f149c556c5e30c2d2aae0a6838c95531c3c0374aa78e721ee2552c5ef0f7d2a8e36a87a095431c4c3bd4a898e262a2254fc61b0f052a763938a9b8c36197254cc61b0cc12a5e30d87270cbd2a561df833e9527086c3384a918e761eea547c4590cdd2a361668096951717bc30b84f589ea1ee2544c71500dd2a1e1c783868ccb1cc433248039112200a542c7bd0a021eea541c08302761fc4402c88b10092a061d88a7f8bd61ef253ec3a5070d29ee1d887bc94f31cb43dc4a7785e60fca53ac53f0ab929ce2ff84b90b6529c62f187b894df0be418e4a6d84360d02535c2f7063929a62f387bc94cf18042c14a658bc61ef2531c2f307e9298639087ba94bf0d941a04a5d897616ca52dc36b05e6096252cc3ab00dd295e293847894ab188c398865c94a71c9c3dd4a518efa1572527c5bb0f452936220865c9497186c31e481b910e206a524c56b09fe1ee2523c7810ab92916223856b0a021972521c4590ce929063f98a3f910e214251ec6230f0528ee21c865c947315042ae4a3785f20e5418c4a3585ee0d2418e4a33884218f2518c61b0c7528be2a08782944b144c5124a2d84f61b4a515c61d0dae1aea514c2150d1219d2513c61d0dba1ae2512c2d1012d288e25d827b0041288630e86c0943f13742d84a1d84d60e2250dc0ed01d6285a50cc0d31265285e103820913cb27940064a15829a16ba509c3c3070d28460738330941f080c19749f5801a07944fa4a0d8bae01ba505c3a913e1282636686d3054a13740374a07859a074a502c7f11407016c3e8c7d10fc92806391865e93ff1f3406689fd8f9600324fdc4bb0da127e606a89f7801a27d602d87cb11121f8a4f9c7ef111221824f8c70b0e1201ba4f7c3b30f7527b622c857a93d710844c349e9889e279e25a841093cb020c3e7888b0fe1278e3f8808293c3103436549df81fe15fa4eec21b0ce9) (q (ReplayFast.packedGroup 6 0x31ae1dc87ba98d3011c0994c6790aa1292632c6c70b61313e0a583868fe305a41f747e598a61cd404187f111161f9462786e50dc6016a631c429082131860c9838698bf067c1c34c5d8dfe1c040374c5b84e60e1262cc1650f451fbe3f7808298af146430b4c5585220c62629c5cf18a30e743d14c4f8f421e7c1ce839b0b9a016a626c2bb05720cba625c3bb189317c43de40cf819e0e7418d4c4782ca0c6a3f5c05b10de1faa622c5f30a8e15aa621c77d0c71310636c87a0987f164c2be4c3d8ee6138c3bc4c3b83320fca61cc0dd066530de2e6879e986b116458247cf8f9e003255acab50f711f4616d805b0fa220a2424c887109130ce15682ab065d30c613c8384982307546084c2f871e0e12616c727167d30ae1c780c50635211e445884698531a7c2c58798984f02fc0b580d8984b073c0fa4c23808e04a2610c1a907d5307e0e88384983b10e43374c1b808e162c0984c198b761e7a60bc5b50c253056283857a9827081c313865e98231b543284c0f8d3e16143cc4c0d8bce302e39887b893e714ac4f980829813179c3dc4c0784f60e12602c4510afd300e0cd83869803178c2bd4bff832605a40dc4bfd84ba28aa504ca090cb92fee3af81d505aa0942554c6e70f4128263be856e8e330e341c2816d14111c463888aa88e2f1c5c0368718909b22244264bf984360cf25fbc21b15d12fd617f83b306f52fce110834497e3110c2b84bef8b9e1e8c0af861297db0eec2fd87bc97d717a430b84f10ad52fa629387230db21d725f3c3c701f60cfa5f2c4e30a6d2f8e30d8af4951b00e45464be192de25cc5e7c54116b12c2e17c82f712b12bfe0d08582948b186c30e89c88fdf22243f7487f881a12fa428c683177d203e444887e8f6324443d88aff121a199c29f85630152028c2da8559101e104c21085911202125421c8b0a901f199c29f890d0b6a1564210841d0ab617ac08888b1013215ac2b686110c2613c40c0815d08962144443880f035d1ec6333853f0ac62bfc4868911116202642da861b179e164408887b10ab210742ad865d148a19842b7856b0572286c05685ed17bf020c07787f5110220023d8c43915fe199c2b185b5121a2f3c2c685910ca614fc05480a5014617ac2ac856d0826037424b855b018a04a41af836911f21ec43514bd985f20c625e7c53f0bd615642098ba70ad52f3636a879e974f02a4051843908862e9a5e5c53f16b12c5e30e8b16974b1e1c48846678cce248457fc78515fd2e1630d8b868ccf199c57f4b2187622e92562c6230e622dca3d8c7c5166e2e12333c9050f62199a3e6c7211589199e47c87cd0cce15ec2c180dd1642288a5c2c91517861eea511c2f7069a0cc2333ca230cce24723d8c905144624743e687b10b0615f45c287a90152029c3d787cb0e7e1dda5c2c43914462e1448e47b1920a288c48e87b10ccf10e43338b85922a1ea43c48bc315362442333c0a9014e1ea43d787770cce1dea3d8c90501fe288c48e878d0f9a15ec2c987b10d062e1439f87ca8f63241448a87b1144624743d48bc28f632c4405380a50f521ec41f84b45803a03045a24b21876223e405380a5076623f41d283eb024e2f22511ca2311f22bfc3e680a7014a2c842c180dd0f521ec41a682f706620ec41f84baf87660cc2590caff121a10e45e7843915fe2f2c48a4a2395fe2c8448a8a2308722f2a511c5b50f9a2ebc5118aff16421d5c3c6858301fe164c5e687cb0b0603fc47884bb0822104c5e9c0d30ac12f363c680a9014e0294051889300c21e243d487b1086a125c351835d07e92c8657f890d14461f34590858701fe24042c1852708722f325d1c42108e52c86511878d15fe164c47885b506ae1e2448880d315f615843c08413063a2c845d14bd1803a117c084858296cf186c3738af494472ebc3e685b517a22f4c5ec89150afa03fc478857b0872041406e8925112622d45b38ba9173e246447e8bdf04f6288c01085b308a20e0c48080d315f604643be803f0cc223d40fc8ae897bf249457d877d0f3e197436a8bdd8e421b325eccbd30f9a15f407f88f1020a03742bd8bd1124a1e3444988b50b6a116422f8901004208845b38ba912322e7c47e827b03a61e2c06981eb023200fc47a4bd788421b9c2ac877d15e92f4e5e889250f9a16d45e98bd7122a15ec22f88f9069a2f625edc4210ac12f665d4891901ba23e444988b50f460e3c5cf82f711fa0cc41d88385179209ec07c802097af2f4c5e889250f9a16d42bd843911f2029c05287270f46198c3dd89ef071e080c1d888fd11ea2f245eac36907d52f4e3e6857c97a31f34486857b08722f2c48a8bcf88b224042938bcd88e61e24210891097972a745db4bc9810a22d40848bc781820e1a5e2c1e306392f0e05480a70e421cc43bb86fd12312cde05380a5166d2f0609588f0977f02a405386d50dba1dd439f8918977b08543384bbb88862ee62938472976f1e244884bb58dae2ece30e863a97630cb433147f38fe6020a5d7c05d00c217725d6c69111e92eae1d987bc97531b643cf4ba7892a24025d2c0dd06612e8e0f188f4974310e406e8570973f0e543d14b9d922a080c1994b9b83a209fa5ccc79f0e421b543bb4b978dce1e7a5cac7530d952e4e1c783ea97230efc47e4b8f86ce04c25c6c7230c4619725c5c2f706312e2621c8b529707) (ReplayFast.packedGroup 6 0x1ffc3f94cc3998e330a666c78512ad331e65b8cc7199a334e3c289bc9993188430f861b006615645a68421019a3322668c1af199f1f644084ccd8b6e150417c87830ab22d342cd861b0c3e188421080cd199615aa42dc1af094e216c4084ccb806613dc664c44b001a214a663c7851345330e3c289b0997f0be43c1831d17b2187c31080d5019a0e444fe8b1309df171c261c4230ab10dde65b8377137625544e289af12fe0be40f1891f11ce3274661834706be2ddc49e4377996e13bc65b837709860d1c1af87bd076e0ed417c8cc71296253447988bb128e25242a38cbe998f331c069831d03c626cc4cc89a70b6e2d32663c8b711de24cc66289308987130c4dd895511ce247c4e289af12fe330e2db81e30f7a0edc1da8cc306a633162a085b70c22184c27a87e9102206bc0aa859c9987184c0d483ef071e2f62261c4c309df25d446188fb12e625c42db85411812156c2ce859b0ada1ef4308861302ba02bc0c3813909de0aec40289e28987130c1aa894b129a251c4a482f90a8e330645d88f30f7a0edc1da8cbf8b6e1e0c2ad859d0b36187c3108611015e13bc4f244c38f7a1ee41db83b505f2130c4a5894d11e622ec4a389490a8e15ac2db859b0ada1e0c27f85590ab60fec0568cbd8c422792261c7bd076a0edc3dc82f9197a235c48789b31332269c2a3856b0b6e1e0c2cd84ff0c22102435a84c313c620ec2534cbd85f21ef41da83b703c60c641c7839307220fbc1f681a905aa08cc11d81f90062026c1a180dd197626944cb85410ad932ee3098a8b0b8e281265cc355069a25021bbcbab0f7a25744b0894112c6257c29f835505f2078c2db831906ee167265bccb5134a17cc4cb4cb58bce17ac4ca4cb385fe0cba658c5070a22126a657c27b0e3132b64dd88e7123e275c49e86130c2206b40d58cab8a4a147c5024ca981ce15c2653cca712820d644944ca786a20d3c4934ca592ce1b744b14ca3833206e2650c2cb059e074a64fc21f0ced32764b58bab12fd326e62e86ca99331a0c3374c978a2214342084c95807600dc2bf410d8346043258dc6231635324e4db85bb135532464b48b5112cd323e39186b8991b067c0a74c8b948a322636e8638990f187431c4a7d94fa274436e89c2990b02443034c8392f2259417f83b306f1181604886088c0718140498602984b023c0458608809b028c0264a7d8db21b9c4e04a37820a0cfa476c2f5053e23a614a86cc91cb01ac0a748e1807600e433b48dd8d96232438f48d992d6228446ac1d1067923160e788c491a3078c51b48cd89761042464c6cb05361b4a462c29703e123060f08a30804322ac01048bd913e230245cc899117922d645788b89167228c45a48a1915a22ca445c8a91115222644e8888910f22544434881914e220243bc8a510ed21d644b887490e7226c439486f914221ba449c3bf14f9025e449809690d3224c43448439122210a01ac023006900ae446802a911f009c612404d80460132024c0230091012e011804a8087026c021404181360102022c09b0089010e0168042808300b40204045805a011204bc88f012d006600c8096802f005c04b4015802a025a010c8e5004123064668020917b230401048b991da008245ac8d5004122ce474802091172384010488991920082443c8b90041220646e802090ef23640104875917a0082439c8c5004121be468802090d322d4010484391660082046c08d0041022e0458020807700ec01040398072008201ac035004100ae0158020811f023c0104037806e008202dc84300b50036421800c905b210c416408390de020a3ebc86f0fad2196437886490bb21bc42e481390de204a3f4c8810fd11f6644087d88fab22043ea485b9102216a3fac8870fe91f4e44387d29063221c4184817910e205a3ffc8870ffd1f8644387e08c5b222c3164857911621a241dc88b10ad20864458820902b222c40a481f911220ea3fdc889103d1fde44487fa8c5b21cc31647f590ea18b23f6c8770c59020e3fb80828fd31fd4041405b8fda016a3f3c7e700b51f663f4805a801b1f6400647d78fae00323eac7d500191f4e3e9800c95cf00645734a1b805e286a50bc031142d2f4600c8bd099031c8c55f46658c461992614c36f1851306e1b78c1a97cf0d7c5f340f1805e03c216ec09f05b90b7e04f82de835f02740d741b1813a06c216dc09f05b503ce01780f281df00bc077420d80620832105c0310415083e018820e889300cc224444d80661132225c033089514a605085288a5b0284296452b814214aa612c29718492f960548be495cb00a4572453b815214ea233c03b08cd118e01d846288cb00ec2324433805210ca026c035009914f6054853c8a6f02a429b4539815214e206cc02501b10bd605382f4809300d4024404b806a012a0dcc0a50371289601d8a24821300dc084410b806e042a086c037021908ae01c822a844b00e4112410f806e043a217c029085d036e01280da83ef009c0fb4229807208a2116c0390459089e01c8226886b00a421a4431805210c221bc029086d07d601381f483e7009c0f941f1804e07c25ffc0a517fd309e0128c2690ff136443f4af180522bc263fc047026131f6230867698f712e43654c79836e0fd263bc5150a0e1de263ac7730a121dea639c4b918e31d243654c6f86962842636c4590b05))) (q (ReplayFast.packedGroup 6 0xbc417586fb0cf21b343388d7d83a209f266ac3b719a9071e4ab81c706aa276c1a4896d068e249411889a314fe14fc2f583b1067e35de06e856c9a2b078c68a423186da16241188798838f16540e3895684632f9c07f857d0afe0cfc1a085ff0cd60f1400b8226838f044449188eb1af62f644918ceb11d604446bd8d69076a0edc69a8d470bde278c68c87ef16261f746a983b312da0d7c1d882f9071e35dc3c183ed038e0b541188559083e010a6bdcceb1a6a07646ad8d55076e0ed43db8d469aef14fc4d1877d19d634d4088892311d60be46b483b1076e0ecc1da83751a8e25b42f7835f01fe354c1a181f9039532fe65f80049aeb1f840fe8043046d357e2098558997f1e1465f8d5f12aa32e43c48d751aee1ef26bcc0ff159135de4a68357124e178c2f5894701fe160c2be84390b0e251421084730c1615642b0877d062a28ca6bac357124e0d1c1d8833f01ba03fc4a38d6d8bd62d726afccbf068e1e141a4835506a635b44b5893d1abe1ef26b9cd6f0442160c2ff8d309ae310e454d4ac98b0e2b226afc921115a178c2f58d5f13420f141e380ff0b0628943dd83411ade27341138731002e07444e984b90da535be11084611a6135b649e896b0762357c19f80dd01fe2d744d04d678fb61fcc42987ff01de03342258d61884215726afc5eb19da268265fc2f90b2a32fc6b08d3519d60c740698d671aba357c6b483b7076a351c2f787ef13c61f744058827162634640d786190a42149402182dd047535ae4df8a431311351e6a381af197535a617c831d01a603346758d350f761ef42f885ef0572354c3f789e30fba202c4138b13100a34640d7813b0c320dfc29085250386010c16e82309acf35946a8802d006208da6b2c09b013e08ea12fc25f06f9358e21085590efa28ca15cc2af057208ca6b0c2f90b2a078c0ec81df1a6a35746af8d551ab61edc1db83b51976351c0d780d31aa613d455387350c22171c68887eb0fdb1e0c2ae83ff0fd9357e3c488d69ab71ef42f785f10f7634d40ec82f91ab6077c0ec81e305f2171c68c8d110fd6278c3c187370e760ad43f683ff06f20c5c2ae4d5d8f12243a6adcd4f1a72150c2ac8d5787fe1e0a69cc7d50fa620243f9813b1aad34de3c489c4997f0be447988bb0f12253465f8789129a22ec47982f90b2a34dc0ee8d551a72178c2f885ef0f6e35242da8d190b5e278c09a8d57856a0dfa6a4c1dd1a6a0be46a78d57062e35226abc55b0ac234242118b129a9b1ed42d7838f1a9934e647988bb1a6e1e244a681dd1aaa34d417c87bd07620edc1da8cbb1a8e06a40d780d306360e3c1f88d570f6a356439687351a7135663f789e31626346421185609aaf22ec44b88f511e616d4506861105e232ac4a94d559a6a1ee43dd85f10bde0ed46a9c7ef0fe6278c5898d190832353c3e94d5185f2078c65fc6b5197d353e2a280cd0ab510662a184190ab1353609a837a9a970be418d80cd11ce247c663c331189a331c0784d4986f62a0c1bc4d47901620343f78d191a8b13d43084d438a4e26226a0c4210c7d34fe4e18725138134f630e899c9a7709c43664d3992a21bf44a94d3783ca341269ac2f90726035418d4d3383320fc2698c019002a00e2697c03f0471132635d84c90d8134b6057813a9a5707e41194d298dd214943ae4d0383c6186c3f1873b1a05338630e873719c1349e0f18bd89a4b078c31f4d2393b21c9c4e74a83856a2a0a660c50d10fd001600289bd198226ec4a58d1d934a3474690c7891365347e312862713c934761aa85411216234c17c81e30f06345c18e861f0c42035406689fd1626130e2de84c29a1b11643418cd38e7e19ba660c00519a5216e39289ee86ef26d439389b8800b0ddc6608d0d000a179c42d4d1b8f12269a68cc5cb0b8e280a68bc35519d70be467540059982001442dc85b134e33663c489b090b70d543c682f903c6336435ac31d0aab1df42aa863c800b1ef41da83b717c21ee417c85410b6e342c66287830b3615642ad8613000a01ec35a84c501aa216a686cd0d1362276c2f387bd17560ec4685896d127e0d846764d158f0e271a686cd0d0bce343a689c72713dd34460ec81df166534366868d0f8f0a26ba686c7bd07620dcc3c28c9d1a1633bc49e4d0b8b6e150457d4d098a8615144fe4d078b8e33c2660c2f912ae25246608d058f122532660c5e70a82330259dc6d51675153e2a787d29a0718f44f184d31405340637b805b10f933fe1fc844c99fb244c46d8a0499f714445f3860699f311ac3084cf781fe15f267ac1af0c3133ce10081fd13c916e62dc8cf18a421842677c35f19db03fc19f4ceb8722077c18c420f847608e40de820e908b21344224377996e0ddc3c489b1137a23ac49189a30a7e16dc3de83b7076a33a62ad80d31989339e5ad896899cb141429b437786e60dda671c2d70ec9338631d89e30dbe280a66fc3b7076a281266ec52708ed336e01983b50f7213fc520844a97c3028404e861686ef0ddc1d88be09213242400c8015002e21ba66cc8cf120e25244d781e306aa32fa66bc425001a212a661c2f90f052f8665b87bc86ef0ddc65b8cc312ea230c4bb897312e216dc2a08be10ab22d342ce859b08d2107406a80cd0ad615b466581870f0604e417d87d3100d332e30d86211995330e6618785138d33561da8bde998f) (q (ReplayFast.packedGroup 6 0x1d8c6b48033116e232c07f857d0b0e33723b1c3b11b82097e45b8cef11950556002837302aa097c5d58c9d128223dc6568dc884bf0be42f885ef0bd6097c47988bb12aa250465c83b313de353c6638cb3189a034c57d89e3063a06f468a425f8ec616546e8807913b625ac1d9825f13dd01e62f785f11b8a0ed403c47639ba217ac2f785f10b2a1d8c4ed88e712d60ecc1a489ef1a960e4c1c887c513ae1cbc6e6476385f2373c3b183379ad200bc0188337117d1d8e1aa85ef0be20ecc1da896d117e1f143f78d9912d2202c2928cf482ab0be400281550ec61ef41db83b5195a255c47988bb12aa0d5c06987c512a634d418d8611072232aa656c3530f7a0ed41db8d0513b61f146758111195934a60ec831c9a0b37446a28dc48ec7165417c85f10bde34a44ab88f3117625541ab80d30ac234d418d831d07221f144a987630f76352468247638bde17c41da87b71b821fbc6558a03104e134c16d8762963b0be41c98b1c9a5316546e88d290f7601e44ed825f8f8a275c39785e30b2a374403c88ad1242239c2f885ef13c6097c473835301a637444f182f9063a07646a8407981a60d4c2f785f105f2371403c8d5b063934a61da85ef0be237144ed87c513ae0d4c69a85e30be217bc1da8dc5115a24844738dc104be1edc694425f85f20a041c88a0d15f616bc68a813504bd34a65018d291a6d3716069835305f2345c18e81d91a7200bc016811882ab00146e2895711e623d444b88bb1bae1ef43dc83b7076a1c843e2895316a21cb40aa89509baf249c45d88f30bc617c42f785eb128e03fc2be85830b0e10e44a28dd30f76375c3e289529baf149c39787ef0fba375602084769ba717ac6e389469b8b00146e28be10f721c843de83b5076e37244ed88ad1242239c3e289d716a21cb44e981558fde202c17c8613035e054c1c9815513e20df412e86cc9b931ef41da83b71a2e373c6a386130c2223ac0d787c5101a238c2928a029b8b00146e287bb1ba237226e2cdc51ba3028404e86189b931c842f585e305f237241c98dcf06f20dec4ed893d1342097409a80ff0b5e16cc2c187ad0bae103c28586cd097d37262ca8dc9127a22dc6b44dc98bd616546e489a1119635a26e4c5ef0be2178c2ca80ff0afa160c2c3843919ba276c47389910f8a275c39785271af71fbc6e44cdd9ad200b447588c70f8a33744714d6986aa35ec6b44dc59b8a17ac6e7893d1b8e26826e7c3551a69371e1d88cee9b8b17ac6e280591b8e26844658dcb86aa36626e3c5e31a2e239c49e80ff0afa161c1da85ef0be21fbc40581af0c32371c1aa89db1322149c3e289d69b8f01646cc4dc5876a17ac2f785f11b8a268c46587c50fde372c4cf4dc5876a17bc2f88dc706be22dc6e28dcd8fde372e6558dc9901633d26e3c3b11b8e33b445b4dc7876a0ec42f785f10fde202c0d78619195633b46e2c93f0f8a24ea6e1c3970f420a1c1bc4ce38e5e338a6e0c3b7076a278a21fc51b087e11da6dfc4f509fe11da6dec6f311812ebe17f8bae9b6f135c29b48039a8a1fbc6d1880b099e33d2002c803000a36dc6ddc9a51b7316fc5cf4db79b0600126dac187016a04ea6d9c18d0306046a2f4c1910bd2278a6d8c01710e936be00b88a099e317346784dad8ae215ac05c80ee9b5702b42a5856c9b47280c6d189e29b530bc43bd4da78e6227326d2c51b0c2d368e2f78d4509ea173466886169b431acc1334d9f81fe04ba6ccc3b5076e36626cec033005e15c26cdc1d913ed36666758a0313c617bc40689e309ea06bc30b4d978306184a5f5c1af17d5200e00288031b06365617c83950f420de43dd86d50d62097439086cd136d1ade35b82669b27035418f4d8b8b1233da696c2f91a6a34b418d4803800a0ec41db83b3076a200c6c1890d129625846c58353126608c44b083950f0e26cc5cf85b50ba2174c4998361121a228c48588d30f422cbc37989b716261fbc276833f067a2f9c07b86090b5612ec01b821d002d36462c586870f31363e3c389b29b1b1a643cc4d8b92961e1c46889b2949317e45244d8989fe15aa6c3c5f9154d361637986f113ed200e4018d831295200e1da83b70b2a360c469890b13761fee1aa82f9072a2e7c3d08d1717b234d418d84d503b203342a98b130fce1f4c3c188030ff618a409d826706f9360e2e48b9e9a8b17bc6a244198fde10644f14d818fde278c68c8d150ab61564211841d1626032e06587ce9aff108423a4d558d062a3a69cc7ef13c6346469c8d150ab534e606880c908332c4c20c87ce9a4f20ec4f14cbb88b219da0e3c6210c3e1f3a002c005038e32ec4de4cbf936a1cc44db4cbb92961e143c489b303c6242c46982f90b2a26ec1aa8d27071e0e4c18e80cd01a624cc65d87bd0f76178c2808d39132e32fc4b08cc7031e0cc269cc5010a7e17ec3c186210c3e34e265fcbe706be243445180ff0b060cfc1a08439078a07e46b98a99136932f64dc8725136d32ee48588d307620edc1d983b512c20d7c1f682d5046607e41a180dd01fe265c29f856d0ade1e0c2fc84051979071e0028cbf12ae071c65d893e9aa3346457d8d158a8615143e74a6f9a2a034c1a98a6e9977034c1a9892311d60be42ca83731aa234d4675831b063a271c1c781d91ab635541d883b7076a1c843db8d5319762a9c39a872d0352273c4ea89d907e2) (ReplayFast.packedGroup 6 0x388e0e081e69c43028404f8e1d1c35387e069811899d70e545cf87a10ba2174c67587eb10f6387c46886f49c3f0be470c4e1d8dce1d9a70dc787121d0a7614e82f49c330de435887ba9c2f18943c14e1588fa102c2184e139bfa278a3fcc7f90bf93846207850b08c5383e0f18bb49c1b1ee45a887271391382e3c289d89c1303340e34e07818a1572702c02d0062235c0f1823695c7034c5714e038142027c3b24e01876a379a6ffcd6503c6243a6fec1c70f0537ee30e87829bf300cc017856e9bef1c943dd4df58fba010a6f9c5291be3016c4334d9385f20e4c6c94def88461ba46924ded871e0fba6f5c0d3178937a632e877d0ad5379e39787ba9bcb1fbc6ed8de11626378e2e686ed0f3d37862e783990f45351e2938b7119e2185c2e78d469bbf0b643b34ddd97de33c45894ddb872e376637787a09baf0a443d04dd3847208dc14482dc9b9f1b943d04dcd822a08e269bc2ff0662331c2a280ad016a34dc2ad4dcb8b0e33da6e4c62703fa197a6e3c40d09b210c26d0c52509a61d7221dc43b1af5040605680f080f30ab411c4005800a01e43e38100839307246d04101820226e40808079000a1f0c4de83950f421b9c6c74dc58dda1d726ddca6f0cdd04066c181009b3b0d4c57c4d7b8a9215aa655c0a1195533361ca8b9f18a61e842e686f31625040603c81011999356e2a38782820301e40028785020134860fc8a9699bb03745ae4a6f887222be29f856a82031f1c4ec892311d604042f885ef14de24fc690896d069227bc3978ceb1a6a278c6558d191af51fee3438a8e82031f1c4ec892311d61ef45d587b907620edc1da896d0ff61c8439687270fd2273c4088101132633746ad4101924a22bc343866f0ce2114c22b8221044622d46988101067d366668a8d95909e11225c7c0ff0b122e3a6c5cd150f0535a6202844a9ab7149c30b8ce9035d352e69a825e99bb0d4c3dc872d1b8233745b84d498b0a27b26a3c1ab140934b628285389a43178c2f58d8b1345347628584be99b7336c2d547fb86c21f0c4b6407980f21fec682cd8313751fee03c8d0511a6242c4a58dbb0b2a36541db83b50ff534166c1807899ff172c06a8b4c99eb274c30e89c4999f184c3088181035e14946674ce98a4e2dc40b0861699b7067c2d84cd5835e1fa44084cc58c2e13343094cad807e36fa541c2230ced233e10e833c90db00fc3f6c47719fe11e23b1c7c512d118b63e2898e82ab0be467a407985f2001403c88d3137a242c4a589bb06aa05545d587bd0f720ec41db83b50f8a26e45a8872d0e4e37043b1896105f224cc1af8ced1216234c3f987ff132e14fc2b5856d0f0610140778d67000e18b20aac94b06aa0be40aa876381a60c740f18d2082ab252c00281551a390cde33e8a8e82ab252c1aa890b11a60be46e78d1702aa1e244d981e3063a03342a985570f0618fc310861f09aa27da12fc2f906360dec1bc80cd03162a0a0aac5951266178c4a583551216234c17c8dcf1a2e353c3e289b902aa1eec54287210e4a1cbc4db825f031617ec0c7837f132e0cc412e89610d9a1d8c3d68c270b5d097e20c89e30fd22014436813b0bfa0dfc29f81c90f0505562ca89331216234c1d883b312c20d7c0aa85f919da265a0aac3b507660edc6e08cd508321fcc3f48a03001628fc43685fd0a7e15bc3c185590c4e107c2254079800a055403c87bd076e0ed412f88f3117625242a085b719d1097e12f8d0b195a26bc2e585c70fd9097e3de825f0b6e172c2e388cf120e372c4d7425f8f7a0ed41db825f135e239c48f8cc484bf2f846e440798bce17c42f788cf120e25244d889af00f2345c6e78d69076a37043f48d1910221f140d789ad195618620aac2f9000a16540aa83370f7a1ee41db83b504be255c47988bb12aa172c3e289530e5a278c4028d1919b60d5c6824cdb8f722eac4a088f30f7a0ed41db88bb0e5a1fa440883b1124e06bc1af8ced128e14fc3dc87270f7a0edc66d87829a0b0e4417c8bd91a5a0a0c1be425f84be0d4c3de83b5076e1ee42e585c70fda276c473891f0f8a275c3968d048fdb034c1a987bd076a0edc3dc82f91a2e0c745f081e303b237143f5807b154e1cd468887ec99eb0e4c623425f8f721ef41da83b717560be42e5825f13b6239c48f896b127a1f144eb872d13c634646e3839103be268429f831f019a33542b64cdb8ad6185c202852719b5097e3de83b5076e0ec45d58d1717c2351c45f8d9d04bd0cde2da82f90bc617c42f7833711e622ec4aa85af026a33d4493835701a60c6c1c88d191b82352267ac8bb11e617bc2f88cf51a931eec69bc37f06f60a1415a8d1913c533d61d98dd312810cde19b83530c1a034c67a809b023933d61a985ef0be2165403c89db11ce33d43dd87c513ae1cbc682ccdd13c533d603c88e706a617bc6e08cdd99d634623b1c0ff19ba15f219bc60b0bd6178c2ca82f90ec60cdc04d891f11ee23bc481835507660cc465980dd0406244c5648d050b050cde2f585ef0be20cdc4ed88e712d60ecc1a489ef1a960e4468c87c513c61cbc4eb43378bde0be468b8d19066e0ecc45f8dc08ec7182c2f585e30b6a33d43b1809b11de240c07f857d0b06161c682c43908ee23fa67ac93d134203fc2d7857d184e33762c3804d01fe0d7c094880b87ba33b23b1c5eb0bde178c2ca8d171a32)))) (q (q (ReplayFast.packedGroup 6 0x1e7c5d487a30dda222c1c7839d070e0e14501827913c613b42fb8097029621ba033cd8b00260044033800f0e421c9444586cb0d9a09e411286770a1612f404b8463078618040a583870b5e0e3c755c5b50f4527fe17b834d1dc6224444680130022003c36a879f0f4216d42e485d10b7e174c1cd8b1310de218c45586fb115227fc6268b3b8e6a1fba4ffc891111a004c03387bb0f720ee42f187ef0b5613b425f48639122280c4318ee313fe1d7476c84f50a5127fe448888d1d5520e60098011001e21d459d863186e618c441c883503c60d3417b831d0632058c1cf828b052608ec69284210fba034c021483983c60d3417b888d063a0c6441c89ff1d2920e60b18891111a0a4c1cf88390fd6134c31e89ff8c42187c4ff4ee387760cc40c787bc9dc31bc46928aaf89a21e7a318c1e3155e0d3417b879f063a15543184aaf869a078c17b83190f3a3a7215ec2bd1c2e2aba755c72d1d5537661cd8dd89db70eec07183309db3224444687b90f761d740c883b90a3a148c5024e178b92228a557c2bd11322abc17b8891111a00a40098011001e009c0108b97114a1e8c3cf839d07361b54376865116261f9c33f88810e4e304c6a78d091c2e1f4a557c34d05ee1e8c3cf86d5155e229474d8ea1062e1552557c029004e1a4432842bd845e22641a682f71b160dcc0098011001e22d41d28aaf110e3b6c45587c501a63b642da88a315f2156c2b0831d1896351414782bd106a21841cf805702be186408e84710a553b660698891111a1ed43c486d50dfa2294454861d0f062bd4733863b16620c6c0ee8d151a121f7c76c8b129dbf16d457d4edb86e63b6c4514edd8bce1ef42ce83b1026a0e1a76dc34d05ee22440698af9063a0a3c76b8edb0b96171c7664edb98960a3c6a282bd0fba20d476d81ad073d3b6e30c811d0a4e011215ec891111a34243f781bd037e0ee46198c4d05793b66022815f02393b5e069889115f615740b384d11d9b0e7c3ec883696771e244524aaf8026004400783691dae00844518d8b074a22641a682f70f1a22440328063004a008c0138ecd025204bc0d481b5155e0b541ec82e7070e0e1413f80970f12054427684b9114a3b6412b8b3b11021a8430d8727152e19742c3889f0bd6111450d8b5c96771a2c3a4889d16761b2a76cc2d50052008c0098011001e091411687490d961b543b385190a4e222422b8496955f004c008800f1dae00844518d8b074a226403280630046019c013825104b607e419783b1070e0e140a882c704fe025c11684b90d161d24335889d0a7a2abc28b4ed79b160e940118011004e0bcc7498ad104a21a141e0822c95a31f145684ecd86d2228c6c583a511320d3417b806500c600a401180130022003c01380dd06620ccc1d881f9070e0e14128819b057e0bcc087815104fe025c01085ff097216ac2da8ecd0352048c30c85190a4e222422a84949d9b0e943d483ee9b1722640098011001e226c7668ed71142362c1a688a3076622444468a7f18921eec5428d369b17004c008800f114222d43c488a501a60d441d982ff1122223418e8bab0f762a14198832f037a063c62680df13c6071c6c54ed7801e00440098ed59d9a3b4e3c288b49da3108453a4ecf8ba21e7a766c89b1b06228a765c4fb1d930fec25243cf804a008c1e983cf02513b1e2f68d969d8b03b42b64ec3829616cc364838c9d83011408c4e9181ba03fc7484c49876e312275fc35715f13af62f98b5c954b1cb45524ebb82ce058c5a64eb98b0e15f275bc72d0bde1ee275ac1dd1a293ace2fc8a789d630b9c1694eaf872a1e82756c217078a0d0a755cc4d13c53aa64f18ea7877231343dd4ea584f21b32751c5690b0622f2750c6310f3d3a7e3c186350ab93a7669281e30aae0c72318c7830c62156274dc31d0c6e158274cc52b035a186274bc1e317653a4e01180271d253a560f1863a9d270bcc12d4e9196ba227a747c5af10dd3a3639089ee9d17078c448888d1bde39fc5194e898c3e18844fe4e878a8a150c4fa4e858026004400786810d363a0e4408b8510e93a06393875e9b3f00940118d9e9cf739ec0104e7f8c3e18844fb4e7d8d0e229a73dc46b110139e637e86ca9cef00a401180671a5b1264696849c9ceb1a1c2314e7388d60082738c6e7004139be211841d13ed39b62e487a29cd714fc5ad4e69804a008c0da80fb0251399e0f28bb29ccb1c1c382806e9cc7080c312833301d61f4a730c445088e279272fc5b715f53976069855c9cb70e1c14c838c9cb30ac40e182649caf1dfc18c4e55921a005c00a88b29ca716bc2d9817b09b601ba4fac1dd13e939461cd8e4f8de61e82726c62105f61e0a235c61b0e4e11ac32e4e4b80663932235c7270f7213f423580330f76392c0c8861b0dce380c3ae87ef0fb62184429863909fa0fe426584490bd614a2726ca031c8511ae393861b0dce1d7423586389c970adc54b4e498f060cc4197862501be038c50b4e47872a0c6a722c19b0211390e27e8e418322278a71fc331056e0cca71ec21b06ca095a71dc697008e1262500c623140138e600b8019006d38de2fb8aa69c6b1cfc3384e338142026c23c88fe9c6317dc3dc4e2f85ba083a716cafb126938ae2a0859c9c530bc43bb4e27872a0be45cf8ddb0f7a17442e98a0306f63804542818b13c538960df828304cd) (q (ReplayFast.packedGroup 6 0x221c451888d805222942108891111a034c52885610aba13542e5877d1d0e28ca431c30900ce218c19f8e3d81fe164a44bc2cf1dd5218e04b85928edf16fc2ac43cf87de0fac3b787c88613225c44e83070022003c009830910ea00a44528421002600440078e85114e349401080d5019a1bac745430980522294008800f00260c244318881079e0082453c1e3178a1dfc5194897805222940338023002600440078027114e225c5b3c25704363a4c0fc8b671101229e44e8e3d060e00a44528421114d3a4639887ba914f00a445281e3002600440078d250c7a292c36a861d114e222c39f8cd30ce210e40fc847304663a3e28c82d50ee938f60098011001e38f40104417882e187c31e4e6985f627f271ec029114a10846928029114a108437581e314661df42ae80cd01aa3a2a713c455092d385e06e8d6c9b1735b444f4d638f022bea456c5470bca15b204bc067077e226c4518097000922a62e48b54860f22a4008800f00260c1c4568067077e3b52454c011001e004c18388ad00522294454887506a6078c44a8ed3114600a44528d8b0b92358c44e48a980ce0c1c4568347005222940098011001e2fe445488811c2e00842358ed29c2f0d1c7494ceb89721d043654b67952e0082454c029114a004c00780110612220434d869f004222741e7cb671da50c260338023004e1a2471e430791460d5c44a83cf068e0044007801306aa225c01488a500ce2244446809717f233ac440877f0f020bf417d8307061228c431e855b09aa10742e485cb0fa622d43f38ad10dd6008204bc0671cd2018c0098011001e0ec41df83c5029e025c3de8a7f0f76179c45e886f01fe29cc1a088a904361cc444043cf86ae22541a380130022003c1aa88970cd222d41d2889b05f233ac0338023004e0f441e7833b04a133ae01488a500ce004c008800f17f20cfc44080ff0c36227c4ffc53f0f0519a61c78e6c8adf14fc2b740299c4e004c008800f0f1222d40318e17012600a443781510b7e2e7c77487a28053004c008800f0f1222d44ff8011001e004c3c488b519d6008470b80951d223c6c1ce84b91bb23a3c0fc8891111a00a401386d50dda1e7432886cb0fce353c39086691102197c31286270fa53c6e25c87a30f4216d436a8f198b563c4628a86ca9d23389c0098011001e1e2445a8ceb00420194454827f0db23c4270bce171d213c3e72187b89c2f003c00980110f12385c45a4e918022004c0078e8f1c4e1e2445a8067173e1e8c439838f1e1e0e1c163809717ce052c78c4e8f9c4e003c0338345067a0374748889f16ba178c747835f02153a46007801100261e2445a8e2700ce0cf41a3834501ba33ac010889101fe221c0698dd9022e3a442e985c90ba2280c782c80d03623a8e0c181850f793a460098011001e1e2445a8ceb0042389c033833d068e034c448888d0ab61e8c3cf8781073a1bb4574831d1a2221d2747c0130022003c3c488b500ce03ec0cd888701a62bf477d85b51d1d389e1d880130022003c3c488b519d600840338891111a0efc713889a99d7004c008800f1d46227c29f8789116a019c67588a30b922bec44a835f067e17ac7484ceb802600440078f0510ea3c6c3ab8789116a019c44883b1077e33ac44d4ea39d463c6e0098011001e1e1c45083551e0a225a751cea311453c66443886f1e2f034c77d4ea3802600440078f0510ea1e2445a80670052009c6c18c530b9221cc3cf8d4f0daa1944347889d1d46225478ac35f1e2703fc54a4ea3801e00440098789116a17240698afb0ac21e042a1841f1d460c72788c7a11e1f003c00880130f1222d41c78395070a21ca786c09102153c2e16682269e130bf43c14f078e4e198a782c06706ba1a447494f0385aa3a02780c3030a8a1e0a77fc4f10a5929462108a5115e93bf62df87a29df715042df855a9df3149c3b24ee9871e3ba277bca85198d3bd613c838c9de715e424a4ef1902e079a777c4fd0cb93bb652988809dd70b1c3664ee9870e21ca773c81b04193b9613c86d29db317cc3de4ea3912222346cdc1df1b3539f630f87d29cef1ef454287f89b1b1f3c7214d8581a6047244cc5e516b5019e0098011001e019c45688991da522ae2f58e6a9133226445280670f0e22b244cc011001e004c03388ad113222ac44a836d1b1622742108d85112e218c01086e70c721df470b8b589b0b108417b8891111a0d240f18a33178a3494310861f01aa03346c24d8b86da004c008800f0b1628d40108e7708d639f251ac7c71b1922ae44c8011001e004c03388ad1156229c51a883910e928d60098011001e0dac3448e9300421b9c4ffce170f3d22ae23588ab1072225c1b588638d363a4a41cc0d303c628d2318cd1513c50af6112867083b3089433b40679132362c0098011001e0af443a8631114a20e445a834d05ee22444468ee313fe019c440820306660cbc58d83b91116218c39087390d9a278c12e81d90c4e18943e780cd1a9e0c742e885d303be280a0ecc88d0f0634540ec81ca90c703740098011001e1ee433185e308723a8a033c0271132362c0098011001e0af443a8631114a00a441c88b513fe194417b834d1dc6224444686790cfa008444e8dd900ce1eec3dc83b107723b642e485d10ba6392c4318a030f3a278c18d84f50aae11ca76ccdd9112222340098011001e) (ReplayFast.packedGroup 6 0x307c11240e5959624040728f4b087503965d680dd014a028c5e08f4b1b762eb406e8ba7122a3d3433f88f514f219e448e862f11622d440728b630fa61fd42a580b70f052d8e17d8d2881cb2eb406e8ba7122a36ec7a6867f11ea039453cc0a501462d8a072cacb12022e9c48a8dbb1e9a19e448e8a791ea219fc47a8bad116202645b480e5007e1fcc39782d70f7e0adc11c4b6991f2037405280a316d223c27a8cba7122a36ec7a68679123a19fc47a8bad01ba2b2c48088b1014a028c04c80e701da03ac478812b018a3d447a5843b14f23d4c4f24f51869e3d427a9c3b90e5e1efa7a8c3011a513d3e4588dfd81d60ca46fe4f4d92222b2c4808bad01ba10847a64dbb974e24547a587b90e423d2c6dd4f4d814a028c29f855d178303140698bc09e932cb43dc4bad9e962d72565cba7122a22c405480a308d22eb44888f4b1e921a2c34188f5123a2b2c2b8856d0f7210e43be854b0a921cb424a844b0826213c31e81db0f9d2b2e5d38915175a3d2434588f5014a028c06e8acb16c70d1c1ac8b629597037448a8683123a1a2c47a8f4b122202a405280a31e9e23c40958acb11f203b40758f4d082629bc24a4f4d818a3d342ae4acb8146029409580c50d1623d40548acb092a104c0f18f469e9f037448a8f4b122202a405180e701ca038447c8acb1e9e1252565c66b15953d3e341891d0d1623d420987b911620264397872d13c6071c5c34f4d916202643be85490f7218f4397872d03b627927a4cbad0152028c030849b093a102c21a4bad974e245405480a30cfa126c21c853f1e9615aa5d3c0a901463d2c5d38bad120214fc2b5843909361a3c5bf891c975b22c405480a70132110c58085711bd21df42a585490e421c9c39887390f7a198448e8919031a1bec6798bad0ee92e9e4888ba70b6a1ec44868f4912493d2e2f5890c974f24342f5890d0ac602240428609010e0214044853f0ad62e9c2098af10ab216dc2d589089e9317ac458809917de1e7c59f8d8714fe1bcc378873b1d8e28127a3c63d0efe0c727a2c467081e1b2a7a1c083103a082a7a0c70508563cfe365851308213cf617987729e3719fc78d4f3b875a27c279cc6d70d713cde4ac8ac512f53c2e1a08f0b067d3cd613d86d09e670aec2f58d6d0a7e06342b584ff15e53cc62f587b90ad613fc2254a078d860a8c50387189bcf0ab46f34f2f874605140be454f89d205ec037454d8a9a153a796c16902a13cae18287829e53179c60485590846108471587bd1a8a18440c482bb13e53c9e3428f25843219c2791c39507360ef440f8b129e4333c430886130a36057c5024f1f91f2005c00a801911713c763e282f30ef53c6e342871e9ddb19c43378453044200ea775cf0106021f4a774c4d31daf016c43e86f49dab18cc72b47cd876627bc3e6832e9da723c400b8019002a221a752c2f7153d394e29285c7169d35ee1fc8d7a801f003c7294e39801e38e2732c00f1cc935be0078d6e9a63003c6984d73801e35ca657c00f195d0236007808c984b003c6124c9b801e326a045c00f011500de0078036811f003c0474039801e00e264ac00f192900ee007803a91c3003c4704711801e1c4238cc00f0e3131760078c5c9513003c5444a59801e2962506c00f141901be007806e93e3003c4f84a0b801e282a74ec17b02de0e22749c16d029d3a2e39086769d0f0a5c13e4d8b801e362a742c5f30f7139ee0ba81b897170d345c54e4189e639026c5c7210e4e23844404c5786fe2e4e0e1820c93eb108c20e89f491471cfc339489f8c36228c44f8b671725227e51888c1113d2e4e67989e304660a345014b6784020ae432f49f78e76197a452c0e50ada061408b48a383c2227e0ed89f6913b14fc2ae81e3112e107418e83210efe0bf475d863b0fa60a4c3f3489b86ba0efc5fc489783ba0bec18e489586ba0d0a448c0d3114d019e083833e80471a6c3cc400f80ce008c007835f112922363a58ea4860f172430c40298e7e1b2a009c19b021500463428a92801f00a44528023060e019c0098011001e034c1ae887503c60c74190877f0f020be431d855b05261e7476b48638c0215f2184c4650b050abe2a380978be62c02031c0dd0689009e62b8494804b1c9c3b2402380522294013802500260044007806300461a743458e7a80c7004c008800f10ea00a445280630042009c3738307172e3a543bf8e9c80c7004c008800f00c621d2032c897044d018e3ab8027060e019c0098011001e018c43983bf067a07e44518029114a22440f18ee11ca2314c11987eb10560b7415782ad0f75018e0138029114a0c1c4684027860e00a445280130022003c45a8063012e221c032889b05f2008c6f58874804700a445280670046004c008800f004e2d9a032c0130022003c01488a5012e019c03283bf11260e941c2833d058e07e45ff83ef07d61f1417a802104362a5c44040638022003c0098025060e019c04b88a30612018c1d883bf1136001434e868b1dda0082031c0630372004c0078011110e019c19e888d10c6226a446c065074a0e141f783eb058e1f1412282f490c70be40028af9048a2e4a184c067078e0cfc06e81071b15025e4518067012e0cfc06e80ff1b1500960128023113a0c24431889f1146163444688951c2e04ba6cfc27d0d99218e44e80130022003c03388631b3e))) (q (ReplayFast.packedGroup 6 0x1745db4b6d8152028c2c3849c9673017448880a7014619fc5774b2b81a60d2c18d4b198bc629ea57bc5ef154d29e6147828b046528ee51d849490a309ec366481d81fe0d023d8c2130679155600d80d880bf18847ba405d95ee24842aa88f106ae017447a81e300be1ec448a805d11ea078c48688b1013220744928c531ca23b8472687e714f21dfc17e8e950fa61b9c20b891d10a2240253cc09915ee2484486855511e20d5c40e89251ca2314c02e88f51dc21f9c72681e311620c743c180c71cf9207657b892100ba23d40f1855511e20d5c5bb890d00ba001447e83a511ea078c2aa88f11162029c05280990efe29e417e82fb1d2a18f41f884d30f8a247420e8afb0dd627f42e58b128f632bdc490890d00ba001447e88f503c6155447883570c5e22c404c861b0fc62d9c36a881d163224943d883a50f6a1f1448e8afb0e4e2a743758d191e1e1eea58cc81d00ba23d43f181e31496134c30d855511e22434458809918a639442358e4d0f062c4c02d82fd13fa219c1fc84170cba1ce4681852b035617c430b481d80ba23d40f18af712421554478835700bf1e045bb405d921a18bc4588099103a0dcc6248b2b16722c6447c805d124a33346a887ee80bb0d7432980a7014a01743de87b907621c9c1f987c5123901763d8890d014e028c043808500be017404485e30bd6179c48289090b5e16ac0a7801b020a07d42be858304b612147bb4b1995ee248440e82f91672186c3c1890d165615544788357163a3124458809907662eac4f783311966179c62687311632278c1fe8805104218f46da8e2506fd2ce64868af712422074595855511e20d5c58e8c4905f208bc4588099122a2ce447c83b3175627bc1988cb30bce31344f187f3100a206c6da8c569673243457b8921103a2cac62482f90aaa23c41ab862f1162029c051809900be0d745778b390d161a140ea81f51202247418e84170376380406389e49657243405380a30bde2a9c5d587b9122a23e43968aef0d0a247240ec55511e2243405380a5013223f45b6892518a6394440e807f010217bc5428a8b1a8a2a9c3dc83b10b9a245439084ff0e5a1fac48e88410d0a0ef45df8ca90f4224141c78a8f07d619c448081f91b7e0454595481d95ee2484486855511e20d5c5b689251ca2314c11788b101322de461986f100b61fac5018867103a2f0c47c835d077e2c845fc838f122a3b546a889e3035617c430b87bd0a5636cc238846f0c7a19840ee820a9aa31cec3dd82b71efd2f0e1ab88b101322f0a619c90d18a60d5c45880990f421e7c1c785cd1642280c47c8bc385ee3b6c7544b7995ee24844868357124a394462988b1014e029404c87570dce2e5c3e487a10b9a0e3c5018b2107e223e453c8edb1ec6278a5b6c22f15ee24842aa88f106ae029c05283a5164223e45b68b7907e21f1448e80d3178530ae28f872d0eb92f0e17b8af7124215544788357063a079444b8edb121a22c404c8d5110522f0c69c82db0a3e1cb43b24bc385ee3d4c3978c330ebe1d943058e9a96f30bdc57b892106ae3b6c31787b1121a22c405380a301320ec41eb832f0f6a07e436a8b7701a607540f281dd14a20954480869d0d16247448a8aa51ea12db61d28b2111f20bdc05380a501460fac1d8832f03f22de41284b21814e02941ae83bf07d515566b389051c9e044457b8921121a22c404c8b6d11f20d346258b2106d223d40f1831d01aa03342aa8783038e1ff440680f1035e38fc54589e296432bdc490834d1ace241472780a7014a028c59081d503c623d412881f9065e0ccc1d880dd07d630ac0944b6d9ace241457b890d0c5e029c05280a300be01741af8b6d01fe04a42c38a95018a036448088fd0036108400281f5067e158459c825b0762172448a86a10f7624943e28bc29c9f29e417b8cef11f1359e48685eb0a7e2d7453f87b91492359c194818d05760be47b74d678a7e24342f588b1013229fc3dc87830c3618746b38f3296430bdc05380a501462e2c18e838f018a0fac5908128872f0e5c7274c6f85ee31ba57bc90d15ee24543c289251efa2c1a621cc430ab12bde7c18af708d624743e38f85068e0d841b5836d11f223d447882f71bd53e1605380a516220fca57bc61b0152029c3908727123a1f1c3bb87790daa1a6457b4f838f0a2492434c90d010e021404485e30bce242443485ae9f03135426786189b4b17bc6d24869897621a27bfc61b0cbd3df6373891d0d022efa7bdc6eb16253de612d8259039a07d2434c08500ba21a400d827b029d21a6043805f10d2053413e4f77881e11927bac1bd0c753dce39787649ee3110c5044f6f9162026441f4f6d8036053a7b5c35504713da63de818d0ad93d9e7b18dd914093d962e987a29ec3166c3cf849f1ec13d8e3978c6a9b1314046c44f618daa1b2a7afc6e717213d7627985010eb93d6e25d85aa9eb3034c5284f4f8e5e278a6b3c53f0ad615b445880990c3610143dc87bd0e5e1cb40c689e3038e3d3c0708d6693bb19fc4ee4f578cee19bc12386a895f3127c2d54a4786ae2be40698a469eab06ac3094f51841234e27a6c16706353d2e1a28247067d37c60a6838a9a531b7431d4c598de21e7a2e1c5c30f3d2f061ce8c5906412eb60ae8ba79be214aa5c8c5bf0f3d2da62e48ba8959705342d84a7985ee0be45c888f88feb) (q (ReplayFast.packedGroup 6 0xe1c139814500dd3e8e0f28a3105260c627d0c6830e8a115c3394f9f80ba021c00a8019002e00ec3394d298c3a34a27cec2a103e93e6e1b18cec9b5f017400c8dae821b15e40864f9992c2080c4da4f978bd614fc2e48b3f18a6184c57d8d450f7a3a8c15d88f89f2b017434384970926162c0244f9380ba27c43664f918af6160c2c381089b63017400c8db0961f01741a08675161e19c27c7c16f1915317e0d28c5e9f1b0b3c1124f8b803a006c21a806d03e93e2636886cb059609f27c3c05d002e005400c88729f0b0b2413e4f8384061982011c36b0f8e008a7bec50b081e12f27bbc01f096e09fa7bac6890ce1290e3458a429ee704141a24f6f83d63282794cc090b6e15043938f289917066c6454f51876229942d54f4f8cf219c27a0c14507153ce602e87af141a3cce13986cc9e4f1a7456b4f23834a06742d74f2184ba0a9a787c3b10f81040e081808a9dd706840614ee18b922f32756c7790a321842754c3b5152136de2818db69d0f03d40454e7d86c2068c0d2833e9ccf085c5744e618b0a193a727c21504ad391608181490185390e21c8a549c83088c3384deb8b922c326dfc511013136ee0e68eb103ed35f615083849acf17ec3de818d0ae5358e3988a9a940f017425d84b3028a05340378a07011934c63de87b90b360aec27d8af2991318746444d0388862952679c4431535335626d84be999f17943084ccd92ee078c4a14ccb8b6616ac0b7814e999301a42f04c8b8182053a62bc98b177310845dc4c3f80ba005471c4c398c3618e2619c5c90b7e26925e4c0f901b204ca23fc47f090613aa4fcc54303ba27e25e1cbc10b6616ac0b784e10bc12f0628184d70a712efe57885b30b5605bc5dbc4e50bc12e7610b833c96f3017413c871896db11542bd4b3980ba005c00c801511692c8624c849b09be10d2587c1a114492c26023825a95af011c12c4a8d859e021e02e80868f9b0bfc3e649258a7e3322490c6e70fc524761a98dea8e9f1aac645474d8dc2399a2efc74d012a1d3a2edc5db00d6177a48ccbe1199d24563bf8eea92230e74791490d845e0012482c0331cc1240617c8e4691fb00c467944a989523d0247cc09d19a923d630e8f388813102466548f18e8e3c9a458c0a11c8121a60198e428f970d7475641c9850e0722333c2c71af9193e2858f76839f073c743412b81823912054c4990a0a1272053c05d002e005400c8880814b2b5c05140138182004a051c05d002a006400b88e0813301745464087802e34c2030cd6d1345017602e891112420174488808711ea21a4486805d122201844808697014e02940518b090b921b5404c80a911f20bdc09588f106d2096c12c81d503f20c740628c39184504ae02e891101a62ddc2b081d508261942054cb9f11fa2d845904099921a17245cf88fd16c22c3a043c355010e2de4492890d16121b542e4822f00c2240402e891101520294051864f0ca2104c04c8b550ab2031406989050f0223c42c3849b16d604ac22c88f901ba2e72327cb090daa24342e480611202017448880a90146075432788c5093a1f2c3668721011223c45b68bb68113358c5bb40878112021c030890100ba2444347867d123a24543a987270cce21a63c489248ccf24345848b39167e1b5448c866710d21ee204cc90d116202642ae85610f02171c2e58d1106392ede59f8904974b2c4419e4b83876632ca490c78712412ce636c8b08966f378466f451b8f46184c1498ea31e4103962f385bb0c2101865db890d161222c404c8c5300c2247429386ed0dde3adc5e18b130be21fbc042cde71ee501860308b090daa039402e89110152029c322877480c324340728469010e021404480610e422cfc3dc8c090cce178c48485ab05af103421740e581ca01744888789124a2c2436a8651121a17243c3851b120a11a405480a7173e23f416b891d0eea1c843dd83b10f461ee41c785e316710b5e02e89110f12249448685c916121b5428d86670eae1b645b8891905ae2cda59cc3851792231259bc08701121d4c434c6cd10d21b2a16bc90d00ba24443c489250b922dc42938619030a2c2437786ed1162026416b85ef18a62ce458988f91ec61fba16bc653121a0174488878712421e2449285c916e2149c30c818516121b6448c86ef0dda039436a865103aa146c458809911ea23141aa86cd17821c8402d876510a60b5c2f7886d1005146e2b180e508d2017448887870b1a36ea072c05d1222146c48280e512421a3433d891d122a110c48685eb0e4e37a2072c51b120a1e34234858d01c9146e02e8911174a24743468691124223d41aa8ba5123a0174488868d0cf22454486869111ea22c404c8b3711f21e2449285c91b06353c47e83bf19de23c45c180d3007e2bec21c811d0efa150c33084770356146c6794b8388d223c42c980d3007e2e0a59bc05d122224743468679122a1a4447a820305ee0ccc197818d121a2cdc49285c9121a249458483b1064622c405280990772314c3d1838f05260f3c401811106e12cde3e28b36974b2efc490805d17492efe5df8b79124a1bbc376890d0f1a149c3ab88b1014e029404c85c916e218640c287c90bde314c3d18a03071e278c1f8872f16212f2605380a516420fac1b48bc9187d2f0e4868eb7116202645f786170f72280c7518f4e977f2c245dbc92516f3) (ReplayFast.packedGroup 6 0x43b6219869d08260014876506d833e41b2643c7bd190e3222879c0151c72021c1a250f1876625aa644c981076625b2643cc8707663222877c981139e27544b6873113dd32266448976990f321c4b14c89991225ea643c967194a321a876c97712f6333481844319b8e10c427285aaa18700540a750b7a16e1c9c39289c8a16f272c39889d09ea31a3434c843090ff191485b8f5110fe1034368907513c20e0c2d981a5218521fe85b8f5110fe122c205840d16320ec41e0801914c2145a875cb55205543a61a68962a1cf09cc36850e58a2e0062871c6910d3a10c243fc1a510fd34f669e8998a1c332e485787bb0f7a2a143cf87a3073a438c74890e10be226d2871c9c912a2409c4b350e19d221b8c39b8cfca1bf04ac2c050dd802e42727a8cf5121b7191457250d9a0ea09cc36686d109721d4a86bc9670db225a285bc645216d43562d186cb0a2a1d4a869c0051f0d43465cf897ea19f0d3c50750a7973e429c3cf50cd8a7e268a85fc093217d432e4b880e7125543264ea89931346273c64089d8a18f00148308558a18b074c04650c38a2a00627edc2d11fb54306002897b12ee26046668d28a17f02541e650b9a0fa42e243fc093033a21fc2d950bd85e2422285bc3b114ca3d445788ae5003a42dc2d950bb96aa268a85cc79f164942de0b7819d029d42d634c86870ea5239657888e50b61428e50a90a30b5542ce00a850d15953fde4bf89d313b63fdc4eb50b19d2225e417c83951c323aba857c9d512da273c5628956a15b160c2bd858902553cde4bc8f37128542ae3a880a285af136416b5063937226d44db896120c6252a854c97f05f20dea822c00512e115ce4cf90450ae5429e4bd86d912f94296830897116b624aa851c87f081a023a850c0052129427e39887c0a13b17fc00c80151929426e61f810508b600ea723ce4712f94266060810aa12f275439889cea12b25ec4bb8b2712f9309664a8c2483b31a240ec5093802a0082848c88b16a20082847caf10b554236583897491cb006400a88e50869422e17c89fea1131f143bb506d817e41b2843c0c1025641b40994b25938e275459289d8a10b29f43d05083886610dc00e88e48917122c26f8436a10311f42058432a0fb29f483e89c6a0ff09d40e9507d93aa1b5c4ec507b8f7a1eec83cd0490e4e412a83bc97f1d7e24aa83ac2d105921b32839c955121a25fa838d06b20df00144bb897908d625f2836c16b029d41ae002898095730be455c4171825e04c40b880d8a0d3188c32f50678a7e267a832c9d913aa255c4b689cf20c71c8c3118b729f333e644a550618a7e25c2681c9c1133226fc6818988a0bf18f43a7905d83c625426d3cda713a5416e4e08731137d416634c868d0865415e82989cea0ab302c4e04b87929e2e1c4df505391b626d47cb899aa08f411c4ec50519c1a358e4e589d11386267c8228d62970b271c4e78b8512ad413e4d185eb13794136825846b206b40d44cc504b936a17ac4cd5049933e17ac4dc5047934626f461689cea08b272c221898ea087270460589bea08327644d189d5168626f2522ca451382188c4df503f938226fc4a68ac512c53d463228f50a07b3cd42ef8516a07726842f589ba9d2f27444a98e97138540e617682a69ea32bc47a8503788d626d281ac5eb136540ce2e489b2a063187431e502f93b22d444ea502d8b92265a815c999133e2c9c4ce502992b625a44b3896517d22582813c2f7141d409632284349c930ea4037442f89be10ba68fce490f060ee468f5023942e0cba739ce7310ed40862728410a03f01bc80ec4b31935406e0d0819b071940660cd80c1021d405e0d58613202b063c08d501384021ccc32f50118dce18ea807c2f30d0a09624fcca331a9e15844fc8558a01b28341d585d911260efc0a583ed07e20d7c0dc500b8e821d0c61f500996aa15642a089949fdf08547f750078cde19dc33f8224a00b1f7c02050038cfe19c2800c2cd04493ffe57884969ffb052c0534ffb81fe3fe61af83429fef0e546204ff581f60d0a7f9c45f00753fc654686749fdf19fc33a4fed820e0f1c1a24fd588c20f1c1e28fd49fd706a430b4fe988be19da7f3c35d14d93f961df83869fc7086c1ae8fe18d0a3f727efca590f693f765878bf69fb70b0c3bb4fd9820a160a7ebcc3f06813f5600b8fcc9fa71d2c3a48c3e9fa3205c3f34fcf89763e227e6c45f08c23f2e00a803a9f93006400a801711793f1e1118d6f0b053bfe23a8eff08f13f161ac803f023108de1ac803f046d3f0e28284629f83067c3044fbf85820bd259dc73716753ef61af8a949f771a1478e4fb98b5e16ac0a284b300dd3ede1d38c5a999f16dc6674fb58f7627bc1d8895d15d224344a34e318e5a38c213bc277002d3ece1d183a100dd3ec633e80a49f5f0ea41d3806e9f5b0efc19e4f3b8f762a14579405d80ba3cea2a7c05d0a9d003e02e800e9c73017471c4e6580ba3992118c05d046135be02e8d6e9ae701746b94caf80ba32ba64dc05d1935005e02e8016802b017400a401980ba0062388c05d0e211c6602e871898bb017462e4ae780ba2b9a544c05d1511296602e8a58941b0174506404980ba0122025c05d0095289602e8a2480df017403749f180ba27c2505c05d14153eae7d489c70f0a27127d4c7890f0e276a7d3c5430a8a285a7d2c05d070a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e548c1838f1f66109c83e9041210a46228c6c5c912c146264ea8993231226f285cc5c9136d41064e891511386187485c4d638bc6006428a85ff20821a7c34a86891ac5410600f918d06c20cf4322822720821a1c21b806d04fe0e141c79084a31b102c00f81d92205461e3449102a3070e1415f83ec8c93192421582e39f660b8c037517185d60fc282fd0c10f0a4304340868d00521034218869b0826178c82f514ba10616c2860c029081a2b2c2d5506d86ba4474574502b85e60d741f54acb8052103456584310c8a104c66d85b1210640ac8bf868b229540ae2f1868322e1321e2f18c870d061a748364c87990e1a148604c878d4a0bcc1f5835d190d2b2e014840d15961914218840b003e21fc815806d084e460c35083a5230d462e36b91898e4a2cf28c3c38504fe461616382cb0ced40ae014840d0b62051456586450862336c2f1840b07ee007c43f841300de10dc14083a708d20e14135801909da14542ff918321d6440c329868b0cee0894815911916ba14fc06e856b1f7a112c8908d19109d460e56583a515961f143da51718d3a2e1a871c0e7165141663e490a4a0a345445aa899e85c709ac171480f8e7a203c6ee4f51937e26245b28998998326344e48b65133909061358241054d316e14a8384959719143c5443199b63c6488a8018805300a482885aa805300a421891710bc62b2c88144318862239482890c49597416401444318052239443f87850862316c7dc4431886221fc4728c07005219148718acb22e24562218c0290d1a1a6421885e3230a3d42014d18310fe23946608029218a136486285a9071a09cc1d1806ea30b01ac0368ad3203d460e0148cc111ca21fc2f18b8109b23e92741d0c50b5245a42f1838d04e609e4037817723063a0c859518391022dfc01050eda2b6438e2d48386a18b16c41c086d09d07068c0614029998200a4472887f0b5616bc7dc84d9097209cc74190e3070a09cc0a58a1505424312741c645198223947dc82730b5e052c2d584b9005221fc2098385142a0a847418caf1942005a741ce8310ed33068c1864521da330401486450bc6104c5c3517da2fa253a5c3ca450f72410c31e8b8703c645f6398895099832394660887f22f9417e522904320be458431e518391ca21fc0148cc122fe45f28c0c213067a09340e9517f8bc6440a8bed17b0b5616bc26c814500dd45ee13790a387420e12660c02911ca428c2f18cc1159640964408c0b11152c9601b8039068e0d341a188b88053239443f8b2518e622343228029204a09ec00b917982960e32014c6830d0a00a2812c64511ca40942f19178a04b16ac26c9024a2f345e45788acaa2f300846c587b8964b19145928683086542464e989c112a2259c0f18b8aa103144428a8676964b1914472887f082610d42198af1210201b43458acb19b616ac0fb85e3212245dc2ff8515164a19dc1d28c1ea2ef41fc10f8016a2eb09bc0e951739c1e25028b8c67b0d0e10ca120c24105a545860f18956964b2c948b0516f811a023c04590aaa2db1c944ec4b4b98822ea436c81670ebe1aec35e828b0c522d2a8b5c26f00dd45a613d838c964b2c9430e9146a2cf1cc459f5165936e458e59f899c843b005c10e907ea2c3271c4cc903316a9457e6a88a04a0ff41fc00b515d9e6a023c8adc6cb222a1d4a828c64515e1181604a8604a09b416c8884d63a08e358c8269050a2b30234047808b1ce5455e2358976a2ab088c19e4b95a22a3c645ca5153a05a268a8a8c9d90b9226e288bd117139d239632288e4a29f261c4cb89b5157e26da5ddc9cf134627644de8bbb1325453607d8c3ea29744f489d8725166a1ee287fc97b12a243fc4b35149831a278a8a3c9d5133a22a44db5145810e30fc1a15143988225a28a0c6d90ebd44fe4bd8b1b12f144f6002897ca27700144bd5139818200da89bc00512e944d64c085c912e944ce4b091318bd62572127c3cf049e0fc278cc4b91e3144be13682e385c60a9a87fc2ff069e43fa896c277218944ae01b803911293c4625c8f10a25325d42f58970a24f024c88486010b5d43163668a8d218a1d4a892c379031204ea891c765051a1d72890c99714ea24ca88fc37d06f60acc13347f182da1fc288ec24507d5446e0348143011a09f288ccbe1121542961f683f106d22ffa850c55d02ca156264fc0a3193e2382847c0eb12093236852895891cb323447240bd817a00da646cae515e232342d54c918f7a32441d9897b16a225f2472cae5211e178c472910311ca104c219868b2141445e2e489b4a22b1b2c16586d0a2270d341ab8928a22325dc4f78962a21f1ee4885872712d244365d5897ca21725e45d589649ce7005459c80a7002e39ca646cae5086a2bc4035806d19194426048875321f1441e5cf897ca20b052404550f38dce3aba592d07d1649426684c90f2a20742dc3dc5099842e0cf41a28363213143ee4b1846b12d140de4d9903713712c9685c8b250c7240ca876c69d0865239657290fb11c941b6002910291cb43b483687430e822392836d06d21d9440e4bb8ccd149625e2880c39506f943fe1d98a0ea1fb09dc3664c8d8b62323400d8f88a1f72bc466d50f9827e052487c806ea0db2bc43654dc78b5641b42d840299b8e00a435250f99a76022a87bc9a3139e2c044c950f5867e0cf401b821d187d) (q (ReplayFast.packedGroup 6 0x1fcc2d587d320a316d46a74af98db22ea435e85b515f140f648d898f1396274401089690c462c6c52a83f71e02110450b4ff9829a28541c385b302f6136c2f0421d801a45fc00689e9043a36660a588479cb6211a4f4d0b716210876323800d0c5e08722f4c3a1183e45d210ec6a7216e00a45888d99108e051403785e913d241fc10e8c1f20ca0e3c736906293d342dc29784ab207a10e422a905714aa45922f4d0b71622211c2f489e8908f003c1c345e9855211a485b814d028a023403783f7098212bc2d584110b6a10e4228905120ae10944238a5522061eec48b88df136e17a44ce49e993d209fc5554d998d4e00a4036806905c642dc5888e5b029a45ec4f4c2270816029c00c8c3f1b62222c1a2862316e63c7a205c9e9011d07c6462840b03e100366cc800d1ff209cc538872114ca1b2c80f83b10b520e8c1c34ff995aa1b3271ec1a11c7936be00a8dae9c7b05e40614d99801a365c675868f1b3238f40a585af0b6612cc7fc89a30a7e40be82790f69ff316d43d1838f07863e9271ec0a7002e006400a8fc9111214fc58085eb1ca938561a288b89b9f41d46184d998d1e33ac6cb8309029616cc327857b0b0603f42c94d97a0ea33226becd7d03e133263a18b788613006461f8308990f0efc7fc4a1d878245c228dc39b1b9d0036347800d0bc61ee43de91190576146c39888db139e26d43f291171b2d146e3de87b90576446446f89d5131a26dc2e4851b160d1da63f7882705b90b9639d865c801b1a3c348800d20ae0b944ce89b70bd63302172c73114aa2c6c8a78a1d0f7213f48a98903128e260c2f88d4f087a23f2006c68f0d2200344e6895513a62b144b583bf13a627341728b1b0d2710e40fc857b1ff6164a006c68f0d2200a400685ab0c9e1a4c2bd8e3d0b051a4e3478691215e00a400685af0b56193c50a857b0b06164c0918647024e1a4c1e7838f0f46445c2e48bc68d27052c1e0838304561da2324c4b5003100362da8b87001a1a4c3d1838f0c911a4e49189bd139e27544ab89931a8a1cc452a8b1b1a9e1ee421e85f111f919261df8387070a05342d38693183e33bc1a2859301ba19242bd469384fe0b1c04683451ff6104406e86498872192452a8692970f01b4664400d8b6a42bc3cf87a3052643841d8838f070e05bc2f0806d09820ec42da87a3071e0e1446283870296169c0a6879f05262e1c0dd8c1f20fe13b40068965136a0e7462583b919f900362da879f0f460a4c5e3800d122e237c4b38c4b07720e746a9400d876216d43d1838f070a0974398862314aa2c6c3dc86c1006610e415b85f1080200325e3c94b136e2b144b04b878f3e1e8c149827f055202342088439170e25944da839d1896351467e4b878f3e1e8c1498a55122e237c4a88967136e3e0c6258d45073a353c3138418943b2cfc8a748e5958a25aa006c583178e16541c383850b4e097420886c1006e12940dd885f0fb6003478088f690ff0d2417b8b768ed3074c61f84b5006d19264c689510c9224e2349c94f131624dc324c0d31f89122e06e856e881b30bc3d1440b85420e22172c9cd14aa274a170c019029616ca014c24100521a4c2728645086e1a2c24588e508161764172840d0b66322c00e814f14ce16d4170448b80521a4c506824105ca13942da84130c8a3854578843721ce1234341857b21d510d64b589ef12fd090612087850d2509063228af10052139421a82e50d2616cc2ec801d086e123470a85b5082609042bd814f0126122c8ad90ea8917191401484e505ca090470a8437091a15ec2da84370d3a0b8620990c684831914578802909ca10d417286930b6628342458e1510fe0e9c873814b0c921a8c2ef851700320b8412046498c8a2bc401484e5086a0b9434985b30296283487383a707ee10dc2468469091638542da887f08261a74324857b070a0a54135877700321c842768a45170e40d4825863d1efe197401881bd16aa36642ac46498ed219241c246938c8a0b945df464984d643922c0c03b006e160223ecfb304e6301c0f982f11f660a9a172c2e500521694272887f0c92321c2ff8601205e123423e86930d3e1a1c2bf8c3f143a1e148384a1da0be2874506505f8bc205ec1c3502f80521394322843699473ecc1c44c8785ca1e1432482e50052139443f86450c0a10d421b85e1003e1a7c343806921aa09fc74e90848f2f0fc43cb83ea8c930b9401484e50d1a1a6421b42e5a0be328c43f80290b4a321c5068649231e2874172840b22fe178c64887b90e422a0a651c02905ca417c2da84130c8a43aa172c87f0052321c5068649205e463c17285d9081613943228437091a1f1452c83f107da328c090857e943b0e9c50e502f8052321c50685a509ca16d443f84130c8a10dc34e8e5b218d321e82f80290bc616d4643864520fa1e7c8175051a17641445d49146990f00a427285e102f605d482f85a510fe104c3228387190d200e46f89b712ce312c401505f8c922b544f04649a1b600a6014840d21821e1432485aa8ae7419c2b946498c92417c014840d086243048c3864522961a7c3439070a31341f48c489d8a29702448a551878bc6463c8c39084a31f17fc3008018a10b0014822913b227a2d0c4ba50418a2a1d426b1c957138e247449f4649805210342d8814519b6417c21890c110fe358c32484130f1e) (ReplayFast.packedGroup 6 0x341918473139a02cc4eb87270c861eec3dc83b10bc628dc55988d9230244aa559c4bb15f23d6c353c5b302de3992006c473016600347fb464788e6273405989d70e4e003421a464193de25aa2b9c473001a41ca2b4c0f7006d1476312865c88e70034059851d08e61a5c835800508d21a5c2b4913d0c8625e439387b90bc619043238ba90ae6411459f89748ae73204242c583090a15f22b4d13d161632e400288c311f625e44a189590e4e2dcc1018f631dc61ee431283330cc615a427e8b7a88e71474059800d0c861a9c2398bb10c82191c57c83230d4e08bc55983b11e9603746408bcd19061edc2b9872720a5320e1178323179a2acc1d887b90bc62e7c2da85ab1e3216bc2599109213132060828107006e44b425c8f1119952f364758923139e264c4ec89a30e4e361c6b34ab385f22aca5d8c64312de25e44be87270c82191c57c87bb0f720ec42f18f4b01ba3dc44b88105020e21cc66584b922592ea67ad8af90b6a2f32239c0b30d4e08bc28e800d08e62c2c5598c8907660ed445f88f712d225944ad8ddb0e4e0e547578b9f1d7e174c3dc84d519be1f9c72584f50fc23752559c7bb1a460e5475786d5156511ce0068b0b01661a9c11788c311f626044b7897912fa2564393834d0f72376460987bb1ec63b8c23985d30ba21fac501882b11622d2e16d876488e737643938d4f0f461e7c1ce86ed08321f9c72584f50fa619741ff84729223110c5d88f708a3b003405989110d2e2ea428e8697216e1ee42f187bb07623d2c64090c9173e16d42d78c8b0182066c5a54c8187623d2c2f18f9b020a041c665864f0b2615ea5a5ce9302d241b228ed0b70b2a230c47d898112de25e44be897b19021b643dc875d0f76149c291851d03222d2c15987f8975316545d490b721de0e544f7914312cd2f761a6895a975342dc46188fb130225bc4bc897d12f6256464086d90eba1ee43dd85270a3a0eec1dc87f8922341ac7558323000a44ec89e86d9216e23ec4bc89430c461d743dc87bb032231045d49013099a2442059c00d0d2202cc8394ab386f21eec296c25d17b902ce00680b30df633ac34786910eae2acc2968c831e7e0c8c2ca890d117623cc4ab8945128e0e545cf82f91b0e359c39086cd04ba352c1be87b71b82056c5f888051b69359e22187bb157a198c1da83b70c4e3d0a6a5c39505f20de2641c5951d3a1c84366825d1a96273c1ca8c829a973a7465c8739121a22ec479895712820e541d98d4b175514b646188fb130225bc4bc894312e2110c6c38e6306463e0c390873b0d9612ec830856f1ace1f6c3f48867100240a47cb852ca0530c8c077892b01562f9c87e88729f07361c2218f710f761ee4331818f040220fa731cd8708860d5447d88c3161625645078ee31f060ee43f986271cc52ace559906aa02b3a8c80a4ab395663cde002897895672acc002832311f625bc79b87210e761b3436584bb0c9e40a42f187bd12ea44d43098cf10f46060c48850299fb2160c439810704ed3cde4a1896f11f6230c19187b90f760ec44ba8f3719de24aa79bc5ef03220d5401f883f00f3080403c4ab3800a25e45858cb90ac6230c47d894312b2080c5078ee306660ee406e8ab30e421ce436587e90976193c400857f14ce43f44398593015604440784ab381ba1ee455986628a5b00fc23a8477099614b2321c643048102ce00686910d1e41ac8398eab000a23ec4b78979128625ec89f8731216229543dc8abf087213f421e85e3032225c447e82fd0b0628f406e80ff01663f144954eab9e6e3aac79fc90d129d3aae87f87311d3b27bc4868940801b19040064e839f663f9271ed0b70f752c661d0829b07092b6e2e48986879f42cc50a400d8f12003210ec38d05a6052c00b41eda0ea06946d7400d843a00340f68b191e22456c25d85a309663a0c87641ed8052003410e8adb15f238f48ae83cf096612e413d81ed0d9a3ee4037875320ea3a7271ec14d1ff228542d990d920ea12cc25c806f1c7a00521e7c02915f2023c046915d110200843a984b30e4e1b343dd8273118a0ec47dc806f049a05ec0ba83ce95f312ec20886cb0a26456a56dce3915f22b6a71ccf3504f6074c25c86cd059e1d4a57cc14d1ff216cc83a84b90786005256dcadb09723cfc0474adba2b612ec01d808b011a00dc44080210b061c9c45e8b3f1ca9200e2288410843b003485b917f16220872127c5af0b560514257806e843b191c56d821d0d2e003485b85df0052211c0a2814b00de2be4127838503a60e3c0fc8211002e12ac2d585b509c2145c21c87a30cc6273a127c14500de13040a590b70bbe09d41c081d1002e13b425585ab0b6a1384881851708721eec0c8824f139e29544ea424fa16e1eec3e487a30f3e2ba4127839d073640a45ff83b9022233f452a891710052be60a2806f02963fe471c8385071e2be44e789d513b222d42578411171b10e45c64af99d562be40464eab95f2222404780211102222c1848c811f912be62578af89c7309fc1c082bf20b12b6e10e8697001a00a48bd83a115b52be675585aa95b7396c0a5814d070a09741358adb15f23d2c71c8037096a2e1c2d54af98296053485b8af90f712b6e4e789d513b2264c59c88b5190212d456d89a295f342dc3dd8191207a380c57c88df1392222c4b383f700323d8c60984ed096a))) (q (ReplayFast.packedGroup 6 0x2cde3e5909c872f0e5c59b49f9884227e27fec5610ab203545994ff784e637c413888a085072c6c52a8e91056e13f4434843d03221fcc410883b10362c7c0e1820b0766396437082830c753f3e3cf8eaf22693cce00f8fce9dd7271c8198b9e971312ec2088b89193509c60f48271054d3aee13686cc9d33010423c4e4989663cd26d8c5c9116536067fc8eeb0029292e25d8ceb1b2e0b82472c1450b6511f61538df103aa07a45198888816f02dc006847d0daa27144aa87e3139911f605b847d20e51a9650682f1201911f605b847d13a623644aa89cd0f8a0e943da8a0d05e24034472447d801a1a9446c8029149602dc3e28a590f6a33ac506800508fa25fa618c14d1ff229cc1c6860104f200525e6cf35180e12cc7d9447d918211f2559c739088e1972460c3c1078636ba401c4bb1005076e7d98fa4816f2acc00686a5016e076c4df88c10dfa00a452587bd0762001418289789183273c46d891308d21d5c4da911717de2c1c3dc87bd1a8a1bc437982bb1acd076e05b800d15661a940ed86fd0052292c4608c30974b16d42ac861109962f345d24c318f7a0ec452c8fa51d55305e00a8db091831bf401488c0979b1ce45d6c4f10cb92e962da8a0d0ab6184c30882811759230652584692232186c3dc873b1e122302525c6fd096614d42eb84ea91831ef41d88aa70c361bf43ab88c1149616d43e28fde9497184c3088ea30fde21842958423099e18e2460ca591f4a44da182cfa51f6e39220edc0b7001a1a94234875703b6243c46b89c7136640cc5f78b070f461ee4553861105261cec2678d6683b702dc00686a508d21d5c0ed88bb11e6255c4a58bef155e2c1c6a88aa70de6359a0edc0b72232076a0fec8610a55076e30d80b7001a2acc35287b90e421ce439d8f090f7a0c140fe88c10f7a0ec423481db134617fc3008b3920d63ecc61841fd816e1ee43908ab303fa2306035901c83fb00343528469016e186c78487b90e761ce43de830507622acc355875703b626f483591610fc6292c36a84d3083a11f45e68fb90306305a0edc61b1e1207f205bc00d15661a942f18ebb03b602dc79b80c98dfa3a4c13983a719d6373c7fe838a816f178c05b80c9113f00144a140c98dfa3a4c13983a71be233ac6e7838b029636c205bc3551e7e3dc430d8f090bc611a45d2805500b20a0446081e1051a292c11d841d1b0217bc2f8889f0fde15143ee80430192156c3068783016e045a6c0c0051d2625d25d2c61b1e12178c37e84691b0200144ba8ba51d261c847994ce19f6e28320edcebb0bc6003435284690eae338448988db129e273c4da911720962c1c2f785f10f461bc43798e9903b60ae41a7835912ca372c49b42b985721eec15682b70465076e0ed86370ac215640b18b329d33236c48987ef1fee33f2670cebb001a1a94234875719c222ec4798957129617bc2f885c9155e2c1c6a886f313c61fbc8148a0310c23a62670cebb001a2acc67086a4a05317bc2f885c90fde368c3d18ff790c2057c7c1c52b0c3133867b8861b1e121aac234875719c2248c4de85ef0be2360402c88c103c218f420e8bcc9e23037408b4ce1860e36f45578f710c363c2423485951b023c445428ce09b033dc430d8f090bd617bc2f88d171b021fca183c0a1013a0c1c4854f7184021cec7bf4f6584e601ba557c6f1155e30e2784c03300621982670cce103fb186c5818dbd03c6375431e8a0316261f9c20e884f03fa342478487d29e23186c5818d510f6e06447bf865d006213f47884f3f86aa37fa788cce10ff13aee2f1800d15661e2c74e8eab800a25da74ec6fd1d2609cc1d389fb1be221dc6038ceb1b2e0e2c0ce80169d2728347dc4e63896613aa6edc5d116aa134c3cf4dd5873a3d926c0ca3f03f931662e68c589acf016c501886713c614ac751861696fb104c5be8240860b2d744ff853f031a02dc2b58329010624144208305077933862fd89e319c2280a68bc5f11b0133862e98ebb0f4507f600581fd08921982581c4230de218e2201c4fd0aca100c2244ab3801a29143ab88d90f362acc48b88df1382254474a81e30daa18f4269841d0f8a2c0c1408d17141a25ec665c3a50f692c0e1aa86f710f221ec3f580d516c62c0c18e4bcd86aa1fbc43c86f700aa3e8c17e889e974b078c1aa863d083a2d9c6e4865d0cbe1ee43dd84fd032221a447e8d151e112ace00688d9148a1a94559894f137e3a5436a86e100521f145e68ccb0f7a0ec44868979074a1ed45d283869997236c48989b50e6a1cdc1aa81e30be233846c080d516c52f363dc87bb0bc60ec44868979074a211c3da8ba5870a052c0a68a0d04d609bc20580a6956700345228bcd0b2a2acc47988bb0e622c6c0fc8ba5190732043dc4ba5868e2e9465c4c8194aa13f458d874d16623a440c882b71c96020c4f18d3501aa210444b83bd1a2a2dba559c73106aa1ee47bf8a5515663a425e6c731121e235c4a687b914aa404c5628bcc95671d3415b84fd1bfe243474a81e315652f3674884fd0322243441f4bb1877e0e125d4c1e31a512dee4a68b7312c52ace434863d0dbe208441d83f91cb2129451048d9801a1e2a323c10508a200ea2b9c9cb16362742239c9790e6225ea006c789001902ce4be89ef12d100362398573139a02cc4eb87270c8e0d740068643a0761ee2006c6470ae6) (q (ReplayFast.packedGroup 6 0x456a074c0e913e6161c82487b893e703a44dc861b06d2011c4f9870913e206dc099813102d603745be865d1ada10e44cf849514e614e24f9c61b005227cc5ca8bc1147527ce30d85d7141a0bb47bf865d03f210e41288495111e2f0429c85090d9d03a64dc88e31236186c23487210e721cec4f9848f091a161c824899f20ce2e942778d6d198625f469d86d513e218ec61c815303ca27d450180e913c534ee7318af90d9a3c644478fa51b9e38e41e1909293e71cec39c87211372238c48d861b06d2011c23489f31a761b544f88153036e04cc062863b03ca356461c85f10846359a69dc02915f22e543668f19178212cc447849508723d14330912703f209dc128802105ce00524f9c8e3123611a42da8a0d0e1634ec01489f301ba35b44cf880301f200824f9c12f026203140d485610c26186421185f113e53d063c0855a98cb05146328f409e871c9c3ae85191e43186c3938b7d1475097e542825e94831cbc5204c2f876230ba5a5c083195620ac5a54eb58f060c3c31e4e998af611441ae8e59946e1ec48ac4e5589823e92719cb7f13b121ae02d886b0ba907163dd8783056e07147a14d33911e0942599cb330f05341e4e589bf139e445c5cb4b89933e11ac4d146f7874a0f0485283868d6b1f143da83f5036e2a22349c1a51a651486164838685071bf46758b890f6a16c466d90c5222a0eb4861418b8e2a0eac3da40cb80323952064c6b50f0502de00680c911b202dc06585e320861a7452285e30eae0a0c0c5891311b61bdc4e4418b8bc60a0c3cd8c0b1e12245c0c54283a03a262a065c0c911b202dc34e800d0a42032c14189c120b626fc58d8a551a063a44349911085070dcc4e0898920b626fc4878a450b2a2c6c52a8c0b1d220adc27e843d10d2208441d85ab163e127c72c82870d71032e00680b70d3a23640648a45045e032c4c589c90506236c48986f796622bd43dc86d50dc21c8439b8735136a27e42e58cfd1d46185c28c8eb48507262c46d8913084228cc5988af50dc207744fc89b50b96182c68c8b1308f21f7c6848e5d0081032e46c800d016e1a7406480cb203a302c522879b0eae245c46f818b94662bd414889b71a0e1bdc4fc887b0b961faa065c8d9001a02dc34e80c90a42291434e822f0eae16540c58f0901961cc41418d4d884238ca065c79b122e26dc5198af50522032c2e585c71a01062e463898d0e6216ac24f86b90dc2062a290ca45045e16542da8a0d05023a6429089bf20b62704681904d0f7641a432e869387621a4a290c22f0b2a148478480cb2232302c3de8aa7131a35344bd4e99948a0dcc74c890f137e416c4c489c113661eec834865d181617bc15b843d10d23a76410883b1cb22c7a74cc5211e12032c88c8c0b131a26dc68389f88a43244c46d898b13922cc44fc40cb9e12062c78484211c6615643c080cb0e620a0a065c4210ac226dc4fc80d301961484704c7df1d31062e47f898d130e3a4452a8b1b0bd617bc2f88b31056e1f6c3f78b1310a61124201841d2141032606488d9016e062c70486fd1d393ad617990889c1328342d187b90e4223220c5c0c911b21bf405b869d0f721c843e282f303161ed48448e090b553a763dc87210f8a0bcc3da90890d96382626b8a589a9b3c846e04b8989661bf47ef42b587620ecc81e896a831728342eb86fd0315032e3c18eb50c79032600688d90dfa00a405b869d019240d44c489bf11ae243c2f18e9d12ee26cc2f78d4d0b6a28345c482810efa1894313855b0ab2107c15a87bb1b82032c66f4d4d8bc63a744bb86fd1eb635341d887b71ba244426a6c2f90f8a35325c4c5e31d3a17645c482b50f7644441d88dd186ba18c63d88a3722550ad650685d70dfa1c840c5d0bd19d614da064c69d0192412c34e818b056918b617c897088fb0be44ba43a7930617ac4c342b58c360e9c23e87bb0cba3dfc8068cf3056e265c519886903ca18c20c5c69d0b6a062c5e5847c8193158c6e888db131610844da85ef01921df430f855d0ab2182c5d1844d1c12213a064c5f10bde10842f180c912f2236c48986fd0eae28cc57a8291056a1eec6e08d190c590ad646d89130bc61aac39087b71e760aa415a90531eb616bc2d584b3097243e405350538b6a15642b08781062e0de26e8c61b1e12158c2ca847d03160e9c3dd865d1efe064415b84fd1ba210845198af51c6606f414889e31a2a34642ac43a78bc616ac25984b90a6e1bf42d78f5b08fa186c78487210a021cec87c83a70be210845198af51c660a444f186319a323c821d3ce5505d242220c5c47d0bc6186c1d38f090b6a062c3dd865d1efe064415b84fd084228cc7198559037a18c26e8c90b0ff1062e50682ef0b6a186c78486fd0b2a1edc280873b031617c46e885b50c363c244f18f218c363c242108a330c5b3ad42ac418b92ea242c3fc84211466062c2ac81d50f020dec1bf838f1e4111f62f1861b074e3c2437e86ab0eae23fc4c3896f0bde17c423e82f90f0618b43db83b50cba1f6c42984028c5b0be43168d4c88fb25bc2eb8a0d08fa1eec4f783b112b640f652c835d15a111f614085f10bde23fc30d8f090f361d5c39d87db13c6214c43e82f90f06100c68a8a99037a017c31e84d30ded0e9e37e8a4b1d260e9c177827308f940a62a58782a03b302c4c6500d8142026c481844308ed) (ReplayFast.packedGroup 6 0x26d423389790acb3c648ad80e9896603a2233c35705f231247008b1d1d6e3afc5bb828f1aa5092649b835711b6244c2da8a0d050226d40698afb112e158468a8d0908461f7c5898045035a0472055c029001a02dc35080ab13e6003405b86a10d46236401380290156220430d8af91e3214e42338591092a092407483050e4e2a7454b8e03117a22946618fb50aca1ee2452c92b12e2418455980d30bd635b445288970f7e038415b890481d33c6452c8fa5078603a24f9c4b313e6398a440c0ab004e236400680b70d421a8c4408b3589662e52440c0291006186c8938a591e3203a41828727092329c41e7cf190b5e12145ff812b187e41d483643059236238c49d89b912fa0d5c06982f90f06032418d85430a8a07740f283930fa627d43f385c70ac103a652c87b51f4a373c1eb809921b2005c1e78035060902ae30d802711b2003405b86a30b6a175c506828101563c2452c82ed01d21c9c54e8e0301121ee427e8491132e24bc4b885f101a60d5c7008d351ab1124657e85eb1265022613989fb011112265e085390a121b2a055c8d9141a0a042eb85b50c3600a4013800d016e1a8435185631006296417680ab092203a439380890f722a5c0fc87271c062a7430d8f0909fa12240ea81dd04a20d7439388811c0227bc68b8960910325d44ac82091a2d122654e84fd0e4e380c54b861b1e1211a431e83f90892213c4298d4f0f9e08143dd81910fb50226176827104e622cc153888703aa0d5c04440e99a9e2202055c0b7091223642eb8a59001a02dc3518a0d05da09c43508029100616d430d80270b0202ac44080e918292ace1ab892a916709cc6f848819236238c49d835701a62bec3c080c90ac207544fa82a7163a09cc4be44898bfe168c8ad40e9891215ea013c8d9001a02dc35086a306d2009c4e689d70e4e03a44e991030bc640ec2c3888119ee25ac74889ef076225fc1d288b3148328343d682ed07d9220644080b7004e275c0748a1b93a627344f4c7271816178c459c5ab093e23d2440c0b7004e275c07489d3139a003435186a111b20da42eb8a0d14b20bb4440903b2205220636b80470b0e28c460581d50bc60a9c1288cf704970b1c0e8822c81d3009c074824a8c8306243df424b816e092a13bc3a5141a0bb457c8ff6849740ec4e68b7f13ad03a600680b70d461a8446c8369008e161c125800d016e1a842c38027139a1a8c46c8369008e00a40748277016e003435186a111b2009c4e6802901d2200c4eb872706d22e5478c84b3224e36bc6e7907512fe33b432040e99006161c4eb872706d2011c2eb8a0d14b20bb41388ff7114225fc07c812f0262309c0da8a73002a1f2c3204027801a02dc35186a111b203a401389c9216e272c1b48241068628343d987ad05da27a41f6424184820d0e47a8b51093e2cd2120c5d7141a29641768bb5017f07545fe82a6804f26d44e588db12260da40888469004e123c24685872096266c29f856d0686037405f89f1036e308c062855d083a3adc83d87b91e62063452040bf86d2398c52c8f19017e442c1a08be701323d2a05fcfa51b9e0f0c0534027936a0da402380bf2096266c013824116fa27c43be81b70ada0374098402796ba14fc06e856b026210e40d48026868716d45068281123102fe1b48047017e092e38489f10bb206dc099813102d6359a05fc9b506d2011c0148803017e092c13bc3a514b20eb425985b11b8e322c097424b8ac6236c4898111172a3c642599127014e41d46e78ced12f225948858c49069a27bc1d985ef1a6d02fe1b485b50bae283452c82ed04e2220407c812f0262031405f81b50ab629cc3be8781014e44bc3e581d512ca0d3406440e9849603a4393861b001a02dc35186a106d2011c1a18e03152e2a740fc82770dae26dc4ce85eb1ada2acc22287bf01ba286c1d8889512cd0d0e023858706861c9c1178f430dd6380c54b8a9d1e4210e428c857b0eca178c15582db0c2234644144343936e1b5c7a1424b81d2003405b86a30d4223641b480471902123c2468587152e07e413b86d5049629642eb8e6284971c9c54b81f90c3622cc12542778e4e2fec518424b9cc62be478c87b5152e07e454e861b1e121c9c7018369045e22f41a1806f02a606dc182824b111e09dc128817f027e0b542d787650ebe178c28f86eb0f7e0adc5a5424b83a61b34125875305a20faa182c1f504a20b9c1ed8753060a367a1a1c72706d2044414082ed04e2094444786cd06861d4c22389190bd635b41548d1922921efa45ec99720f614fc1d88cc3060a25d2459c369022216d450682810e160bb41388251111e27ec1a1891911650d0e45e8df112e227bc83d895d076203dc1a149198bd635b45a6861302ba2462459c8b3132e37c429f8ef3998625d2640c0e9001a02dc35186a1008e320436a8f429acf29cc29c85b10b5e2bc47794c81990203a400680b70d461a840238029172a2f0469dc49508722a72640c0e9001a02dc35186a111b20da402385d7141a1c2c1768a971e4207e45e0853904a2142444786ce966f33dc0da8b36982b2a747908439182a14e25d2c14d011d03a600680b70d461a8446c80e9174a161c8249102974b02dc00686a30d42236407489d111c6246c30d8c0b0bc641246408cf714770d344b440e981d2296402e85d7096600a427589f38a5e)))) (q (q (ReplayFast.packedGroup 6 0x1a3600687850d1920b6002894312de24ac210891d0f02156234ac99d1ada26da346c82d12f200343468695137d1a3641689cf12f21a3487989ca968b033473f48a1a22e2e7a0b8cc3f002a05c2416c00d0f0e20b234ac695000920b60068b450d3e1a34450879310592df659b9151231211ac8194b4b8b5e16ac32790ac968b1a34835800514152cde83e8b358f3e4622166c2cd04592c0e39389d8860b0c1449f4a1b89d21c7a450c8a11436271a520c0172125286e4c9842117750a2600a82889417455c4be48a1941622844c44a0b971211ac4c7904916c928064e189c113f326cc5a189988d1b1a344bc89f900191a36346800d130227e634d800493e7186c66149e98c3627fa48cc61b211522ce0e680388d1b22cc34648d992e225bc4408974917b14fc4a3482d905a15f2459c00d0d361a6400288fb1286230c89a896f114b36f430d8b0313f11a36006868d0d363aaa42ec85d1143266481a8b6490bb21744ce89b7110317ac5b2485d8dba1cc467991530f3d20b62bd864f0e9d1ece398899c8f5b1cc44c6474f8b563e3c2d9470b83de0a9a02ac0d500a91a9e28784be829f024c00e84b5029e16ca351cafb1251190e289850f0822023a2b2c0c1168a16cc26d85ae892312ec7ad86a71e65119e3118c8e886b12e44644197832e068409841ed83da0b6a218c015002e39c443b43cf85da0faa195c4e90b550c1657e89a28563064c0b490c285570e547c3429b98ba33aa144c017003221da13bcb0d0e9e2cbc36e8d2909a20e3c0b3828f070a2c4c12e88550d763b2c35f424d8cc20cac3c14249a1722752120c36907e5071625d843081d303e401b40bf8e563dfc155875e81131ba40448b12816f123c0994089912e0c7468486370ab9015606689f4804f1ba47fe400d801a02dc35084690d4608bc013890f11ae270c4df87271366015452289c114aa28046058e911d6e17c415b87db10a6100c3c1832703890156013800d016e1a8c46c89c5136626fc4e1872711ae243c1178055126a0d5c04480bf0daa1c244f8870b0ebe30ac0a980e912ee38046248b4b07220a245ec40e982a61b543af835711ae243c0a28fb91d06178c4b182f71db63d4c5a5828b05122e2a05fc00d016e1a8c46c8027138627144df872713660154044893506ae235c487822f005202fc4bb82f91c02312458e8eb716960e4475f40bf95f21592044c93506ae235c48785b50bae283452c82810e16034c044856112ee368475b87bb1a6a337a02ac027001a02dc35186a111b226fc4e18727008e01544f881b70e161ee42f190350b0e2dac749911080ab003405b86a30d42236401389c3137e1c9c4d98055137e270c39387b9137e270c39385e3206a3d6c2c38cf70b5603a4888405586d2011c08885b50bae283452c82810e160bb41388029123226642c3880310ee03e44598131166e4442013c00d016e1a8c46c805513ae009c05f8a1b139a1c9c506829b053e1eb43d987bb07622904852835d071210d20f6c85d105502fe05b805513ae009c4e989cd11b2003435189e90bae283452c82ed13a61b5c4e6861b0c76274c4e68727017d009e02a89cd016e275c46c89bb004e27c438585d90e4e186c0f6897f1986150c2a287b90bc63d6c12040ab8c3602aa120c91f11ce178c2f785f10b5616bc25c813f028636bc45082a9037627920f6ca711f71009e02a89cd016e275c39380270c8502ae51889f50c71009e05b805513ae02ac01489cd0e4e009c46c800d0d421a8c40181ed00d60eb4893849083db236405b81ed166a29620f6c00d016e1a8401488030d462e5478c84b3224e01bc0dc83cf1b5e0bb40f6912f049a0faa055c02700aa00a44e680b713ae1c9c46c800d0d421a8c2eb8a0d0bb2036c52c82ed04ee09c44bf89ef12d6190c40188a1020a12142d280c280ab02dc006859501561b5402a88db1396090452290b7139218e43ae875f11ea2d443dd84cb09ea379c764883b1161090602a8027126e02dc00686a30d4211a446c80ab048226d44f883571396236c48980d3112e119c158897880ab003405b86a30d4211a401380ab0daa0c1445290b70c3608bc45e80550b96220202ac24900aa015c3af875d153a2a5c15584f10a52219c41682da914b186c4524305801a02dc350846911b202ac36a89f102a60c1445ec7270c360924518875f0eba3c2454b81e5055632ac1a1c5f10f710c1605b800d0d421a8c46c80270156186c234824113e20c14158ca0b18c909263938a311872380c3ae8a9d03ca132c2788df2848308bc2da8a0d0e16291444082488157009c00680b70d4202ac52290b704820ac44e5834313910ac623488a5216e0d0c54b8f09216e24e44db83570562034c44b90b71c06383471e8eb70c1617c415b91231a71229685b88a4848302dc05590b7001a291401388d90d4211a435185b51102272c12089c8910342dc45282b19c063c2454e8a97110224e436b8b271456302c7488d4f00be10741588d8c914b246c471893b13a20d5c641488186ae034c57d88971a2a38344278402815700a401388d9001a02dc35084690d4608bc0558937049222044cd89f3136a272c46d8913114a25e417c89ff0c42119a452cfaf1f4a41d47918f19014d220600680b70d4608bc350846911b2009c055893706ae09244e588db122600a440180d3112e) (q (ReplayFast.packedGroup 6 0x463c3a18ee4a0db24fc4e389570e3a264a5c2c9c7132610845c25065820e30fa602cc950212301282cc7a30f42415e12486dd2065411e85685b297c7258c4ad8ca517c540366f589c88aef0d945ce85772019335651989928aef0d945ce857689bf15ec2be8ec308aa335224cc49b0932137c29c502f936626e44c38b17136d34de3c38a5e99ab04ac5bec5b319aa16ba52fd05716fa42dc69b45778bfe18042bb808714bd40362ff860121b92e761e48b9ca017258c4b386d712d13b0e2bd857d081e04ac2d94e399c72373c724c2a103ed281e80e85af0b56052c25c8a0706112e6e1528a1e959f03fc5674b8981320d02540c03700720d02440c3f307da05cc0dc485d90ba265c3c289a30f0e26644408deb1339220642e888113361e1c4cc861b0f1a21fc724895d05ee40344a381e306920322440c85d0f0e26644cd8785171121763c38785150221744df89c9139e445c586485d9502411c3c3885d0a7e22044db896105ee28f2440cec30bd622047fb8b3f0e62416242ec78d10fe411c5408b9b0f0a1e1c80589bd10ba261a5cdc3bf06c20cfc19e8ff70026211c1c68e5b0c0a2e6a805c78d20c621fa70bce17067d2a0682387870f0a3924805853f150230ae4d98ea512c12a063c6887f208e1e1c3c28e49201630ac76185c90f8e17ac4408699167e1c8475682f1203e01ac1d18a811f4940363c287c705e61a6c1b58c3b182a23947dc85af00da01a438083a10296365c3bd83f5010e14dc79381b8a01726fc4e7911712ca14fc8424881a01a2202761c9630bd639ac49a8ff71ea130ae29f904f18563fdc8174e498f1a21fc1df8361067a0cfc0ed806b00da1bfc724901f00ca402c34d8c3b1d8530ae615896ca08f1e1c3c289e9208e1e3443f90650b9214fc83689bf12ca421617b8ea0a0db43ec616900d138541963c289e920c70d8470b8a949f6b3ed4346505f897216c282cc9391cd6259a82bc9c3137e26cc4e3898917d2270250fc71f1436287a829c2c704a5413686b8b06a087396c13f451d888a1472021c7dd1626010c0ef823aa07b172c0d68612a06f12ec170502389761b4a80ecb871435404e3de87b907621c84657500d8a7e3a92472c4b911ca0a6a7efc2f713fd3bae5c489989d9743ec4b64d6781da423a450c25b04ae0b04116487f90fe25fc4e68ecb1ace21fe43f87851dd625e445089ce9dd7186c3c28ec90c361e1c7754c3b8f8e0dac1798c770c12069461d4ec98f0e25da5f2c785226923663bc8be50ee521fe43f899b211625e243fcec911b221fc3c289810f0e282a43fc8d90bc61e1443f8d8316fe26e243fcb0310fd23663c28fdf20c244d457d892b11b23fde1b6858b14693f7e3c2908b1346454c5cf4fb58b16011c34f8cb10c12068c0cc8c1a9f1f154c18d4f778e46341a444c0150032005c4444f4b8f0a26027a2cd4f01553d0e27185389e6715243c14f2d85da07bc5844f21885a01ba764c30512fe27347648ecb8c3627143c489bb1b06276a764c3051acf359c4bf4aa18a6a2a82755c0d50b96156a74cc0d50ab528c637581e514611f9639b87e49b7736ec0fa4e7f866203b4075902281131bac0444d81829a360237bc2e70ded36ee4478dba8ed3027c3b44e738782460a738c19b210d398600c8e72940f1b1c50342058c4e0812218c0190861396631190129ae7088c6b942838f8a0a0a706c145223537ce38a90bc9b8f0be48804b6386aa2d8a6b7c2231add062e3e2818a9b7b02547bb4d9f898a3b226c6c1931e59153e152854e9acf422c4d04b0986d22c22102c72b040a197a6b1c72913c519563dc865513fd1cce399820920d134e637d8cea860b1e141824d37936a272c4e48d071315345e2be8e610b05339e833899f1276412467346478b0a15f4323857a9a0f1b5c59e4bc7978e26d2647c77b18ea14da182c7870609320e5468258990327bc4b04bfb888a19925ddc36f0f31224688a81cf0da11c761a98890860b0c1441683050e3a27a681b89bc905b0dac838471d8e3a0c14683471d860a41c4416898116061c7448cc9ef12d91c76182887f13b21c748c48993167a2efc5e186d512323d6c2d58e631cb212e489383c5167124665c38f331622396243fd04f0f7120b618285c9173e282a38ec5850afa15ec74c810708aa11441e28e728d1b162c0238bbf17861272182c87f060a0d1c1b5836106da3cdc34689bd136625d4468894a8d1b2c2c346871d0afa04ac2d7471d8b0a358c2e4882c8d1b2eec2e48bfa860b21fc38e8305136625d44da8919132d0c1643f871d0d1a1f1c18291171e6e266c82582f316823ab238ec68d0f8e1e642c285af0b562d2c3278583020e322c03580690fe20f1461f84b90a1e140c38e8770860b1a3443f878d0b5e0c1489a82f922a617244f48faa860b1f1c3cc8c81060a2ffc3e38b9f12e217ac3de8c0b0f720ec44bd872107e61fc4178901e9903162c6408b9f11b121fe3e3887e9903268c8278b65132521fe3468c8106d60d841b68005199a250c495887f12b132063cc8c1505e63cdc2da8c810b0a16244164c818b6a00144b888d90b162bf44954c6592da268c8278c2b9cd624fa440c95b1102257260acbfd182a17825fec4e917f930560bd817507e92ff6270877a905b0014416897697f700148308afb12552eee4d18b0b13d2271a48ecc270251) (ReplayFast.packedGroup 6 0x2672127c26b2146093a664c5af02961e1450a800f1eb63ee41d08c07007200ec470808d0cea42d433d8b2099073fe410b888d184b006400b8036980b3fcc2bd879316d92ff66398ce120392f8e04a80930c9216aa5e6c2f712c52f2e50a87491eb632bc0474bc79ff2085c4468019002e00ec5954b8580322c825b6c6750cde0b3c3a84b4b8d12086433a4b2b9fe2327a590c463193e1d2c44480cb1f922ce41448af98b922f2a56bc671043e07448bc8f9e94bf1a1c776822114bd2a3633b8c9f03a245e252fcbf3067a1d441b38f0c9497252c70789b2940f266481a88ae940b19d4546866e914b1a242318a2911492396287850b0cdd233633885130ce9229623180390ce9221e34f836f15ad1eb63d6898a910308a449f485d8c461aea416c40b0852023a401c9990a7e2dbc4b146479da6305c144871d111115de15181f48acb1bec6cb426b942a09d4135824f0119137e29f895c89333bac4cd430585ee2caa114c937127611ac49a421d9d96259210bc21702963fe48b4808a842f02440499036801f217400783050bc617fc3008785043a161410b87c70d3208a40118f3721a600141759137226a250c4ac8ac512f61d0c75642178f0e1e142f1882d1cc2443c2c28b89078a0cfc19e8579042e0b0402484990f1e220210ec7870f0a217400783050c0217fc10e822b1e6e41ac00288c311f644d44b78943114a25da115c7c706d6008c179869b0b1223640258c8284531f1c1b08b89017a021c7eb421d8f0e1e1442e800f060a18042ff85e3105a398452f910f078a28dc19e90f5058e0b3c81141d383c6032207cc0d3063d02f617583c51101003e42e8577043a02f4007858501f2178c2ff86010f0e440c3e38ff70d3201240e98c05002e09d41e082eb070a3ecc1d086471879074e30085ff003a053400a8b210a4215e484c40f990ba003c2c28785017a08742bb84df0af615f47fb80fd0f0e11542288565187e41f48ac83c104ea0e141c787a1215d003e05e8785043a15dc42e804d001e178c2ff860122061f1c3c381d3045203e400e918f07820bac56982d311b21e4c3ca8e7307e63ecc1d18381037212bc06c812f0b6215e481040f988ca03e481241d3970a005c1e08275119e0e1207cc7c7029a005429083c105d60e8c1c682cb11b21e4c3ca857f07e603e40dc400f8f0a08742bb885d16962e1c3c381f7001e006c40183c3078208ac0e983830b66345c32781090b1215ea401c00f003e02f43c3821d0aee1e145c2885d169616d44238145215a178423284c109da2f1c401900d137d200e5e38be320b2200c1ce839b07760ee41848deb0bbf237c48b8a048613235c4878a04801f1e1442e857716962e1c05e85df07860f04184827f001e00dc324845b208d003e0a6800f1be1177e05e8787043a15dc3c28b850bbe1f1c42e8b4b170e3fe48368847006e051485685e108b600641758bfd0f2a233c73948039d22237c48b89c112a222944c645df8f0a02f469b4037807600dc2c140bd8f0a15dc42e85df0b0a200c7fb80bd0bfe18047728887119a325205ec57d16da3b0c09580bd108e006c1e18108900721742ef85850f0a087447285ff0c02221c3c38e61078209e45bc81db151a01b425981f70da241fc2738803184923962c2857b0afa115422880bd04f6406c3c38e61078238e45bc8b190c8f07dc65040bd8b0202f461883c11b01177e3c2821d0aee21743c386470bbe17fc3008ee5110e21d4466c0170782332243acc250b1221d2443c6010bfe30c41e0801490eb21d443b88b91072221a2efc85d16962e1c46685df003e09ec47281f708ca074c856822b001e14822efc85d0bbe12cc37f9047149600ea323c7850f0e217479a8785140d177e42e86471695087642e878506d615dc3c38af90bfe18045e690870b0a1a7c51a85df1cc20f04173908520a609d4108821ca0a730140a68e5b071a07d48295085808e2c2412c888f039a4212843c36b14be008c179869b0b12012c12c825b0132021c1638211210b3e741c24bcd90ba2be430085ff0bc61e1c3c2836b210a161451a8bcca10b217457c86010bfe1e1c3c2836b1e6a008c179869b1dca1624025825904b6026461888b29e6b18042ff85e3179b39841e08ad316f12be63c3885d0f0a0dac2bb8bcd16962be48434bcd8f0e21743c2836b0aee161434f8b6d146a15f4346812b108e0f0c1e08e6095f321743c2836b0aee2d2c8428a078f0e217457c8a0704f63cd45e686cd09720f043a9509981860e8c06d509392da0bdc4b6893f211f0d2c5bb508794be42163e382f30d363052836c0930122052c04582e104fe136c6514af990ba2efc2bb8b4b203a2be48ac88cd986205341e183c114e60c22323c5e1028a16cc68b84bb006d15de1df878510ba0d8454a8107146e0cf467687870aee17fc2bc9145151a43d416082c716f20e141c68fb30b522ffc20883f3084e1f1c52f45778aee0efc3c2878706c221746768a95020e191c836833d119a211c5ff8a5f0f8e0fbc467c38f20b1191e2c2864716da233c00b48cd83b601b42598fb909d23cd4032457790ba0d8454a8107077e28dc19e8577173a1ec4043912b096a116c2d985ab028a1e142f084e109ca13a428b88cd0bbe1f1c179869b0ef52e2607f836717110ba6174821704b12e265c48cec8a4314841c54ee58976))) (q (ReplayFast.packedGroup 6 0x4ec1be46db8436400a16cc6db05b21d7a465c033005e15bc4654b37966e25ea5c2c21511992db64c88421138927ae4f589b2966b007459a4b5792ea25dc5dc896e966f25bc58b8976966b11447c845ed8bda3b12590cbc11ffd13c634484328227172429f8bef169a22bc5ae8df90c22184c278811295d714fc3c18627115e359c5ae417387da0fcc7d982a502e60eba089c181022623e2572c61d198510d634584349497292c4db4ad7931e2bd44e14aab85e21dca52fc11b11dd28b673d83f0943f0d8c02382e893f7268c49f896d06ae438a4f3c9cf1d5e25e2470cbff07d5233e1b48c7e914b27641ca897c910f06ac65544cb89a2132c308487593aa18744e3478f92de25dc67989708e2f3d6c2d585af096604fc62e90f88c0b265c67989b28b53189479942ef8a322d5a153c2ef04b60a8c3ba414982922df211fc2ed07d608fc15344ab895600622c7c1b517a915d64e989c50dba276a257c219200511fe3a784bf16fa01ac6454435843219ca219c74b1e490af610d83651fb908ae472840f1409053e2d985ab02de053a10fc2230ce5043e087822b001e087c3408601187606940a580911cfa10cc39f9169057910ce007821f0456043c0a581a50d0228042f1843115a62b5a218c091108d08ae007810f043e1a04500822b049f2bac00b422b801e087c34087c7021e280450286090aea1e641b0878708b208ac22f832b11c228b443a421f8f0e043c10f81a50296093c3c285e303b6396c2598a1f1701093e087821f034a052c3008091001e211c04880930ea2007c1278e7515ad0e0e14a827e843f087c3c2810f001e10cc33d89fb08620e0c00b4431801e043c10f8785086619ec4fd8687086a032c0518b3900320054444872108622cf401044358f0a19ec4fd86892102143428a8c73086a089436988ed143e0efc1b0838114bd10ce500832b140a182422f8575186232543c389fb002d087e3c2800f043e19ec3438689021e10cc3c7879508fe02548408221114a1fd41d8888688ff42ac8bb8e491ce510ce007821f0cf61c5c01486870d12043c8c4843322de053423f85ff2156233c290447f8c12181445290811fca0892219c01d095600642198ff30c1110ce1e09185082216a42578ca2843f003c0878a01065642ac165858f140a279c00f9177043e0e341c287870b4a16a47d987171c920dac12c847f086614ec27549e7801e043c500832b21560b2c55589e6951b257426f856a945b0b2c5554a018a22145433749fb911a1d2c13c86d30b522e6c29049e78c123fcc50248e18c123f345024847a0860e32361c0150c85163e16282c10ce10b2e16382cb0ce1142e4cc896318de24d21ecc9c31276254c38e898e87ab052c5be43d184e61c04366424f803e006c04883c30ea22a320ecc98f0e4a2632087c00f03b21a0412786c30036007c575850b01261d1456688cd014a19bc10a822103a23f0c026810f0f8e1de41ec83d507a21e641c5891d0b1d1e5e33687748d87003c0ec86810a161d14472866f0b6611745d2450b83b2093c00786810d850e0e25c850a83b3093c3c281d907060ec400787970f0e211c3438887966e45446fb8248908f2efc5e1800f119a239410a85ab0b6a279c59b450b8e9228b20ecc383012a093c00783bf108e143c472850b03b1211e1c1800f0f0a1e5c2d585b3170e05140a6806f011e221c215845d08211e5e007878718e612e480e85aa8707093c1c183c30782005a361c3c306550e0e127800f07860f0419590ab001e1a1c33d8785049e1e5c0a5814d07061b0c7ad901d13f51e5e00786870cf61e1412785b30b5e136c25d901d0bc241d40bc8d8101161b0e01b8b208657281404c8a250ce109d60bc85211b0109ae1688750849f093c3c28ff9001e1a041358745119a2394337845d0a0a023c60f87c71f660cac3b8426b801e1a0436187c70f0a3fe4007868104d6190c13a8b8720da281400c845305d61d1c46c46c395d6366400b4643807200ec33a42758b5616bc0a58a05081e00ea135cff9178e1cfc62e88e1028a2972127c00f0f0a3fe4127826b012611842bd85830b1204241b0833d0f0e1e4c1108bbf0c8619ba135c00f0f0a093c3c3826b0d86211c0a590ab22ee09d410f8385071e0e840fb8a4320b24622361c00f0f0a093c7fc8787180a09ae7fc800f190640742d58f5b0d8632bc01b424f801e1e147fc824f170e09ac04980950f0e2ff44438a01119a1a2434382f5114a1e5c73d836d14bf1e3c1f64a01803e2b943c28c1f042a3ecc27088a513cf115c7ca4887801e45bc5df84ab88ba279a135c24f001e1e147fc84ab0f0e09ac00f88870d0e118c4528a8d070a0b2c3a84887803e003c3c28b870f0e41f42da8b6d15ae118c3368751058a328452f81f7110e1e7c632426b8956003c3c28ff9049e1e1c83e85b522de09ac3438b3484d72db421c845304d646245868a0095d30dac10c82e704a512ae127800f0f0a3fe410b84ab203a2f1c4468687170912ae3c2867b178e1c140ed424f801e28541278bcb17c645bc25585aa914b233c8c4468d9306261c4c78b43131912ae04a850f11ca12ac2858b490d123ecc3fa8676849f1e1450a800f0b5616bc24f814b199242ac127916f097e45dc10f806d0f0e07dc6dd8ae90d12229451487210d1a10e4673826b11ea2802135c9b7162a) (q (ReplayFast.packedGroup 6 0xaac1d8879514820bcc3238657014e003459c873904aa314c3f781d506320e6c72a8b128f2b005c00c80151b15195e79c8282855728447e487bd0bc62f0a14bc2f71db6006400b8015108600ac4f78baf07662c746598721189a2a144f180a3100a20840538db51d22081c1bf8bf5050a099a07ac16b1e3e0bdc00a8017003200d461f80871da603d41b4838f06320c6c0ea80c504a20f84094416b8196006400b8015055644aa07ac017003200540b588b51da60da401b886f02e200d4043865715a21e544f78873070a0e1c7068297141a09fc037878913e203d4006868b005214ec7314795802e005400c8ed306d2195c5688d8b0041195e0658c4b0762032c17b832f0662006400b8015108600ac3dd8a7f150a1c8466380a30172029c32b878282d7032c0b582ab87623bb20b5c0cb0032005c00a8843005644ac78f82f71dc605ac43982ab0f2a27bc1d98ac3063602bc77b416b9da60da400c8017002a00d4043838502d609fc14bc2ed052e09420b5c017003200548958f1f019600dc4378fa5098212cc0b547958032005c00a887305562fd20b5c2f71dc6314c421802b1b622c1c3d186d507361b2c6d1872118d500de0658019002e005401a802b187e16542f38a690c0e1ee41d882bb22563c7c17b8ee3175621cc01b8ed306d21e5445a83a5070e36340a8816b02511e562f385bb0d87314c6a288f90c2500de00b8019002a226401b46478d0a228a2c0cb11068905c600b8015003216040b887850c861e1c8ac41718d861e542c08019002e005401a87850f0e39840b886870d12191a361c7930032005c00a86430d863f2400b8019002a160401080a7001e39ec48446c395021e4c54080cb0b0a2224361800f121215042db8b591e452a0600c8c948b03021c00c8017002a00d42c08a5b8d36296a2c0ca81021e24242c08f231112150421080cb0b6e1562792c68119a51606540810f1212005c00c80151fee032c3038ed30b6e2bf47e485850b012a065408f1f0032005400b8873182e0d243c3878510ee234459c4a818032005c00a83611501325600a801719293c8e3c382888d87005c00c86c29e4301a41398f929e1b152431487829ddb006400b80150f7a29fc2f18037806e3f226eeccf117de37746d18cad0fdd068e2bc81a314093bae2c28ee588b21a1c767c57b140228140d1857e81a303442ad4ecb8bce2dc2762c9b118362f5a761cf8d0ce921f63c0835706351bd64ee845f043619fc46686db1ee6190c5f98f6f20c902c62838be28013150477e879f0ab20a4c0b184d31626016c425887d1d8a00241868ec30dea1e0a004c00901623a842124ec58a82156420a8ec38ab2134c6a78b7d96fa27f275cc9651cfb1c9c6044e7b8be62dfa73ac5e71361396e7be86ca9c9346344b64e398a7e265a652cca512d937e665990cb066937c64d389b10dba26aa6f5c9930842271a6ddcd6d12e136664be8977153a25e26cbc97512de2dc44be4d819d122e3e3748f7a9017202c5c74d678436290a66ec9c31396246c47189ad1e5226e260dcc33136216dc4de4bdf85ee28ba37ace890c521bd25bece4d05f61bd4315c62b0f052bbe4e58aef12d2151c7524aef8bca0dbc5778cdd067d2bbe2f282bd13962d945ae898f01ba30a41ee8c1a857b1a2415e47979a7e4442150c8e5097d08f63ed88530a7e2d742b58bdf0012112a0f7cf2d1e4100e60238369199207bc2c3803883df126c0cb84531f9500e60f7804706d2332401c80f5010e06d411e82ed16120a841fa423d8072011c1b48cc901ea021c0f78c2907621e2c3de8cb7141a3c8a07ac25904ae0bb40fa40399e5a193402388b3047e0da466480391f3e0f0c0d2819d011608f407a806f085a19447328b7d0f2d00e6796864d008e22cc1b48cc915de125c209842d00de00e412b823d0f120f0c59c80cb11523f2201cc08701ea00e2577c64d06d2011c3368a2504b2095c1e182ed0479193654989dd078e289211ec1ef008e22cc1d8823f06d233241e681b5034204a404580d700de1e241d783f5047a1934801872104d63e242598cb70f8107be11f804706d233241ed83dd15de09645848087032e06841e181a5033a162c2c38129039e1f240f7878903e922ce2298429092d07be036806903de036400e8f8b092e19b47c984bf0b661e5e65b8c90847f011c1b48cc905e6403c5848087036a1e5c03482a3052e0a840f7823f07ea065c0d0812901b23e2c459866d09020a9a459c4970ed632623cbc04705e60da48078b09042a1e5c0da8aef199201bc0fa80f51166114c21484971ace09041fa81a102ee04a26b3c76b200d03d61b480d701e91e5e035806d0a6a07d421687110f2e125a641ccb70f71113e3738c18884f109c00c844f19052e961b48047174a096269bc1b718d1345e2a0853f1329332610c82e704b1328622b8c838a5e125a63fcc330f45026604a809105ce096404c83ea81eb03d40da8c2298df2fe410d8b0e818f0d5c17e80c7063922662a38898920324044bf4c5783f219ca474c18303020cc2380c70111d21dca520c019148130c609d911e984b1b8c37287e69117006400a8017111530163768ece848306d41204bfd8cf219ba5eac4130ac12f2e4e58c57137d2f1e07e8eb896af2d5c4be4bc3802a30925dfc1d104492e9658481cd04592e6e1a6895c970f) (ReplayFast.packedGroup 6 0xefc643894b197200144a183bf068e0d5c4938ced128e17ac2ca80f70d4a32547f28385028a052c13b882d12a22c648aa8c9f05e209bc00a8297164a12ac01480b10ee92c66605894e84ef0efc4798a8916323174388895712a2253430e8277193f455419e822104fd32564a5800512860e3c1d28e6d12ad31f63ba83e30ee131ae4a886dd12991a96002894319720efc07b86a512ae0d1c1ab892719da251c4a588bb1f2d1a963e286a481ef252c1ab892719720d1c6358c7d000a250c676894701ee255c1d28893028a053464f8fb7141a325264fc9531686254264ac9f1105b301c0e28b2481ef252c1a38cb906ae249c63e8c6b000a250c67689470bd6254c5bf894f22aa2f9c7de833d002a03dc11085c916e22e5c4a2882d129931f663e80ff1f7a227a63ec94b1292251c2f28c6b18fa255c0028943074a224c62d8d8d190f03dc19f4c7d8b76184c3d18b9f03520e3c4a18c5b87d6316c7df833c98d70efc44f4c3f862a157260bcec30cdd221e30988870c212f565ea8496885f11ec2174bc38a2a18225d6c21b1fc12e561b18ff496731d043a1801496571f9c6ba8e6e8113034c1ab86eb16561574523878101112cae0698357112e18dc063832102ce39ba394c729175a1d7220dc7cf0836280a57fc5e70f81143e366850f0da12a063a48c7c94ef1b3436984dd097929061ae8a9487930f2477a4a15931e2f3c4e14a11932e2d6c49949f79f660e1a488c3a50709232617b908e917317c46f248b59eb6228e50a808a911738cc4e7488984f60e2a43bc961175625d20d1c57f034615ea439cfd30d962234256801490e32804502486f8bce2eaa421c541134e26b47628984907b1d2437fc74b002919ce5ac899085933e14164865787860052321c9b10be6268a2fec5830afa11642c9456d834a2bfa047c72513ad023634282f304a5022e045808f011a0052265c73f0dfe1dd426b86ca890b04fc2d8408982ce02221fcc21b0d0a38d217ac36d0b121e62156c58901fe15fc67d857c852f1d1c3a2801485130d7c588833e849b29cc25c85ff0b5605bc3a48c7311920a6c4f88a1a83b7115c64c40ef8ada15ac077807f0895063e14a82f482e31b6c37a821b13ba28940d08340814f00bc0188b29117d028e3dc82bb0f79021e1b48a768077186c5174021884224b200cc967162e258a00bc9890dae263200ac171167200d460b802111162ea4144818f014e005c00c801500762cac33c90aa806f1744015c6e30f3d008612687b90bc600dc0b88b39002e005400c818f014e028c39f80211bb2021c12687bb187e1e5414b83b90f7206441d8884300563a142fc886f13c6076c42184c11baa280a0b8c035182e006400b80150ce6005400c8017006a1e240b8818f014e0ab4445824d187e1eec3dc83b10bc60cd432186a9090a3edc7e48e931d0a242219ac18f014e005c00c801500761cfc64f4303863a0c640b182931d990ab612687bb07620ab43c48288855b00d460b81711b5e005400c801706aa30fc043861d03c60ab4064424d802e006400a818f014e00ec3908c9e83af132c2ac418f802e006400a824d10e605c46d78035182e0d5461f8087031e409c14b418f82e236bc01a8c17002a006400b818f116a0d5461f80870762075c156c2f71c2909360b88daf006a305c00a8019002e063c45a835505f2075e3c488770c36074a0c7c795055a005c00c801502e236bc01a8c17108600ac0eb87bb0f7a2a1439d883d069e080c867833502d61dfc1818301122a09340c783f9120a1f6c2ac88710b7e17f20ebc0170032005461f8087052e195c3dc873b002e006400a884303ae2d741948aea83af05c46d78035182e195c55387b90e76006400b8015108600ac1dd89e304060d3c5bf82ad147e1ffc44486611e02228c3c08d150a860ccc22480f1007e08dc11c81d70ed1228e01a8c17002e006400a82030cc200ac3c1891507f236c42ac488980561df43bf86270c4a0ccc3e980ad1b62156a32bc2ad002e006400a81711b5e00d460b884300561edc0c88dc90cae20f41a7820302d62dcc07a86470efe18943ed83330fa621c40568efb0ab617f62e485fc907b006400b8015187e021c14b465782e236bc01a8c171b920ab44248017003200540158c3f010e3dc410083b90cbe22e43be8625190e1f4c7698355019a353c03c855d0ba200fc21242ad802e006400a81711b5e00d460b8843005630fc04383551baa1e541b9865711121ee40c8883d04020ee4156865f117208cc3be8c8703be3b4c3f385d115f520f641e87f3077a080c3234889802e006400a87950cae210c0158c3f010e1ce439d87f307760a5e14b88b88f2b00d48694673921a21ca32bc019002e0054421802b0f761ef4542873b0bc61fcc2fd80368c8f2a9c39c84fd0cc50aae3bf82fb05fa1f4c47e89f70fe50a5e1df834482d71e043be8b730f6e433a07ac203069e197c3bf8333065e063431286631b92244407380eb120a27f46fa8078806b05c46d78019002e005401a834d02d622e201ac16b1e3e03d401a838f0609032e25987090bae0a0c5ca403581ea00d406587b90bc617ac01bcbc31f9100d600b8019002a00ec0438721006a222c3988725014e29043428672806b032c0b8816b1e3e0bdc62687210032005400b8037052e21cc4378edb0076210c01a802b010e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42a129c1eb04a2094c34b804a806b1bec38180350a3e26f2076c5f501da2d72363cb911329147e73a888a89d300144b94491856224ea242c5bf15f90b4e13c82d288ff2c0c3dd440b8b922bea01ac03508fe3ea2061c433038900d638186fb0f1a1f2420580c30e0e3994382847f137a260483582f91e3612144ee8a930866144c01a8491127e19340d9835d1bda3afa248c21b06c605c44d18a7f07622e52242c981191225b41a687bb19661c840fc900288ff1c0c36a80c31f9d102e38186fb0186399438286d5081611fc4ec88a522a21e9223fc1530daa11fc4f38fcf11d626f44c08b031c0231243ae893f05f23afc1c88caa88ff1b544f3847f0f1a1f2436a8a53076212141b480052119121636a8f0302e511fe3c687c90daa2c0c835875f0f760b541b483b102e510de5bf85ef1c0222e2205c6fb08161e1c4eb440b8186102c007887f12fe273483987270f7627bc1b483b119da25aa205c70301861c1c007887f13b625fc4e69073127a1c9c06987b90f7627bc48085e3076225ac1a384910c61050e0a1808a84eb22bc4d140c38f0e09d42f187bd1cca05141d88a8715461c0c37d82751cca1c144ec89bd13b623ac2f181530816030c4b6834d1ea610dc2da85c712460dcc0a9847f051e3b3223fc96d069a0bdc849831d018a11fa21bc2f70c261844474851f19560a3c46488f881870514205838f1112178c061440b8bc6051421b84e912da030e2428a7320be268c2da817916ba2d545b880dd0826264c061840a89d323ac0a982f7069a3afc49f831b1ea6031423f85b50c261844474851f11f112160a283c9002a317c1e5817b071a1b1c24244379f66222213ace65028a09d4444817b0b5d09d6732814514ba1c1c38188b5086e022c2a78274886f22d425c85b302de053403784a901150a5629f8a48838b00543a480a481830be44be82f712d213a41df891111260e943c487a90f4e2a5419e80c10336307c16380150116071413f806d00d20a540a883eb17c62ffc64b8123023e10dc5658cb0838b071425b8c7119b913a61df891111260e9473983ed07de1fc40c7829500de2a543d880c1011609fc6c6870919c2071214fc4e907de0fb40ba829f00dd157e7f7900689270ee462687be8227028c089447f836e3cba158c4930abe124c4e582b112d20bdc3c3803b13850ac63c3849305620db43c289d908fe41bc54a80dd137235b44cf447f86da1e1407f8a9520e10ac63c389c3092626e4158847e8abf003c4d6450981ba3af2249cae90f8627642af904913720db44cf915111522d3420980c50f0e270c210898f0b161a1c6b688af01ba10e4096866f092606d42848a0495d3157c4cf836d0f0e270c3c28d91131e10844ec88a91371157e775836f12d228dc4a983490abd28de15889b88abf1e1c4e1878513b20dbc4b482f7131e28dc1ce88a51ca2246c471810f084226b42df85411722157c3c186f1168928de728891b11c60c643d087a30636077426a8ed502ca2cca431cd090f050dbe1b3858919ee277c4318a3706dd218e2c489df08c233dc0d28b8890173f541e3867510e20cec7e3436f9fe615e45f9432b834a0caa158c86306de1e1c12689ad0bce16dc2a082b10d3e303c023880b01ee25a44e58c0b175627444be90131dba3e7445042b1849a26b42db8787142909363c3800f056209ac12684f10029218e49d878513b2454468589ad021e441a23fcaef133d0b162bb81f500da323a158c58901fa218a135c149001e1a24087826b0b12008c15e80f71922178c2bd857d1696117c23f40f781ee2a3a135c00f0d1205243c2826b1f6a1e140a4826b001e1e1408782bd231241f46d88b07197a27bc4ba426b801e1a241b7810f0f8e0bcc60a8c3b0b5616bc4788ad9056200540ce80868293003c344878502920dac3e382f311e209ac61d8c150b5e16ac5ff8ad907e6067400a426b801e23c415e82f30f8e0dac01186890b0a2b3460a804b002a236452d86010cda42b42d7414984d6003c344836b02920b145c28bd104b62ba402580150c0235225e8c36b0036003c3448f9d03ea01a406d8e45065606e41f54b8584d6003c34485ff08c235247ec8b4a82930b9c135800f0d12043c15e81491be92d2e3c29189001e043c23088e5215a16b42da90a68293006c0a480151f9a28045a541498c0205225a5c8e5208d052600e8093029109ae007826b058a007c3448ff31b162d2c33a821b17a10b16007810f057a37d2135c00f0d12043c0458b85042a28a4338875104d60244162845902162fcc6fa42c5801e1a245c282150ce21d44162804b06d609626facc91209237d42f58e0d997a320664089749beb25744ce885b12e137964c18999132e26748c5899e9b63259c4b1896912c2462c4ad4d8b88be19ba6c0c0cd1b0135d6397912280432bec2ac802112690a6617882990d2533ee4d989b70dae26e264fc21514852f46820875101262f4264ac9731a1624aa643c2eb2111315e2a089a8831701b403485dd03152c6658c895e964b0bc46474b19934e252441c8930913f024c0488754905b030c04546a58872315a13bc16f070d09be1d9909e83470b3c160877281ef161434384591a9202f628a81a28163024405e4029913e252c65c83bf068e0d5c4938ced128e00a44a48fbd01ba22b2014c357124e32e41a380051286) (q (ReplayFast.packedGroup 6 0x199a111c68505e6044e6db87748157250c1fc895880ab044c02a89790d0625f434589430cfa162c3c5879b0e0e03ba02ac0ab1286044c34e86970b16194c0068973141601544c040ab8156072e19180ee8157044c2c5897f06aa194c4ac8b0b0406283c594818d039625f405587068397162c4bf835512b22c2c50782031652063411788c30eae1a3c4bb8ccd0c363e8c7bf8a9916ce08cc27f87688227072c4b8811312f225d407783230bd6028c32441cb822625e423488fb1186158c4ba80ef0646088c0e589771616186c6258af70f061e4c2a18fa71a2a365433041cb81de0c8c2c5897f12ea23ec46187891616260489a8b070eb6353c6ea87a3189635141cd81cb0772368c47c8f808397331c3dd40ab9baa0c8c4bc88fb118625f488787271ec6376460287bb14063d9c45886470eca080c3e8405581de0c8c4ba858b12fe23ec461879b0f122c2c4bb834d0c3615042db85590ab6353c51e842301aa01540558fa30fd639bc6808825040e081413481ca8227044c3fb80bd951e116405e89ec8fef044c54784590cea07e4390858701de162c4bf892b06a21ee42f185fd01ba2ca2111c58b069a25fa089c0ef12e225d42f5811312ee088c4be88af08722b4c64c41138bd61e240898980844725d44b885eb1ea62fb447d88c320c23aac5ae8e6b044620345f589e28f4b06343de476f84362fdc1ae8b0e8b173b242c5897d17ca1e145cb89808b17162c3b786810f8e008c3cc8787199a0db41b0892b119225622c5c7a50b1616144ba892b12e222ac07747a592de1e942c489711d9225d43c28af913011e96495896f01a62f945ed8ec88edf1e1c3b74795941e1dfc5b9476f801e25cc3b7892b0a821e5457d476f801e25e44b9854112ee1e944b784210f0a1dbc4c047a59fee282c7a547958b7e3d2a3c9c1dd0f7e3932324c8fb12b22c2c5754223918637f453f41e18dd607846a0414f831a17ec5ae40fb955e457a077c0ef0f3603ec4bf913512ea25643ca89710a220d843c9833f067a3254083800f044608847c381050bfe19240a7479387621ef42f185e712e6003c4058fd50f2615ea288c36706de162407f8ced001e15fc67b8511034a181a3caca7f07622bf449583671c2d06be75181ae8e5317c47518612851317c47aa40fb81de25d44ac80fb05121ca43adc1110b921e343cd878b1566034c2ad8781192a15843cf8b77001a104c60847298f1a1e6c146878a85131e343cd878b05120a3633f828c851324ac2e48be70f3e1b544618f9712e23e6c07f83b1078a0a2453487950e4211cc63d8972851b19345fb40fb92860d5407780fb12b100260048efa81f725d43cd89430b9223ec46180fb0f0215048308fcf18a625cc36a828d1256034c5bb856109a63442146c35f17ce03fc14483410e4235cc785847303a21b3207dc5c91a9e102c2ad855912561e8c58384d3062e03ec1af88c3160e3e5c4b880ff05120d043ad8d2a81f717242ac8eab11f6230c3d18b0707360c3458987eb0f0621ec1ff8b7c81df25d44ac89810f121e144bb897f01de03ec4a18ccd06aa1efc2778eab06aa1f0c47d88c3066a108438480d3051a18ec31087291cad0a3620e84210f861efc47d88c3051a3934737428d85260a3418c8e6900851c261aa8b63063a0c84737877f05263a5219ac3551a4a18f48188d0105263b5207dc9810f0a25d44be878912ee23ec461835d0f8a0bcc7f189791e5225cc00680fb12e20cd47cd833f07da0fcc08383ad03710cd63e283b1078a0f1c748801512f61bf463a40fb8f1225dc47d88c31fc625e4794897306ba35b48b380dd12f61f2c19f86fd078e33ac19a40ef930225d43c4897712b2230c07789430f4a03ec3c090610f7e07940ee8d09106a26043c2878912ee0d7438480dd01fe24ac83b80d3073e057c08b47a592ea03bc4a189590f0a25fc55983470f1225dc38480dd01fe36ea384cfe7068234844bc40fb93021e244bb8eab12861c2407d82fd019a3a7a07dc8fb13021e244bb8eab09de1c240f28b1303ba1d5c4618e8913fa39bc2ac90950c7239742da85b70daa24ac4b983631e321e944bc8a6d17f203ec83a8f868f4b1c9c54b851d03f220744b8470993021e244bb88fb11861c2431d863d171e10743e187a513f91f0e17e80cd06391e964c087891c9a25da384c78912ee23ec461877f0c360c745bb8979019a24ac10d8e8906c62e3c19e8d41161e1a2c4b740ef8f1225dc3c2897f12b223ec46181e306aa37bc3df8eab0f4a1c244b8889d0bd635b406680ef038e3adc53f80a3229103be6f7835503c63a54519863d0dd62e3c20e8b2b0fee213407747bf8efa1e04064470986aa25dc0f1875711f6230c75587a512561c244b78d41114e360451947a586aa078c5bb8afb0efe022474a470981fe161c6bc857f08723662383c98105ee1e144bf8355045e1e24666897711f6230c3838def063a23240b180cd0e1218ec6928d410c421ca67448e6f0516010a384c981045e1e24666878512fe0d5417b89771bde23ec18147078f1233345c5441b838e18ec31c81dd083517d64de852713b1097e69a825e8863186c39442b58f0a0ad20a6c1470861050639f8c9a811705040454147828e022a082c1050115035e06b808a81b30534045401d803a03620a8c01d02a1006e00d81508213006c084410b8036) (ReplayFast.packedGroup 6 0x25c0ae8ca5046e17dc1cc862a86631e6c6f888a50bce22943cd84ed02ba32945f7821f846e312c2c041ff94fa1a143cd809700f607fc0ae8ca507860054276821f07621ef42dc82370f761cdc45486dd0bc6229481a85cf08c21e8c2c1816301ba3d04198421f94fa1a143cd8097076216e40ae8ca50ca61d5c48b8399043d16e63cd815d194a312c452439985ee3a9a0ffc3b114fa1a14635879b012e01ec0ae8ca50ca61d5c245839911be245c2dc8cb303fe3cea2dcc17f07990e663cd8ca5091608dc17f83b1079a05fc70c8a851d4e0e6445442c3950a1ef411b8a7d0eae17c445a804f1bc20b0c10f407b855229f4341889d0f361a14635815d194a08dc2dc88a50be201ec315c649116916e63cd8a7d0d0a0aa4341889d18d6057465282370f7a0eec4528bef00f622d2245c97b05871b744bb421f91be3cea03dc07500f617bc3dc8ddd0e6a1bcc4e0415d94fa1e6c10f82c302ba08c40088097101d0ce66ea88b4846f1bc437189c08357043c6f8415d83560ce40ae8107068a086c635866b08720b0c10f8107068a07e419f834714fa1b5411b8be7103908de01f82391d1e11da0aec237067206ac2308439043e29f43cd8d6f002a0d1419e82a901ba18ac07f83470d021a1440e857518d600fc7e28477023636cc26784f502b908de19c81ab08c210e410f8a7d0f3608dc6b78015068a0cf415480dd0c5603fc1a386810d0a20742ba8c6b007e3f1423b8a850f7a046c267901502bb057445a42378672041c19f83610356117c230879b0f7a178c11b83d5067737c42f388a4846f1e6c2ba8339020e0d1410d8c6b043e07e45f3881d046e001466643399faa06ae161821f14fa1e6c24580dd020e03fc40e80110cee2a0c635809703f20ce419d8015007e13b411c811902360b540d4815d07d60e3c45287a3035613543068581814622d2245c79b0b06229424583b110f617fc5348df089170b0c2c188a50bc61e6c5418a8f1be2160400a817f043e1e6c7f38be71fda0cfc635881d03f20d842ba82370f72078c5f78cad1382028c24545818586160c452879b15062a3c6f885bb0bc6087c2768fe7067e0d14635809706c20d7c0fc8575103a00fc11b81e317de27040519017091716e445442c3914a1e6c53e8297058608c40838721181237c42c08a66843f29f444e821f03b71d140ed421f913a087c53e84530d0619bc4f68aa285871c84536421f94fa22743418aa705860a5c10f80148587122c40e8aaf13da1e6c161809718d6281436e88d112f5281645282310bd62812557ca7d0d062d1c1e5814c89170d7c245887b067d2a9e21c889d13da08c445388ae8b0319b42c0448b93da08c4553843909152a9e4f68a7d0d0619bc551c721046229b645387b893db29f43418459168e29b408389ec94db29f4161868308b235e4024881d0b06178c45285c90c2214640698bd489070f6c3ba42c394fa1b541ae821b1f421a0c5fc8a6d0342005414b82c305d210d42418774872f1b7437888df122e0e5c4bd4a9382f21782547c6010bfe00523aac77318ea1d52539c9bf0dba2722526c6810f8e1e62507c10f04d6282e002858a940b229440789c10dc61b944878a7d0eae2fbc02d8b1310ce281427a852a940b243c46b89c10c2e06ac59d8b3e93db0a5c6c581048c57117c2308107049e0412180c3010c5522e61b188b893cf15fc2bd80fd10e127762708536920323c400a48e9852e1dd245cc0ff14d920a645285c9114e22943de80a31a8a33c47638bef1169203e45388a522322fbc67888291a8a203a452c8a5136520a63cd9056901f1ee405187bd14fa1d5c3cd88b518923a8c1dd818d0c2e32942b88bf108de203c4e089bf12ee1b946128a031136206c4148e2f18d5203e36e86f3101d22d645489c10de6177a454c6e50dba0c22453c5630bd640d4452c6dd136d213636e86f3122e03ec4e442ad8bf63da2118c99d0dba266204bc2ad18d6213483e86d506920d5465285750f8e025c3408be7052e1dc4720866f0a0a005204bc2ad109a41f463583550aea1f1c1a48ca51fee2274118800f1be2345c2df8b591332025c4df489d931a1b744c442ad909a41f443a89c712ae45841aa85751fee3352118c231055921ee1e283c700292136426881d06a631aa426c95706a624fa40ec9390dba24d2405c6830a661dc231fc63f0336006a31fd139033605420e5cb13171e079431f40ef954e1ce477740ab961e0cf202ac80b118623ec02a896f0b1625fc07781cb0f1225dc210875b0ab239742ae80cd08361e6c0f2874d146618fc4bd861b0dd60a4c4bc897d066a2e2c055480b918623ec02a896f01de072c3c4897708421d6c2ac8e5d0aba033420d8b131d123ad220dc05909aa133420d8d251c111d6e210877d0c7a2bd40f181e503ba34243ee8b1309aa133c2b0847901a601020e5c9810b161e2c89a81cb12b225fc1a6879f0daa1d6c3d1839b161603bc4618ee31d4e202c26789750c32351447c480b81de23ec4618da312e91d6e077858b00aa25bc47d88c301a623242b08efb0ab60754209841f12e61944688875a8fef0e6c62a87a08eb7250c33f800c81df03bc4bb87891baa2602077c58b12fe01544b7842101de03541a682f71e9a1582383c34d05ee3b8a347c7391499192617b834d073b0e7462387a288471cfc134ce350e02))) (q (ReplayFast.packedGroup 6 0x624395481d872a1e8c75784d51bb2112c17c831f02ca1f643f58809104a154c06687830e5607261da83b703922e1a395cd4b15721cac0e4454d872a1e8c2e28eaf09aa112c17c854d103921167128d4a90530e5417c837b1b8e0acc712481d88121e0a407c61b13311fee47389e48b331a4479e454d8b3215340df8dc688130a447e884088e5701f409d426984d2360c6c74269a1e612443e390f304d212463cd9151173d09a617c839509ee003c87984910c5e0e543cd83731d5e416436a873f04d21b32248c6810d1212446ce895289ef1e6c60d8b9e898b1a1479e444b973e172448544098c66388a1fec3fd1aad0ffe1ff859b115e131420484f7084a211422547179a9e15647558e6e8acb0c347a042179a72159400a83c318be085a379c68500191bc662f81a68dbb18847954027804e310a34cc1e306aa3b3419d828b1d12010a347d155229a0cfa2dcc7430d9a09b480f446b814a1ee21ecc46b1351092672d866e83b3260c5ac8998814b076470581d90922034c05289690492043c77d866a849312441a582f701a6391a052c1d9216e029415e913c814b0d8485b889b152a0efc19e91550442076485b85b90e421e1c1ec8847033602920ecc725216e16e439081d9133a19bc21c8b15136d0766392878513aa42dc39087fb03b209245eb87871a7d19ae4d68725135516e63c285b887b30ac41ec462b8b6e28522dcd0b70b721a2416145b9a16e19ec2dc89d5135627447af89c08b7345b485b867b0d1234fc3928ba912a50526619800f0b6a16e4344878711e22b340a48a8f002a1cfc38b45b98f3630cc087858b22a21e1c879903288831cfc3664407883a18f21cbc72511e90d461cd8dd71cad0cee375863a86632b242c38459066e19f407e857b0a2a3fc2161c005066108de2e287e684631cac6b1421f81a624c20ffcc4b0fc900262df8008812f115424d407b8f36025c2ba807b001e37c42a085bf03fe057453e88a5043e1a6444e8b5920a9087e3cd80970aea01ec0078df103fe29f43e386d50f721c84203877083ff1e6c04b857500f6003c19d4097812e087c280815d03fe229444e807b046e416c6a885f1116a173c3d1816317b5087e04b807b148a05740ff88a5113a08dc32e84410b7235442f882c2812f05740ff889d00f62914347815d03fe229444e8bef0b7201ec5228f09109a025c40e815d03fe1e6c452889d0f7a312c1d8818d194a2fc41af8ced0461025e03d8a4502ba07fc3cd88a5113a3c243c68a7d0daa18ac36e866b012e1ee45f787bd0e42213410f83b1072e3a8c1448ca50c2e324c28c800d18fa1dc43ba838505e20bac1f388d504fd025e0ae81ff0f36229444e862b1aa21b74335891700f62914784878d14fa1b542f385f11be2213400685cf035a37843d1861902c614641a887210eea0bcc635809715c10d46784865d0f7611bc41f8351023919ae0ae807b148a1a3a315c1ff114a22742dcc9c10dca243c0ae807b148a08dc347905b163629546058e9118120adc21e8e4b10d2378474e45818b0e011c50f8b6b036a33dc658801483ff11a4452815d00f6291411b8f0915ee07fc4e0890f0dca302c58d8e9114aa17c415b8e4b0fb63784429883f08060ce6193878283ff22940ae8af708d208dc53e87570dba1bcc48b81ff1d4603ec2e7815f0f4507fe6a88af703fe17c407d87ef0b9e21847c141ff97de2e9c30b41ab8b8a31420aeca7300f707fc3cd815d194a06ac390807b0aea27bc198c10f0b1507fe3cd815d194a29f40d5829702fe1c8411b8df10f721eec2fb83b9067106ae3cd807b0aea29f43e3879b14fa01ec2ba86810daa1dc428c81ff0b1622943cd807b0aea03940d541ff9b06229203dc8a50f3601ec39081ff02ba32940bf82370f721eec2f783b90587314c45a407b914a17243cd83311be207fc03d87a305860e3c245c3c3189d01ee0ff809300f61e6c0ae8ca514fa1b5404b835105e620743ba823f1b6e14dc2708cda86631e6c0ae8ca50bce16ec5f78d45043d07fe0ae81ff066208c20ffc1ff002a29f403d8acc83ff29f414b86d500f622943cd81ff1be20bac3ba84078a3203920ffc07b02ba07fc24584070462160453e859f852e19bc230890085871e6c0ae8ca509160bfc1d988a50ca60b0a2c0c79b02ba329424582ff07662294329809705873a9c16144838a660052203c79b194a229c5d541ff8daa29f403d829703fe0f0400a8acd046220a444e85330906202a0ffc6d514fa01ec14b815d066208c40ff83871f6631f429a8db709c216c2198c79b194a0d344528237114e2cfc5f68bef0146029c5f088b50fca13fc4e08ca90de6368a0ffc2971b160364566824e80f707fc3cd815d194a29f43428097073208dc03d817f0c9222d42f788a480f71e6c0ae8ca514fa1a1404b807b073208dc00a84ed0b7218aa0ffc79b02ba329453e8685012e0e6411b87b90f7a0eec0ff86e50dba1cd4324830883ff1e6c0ae8ca514fa1a1404b807b0f7a0eec3dc83990ca61d5c46f891703fe00542768af283ff0cc43cd815d194a29f43428bab091607fc3c6814b150e4242198c58100f60cc400a817f0f3637c453e8683113a08dc05187b9080e22d427a84ff0e6a2e8c4e04407809e17143d181590b3e167420384fb0d5e129c46f8d268b0301ec198801502fe1e6c6f88a7d0d0a) (q (ReplayFast.packedGroup 6 0x242c012891300c623cc521823684731e244914025813e0284012806311e60a8c11c88ee85470bcc1b48f26804b009448d415b811601ba04dc09b120608d4485409b80c623cc1ae811d013602740ad8923089623ec54a8f130545056e0ad890a8547037452f415b813a028411c88ef02b6185a11cc11d013602746c24237920608d62f58be082cb108423c411d92160d5c477834d11ee04744918be102b701d4039807100a6013c05080510bc617ac48180ff19ee1e242c18587061210e45d188fe823b0d3447b835711de242c1a391190bd6240c78985c9173e23ea031c165123e0d540b2891f00c623bc069811c80c701c4039805100ea013c029815b19fa027c04d8237124608e410188f706be018c4818f13000223ea031c0630f7a17ac485406380e201cc0288075009e014c0ad8cfd013e026c11c80630cb6080c47b81f907621edc7fd88af1205018e0318b3f1215018e038807300a201d4027805302b633f43dd83b1013e026c11c820311ee07e44818ffb11de01c4039805100ea013c029815b19fa027c04d8239040623dc0fc809d00c6046a10bc5e72205059610b81651236386c038807300a201d4027805302b6248467e416580e201cc0288075009e014c0ad87870612003c48385410b7e2d6447f8ff715f623ba0adc05100ea014c039804f00e205942ef8235123e0d541bd89231752243c22588fb00a201d40298073009e01c40b285df0546246c33c809f013608e40fc86751e9e233421c8721052e1ee42f1815b11fe114c22c83d5120617cc48342a3813e028436c8766846f014403a805300e6013c038878905b60c2211ac307042f1e14491411d813602741ac811c83ef01ec3cf41f3870a09e46038fa501b2052c255801509ce31ca0b2c37b1246027c03a807300e2014c02780a100a207cc48d81651c3a0c220b2c1f3123605943c3891f03ee07e411b867083ef027c04d8f6a83e707cc1bd81650e7e0a8c11a81f7121e1bec3288f4f19a60b2c36589e103a213642178f7d0eea085c178827c88131fc431f423583e6059403a807300e2014c0278051046a1cfc37d865119a627842178c7c85470144029807100e601d40278423046b0c240fbc1f703f2078c04f809b046907de0b28e3483e708bc03a807300e2014c0278051118a102418481f303ee073415184910882246a248c37b1246059404f80a10dce19c4390876088471bec220440983aa10243c3891e86f70dec6ae440986aa35921bdc37b06fb1e1448f437b86aa0b6e3178dfe850f1cfc37e86cd0d961dcc3b88701057e140c26b801514b201bc3da816f1426108a0b2c07500e601c4029804f00a2059418482871e7e247a162cd4d11fd0a1e34086870f0a246c47f89230dce108469242378e42380a0e4c1071fa505960b28679123619ec48f809f01360d5411c81f91d16380a0b2c67d11fe10e40adc09b014211da0aacde705b502ee4d88c45134501de08c81810239000e1b587c705e61a6c52d825b039a0b12000c269103a0004473816508960e5475787a30522135403b80bb1a9606fc00181e31dae1acc0b28eaf072a1e8c26a829108962c4c17c886280073abc1ca87a309aa0594148844b0fce09a447382f90812153400187828177059475783950f461354148844b050e000403b87d91066044417c83b3121a10241ad823680ef09a42e789ba80030a1c0b281d5103a09a41ca82f91d5e1e8c36a829109aa124400085cf0b8a056c0aa890d06f6371c1a38029076206fc179882911a626943798ced04b62c244cb803d130e13dc4d981e70ca2206420988651dfd000675783950f4613540b2829108960be43ec87e70fd6202440b8825000a08bc2048783000207240018007037e0de41be83b70275000e0b28eaf05220e543d184d508961fac41287e7102e1f6440482f903ce2cbc88f80bb027601f40c488448003000403b800311a6079c5278b2f186113de1488b2f0c66447c3c188250a9615243eb4287903a09a41ca82f9050e275c75f893a850f13dc1348287000a0e543d18eaf0daa05940ea86f30c6e194420985528c6f0a1c1ca87a31d5e059481986370aa717245238932850f09a468242379f1e1e0a0e4c1651d5e0a441ca87a309aa112c2a6823682cb0be41ca831f103a112c75787a309aa05940e4862f0aa60a1c3ec8ed710121e0c359837906fa06240578efd02750a1e17c8395063e1e8c0b28eaf17b20a1c6e1837d031202bc2df80f90276201c418884d07661caa426c2f9072a0c7c3d181651d5e0a1c1be80af1b8606242df813b100a03e42e486e509222f642258355005220a449985c907621e6c4db88d307f2370488b8f9b1b0e40b2414c34d12c11cae486835a8aa70be41ca831f0aa61e8a0e4c2f9072a0c7c3d1855305f21e0c757807b0d560e5418f87a302ca13542488bd9103a09a4225872b138a235c76b835521d20a1c6e1802907f20df44df80af0c4e18943ea87d71012209477e81c88e570e543d181651d5e135422582f91ca239343ec87eb1012209488f85bf0e55124640e849090471e6c8a887a2903b36e475786e71bb20e5462087a3103a2434426815b1b8e20a40df8ef11045213675786e7072a1e8c26a8dd91882112c17c87d90fd610244048819104a1e0c0f38829017606fc892472b9baa0e543d18eaf05f2154c06687830276) (ReplayFast.packedGroup 6 0xdbc2c488bf05ee071445d8349066507163448bba83671e140d987c711c506ce475878711ae1b9c58388d2831700bc594414986c62b3a08ec8b706ae036e016802f1c3d032e01280cb006600c43328a991e12235c3be878911d6375446985c9160e1e8c2ac82931dd1032e01880331e0d02863c488ea813700945ae80eb052a1ef405183291c25018e13d8273028e04f4258806e80a71bf43c287c5013e014c04d80630f6a16d405080cb09b6343c36589bb0a821c843a08b390bce036c4608387026a38aa06dc97f0f82047487840a18f8a1bf404f80530136018c3da80db0d961b4459c8149141a0284245829910fe1d3c56f41498f8a1bf43c2809f00a6026c03180db0d962ce439087b51a1e062c2a085b500de26ec0b785e7023a25ac3e083b107660e1c4bf411d97ce2bec49e40db80a61e1437e87c5013e026c03187b50b6a127c06d8d0f0a8226ec086c5e70b35036e3e286fd013e014c04d80630f6a28342ec829b0b7202842d182f1002a2b742458adf10fd014e3e286fd00a61cfc36580db0f6a136c0868c73141a14dc714410d8dfa1cfc36587c501b61ed426d878500a6088c4aa86cd1322027c7be86770e3a0744163893d044a2f9c6d784b70a0615a47148fbd0ccd036e029873f0dfa1b2c111804d0f0a25543668991013e1f141d28a5907560eb433384b1095a135c3bb867705d60f7c1f0871d08c609f400a893d0aaa03f4094409f8f363eaa04dc7850f8a1bf404d87b5013e00342eb8b251419027e3c286fd0f8a026c3da8d0f0a82027a050c7c50f0a00346d48a0c813f16d4339409b8f0a0e944bf8a590136343c2a089f31399018e3c28789138a018c3c28a590136343c2a083a5198625fa04dc5d70505022e34e8f3c80a71f1402940638f8a1e1430d861d139a274c029c683050d013e27886890f0e1e1415e80630136071404f804f0f22022c390866f0ce210e42298215023a052406d810d1a2e32dc0d9806d01421b5402941b39efa2372086c10f220a20b4086874f0b5e12cc2f0414981361a2427881c5009e1e443c38785057a018c04f808b0e4219bc2298671042a047403580690e3e028208ec1b51d0e233a027c2bd00c61a24027811d0cdd013e344836b0f32026c61482bd00c6121c027811d8e42022a027c09b0872018c3c2809f0d1213c40e282bd06d61e1c3388215009e096c17680a10daa286c38f84dd19b6345c65b805398ca014c3638b15142102863448671042a026c22980630f0a13c40e28093057a1b341648667021e051c60d8387071e1e8c632409f81360dac344873f146a1f1c66982f309021de204dc68901361cfc3e38cd305e6027646c85050ef1026e03187850f0e026c81a904f196e4124373810f1d5e162a04dc785057a018c344808b0e4219bc21c87bd0f0e026c2c582691911026e0878d17183615ac0ec408b9906043c2c5807593de01c689987b880c70dac3c2878709e21a2407b806305ea16243e389e7049a118400a80fd036a15f409885e306561ee460d87210ce2090c2c7838f10861e8c6f5855880c71a2407b82bd0f0a1e1c278804b00c6117c2308015000601d4087860100e2022c3908671042a44142d985af105a12cc549408b8f0a162c48c8a370b161e1c0a489ef22222f5c4ad40718f0e1a2407b804b0006018c23084f1002a0af403a86010f0a043c2c5845f0256040c2d782150b6a3dd43908b9f00e101d63c287871836210c010407384b2096c10a8f9c80c71a2407b8785057a1e1c2788a2919a619bc3908749002a15b429d806300e6022c03a8ab48117317c856838680e7162c039839500e101d660d85db20363ecc42186c50d92357c275407398fe01c664487ba80c7299c300812b14ba040a029c95d125212144af4051a2662a32027c88f0aee1b32012c90b046e013c491806311e6009448f805112361a6c01187c705ea16143c3804b000501460128e21123d013e1be8025804a07e408e809b11ee0b6c03188f3013e246c01281f9023a0144029807100e601d4027809d0612022c2ef8b1b12261a1410a821905e6028430e809b11ee1e340d989230f8a0e941f683691fbe2ca448180dd159a0e142fe8015053209fa0d9c02500c623cc0fc805100a601c40398075009e0274184808b0bbe2c6c48982150432027c48d80a100f62c340d987210e8a0a5c3dc8a27029a178c24f859705c2241a0d9c05100a601c40398075009e02741848b0d0b6a018c4798685004a085410c8b91120e242c11a89031b162a3c45140a1804a07e404d88f7023a0282045c11d004a07e404d88f70142047401281f9013623dc16d805100a601c40398075009e0274184802503f2022c67e8f7f0e42026c6578b790459022e04f891b004a07e404d88f7023a022c050cb8311f5022e03188f30d0a0bcc2658cd30e7e009410a821907a23ecc037890b046a240c6c58fcd01160f0c0d981030de1027e028805300e201cc03a804f013a0c2404f80a11c061d9c36a86d70dce245c49182391226047404d88f7004a07e45c188fb074a1c84365849f060e0b143db8387026a07cc48385410b410b1608e809b11ee00940fc82c4860f00940fc809b11ee047416dc3b1058b0bdc197423980a2014c038807300ea013c04e83091a42009204ec09d121500964858025121e0276050809d0c32172411c4025858a)))) (q (q (ReplayFast.packedGroup 6 0x9ac4c989a30c862d9445789cf08723c920f0c787138e264c4ab826b05ea15046f589d91bde18f420b81e10c421bcc2ae42af80060af44e782c304d6000c4c989bd1cea2d9428889a283171e1c4e382af13aa45840c542af80060af4001836504d60bd44c989cf212e0abc4d182c30b1203fc67b85e30ec10b0e3c3884504d7000c0acc2c3057a003a001c159021e162c001800482b30db44308589209e268c3c389c71326000c05d8b650872273c418868122c2334c0ac400393261e1c135804b1096000c418c83113b1212e425884d8f0e218a425c26b127e1e1c6f5884a84d70db44c985891346413c1358b65139d09ae1b685890f0e37ac866804f0f0e09ac60d855886db25b43c3886506da255c02782f710990db6432886106da2934434810f13b220c44c94869845e282a432c96d001e0bd42a08787138e3a944e748618f0e37ac49f88611097034c425486192da24fc3c389c71072255c4308863809e09aa430c787108b24fc0698deb108921361358875145e0bd2425c00f108b28e417a484389aa07620fec4f5050607f241fc9cf1a462dd2294c52900b6219a419ca7119ed20c64de8c1b1cea2dc2410c2c7177d0a7614e83ee901f20844078cb69053013c0024821996e043c007804f1415205e41082988de7033406a86f2901f1e1c507409d85e61a1404e866e8c0b261c30289b4900f3a8c19247fb88ca144c36547f986aa2f123f7c3691a6d1a6e116824b0e861b3227fc7ff050d04c60c9819b02611026519898485eb0bd44d243d986c22a541df84091fc90dae396829885eb1e3468783d912be1e1c4d38c1b05ea265468b8cb7162a2dbc3dc84ff12490bd61ec895f06d625243c389a705ee078c1a4869b05ea26a4373c61b01910bd63e3836b0f0e1a0417a8b188d3726c460d8787134e2e5c4d643d986d625243c389a70d361e144d8851112621c744c283610b0a28d44d68ee507b11a6e4ca836b000a418c2c5436b8f1a343c60d836a872b1f84143436b8f0a26c43f7838f072a162c1b589b10f0e269c3cf81f70daa1b9c4d6869b05e61f1c79e83ed0fe70f0c59c47ef8f0a1e8c4d847e9881e1fa23f5c8c51af91fa622d915a8fcf0a1c40d820a8fcb296481c47db832a0cfa3ecca3f050d1f5602d884a894f1f5425347d790aa07623eac83b05311f4e56682971c820052052c0a5050b1c9c7ae87b8814b2d440528a5303220a64393846710ba1e843cf8167050a131c0f940a58e4e379c8a0408f814a023a3e8c7210db642da3e7c09506ba21ec55d47918f2200523ccc1df07362e2a3c8c3cb108d1dce4e9834d12cd1da636f8302811f023c4e947619e1e0cfa3add11306311d3e37286e303b11cae65c8955069225aa38fcd4f1b0e0bdc2d48d5b0c4e0afc5f680a3050d1c5e15f82868e130b244044701901e266a37fcf5f137d1bce14d81d88de30a0c0ec46c585aa1b0e7d983ec805b00b448a409b805a026a012c0250ff51ade0128ed68d6700b401287168d3300946684027804a00b40134689804a00b434c467b805a00943ad441b805a009420d4009805a009400441cb804a072a339c02d004a39da118c02d004a08c20ffc02d004a07fa21bc02d004a10da19ac0250669196e012802d0e1118de0168025107d03ee012802d01f502260168025011118ce0128b8e8bbf00b40128f448bb700b444345c5804a00b46cd40f5805a009407a42ab804a00b4155423d805a009411e45b9805a00947374303804a0c0a2d1c02515d516860128e7e8b2f00b466b456d804a1f42021c0250085154e012886a8a9b00b43b44501804a00b43fc44f7804a00b47fe44f1804a00b479d44d7805a3a2226ac02d004a2cea258c02d004a347a255c0251f4d124601680251a61122e0168f96890f00940168f28890b00b401289f4890300b44584463804a21a2225c025120911060128e4a885f00b40128d46883300b468a43df805a34221eac0251a31071e01681c684bf0094016825e86fb00b40128d5286f700940168d5886df00b40128dc086c700940168cde865700b40128da2864b00b447c4307805a009420c42e1805a32aa16dc02d004a331a164c02d0fa90b1601687ce857f00b43e9429b805a27f214cc02d004a278a143c02d004a1fca141c025005a1fba126c02d004a1f6a121c02d004a1fa2041c02d004a020a11cc0250fb108de01287ea80b7009402d4235804a1f9a0f9c025140507660128b12838b009447e41b3804a00b43f2418f804a285a0c5cd2902b3271c43a8deb0c79047608e9185177d0476369850d0c0e29dc048801f0449030e34580c281b72a0437f40b987820e2205ac025005a0bfc4f78bab07662ebc7538ee30a02331c04180b9016a20943c18bf506fe0a1435b40cb857e063a053c02d01461b0a050c37906fe05646da40338a8216dc2ad402f9d7a0c9476c402d805e239c016811c80630d740b8402d8196236c01888bb11960574463802d11ae0da40b880a0805b00b40198d7e814322fc05080a680231a1410d80110c9a2e5414b40a1805e0d344734031919600bc4738355006222fc70280db116e3c544618001014100c6018818a82bb1a2c22c858713cd00be46580cb11b63bac017804b118e1e1c0d980030f0a013c47188eb02ba029459e88d2836722ec3c3802f116e0d4c702402f8196236c0d98031005e) (q (ReplayFast.packedGroup 6 0x2c9c35c875f086202fc0f68d9e80ef0d7c347404f9262087c2ad854300ee15846ea804e86cf396431180ef158a3a4460581910c6d0d06159834082b70e14603815b0d950d9603186ca82b70e1c031c27904e6018c00a84ad1b7a056a1b0cb6307bd0d0635d86bd0c52131c27c87d709490cd61e0865686433d74280430d97fe40aa185c2f5135e0d5c498834d12be0d1c1858f1306190c7615b8662861b00044b9430b8f36306c4ca87a306262d32164c2c910210c1e1858317186600044b98dd50f3e353c183855b0ac23a6c2a184d31e2a08d4498884900ee1092172c95f05ca00044b987c318fe1e741838f15043e3d0418e43079baa265468b90091bb62d3411a830d0f060ff431382be85cb0e6c63f40cf93520bdc3fb82f5135e0bdc75387071baa0b9410383210532033c6a7830686432bdc4d242e585ea26bc17b8ea70e0e3754594864705060a6412181d9019e20046ed879f1a9e134c5e980f0805b107431a802d0f050b0e5248ddb0de104a61b480d7025108ae33e8459020e0414214822b08210ac60f5867f1c9d0abe39f877484d31ca46a2863684630ef431b88411b4a204c0d740a78e52029a116c61b15320b943f3400f81960e22001c00f000506f62a08a3c819f17440f9407785ea26bc069822d134e0d5c3be87810a86151443e80cf063a0e6c03b89ad04d2107c0de85c50d2225220dec1d50826107c328823500b61b5437d82bf10be26ac0df86bb0d7e13ec6cf407781a60bd44d783570f020c740ea887d0736033c2a285430efa08b44d38c0504d217140f98235082615444a482bf0f3e06f436a86510cfe26a4330865f08da01dc118426981a61e6c60d8560845b10842ae8bdb0ba619ea0f0c6ef14f21e820d1c3591a5d063e0f185cb066a155c32d418985ee38fa0bac0831055056625085bd0b3504b61b48c78801b00340c481750b6a42dc3e28721197e04b417983690eee0fd428c81a90c3104b685b8785001a1c840ba812d0b6a1e146d38cbf22fa0d543c4905b03c605643a687930f7e1aca0c4c175216e1c8452c83a509c211cc84482f30009003685b87850f8a1c840c48731031e1ed452c81a305e63cf43bb800d0a3226ac65f81e10bce3faa0c7c1890e6242dc54481b703c1062685b87c50312063c8be41a3a16e1f140d14189a16e1e146d382f306d21ad452c87130311078685b8785197e1f1439081e122fa0bcc1b480870d6a0ec452c8c3d001a29a44d541e1a16e1f14117818f831e068e38987b5074a0014239418f8f8a29643da86d50e1a416c5228e94831342dc3e2878d0e421ed41d28473000a0be479e8691001a291462b878282eb42dc3868a8920b6176465f81590e6206240ba8936831342dc5448cbf0bb21c3482d81590e62315c76f4175a16e2a2465f85d90e1a416c0ac87311352179c0ba854f031211cc53d827683131f145d5896506be298c00241599392121c4d5412d8f8a00345558a0c80571734015410f8a96063a07bc0d3127102f615f8858803b007407440bb835204b2027c7d50849003e007832301761724134858b021e0bd42a085e70f7a013c3dc407b8bce1ef40518af70b3a062431b404f8146166c2ce818909f618da007c787001d008e05781570271003e011800f05ea013c05d85e70f721c842a085c91ec21eb45e7905a809f02ec00782f50046172403d87c70d021e7c0fb86d5009e1cfc71a8771034636dc11281d10d9d01ee2f387b9014618ac2e487a30f3e0a4c396844f180a258c6258c530611003e087858b001e20a450740238f0e02ec011800f05ea15042e4807b1c5a02ec011807b001e0bd42a085c9017a2bec49b40bd8176008c03d80bb0046003c17a85410b923a94351407b9fee003c17a85e70f0e01ec1588b7f0dfd01ee3cd85410b922bec44040238d0e03dc3438023101e01ec2358a0b021e3d2422b84530f72404c390867114ee09e4112407b8f0e1a1c01180bb0b9200142c5810f017a10e422b845302b21b5403d888d1c6a1cfc11281d114ed056658a86c6817b334c0fb4023817617243c38023009e07da011c0230176078408782f50bce15043c3879b0b9202f410e849905ee1c7c75089be817b02ec0f0810f05ea179c34f85c905e61f1c5698eac804702f42c280bb03c2043c17a85e70f0e1a7c23487b90f7a1c841d881592026008c5bc8a37045a1c9c2278d6a8047161401141598046440a05ec5850d3e02f205dc787055e1e6c4f480bb05ea0abc4dc8f5f136502ee05d8eeb021e203c0ac8876855f0abc17a80bb1fee0af650c8efa817702ec17a82af821e0786134858a8177261c2a085bf16b2363a001c78501760abc0018787138e3fdc3e3893f1dd6034c4d1904f057a255c8b083531cd625b418e877f05f2260408781e0857b000c15780bb1dd6413c4d18ff7127e0af4735896c855f003c60d82f50a8202ec0018afb1fee24fa05dc003017626f4775800f0a3d078617a854119860c844c0838f07b102ee05d810f20d6213400740bb9346276400182f50c86078434f8e7b139e02ec135c4391e91078632182f513461e1c4e3895703c2348c41f896d06c214243b041e18006268c86686430ad610e43438b2d0c861ee20c5c147070d013605182988007000c16183670f0e271c157804d22c207840c5858901fe33b44ef8cf70682065c6df418b8316) (ReplayFast.packedGroup 6 0x1cb421289ad05e61a142658d8b1f66051a08bc5e30c06181c2768117134e047606789a905ea036c4d889af134a1ef43dc82bb0002394462c8c5312e608dc0f988830532312c4af889b1e2a25244988ba907b21cf208bc6070a2a180c06789a908c213b404a80db0bc626c418589a51f622ff48408a01130a26b40fc867f156e2dc43de87b9129205840c185cd0576078437840db81b6045c04a8c84822f1e2406789a901b6269c08e89ad0f8a056c4d5861d022e181c14b818f1292078c74a86d5101610220c7c2f30d0a31da08bc7c501b6045c0d2819903920bcc34983f3074a0d744b981699756257a0adc11d135a1f1406789a901b6063c4ca873f0dfa343473c809d0a1a0014484897307860e940ad411d934e033c4d480db031e26543ab8193129213a41d28e0f1356087c30384610a2a143484088ed0d9604744f883bf112605a43d383f0843f064c0e4c0db09d20e9462f41938eae033c4d480db031e265408b82f5135e087c390866b0412257c17b834d175625cc1d28193180e091404981990392051a122c0cf13521d5c4d282f50c0e3f340618871210226147ab824518422ada10fc1170f71072622f86771b16091c88e418f81b6158c301412587622fda06dc1250646036c4ca8117134a063c3c082f914fe028c1568a490c6d063e09280db132a045c0c789ad16a226ac0e483a5077e224c1c28c0700c62e0417a89af031e26b406789a9024a045c06d89950392226c4a48b5113560efc1d2838504f2224c36a870313e2269c09e87f91d2a00546d5877d09da071c05182ad0531072606789a9134a13a43dc8a7f04361c841d88677174222520c7c0cf1352036c4ca8117115e10e40c789ab13fe1ee430e872117fa269a0c7c125019e26a41fc873f0dfa39e40028b490d9a25cc0318892824b04944af417185c21a6430b412581b626545f681171a2e1e2404d89a681b7045c17a89af08c604944af8bab12e6036c4d587b90e0e1cd4201412585ea26bc08b879b134a04944a4800512e63c540b887570f12087c4d387f90f020bf47a084ef031d05c606789a905ea045c092800512e63c544498bff077e24441d289ad01962d441f889ab180e018c3d385fd03921b2a092c0cf13520d746b3821b02e226144d387bd088e2c8c025812519ed045e2f18cb7022e118e06789a905ea26bc1a6835506ae257c4a48931043603fc7fd8fd50b05111e06789a9134a08241ae821b1356403c4d6866b1a0d11165c980a0822f32dc4d285ef0be2045c4d584039a36033c4d489a50c3a100c222894912be0bdc7538783053210640ee88971466087c0ae8984888b033c4d489a50c3a100c4a4889b1ace25cc4c28d350cf6330a201c61d03c61efc31e87c30f261d3475585b8822f32dc06789a90806045c4af897304120012201c2f7019e26a435585e3134a036c2f88973000a0ecc4f78b830f9a3a9c39081f9087211642789003130a2ee44d3420984362a0443d8bf6822f033c4d489a5196a178c17a89af01b6257c44d8f15129224c41aa87890bfa087c4d380dd022e1fe45af860d0ac9036e1d280cf13520bd44d782f7069a064c06d846108be051a06dc34d0b06037459481f90cee300c06d4147980e0e1c1c2814704f224220c9c3b1066a2a040fc832e819f0bd44d789a5019e26c4201819307620efc19a895f09da0bdc1a6832f040e082453d85f109563aac1be8fa31a35064e22289ad019e26c40c98b7f135a346c2f18727134a0bd44d78027153a261421c857b0b06161c06e8931043e0d5c08b860d0c1e3d0474d875c888b033c4d8819308060e943e284450bc61e241c38385134e097430d84470dfa301c3da806302de1b2c31f87211ae2160a223c9a50bde26ac39887bb09921b0452a9069056e1004252883b08c511160c980cf1362100c3e283a5181626ac37e8789180e1ed44d38387070a05bc031863f0d961c8459c8a9b18be2ac20c9c19305ea26bc2018cb7132a0ec41df833512be13b417b834d115e11142d04193819e26c420184a1132a0e940c98387070a111c6038b3900c639e2223c9a522ce26aa0c9c0cf1362100c1d2838702fe033c4d88403094232dc3e28995074a064c1f883ef05e60d1c3c48949115e269c0f18445088e186c15580c8894312b44d644998cbe198c3128448880712844d384030842269417a89af0c3625cc51981e503ba11d43ee87df07be0f542ac44758c3628cc0f1842108ea01041ab8e5d163a19ea23ac61b146607740f28af5084211e423a84cf087a13dc37985cb0cf61572013c4210c36149c5198c3903c607940ee802708f202241ea9004880712844d3861b12e60be42018d170f05100e4d284991356261425089a70c3625cc06789b10ac600146618ea918922bdc2018543049a26b442987c50dfa11245a9808a88072dfc7548c4915ee100c54e44ad996e2dfa24cc9a512e60be424c44a1819e336224cc7310c461e0c32e8c0b1d52312457b84038fb2100a235c2b70c6d114e2e683250c31044e08986ca860f2cd407442e5814609a2067c9a506161724329879f0f460e6c06782e5060e257a172c30b0ca6033c172444f8a4a3712218c3b9152102b605682c4884b26ac26a87b886830aec1a043d99ca2078c0ec80c709ae40421b6c3b11f3507b63938eb308862af433186270fcd02fe5188e0f0dae))) (q (ReplayFast.packedGroup 6 0xcd41fbc14b070d0de613185ad0b5601bc17883a50f8a07540f182e30812061c09b85ff18da2b7414b42b587be1572131c7c5199509860c387471c8104de3e283a50bfe3eec3da874513b903e631783d90bba128437086df0c3a100c17c80f90bc613a42f385f10bde0ad430183d9026e0de43008393108504de1b983d904c2098c14c81f302a60e4c2318135026e16bc28580250b560fdc03784bf0d4e140c6f946038766180c1c442b589d20f6415c8e9107660e2415a80048c030dfc3608135093e142a137c2db0af503e61ec862f0942177417c80f904dd061e2d0859d002903e630086e10dbe100c07c860d0e6a1cdc30382dd0a7e3aac5ae81f306c60a640c3837e8c0f181c3de460d8c0218343e086078806180c2a085b70c0e188668582d68c070ec415a840919de0b5c38e82e10d061f4c2d0810709a903e6300860306ea03e4306c2dd0a7e37ea07cc3b1056a10240f18cef01f20b5a303cd7916b20b82301c6b10f8118065d583888bff1f14262426f87b20ae42ff826f071117fe31784a107b218742ee80030572330c37086df0a7e0b7430083df03b2180c2ff84088c07078c6c946018bfe372420445ff8f820ad61ae82f30f8a0ec415a83f300d63e6c19f8107037103462e580d08bfb037407f8d6d05b917761ec83650dae09922ecc3d90db20d92102c449109e214c16282050499175e07582c48ba70d5c2ab8001127d174629f85eb169a292415680a307aa0a62055c221015517163af84cf0ec90b7e2fd87a517e105560aa82de8b7f117c3f44593877e164a10fc851043d029636c80a48abf12bc2af45958b2a177200dc595003505462ca8150897b165425e45b18b2a180a026c5b1009916be2d7804c8b67441402640d981b201320a1c143009912d625a804c8b5b176402645a78b4e013209fc13f009916962d2804c828b0514026414b829601322d5c5d700991686300804c897312e4026459d8bfe013225dc4bb009912ce259804c89a3007c22f8c168837134420d4399869a0e622c9c35f18b500e6345803884ef0dcc887417b82f609da2c8c9fb05e905662a0815886b30d64570458d80da1f922c0c69d0b01157e36d855e83df1a5c0f7423f8d1608fa1e2c3c51ccd01de43d80768b171a2c3b745898e8a202a14fc54f053d161634b8f2c8aeb19f445945718cfe193213dc69d143d018e13d80628ad72e6c16e45579566051a2a8cbdd05c114ae8748264805300a4204451f96e22adc2e785cd1bb2028c751832a8a2316ac026450d8b5a0132285c5b3009913fe2218de91b5a1ce439d84fe8a130f2c19f44658b06141456f846489f71e9c83a420f92da46343cf40e981d2083a001c0031b4d13e6001877289db000c39544e9800640ea26ac0030bf900960018024898f000c64e44ad800633d2060c003018112960018b6c8943000c2ba4463800642a2225c00321a1111e0019072884b000c2c6440980062552201c00313750fe6001859087b3000c4e9437180060dc21c4c00312d50d9600189d68693000c3e4430b80061e2a17ac00313b50b86001899085bb000c4d042db8006164a16bc00312790ae600189cc853b000c350426580062712124c0030d51091e12a8369009509163e58004846f2c2c54f850a84671fac328421f86ca1b32107c0d71059082e126888483e30a741f94017802e263a0f0c5b71d9507261a482f716523b6c0c481fb0e2d06660ff8b3e8327205c132418f904240041c44169812602443c841478b1625fa08ec1e31d2a1fe418c81630c65045e22582fd2051002e10581c300162c7a06dcbef198a0762067cf81186d02d654282ff016a001c16d407f88aa0052027c2fd057d013606d89b1009e26ac18580cf1352045c0008973009a26b403f873701460e643dd8cb712be0ec444d89491752269c33c87d315ce041c5f9814c80ff269406d89b10616033c4d4804f18a626ac015851b00b6219c11b882b046a206c02689ad03e600044b982dd023a05fc03f85f118963a8c3de895f0c2e063444d852b12922ea410789a708de19e42b887d3132904760ad85ef0531013e06d8c1b009e033c4d480db13620c2c0008973009a26b439f89a518a61ca43cf87a31a8a1b54149838f0d961b340f9827b0532018c7f2839912bd013e06789a901b626c402689ad0e7e269426085cd18b21e7c4d386d50cf20922026c0db136226946f180cf1352013465b89a50be2036c4d882f5135e376475b8c53000225cc0f982991ec6257c44d8f15129224c467183d90c16013a026c0db134a013460d8728809b036c4d880a31bb22694629804d05c207cc2e68610809b269475b804c822f047408b81a50bc6033c4d48603028e25cc00286f502d1051e30180db023a045c0bf85e31362033c4d489a5028e26b46298dd90f72028c75b872105320cdc0f989850b9a2dc20a3c60301b6045c0bf85e3136226940a389ab02b706cc3dc4147823a033c4d48679022e06940cf86fb22d21cfc68686cb05ae088c0f88650823b045c0d2817f0126178c17a80db13620c2c06789a9134a26bc4d3800112e6056c5d481e31356180c62c87bd0572394462987b9023a08dc390872d1056210416e83bd04662e2c0fc838f1fd2051a0adc94901b626c40008973134e045c0d2817f0126178c06789a9134a31643018e5118a61ee408e81d90e42) (q (ReplayFast.packedGroup 6 0x30e42e5831503ba0ad431942c7a226161c28c8aad0af50966889858709da011c1a3869703de38ec0548439002a0b9c560825884b70e2488991330ad601c40da81cd147625842768b4309f22dfc16340718712073451d805112ca1c9c038825b0712444c2768047068e161c05dcbc9119d00762aa801c80a30e2488984ed02ba02ec21c805081770e2488984ed02ba07344b0856b0d16011c1a384df017614cc6b6425b87120734889896109da011c1a3825b09361a2c0ae856b09be014405d8d6d087214ce24b80dd0826381c611449b8712444c4b084ed039a28ec2958047068e259410e8eb90e4e2a742d6843900e20ac62c38133184e01345788bc10929096e1c4911309da073451d8047068e1a5c04c825b056225945d2872705aa1d9428c85330ad6161c467849b01fa01fa299c961091610763c4896c85630e2488984ed039a28ec4b08047068e0574158856b017615d406b8129083a3a1c5a1801509f23f4c153c4b90d95096e1c4911312c213b40e68a3b008e0d1c36a825b05aa3a044b282b10712444c4b084ed039a011c0ae856b2266137c05d85751aee04a212dc34709da444c0238697013228ec1fa8ba506920574381856b168613e20e6c389222613b41538347039a1c34107c6d5041d07362c284f30d3a0a8c02382f304b607342cc87750f8a14cc29a896d1c9208fc03782cd036e0fac1d18b9f12b10a9e2768389222613cc1a3869d0546011c179825b039a3de47ce888f0aee0a9a279c2a30d3a0bcc1678ba50e8a08fa153c4f30546011c179869d04b607341538533047e0b344b683850a7300044ac45258d3a0bcc04a853311d22e92279c2a3008e0bcc34e825b039a1d5c3b18ad107ea022c166848f836a0a5a20ec96109da0d1c63485870ad644cc2db848e830b186c889856b0b0e13b402384691462353c5bf81850c32146427985250a72035418a85df00b618f43ac8853083a112454d45398ac2104c69d4185a2260d1c0d48185026603142ad85431a8a141e1028a9c891f0e2488984ed068e14fc5aa855b16ba22bc30980c501ba33e40d48c230aa110963e282f31e3a1c4c5448a5902590b1e061896483030514026412f9ca617ac2938ce9156e3acc5ae81810d3235d419240bb89da444c28c8bc10176024c29c853b09c2011c097819f0c0104be8898563058e037480c88ad0a1902ee5e085191476444c1a385630c0604bc283848f084a154429e84e1199e143461385eb01762ada247c12f0a0e14645e0860309da444c02382c7868e333c2f58b4f0c2e16d40d4891d0a1904be28c8bc10c0613b488983470ac614e429d80150c1201b4270804705ce0b1c7bc848f025e309c667850c858f13b400a82e7222614ec023853909c2158c3048f43178228ec1a3869704b20b3c16386cf09f214442f28b508c07158c06e834d22662d72300cccf009917f62a38e8501460ab47988d890fb10d561aa802889a313441ab8937127630b449945e987b217761b284e916a115c64e8881d12f5134616e8357125d128619a838687ef0fdc1ec419b83360d12207c385028d0fde60582b88543086c44a423387ee00520ffc3b9050507ae1a582d6838b00040a34199881e347207cc79b1f51027e2568b6e811b03e40cc81c501f2099433c83d9013e02340f5814703fe2b341198541048e0cd4127814b0b42098628585af09b60a82127c015049e0b2c250424789a20984573423384ca19e40ff8acd0daa100c7d586e50dc60cd42e4840b0ab2156c16b8413066208cc17081bb082a1bca0ffc2dd09d214fc3c186ad0f7107ae002808d81f202340ccc5d91f5504a60db8128811b03e413281c50cfe100c1ec81ff011a0b747d5876f03320e22046c3b111e219fc56686f5002a0e241d98147011a08540a6c14d108e117c0cd819f0b05023633f8a430cea117c04681eb029902361798247011907fe13288f10cfe3eac2d28acd03fe00541c485710436041c44a45a589d21ef20ffc40303fe1eea19fc1870b5d071607c82650f1207142d283d9057216242ee840305ea17a41c483bf06ba0cfc5ce87b1020e04140c38847002a12d40a2845b0a222edc20845e99d222bdc62583b9050637543a745dd81f20994201878905ea112e2e4844a8b4b0f640ab82b8838b10241ec82b9013e28f46058545080617bc2a185f1038a2c6a2c4c4e91815064e1598192880316b4200430799ee15f45e38306894303641c6409f813e0be40a3409f8942027c201835f077e17f419f44a185ee0e2209cc49f0a21027e04f82f505ae1e042058402813f027c07cc6d50c5e12842ee80f9028e04e43c087c5074a098c2da82f707120e0c1af8afb05ad0e0e1df83851f5a39cc1f68c1f070512fe2f184d4880316ac03741398c5e128407c814707b2177436a81390572055c200853f05ba12fc171c3b102431f141d2826312220e1c2d685ab111e052c2d2806f05c617a4178801501b20fb41f8845b037204842c145039d220ae225fc13905723a441ec44638f8a0bcc37b8754880337ec1ec4379853220ec30e8a21163e100452a4157981a100a09cc0f907b20de420185b70a82179c37086df0ab638ac0ab8239101215042cd8e2b0d5e02bc320813886f30f6430e837913fe0b721bcc62f0bba128407c814707b2187436a87c5074a0de42318a3305c1118e6aa8589052e) (ReplayFast.packedGroup 6 0xd2420182f506ca014403884ed068e05b41738015042a0a7c1f7821d0766051c1d18fb31cca137427c808f16a230242f181cc843b100c6fb87bd07b2178c2f3821d1cc905b620183f507e6153c15283b1066a1ef41d785e30bce05b42d7421d827e16ba10ac6d5041f0cd4102ceaf028d07de07e81658b0e233a038c07100a213b41a3816500e60d2c16b81f705c21e2434b80470b0a0d24102871b0bd2138c2738e26840b39940db82050f7a2eac1d8814707460fba102c5e309d2179c2c384b918d205e428841f780e601c40b286d5068e07dc732870305ea0d243cf85b50b7612e40c0804d217e1fc20fbc16500e201cc1b284f9011e1e2417a834917d20ae45a884ed0cfe059460483470bc623943dd81cd87620a7c28841bb897214420bac3ad025901c6388870f0df601c20b2c40300e70d34028407189f213b434882f300a20d341a3834b05ae06dc03885a5159a140a038c3b107660fac7d9814680a313b4038807312d21a44179805102ca25b44b0817503761c843ba81f712ca0734480853702fe132c0d984f883ef01440ba84ed00e201cc4b4869105e606ec39087751b6e1cc436584f8839b05d4276807100e625a434882f303761c840fb41bb82ca13b40398969068e073458881ba83ef1dd4282855e839b1eec1c49113036a01442a8896102ca25b41ab81cd002a0aa40008c53068608c20e6c96109da01c403989690d2207344b28acd167e15aa0e6c17500a215441c4896102ca25b4039896906ae30240008c530f72064411882b7163613e43a082a683770bcc1f5838f12da46343d1417582ca083a039c07107120d5c028855100e6258420e8171954a149c28f8c531bb21eec2f8872f08a60caa0b2c78900e101ce038878900a215441c4835709da08bc4b689610a4e03ec28f4071871201cc51d807100a21544295835709da08bc1a3896102ca05861d8816082cb0e24028855100e628ec4b085270a560d5c276822f154a1ef42f8842108f21eec020872f0729058629380fb16e22adc0d4816103060fac16a87670eca1bac374872f02e103ee2f885ef0f6e1d948918de702ea0552039c38922260d1c03884ed05e6059435a896d01f6463403940fb87120d5c889834700e213b4179896102ca1ad44b681af036a06dc07d8b39039a07da0d7c5e70b76029a07dc52b071201442a89113068e01c427682f312c2059435a896d040a0d5c6298c591ca207cc40681af1b4a06ec07d8a7a840b1b5462e87a109f20c4469441cd8712444c1a3807109da0bcc4b081650d6a25b42dd852b18b2394462981d9103e00043908b390f761ee427c8ca503220d041de41bb8a560e24028855122260d1c03884ed05e625840b286b512da00044ac835718a6316472881f3101a06bc6d281d9103e03ec30b87bd014614641de8775031a1a144b28c0b17e213e42b5838504e609e40378187032f12cc28840fb8bc617c428880fb044625920b2c52b071201442a89113068e01c427682f312c216d403981a9036a369430986190be214640b28ad112da39443cf8c5303ee1b5407d8b39158e25920b2c389222606dc2da84ed05e60ec41ee816515122984844416592da2e643dd40738a560e241a3807109da0bcc4b0835707d60fd41d887c512da29fc54287290f76000462c8e510f3e314c0fb856b06561c844ac86d501f60aa442883c312ca3f34342866e80e314ac276807300e225a43428961032e0e944ac838900a215444b28af718923aa414187dd08e901c6039838f00a215441c4852b06ae13b41178757053a194c4b0852700e20e94585895902ca158c75b8c491c020a0c14387dd147e010423c847707fa11320b2c959071201442a8896106ae44cc55b8ce91d6e3124700832480e70e24295807302ca28ec4b280510aa20e24013896082cb14ac02885510712444c276834705e606ec21283ab0a323de401e8164837725840cbc96d071e2cbc27c80010f461e844ac85b50b761b547d984b3009a052c1c08b390d9d01ce2958389222613b41a38073032e06d40db83e507a60f844b081bb052e131461e8a8902e5065e039852b0712444c2768961032e06ec04383b109da0bcc1c78051039a323c52c86d50f4225b20e6c4ed05e6298461e41bb80a215441c4803d14ae28ea0cbc389071e065c51d87ab00e1065e1f1838f0f8a25b40008b2f12b213e42658fb280e70e3c295838909da0d1c664807305aa0bcc1768a3b00e20e9458581970376085412b81d500a2154420b831f01aa03346a0829b0c65065e295838f071228ec03883a5075a01442a8827d12c2149c3b3900b0eca1c847c94071955225b2028c389222613b41a3804700e2065c4b2868b039a01441f08072839b0e2488984ed032e25940ae91330ad6073451d896106ae1e2472487b90c2633fc397872d100d065e0388389039a28ec4b08727040a14ac60481970ad601d42458959074a25b20cbd11309da011c1a38587026209640bb87ee826303f40da8197026216840d342058ca62584234862f0c3608741d28b0b030b1c9c32e878316fe150c29f854509fa17c410240718712073451d911312c213b40238071035206d40db825b02ba161c4b2872704b214ac30d81850826197421c82c7092906161c4911309da096c0ae896512c2073451d8071036a06dc39382590a56186c2b181850c7a))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc1b2813f00e213b4062807308060b7401782f506ca01c408880510a7e172475580398536184a017c07109da04fc023807300a201741a3806d14b202dc01c87b5013e02f407c82dd005e04c410284c7013201bc1e782730a1e0cd2098c4030682094207cc0bd06ca03160ae8b7f057102f620180470bc6179c27485110b5e161c09884b9184e0c1c00a87ef1b9e3db204fc0b70a5613b4038813f00e613e404684ad013e0d942a080bc807302dc036807309da01c402e813f008e0d941a380c50b5a01bc176803902ba161c0d0858d03d203e42f1830681f313b403685ad00de0d1c038813f008e0bb405b803902ba068403983650b0e04c402e807302fa131c07c850f002900e6276806d0b5a01bc17680b714b201c402e813f008e01cc1b2834709d205f41388039098e06840bcc50f033d03e62d6806f012a067a01cc0470d16332412d8489002a00e42c740c58806179c2ca8b7f036e05e415c8c2302ba037445682dc816f01cc07c406d80e201cc09f84ed016e057416e805d09d21a2c023836500a20d1c0be802f00da0d04259820e813f01cc04f8050816f02dc03984ed00e204fc201804706ca0ae406285e30bce13a42c38511178213642598495171a13e2102c07309da0d1c1ee83e90342244426341a1849634ca05dc587008e02ea062c07305722dfc1b240b78f5201cc2768071027e100c0238051068e02dc2da84e5040a1a2c0ae8cc919420b7400a8b4d036a031461181a107de0e94128cac3028d081605b85ab00e60ae4201810d9cfa0d9205bc05d0f6a0e94036806b09da01c409f804700e60d1c05b841303de1364295810d0572081444886d11f12092c2aa825704a212341f08c68840b186c039808d0c71043603984ed00e20174023805105ee0d1c345815d05ba14fc10784ad0f0502de05b807309da01c409f8047021a1a2c0ae849705ba13a4537410d80ba02dc275849f00e60d9415c810d09f20234233410d893e100c25985410b6e043205bc06d00e2017409f8bc10a5e081405b81b5002a4454039805d05ce014205bc13f09da01c402e8bc100e601b40288347040a02dc173c4f905720d9439187b5074a0b564f78146816f1ed41d2806d00d6011c44886d11f12092c2aa80b704ad0816276807100ba04fc5e087b5074a011c1a3868b040a083e44886d10cce095a102c4f900e601c4276813f02ba177209fc073080601cc1b282d5040a1e6c17081e1027e083c276807305c207842d685ab00de0bb452c805d00e20d1c12d819f028e0b9c1368015036a1ea41fa42e780a23a347c9419f84e6439c19a85a7194504fe03982d5040a0174038805109da0d1c173834104b604fc29d87b50f122964259804d0a2213ac0cf908285cf081403983650f360b84107c4f9011e341c7d5413f8682051c1d987ab04b604fc173874b09f63aec88a83eb096606dc037413f802a06d409f8a650b5d04fe0cf813f033a14441e7820e86830e94119c2b5111a1d2419a823285ab08143cd807305c20d9402e83470572100c1a08147074a0d347d58f77185a0f6416e8dcf05aa16dc0c385110b5e12e43a9821e85ab149c3938ef905aa2dc430c85e30bce06a428883eb09720cd21a6c5270e4e13b411785b516e20d2e07d87ba8687172c2e3839f047220da1a0c0730572344c028431f8b8e36842b043159a26051a188cf630f7212043dd42b1972e14aa13ec2ed074209cc385420580e60d940288071080609f415885f10bde08147b18298840b017403982f508060144038827d056208141b282e10a4e1d7437686ef18a607ca177c88d056a1d2419a8015036a03f4163c14b034d0ad644688510d9612e425d84b3066a00547d9818a840b17c42f385e306ca1c8404782a70d9612e42598205173e051c10f833513ed08162da85cf0b9a16bc0f9821f0dde0812158c36505c2100c29382f50b921852153c72f06d50a967b18c4b06d61ee213ec40305ea314c201836502220a942f885ef04f90a96201836502220a6e7b18c4b0f721cb4192427d9ec60c9212dc749054d0966342859e847f06bc30c86170b6a178c2884231841e1b2a111c23f0126149210ec3251f01085636583d1041f12cc03741eb82962ce410f41cd89e6022a0becb5109f105de14a8bed053104ce3dc82ef0c210176028834d080613b4038805d02da04ca0bac3b907760caa0b6c2f315121f140ba407180a2444c0f5405d80e20174039852b0daa05b43be84a50c7105b6039807100ba0b8429586d5094a30fc6a041658a461d9a02ec07306ca01c4295805109da017427c84ad16de150436a80bd8a7e15142a182dd02ba0ae41428c390c760e5c0ee80bd1b3d0176276805100e214ac039816d06ca0d1c4f8805d02ee16b40b24177880611a417b86d50a82179c2db8b7f0572057416e8d4f18860ffc3c14165836e011c04c81770b0e05941588e710af216ba0bbc14708062b0c16e4173836e16b404c416d880604ce77082f481af1df431d4099828a22240be80d709760132038c051069a01c200ec587008e05940fb8133002a00740bb809880e301c402884ed068e0d2c0b6870d0e220bd416b86d5041e06dc17986d507d60e8c102416d80a20d2c16b807109da0d1c1b2878905ea100c1a4816d036a06dc00a8e6505ce13e40478c0916a208542f18173053e1374288416d8f12) (q (ReplayFast.packedGroup 6 0x25ba0d0c5110b5e193c86f40bb874a05e409e87b5068202ec1eb83db066a068428740bb853a0e946038fb7122207d445083e7017501a61d28069028a06041e684b9079504f60bc87a713e21bdc09e818109720052139c3a5033e09cc4f88dcf030e15ec327851084e70e94034814505f60f320bcc5ad0b5627c4037827302f1067e22685ad0b561ebc037825b033d11361a087a7027a20f4183441d936626e4499898713d628642b0808914a1106e20d893b12660784496441b8a82342c4f58e5c829b2a0419a40f9827e03e439387b710ee05344b1895d0a8e17f430f8782829b2eac0a6441792d24124886440f926e24d47528928880f24d40ae8988819b03342ae43ff88423584066c1cb019a135a1fec0f71ac226320b3c1670aa50fee3cd80cd0f860c6c147839e805b1e0c14c8283050e071c0e5802d0f850fa61e2801485db186c14a89651ec60fa4176817687ef29ec5fb43eb864617cc1568ed901460ec431b8bf7000904e65a883970bc604e2108d0a1019a135c10841a79c023b8c1d98bab13de2ebc33982a701d6159c0d343e985ee2fb44ff8f630f26187c1438a3f057e35a4075856e827b0e941e187b5070e04f44f8435981d63af2164cbab0f9a178c708851081c300fc1ac81190362038416443e5999a2ed21f1c5471bf50f8626c84bc87bb008c6a7870887a70b140c4c7fd053203c40c443d185ee0c3c4b343cb98be18221e4c5b703af179c2a087290922075c2ac859b014638dc1fd84a6839f108c47881ce875b186c0778793077a0a1c1d6837c87171bf40f5838b0b5605f21c5c3c91f5e0e1c1c583cb04e6005403784b90b5a06021e6c36b0b5e16b403743bd8c362bdc3c98783075f106414c41018bc617c42d781010b6a156a1d6c1e5080e013a1d5c38b0b5a16ac7b241d78b8e075a1d4c80500471504011430f84da1d3430e879307be1e0c17e85b90aba0c3c81840238ab6008c71541fd8c221ca40fe43a1936e302c4da433989560ce2136cb3104d90e565d780b501ba044426a436b8b56065a1a6c7b9067b009c54b861b064f17c42f787bb030a0c9c15b82f90c6d0c1e79081ef0b5a0ea40a285af05f714840c342ed9ac203340e342e7964e367c1cb42d585320b361be84191d550b1e11189b685770f7c0ec42b183c6150430e8dfb05f60bf43a6863d04b216e2138c259040a09b63a681d884b315042e08e9882a71b54544863b0c72054c24242578a823a9212ac19108d5092e3458c6e841f171410742418a7e1eec1568fdf08d508c64e8906715ca25f2111c79302ad084620d81ca815b14fc21d8b5d1ac21b74056420f8a521d92105c015029616ba102c541098507de2108b5908f2428429185d483df27c411841e984161cf20d3c1c70f0506964e889c30c3a06743c1801714660c3c6b0419d8c7607940ee8ad702ae2bd44c6415796a237dc3928f5d0322055a0c9c95b12d22c5c4b3404f85f6013a0bec4b303d601320abc19314550536495889912e104fe74287b90bce265a098cb3919363e4c25b826d0029042e65f860481f329a476c8996818b26cc61c89b481770a741258254816f0be418d83930c6631247008eb7050502563de873505760ab431b4087801a1ee2039d0491bee2672038c3bf04420cf41a2835f0215017600f8095095209fa028c67d08b2305a017c4b30da100763908365011e1c9c15a82b8800701cc00e84e909da00bc179805d00e20144111869d05462e9410887b90d36000a036c1b505e61dec647808709c206940ce850c80a301cc0288721003a01ae27487b880a301cc00e84e9005e0174276805107ee023420185ff160e0bd2028c073005e014c17a801d09d2100c16e805d00e2044402884ed00d61a442958c5917de39440ba8a7e803b01cc276807100ba00bc00e806d016e0ae402982f500a2100c05d806b0d2214ac57b8c5918a610c462582991ca207ca05ec4bb0d9501ae179806b0ee902ee201872116721d044f781b501fa051c19a8a71034e30240a5406b85e636dc05d806b0a6202f40a389ef0e42326a05ec2f3066a326c59c876b048102ee6db8c8f0ed61b2a05bc2f30d0a334c2658ce5055d01b6017807300e213b40368403016e02ec05e8721052e1d1c60480fd0786061c16340bd89da00bc03680b70d0a02f419a890101222ef40a640bd88c219ba05dc1b504b102de276807100ba00bc0368073011a051c05d84c5091e02da05dc7c51d5e0bd205bc05100e6051c1d984ed00e20174017806d08061a1400e82f3098a1dec64780870e420a5c6db84e1034a067457f850c80db01cc028800300da0b5204fc7c507a642fc1e687b513ba3f6a036c4f900e60ae4001802f09da0bcc038834700da0bd43e283a51f560fd41f68a9b066a055c21c859d0af6048c2c1406d80e60234036401d89da00bc179807300ba01c4028834704461a7427982a301322e9458487750496084416685250a6a00747ce86cd000627bc207401d8d3a161403781b7003902660da81f680db2c1c201402f80e601b427c802f05ea0d945b4840280db01cc01782f500da1724201406d80e600bc17a8365056201b4017813f00e60174038805109da02640ae84e881331a5c2c28365008e0d1c15c872713de051c3dd83b108060d2427485e70b0e02640db81ef00de02a4259915a81330fbc1d180ba80db) (ReplayFast.packedGroup 6 0x3e44b2813d8e4e0d3209cc5e714d2028c2db8268826b005c016804306e6046675b8f6318960a0c14c8835018903e64f88340818f0e940b940c585ee1e4c20c8eab0f060fec0e3405986e600f2021c37302221e6c4b0894b05ee078c021872d09ea1d74374830280873d8c3cd82f70e0e078c3fc82831716058c41a839f051618cc02c823b0ece34942388042805b000c034801706d208bc1d28373022238c401689611d72179c53480a302c218dc4ad818d02ba22b44ae402d80d20dcc01e802c80d30e94034405f830e031201ec5e7018d00b67b1801705ee1c1c01689971d660a6401e813d068238e41768fde807b0d640e38d5a805b1e4c3838f63074a1e6c01e87b90bc600b40bc813d1b9e0312016c70705ee3d8c2fb820504b21504016403d845e04443968377054e0a0c0ae885708321f744c389eb00822d6485081cb0b7a07da00bc05f002e44f402f80170079031e2db8c4b07520a9201ecca7161600144ba897712b2250c4958ccd1db6031c75b8f63050600f414c40bf8a8216dc76e405f80be0dcc00b8ca70f360dc405f89c313a2254c74b80c103c61da205fc01700be02fc4b1917312cd02fe00b805f14960dcc65381350be217bc05f8d3f138224d44a687bb01a60b641dc8b6305a902fe09d8951107224e202fc017017e005c02f89631252250406987f901133d043bf807581123a5202fc05f002e01d42f580f9206a251c41c892e81f3017c00b80750bce329c1b9879b01f22f3449a894d033e36745bb89bf051e05ac08c40f980be005c03a85e7194e03e449381e3033e1efc20740f99ec620e402f801700ea17c42f38ca705ee0ef40cf894e80bf005c02f80bf938625a44a988391275017e00b8075017e017c07c892f126a026e29f8c4b013503e673589471072266205fcca712c624a44a080d303c640f43fc8897018e3d1c3bf833b0b71017e00b805f074a03e405f411d937e1c9c5bd411986862bea07cc37120261ee43de8b7f0e420ec407c8cbb129e26fc0f188c9126d03e63fa82c111c2063a05fc07505b609cc2da8b71131224b441c894480eb26cc4b089331072252a02fc6ab06e6017a01ec1c7023900866898b83175e0bfc1d98444802f005c03a8021192238343cb85e30bd617c42f785e7033202fc01e829d133a216c89940bf9922179c85b8a45034227bc08c80bf12c9008603a800306e603e409c85eb0be217bc0cc8021133a04ec81a41998006270c4b489d11276187417b80d30f060e6444b83ae8043000c03a837301f204e42f1801708d2008401e90b7148a046409d8bcd02b306144df413b8dae1d34111411993820cf44e4403d80061a2c22c84d501ba04ac285849f164200f408c83971c3e24d208cc93901ee046209cc003026a270c4b489d112760bdc24980d31d7e3b6c5bb903d0f720a3c39a837a826b000c3cd8b5112ce24e417b84931d7e2ddc81e828f0686176a07cc9b3137226dc67d874d058d008602f80210bce16dc5a880a302b207f203ac003002e11a41178139161603e40d3813519ce0a74700807518923adc3938287103628fc09d903522661edc6fc8793041904ee140892912ba137c53a8d7b1e6104d600181391616005c07c81a70d5606642f185f10bde06740d081ad1c0206941218d35026a20242d79051027506b600189c312d2272c1cc83bc834b000c58581a7034217bc2f88e01010620940d29111067a27bc4b241a58f6e1c9c12f837f137e0e443c98266834325dc4be89790e4e0cf20cecc9f18da030c09581030976142a0ccc1390332005a07ccb0b08d200842f3819901f2339a010c5410041066688781938f721c8461a41398d560dcc1d2805f00d305e409e8dcf018a061c62f8bc300d23c840f740c58376082a059c14b0029017e2a080210b6e179c39481d700461ee440282a68043000c4d989611266286417b80199d3e2dda00bc05f205e0b6c001801719221e5c2f185f10bd6064c6f28019216e02cc4f78b36803315ec17d843916ad005e20d805f205e0b6c1b980190272005c2da8021079a067200bc1a1018a178c00b4019a05e339c3468de5003217ac735812e827340bc16d81390b6a16ac010819d0bc613542bd812b0332142a0cec77d002e1ee40ce8d3e827340bc06280170bc616bc09584d4802f005c09c89c31276069481e867a82732d445b889c1011224e2062c0c5035a04e43928b3d131106b64e1861d15ad03164e0898d01ee294205dc9eb0189017e025822f0006106c05d8b0b03ea339c02f82770b6a0a7403a8e01034e3adc394875905062d3c30c8999125e06b4319429da252323213bc04b083602ec0fa82c900aa01d483c827680bf0a7402f87271a261e3a164c1f519ce012c20d80bb000608bc329805f00aa0b244b1892912ba022457e405f9616000c14e8281206a44a47ae8e0117063b8c143805f1dcd0a065d58c8c83eb012c20d80bb1616000c0fa85b50b5a16ac0378281072a01540d387291a8a0bec4b489631c021e4c69a837c872b106c0fa85b5009602ec16d8395079b178c1e541a7936626e44b081a712e90f2e2bd857d0c9e04ac285439584ee365a0fac41b009602ec00181f500aa107462482fb12c624a44ad80d31ac234d433d42fb8ac62eac4f783b30bc60e5214ec96312523d644ad41f585b606842f1887704ee442c4bb897d004e))) (q (ReplayFast.packedGroup 6 0x25f458e8ea918920eb2013c3bf1221006600b8019004e010c02c8d3f138202ec4bb800500e626fc092903516fd049607f87cb1812061c721858281773c544fc40598086009c00c801706460164002822f00e642dc52280bb181238046248eb722060a1c12685eb2096206c42f899d00162a5a05dc0ff0f963024044c187027101ce45c81250f7a29fc03940598086009c00c801700b204bc1df8f150176244485b8088825f0f9489d40bb86be0e944498f150b2601dc7de8fad17ce06dc06e82210ad2054422e84b50822104c593869480b3010c01380170032016485b80bb12f61b5c59e896f0f72178c6e591288177009c85b80430032005c1df8f151222022612e8a2b22c5016644d88b912f644a45a84043804e006400b89b3136e32f467d861d1d2a252c021897508fa016445c88330b0e02ea02cc997176a37ec0ee85490a960b14759836f0f75010e1df889b122226d412e885c804f005c00c835f004e26cc0218977000a243402c89bf0e4e2dfc2f1903501fe1eec2be80fb0b0e350a02cc9b3022222e41258999025e2622021c0271366006402c8016804f006400b80430112009c002407f81fe055c04c87cb00fd009e09e8111064638046248eb7029e05642f5904b0e020be4013818482b32dfc4cd812f0479053e09c85e3029d04e607f8cf70b06161c21c8138829f0db43de413d845e0d7c08888b9049638046248eb705061f74020813d14ae0e9a09ec21b0f7a1ee41d88721054219dc06e843916ba2ee44c14089802e0064021805906be022409e897903422dfa09eceb702220c8c329813d225225c43de80a3025e053c11e413d81fe04f43908749107a302443d85a11ff619b42c1413d9af2092460e8b568113022409e897882af161c4ef413b8e4e0c9c3dc4089822222e41258971025e25ba02cc32306e60efc4498f150042244460485e70b6209e403187210e5e1cb439387bd0c6e05fc751818d002a2adc30b88ad130614644cd84570a2d010e00c8017008625d4002835f00b226d41bb861b152e1eec66181f907623fec71c4059822222e41258e39130e27ac6618d6104222d62021cf150042265c2f9854716fe29241f589b48033005c1918019136624d40698033008625dc0108d3f13822d446fb8eb70be218dc6f382b700b2253418f876505b22d8c0d1860b1a9e2bec27b85430b2d0166010807480870d5c069890d1c02312458e82f91d6e0a6414182871d7e2ddc40a87dd0ffe0e440f3830907aa1744003856101e6107c7604021877e224c7db891104f2018c044401980320084021800506aa1e6c09d80f712a21fe45af81e30efe3d0419d83428087006401080170086085c03a8eb71c7a01642ab836f10760b9c062c3571271016600c80170042010c03a910300b2068203ac35d074a0efc4498bff12221f3c1e787b104fd010e44d8eb7008638046248299050620ec02c8357127209c4173405998923adc7008d35005a0c3c49c40438aae04ec4bd4021936e24cc02183570041006600b8019000a016403a80b7874a0efc4498fb7122209e403180bf0113052c0a2801513e201bc365851506d501d61aa8ccd128624ac5bb80d3011101661aa89331296034c0f187f90f7e1dfc03a8afa8033005c1ae8059026a02dc23480c50032155c1ab82f9126e186c0c24019802e0d7402c8eb7026a031400c85f10342380417c83bd126e00b617c8d3501a63afc1c8837a80333adc06287bd16fe00b41b7893705f2034c3c98419003102de1ae8059018a04e421c82db018a02dc2f585f1180244a4825892f0c5a38041ab83bc816f03145bf80b706ae24da09cca9d179502de06287bd16fe00b449b898b01a602dc5284135874a02fc03440c586ba092c104889b07ee17ac89483a7125e034c5288357016d0166117832312660d5c3c9841d049626d41bb861b14a63dfc5bf80ef056e06443f3402d9d6e0c8c0928979152e2dfc15b85f10c6d005e01680170006105c4b4897d05fe26e45d585f105f606b200bc01712c600b44bb83b31366000c52989bf007a2eac2f882fa807b40d45d540219a6a0c3a00bc017022200b40018b0b00b200844ac8d351c02312475b879306fa0e440f28bd88043005c088802d00062c2c02c879b00420014666894317161efc3e184ef1d561e0c1ff8688804300b4001801702222c2c02c803d045e3adc7b18ee305060a641438835100a206c01080c4807b179c5d5803c80b325844ba80591dc60ecc4f785630169016643b89970be6069a016c02d138601644e8861d137225a400b800305ee27fc4cf8c4b035a04640ae81d312a504664e1898f061e1e4c3a68b310842172c27b4059805a270c4b4801700060bdc02c8069018e254c07c81e30dce272a02cc6ab079226e2016c02d00b227044b189b31a7e005c0888003179a04644a687b91ec617ac2f885ef05320a1c16c87ff07aa353c0788b2903f60b3208cc9c1136634fc088822f0f762d4481a8119023b149c07d4119880e29140ac4059805a0dcc00180590276259a02cc3730232010e4db8cbd19f61d345158bb3037e055a016c02d12c601644a6834f13660dcc00b8111179a010c06380f9137e047439387951826080c3be862501ea0ee41dd86471d560f4c141883507f50166034802d12c6010e02c89b2805b000c0168373002e010c09a8139018e) (q (ReplayFast.packedGroup 6 0x265c3d98c0880d729142a38e85198611ca012c03b00a612b4012803b04ca0d740358bad057101ae1ae801905ba00ec02983d905e61f143988cf305c213a434e8aa114b23c3c568403b8f12006400b836500760ae4393806a804b006401283888077006401d835d0496005c44d81470806099416e8365094a14fc17c80cc8077005c01d83d9002e00642ee403b802e0e2400c84e908060b7429f803b00db005c2db8bab028e0e9476e403b80d20942012cfdf05b900663c480250f8a00640b680b100da027c00682f300ea03fc78a87cb0076061c2c18be71f36289400a8505211100ee604803a80eb00343cd80750182021c4df89c122220b8c7484087801a01d400180870f7617c41d8812100aa2c2c4f783b5077a2592060c003136626d44db898713d6258454d874d16621e4c17b843d0de613dc0b3831a80eb302403a40b180fe073204fc02500da006404f86ab0eae046204fc0b106d205b417987c500d203040c3836b14b21ad409683f515a210040da809f02622ce407f84652111046606b8f15079200ee4d989b508fa00ea06bc3c900eb26cc4da825712c10066012806d003202c406b8a890e2a0bcc34e87c51542296403a84010232049402a812b12c6416c4f7412b961629143c1854502a504961ae83c507ea061c5ff85ae8233051437b833e81af0bcc34e87c51542296404587550f6a227c1688a2c80eb009400c80b105e61a743e28aa114b201b452280250a8202ec1ae807515a20ec45348ef2817715045228783179a2c2c23182fd02a502c6179869d0f8a2a8452c86fd01163c7459c8add0d262b7a00cc2db00da009406b80bb00321f141ae80750162061c2be857b0c9e144428585ad191500660368003004a1d5c08c89b3137e258c4e08935179a416c46483051db61ccc4f78018823301b45228003004a1f141e581870dee2c2c02a87830f26032469a854507be0794242826d03b218e44db80f70b8e3a6a06bc2db00da009405d80c1030e15f42bd83cb020e193c59c8e7881831bf43a191151b6e321a05dc06d0a8202ec0608487130e28646b040b7874a0e0a036c0250d0a0bcc3e2806d02ba11645508a59016e0a5c3bc8435090502de56e869309a901b601282f30d0a02dc03987c501ae05b421281370bfe36dc5858721052e01b408c89b312c621bc4bb41198a8237ec60489b681af0bcc34280b700e60b6c06b80730231035e06b89b31a1624d206bc54101ae2f7c4b08d0b1251046634288f11d9e061c22f84d502560982086c3a5066a0fc206bc61d07f902de1ae88b900962bb2039c7c50e7e1bf426240258f12005c1b282650112023c1ec84031a0e0b841178563004a359c03f82b905ae01d408c8146804b005c1b282650112023c1ec84031a0e0b84256808d00060e2403982b908620a145b785450a862d443c985f1004901ce00b826508060d940ae868b08b20b5c685807309aa04ac285849f072d02263c48089002e100c06b8017016e111a06bc0170112102413283650712035c07ec2b904062a5a06bc0170112111c2018365033e179c0f085410b6e1884170858708b2035c41e80fd0afd035e65d88210da6035624f859a81131e2400b80d50806082415c826501ae00840a38365021a03fc1228088821b005c06a840304120ae413280d70042051c1b2822f0ac60b5c0868469023304642a2854315ee312428341198e4e2dfc57d860b0695043600b840301aa082415c80d706ca1c9c17082db167a1b541e281870af6193c2df87fa81af005c08640d5802e0e2406a801706ca0ae42018e7d00d20c5206ac0030f12005c1c482f708060d9413280d502ba0b8425281e100d2051c3c980cd1a6a1df41ef86330c7103363c184ef1d56033206ac01704ca100c1b282d701a60344056806905c212940a387931e8e2f6c2ae8d3503ca171c15d40d18bce07840c982e0818326cc72f8934817726d472f8936815b0674345845900e7168443840178f12005a02bcce30c3209a419282f701aa057c18d404380ae0be402183571d7e38f41c8839306ea0edc1da8b771d6e0df41b181c1030a13244e440439272010c49b405986ae387a02bc97b12f2188c09d90688087188c0c24019851e034c685879b06862bec6a78d450ac21df42a18283050e093441a8879057e217c1cf81bf1b3e015c37c86be802f006400b804306be03044e189b906461e6c02c8953227a00141aa81e3074a3c542c99049133e06a405187bd198a2a2c31b830301ae0ab202cc019002e010c4e189b9064608bc02c80730176226c1184073845e26e419188b90175016600c801700860d7c06089c313720164824899f00e60d7c4e1889b049625f44c787bd052a02b41b74059845e270c19182091e2a03fc4e5897d0f96121c30d81870afa160c2c3843918922bdc4c7822d03ba28ca021c0191276270c4dc80170f360d5c0218953227a00140f1805913a23a5c36f83030f020d5c068830e80b3342c0104043803226e44e18017064608bc1ae80c10086274430e87830176016483340bb93a2270c85b89cb0ae6085c71e910315ee0adc0c8837903861f9a02cc0190086274449d83571372005c6b381188087006400b835d0182270c021899f00b201ce4e5861b20ce1e0a02cc01706ba006449d89c304963b444c74043803226e449d83571386005c10489cb026a) (ReplayFast.packedGroup 6 0xe145ff80cb07e1026e04d813b8f3e30642da805e827308643a583c104f23ac209bcc4b03661ee43dd85ef03fd04d652083c520c904c67f2818f0cee2a047f48fcd066a062a006c00d04e904be00685d2825b0034445412b801a348a093c00d08fd049600685f4824300348664119801a413a086c00d22a1042e006909681fb003489a40f9801a3222077c00d20d50186006806081db00344ea40e1801a0d2206bc00d12d9033600682f48193003449f40c7801a2762060c00d139d02fe00689bc817700344c940b7801a268a05ac00d0bc102c60068956815f00344c04065846a379c15b8a3f00c901ce2f38072813f178c285409d830e142a005c00d139e03bc143881b049a217c4ea9097181a002c58d409b8e960f045bc4095801a338c78a896d05ee3b8c5c58a6b0532058c0f983031bbd022e1888764811325c444d895c810f25ec44d896681031bb42e14075801a268c4b6893f0b221a946544073983216ec36a813280db062c00a406984f2017a032cef90931018e0408de7041d014e001858b06a900f61868fe4807713a473582dc805b24cc78a8974804f00344c0889b12d9008e0a28c5d03d5006e6d987bc80330ab41614017801a0c2a009c2ad16c61054070400d8f12005c1328403001a102400983890032014c044836505ba13a422388ab05ae006c06380f901f9006e29f806c8033005c2568017001a102413281e300260e2417b80030191005e3c48017001a006400d80250dfa0e940f583ab04c5006e0098023001a006c01389991382258c50390350a7e2d742f688030732101418080eb052a1c5a013c003001a00b40138eab061d00b64ce89670bd6026a013c8bd03c61efa011c017003200340118025060e1fcc0134023801a004c00c801b0ac6005c3e2800500aa0e940118027066a16742308acd03b615ec2c182db0246049c1fa82f10eda10041314027874a04841c381451511008e001800d148a40fc01187831d560f42011c781019241742a185450f261efc1878b310e9a0b140f185cb09ee213c4a78d450842112452a401b800626cc4a58961136e078c17b861d01910066013801b00320dcc01140278036005c3e28013000600344d9894b132e25840f182b105ee03244db87930c3e395c37e80ed071e00ec3da85f306e616d41ee401b803600340028023802e1d5c1e480218bce1ee439a80a314d216dc2a0803304d238ac2cd8729060202bc25187168037005c009800d1366252c00d89b5056226dc37e803d0e7e22341d28851043e08940a683868037150461580138f1200843e2800d0026018c01683a5077e224c0138f1500462ffc4478a1d07e20bc413f8c1f1fda41fc00d817b04c61b543b68acd017e26cc4a587e31369018e0098021001a1bf401683a5077e224c0138263180e018c13c816f1cf2050459c82271fd900f63558757079244da016c00d0049004e01087c5005a00f41d283bf1126009c05b835f00262ffc1a28a1d07e20744178827e807b00f4016832300ca26cc4db899708fa0f8a032c00d0bce00144bd89710a8e025409f403d805a00840068023004900b6010800d0dfa00b401d83a5077e224c0138263180e018c0b78e7902822ce4032819a8077003489b8019801a001400c8970805b0084006838b004b001402a40238f8a0e941df8893016e05140a5835f151206e413183f105e21002010c789002e0994006840906ca008416e80891c1e0f62010c01708060d940108b4307b1008600b800d088e00841d280bf080500363c4800c803317cc2db8ed90e52028c0118269100a05da006c03b001a01cc034802505e61f1400c802d0dee00f44cd80750e8a076c04e4075874a043419a8c61002900f601d800d00d201cc01e86850a7e01ac4d989b70c3a00345b7896080d717ac13588ae807b29147ef8964805b2c2c02a802d007a01ac69e878280d72c2c3c1861d12ce2b0c4db403d807a258a016c0031c72137c03583b313322eac2f885ef13de3a9c01680b480e701cc0348653148a0064006803b0a821e0c5e6848701761a74085407380d2194c52280250032003401d800300e601d4045869d1a06042c0438eab061e2672045c3a505e61f142318a890f5e06040a28ad90941021e329810b0bd6459c660407580061e0471c84df0a7e26647538707077901ce58580550f06137c03587b313dd01a6006803b00e601d44b28019007601cc3558757136a412c5d58979079201a203ac03b00e61aac006875701ae0064006800300d22c2c02a80751c72137c0358999175617c421883bc80eb01a401d8055001a2c2c00c80730dfa0bcc3e280750d3a2a840e68a590f6a16d411b83b30d4501d63c1861b206a3d42035ce391586137a006c03b1fc6021c1ae802505e61f14006854100d626fc4da85b716b2262c34e8aa114b22b441d88a6880d700ec012808700d6003600c8fe300ea022c04f905b001a1ecc398853f07f901d600c807500aa3f8c522908b133501ae03a80190ca601aa04fc653148a006403a80550116027c4c18997133218b4519878303ba11d420c87de813f194c52282f9167e38e43c1408b878a0d7417987c50d3a2a843aa8a5902da2b441fa887b17fe31dc56c850a810f00ec1ae82f30f8a021c59c83c70fb60fca043c6fd05e61f143bb808b1b6e39e203ac35d074a0efc568406b80d6)))) (q (q (ReplayFast.packedGroup 6 0x3340468b90803f00440668403002e001c00f8005028e01ec0b7401f819a100c00b802302dd0046008801f017e1d5c004401f802202fc00b80070cf200046ea8975004201ec04889b7132e38e428d82ad05860aa41cc80a312c2178c1df801f052e01c400a8bfd013a211a00fc14b02d2007c1304021817e00044ba8dd50cf2008c44d89b7009e258428d89971c720e6400c4011800e005c3ab8025004e179c01985b701a6075c064802106e600143de801101f1009e0128017000e19e40138005015e01ec04880ed016e04640908061052a29fc05182ad050e18dc17b830101d63c3415f40278cf2008c0768037004e02bc1cc82f7009e02dc09080611e1a05dc18085d6809f23c40c3804e806f312401b809f80d602da01bc2fb051a035a012c0070ca61d5c0368017000e00dc012807b0cf2024406a8017013e028439480bc81ab122c4ce40bd826e44c40ad40a1a31a04dc85c409f8cf20efc2e487a3071e3f941c2814b05960a5c038801517fa027622e80d881232b341238335049e02442d0804e80f719e439f84230df60ad436588c511ca19444f083e0804b00dc012406d8b76179c3dc80a30e5235140ad81e8806f001c00b82f30cf201cc011803706e61724583848b0daa23c409985e3009e267409b8088809f2b3419a80150296142c2d7817b09b602d201bc28d006d008e17986790e7e1bec1578023056a073c328847b160900de0008959026e25ea011c6790e7e0532003c017000e001401b8403019a05bc0a386fb080603342e482b900d2013c01182dd0b4a05b459f404f8a82179c3dc872101aa1b2a011c023009e0e8c7d9821509661d0c04e404f809e02f2034c323013e150403d404f81420bac0c34037800e001400b8757006e26d405f8975129637540af86fb0012027c4b08f9908621c1c3cc864700da0a0c0ec8ddb132d00de0038005002e00dc07780c101622bdc0ac8af70eae1aac37d80690792035c01182f70406433c3838ea716520ec41418299049a090c02e882710a620043908dd301ea37243dc8663093210642368e5d020100de0038005002e18bc3ab8b07009e17243d1838f0526122c317875718a600dc079899b1392253c0ab8f150e9e24dc0698361081503ce2e487a30aca314c1498d450e5218bc07b80fd037a03ca07bcc530b921e8c1498d4509160c8c08585590ac203dc78a88bd06ce2672085c62f09a604fc35b40f781a603dc1b38926809f17243d18b0705263514394800512863cdc1b38c530d6e134c7c085590ac21df4069831716ce0c92003c0070806033400b804f021605be0468b0682170bcc20180cd0d221bec01e838905ee058c08584e90b4a1ee40b6c3b10e4201720b1c5e702831724099410b8df602f41c78fb3063205f40ea84e50ca102f601180a1111216740c3869b066a1d0c169403d8df60bcc20180cd0b921a4401e84e90265013e201844b019900de3ab86ab0d6e133c26986110ab2178c2a080a0800f005c3ab800706e600dc05e89b5017e265c71c8dd51bb60a54004810b12c2027c65f89b70c46146c51e8241046a2fec027409f8df6027a085c2ad1baa10c47ef83510585027e1df802300ba0e3439086c9013e1ee205ec037000e0dcc17980170d2218bc3ab80bd0216053c03980fc82171d5c35586fb0792042c06080b70232018406b8a7f01460ca42d1410b8b921e8c099838f0bc6028205ec007006e0dcc00b832300d2053c2e4848b1a8a266c09f899c80d30efc3ab86ab0df60f2402e80230e423a0c3dc84b3013d00de0038069017a26dc65f80bf136a0e843dd81911baa00dc28d823903b220440d8810b12c20bdc2188a3d08820f7c103866482170dcc78a8a41005a286478840bd80d202fc4da80170eae1bec01e896108621c1c004806d8ac6008c33983b100ba1d0c0c3805f02c6028202ec02322d21b343658215017a09e425c83a300d900f637d827d077e04d401e8dd10a1e01747d9406985e6005c348862f0282030457b806901da188c6058c0d1d2217c41d881670216035a0b3c135007a37447d984b508b610ac20840698eae1aac37d83c9004601a42f180a10b5e058e28584db1f6501a63dc81330e4216d403486cc82c30d741df81351d0612a4318414186e60bcc3ab8073160e172436a87a302660e3c2f180a1007a03f2085c339163503f658385c90f460a4c6a287291baa15940ab80f30c461cc47488a3d026e00ac31b854310aa0acc58f40f38b921adc4b384d31f0210c42b080d3064900f61df8f150079028601180598a1612e4250400780b2001c03382f91b06030405b81190caa22ba033c0af091625c202cc0bf00ab00044ba4007800e08bc02a8d83018203b4085862318923aa44f7800a80ab03f4057897912f61ca409b815b0bde04fa003c0170df61aac17986910c5e1d5c02a82f91b0603041e48af718923aa40418243050e206440488010fc201641ae800702261d0459c887b00cd001e1178469008a001a02cc0d701f22ebc4f7852d0141001e17c8563045e0c8c2c080c91d7e01645bb839101e6001c0f3402b98a600ac0a0413798a604da0afc9b5136e0d9c4a5415981da2b1409f415798a627244b281378a3600ac09b81d882a7179c2dd82e514d1053e0608119181603b20a6c6fb0225050628d81d8827f3a446058255163504f61df8f151fca) (q (ReplayFast.packedGroup 6 0x52010c22f000e0c8c01b80210002376483d804f06ee26d44cb87b9005617e42fd84690c6e0adc031865f0efe0e72027c00720f63764000832318a60184025ceb70e4e2dfc2278b3f0be204740f98637109e0adc24c4021800e00dc00b835d01c2002402589b5014a294c4db83b1000237444ba801502c200843f88150809700dc00b83230012012c0008153002a25e2025c017045e001c052872714a630243dc83b10002005408e8dd10ae225bc25d8026806f005c1918009000e26e4000815312fa005400cc48b133d00561df81351ba2167425a845b004e09ba004c009002a006406b83550162001c06082f704060ccc06e812b0f72198c2f18ab1023100660048007002a04ac07787b91e2a046200ac00902220054276800700320ddc4da89b912c2252c7cc87b914a60bdc3cc80f503220ee41ce86630c8e11040408500803313b400c80470e4e2cfc01b404792ca253c17b8f63073a1e646258eb7007b378c67e40378e4e294c3dc85f10bde314c6ec844f00ca0caa00cc4ed000e272c4b4895305ee080c8678799073a0eec1dc8647064a0a6406781f2802b00241aa8007001200141918111002a0ddc4da89b9005a252c3dc8a53132e17ec2fc863719c6080403c8dd90a3a198c23782ab073a018a00ac0151e2a00240888c530052376400c80608053001c0869049014d006675b872716fe2cfc22785f1128e0cac02d8ce30402214c2938498802b001c004913d1e6e1c9c5298b3f076233bc8224009801208bc0038015025602fc06080c70016035c52982f707760ee43dc85ef053203ec609860b1a9e061431282c4802b04440048019000e03840018369045e00541bb89b51372258452982f707720ec41ce8dd9004a130436285c4804b07cc2b6808a802b04440048c53002a122c58385c9004a257437687291bb23d8c1954015845e044400a802518a6376475b802912ca3d8c6258325019e33f2014c72714a62dfc227811d02ea256a00acc53002e044434b80470b0e02642e487a30e520e6c0128c0506561a641548619002a146404b40258b921e8c1cd8d450e522c1c62980170c5e001c4e58969026e10c410e86b68033001c00c80f9024e030200cc00700320ddc64040199616001c0018539000225e44be872714a60e742278dd902e9002e0608007018e02fc092812701f604b2004c007002e00643e880091e2a053c881904b209202948b24009864608bc0038009017e030407680af018e188c52983b5076e002a00cc007064608bc01280091e2a0064015872100520dda015d07b0f72412c0c89049074e04744cb81ed08860c7200cc00700123c5483d8373064611a46ea801909161724014899f04d21c846ec8c05056e07cc427899b1a8a126200cc0071baa0ddc4cb89b91c723764031801880532c1c2e486d50f46087c1c78fe4804b005c003812b018200d40638a530f720ec42f181191ba203fc2df8582801308bc0038009000225f44ba897912de294c08e8b7e801301fc0194007804a001c00480031fc600a41a982d7068e005c33c802b028e01dc7de80ab0e8a15a422e8bfc8057001c00480031fc60012012c0070012000c7f1835480230efc3614009802e00940048403057203340038003002200140a3802b0b120f62015c5c900d1004627480cd18160f6401e81c4801300940038357002e00244978933126e001c0089167018900462f5800706ae03241aa869105e61bec0a04009800e00940018757006e012c1ab832300220efc0158009023202dc06080bb02422c02015c997136a261c4db8cbf157d002603085c9001210343d1825d06262d342ad8561133a260c3d9877d0a86107c01586c115ee319a025c0170df600dc003800306aa1a44179804b022500de0038003004a005c01b814f000e0d54001827b0546084c00b8585004a00dc13f80470d221d5c02783bf00120e144238fb30296109c06c404f804a013c0008978809f00048948c0b12f500de37d83550d220bcc58480470546161402e80bf018200dc1b9804f0b6e01a201bc6ab04261d5c33383c9006d0186245899a80bb1d5c0198009009f0efc37d805d00972f9c59c4037805e224403784bb0ad204a2019c00100ce25d2008c011023202dc06080bb05be13fa012c033002e00dc16b8025000e000c16b83530812100c06680711b06155a01bc01700660ae40038003006e044420183231e2a051c0028a69045e0ed41db835b15ee0a0c4174037868e3c540258147006e0012025c0ff1e2a09140a340338066001c027835505e6005c3488357126601cc0644033800e0d1c0018017009e0d54179807b0d2200cc02582db05d2061c2bd857d020e426a019c00700060d541a382f300f601840198107020a009c25a83e880f7084c12940338066061c2c14071877e059a030c45108aa21ec6e8404f800e000c07f8033002e0d1c3ab8355006e013c00480be809f1d5c02780c118121cc41e4404f800e000c191800102a500de0a482f30d2203fc0c3858319da21ec289845b0a0a1dd4388814301d100ce00187cb06a9009e2288c62804b3c5c066402395fa0b5a010c1070a11007e21684291f663a0c5d8814522d60362008c00112f225bc4b88473157e25ea003c01f0022001c00b8023000a051c03d80208047004400f8403019a005c003867905e6008437d81628043) (ReplayFast.packedGroup 6 0xaf400f4029804a00240038019002e000401580490646054c00f80291bb23adc01980450086028c0428527074d011603e85f1051210bc56d4033925a24bc2f5851e805324ec4c789532092267c01f87bd014610fc6d98636803f19f401983f9003e34b424e80a9178213842888fc10099009600c8007022200940148035937225844cb8f630e0e3acc0058298805300a4013c04509162572012c019000e0004004801701c20d7c0128975132e2a547d6807701ba088475e856908ba12d4208842b0c963ecc12d8382804b001c00480e10032005c0128027022200040178037000e00640178111035e0d7c004801701c20efc54a8fad00ee455411081f10ad206a422e84b5047e1044293864500d6260a013c35f0cfa00cc1df8a9500ee4554055856903e210a4091811f194234b2012c1110032001c0008009002e08bc012802b004e26e44b08987132e376417b8f630e0e3acc1ce8083053220ac0f981550dda0592013c0190012005c000802b022200941178035008a009a01bd1290a3e25ba01ac019005f0444014402b8646226c36d8089168225d2012c019000e00242c58025137225844cb800b1ec605da012c01900120004014848b0b92002c75b80890e52353c0c4401980320d540128019005e00ac01b803512c2261c499894b0c92002c7828ae2806b00d4022cf630e0e010a01aceb71bb224a44a0803512b500de012801900560dc40038009002e18bc0708653137244f44b4895318a60bdc7538707026e1e6427889d10762026c36a86b7111a033c0d481f0805700940158037057a00640028975000e0384004813d071e1e8c62087a10b6a26dc36a888d00bd00de012802f0056001c00c800501c2013c75b8dd91256250c4b780358a4e338c02185f1085d00ae00c802a805f009400480170032001c070867d066e116439086750f761ee416783b10bc600b41b8805103e213540ca8108805b116433e8b470456160a012c019000a04440048017005a0cc401a8dd9004a3d8c3838649008625d4017800b054e0c443dc875d0bc61b5436c82ef136d00964b08941004a256a01ac007137225a44a98c5305ee1e646258ea7065617340678d45064900b6088800700123c54016913d128635e44b780258a4e147c67185f1008500660128017006a00dc383801880873764629804280333d8c117801880873adc14c8de303e500f6521833703f21c8419987b901ba12fa01bc0071bb20004004803112c225644948c531d6e054c01b895b0a4e08bc042842f0be2047414c8df703e601640434037806202b482640358012005c01880010cfe18bc0038653137225a44be813718a601b417b89d100b610cc09d80590d6d00960048017006200940ae8111045e009c38383990033192400c402f9c62020437840199bb20062013c96112b6149c28f80fb02e1009600480170062000433f80070ca626e44b4897d026e274403684330276061c36a82ee8043448c0aa87648033301400582a70049002e6ec8c051baa07ca004c0070012006405f80c10192031c1ab802101ae0bdc00580b104062ca407180df16fe2bdc0b584b08017006401080d70012032411780070182031c1ab80bf0256049c0058b7f07760ee457b80fb0bd60a1c30787e1147e011401e8498804300841918007003203040638017017e038409580ef000a2dfc57b8c09027e178c08c813d01da3ecc01a84b3005e0e042854021845e00640048017000e031c06080bf0256049c0058b7f18120ec405d81191ba2005401384bb0085006600480070032444c0108037136a26e44b0894b1f3224cc17b8799073a0ccc06f872716e6304c31282bf046a1bb43cf84cd0eb900de01080090032012c8898005008e00dc3938b7f14a60bdc2f885ef07720e7414c8dd9089e07ca025d113000e272c4b4895312760bdc3cc82030666037c07190cf0c8e0ee425882830a9a05ac6e680da807b0cb408d4021800e08bc00480192226008401e8377136a26e44b08933132e304c17b80e71ec63b6c1998a090cb2045a01ed1130002314c01e8dd91d6e012c4b2893720963d8c62585db0b9a33f201ec007139625a449d9049133e2bdc17b80e718962d6c2d4810f06650086003822f00120064889856300420ddc4da89b912c21ee452982f703220ee41ce8dd9004a1bb40408320804308bc00c802106e6314c02e8dd91d6e012c4b28f63189600f2025c72714a6012c22783b90049017600380090032314c00b89cb12d210c457b82f7026e312c4e8829900b607cc2e6879f099e039402c405b87361e84148875a80b313042e68fb30f3e1b54267827d0c2201bc2f1814500b10086003822f0a7200044bc897d0e4e10c46298dd9089e009200cc007064600240108355000a006402d8dd920f601841bb89b5129624cc4cb87b90bf214742fd82ab0c6e0e7402e40618646018401bc727167e00da02dc02100320014004800701c20c8c02d8377226e26d44a589330f72029452985e3032226dc6ec813d071e3ecc3d185b5032e38c40d5863700bb379c15b81a300c5016e2b180210032001400380e1064600dc79b804f8cd204f201bc72714a61ee42f885ef1bb2314c22780650c6d006600389b9003200ae003913d01c204f41c788228043001c004802109a20d5c49d8229126e24cc393802b086e155a015c9331812))) (q (q (ReplayFast.packedGroup 5 0xe2401d8dd50071002600180170cfe000420180cd0b92001c070836500620e2400489ef028e00343d1838f00260b8416d81e11d9e118419a8385070e0b2c0594013800e19fc2018365066e327c521821900261d448208c090126239426a8b352272142a009c0c301a216840ce400d8002033400389ef028e0d940ae82e103c20034007c5d9160d00361b4813900be061c1778b11053d002633f8403000e0d94390808f066e2ef4257855f1b160b847e681e1020616842d984d50b5e142c07484b3016900165a086da80070004201800706ca0ae43938009000e0004001844706ca0ae439380e10806033400285c9001a0c8c1b887a30f760e3c1d883ef07da2ffc007400d880603342e480e107122d8409e4005800e0004001844706ca0ae420180cd1e2a0012001c001000e0d9415c87270806000c004cb3f05b9000e0008017080603342e4800905ae2e7c0a380030712342c00a40038002033420185c9000e1e8c1cd8dd506ca0ae460281f3000500260008403019a1724003836505721c9c0888dd500120b842938b7f0eba17c437686ef0d321862004c001019a001c1b28403057201fc002c3890016000e6258f6315ee0a62000c009000a005c00080d7000e031c05f8003016e04645f68eb71ec61ee41438721147e003405d8ab7087633a414d811101ce2d6c03a854b0cfe0724058400d816e194c234800d1ad23f7a001c0070002001406b82f70012000c00b80c7017e194c2b1801301923adc7b18c4b050e0a0c51f8827003202ec092886d0fda02c40108721200607e4594832f022a047455b40198192000c00b80d705ee19f419b8459007a1c8460b8675016203bc6ce87bb03a230ba009c563000e002400280030002035c06380bf0ca6044400980bb024a3adc7b18c4b050e1f8451f87ed008202fc6258eb71ec60a1c3ff82990222158c17d80191a9e015c0788a22803302bc75b83d50b8e077c04a40138662005a002c007000202fc0048323018e3adc00980b7023229fc05183f7000a18dc09082ac8027001c00080c7017e004c0648eb700120d5c00b86530ac600c405880190176049401f808510da214c12685f10035006619b8ad50059004e00080bf000e031c00980bb024a04440048eb7010a006405b811919d229fc55b81830649006645c8f1501dd004e0048001017e005c6bc867d013d0006009800300120d5444d812f00aa0024009800306aa226c1ab8053003200bc0008036802700640038025002600d4003802719cd004e00c80250002002400b802b005224cc4a58997003e261c71c91211baa034c009401f8012001c00c8017000200ac01480250092) (ReplayFast.packedGroup 2 0x111c20180cd0006005c1b28009001a39b41c7800f0806004c170852703c21d7436a823280270cdc028883d0786301a006c00700020d94390808f066e0b840f0801d1cca0e8c0a28889026209e405c4009800e0004002844701c2100c02780cc800b000420180cd0b92000c00b800706ca002416e84e9000a)) (q (ReplayFast.packedGroup 1 0x334002844700120b7427485e9167e00341c4800b054900361df8001019a172400387210e32032c011835f1f7a2f9c008870510e500260038001000a) (ReplayFast.packedGroup 0 0x18017000e0384000840306ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2293138 : (runProg 6 (evenMask 217) (s2293138,get4 s2293138 0) p2293138).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h2 h26 h42 h44 h52 h58 h59 h61 h63 h64 h96 h112 h122 h127 h188 h191
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u32 := (R u96 Z1587 96)
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2293138 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3427,(R u1 Z9 1),(R u1 Z9 1)⟩,Z905,(R u1 Z1653 1),Z2421⟩,⟨⟨(R u7 Z297 7),Z3823,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1057,Z1830,Z2678⟩,⟨⟨Z512,Z3992,Z512,Z512⟩,(R u57 Z1231 57),(R u7 Z1978 7),Z2783⟩,⟨⟨(R u7 Z691 7),Z4088,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1462,(R Z2221 u123 123),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3519,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z939,(R u42 Z1707 42),(R u57 Z2497 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3922,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1100 70),Z1860,Z2694⟩,⟨⟨Z559,Z4010,Z559,Z559⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),Z2022,Z2806⟩,⟨⟨(R u71 Z729 71),Z4129,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1509 96),(R (R Z2302 u61 61) u173 173),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3611,(R Z162 u2 2),(R Z162 u2 2)⟩,Z981,Z1752,(R u122 Z2578 122)⟩,⟨⟨(R u65 Z405 65),Z3950,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1142 71),Z1905,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z612,Z4033,Z612,Z612⟩,(R (R Z1372 u89 89) u123 123),(R u57 (R u42 Z2070 42) 57),Z2835⟩,⟨⟨(R u1 Z802 1),Z4148,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1562 96),(R u42 Z2336 42),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3689,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1019,Z1789,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z478,Z3970,Z478,Z478⟩,Z1190,(R u70 Z1946 70),Z2760⟩,⟨⟨(R u6 Z648 6),(R Z4069 u112 112),(R u6 Z648 6),(R u6 Z648 6)⟩,(R u96 Z1408 96),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R (R Z2882 u52 52) u184 184)⟩,⟨Z858,(R u96 Z1627 96),(R (R Z2381 u106 106) u112 112),Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3446,(R u1 Z16 1),(R u1 Z16 1)⟩,Z916,(R u1 Z1659 1),(R (R Z2433 u112 112) u127 127)⟩,⟨⟨(R u71 Z303 71),Z3866,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1069 6),Z1835,Z2682⟩,⟨⟨Z521,Z3998,Z521,Z521⟩,(R u26 Z1272 26),(R u71 Z1994 71),Z2787⟩,⟨⟨(R u7 Z700 7),Z4106,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1478 u125 125),Z2259,(R u122 (R u121 Z2977 121) 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3546,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z948,Z1722,(R u57 Z2505 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3930,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1110,Z1879,Z2699⟩,⟨⟨Z574,Z4017,Z574,Z574⟩,Z1334,Z2033,Z2812⟩,⟨⟨Z739,Z4134,Z739,Z739⟩,Z1517,Z2317,(R u122 Z3196 122)⟩⟩,⟨⟨⟨Z188,Z3635,Z188,Z188⟩,Z987,Z1768,Z2583⟩,⟨⟨(R u42 Z425 42),Z3956,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u71 Z1150 71),(R u6 Z1915 6),Z2742⟩,⟨⟨Z619,Z4039,Z619,Z619⟩,(R u26 Z1377 26),(R u57 Z2078 57),Z2844⟩,⟨⟨(R u1 Z811 1),Z4153,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1571,(R u42 Z2341 42),(R (R Z3311 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3743,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1028 u5 5),Z1799,Z2627⟩,⟨⟨Z487,Z3974,Z487,Z487⟩,Z1196,(R u70 Z1951 70),Z2765⟩,⟨⟨(R u70 Z661 70),Z4073,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1418 96),Z2188,Z2890⟩,⟨Z872,(R u96 Z1633 96),Z2387,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3472,(R u65 Z22 65),(R u65 Z22 65)⟩,Z925,(R (R Z1687 u105 105) u113 113),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z311 71),Z3901,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1076 6),Z1845,Z2686⟩,⟨⟨Z527,Z4002,Z527,Z527⟩,(R u26 Z1280 26),(R u71 Z2002 71),Z2792⟩,⟨⟨(R u7 Z706 7),Z4110,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u26 Z1486 26),(R (R Z2272 u106 106) u112 112),(R u122 Z3090 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3583,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z972 u148 148),Z1742,Z2547⟩,⟨⟨(R u1 Z376 1),Z3940,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1122 7),Z1884,Z2704⟩,⟨⟨Z578,Z4023,Z578,Z578⟩,(R (R Z1345 u59 59) u155 155),Z2040,(R u63 Z2817 63)⟩,⟨⟨(R Z763 u32 32),Z4138,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1534,(R (R Z2327 u105 105) u125 125),(R u122 Z3203 122)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3645,(R u6 Z256 6),(R u6 Z256 6)⟩,Z998,Z1774,(R Z2590 u113 113)⟩,⟨⟨(R u42 Z434 42),Z3962,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u71 Z1156 71),(R u6 Z1923 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z628 u69 69),Z4043,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1385,(R u42 Z2122 42),(R Z2856 u127 127)⟩,⟨⟨(R u65 Z830 65),Z4158,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1615 96),(R u42 Z2346 42),Z3320⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3757,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1037,Z1812,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z496,Z3980,Z496,Z496⟩,(R u96 Z1204 96),(R u7 Z1965 7),Z2770⟩,⟨⟨(R u70 Z670 70),Z4080,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1425 u90 90),(R (R (R Z2195 u44 44) u59 59) u171 171),Z2906⟩,⟨(R Z892 u90 90),(R u96 Z1637 96),(R u63 Z2392 63),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3495,(R u65 Z27 65),(R u65 Z27 65)⟩,Z931,(R u42 Z1698 42),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z315,Z3910,Z315,Z315⟩,(R u70 Z1091 70),Z1849,Z2690⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4006,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),Z2011,Z2801⟩,⟨⟨(R u71 Z721 71),Z4125,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1491,Z2283,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3603,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z976 u52 52) u148 148),Z1746,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u1 Z383 1),Z3944,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1129 7),Z1892,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R Z601 u5 5),Z4027,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1356,(R Z2061 u112 112),(R u63 Z2823 63)⟩,⟨⟨(R Z787 u112 112),(R Z4143 u112 112),(R Z787 u112 112),(R Z787 u112 112)⟩,(R u63 Z1552 63),Z2331,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3665,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1002,Z1780,Z2610⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3966,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,Z1176,(R u70 Z1938 70),Z2755⟩,⟨⟨(R u6 Z641 6),Z4063,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1395,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z2862⟩,⟨⟨(R u26 Z847 26),Z4163,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u96 Z1621 96),Z2365,Z3327⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3810,(R u7 Z293 7),(R u7 Z293 7)⟩,Z1045,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2674⟩,⟨⟨Z504,Z3986,Z504,Z504⟩,(R u57 (R u26 Z1223 26) 57),(R u7 Z1973 7),Z2779⟩,⟨⟨(R u70 Z677 70),Z4084,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1450 u61 61) u157 157),Z2214,Z2910⟩,⟨Z898,(R u1 Z1644 1),(R u63 Z2399 63),Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3441,(R u1 Z10 1),(R u1 Z10 1)⟩,Z907,(R u1 Z1655 1),(R (R Z2429 u112 112) u127 127)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3824,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1063 6),Z1832,Z2679⟩,⟨⟨Z513,Z3995,Z513,Z513⟩,(R u57 Z1232 57),(R u71 Z1988 71),Z2784⟩,⟨⟨(R u7 Z694 7),Z4103,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1468,(R (R Z2222 u105 105) u123 123),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3521,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z942,(R u42 Z1710 42),(R u57 Z2499 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3924 u112 112),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1102 70),Z1869,Z2695⟩,⟨⟨Z560,Z4011,Z560,Z560⟩,Z1322,Z2023,Z2807⟩,⟨⟨(R u71 Z730 71),Z4130,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1510 96),Z2304,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3613,(R Z163 u2 2),(R Z163 u2 2)⟩,Z983,Z1754,Z2579⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3951,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1144 71),(R u6 Z1909 6),Z2729⟩,⟨⟨Z613,Z4034,Z613,Z613⟩,(R Z1373 u123 123),(R u57 (R u42 Z2072 42) 57),Z2836⟩,⟨⟨(R u1 Z804 1),Z4149,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1563 96),Z2337,(R u96 Z3303 96)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3690,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1022,Z1794,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z480,Z3971,Z480,Z480⟩,(R u96 Z1191 96),(R u70 Z1947 70),Z2761⟩,⟨⟨(R u6 Z650 6),Z4070,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1409,Z2170,(R (R Z2883 u64 64) u184 184)⟩,⟨(R u26 Z860 26),(R u96 Z1628 96),Z2382,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3469,(R u1 Z17 1),(R u1 Z17 1)⟩,Z919,(R u65 Z1670 65),Z2437⟩,⟨⟨(R u71 Z308 71),Z3868,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1071 6),Z1837,Z2683⟩,⟨⟨Z522,(R Z3999 u112 112),Z522,Z522⟩,(R u26 Z1274 26),(R u71 Z1997 71),Z2788⟩,⟨⟨(R u7 Z701 7),Z4107,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1479 u89 89) u125 125),Z2269,(R u122 (R (R Z2998 u90 90) u106 106) 122)⟩⟩,⟨⟨⟨Z88,Z3550,Z88,Z88⟩,Z949,Z1725,(R u57 Z2506 57)⟩,⟨⟨Z368,Z3932,Z368,Z368⟩,(R u7 Z1116 7),Z1880,Z2700⟩,⟨⟨Z575,Z4018,Z575,Z575⟩,Z1336,Z2034,Z2813⟩,⟨⟨Z746,Z4135,Z746,Z746⟩,(R u96 Z1522 96),(R (R Z2323 u105 105) u125 125),(R u122 Z3197 122)⟩⟩,⟨⟨⟨Z189,Z3641,Z189,Z189⟩,Z990,Z1769,(R u122 Z2584 122)⟩,⟨⟨(R u42 Z428 42),Z3959,(R u42 Z428 42),(R u42 Z428 42)⟩,(R u71 Z1152 71),(R u6 Z1918 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z622,(R Z4040 u112 112),Z622,Z622⟩,(R u26 Z1378 26),(R u57 Z2080 57),Z2845⟩,⟨⟨(R Z814 u145 145),Z4154,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1572,(R u42 Z2342 42),Z3317⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3749,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1032,Z1800,Z2630⟩,⟨⟨Z490,Z3975,Z490,Z490⟩,(R u96 Z1198 96),Z1952,Z2766⟩,⟨⟨(R u70 Z664 70),Z4074,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1419 96),(R (R (R Z2191 u44 44) u59 59) u171 171),Z2893⟩,⟨Z875,(R u96 Z1634 96),(R u63 Z2388 63),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3473,(R u65 Z23 65),(R u65 Z23 65)⟩,Z926,Z1693,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z312 71),Z3902,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1077 6),Z1846,Z2687⟩,⟨⟨Z528,Z4003,Z528,Z528⟩,(R u26 Z1281 26),(R u71 Z2003 71),Z2793⟩,⟨⟨(R u71 Z714 71),Z4111,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u26 Z1487 26),(R (R Z2275 u106 106) u112 112),(R u122 Z3092 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3585,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z973 u52 52) u148 148),(R Z1743 u106 106),Z2548⟩,⟨⟨(R u1 Z377 1),Z3941,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1124 7),Z1886,Z2707⟩,⟨⟨Z579,(R Z4024 u112 112),Z579,Z579⟩,(R (R Z1346 u59 59) u155 155),Z2043,Z2819⟩,⟨⟨(R u96 Z768 96),(R Z4140 u112 112),(R u96 Z768 96),(R u96 Z768 96)⟩,(R u63 Z1547 63),(R (R Z2328 u105 105) u125 125),Z3204⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3651,(R u6 Z257 6),(R u6 Z257 6)⟩,Z999,Z1775,Z2594⟩,⟨⟨(R u42 (R u26 Z437 26) 42),(R Z3963 u112 112),(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,Z1158,(R u6 Z1924 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z633,Z4044,Z633,Z633⟩,(R u26 Z1389 26),(R u42 Z2124 42),(R Z2857 u127 127)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4159,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u96 Z1616 96),(R u42 Z2348 42),Z3321⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3767,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1039,(R (R (R Z1820 u44 44) u52 52) u164 164),(R Z2643 u113 113)⟩,⟨⟨Z500,Z3981,Z500,Z500⟩,(R u96 Z1207 96),(R u7 Z1967 7),Z2771⟩,⟨⟨(R u70 Z673 70),Z4081,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1428,(R (R Z2196 u59 59) u171 171),Z2907⟩,⟨(R Z895 u90 90),(R u96 Z1638 96),(R u63 Z2394 63),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3501,(R u65 Z31 65),(R u65 Z31 65)⟩,Z933,Z1699,(R u57 Z2490 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3912,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1093 70),Z1850,Z2691⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4007,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),Z2016,Z2803⟩,⟨⟨(R u71 Z723 71),Z4126,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u26 Z1499 26),(R (R Z2297 u61 61) u173 173),Z3158⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3606,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z977 u52 52) u148 148),Z1748,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u1 Z386 1),Z3945,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1130 7),Z1895,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R Z602 u5 5),Z4028,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1365,(R Z2062 u112 112),(R u63 Z2824 63)⟩,⟨⟨Z792,(R Z4144 u112 112),Z792,Z792⟩,(R u63 Z1553 63),Z2332,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),Z3666,(R u6 (R (R Z264 u2 2) u5 5) 6),(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,Z1003,Z1783,Z2613⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z3967,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,(R Z1184 u32 32),(R u70 Z1940 70),Z2757⟩,⟨⟨(R u6 Z642 6),Z4065,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1400 u32 32),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z2863⟩,⟨⟨Z849,Z4165,Z849,Z849⟩,(R u96 Z1622 96),(R (R Z2376 u106 106) u112 112),Z3328⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3816,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1048,Z1826,Z2675⟩,⟨⟨Z506,Z3987,Z506,Z506⟩,(R u57 (R u26 Z1225 26) 57),(R u7 Z1974 7),Z2780⟩,⟨⟨(R u70 Z679 70),Z4085,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1451 u61 61) u157 157),(R (R Z2217 u105 105) u123 123),Z2911⟩,⟨Z900,(R u1 Z1647 1),(R u63 Z2401 63),Z3422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3443,(R u1 Z11 1),(R u1 Z11 1)⟩,Z911,(R u1 Z1656 1),(R (R Z2431 u112 112) u127 127)⟩,⟨⟨(R u71 Z301 71),Z3825,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1065 6),Z1833,Z2680⟩,⟨⟨Z516,Z3996,Z516,Z516⟩,(R u57 Z1234 57),(R u71 Z1991 71),Z2785⟩,⟨⟨(R u7 Z695 7),Z4104,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1476 u89 89) u125 125),Z2257,(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3524,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z945,(R Z1716 u2 2),(R u57 Z2502 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3926,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1103 70),(R Z1874 u5 5),Z2697⟩,⟨⟨Z562,Z4012,Z562,Z562⟩,Z1328,Z2025,(R u63 Z2808 63)⟩,⟨⟨(R u71 Z732 71),(R Z4132 u112 112),(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1511 96),Z2306,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3632,(R Z164 u2 2),(R Z164 u2 2)⟩,Z984,Z1760,(R u122 Z2581 122)⟩,⟨⟨Z421,Z3952,Z421,Z421⟩,(R u71 Z1146 71),(R u6 Z1912 6),Z2730⟩,⟨⟨Z616,Z4036,Z616,Z616⟩,(R (R Z1374 u89 89) u123 123),(R u57 (R u42 Z2074 42) 57),Z2838⟩,⟨⟨(R u1 Z806 1),Z4150,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 Z1565 96),Z2339,(R u96 Z3305 96)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3694,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1025 u5 5),Z1795,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z481,Z3972,Z481,Z481⟩,Z1193,(R u70 Z1949 70),Z2762⟩,⟨⟨(R u6 Z651 6),Z4071,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1410,Z2181,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u26 Z863 26),(R u96 Z1629 96),Z2383,Z3373⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3470,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z921,(R u65 Z1673 65),Z2439⟩,⟨⟨(R u71 Z309 71),Z3897,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1073 6),Z1839,Z2684⟩,⟨⟨Z525,(R Z4000 u112 112),Z525,Z525⟩,(R u26 Z1275 26),(R u71 Z1999 71),Z2790⟩,⟨⟨(R u7 Z703 7),Z4108,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2270 u106 106) u112 112),Z3052⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3551,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z950,Z1731,Z2511⟩,⟨⟨(R u1 Z370 1),Z3934,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1118 7),Z1881,Z2701⟩,⟨⟨Z576,Z4020,Z576,Z576⟩,Z1339,Z2035,(R u63 Z2814 63)⟩,⟨⟨Z752,Z4136,Z752,Z752⟩,(R u96 Z1523 96),(R Z2324 u105 105),Z3198⟩⟩,⟨⟨⟨Z190,Z3642,Z190,Z190⟩,Z992,Z1772,(R u122 Z2585 122)⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z3960,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,(R u71 Z1153 71),(R u6 Z1920 6),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z625,Z4041,Z625,Z625⟩,(R u26 Z1379 26),(R u57 Z2081 57),(R Z2853 u127 127)⟩,⟨⟨(R u65 Z821 65),Z4155,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1586 u127 127),Z2343,Z3318⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3754,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1034,Z1803,Z2639⟩,⟨⟨Z493,Z3976,Z493,Z493⟩,(R u96 Z1200 96),Z1958,Z2767⟩,⟨⟨(R u70 Z667 70),Z4075,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 Z1420 96),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2898⟩,⟨Z878,(R u96 Z1635 96),Z2389,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,(R u65 Z25 65),(R u65 Z25 65)⟩,Z928,(R u42 Z1695 42),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u71 Z313 71),Z3904,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1086 70),Z1847,Z2688⟩,⟨⟨Z532,Z4004,Z532,Z532⟩,(R u26 Z1283 26),(R u71 Z2004 71),Z2794⟩,⟨⟨(R u71 Z717 71),Z4123,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u26 Z1488 26),Z2276,(R u122 Z3093 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3598,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z974 u52 52) u148 148),(R Z1744 u106 106),Z2551⟩,⟨⟨(R u1 Z379 1),Z3942,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1126 7),Z1889,Z2712⟩,⟨⟨Z580,Z4025,Z580,Z580⟩,(R (R Z1347 u59 59) u155 155),Z2049,(R u63 Z2820 63)⟩,⟨⟨(R u96 Z771 96),(R Z4141 u112 112),(R u96 Z771 96),(R u96 Z771 96)⟩,(R u63 Z1549 63),Z2329,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3661,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1000,Z1777,Z2606⟩,⟨⟨(R u42 (R u26 Z440 26) 42),(R Z3964 u112 112),(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,Z1163,(R u6 Z1925 6),Z2753⟩,⟨⟨(R u6 Z635 6),Z4045,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u26 Z1390 26),(R u42 Z2126 42),(R Z2858 u127 127)⟩,⟨⟨Z845,Z4160,Z845,Z845⟩,(R u96 Z1618 96),Z2353,Z3323⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3769,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1041,(R (R (R Z1823 u44 44) u52 52) u164 164),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z501,Z3982,Z501,Z501⟩,Z1212,(R u7 Z1968 7),Z2776⟩,⟨⟨(R u70 Z674 70),(R Z4082 u112 112),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1430,Z2201,Z2908⟩,⟨(R Z896 u90 90),(R u96 Z1639 96),Z2395,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3505,(R u65 Z32 65),(R u65 Z32 65)⟩,Z935,(R u42 Z1701 42),(R u57 Z2493 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3916,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1097 70),Z1851,Z2692⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4008,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),Z2017,Z2804⟩,⟨⟨(R u71 Z726 71),Z4127,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u26 Z1500 26),(R (R Z2299 u61 61) u173 173),Z3178⟩⟩,⟨⟨⟨Z141,Z3609,Z141,Z141⟩,Z978,Z1749,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u65 Z396 65),Z3946,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1132 u151 151),(R Z1900 u69 69),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z609,Z4029,Z609,Z609⟩,(R (R Z1370 u89 89) u123 123),(R Z2063 u112 112),Z2829⟩,⟨⟨(R u1 Z795 1),(R Z4145 u112 112),(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1555 u32 32),(R u42 Z2334 42),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3668,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1004,Z1784,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z474,Z3968,Z474,Z474⟩,(R Z1187 u32 32),(R u70 Z1941 70),Z2758⟩,⟨⟨(R u6 Z644 6),Z4067,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u96 Z1406 96),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u26 Z854 26),(R u96 Z1623 96),(R (R Z2377 u106 106) u112 112),Z3351⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3817,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1051 u69 69),Z1828,Z2676⟩,⟨⟨Z507,Z3988,Z507,Z507⟩,(R u57 (R u26 Z1226 26) 57),(R u7 Z1976 7),Z2781⟩,⟨⟨Z682,Z4086,Z682,Z682⟩,(R (R Z1453 u61 61) u157 157),(R (R Z2219 u105 105) u123 123),(R u57 Z2926 57)⟩,⟨Z902,(R u1 Z1649 1),Z2404,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3445,(R u1 Z15 1),(R u1 Z15 1)⟩,Z913,(R u1 Z1658 1),(R (R Z2432 u112 112) u127 127)⟩,⟨⟨(R u71 Z302 71),Z3854,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1067 6),Z1834,Z2681⟩,⟨⟨Z519,Z3997,Z519,Z519⟩,(R u26 Z1271 26),(R u71 Z1993 71),Z2786⟩,⟨⟨(R u7 Z697 7),(R Z4105 u112 112),(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1477 u89 89) u125 125),Z2258,(R u122 (R u121 Z2974 121) 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3545,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z947,Z1720,(R u57 Z2503 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3928,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1105,(R Z1875 u5 5),Z2698⟩,⟨⟨Z563,Z4015,Z563,Z563⟩,Z1333,Z2028,(R u63 Z2811 63)⟩,⟨⟨Z735,Z4133,Z735,Z735⟩,Z1516,Z2311,(R u122 Z3195 122)⟩⟩,⟨⟨⟨Z187,Z3633,Z187,Z187⟩,Z986,Z1763,(R u122 Z2582 122)⟩,⟨⟨(R u26 Z424 26),Z3955,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u71 Z1148 71),(R u6 Z1914 6),Z2736⟩,⟨⟨Z618,Z4038,Z618,Z618⟩,Z1375,(R u57 Z2076 57),Z2839⟩,⟨⟨(R u1 Z808 1),Z4151,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u96 Z1566 96),(R u42 Z2340 42),(R u96 Z3308 96)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3696,(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1027 u5 5),Z1798,Z2626⟩,⟨⟨Z484,Z3973,Z484,Z484⟩,(R u96 Z1194 96),(R u70 Z1950 70),Z2764⟩,⟨⟨(R u6 Z653 6),Z4072,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1411,Z2183,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R Z868 u2 2),(R u96 Z1631 96),(R u63 Z2385 63),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3471,(R u65 Z21 65),(R u65 Z21 65)⟩,Z924,(R u65 Z1679 65),Z2444⟩,⟨⟨(R u71 Z310 71),Z3898,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1074 6),Z1842,Z2685⟩,⟨⟨Z526,Z4001,Z526,Z526⟩,(R u26 Z1277 26),(R u71 Z2000 71),Z2791⟩,⟨⟨(R u7 Z704 7),Z4109,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1481,(R (R Z2271 u106 106) u112 112),(R u122 Z3089 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3581,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z951,(R Z1741 u106 106),Z2541⟩,⟨⟨(R u1 Z373 1),Z3936,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1120 7),Z1883,Z2703⟩,⟨⟨Z577,Z4022,Z577,Z577⟩,(R (R Z1344 u59 59) u155 155),Z2038,(R u63 Z2815 63)⟩,⟨⟨(R Z760 u32 32),Z4137,(R Z760 u32 32),(R Z760 u32 32)⟩,(R Z1532 u90 90),(R (R Z2325 u105 105) u125 125),(R u122 Z3201 122)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3644,(R u6 Z255 6),(R u6 Z255 6)⟩,Z995,Z1773,(R u122 Z2587 122)⟩,⟨⟨(R u26 Z433 26),Z3961,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u71 Z1155 71),(R u6 Z1921 6),(R Z2750 u125 125)⟩,⟨⟨(R Z627 u69 69),Z4042,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1384,(R u57 Z2083 57),(R Z2854 u127 127)⟩,⟨⟨(R u65 Z824 65),Z4156,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1614 96),Z2345,Z3319⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3756,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1035,Z1806,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z495,Z3979,Z495,Z495⟩,Z1202,(R u7 Z1962 7),Z2768⟩,⟨⟨(R u70 Z668 70),Z4078,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1421,(R (R (R Z2194 u44 44) u59 59) u171 171),Z2903⟩,⟨Z884,(R u96 Z1636 96),(R u63 Z2390 63),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3491,(R u65 Z26 65),(R u65 Z26 65)⟩,Z929,Z1696,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3906,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1089 70),Z1848,Z2689⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4005,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u26 Z1286 26),Z2005,Z2800⟩,⟨⟨(R u71 Z720 71),(R Z4124 u112 112),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1490,Z2278,Z3096⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3602,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z975 u52 52) u148 148),(R Z1745 u106 106),Z2560⟩,⟨⟨(R u1 Z382 1),Z3943,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1127 7),Z1890,Z2713⟩,⟨⟨Z586,Z4026,Z586,Z586⟩,(R (R Z1348 u59 59) u155 155),(R Z2059 u112 112),(R u63 Z2821 63)⟩,⟨⟨(R u96 Z777 96),(R Z4142 u112 112),(R u96 Z777 96),(R u96 Z777 96)⟩,(R u63 Z1550 63),(R u42 Z2330 42),(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3663,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1001,Z1778,Z2607⟩,⟨⟨Z448,Z3965,Z448,Z448⟩,Z1170,(R u70 Z1935 70),Z2754⟩,⟨⟨(R u6 Z638 6),Z4046,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u26 Z1391 26),(R u42 Z2135 42),Z2859⟩,⟨⟨Z846,Z4162,Z846,Z846⟩,(R u96 Z1620 96),Z2363,Z3325⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3773,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1043,(R (R (R Z1824 u44 44) u52 52) u164 164),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z503,Z3985,Z503,Z503⟩,(R u57 (R u26 Z1220 26) 57),(R u7 Z1971 7),Z2777⟩,⟨⟨(R u70 Z676 70),Z4083,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1431,Z2203,Z2909⟩,⟨(R Z897 u90 90),Z1640,(R u63 Z2396 63),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3517,(R u65 Z33 65),(R u65 Z33 65)⟩,Z937,(R u42 Z1704 42),(R u57 Z2496 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3920,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1099 70),Z1852,Z2693⟩,⟨⟨Z558,Z4009,Z558,Z558⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),Z2019,Z2805⟩,⟨⟨(R u71 Z727 71),Z4128,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1505 u32 32),(R (R Z2300 u61 61) u173 173),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨Z161,Z3610,Z161,Z161⟩,Z979,Z1751,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u65 Z399 65),Z3949,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1139 71),(R Z1901 u69 69),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z610,Z4030,Z610,Z610⟩,(R (R Z1371 u89 89) u123 123),(R u57 (R u42 Z2067 42) 57),Z2833⟩,⟨⟨(R u1 Z798 1),Z4147,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1561 96),(R u42 Z2335 42),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3670,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1009,Z1786,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z477,Z3969,Z477,Z477⟩,(R Z1189 u32 32),(R u70 Z1944 70),Z2759⟩,⟨⟨(R u6 Z647 6),Z4068,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u96 Z1407 96),(R (R (R u42 Z2142 42) u58 58) u170 170),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u26 Z856 26),(R u96 Z1624 96),(R (R Z2378 u106 106) u112 112),Z3352⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3818,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1053 u69 69),Z1829,Z2677⟩,⟨⟨Z510,Z3991,Z510,Z510⟩,(R u57 Z1229 57),(R u7 Z1977 7),Z2782⟩,⟨⟨Z686,Z4087,Z686,Z686⟩,(R (R Z1454 u61 61) u157 157),(R (R Z2220 u105 105) u123 123),(R u57 Z2927 57)⟩,⟨Z903,(R u1 Z1650 1),Z2419,Z3425⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2293138 ok2293138)
