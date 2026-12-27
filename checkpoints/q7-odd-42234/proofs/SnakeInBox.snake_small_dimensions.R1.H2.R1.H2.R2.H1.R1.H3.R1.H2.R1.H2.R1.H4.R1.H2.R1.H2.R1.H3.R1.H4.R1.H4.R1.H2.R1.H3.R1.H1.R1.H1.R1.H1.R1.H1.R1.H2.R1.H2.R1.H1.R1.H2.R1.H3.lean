import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2314630 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 25233924152) (lf 155653) (lf 155653)) (node (lf 55528088969251) (lf 1089543) (lf 55528088969251) (lf 55528088969251)) (lf 1441185969646010400) (lf 140202833862863)) (node (node (lf 647215) (lf 3227913) (lf 647215) (lf 647215)) (node (lf 96218878664867) (lf 17046757502) (lf 96218878664867) (lf 96218878664867)) (lf 15638143173) (lf 55531981545509)) (node (node (lf 14429659287) (lf 3424565) (lf 14429659287) (lf 14429659287)) (node (lf 7583703085) (lf 139650460008506) (lf 7583703085) (lf 7583703085)) (lf 14966972615) (lf 59930565173291)) (node (node (lf 14832378013) (lf 3539297) (lf 14832378013) (lf 14832378013)) (lf 1531963) (lf 15101272279) (lf 69826438324303))) (node (node (node (lf 1597587) (lf 208915598639164) (lf 1597587) (lf 1597587)) (node (lf 56627600613411) (lf 1785861) (lf 56627600613411) (lf 56627600613411)) (lf 15235342531) (lf 53332689952801)) (node (node (lf 663569) (lf 3195157) (lf 663569) (lf 663569)) (node (lf 4094009387) (lf 15302008932) (lf 4094009387) (lf 4094009387)) (lf 120410282221763) (lf 1062977070777794724)) (node (node (lf 101715631349911) (lf 3522881) (lf 101715631349911) (lf 101715631349911)) (node (lf 3959840787) (lf 131955757547606) (lf 3959840787) (lf 3959840787)) (lf 16175079633) (lf 1071986469458690250)) (node (node (lf 86441664369572614550798358) (lf 3441003) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 855787295844155546) (lf 9150593986187843240088) (lf 131407411994831))) (node (node (node (lf 581639) (lf 140754603065534) (lf 581639) (lf 581639)) (node (lf 26940786663461) (lf 17046683653) (lf 26940786663461) (lf 26940786663461)) (lf 15369674949) (lf 141302345474209)) (node (node (lf 10403094675) (lf 3391773) (lf 10403094675) (lf 10403094675)) (node (lf 12684992677) (lf 117657945423896) (lf 12684992677) (lf 12684992677)) (lf 6241755205) (lf 127008828350631)) (node (node (lf 32437673631771) (lf 3293515) (lf 32437673631771) (lf 32437673631771)) (node (lf 1387141673934684180) (lf 136354475212896) (lf 1387141673934684180) (lf 1387141673934684180)) (lf 12544200348022960848916) (lf 62129722662989)) (node (node (lf 2214830105) (lf 3359091) (lf 2214830105) (lf 2214830105)) (lf 8389107741) (lf 68725718556749) (lf 62129722499121))) (node (node (node (lf 9887797121271134814212) (lf 3219847) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 97318121808009) (lf 1785991) (lf 97318121808009) (lf 97318121808009)) (lf 127008023044291) (lf 7181459523)) (node (node (lf 117108257235091) (lf 3375401) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702695) (lf 126455112319016) (lf 11879702695) (lf 11879702695)) (lf 5436465223) (lf 15638257833)) (node (node (lf 1286173) (lf 3490135) (lf 1286173) (lf 1286173)) (node (lf 1515577) (lf 15704490090) (lf 1515577) (lf 1515577)) (lf 1540282755446358038) (lf 1080994218402152652)) (node (node (lf 3422871587) (lf 3375485) (lf 3422871587) (lf 3422871587)) (lf 12819325087) (lf 53332690001999) (lf 141303419314353)))) (node (node (node (node (lf 548871) (lf 141303956185273) (lf 548871) (lf 548871)) (node (lf 6778331173) (lf 1089553) (lf 6778331173) (lf 6778331173)) (lf 1597507) (lf 122610245099679)) (node (node (lf 1695889) (lf 3244301) (lf 1695889) (lf 1695889)) (node (lf 129204227498147) (lf 11275477032) (lf 129204227498147) (lf 129204227498147)) (lf 972891882010476680) (lf 1603336999258325028)) (node (node (lf 14429708439) (lf 3359035) (lf 14429708439) (lf 14429708439)) (node (lf 132503030849709) (lf 125358553464916) (lf 132503030849709) (lf 132503030849709)) (lf 1712209) (lf 109411845445267746617638954)) (node (node (lf 8117414157133615939732) (lf 3424613) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11584834534455803985946) (lf 14564384921) (lf 110620845065368920025317422))) (node (node (node (lf 73733) (lf 2089087) (lf 73733) (lf 73733)) (node (lf 96218610196643) (lf 15301640197) (lf 96218610196643) (lf 96218610196643)) (lf 46734412128323) (lf 1585320401457250336)) (node (node (lf 1712273) (lf 3211543) (lf 1712273) (lf 1712273)) (node (lf 7315267629) (lf 15704662122) (lf 7315267629) (lf 7315267629)) (lf 129206509461699) (lf 1612349146651181126)) (node (node (lf 88520954912905) (lf 3490115) (lf 88520954912905) (lf 88520954912905)) (node (lf 12550824099) (lf 15034171488) (lf 12550824099) (lf 12550824099)) (lf 5704933395) (lf 1071985919098699946)) (node (node (lf 14966595743) (lf 3309933) (lf 14966595743) (lf 14966595743)) (lf 499771) (lf 122610245001371) (lf 140203773452495))) (node (node (node (lf 1630343) (lf 141304358969585) (lf 1630343) (lf 1630343)) (node (lf 31339370061861) (lf 1187975) (lf 31339370061861) (lf 31339370061861)) (lf 47834057990211) (lf 9445746397716005191840)) (node (node (lf 12013756563) (lf 3211553) (lf 12013756563) (lf 12013756563)) (node (lf 1433647) (lf 126454038577176) (lf 1433647) (lf 1433647)) (lf 13758980293) (lf 1044962122311188646)) (node (node (lf 87421711769747) (lf 3342673) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416606359) (lf 128658162139236) (lf 12416606359) (lf 12416606359)) (lf 121510330671253) (lf 68726792429645)) (node (node (lf 87046200935750735069642768) (lf 3506547) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 12685099164) (lf 12839492372788570325020) (lf 1657386792661942320))) (node (node (node (lf 1286277) (lf 3285391) (lf 1286277) (lf 1286277)) (node (lf 8560118009301034123428) (lf 15301927012) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 14564253893) (lf 15772459235)) (node (node (lf 954848892909928580) (lf 3522857) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819226795) (lf 11275305000) (lf 12819226795) (lf 12819226795)) (lf 6375989323) (lf 16712016101)) (node (node (lf 2214830101) (lf 3277149) (lf 2214830101) (lf 2214830101)) (node (lf 3825541145) (lf 139654083887216) (lf 3825541145) (lf 3825541145)) (lf 122610110881991) (lf 1080994217999302828)) (node (node (lf 11208532131) (lf 3473789) (lf 11208532131) (lf 11208532131)) (lf 17114325167) (lf 69825498701855) (lf 9445818464107209818288)))) (node (node (node (node (lf 9518817198302440767492) (lf 140754200363192) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905424130211) (lf 11274616837) (lf 125905424130211) (lf 125905424130211)) (lf 6644342851) (lf 140202699579551)) (node (node (lf 1433759) (lf 3162383) (lf 1433759) (lf 1433759)) (node (lf 129205167055019) (lf 14228267092) (lf 129205167055019) (lf 129205167055019)) (lf 1044953874766004360) (lf 128108474425541)) (node (node (lf 18143619768329) (lf 3162431) (lf 18143619768329) (lf 18143619768329)) (node (lf 1080961229026328720) (lf 136353669906516) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 12396716465226540220432) (lf 131407546245323)) (node (node (lf 4228128799) (lf 3359079) (lf 4228128799) (lf 4228128799)) (lf 103916399648939) (lf 123709622493337) (lf 132507192090831))) (node (node (node (lf 1122437) (lf 210015244501054) (lf 1122437) (lf 1122437)) (node (lf 127005338443943) (lf 15704342533) (lf 127005338443943) (lf 127005338443943)) (lf 11953868503918561476612) (lf 141302345490653)) (node (node (lf 3422724115) (lf 3408153) (lf 3422724115) (lf 3422724115)) (node (lf 90673421238059478307651620) (lf 16644186232) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1053955576194228418) (lf 1612349146650951718)) (node (node (lf 101715631349897) (lf 3342661) (lf 101715631349897) (lf 101715631349897)) (node (lf 3825623061) (lf 16107913328) (lf 3825623061) (lf 3825623061)) (lf 1744981) (lf 62129722712141)) (node (node (lf 12819095703) (lf 3285391) (lf 12819095703) (lf 12819095703)) (lf 4094124061) (lf 120960977551514) (lf 8855513644349823500462))) (node (node (node (lf 11342651529) (lf 141304291852528) (lf 11342651529) (lf 11342651529)) (node (lf 10920688686960707141640) (lf 11275395112) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 12027736546106338197510) (lf 1859683)) (node (node (lf 46730922074131) (lf 3178789) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449485359) (lf 10201563160) (lf 7449485359) (lf 7449485359)) (lf 14832771277) (lf 136904835916005)) (node (node (lf 120407060603027) (lf 3424597) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819259543) (lf 139653278580836) (lf 12819259543) (lf 12819259543)) (lf 118761551593620) (lf 110016824868412175078228012)) (node (node (lf 1008894837821505680) (lf 3408249) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 4228341791) (lf 121510733455565) (lf 132507192074449))) (node (node (node (lf 1679517) (lf 3416479) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034107016) (lf 15704580202) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 15638077639) (lf 15504007363)) (node (node (lf 47830836387863) (lf 3260715) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040583343) (lf 14631256122) (lf 16040583343) (lf 16040583343)) (lf 7449862223) (lf 136905372803241)) (node (node (lf 6241361941) (lf 3277151) (lf 6241361941) (lf 6241361941)) (lf 8120639529) (lf 122060287959190) (lf 62129856929871)) (node (node (lf 11476983971) (lf 3383707) (lf 11476983971) (lf 11476983971)) (lf 4228358193) (lf 12913288357932668928030) (lf 811059)))) (node (node (node (node (lf 1204359) (lf 1153058409375531192) (lf 1204359) (lf 1204359)) (node (lf 1026913085091496068) (lf 14227767301) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 13356277955) (lf 9371950412022486253726)) (node (node (lf 1187857) (lf 3293455) (lf 1187857) (lf 1187857)) (node (lf 1053944578930204834) (lf 1786001) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1486246156383649867) (lf 1062977070778040516)) (node (node (lf 10330428900450345598984) (lf 3408193) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 483379) (lf 123159664394326) (lf 483379) (lf 483379)) (lf 132506252353743) (lf 131407411962059)) (node (node (lf 6375596059) (lf 3506535) (lf 6375596059) (lf 6375596059)) (lf 105015911211163) (lf 16711950553) (lf 132507192058031))) (node (node (node (lf 1105927) (lf 141304358887615) (lf 1105927) (lf 1105927)) (node (lf 15503515811) (lf 16643981317) (lf 15503515811) (lf 15503515811)) (lf 125907840311491) (lf 141302345490641)) (node (node (lf 5570224147) (lf 3162395) (lf 5570224147) (lf 5570224147)) (node (lf 15906218155) (lf 17046839422) (lf 15906218155) (lf 15906218155)) (lf 7315497035) (lf 131407277777095)) (node (node (lf 7969822186296669536392) (lf 3342663) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4093943829) (lf 125359358771296) (lf 4093943829) (lf 4093943829)) (lf 51132995510293) (lf 59930565189677)) (node (node (lf 1318945) (lf 3441009) (lf 1318945) (lf 1318945)) (lf 499757) (lf 68725987057749) (lf 1974385))) (node (node (node (lf 630801) (lf 141303889133792) (lf 630801) (lf 630801)) (node (lf 92919941079177) (lf 14228185172) (lf 92919941079177) (lf 92919941079177)) (lf 14430101703) (lf 6778806307)) (node (node (lf 46731190542357) (lf 3211559) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243495) (lf 117659019165736) (lf 4228243495) (lf 4228243495)) (lf 15906611405) (lf 16175145191)) (node (node (lf 120409073901723) (lf 3359063) (lf 120409073901723) (lf 120409073901723)) (node (lf 104465954128022) (lf 15436054630) (lf 104465954128022) (lf 104465954128022)) (lf 52232641470535) (lf 130307900350669)) (node (node (lf 2617548835) (lf 3506553) (lf 2617548835) (lf 2617548835)) (lf 69823216705583) (lf 1008927827197264028) (lf 132507057856721))) (node (node (node (lf 385041) (lf 3547567) (lf 385041) (lf 385041)) (node (lf 58827831861283) (lf 16644104312) (lf 58827831861283) (lf 58827831861283)) (lf 15637995657) (lf 8634112179769926238370)) (node (node (lf 10268893331) (lf 3211569) (lf 10268893331) (lf 10268893331)) (node (lf 62125695688745) (lf 128655343566906) (lf 62125695688745) (lf 62125695688745)) (lf 16040730831) (lf 1925227)) (node (node (lf 10537361557) (lf 3408225) (lf 10537361557) (lf 10537361557)) (lf 16711622825) (lf 123709622509781) (lf 69826572574799)) (node (node (lf 15235113123) (lf 3506559) (lf 15235113123) (lf 15235113123)) (lf 4228259873) (lf 123710025195679) (lf 1851570))))) (node (node (node (node (node (lf 548869) (lf 25233924152) (lf 548869) (lf 548869)) (node (lf 6778298403) (lf 1106053) (lf 6778298403) (lf 6778298403)) (lf 1441185969645944864) (lf 140202833862815)) (node (node (lf 9961593105864873607174) (lf 3326217) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102816082665643) (lf 10200743953) (lf 102816082665643) (lf 102816082665643)) (lf 15637979273) (lf 59930162274341)) (node (node (lf 10671546515) (lf 3473717) (lf 10671546515) (lf 10671546515)) (node (lf 7583703081) (lf 117661971955796) (lf 7583703081) (lf 7583703081)) (lf 16040714439) (lf 61030076801067)) (node (node (lf 12684861589) (lf 3309923) (lf 12684861589) (lf 12684861589)) (lf 33539064487979) (lf 136904298930391) (lf 69826438324271))) (node (node (node (lf 1597603) (lf 1711436585126035516) (lf 1597603) (lf 1597603)) (node (lf 56628003282983) (lf 1785989) (lf 56628003282983) (lf 56628003282983)) (lf 15235375299) (lf 1585320401457348688)) (node (node (lf 1187977) (lf 3227925) (lf 1187977) (lf 1187977)) (node (lf 7315234859) (lf 15435874321) (lf 7315234859) (lf 7315234859)) (lf 129206375243971) (lf 1892455)) (node (node (lf 119307817394327) (lf 3547567) (lf 119307817394327) (lf 119307817394327)) (node (lf 1532083) (lf 136353804124246) (lf 1532083) (lf 1532083)) (lf 8855446076609906966672) (lf 1071986469458690218)) (node (node (lf 10805829787) (lf 3457387) (lf 10805829787) (lf 10805829787)) (lf 846779546229620890) (lf 122610379350219) (lf 131407411994799))) (node (node (node (lf 1122439) (lf 140754602934462) (lf 1122439) (lf 1122439)) (node (lf 31338833174565) (lf 17046741118) (lf 31338833174565) (lf 31338833174565)) (lf 125908377247941) (lf 141302345441489)) (node (node (lf 12013707411) (lf 3522845) (lf 12013707411) (lf 12013707411)) (node (lf 15906218149) (lf 14630977560) (lf 15906218149) (lf 15906218149)) (lf 7315497029) (lf 131407143297191)) (node (node (lf 32437673615379) (lf 3342667) (lf 32437673615379) (lf 32437673615379)) (node (lf 1387141674337337364) (lf 15033401440) (lf 1387141674337337364) (lf 1387141674337337364)) (lf 1531274456545656852) (lf 62129722662957)) (node (node (lf 53328528777241) (lf 3391859) (lf 53328528777241) (lf 53328528777241)) (lf 8389107757) (lf 68725718556701) (lf 1657386792662171728))) (node (node (node (lf 1286289) (lf 3227907) (lf 1286289) (lf 1286289)) (node (lf 128105521160357) (lf 15033171975) (lf 128105521160357) (lf 128105521160357)) (lf 127008023109831) (lf 7181459491)) (node (node (lf 117108525670547) (lf 3408169) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819243183) (lf 128654135607336) (lf 12819243183) (lf 12819243183)) (lf 6376005711) (lf 136905372803301)) (node (node (lf 2214830107) (lf 3539287) (lf 2214830107) (lf 2214830107)) (node (lf 466985) (lf 139653681234026) (lf 466985) (lf 466985)) (lf 1540278906820018198) (lf 1080994218402152620)) (node (node (lf 3422904355) (lf 3391869) (lf 3422904355) (lf 3422904355)) (lf 17114325179) (lf 69825498701911) (lf 9445818464107210014928)))) (node (node (node (node (lf 286739) (lf 141303956054201) (lf 286739) (lf 286739)) (node (lf 6778363941) (lf 1187973) (lf 6778363941) (lf 6778363941)) (lf 4765294659) (lf 140202699612367)) (node (node (lf 1302663) (lf 3260685) (lf 1302663) (lf 1302663)) (node (lf 129205167038635) (lf 12482723857) (lf 129205167038635) (lf 129205167038635)) (lf 1044949476048404616) (lf 13134568224772871192612)) (node (node (lf 7895918115861830975622) (lf 3391803) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030849705) (lf 126458065109076) (lf 132503030849705) (lf 132503030849705)) (lf 62128917192783) (lf 13355938164705535279146)) (node (node (lf 1302559) (lf 3457381) (lf 1302559) (lf 1302559)) (lf 11584825526706189451290) (lf 136903762043033) (lf 110621361578709332567638062))) (node (node (node (lf 172037) (lf 69826438225983) (lf 172037) (lf 172037)) (node (lf 11342766243) (lf 15301910628) (lf 11342766243) (lf 11342766243)) (lf 55530505150531) (lf 1585320401323032608)) (node (node (lf 1204243) (lf 3227927) (lf 1204243) (lf 1204243)) (node (lf 4094009381) (lf 16107044881) (lf 4094009381) (lf 4094009381)) (lf 129207314800843) (lf 1612349146651181094)) (node (node (lf 101715631349909) (lf 3178821) (lf 101715631349909) (lf 101715631349909)) (node (lf 12550824083) (lf 15302606948) (lf 12550824083) (lf 12550824083)) (lf 5839151171) (lf 1941613)) (node (node (lf 10671579287) (lf 3342701) (lf 10671579287) (lf 10671579287)) (lf 4094124077) (lf 122060556427466) (lf 140203773452463))) (node (node (node (lf 1122313) (lf 141304358969569) (lf 1122313) (lf 1122313)) (node (lf 26940786647049) (lf 10200743943) (lf 26940786647049) (lf 26940786647049)) (lf 56630687883331) (lf 9445746397716005126304)) (node (node (lf 801725406134829203) (lf 3277089) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 3288719403) (lf 128653061865496) (lf 3288719403) (lf 3288719403)) (lf 14832738507) (lf 1071984270166769830)) (node (node (lf 102815008792731) (lf 3227987) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819308711) (lf 131956697071716) (lf 12819308711) (lf 12819308711)) (lf 120960776315076) (lf 68726792429613)) (node (node (lf 123705863954585) (lf 3539315) (lf 123705863954585) (lf 123705863954585)) (lf 12684984476) (lf 123709890978005) (lf 1657386792527724592))) (node (node (node (lf 1417349) (lf 3293443) (lf 1417349) (lf 1417349)) (node (lf 8560081976655523119240) (lf 15435874311) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15637995717) (lf 15369789635)) (node (node (lf 954848893111279748) (lf 3162411) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 16040452267) (lf 139649252048936) (lf 16040452267) (lf 16040452267)) (lf 7449731147) (lf 136904835899561)) (node (node (lf 4093911069) (lf 3342685) (lf 4093911069) (lf 4093911069)) (node (lf 8120639529) (lf 16644014200) (lf 8120639529) (lf 8120639529)) (lf 122610110881943) (lf 1957999)) (node (node (lf 11476967587) (lf 3506557) (lf 11476967587) (lf 11476967587)) (lf 17114325151) (lf 69825364418639) (lf 9445818464106941382832)))) (node (node (node (node (lf 1204357) (lf 140754200232120) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 11275378728) (lf 125905692565667) (lf 125905692565667)) (lf 5570617411) (lf 8265145767599913156766)) (node (node (lf 1695903) (lf 3211535) (lf 1695903) (lf 1695903)) (node (lf 129205167022243) (lf 14362001425) (lf 129205167022243) (lf 129205167022243)) (lf 1663051) (lf 130307497681093)) (node (node (lf 18143619751945) (lf 3309887) (lf 18143619751945) (lf 18143619751945)) (node (lf 1080961229026295952) (lf 14228095060) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 14027448525) (lf 130307900334283)) (node (node (lf 6375612447) (lf 3408231) (lf 6375612447) (lf 6375612447)) (lf 103916399648923) (lf 16711885013) (lf 132507192090799))) (node (node (node (lf 1220741) (lf 1720444884026638398) (lf 1220741) (lf 1220741)) (node (lf 15503532199) (lf 15704563818) (lf 15503532199) (lf 15503532199)) (lf 11953940561512599404548) (lf 123710025179345)) (node (node (lf 5570207763) (lf 3424537) (lf 5570207763) (lf 5570207763)) (node (lf 11879686315) (lf 1015825) (lf 11879686315) (lf 11879686315)) (lf 1679437) (lf 13208364209366475784230)) (node (node (lf 119309428072601) (lf 3162439) (lf 119309428072601) (lf 119309428072601)) (node (lf 4094058533) (lf 16644784248) (lf 4094058533) (lf 4094058533)) (lf 51132995625029) (lf 62129722712109)) (node (node (lf 14966579351) (lf 3309935) (lf 14966579351) (lf 14966579351)) (lf 8389107771) (lf 122060489179290) (lf 9372026984762365821102))) (node (node (node (lf 6198790635083801870468) (lf 141304291852512) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10920724715757726105608) (lf 12482723847) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 13893165251) (lf 6913040483)) (node (node (lf 46731190509587) (lf 3227941) (lf 46731190509587) (lf 46731190509587)) (node (lf 3154468903) (lf 139648178307096) (lf 3154468903) (lf 3154468903)) (lf 15906513101) (lf 15638257893)) (node (node (lf 120409073885339) (lf 3473749) (lf 120409073885339) (lf 120409073885339)) (node (lf 12013854871) (lf 128658296356966) (lf 12013854871) (lf 12013854871)) (lf 120960574849172) (lf 132507057873125)) (node (node (lf 1008894837821472912) (lf 3424633) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 8523341883) (lf 121510733455517) (lf 132507192074417))) (node (node (node (lf 1679533) (lf 3449251) (lf 1679533) (lf 1679533)) (node (lf 1400875) (lf 16107044871) (lf 1400875) (lf 1400875)) (lf 14027382921) (lf 15504007331)) (node (node (lf 47830836371475) (lf 3309867) (lf 47830836371475) (lf 47830836371475)) (node (lf 8781505959783715651750) (lf 123157785346106) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14027448523) (lf 16175145129)) (node (node (lf 6241624093) (lf 3318163) (lf 6241624093) (lf 6241624093)) (lf 8120639513) (lf 118761685827734) (lf 69826572574823)) (node (node (lf 12013854883) (lf 3408255) (lf 12013854883) (lf 12013854883)) (lf 4228358177) (lf 123710025195735) (lf 679987)))) (node (node (node (node (lf 1335431) (lf 68726792364093) (lf 1335431) (lf 1335431)) (node (lf 1026915284114751620) (lf 14228168788) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 13624713411) (lf 1843297)) (node (node (lf 139273) (lf 3326223) (lf 139273) (lf 139273)) (node (lf 1417261) (lf 15033171985) (lf 1417261) (lf 1417261)) (lf 113813212455107) (lf 1062977070778040484)) (node (node (lf 10330428900450345582600) (lf 3440961) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 417827) (lf 125358687682646) (lf 417827) (lf 417827)) (lf 15101206733) (lf 131407411962027)) (node (node (lf 4228112407) (lf 3539303) (lf 4228112407) (lf 4228112407)) (lf 102816351084699) (lf 15101272217) (lf 140203907735759))) (node (node (node (lf 73735) (lf 141304358756543) (lf 73735) (lf 73735)) (node (lf 15503581351) (lf 16644087928) (lf 15503581351) (lf 15503581351)) (lf 125908377182403) (lf 141302345490593)) (node (node (lf 5570256915) (lf 3195163) (lf 5570256915) (lf 5570256915)) (node (lf 11879686309) (lf 92369177608216) (lf 11879686309) (lf 11879686309)) (lf 5436448837) (lf 131407277777063)) (node (node (lf 7969822190145161576584) (lf 3162443) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1387141674337452068) (lf 126458870415456) (lf 1387141674337452068) (lf 1387141674337452068)) (lf 1531274456545771588) (lf 68726792478797)) (node (node (lf 2214846489) (lf 3457393) (lf 2214846489) (lf 2214846489)) (lf 499741) (lf 53332555767837) (lf 62129856946257))) (node (node (node (lf 368669) (lf 3162371) (lf 368669) (lf 368669)) (node (lf 128104984289447) (lf 14362001415) (lf 128104984289447) (lf 128104984289447)) (lf 15503843527) (lf 7181492323)) (node (node (lf 5704458261) (lf 3227943) (lf 5704458261) (lf 5704458261)) (node (lf 7449468967) (lf 14631108648) (lf 7449468967) (lf 7449468967)) (lf 8707854109071898132676) (lf 132506789404841)) (node (node (lf 120409073868947) (lf 3408215) (lf 120409073868947) (lf 120409073868947)) (node (lf 101167016493206) (lf 139653412798566) (lf 101167016493206) (lf 101167016493206)) (lf 52232641372183) (lf 130307900350637)) (node (node (lf 2885984291) (lf 3539321) (lf 2885984291) (lf 2885984291)) (lf 69823216705567) (lf 995415378645057692) (lf 141303419347153))) (node (node (node (lf 647185) (lf 3383707) (lf 647185) (lf 647185)) (node (lf 10994520702001000833058) (lf 1015815) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14564335813) (lf 1876069)) (node (node (lf 118207768879251) (lf 3309873) (lf 118207768879251) (lf 118207768879251)) (node (lf 7583703087) (lf 131953878499386) (lf 7583703087) (lf 7583703087)) (lf 13893198023) (lf 61030211084387)) (node (node (lf 12684861595) (lf 3440993) (lf 12684861595) (lf 12684861595)) (lf 16711622809) (lf 14564384981) (lf 69826572574767)) (node (node (lf 8338730055520019054755) (lf 3539327) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4094107681) (lf 123710025162959) (lf 2039929))))) (node (node (node (node (node (lf 155655) (lf 25233924152) (lf 155655) (lf 155655)) (node (lf 3020234789) (lf 139269) (lf 3020234789) (lf 3020234789)) (lf 1441185969377509408) (lf 122610245099727)) (node (node (lf 1302673) (lf 3178765) (lf 1302673) (lf 1302673)) (node (lf 129204361732267) (lf 10201735192) (lf 129204361732267) (lf 129204361732267)) (lf 15638143185) (lf 1603340847750594628)) (node (node (lf 118208171532435) (lf 3506485) (lf 118208171532435) (lf 118208171532435)) (node (lf 91882494582086001678942224) (lf 14631469140) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 16040845519) (lf 13355938164705535475786)) (node (node (lf 14832345237) (lf 3375461) (lf 14832345237) (lf 14832345237)) (lf 11584834534455804051498) (lf 123709622509721) (lf 69826438291535))) (node (node (node (lf 873787397950718084) (lf 1711436585126035516) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628003266595) (lf 15033171973) (lf 56628003266595) (lf 56628003266595)) (lf 1017924579749298371) (lf 1585320401457348640)) (node (node (lf 1319057) (lf 3277077) (lf 1319057) (lf 1319057)) (node (lf 3288703013) (lf 15436226662) (lf 3288703013) (lf 3288703013)) (lf 129207314784459) (lf 61029808365639)) (node (node (lf 101715094462601) (lf 3359043) (lf 101715094462601) (lf 101715094462601)) (node (lf 1466531) (lf 14362312790) (lf 1466531) (lf 1466531)) (lf 5839167571) (lf 1071986469458493610)) (node (node (lf 10805829783) (lf 3178861) (lf 10805829783) (lf 10805829783)) (lf 855786745484361882) (lf 122610379350171) (lf 140203773485263))) (node (node (node (lf 1237127) (lf 1153061708313116862) (lf 1237127) (lf 1237127)) (node (lf 31339370061863) (lf 1187847) (lf 31339370061863) (lf 31339370061863)) (lf 8412670172895966150788) (lf 9445746397716005191888)) (node (node (lf 10403111059) (lf 3440927) (lf 10403111059) (lf 10403111059)) (node (lf 15906349229) (lf 123155503644696) (lf 15906349229) (lf 15906349229)) (lf 7315628109) (lf 1071984270166999238)) (node (node (lf 1270031589472165906) (lf 3178833) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 12819308723) (lf 139653010145376) (lf 12819308723) (lf 12819308723)) (lf 121510599237829) (lf 68727060930637)) (node (node (lf 6509830173) (lf 3424627) (lf 6509830173) (lf 6509830173)) (lf 8389107741) (lf 12839366271999003951132) (lf 1657386792662171696))) (node (node (node (lf 1417361) (lf 3252619) (lf 1417361) (lf 1417361)) (node (lf 101716705222793) (lf 15033491552) (lf 101716705222793) (lf 101716705222793)) (lf 8486466157489704943750) (lf 106993846205060452603936802)) (node (node (lf 117108525703317) (lf 3424553) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040468655) (lf 131952670539816) (lf 16040468655) (lf 16040468655)) (lf 7449747535) (lf 16175145189)) (node (node (lf 1946378261) (lf 3178845) (lf 1946378261) (lf 1946378261)) (node (lf 466969) (lf 136355548954736) (lf 466969) (lf 466969)) (lf 1540282755446259734) (lf 1080994218401956012)) (node (node (lf 6644129827) (lf 3416479) (lf 6644129827) (lf 6644129827)) (lf 140200551866543) (lf 53332690001951) (lf 9445818464107210014896)))) (node (node (node (node (lf 548883) (lf 136904835801273) (lf 548883) (lf 548883)) (node (lf 88255274378863047984037892) (lf 10200743941) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 5033730115) (lf 140202699612319)) (node (node (lf 1433735) (lf 3293453) (lf 1433735) (lf 1433735)) (node (lf 102816082649251) (lf 12483436602) (lf 102816082649251) (lf 102816082649251)) (lf 1044953874094915720) (lf 1603340847750348836)) (node (node (lf 1253401) (lf 3440955) (lf 1253401) (lf 1253401)) (node (lf 132503030833321) (lf 128657088397396) (lf 132503030833321) (lf 132503030833321)) (lf 62128917192781) (lf 13355929156955920744490)) (node (node (lf 2214846491) (lf 3506533) (lf 2214846491) (lf 2214846491)) (lf 11584834533905444192282) (lf 15101272277) (lf 132507192090855))) (node (node (node (lf 303109) (lf 210015244632158) (lf 303109) (lf 303109)) (node (lf 127004935774371) (lf 15435874309) (lf 127004935774371) (lf 127004935774371)) (lf 55531042021443) (lf 123710025212121)) (node (node (lf 1543675923) (lf 3277079) (lf 1543675923) (lf 1543675923)) (node (lf 7315234853) (lf 16107315312) (lf 7315234853) (lf 7315234853)) (lf 129207314768067) (lf 13208364209366475784230)) (node (node (lf 101715094446217) (lf 3195205) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094107699) (lf 15436824678) (lf 4094107699) (lf 4094107699)) (lf 5839151123) (lf 62129722712165)) (node (node (lf 12819095707) (lf 3211631) (lf 12819095707) (lf 12819095707)) (lf 8389107771) (lf 122060556427418) (lf 9372026984762366017742))) (node (node (node (lf 9739988966106397196292) (lf 141304358904033) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 89462576903014139050622984) (lf 10201653272) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 56630687948871) (lf 9445746397715736690848)) (node (node (lf 1220629) (lf 3359011) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 131951596797976) (lf 3288719399) (lf 3288719399)) (lf 15906480331) (lf 1071983720075411622)) (node (node (lf 120407194837147) (lf 3375445) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819308695) (lf 136354743648356) (lf 12819308695) (lf 12819308695)) (lf 990910679573102740) (lf 110016382146554406048989228)) (node (node (lf 123705863938201) (lf 3252619) (lf 123705863938201) (lf 123705863938201)) (lf 1564735) (lf 123709890977997) (lf 141303419363565))) (node (node (node (lf 1679493) (lf 3326211) (lf 1679493) (lf 1679493)) (node (lf 8560118005452542083208) (lf 15436144742) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13356277897) (lf 15369789603)) (node (node (lf 1237015) (lf 3195179) (lf 1237015) (lf 1237015)) (node (lf 12819226791) (lf 116560715481146) (lf 12819226791) (lf 12819226791)) (lf 6375989319) (lf 15638241449)) (node (node (lf 6241394717) (lf 3162463) (lf 6241394717) (lf 6241394717)) (node (lf 8120639513) (lf 139654620758136) (lf 8120639513) (lf 8120639513)) (lf 122609976533143) (lf 62129856929895)) (node (node (lf 12013838499) (lf 3539325) (lf 12013838499) (lf 12013838499)) (lf 1144019321196232862) (lf 69825364418591) (lf 9445818463007429755056)))) (node (node (node (node (lf 1335429) (lf 136904768684216) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 12482723845) (lf 125905692598437) (lf 125905692598437)) (lf 6644359235) (lf 9371954918371161129118)) (node (node (lf 1695919) (lf 3244303) (lf 1695919) (lf 1695919)) (node (lf 837765199746654370) (lf 14362484822) (lf 837765199746654370) (lf 837765199746654370)) (lf 58829174300739) (lf 130307766132933)) (node (node (lf 10330428900450345598996) (lf 3350935) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1080961228892078224) (lf 139652204838996) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 15101206735) (lf 130307900334251)) (node (node (lf 2080595991) (lf 3424615) (lf 2080595991) (lf 2080595991)) (lf 103916399583387) (lf 14564368537) (lf 140203907735783))) (node (node (node (lf 1351813) (lf 1720444884026638398) (lf 1351813) (lf 1351813)) (node (lf 11745419427) (lf 16107044869) (lf 11745419427) (lf 11745419427)) (lf 14295802051) (lf 141302345490649)) (node (node (lf 1812127763) (lf 3490073) (lf 1812127763) (lf 1812127763)) (node (lf 11611234469) (lf 1187964) (lf 11611234469) (lf 11611234469)) (lf 5167996997) (lf 128108608643271)) (node (node (lf 6789122479188201341064) (lf 3211591) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3422855189) (lf 1785980) (lf 3422855189) (lf 3422855189)) (lf 51132995624981) (lf 68726792478821)) (node (node (lf 14966841503) (lf 3375473) (lf 14966841503) (lf 14966841503)) (lf 68723570860077) (lf 1810525) (lf 9372026984762097385646))) (node (node (node (lf 237585) (lf 141304291786976) (lf 237585) (lf 237585)) (node (lf 10920724719606218145800) (lf 12483354682) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 14430036163) (lf 7181475939)) (node (node (lf 5704425491) (lf 3309861) (lf 5704425491) (lf 5704425491)) (node (lf 4228243499) (lf 102265856147496) (lf 4228243499) (lf 4228243499)) (lf 14832738501) (lf 128108608659625)) (node (node (lf 102815008776339) (lf 3490133) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819161239) (lf 131956831289446) (lf 12819161239) (lf 12819161239)) (lf 990910679573102740) (lf 132507057873101)) (node (node (lf 1008894837687255184) (lf 3449251) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 8523341871) (lf 123709890928845) (lf 141303419363537))) (node (node (node (lf 918828892453732484) (lf 3482023) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827831877675) (lf 16107233392) (lf 58827831877675) (lf 58827831877675)) (lf 15638143175) (lf 15772442819)) (node (node (lf 10256524826167014998022) (lf 3457325) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1450033) (lf 125356808634426) (lf 1450033) (lf 1450033)) (lf 14027448519) (lf 16712016041)) (node (node (lf 85837127663781805736280084) (lf 3342687) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66524279021593) (lf 999917878962077846) (lf 62129856897103)) (node (node (lf 15235080355) (lf 3441023) (lf 15235080355) (lf 15235080355)) (lf 4228325425) (lf 123710025195727) (lf 203416228479026)))) (node (node (node (node (lf 1597575) (lf 208915598770268) (lf 1597575) (lf 1597575)) (node (lf 1026915284316102788) (lf 14362001413) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 15235326147) (lf 53332690051153)) (node (node (lf 270353) (lf 3522835) (lf 270353) (lf 270353)) (node (lf 3288703019) (lf 15033573472) (lf 3288703019) (lf 3288703019)) (lf 120410416455883) (lf 1044961022799544484)) (node (node (lf 88520954929301) (lf 3473729) (lf 88520954929301) (lf 88520954929301)) (node (lf 417811) (lf 126458199326806) (lf 417811) (lf 417811)) (lf 16174948557) (lf 131407411765419)) (node (node (lf 6375596055) (lf 3359083) (lf 6375596055) (lf 6375596055)) (lf 855787295844221098) (lf 136904298930329) (lf 140203907735727))) (node (node (node (lf 188423) (lf 140203773386943) (lf 188423) (lf 188423)) (node (lf 8486285992611741450374) (lf 1015813) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14295867589) (lf 141302345474265)) (node (node (lf 82814444134824463330082835) (lf 3244315) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12685025453) (lf 102264782405656) (lf 12685025453) (lf 12685025453)) (lf 6241787981) (lf 128108608413863)) (node (node (lf 7969822190145161560200) (lf 3195211) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1387141674337452052) (lf 128657893703776) (lf 1387141674337452052) (lf 1387141674337452052)) (lf 1531274456545771540) (lf 68726792478765)) (node (node (lf 53328528793625) (lf 3482023) (lf 53328528793625) (lf 53328528793625)) (lf 1024061) (lf 68725987057741) (lf 62129856946225))) (node (node (node (lf 630813) (lf 3187075) (lf 630813) (lf 630813)) (node (lf 128105521160359) (lf 14362402902) (lf 128105521160359) (lf 128105521160359)) (lf 15503909063) (lf 6913024067)) (node (node (lf 5704491029) (lf 3309863) (lf 5704491029) (lf 5704491029)) (node (lf 7449600047) (lf 123156577386536) (lf 7449600047) (lf 7449600047)) (lf 1695823) (lf 16712016103)) (node (node (lf 837756402579759250) (lf 3424599) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 104465954029718) (lf 131957099724906) (lf 104465954029718) (lf 104465954029718)) (lf 1540282755446358086) (lf 132507057823949)) (node (node (lf 6644080675) (lf 3187075) (lf 6644080675) (lf 6644080675)) (lf 11732696719070832476190) (lf 1008927826794610844) (lf 141303419347121))) (node (node (node (lf 385055) (lf 3178761) (lf 385055) (lf 385055)) (node (lf 10994736874783114616866) (lf 1106044) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15638077637) (lf 59930162520133)) (node (node (lf 10671562903) (lf 3375413) (lf 10671562903) (lf 10671562903)) (node (lf 3288703017) (lf 136351925076026) (lf 3288703017) (lf 3288703017)) (lf 14966972619) (lf 61030211084363)) (node (node (lf 14832345243) (lf 3490145) (lf 14832345243) (lf 14832345243)) (lf 136901614182553) (lf 136903762043093) (lf 69826438324327)) (node (node (lf 1351717) (lf 57349) (lf 1351717) (lf 1351717)) (lf 4094042145) (lf 140202833862871) (lf 3080313))))) (node (node (node (node (node (lf 286727) (lf 141303956185305) (lf 286727) (lf 286727)) (node (lf 55528357437477) (lf 1187845) (lf 55528357437477) (lf 55528357437477)) (lf 1441184869865881632) (lf 140202699612375)) (node (node (lf 1433745) (lf 3195149) (lf 1433745) (lf 1433745)) (node (lf 102815948431523) (lf 11274616849) (lf 102815948431523) (lf 102815948431523)) (lf 1044953874766020804) (lf 1603340847750594596)) (node (node (lf 14429642899) (lf 3522869) (lf 14429642899) (lf 14429642899)) (node (lf 97318524526761) (lf 123159530176596) (lf 97318524526761) (lf 97318524526761)) (lf 8781650092566125297862) (lf 13355938164705535475754)) (node (node (lf 14832607389) (lf 3391845) (lf 14832607389) (lf 14832607389)) (lf 11584834534455804051482) (lf 16711885015) (lf 69826438291503))) (node (node (node (lf 1089541) (lf 1711436585126035516) (lf 1089541) (lf 1089541)) (node (lf 10846892702916925472774) (lf 15033475168) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1613893) (lf 12986944728738600452128)) (node (node (lf 1450129) (lf 3162391) (lf 1450129) (lf 1450129)) (node (lf 4094042157) (lf 15704342545) (lf 4094042157) (lf 4094042157)) (lf 120410416439491) (lf 61029808136231)) (node (node (lf 119309428007063) (lf 3391811) (lf 119309428007063) (lf 119309428007063)) (node (lf 1466515) (lf 139652339056726) (lf 1466515) (lf 1466515)) (lf 5704933443) (lf 1062978719843958954)) (node (node (lf 12819112095) (lf 3195245) (lf 12819112095) (lf 12819112095)) (lf 1548349) (lf 121510733373595) (lf 140203773485231))) (node (node (node (lf 1368199) (lf 140203706269886) (lf 1368199) (lf 1368199)) (node (lf 26940786663433) (lf 1105937) (lf 26940786663433) (lf 26940786663433)) (lf 1630279) (lf 8302034753247350751392)) (node (node (lf 12013723795) (lf 3178785) (lf 12013723795) (lf 12013723795)) (node (lf 8707709976289488486564) (lf 125354526933016) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14027432139) (lf 1071984270166999206)) (node (node (lf 1270046982769172498) (lf 3211601) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 12416606375) (lf 126459138850916) (lf 12416606375) (lf 12416606375)) (lf 121510599237781) (lf 68727060930605)) (node (node (lf 6509830169) (lf 3473779) (lf 6509830169) (lf 6509830169)) (lf 12685099180) (lf 12839492374438441746460) (lf 13577312605488510795824))) (node (node (node (lf 1679505) (lf 3260675) (lf 1679505) (lf 1679505)) (node (lf 6789194545579406164104) (lf 15301640199) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14027382981) (lf 15504023779)) (node (node (lf 702645114753925252) (lf 3457321) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11745452199) (lf 136350717116456) (lf 11745452199) (lf 11745452199)) (lf 5302214727) (lf 132506789388457)) (node (node (lf 6241361947) (lf 3195229) (lf 6241361947) (lf 6241361947)) (node (lf 991289) (lf 16107143280) (lf 991289) (lf 991289)) (lf 12617996332616565440534) (lf 1067481769849749676)) (node (node (lf 87650737709102135901454371) (lf 3441021) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 140200551866527) (lf 69825498701903) (lf 8892402629997261095088)))) (node (node (node (node (lf 548899) (lf 140754200363224) (lf 548899) (lf 548899)) (node (lf 95119098552483) (lf 10201636888) (lf 95119098552483) (lf 95119098552483)) (lf 5570601027) (lf 140202699579599)) (node (node (lf 1695879) (lf 3326221) (lf 1695879) (lf 1695879)) (node (lf 129204361715875) (lf 14227767313) (lf 129204361715875) (lf 129204361715875)) (lf 1044953874766020744) (lf 130307766132963)) (node (node (lf 18143619768341) (lf 3522875) (lf 18143619768341) (lf 18143619768341)) (node (lf 797232803100295312) (lf 131955623329876) (lf 797232803100295312) (lf 797232803100295312)) (lf 12396644407632502292496) (lf 13355938164155175485482)) (node (node (lf 2214846487) (lf 3539301) (lf 2214846487) (lf 2214846487)) (lf 105016045559963) (lf 136904298930389) (lf 140203907735787))) (node (node (node (lf 565253) (lf 210015244632126) (lf 565253) (lf 565253)) (node (lf 11745435815) (lf 15436128358) (lf 11745435815) (lf 11745435815)) (lf 55531042086981) (lf 123710025212113)) (node (node (lf 1812111379) (lf 3375385) (lf 1812111379) (lf 1812111379)) (node (lf 7315365933) (lf 16643981329) (lf 7315365933) (lf 7315365933)) (lf 981897982156300482) (lf 1612345298024710182)) (node (node (lf 119309428007061) (lf 3227973) (lf 119309428007061) (lf 119309428007061)) (node (lf 3825623077) (lf 15705260138) (lf 3825623077) (lf 3825623077)) (lf 12470386349580669698066) (lf 68727060930667)) (node (node (lf 14966579355) (lf 3244399) (lf 14966579355) (lf 14966579355)) (lf 4094124077) (lf 999920078253801626) (lf 9372026984762366017710))) (node (node (node (lf 9740061023700435124228) (lf 141303956250849) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 10920724719606218145828) (lf 11274616839) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 12027664488512300269574) (lf 9445746396616225063072)) (node (node (lf 1677893651) (lf 3522851) (lf 1677893651) (lf 1677893651)) (node (lf 4228259887) (lf 136349643374616) (lf 4228259887) (lf 4228259887)) (lf 14027432133) (lf 132506789404901)) (node (node (lf 102814874558611) (lf 3391829) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416508055) (lf 15301836900) (lf 12416508055) (lf 12416508055)) (lf 120960776315028) (lf 110016824881924623630434348)) (node (node (lf 725166411895472272) (lf 3375481) (lf 725166411895472272) (lf 725166411895472272)) (lf 4228341807) (lf 123709890977949) (lf 141303419363561))) (node (node (node (lf 1417373) (lf 3350935) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123400) (lf 15704342535) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 14564335815) (lf 15772475619)) (node (node (lf 47830433718291) (lf 3244331) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040452263) (lf 117660227125306) (lf 16040452263) (lf 16040452263)) (lf 7449731143) (lf 16712081641)) (node (node (lf 4093878293) (lf 3211615) (lf 4093878293) (lf 4093878293)) (node (lf 3825541145) (lf 17046683772) (lf 3825541145) (lf 3825541145)) (lf 122060287959238) (lf 69826572574827)) (node (node (lf 15235063971) (lf 3359103) (lf 15235063971) (lf 15235063971)) (lf 4228358201) (lf 12913153249393488019486) (lf 811091)))) (node (node (node (node (lf 1597573) (lf 1153058409375531192) (lf 1597573) (lf 1597573)) (node (lf 774711505958748292) (lf 12483338298) (lf 774711505958748292) (lf 774711505958748292)) (lf 97322144410151951708749891) (lf 9371954918370892693662)) (node (node (lf 927837191354318982) (lf 3260687) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053937981860438178) (lf 1785873) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1486230763086635074) (lf 128108474179749)) (node (node (lf 10330428896601853558792) (lf 3375425) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1466419) (lf 14631485526) (lf 1466419) (lf 1466419)) (lf 16174948559) (lf 130307900137643)) (node (node (lf 4228112411) (lf 3457383) (lf 4228112411) (lf 4228112411)) (lf 105015911276699) (lf 136903762026649) (lf 132507192058063))) (node (node (node (lf 1613957) (lf 141304358887647) (lf 1613957) (lf 1613957)) (node (lf 127005338427555) (lf 16107217008) (lf 127005338427555) (lf 127005338427555)) (lf 15369543875) (lf 123710025179297)) (node (node (lf 3422740499) (lf 3522841) (lf 3422740499) (lf 3422740499)) (node (lf 12684992683) (lf 17046683665) (lf 12684992683) (lf 12684992683)) (lf 6241755211) (lf 128108608643239)) (node (node (lf 7969714099905612644488) (lf 3227975) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3825508373) (lf 17047437438) (lf 3825508373) (lf 3825508373)) (lf 46734814781461) (lf 59930565189709)) (node (node (lf 8191210140627843104918) (lf 3408241) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860061) (lf 53332555767885) (lf 9372022478413690945710))) (node (node (node (lf 368657) (lf 1157564758855909600) (lf 368657) (lf 368657)) (node (lf 10920724719606218129416) (lf 14227767303) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 15503777987) (lf 6778806339)) (node (node (lf 1946361877) (lf 3162407) (lf 1946361877) (lf 1946361877)) (node (lf 7449468971) (lf 116559507521576) (lf 7449468971) (lf 7449468971)) (lf 15906480325) (lf 136905372803303)) (node (node (lf 120407194820755) (lf 3539285) (lf 120407194820755) (lf 120407194820755)) (node (lf 104465954128038) (lf 136354877866086) (lf 104465954128038) (lf 104465954128038)) (lf 1761367) (lf 132507057873069)) (node (node (lf 1335331) (lf 3473785) (lf 1335331) (lf 1335331)) (lf 8523341855) (lf 123709890928797) (lf 141303419347177))) (node (node (node (lf 253969) (lf 3514795) (lf 253969) (lf 253969)) (node (lf 58827831894059) (lf 16643981319) (lf 58827831894059) (lf 58827831894059)) (lf 14564253833) (lf 15772442787)) (node (node (lf 10256777031044682629126) (lf 3178801) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3288719401) (lf 126456320278586) (lf 3288719401) (lf 3288719401)) (lf 14966989007) (lf 9150666052579048063144)) (node (node (lf 10805813403) (lf 3375457) (lf 10805813403) (lf 10805813403)) (lf 12416524441) (lf 122060220711062) (lf 62129856897071)) (node (node (lf 12013887651) (lf 3473791) (lf 12013887651) (lf 12013887651)) (lf 4228325409) (lf 140202833862875) (lf 1859763)))) (node (node (node (node (lf 1335443) (lf 208915598770236) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 14362386518) (lf 1368103) (lf 1368103)) (lf 13624729795) (lf 53332690051105)) (node (node (lf 401425) (lf 3178773) (lf 401425) (lf 401425)) (node (lf 3020251173) (lf 15301640209) (lf 3020251173) (lf 3020251173)) (lf 129206509478091) (lf 1062975421309026468)) (node (node (lf 101715094462613) (lf 3506497) (lf 101715094462613) (lf 101715094462613)) (node (lf 3959840803) (lf 128657222615126) (lf 3959840803) (lf 3959840803)) (lf 132506252353741) (lf 129207851638955)) (node (node (lf 6375858207) (lf 3391851) (lf 6375858207) (lf 6375858207)) (lf 855787295844221082) (lf 16711884953) (lf 140203773485287))) (node (node (node (lf 319495) (lf 140754603065566) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 1089660) (lf 1384489) (lf 1384489)) (lf 15369609413) (lf 141302345474257)) (node (node (lf 10134659219) (lf 3277083) (lf 10134659219) (lf 10134659219)) (node (lf 15906250925) (lf 116558433779736) (lf 15906250925) (lf 15906250925)) (lf 7315529805) (lf 131407143526599)) (node (node (lf 1269787) (lf 3244363) (lf 1269787) (lf 1269787)) (node (lf 1387139474911428628) (lf 131956428636256) (lf 1387139474911428628) (lf 1387139474911428628)) (lf 1531270608053633044) (lf 68727060930661)) (node (node (lf 6509830175) (lf 3539313) (lf 6509830175) (lf 6509830175)) (lf 8389107757) (lf 68725987057693) (lf 62129856716849))) (node (node (node (lf 630829) (lf 3195139) (lf 630829) (lf 630829)) (node (lf 101716705222821) (lf 1785863) (lf 101716705222821) (lf 101716705222821)) (lf 127007486173379) (lf 6913024035)) (node (node (lf 83418980732527781374738436) (lf 3326247) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702699) (lf 125355600674856) (lf 11879702699) (lf 11879702699)) (lf 5436465227) (lf 136904835915945)) (node (node (lf 981871590655615122) (lf 3473751) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 104465551376534) (lf 136355146301546) (lf 104465551376534) (lf 104465551376534)) (lf 12617996332616565440534) (lf 132507057823917)) (node (node (lf 2886000675) (lf 3219847) (lf 2886000675) (lf 2886000675)) (lf 12819325103) (lf 1826911) (lf 141303419314385))) (node (node (node (lf 647199) (lf 3211529) (lf 647199) (lf 647199)) (node (lf 10994736881380318609451) (lf 17046683655) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 14027366537) (lf 59930162520101)) (node (node (lf 118208171548823) (lf 3391797) (lf 118208171548823) (lf 118208171548823)) (node (lf 62125695672361) (lf 12483264570) (lf 62125695672361) (lf 62125695672361)) (lf 16040714443) (lf 61030211084331)) (node (node (lf 10805813397) (lf 3514795) (lf 10805813397) (lf 10805813397)) (lf 136351858360472) (lf 119311441764505) (lf 61030076833839)) (node (node (lf 2751766563) (lf 1105925) (lf 2751766563) (lf 2751766563)) (lf 1441185969646010416) (lf 123710025162911) (lf 25233924152))))))
set_option maxRecDepth 524288 in
private def p2314630 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x41bd8a0c99ff30542ae495d93aa257267ec9f112b131fe603898498df1ba436e8c6f18fd33ee36b86e3140931be5168cfb145100060008a3906e631ba66bc21f0d6131be0008a3911ff00b4015880113a221c447f8c6e997319a43fc4c7d8cd21d4c34d497189c632e24b6c9dd12d9226e017802b18f921be041886f113521a644b886912e217ba000c3650001316e438865318b5322e1d98386991333c4416400181da00046458cd7005a00ac64481c7144a163c50c8c8712aa21dc4828c6f98de0d0a645ccfd144a213c4258a3d146a2904644802d005600a41de8343190a23fc1e683d307f221c450a88e306460d641af8379043e322a67ec1c71911325e3fb872299133324637c3bd1479311e0ad85b2940b28b46758a2880030d9400048e1929e27944bc4001943a238400049fd8fe614fa000ccd7143a0004470c5830afa289450c802f005600a40e3811b116221c44a785430b7228f2432c3d319122852000ca1d01da00bc0158029000229044258a25147a071c08d88b110e2253c64b8c0118fa2862000cc4703360f3450e80ed140a00044fe83d307aa285407b832306b222ac1af837910ca087c508889511c2020c43d8c6f13de33cc51685730d821fe2623ca1d0b0e00ac0148c471482212c5128a3d038e046c45988731236327e1de8400988f28740768c9f188e289264fc02b0052071c08d8c9f115d33ee66a8cea99f3056c1d24cf78eba01d2474c87911d133d63a987e699e71e1441648e593aa2392678cc3d13092386016802b0052238447e824d07e20d0a677c34319db339c4104ceb805e00b46184ce988821a62673cb79120133965bc895099c71dcc670c6530d51337e32986ae99bb194c3b986aa99b708cc3634bd186462f4266cc5e31061335e017802d0052204c40783790dde1b743748a11146a28b451483030ca6095c3448cd59962238a669c60f19a31ea441f4ccf88ba1b12666c82d199730f44bb4cc9805a00ac014811b0686331e65b88b0998b0bb404b4cc390e625ea660c6d7101d32fe22386a8997b32dc48c48b5916a21dc4ec88009977179c3148cb989ca20b263fc02d00521bd463f4cb793ca23fa65acc27105932ce2f98570996327944c34caf92fe22d2656c5fd108532ae377880e995311742ba4ca7874e0e7a652c77d0d65328e43989d29173277445c4ca193a6275448d4c9f90f627bc6378830993b246c64dc87313a61ffa64cc83109e220ba45dc9df1175325e3038a20992b1cfc6024c93991a23f261fc801187e20c2648c55d09de20b2647c7791059323643d89ef1061322e1268a1099130c8c1ac4c85805a00ac1de834311fa23fc6428900990f00bc0158c82990b21ec438887313de24644f3882f07fe1ef440f4c838a4a14fa473c87511cd320630284ab0b6531fe1298a1098fb16e42a14c7b8f2a210263cc9d118ef27944f14c758afa2052639c57d102531c62c3880e98df177c2b84c2f985e239a636c6090aed31ae25685b298d3172c2d6490790f2241a633c5831815318e631894e98cb21ec4f7882e98c721c4630c9d11001317e40189d113ca23fc19f4c5d90ee255262dc9870d1131663448c578a7e31564c589bd12a5314e19f8c5192aa313e4bf8904989b27944a74c4b8d1231265e18902988f15c42f98a20988b1dcc621c805188320bc61fc9cf187b27c44f74c3b8d5230e660389ce986f2f5c4014c3593a627544dc4c338c0e15da618c6530d1130be4de89d6984f309c4f74c2d93fe009c615c327064a009246dc9cd11b530a61c2890990f62422613c87b139e200a612c02d00560cfa611c45d182130862208490982f020c60b8892983f1b444074c1d90ba22e40a24c1b8b26203a60cc44d0aba13c43544c1790c222ec0a24c1592ba27544fa4c1388ba1b2249bc9cd126d30462bd8572981f200c5eacbd511fd303636b8c0b909e203a478c9b111e1302618c83b30675301e4f88990980b194c3434c03909616744094c018afa15c25ffc40d096a125c2198bfd9276277449544d78d3a1a6c26b875f00e92fb62818bec97f71eac281809697f30a4c3944bf78caa1cb43834bf58f1a1ca25f9c6550e6a1c125f8c6550e6a2e0c3828bef93c226764f8899c97db0bc404b4beb909220fa5f4c67300492f9e32a870e97cb0f8c4234be38eda2cea5f0c4cd0b612f7e4c889f111c12f761c985ac97b719cc3fc4bd98cda1fe25ebc98717ab27944e84bd38ffe2d024cbc9bd132d2dfe5bf801097a30f8c1cf4bcf86762f360fe869e97970c8c1cf4bc987ce18444234bc782b616b25e2c4470a0d2f0e43a898a9783167c5624bbf8ac214f45dacbb512b12ef626c872097771c6c4204bb98cde1fe25dbc85f00212ed643d894c973700441058b9a97670ca4195802497631c8c39482c5099a01d25d7c893175b0184430888697571db43554ba990ba03545d3c85b00212e9633a84ad0e4d2e8e33a867700492e8606a8b9f81ba2e760088b9b80c2216c4ee8884971f2e3c4484b9986460e725cbc55d172b256443d8b93939e1ff25c8c93b171f27744a24b8d87c60e725c5c4ab1713182c2d54b878fee2dc25c2c73f17070ef440f4b8188ba15ba229c453094e10925bfc08310be277c4494b7d9126020a5bdc81d16f321cc4f34b77938227c44e74b75883a106c3904b73820215ca5b8c2330d91) (ReplayFast.packedGroup 6 0x1892720c4270aa138fe1048c049c7b08243444e3b9a3e20b271ccbcb151938de36b87ea98e31bbc6384e359c561fa2719cd1f1bc538c63b9882c9c5f2654716c87313ea20b2715c72b0d0938a605480a31c4f117436e8587091d38962c388149c47036c19f4e2193ea387e4ea89949c3b036c6aecd5d10052efe05280a306c20db45df4e158cde1c825dfca8510eb040409d45db90ea019c03185dd0be6176a43ac5b50112021470a86170c5a2efc43a8ab5156237fc70dc8011c33274470bc87113c6356270ac06700c617742fb85da9c27019450581ed042d384600f80210cf1383e4ad89e51385253e4a7887112f21892706c9791c1721c44a78d74976b15745da853a9c1302a405180891492019c5058465088a122a5f4ca49141619c45f44e058cce1fe26ffc0a501460d841b98cc382762a124c5c37312b3071c40086251986274a43ac06700c621d431885dc90eb204c54a8a910bbe16d46ff863110ea37f243bc87712aa375a43ac52501b6375c4a6895310f621d44ac898b06f22a244078e050ab9381e10483429c0b381436e8aa49c0b111c05480a30dd2122455084271c0708246184e01860609526ffca950bbe16d454e8a911bf637f61bd8a849bf7036c6eb894f10e235f64bc81c70c492efe0768a91152a14942ef85b5014a028c5df8ab10ac237ec4ac80cd01b621ec54289cf1af92efe54885b50bbe03b454a85251bfa2a1406d8bbe9bfb02940518063141603e41bd80e9027935f66be813c9bf714945df4df999fa273a6fbc1f703f21fe26faca891be70c0c3e24df18152029c0338065105a1d9c3b587e69bdf1bbc5564ded8a4a14ea6f5c1ef0ff137565548ab50e6a37526f4c76b0d51379e05380a306f2351a6f2ccfd11f9378e3b7882c9bc316e455a4ddf8ed620b26eec3cd1061376e1bc835a9bb31cd455a4dbd955236346de8a85019a2ad432a87351bb22a442cb8dcf156137666ec859b153937662dc881d13ce21cc4a88dd70b122a526ebc5250a79375655486551b1a166454e8ab50d0e262443989e7103a16e42c98a909ba706f43144dd1814e028c1b08d469b9f34ac3434dcd900a2f5c3434dcb8a4a2dde3fa8b771005372611c86cc9b8f08e43644dc58caa1a1a6e1c4b10b65370660783429b7f007c01086790ff136f60868dbc924327ec200887990f224826dec08900ce018c5058a9901d6039c2a38021018212c42d84dbb8efa1aa26dcc76f1b6536de4f3887313121a1a6d9c5e31059368e29285b91b7214f26c6caa90caa07f46c68871132634945588db71b66368a6dccce5104936de6928ab1041236d61bc8a889b67029c051826704e2087c37886df155a2eac5524b7996f22622692cd251b1936c63be86aa848309041ff4daf8a5621726d6c5b9103936ae21385529b53149c2948b9c9b4f195439b842f0d093696125811a9b4708245444da18e6a207a6cfc6551b3b1cb43424d9b8382035c08a4d99879a0d7a6cbc01111b2217e4ef885e976f071c203486190c210b45db4baf975e020a6cac0a9014e019c03287951b271d9c3f34d9185560a942034d8d9b1a2aa26c7c70f0e0e12e424b4d8d93c62ad46c5c7351705362606b833c9907036c6414d8784d61dac6c2c21f0d55360e1b3831907520cea6c0c607153135fe37086c4910b22140304d7d86c2200a6b6c5df1ad935ee1de83671af3356c4104d7796f6274a6bac5251ae7036c29e4d719a561a126b7c36d100135b62d58a989ad70c7442e4d69879a0e726b3c0db18af315c3424d6595722e9e2fb8a9890bb21745d34d63952a17cc54c4d618ffa036c6aecd5d13b1357e4f58d5d98ba14f26adcc9b13cd35661de88209aaf036c19e4d558d0a354e5bd89889aa31cbc6a7c81d1a9b34944f14d4b81061e2444c8973136524ee4ee893a8793106c2648444878f0f2403783c69a93194c32a8b570f1a2d7a6a3c23304dd351626984cf0d31350e3cc8d41846e1b1a68cc4631a3134fe26a84449a7b1e643f54d3b814a02a454a8a9d0b06193269cc06500ce02a43b387ec9a6f199c34e4d358b361932699c45b0d8934c62bf85729a5f1b643634d2d86ce2002695cbd70ff9349e3f682e50fc523fe6938a1890cb21941b388fe9a4f349c6434d298a7e349e4a78d2590e2348e4e887fc9a4320c468fc9f51a3b328c3fe4c4198821ff268dc9d70ff934663cb86c491ff23fc4324d178e561a6268ac4410aa9344e5188735145134464008c871a1f31344e84d0d86f6204a685c66f0d8920d64c2877310f627bc41a4d09843e0d6a682c87b12b21572432c865147234141b186f51421341e67d881c9a0b0d840008a0d1a03167c40a4cfb987a2782642c58b102931963b98c6498df1ba436e8a0490cb28e44328001141a0dec2cf8812985b1e3c5f54865947203b46828d01185a2894427884b147a28d45208c85079a2192616c001141a167c680802d005630b450c8c8712aa21dc4828815067e0c5c6374c2d9a0230b440a4cef90f627bc66c4c6f81da0d6c10f8c6e985b186c016802b147a33ec1de8849068633bc51a89010b6a21cc4f38b850a9628a421d8691185a1fe2682ca39000228340768a1d0b16340440a802d00561ba436e8c6f145228b410f8ceb13160d6c43a831712060cfa67dc02d005628f442a83bd19f6340e624834299df00b40158cee9a03)) (q (ReplayFast.packedGroup 6 0x3b9c2ab8dfd1d721bd45508a890ca61cfc7338eed084e3bbe3428987930e27944db8df29ccf2ad439f8823154a194c2da8e670d513bb605480a3088e1222775c42708822a84774c65310f53b7676e869e9dcf164c5fa4edd9c261fe25facab51a76176c05480a500c6019c2da8a910bba2fd4326859d150a21de6ac80db10ee27aa5facd3b10462a942ab80a90146292404485b50c7a212c4278ab9155a2fd455086530e7e3b7440e844713ce12244ea842713121a125fac6e90922123c21b846492a30c8c1af482392a2208c3378a990bb61fe4615866f00ca019c25685b31d920e6c7448bf50ed125464a8806300ce37f42ee4cf58152029c3c68cf49bfb164c75349519a76176c54c8ab50b962a4429286dd0b6a3b9c31e88151ab2279c4ea89511ae637f2773c0a9014a19342ce8a851ae63b7e4a889d513ce356276ccce50a753aae4ea89509beb0e6c3fc4b7b8a762dec4a84db793ce20725dbc7c31d4626da411c6dd1b6e34ec2da8ab5101e208c5db8df19c2e27ca5dbc84f153a212455c85e319b237c41e9866713772eec5464823955236dc55a8aad0e5e34ec54c85b513762a442e58a9d102a0d846fa8871151a0eb441189e313ca24646f3837b15122a141818bb69beb2a7455a8aad0e5e2ae42f18d071bc526ee5548ab5155a1cbc03380630b6a14c42ee881d109627a455c89bd0ede26ec6f38df49cc3111c2474db79b6e199c7554db79dbe2ad469d806300ce16d4730863d153a17742cb8a851b6e212455c85e31cad36de03180671cc218f42ee8545156a2aa403285b5155a1d9439786991542363432a8db71ab139867308ed89dcb27544c44ed980ce01943b280630b3217742a286991d55398655a8d3b153202a405385b51db21fac3ca8ab91cc22a742e5859d15222a14292881d1dc7279c4ea89511ae5398669d8ab50b6a178c7304ee1862e1fe276fc6d11d57375455048b393aa22ca73dc303080934ee54a8e7b15622a642ed85b51dbe186c2e585831a762a442b8856f1c96213c4258107150a2ab455c8447156a0ef406d83651ab2279c4ea8901132a0cf418b8eab0ff13b7e55a8a951cf62ac42ed80631416019c2da85dd0afa30042b78e4b020e039c2a8841918561fe45f4846b102a2a940318a0b06f2039c5448d590aa2279c21389d51d4e26247018aa09dbb1cfc6718e679cce207276dc57b17013b2e0438065141629247654ed98152029c39587e90fda1e343678aa90e6a2a8276bc16b0c492ece3fc87210e4612b40fb8bb29dab00840628dc29da71ff44e88ed193ca278c73f4ecf8e3e0e92766c7730ede2a943378aa89d9707e45d182969d9302140318ec29d8f1fe4615ca0b149230aa762c08500c60c8c761c32702b93b063cf883e9d7f1dac3914ea393ca3a8a755c65117d23aac5524ebd81b6045275dc55d0d52265c4af4eb98152028c5248089091e124421a84649d6f3a7448e4eb5954a1df45544eb386c210041ff81c706062a141be8a889d63213c1b38ab09d5f02a4053872b0e6a1f9c3c68aa89d5b08b43634eab8ee61aa2754c6d10d8d3a9e3748c209d4b1dcc5564ea393c6207271cc3cd07a638e2750cdf910093a7e1a887f8984302a40518c209d3b26f44dd4bb397660a52687c13d1509313e3fe8d0f0a7525564aa8c4f06793a6e1e9882e9d331cb46e24895912a020a61dcc3b0ff93a5e36786989d2b332c3124dd186ea37445444e938c5625f64bf897c90e30f8c4384e918e5e20726fbc02102b6370a5ddc3230ff121c65dd85db10e237dc747c78f108d37de5cc808700ca37dc14b4e8d83ee1fe25f7c72d0d0d21ce5f7870690e32eec2ed8087010a0194031884706460e741cf887302be007c43887f890e7056c43987f89d1731e44134e89895a2e941cd85b29cdb1a6435c84249777019403183ca90f71cfc34248738112021c5248a0b17d22e8c3d848718e360a5a2edc87b010a019c03280630796176c5468bd106460f8c2d2815f0bb2007c318808700ca1fe41ce8bbb052d176e55a83bd1cf62ac42ed85df0b6a356418c89e313ce21c44398979120239b405280a30c4a071c542859306f6205409e86f5019a2a24743c36306793a1622380ed0ac93a0e395869a9d032ad473fc5b51ab139f61de88269cf716d473ccd7b156939de3778c1a9ceb0f8c4204e7399fa25da738c6f3151139be554878f0fd139b654e8e6b8b962a6243dc87b0bb6022404286170b961862730c0a9014e3982734c7ff0e7e35da733cc0713c127be4f789b593e226d2732c7b50e41398e67d88209cc31fb43f5872b0ed6397e40e8e5d99f620b2721cd770ffd21ee55a887b1562176c2da8e429cb70eb45464e439ab2278c43889d11c861ffa72cc7731c7521ee55a85db0bbe16d42be8e4b150a21ec4098631153a395e0e38e558c4a394670b897890f7176c2be8d8115722ad42ef85b501120214032806306f20f2c54483bd104227844f3887b10e627bc4c4882d10621dac1e683d3151a0c8c7288aad1caa213c30a85a5073d395605480a7101e1b5c3f486e3154a1cac729ce3f154139466f1877315522ee45524e4f8c4a2084726cc7712f1392e05280a302020dec09d4e49864a1fe2723c76d0cb61aa2722c3cd108137a62238de89c8303347204e43814a028c1b08373150a04042bf813a9a63040469843f387e6) (ReplayFast.packedGroup 6 0x25a00cc019012d009653a8024938f297401249c594b200924e1ca7d004927065328024937b29e401249b1950200924d3ca710049260e526802492ff29b4012497394d200924b3ca510049258652a80249297298401249419492009249eca470049023604680248117022c012404980920092023c0470049010e0218024807300e4012491593fe0092047c08f00490116022802480c324540304011922a004246fc91511bd220e48a8882810725cc041486b92e621aa494c9731281222e4d8888a90db26c443648679362219a297c9cd0a5d218e4e6886291a7273446948ab939a22aa451c9cd114522064e68880924f277c4d3492593be259a491c9df127923b64ef88ec9143277c450491193ba2442475c9dd11d5235e4ee88d6914f277445348c593aa2312487c9e51385105e4f2841682eb27940ba490b93ca242a461c9f1118522664f88898912f27c444b41e79246079a447c923111d02f649180bc91eb248c48748b7924622da44ec97f1139233e4bf8960856326f415847f593961fd2466c9c90fe923164e287f4918727043fa48c1938e1fd2332c9830cc914be4a5852e882f249c20b489d9252105a44cc925082d0ac647a82b083cf233c0f34897919a079a0d0c8c5034105d64608174911f230c0ba40bd913a02f2041c8990105222e44b808280c3223c030488991120182436c88b00c10046436801090d721ac008486790ce0042431c86300212fe633b8bf89deb194c77a4e6d8ce239b26dfc0c91b7d216e016885a9e2f194c78b4bb38b262eca6cdc3651b3534e60538d38994b196c652481786fa205a78ec0491e393c8e1928f229e9b0df47a64d438ce6350a5fdc04917f50c1604f8304839302740e440df8056037a106c02d041903de01e80f681eb00f407a4227807e089a227c041089d11460208450886700bc2194bff805e2ffa218c02f0861143e050850e809b00a4026451181421442027c029009d3e963748e249eab0ad47aa4e4b8b16392a67ac6cf19e9379e36f8de69a7f00dc69f446580921192291c0a90a45039e01980e681d300cc074430f814e0c3a189c0a706250c560538314839f02940e741d3814a074a029c04300a5075605281d497db01245f6410b808a042a075c03301d50c460538310843b00d410e41d1814a074211ec0470479111601b8444843700d410d4219806a086210bc035042d3d5e0198f569df3132477c43c9806e0f22468c6eb1029216e329865d0cbe0044106885b13ba23427d1c3231e493e860e3836508013e7e0c385dd1f3b01cc1e54f9b895616aa7ccc4ab0e4d27be4f7882e9f2f12ac3904f958a0a13dc3f54f938fca13e43f64f91895619bc3d087209f1f01442474f8d8956141a7c5cccb0c51268e4de89a29f0b3e144004f898b0215ba7c3c05102793dde6138db2933f0cec480c9d51201224e4f2899e910f3de43c080831126277c4438f770e7a1cec0304f8593c627427c1c1af073d3e063aa875700e93dfe0b88820912322440414f7d85720a5a7bdc5df0a1218a27bcc5bf078a20827bbc81f103a0f141e185bd00c13dd62f488309ee7035c1e2833c9ee305c419e486990d2020a446c06112e622327b7c7ef0d093db63e28f6b9a3a26e27b4c1850c8d3d9e397881e9e533ca43e14f659bc633ec7484f638ca62c2242fc85f00213d862da85aa992f325c1ce4f5f80c210c4444892f939a24ba7aec0cd067924b64ef892c902f1bd42cf88169eb71bd46804f59888e15927abc0c102f203a27aac1eb04353d4e02881349cc314247304f5183e607c41ce4f4f8fee19a4336829707393d36028859f02753d2e2da86249e930e9c4f1c9e513c6207a7a3c79f108d3d163b588469e870b9c1d24f418e561fb279fc6f50b0e205a79ec77d10593cee2888b8f971e020a79cc29307393cde3978b0c9e6b181c4234f31888e3cc2799c159036d3cc628484889e5f1bac40849b58e7e3caa4c8c9b513213cb637a8e249c5b1bd440a49d39c5a274a795c7c51e53207c63b89b699ef10fc34c4bb1874a0e740bd8bb08ec71d7c67b47618ec201cc3b1493393ba24ca793c6870d1a195c2184f2584660d5a791c23906bd3c863fe8df90ac93b5e4f3897b0b7e3b5c4104f1f8bda20c26e3c6731b8d3c761f08bec9e37178431484e10ab93c6623c85729e2f1ffc61c86ae9e2b0eb457c4f13806e1a724e1c9c30fe93c46108869a998b011c6624f0f8f3a0f944204f0d806600dc2a84f0b94c2025a784c6e30d41331e663833c9e0f15f42a74efb84123bec71f4f0594f2025a781c1b10aed3c063088eff87d6210a77ec6530caa2d4a448c9dd11213bee624833a9df3106c2584ef78b262cca77ac6a918fe1a12707c7f51c1e1572779c033006e154a775c859107d3b9e55a88231da62ac2456c08301ea225c4d888ac9d670f344234ea786320cea740c53b18ab31543444e6787c60d7a5fac10f1bad208e5fa8593104521c6424880e904721c45568d3b10462fd42ab8bb38dde3ae25d1caa9132b1cd440e49898e562072438ca9917ea172c54e8ab510462a942ed808700ca282c52480670f723b9c733876b0eda1dcc5548ab910e2211c54683cd075a3a044f389e313aa27944c4899512323acc7538aa10ed2194c5d98eeb0fee2e8c2a880bf06b63bb410f86ae9de30c0c3e54e679a76208c5528ab517ea))) (q (q (ReplayFast.packedGroup 6 0xb5c5d7438d9002274462690d6867320044e78c3d1062179c2f4882f13a232dc853890b189a07fc0168319071a242c626820503fe082401683190b6e41d4836888d16fa243c3c1878705ae19942088385067214fa1c6d0d5071a149c29d8411121d0e364338863117e22540a282d70719436e40089d1189a35742a19063085e221286cc89116fa221483a842f0a85435e448889516fa221483a842910c6435629480d51ab910a629384290a75434e37287e4a1a30404867c5890ae143364b88622a19742dc13e50c9950a392c54a50c7870e431609f85aca18719bc39150c18b0e402285fcb4b0ede2d22811c5b70a6a221481188c4a17b167c80450bb8b0e124285cc901214e0c6461283d30752324c7d083ff1d4e0cf41c3838506060bdc17e81ff01aa051445e88bf11e209f485b88631496299c539837b0dc6204285bc5270cc2231285ac365157542ce06d8fa1197a0cf2858c67705121c8a857c5250ac142b61d481bf080142a62dd90a8a157149446250a9838a1892853c3190762423606e833ca10f42348438b6ea14b007400c8046a1470cf40b28386a10f2ba48438b6aa14302bc0a2509b8cce1d4c84d509f8cd21d6c34f509d8cce426e367869aa10f0dac5598a7b210d42663a0850d0f85406e32a87832035421e81685e90bce1ffc4e889db196e242c43c831907a60ea484350978412303c753509184121a32846cb1315d22dbc1b1908d0bc62c942be905f205642445a786e30da242565b38b5921271dcc74d509190260f4c50183a9196e24647d0908f86f62b42846d02d15d1422e5b3877316b140ae4fd887913e6242c4fa890106320f4c1d4902aa1130b5c60b5087867a0e1c1ff8fa1080202bc0b182f701be228c44a502d86320f4c1d48363205a20c2814c0af2051421627e8ef8a0ff41fc1c350838b26153a840c78d0d8941fe47a89faa0fb1b44371907b96761dcc59f5079884e14fa83bc4bb0c5541d62dd85b7175941ce1b583af86320eba838c33f20df1fbc29b8688a0db07fc1028da8a0d7162c686506998a2150a629c0db18a635ca833c587207941963688d36a0c7149c294885ca0c31d3c03089aaa0bf15f4407505d954629ac5d7505b93aa0dec56950598afe415e0808570a0ab088c1108b7ea0a70ea419e50518a12188a827c7fd1665413676d8c23199e14140d98614a097109c824c69d0d320b0c10b504795ce40bc5b2504586060ffa821c10106b10ebe1d79041840a0cea81fc30313a940f6374880ea077265c4fb8e9aa0730c0c3e450078a4a27d44fc8eab12ba401c4624d059a0a273a81bc42703fa34da81accd91f4240ce43c89faa0631b8c34d502f86060d8c1ff502d93ea27cc4fd8901121621e4815c33d070e3e842008163015e0634814c14501be228c45e50278cb61df448789f31059409633386d10d89408e475885d0cc209f2810c43b0849407e1b58feaa03b199c34c501b8d0e2df439b8baca0330f6c1ec8baea02f1fdc1ac501586d61ffa809ca0317aa34b2808c3d3075733bc4e742b1840e0eac17e82750561403e2cb8d0ca01b217c45480f4a017228c44450098dba203a785c0a1013a18a254cca991e15401e4be855d1ff2188a802c433200700444984ff9882a138429e853b01aa12ec7fc5001918623f45014fff8632243a7fec42d08a10ac639c82b09ff70dec4084ff9886624ac499885d0cbe11427fbc32504793fd648789f29fe7196432b86530082375c06a8451002224e27f8c5b71fdf10bc29d4fed90c624fa649c3d31926280a7f5c801139e30f47f4c3d31061280e1d48a029fcf2cdc59485e3162d3f9614287249fc713dc280848e9fc33f2c21085729fbf0a4c5d84fdd8a1a142c5d7447b88f612043f34fdb8112021430a4fd985d60bbc0fd4fd7846e1b327eac2931f021c8a7e9cf810e413f4604a84fd0e52277414a4fcf8db21b127e6c06d00d217647794fcb809201142b94fc9838e189a7e3c50108c936c632d8db09f7f3efc7e2cb630e6a2d427e1c76d0e093f060d7815c9f7f2d8c7da8b509b7b36f45504fbd9dfa3eee39a86849f732d8c5a883ad1b413ede4d389731f6b19543424f559eaa2d7439a8b4a9e2700d47894fb38a0a1ed47d8c0910c2d3ebe047808b0c2d3eb63e787d70e413eae33a87f89f5306cc0854fa78ce21b125f1cbe316793d56397873f16912a060ae85b094fb1cfc5954a798aa206142a54a3f8bb6174451f4a75820e0d62538c3b3103d29b6159872294d31b1c23a86cc94cb0ecc39f8a4914c3339c40f4a5d808a011c1ae4a5980e2057252ac049008e1b32528c72113ba1da24e6c1eb1399293633487230d3607dc4e64a4984123022523c37b158d28fe2d185d313ba01d2511c59314171b7440a4a0386320d8c4ffc209067527c6256842493cb164c4efc6e91029277639082b90e5127560e3836f080d273615a82169397081c6024025946e00924e3ca1f138d271650d89c4938728fc4e149c1944e27024deca3b137926c652189b0934f28cc4d34983941e260a4bfca2f12fd25ce515897292cf284c4b34961942e25824a5ca231295025e50580969283282c4a0493d941224f2021c031008500e65008038922b009c48a49c9806a3d52029c03100a5013604d804c809f026c027404d80760132027c03b009d025e5018096803b007404b401b8036) (ReplayFast.packedGroup 6 0x27cc4fc8901121625f46128ea7070e0e140ff8f0b175a223489f40059ab2187c2f185df0b6a0c641d98cc9000a026c54990591e0e300454180cd01da331c08c40059ab2187c2f185e90bbe0ecc40f8c290b7a428c18c916510da001401e803b14b622fc82c814514960e1c08c88b31219428e18c83b3214544fe894894711e645ba07bc319076644fc4f389e1116624044848c3d184a3a9c1d7833d070e0e1466c882f106207fc05782d70bd2051445e88bf114622ac47880df01ee09f438188c50a5e00248b4809d0136046289fc3190766356440f85b50b7a30a489f915f106227d44f989f91202242c4be8c251d4e0e1c1c28bad110a07fc894894711d645be03e807f031a09f4397916d8a2218a28afcd590766177c2f1861f22be33266648a1d20b228328afd15f22ca45ae4008a76a2c345848a2c3632289428e7bc89e713c2240448490a2a28b295c5478a19063245147b9916922c53dce7bc8ce71ee545a62f385e906320ecc8b289e713c224044848c3d067a0e1c1c2882f22cf033c84451658bce17a418c83b31ab2207c2de8c29175a22345be89a922ca20bc4fa89f31202242c8948386a2cb0c641d9878305ae1dec1c2874d121a24045244c29863230a28a2ca8f14320c641d991450bc633644fa89f31202257463b83af067a35647bc91550b7a402e80580dea28b45142ef9163a05620c28b0ca8f14322c441b587ff22bf0c641d989d1139e31dc65b890b187a35647bc8387106216f42f49128a2bb15942ae80b901e9456e2ef85e320b22b628acc0cd0681455e5bc881ea2ab02b42968560a2a719a434f51518016037a8a7c77d16ad45362ef85e320b22c8a8a5c57d0b2e2b028a4c70104f9451e01580290002045a8a2cabf21ee2c0a8a1c4410d4145060808138a27f0c641d98aaf151e425c54f913d9002274465b913b867a44e606691378882154a89ac66f0d8d44ce220854aa2633a9c1d7912f83fe2e72896c52d016a1582895c43b0a9544a618c83af067a21b405788bf0289448e6079072a1cb0ce48728b4515d60d8c891512783221892891c5b91ab2279c65189011d560c641d988011d4e0cf45248b6d03fa036c5a88ad320d62c9c2928ded223723142138651221b1ba434e50e586720f4c8728add221a446c1b183190766448c41889f513e624044ae8c7712160cf46ac838701b614d40ca8ac50ac241ac58c512386320ecc0cc85ed070e2c644868901067a036c8358ac4a237443456e912306c62a6c51283190766449488d882ea24b0c641d9877b0f061e1c16b8b3f167a2cec1c2866f0dae243447a890113da3a9c524881f03fa3a0c59c512395ba2a6c5128a6306c6447a890c31913ce278448088c512120e1c1c281e50e0609f402d8205028a03541a0511f86320ecc88e8c99223727d44f9890118ee242c85383af1ab20e1c2e0911b1172221288ec3190766222c44888bf2226356440f85c10b862214614c3af054630a447e51138632279c4f089011212446c1c3510d95ba0c641d98b4106d6425c59c8bd313a2273c63b890b187a207c1c2882f0e561bfc139876b210e1c8c59e50e586320ecc2dc8d5913c2242461e8387070a20bc41882d721ca16e46ac89e1187a20c42f385e9105e0ecc18c8909070a0b5c1c389eb12fa279c4808eab1136445c8868a87149e222c5be88bf028a03741a0853d03b64402886c3632219444606e8340a21b3aac88b88310bd2177c41782d719b2240418c8ea7214e0ebc19e81ff01b6444487b9112a1cb179c2f485b91ab2279c651910d15ce4394400511b8632429c19e911981aa0512886c5b91ab2279c4808eab06320ecc44d910d06d629dc5578b7d1176445c0a280dd068214f40ff9100a22f14a406a853ca21b16e46ac89e71d56226c4f5897d13c230f4651890106320ecc4008ea7214e0ebc19e8a77155e07fc06a910c992317ac648511589de157267fc5eb19fe33ca889ca5b15264432888ca8314964432887c36b06320ecc4e889cf18ee32dc4858d59103e41cc75390a7067a13140ff80d50a6a22144448863118622e44758661028a09f41c5510d885243362f390cc885322442148b7ca21719bc36640d391222df483a91011aba14ec217842d110a034c42f51098db2333a068c89116fa41d406891011ab9034606c80d108532214214885ea20f196432b885ea20b178c857433986722d0a843c6670cd22cec2f7c77d1679058e1b183a907a60c6447e8905196e242461e8c5d12320e1c1c2882f106210041ff819905ae13c40b182fd11222df443788c7110a22ec4ba81c9028a17bc06d852d1bae130429f43398632421c5748b6f06722b441b483d321e1440e83a8d732203149c294885ea1ff109c34e50fd8cd21a6a87dc89116fa2254431888520ea10a287cc1f105290ce65748363067142e64318195117a051219ccae906722dac1e9906b164a178c66c89f513e627ec4858879215a42e287bc58b20ad0ce65598a7b1002274465b83d30672360a87ac0dd01aa2214444885d110208840268252a1e716d42138c4ea1e30ea485950ef8b3e40f2876c525164d43ae4aa8dd6a1d322f445f886310da16dc21450e7864a0c9c4d850e38202438a872c36d1576177c2f190d115b1438e2c4845d0ae5438611c84632149437e3b78b5ea1bb026c04f8256a1af0b4416d824e8ccb)) (q (ReplayFast.packedGroup 6 0x145438a4f018e2b5c2dc8d5913ce27847558909187a0f4c1c3838510623264417819905ae177c5be88bb15b604fc56b85ad0b66132c2ee8161222e0512063c00520464744004838107a62b6c0638ae5078e3dcc4188cd90bbe2b64663810d06ca46048eb8ed112313dce56d853114262a241d9831913ea27cc815890118ee242c1b083651ab2207c1c38385157616d4395813f04e6165c2a7854b102a033407287e1068207f41638075099216c2063cf731062336441785df15b21dbc3b9857d0ade30045718ae108c219bc3fc80c7235d3dce56d8a11150e0ecc18c89f513e6240463b890b1ab23de440f8387070a462c2da85bd0e561cbc39f813f04e62224436888d15c62b7c46988bf11e619a439185ad0b6213fc7b98145001602bc10683409ee7062c03e861704fa3c1c0ed9158800b408c1d991d1063200141e98f73228a16e46ac89e1121230f41c3883119b2326441781990bbe428a7b9c3b3063240b41b48f7322c5428e89d90a306322784484838505ae0e1c4f3890123fe020c4458b7d11e622fc8908529220205140ff9110a2d31ba434d502d8b724644673cce71ab13dce1b4902d06323dcc50c8a5722d147ce3778814a3230da46ab513b949643dc52d50a3950643dc549502d951e16e406d9190a053302489d91f2800b408c1d991d1063214c481685e907a6481c1b190a3000a279c4f0890112120cf48148386a40f0da40028369240b27b443c9180a05b14c481652038a561572900c2ff0e8e1f128ffc02b005a0d028fec7450f8547ee04f87c8a3f335647268622a3ef09cc3b5877b04fa23cc4468aa721862a8a8fac0a11fb947ce1c581ff04f947c61d98d591ef2207c2de874b110947663688814a047408c57450f186ca43c28b3c139027605fc0e85023a3a200248b38b1310aa0f4c1b190f115a247641b183d321e22b441d48a3d156629ec18c8c9310622d3c4fa89f313f61b8c480890b10f20ebc8538ea7067a0e1c1c283ff03fe02bc17b9023200e2c941bd8c84a3df111c8f6c5250ab947ae36e8cce9417167c50551e98b3e1b748f3c37b102947968539088a3c7161c5c051e187a640be1d4902ea3bb27ec43c91bca373194465f51a389ea148a8b3c53107a646e44188cd90bbe2c948ee88310bd232644178ab314f60c641b483a9237a468c48d89191202242c6c4833d22ce0e128efcfc10b6147662ef85e323b1477682c8ad0a3b7164c89951d9a1ee2c928ebcf0723ab46942d651d389f612c28d8d1b10b5547464298008a39f1d4c34c51cd9146037a8e5c5b91c3547262dd91c781ba375a8e2c6510d55470e19387f8a383111c69851bf96be19545a651bd87a646ee1d48fa0a3730d8c81551b7864a46d633b87f8a3670c945ec51b1835e16c28d7c32512cd46b644588caa35718a425e8624a35308ec36651a7846a0d5a8d2c1790182039a8d1c31907523e841c391a1921624627b8c3191ee1467e3698ccea1130c6419e8387070a03540cc90889ee30ec47b8519d9a3a24328cdc4c517594666476827ca32f0ea41c3519583fe0cfa8c9c36d1ade036c4e88cb720a5362618c83b11b1143c618c90f0a323028404e809b0c56046c459897aa31f09cc391518da1c629aa891c36b2245462e1da881f05460e128c4c74b1395461e1e99180a30b038c0c44389870a0e241908144a30716548995181875a45fe0e38400949b29343fc517d8b7235628bdc5b9160945e63338ce8a2ef421c34d517599f620c2872c80116650ce65858773161d0026872800915d62c5419c836b06d245d45b64195832a02d40a25175a01e2b4a8a6c5b5226d0ce6872800915d60c6419c83b3181e2db48a689e712020cf45248b51019a2c548b9c59322cb11042a8514d962a2bac6078b6d076635648a68903178645928b8c1ed0ff1459658a859322c945be0cf85e116f945962da854b084e44cc8048b511c062d6a8a6c5b506320cf40669082a277065c8944c0f9ab635642da8c0f07662c5484b8b51063244ea004d0e50672002456e83d306c6305e54d8a2514c60c641d9914d168245844f389e11202242461e833d070e20bc4188c9902ca02bc8928199182d458618c83b31ab2207c2628c2922b6059c0b88387067a457e480890ca2b717144368968a29b356c1d98a9b144a0c646ac881f0cca42d60b88cc9981e0cf2332c4c50b8a25ac89180608013439419c83d300122b5c3328361199220c44fa8ca30ffa2b9c85a8597102544fe00d896699930d842f18ad9199231cc5734cc986da331e8ad8aba8ccb284454383190766428c332883113ea27cc4808c7712163a9c19e8d59070e0e1414f81db015e16f4444888d10da234c47988bf041a05146d0807d04f919968518a4f150e0c641d985e90bce19944f389e11202242461e833d070e0e1441780af211119962f18ad90bce17a42ef90a3149e284454383b31ab2207c2da85bd0cca2004573857d20be152c381c46b0add199618c89d1139e32dc4858c3d1d4e0e1441782ad0cc900261b180088a5f006c4de40f7a29a2b3a004d16106320ecc85180f7000a279c4f08901121230f46128ea7075e0cf45248387070a3364417883103fe02bc16b85e9028a22f445f88a311e2037c13e877d0e062314297800922d22a4c54f8aa30da2417a002d0a306320ecc6ac881f0b7a30a4002883113ea) (q (ReplayFast.packedGroup 6 0x186c4f78d22998f2b642f990569853077410646658a4a3a842b04007818e07dc3328cc718520f4c1b1800693df0ecc18c9022800f27bc86591291d06001c48b9216800f35642e183b50b82223447983b3103e1cbc18c8909187a428c1c2922d000e09f2894ce8313de44a2741c319248230924f7ca6507662a7c4f78aa30da2485c48d89190cce240463b8c09103e07f474149ef8ee627bc8fd51298c364584865d21913d942de06d81169853331c5398a3515560f4c85b859d0b1e2b345878369185142de5558a3514e644a41b18c2987660c6461489e713c224044848c3d18120cf41d78385070e20bc64c81ff01aa066416b88950106218c47990ca98530ecc18c8d59103e17042e18c29111a2eb44d490b70e9a292447e8909187a0e141c3882f193247de0cc82d716f942de18c910f120242dc19e80d52261443e48689f5221d44a61b18b0f07660c6430d912913ce24049225129955628d48b0507f916e258a663d215198d411e30d915a998f0ecc18c861b14e628d455583d3106227d44f98c771216356440f918b070e0d8c0b384c5111a26a4444890107660c645248c09067a1d340ff80af10c642dc8ad4665818e07dc9098665198e411c83f83690b362b3a83fccc707a62abc53b8a3920fe2784851858d162141fe66383d3155e29dc51c83b30632186c6ac91610b86170485188fd232241fc56785ed0b0a2c8a823c36307a619946638aaf14ee28e41d983191666411c4f389e11202428c19e8b11223f033491e50478cca331c5578a771472186c8b090a3122e411a83fc3b30632447c894907f2459428e1d98319121230f41c3922d1932428a891c73f0f85331e1d9831906d61ffc4e889d7139e31dc65b890b1d3a30f46ac881f076a47fc19d922d1ee21cac3a2872f03fe331c1c2882f0ee647da663cf7106320ecc8ff882b23f6331a332c3b30632186c5b28a73146a2aac1b59097202a448c4e889cf18ee32dc4858c3d1ab2207c7b884c5111a26a43a68665221f0e1437f882e8ccb274463b8d590766207c65b836b1ee20f6c1ec910f0cc945e629280d522f134163ff85251a09491e47a89eca48b0cf4066923d1661031e0638ae8a48714fc466cc5d1199355e1b28d56a473149456b40c7863248e453d8ab316ce0f4c1d48363018d490665b8919242d48fe2358550a47b172c2a7523b92062f0c74c523996ce48561b192149d33082474c5237905a378c3b98b52a46b367c919ccf11bc5031e0639210a4632f0c460522f807600fc533820904a547ee05091faa45b0f64915c77b105d48a686e8209153d176e91480a50152176c3275229814a02a43265227808200f42b15225912221f402652238cb6243a910c50f243f01844a4511186320ec48884ba99752221290ec42f0e82424290dc36b18c1467e333919ea43321e490bc3d32421484e1b19213242b0f4c90890331061484e80f8b64818f246c48c89171202242c61e83af1d4e0e1c0638384a4230ea4822520f94062caa906c58d0b9644ca905c5811701411e1d49046a4131aa43f7855ca40f0dbc8c342498802092420151f1876a46bc44291d18b7a1d1440e51af8b7e0edc41051a7864a469a1dac3b523331d1c40f4bf592ba3aac5fa90ae9c9b393440e5181855a207a8bfc73d103d45e607a8560a2ef1b4434d517386de071c2024cd7888e335a068c20101a1452632f82210d55446e2d69113a34a154a874c3d322fd416e369917883ef0014575919906c607da7dcce4d0c4d303e87387f883ef2bac6078b6d07662adc5208b450632416c5a88a65041229245b4890311fa24144838cb71786242465789ed123235647bc881f1f7247c439588b911d607dc8748ad283ef2d142dc8b150b6a290c2cb91ad0a9603842138c3116b61e3433787f916ea1c8c0fb8a54a1d32d142dc8b15038e46041e78593168a16e458a874b0b6a46b42a580cd084e04540ca8689071619648a4505b95d6303c5b6905b120e27b46ac85b5168a16e48ed8b14a0b72bac6078b6d168a45cc58a85b91ab2279c18c83b315d646445698c0903fa416c2ef91771d560c6488d853aa0b729045758c0903fe16e46ac89e71d56429c55b83af14fe0ecc18c833d01aa43a44f688791caa06fc82d83f9222545ce5758c0f16da0ecc18c833d019a45ca8d6c5b50a9d303e5a2836b2396303a8ccc00516dd45de29290f7164d458e1e783d116fd416e82d8aeaa2b3071c06f505b93aa416c7688ad2a28b04fc2d9513b8a1a130c3e15125838a05c431251218882305a88ec0cd0aa5305e2bd854a8013194c5ad4005863247440028a63144a2a6c56e8b43076600241e98363182e2c1c8908831193220bc892911d2276279c4f089ed1202242443c90a7070e10040cc91ad039144ee1e98a251536448441783630766298c40f872b02c6280c6048b3903fa1b8c8bb512186c60ecc18c89f513e627ec4808c77121621e48538d59070e10042e0818d2251305e1b183d3182d002642a8008a23b0ecc18c8369232223f448483872147066488e502d917e23cc334916903fa0d0406a8535028a231403e81e583ca452260bc531182d40ae480833ca0530c6441889f3204731dc4858d59103e462c1c387451ee7059c8ad4ed18b3e277a663c88d11e60ecc18c9028818f326441781ff03320b5c5be876f2331001618c90230766) (ReplayFast.packedGroup 6 0x37361b582090caa373295bc017002a004c60187fd13790d4600b801500264adc1a852db88ba28ba96cc2091b994b5e0da81af07414a36301809686a300540098017180626f41b3831706a2408c4c14351802a004c00b92d71486300c4de836700d200cc01892d906a2271c2c292db026a4a2c94681d0a5b715ac07f92cd107d0d4696c8017002a004c60189bd00d200cc0188801139e276c67e887925b604d407690af0bbe0d4442152db837210041e688430c6e4a2a96cc017002a004c60189bd006600c409c80ed2282287c4008351139e210c67e85df215d4b5e1918a1707a6005c00a8013180626f41b38a09140220044e889cf196e242c61e90a7105e20c464c9088a5ab03b40dc8134a5a742bc50f52d1838e100448d92cf994635ba966c79d0f36025a956c017002a004c95652cb8cae196442e4c038026005400b8c0313854b260358031006a09b413882e106213c4e181824e98070c5c00b801500263c4c60186e90dea1b743778a2b12ce25fc012873f077a3bea963d26912cd4b161de8303256b1dcc7954c039806161c1b08c0306ca283c8a0c03300624502886d2b500493c4e6018017002a004c7898361102a162c7adc36513053c4e3fb8f131456300c9478a1b006e00c42c38491101e20547ad80db06f6283a7adcc03251e286c18b8017002a004c1bc896704120cfc48089e7069215c46ac86390b72289a601cf5b221a28ac6018a372587213c95fc6ef257b166440752b98c96201c3234c03802a004c00b8f5b257a286c601898301b6270c95c83170e7e4afc530ca6106794b064f3881ea57f004c00b8015256f270c1d992a698070dec7ad859d002a004c00b89c31026300c40a884f148600941918a17256e031a95ec58f1e194aee2e08b9ca5730d840098015002e270c7ad8365141e300c2ce8a4310262054427802506c6284c95bc6eb0dbe28ac95ac99112fd4ace104830324be246c1ff52b1827a04e40d281d0a34712348d18490a55f08244b352ad8c1a252a955c3eb012d3d6e7ad806900da1774954c5931e194a9e1918960a54b1abc0789054a5471e74950c3e910813d6e5138a1f002e00540098ef3143614947ad89c2a53f1cfc0124f5b8646285c50d85b91ab2279c75589011ae6283c1bd910d1456280c7ad8a12a53b445c10582032537037494cc42f252f10b45ce510d8fee00dc01a910ca52b1cac39f869f14554a4e46189e0a52313f42d8528f8afa3c320eac1d5039e18dc946c1a710854a2e0d481d0a51315e42a74dc584163712943c75b0eb201d2942c07100de1d9a941c6ef09214a06225844d16fd49ce1609272a4ff054c2d8527d8a4a036c4aa853ea4f7148424752798832119293bc9e71dca1a1293ac76b0fc949ce0bd83caa4e30e7c15b83a4a4df1f0c61a87fea4db068c323526b85a6077c13d5269877a0d8c104925ea4cf19448168684a4cb1fe4061832900913bbe32a876f1ddd48c632a92311d31498e1e081c1080d498625e915aa443207c40e83c1077e12f4910525f9dca240492ec68724b71fc419d52598c8a193c0d481cea4af12d42185255a4621a12929ca9d003600644e052518cb20c6c4624b9b84062e6a840c66f2101493e1e1874b103d493632c831b121d264639f86530ee6493441789910d52264c70f8c771372207c1f887c493231dcc926882d0ca61cfc02084ed132226e44db8ee51c3e31dc602868519d6337440e881f0816494449a844f0ab2493a928c4c103b224b442f84310a52493e19988c4a483010492049918ee6493441684ed008220bc4c8819f0ca61cfc8fd87c3112221bc4a28939249e1a145e189e9103a12f430e850ea49f13b420584bb089e178c287524d8e7e492e4f9924998ee2e0a922c57d0add49065d6921693231dcc39f82d9059e33744c887c4a43319c433989a6a42f13b490ac19f16f9484e119837904d947fe067831d06794586028848c9757196c5d5512980360074022509786d6425a88cc78d0d8d4446295885ea19713148ad50a3806600dc2aa502d884e152a663c4431d2d293605f80e693df033466440c783ee031c0038a871422293c57283d3149a27bc66387fd0b322b9a741c29f0709331e1d9831913a2273c6518c77187a35641da88310b82170c5d690a293df2844543861b15ae16442c78abb15ce35bc4f789d0949b293c54383b306323a0c6638ae7205a20c4916882f19321dac3b7877315c62b8452689e713c224044848385070e0664888502d94222a1c1d9831913ea27cc4808c771216356440f83b5070a0e1c2e085c30e561cfc397886d111a2b7c8168ae2998f3a0c5278a8707660c6466390cb13ce27844808909187a0e141c3922d105e32640cc876f22232df445d88ed053e0d048889118a197293c5088a8707660c646ac83b50b82170c5d68d1d214724344fa8387245a32640cc8b7ca047036c6b78bd50679331e7418a11150e0ecc18c883113ea27cc4ae8ca318ee242c6ac83b5070e17042e18adb10da22fc0ca87ff06da2aec8578cc69d07293c5088a8707660c6430d8e8315ce408c4f789f3245a20bc64c876b0ede1dcc5718ae1149a279c4f0890112120e141c381991116020c45288f3053e30241a080af02ca40a61b280de853f076c14f827c949b19bc1d9881f0e561cfc56f86d11499408e5088a87076640a2741ca11150e))))) (q (q (q (ReplayFast.packedGroup 6 0x4df600b8015002620444278a2722fa270a909c031006a1b7c909537b86a20d629bcc35106b61b34076844708c6287c9bbc5250ac54dd61198f25261e099a9b9c5ab26e3141439053698f4a182c423536786860c6c11f820ca6b306440c98830a61f0b8c18852c5908e1f3c42152ab8202161465951f787d24aaa7cac1cf0c993af6176823c9ad3071c75e4241802a004c00b82411476270c7ca8a431ad2009498791f70dd61b444b392c512fd3d2632886ab073a3d244c94d699f2a290c0098015002e270c1208a3b06a201ac0348037006a3c2437183cb0e561d4c34e8d37170628cc328897f13d227843be89a3187a3a6c383882f1ad225827cac241147601ac01b803526ce28dc42486e3102234dc1bc935907d20fac1878097259a3e545f55367802e004c00a824114761ee498786d112fe4d9c4b389c323ee00dc01a93690d3e19a4519936f8eda4daa9b6c2ef04794dae18183bd1e554da698783510d1e1fe2987c06b006e01b401a930ea6cf0de437592c8a6cb0ffc9b1c81f26c331dc48c535f900a4d764eb8e9d1be509061208a2f0cce4d5e1a887f8a6a31dbc74d42cb843e0d7a120c017002a004c9a8896706d61fec1a88037006200d4165802506061ffc4eb8e9d132e4d5c395869f0ca219a4519876d0f921aa43558509088e087c244824106ae0d7c093837ea6af005c00a801326a2259c1b587ff13a231dc9ab881f13854d5e00b801500264d5a165c017002a004c9a8896706d600dc01a82cb0d3e1cac4e18fcd8ffe1bfe92489d08597005c00a801326a2259c1b5880513b621e44e8890b196e31dc3348a330ca21a8c5048a01004e1bfc50f935d14863f341e683e307d20fac50b80970752360c18c838709ba0e1499983ff03fe243c05d818d059614ac5bf535d939e30f44eb899713a219a45198651002e0054009935112ce282450080270efa20bc4168dbb1b620f5c2ac84ed089641549adc31d121d3f3600b801500264d649ab8fcca6b30d4400a884110864b343ce81b325df08f41af4fcd802e0054009884d144e270c97788208dff274463b8017002a004c4b3836b26b21dac3be8a430dfe2104423884d0c0e289c4e18fcd22f6356237fc90b18ee005c00a8013079a0f8c50b83a906320e1437f8b8313854d664eb8997002e005400989670ff60d44355821f04820d5c1af810106fd09064ed8879139e30f44e88cb7079a20bc52183e3142e0ea41208d82a6a30d9c00b8013002a4d449abc3bd13854d4601b803526a21cac37686a0a6a70b649a9535583c2076419d5353859a0ffa9a8c017002a004c7c289c2a69f071c4c5862b09c614428fbc017002a004c8fb47c18f82101a8fbc72f0e7e47dc4d3866914554a36300928ca0830ee4820534d87ca0e729a5c3b906760a9615283fe817b035405e53498f1e21629a3c29107494d162bf8f0ca687234c106534189da1aa2974c7a925d14cfe70b8918a67b0b9c391533b85220f941d253398b6a192299bc3bd07fd4cd614b83a2a25f0814897508d87764232999c80119421002998c76f105d4cbe43689690b8d4cb636f8814a5e34bc4418532b877a408a994c3bd01b616e4993cce70679255606d89551ae94c963779310a6471cfc413510d802e005400986ef0dba4432990c5b510414c7e3c088909ad309cc6b4531d925621f402680db08614c6e3a490912633130440e51998786466298bc801262b37e42b15313a5de289a988c037006214842c08490a61f1a843b286690d394c362e0881c89d713ac985c40d092d449e2f29126a613013c08b4b9391862e4a983c017002a004c2da85ab12954c162ef8846a15b0f4485652d381da0404969530387b63dd2980c36d20454bfe202816b07fd4bf625d84bd1bd94bee97c840102da05a46eb52f982e605bc6eb52f793b225f44eb8e9d0f920fe431552a78ef2179c4164351802e005400989c306a24a9a95bc5f710850d461a892b713a231dc53852e98f56025a972c3b31f094b866a6881ea52b005c00a8013006e00cc970855286a3005c00a801306a200943fb91f7806e00d494a4c0384160ee419d4351802e005400989c306a200dc0198017002a004c9728a2718062714786863d0aa5300e97b92b713b621e44e78c3d13a2242c63b8c0325d2290c00b801500260c5c9538a091402009c1e983ad1d3635648c58c99070e0e14200816d0b822eb48fb52f7a56e273c61e92e91486005c00a801310620f4c9534c03802e00540098c0325eb0d9c4de52e5802e005400992e4a5e70a4439152ef802e005400985b50b723bcc4e252e986a2004c00a80171386213451392e5980626f401b803306ce472c4e28553255b16d470d51e58026005400b894a86a30d4495691e525de290a8f2c35125d2273c61e89d1121632dc1b08a0914020c8c50b92e507520f4c74d8a1b106232648f252f1993221a2974c35106c24ba2956c35106c2005c00a8013180626f43ff8017002a004c9568a430ed6273c61e8e9b254d4ab61a8879d0f36025c956834510854bbe1a288408cfb31dc33e881ca5db14e419f52eb8f1a442233ecc4d121e19f429d52e9802e00540098c0325cf20044de52e18b96252a1a8c017002a004c60189bd006e00cc1a892e113894b9600b80150026300c971c9bd006e00cc970c5530b6a0d9c40089d125bf31dc96ecd591385) (ReplayFast.packedGroup 6 0x4b344234163942e3d6c1208a2b140632dc4e888051476005c009801507524a3c50d8587006a0dec4c189191206265c5048a01004e4bbc52190e902c54bbe1208a2b0ca6181c2b78571088e0d347a286a8a5c70f3442152db87520c6477d52c9848228ac504802709864b1e216806d110947de1a8801501220424977510d82120d7a7a9c3c501ae0d0a6fcc5eb19e5342e4c880249a1308f4177933c8c871df4417412385ea1f9a036ca01004e0c7418d885c806b005c00a8013221a26f47a981232592259c7ad880513ae3a744ed8879139e33f49718a1b06a200d45218d0b143e149403684470ac634240768a2f06b2116c8fb406d802e00540098025060609045158037006201b4245848d0a121f2c81c872b0e5a1dac4d38df923ee148c32188409bf301ac00a809509ee13cc423872507c60a52685c017002a004c0128303006e00c40368d0b0916123428485810b1240e4513852313061dac8b984f71d65342e1208a2b06a2005c00a8013088e116422e91f712fe0d5c10f8f16806b005c00a8013221a26f47a98123004a4b244b38f5b048228ac40289d71d3a265c6858447006a338c96d89c69a170c0c1208a2b006e00c400b80150026122c28487cb20721cb43b58773134e342c5174035a5c6286c2928017002a004c88689bd024600947ad8241145620144eb8997139e33f41a8844719c6158c51780ed08b60d6496980348247048c50b80150026005c1d48319221a26f41208a2b25c6286c7ad83511bf200d4983835906ae274465b8a03067a284c06d822f258e283a01aca17002a004c00b83a91ea644344de824114563d6c0188035079a200484b89db142621e4138931185ea0ffa6fccf53002e0054009910d137a4b8c50d8f5b006e00c428b848b088e116422d8a1f12fe14944008df91a11048e7a980370062005c00a80130246271c9888a2726f24b4c28b845909154de600b8015002644344de92e314363d6c1a8930706b227646578d68a5a70f841ef809682474b8c50d8017002a004c88689bd1eb620044e78cfd0a4a3d4c1a88123088e158c68480ed145e0d641ad823b08b60f8404b41238aae286c01b80330062122c24685210a2e16840918a27026a03b407e92d3220a025c2ef8a430f3a0f7c4234d099eb6090451583510ac63c5c0768d089ad3005c00a801301da04046b48982a6eb071c08a52c781fa025a7a9cf5b002e0054009910d137a20144eb88e713a232dc65892e314363d4c51b92c70de6284a98eccb7189a282450080270a7e150c3f99063098a423444252c7848228ac5048a01002e0054013801304121b644bf8e3f186210bc2169141063a0c6c42e8863251a0d0c1dc83bb11114a361208a2b085a10bc1048a091402009c06d931d21ea0aa412b5141848228ac1048a091402009c19f904101b643d27a9cf5b002e0054009910d137a20144e78cfd13ae239c4e88cb71962090451592e314360d443dc8f5312ce1bdc10483031d32280c12789a712c2087c337835707c20f7c04b87a126f13d4e3dc8f5b002e0054009910d137a20144e78cfd13ae265c9718a1b06a245044bf8f5326f64a341ab52b18b361222946c2411456194c009821f045e1aac66e876b1486211c2ef81b325a6025c3078fa89ea7005c00980150f7245044bf89db10f2275c4cb8241145601ac0198031006a0f349878267043e0d5466e8a4307c6285c18c83a92046100450781b91ea545061a8806b006200d49ba510d802e005400989c32282289c00a8013002e3d6c9468a43221a213c9588024a21b3d6c8a08a27251a290c1208a2b0b32443440c52b1848228ac00b80150026264439f8b85145e279c909d213258d4a3600a8013002e0904515884b251a285c2cc88190dde009453286f514254a361a883e310820d5c42182ef2519450630d914125614e0676f8deca283450452180150026005c9718a1b1eb60d4406d81c727020d640768115116231349c1c9c326ff16e49bf5381879a0f8c8788a16a563283c2cf8069006600c495852d58dba122a8a0c017002a004c4e180150026005c9718a1b1eb616e46ac89e713d63aac4ae897d25aa271c8a0898326ff4ca43f98d72a5ab00cc01885e31aea441431292d5141d4b8e954801700260054971537d87ae2eba97ac0150026005c035806907964bd44a553079eb6201297ac3bd144e09045158351002e005400989d113b631dc43c8da11f42269c97a8961073a0a4404b84ab0c0a4c1c6ac52f580d2004c1c083d31ab2057452185b50c0e16b2851c0150026005c7ad85571002042c7d489d1035631dc4a589c31cfe16b2091c35100d2048c0e881a706b13d6e00b801500264df44e292f506c2005c00a80131eb601a40198031201e165c09e81392146069432081d0a6fb4df44f3895d1c3e328c3fe8a3b270e4e0c9c0836326fe290a9c3c0150026005c7ad51418b1645029c1c36100d200cc018836314264e0c9c35381802a004c00b8361048228ac1a8835906ae03b4080821f143e0d8c509921312fe4e0466e86f1146d4dfe50986f526fd4e1e0358031006a099c13686f1261d4ba600a92e926d94e162dc8deca7070d5409a8139034e16740e8537d802a004c00b937d06c6259a9bec36714760d8437a92c906c24df29c0c525006e00c48828563144e111c2cc848ca6ff0d8440888492591)) (q (ReplayFast.packedGroup 6 0xc60198a2f006a00c4035806d93ce2e0a035c035006628bc0188f5b002e00540098ca325ce09045158017002a004c9094031848228ac00b801500261cac39f8735146e269c3c6866f006200de36d8cda806319bc3c6806b06fe1b5c84086c704760c3c3f3846f1e19009e06d8241145604340198a2f006a3d6c01b8031002e0054009802707720b2c4818cb717863a74473891913a20d444b3837f05fa275451385990dba1244284852111620092013c0db048228ac7ad8a09004e058c104806d12a6255c5e18907067e0d0c3f883bb0ab609043448a2a80db00cc51780db02c600d4086823f06fe171c036853e8b8f005c00a80130a4a1bf44e3406d82c600d4086823f06fe00cc5178017002a004c37e8a1f1aea01b42cc9313138501b606d824114563d6c0b18209006628bc01a810d047e0dfc217842d002e004c00a86dd00da0cfc4818bc30b8e26dc47180370062124428488b1146e14849c18a26916309045158209006628bc7ad8017002a004c1818e990f92093c4d3876b043e44d237ec6dd006e00c422e8587091901b65048017002a009c00987f300da14f444285c31385171e1208a2b1412009c6268cb7067e0d0c3f983bb0a7e156e21792c682c700cc5178f5b14260d444e889d9195e058a1a8c017002a004c01a8379260e26f20b1ca1301b609045158a09006e00c400b8015004e004c6268cb70ab60cfc846820302c610bc2168bad06a221fc37089c7009e117408d848d038e16045134163989a32c41208a2b0a7e4c747b74033806a3d6c1208a2b002e00540098033047e0de41bb89bd13061ff44e889d9189a32dc65781631436036c165855b067e004c00b8015006a00cc1bc89bd06ee260c0b18a1b048228ac7ad823f0ffa274462689d9195e32dc06d82cb0ab642349958cb10ca6282450080270406436c2e3931d0d09171e1208a2b1412009c2178bad10da21fc4b4804f0236071c2e3455b81b609045158a09004e1fcc29f842f085a01b443e8885009e070408d4351941228040138885175a217443f80ef26110b2e1dc820b0685058e00b80150026252c94a8a27002e0054009803500660de44de87fd13b621e41bb898313860ef47d083cd02c6287c85180170026005401a803306ee260c0e3824114560de44de87fd13b225f44eb89970ca63d6c1a8803700620d7c10f825d1e2e1aac223876b0916142431485df0bc6211c5214163802a004c00b8a2713b621e44e183bd1f420f3497a857b021218242b84097843e01a6076835e806700cc50f8017002a004c4b38037006201a451382cb0a6214940b1855b137a1ff44e889cf13b232c467e897d012e260c2d081c70dfa157479886288dfb005c00980150482259c0198a1f0596156c4de87fd02c627446588097130614c403485a1144e1a8c01b80310bbe178c52186fd088e122424686f70fbe1f4441f455b859601a45138017002a004c2ad85b91385156e0198a1f002e004c00a803506f6260c16580db1eb601a451381c712ce285c458811501de03c429282411456194c4c9895b183208245048a01004e37ec740855b085a415435742cb802e005400989c52552004c00b801500d2289c4b38f5b048228ac5048027137a1ff44e88cb118ee32dc4e182cb021a082471f83bd0e921d2c1a1833b1ef20c7480542cb86fe00d2034c017002a004c034894a82c700d47ad8017002a004c47188e713ae201451d837b1306036c50b4097848228ac00b80150026259c32980351eb60dec4de87fd25b208244e88c31196e0b2a034c2411456005c00a801312ce194c01a8f5b012e286c034837b137a1ff496c820913a2275c6588cb7142e239c0b18c309ad30bf4103824e8dfb00cc50f8525048228ac00b80150026259c32987fd13ae265c4e78cfd1832274465889d91eb6282450080270ac63c5c35480f101de088c82a8b7d085a2274491868509721bf424c4069806a0dfc2cc8f5b002e005400989671306036c50b89b7006a0dfc019824114561a8c6b48025060601a428492ef0f9501a603480370062005c2488489101211947e380931f2935a601b80310a424a0a04bc5cb1de500ce01a8f5b23ca025c5218033144e17cc9558017002600544c18967048228ac1bf928f0b06286c2b780db088e285c4c98ce3264a28da019c0971486005c00a801312ce00d47ad8037006200cc3b98a3721d228ec1bd928f1306286c0e380db142e22c44bc8d690b0e15c47bd9282a1d309045158017002a004c4b382090ca600d47ad87fb0ffa4b641bf89d113ae4d146588cb711ce286c61882cb942e058e261842d251a01b48a0403382c64794874860525a601a430d928b006a3d6c0198031059604042c48136a1d3058c01a90e925a60d3422c8576a1d300d47ad90d1059700540098017048228ac4b3865306a2260c1bf928f1436036c50b88b1132635a416586aa942f09045158209196232dc71f8c3106860cfc15783bb2591025e8f28163002e005400989670d463d6c1a8806b07c6181c8fb8843108e1dac96692e9004a0d7c080898321d2289c99e8a17074e2e34175809726d20a5a99ec2411456005c00a8013123a3a746f992ef8e7e270a874c2411456005c00a8013109626f44e187fd0e7e4d720b1d1e5002e0054009816312cd285e00b80150026259c0e389d508020c0c1e68a3723ee) (ReplayFast.packedGroup 6 0x17dc54c4e3586364652718c77b07aa20ca687cc3d191d330e066854c9843109c34c4857884e345c40e46bd90ae2a9452280a90146281c6108aa11dce374468786e10db21ff45448aad13a2273c6588cfd0d7a15942b089d3088e1fbc296852b0ef212242288427126a1a24100885e8d7b215c5528c211a1e1ff44e78c3d13a232dc65886e11512029405180ed0d7a0d841ba8cc28d7b03b45528ee71ba22a847188a850146029409b80cd0dc22a2405486bd0912109c104933c9c6303b45528ee71ba22a8405480a301e203bc35e8e3109111af635e8457185637766ee835e9c631b6455686e11512109c4168a450132281c3bd877916fa441c71e4d0f90ae30847738dd115422a9452280a9014e028c04c8a07091e12442238419084e343c40089d1139e32c461e8cfd0aba15943f7852d0a5603b441688310ed60f3416e819b18560d7c1198a890d0a1a2439582010fce217c556877916f9374605480a50bbe178c3238a9c9a1f029c05280a306c23744542813b027a02fc4a0823904de0dac5444c2190ae2a9405480a501461b4c610848f09222a4422384270a4a38c44ad88cf189a276429f8801019a0d846e88d0e9c63149442b8aa501520294051855d0ac6177c2f180ed153a191c2da853b189a274440083610276374454248578152028c71a87fd139e30f467e8857205a2a44292855d088e123c3728e311559215e55088571d8a16d454e9345156940b635185571d721b942208aad1dda1dcc9044e358ffa273c6038c3d0bc62a74042808701122a6405285df0152191c2e58a910a4a2ad42da85eb0bda291404c8a070ffa313c4e88427189a31dc776853d103a20840b784c3055e2eb45be87870d620b64417485795423b1454e85e315423b1454e87fd139e33f44eb899713a232dc65885571052022404286170ca6029405187fb23aa2a149ae88570a9e033471a80ed02760d84013937b1dda109c344820906ee2a2271ac7fd139e33f44e88cb10ca602a405385651c763bb43b58773084e38d455648578ca640b434486a31052155c1048a891d721bcc42b537b99fa30f45228099140e15742b286af241214b429582db0f0a3364431819b112947563fe89cf19fa20a42ab80850112185c9ae91d50a9d4de62d68a98a3ab043404380850112475454c535d810e02140448a910a4a157477683c926af16ac54c53458bc6291404c8a070ffa27444e789d9194631dc61e897d1dae20746d98df919b21d2c3a48787224e2eba99ec6890fe20cfa762cec50ff94c96247927909214c762328421083e1c82765c4271dd93b162ab8ab5139e30f44e88c77105202a4052808500ca018c04483bd170635646d083cb0e5616d455486470bbe186441688310ed60f341e98e39151a3b142d4839d02b63b2c39044398eb210e4390850308494a1e36a9286a6271bc4984c37910214c1e3968704a5eb21e41ff52ef86b63af41ac52e985261c9a973c3a30b521c9a915c2cf24550ede40e88210e8a0edc44252a5980e33f4904855d0aca1e143f7852b0a5a4a92904cc0719fa4822969c2ad066a0184442890f135619fc0ee874d0cc22172968c31d17394b362be854aa59313640c38074a58f3b94480925b0d114aa6290858d0c894a7636d929584621b1a948c4570d914a3e6ad8821251b187c999528b905e32649ac82d116f94a1e36d8768a4cb00bc016868ca42b2834541888ca4271b1c362845704720122901c06113561d328fbc67f24b547963ff8bd71b3d450694885ac91c3037485488e11bad44d6542801b003a00644c151298a1a16dc507511390863ea41af51038b622a62870c301175d0456043808501122a642138553038e20044ec8caf019a045407789cf19fa274465b8531148a281c87085df1316130487484311256009c42e50e98816480a870c5ad021a444a009c0132251436e0099286a14b004c93250a3802643827f0c01321493f560098fd49fbf004c7ef408d802602327d7c0131f5d3f4e0098fd2947f004c51f408b8026022a022c013008929760098a5c811f004c04740478026011a7e5c0131f950126009804894ab004c52a4f9580263f823b1c0130ec52ec60098bb09f03004c7c044d78026135a03ac01300e93dee5228099140e3dbe06d81c7004e0b2c08d910310fe013a7adc60715313cc60c3817d07413c3694e8dd69de731dc487881d1ef2103c2de85b91ebd339e0c180e6973734ac6cf4a43887a28ee2a585530b2a039a51bc595026d28ae0098a2a946713242574a2f819a0d9c19e4a2b8afa3f2a513c37325a1287e15a8294942f004c50b4a1b89c6485250bc76b0ee629544bf4a138bda0f5c4194a0f8bc6188a504c42f085a2e6a458cc190896126444e43518ca6156c1a886fd1161280629086d90915252e2b184ed0ac10d4660289cb06a122c682a8b7d049e0aa45d646fd8446435c35545c78372192a2adc20706a308045ce42418a4a14fc1048027085a0cfc1a187f1063a4be43438863055e222201ac525121d00c60098047008a0c5c18c8e6712c1009e101831b067d005e2cc9008802b339c6044013848228ac00b801500263d6c01a8027141e0dec1bb89bd12ce00c4519865525b21cd44e140338cde1e8c9794031806600c451741638f3e2102018c66f26ad009e0098017002a009c4e2810d0062270a035c1ab0215))) (q (q (ReplayFast.packedGroup 6 0x2ac40b48ab90ad2358c55085df0152029c55289910ffa2ab44e889cf196231dc61e882d106233cc3b5877d15521c543f4863510a51c561e687f70ca2291404c8a070e561c5440e881f0d0a1a1c1d38173055613041ce90191519358e35a8ab11572177c71d86670cd23ad23b3c7fd156115a635a8ab102d22ae42ef8767155215a47198aac8ad31d9c0b480a9014e021c0448d631542199c37285692719358e6b18a9d0ece2aa435a8ab10e6a35c49338a911b6b1ff42dc8d769ae31ad46958ab09ac71ad4558816915721af46b14bef8be62a623b3c6b5156205a455c86bd152a177c3fb80a90146021c033866f0cd219dc33a8aa5154225044c88aad0ece2fbc9c78489092215b43798dff047a1ffc4e78c3d1bb92fbe2ed816915721ad455885df00ca018c2a78eb101821ffc1e589cf1c7232323b3c66f154a05a455c86691542264455686750cee250435a8ab10d7a2a542ef80a9014e2a747ed87670a96153c06080bf0b623044389871908d61f9a3b3c66f154a19a45508991155a19d433b894101561ad45588651148a02a40518099140e019c548938f0ffa16e4244849113a2275c4e789d91946111c3798cb1189a265c61e897d1dae1aa43578a8919e620c43128787044246240c8842882d30194033816917de35c42b487670cee19d438989411b6a37646c080a901460214044806708ca184c24485b1271e03042a74db582d22fbc6b885690d6a2ac4550872b0bbe19443fe89d1139e32c463b8cfd0d0a20746c08ec5152a2a44874858d1b6a2a722b4c0a9014619ac3728693091612442b48fc69ae3019403387650cd21da25f7c06500ce19bc333876697d30dc47214ba79af62ac20b4cd7117d22ab45f786b515621b9436c86f315422a9454481691b023b1454a8a910a9616542c68a85153a1ff41ba89d11962082408a8c3082d31ad45588d7117d22ab45f786d9154a1bcc54486e51542177c5d38a9d02d22a442a5859513162a120b4c6b51562177c3288099010e021450380890ffa27444eb89cf13b232c4626899719fa25f48c486230c4a2a643038a950a4a375c97e8c1902d23d6e90f85109d8b021c04280890b723b125f4c087010a02240338d811eb62a84334866b0cda12c45f489409eb71ad45588d81152a177c3288087010a022439f87fd13a2273c6588c7719fa1a14874881d1b6a3b167628a9c9b6b130404c8a070b7216fc2188931249e01826b8c087010a02247ad8d709aab1cfc6aa4d71884e1ad455886511b6a2a846b88aad17de1bcc5448e098ffa27446588e3c9bb321342ed4d718d6a2ac421386510e7e35c26dac41d010e021404486690cda1a4477c894117de2ab45f4cec5015619a45548667154a2a542ef808501122a743098be927052fbe05480a70fce20dc3f64be98d6a2ac43288a450132281c3b6872f0ffa27444e78c77112648248f88707089609e442e46b58152028c04488230d6a2fa455086670cd219ac55491db0b0e16643748a91152a119454e85250916109c3498bef155a2ad46cac5b916f71cbc5bd4d938bbe4d5a6b6c9e71c3e1aa25f7c0a9014e021c04487e70fda21243db4be98d6a164c6b68be9155a19ec35a80a90146019c9c785870dde2fba6b6cbe9155a19ec41186510112019c33786710dae2aa46c68d951b2612c46ec8ab90ed61a1c4c28c3d1ada20b26c9c0a9014e01940338d9297df3824210848a97d31ad43288be917de19bc2c38db4a373202c403827097df2aa46c68bee9b6b2fa433a8aa50cf61ad42c98e090dea2a249c38e3e97d31ad44c68c5d0b262a442c3859f0b322a545428a9d1bc235d235ac8230d6a2a442a58db515422fa455684270ca22ad439f868522072f0c4f48b849b6b208c35a8a910a9610742a78087010a022403386690cda12c44a080c122052fa641186b51522152c6da80a9014e021c044884917d22a8433386690d221a4c9c64be99b6a213c54e884915722ad441186b51522153c377881506c246e45f48eaf271546e603388230d6a2a442a5841d0cf61bbc40a83611b6a213c54e884915722ad42a780a9014e021c0328089176646e49c589410cee1d9c9c6c7b70fcd4e2e55a806500c603040708a850796071c1de8b831c724e269b08400a37302a4053808501121cac39a87e715521c6433b8941018202fc2d886150ae11ad605480a300ce14c48dc938f0d6a4a0c5564ecd838e3a52729c84b156a264455c46b5a712019c29891b9271e2a846da88230152028c24884890dea1ad45528ecd1572212c55a8a9d0b72354c7298a889d9b4e2c9c6899713ee3b329c7c41d08894e3605480a30922122435a844719c62a92766cecd10594e2e04380850112019c2ef8dd1152a15bc2b88d6d08422a6425885ad0cee03144a05389a3722a849c3c73f156946e633486671b6a02a405380a3010e02248dc8aad10921b8c3db87e70d264a0a8dcc66d0cd6250403380890cd212c45548db5104602a40528087010a2ad439791b9153a191c42585df1572378c4f98c77103e0eb454c9383951a4dee0ad85b0a37319a45548ab50dd2199c552876d0152028c2dc8e9113ce123c70f91b8a68b1db48eac72f26d537be710882e9b6b203c6da8dee9cdf02a4053872b0e6a39ba8cac78f155136d640786e915422ad44098db50e7e19441048687205b2f0c4f48b829d8b) (ReplayFast.packedGroup 6 0x177c71849bba43e244e4898ab1109e212c55c8085010e022455a8bb5153216d45f78525150a0d944dd8aa51bce2a2406d80c7151a0c8c73d8ab510962ae442780c7151a018c03283cb155a05a405480a50e561cfc55086d119ea1cbc34d880b1552273497386469cf70ef45c189e71d562404934853f06862a8421381fd20c933d63688599102926ee55a89131562212c55c884f155a26445508cf5157205a406389ba99eb0de42cc88d092272a141b9891296e321bc4ba85f092272fbc55a8a851002276c43c89cf19fa2ed42e085c30a4a0264503932b19ea01fc0408c91222a2ae44268aad242601844468bad111224c4489887f16e20ef473d83fea71b0dfc1ac4e7b86320f725b8c7f11002275c4cb816906062a240278e7b1f0a1cfc9c68aa1272e111c3768b709cf70ff473d538d82d21cfc3978aa115521aa43768aa50f3e336a73dc80113b232bc72dc0db023533d65f78ab5150a20044ed887913b232bc4e78cfd13ae3a745da85c10b86149404c8a0719ea21345569213175a21fc72d80f10376158408c819f1cf6013a909c3bf0e8e3e1272dc085010e022454c85f7156a186c5228099128e2df428782fb1cb61f225b8cb711549396e3b582dd108e0ffc1f18e5a99eb2fbc55a8a851002276c43c89cf19fa30f43fd8085010e02245da8a990b6a14940b48a4501322ae442886bd272618d467a9391271a2df44178aa505a21dac36c83ff24260eb45e38a8c99eb1fec5f78ab9150a149455a8801139e33f49c988512656276c43c8bb50b82170c52280a9014e0264503892d175a0efc7c2938705521d2c39e83ff15422aa41ea86e519ea22543f38aa50ed64e5a9ccc0db06854e5e3f889d7132e27446268525148a281c35486ab089607849cac43310c602c429f539381e217b42b0511589e24452648ccfd187a32429c8ca4501320f541eb8b7ca6572ad49958a849c330dcc9954bb5950a2ad45da8aad109e2ac470c8d6ea71b291404c8df916fa382e1ea8787105d2ed65428e0b176a2ae44258dd19ade2ac25dace0b176a1ff455886e90dba2a847298aa4976b2fbc29280a901461ff455888230b323744248848f084e111c5da4e0b97de2a1470589d0a7171cfc6a74d17884e345a765cecb15312fbe69d8a9501520294043808501122fba9c3c72b1f0a2ad25f7c58117dd4e0e3fc8ec981923b241948940a6f3138c27887c2a6af12b42d552d38daa2dc294bc303080d487e2cc85da9bbf30f46ef5209810e02140448a98a3e3008407350f5892616aa811c1691fb71ff44e78c3d1eff3a6c4dd4f57918e0722765c0a9014a191c2f986bd15292fbe5f786469d6b2a34758c3231ce305a43fc4e3982d238ce1e989ba9bff1cb46e747c18f8218a24fec36d2046036c4fe4ddd8f7a100a6c6c42108c92e8e15483fe916322244428863127622c212ec35f04ba0d6238acbc313ae405235ac7fd17ae1a220b4cab50d6a2ac43fe89d118ee05a22b4c15b074505a673f86b5156234ac2b48ba31522152c0b491331542107421387150ca21a24342873f0e6a2ab4554866f0cee250405f85711d72361e1048e7097471c540b48531010e02140448a991eae16b238ac6b515621c5454283731745358e39a868697471c545428169014a02a42b48647153a153c54885b90d6a2ac45d18a950a4a38725d1c6b5156231840b485690ade10842b880a50152191c54e854f152216e40438085011231dc5d18941018a4de238ac169014a02a42b48647153a153c54885b90d6a2ac4051813d026e0d8407680f91002274463b8715152a15bc2108941174719b433b8ba315411c5635a8ab1100227446268525262e3b2c6f6456982d2021c042808900ce15a4334866b09624d5a2b4c1690d6a2ac4043808500ca022455085690cde19dc33a8aa512821ff405589d118ee32dc6b183610436361c38a8a911bfe363454a8589150a036c54c8bc7151a0c641d9833c9b1b1ad455887fd13a231dc9278cb7189a377406d8d8c9bff17046f4c7491039363635a8ab10ffa27446268cb718ee493c6ee80dd0a4a275c4738a450132281c6f4842d1412363487a8a889bd303746588651148a026450386850d121cfc9694ddd8a4a291404c8a07004e375c29f85c30b824a5a38ac089010e021403285690cee086c6c38675128205a438a4d8795421ad455885690cde2a943fe89d7132e274465886510152029c05184270d0a1a24240872b0e7e08245568a891b0e1f9a6c6c6b515621ff44eb899713a232c432880a9014e028c64a8dcf155a1cac379848b1bd21f9a6b1caa10d6a2ac43378aa50ffa275c4cb88e713a232dc65889db0cea19dc4a080ab0df21fdc328808700ca086c6b1873f0e921d2c5568d8d151208f41b58a4904121a2437e84271bb237742168a910aa602fc1ad4ddd940e02644448a4503ce08844314dd9996e31dc1e28f7f0685079e5228099140e2224442886311d60c6c13f81e69b1b029c05186f304e135c608385769ac71ad4558866f154a1ff44eb899713a231dc65886750cee250405581690ca2291405380a30132021c0428a07011220746e786851c7e082c101842709822a24133821f0d5e102c42e88850b862a4438aca990aa603042d6456995421ad455886510e2905a635a8ab10ca205a46b18aa10ad219bc38acaa91b1a1cd46e745698d6a)) (q (ReplayFast.packedGroup 6 0x36f62a58dbd0aa526ee42489ba9eff19640ec86869d5f3abc55a4ec78646280c5464d979b2e089a75cc1c1153a0f341f191bb15193a9610f8e4d9c9a2ac4752816901a22ae4366879f1a493a960b484571d8d39360b480d1157234bc5568de70dba2a2436383030ed61e7c554872d0f8a26e47728e989bff19546ff4d2f8f2a34ba725c787105e0b647584e3d8e922eba6d2c9d10ca632c43424d919cc620ba455c16923851af624784190889034606886bd2192208c54a8e4b1ce11af62ab80d11c7a20a44558d910d7922ae0e08a9d11562a140e385e31c7a03445488feb0ed6070454e80a9014e379c37a8aa50ee62ab455a87e70b721cac7268624915720a406888ab154a36466f38f7e915703442ab8e3d0152028c04486a30ee62ab42cf86ef0f7f4a0c93c848e8ecf32dc1a146bd954a2ecc75240d183822a743df8a950bc62ac40688aa50ffa27644be8e3d0f0a1e1c3b98aad10521dac3b389d711ce273c67e86bd1b2222ac3148c3d1b4a0f5c66c4da5948a026479d48ab83822a745228099140e07140e381bf112a2244455888522ba1a9c3798a8906e235a26c8c7fd13b225f40e08a9d2356071c5428595152214942db842f189d1efe0e08a9d1562034455287fd13b225f44e88cb10ca61efc54281c71fb61a146c884c120ed36460e08a9d1562034455287fd13b621e43df8a8506e6071c4e88cb11fb630146c889d9195e38f43c387850ee6291404c8a071d7217a441580831122101420088fb110a0c140b78da49d73034455281c1153a2ac43fe87bf150a27644be8e3d0f0e1e143b98a4501323ae45c78fdc9283021c04280890bbe2a644a085ac9fbb071c8b64eb995621ff44e78c3d1d713f6e0e080d1154a38f43b98aad0ed620a405480a70e5638e642987e8977f0aa415784069703131425f862a8f7f38f40688aa50efa1dcc55881010b122efc3fe89d1196e32c432980a5014602645038137027603341bb82cb1512082496c8c310686130c1dd83bd20c103463df8a95156203443fe89cf187a38e441885df17013dee153830481a31efc54a80d115613ae60e08a9d26063ad2068c1c1153a38f43b587fd13b621e44eb88e713a231340b48a450132281c22e8ccf221215ec2c486cd0dc22ab45488a85043e2a243bc877b06e60c0c8b98d69049e0f5c06847bf83822a745588e3d0ffa276c43c89d912fa27446588a450132281c2ab85e30d7a3ae455687790ef63dec08681c706e6262c2d086290a6214343df87bb080e10140b983d727223f7449682ab1e4d3dee35e81c1153a178c71e876b0ffa27644be89cf19fa275c47381690132281c54285951522149485491290aba111c36286cd0dc2087c5448371060635a412a8bad10fe013275cce3d0ed620a43b386db1efd392e72581c1153a018c1918327151a039c1e990f11e0e2a424a0c4ad12813ac632986aa9c7b38e471e4e6b86ca4dfa71ec1c1153a3f6c552865320462ac47358a950bc620cc4fa89f91dca3aac45988e51202257470f897d0d52111c226844b038220a404480850c2e2a5455286530152028c7588a910b263ae424486f5084e38f45444eb183822a742f188230cf6291404c8a070a62149488290a926ba167c5428dfb06ca4e4c07785b706a23dea735d0231562155c8648e6b13f621e475881c1153a46f45464fdb82d23fdc5448de71fb62ac2757c73f155a1b5c7574ff7847e3fae4148f7f9ce2070419181f7151939ae0b48f7e9ca71d0c4424941810a018c4a0801f052605724a0c08700ca25040ad82948ecf070405480a710a61faa2edc3cd12a1070655a8eb1151a0eb47298ab106ce070455c8801270e3e144e88cb70bb507067298ab106ce2ad47588a8d075a1d9c548861b0132281c1e98e6b03822a52735c76715223ac45468e5315620d9c73580a9014a15e432385df1fd53b2e0b684008bb7394c5588367156a3ac454683ad0bb61d9c5488169109a2ab439f8aa11d8a1a7c0fe8ea69d8b05a421d8ec69ca73ac454685db10962ae41e980a51cd602a43b38a910b1e191c2ef884f155a20c44fd88791ca640bc5444e538bb6213c55687671522163c6f38379154a234472941c18d7a16449998f8510022a140e089d113b631dc43c8d5907fe1314154915a9ca7394c5504e7b852a38ce3da87228bb702a40528e6b0c9648242fb8ab90ece2a442ed858f1562164454285df02d20dcc40089cf187a38cc4184e6b8ece39ac5484bb59062066c2b047678ece166c5da4e798782170c4104bb5976a2ae473c8ab1010e021404486bd1a763b2a73cc7670b3a14c41bd8e37814a028c031813d027602fc0744e3185f643826e8c74706021f125dacab50ece02945da85b501523b142cd86469acb0d647fb835c976b2ed44258e79156133d62928c4e976b1d9c55a85db0b3a2ac46bd8ab5015202942da8ec50c9526ee05480a70f2a38da3b3ca850ece26ec6e849138da220423b3c9d118ee244c55a80a9014a1d9c73f864a8ecf359448985db0152029c0528bb5155a3b9c32585df19ea20b43b587e90fd61cac2cc87670db21bcc37289d1154a2a245508cb11c7d33d648985db13ea328c2cc876697df4b3c4fa4bb5950a2fbc2928ab513762ac43fe89cf19fa4e4c6488c3d13a231dc6268913148a02a40528099140e35d48cc85b50b8617045d6864b16fa) (q (ReplayFast.packedGroup 6 0x2a8404286e91562021c55c86e5155a1bb41b387ff139e33f44eb8e9d13a2313454480a5014638dc04480cd026e03b41a690af0ac64c14776876b084e40e430e853a81132a54292806715421ba455883670da61ffc4e78cfd13a2313405480a30a7e375c21385b503ce1222031c067154202143748ab10dda2a241b387ff1bc227440b480a5014601940318ec9020216245488137019a03a404c801f084e085c34f408780ce2a8404286e915621b9455686d3154a022404383670ffe273c61e88290ee61ed44a08ab4810b021455a4a8d97ba32e2522c3a91d690216042872b148a2a440b4806715421a6c0fe8d3b150a070454e85b9151a2e9a69dc3bd03822a741b280db068631449bf4aa9884e1a82522c067154205a46744a078cc244c24a0c1c1153a05a40428eb91b661cac5548d3b128220b204cccb7189a070454e8a450132281c29f85430fe616dc2dd906d067d34960338aa10152028c04484411d9216546924ee7939e30f46dc4ec98aae34ec033912115413b1e68f8db29d8b0ca43fc4eb98e5e0212757c33b06863a9618e80de9ce33be42d549418e4625043904e6f9ed61f0a6f0c72b1bc1393619183e306ad384e00f80e69bc3021455a4823975a286a042ce7110460214558835386ce4b92053c3b314c1021619380a703822a740428a910b72019c55081691c262a3454280db1bc21a742139069014e2a245468a85010a2a4418b83532321378603386e915412a360338aa111570dec76840a7810a018c07480a686a70ecc41140a780ce2a843758317010a2a440e08a9d077a2e0c4f38901014e0d841be93291509029e18b80a7014a028c138826f03fa0d0406d8a8506a604d2411c323151902160338aa118a62ac441180851d8a154a042cc5315620214455806715421bac6f048ab80c622ac0734e298dfe35ba6fec5e719e5379e96789e69bc3165c6eac37d1029361e19587f8810b2a240428ab102d21fe41918a8d19370dac97246bd864632e2068c6e3102902160338dfd1541019e73886bd00ce2a1433d81c1153a029c051806506f60c94193821b19360d4c1338a891d8e24044f38085201e2a448be8ab4810b1af40688ab91092021455a4c9b8d7a019c54280a50146018c09d81350b2e03a235ec6bd0382326c3dc88589b0316542a74c9b956a2ab46c08c9b15620d9c1de8d87156220144e88cb718ee1d243a5806703822a7404c8a071bb20cec1a1882110da0c742dc8dbd914a037a6c9c2930e45360664d80d1157202a4053872b0e6a46543f34c9b95621ff44e88c7714e23ad235ecab1156a1af4629c3bd25c12ece1de9269258126ee1158356822b32c465b925c80cf2ad41de8115156a1af48ab80668d7b034455c873f1cde2ab208ac067178627a44eb80d115722ad43fe8ab1109202165c28aac80cf019c552865301a22ae40b48115155a2ad435e89bb10922ac43fe8dcf13a2276c3958735196e21e4554878f0e420dcc55a8087010a0194031808907960ef4604833b1d722a3418b8847153216a41cf49bb956a034455c8e6f0d0d1af60688ab900ce045455686bd156a314c0e08a9d038e05a404c8a071b261fe4104820b04060d941de92091b7a16d42de85bf175a23e46da891b1232240463b89bb08123b242d68d8119362ecc5584dbd877a070454e878f1cfa27ac4f6897d10f210041e693050c49364e08a8aad01a22ae455a8e6f10922ac40e08a9d0ffa276c43c89d118ee0dcc3a4874b038e02645038209077a3de46c94db58802101c16783049b2710042038bad059e34e647c830498a72ad45548c530e6a16d44118d4f15613496232848898a72ad455487350cf61af40338aa50ca61a142138dbc98571bbc43846bd822a2ab40688ab9156a1af442486ef01a22ae433d80a9014e1fac3c78d388d7b2a440e08a9d0b72045404c8a0715621ff44e889d918ee25f435e874b0e9239e45d68947269d1af60e08db5153904560338aa50ca62ad439f8685084e32540fe81c10f7202a4051811510b2082454486bd0dea124235ec0a7014646e208ac067154a1af45588ab50ffa274463b86530e7e1a146ac8373084e070454e85b50b722a4460b811515291af60338aa5156a1cfc35e49bb83822a745228099140e0d941de91ff1ef22e7235ece3f151216861bc86f510210be649588d7044d079e54a8525088e021c0428089152a11942ae841f1b25019e0338ab11bce034455c8067156226ec5568e29152a3abc6158a911d4a0da410481e70fe21a1c4c788e91e25079e29281c1153a3784629406781a22ae435e879f0df230ac54880db03822a74752810d0cf61fec1b680670dc21b645448aad041220044e889d713b632c46268cb711ce487499e83431c46093c21682a70fe21fcc18c831d05f214f42dd81e680cf07040b480a90146019c3628ccf08ae168422284908d7b30ac35e8d2515611af633d80a90146019c36e8dd50d7a1242615cfdb156230ac5548e4d06e608cc5448c37041219540688ab90152029c74c8687155a1cac3ca86d90fcd30ae773810d00c630ac010843501ce154a615cc2b17713f6e33d8ee701a22ae40b480a90146021c03280670dba26ec2c98491091e10d43b48fdb0f3e1c8c36390f9214a153a7edc6dd0b2602a40518491086a3b9c0b48087010a022477c8a99270616c26f3cde71511) (ReplayFast.packedGroup 6 0x4452a19c7970f324452a18c7eb0fc60afc187542f91a62222a16c4ad27754c1e983839ca5eb4bd44f6542b86063caaa14c46108c600640245427803a006400d89c6a14708ec8518576a84b21f4027542390b2210aa10c5b52189507e137826d05760c42221c0750886152aa0ec6730ce20112a0dc6e10d9550662c885d50a9d505e11d83e906ad50563d487ab22294ea62fc93a8a63f0c2c3f34ccd999a189a0f6c1f303da09aa98ac783263d3a5629293150ff90fee78788410f3644521f9c23306b50fbe2f185b9282a20841f78801139e276461e897d07e633621f7c5e307de0fec74a8cd8a82b16e42f189e713c227ac6518c3d12fa200466c83f70c49504e04a809300ea057c255941106261d8416354118fc21f5c163540f8b5a16ac0a984a500e9466e1de891b13ce27d499b840117063564154928b02da466a99cc3bd1236279c2008d5903724ce2a06c3ff197a0ceaa05c37b06f2014aa04c6f50b26501e1bc8814a80b0dcc5654c2b8b2630aa624ce9918922922a01c3e9273d5006108869c9c5f1df47178db0a2e70c0c8b9428f851e006a9ffc65b16ed4ff63d58840a7f7196c9ef53f98fbe19229fbc6d301494fd632a8da10e6a21ca6a5c82f1932352a5d1c2af17450a9615582a4a7e70a1c1ce53f187324eba9f7c7910f2600629f6d3ed0cea19dc4b353ed8e421c9c1758791227d4b260708d8080c7018c964401380c6004a86dc06321b5428e03190a29fab018c7ea4fdf80c63f7a7e9c0631fa5006e031801a8033018c00c401d80c600723b1c0630ec53c760318f1c9763018c5d84f8180c63e025fdc06317f5135e03184d680a7018c0294bed80c62fb203ac06300e94fae1058c05055e0cea9f4c6d90f2e4f9e22d86caa7cb018c0428019003a006c02486ca90eb0ddc43a53e380c6174c2e88074a7c306042a753df86322e4a6b1c6551ac54f761bb9042a7b70d948ff53d98cd619b44de452f80c6007429753d7819e0cf2782c0630c16183478253d590be2eb418d8ab8a7a72104777835ea7a3213c63853cfa30e4f369b08a70a79722844644f5b8c4644947ad53c98b7226529e3c0630dba122c243859f00a544fe031801d227d3ef6031835b0d923ef436353c589fe4f0e2d98c330b564f060be91789f0706d47c153bf8b1a153a2eac0630baa175c03a53bd9066388475853bb8e4e1c841758294a7731e949dbc3eb276b018c00d8019003a25829d8c72127621c929d9c0630f1e3f4c3928841276319dc9d7c2e905294eb6031844122661a6434e8a7909b20b0c03a53ab89f6107c25744a9804612a414b53a980c6129403a85cf029a16b29d3c6df0d8d304e3708c12a74b041c1af53a384223f629d0c02102154e7e3d58846a2f306ac8bc539d836a4dfa9cdc6cf0d8d4e5e36986c6a7230a2c391538785c61f9a9c1c4590add4dfe0d685ac9fdb09e47f653758f3620fa9aec65516ed0416082808aa69f06c406547bf8b72178c29289f513e627e4755895d18ee25f46f68dd70aba20744108a0f085e05bc226874b1eb509963df806304ca014a995c1571e46022a994c2b3061d2fd65fa8624a60f09cc38353059d3633ec53852e98b0615ba973c23b0d8d4b6e3b58e5d9cba2652967c0ab10b94ace160839ca53b29c4940ccfb1fd1495e32a8fbaa43f132c258521d8a4a4866949881ca42f2bd41048ad4a41316cc2d5817d02b946e603785dca32b2bec39f8af4a2f303140ae515d80c6210c7de883e94fb29f4598511580c6006400950f9a1922c2a870c6530d09432659d8e6b159142968bd8b28a0ef0a341ce506da0d216cc2d5817d09a21772834c4f3098e148a832c3c90b6616ac0be84d50bb9253e0e3894f1ae541761178356a0ab036c1b29374a08307440e9817f00a204e2811c183079540861bc83a503e208f27fcca03197a48427f0c3e91fc13fde3078feb8f4a20fa7f0c7a710813f7617887b09fb7018c00d801d0032270a7ebc48d091e133c2224fd190f23e827dec1b117d93c4e58d8b2115b20ef439f83631df53bbe17780849ddb04242b84edd971a2b02042c06301093b26023804506bd3ae69348ae09d6b1fbc7fc4007847e001a71bc72d1ddd031e41480c692b30dc44ac44398cea10e26f0c6f91f79371639c8dc494eb0c9c53a47af80c605e403a47ad8f5a02543d74dbb81b645e269dc3632565001e41480068ab700b42ad4a09805a2822699c041250100164148004893700fc82a4439893610e2692c36b25b1331e516905c998b19549834ba786c64b6a5c6c36526512ae61b19040956b1d746634ab18a0a3f42556c65b1b752a963cc929c9437028450d4aa18082485a54ec6731fad2a5633b92e895231e7c8854a89881a495a542c3231719079615181e4948b19ac8104a1f85ce43e24a0c1eb143d079e33792188383123427a849082d3018c00d8019003a25fa054c36314c9029669980a280d7031403540a380c6006400e801b14a90266573823316ad022607080ca810f018c662408580363f82033c5b91af101965898b6f220a2c92031c1c1153a019c55080850dd22ac43728aad0dda2a2418183670ffe276c43c8063150a29144ea406380ce2a8404286d30dda37840b4806500c62a442208d250d3e008c10b406380ce2a8404286ed1bc205a403184811db9018e0318a950a4a14c40e08a9d00ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a06011801f15021a4422283c900e2477c2d54a8184b62a0434b94f31df253d400d81b529ea4dfc00d54f9906220bca098773293153de57e8aed26022af2a7ac2f105d21c8aa79c5ab036a006c04382e9064a07ea540c023088a0f240388a80a9e32bac5b78b5116b62c045b18b6906061db41d689b499e333c45b654ef930a2f0c61e89d710621ffc5b64a81950253b60da81ad0b5d2a0600f8a8097b30fac1f4801a84b7096c5ec84810126007c8a094e70a9d53aea7294e983ee2c0457a8af713222beaa73c17902b953960fb8afea9c712042a754df969e537c5b354e18632322aa6fcd9f16c12f668d98bd8a9bb2d5c5738b5f16d60c0c3b6872f1e5503a609c813b02fe03a2a6dc65b0d55536659d8af723762b22a6bcb0f0a4a2c82a6acb0d0cb62c2aa4fc5b9293d534e5878c8315993b9e77381f729a32bbc2928aeca99f120438154cd96de2d847178b58a9871ff45af4bd984b602540498023003e11141e4807102ba2f641f654aba9562c225ecc60b0b5d096e1948bd904b61bbca6154cb9a1a53163448de104122b8aa61d4c509fa2a5412d83e3298553263fe94c796be2d3492b8b6aa98b096c1f185ab0956530e36c8427079a52bea608cf106ce34b44e889cf194632c461e94af16c2190c5ac54af905e52bca5d802d1bc22a9c537919a99e32d7c5a68b5716d6190c6788de0a9832db45b787fd297f2f5c7df54bda97620baa57cd0d295e52ec35a914fa29e2d7aa5dcb490efa2d1aa5cc84d0c8952de5b68b6f162a437c5a254b38ffa2d5aa57c82f13ea3b9465186890ffa2d321c7c38f16dd52a635a8b4ea46f2db435a8b509bd72db45758e0916a1254e1878e38871f2db45758b511f8a349212dc32904b6254c8a0838f02a60e6437a843d00ea37ac91b54a196de2c942f18b42a937528458d54999676178c58e541396d22c842f18b3ea46f02545cdc313058d254e188825b07c6008c21384450792133c240846b0dba254c5cd4efd969238bc5a34e379c6e2d4a6b3cb6716de2c945b08b4f16861cb43428cf11b71343677e8b490cb62d1a4a9c5f50c0a2a542ef8ec50ca234344a98b67164a2d845a78b1315a21cb42928d669a1b21546864953879a5264a0989f312a648dca4bd497164d504ea548b0e9b2b36545b2425b8622096a773d41316ce2dbc5b58b2516c22d0c77387fca827526ca098d950ffa27444e78c4d187a525c4178cd917c5525e5a29385162936565af8b111b2a2d02a09cb0f16ca2cfc86fc5b9189d2e6e54a87ad0a0d0c463368bba84b70f8c8a090df0b5213cc240825b2826191212dc3e3062245041cc838f21be13ec2d4849d02a601d4240856f09560ca41e6842717b61bdc10782c705ea096ca4b81fb17363d54a5987fd1eaa2744a578cb11f7e499ca50949ca9672da45908b3f0bc652caa5acb230bc62d0286fc31122820e3c0a9839907c6109c54a85ab0bbe10f403a94a3079a177c7aa90df296552be4e889cf196230f491b8fbea1bf3d542ef83cd21be07f4a578fbf0d1a34845a650df858e0bd4a578fbf106227d44fb8ca31d3a1ff486f87c4a9672da45ae8b4b0caa52c64188cf10d0952be4c28bc3187a275c3fe8b5f26622db2188c3e30046109c22283c900e6120c18854ad96c237fc5a754a18bc62ce2188ca950b5616c430285f5073252942ef94a30dee0ca46f583cd0bbe5284a54809504563d5419481fb0ca20c42a55c5b916710c46188826706c20ddca558b4d16a22c6c1f78b38a9571a144c68bc318ba275c864880513222db2a54cb6915562d545a58a3516422cfc3df8830a94f195435a54a58ce63b12a51cb6716de2d8491a8b4ea9432c2458a8b0d246a2c3a4a9c94d12a630f45e188311f7d527e6278b7b16bd527658d8b211b3e2c7a8b9d17310f2263aa4dcb1916062c846ca8b1ea9333d549244b9b96ce2d845cd8b4ea92f2d5c5af8b4d16ca2dac1de876d1369504e24e8329003e16b41cc838f02a6214437486f50ff207bca094a17942e1dcc3b781e712fd52567ed8d0b9a1625caa49c075094a3f4aa48c1b103560e92a47c72d0caa4952129c20906c6094aa46d47b1d61522e3728ce8a913088c3bfc77f0d5550e600d9438a90f133c26a864ea90b1cfc6e75483a2823be42d849ef93de154aa40c7910f264452a3fc36728fb356c5c2547b9872200a69ac5211a6951e62c6946ca8ef0c8446154758cce1b54363504586e24112a0dc45d283551ce1e4848aa7ef199c9fb547181f20dfaa37c3eb0c06211aa36c6670da64eb2a35ce990e5a261a15bc1af06460e947c182b7052d50f6308860f28d208eca1e87f7064a5104366543d84760d7ca1e856d153951a6193801904764e92908c04706bd327664e9210a8cf0ecc5389247070d5196192808aa8c704042c28575195a20fc1f58beca8c30e94173835ea8bf0ecc7b353838af64e0aa2ec1c7077a2e146da545b845e0d7aa2cc20310b9515e1f483eb003951562a88a7901cd514e117835ca89b18d4a2654518dc2115c5c3544f86ee511aa26c6310a95512e37093e6a8930fac081835ea7cf1ea49f3544787d6511607e835ca88712b4390544188c20122a1ed10d06be4e94a0a941d287a0112886c3eb221950fe77786c8a5a7199c969543d88c21b32a1dc2e30fd150e600c801d136150de28281b505e2006aa1ac7a30f42) (ReplayFast.packedGroup 6 0x4d4957869129ea553c12d83cd2ad653b40da95670dd210dc71054edaad604d4957869129ea1a5caa7825b079a4d5c5e3937f011e26c48b486d30dca14bc0b4802518831dcc62052afaad653b49ce954f255e55b4ab3825b079a10d44b9808f1362270cab986ef0dba00944c88168aae726c404785df2ae555b61ef954ea55f4e74aa7813504b6109c9ab8bc7281e02344b9808f05163f6cab589b12ada1c8c328866f02d2264401286ef255e14baab6c9b1011a023c1e6876b2af23104297556b87c6553aa76d54f026a096c1e683c929da4dec2d5956d2aee20f4282801d0bbe023cab595798dde1b743da55778e4a0e642d8556d85e22dd4046554faa9e1104ab6557580323882ab6c1352a9e1a44a7a825b084e55b40da8ab10dd23f6c0da8019003a177c1e6956b21bf0064297801d138a181c2fb89c721be494aab6c1352a9e1a44a7a825b084e4d5c240846b08fa1bb4374937f1f3601142ba956c9f373e6c00c556d879a27144e1808f12c2259c4de89c70a4a1ff462789db0b7221e4929864703720eb41b88400aa9f553c9ce956d07d955ce690852eaadb553c09a939d17163f6c12d81352ada4e74aa78b8b003a00644b9808700922a440b48653276a109ca71883b09024abc4de86ef0dea204c012956f92ce0d8453252af803a006435a87fd13a232c4342873f004a1bcc95754e3a9c616b2aa7c25b026a55b417882e905c653d4ab48b750fee129404684812592153cab786f50432553aab7d56f0a9d55c65a68b6d2a1b2daca868b56aadf02fc17182e905da0d6caa7826306fd55b61e494ed2ad229642d58ab10a0a4e3c03993b094b30f2452c556985e23f949d84e219362177cab443979c42190a09ac3972aca04d2ab5c9bd1a4226c2ab4c8311a3e26f2ab3c01909fa4deaa4bd49716dd55963488bbaaac72f1ca9b85aaa1bf149486f545f95fa2d7c5b5945f16c9326e5b78aeb2962326aa96d4d70a4a54b2ab0c8210b722c347b38b0eaabf27444e78c77187a20c4aa8cb012aa22dbaaaec7b30145556e0638afeaab32dbc5ac8b6b16ce2b441b68c44aaaf2bf45af8b6506321cbca33555595ee1dcc57d555395fa031c5b6555196c6517c5b45549a3860572a95cafd06320e1a09ad549026a0fb412d83970d2254ac21d91c30119553e07183c7058e01d2a95c3970dd254aaaa6caff018e2dbaaa2c0c715dd54b63978b1eaa5754ac2ef9549026a0fb417682f1072e1a441e6952d08d61b34aa28d212a8d54b609a825b2a920fb41cb848108d610dca968572aa57552409a952b07d953be8a38a0ca9632d8c3978b68826b55241cb869104b60f34a77843b290604fca7394b10c1617dc3fc83170192057404689c3008601144b089c102ee0eb41a28387026a242c89a89191f4153be1cb86970d2245a4a7783970d22552430585f71df2096c3fc85b101920fa4a2b8fdb24a63c144e2954b86ce472aaa4c0931df253b28cbc319232d551e5888afd16be2c8c5ab83190a4a3fd632d8ff50c85551658a8b0116c62c9c5ad8b6d2a870c64aa0c3672a7f196c6e5553d826e0d3409e553b83ee2c02a92c3191c3153be1cb869104b652c63fc85ad0b560324a9b4397a9de549412d948302b654dc2d58397273a177c1e6842707be0f8ca9d85f528720074a58553baa761fe420e8a2b1f5d54ee2ef9539879a109ca6455379df2106c04754b19fb625cc4d386550e6a52c2a9ac7351f0954ce302801d00323f2aa64d4c1106227d47728ca3299154c61bc8812aa5f11ac21a8c112a5b041c0465207a40e3fa2a95c0951ce154a6062810a9b9b07dc57c8af515fe2bf456a87351b99549e5b0877d16b134ee1de8d3aaa4b53bca4181ad29c7539ca7155238fc21bcc10c9519878e0b1aa82cfcb1f5d53bea77950504b65462a8ec01900495466a8e83232a321b74a90c679177554761f183c929da0f34213951d0b56177ca8d9439003a00644d38973246a0092a8fc045137a011c4d38973004a0d6c1b091e4aa3b109ca8e85df2a36006429786f3298e0dc489f551d879216aaa77c3df2a09531ea779509106227d465187ff298d5416a8283c929da0fb41e48b8914b316c400e801914b211126b3cb4f16c219546b3551b8bbe17d4a60883113ea27cc6518c770ffa2c445a68b5f16d64f245a0550796da34ac5a88b631b3e2da2a82c3c90b56541ca8254e78182539aa82c3e9079216ac2ef83cd084e5414a515519883a1fe2a8bc68524aa2f0ca68951593d229c26cacb1116d62c8c2928d94aa0f0b8c178847d084e1fa436c86f30dde0f3441d95069b3b2d3c5b08d9d16cd544e7aa881eaa23024404a95030ad6185aa87cb7914e154364c88b64aa17347ca7c55099f7e2dbaa83ccf11a1a0d9c1c787ff13a2273c6588cb7187a20bca5d94cb15032bfc5018ae884b72a0412d939d29e554167aa9103249620c2881cb5116d2440c7df4a8184b64e74540801aaa070d3442a8812a40f40cc90354fd9eaa53f45a754fb903e0ecc57a4a81950219dca7a4a8181222a0400f948329ce538a540c25b150253ec336869729fe540c00d8159036a16bc77c82930e461b4c37287b4aa070ca41769501851a07eaa7fc3e507ce006aa7dca8104b60f24a7d81b529e553f65b0872d16cd52fe5b794bf23bd53ee2d7815929e70f7c00d4e379c6e2d528efd01515d5)) (q (ReplayFast.packedGroup 6 0x862a57c7f70cee546a75ec3cd07c20c8c0e8953d06fe52bc1458f991d7a0d6caced115290212ac392559b87c215bc3029533803654caaccc6072b2e2fb441f4f8d8c161e947c655978c0e15baacac135034e559469f5593a9ea0a2c391872709561ed2558cab116d5563e1cc85b2ab0f06c488a4fbb87c6069a558cb5f15ce2d5c9a28b64906b181ca6741a7826a20d43488697034e53d455891691f7555ae19380c712c12ac60119569156206d400e4fbb826a1204ab581a7106a1a44a7a95870b964f8c7dd81b5147e3e6428295330c2d561e09a84812ad6069c41a869129ea16d4213846b0da61bb437295830ade318caa98cf52a8b551459355838b461c8428287b49f7755ac0d388350d2204d47dd854929ea564c1f6557b9b662bba7ddc427090211ac37686e50b6a15bc7dd556b834e20d43488697026a55ec8b4956aaaf7168c41e8720aad7069c41a8691026a16d421394cf2ad255ec2e586ed29ea55aaabdc135034e55a441a86912af6174c2a4854527c653d41e683eb03a23e643fc9581064e0d1429793b524a6010c09e83a9144e44d2abdd4cf034e20d434881350dda53d42da84272ad70fac3fc9581064a0c9ca13913f0a5e27141b88c10aad30084256956aaabf173c03a41a7906a11040d38135106a1a5c34891690dda1b94ab485df079a557cab9c7fd2aa555b65898525164955a62da84270c0e17dca8cd2371b29540e5898ded1649437e04690de834f04d4ac181a6a9e314945bd52379a9a35644ac48cd96222bf45af8b2316ae14946f6865b063223324accb1319ea2c920d3c1a7088220d20d3c8350d2e1a4409a848122d211ac23e86d30dda1b944ac81a69f77554c0fb8aed29a2313a773c1fb0119069e2b784d5079a109c77385cf034e01d2631caed018e2c520d3c8510c9a069c1f682e905c65462608cc631bd925661f4957b2b021fe241ac135106a30440da85a32ad225645ba85050039256641a81351822168cab481b51f764f8c7cc85450a92174c2e585b5084e120c4ac83ed036a16d441e860b147e00647ed86512b1e25ca4acc1b50dde1bcc1f6860b12b13eee26a8d3f271e008c558801c9823304441a813508d6109c240848308fa55b42e5854927c610d47dd94f12b2648dcac390b107da53d4ab4808d2a0655ca91bd2372b0f0bc41f64f998512006c33b8f98a46f16d41e68f8d2162561c04382e329ea55a4046910b0ca21fdc2d386f701960d3413381fd246e542ca8354f18b961bbca789593a36e4abe0d881ad01160c9c0654fbb826a20d4ab684350a9211f4241848108d6109c7dd92aeab0f3e348588fdb003226f44b9957da7160092957d3e30ba6172c95755738fee169c0655539877a289aa8dc0cb01154abe2da83eb07d24abc36e95390f4a2f64a8d55399f1a42c4a8dcfdb003205a401289732a23194c6aa52af87d20fac775951b0f4a1c64ab94fbb826a20d423e84830902135423585b50f1e2dd422285cb0ba615247c6878f17d61bcc4acc3cd07d60fa45ec81d11fb600649da92530a5e44fca9e8983075a0dc49478958982320d409a84d508d6533c0da85a30c0a55a400e91151822111241ac135106a172cabe8fbb036a4abca9c8fbb036a04d4abe88350a8a172c23586050ae64454a8886ef2a733eec2ef957d2a7153c61f6885328770bc4a1d4fbba9e255f4aa783ec9a9335243f4830d1b9935263b5882f13ea3b9465187fd169a2d7c5b58d491f7553c609a88350b9611f423585452afa15bc9f185b5084e561c37786f50dba343417182e9079a53c4a7c83c729d227d41638b4f1dca07f4344558785c60bb417888530fd2561cabf55918aea56268bc85b2aafb04d42da84272afa06d441e860b08d6021c23e95872b120fa400e80191fb6006c4b986ef2b1f355401255898c1620f441d81b52b1256367ed8f052b17007400d8019134e25cc39a8d2b1f69562617187e92afd561e32886cd1a1955f609a957d2b07008420d956aaafb20d4aa7813527c615142a485d30b96109c24183e92af655f437786f50dba560aac2cdbf02b9560e18995810ff219e40fc81ef2a3156061928327011d55fea838d231c4353f4710557d8b6a0f340e8951b2a7a55f477587a909fe3844ab5557d8db21e6c33c883f03f207bc3f082c7074e55f45a68afd16be2dac39a951517863782abec7fd13a231dc4108b43144e2b42abdd54f1df255ce00c956aaa9f024c0d68ef90b65546e1e683eb03a21fe4a9e8325064e260c4b089c3138226f41d68a26aa0f2d345b58d5516c94abe30b809507d945d65848cf5169938e64c68bc318ba275c3fe8b111bda2c8a41ac13509aa4e3c69f847d08d60f242da83cd084e4abcab981b5106a0074a8d85f50c0a1bbc36e8d6729fa52f241ac5df0b6a0f3471c86ef0dea1b74a788d0d22ea2d9c6ce883516b145d6a7e954e9c6f2b8471b8b469c73177c1e68e39169e2d845b78b6b2946195436c86f316b22ba471794c704861ad271cc2e305e202540da85df0b6a0f3471c86170c621fa4a7e881d22ea541a71cc2e305da0bc42da83cd0be61b34a5e8e391ea955ce09a956d879234fc010956b84b616caaa7c3cd297b3434a5e54ed96262c9467a8b6aa97b20744f389e11dca30f4a84868529794abe010825b0b66182ca2b4e21996231dc40e8d9c84b705f40d6815c826b) (ReplayFast.packedGroup 6 0x565caf0860d2bca16d49f185a32bd235ec7ed55e98f4e3f92af2c11d0d6e1c54370848108d611f47c695972b6a183409a95e1087a109c2a795e500ea348c09a842719623ba43d38307050a579e11782f29dd3006477455e581c61ff44e88cb11dd21e9caf1ca5901193ba67ed8169003625cc7748024abc3183469f8445079201c42d88ec32b5957565928b1319062b42adac11d0d6e1c5437095d520ca10f423584812b6a16d42b795711af63b1e5b38b2516b22d0c5b787731d8d577e04887b527dd56d62d584ab0a9e538cada95dd81221ed2aedc7a7050a1c8aaecc1570115575e5a68b6b16ae54445b25465864e5192aeac11d026a508a38ac6b7023a04d421386f708d61c54ae9cf470cde3e440b1860d106e2a4439182e701451c56aa681f72aa62bd456a9217232a1c5434653bb8cde3e4469f8445079201cc39391b1051e4eea75ed4fd1d7956b6ae495acaba329c457c55cfa9fa1ff44e88cb118ee537c34294faab9308bc1ab835f06ee54a2a4fc8472b8e16aa6a4d4fd084e0f242d585f71b2a56543fe89d11962537ca5586851f6a1fbc5ae8b0d293e2cf235bc11d084e1adcae48d4909023e62ae6c5f30add352622283c900e21b846a485aaab972c3c4c88b0aab9316d437091739a1a55fa75ecd952afe1ff44e88cb11b3a1a14a5546b7823a04d421384811d7a1adc7cc85b5292a07dcaa68af515f22bec32a8d549f3345cca418f990a9d571e27f8ef89d7b04742408135084e1adcae285b52afe194475e55c5a2e6520c2a7860d29cd1ade37b8d3f088a0f2403885ab0b6246c47e080c51d861adaadbc3b3071556ce1b0835cab6315cc05f8fca94b319dc1478722823b2964213811d292a1bcc36c8d64aa4719dc1448726823b1bcc08e5471a362129404893ef0b5a06cc2fc80cb2b62254a9f7c14d02ae56c403a4c8986be0d5ca388044823b296464486d908d6120409a95b7087a153ca9195bf023a4fbc3b587cf2b66177c2fc81f715fa38ec58055b3ab5207dc57e8aef15e63b1c58053ef884e56d42fc8d6583ee2bf457a921715ee0d9c3ff812b97ae30c208ecc89090211ac52c86d92a4656fc09a95b70a9e56f4255843d08fa538c2ef861727de57141e386770e3e56cc10c807528220b1c3279259061204740958d64a7df1e4c9f79439227e4ed480f852eab8b1c8c14795c1050a570eadd8fdaab8301d414a80e3011956fe2b987f9020e19dc02255bd8b563e642d855b7888a0f2403880730b5616c40d78fc11d8645e49f78725143e0d7a52ccc8914b211ac23e8f8d026a34fc9f186f32b6d56ee00c913f276a14bcadcc973075a425aadbc78f2a464b1430685a31fca56b2adac5ad29c61ebc06095b1a162022a52cc6f32a462962009c01900260d7aa91c325064e270c4b3897312c20eb484b89bc94b304d464492c50c1a1e3c42084810de62e2c3fc86772b66296421e854f00ea539c2d8871f2a4529661e48a590e4a16c417395b0ab6701c4222854f01ca038c1bf94beab6345e41af54c7963e2cf4acd8cd8a97f0d641ab8045046a44527ccc1af29cd35262d88dbf1f811ade3fc86b706bd32267cc8d490db21bcc21394bf0bbe531c5a68b5f16d62d5c6f0877d1911531e21394bf0bbe0d9ca6354bfa97e2db2ad7c23b06bd56b600c8013010a0d7aad5c6050c1215cc53a9115234e3f2aa63d4c70ffe27444e78cb1187a20b4a5d959b0efa37845ac550996a22d8c5b7950916f22652ad4c48108fa19126a4cd49292a16ac8b983c8ab4f0f4c57a4d498db2419423e8f9910a6109ca608cf122e616d49f187fd1a92274463b8d592b4b0f4c57f4cf195fa0f4c678559b87a62be2a8ac60b0c1a5632a5ec01902b952562e58d3ea2e716aca7180931df145a67728ca31bc2530a7ccc1350db24b14306860b1f3219e40fc801b03ea1e7442087e105e53e662138ebd8ff256041928327137a0234045958b1385311e5a68b09163652ac67a4a37961a019c59e46978e6a37845e189d72a2a1ff457e41a7834e1dcc3b78b52834f2d543be8b5c826b069c7dd8ebd026a1a4434b9168826b52f409a84d51d7a1bbc0d3842708d611142e585d30a924f8c241847d0dea1b741458a372b2619dc62384ab07c20f7ca1c816900325252623c72505e255e42828c47011d28de1e683e507ce3e340e88f9902d2006492991151fb644fc0128973146e1cfc329868522e644d2a5ec1a72aca04d426a8ebd0dde12040d385b5084e11ac22285cb0dba0f8c68694fd079a38844f983df2b3653e4a5e8b6eab470ba417182c6a9e32c445af8b65164653c45b554d3a9a62c8299ac3df06464cd2acace392b2a2c245878d9f1619565671c949d22ea33d45af8d9f16c9541e5a68b5f0caa541aa9cc685178632c44f489b70f8a2d9c4ca8b5caa1b0f94305801caa170a2c3934ebd834e3af47ddc41d17753af60d39565026a56547dd8ebd0de6152424081a708d6120c370950a90f72d445b4887b16dd542e2e585d3079a0f841ef959b03a254f4a9c950b2a1a2d32a9ccb4516da2dbca9c8ad2a8772c7c2f18b3c9d7b3af409a81a70b6a50eaaa7c1b52a9d56863fc832b06523f2aa1dc3232876567e34887f8a8770c8c21386f70ff21944337957e9d7b069cab281350db211f42418fbb2b2a4f8c2a485d30b9612040d3842710a650ec75e551b8652))) (q (q (ReplayFast.packedGroup 6 0x4d4740961d0dde0f1c21380a90b6a4f8c625871b15ea485c57b8afb232a354c64a471b878e35644f38ee512023e6438d8b4b14062b927cccb4714062b8238dc71b29fa532c5a4936f15bd1c6eaf49523062608f410c82c70e360c9c4b98a0312cd1c6e3fc83570e36340e40488409897168ca8888470432571c38c917081531bd424086ef084e3e642a780cd2b7a02a457a8ad5242e2bdc57d8c95077a0d8c68140a998962d545a380a915c1312eab78b4b18962b92ab7d62301860c944b9956f14b9588e3fc87190cee2104183880925dd54462d188472b8e1e9c38e8b9a9d0304d408e84272c3a11ac24086ef0dea565cb118ded9bda2c245898b0b2a222c3a6f6cded169e2d645748b250ca608242928e809bdb35644f38eab1bda2c6c58e95111641588e41a96012c462c245898b0b161e58a656b96278e7e2e9ab11c20f2c32588c2dc8b4f2c4b2ba4625c6530412312c501562396862ce40548adcac3f3434a7e820f2c32587c2dc8ae916c23674181876d196258864db87c4ac3f2d0c59c8add17c60eb418189b4ac3b1ba408e561b841e2c2a685cd0b164958665b385b9167d083e1078b58a56f16c48d88ec2906b212c95b411d823a1b4c41a5281804a35466a889a6906b04743728834a12b4a046ac4c9b95fe2dbc5928ae91686178c80f4835906a326c84a8b5716da2d943b98b6b15fa16d491b538195fa48de6ac8cfb1d35425641a8c9b0b6a1ff44e889cf18ee30f46ac8aff212a2dba41acc9b023a11042da8427106a48dc5b58b1127022c8a91bc5b5246d585e07e9114993704743728c9aac2b0dacb09c77d1969047e1ab811f06bd58460b68406ac1f27444e78c4d187a20b4b06877d16b22c745859385167558365b08b1f167a4e145864a37946e2d82ab5c8312ad6566aad5c085222a0d72ab5c77d2bfd525e2f985aa9d8f1cbc3e24c9baad63b1c08e8135292e120423586d30dda533cad583610bbe326c0d38cb529bb53745b2560b818e2beab04c0c715f1581e0628044ac0b0c9c6445603a2f216c2a4bcec72ad60474213848108fa110436986ed292d55ce0fb8af2a92f2144a4b86450bbe326c0d3882d13ea328cab954dda9ba2bf41d68b6a99372c0464d8b6cac032bfc57985b915d952de87694b6abff0f4c57b55fb836657eaafed4b516d957ee0d585aea1db43b458a5497a92e3652abdce9b2af62bca3e8c5f90b5a4fbc0d187cf0fa2192aab5c11d0dca55aaa0cc0e528314dce2559372851f0a3c773537189564dc2afccaf30bc62bbaafbd3b51fd250e2ab5cec7023a1a44213848108fa110436986ed2ad607dc631954d2aa60d9c8e58af2aad7214432285f90be617d4631954d2ad65514aa98cf50b820d9c29285df0ffa27444e78c4d196e30f467e8c87215e489c2ae8d290f8203b405680cd2bf22c041d695f6abf3177c65a876b0e4229642d480cb1fd22582afbcab716022d6c575844b226157d6ab587f8abbf57cc2fc95df0b5955ae87383252ad557ce25585f50b553b9e3918eef1dce1ed2a4bc7fd13a23134a4b87fd139e30f4af994f906e20f4c56a55f3900a273c61e94f907a62bfc5798aed07de2bbaaf8c5ad0b62182c77c55ef871657b61c295eb832e05129fdcaf316764fec59e55e18f920aa43e155cb957e40fc56b55c1960e2c646418ac4ab6b4a5c57055b187160e1c16a827caa93342c6ac4ec79d8e0474348952fa8ca1fe29ead3d516f9543e1b3872f25c93b1e08e84411d8e17dc08e86910b5a120423e864702ee55229ddd4db16c13b1e08e86910dda3b1c3fc526d81b634a286fcf0b15353b1e1928327138627144e089bd12ce0dac8e54d0b963216e45814a9d8c16437c4e147c19a5205c4627471586062b7a35bc0a3153a2952183c0bf00890a560e387c0841f16e459d411d852a525408e85f90b5a120423e926c823b047435b82950e2a525409a8d0b0bbe17d42f98ec70dee21ec240848308fa083c3fb8677011a4eec21e854f2b7a038c38c871f00ea0c1caf353bb879257242d84e7b9612572c589420f90f652542138fb3079221ec7d984a52ae2153c9dd876b05de0b9473d87ff06c2099ca878075041e023405f835caa1f05fc428864ea7773ecc2528a590e460a14ae04fb38e420bac3934ec78d6e0a5438a8d0b0bea0474a4a93bb0dc2120421e8ec7276a031ca1c4ec78cde1e8c52c8723050a57042a74d0b852a52542d594e307911c56a4a85f70b5616b4240847d0792191c0d194e2852b047421387150dc256d4a8782950c1255c476385df0ffa27444e78cb118ee30f40048fe9232a2e0a14ac11d0d6e1c54370848108d656d4a8782951a16185c2558fb30a9256f27d9d5711d8e3b4c2a74d0b823a1adc38a95b52a1e342a73dc9d1139e32c461e882d0011342e370860510f612042358295087a120c685854f27c6168ca91952e9a17181443d8fb31cf601bc18382850e460bbcadf80c30ae656c4073811f041e099a43dc0191a1500265a8800910f5342e7ed81690036342ca1c4e7b9f6601d40718e7a9f6719dcad84e7b9cf6023419295be9cf7006c73d42959a7e11141e4807100e616c48d891791f82007c2b98fb30c2e1c9404a8294aa1f1c54370811d084e5784a8755e59a563ba2a87cafd169a2dac5ab8b650ca61cfca878684abc31adc38a8135090256d4235847d1f1a) (ReplayFast.packedGroup 6 0x13f476786dd07221fe2704c135023a51c41c786910da24dcc1c88cb88fa7047409a87d3281e0a2c5cc4df5971a27123e9c135023a3ce43e98a8d008e0114b2085b127da37d23e9c4c9026a047479c838f2c4a1f4c9bd85b12bbe19bc6facdf50e4d1f4e2d4839f0dba0cacaef44c98dde0e3e1c79235023a04d421387d32c7a51c47048ec92b66109c77484c928e2365454695e4ab673b3cad94ec9a46a58f47048135023a0e3c3e99471084e3b24ad9d37b2bc93b261c792352c7a382409a811d0fa651c421385a9073e0cacaf24e098de6382409a811d071e1f4ca38963d246a11f47645471952a16a47734ec9a8e21fdc767937b1d913b3e3fb85a91d9d51c62138ee9099258ac77485a906460e9414582910e3a01d40c1812b28e2559a704c38f023a04d479c86f31c114fb63fb835e9e730ca479c4e09ac7a1f4c1c7811d026a109cad986510fee0e741cf8f830e3e056c9f689bd1c1225caad9d2352c7a1f4c1c7811d026a109cad9962b951a04aaad9c5df084e58ac2d4839f065604aa6cacee90b523b9c9b985df07220e94145829100ea060c7198d952acd38ce4de897f004a26c4ad9877319690e461958391011a38cab2dc5df189616a41cf832b137a00944d895b32cb558ae9bd91b10e424fb44de89b10ed658aab20c5a917a158f61c786bd0239584e0c180ca9dd316c41ca87269dcf0ca4b204d958366032a546c60d0656056c99d95668fa70e3c91a811d026a109c5e385ab0b5a503c255815905162a3423584810fa61bcc773839d065226f404695b31b293b9e1458159178e2f741608ee91dce19dcaef4ee982b2565cad64d95986e3ba23e9ca8d071e0474a07828b0b5a05642d584ab246a04d421386f71b2a0e7464b951b0fa60b1a6cacbc717ba0b0409586771fbe3f6400d412b937a25cc4bf89671a5a08240954a8d823a0e3ca07828b026a2e641c78a8d02390e3e6ca86f3071d57c60a983caa2d32d445b1963f16dd0e3eaf8965f023a59a484285b102a646c42ef92352c260ca46868135084e0e3cb1e839d1ea2273414381f92a0201d430285f5087a58e4623960f2ca645a43fe89e716be2d049e48b10ac7b34341c785df084e0e9cb1e966d16be58fc5b556699b2a57c408e96130652597c09a85ab0b5a5984240847d0792571c0ac8153050e0e7415e87e910a6191cb3481ceacdb34b44e88cb11a1a58f4a62966baca61a22b34c7f90a9e59960fa811e9f7f14948134d95823a04d491a965f2c2657c4b3290850b62054c8d885df0652109ca518fbf2a260e9c1ce8287051a01d400d843d1b293efe4f389e11dca30f47df9667834e20b2b32c3290b5616b41e481530902007c3fc854f03ea047c07355f1acca0474b09965f026a599caf881530652109ca8a879d051a0e741e5830905e607d43fc5667826a527ab32c11d2be20564b0983292cbe48d409a86f7090211acacb949f0c1656b2b31cb5f16d658fc5a65613a46a047409a95630bbe42149bd89bd12fe269cad99613023a597cab1908526f602342139514acbf04743488ec52cbd59862d585ad0992054c03a565f8dca597ab09d6131361597e08e9563210a4dec4de81352b66269c91a897f0bbe597c01289b10eda32d2ad9c045008e56cab2fc11d2ac6109caf8860d02b6110454e55d3826a11acae95235a46a0474b2ec66f1775596e50b8cb4a46b1b6491a511196fa14b48885659a94e3ed439a9652a46b589408e8135290605640ad9659294a109cab185df24695966213949f0c1611acb2c867300361eac35b5659811a5452b2bc3292ca9365630285f51b2959563399501046e006a91ac973004a269c91a89b0aabb0ca4aae48738e5e21cc7b3565384122ba2b28cb6b2c9f2d345af83bd2c7d36566ca8c46aabb0234047808b2ab934466888a18ac9b2c7c6418acaac975864587564991261c1ab23cb552c8b0ef47b3564396ba4a5c571564185260e92b10c5b91619583668694fd168e2d3c5a58adf169252ac3b683031c42588275ec23505e536566ca8ebd0ffa19544e88c4d2c1958fe6f08b791b4158565b58ae92c2a2d6251bcb5f15c60dc451b563d969a2b7ca5d962aac770b843f45639988e1a2435a8e3916222dac2dc8b40988f311c5a755e5937a0234047808b2bc958de5af901515c558d67258baeac6705642fc85aeac6317dc2d5562f96de2d6c5b48aeb16c652c4b16c76d28555406a80801aac570dc465a54b98bee52e2b13c78f29255896ab2811cac472a540478c4b8e423ecc3da411d823a1b74625560383ee5824b058af515aa1dbca354c4b823a1bbc6254fb1812a3ec2afad5bd0a9d577e046808f011621ea625c11d0dea02a4625961d29d555be4c88af49897047436e8c4aa4b308ec1ab4c4b823a1bbc08e847d24b2163c91e961d292a02a409a8c4b01c605fc3278647101217d42fc887b234e0232625d61d023a49642c7923d292a3a04054961d023a1bd492c843d08fa163c91e9495026a577caf9887b0b1e312cafa91a70fee548e18392eeaa23589c5755259ac3a02a408e86ef0dea1b74a75811d2c3a12042228071079211f469f813518964adcb018358a2e31dcc3584e81ab7a520c77c809329cd39967d993731cc9312e404837b24b102a608e86dd01511c6e38c87f88153587408e84270dea02a457f8b4f2c4a2d62054c11d0dea)) (q (ReplayFast.packedGroup 6 0x577c2838329050e21ec1ce8235057a0bca1c8d3e307220a2c5d24e398dde04aa6b2c79b108a1f7c2834703ab1614ba095c12b051e019c09a87030b96508a381c1350256019c962412b851e16d409a84270256110421a811d22e60e469f183910fee19dc938815b2bbd0e46a85828b0b4e12ac6a4927107220e82095c28f0a8a019c381812a953b01240228574825710d409546978d2e57f43fe89d1139e31dc61e8d592af62dba095c28f1ace172c9f180670b6a04d4213811d0de62a74686950918ba056c0958329050e0e741d396632cda34b4a4d89d11962532cb354c5d8b663524938832b2a6d2a769f1828b119a1fdc33b927102b604aa466d3e30e4e169c6f6406780ce0a3c2d285a309aa04d44668a9d0be6181c3028c5d0dd21bd436e938f189635942ee81871795317654e86070be60a3c2d281350a8a4f8c21a811d24e235241959504988f2b945b38b4b15f62b34104836900292a7654e860d0c1604d40338835119a0a3c2d184d50b6a109c71c8c47271e111437a86dd003a3eccb068d0d29fa1a144c68bc318ba27a46ac95029c732a7414793e3026a16946f680a9886a02a26b3c43b2c493596b01953a953b2334033828f09aa04d46238d651f622a74222938f0bba008c37a86dd00de560c14b8f311acd2a766b2828f27c610d414785a5026a2a726b2cc47119a019c14785a30bbe16d42139495083a4dcc7d986dd2a123434b338e2113e5311e3748066953b04746a4927106563eba466c6ef00cd18be5a1909515e513261738ee880cf45a454e84c9051e177c2da84270c5e019ca8c8607086e3b22033c28f09aa45a431785dd030e169409a8427119a181c03386d90de62f2c6b240678c5e233454e8607099245a420e85df0dce1b3c5dd8066919b0a3c26a91690c5e17740c38a9d099216942da8427119a1b6437994ed188e38e4a6548cd8bbe51c421386cf29da2f446bd88cca8e3109ca5b94ed086e311c71c86d91bc2583ca61462f884e0a3c2da85f322d218bca768a9d1af653c2317c28f09aa173c03a862f0c6213249b99169153a16d421383090fd21daca3885f70be6177ca769509294737c44165471886e13228b4c43509913b26a7e94c12946353c7644e338b4a4f8c6f6c32324e12a76264828f0b4610747d99371003a18345ba876b0bbe16d434bc69716d638ec5b746979ab2279c4f08ca3187a1ff44168b6c89930a3c09a811d099213542ef84270d2e1114acf86e50da60cac1948e3301162a7234bc5a509024f8c2e58d4924e20cac21395650d2d3526194828707491a5e04695152a0913261478135023a0c8c2d283a52b3e0a2c9f18d3e851f0a3c20d85ab1a920a3c20d841d071e1a5c09a8427099245a441a8607086e10d437a86dd1a1a53f4b068685131e241c6f696012c3e3e645d38ad6a7f337cc5745257aac22cf46ac8f672c9545a62648d49051e106c20e838f0d2e109c21b86f50dba177c8b492572ccd359e21384371ace1b74a7453f38c0a182400e53ed8a0a1eca9b9c5f50bf200729b7d6211679495ea7e89f513e63b9463b9233169e48d65a59645169148ce7da909115c53f0630587d3003935263778697851e106c34b85aa904748ac15388229937326c57e8b6b16be2d34a5a87352539326e3fe8c9b13a2273c6588c3d298e25fca649257293528de5b08b3d15963c54acd8fa092ff569c92b95a492b34fe43234697851e107420d838f12fe181c34b8437086a352234bc97f0bee0a3c20d8607083a0e3c26480210b623f040b08409084e10dc21a86d90de63434b1c8c47005a1a5c57f8a7b15662dac5898ae916862c944ac820704020dc42db888510ba0c846e546978d2e3c5451b51038616579a4bfc28f0836132420e838f086e25fc21385df294653f48818ec90ffa27444e78cb118ee30f440f88311e2a3ed4ad3497f851e132420d91b1083a0e3c2d880211f8210dc037841924661b6c91a885312fe1e6423e963b0d9948d62fa801d0f3246a2919c5df084e45a49198cf0a2d32c045b783ad22d1019e91a8b0116da2dbc58a8b4515d60eb41b88066a46b48cc57e8b6b16222d042dc9094a467347c83bd56b10593eee1048ad69d932d7c5a68b650e5a3b227dbc8db044d3ba617082c69d932d7c5a68b6524663ed2704c23b05e525fe00e830f072913267dd828e872b13dc28287e8871f46c49b98fb300390a3e08e8135051e0e541c78bc70b56558c5ee9565079212042a78bbb2cca339a1c7c11d072a0a3c84285b10726054c9bd83a7071e04d4264959f0ff207d44bf8f9d088925fe240854f023e339a3e9c8491e1d1326842937b084e269c4e186ef004a1324a89872f16f23eda1cac28f071e047409a83952ac6598419493f2872b109c842937b23620e5430587d3065241dc00d47d3934e270c37780250e5e13248168fb68993269c012872f0da21bac4bf936f12cd0e561ca84c9210a4decab286dd2bbd0e561ca84c986520e740fc8bba872b1b5c3719520851f0e3c08e81350fa613245e385ab0b5a503c5ee8159072a0b04147871b108d0a3e37784ab023a382433b9655051d382637784ab011a55e439186912469132609a811d28e213243e983a7084e3824ae98a8d12fe00944e1956512e6194c39f91570d09382609a811d28e23824764937b1dd248d633795de9d9304d408e9471071e) (q (ReplayFast.packedGroup 6 0x546e2e185c11109422e376908aaa3316cc0be90daa117422c372868f018e2bf2a15c3ad2855542607c8044aa0f19743545503a6f213b44dc8e1f155953ce2bb84750ae153c63958b82a1171ff434786e529e253cc33483d30632422a5e6ccb718ee29c4604872b179953ce33494b715fe1ff457d8af70ee627444e78c77187a20b42ef87f9064a0c9c4b09357291e16d44c4508b939e30f4417908b13a231dc65183b314e21cac75f54f18d1e1b94376954d018e5824b058ad506d64c1e3ff930713a13afe48689f5070a20bc1398ebea9d30ecc18c8384815b02b4a64c3bd1991530eb008d7aa983067c24d54b78d2a02a2865cf71219552d61b48116a8e3069c41747b593e6124c44987048d1f1ed43478bbaa87716e45a25375a7c616b29b8c4b126f5454eab38bc698db31b45c44f4f8c164dd2798c39f0b4a4b126cac4930e1d32361f094f2989730f464694990c8650ea558c329074a0bcc0ac801a8ad30cac2b447b580ce1b9455886690f6a3cc4625948f13623d3c9b88d9529ea06d4a1c4f319e624dc46ca94f5036a14ba3dac66906522a541499471094a12ac391821300ea1ed40a994f51dcd3cc6a478f4f1379312e55886690dca3cc49b88c4b095a36541e694f5036a006caba4d95a6e2312c25685a90b4612947738d952cb53cc63fe8ab10cd21b9403389cf187a454ca478f4f296a270cb118b5916ce0a4c10984a50ee6503c03a882f079a3cc2a5ac0670dca2ac48a989d118ee19a4a478f4f2c4652d425284ab0526084c391940f00ea1ed4a7a8f309e9f0cac0ad9273178e16ccac994f5094a12ac03a8f4f003152d6033948f011e02343da8723051639fca07548f895a10943908503189551c654a829303f612ac39182ef0f692ac63728ab116de2db45b18b692703348c983cc772c89341e683882ea5e724a447952b388aa1092558c6ed15614a0687a8704a42316b42d58153094201d28b4cb611c8e2d9a87ac5b521e92ac637281a7156245a432887f70cda48440ad9273074a49c41cf85df04e60a5c1d382e725022d945b5887316bd4a0665a836106ad49ce0ad8bc724e20e7c2d993e31c72061c26585dca42319b433587f722ff04749085173874e4c1a8b4c6e522e62ac68b48ab0a2e745cc372917f042e0ca44e6839d237349cc1d2517f939a0b0455891691731114e229808ea2e7019c34f46498c9612143245169879a0e4209ac9cd026a085a7a7c1b11e9d14be00c852e9e9f06140654ee99c72503a764c79325e538e62e6955e9c6f4acc10b4e2189561e443904d678b96152a6b2c3c322fd353e3c388908e0735c43814c9ba4e24f8a44bc1ff0636088444b4c6d894e023a62ec4a700392e6e03991b896eb19ac336808d1e9d1c0e08e85768d7335ec5b7439186ce34b44e78ca3187a0e4234bcc91198d0e461c88643154629ac516919b16b10e465538a6f1462466c5b0428f9ea2132209ac2c107410476335866d0089019e05486dd026a02a403386971e8e211cae387a90d72210c962939f051e16d408e839127861c0c2e588588e07109caca439189aa109c6fb85b302b21c0c7ed411d826a02a403386971e8e211cae387a90d724b149cf828f0b6a109c5ba811d278610ec1c894f096eb13542da8df7119a16ccacf815906523f6c940852e919b00740ac85b28d2f02a4033828f0b6a2e6c23588cd023a008420d85b302fa45e40ae81a318da31745ba86d90ed6326c2e58696993711f4832848110a2193262ec46b083616cc0be91790042057463685b5084e31742e594c11ace1b6c64d4c5d884e1b64aca48cd851e019c09a8d4f27c635942d3927118ba1fdc4664d659a9e02a4033828f173611ac2a2856f0b964f8c2da84270b66056c6b28e210fee107433786732a3d3886a858d67aafe1fc43f795072a123b24a09949b291e4e2c5b04d658db202a26a7cb9b051e135423580a900ce16d421383c9271e120436c856f20ca53b42e780752a16541ca7e8d4e919b0a2c4664cf1961633d458e40a981522e6c033813519e2359441a90649acb3594054828f09aa2e6c67886f5088a008c010848108fa0f24033813520ca16cc2e7917902ba02440d1823d0c9a20241ae4d6581520a3c26a8b9b19e21bd4377844508fa4e3c1e4846b00ce16d409a842720ca16cc2e7815900ea542c3d68507003a0a0c3d694fd1a1a542471081a71c6e264c4db86ab043e0bcc17a95390f8a2d2a678c0a917360a3c26a84450042120423e83c908d6019c2da8135084e41942d985cf19e204ac6b2815d0346193442694ed1af6575a6b2c135051e13540548b9b088a019c832846b19e204ac2e78075079216cc9c785b5084e0564a8595951aca213400e879d108933c614784d501522e6c222806720ca173c1e485b30042120423e938f08d616d42138d6702ba564404981a30c9a33c47d68c4a99e354241c88cf09bdb53b46bd964e9acf0a3c26a80a917364e3c5dd44c9899208f25cdd565086e58721cdc7b1108d0e4e41094ec872335eca764287a7022db2095ccad0c7a565a054c287015204ac033828f1ace11ac9228287026a210c40492c50b964f8c2a485d30a8a120c21a86f51bda056c0ac81d1027a54a41ac951b06520e4c1cd808d17350a1e143843502390a1e033828f1ace11ac71c93e3026a0e443d68c5d08fa10d40ad85a702b2) (ReplayFast.packedGroup 6 0x5ac663493586e224d27ddc75500ce4d6a49ac61b0bbe2f9c4e88c77249e2c2c73c89db10f2273c61e89d711ce31345168a6b15462c742f585ed0a4a33c45d692f9119224d417b83d5080a20bc0e482db04aa044c0888d291ffa3a52678cb0b085e17046784207a1aa0e441038a11149e2a1c56b8ae91f762b743fe89d113ae273c63b9319132e30f46d68e4b0e9658827ddcad70ffa273c61e89d7132e392c4e8931918ee313430d8a87149e28442ef924f2ba62f9c64c92f915b12f9e290858119660424a4084850eae1f5c5f342078ffa3eec86a839106e2081a0b5c94502d65876288862a93e319d44f844858ade15c422c8455020e296454e420793ae265c329960313a232c467589db10f2273c61e88e7189a214c2428ab31626081c5a1448593b225f424280a1013a2a3c54d85b90c5512164e88cb123124c644eb89972c2a194cb018ceb139e30f463b8c4d0bbe588458395d32c3a3264238848525f215bc58c56218bce17a4b0fcb7d1ef22eb2b0ec9d11962462498c89d7132e5854329960319d6276c43c89cf187a239c63b8c4d0bbe39e41038bad2ba620bc64c876b16fa064c202840105ea0eb43f48af30e561d5c40e85b5281d3eee3fe868f21aa3eec1c8561584461e1c75854ed962610bca76960f898a1a12b06c28b00e94d6e3aa84a50b9a136a765c9db10f2274463b83c11d96208298ccc7719621d2498c90e09f77194c4eb89972c0627446588ceb11ce1be43dc95e71f7655e45894fbb8ca6275c4cb960326b63eeab01c041007e1aba9adc9cf187a186c4e88cb12312574c64c86532b26275c4cb8e4b19d631dc62692f90ca627446589593231233ac4eb899718ee082473c8689175a2214444842d126a5654831935b10c5574e32989d11962564c4e78c3d13ae265c7258ceb18ee3134415819f1d621aa401f84ed2ba5579e1b59228aba74be44344fbb939e30f44eb89971c9627446588ceb18ee328c3298a571f762a3c1b5931b0d1245cc415919aa1ab1a3c5a390d515bd56ce1ea882eab3f129426d517598ee31345848a67153e28a497c85c122ea55d6261881ca1ab2d3c86a87fd0ca255d41e98bbb15e955d6651836b14ce2a7c514919aa1ab2c243fe89d7132e274463b8c4d06d6299c54f8a292aea2ce4a558f790bc6179c2f490d510420f0cacf8787112a10a449b9594ab3f275c4cb89d1189a45243558223085155d63fe89d7132e328c5338a9f1452186c1b5919b10560f540cf86a92aea13b422588689c5701845d6894916fa14449ac86289acf16346b340a9884e38ac05449cb975a14442df81c50c4d220673c937c840f0dc42f485e70bc6081c4178787112a24dcaca80d31746272a103c3710bd2179c41583d52292567c44a89cb040e0aa4157888104ae275402652f98bda2df497c8bacab3f17a406952f98b864be44105595801e088422786aeab2710bc3a48684ab23054c2d6558b89d24c2a209c77d0ffe52344e889d7139e265c61e8aad0c8613b41ea819f0106225446e8937044e104c0f0890e882713b42ac8413089d35ae1b5874f134a26a444680dd1c6a35ac19f557984120dac3ff89d119621a242168d250986275c4cb88e70dfa276c43c89cf187a32dcabc87852b220f5cac5559186d622444d2874f00b64fac18e8350ab172e8c3a789a51352224444693592aff0eec200557984120dac3ff89d119621a2421689d7132e239c37e957586d61ffc4eb899722921aa435589cf187a274465a882f09da067c550849b22024d6aab5c1a32acf05dc0e754bf926210c2958c5cb255145ce3ff89cf187a275c4cb8cb50d5220bc550840b125a10c2779ccb50d52111c2ef8dec86671cd46588c771b8a53146b189951b4213040b983331de6456a5f3ce390c8910861048d6287231a3c68683911a5a27444eb8cb11126265c2108ab316b22d3c5b095a515d25854a938db1155a594c1c083d51b8a34942768aa10d121cdc4768923081649ac24b8be688431a3c69689cf187a275c4cb89d1196e31dc658839106ce34342109173154e29bc5188b4916a62b8c6ac94c51c960f5c927931b077a08242da8427068603340b8854d175a15ec5be8df9163d45ce210868f1a5a275c4cb89d118ee557c3be8aad1c76111c2ef8ded0bbe25fc6e6949a9bdb15ec2b74dcd912631dc4ca90f517e525fe63485210b1a172c95489590fae068c0bb8067039e1224094854c88431a3c69689cf187a274465b8c7719620d9cab3955f0efa3a6c3478d2d13a231dc1b38cb1196e559caaf8391084231dc65883170646488c6ac897f0a662bb2210c68f06ce34b44e88cb118ee32dcab389d7132e557c6d8821f0efa38ec4498391079a3434210835706be0dfc0808dcd2936368439a917288431a3c69689d118ee0d9c6588cb72ace557c4eb899707220f3429084211bda36c4556821f088e0d5c1af837f024a4ac2210c5810be64aac3fc8cb30ade0dfc708842102121164a5f55679a1a2d245718b0d1ab253141de82092acb14e41a1555f9b162d1a6f6c68f084e02a46f6966d0fae16d42ef95a8aa7303b408c552986d654a43ff5537820e1154024551f95ee1df457c4bd59a5a2f546c1508b9a661aa2607c5f90b591a3e34786e521162db4a8f8b6f1a9a19a458094b714e21caca478c0eaa532f344e855219a3a2682a8fcd4d2aa1))))) (q (q (q (ReplayFast.packedGroup 6 0x2c445b58653155e29dc51c83bd06c6447459185eb0bda14949ea8393885e1704ac98b7907254f5632782090ca655e44808e1f258e23141a19615085a0c7406e93d4aaf3279c8cd956587aa22026e9c061175a25246e952b38f0a11343544dd396fa14446e95173843e0d5a4acd1890e96256288ec5f317cd3eee2dc8aaf14ee28e41e6883113ea27cc4fc8e1f18ee25f4b0a8e7900c22eb44a4862709ba3bce1f083df0a5d189e5be8511037e189a752c7492b2625665bc8dac8c9f46241c8cb79249d05ae347864f15be05ac3958b4f06d63f320b5c68f0c9e2b7c5a38a67153e05ac29883910df21ee45a78e2b16720dac3ff89d1139e276c63b8cb7187a21e47bc8959196a33cc418878707ae2df45c183bd1ab2228449385bd0e9a081417e8ab9068627547524d2ba7c6503a4acc68f0c9e2b7c1b587ff13b621e44e78c3d13a231dc651816b1c5607dc57a8b39169e299c54f8a2912b22e0c6ac83d50c3e16f45df96208fb319d425692b28c9f0e440b58d6b0f7234ac779872b0eae1f5c3ec8f8127c6193c7dd8ae121af2ecc5ac4fbb8d1e3eea80fcd2515a9193e2c6864f02fe48f2779cd2b072205ac0338e2b203e2b845ac81f715ee08241b587ff196a27444e7876b18ee32dc61e8831079a3bcc1de911d0685407e1c8816b1c5634ac3478d6b0f723eee7dd8a11149e2a1c5748add1a5a0d9c71d89d119461e143c3919b18ee4c641eb924f2c3d3eee329853103ee34b41b38e3b13a2275c4e789db0f0a1e1c65888e7132e30f443c8ceb2bce580c41883cd196e32c432986f907ae2df445089271f762d0c57f96531a4a30c486b832309860c747fe874f074e016c17e82cb13aa037a7ddccb718ee32c498c9189175a0f04410820902e20d0a779c5b527c6208414583a7192d38ae0338d669a570e440b58d6b0bbe0abc69594990af638ac3ab93e326ea1ebc2a74e2b872205ac6b58d2b16b2177c1578b3b15c20dc47158af72bfe0eb49474e2b872205ac6b58d2b16b22b843fe89d118ee493c1b889cf187a32c465185df055e2cec5168a6b154625641ea931b2c4135ae3aa84a50a3a10f42e884da9a570e440b585df1ad61d5c9f193750f5e34ac32980a90aa535ae1c8816b0bbe0abc6b58ae915ba2a1c5278a110ffa380e4e889d7139e31dc98c8997187a493c72596209ad7347c3fe89d7132e194c1c8816b0bbe0abc1b88d6b1c0620ac779957a9c070dc432989d7132e580c4e88cb119d6276c43c8ca31bda466ca724ded813a027c2024d6b93ae239c34795e706e2275c4cb96150ca6580c4e88cb119d631dc651839102d6177c157853112b220ac354844712fe4c648b98e0292ff177c6f694a092b30e440b585df105e1dac4ac9357178e503c858919b138525662ef82af10a616d49f1828b0e461fdc4ac83a7057a20843f494a108e237b24acd3e3051635ac39242af8b1a172c63492a912b257cc9ab87d70f9e05dc0d1806712fe073c52c854d01c201220b5c3910d1e05ac1578ae1168e2c2c5168a6b15461ee45ac901f09661d54252851d00ce136c7dd85b516761ff44e889cf13b2328c76b8c77187a25f46d6882d10624334715501f96b2407c5854e2b8e960b74715501f86e2405480f89d1139e2bdc6588c77196e30f441883cd06463ff41d3881f104247dc10495650d114d6e00c913ea1af194c6928371202a27446588cb706762ae461883bb0986418286ac4e10d5135ae2d383a286eb129428e84da855f05ac34783910f720dd45148a9f14ce2c245a78d6b167252ac3fe89d1139e27646518ed718ee30f44be8dad104220b46798623055e1e1c25f8e2a9ad72b7c3dc861b0a423eec5338a9f0df20dc480f87ff196a2bd44e889cf13b61e143c38c77196e30f443c8e7910620f341eb832316fa224449388c71ffa0e9c40f88210b821d341028bbf0686036c0e4437582d61ee41ba8a11149e2a1c56b8ae91ad62b743fe89d113ae273c4ec8ca31dae31dc98c8997187a25f46d68e4b19e61d2c7154d6b95ae2a1c5278a1121aa0dcc55d92ab0ffa2b644e889d7139e14946488c77132e30f49278e4b1ad543563ff8cb513a2273c3c2878718ee30f49278d6b840e20c25c0d1af2031272e53d8a3d2ca638fc9f58c31085a35aa49ac9450a210dd649a865302d60e443dc901513a2275c4e789d9196231dc4cb8c3d12fa33acb01961521be0dd45898b07249e4c64679883107ae2df4448894513950dd680a87b906e924d61b8893486eb194c4eb89972c0627446588ceb0df22e041ba49358d1e1ffc4eb88e7072205acaf389349ffb0e7c1ce81532c1924d63ff89cf187a3fa44eb89972c2a194cb0189d1196233ac2908fbb126a2c4c5769319231232d467988310ed60f341eb8b7d06462eb40b08f8100ea42c4938828b02b62e944e249358ca61ffc4eb89972c0627446588ceb0df21ee449a8b81a31255e249ac7ff0f720dd64eb89972c2a194cb0189d1196233ac4e78c3d0df233cc4189579040f31dc98c8880840327644be89d11962071c5c0862b097643820b5d0d50bbe0e443dc8207154629ac5168ae116162d643fe89d113ae273c4ec8935189a31dc4738c3d12fa2cec10794991b5a179c2f488210e921d2c0b58201189e0dd48688ac8989f435c41782cf05b2093a100c2010d06150c627816f1b5105ae5358aa31122) (ReplayFast.packedGroup 6 0x20c5b093d511ba1f64aef81d7044d21465aa8b4716b22c2c107938a840f26445558a3514e62cfc3fe89d1139e380c61e8cf3040d11c60b588510d1e55c42388cf10bbe33d46e78e591695373e3298deb1a5933c62e595a91acd11c630d816b0d1e55c423885df0be633c46e786532b2a51dc3fe89d113ae273c4cb8c3d2c064acc1034cf196aa2d1c5ac8cf125f1373e5a58b4f16361dcc8ba4207996233ac63b8653105a20c43b9878715562d9c6e7820688e305ac347957108e233d65aa8b4728fe2d62238c16b10a21a3cab88cf516962d3c3fe877313a245d463b8b1b1ab216042da847099eb05ac428868f2ae2565467a8649037241bca3b86530ffa275c4cb92b32c0627446588ceb13b621e44e78c3d0a4a243cac78b6715661dcc671924d063a20bc416844b10be0f54550558f8ca6580c6588ceb18ee264498c8e4b1b9e2aac4408367193d41be347816b19ea21442c084718c8a11c42b74cf58ca655c42da8e390536563ca3b85250ffa33d44e889d7005e10bc2168c4d132e375cb018c770ca635644878ab3063641baac7d5710ffa155c329861b13a2275c4e78c77132e30f4b018d5916ce2acc3b98ce319ba20bcac7882ca5f31cfc5858a2d14d62a8c3fe8b1d13a2275c4e78525189a31dc74e8c3d1922493c40f92210f861f2c3bd83f125f220c2849cb6721262bfaaf5cd5915a145d658485250ffa27444eb89cf1d3a30f46488dd1105a20bc1ea9174ab2b2c3c4c88b12a8ef2c844c88b24a77f0c641d98c09067a080c14f80b32b6257aca74416b8de605aa8efc0b301bd3d7e2dc8e169bd7274465880a91acd0e4e6ec8f5e82d71a3c0b58aeb16de0e4c2ef8b5116b6194c5b68a41156e1ee4b3291df06e225ec4f389d113ae32c465b8997015246246f58b45277e13945698595077a08241a180cd287735642da854c89cb262c0e385bd0b7e139431453bf8bbe194c5208ab7162a564c2dc90a90c4613965d689470a22139486a4deb96da477c4e88b6f1ace17cc5938b510ca62c545a88cb12b2632dc6268aeb16da0dc453f8a41156e37ac70b853904812f7644287d1a0c651dc42e46b9910a2eb44488947037e5872313c653110a2eb41a8893310ba251c31385e52b290e4e0b5868f16a259944f386b9078e2dbc1d38da116c61f44695875707262f745e385ad2c1a26c25eed32116dd1f465b783a71b422d8c58a87d117ba1cac16288271dd250ea5eecb6f074e36845b19357178e26c41498bdd223a45460ac8be787c20e923e8cb6f074e4c8235cd66513ce246c486816b16de1a3c5a88b6d14822adc35c966b16020eb45388da10e563f143a4874b17ce14c42d6813f0fa22d148d7888511122eb447588a311f20d9c84b8319199251748a895b08fa3019c3e893be97cf1a3c0b58b5116de59944f38b0114e21d2c3a48fc5075a36846ac8b5b16da290455b8b151cf216e44428be7168959be005831f03b657bab36c38b07a205125f3c93b162a194c53f8a410de62bac8ef837113a2275c4e7899719fa2f9c59390ed1b963064190831f09322174216844b082d59ae347816b2cca279c35c8b6f2cd63f145c1566b978e4d5c4d8829306523ce41d181ad02a659a67c0911c8d731ae45b6566582d634745b646b98b6a1ae2b30c3290745597e174839eacb70c64461565586322552b27c01d24a53f967c087931fc941c66588cb720e2243a0b5c6f302d559067088d86ac7b0f5c663563b866a34a2b1cc3a906ce0ffab15c31915e55896050809d0c55588e0b68db49b9f1d2c6e782ab103d26ee19289baac3f44747e5560d82b24472af9c22f0109579e4f98fe89bd3080cad84391872237126d4c5bd1bd1353e2a1853b01ba36a25c0c5e70bd246bc5c088851a9e20baae9c1df044d563e16c84ed033e21a2a40c08f0961510e40e8a712c0150b60bb85aca77f4f8c9ba85ab094a1ebc2a9534fa49e221288ec6771c42447400d5273804619d4a16511d8f2629623e8c0730b9631a49ab87d129ce4efa816c79300353f7e33a84ad13b92a562528a949f7712940c280749eb727142dc89c099270cac939934f00310e4e33a84ad1c423b2446642af9382270c8be89c482d705ac5b582af0e562b9c34783931699256685489538c462eb42708485928e189a1cac5391eb50abe0b582af15ce1a3c5a68b6b16be1cd41c9cb57205a38fa157c68f02d62b9c5a68393055e019c6498afd064638ac24289591f620e5430b81b502b23e0c93893e30796060c2a9439590a612ac3c88517072a1c94159895292b30c8c4ac93d51f761e443c9852f02b249c49ba4fbb9d4a26f433a944292b30f841ef852f09561e44ac78724890b15ec24286090c0a14bc3c982911d920f7c7678724855f177c15795fd0af61216a798109290212121c9c16b0d1e019c5ab895907253d0e0ad832b24e632041d2860905220062752c67706523f7a1c9c68f02d62c445738b4d04122dac5ab86530f720ef41b18c930c9e2bf419183930fb244745dd8b410cee3a947dd89bd1912056c7a1823c87272c445b58653155e29dc51c8b230a4a0e4c32995d313ea33ccabc55d392024b1c92888c5068610b4837c31d173d25665888b6b169a194c57395d316823a944ac85e70bd241ba9eac32b24e541be1048aaf14ee28e41de83632af24f54772890120de0d0aae9cae7169a)) (q (ReplayFast.packedGroup 6 0x5046298816b151a181c2ef82af109a503e6ac8d0d0de634b41b389d1139e32dc67e940f14522a7c5338adf15ea2ce458d90730752360c7bc85bd06320cf40ff8885121e45546d7540f996e32c4a62940f14e20eb43418ea6a81f32c4a62802f15160ccc57c4a95817e042a546c16b0fae019c42682af0ffa274463b8cb7152a4b7454693bf9ab25804a558a710e6a2cf48be8b0ca7672bfc9d7c3a906ce0c644f752dd8b5a154ca7381ad25892a5665b8c770b6a3564546cb4f15fe0dd650186f315d10abe157875702d62a541ba85f71dd10dd60b582af0fae2a54787878f0e564b743fe89d118ee20fc305860d06ea2a3400e8fdb00364b7e7ad8e7c86eb183430585b50b4621045fc83e52a1a0dd296ec2af1f022a540a9816b0f1e1d5c39585d31a562e2c2d8860d151a12b480f8c531fb5407e1f28ea501192a56157816b0f1e1f5c39587fd13a231dc7a7883f0c1a1bcc80f8a711529407e57a8af70ca6407a798d4e312b12a567f08fda93ff00649da95b9227d256654a85ac855f25640b582af13fe4b7496f838f0c1a44742fb860b00ce1bccae1911d04320f1c1c7808d275e3cc49d953af878e1e3cad18840a5bf183488e878f0de639d296ec16b13fe1f827d6c0e30aa5325e9ab85ad2b3e325a7cdc019003a4b72747c3e91d1d27fe0b58959078e213415780670f1e1bcc4ff860b0c1a447410c8e75071e570c746cd6b011a3a3403a8f3182a2038c2a681890b2a074a746c285282139d6306860b27c6168c51f95e90cea570a4ffc2af1ad62564033816b0f1e27fc9ab85ad192f4fbc54ad4e70aa527fe0b592c5055e4f8c0b58959078e1bcc3c790b10432504414285b51a5a274463b87df2ad24b744e583eb0031272e0338f8d095611d42d980c10aa125663798958935b0f8c7474959855e05ac69683672d0a27449f1940f196e2a341c7860d223a25cc4b389c3077a27fa157c6f3055d1f863c7883e871f19d4256838e86eb006496f42af9a5a274463b8f9b152a49cc0b5878f055e3d3c41f88410c1a17dc88e967a855f05ac54a8c971a5a274463b8f9b00ce0dd403a92730f1e1ee442687e112b20abc88e860d07d64b124acc161105202ac0a88b8b0b6216b42ef860d0c0e20ec00c89590e3e470a4acc3671a5a274463b967d1a220b244ec897d21be275c4cb8cb719621be439182f30ca2087c4ac96011f32580c35586af09de1e2c22589ad117623b442f831f1cea2d3c5898ae929da272a73ad601121632dc63b94ab075a207c487874b277d25661b38d2d13a231dcb3e8d1113b225f486f8cb71962356453d8b59169e2c4c57f8b4315d253b478b895906322ae264bca951a5a274463b8f9b02d61e3c7468c971e6205f40c28e7510813a3633b8e8d0e453cc60b58a950b6a34b44e88c771f3649cc3c792dd192e05f40c28e7526d24b1430685a300323eb439282e70fee322273ac5b524e634b44e88c7725ba1e3c9d787230fee032c0d883e92b39325e69689d118ee3e6c54a927302d61e3cb1380750fee12949d88725143e322254acd2d13a231dc65b8f9b02d61e3c54a957702a639d40b58f312b762a34306860b06ce1e3c64b883b074e4fc4148801d227e25cc4ffc03113fd4fc639187f707493cc688e83e71dcd325e0b5884d0f1e56ec305860d151a20ec64b8291003a59e47ed4a9582d61e3c71c8f9f1cea05ac3c7966b00e2129454a96270e4a1fdc9f88f30acd705acadd883b0b463ff43fb8facab7705ac9bfc3e325893e6e0b5966b2d0a1e3c8588219078e3e6c7a7883f10821834ad1801d00320aba7cdc16b2cd62e6cb4283c70f1e42c410c9411050a3e6c305860d1fb60074add4f9ba6ae4b14157937f1f355a160b5878f05161c8c39283e32d073b3c962568190823d3c5ec567f8c0e20fa9d9d3b300e959f6aa48b24acf70abc1f48018acf33d6c6ac567793863d6c6bd557780ce1e3c03a84a52b3e55dc3ef8840aceb0f9ca7f801d2ce700644e2567181f601129d9c4a527654fc641d93f10b6559ae426878f0bee20fab32c0e51b0158f64cb8e9d0eee3ac416687c4ac3b0354504560dab7a154a490c9210c85563e3f9908ca6fb194c6028a090d09220e4418930a5f346942a75175a34a520a837c36d157938ee0ad808e9c0742a45044deb8b2a152a5eacbd515ed1a3e1e983a906323afa244c5230911081e4ee8d2a82d705ac34795710ffa05ac1038b690d1e2d4437fcb6f0e7e1bfa6e7c3350d1133d64c88b3e99e3018ca07497f8c8e11f46b34471852607ea103c16b0d1e55c4238820712fe2d2c5a387731c761dcc59c8b4f14ce2a7c51487fd13a2275c4e78c771d3a30f46e8882f07aa4744b10497f92fe2d545ac8b3b19e21ff439f89d1139e31dc61e924f103a20b495388310b7a16fc3bd963c99e32cec5ac8a2d14d62a8c3fe873f13a2275c63b8e9d249e207430e85bd0f861decb10497f99e22d9c3b98d2d13ae273c4cb8c3d19c6111c4bf882c99e326445558a3514e62cfc1b387ff13a2275c4e78ca31c0631dc98c8997187a466c679924f1ef2392c9be420788e205ac3479571040e21465a784139672552c58442078d1e05ac37b957108e2214411f86532b2a081c5b387fd0ee627444e78367196230f40549093105a177c5b38773291a2d0c5598a7b0ca620b462292a70bd2528420983cd07aa) (ReplayFast.packedGroup 6 0x38ae00c801b25be388600c801b253e25ca5dec4a5177925fe6c585cb18d216344bf4bc58b9616ac3888e2a92ff2f140d1897e978b172c7984475803a006400d8973004a4e2c2da8f30826f004c37b823f09ba04dc68694fd08ea362c6e18bc50ed61ff44e889d71962224c4cb8e2116ce2d645a78b6129be2eac5fb963d29da331498581df044e237e46f89429c43004c09b8e74978b004c6c58515026e53f46868e2116ce2d645a78b610ffa1db44e889d71126265c6628e4709262f1273ad4fd1a1a388676985ab09261ff44e88c771bc2207c1d68af69bc331dc449881f1e2a1c143b68a7115f5370e22c8f889b17004c42c4c97a95a2d9a23ac013026e1d840338093023e216209bc16b0026325c42c85151f1a11d423c8459026d190626c85aa826f024c42c84ab171616cc2da85cf0c8245e4a7381370ffa27446268c772bd6356464dcb131aea2c9264bc16b0f4a2e2c2e58eea80271b940094c898fee19ac3368c8897bb0f9c9ea808a951b19a47104a498f3a56aa4e5cb0b041e35623f0c4cb0b651f7e1d993b487f70dc46c19073215a429c0ff838c816319a4a7a872312821a7a009c01302d602c41fd8f050fbe2dac5a68b5f0e6a2e0c4f392690de62b9a3efc7df0fae3c3a3efc2910f3a0f9476496830e49136e195839487f705ac9bf80b0849332c463b889309b5081e2558206823f172c4ac40b1802605ac05885f7109a139496240b180262d0457e8b6b075a2d5c5a6865314ee28e43dc816b07f62c442dc882113ce27844f58ee51d56257470f897d2b26092408f8b23270a14946eb842d11863064058831f10be251c27287de84932dac588865315fa0eb45a085b91042279c772959313d625f470f895d1d56278453b8a390f721f3c1248f3516464e142928dd7085a230c60c80b1063e217c4a387df8a224b142ef862284931f3c3eb8b6b1622194c57e83ad168216e441089e71dca564c4f6887913d625f46518e1f155e29dc51c87b9079a20ec3798ae723120fac1f4852f09ba1f7cb1b94891ac61ae40e282488fbf12ac9d88b9b0b5515363ce884089cb0fac1f48f4f0a5d0fee272801316d62d3457e83ad1b42279c48086f307f51396009816b16be1e3c27287e10a9a2102313c3ad18ee242c53883850e56463a2a6c01302d60fa478244e582d6004c5af84e51e0a1bcc3eb860d223a019c3c783c7043239d41c78e8c89cb05ac962801316be1f5c0b580670fbe1e3c64b93e32ad242c44de89cb07d6104e1f4852e87f7280c5734375863e2f72199c60d01a70c8c06942af86d62922069c3e307f64f4a009c16b0026047c1578d0d0f72034c2a685f70de60dd41994393803600744b943338ffa0ccc4e8437588262d3c69689d912fa273c67e89d7132e239c4e88cb7189a32c41b384132cb228f453d8ab316b22c4c5a18b2515d253b421685251b8a52241208c1901aa14e406e8626823f181c1ba40d382d615342fb816b0a9a1834305801301a6047c7878fda823f0abc0b580130de6538c2988d2d13a2273c67e854d0bbe0e4c4ec897d13ae265c63b8d0d0f72557c08f8a29153e2ce46ac8b830b6a1cac39e806709ca37ac563411f9a5a27644be811f13a115360b5937f01a513ae19193d289b726546f08da10e6a358c01784c1074e05cc155839d110a09cc49d870709d61c321cac5a51935004e0b58a8d0c0e177c42682af1a1a1ee400987fd13a2275c4e789d91962313465b899719fa25f486f86f306ce0ccc2098a3d14f62d645a78b1316862c94a768ae92cb214941208dc518320e52209c7fd13a231dc6c5841286672d842408e16802705ac546883b0c0e177c3eb80670fbe213406982af1a1a1ee429887fd13a2275c4e789d9194632c463b8cb7132e33f44be86f300260e4a08fcc7719623434aaf8ceb21be0cca009c3670a62181c2ef8323002628a454f8a67168e2b7c5a78b3916360ef45c18d591dae1cf439d85b51112139456385950a9a033408f8e35067a087c18e86af0896218a009c3670c0e177c0098a3d15662d0c5928ae92ca6371469294a90e6e43a4218893100c20eec892834280270c8c306860b1b42358c4ca83a703fa16d41cf8a850b52054c26d8075051e0a0c009439386ce32c46868b4916a62d845538a3115c62c7ca62918917660824874874907252a360b587cf17ca034a240d36f16c10dd6b3f94f31e9e4b143ce958685631494b2d41d5a97a00746e140d3951a05ac06985f703aa16d46bd8f4f281d075629085f70c9252e42cd942d03a9034e1578a8d1a1a05ac1ba87fd13a2275c4e78c4d18ee265c67e93bf147a29ec5598b59169e2bfc5a18b6116261204b3e85250de6230c60c8ae9063e522415883711e9e034c0c592a31fb51206303967f258a3d3c3ce94111fb50dd62408b4f15fe1ff41ba89d0a81f20fc962879d25bb0fac7ed5111996e0c641b383a9215a243c9aa9110890312042ef816b151a538c29882af0ffa274463b940e890305ac15787fd13a231dc6ac85b525ba1204ae254e38c0e4b14a08857b2b31504630381b129e52a361578d0d02d6213454685df0c0e50443fe89d113ae273c4ec8cb118ee33f44be93bf2cfa437c51e8a7b16b22d3c57f8b4316c22c4c29294ed2152230c2ae86f3063e0c842258ae910c60ac444454118ffa274463b941115fe2d3c1baccb706e9))) (q (q (ReplayFast.packedGroup 6 0x4bfea5d8b50a43b2c343be8b14a27f1bbc0584bc5907e2f14421414187d6515c92940b182821bb40584bc59f1a3f723ecd497271609762d593c10b6502c6058801304ba5372206c319205e21e43fa425d82d602c40a094b704ba1e943d3913f0a5d097605881410cd2004c90e816a828302c4009825d16ca050457e425d816210340b587a70f4a14bc5a680130dee2bf45b28b6b0e7e29c44f383eb108621645e2816b0f4e1e9429783eb16ae2d343298ee501522bf49bf806f04ba2c445ab8b4d0ca60c643fc90ab0fb251926c5c53d136b0374b0e440d802602c457e8b651b1605065a68b5f0e5a2d5c3b68653155e29dc51c8b6b14e20eb44da89e92cc621ccac383011d3a268c13c87c304c612ec20684df2616250c030886f00220f440a0831d28cd487641f88592752104a6c5c0b1002605ac6c58b8b0825370e2dc921c88273baca378413108d362e058801315fa16d4aeb8b6b169a2d5c0098b650e7e16d440e89e71dca32544f08909084e194c0b583190406362c6b38b11085a42ac6e192ff0a5e0b24abb9588a15742ac591558982d63cd474f94f2ab0f0bec3bb89b4aaef1be453b8a390cee19d442389bd079a02aca74886311de0a7aa97caf715f62be43b6952eaabf2d54a6b92c516b954be57d8df315a954a65708ae30cb6549656b82b115b1546627f84b0aa1b3b0cac094ed80e212c2888d3532221539e58e876d1641538e6998e46a99f0fa44235411889a391a97fd4111e694a061f588469913111c4f8425d8fee1c64ac4825c86eb042488a41a18982583a08fc42d06e902c600981a10c3602c4940811f16ce28f453d8ab316b22bfc5748b610eda196c1b883030ffe275c4ed8e9d132e21e481c87c51c8e522425f873309c2143c4a2894711222eb41e892fe8e232d7481c8ae2823f1c4408f8013250202c4a5b94cf1ec234b44e88c771ab229c42da872b0b5616b427f8fdd1dde32243fc869f064a3b0c03782168e2305ac05880132502533c42383cd0e21533e57b8afb15aa4d1457c54adaa4a2b32a54c31918ee242ca10cd592842322aa24c50309fe1094047542d996e360aa07caf715f62be496fc72f04c53d8604980910f61243610881fa8e2334741d6890d13ce2084a1094e08163047c0d080b102d619a49d487a71ec23f6c38894b70d3e25045d2952e9ec305ac05887a70342047c3349281275252dca078f608e23436c38885cf25bd503e33487f926fe1d6c84f82b5174a519273ac3cd208902c60b581a1023e19a49d480b11ce94f1671c85ac816305ac08f8013250252dc42383cd01621cac69689d113b631dc43c8a7115f62b541de9044a7531e9425581371c7216aa9c5c63d19653e5e3d28f96a6ff38e49d485aaa5bf05342d752dd839a191a962c65b2cb54a7e4498c771daa35627c6c503278906867c68d8b002605ac0d08fdd28453b562da964b2c3612042d5872f13b925660628ed50b66132c2d641a180264a047c68d8b0ed6047c0b580930a0613fc9e181a10ffa27444e7895916b22bfc5898b61164a196c158495998ee13fc73f85aa834352dc4ac85b30b6a174c09f94e702ba154405585950ffa27444eb89d9194631dc4cb897d1cfe2d9c51e8ab316b22d0c5748b61164a2b44723865b2912452469985e5224e03c40de81a0a5031bb408f518f87d6508a8c4d35717363ac2892c0192ced3e3608f8d8b02d61e9c3d28669296e44947c6952f1fb53e360b5811f296e362c37687a50f4e3e3489fd1250cd254ba892ceb10eb6427c7e1c2b517493e363348f61a76a0064a94913e9d6312b49ab951924e5362e0098eeb02d52776249826291bf197432f885f1a6645bc2ae464988b2565a131c65b1f85096e2e993e321b6427c15a8722826f12ac4ee411f802605ac37b823f026e096c08f864916b22d3c329883f04c61ff44e889d71962224ca7688de8c9305ac00981370c92362c3fe89d11c5731dc7154e8da5022072715c84305e2515c1f58f8c9b171e9427f94fd0ffa274463b8f61103919260b58137107d047e2e58c692b5219240d1811e84b704dc00986f7047e05ac12d8b6716b22d3c5a187fd13a2275c65888931d3a3bac3b5909911bf237c4bf426384c6210a46fcb4f0ca6265c3b58eb116ce13743d294fd16c2537cb1e8f7f0e0a089c46f930a92ff210c17892dc88eb12ac528425b826e004c0b58843107e0bc412d87fd13a231dc23a87a528ae0fac715447598ee4efa12dc16b002604dc421883f05e2096c1f5847484b71e9427f85b30b5636fc12d426385e25044a798bed278a445209bc7fd04c62d645a7865302d6362c4bf8b13026e3a34592852516b2194c9ef8afe9ceb211ca378e749d1b275c4cb8b590b02565c22386a90ed6211ca088e7587d23f6a131c0131d1a098c73a4e8d96aa2d1c57b873f06a5098e0b58d8b12fe04dc00986f71d1a20e43fe87a70c3620a44e889d7139e32c463b899719fa44941318a29153e2d2c57a8b1b161235641da85251cf217042da806126ae25d47c6818b28ca0974076871da15e0a264a585f084c71e9c3b586531d6202a4354821f088e27c47c6946506ae0974a248263008a19dc0fd871d051238e4afd512593a231dca6787d929e604247c64e8d82d604dc00987fd108e274463b8e8d0b6a4d5c1f583e91f1b4ed47108a709d1b207441083ad2329) (ReplayFast.packedGroup 6 0x2154058881099eb2d0c59c8b3b19ea2d126e1c3191b85322eaca8b088c5f322c71e8b810c5e2d0c5128a6315362c1c5798b4507a60eb4b1581f720560df45624b8186c2586c87b92048c5f322c3178aff16262dbcad294e521e20df4568462f9c7a322c3178b810b7253aa5c0cb81162938f664583610c5e1ee49e08e3d168628945318a9b16722c1c5798b451632194c1e985252c5623148cd4e3dad0a431c2dc837903ee1efa645cc8b168628945318a9b160e2bcc5a283ad07a638f4b15902b21ee2b12815c36501b640ac8cd4e3d99162cec5a28b390ca62d0c5798b071536298c5128b190a4a58ac7ff88c513e6279cabd8df91fd22e0c73c924f0f0e17b471e4c8bacf202c47124b8195da28645478a5716120c641e985ad027e322ca33890b11ea1d243a589f313da2e047f45679acf24f06b0d93c0acf359e4b42caff16262d3c5b78b252942194cb41c5252cff3fa4b3dcfff13e559e63dc80b12cf659e440a50c7acf62bb45818319075a0f4c66c89f31216431ab3dcb01162a2d4487683190b7235643299292acf359e42dc859f1c56194cb1387beacf32bb45848b0329520eb42f185bf0b7a4a743a5920794322a3c0308949111a23ec58a8d0b0bc63fa44fd887913f225f41e9859f240e2afc11f81c70c52100c2888081060952de17287b68c5f16d4b3c94b71686298c54d8b39160e2bcc5a2862f1ab2194c1d683d3246e13c44f389e10f0e2424b158387118a06642928868acf302c42da8b591ab2279c75593c11616068c86496778b163752b35c3191ab20eb490c89e71dca24043458537068152dea5b85b5016259aca758814acd7161ca5b47bfa95228545458aef16022bfca688af50bc61efc6ac882d19b2279c3c383d71d56257492891172cb334cc2ae54b7acb216d4a5480b12cd620541bc81f72a7652dc577566bacb2598e05891e6acb316d4a54859f2cb22bbca5b8b00acb316d4a548e2b0ca6589ab25cad32c6f0c645c6562786325464abb54eba9d6589c57f8d5913ce3aac73590f71579589e1bc81f6a9d72bb495c837d29d552a6a548aecab532af4ad1cd5919ca39aaabbcb25294237ec56855199ab2279c46285251db9481657b8b5916b62cecaff8ac9240a3562a75cb13162a2afc6ac9361237952de55e85e31bf552a65898b151606511e2f19094a7832bdc5ac93c116b5481e5898b1515ae2c0c9038abea773136426887eca57307dc576513f96362b64a358b1e9e6f36fc798c0212a3216ca743c10725dd38ae57a8b5116122ce456383d321e1068e0fb8af6816302c489f81a315ee2d545ac8f371d0e3cc4a5b86eb1c562b82798c0b103462d6489f8b5515ee2d1c39f8f3114e13cde05886e901621bd474380b11e6e212c41f876b03462d6489f8b55168e1cfc800d36b15c13cde0d18b5915ee02c4b0d8d591e63279c48086f51f313a1e0d18b5b03462bdc89f80b10dea031a715c3b3063202c471583cd1086201c2a585510b6a03346ac89e712023a1a715d4a9123240ba0d1c0b10dd2068a69dcad523aa2be254ecad923aa2c7a46ecf372aed156641f87a512fd11f6421883f1fc24ee20d1c1a3153a589a0d1c0b11a7644fc37a81a329d611f457f8b4f15d2594c18c8b43169e2d9c5018363174e0c0c1d4940d120632dca7e83cd11ce24649b48843108e093c4ea88090f4e087c56894471fb511f689f80b11a76068c23e8b4b16722bd41d983190dea2b7c2c9900113ce27b41b18303120221e419e840713aa03340dc8ac7148e1544241813c88fb02c489f8d3b0b261bd40d1847d0e7e156456a926913ce2e122acc0b10e7e194c37a85930a6229c478989e713d23b9470f963d18de325405486852c06152c2da83191c7e080c4628add0a5614b4435801111ba24c411384310d5e12ec2ac91f888fb2bec572820906c62e9c71580148347172c6b3847d257231a40d18f30a0032bd46ac8a711c5716d439580670a9534eeb1380b1227e2a746db883510960f3441f86f51a762bfc5a78ae912fe2e9c3d294fc9a771dac69d8b4b15ea2b7ca15902f1eaa24647f58e2a9a7758a4800873f2b4634ec56a55a39e26149439f865314e253cead189e6a003194c57d94d715ca0c648005225803225ca54ec0b129e6161c08381090ade116422a915d222a2a7440483e9234d36de37a88df15fe29ec5598b67169e2c4c5748b43164a594c32985250632280c1b183030752240c47e8cb7281a239c4cb8cfd12320f441e782571832275491248df8dea36dc5148a6716962a7c5848af515be2ce458d94ab1ab20eb418c852506c6279c4f688c521d6257443c80d5205e42b41e788de9b6f1bd4b1496370e7e56a4b008ad524d236daad4c73f0dea29c44f395a91e270c6478955a98ca656a2b1bcafb15ca592c1048363002958a6587962915d9589e05886f5227e5446b07954d2ade031ca888b50ac1f582c5b455e996ce1dcc5b755dd96961dcc5a855d781265772ae2caff1626570e5b78b4315a256eead290f09937326c56855b989b21da2ad4c5252b470c64462559f8116023c04681d4891301240478488ab3b069c3b68b62ab33172c2c7854a9d8705f4761558980365472abbd42b15ad55bea6e8b00872700641c954ddaade2bea9e0d4992129481e2f19206a75307a40235239a4722b629c5d4c70efa55ea9bfc317121d)) (q (ReplayFast.packedGroup 6 0x32446418bff281d23761d6847d016204c405a8d3b200e193446e8669238634ec18c8fdd018e0de440a88110ff218f41929357138a345c4c14fdd86322c5468b8ad29a7716748f348dd875a34ec46e8fdd29ae43b4a96959d26093f7618c88dd1fba031c0d383791d3620544fa89f30b3a24049118d57159523765ad8b5316aa069c46e4fddaaa22d8c96289e09a772c2c58a8b0f161a487446ec72f260911f605a884b026202c4408864d06f2203c41a883f05e20fac2ce83610ed611f446e8b21284e1e9454e447d907e1dac57d847d1a7523761f5883f05e202c41d688dd0cd21e948e19457226a2f6418c8d17138923761d6876b1fba13e427f88dd205642e42da9654a173192cab385aea0572b3456591d51575237646e8b0e8c9b193405a500796062bbc50e8a9314b62c9c0c08ac08c5f0df440c418187a640aa05ac18116262c942928b59168629ec51e8aff026219ec18c862f16de5284ad28fe913ea27cc803895d118a242c2dd80650cba197c8cb80b5217118be0c08aff16262c945a18ab314f628f4058929716ce18bc40a8f1b0b3e2b4278dc3a9063214940e380db06ca43c46ab90eb07a20f3c47e8905196e33f44be89191e36101c5be830120e94a5e5f588490f3625fa0c0c181026222ac8a25207875a2c1c5818b1529520f4c2f185bf0b7a481c66c929d054627cc48594e89a2f036c1b2927d1a2e029a929c65b252546467d990c792821c9a0c0c181026202c48c481f7218e2154984518995da2bccb008aef1602178c87fcdfb11562af2863c181026202c40fb8f730b3e3752847c9e713c230f49c590ed16c6196c4624f739bea3b547b9903bac5625527b9c5b91ee6589c33487530fde1a64213826492ab0eb45128a63153625545a24f738b723564b1389e10cb630f4a638b629dab2b145608ad30b72511a6facb0716062c5455f83d3237a40cc66c418183022bb4b008af3026222acad44181830204c46fa88ab1daa19a48c487f9062e0c9419389c1171a260a76ac3ad24ae279c4f4890113463b541d683191aae2b14565865b2a3137d60c081311ee6277c1bd8df49ee70604098859f1beb37d455f4ed9875a5354a7992569beb37d433491890ff20c94768c327138937d61b28b07038e0c641d68b0f14ae286458694d5253e495c397876d10e609dc13a891912f227a405390ad1346035c76a91f50c552e060fe90fe84cb3b646ac41ed86fa3b420c0c0b117d621c4424879d0f36167c42193b71092210c5f5879b0f3a2f64a2b83eb24a644d400c83191be904c60f6826502622e0497484470b062d3c5ac8aff0162302c5b78b672bd240ec671413184ca2c4c592852516b22d3c3298aff03da02c47b98b6f026259ec8494131909e166440c813103013dce0f680b11a6b212c95e4b818b0615c4974884b22b909960f68d35170216645a3826503da02c47b98af5075a09945a381ed016220641b08379218e291c56f8835063246441e6890126712e0613281ed01622e042cc8af71c7a55ba5c0cb8103da1664b314b8183da166469a826501622e045168a6b15462d54564873f075a207c4f38901211e212c5ad95ff20570eb418c902aa11f20641bc8f98970307b42cc826501622e047b9c84b218e205271ec84b101d34d613281ed01622bb45858b09161e5654329873f162a0eb4425883f103e1dac4f389e91dca387c74e85990d0a1aa43e184271913111c28484868c9b213c05892bc84cb07b442780b1101e16640f64131909e148469a864502624a0c24784192929060642785210c9a19140c08e39039e024c04882650fda1fac3ab87b6970302c44074a5d8d060d024aac3d3205520968c58f73070d1ab65848b0f14ca2b5a0f6c82512aa2c4c0f6862f96ce2d0c57f908f07520c641b081c701b60cf465b837912324a5c57441ed92aa18bc41280b1102a167c5688aff07520c645a78b5916ce194c5a18b13016243c406d81c706ca0f3419e88471206241465b876b132e32bc48c90550236101c076804b05ea0c0c1ac835d15d21fdc0f68327043e08bc832944914ba1ab464487b092ab20945c080b120ca41b471e89550b0e4816a0584909c7b0d8457b8b55168e4514532837d15c1255690289551c7a2ce24aad20506c216e49e08af516360eb418c8955148d4f06902837b0ca616e41de882113ce3aac7358abd06325462902cb0906f258a25c0c0b11c4a2e028a2caf716162cecb1b8ac8970320945c08b39160e2cec71ecb3f2c562c64329852525262e125c0c0b117022bdc5858319171a34045644b81904a02c471e8b810fe2194c5c68d01158d2e0641280b11c7a16e46ac89e71d563b945c087f306322bec57a8c95066a14f271ecaed14322a3c52b8b0916062c3c1d68653170a0c64ac389e713d627b46808ee5120223144be8879157e3254295852d06ca3e846c481c70416080c42f90ad23ea45bc3144b818b723404a8c48258c5e21247a78beb12fe18bc42480b110e2161c4088361185a34345c08b39160e2bcc59d8b3d2c562c641d687350a4a2e9c4618add129a278447e837d2b82209429c833c970318bc42488431e9e2fac3ce80b110221dac61693bf079a279c7558b8106f60fac73591349703278448489e913462bb45c09197092645125c0cb0917e62c32317c62f1c7a431c5c093c0a18f0de4a884e3d8c5e) (q (ReplayFast.packedGroup 6 0x22fc475892f0d1e36ec9d2844d09e2252c35981952172077cad853a58752207c6ac84c506324f040cc83d1232d36ee18c8525121e256c3fa88f51186253470790af0896065421991970a7e0f446dd4ebf816a2bf41d48b111646149418c88c313c2207c6ac84c50e5639e446289f5031a2d5c5b293a5169a4edc5b683d32a8e19a475f53b796ca0ea42928319118627846ac85b511fa355c9db8acea78317c44b78975175a21bc1e7918aa76f14842cd94b8a74b29dc5578a390e6a1d2c5af8bad274a2db474d8fe90f0e17b467f8b7ca74b1e3c42684e5108916ee06e85bb0a794e8e3a1820b1809221e3c18886876f0ed41db5397905253e29afc37126bd3a1e00f8e86a58b0cac962529787d24a5a9c5c61b00090ade0da82b6a527519494953398cea52ba05ec31d017944463dc9110a6670c9c9d2530b8f3e212c41f85f70cde180442081b5010e1b3405182e90e5253d426693aa9edf0d947b74241990e0902844c4f12111374e7858dd28c4302743104f498fee3d2280dc78120354c261b2945c9e1b00bc786522181424882649c15b19254a2e04f928aa1670d948594eb580823ad2793d2651e4d12260218488a5c719eca654d0f8bd6343a67fc44d19fd3a1e1938e86a58b1fdcaae529f8122572243dc01d10f54a5e3d5943c856f024415b48e18b762382710c01d1c414a4e191950c84b719a412d4e818a923a0293ac3292a01494e32d9488a35f181c9e140a78632029a05ec5290179464e2e996649fcb01bc7f2501f8f4e407a888c6a32b39225e32f8896a1730c64adb5011aad24d5a6e4c6731b91402e33393969fab17f4a314ecd8cda4e8a71ac36b1c69387633b8fd4896b12d4ac544a9812a12a26dcc4b526152ad63338ab49467106c5194063858a018a69cc3190b7240ea63ec3d1037e4cca5d0c09d013e101a440cd2d13b621e44eb899713a20d9c1d48a57151e28645858b0d29aa391c5d5844d22210636440818c8c4306fc3109658916317940df862490cf1ddc9a986aa8ab31dd45be43ab96ca2d5c5578a77169a1cb49be418d816a36e405a8d390df2063443383ab168628945318a9b16762c64b158b3f075a0d9c6e592e52426332432e865f0e8a2e821d5c0b51a721be4433885907560d9c8e5855916dd21ae06a85251fe24fac101961d1161219e42c8b13160e464c63e83ad25c6289a0c6ca3914ee2d5c5888b4116462dac1de8525063245f42dc89e713c227ac1328eab215624244be8411222e14f4329865f10d6219c00880dd11e622fc498843300be12ecad8862b031a051269ccd391c3a402c85c4e1d96262c1c1d68d4d2ac134e65888ecd168134761ea8787106531f65838b03162a40446964bd38bc63cf2440c0b5016236e469c86f918fa20a44298e1d07562d045a1836717a6328c44043ab87a634745b58b25075634b268ec8290b72356484a89e71a3a57f270ecb1116262c1c8c983ad07a6289a69cc0b50f7236e470e8d389b732bf4a618afe98fb1be46dc810d016a464c63e8b41168628945318a9b16762c64b158367075a2f4c42dd2e51b96274432e8c77196e356473c8d83067a170415680d52262216a546c753151931f637c87b901620c641d491af06ce20048e589d116b228f453d8ab3164a32c46268cb70a4a360c19e908d03fa03549298c7d169d494e7f893eb20c24df28d7c31901622d5c5918b6b0a4a16e48be826513ce109c85586510ca6473c5a6519396222c4c50c8a8f160e0d9c1d68d2d06323e144e88c77196e242c6ac91af06760cf42de82ad10da221445f88a511d659bc06f90eb815e56c270ec10d016a38748058b4121732cec58c8b3d2c56550281dd2931ab1402e18c8ecd06ce472c5ac8b252a7e2d82766c31916ae2c8c5b58b5f0a4a494c8be4e1d96222c4c5858a19151e2c1c5818b0d06ce34b497283ad0632274439d873d18ee32dc91191af067a14b48054db9816a1ee48038e1d1a721e3c6dc8ecc9f4b464c5684ecd96222c4c5838abf075a3acc5134e1d95fa2bb4837960129a2387455e4d399a7236e66dc8b41168658ac70c8ac49b732fd46dc4d3996222c4c50c8a8f14ae2c1c5818abf161a53541b38d6f25ca0eb451381c7063227444ed873b0e7a0f3c63b8cb7121e21e48d793d70a56101c5d691311a712fd618c8bf49b732b3caa58ad097eb2e341d4930116d525665838b03157e2c342f18ecd1b710d262c385712a6e15ba098d007228a28dc5768b07157e2c341d683d3038e248205acfa5016a04c405885870ae215bc22c845504ba256433483490ff125664ac8ef9096204745fa502ba00e001451b8aeca00f401c58a4fa5816a3e940984a37a28a28dc579903b158928de80385b91ab2279c4f68eab10f228dc3be92371cd62af2803cb6f1602592c5a24daf971a2b3269acd5715892fd626686988c9b14b46d744d58bc62fd223ec4d50d3102d623e8b5916262bfc05a80b106320ea43268d3b15a2355c47e8c3d1a6a424c5b7462f8b3a18ba68bc50f0f9123763b9930491030f4c1d6891b13ce27d41ff8a71105e0bd4395927488fb02d4098867b0162193423e8d3b200e237455e8a1515162bdc5768a5329a22c0457d8365077a345c3348b8113ce27d48cd8d59233237e41ea85c111012e0606d8eab1202320c5c083429a2f2bec57c8f6713ce27a44f08eab1346) (ReplayFast.packedGroup 6 0xd0444481db10c534066ab8ad298cb149418c8e030766230c48789e111fa27cc53895f70e562554b3f8b690e7e355c5a8897591562b4a4aac84f0dde148469348259aae2b1a3dfc319151e286458a8b13075242541e9929d1fd213144f98c7712162092347c18d0f7e1a3c58e8b0b0bbe2d641078b3b145a1fbc6ac89e723f20994755895d0aba13847f94877886603bc801468f8d1e194c43b918915e921de34785df10ee319459248778d1e25d40fb88770ca6177c69a87f11db23b54132895492eb1a3c329887703ee1bc469a8974973f2d848be8b3c92eb38ac7b995c290ef2bb40fb8d351be91a3e7a589750c1a182c2ef868f15de2e7c57f468f9a021a3a3fac8ab167109963f785b91ab209948fc89e7005e3aac4ae8eb50ab91a3e3f88e451db20b243478edd16311a3e3fa8a63167e289454d8ac50d1e170c43b47f58cbe197432987f11b5e16e443b8e5523f2292c50681bf038a1fd48fa4f4b92ea183430586530fe23d2c7a088490032007400d90ef12e53d2e7a08e45ac9e44d45c68fda92eb183430586530ca22bb4a6a8b091782391458788ab12ea2c4a722ce450a991efe3df8b1d15ee2c2c2928b3b1a722d627a0c3e90a993afe71f8ae49b6f35d45694bc18032007475f454d909215323dfc18d17821efc57f4d358b3e014437a8fe30c2e06cc0d48f4c978334d45e08d0191560dec6db8d009bcb37942ae4bc1831a1efc69a8bc11db32d0c51e8ab3164a2d9c53d8f1b15a13afe00d89c49a6b06343df8d3515fd39163a994f49a6b06345e087bf0bbe34d4701cb252d062dba69ac18d0f7e2f0452488490c1a182c69a4dbb996e355a6afc849262534d618c8b4315a23f6c1d490b30f3a39125e0c7bf16252926377859f10e1237e4be8f4a8f7f177c3df88df15de2bb4579960114912e7e576960115e6177c524c8e1077a43fc5458a53232a2bd441089e71dca3aac88b937c91bf1efc2ef88df10aa31940fb8a49178234d45cf837d0dd6206246fc7bf0bbe237c5e088ab1a6b0c6469a94d70a4a14a45498d0b2a92296c58c8b1b13d61cfcb35951712fa380a69ac3191a72230c59f8b3913c22e1246fc60b06321efc2ef8b0f1a6a25d44558b0f161258a439f951711be167c40b8051084e20dc2468491263a134e269852292eb183430583ad0bbe25d4584866923863ea472486e9138a10dc00e9457209208bc1bc835c92eb2afc1b28b850e7e561c4f389eb13da497c480897d10f2082c4ba4d3594ae28645818b0f075a3b6492b8b0d13ce27a44f589ed0e5e1db47728901134625f443c826310e609e413b82750c9a24ac54489750d0a22ac584497594ae28645838abf06ca071c6c490ad23ea18a23dfc7b912ea2bccb008d3523121efa69ac60b0c1a212495193b492eb177c18c89751492319429288c51a7227d47f48b4498cb342c84a8b2694930c642ef8b15151e2c0c5838a19212a3fa494e83d30b6a13142df89f513e6231463b890b0a5a53848c5813f110a16c445c84fd028a062c30b497592ea182c3068a4910921e3c4208bc121de2f0463285252a922c6c4f389011406205c91c4c658632230c69c89e111fa593c59c8b8314060b8c3958add0de21f925e0c31917821494685951916312f061d68319118634e447e8d34949321243c788410f1e3f84b4094572ce525d618c87b912ea423cb3e93bf03ee1b8c7b9837d14922e7c4684a498632423c9df81f7240e23424bac5df0c16183442489750dc621c4371831914922e7c6858b191ff654625cfc3ad063214944618d3911fa355c5e04a498dc620441b0831916062e7c7fd8a5714322c1c54783ad157e071c9898e5514922b5c2df85bd23fe44c25cfc52b0896383a524cb07075a241465b890112fa24644f38629080e2e0c28482f51e8125d64248319277e279c4f089ed1202231443c89750a4a342c58c8b1b2a32280c40b952892eb21241d68b071612280ca94881710922afc1bc8fa1079a2924420496f8b6a38e429e911705362e7a359c9f31d3511961e98b6c831b02d43598b6b016a2d5c32d8b5f0cbe1974329865115fa063430d8b231622149453b8aaf147211945b2868f01ba23d62e18d5f1cf11a3e32f865d0cb6194c292868f0e8e0c041da89e713d227844ae8e9d121223d42b1855d12ea23744b7497589e2138c3e3496f833a17c44b78975117621bc0ca83cf232d23d63528dd08feb0ed44f38eab00be149488b90050a751a3e1d483190fea1704460868f11fa0f4c63247f587520c642928d5913ce2784755895d1212445c43188bd11de56c40ca814503321582347c3a906321494460886d110a23f448088bf11d621744848cfd13ce56c40ca912d12964e92232c0b5169a2bf40c68b23162214945ab8a77155e28e405887530fea2db467f868f1d56240423288f501ba170c29e48f587520c6446085c1246e445c84a87870bda10a2232c753016a2bf4058818d0fea2db4347890116222abc51c8a7703022b3c546831905362ae49398ae708ca166c2908f8e91832214444885d11a6035419e834106c608323fac753109a1e3c29087e289cb139442146b3816a2c4457e8b6b06322c8c292890f12b623044cb87f511ea230c4f088c50752063430d8b5714ee2abc51c881f1ab239e439584c51d7e1ee4b228b852332517c5a68bad10da221444486691152))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x322625687288733182c9b484ab0f4a2e242d98b9b2b720e6439242f98ca61aac17c8c889b170f94b3a4cef8aba45546994c898ca61aa484c844b08612ffe39f8653170a279c70f926915ae0f8c1bc8e4d043e1aac5d5876b161a2f949b4860d0d1d205e329882d13ea3b947559251118a4e8c7f892d0801333d442a80091cf616e440b8b4729365774a5148178b722ffc58e949916aa37ec6ac873f1592279c40b8eb897ff3d34a3b400999ea2d6c58a8a7f156e43b45a88b690b720ef439f882713ce3b9475580091b163252524cb4b16923d545ff8262929f0ef439f9323192a4df44f6833710f22e8249fcb9b2b7121863068eb4890b253c5248485169e2c4c5a18b25294223842928b590ca62acc53d8a3d16de137404a80930ff606341918f4b0b6a16dc8a98edd2a4e2d84416902713ea27cc18d831d12ba224c49f4485890a342c6448b02890b2924722894f19de14942428b39293652ac6ac8dfb13ce2b1c755895d270a157421386ef0a2e167c2238486890b137404a80930f721fec0c684851676194c1918f8f0b6a454c76e88610bbe3b5276ec4ab0f223eac5fc808e890b14942dc8d5913ce27847559251187a1212677ca491c8a253c3fd818d16162c1c5848edd09561e441918bf91f56023c9bd815b0b6a3e7c6ac839f13c20f34677494f94921fec0c6894f0c2e3ec40d781b3036a3dce191835920420d7a4a7ca49129e2d3c5898b43164a52844708b5916de1fec0c683231e9616d45e38f7313ea2f4c5b08fc11f56270a7b9c5b5178e2c4c2db83230ca62c942928ab314f628f4755890112ba494446280650aba0c74076844b10ba221414d9211138632341ac836106f60b2c29c95d49e972d0c6d79576929f3d2c4a78d0b19132c646ac89e71d5639ac6d78ac0929f3d2c5248e450a4a3dcc59c949b2956253c6ac8ac713ce27ac755895d12fa4e142ae8623084e1bbc2cf8c889ee714943dc87fb031a3dcc59d961b1ab2279c4f08eab24a230f46488485a22e33641ea84849ee73d341de83231ee62cf47d58f8f0b6a2f1c7ad8293191a0e94752815920593f06418882d079a1dac7524f8f9ab2279c7558d751b5e2b127b9c3230efa1cd46d093f513ce27841398ee5187a38fc4178add079a0e940ac95ac9e9b178c2dc85251ab2279c4f089eb1d5625749288c3d12fa226c88b8d1d0c4618843124f4b949239143fd818d16062c2c5838b091dba0c8c7d58f4b13e631dc5c18d590e5616d45e38f5b223a0a4c8a84f4b99b236cc1e6876b27aa3a944e24e45962a2d142dc8d5913ce3aac7358ad31b5f0dec2cf91f294931fec0c687d310923d3c6d7860d1f8200645e0801b006229247224daf90921f4c42183e71b5e3f6a49fc55d0896218c49f8889092e1ce43824861877a218459e8ed91e7921862dc8d5913c2218461e8d1c9dbb2c1c90e8b0d077a36cc76cccfb1b413b562da936f0b561df42498bf090c314942dc8cff20760c6c18e84858bc616e42928d5913ce27ac755895d12fa3fc49c28c87244e3c2c43084849d6b02440ac85ad0b66132c7cf8b9b0bba0e8c0c28c931c0612c401182969c0712b4149808a9b5f21243e98843185a53fc1f38d0d00322f0400e9427006225cc4d38f5b0a4a1cd490c4d39a8ee2c6a645cc8b162934d62cc89de90af16e46268c7710ae4e12693c4fb0b55319633491ce948f3aac29e468f8dea16841bc8815107656ac2cf822f06ba0d5c193810a84cb33146d38496831b097c0c682650bee2bf45888b230a4a2d5c2ef868f0ca6197432f8b6d07a60ea418c8a77155e28e45b5929d212a3fa426285c313ea27cc4808c771216462c460468facfe2db2132c25f16ae1a3c3298b11164606342ef8b4104ca2daa3dfc37728a51a3e12f8b1116822c8c57e85251a722daa12fc18d0bbe1a3c2fc85f50bee31943f8825f15ee4ed4329865b0cba197c57a8af915fe2c045768a8b142a294c6938afb0ee620b44fa89f3120231dc1de8b831cf235648cc84c51181097e3f885f70bea17e430d85df0f7e097c5168aa302d22d6c5ac82c92bfe425494e88310b82170c4f98c771216462ca74888d11e6079212fc6530bbe186c2fb87bf078e1fc432885f50bf2166412f8a471fd2031c4fa89f30dea240463b890b1a6a18ec31886391b5e380c1d48d5711562b42701c3b314e21cac34c869b087e49e421b81fd042a0844247834100ea010c0668151031136be32f865d0ca61fc45a795a7153e299c5148d59076639e48c585c1118134d637a859906f22062523cb2716de2d441d486e911563f7212fc5990cb6194c328884f0dde206469a8a4704be1cac3a9929d16c1097e2cc884f0dde206429089550fda1a6c00d82bb04be085a523c653169e2a7c5338a290302291a69ad43916a22d8c693c75312a931960c6868f0bee177c6328b0b163a2bdcb418b5a98cb063434785f70bea17e42ef8c6515de53449da8b0115da2bfc1de85991a4e2beca6e87730dd220b44fa89f318ee591469d8af913be2af433483611701349e2cc8aff05922a2c50a8a53109e2554377872b10322e0c4f389e1118a30f418d831d10620dec1bc83d7157a2b5469992a498cb063434785f70bea17e42ef83190c361efc6328a93164e287452d8b25212a0f4c1d485c10b863fa44fa89f31202231463b890b0a52149c29a918b070a) (ReplayFast.packedGroup 6 0x3e5c5ff964e99c707b45318a25077a387c4808eab0cf62b14ae083651aea355c8ff84110b820c6c802489b9d5616e488b852512ba489c9c28e6b113619ec6718da31156387c2088abb1b0b45248024411889610443544ce38ff6063470f8bb786f239345dd821f2389218659f87d310923d3c2f2964e8b932b343e988491e9e179489a422390c217242d08009176e2d1459f8add0dc60d8c5a183bd11562a6c5318a251c3e25744808eab0a4a2b1467f80db1aea4e4c5c083430b82170c3288205175a1aac1118b7c976f00244558bb698ff1b8c6324bb78b4214947558c8710c21724004895912ba3aac5598b6700ca528456895d515d21b8c07880ef0aba43a4213844d09363194a664861801222ac3fd818d001217244808eab0b42321c5db8b3f158a2d0c3e98849077a3d3c6ab964f062e21825dbc8b3176e2d9c56887d3109241547a780ed1fb60f8c0ac8f72976f387c75585b91cd64e1488b8acd15062aec21386e30fa621248a48c651e9e2b2c89a865b24a6062c84545c9801222ac2d085c900121bac70f895d12023aac29287fb031a321c5db8a9b16862d1456283bd27260d946ba91ff1aae2e042da87f1063619ac33686a90d5634cc4e0821f0592454c08186fc976f3aac4ac8bb68f8f2eec07686510f8d2ede375895d1d562d9c03294a12baa03b42138c650dfa087ca6649598b7239ac1a88ad28b9316842e480088bcb18341f388428b9307b42f285c91abe2cfa2f2cd5f16cd17267558e6b1abe2b322d0c0090ff606345858c7f0b42246c4dc89e713ea179463f8bb711562c1c56b83030f9214346f9867b157e572c4ac83b907760ef42e48b14976f2c1c6d98b15160e25640f68abe92b3071c1b28a5714322c4c6c58e7d2c8a374464f87c50f8616fc58683cd05f647d4677936903162f022d0c7fb031a00245858c7f0b421fec0c68b0b0bcb1db46ce45a180121fec0c68b0b18fe17942d047c79b0a1bf22e4ca8f1432223403089a912d61d442e486f912b1168658a8b070f722c4c42a83bd1b6627ec43c88ab0b42572a2f2cc7f07022c4c6c585e519c5187e1de84071232247463b8e9d1cfa18743e345e5960e17942f083bd1202295c5478a19176e2afc0f68ad706c60c0c6f98ddb136e187c7514bb7976e0ef41b281c723fe376c17d8e3116fa16fc7bc80d7117627b40a3888e9bb71f1475b840699c7362c58983bd160e338c56b8df3137e21e445595ca9b172c4c395872f1b15338e5838b13077a376c67181c50b7e18944bc8c771cfa59143958d8b961a19a46778f971b1629245e04ddb86021d1c7954ce399c6368e3a28bb78a1a16f45db4ce3847e22cc5478a19175a21fc027832307c622ac1bc8abf06b20d940e3953898ff2c1c5878b1318fe2c542f18ce313ce27d46ac8b831b6616d4395921d071e19a47e091c31eb5338e5878c7f19c61af490e4ce3960e2c3c5898c7f162a36cc4f98c771ab216f47bc8b831126387c2f18a8f143219ec1c08ce30e7a367635e8b0c99c7223403088f31352250c3a6865b1c5e2ab4959926b0896363a63fc7d310923d3c6c58bc10c1a210a310c30306c62384292890112ba387c2ae9149089620b44fb89f913f63a744be88790f921f148948c7f17462efc55c83d5063a188263fc88d110a26a442e8751063a409a62bc1bf0c51261e3288bba902f0f848a94709a0aa41fc85746fd8646376a242c77307321d0c3a0830306c6194c77288e51c3e1a2437e8ce3256645242058431125624c4448885d00c20f5c18e83bb28190e664c38e3e80db38448e14009890a01b467a8009164a2d645898a3d14f62accaf48b4f16ce2dbca5085250ca6238475d844b102d0d466ac8cfb1b6501b624287fb031a0e040368b2516862d645898a3d14f62acc5a78b670a4a194c1cc8b6129fa0d443b689a1137242643e287c306020bec2858c570bca238475d888d00c2112c4798943092e1c2413d926b00161aac63f937c98af142c3b686530a4a2df48fa88ed1246037447085bb18ae12d44a68709180e49ac5d54399873233bc7ed8bff87ce29221a8ce1f120222cc7558ee5169e2d645b3865316862acc53d8a3d16c2367474c8e47084e2ba47b784470dea2b442cf916080db12143fd818d17fe01b458d8b3929562d2c29283bd1c8a3d545a48e7d16f6279c1a88da29c8b0e644a5435196962d24b2289e913d6268c4be88b106a1252e4a58a49072633be722832b02b64cea524c1591dce2f724a5c3e529fe0f9c00e922486a325745a38a9f1452343452488c50102178418d8cee80db12145ff87fb031a01b4b0d8b55077a1cfc41389e71d5643242cf837b102a1bd475c406d86a21cfc4a5806c97bb02443068e7b17b9252e39f8ee50ca61a1464a8eab12962c645318a9b0a4a23144da831d1412170c6eb494b8e7e3b9471f8eab1cd6252c56c8ac11bab167c4a7c6f51ba9252e2dc895d1d563b94292853d0b76445c913894e86a32c8459f94d72c320ef41a889e72792209c5ae872b0732252c76a8e210f4e0a44722815b27e13b56048860d02b24f5477380251cf712b4466494b87ca0f9c7104351955629cc51a8ee51d5623944ae8e1f270a39ac7f885bb222e10b4566837b0b3e0c8c1f18359102a03b437a90af12962b942f2836306a12ffe3fd818d16162c245ff8b0e9c8b1e9c148901f0cea)) (q (ReplayFast.packedGroup 6 0xba4a728c852ae64ae40fb8d8715790ba630486050de20de41748814946f002426380b50c1201a43718c8b02625394455902a826359dcae28a3702620d9455f4c8b8cd231fc3a991c30b0e10dcb0f4c8993ce27847558c3d21f23cf45868b3d1cd62b2a5bad65f0745131e004858700d21bbc40a8c8906462eeca058d8b16ea301cb20845908aa012464681f9073a322c7cf856d0b56419425884c721752dd619185870cd619b47e58b750691362e19180090b0e36147d583492a0a2dd65ba8bdc9b0f16e4ad14d85865246d25bccb790d15133e82a8ad088f3111c1cb40e9891e1234267852280d301a400488551b0a161ca7280e9228a40f4a8840e98b0e04041bd80e90ae611e440c4d8590aa338c0044c858b0e04041bd8c851e3203a6080837b1d0e03a2644c00912af161c5f042e98ad657cc1ad835d0fee0c9419383ed05d20bc4644808c80d300242c380688b930a5c1d0431586f23cba111c5b3243e16b2034c22310aa1eb40048323207a33d42e48ce312ae0c542ef8605151a332ca7e81a700d233dc2dc8e5e99ef2d845b3946b15d10c56191856f0ae20d2422c8109191a006c1468235073a0c541794ce386f23cfa665cb5b16a22da45758b63222251aa645cf9503ea0d7a603c48d083a3f5a034cb4716722d245638f3d13ea3bf4459821f00d2415218ac2bd06292f861bc8e2c97bb18143049532977b0c8c1ef905c872f0e5c5564bb78c52332c79e4b7582b6255c08383df01960e7c0c180ea84471af400482230cea19dcaef8f4302b63204546c3df07c221ea111c6bd0012088c7628d872bbd25661ef83e1010a0d6a111c4ad044624fc9ab85b127e6054c148872905e22e6416283ca92af0c8c87b810106f6410c3028c8d25dd226e043835a91070114023835a90ff12ac2d8487d968e2b7c5a7962d169121de9fc8b6690c31eec3e3cbdd102d1eee677801b29fe29222e4cc8b161516865de807486a31da4adc8be0844712b4732948f1f66560c83241338eba33da093c07100de1d92027c69f00ce1a6a004c04f16062c640048d0b164a35644f38eab1cd622ac560404f80121fec0c685a1009e088c5ac961b077a20844f38eab2192049c1a88b54824f1b8c43887d3109220447a78127026605a430683e71e650d4602787fb031a00242d0822316b20f8c1a88b532c8a279c75588ab21910d466779369149205a2111cb3b0a4a2d6c1118b592c3635644f08c3d1922336416e87c684472d6c59d8b592c360d42027c0090ff60634027876b044617245a287bb167e1f4c4248beb1e9e1834b2747bb8ed62f8c334832307c6470c7d58ea5138117263b5877320fa1df48438b3f167a1d4c546869b1d921c84391964f056a0564701949306563ad47c181b32c250cce7a78fda84471fec0c68009009e1dac2d0822306661eec2dc8be50bbe37ec45585c8902f021488a83231ccd1eee3fd818d0b7214943dd8eab1cd6445c40b88ab1505205e3dd895d244e1dd43bb876b10c2205c2b04861877a22b40df88b1033625e44c08c7710f2377473e47bb8ed625ec4f38e7d0f76188c40bc5df17c90cce3b5833316ce1f4c4248beb1e9e18347ed43338ed61db45b0866906460f8c8e18fab1d4a270a111c5a10012013c19982230f0a1e1c3e3c5e30b7214946ac8dfb13ce27ac755895d12fa445c913910511623c2c45643338ff60634004804f16de1af4a93422384463aac73589748447279c310404f844627d44f385a10012013c3fd818d06662d145a18b831b162182199ca9b14c628943fd818d142620bc6fc83d516fa0c8c5a18d59170639e42628bad0e7a32e459e428fa4e20a5a027c0090f8e013c11189e71372246c2d087fb031a45f457488ab0dd20f8c568828f16ce21247a7833310850a3e1f18323060637cc4ea872b074e2f44542815b00d627341af869b051e2dd23e3c5a1044627d44f38db30c4345f45b741d9877a40fa08ec37911a1013e3fd818d0012168411189b913ce27d4455823f0a4a18843e380db06ca071c08e894d12ae301c67e88b7120e368c913914720aa046c077804f10fa217432f831b0d560764711411d8f8e071c1b280db047e19ec08e895f12c6265c45b889a8f8f2b4c5e986bd159504764ac8c87047e19ec56880db06ca071c6ba8c830b6a16dc21387c7023a2664657811b0136013c441887f21d241d430e95e128250476191837917761944355821f0dfa0d5c08e83df102d1f1e63f8b6f17a62d82310cbb7133232bc8be8ce28447168400482231c3e368c3fd818d14c6289475585250cf622ac5dd8ac52b8219446ba88c509820c6c18e900484471684111887700121f1c33d8d85115618826d1c44b2a0d013643e8885009a081412b4d858a4a25749138eab190e387c45980db06ca071c6ba90551906046c2db80ef0822361444146219d562564292895d244e321c5698a831576178c31047c78ff6063400485a110ee22ac11f8e1f11663aac33d87c701b60d940e3889b9aea320c08d85b70822220e027888308651f1e70f895d15a61f1c88248778ff6063400485a111362d0c33d8da315d222ac70f914914f628f44598eab15a2326caea90550b6e104443b4da3916607b4671cb4315a24154076832307c60de41ac489b84461fec0c680090b42226c6c58ce31b3b4dac56e4d8b8e561cbc59e866919de) (ReplayFast.packedGroup 6 0x19bc33986710fee166484786bf00924f940ad8a4926f542ce7ce84b0a11f123c243804307924dea845c09101160cac14750219a86006a731ce631059407e395909ca007140428286c49b331dbc5fb49b19642535c2ae45a98b521092147c28f074918ce3198639101d18b617382eb0d8d0b863168631101d079e05a82e103ce25ce42786d725791ece6cc882e83cf02d45dd866f0cce53f4339867120061f840f3808d011600944e189b112e61ecc50b93e51b9a1b7c4db8df326b5400e17080b5177619cc338808f02b64f545e385b309fe13ec36e86cb0696204431e881499ef33dc5a74fa39f462c3a6dbcb151b6e2c9a6edc1590445271e14587570e4515a685f8b5085c302d46ed86d705c219cc33789c702b62f1c3f085b31736025424e8568938f40844e347e182b61f845e342e1816a376c36b9003203e0b82224c44910b9421e7cf85ac9f3b01c47ce5003816a376c36b82e10f2e399c36285b308be38ea170cddb05c202d436b83e120b93f5e5cd85698bba0a5c0c385689bb7376c5dd80b50ce619c4047815b0b6613ec27f90690cce2f1c69f86dd1bef1b2c11993c69bb702d46ed866f20063f5c0ad87e18fc237da6edc2e1191a376a83ec47704d5376e6ed90018dba02d26edc2e1016a41748008ff302b202d46ed85b3083e4b12800c1592001417675b808717da1b1a800c0b50b5a16cc7cf84cb095a177483f81850656324e5ba8c92951b0bc43d942e1816a2a3436b93d52002408468c82e0a0032a349ea80b50dae271c8008797177a1b1422f8239011d271e33886730cce079c4d889c1138a011c4e38049138625cc2dc85e325b61b2a800c0b505c31b5c17083291a86006c0ac9271073e0f2c0c385ac85c34f5405a86d7200241fc83e905d083e23342d9879902a61b1c2ee82e109b213443f3507f808e0124364507d8b5616b40ac8eb7083e0122800d3d520021e347c08a5502a631aa82ecb9b016a1b5c36486c50f323bbc14b81591f3e0e8281ec45b278d400e05a86710ce6199c801502d89fe13ec6e44fd7816a19c4339866f1fae1b7c7a4502b803a006c4e550218ce219cc4e5501f84722ef2546ca8d016a4f545dd86710ce6400e832906d0092010c96a5001a7aa380c019801d003601247ee4ff38d921b1417787b29fbb50fc35b4fd7816a19bc3398671178e16acab1804920d24f1a7d1c76f16193d265e385ab2ac60124021906909153cbe1bc8fa29d6f1b2477786c49ccf13fc27d86c4977b1b1c28186c8951b02d411ec667177502d6004823d0bee02d41f188348f5b0f9c1f2881684bf097c88a8eb68c5f213c378862e84bf0de45de423d801208f49e88009047a17cc05a85830ae24ba412f845908aa2a343d6964100920ca43fc81f903ea524488a83df19970ca4558839d074a0af4af8425f8be60c441a4423d8ff608f412f4bc99d4a2b4211ec0090b3208f44278caa90f72d545ae84798cb61c1a11ec23d079a00242cc83e107be2f8443d8009179216645f08053047a0f7c1f083cd0dd21af423c8e6716b62da457594b11995399e029947113e631dc797881d0b6a454c73385f50a2a123c32384fb2ad616ba733c01d1ccd3cbe4f98c7713ea3aac74385150922109c797872f29a53cbeb268b0c9d0f007400d8019004a59144d3447996b22dbc5b08fdb0a2a11e42474e6780364d6c0128a1726d52f26004859917c208f41ef83e1079a22ac43dc87b0bea2a34a7e8bc916b62da45b78aeb199744449b54bc9a9fa069c1cc924b105d0e665ac8b4f16ce0e64574423d9cce00242cc8be1047a02447438f2f1996069c5e4806d02152f2679794fd001216645f0832306be2eec10f82e7073a0e9c5e4887c9e5f0c8c1488fab074a056c6c2808c9d0f0c8c1bd835706b2469c10f82e701f2577c1ce8fab17760e9ca7e887d2c5e069c5e4ccf71e9240045aa423d8b322f84191823d179221ec2fa93d51e5d08f62cc8be106460dec1ab823d03ea2eea733c0090b321ba44558fd700a6203c7338095264a18e47434e6780122f2473393d50bea00627ebc0091f9716645f04f978cd619b40464f95ac8e2d4a7c7ccf901193d36335866d011d3d2e7888f4388a610dc0474cf9865633e267dc83119f6207a79fc35f1e6701ac1d24f2f9776042c1af81f504793c6618782b3057a0e7277ec84f26253b76161821a9dab2f1c146828324220232762c6690516436c3934eb786460de437e808706b129261ef8b75096249c45244eb59c8a1a6426680749a7334e458e4ea595922b344c88ac6951b0c8c7d58d852bbe056c9ea85b309562a32743d3d51ccf0c441918bbb0cd645fa732d3590801391634e82c30d31380e6ee815927aa3b9c0454ddd8122024c73d48d186fa23425e4c15906460f849388e39181d292603883ca801300240348607016a161cacb857108b211548ae884920da292488a83e51e6a4f5477789cb06520c448328bc890fb53f443e8b4a9793161c44d8be11c9a014c40490ba9493024c5e483e714923d826edc0931d69362e1f1884299170bbc3944c89946229bc5538bae990b28a45338a9f175d28de26c8764939701240228576913704041bd889b2085131e1f695aa85d30c2c117826e8263272c5ac4069898e02d42ef8069001228dc174813129ca4efc6428c89200d04c6378813085d3002426380b500d2))) (q (q (ReplayFast.packedGroup 6 0x39cc21a8abb011a19cc5ed81f30d8d2aee2c986dd144651b47398e810a9e16d421385df06c2470ca04837b0ca2311ca7e8abb15d22d845a78aff2476280a55dcd5913ce27b477288791e260eb455d8303080e355456381c716712aee56e8e5715753c4e57a92170d1539ce2c9854b0ba2148c9024d978b2604f436e880f109630aca528d971ce63c4c3d48be49e271f8473ece7d086a010c02480e89cfb152c2e884890a4639ee22b84869ce7365c09e94a50b261b74407860b0c1a20ec41b93e513820cac0ad83952906152a738c25d0962088c03891789b2f04f45dc879f0cde3614677832b040e295487f8e7a98bb1d840334beb84621b2a413c1c7158d20360e291f48e3f1e545f5471387d256ba313c3e927f913261928bda82ff482462e902d290104f63138849027a181c87b857d1802041c0849383069250245ec9115236646dc79a82eb1a1a53f43b58e7323ae515454283990b6a109c1d3887d104e279c77294c4827b189c424884b0b26502440684c90f8e04f41b0837b1012502c0bf831317164da425585b5079a311c38f860b0b6604fc389471f95d22d3c7fc8afe8e270ef441089e113da242443c94e108022bcc0e38abc862749e4074417f827a502c313880906f6212c424880d281213248db82190b265154189848d00423f1a09ec627109621244069409099246dc3e38593102a1c7c305860d107620dc0bf95ab027a365c21a8067011a1cac8e186510e2657d42da8c471e26019c39583bd1cfa279c4f68ee510f202a459c8715158e275456f4d978aa2515419380bf06b104f6637843509060234070813c98df152c2a885d1147e038433a8488901b164c4ef86e90882502c0e0880c899350242c98627109253f4264837b18de109c21a8d971d02153c2da8c471ce23c4e5ac8ae9169e2e9c57f4e719a1a355443e4d9787c62eec191867903f207d479f44c98c4e21243b094fd2812164c40a80670a961c7c305860d1076168cad58e3318de13245ac8b6716c21db41cc4c6f80da164ca2a44c9a9fa164c40a94090ec2019c2a585b51ab227a474e952f13ce387c4808ee5234e0b249f185511a1a038443e8219078e3e640468c6f09923c4c20483570fee0c5cb0184252076111c29686af1efe38fc6cb471f81622f945dd8e4d03ea4db2189ce710c4e1f1c1e388490aa251548d291c30b661c64389871f108e0b1c1f483128f8f0f8c6778d8526d21f1a882c36506c62aea87fc60b0c1a0072864c64d110921f61de887ca11f32c463b92670b6a2652103c60b0f4a12ac10385b30cea38ea800c019003a010a0bfc1d102fe4f82794c76d1e513ec6101864c9e8b0f347a24f378cd24eb2739ce7100e63d8479b92092b8e5152738d37527c64be26dfc5b31b7e48226d5c0e10aa120362c991db08824eb42e88d8d0a46121a313cfaf0c4d1c6e73986288c4f20347f086270bca0f8c9b488168c4f20347f0900f1856189c421884126d218343b58fdb00324d6c00e801b004a4dac7a48e208c4f3f841f58627107e02c43d2881100320d1438d92088c4f0fac1e6860b0bee20f49da8fdb0032593c9ad801d17b244d48dd802506de0c6448c8a650c4e19a41c9480d901a182c42183e3101a182c0588c1a901b36ac4068c2b0f6220fc420860d003a006400d964f134e009440b83cd276a3f6c80783ad0e5e44d49e68fa0901b3d0440640e78aa656f4073842329d938467cc8af69b57172cacc85f71ce12036950900f1f621fe4048876b05e23bbc17282eb1c22210c3038fa9064639241ae808d078e0d841bc8835101a53f43b08399043229c41d682c713ce029c43e93e31dca03346d592e2901b10ec824880d28a93f5e67383a09f6302441788eef1c22210c30387f72225384670891c29f5f164ca984e119e9238427a7c60b19a13d263748c1a89a31b5c2684df7a006399c2d94d038f464a5223ac7a108e92a3611983791f7a3c9241acafb15aa2be48ea8afe8fa7399c20f8eb68f5b1e8c39441e7816a03ac0f3860d07ce05647a388350b920ca4843839e8b9305641f3860d012216b48438b9b0b91079e07580b503ce1b5c42487d31e9e13463ca93e483cf03ac05a81e706460f8c54684d10042056c3d6839f0c16205c67786be951b0f8c3398f23047250547268d030d8d134680080eb016a1344305881713831eac04684571f4d1eb605a80eb0c66007c0ad8bc7003216cc255849d1fad18ce1f2939e89a3079c07580b50c6619c433786670092010c0478f491a7e122c26885228c6741fc22f905d273e007222fc7a908be1b120f3c0eb106a02d42fb884b19a21eb2075c0b503ce2eec33886730cde03ac0ac81b5211503ae31980eb016a1b5c5dd866f0ce619c43fb81e7151a181444d898300320f7ca3449838ce619c44e089c51386361c4c14a8d8c2e3ec47d7850109ee14140ad91530d960a3c5cd8233061e4cd403187e68c6702d407586d70c65292611d86ca8d7f3e747cf9370824b199c22e8587180e15cc40a812500a503ae05a86dd016a2eec33986710fee079c3198a490d7e140402493e50c2e056c2b68b750196060c44d80ea949302d45dd86670cde19cc33881e71492025427b8505011e454c69f8df6949329240438a8d0d95292652493e50d9602347c7c2e719f129269f682eb1f1d18ce05a81e7177618cc17085f50cce) (ReplayFast.packedGroup 6 0xd049ec8e450dda536c1218ae681cf04f45af8b650882182c2a995bd0926039c01084b1099a416c5b5945f16ae1cbc4f489a304c5039e30580e68b4b27bc2d244db8c4e4f8c14d85a30b6a1044306860b0bbe2aec67c8a4500320b243fe89d113b231dc4be8d5916ce28f453d8b4309b62b42522c60d0c16291487f801b1fb644d401289a70fbe1cbc1b68f84948b11047cb8e450da6291267cc6270b4617442da841108821654a36855101c21224522c7fd13a2275c63b89971ab22d648b484472366291404644898c1a182c87f801b09112aee31389ef87c638ca4cece871fb5189e20884410aa644cc2ca91a50b62124c4ce85a50c4d26f61b689ee8e1b47cc57b40e78882154c8998595234a16c451d8a4301ce01bc09384b119d21a7c01186ed042d189e9d992670c4e1c3439787fd0cb637844e845a5882211042a991330b2a46942d889bd027a21642d249bd8c1a182c87f8019148612c22d2c44107ca16941758840933b1b4c75a470da75e2be2313d3af15f5169667c8fd689b7188c31281c3838606f48fa4411827a16945af8b4d16ca1954208842709b616d46aa8b6a89b71044842843d086a109c09e85a5169a2d7c5b2872d0caa181c5918b4114ee28e4a4184db15fa0c643138b570d0a49543b68ef5130a32c4296852b089a26744db826308f242647f684968c4f04f42d28b5f0822109c21a843d210a520c26d813f1e0a3c4c1e68aba89b72d34306860b26f6054c4de8075240a0e9c1608b6b2cae58fa208c13d0b4a2d345af865516823c1430385310e1a16d45b5899513ce27a44f08ee51c3e3a7426d8afd0c4e104255dc7ab25c5136e2d1813d1e0a0f9497c839509b61dac3d587f7084a32fc5ab470d827a16945a68b5f16ca2d0478286070a621c3457e8b6b28be279c4f489e11dca387c74e8e9915ce10443d58aba88230ecc5a68b650e5a19545918a7714722d5cb1f86870eda44ec20884311f6224aa55dc13d1e0a4f0437082310d8e1fdc2a980bf07d20d7a386c13d0b4a2d7c5a68b650e5a3c141f28b6b0e1a2aec1758fd6957704f49748f048e1b195467c937b0656056c1398493073e1c341d389a313d236822d2c60d0c1604f429893350ed6169487f964f0032006c1c98025134e3cfc55d95150a1635265448bfd1b71169699a87ab107a1dac30393712469136e2d293e31a92136a9b8c5df0a6238cc9e65235a66a0bac3d5883d0ed6181c2ef8531246a33e49e65235a66a1eac6869371084e348ca7e8cb118ee1a1491a94dea6e34cd43d5876b0c0e177c2989371279b343420787fd2b9e27444eb84c118ee265c7cc86a9081610c4495893b27864f262738db8a787224c63b94fd0e0a574481d5371a66a0bac41e8fd78a96154c2ca91a51fad4cd6306860b266a16d49b890ff0032006c1c9957d1fb5350698e8d40881f53f43fe89d118ee207457f8319081d4cd6306860b0c0e177c298933526e243fcb2780190036509c9da8393004a269c48a80390e5a19543fe89d1139e2764658889319fa25f4342842721d212ec218892b1266154cade84930e1a1c1413182790ee21934228855c9f6319547d8965a9f8f107c7e344bb898212ec31153c18dc208c44e086730d8d4edeb2d8afea6472d8432a8b4ea5ab188c5a1440f9a1a1ff44e8890f16c22d9c5a18b25264614b4286840e9f334b545ac4c9788ae1092207d4fd0ffa573c4e889d9005e31dc487897d081e437c218892b125e325c6ac95131f3216fc1e18888992f325c53d9459169d189e42c8626a74b3434ae75371827a0fa4971536d8dee4cee029848a948701c452153358c1a182c97c8816a6472d9c5ac8b4f0eda3cfa98ec6710ce6023297cc13d25d30f94971c859108109a6370826897ff2ffc29752dba366023296acb55170a2d1a968d3570b5616b4252814d1f024fba73fce7f17154b160d68846a57319a472252a38ed63baa103c7a509562fe4103529d8c9a243a94accef102d49e639282b30fcd499e9d78af6a4af21647f0523ba75e4ed28d0d52b23423e8291cd3e3243f0f8c90f52379e6a1f344215225827a21646c5521f86462f94938879d0f36056440b4e7d9cfa206c1ff519da33a39ca90ec66d04261a6a6d2cda50ff9484639a8c52812f159404b86aea40f0c3413882c30fcd4816194801b051a53fc1ce51f387662d628e7c7fd13a231dca8951c5968646ec57f4d718c0e02542318d7102fd46d65a78d2515d1469e0ab8222a3131ea4775517f8f3e20fc09e88589d6b199c7338ef90d32049c75a515d9be62b9a8a8c8430f2a21628a3ca811a45451642383e904664f9427d86caa25319c4339808a8d2b1a5403351139b422be287bc7ab1dd54326a7e8c77112640eca898f1517e653ea81dcb6716c233145a74a81996e31dc6ac8a81169d40b65388af51ff32ecc56a4f9994e22bca79fc72d1cdd3c4eaab8b6a9cfb31dc4858b831ce7465c57f4d978c16183405144db87ca136c0464c479dae43225edc3c522b5117e338845e95770e4c2978fdb2a422fca1a3cb5f169a1cd45b5413d827a1b745118abb0cde1e7c5dc83470d8d2aee09e8a230dba2aec5ed87a927ce0d2c4234bdb957604f42c986dd101e30ac4258a231ce610d41118bdb02ae500c00c4bdb8b261b742648e7c957704f42c986dd101e30ac6cb884b1446182c306883727ca)) (q (ReplayFast.packedGroup 6 0x1e7409e820700da0c9c1f482370db2505c11d8129060e0dfc1798551139241f211bc3e9046d0a06073860b0c1a00642a980bf01861c4c03642358042056c9bd832b07ca42cc1cf41298f2a1b6436540e78c1a182c09e80e7084e1104ac680e7086a011c3ce808d02524f8c184828107d23af2094c0e7086a023430381291f5205e61f48235064a0d7a094c0e7086a023484285952bea011c3ce860b07ca0a3411a8cca81cf183430585df008e04f40738f0521fe593c7ed801b134e0124800812907261b94246848b0b2a142428e9135096235bc4ec897d0c4616d42d88a3b02f2154a094c01b2002012432a87351a4a259c379848d0b2a38a489a40e78c16011c07386e51f2e4eb434e81331c8a16549f18553234a339c2d884b10046085c30593e30aa646942d884b10046011c09482990f3a0fa48814129a34a2f42073c04701ce168c094813d0026181c9f185b50bbe0d442448b4115fa2d345b5834716ae2e9c57384831cae2b3a244c3090b6a1e748a383e9090608bc8818fa913920a0415c81cf04d602343f387f708e61092241c37700a20ba2094d31d02510d464f780e6846f073c9c641f382e2456c4368dd31b7905769148a868253325c69782370119039e023860b027a152c51d8a430aa6165403780cd19ce05e42d884b10046108c5e8829901ce2bf45b58347159e0d9405340e78f3a4ecc1f487f9062e440c1b38d2d13a231dc540902d10363322023c0470bee31a42c680e7018248f2073c0e7008e17dc634920d0b962e2c9ab8129027a057421381f3011646dc07341f3810a006c0248a912bc905766b38046825302443d3815d011a19dc0f940478252011c073813d06a21c647754351827a04a41a880e688d71e9ca67431380a24c92094c0e70c16011c3068019027a495a023c13d025211040238313086a109c07391b72bc90c4e8bf80e6808f011c189440f8c1a182c33b801b0f4e28fa189c13d01ce04a42138441086a11ac244840f04cf46dc046404781ce04a421a846b0c16181c2ca8047062646dc0214047825210f48c98075027a039c220843508d6019c24186f705860afc8db8377008e099a244c60d0c1633bc3dd894b1e0a05a47ed80250e7e3692235c60d0c1619bc3cf86b71b2e29542358d4082ef2d3c6708b5882532184073812902ee122438cc7a50032055c2d987192385081e2ca8daa82ef039c094817722fe4f8c10380b1257205dc0738129040e1da409e917f091216d43ef88610ed626f422389f1236e022a4dec9bd0ffa2d345b58b571ab2194c6b649bd93a2275c63b89971f321aa43298d59169d218609e81291dd51f7e297801b1fb60074abe8392840f039c0948489040e21823b4c09309564822244c0e7027a0d463d38eea82bb0244677815c82ef1694094c0e7025205dc2d1835127c6174c334825b21b6427c3d390c686a305dc1a8813d0252039c92b840f8c1a182c7828fdb276a44d4710836d25c90d462e880e70b2a154407084890f4e28fc33b8c6e83e701c40378a510ed212b4af1417782521834305813d0a9616540bb8f051fb64ed489a87df063226f20e1c6ed280105de07381290aa656f425681770cd21fe406192da82ef039c3d3860702ee04a42a995bd1f8e41a4256854b0b2a04f4306860b26da070c06180bf039f0fa4a2d41c38a9616542a991a51476070c046417781ce19bc3cf8d97025205da0e1c06f06a229620bbc0e70f3e19bc2a58553177256f406184ad011a07cc53441298c1a182c94a80e781ce172c2fb858d18d248342d5876103863be403380930a2a13ec323848f02ee073c094923c8387359c073c1c3027a103c213844101ce2d7c5b28b4d0caa1cb493b945e90e751941af40e7881e11040e180e7027a21cc775806d1ec2571c904487390e6174c207843d086a070c073813d21ee3bac3d481d5044639c4aa781571e46567a439c1c3081e110421393a501ce16ac2078ef909f6571c220876100ce109c0e186c50ca2573a207c1c301ce04f420785a50b6a174c9f185d1082202c472286510cda19acacf80ab15762d5c51c8aaf16be2d945a08b6b15fa517c3b6872f0766279c4f489eb10e6387c4d1897d04ee09e438284930b6604fc06095570aa215ec591912729c52aee073840f0b4a17449f181c3082202c4722866d0ba619acacf813d0b6a3bac798813f28460f346bd919c88231b4c3338e44881f070c09e8531157616d4a7e840f16be2d945a68b6b15fa517c1d989e913462ff45ab876d04c63ca426f841097fb04f420780e721ee3bac3d4918f0a5d103e09e8abb0b6a070c073853119f202c45fe90690b4e3554243857b2546103a6aac4fb083e088a5feccf900da3552207cd0d081e1ff4ae789d1278612d45fe8a889aab070c073813d19f248247b08eea99f3039c67c85b309262aec09e85b51dd61dac69194fd18ee224c40e903a99f304f407390f719f2055c8c4801899f32aec2d380e70386482489487f9192e519255dc0e70b4929167b092c48c4f01c4250808b02b916966f5911a89b73b549a644118caa3a446aa89e9134635245f9424387ce056493841c3a44a039e09e84db16be169457e8f0505922d045b28a77147210442ef831901ce16d49f1829b16d6517c1d989e71202387c1218acf23f2070c72a424388821654a36855116ae0334070876d264e) (q (ReplayFast.packedGroup 6 0x42bc5d580ed043e2542103c7fd13b225f44eb899713a232c43968d9f1b8a369c932842d040e2c7458c94e71c8e3cfc854850b110a24cc22742079bfe080c3fe89d119621cb49328da71b8a367c1c089cf19fa275c4cb8893189a149491391ed215e26d410391c91412221407988eb1276436413d8771008d081e2928d9f085a369c59d8be31832099479f8b910a1d04f65838b0316122c2c1b3872d1c7e37fc8f2876d04060be2073c0310c0e177c3d5820701ce2d7c5b28afd16220c6410c813d1699086659185250f5619549188e0f15ce111c0e940e7840e1eac018860701ce04f611d900a81cf1ff44e780e729ae2d745a58afb0caa596a073c5df0ffa27644be90df0f56039c09e87fd13b621e44e78cfd13a232dc62682c9043228c45378b1f16922be46c18525239247b41b383a90632080c1058ff1110a2eb48568cc916fa035422442198ffa273c67e89d119620b2410c86e104621b1c3658651088e47b457783192cb60d9c1d4949d0a6e332210cc9db10f2275c74e89d1196e0d9c10c8a2914ce2c6c57a8adf11c242b41d783fb23ea1dc481c421993a232c44e786551bfe3a64a92921681cf1ff44ed887913b225f44e88cb10592286452b8b07161a2c2457680e71b8a0d9c8568625101a188a103c7ab25d1075610482410a72529a0e9c6e117d504f64e78cfd13a232c458c80890a4a1b84118855d088e1b2a073c7fd139e33f44e88cb10f56286452b8b03161a2c241b3865523ca3a640d08dff040643a456b843127824b3c4954089967a2ce474c8adc80db0ae414c40478e164f247da4031808e00c42fb884d256100c6023806d0f1e00c4940806d027a011c140808901ce1e3c9f185d31f02075485885b503a614ba0eac517095649e20e9cd4d1f3507465d683cf22dd039e0368b8b011200c4023878f25a23f6c09e852f0b5a04fc69689d11216039c9da8eb329c1039e0368031008e487c69540898062011c747806c806301b40238031011203269f185a31fc900c606484350882109c09e80470c1a182c30385df050201b43c78f0527ca0064b278fdb0036509c0b483930062245401c893d1a5a194c6d286b513a2328c3a4874b0406311c487408980da3f84306804700da032421a81d103a602241e380e703aa05fc13341d5827a011c036860d019210d40e88d6b0f1e3e0403a911d08f6576c046854f0fee02fc11b41d1a592464cb34808c81cf35ac3ee8309223a01d4046919303a605fa064c60d0c1604f4023828100da1e3c04480c90ba64f8c207825b0b463e047ef8fe50e4a3c140428fdb20022504159826b13fd0326044813d0c1a182c07380c91fc201b2064c089027a183430580c901cf48ec78240c99076011c04483c70c1a01b46b5878f0192039c7c08075223a0a14aed82c70cd2440c10c417f82a24612073c06d0112154cade80e3095a099a064c7dd061244741c780751f5a0232044c60d0c164a54036c0e7087a10d4220806d008e04f410380890f2a571c3ce879b0b5616cc12e85b50ba652f406485e12a9e567ca32822b06bd0226103813d00da08d42da80890f76211a044c0e7046a15142e985b5040e3a0421e8435088201b409e80470502211caa781d107d254f40ea846d08fe0144ac085070192169c9f3817f06aa022211ac0e7040e3a040238435088204f403682810b5616b477c813f0126025428b9383046a01ac949949f079a0d4424486b90ffa27444ed871310f21f7c037928502a21f9c04782f5061e08ac1ad83611cf91f7e22095848d73110437b86b90a9d12262448b408d730d9c69689d113b61c4c63b8879205a1cac40d931108f50d468ce8b6a846b039c1038e811b01081e073806d008e081cae392390b55081e0368be481cf0d4411a806d027a011c14080e70ba64f8c2e882070ec6487472286a10cd60aecacf85e10f36145c3f345e1a34e0752103c20701ce4f8c14d85d10ba616d41a8823500da011c3dc813d0fbe211c3b587950f3607542f0857b1dd91786064823f0bc228e453b8b5f16822bf45a68b6b16460ef45678d591b9a0d940e389e1123200546da8fb111ed17863fe89d113b21c4c63b8cb712fa57ac6ac8a3d156629ec5a18b4f15fe2c945ac898b06da0f3c10085e11b121ae23efc35101ce16d4103813d0f770f3438987fd0e332d0457e8b6b159e35649b091ba8e2727444ed8c7710f257ac6ac91c48def08cc9f3420781ce17449f185d306a201b409e804705021bdc3b1921d1c8a081c335959e8def165407385d10ba616d41a8823500da04f4023828120b21bdc0ea83eb108e210c3ca87d50626032237bc5170922121c028845b01911ade6aa85b289130ef48d08ace86a301b4023923901cd08d6023806d0f3a533a094c59522c103268a380c881cf01b42d240c9868e08d2036c13d008e0a04073860b0c1a006409480c9008e4f8c18484410f3a0fa4036823b0d960bcc23382b90fcd0a0636c8012846b2bf45a68b57174e2b9a064c60b0c1a039c00c812929060314064813d259208da094c13d01ce04a402386e50c16183400c879d0bbe08d42da85d327c61d8c18487e70a120a0469689d113b231dc4be8d5925a908d602386e50f3a008400f82350aa6038cade876309621a84039851d263e085a140cb4123f22daa094c0470c161834073801905024f8c184801f0042) (ReplayFast.packedGroup 6 0x265c67e872b1ab2157488e85b50fde0e3c768809681f314943fe89cf19fa02ac8aa808d1a52109c4f840f3a2aa22b2036c9d1048231dc5898a7115d900d601880351622181c5918525002633bc57e87a70bbe08ec885900b088e2d340368ae71bca280a036c0130cde1b8468140358ffa00d4009866f0c0e1e9c677806d15de08ec363900b16361b840ea406d8026273c67e866f0f4e177c8f68447235100d6009866f0f4e4b9c01880130f4e33bc11d900b0dc203ca009c031006a1e7400980b50a9a212436b82ed05c63304365846f1a79004e01a86070bbe00c4036801301f206340c78b191a1659f44c589e71582328c400837109062b6212dc3ad13a2273c6518c77121633f476b8a710e7a1cec442825b121e1574190831f04cd096e45c87f30a5a193413c95ee831f00c4036860701f2063401a87b90bbe09942928d2d026327444e78c7702622e7c32d93b722fa596c57940f98c0e01b401a80310f720b242ef80f916be2d045ab8b1116d6196c2dc8b5716462abc53b8a391ab2279c4f5895d215625f414c91ec81f300c430380e71a5a00c42ef80350f7201b41328525059227444e789d9189a33f44be8c8723da42bc91390df050203e42dc93850c46189425d84e10a22063c5c740f980da00d401885df0f7209944e88c4d190e273c67e91ed0a4a489c4ec897d21be0a0485780ed088e32c41648b6116b223842268285169e182c12d83e5064605e407c835f011a0b9c21b85a907490a66225844d063a0c6c699885d116206fc4a285b722d90a166d38dc500c22eb44a48b7d0a22315a140cc770a4a2cec59e8b4308962e0c9118e790e7a1cec18e831b1739099650c8a8f14ae2c1c58694d516162c4c1de83671a5a3e144e889cf13b6328c39e873b196e33f443c8ed710da223444288a511f60994461855d063a0c6c133c44b10b909963f9852d0c9a0cec19e81ff01be071c6da40e781ce348a12dc0f91f2d039e6858e17164901b601a879d00da1b3c073424193a2273c63b8cfd23da59f211bc7fd18f24efa11acb11161a2bb45848ad716260dc41d69534843316e44c5420796222c345849535162501b601a860b0502350c4e0802101f201b411d83e92c090756591901315b101b66a1879d061608c40e981d504d611cc1f4910300da1f9a0eac79d1392086c17982c310761f9207cc0210062056c19586bf16e903ce5888aed1612404c56b404796222c345849211162500d601a80f30062079c05a8607008e535c57d8b5d1696195418c80f915ca08245018903178653f434340f996421eac2ef81d3088e383a079c031016a1eac0794047808e00c401a81e70c0e03e45a48b3d163e2be45538a6f146207545718f1b1baa2b2a0eac36314ca2d8207cc035006202d4303860b0c1a079c02387ab0bbe1b7407c868f04760fa436386cb0fee111ca7e941706be0d841bd80ed04320754103421996362b645328b24840f14942af41d592b6258c6588c77116e022453884ce81f31b743d585df15de2bd432a872d0d1e485c56a868706c60c0c4c2898f19fa23a4127821f23de1b2a023c031006a079c05a860d0c16181c57687ab008e03ce36880e78cce4b9a023c7ab0dba08ec36387f716261a3ca0b83610d5900d6018860701ce00d45af8b41031a0f941c08b6516ae1db432d80311622177c3038b2311c214941648ebb01e6011c1038709159e0c8c0ea87f901f23e5a103c0ed03a903ce4ad89930431011e5b28b4d0e5a2d5c3b68aaf147232c444983ab1b8a369c0058061111a250c479827b008d00d630380e70062177c0798035161e535c5908b5d16aa34b432d89cf19fa596c8578afb01da0f940eac32303a904f683a8bad25fa188a01ac0310c0e039c01a813d040e2c641b391cb1649081e01a80e70062181c09e852527f6177c3fe89d1139e27646268c7719fa25f464391ed244e437c2ef8cfd215e0b241038b5315f20d9c1d4844d06323c6c63e8cc901aa22b2103c5df19fa42bc29282070cb659149db42078a4a0d9c57b83a918fa0c64b2d8f1b1992105433180d5201904f65838b0311022bb201ac0310bbe181c3fe89cf19fa274407380f3027a2c3458f90af130e03b43038b1f00622c341f28035062e07563fc8f971f1e0d7a09ec6070ffa274463b813d2c8a2c9209ec13d0ffa273c67e85df215e03b41f2860d0c162164275413d80621ff44e88c772c8a2c4a079c2c90ffa273c079813d2abe2bea09ec7fd13b225f486f89cf19fa275c4cb89d1196e31346588d0d027a2c345188a6f167a2c7c5a48b5315f2360c8e4836707520c644358cc8827b1ff44ec897d21be273c4eb89971d3a27446588d0d027a075458d82b115e907563fe89d7132e274465b8c4d1962273c3968dff1b3e3a646e2926503aa296c57789b506320d9c82941d5840633f429292271e1a4fecb2d907515ee23641138baa81e71ff44ec897d21be273c67e89d7132e274465b8c4d1962343416483e501e62c3c5398a35167e535c5908b5d16962d544d891c91fe2158460c83671b8a254c6e980ed03aa2b343df8ae481e71ff44ec897d21be273c67e89d1189a32c41038b0d146229bc59e8b1f16922d4c8e4852523da42bc9d1844d1fe2112c4428c8901e6493442e42078ffa27644be90df139e33f44eb89971d3a27446588d0d027a081c58d8b470433))))) (q (q (q (ReplayFast.packedGroup 6 0x3a7a224c75f0fcd0e4e1fd8013008e08d47c68f351dd60e4c1e68031089230cc080845f0b5a16d438987fc88bf04fc3fe89d118ee242c9df8e7288933e3479a8eeb0726103c04984fb1b7d103e04984631ae212748d743fb846a004c1f18be510860ede3cd8858875f199c36786c48757360c57c4235808e03e400981f3046a09d61f58274870703fc8674235802603e402381f3026e0bcc79a8843026202c43d887cd021230cc2b8823508aa11a411194650d42055c9d4835e846b011c00980f903e60424619844705e63cd409880310ed604dc11a8d0d18762cecaa58b588263004c02380f903e604c4179c1b1035a1adc61941f3803240aa09bc04701f2004c01887e1070640aa023c031008e07cc179818d0f3e19bc1d584ab026e1ca450f845b0d990eae02381f3002600c4179818d01f2028a179c1f3008e004c17987a526d220fc42c839389561e940188769171616cc5cd81511f024ec21a8c3b52a360eda179c01301f2011c01881f304ea40445ec83eb224909d64239349108509c61bb82f500a209c212ec13d2411028e7a3879f0cde0fac051425ba6ae43cc4f841f3808e03e400981d187c64da47018816828319545c940f3a6462e4a073c1450715011e07c80130062011c073818d17ca0f8c191884310b21e6c2978159210e0d42073c01302620f34018804716462d045888b6b0b7203e4073897911622d7c2928aaf14ee28e46ac89e713c23aac48485bb222e03cc57e83eb29d214bc13b827904ea137487d4131a2a2211a079c01303e61e545f240e796d600c47af8b10808f00c407387fd008e14941c980f3006204c2079c047072600c407c801303a22c94b3e814101e6279c3ca8ca3108e20041f5836106e24f9411b8ad883a3011c1c9803101f2004c0e8814101e61e5442383eb27ca35ec2da84810b72580412d8add075a0dc47c2873527ee2ce211bc45f2b02211c1f583f3228a0972079c85919a2210ca2b83eb056203cc2dc964e82831ff44e88c77277e1b3c42c8d5919a2210c2dc814083a3011c1c980f9002607443ca8237108e0f341f58fdb06ce20044e8890b05e6199c6fb813f1ce50bce1b38aff26460c646e5425b908e0fac8a28b88846f2bfc29287fd139e1b3c991965a83a321647758cd112fd011e1c9803114322a3c52b8b0716062c4c5868aed008e2c2ca6a8d7b0b7a16fc1b383ad10023e1412d873d03a24a3a11ac2371625011e0188b1301f2004c17988590f2a211c1f58bc1046a35ec2da80470cce399c5c442358d9e1b6c11a42f399a20bcc4214393806203e40098be507c6210c42c879b102e0e0e2e481590046088a1a8c15907ce0e7a17cd2210f8507ce42c8013107e03e42f281f285e70fac5e042ed91860c8418f916306420c7c42f801111b2250c6c782770706411411342c7a3f6321c3e287c325fa38c2161c3e7108d0ac61f58bd928ae5472152d2d304660a64a278bfa853308cca3a4285808200f49bb8a5a823f20044e88c4d13b621e497d8c871bda32c44e786551bfe47946d38dcb054a047a140c31f0fa1099e119944a84cb1ccc17f87c48483010401e8e9514b507ce3d4881681f300c40f980f9016907ce00983e91086211c3ce885883ab199c9cd4179812a39c40bc808c839f135c10a8074831f2bec3fe80312abe273a09ed06928e503e60099402806b107c90440138062177c303860b0c1a004c5e090ff284e021400c964f0036010c2928049006a02d42688a91004a269c7ed8f5b1d222dec4f5842712fa1b74828848a806b004c305860d006a05a4782801b21fe006449e89150072593c303942700622f042ef8817276a0c644708d2d06ce0ea44e889cf13b2276c63e9301189a32dc67e897d10f20cf485791ed01aa113445680f5079e22a49a5813c806b004c305860d006a593a079c0190036354201acf0521fe183430580190036205c9da8607284e00c45e08035004a1e546cb8367063219446e54035a1fe18343058019003602140248a91134e205c9da80311782181ca13893d122a00e488a85df006a20dc41e93d32b560c5c1b087fd1b960ea478d89cf0cc2198c6648c7d19fa455480690ae806b43fc306860b0032006c04280491522269c40b93b500622f043039427127a245401c91150bbe365c32887f70cce0d7c1ad83930ffa0f341b08dff23ca27644ed8dcb085e10b44be887906420c7c85482a51739004e0098035006202d433787a704761b743634097807a22b2036cb9523d900d60188607006a004c677818d01ce00c43038035002633bc0c687fd0062177c30382c9002633bc01a818d24ae01b404b80f30f7227444eb89cf13b2276c1208c4d18ee265c67e897d10f20104223844d089642bc076817921be321c07c818f05920d9c5fa90ad1159063e0bc83e90df20b244148b431ab229c42da872b071e02341938359039e0d7c1b0821f1a1219443558dcb0f160c7c43189ae81e71ff4579960113162a2c52989d1139e27641208c4d19fa25f42268dd7215e22c4079409796b2586c6bd406d8062177c303801319de06343dc82c90c1a28645478a57160e2c0c5858b1315da1ff403689d113b2113463b8cb712fa356453885b50b7a1cac1c7911d138a02ac1d6831906ce332460482ad03e501b6018801319de2c4c3038b0307d218342ef87fd13a2275c4e7806d18ee) (ReplayFast.packedGroup 6 0x90e1b3818f002621341328b550cb628d45398aab0062186c079815709ba090c2928093006a17dc41488011b9627444e78317189a31dc4498cfd1cf24ab48a98c6d03ae35ec2e083e317ca09243b582770e7a2224442892f12da0b0c2259394858726c498b819d0be109de7c2887b074e09cc542426581e6055c132836107c639346a680130bee4f547488f670b6a0e9c7a88c6c84cb4c1c079424394322c2c587872f0eda1ff44e889d718ee3a7417c418f82ae1ea400985f717c9055e009884d006a17dc0ab87b10586205a0abc035102e004c2fb83e727aa44a45dd412182b2004c2fb8e910b6a16b2079c035002617dc0798121195a20fc17981f307c63e32090c03501e6055c02383330241055e00985f71e9e25fc41f40f3806a004c4268b6116ce03cc5ac876d031e0482095c0130bee0f8c5f284ff0a0604aca4b412196ce2d845ac876d0cb629ec51e8ab300622c4c59287fd0a4a30ec4e889d7139e276c226844b1126265c43c86ab02420bb457f412196ce2d845ac876d0cb600c43fe89d7132e1aac10f8e9d13a231345928b131876112c2928a7b147a2acc00985f707c62f941918e4d27aa1ec47b0835f09f2042c1bb859b02422ba443b864722921cc44b740f3802600d42fb824301e6049c2078fdb02830bcc08fc1ab02ae30cc791944081e7004c57f884d023e1dac18c803116262c942928b6716c203cc0a0827715d20dc453d8a3d156600c458988011b9627444eb86610cc632dc74e8df304ca1cc411b4277854a3e9211bc3a9214e230208fc0130bee00c45898b2515fe2d9c5b08a7b28de211c7ed83cd04ea2d3c08f836106e22ba4370823684eb004c2fb8847079a2bfc14c8ae906e23272121c035002617dc5f283230f523f6c0ac82432789097600985f7109a3ad42d94035802617dc01a819387d2210a0bcc72f002617dc63b88931d2243d413140bd8f5620fa01ac091002617dc42680bd006a2d7c5b58b650e5e05e457e8a7113d2268c1f494cf273e0bbc5ab933304c6124c9044179817a004c01a8b6b109a2d945af872f0bee0f9431996451e6a2d5c4f389e90ed6196c70f89a30e0a124ca4b812b088e391a093c0130bee16b435b863d0add00d605e80310026213404880950bee4aac1f494cf273e1dac1779333032605e4904803509263be40958c330b5a45e4093818f04ba2c3ca568afa84bb063c00985f701621ff44e88c77196e224c86486a11f2a07f496f83aa83270fa405e80130bee533c17782eb0ed64e7c9558031109a0c8c5428e4d074e0d840c78193161e2aac5ae8a35159a35bc12e89d10e6a1cec39e8c77196e39e413a4193802600c405e85f707d24e7ca67876b05d62a141d382ef1c9a0d84191818f2556064c58687ff13a2275c63b8cb71d3a37445658e79154e28c41b0881f0e7e1d1413ac88911a60dfc98080db26cd064e6ad8274831f004c2fb8b6116b2196c61d80f9888e3e2205ec0310026213407c80bd031a00c40c9818f27022c345188a6f154e2be458f8f1516a614946bd831906ce4f7c7c284c50b863324909865d0cbe2ea20c9cb13164a2d8457f954316b102f600985f7299e0bbc175876b07d203e44268323150a39341af83a5074e0d84076813f02a64a7c1e5829b017a2d7c5b58b6523aa2b9a05ec03104ee02f454e8b20817b00c41c182c90a4a200498b89d113ae273c4ed8041189a31dc4cb8cfd10f2321c7ca90af017a112c1c98aa72c862b8c0c991491a650e4e63b82752446208473c8aab06364aea1c1cb0d16162c3c9a28ad684ef2c4c5598b25147a2d845ac8b6715d2200432d89d7139e276c61d899719fa21e405e844d08964eec85794c12089097640089d118ee004c2fb8f8504ba207213ac0130bee3a447b3825d8b6a0e9c26d413193a2275c9378c77132e504491040f9802617dca0140478c1a3bfa009c031002603e402380b502621e7c12e9025014600c422d80b484bb011c0098031016a04c438f80f903a319bc05184ab1f22190423a41318026011c01880b50e3e079c09886d10cce3ad43fc85ab0b6607447614235884e2dea0e8c031008e02d409886d11d6a199c00985ab0b662e6c51b814d08fa01d2098c13100263bfc0e88839008e2124098803103ce02d4009906520da024c11a825d1ce24cac111425d8dba115c3388a8d278d08d6a32945108ae4f1a0e8c13100264a02098c131008e00c40f380b501f2004c668801d003604da098c131008e00c405a80f90026212441c86dd27ca1bdc832906d207904de00c82232412006431384b08263011c01881e7016a03e40098843108e21243d48bfb0032006c80086dd04b9011e0098047026e04c40e8803126d21e942558c8117161da40a88b9b0bba19049d841d1826208d407c801304ea14ba098c235168200c45888b6b0b7204dc023801302623e3479a83cd03a230cc080871883a3011c22c8131846a2d7c09b804701f2004c29782f31e6a1dac0848c330ae204c405887b10f7248dc0e88b4d08aa11a411194650d42055c9d4910c83a300c411a8b4116222dac2dc813715fa35644f5897d13d2268c1d6818b155e29dc023801327ea2fcc13b8493070616ac2d98acf173605340e380750c5612cc26f8f3a826f004c1f18be510860edc00980f903a204da11ac047002608d41fd8f8d1e6a0e4c22c8c330e06)) (q (ReplayFast.packedGroup 6 0x38ea0a1c0310026213401a85f70f8e028c23580f3015a2c8457d8b67161e2aac5398b5505620eb4423876b02560d9c400814313ae273c4ed87f1132e33f443c86ab26a6063a0a1c3ad146a29cc555885b100104ae00e9588815b00d405680f3802617dc2358143021207ca056c0130bee00d43e38031015a03cc0ab831906ce05a412083ad002617dc23586f90c3620a43ff89d1139e276c63b8cb7121633f443c8d59076a39e45d085b526ae06540c5812b143a0d4445c88eb19920cec06a966f028a56c2095cc77076a31342928c870255065663b83b50482006400d9427122a1494095c12b06a105a61b38031151e2864009861b0ffe274463b8cb71ab229c41da90ca82af004c2fb846b0146186c0188b0b02d22c742928d2d0632062c5518a2d075a27444ed8c77121e21e453883b5049239e439f8bad111223244698bd506ce38640ee820d039208fcada40f38062004c2fb87c7015a11ac0518b59164a2c4c7ed87fd28de275c4e789db132e33f443c81570fe203ca0abc031162629ec559818f079e0becb1c40f38ed61ff44eb89971b463a744e88cb7189a0d9c0798156831f004ca37876b07d6062c29285f70c3620a460c86ab18762dc410f8447215e096c076887282af1dac53d8a3d1566194c32f83a9067608dc18082ad0f8903ce97e80f324dd02b623580a30c362bb450a8a5315162bfc57794d115ee4ed40ab818b28de1ff43b589d113ae273c4ed8c4d18ee3a744cb8cfd10f237441b392fb015a1fc41248c19175a38c44a38d16815b1ff44eb89971b463a746e889db10f2274462692fb0ffa273c67e89d118ee4ed40c58a8b14a62854414824916ee221432f896d10ba02b438e41579516285441483cd108e1dac3d393b503161ff44eb8e9d1ba2274463b82491cf222145d68911128e0f7404082fb1a2d028e7a383e90145050e0098581196504ae4b688eb1172242c487865d0cbe2174ad88195225a050c14440f3898613146084035802617dc079812b006a13945b24035806a04ac7a780130bee1ee40ab8d8b1789055e0798035025600c47a780130bee362c0c6412b806a03cc5af8013109a2d945b5872f02ae04ac57e840f14e22d5c32489e90c7a268c4ee949682af03cc5af801316d621345b2872f031e2d5c3b6815715ce0c0c6f9942b1e5626dc57e83a711262a14139847882af03cc018818f031a03cc0188b1116be00d4009884d16ca2dac591818f16ae055c397876d048627a44d1847903c609cc4f382631dca0c5c26e85f707020f8c9ea825d169a4f647a1822b1219097674e90e12c7a37446dc92f304f5090e079801316d62d7c426964516c9055e3b6865b0a4a1cbc46289a113ce055a0c7c0f316be004c5b5884d16ca1cbc01a85f70f52211c1e683e315fa29c44f6887904ce049e8178ae6824326dc3e5411f9d3a1424778403581e600d42978047006a03cc29780130bee2134090812705e6047c522412181e6004c42680350bee04843d88412824303cc0098b6b16be21345b2872f0062048457e8a7113d23a744f38901075a2c4401a852f0bee104c3b5915d0466513c56781418632355a090c03101e62c445918525024200d4079852f07ce004c42685f707350486079801316d600d4297884d16ca2d7c09089e91346279c2fb83e702b21cbc423876b028209745a6865517ee23141398317074905064f48e9d1be61b8457340f3802617dc0a0818f01e620fc76984ff2c62004a0c7c0350282063c09bc0130bee210c023945717b204da0c7c141002617dc6c541798e761cf44444157802617dc746414181e600d400985f7109a055c093813f02f2063c57c8141148a07cc7c68f350ffa0f344e8890b29c1063e009818f024d05e60ab80f3006a090c093813f002621342fb8265148a07cc7c68f3525560f343fe89d118ee242c0bc919715f505e63978a71157a2bdc0bc8d6e84cb049c0a0c0130bee103c0a081f28487055c0938013006a063e2fb8159025607ca0abc013109a00c407980350bee186c0ab818f161a28c45538b5d15f23c548e782430ffa27444eb89db18ee32dc4858e9d10f239e41248351076a22245d688b911a6251c13284dd0a1e09dc57187111e8a411213bc67b15f208fc1d5966f041909963d8946f003a006400d89a68487004c4268f15239e090ca028371054a2b8a121caf91462004c4268b5d154e00c45868f150bee20047c2921313a2276c39f874518ee32dc48588791cf20d4444488b911d6234c1d582432cde1ea41068e75108d090e78a8af9133a0eac0c5966f06320cf485095b0831f055c009884d01e6063c577950f1641063e0798157006a063c1b38013109a00c45878afb075a535c51a8a731556186c41488011f0a27444e794fd0e761cf463b8cb719fa39e4442896d04861374161826516aa196c911844b05010996009884d146a29cc5558031161e2bec3d4829904c9090e1d6803129ae28d45398aab161e004c2fb82b1108e1ec4121826595ca0c64b2d833d01aa281a121c2a52959063e9c080f282af03cc0ab818f06ce00c45868013109a2d743fe89d71d3a274463b8aa7146213742fb861b1cf2484c1248bad128e0f8c5f293d50ed6090c39594fd1e9a143c38886ed1e9509263a2930c848749bc3ff8c792441063e079818f002621341218b1d16421ff40bcc17913a1) (ReplayFast.packedGroup 6 0x2c12135c6690ea640c210dc603003106b6195808a818b14040d98018817f189c40690e704d20d841bc80bf16020ea440b40bf84661b6c40690e7035a0d7c313826906c20de4415941d020650cc365844716da041c59380c5017e19cc076828f24e20c2c10d826b08ee11b42a882f9262d20ae873835f0d921b1c30981ab036620aa40bcb6d102e2dba415c6b7166d07ee1b081fa835b0f3440690e704d20de45b6837715a60d8431382330db64fa40d6861300320c2c1ef8b010752289c5a285210fce1cac9728b6e835b06b40da8223166d09a611986db1e4a0fcc0d88fbd286619cc11986db0d964fa400c830b05d209a42398edd0fcd205e1778f84901b1b6c119867125211f861bb94448fbf163c60547dd91ee36d23ecc5931e6d1f4633486990d3646444e687c7946613fc39147bf902a204c37788548f271e443c980188f770b2c19f802706860c741dd92988f671b841bc8811102a166442a47b18eea43543e1442b90be10ac5d6478b877a4e623b4c3df268d1cce5c383f28e630f34797471f99a6210c9fe86118c22006238ecd7315851c662e980b48887163c221854f22561c4e071808a8e234d5c5e3808a8e130a4cb3046f7a7561c92366c44103851afe22b86b9886a121a143c28716d51ab633884610ade17ec347c57308be15ba221c5d50885198e569876f159519268018eb68c834994514463da8821b34043808f836a3c0a046c76f16c9022e045808f011a00620a6c14d0b61189e11986db0bed185e2ce8c0c8c271e643cb80188c1b1484325460b88b63f3a303c4bd1de117de33791188bcb2dac7318b6c8bc3004c59845dd902a502c7f145db80262cca2e4c60f0c2211740e980188b53163489944c78b36014426345a787d20fac37b80188b47014482b810110ea06a4820437585320dd411992d317da06c41ad846128c9157e9f1960c8a9b20b416e88308a6f1bb4674452f803218047f5450b86f22b8a27dc7bd080d13e61f5801889d7483c56d44e58cce2cb226dc8330ee62cc2268c66b0ff103a67f180e889372d6c0098b2c88f71704042c73b1039012625d853a807333cc3c284ed0d6100763f8831b063a218c24d88950f0e1aaa00dc58d24f50066024801d0036006488a808508f600e224ec965098a22142e282ad273100e600e801b003200e448a893d008614bc24e8ca31fb6133e1b3919a88f70f341e9895112c111d6021852f0ffa273c61e8829099e11d44e78c3d105611ea267d115010a57dc2ed883088eb11d42678829222a0214afb85db106511d600e801b0032177c2f18474899f010c68f852e898f1484379848e893b010c3fe852e891320bc819933680871274a1c801b003200740218025222a0214244935b142e131c74d896106461eca263c363004a0c0c4fd887923c22584191835f079a4cdc4e14489893a0de42634049893a50e2021c01b003a006402480430902127426791352c9e071c00c801b003a12245159427222a02141b29439098e0de44e1800512c20c8c1af83cd19b240cc64f44898036007400c84cf0092010c24486d71fba260c240c5990901133e1bd849d098f007400d801911060c8c263449d80262a62244c0b515311206377927a88ff1d6c9c8447d8a561984487447b803a006c00c883119b2177c23ac9cb284d11be40988150de22152235c581195111a658a85b916dd117e2b681b31d6d0d1622e8e2723d613e47f941fb86960d144858cb7079a360c1d4831903fa0e1419e8273019a4abc33981fa86eb4b4c23082330daa199c5de8299266641fc1928f231d9a0dd2228ce8b0ff9104e4018bd71ac5103e54b8013156d0fee34a959887cb497c96043cf8b1e48f21dbc2ef0757004c176439b80de17621c9d3ab0e410e0e9f4911486672c642928b0685f7178c66c8c1523d90be6876801305850bce57a911315fd0bbe7e28b6e85db2cac59a8735165d0b0e0ca8b04856349c4811839e854b16d496642898e82394a140c127166d09de1198c1284eb082439f925e81e7240458a8d57063203cc58042718dbe2042133c66f0dbe2a32132ce670961097650f8c8a84b706cc0e8400d90de24e429290af0aba22b400684508487115c21b848a846f1ff461c8cde83e72cd45968b2b13222cc20e8c6130026185a0b5c01302d506562928b16831f1ff45b54157a14a2cd20a1cd39164d04de6588dc518ee19544ca8da103422f6a095c44114f1049e1bc932d016903ce0f38b36817b282429f40ad816a2bc2051c3bd06064cfc1ff404780262bc201ac0a715f900c67e19272802700d400985f7109600c405a8f4f017a079c9858136806b004c2fb8031006a011c05187a50956055c41f8195031a00d402380a302ae2bf400987a516d617dc04a883f1cfe27b443c8847109a2d941e681d10532049a051c047002602b401880350bee028c079818c815b011c01a8cef17fd011e01a80130bee050c7f58035028602b400985f71fc2011c41f878f025505a63ab8a6d0fc9050e01a8013109a050c0b4818f16cd065600985f70fb105a601a814302d2063e3fe89d118ee39fa0b4c15706ce2bfc18c8031002621340ab85f726d205a43fe89db10f2274465b80b115fe2c4c1e683a91aae0cec817963915a207f41388ae882d3055c3d28095002617dc13a81d082af12ac3d280130bee2fe477485b31fbe))) (q (q (ReplayFast.packedGroup 6 0x5534334872b019601b406180250da205fc12e960115da2af440e80db13ce3aac0c6854284bb004c036817f03ed0636264904a82ff1d4c00987b30049054642a8c1e818701a4012875300da032c061801302a2215485e41518026554a061c069004a1d4c3ac875b250e08fc3518669018601441bb80991a06507a071cd030149030e009806d0ea621541384069802601b43a9802501961d6c3ac866900d22dbc5a18b132a9a4a1c9698cdb1a06140c23a95c525a6111c119837706ea2c9417d83cd0fc101a6036872b01963534a21402580261d4c03680cb0eb6436c395802500d21cac0618b0b16b2083c38684508187030c3958c52818719945b74069a7c601a406196650ff6004c5b795a52ab1030e009835316022bdc57987732cca2af48378d6f24de32d44e8861d1d4501a61da8b66804b004c3a9806d01961d6c33480c316ca01a40be91b323860092061c01300da032c3ad90db0186038c05a8b1116d62db45ab8b410ee616e414340e3a7c65992061c0c300261d4c03680cb0eb61cac05a818d16222dac5b68afd16ae2d04aa98acf0ee616e406d83b31cc6364401a85df079a0d847588a751376022a061c75b01964f8c00991db0e5618ea036c75b1c7201b486d80cb02fa0974045815101c631a491e8637078e05fa036c0c30ea6032c395806d16ce2d941dac35315f501b6061801300da032c395863b0886030c009806d0ea6032c86d8161076a2bdc5858b5916b62c74a598a2d154629ac4e889cf18ee30f44e28452876b1cac34a83b50482295a34ac01316020d4c5b743b59a9a0ed4332c7fd139e30f484943b58ee60584395881f076a28545458aed0ffa09244eb89cf1cb23a7461e87c30f8a208c41743b58e5620743b983b50cca12f473746658ee60584395869511fe19947b591fa8d2b1dcc0b0872b143a2a4c332cbad0ffa275c4e78e9d187a1f0c916882d143620ba31dcb6b16da2bf446e8b5688a748b412483b5198e406478f44438eb638e486d94970be609742d684ad02a2022a12ec6691c9101b68db920d00d905f6256843b0abd01b63a9801301861d6c71c80cb0cd205f40459357095a4dcc2ef85f304ba1e8c22184470532554c631806d2a89110e4f886950d9505f633491c281871d6c71c80cb21b619a40be801f02a216b422180b50ff2005c061863b078e06220bec75b1c7219a48d9808b26ae12b49b98443016a1b4431687ac8197032c22981e6819705f486d81530eb6032c71c85f90bea00642d884ad035a1da2065c01302fa436c3ac872b0196114c3328b4116da2c446d689e1187a0c8c2ef815310620f343848ffd030e21fa332c4530196004c0be85df0e5619941de8cfb168a11a42284665a1b6054c1e68665074e2f2a332c0cb0e564b82229d0db02a61d6c22940cb82fa436c0a9875b0cd22dac0658b1308a74f8c2d884ad087306b465c40cb8bbe054c21c83230e12320443f8367164a16d40c28665182203b421380cb08a51c260a983230ed200647c183e1030e0e9438b814c88733b9c14994370e5213f4646417da1b6054c0be8ee70e12061c2d784ab191905f686d815318d606b43ad871102fa022c0318185192505f638884ab0b6605f40ad80750872022a4e2c5251921270e2e083bd13b621e44e88cb7194655e44488bbf118e12740e441ad865206b24e0c4371cf5029600c87a1014926f62ef96668a671fbc40e85330d0926d630d85e12825269e8d5916c933b1fdc1ad81f525dd261e8f4899d2812261a4cecae516ce22ac4ce8d3b169608241b191e9134e2cc24d8ce4d07c6212c42188410c06180477749afa5360d0a4d3c3bd016a5664033872b07c926761bd91e91662004c4a980b4931f17845b444db879a30f426d40fb81f6507231ecced067515b68cd83bd133d118e1bd858b20ae2dcc231856d036a18f43fb889a8adb29d42b6463d8b162dcc2319057036a226c5f68325064e18f22b6d4410ada3c8a4c5c1b520b9261e05a8b308f5f4f8c2a5854f290610f43d749538b261efa2f7c5ef16750df64b786f101d6163c427881901d60df44a945ef8bde2d124c1c57d280d25fea0480ea92df1bd44b749679e7a259c556496f86f2004c4b78855102125be075858f1029259e2ef84472489259607589638b2625424b0c6130d95254e1e795990b9645d2347c59706fa4cb2075c0b501d60df450541278d1e333a075c957024e254c05a801301d625cc71595c5277e279c4f08c3d298e195439a896112c637d4576496392c6361c58c49639d5614944628e6b2c55258655f8abd158a370c5604127802603ac0938599200d254e05a80130f6525461bc932c929708cc365494188c23e9a138c37d04e124f61f3801884eb0d8c5c283bd04ea279a310cad31dc6188249ccbc915a524ce3a383bf256924a63d287a70031245605a8b04921b07dc56a48e1940632f48de48b7812602443db48b18caa001457c48ad87a62bc2081c0cb0115011608180448d1f161c36e845d23c61414347488384f623cc49484b491032bd4ad38d59075a4bd2099c6e5026521ee0098ada90ef2b8c39a8ade90eb2d44439c013165521ae7fb8fe11e020062430c1b503a1216e05a8b34907319b410b483385760c3a415c6671d2d086e300821a86570cac58a4817856e0742406c84310823d8423bc50503a111b642a832b8026) (ReplayFast.packedGroup 6 0x5a0decb490e761cf454f8a291eaa1ee476b8061110a25240de851112e20eda0deca9f14ce2d2431481bd05da004c17793151b6503fe3098941020d03ee2b9856f01fe03ec3244abb95762ce25b8cb5d16921d2c6444b5d8e7a1cd46424abd8aae178ca4d8abb8e6a2cf2551c7350e962a9c4e58b52953b17b45da4a91963e1cd458d4a8d961a1cd45844a7582d60bb2534ca6906c62ba2534c36310ed299629880b505d929665658735158d285e10d884480431b6428b87e2803f00840d5801e8043581c0d58020920f2214144820b0d19215e679878526811f667de835689ab1b540b543fb8ffa31e473c40ad8d024bb2034cdd70a76445c94d401795e201a457f80170fb2042c8ca881d13ce02b48f48abd0dba2bb400984d50b322f8406483fb15dd1356580806915fe005c3ec810b232a20744f5897d13ce02b48f48abd15da2bcc532858709aa2bba3ecc7d915fe22ac55e80ad0cce1b74085806915da005c414890715e629942c38aef10ae178c6be490795fe22ac55e80ad0dba01a457680171a6a0d841de8d5901b6279c9938eab12021fcc2a090370e1122c618b8bb890c3115c503455f89fa2182085c10b157a157c05686d723cd042e2af80ad181a042a2afc59f157a1664085caf315fe01a457680172b4501a62c9940900d202b408580530abe20d6660844120b61f6c94144118b1e3032085c0ad0abe042c579844123b610442ea410b80d2502402980ad0abe186c085455fa81220d44f6855e906b2bc4009921700d22af41b280ad120e2bfc1de8343019a0f3c2c98551084e10d44f788b08abf005c6ac8afe82171b442c98441091a124422d84d280d3296405640478362042a00bc0ad002e2bb4023858f12a22b5400b8aed008e2bfc056858f181a2bec2da823f04ea2bd43688667225638f4580806915f21dbc41a4047802e2bb40238afb015a2bc42da8a170abd22c657c8aff077a2c0457a88b105e6485c39a8b78942f285c056455f8dae1fe40a78a6900de157c20d85930a9529a695b841b0aa6152c2cb91f08abf46c42af85ab08321922023c04714d22c02536c593201129a600b8aed10521ee42c980ad14cb1b7442a880e94b30dec51140178a62005c30d960094ab1b74093426782be099a00bc0ad0dba2bcc056859915fe2bc40098b0101922bbc2e08a151516294c69d8abd06ca005c5f0884f15f60fec4f389f523364664ab284438bd6323a1fdceab1202320c384842703fa34dc90b40c988ba5732056c0ad0192110c1fd4a518dd233a251fc43b140d0fee57b80c9147e163c5228afb07f6212c5808773281220d21fdca3f0192163c1fd880e948b1b8c6054a3f95e6502406488ab0b263d2422086e9157a014c248848d038e142427a84d3185631fc3ed8b012a3e33a43368d8d23b60d242da85238bbe3332269c44109a6148c67486a100e620e21fdc3fb15e128ee1b28b83193e2efc1ea8bae8193011c0568593147632ac4278a3f14762bdc0568b0101922bbc655884f15e62bfc57a864f047e28545458a53242e0ef45d983630e92290c48092c71c820d0a521c5e313ce27d47bc8df9139215345d740c981922bc251fcad508df0de423740c9815a15f451d80c90de2501a064c0ad0afa2bd457f8af71602194c0648af92a3e1cd451f92cd084e1a1477a8985187a111c2b785df1e7928fe39a86530b6a207472e89e70bbe387c65f9244819302b42be8a3b019219d425695f50e324f8c7e98fe50f262f740848c00819302b48db8af515aa15f451d8aff0e2e041c600860917ba1e4c5d98d6b0e56032437792cd1e0e119c38987e7061201d251dcaf72ade2bfa51bc597102928c6375869a94570e3c513c14f1971285e57f866715ea19bc57c8735142e2e0c4f38ca31a5a2bf44b28af0942f199c57a866f15f21cd47fc4a098406208c9264a07829e1fe24ffc23302be0d7a4f8c4f105a222424f7c66f00d103662e180d91ab9277640089d118ee1704aba8c1088f739e423d88852aca4c5441747dd82da1f724e5d3192c691d0e3a183b9041649724e4c3d71e3d26ee3bd95b291ff071c65d48dd86ee16242d1487f863a035419f48238fde1fcc83847d9808e2c023e1d1070d0e1a14101842a8f6319c433983068f5b29c492394e88f1715ec9d64149808a052408147698b22153c89580e08eb3161482b4729a14e422238ec6530f611c5e0a795be81470d8c051470986ca1e2a34ac1552115199674481ac8c770c8c3b443278f3e38520afd451029f0c940af408b829e022a0a4c149011505560aa808a820f041c04540e181c2022a0adc15b01150306060808a82bf0c9c04540ab8156022a010c02102bd007e00f815e8217007c085461d8372191a297c0e50bae3452264c0250e5619a41a9844308ea132459a86eb1a761bac5828ac3162e0ef45c183651702279a264cb0502ae2cd440e89e71d5607b4161871c88eb0d4c2c3811c88a715f408e44518b1e0472221c3530dd61f621e3c82d1fd255521dac98715990dd60128b3686a719a437491b3209210dc8e1808a85f72d0c0e38ad084bb052c773417f82fe06367f083eb0a5d05fe425884310821e9c10d417d9cb22d62061c46916890096065875b0cd20094036c17d00d3470c8db808a804b01b40658069018600945b58afd16822c44b1b8ace804b004c3a980cb02fe)) (q (ReplayFast.packedGroup 6 0x177c22385ab2b8e121a308c3670c211b0e0fd87fd139e30f470589d118ee043c35ccdfd0c2e3de45b8461787ae3dd2308c23f0ffa273c61e89d7132e006c68681fb10ae580c70589db10f2274463b8ca31a26043c7aa87b9077a35645d084cf07ae2dc4448805b0fb9183e22a86b88bff17ec9c1455b8bfe3bb216dc6af05b61aa2245c3d71cc912069c4882088e7019cacc44459eaa21244278abd05dd0f260098b2e8273038409c412988aa10d409443ab8c1e1842179c73d1e7a190c9208aac8567006c68681fb2c06344c0878b711546494c5a442198baa4aa20fdc01b16f106f60ad8102834b2134787821b107d043e3a4873b1691042e2808d2681ff07ec00c40b98bf617fc00c408f8db6252a00dcf550e561b640478a6901fe2a4400d80950f2e0084305845b0a2e37247d387e701720d1c085884d184e0bbc3fb8a6910ee272408781a51009043e18782bd05660e8c0ad82ec82170edc414885281733d5400d851708b6023c36c810f23d22aec52c80531b0e123c2c98a8c8037006c07f8a91011e3d5436c80b90ce2115c7d38eb70ed61e54177810b021e2aec55e81f71b66005c4f989f906460f8463b897d06b20dec52c917d038e2a3431485930a121afa087c4810c2e014a085cf5508ae1b647d3879505de1dac3388eb701fe2a440478a69068e042c52c8f77157614842cd810f090e1afc2138ef9151a30442da963305d9043e0478a69037a2002085cf5508ae1b647d3879505de0d1c07f8a910f321dac3388eb7011e29a4086880500a60bb44e78c3d1b6620b455d85df14023be446681bc81733d5436c80b90216184c52480188217023c087805314b208640858347037a35ba085cf550902042c1d58aba84333d5436c8dc703f70f8434a41bd831603fc548808f14d221dc1db81a593a231dc6ac84c51036276c43c89cf187a0bcc7f483d30bd63b2c1ff82f716e1043e7aa801b021e1b646e3814f011e29a40d2835906be0dec11d8347003206f4290859b0396318454085b50c8e17e417641bd9a5a274463b93bf05da0384aec8102834b03fc548808f1eaa1b641e681a5077a2aec0de83eb05de33640fb89f318ee0bca0dec613010e1b2a087c14f021e25641ac410f8db2371c0a7810f06be08ec34a8018821f0d2c1f089608173053c00d80ff1522023c53488771eaa1b643958447021e02e42908617068e0694791835f015608ec36180190fc61f9c42682f5061e0bbc15982bd037a05541d041bd877a06f439a909715f106f61de8b4914ce28a454f8af52b4e220439d919b06324cdc480940d12323dc423e912e834b3d5430b83470b36148404786d90e5606943099387003106961de8a69039606d432385b51af102e607f8a91011e29a443b91e9157604341a3880113a2273c6518cb7187a33f4176801305de2af466c8d051dae15942ae803d017221940cd80f50a5622a4450885f01be38d2087c44701fe2a440478a6910ee29640878abb034a0d1c40289cf13b2328c61e8cfd195e25f4a7782ed00260bbc55e8d051dae15942ae81bd21be00f405c87ef0a561d2c3a4855b00c252fc35a41a581fe2aec1d5801705da52940ad88170445043e0478053029e3d543958521021e06941a389550b32213c2088019250606a4a438444834b177c7aa85210036023c53486d90e5607ec3f1884d100a0bbc4e78c3d10620f341af82ed047617e400c410f9eaa1484047805314b2111c0a7801b01fe2a4453486d90e5606941a381fb0fc61f9c42682f5100a0bbc4ed8879021e2a342c68219079a4e3210cc40505da06e42e58646821f20144ed88790a4a4c5c68280d901e217ac4ee8b7107aa10141ff810f103635720fdc01b011e29a47aa876b0f2a1b0c177835f079a310a0d2c5210b32213c20883c8803703fc548808f14d23d5436c872b0036111c22d845703f6014c03581a5068e08644aa85990a42213c20880c507934a0c69f86448433096c11182ec834b03b44029317139e33f417685650026177c17781a5157907ee07e90212a1106967aa85210db2149454682ed0b1a172c32381a520420c1c91e401b81fe023c5348f550db2371c0fd80fd008a014c3388fa70d921dac3ca834f15223d5436c82190902006c5008347151a0f242138c110b6a57ec176421985de2af44e9880105da0d1c4a98b7283f73d5436c8dc7011e1cac3098fcf0d963e9c11d95092c0e006402985170916123c3f3830f00e64e3c2a2914105d903fe7aa86d908ba371c0fd810901fd07ee22e90e314b2308c2bb8573151a177c2c08587157608641a3408f9eaa1cac119815f170e07ec548810908ba023c1af41fb9eaa07ec3ca82ef0ed61cac5c3818b08e60de41a3837714b20d844028d7b139e27642628c3d195e20bc41683cd07aa17ac4ff8b7101da366a0fdc72b1eaa2e1c23983bd06f20d1c1b0815f046600dc3398671008a20141af89d107c231dc0fd82f2970f11cc1bc823327d21b6400c861306161f9c3f2941b0a42214c0e8940288e708cc9f4815f0db23c941f981b10032184c17182e903a611cc3f34b7b8c12181400c47b78fca3e4c3db43ab85da0eac30d801303ed2de65a3873516a50eae7aa86f107560bbc5bc8a9105da260c0754b798c362af484a85b9151a0bb44b28f550de20e041bc8a3714b2477483b4b738026079c075851183ee) (q (ReplayFast.packedGroup 6 0x43bc56940f196c62da4b228b6e81df014c26940e990aa3d22053c0f101de2dfa051c0a702fe028c4ac8b630cc604940bf9645077a279c3d987e9115623440798ad2814f198c05387b3014e198c1e485a706f2057c79240a78146172433180a30792029c009885514da203c0f3859f200d029e0518b3712b2049433183c90ed647a402980a707c60fa41f5801927ee116c9f394fd0696288c40893bf027a20ec4f4811f0a0d029e331876b079247a402980a71082211c43080e904b617742c9809512b2429405380a305f2096c27b81250cc603149e3846d046a2cba074c7f706be405c360880b01d121863b588610d892566051894b966a004c5b748d18b2651b243dc37b146d1a463b582988c6325bc59b45c990f62baa231c1ad0ff1029e1e48e25014e198c3b584630b92478a231c463014e05fc33183c900a611742c380e923c5029e33183c90ed61a44053905f199e308c76d87b10c624a22053c3c90cc61dac1bc80a68d232154860446388c6198e09280a31296004c59681250146252c00986908a1759145974125931e028e051801b16cd029e0928cce8037028c0d3876b0036582c14c897f1661006e05380a310520f24285858f1662215400d85e11021142e05183c9102a178400d8958814720a41e480a30a163e8c2cb880f0cc62152285c76f0a62142c05396088cc7028c1e48d3a8a17028c3b7850b11a225bc597450b8b3e028a27dc9c9182a4e4a053c1e712b1028e0518fa30ede20a43318b610ef21dec59781e7002e3c5418c80db06ca355c0538cb7123213ea051c76f13022cf41e4858f102a142c3b78b61034e261c13a80a3217e08f4acd49878b6a1dbc4c08b3d130e25624d8c3d70376327a4c3d59922ea0f3a27dc7bd0e8a1d1c27d9263037632224c0c8290cc61dbc4c08ae31052186c42a8b6104ea361c85f8f491f452606414861b10aa1dbc1e4823f0a1620424accb310ede2cba4aacadd04ea2ce24a5d11116b51a463b68b2e89371a442a843c98dba069c4c786dd034e126c1e48b6289371b740d3876d093524f62c78473102923361918fab1199247eaf48b5891bf119c2aa48cd977646dc388815b0c7616c48a08019273a3b3a454c6d12039223e2c1857d12ae205c85248818f1a1c8a43bc42d0d1108a604a822924e921ce3b78cc490cb0f0c8c0925a89131b846a3441d86c60bdc1ea87830911006e1de81e70036240420e886528122b9220ecbbb167e004c42a83b5130e1fdc20e887310ed10761da8b3f038e079c0098987234a22042da8d5913d625f44548551083a223c33b815a91532cfc2be94130c49223e2a2880f0d223172440c987234a420c0f348778fee079c43b85ad228216c4783855304b6074499c8ef890ef0ef42da93e31ab249c44f683cd1fa121ce1de91a505620f341f083df1f42006448c914118ee4c82432c1e7076a0d944c395990b960f3c06691a50686520c5dd82090cd22d2a00dc1e700262da41da8365155628d453989871236279c4fa919b079a0f5c5dd832300360f3c425d1a50561006e19183bd10422e0c2628b69155628d45398b3f038e16fc51d8dfd16aa199c5dc801a8bc3178400b8b6906f2031a40cc0df001643aa269c4410dd2164c248848d09ea134a3eacc2308ba123c1a787d50d951a7631693290fcd07a6824869d0d3207a43e68ea8876f086c1db481783ee079c00b46018c022cba409c99104ea2b823f4cb6f16a22da413a8aea8fbb160c91f477796ce36645b0461185720e82300d34515b505fe0bf85990dd238f22acc7770ab105fe300817e8c074dac56c417f9096166440983610c224afc439801302fe005c3018ada8deb20fc950821a8c072cd45988c49165d180642583e31362362c4208cad06f6180c10d860105d60c8c79993d28d874b9c50b46b99586036c58246118b321bd471e460f818e005a222c671020d0ede49e8842854b32c463b8685103a109c152410f909e163c40c410b9eaa0edc1a3810b1b5e2962085c10d1eaa0edc1a386ef021e18445468c2b0b260bbc361884f1576071c08584450c1e1ae42ef85e90bce30049c182ed0212475c00c83bd0b6a0b241118d5916e204fc4f680d7111d1ae61db83471eaa2aec61582ef0d7218942da8f07259a45d417646b983f6043c4bc897718ee30f42a686b8888b14243088a8d02160edc1a38f550d86213c55d8c2b05de164c08681fb1a26043c22285df248a0bb423386b7234a1542222c1c7176e18a45378aa712f225dc4c08c77187a21e47bc86171bfa28ea085c3b7068e3d543088a8d0d86213c55d81c718560bbc0fd801b1a1a344c0878a91088a502443b8a69021614245db862914de2a9c5a4897b12f225dc4c082091202387c63b8c3d10f2215c7a989c91475042e1db83471eaa184454686c3109e2aec54894090dde164c1de810d00a621dc22281c700361cac24793250a061f9c17682f513aa042c46f891e8d870edc1a38e771ea918461db8347003629921dbc123076d0ace20382f50fd1048e3fd801b14ea3d543618abb0a421ff44ed8879139e30f44eb899713a207ec00d8d0d0e56184443b8a690fba215c15983d726b220bc202876b02451f7600d861114d23d543618abb0a421ff44ed887913ae265c4e88c7703f6343439583c11cf2208454685b502da1634176840705ea1f9c3b58cb50d52) (ReplayFast.packedGroup 6 0x35645c1872b12160f4ca7482730282034433d810b076a32dc50194e102ce13148c58829021e0e0409f8a1122b6186c486413f87a6242c63b8b8301a219ec08584eb063250842ef94e1027e35642da91410e5653a413981410806059c262918b021e32dc65883b307021bc43178fe913f621e43f4858f0b2e0744a6c818b0ca633ac4878885017630723f4c8150a9e0d847ae44eb81a2502433d8cb709d518be3788982876b32dc63b83b3063214c48be8d57076a02d4201c66f11010ed665b84eb165218bc56140d182821ee463b8d5912160f4ca7081671706131439583192316043c65b83b301a23094604833d111a07f44d4874d0df2042c84e83b50a6214d405a8ff516590ed663b8b830632242c1e9918b1ab2131408794e102ce32dc0688c25111a3024a7488d503b6083411f806112d609e663b8d5912160f4ca70816717061314002861b0b8903460a0836106c60ed413c8ad7220a2b7c2cb80d084f331dc6ac8b8302820ed41b287b912160f4ca708167098a53a418c918b021e0ecc6ea921514962afc5638a0d023a26a4442914b0e9a09e488787010c9a23121dac365196e31dc1d9831922fa0ed42018825158a213c18a44038c5e1fd21dac363220a2b7c56e859d1489050663b8d5912160f4ca70816717061314a7483192316043c65b83b3028200ac057888d1112221446a88f3114622e420183b5170a1fa4753836501be14d40a2807d03ca243a3f4c1db0fd208321dacb0f1aae0ed23f4cd5902ce0e0411f960b2c8a0a7c283c07d0289100e63b8b831ab2131448583d329c2059c18c918b021e0ecc65b94e9028200ac44488a3111a235444280af019a16d42988f0701be0d9460481db000e083441a873f14e64a745904141867a0d041b18365005a076c1da888d170a141a087ccb718ee0ecc18c809d013e050454787e9155e103c5c183d31ab2043c39584030b6a2aac48b8b852c8a30f454f8aa7108e19a4066833d06820d8c0fe8a31150d043e0a08a8f0fd22abc04f809d196e31dc1d9831910522e0c1e98d590e56100c2da8917187a20ec54386f1108e033419e836106ca043c541859708dd211e7838a9319b22a6c1e78a9690770f4c03d807900ee016404e805500ae0ecc5018363153e30240fe826b213a32244908cc68fd332dc1d98319145e05045478c770766103c41085b50a9e20ec3f4858d153520ee1b68d8115051fa640089d912fa3c2c2bd85e31525050663b8d590a6232dc2dc8a9b152e1fa455780b50282036c8f48a82828314c405a807b00f201dc02c805500ae0ecc18c833d06820d840a08a830b3a4764642820910762a1a0a0c3b3028120ee133837c8fd32a5c2dc8a9b07660c649808a830fd214949558a928fd31fa45438319076631dc538872b0ff62a5c65b8c4d121e20ec06a834103fa19fc54f84d520f21a8241dc319121e31dc538807900ee0154485883b117a23bc0a281e5217120ee18c890f00ae32dc4698d83106b19fc61447e998ee103c538807900ee01544858cb707660c641b583d3067a53a4a7080d50a6a051448788bf11e207923edc01314bd1f1e21a91f10aa11ecea0481e68ecb056c1d146ff80660062360c0f115d60dac5b64663986a1f2a300c6991c8a1d92285c6d302d512be5b7850b16a2180439594b10cd22db43fe89d1196e2dbc1b384af03fa30245dd8b008c032db43fe89d118ee146e5c18b6e8a172db45b486ff0ff9141e46a820c89cb1fdc18b8bce829b061c0c1814d095a040a15bc163056e362a21fd2592c2e0d621f5c0e10aa10f26011867707910bce39d82f2806319a40278031140d0da6b0a878707aa37ba1a9c7491aa6564a1a2c35306d222ac0298345016a2cd4598860116590da645591050dd20da41ba81e7166a2c5c5988601160a0ef428589e7158613945c043758c1e03c21b4c0f10d7a183a079c66901e50d1637486670689047e28d843f092103ce34d89cd0d321f1c39340f18a0e1ba407980f10cd20dd434d81fd0d3210dc21f83eb01d22bac5b780c3139a047c5698369002a005c0f383c8823f03a408f8b3686eb141c079837501e103ce5b7850707d62bac1b183bd0cc6030c6ac89e701e625d2331cb4513ca11047a4859316de0ef437488ab28162b4c41a848d0aa2124406685090a2e1f6c5288f090cda36340fe91db06920d0c2da85df120a25f47e4450787d62bac5a885070fd21bbc43d80530d82198ca9d46c196de2d441778bb28cc71bbc43d8b6f077a164c1b182090c62109c96389e7104216d44668b368c630c8c2a88491234a145c158863b07c200622eec20906c60ef46ac8bb30c7a279c3a5831d063624044d792c68a0f0fac28345c98d3a1c8a2d3c21300e9141e59b81e72a7513de5dd953a89a7071c1b78118895f013c59b446d81c2153a1f5c3eb08da213c3f4446d87d64af437787e887d71ba495e884f06a603c21e4c7230e4e13fc257434b9292143a11ac39d07c205461ef8018827b02540488618823f167c0a880b481e304f45b780f113ce0ef40798ad3023e22ac3f4411f827a047c0f6c599050104f608f8b630b1e2f845b78b6915d61fa49a2947916b504962c180c90169047e08f8aeb024a03a43184125823e2bac07889e71d56030c31881ed12ae36da08fcb6316d203c44f38eab1dca3a645a880e9162a2d145b788551cd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ffc61790dc83b7132c39341698e461f940b482df061d065e1b181970dba2aba0cbc6d3047e1ffc4eb88e702b905de084943482cf2dbca938176821f542408140f1800e486a073c66f25d5032633480250a1633a2061c0f10c5e07b431780c3050203c2061c593168a2c542c3859f05f2030c31040bb940e107c3e684191cd901f62c080c880db1d8c3af9418800f13ac0ee80b316da01f40fb861b196e0ecc18c86c1067a01b457581ff20e60abc53f802d000e043c63b8a71104213140b8886d240625a40cb85c50cc2230203ec0bb047e01b4016810f121631dc1d9831914e2208415684c510da1fd445f890f03ca01f400581db2cd902ee0ee80b309d62db465b8c77076609e441040b38176059c63b83b3104232dc9c58367000a02cc07340bb82ce31dc1d98821196e08fc05d827986ce3dc205dcc7714e20ecc41084c500da0ab4016810f12160c6443687f5117e02ea0f2c06d121653a40ed807c82cf31dc2758a7107662084262806d055a00b4003810f12160c6453b83d329d253840ed8167111a21b444289a912d20794487906300fa08fc13c41e5855a19fc380874c832f01b40168c7714e20ecc41084c5055a043c44281dd0632243c0fb9063208d02ee487807d0016076c0f2838480fb01b463b8a71055a0ecc41084c5021e00b444688f31112234c43688bf12160c641068da12b6202ec03e40e79ee20c64087806d005a31dc1d9882114e213143fa890f055a186c65b8835067902ce0368c7714e20ab41d98821098a00b4003810f196e0c64157836b067a3dc49018835032d01b665b831907660d040158007021e242c63b8a71104213140b880e70cf601b4059886d240622fc48787010769065e63b8a7112160c6448783d30e0253a2059c31918ee0774275890b231650b4232406d81ce32dc18c83b3068231dc410817114e23a9c275810f12160e0429a80b306a20a6c39e82a323160e2c0cb8145117a228c06f836d16be2c44599866900d90d46059853502e21314015886d114a40a2073ccb706320ecc1a08c77104205c40158ea701ce14d4059902918ee0ecc4108a71098a0774087890b0632227c45288b910da493c151918b16a207961c583db0289039e65b831907660d0463b882102e229c4262802b1d4e13ac087890f01ce0db40678a77169a4b2c9a740e7863231dc538810b0df232dc1d983411d4e13ac07383671699039e63b83b3104205c453884c50056043c4858319249e4934436888d117e2294479881907b256c2003c0070a6231dc1d981dd104229c42629199021e32dc07381e5005a0d4411f836b03ee3dc4823435181ce079463b8a710e7e0ecc41091991ece242c36140e7870231dc27587b914e21cac39f83b3104216d4599945f14562d32003cc77021e13ac4128a3903ba1ee4588835111d622e473c8b6d07662084538890b196e0c640038507068214d406a83d9121e039c1c3482598ee07743dc8a710e7e46641d98f671042242c0f28825162a001c361c50702ce42e436181db268623ba283c02d18ee29c439f83b3104213148cc8f67021e242c18c886d111a1fd445f88d511e6243c10686c30176141a412c1e5005a31dc538873f0766208426291991ece043c4858cb7063239e41a8888d117223ac46a86c307b20cf41b5820d0016141e0ed95ec87b331dc73c83b3104229c448583190a6a03544878145032e141a0f2c3b3196e0d9c75340e787b20f6c0f280e68a0f53a4a70850703c90776087890b196e31dc1d98319002607745388821098a20941b38c2518120cf47b882ad10da223445f88f316623d9c36180af00fb051403e83d1053e53a2361c3b306320e1c85c82d5053d077600984eb166620ec63b83b3104229c42628597109a1ee4087890b196e0c641b38d83121e309419e8f7110ca47dc0ee86511112480c37c92230cc21c04085838507160f34057886314d61e5436786c2907731dc1d9882114e213142cb861b002613ac0878cb706322ccc1b38d83184a0cf47b882ad106b14d48ad482589d6176a3f4ca7714722dfa2cbc597002613ac63b83b3063220842da815716562ccc1b3913c8b2f004c275810f121632dc63b83b306322ccc5108b29055e3de45388821249e368426285b9175a223444488f911e6228c1b3833d10321ffc650930889d71fa42758c7714e2165c35c8c2b14f91fd6156942f10691fa62cb80d1166d1ae62cb80d1166e165c63b817f027d167627e87248b2f13ac0688c770026167435c859716a11ae600980bf01e1167600980b501a218ba2cbcb8516d113ae2cb801301a213ac70b8cb707660c642ce80130c5f5024078459d962a030c2ce8d008bc3400c4c5459781a22cdc2758c77076605fc2f08a7110423d9c3958157165e165c3348a3f179a1a6437591048bc305fc59886e31092357c4088ffb06c22ca465b8c0903fa09ac1d98319067a3094275810f18ee356456d8a5f15862cbc35c8a711ef213149ed857d226211f458b44eb81a20474078801309d61b8c5988c770766034408e80f1104216d40bf801302ae44ac7b38a27165d13ae068811d01e2004c65b8c7707660e0440a887106c217845388c091ece1cac0fe90fd165d0ed61c2838b032e42820a0c58f148904fe0ab8d5881a3242c63b8b8307a61caca7482730282034433d810b076a100c48a831918ee) (ReplayFast.packedGroup 6 0x29ac2cc8a7b03da1044539823714ce069413a8a4e846f07b40fdd20d14bd07b601f812719fa0a1452b412b807a01042b285e30295049e4f080a914d6049c095817f0b32254453d92c3068a2e0c539873f14cd04ae531812714ae22bc0548a6b007a41548f48a4a824f22bc0548a6b0dba00ec01e940910f6293c525812709a6298a093ca4f13c24b0c5398a7b04ea356453385b523b500fe0548a6b218204ac531803f0afa162c5258a7b1b0e295a01fca7b015229ac0f68a73007e2544527403f909229fc0938a67015229ac36b803f0076094c5d988e303f603443c6866f002e2504ad041ed8f7204ac3ed88548257213c2c18a7314f606940958a4e834b02a44a88a6a8257049c13a8a66824f02a453586d10243199c09340a98152296c0d281210cb6194c537847514cd048601f803b2c06266c47481ed14ce04ac0d281210152338c52d41ed9336266465781ed14ae069409080a914b600ec01e906b062a292c52780db296907b647481a5024202a452d803f0076417c63986e30dd60d845398e01149d016601d803d038e01620d2ca77029602a452d81ed046e07b40548a5b0b12069452783770b4506961b881a4849b298c11bd2ab14bd0696090803f0076010440189d711ce265c12a81a5194a337c35882f514e629bc533876b0ea6434a0f6ca4b06da00fc01d803d00823c5c6b78a6713ae27644cb8caf034a329408b8a7314de036c33487532916295a0eec57b22c90486090814a834b00fc0209170832f1ff453b4121824229dc01f804106ce065c537947b1949065e020803f024229dc1b38f1714ce19a453d819713a2001c0ae4197824245aa0aecbbb14a504860548a5b007e00ec0908a670fb629fc0ae8a7319ba266c474825312ae293a0aec7db0242299c4278a7b0152296c01f803b0082337c4c9899b18ee23a46ac8253111e11bc52741218242052e3ed8a7e8243048452780a914b600fc0208363029629cc0ae8ca508ea29ba0aeca7b0d46264c63b81dc829700fc01d80410ee61ac45ef8e00824302a452d86a308a602d452f40a994be00f4020801314fe02a453b812114c6178c7904121815229dc01e804102423a5452b4121815229dc01f8041241a08dc53340a9802629fc05486a3016a04842c785cb029629cc53d89912266299a0a5c7df0169048635180b5002629fc054803f0082298c2f1812112be25744cb897b13ea3294537887b14963fa40e380170c4a16d44664121802629fc53185e3007a01042b240a98d4600fc01e8041024229dc0ae8a670ca6337c4c989991962233c0a58a5714be004c0548a7f2b32298c2f1856482bb04843748a768297155c142412b84a6293a090c6a30ff605ac52f40a18cda19ac1f5409d8db234f41718c7a80ef0a4c14581550296128c03a40578b823fba02ac057155e01dc54b80b500aa5024543407780aa2a1c02b8aaf12a2166402b8aaf00aa2a1c4a8809d1526103c55988291536065c03b8979079a03447978a8a813b01545438057155e027454d858312a1027602a8a8700ae2abc4a88ab300ae2abc2c5857d1506361c5474077813a028403b8f8b19b103ce3b6926e813f15ec095409b909a0694787879b076d01ee045807480af0d9c02b4079800e318203bc5e3081d016645a811880ab0154557837100aa2abc02bcab30ffe276c43c805880ab2acc04d80550b0e164c2cf859903da2a4c54780b51506055c706405582ba2aac0908a9f0dd201540fe8057137e21e44ef836100b30ef45d040579556027c05087cb0f921cac87e80a280ab05745558121153e1ba403b807900ae01ec02a80590136331c11f809f0142093447289b90f961f2439580a30ee62adc00980f2849b43741b08814824301dc03c805700f6015402c809b198e027c05082090e7e048464a41ed9536027405081970b2618ac009815682bb08fc1b183bd1742246c472815d03da2a9c1de83631742246c472826b03fa43720f6c3bd06c62e8448c8c7700ee01e403d805500b2026c1288b5d03bb35642da92c323b602d40ab409b80f601e403b805900aa015c04d8c8903da0c5c1b181dd155e2acc1de82511742093448d81fd133d09e621a854a824332c409041ed84f22abc0eec1ed03fa077213cc09b00ae016403b807900f601547028c8503da07f413c805700f6016403c805500ee322486e88e31962358c559427986c2282c1b78a8283db015c03d805900f2015403b809b191209e45578ab3050207b454f428186d608242108cd521b907b602b807b00b201e402a80770136322413c8aaf06d62acc0f68aab213a1cac13c8aaf06d63f3455941ed813e028439781ec84f32acc04d805700f6016403c805500ee32241268251877a0d8c9b18ba0849b01ec03c807700b201543958b5d0cce45da0cbca9b156e437cb1285e3111e2a4a04dcab3013e01ec03c807700b20154050805701362aac0cb8c850e7e1f2c559809b1556015c02c807700f201ec02a8197190a1cfc12641ed8cc61ffa0cbc1ed032e19bc34d8025152d026e0f6809b21362a7a04dcab3032e17dc10f809b077a239c48e83631741026e104809f01360942126d269137107b611f89cd03fa2acc0cb866f013e026c04e83bd06c607742038aaf12362464472890109d6093419d8a8b043e0c5c3638bbd0d9208d478e91b883cb1d4c20141dd86d6)) (q (ReplayFast.packedGroup 6 0x2ca43fd83ed0dc621c459a8ffb15860c645c6840d9dee2c121f6d067062a2b6c5988b2d02fe058c597865b101a0f347a482c30819058e0bf866902c6132418a886b1fc20fb42af8477107a06cc0d78f730dd21f421f6cd8b185a0fb20b1c6690da2058c760455f9082157c39041638bc2058a394cf4906890fb67f0883f07da210a279c7530dce1c8427987e28e4f025404881d08e033edc0cb445fa2123b6c61186d90f2e117a27ac92d03490fb61f687a50599011e1928046891b1104246849109ea36349d64663927604121f6d5d707d90e6e09389a90ea101ce039839a8c2310ec0d6419383a2064c00c45d98ce2325a27cc9230349139e07480130bb10d3e0a7834f0205135e03784490576135a0f4c66703d10fa622383ae859b0fa427c42a19a32184c9738018848b1b948a140038006196c3b99503105a27d44f98e1f11261aa427382628007347c6f19521059a31040cf819711b605744a181a50ee6098c23c800313ce27a470f8ca31d3a36c43ff87c503be09141134003903e20740b982a1096e045c0018496859b196c3b982cd13ee4cc491582d50cc63b1a166c7731d3a265c3e282cd1b61013e333804e811b1dac86180a30119060e191818300311356260843889430aac21cc17304810d765bd86b7248901c61ae80711bba12b433a91b127c60a2ca8582c525ad0d76038802302b207c6048832303070f84147413582162072038c15900e24dd40d6812f87c249c2038c071035a06d40d98395026a46c2038c1ad0126376c0da8395236212c40388159074a1a540f881592906152c2a981b3036a384c097835c811b02345af414d96d636845a640cb87c2032c21c413582b20e7c93884a51dce053403a40cb826a032c5d2838f05164f8a09ac43b0cd6008c0c183e102b204d42509374826b391426a81348943008c04893e3052e154c81192d68307056404883110c224f8c9ba91b1036a1b0c2a98439094212b403a829703064b5a21cc31108721a52361c43b0872520a308c1590c2210ec0d684392a9e49c2308c31102b20f8493887f71c8a1bac09ac1350d3e0b1430846c18cd619b43b2467f8e7a1cec08245db8bb657f2331d649136d19369278e79020918be7b18b0a8c57076c0824621831a04120f9c1f30185015602a87e88c3301543fa45dd80aa480a053c05524c100ee01d8055014d0bce02a82f28b470154483459f80760154978458b80aa00ec2ee406980aa00ec0344559807601542ac458980aa00ec4e1458380aa00ec3e1456d80aa00ec4f8456580aa00ec4e5450b80aa00ec521450780aa00ec2b6447b8076015423d428980aa0a22215c055007610aa275c055007644ba269c05500761eea00ec05500760072267c0550076133a006c03b00aa0032251c03b00aa4a6205ec055007602f224ec055093904de02a8136858f00ec163417980aa05e204bc055012d121601d864c88eb00ec02a88c088cb00ec802445380aa4182026c0550099111602a803b090910fe01d80551c61060601d8055030110a602a932e8843015401d937c881f00ec02a8f6e880700ec02a957887d700ec6e943db80aa00ec43443d980760154ab243c980aa00ecb1043b780aa00ec6a743b580aa00ec6a5438d80aa00ec8cd438b80764b2a1b9c03b00aa4c521a8c05500764a92171c03b25150b7e01d8a1a855f015455042a380aa34ca142c05524810a0601d910084d700ec831425580aa41d2129c0550076406a128c05500761ca2126c03b00aa0e32120c05522b508de01d8055085107ee01d91f483df00ec02a916e802300ec00841ed8076217a0f5c03b10c5076e01d885c834b00ec02a8b7c832f00ec02a8894831b015401d889082bb00ec02a886e829700ec02a888a810700ec02a808282570154436412780aa2232030c05500c1046602a8888822f01545d6410580aa2212071c0550076221a054c5050c3101f60f781eb03b60f2202cc59b2675011e1ad804706ad01063c78fe1031a285a01fc6e10cde038a01ec6710ce6041201dc14b007a296c01d8a63015229ac03e8a5e807700fc53b803b149e0dc402080591495010601e8a5b0152463201ec03f14ee00ec5278371007a298c750812a807b00fc53b803b149e0dc401e81fb024d00f601f8a770ffe275c473922e807702a4535803b05321dac01f8a7706ce199c40089cf187a3a6c0ae403b94ce02a453582330dc2057c0d2845b08ae010401d8a4b06ee10fca8486731f7900ee01f8a77024e00ec01e837300b2298c400858d13b232bc08b911f14bd01060cb8a5b015229ac0af803f14ee049c01d803d00820fcc1b08377149601646b78a63139e276452f858d19fa32bc2e58565022e04642ef80cd0372237c32341a5815229ac3708233007e29dc3648dc70d9619bc338876b14de06944ff8733079a0ddc4178bef1495069601f8a77024e02a453580452a12184c5258a7306e601648f28a63084e359c52f4197815229ac3708233024e308c22e81a51825049e01f8a7714ae065c5258373100227646578126834b371c2224197832e06945278a57015229ac4e78cfd01f60a120cbc03f032d069652b803f14ee090401f8a7706e200fc53b87ff14ae27444ec8c77195e049c5258a7b22fa0932093c03b007a42da07dc6e108ba162407d403f834a298c0938cfd007e04ac52d41a58152) (ReplayFast.packedGroup 6 0x4c42a80c303ce02c402387cf10f6019c0388613177600c4029899d1016013a033c1e700e201ac9d085b309fe088a023c1e71776006c009885500e21ecc023880710121f5c03386d70aa226746d78a94808f006c00988550186079c05887b30062177c43d8053008e202c3d7806f0f8e013ca5282bb02b6088a027c48d009d011e0f3887b0036004c42a80c301621ecc5dd8815032607d402341938646177c0c986b70b5a16cc9ba85b50a8e108c9388103079a0d543658d59189627820c9c32300d6056c33892ee816301c42ef8d2b0f2636143ab828b1fbe0236392815b0956009631d80188037006c60d8024809f526c0858bb2804b009400a8013102d0096989863f004900c656e860315b1009606180250df2028c2a2801701624c12012c5df01d200c40128ec11fcd009601880e9009e180c4da8545002e02c400d801301860094a4d83d3075a20441b093cf09922b041388ad8806303a402786030a8a18fc7f380310285013e0c98545002e02c44148fe7260a41ec0468025804a22a4324804e811b15140588017260a1dac83d866f00361b1c5368a7113c224241e983ad0ff602344148fe70bbe43141c3408d927e2e6c50f808c870f22c41c34031804a00c22a2c0b10036177c00a801303ce030ca09880f0c3e03a46958d850e22151495c949b13225974a4c461f802a004c06181e7101e20441b094130ede193c301914b038e0de456c83030c3d193e00a80130186504c3b7881106f23672074cb3d0c062c7a058c01b0bbe1cac0748b3f0e5e1cfc59e8b390cd21a6c34c80b10c9319a401885df0c9103a6395801b0bbe26d4397873f0c062c7c58d80e90cd21a6c34c80310c933f9c41f91910f4a28ca301c5e3032718fc06140e98bbe2c7c58d80b18c063f9c421883f07ce1e940c9401b8bbe03a431f8fe70186178c37789b500361cac397873f163e526c36880b10c07199465c401b9fce177c00d86dd0161006e4da80c30bc6006cb2e8b1d02861dcc301401b9fce26d406185e30036180c4b7913e8c0726d406185e30dd6180a074c6490dde2cfc327863f1fce33d407481e68c9f1b7c36889548c93177c00b863f1fce02c436f81f68c7f004c00a46159db61174304864880231fc418d831d0d120044a5f40a188820284a45426f86d609ba28bc6f30a3a1242289c3772a120d6a22dc12711f50aee22d8517091d09be1048c5e84570ef41a1925b019a1a24213943a80fb1a7c03e8216827301441bb851300ea070421a826d0456542409c426d84da0aec1374513887a144c24841a99fc6096c0e881a9027517868a081d08b1320044e88c771cf235ec2c48b828b170efc5df8f8487db20044e78c3d1392274463b8e790a4a32446518d7b099e2e0c1ea8588813b1b643ca809d286103be8278015966a03bc56d80d31656162c0778adb01a62cac59a83ed01de2b6c0698b2b166a0764424817f16521e3c420801507c6005a00ac36304120054615917a83b3076459492c3166a03bc56d80d31656162e13a8b3089931cfc181936483b3186c0778511166a034c59580ef15b607641f6c2ed176507661f68b35077a030c0698b2b16620764582861b01de2b6c51083230b26254c377837b28162b0c31881c7084e11dc58b8fe71c9e16f4264850b97722cb2264c3bd06c6082432792c70a1511de2c983231f56039c38b91b708b20d24083861501220f8426443ed81de2b6c0698b2b04ea2cd20f4c7790349076630d853101de2b6c0698b2b14422cd40ab858a81df076407781570b3207a40ec80ef02ae05fc0618b3501a62cac4c88efd166107a64a88b2c83b30de40ec40ef81de502458241d98ff63bdc71640ef81de375456140ef966a036c76f8d750a7a2c5c3f98f2d06c20ef499340d382c6030c0bf8b29166a076458b88ab1586034c58281572b45034e0b180c302fe22ac06988490afa047407741d983d22c1422081e9160a034c0b180c310922cc40bf8b29166a0fb436888a91a6e21ec39581fd15862e0c1b281c713ce27b448088791812076464f80170e622b6a1f6c1e9160a155c3fd8ef70dd22794a05848c83d3058c0618b3502fe2ca42dc8d5913ce3aac73588ab158504fe63b813e82c722ac0b180d31052014c0f483ed081b213c1a286e90b26110424684910c7e4b321f6c0d3105207a442783ed02c60d121f6d05b0e5607a40b18adb01a6213c5988b35170627b443c91e1047a005a0f4c1631052034c42a86e307da10343338a3f03d110361f680d3105221543718ac31652071c0b18adb06de2cd459683bd03ee005c19186bd165e24841e6840d0cda11dc8a189cd1c6d11de335866d0ec61a4c389808b0aa6018c1cf440d82c620a459681f7002e2cd435e8b2f165210343958b8313ce278470f8c3d17a6259c58b440d81a620a4a45885487db2b0c5948b351b0e2c120b1cdd515862cd41bc94091a6a2c146c38b2881a72cd418a80d302c61ca215bc2050209058e3718ffb1586058c9618b2882c71b8c40787fb1b0e1032069c16301a6362c1f6801682c7034c4218cd10599034e069891306c2199c36890030bc205fc18a8ffb1586210438f8477162e096c79182b72092005c2138a3f06320ea493e8b0481a72cb40b18b2f062a2b6c1f6801701a62cc42afd3451669034e1f188410a0a3d0406981b3099306bc7b943ed82fe))) (q (q (ReplayFast.packedGroup 6 0x44ca059d20d00262d6c2208ac90fee19a4336866b0e2603040a085930af6151c5ab911b228235bc0e889d101962bdc0598b5882832d4c90684411592152c3d78b590b6a17440a08b5509ce3a446f38b5682834834009876322860b0410a82b50eca068a092c16b1659047610a9142810b16f404240d3932627cc4b340a981a602a45a381250b1e05fc0618be110264b0c5aa40a9a586049408e817f01860504063801702c602a40bf8125018605040638017023a0c8c7d58d85032631a400a40a99b0a0c8c7d5817f01860ef42c785df032618ec0dd854f0a96233438982b1087a0f341f0807519f60064054828b0e5616720ddc5b50baa172c6ac927109b627820c9c15b0029058e0bf80c3018e005c2c785ff1b0a0c8c2ad83491f56006444d87170c76469494487dd05c10506092858f17c1047606981250b1e04740a0884f0de2203a0a0c37d02fe07ca08ec11d02fe030c069810b1706279c77292c310fa264475f411d81a6042c5c189e7168e3ae4069837d0029034e092858f023a034a09dc1bb07ae2482069c125028205fc06180c7002e034c2c785cb2b321b0c895831102b50496004891481d70c0449940b5839603f409d40098a6200240bf8599016a29145f08344816b002496180090a6202d40928014816b00240bf8599016a0ef400b8375129e00240bf80c301d6254475240eb801205fc06180e9863206041b2802f24fa287205dd297075502d6298814a8147051445d81a48013028c00485310c7e0d1442a8314814700540048013018614c407540098a621bbc05185871c4a502c00a8009016a295422e8c0681470054298801b0026079c06180170d72579a008c0bb014625cc0748ad11baa18fc5b78011000a058a074c63f1686004407481d88297079c00a40bb8022005431f8b6f017603ae0f3860f016a099c075412182960722051c63f02420046051801125862d0a046c323119a01c47d5871927c61e4c8db8f8105160232008c253164a00445ac80bb0afa186c31f80a308de064c02982fb16de1bbc638825f06a20aec0de8b6102ce39845db41bd864615f4377846f00a611dc3188fab119a46dc2a4810703790aee30d863f08de064c17d8993133232c44be82ba86a302ec5a7857d0c3618fc237965300222d640c985df166a4914600834923ae111c38c91b7149a059c2a88993084e316a129c5930c7e2dbc2f1861b01762d3c0088b590ca6028c3dc819315a228f417d846f15d20da41b7825306aa25ec4bb88e51c3e30f41a892b317a633644e4882d0d4e2d840d28d6911da569461e838106463f047d580ab04fe225c15143558326186c31f846f05f62dbc2f182bb8c5214240c9805300222d6405180bb169e4a0c21396531861094e2f18985131a30f44be89c904a500464b18ae901461b5c0c9823f00a600442be905f0faa31d2008c63f16de028c0c9841116860bec3dc94a1002226144c68c3d12fa153430b82538c5246ac0bd4011947a02ec5a7819315a2028c2088b43047e014c31f8b6f05f60d94b2994a1164a164c2988011057630f44708aff06461ee4416861706aa017c02e825317722d821aac617105a15340bd862912f6240455c833b07760464129892f08a63c9a0bdc97102f50aee4bb88fd0c5246ac55c833b067e14241dd80cf25060414213838b0d1100463dc87f10fe613ec15d86890d0e109c26192830022142438d90e8857726144c68c3d192225f42a68629235605ee0c689348297052c46540a3857605ec05142bb8576163c4a880a2857718fc051885514d9028e31f80a303b109c628780611291028e31f8271014621547d740a384e22d0c31f80bb169e2d9c57496532a9a028c191807116b218fc0c98ad10a6202ec5a78b6f147a36144668bbb27c619d4145815b0eca18ec1d38019207e320448d8445164909c631f80bb123e502467b863f2812172c466954c8327375405d863f06f6403c0c9801504e2215448f83990e5624f2138c6ef10f5097e31f954d109e5392111c1b5010d064e43d86d702f702ec31f8b6f0c1e5974051416395fe079c0ec40e98c7e2dbc0748b12824302d40ec40bb8c7e1ba405d90670b0e048442a816308824eb42a8944d0cd619b41838c0082c718fc05d9067024221545b7812502c5048605d86e918ce05ec59a80098dd20484004417b8c7e02ec2c386e918ce22ac17d8e2528162d0c5b788d1088244cc79b91b3217616d4a9383490a12148a05dc0bb11a205ec1bc863f11562b445928b13068a4b0c5a194a11bf607dc0ab81e715fd05ee31f80bb11562b445928b6f144634d45898b43294237ec0ab80e983ce56ec00b40bb8dd218fc05d8d350b320de4a05840d101d02ee074863f29422d0c4558ad1164a1ba43df940b091a02d458980bb1bf503a62c9885a817716d48ed81568147028c67b40b181220f9c14740678cd6106c34c404f91da069200dc01b0029007e0bd801e8063035406e862a8037006c00980c30062001400b401b8026030c018801707a6006c42a86f128120024313823312ca013c9d380bb0d91013e07480130186013ca4c866712c9013e00980c30c86011e00389f28063004c061801b10aa177c0f38071016203a41918bbb008e1f3c309887b00ce00c437e837904be07d41ac84ff079a16cc2d58c4b02b616d44f0866b132a526a018c5df0036) (ReplayFast.packedGroup 6 0x31e407740f3851a2cdc10d801516662cc41cc8131081a2cb459a83491002274463b889304a62bc419180f30836097c59540f3966a0d2400a8b330c362884597872f01e6098c26f922088370a443348bb0881b0a3459b821b026208ec8058349002a2ccc5988b2b0ffe274463b8b8516690b9e10d813125410a3600a8b3306921ffc59885df139e30f47f48de3105a2bc459787730646142a095c7e50c721f9a00fcb350692005459985fd166e17ec05c83990bbe1ffc65a840d13a20f5c4568c771ab22e0c2da82e70ad6007c148828d165e042c0838373225604aa00fc323046a007c1d242e78bfa2cdc00a8b33166a0d243ff89d118ee2e0c39583990172177c20688ad064617ec098945b06be0d641bf821f04760b9c2c28b2d046a15cc7178f9d0dee2cba1ffc5210dca1faa1ccc3ff0731103600a8c3f16650ffe1ef832487330f3410d85df069200545998c3f166d04c63b5861b002a2ccc5108399166e17f410d8b170f3a1eac3d38b31165a2cbc59a83490e5e04c43ff43ab8ed6177c65a43998ed6177c00a8b33069232d21c7c52d121d0e1e29086e50fc50e16417837985aa0de203dc1b9197101de148828b00ee006424f84a900f50de6383870b0cc212dc2748663092d0da63a4811686ab05b412043518ca6215c2b24349802a0d9c59942d7802a346c5994199834210e2057c6ed1e6d028e1d4831912362464480890b067a0e148cb82d7033202bc0b280a2862b00545998367062a1ffa1a2c8f706090c9600a8b3306ce1ffc578831593a2001c59a42e1966a34b42cb89d0858700545998b2b0cae1a243438b170b1a1654561836d100627444e78cb719fa43a42ef8fe705da0b0c598873f16690b0e00a8b330f1e2f946c18af085832c1492780151666288492d8343067636844108f85290a03343f9831b165e16d42628b310482041430d81db0d120b042058b170aba177c4d68fe685831a24213857b0aa90aee00a8b33158635bc4e88c77189a07f41de8b8313fa1cac3728aa8856b273c67e89d7132e30642258499113109de00a90e484cf17041b38c111002130c6bb425f8e7e0ef400a92e11665094e00980151666001c69142179002273c64889dd0c41083e194847083e72c4c6bd8b1083cf199c0f3815f0ff107be2ef8fe727c616920f3c6d30cce110470283252091075630981d482131b4c333845d0212041c21b87d30849076633686cc837b1e343f341bb8a96153c21e871300e906e630884e48347194c66f82db0e0102862ca80a08327130c2ee41918b82045a088c0151666044458285c30b82288440d87470326068c08b8b2d11b21ffc4ed887903221ffc4ed887913ae265c4e88cb70676496c18d8867044e1aaa0d1cb050e7e2cac3978b2f0cd20054599811115b645ec36a80151666288413b8cdb162e1e7c1f68b3683272c142e18a210b821d1c08c88d30e7e005459981110c32083418d94c90a6a2dda0c8c7bd0ab205ae1ff8191080d055e095818d0592276c43c89cf187a274463b873d14421cbc598881b02ae16d423d8b37109a086c0b18401059e101a0b1c1b90c1904ae58285c3144219fa064c5810191049633381e50f1a1a72088c3710ffe0c0c4ed8879266e0dc418187ff13b621e40a289d71d3a04ac4738029139e33f48bd81570b6a049490090391be6045c284881b128e101c0dc816b196a044459b850f09c247b40b18b1682d7251c271850e82230dc418187ff13b621e44eb8e9d028a04946f9881b080e064409588e70052480408b88c922f607240dc81052072273c67e8cb5166e05ac1618b030aba15842708111031a0b64700416b8a12055c2da81638bfa1604323414587825842092c3710ffe275c74e812b0606239c01489db10f204940c883bd080d04ae3a28606805300a40168256824b0b741e683710ffe274463b8125031a46640824125960a055c27887750ef213bc3b88b2d166e34145978f470bfa2c5a064c45d0db2371c35681070ae501ce03980c916ad01ce0928b4716b213141b187ff13b621e44e78cfd13a232dc65882090b6a28b41de874b0676496c1a187f306360c7434480cd02e2128c213842b02322c2c2aa88a303d6037c20580730af62cec58e8fa113aa157417b81ee81930d8c5a385b5145a02cc59d8b590b7a16fc00a801316b6032447e8cb71202242448c89e71706493c395810b02560e3c46691b7117e2bdcaff80ab232e42b40a240c981922d640598015041e2c2c11f8e11011a042c092d0d7168d03265a38b5504ea2d62059c0a9002101ce2c68073168e08241b687ff13a201f66588c77196e08aa039c7fb088203245ac80b30b6a064c6b789d118ee04940b586ed0dca01cc5aa8e9116a619a403e412596b227440038af718ee16d40648ce9228620841d38125042a058a092c66d0fee273410b86c100e502ce3fd8125088203240868ce90aa602cc59641418dca11042c685210196124410a80528193110406487630ebe0504336866b0e26154c0b1d3e3165903263fd844102c62b246b789d1139e31dc61e8b59165a004c064898916b616d44de911a82c7058c0c9d20d1659058e2ca87fb08822d648c181250e5616d426c91a300a22fa457041418e5611043b1875f0282165453c41418dca2d64564836d01963e14596870d27c6054cac880710f161782065c58d0baa)) (q (ReplayFast.packedGroup 6 0x4eac7ce812a80ff007c5948015166603cc59780ef13a231dc7bc8a211ab216f4595924f00c2250c09388fb023224bc082836728fa2cc45c185b513b621e465b8cb10162194c03f8adb26121bcc56185950456080c3418155162e04a42364155890a0ad45c9813f863a07aa03fcb2b0a6200545998367041230c411584310af60b0a025c0ef003e2ca400a8b3313a231dc6ac85bd14423de45c1873d024e23ec0bc88a30cfe244407983bd166e012c596964513b621e44ec897d13ae265c65b853106ce0c5409f833b06860c7406f81c71f4236d492983dd00fe067c1f5413f93a231dc5c1964516621cac1de813f165603cc0fe8244827f086c6d040f3802a2ccc00f80f2827b04c42f381a4826327444e78c77187a038c416412b9e7206b41cf839d02aa0a4454c41258d561ac432e844e8247165409541118a1a47f205dc2dd06f102c633b802308c60c92025c015166a0d245998e1b0096177c05d8b17002a2ccc00f8b35077a02c457883e306460d2440089cf19fa274465b8c77165228842df85bd022203b40d98561282a1fcc296852b10822e0c702833b09d62164176862715b5044602585df01762c5c00a8b33022214c459a83bd01622bc41f18323069220044e78cfd13a232dc63b8cb106be08cc56d8e051656082470391550581044600a801f166a2ccc079c349100204fc4e840b1802a2ccc00f82e080970c94319832307c62f947a387a90032012c1af81ab294a02c2025c01516660c8c5f286330f5200643ca8b3107c63d1c597876b043e08cc11c86bb15b60a3c34a81ab06b20d8440289d71d3a239c6f9804b0e5a2caa025d0391c0214240258242813b066c0cf90ae81372cd400a8b330692386a00fc01516660d9c00f8b3480831f0406e868309a5007e1de8015166620044e88c771042007c04e85310222207a00fc01516660274298801f16622cd41a480f3166e213404d804115e22cbc1d68123162e065407789d113ae273c4ed8f8518ee265c67e88791ab2049420083cd07a221140ab8795165a196c60c412596622cd407789d118ee03cc59b8d59109a16d400f816282472cd459880f3166e026c57883ad109a0d2400a8b33003e3f545618d6f13a2276c63b88791ab216d409183cd059a100428c85c682472cc40798b37109a007c42140f3802a2ccc59a83490ffe2744598809d196e048c0798b2b003e1d6456182bb0e11048e0918b2f166a02745108b1701de27444e78c77187a27144e48d6508f5048e1a480151666356c59880f31656048c59686f9166a0d2400a809d0c362ccc5108e791ab22e0c2e085dd17060aa41de87ff13a2275c4e789db196e265c61e887910ca382c0b588570b11048e3a986690f1a1b3c31383af024a147c1c940f3966a0ef41a480151666027451088011af63e144e885c30b821d2c6588cb7020a47dc504826b17260c742518dcf1a5103166eb82cb0a7e1304216810503d60c74846409d813a2cb430d80f302462cac3298131018a2cd2098c01516662cac5968b31003e2cd41a4873f05ae26445e18e9d132e58f459b871d04a62bc45f2876b12524d7ca46818b1efe1c02095c2790375048e04e8b2d002a2ccc0798b31160a048c395812b0eb60b1415c8b35165e000c59b8253150a2bc2095c0cb1609048e0658441165a163400a8b33023a2b6c1b8812302561a7c3fb866d0cd6126c18383e925dd04ae2c68015166607f48b28d2d166a03344e883bd0ecd048e08e8adb08824ae42af8b2e823b1bb408e40f3813a2cb458280f316561b942208c65165e196c290858d090e111c00f8349002a2ccc3ff89d7132e1aa4556876b166e21341ff8387057e0862079c01f160a2cd41a4801516661ee404e8b2d0b1a186c51086530ffe27444eb89cf13b631dc4cb8c3d10f203cc40f8d790e961d242da824125523b2c0b68145109a0b3c59b885707ae020c47d8db500fb082403e40f3877a2cd2062c01516660d243ff89d118ee32c433d8a21165e04d46b18da10342128204ecb05002a2ccc0f380c5166a0d2404e862705da3f3204ec0c5160a2cd41a486d90b1a148435f801503ce2cac30d8b33013a1ffc59b89d1196231dc92780f30f1a19bc091872b0b91048e00a8b3306921ffc4e88c7714e2118c57840f3802a2ccc5958a21165e048c09a8da109aa3ed2062cb05002a2ccc59881e716562cd41a4947c813b1484426809c803f005459983491002177c098801f01e6097c59b8b3502562cb41318b2b0db2148400a813d162e0e644e889cf18ee30f49278fe9139215345788323051a2c142c686bf05ce140406280191e460d7c1ac89ff035e0d3c1f4c0e106fd0b9e59586d9002a2ccc8408fcf165e048c847428d869200545998b171442065473c821684c70d2400a8b33162e079c58283e91a0904ae079825f166e007c09e8b17073204c42ef80ef139e30f47f489c91e7a33cc578854d165e0c8c131823f1e320a3459586e50ea604aa146c5df166a097c59b801f01de273c61e8cf3162e27242a68263031a274465b8c7719620d2451093190c9a2c142c682090455098e0ae896b010623ec56d80f3166a0d2400a8b3304be2cdc3dc801f162e177c30d8a21077a0fb4582858d04c62cac07780af139e2cbc61e8f3c84c71ffc6bc89d113b631dc98c8879249e1714182814484bf03cc42682e68437) (q (ReplayFast.packedGroup 6 0x46d411541cf8dce073a018c02b00610d260f3848c8293053c2894059829e052201dc059090d0006000803a814b19bc0524347805e10aa194c02d09d50c9e01784a2864b00bc2324235805a1862114c32304690246048822880431e5c01043158b2a14ba189c6d313810bb63cb860a84871b4c12142e98de6120a0e1c66d038509b683781aa82bf344413140b580a2166c05a823300a2057a11dc0510dc209b2111d3dd044608ea173c5ab00290b862d7801482bf057c37083f304da0ba41c142dd96f6005216bc5b300290b3e774801484db08cc0af848904da4c3c79242698db608cca3a8cdb0fee09a2162c367045508ee080837706b504ae3fb8673047619c409542c38cd619b4083417d96ce05f411542c1849e1f8a095c10706bd0026004812a857f00248a742bd80120fa20f9c00903e50aee00485da829b00240a642b9801212ba02ac00900a90ade00491be850f002414342b58012179201ac0090069081e0048206854b00241a3429d80123bca149c00921550a460049570851b0024a7b427f8012554a04cc009013103de00480f684f30024573427780122d02131c0091471097e0048b5e84a700245b2424f8012214a115c00916d508760048b22841f0024588415b80122b3a0a5c00916ad04a60048b4c81a3002410e8b4116d62c442dc8013013604a42ef801501a21dac3c982871c060f341de8d9081a300245a08b6b1622087409480150bbe08ac4f38eab01a200245b58afd00262d040fb8e6b11ba2b3a068c15b0e22052c0688b9b041e31ac0d6839e82b719dc0b68e1d05260ca44e3815319e20e8a068c71102962e6c1078c6b035a03420a5c1530296056a068cc8116ea31ac0688018845700245a08b6b22fa2c42094c009162216e4009809b0df21ee484a81ab0456185c41688310a9a0f34191824f0106086c0d288f313661e24094805f096609fc12983a71ffa0052129c0090b7228e44108e4f13ce27844f581c71d5625f456784bb27ba14ec5738897050104a6004909503560c8c41883cd03f228e408283bf1042393c4f389eb038e0fdc472897d159e04049ee835f15ce087c094424f9ca24332115c009162216e46f8421d80122d045b58b110026026c59185db077a086210dc6170a9a063210cc5250b72208472789e713c2071c0df8eab12ba30f4648853d0ac245542a6809683f30f040e28e4e83eb00245b58aff169e404c57441c18de60c4a0d8c6f300a2166c99241a986ee1bcc02881a8831f0024b28417f80122dac5af93f5169901de39180770e41052e33a8fdf0b41050e004818e81a306d40d885b31f76040a061c367013502ce0048b6b164a52845cb40a985220f7c881404396860bec4d3401b8b2a123200bcaff1af606aa008c37f0013004c00480a912ae004c0048043002e030c008801b008f011c7f440a980861442004cfcb002200240548043002e2b5c0bf80c301a224648f092c3161d02a60598011082202a2059c143029602cc00a868f0b1e48f42e5837d234a303c01f414b88a2050e0bf804306e9013e027827a81a7004c04d408d8ba60052009c013002901c693f801480d7056c00a40438646052c00a801300e2030c0218fab119a27bc8db8cb90b964f8c046815b0516215467a92710c760e8c80783cd00320e9c49c8c81206a050a021c21928160dec00a832302961fe42c987af00de1f1c021866d0cce4594374815b109612341ef835c8087052c00a85930f5e01bc10c837b0382384c2a8804304361bbc62e4043802a0044009821902960dec2c987af00de070470983cf06461fe42a785b5026a27a44d18551084e07e40fa94a503ae042c14d8651018601c41c083a5072a0d7c1ce806b0ade0e9c15e938301a6111c55880430ed60b2473185e90bce0694476827b0e0e2d4c77a8b488437005400880130432052c1bd85930f5e01bc0e08e13079e153c2da813513c230f4a0580c3079a32341a68fe30ae2006c41841c184320dec0a58593002a1ebc03787c728160c8c3fc80710cf2056c36e927107be0d340218103228215240e04219802a052c00989e50b262054377876108e6254a107c187079507fe33b821d041d034e686810b16722cf459d82a501a5077e0ff81ec837706fc1eb8400835f00ac01683428357005c57e409b81862db2025c3671805007e1048d2504de0cec0b78288802b026c00a8b3306ce2cd40d78b2f03562caca3e8b31062a2bc40258829003e214c5948a210b7e16f413b89d1139e328c63b8c3d071a2e0c927861707aa1cac08283c9031a32d43c2876b165a06ce33786270066271c18786d90fc906be59a80151666012c00f8b29144204f61de83671af620047c285bf0b7a273c651873d187a0e3408b861707aa04f20d5c669062a2eec57841958ea619a4a45416d8cee364a0b1c2a3063a0e3a0abc4c308a505566d8800f844e077c0078d8e825708fc1bf91731b6104a61ea86170c4a43341fc818d056e093a079c32317762ee433986710d2a041c851835e81df0f4c17183fd1176045c14e838881630f4c613928d1fd101fe3f786811a51012e0258b3480f70ab44e88cb7139e4234082839b0ca6080c13588c280972cdc02580f3165e0ef400a8b33062a2bc41b380ef13a231dc65b8b830e5601ec595947d16621e3c03f8b2d0cde1b6430583270066029436283e708ae) (ReplayFast.packedGroup 6 0x91c28c872b054a092c04a87970cce1b3c14c87e709ae0c3a125c005071e098c12f824709ba004c04d822b0e7a1cec0a5820f01da3aac2da82bf000a186c115809b04c60ef415a8d9107aa0f5c14183da81db279c4fa80ec848f034c123824b0456087410785b5000a08dc6ac825f045609942f585ed105214944f389e11d560a5c0d582870df6596a14bc26306460a74938815900320b24141c18d238e19fa132c22b105242540d58323053a49c40ac801905060c2411483a7056a1dac70482be84970a9400282370b6a186c12585810ab5092e009809b0456155c12f8019059209140a582bf0cb60a1c191829d05060e741d38e631b2220841eb89e707b6387c9a042458cce0912123c38f0009091636782a0846f0e4c1ca8074846313fc17042258a3214143f1421182b20eb41ee41cf883e474a0c1c5df07b9022e0a782bd2a450016069808b082204a40028149847a06aa0a3c2d707ba132c132413b835a0064810862d046d02862ef83bf0c46184c28482c0800b0014215872b082204a4050808b0daa199c10782770276184c07f869904664b4c20c814f008a05241af815b079a3c7487881aa8277199c01b41278daa199c3cc823106161b2c3f384670d31022e050820f1052022c208812904ee097c131872b057e051c0c1822b049e0c5439e873b0b721b9c09382c906161fb40e78509074e398c41085e713d606fc749412784ee083c41482bf04be052c09381290456089437385b9049e1edc186829704220e9c6c883cd06464f7409d815a844b04a437380fe84230ef46c883cd1731073e37387ed0f6e1f9417882eb07420e740a987f71a8a073a0c1c0a1057e20a4107827702eb08ac2dc8286828f052c050820f04be022c2088129000a06ac093832317760c4433582c300d6051c1ee838305ba0a74a3041479f3e0c8c5dd831102ea2dd40c182dd08b21c0a093c21d05763efa08dc65b1b624acc112800e81ff19b4788404f85aa013a055c66b08761a62050c22b082204a4045827704be098c39583150e5e1cf439d80ab0b6a206c2df812711f6028489c836504ee071c12f833d120623f44828cb7132e30f465789190236461c7d08db5080e091c0d583cd1b620ffc07f814a814304a4050815a8157097c39d873d062a10440948531011609dc131872b028e0ef46ac89e713c2240461e824504f21b9c125814b0cce2ad484e81cf0d3207f4108816108760d0405591cd0231092e07b8f3c848b35644f08c3d06c618f407b81fd1e7a42740a5414784be1cec39e808b04ee04ee0e38263077a0d947278481264e17a42f383d501ae1882045c4110252091404582790026026c13b814702b6071c3f8825f04c607dc18d831d0356108c21e85b50496052c1b7813b0bbe095612a83dc86df0ef4115424b8116004c0fb81ab082208f4094413b86de1df479e8921027627d44f989fb07aa22cc480889310f22efc203824b01ae046408281eb11d6063413d84950e1d092e08d824b068510f612f8277028e056c009809b0116108c13c8411025210f4115836f038e1cbc1de841d1ab212044f083d7187a05ea21ec1f7035600440ad8277038e026c13b823d057e333415d843d1775108e39d822a848b051c0ad820f04ee361c115408b828e056c13b822b0116361c10740ed87b2190a045c411025208ac18a8423002608fc04d8277028e056c0e387f3062e097c39583bd06360c741b282450422085404583cb00ea2ad40a58921079a05d41cf408b8e761cf4397827702b6071c13181610cfe049c0ed88fb081236d4389808b1236040c4ae80ed020e087415d8560888b01ac081443d858626720a3c147041e1044094872b014210ae18a822a88470c640d54147828e08aa11bc06b0749051e009809b08461fcc208827704be098c18a873d0e7616e4215838106360c746ac89e713c227ac7558c3d12fa16ec30b8147219a0f5411b442b813604a4143876b233e0afa211c4230455109661e8c910435108e15d821d04ee0ef410c80d284ab46942a9843b062201aa0bac4d100d5051e1318643105e185c64c84230856052c3c181bf020a22ec12a842501ba0eec0a38175123110ae41787830c2e32640d2442584c620bc64c84230ed61e0c0df810504d255fa211c61706e620ba208c67b0549103633995a087ff0c8c13b825f043a2f4c0a58bbb0ce619c4035828f0e4e0f7207fcbbb01e619cc0958671070603fa0dfc1c5037e1882134c36106c609a413c43fd96422c7c3978b24862b097c397825284db2c941158d051625050632d93530efd032e06583150ec60282065c14101961d7c12241d586da09b40038ad0810f021c0ea43f98ce608e43ec43f78ffa274462684e325fa0f6a1f9c7c5097e1f221f6c23112c10fae1cc875887d302e43ac43e7871e152a1f1c38f05cd07e62df81f8815b1fc405643718f220dc203bc16d00ed000e397800280df01bc76240158b6200521eec5ad00290f462538014879f174400a415382a600520acc15900290efe3048014875b17e400a439b8bea00521ccc5f300290e562e780148727173400a438f8b9600521c4c4ab00290e0e302801486ff12b400a437d894a0052026c1af093900a6014804c81d30ea4074437ba4ca160a1bcc02f09a50dd630a904c86e319a427941398b2a04e21aec36513610d3e1b38742869b))))) (q (q (q (ReplayFast.packedGroup 6 0xe5e395838784ca27ba1c1ccb1196e0d3c62689bb0c2e4a9c50481a5049a0a042dd4307939e30f44eb8e9d13a2224c183436f86320ea47418d82817b036c9ed80bd1b810d6e6d38dc5214e09ac0824009820200221a4cdc502090d06ab583dc86532c2c9808ac88643160422e8176861f1604187431f86464f741ef83e8861f0e645dd82c30ae10bc62238177873215ba083d1b7020d02e617881770f4602e20bbc2f102ee11aa178c66f08ba46a418742e5880a3dec200422786ca0d8c113815a858f423462892fa84e30fcc138423b8ca6284c29289bb088606340cb823b132626dc6d1813f1186253447e908d05e108ee0d28923032e194c2928cb1249a243c0b1813f085a105c34284b90931089e11d827880f720044eb89971b46273c61e8a131d3a274465b8c4d0a4a27144dd81a5032e04fc5c9908d0cbe0b1c0f6887f222e131403d41e183c2089a00fc7ff13a232dc658818d003e1c047bf82e526a90c3e05c920a84a30ea469089d1139e32dc4858c3d04a23a6a185c31b0e010c1e50482c080830104034409d885a0c7409f8327032e027497d40c58ffa27446588cb7069e273c61e8c4d0a4a1dec3bc8a09139207a40cb818d018a037406a837a851310fc14487c485e30a2416342ef875a0062138c2710f91010602084288583378c998876f26f2067c160413f863604fa175c2030d690b961dd828885c3111c0d1429986fe0a62147c06b0e4e0a3a169c0fb02b503ce5dd867301e50b362b7857108c21034b3840f3977603cc33883df07c2041ca14857685930df400a827b84f605643c941e383c6152a11dc377047506de1f081b68583013c5fb42bd968a0f4c57942a5abf241da150cc370d19078e00a908507b9070e1e881e2815f0bbc28d40958af644cc22081dd0dda018c057809f038616d404a878b04561d8c3359143023a0c1c03a85710a3a145c2ef826127721f9c3b588371cbe026a14cc4350bb10a0e1c482e684f7054c1328e1d00d509961bf86750e4109663398eac80c702bc03142219f6600641d682e680df0e24037822083d31dec0f442319ef216fc7dc41d98cde1e840ec422f8e42271c1be8074845302ac14c422580a21bb428a859b1f0e3f8c7b44221846e07be1c481e387360b9a0ecc3890e41060e3b98f6c81db273c61e89d71d3a27444498cb10a621dbc4178de30bbe067c76d949b0caa1cb4342887317ee4de454482d509e903061c785a880c7079c076801b03b2004c03185a9226e0ae48d281a7018219443fb866b060e078c0c1825f000a052c10e827717a61ed400a4183857220044e78c3d0306599a0f1c36103aa1ff44e78359187a0f34a3841d586ca056a060c1e701da006c0319137234a1bb422085370c02133400a40638dda08949d681e701da004c0608063071e079c0768013018211040f18801023a07ba060c5b501360e3c110406386c20764335822522ca0c1c06087f703ce03b4376834900360d6c11782592286018c7be83a303aa348a112c5b50026079c07684410b1a0ae411081e3023a1ff40f7c2b9139e30f40f7966683c716d415c82210e56078c696422184be094c11582bb1ec9078e15c89d1139e31dc61e881d2942599a0ebc21d06da2b0200dc6ed03ce014400d40ed8af607640ee86ed0f1619ac18385710bbe110460b85b501da069c41689f318ee356407cc22b058a32d2076c01305710016002842a807740e41134005800a0a9401d83990196083c076884d050503b612f826502960014115803b07321d640ad809b057e03b470f80f9155903d62768aac81db1cec39e865b04c626844f389f501da39e474d882f105a137404084e90cfe06ac142870f11d609cc935827b045232940f183a71b76264a01dc005054a00ec065820e80cf0ac4081403b8026026c10e85250e56001413282a5045600ec2ef825f0e761cf40a5826310520afc81382c91e7a27cc63b88931cf219fc29086e511ae24ec07a80670c6a0e1c3f68225296d03d610e865b1b624acc6d181e1044e0b4c6c74067843a052c79e89f512ba1b9429091ef047e3cf44fa89f318ee39e44808525204e1cec39e8263091e014c086806708960ef41b1831b00620c74194834280cf3cf44f98c771cf219fc45389f512ba14948138567072e02dc1eb80f48077099412f8005012a0a94118884d01360afc03380cb041e08ac04d8279054206ac10e873b0e7a052c32d82630a421b9411084470896113401d80ed086e0a4c15e864313e631dc73c817903ae04fa15ec1ab013608ac39e826307aa0f5c0c6867f057a075e0eb82968443098c0a5822b0e7a1cec10e809b0592329411082c1072d0b264cb8e1f13ee37e407642c181360f5c1ea852504561cf432d8263057a19fc67f818c857b026c1eb822b0b860f0473c82b513d217ac4d182e7009e3652150c21d0296196c1318e9b13ea27cc70f8c770196083c1498e7906420c7c33f8da303b5019e04d872b0456091c0d586e701fe0a5c03382e6846309943958005012a0a9400985210dca0e1c32586450fda22dc2cd82e52ad608c400c429981fe0a5e03583dc8507210c37a879b0599099615282650cce1b3c395800505060eb43958005012a0a9436782650cce0a0c049882b1df20b9a141c613006e4b9c00c851910661f9a132d01f0549092e2ef82e6848f001c3594095800a) (ReplayFast.packedGroup 6 0xd4a175c653121e230c462899313e626144f0838d10ae564c1ec42e1878a170c06e932680ab04a4115805505b71d2c083c3c304160f9202ac1290296194c11587f304d627cc04d899310ae0c7418d805504c6041c216842f064e00c420185c3148d041e094814b0ca60c6c1158263012e0d4c6ac8ce5076d025e2da839921a2041a02ac21d0a4a026c0a586530456098c67f826b12b6264c4f98a9d1c96063402a82931186279c4c2924f1cf2564c08240558a4a194c131831b063a0a8c02a8563034610b404b820918aa320a15bcaad1b62190c16c82a284d732c46268c771412243c9278e79063a0c9c6e7853e82ef05841e28f81073235e413d83d080d301a4022862f06ce2c24585832b1626286430d87fd13a231dc00381372632493c5768b0d04d61fcc0ff817703b714ac29681da84d72c4c3fe861b1432274409b8b0d000e2bb40eb8177960616040a7c177029e3614a9b41ff878a42d46bc41db80c2041449881db08620baa0ebc7fd13ae265c4e78c3d1c96215c4e88c77249e33f465b8b93249a2a7418e82a30aca158c0d1809704120dac7a94069802601a20c9c3dd013b054c7c0827a80d301a45a88045013a2c6c1f58b4f0ffa274463b8c4d07f628a43dc8ac706da036c08385b5046e390c09a854305361be40c941078732160429083410c8d02765a78b47145214943fe83fb13a2313463b8cb7013a197432f836713ba21940308031126210cc29f409d8a4a1ff44e78cfd187a2a745a38cff1452027470580bd8a4a2e4c18e831b0ffa27440b180971d2902762928b4f17260c7418d87fd139e33f461e8a9d13a2001c57a89d7132e0fec5a38cff06da358493689dd0b6a0c94204840b21d2368c16d86af0bbe52ec642821f0e020a5c14d823f03fd01a603483eb06ce011404e80bd14822d6c32980b59006274450480b4817b1ffc4e889cf194632c463b8a09140a493c05e8653016902f658e89dd014b2714201409d858a01145ac8653164a55b45b78069100627444eb89cf196228244878997187a33f49598a9d013a08fc17084c6813b194c51e8ae92ca621dc00e4069808a029403483670ffe27446588a05013901a6568836d0b0201a440189d7132e0bc40b340a5814a2dbc5208ad306da0272052c0a507f61ff44e889d7139e32c463b8997187a33f4502924f013a0db40eb8ac90a4a33fc54e8564813b1ff44e88c77249e31341fd8a09016a1fbc3f8865300ae19f404e8ac8816b1ff44e88c77249e32c41fd9593020a09ac5c9831d064e58ec35a40a5947a2b44ab68b59164a0db4329880316ee27444eb89cf189a265c61e8cfd2baa4acc9c9842d027e382c0cb406982ee053c22a8106808b004c02283eb00d204a4052878d0c4e09e41158397176502960348045014a0d8405a836304f1029603482b704be00141078129008a02f410e8279013602944ad89f3041214941158a9d083a2e0c4f389e11dca24049288c910d1621fc2168054814b4924115406980d22c4c1b382071002274400380a4859b20044e78cfd187a2a7410b4239acba2bd2034c06901b31e343378fcf08ae27ba034c04506ce01a406480d916c1053e1cc857081b32d3c51e858506b62bfc1cc82cc80d301a4064c10b1f9901a60228b2516c24c8cab682c50c3601a405ec377016901a65a78a3d15d2594c40192d926ba274439b8739063632c46268cb700d21a24214853902e6381a022c01301920112052d65d15d90276082880113a232dc62680db004e09ac29f80ad01b1011630d804504c608ac094820f02b6026c10e818103560274b2e8004813b036c1b283bd170629844f3831b063a3aac4808d7519060b2c2e18326808b0d9c40089d9194632bca77809d0c4e00440528b15008a2c4a052c09d0c4e0d9c40089d1196e31dc62683791cf202945a882f915a60ef405e40a586ce20044e88c4d196e189c1bc801113b232bca778ca3008b1e3433786d91f9e17dc9738457047202940a7804506b20f34267437986f22d3a04ec36708260274103cb13077a081a209c0bf082502761b3880113a231dc20b83671002274463b841913b232bca7789db10f2273c67e8cb7189a2c949918ad12ada326caea89c5121e036c92682cb085e027421483d525f510665a7841782162e0a1bccad12ca6575406d837888272dbc5a88aeb16c6082420940d996ee036418d831d064d0d6e32a880313a232c465b8a0906b63ffa208c69910721a820bdc5bb02f510362f38781196910162f18d051002111c4e78ddf0d890ffe2c68490839f073c03843e985ba0a0a1efc7ff139e30f44e8889315ba2b8c43991e5254e35221e8c5b507b90e8e104909109763c9a183c9d119621cb46e2830685070a0c1ee815900310e1e0d684571afd0cd629f85a301aa0e2a02cc05903a1093601786531002273c61e89d7132e2744658885714120cd40cb824d027e082c43b43498f1a0e1a19ac6531002273c61e89d11bfa28245c98281034901262db80488013224c0d281971246236c140937f00110b4e04d827707a60b4c0fb417b99620d246e28c4d0caa2824135890f063a0c9c29f8335294d02de30b890f02f602dc31481c7012d003e59e8f3d1675002661d94db088e003c00485768693369c1a442d3a1e20b4a017d58f0b7500b62db850d25ed00ae017802b005a4cf21d0cc871439)) (q (ReplayFast.packedGroup 6 0x274463b8007103e544c57d872b00ef0844021c1d90dfd00f601c803d0c4e0322010c2990f1a19bc010822f00ee05b404683dd0e26096c081403d807208fc0008055018a2d0c01e8b25294234b44e789d90c4e0c8c61e897d16c2185c66c882d079a1e041b98f25128a0ddc02140c5807208fc02a805f8002189c36d858d0a421afc1c782110c26096403581e280ab28f457f95a506320ea468f8e9b1fd23264051963909161004168856d11ee0c1402d805f2696457c0774039800200e45a78b4b1f9a2d3c02a8081849e01fa02acb4f02161cac56f838f016a03c457a4039800214c401c8b67146a583c57287ff04120ef45d989d113ae273c6bc872b02161d2c3a48c77196e239c61e8cfd0b6a0114019925b0676313c120811907d21ad409f83c921d22c8201cc039049e01547e6807f8e56042c337878d0db205a202ac03903ee0004574965315fe1ffc4e88cb1196e015403f834d21221fc49918427067e0204062407f8ffe27644be803900021cac03f40c58cde1e34019822f011a0fa203fc07f1685015601c824f03ee2bfc3ff89cf13a232c44ec897d164a52841918c3d105a1dac5a18cd9079a2ba4000853100aa1cac1a683a30fde109449540558db22d0c3f187e50a123c641848a0f0c52350c2da812305f500e602a80391f9902e698d8438801b19bc006405580020e3c57496530ffe07d44e88055069a045415087f126460e9c213826f016a03347c0855502a6062431b83dc80ab00041c7872b0ffe274465881f52ca600041918054816b1e340ec8265006605b4177829680ab015421386890ca24c8c006c78d001a1c8a02ac6d90b1a148435f80550aaa014c09683f901c100f636d845f1db61174611803d07da0b72056c695285102865a787ff13a231dc40f83c3139e30f44498e430b7e16f4514840d0262038c1c28c84810303347c0808d0aa501fe36c857b06ea3b6c61187b1235a0282034c0450481015e02d820505fa2ae41a18407063a07249e580de80ab1b6429083fe808b05c40b9834280731cac1a4810a801b148436c869c80030004006803900260a4201cc039001a000411340398026003404d812904560004129873f041e098c01c8919136e27cc1de8b8507ca279c101820b1dca3aac022803b9376122c01d4045850201142e180dd05c2150418e842d03d901160c8811706f610bc06a854080830f0c105925e807706940f48971224500e6006812904560004129820f04c631dc124873f103a39e46588533196e313413580ad06690036000800d161200ec589400d807221441b3800d06ce000401c8143139e30f44e88b4316ce28f40098383057100e601c8b131612000401dd47f161d00e6000804114522d3c5a583bd06ce01145a38d790ffe17042e189d113ae273c651801310ea31dc74e8997187a0e34aee8e0b01d60f6408b885712e200e446c865f007501165a787ff13a231dc003823908310106000861b0082004c1b387ff13a2275c4e78ca31962265c61e8a05008a51fc63b924f16d22d5498c865310ae100a022c3670ffe27446588a05139e30f44eb8997123e2d9c5b78b591d3603e441783070ca6382c42b83d704760f6a020c01300820d9c006404196de00041b38b670ffe01145b0861b008202e43ff89cf187a26ec51e8b25018a27144e48cb524de05741fb834a808300041b387ff13a232c45b38cb7069e186c3a080b90ffe27445048cb7189a28f4592956d008101164e78c3d26a20c1a018c081245609c2000c0130002011413b822b041e16e46ac89e71d5639ac0ad89e1187a3b94068825f000a04a404d8031029638fc5e9827911ba0872018c001008a09dc115820f0b7235644f38eab1cd6056c1de90e30057026c13b822b0576086410e400d900227446268cb718ee493c0068cb1005602d2006c7f1001900061b38001162601145838b091432200410389d1139e328c0098c77187a2c549278da91ef2045c30b84cf07aa03641e481a519e62c2a000c04510a2004c022880113a232dc63b8c4d000200c440089cf187a274465b8c4d147a2dbc5ac8b431c16185c12640019002274465b8c77189a00045c1924f0216039c1d080571002274462680e707421fc405a40018d46011440089d9195e274465b8c4d147a2d0c02a8069000208fc07d840f15a101565a1880113b225f44e88c4d139e1ee43f887f31fe201545a18b6f19fa30f4a508b2500ca15344e280b68063493c0188c2500af003405a4031900227443f887f304d500363f78659006100065a18b6f1002273c67e8c3d13a25284ab68b2500ca09b42a6924d121e271454e841500020032018c65700ae00c403f833e80d320044e88cb7184a275c4738c4d16862ba4b298a0904de0cec8388e23104621fc06e86571fe20e2c01482a70061015607387f30fe220044e88cb7189a32c4015826b168605ec5b0404580260114034814b041e04a402a82db05d6149410e82f18b020e6482b81d485d708ac1078653118623f44f0898505d6490c1de8a5d103d0bae329822b066e1a2429c8d5885b7052c1968331065e0c7418d87f30ca6083c1158c5905b60c9c3a5915708410b6e3f9833111ea08aa02ac069008a083c04d814b0252015411582db0456194c17882e104c60ef417585290a4e04640f58a090406264c4f9833b10ae240420142f18b82) (ReplayFast.packedGroup 6 0x36d41048e3f18620cec3a7813f08162ab2005c7ff139e30f44eb89971c96194c42b8617034a22844ed887913a232dc658853100160ee410593eb0596045418e9159177d002e3ff89cf187a275c4cb8e4b0ca6215c30b81a51142274465b8cb10a62045c0d0820100d2002c06f802680d32b443ff89cf187a275c4cb8e4b0ca6215c0d288a1032e27644e8853100d21fcc8ef826f2382068a034c1171962243c18e813f06f60d1c69884b9088e2272021c7b900861ffc4e88cb7078a35e403482090089010e3ff89d118ee194c6588043139e30f44eb899719460d441eb84ce81671d242de8e4281530f3c3aa82c8814f0b741c482d6811316d4040c3e9013a18ea03eca2d1676526458e880113a2273c6518c77187a3b5c6d4924f0a9a01f440089d119463b5c63b924f1b521fbc0ed407d99fa30f454e869680af2d6442b819711b605744a18b612a4e055201cc653121e493418e8b6f147a2c940598a9d05450076009861b00660004298801d047e00e402b87ff13a232c4502807d010201a45b440818ca61ffc4e88c77249e32c439f8e690332207a03ed47f16a9015e01c801d0066015c3ff89d1196231dc502807d000e02bc6ac8b010b6a027410883dd0f260e6c054801880fb1ee411f80698ffe273c61e89d7132e392c4e893190ca632c463b804313b621e4034935907ae3b2c22d82e480d3194c42b8e4b06a2020c1e088fb2c4635e202bc03918c200cc1de8a2d0c3600042988c77000e36849278b831ab22bdc5a9872b0e9216d41208211013a0b240b0879307ba08bc03a839b0fee054493840438e96207c1558686807300cc5ac865316de28f400e823f0c3600043ff89d7139e265c61e8e4b10ae00e40218b67123e311466e8cb5033e0c2c00f40438df21ffc4e88cb7196228f43dc804b00862c941c7839903260152021c6530ffe273c61e89d7132e215c72589c90085012e3298a3d0636080c013804b06763014344816f02ad010e3ff89d7132e27443298163034500e65ac8b6f0ffe273c61e89d7132e215c4e88a3d2a4e2d840b38cb5105e067c157892307b6215c0cb88db1126046c0b1401d803a00cc30d80010a621ffc4e88cb118ee32dc502924f00722bac104931b00d100e600e80330ffe274463b924f1962281465b80390c360004298804300ae264498c8ae5041201a60348d5880af493c5aa8ae11cd2082498d8068808700cc3ff89d118ee493c6588a0513b621e44e78c3d13ae265c00380010086015c03e8ad502ee0ef4245835080fb15e403e4057a632194c42b8e4b0f7231dc92785310102082402b85911bb20d44044835d1581022632981db03ad020663b924f15b227246ac8565031a0d140a2405799620824618842707cd010e57080731ab100f62bc814e80730074019861b000214c40858d0d0ffe34944e88a11026e2b8a00ec03316b2194c5b7965315d228f430d80010ffe0d344e889d7139e276c6588cb711ce265c61e88791862392c42b803d00722d9c48f8ce1188a337465a840b033e007400f40398df22d6457496531862130c32988571c961cac30d85310f7200e457f804313922c941c7839904f60f72021c15d13561d3c1dc82fd177e0b2c02b811304ad00e651e803920e6114a01ecb590ca62dbc42b8e4b147a549c0b38cb5105e45240cf816307b500ce009803280730ec484b4033806600e45b7947f16a100e60198001007200f40408089014e2ce43ff89d1139e31dc0038c3d2332010a044c7b928fe2ce45a485691eee2c6c37080b5184615ec1ba8f650f6246b201fc001071e00fa040c0a7011200041c780390ffe274463b80070101022630d803900661ee4000853128fe28a42b487b929fa1ffc721926f13a212f463b91990872544a01ec03900661ee400080c70ffe27444e78c77187a466401e8089014e2ce4021caf51ef24a9c59c87ff139e30f44e88c77053206b405a854d10623f041e6806b073e0e9c6bc881f0b7a1cac642818b008502d62ef8edb2935029e019947f0071022601e803300721ffc4e88c77233232c43dc80010a6253f404481350c823de42de8119125e029c0768b48814f1ffc4e88cb107be0824793403d80720004019861b071e00f43ff89d118ee1ee4063947d01032bd410894f1008500f63ff89d118ee466465887b9000214c4a7e9513026a19041e28439014e130493792330ad100e601987ff13a2273c6588cb71216224c61e803d0df200e45a192a71376185c04188f32cba020201ecb4f0f722d84a6f877710e6378c99882d509d212d40cf84f8807300e4000838f00661ffc4e78c3d13a2224c4858cb7196214c41908b25088600f437c89bb1392020c4798081007f084401f408195fe56941b7403d969e1ee45b094df1a9221ca01cc001071e00cc5a787ff13a232c43dc8ae92ab63a641088b6100861cac2c68ae9169e00041a690910fe2109c661826e806700cc5b480bf006600e45a28a4116a22da45b780010a622bac10487ff13a232c463b924f1ef24c6c08c892f01023c9a01cc03314822d445b48b6f000214c430d838f0ffe27446588c77000e04dc9278b0116c602d4313872b15d6207c05c8e42806700e401e8b67146a0ef40628b3f0ffe35e465185b501623e141c68afb0e56042c1e6823306460764019835f07d2096c14140c596ce0ef4000838f0ffe))) (q (q (ReplayFast.packedGroup 6 0x20044e78c3d13a231dc00f800700761b9c19186bd18960f346ac8b830b6a1cac11480ff01560a3a01dc195054900e65ac94a11e7a2d82012cb610cb6015a010c01f049e1b9c220857b2242027c3b1811d228601d428b82612771007e009800b8006026c00f82910006002c115825302521cfc08383bd07ca080c5c289e1187a27b443c89e91d3a00ec47680210356268c160825f04ea00fc13c402193760f4c3d6933104f9007e0018263045604a404d83bd0f72007c0d5800b0002009413c8bb300420012012c0030016098c115812901360ef43dc801f0356017c001809b04c608ac09483bd0f72007c01281ab0016008400040378a421bcc02881c102723f8c96e4021871e0082012c003029608ac1de800b0c3604a413180010a62001412f82bf031e041c1f2813717e205fc1018919132627cc0a080388043084404e81ef0049007e18c800707a624644f98831266e20bc283848b0ada0b44104820b0689002e00980030252002c148800104560ef4129822b01361cfc1f28203170a279c02089e1187a09dc4f489a31d3a00cc0d582c12cba097a00ec323015202741589271073e01d40c38283002a0dfc1c480588017093c001822b077a026c13b812904c6000400582bb043a00740a5801f13e631dc003814d103e06ac12f872b0cde1e3403f83870041007e0a5821d0576093c04d8277045636cc66c8fe90ed60f340d58323003e2ecc5c182790132279c047835f12ba3a1200fc72b0366001200ec653003e27d44f989fb1c3e31dc43c92b3003a06ec0d283d50f0e4d4c9de401f8ca61ee46fe86170a9a007c10d819717662e0c1f288f713ce27b41058203060a387c43c81a3080e112c15181bf027e14b42de92188017093c001822b077a09dc005803d13e600da01ecc77029a039c12f4037800609dc127800b013604a41158001006606ac0738005176609e401b85df1db500de36d8831105a0f343b58037011e09644a0812b015900ce115800707a63fa448c91bb01ed002e001822b077a026c09480010a62052c00583810066001412f82bf031e2e0c1f2839117e24fd44f389e10406387c61e8e4b0073220c79e403384560ef401989f318ee02246ac40338f72026c1158dfd0c2e00cc5d98b8307ca09e44f389ed0416387c43c8e4b031a23dc1828db5266e071c1e6815b006b0c8c9ee4033813608ac131801f0bbe02a404e83dd05ae02341bf838900ea06b414e9270803f1d243a5872b0c2e37f468e882d043606fc0d2876b020a007411889ed0a1221e4159401da49e36a47bc8116801708ac0d5800b0e6a194c18c800707663bec4c989f307ca215c6d88e4b2606080c380400b8ca608ac13181ab0632001c1d9899313e6215c7259303032e020c0d288a311e6002c00e881f006a0f944f389e1053e231448490b902ca477a00ec3b306321d2c00e8f790b7e2784993863d121205946f4400b845606ac1d982630016007440f803507ca279c067820b1dca0dea00ec74b06d1002e1d983190b7e035c99340038026002c5a78033168e00745a587ff13a2001c57a8c772332276c43c89cf187a32dc51480010a622d44aee8003105a2d242ef801f167235645c185b50e8a0f8c120828307ba0dfc0a2804500d61c540fe86770121007e6228b4f0ffe273c61e882d033e274463b919913ae265c74e8a291bfa3ddc7bc8111190a046416c893702490076009803300162d1c5a7800116a2007400f92ff1a1a2d24085841913d227844d18c3d0e0a3cf4249838f0495007e63086f90016007c58d801d0c362d3c5a887b900662d1c00085310ffe009e63b8d59170613144e78c3d1bf2272470581a5124a249c3a6805b0b89007e0058b4f077a007430d8b5100662d1c2ab801f25fe34345a4810b083227a44f089ed134630f443c87051c163cf424584e907b5007e000800b169e0ef400e8b5100662d1c00f891913e6382c24585570c360e3c1cc859f07ba0274ad3401f8002002c00e8b4f000e00f457a401d80162d3c1de8b3916a21ee40198a29003a526c58d87fd027a35ec7c281f91eee27444ed801f0b7a02c439585dd055a1dac65b887915ea2efc1a1816d04ca02740d68827019a043a00ecb39169e2d446bc801d0b6a02c40408af4803f2d445a78b47139e30f46fe89d118ee3de44498a2925fe2d2409a810b105a20bc0428d650bd202ec642401d969e2d4497f8b49021632d42f480a08017004c019800b003a2d64a3e8b54803b00cc005801d0ffe27446588a0513b621e44e78c3d13ae265c74e8cf50572000432988571c96185c0c6819711b6009caf48b67196a426435582890bbe528400f83bb20b2078481f8938804f31dc9278f790ac9002e00e8033000214c40058b5916b601f45ac83bd145a2cec3ff80b31af227444e789d9194601cc2df80b118ee30f44be84cf15c22bdc9278617079a0f5419193dd198e23fc564400b803a00cc00087ff13a232c463b8a0500162dbc0038d59015e2c042da809d002a0f741bf8389035a009c16e801904b606d47738066804f27445b780070c762c02005c7ff139e30f44eb89971c96194c42b8cfd13a232dc65887b900862d0c30b81a5004e002c592803917a614ac296804b03d9009e3ff89cf187a275c4cb8e4b0ca6215c30b818d11ee0694493819713b621e44e88cb71962016c02e83bb038a) (ReplayFast.packedGroup 6 0x2c9c17c8267100235ec7c289d113ae273c4ed85b50b86265c67e887900962d8c32d81790cfe488c4b6813f0896341498b819d183217c2025c72b0cf61ee437c866900de088476485dd06fa0dfc00c829b17460eb403a83cd04ba0a5a013c00918c2009c5b74043804a002400f804300ae012c5168b5916a62c2c58e83bd00b727744008f8513a2273c651873d18ee27141ec84ce8097012c51e8b13164a2d84400865b13ae273c6e58997187a0c6c18e89c9056d012e30d867b0f72016c3ff83bd13a2275c4e789db189a31dc65b8997187a21e41d08e7917063564705848b098a0bcc58f85dd009627142c5810d0241016e30d8a1916062c344008059877a27444eb89cf18ee32dc4cb8c3d170635646b289c9098a09040b8833d06360c7415b40578012005c187801e80972b2c2ee82ad0e11010e004801f002e010c012804b100227446268009003e1d4c0378669013a1b9402b8c212ba9012e3a986691d921ffc0378019075a012a02bc63b00320eb40e580fd036d012e4e8804998ee35642da8282808b14840d840438ea60274334839907ba0b5c1ca823706fe08bc14581ad17ce1e4a00bc017007f2dbc04d803580f22c0200bc0250012186c00b814b041e06ac019c22b000e27cc48c83b30632098c170818107a63a6c245840119321e1c090401780660094004801716262bfcad282511001005e30d8079077a534457b8a1515de2bb44ee8801002e33fc7c289d1139e276c65185c308060ab41548cb7187a21e42c5870902d6382c090403380120094019839916262bfc18c83a926021d6456840338ffe00244e8802798ee025c6ac40258012032c00f4015804e2742004c0150456002400f8035041e0ef401582d3004a06aa015c02b041d005600a8b43077a2d145128009003e00d458388011af63e144e889cf13b6328c2e18cb7000e30f443c838d15e6122c1ea802516320ccc4e28217031a162c463804d039100963678667007e09141df8022802b005400f80090cce00cc01284f6806707dc3338bbb15fd009600f8009002a003c3338bbb03ee285409e8af8802b00d400a802516dd005601a801f00121b3c3338015162600cc0048035002a1ee411f8055003e199c02140159002274400f86670082010c40089d10082007c3138801139e33f461e89d118ee1b3c3338cdb06464b4c00a86131e3a20840ac8ca680872a9416e80f2808331dc6ac85b9007900d600f81e70011008e0ac81f10046051a019c405164900562dc936f1a1628647bb85e319b21dac07183af03363d62007c1e5139a426a004c015001e07dc004822b013609dc0a5820f035616e41de80d11ab2097c00282bf13d20c8c32d8d071cc6268c1e685df08f21c141398493073a3e7c1734009802a00cc00781f7002a007c33d87b9006a002459d8b43144a2bcc56e83bd202a35e44e889d7139e276c2e085c318ee32dc4cb8c3d10f22e0c705848b05e62cf42ee803f040a219458c870910ae02f2004c7b9003e19ec00a800f006a20044e889d7139e27644cb8c3d19fa25f48e58a3d29ca2d645748dfd1c16185c021803f16c2549c32d86431e7a45241e685df001100fe04e863b014e010201ac03f160d003e00a800f0456026c13b820f0b720ef40688d87000a0afc0ad8d0702ea398c1e680350575003e00a800f00672dbc5a2802588d235ea007c23f002a1ee41278033004a2cec5838b43144a0ef44008d7b1f0a27444eb89cf13b6328c2e085c318ee224c4cb8c3d10f2133c705848b008a17bc59e800f0cb6359433f847b050a235c2748ca52ba61c3a022cb43160e35ec40089cf19fa274465b8c770b8617042da83bd1f0a289400f867b0f721be404e83710bba18ec0208865055a0a0c58c83331b9621fc2ef855d06360a8a012c7b9003e0054019823f0cf620044e889d7139e224c4cb8c3d007e472c5ac8e0b0c2e00943dc880113a2273c61e8cfd13b225f47058043049e007c04e83710081010e6fe8c4d164a5284ab6806523da20b402486a5016d0106191863b07d200647cf83e1073d00fe40089db10f2273c61e89d1196e31dc5898a19161607cc5c18f791bfa0ef409e8e0b0c2e16f40c685dd113e162c15681c71d5d00ce019823f1002274463b803d22fa015201ecb13000e2bb2019cb4300f22bca00ac01f002a08ac04d8277029600f40fb81ab007608740ca8032807b052c13b809b045600840d58095043a00e635e803384be00149258bd2804308ac00389f30065005600f801500422dbc57583bd202a35e44e885b518ee2e0c39584410dca450c2a981fd019a3702010c0150a62007c33d87b9004220044e889d7139e31dc4cb8c3d00722cec5a18a2516322b7470589c9004e196c3be8aad2292058a01ccc3d032a00e430b803f0f721104372803c807f28b409e8b52807b37f4705818d134a00f45e98a1d027900f633d8d59170616f4395874d05361042010c01503ee008400f803b86462eec188866b0586022c2224021803e19ec3dc8aff077a285457b8af315aa40546bc89d113ae273c2df85bd196e278c4cb8c3d1c160bcc57c85dd0cd23b8455c4015804220044e88cb718ee007c373803b16de001c1de8d5917062c042da872b045203fc05581b900d6005427e81d104b606d4033403b804220044e78c3d047e007c3dc803b00721af402a403b8042)) (q (ReplayFast.packedGroup 6 0x1dcc00882410606051200ac367000619ec0028b55146a2c843ff80590029004612081ff0fe20c6c35588570e01003e1b38003001a00dc020400d80120d9c0018005002d002600282b90012094c0a5877304ee0a4411583bd001a083c0158d870b72056c02482b4801b0014129814b0ee609dc11583bd001a0d940ad80f70052398a006c2770296001401081ab001a003c01d400d800a094c3b9827704560ef410e82bb1b66398c4f989f913f600a463b897d10f2056c14a8b8280130d9c00282b90022200400689d118ee002401680428013001400882b906ce20044e78c3d272e0034004800300362cec15e8b3f1cb235ec2ef85b504a9006e00f83670006001440089cf187a4e5c1e685e3078e35ec191884b229900460048367000a0ae4013880113a2275c4e789d913b6313465b8e9d187a32bc43c94ef003600445a182fb16ce247c5898617137640e46f9802f177e07ea008c23f06ce20044e889cf187a00e41918c4d21f200441b3880113b232bca7789cf187a275c4cb89d118ee010c5c191990ee6311472c8745079a0d5c10f86ab0d621fc40ff89bb0509006e1b380051002276465789cf187a0ae400d8b4316b20bec5b38b1315a2185c4dd8dfd1cb60634a12401b86ce20044e88c4d21f20d9c40089d9195e53bc4e78c3d13ae265c4e88c771946010c5c191990e8a006c5838ac51c32100c3f888568037311472c819f1002274463b89cf187a006a013c009004e0d9c0018041a24207740c291f11c26022a013c00506ce003c001401b9376008a004c0050572006c0068027001100b600283671002273c61e89d118ee328c00f8b8323320114687815f0e8a100c583400d800a003415c402786ce20044e88c77000600a46ac401b803604341b38005057200dc0208a3d16862d645b3891f16262ba44008c4501f227444eb802d07aa0f5c2f38c4d196e239c0d2818d005e009a020c04706ce00143ff89d113ae328c63b8e9d1706010c8cc87450082289483d8b07207232d4271840280831ffc4e88c77008232d4024c5df21a101060028040808f2b74aa58ad6806f001482c85df006e247c07c403780064ab4890401b86ce000c00282b9006e006c006800986ce001440089cf187a007c022836700122c1a022cdb307de0ce2021c005167e45f4587401f800a2c841b3880113a231dc8cc89cf187a2c6450e8f791376185c00f403786ce001415c87ff13a2273c63b8c3d006e00e419193dd079a20bc48f907b008345f419c4039800a00e48498b588073001c0208af2806f001482c8d310bbe14041e38323044500d61cc82ce80630dfc17340298b6a460a013c02905fe045a012d19f075611743698dc7021215da011d1991ef2007e95381a523a2045a00cc76b034e106c3348bb100320a2c11b401da332092473c8116803308440f78018802f1634031400f8af6018a006d4a102f90026002880113a231341d08c771cf2273c61e89d71d3a41ec58c8b3f0666466401882cc800b002400686a3058a003c134836306ca1dac3c687950c2609e404c815b000a026c3f083e1260a06aa006c0130012003c0ea8017001e0074004836304f20034007800906c609e400b801d0002164402286f30272175c01b401d8012003c0ea8017001e0aec10e82770296026c115801d008e00e40d5401d802e003c0a5812900020aec10e8277013608ac004859506c60ef413c82e90352011c0d5801d04be3b645e9401d803a01244f9401d90623f041e6801c802f002400b800f05e1005e007801f001e002413b809b04560d8400b820f0b72034400282bf1a0e05d41e683232085007e0ea8008802f41642bf810106c20efc1b1916700a209e2007c3670013004c004400d8dca14842cd8045098e01441bb8503023e481c03a81cd04490026004801f002e199c367800d004a003c1d680430045009600b800d0012007c11581ab000e246404d86cf0a4200942da8237050e0f4c99b876b05ea1122012c1e7041e0c8404d822b004a03a40ad40258a4208ac00389f31232026c2cd83d31fd2327c2ef861c801b007c00b8009004a009c0078159075a024c00f852104220e4c1ca82370ec60b5c01a8053001a090c25840358d9e0c3410a81bd1df21a82007c0270c261b3c33385210096148430986cf0cce013c02982430266003c26b807502a601c401a83dc809f184c0278019024e074c3a987630eba073a027d3e90736070c1168296804f009c0e58159075a14842cd83130c8e06b409782368097135c11b40278a42166c1898026806b0e6c25840278cce0bb43678667010e04ea012c025006a2dba012c0170d46002400f87b9004a009c51e8b2515fe569402a83a91a3e3fa474d89c906323264051963908020bdc2b682e3076a231c0258ad11002274465b847d1d4e47fc0ef404b964a186c086804b03920b1c5894027804a005c1de801f03ce20044e8800701b2009a025cab5071e1644036854f213a1da407285a6804f28545768aef00b62be2012c0090642005e004801f004a005c1c080270456026c0a5820f00ae0874191804304be001415f865b1706279c4f489e10526268c61e831b08f227246fc882f009e09cc1e6829b073a0e940a983ca80870c8c3348753013a01bc764829d003249c411b8210804f005c01280090c36007c0218b5b162a2dbc52083bd004e) (q (ReplayFast.packedGroup 5 0x3e000809b000a052c14880090c36003410780330356003c000821d01360014129814b0ee608ac1de82630022279c4f089011c3e30f46d189bb1426110c0cb813f05260cf432f80d503d50046000822b02960014129809b01d608743b98991077a098c73c8249003a046400889f51202387c6d1813f0526197c23a40119376284c22181a4801f0c8c107822b077a003c4f389e113da240470f8c3d10f2122c00282530ee620b44dd822b077a155c30d83eb07b6056c42b87f11aad003e11583bd000a207c6ac83150b6a0e64018800e801b0004002829101820022000c0010019003e3348399006a0fa414b847f04263f62006c0c3000a2dbc69689d118ee2e0ca58800716021af400140018012001400680010cf6003c51e82c516b22d9c48f8b131a5a311407c89d7033e0f544cb80112ada2c9467f807b1b46065c09f93fe80230b140028b67188a56941918d2d13ae265c2ef83cd0c36155c0088ad1020216141af8cd70ae900460028b671a5a273c61e89d7132e3a744e88cb7189a0b1462283d5033e036c00a801900220c041dc8183055a0d0a00cc19f07ee0fcc93783f1098627f200ad08d0fe2215c1ed4011833e28f40308117050a26ac0d28e470ea24de2007c367001a003c3ff80190012186c4e889cf194631dc8cc8011145a2c2c58e8249014900464e88c772332276c43c89cf187a275c4cb8e9d196e328c3b98c45105a0ef46ac8b831c1606bc26280111cf2007420182df00290066004861b000a2d5451a8b0f29ae2c841de8cff100227746bd8f8513a2273c4ed8ca30b8632dc61e88790806272470580178b160ab40c687091ead003e0068009001e005c3ff89d113ae273c4ed8ca318ee3a7461e8879233200645168b0b15c20e341de848b0492007418183d903d225c43e4401993a231dc8cc89db10f2273c61e89d7132e3a7465b861b0ee631141de8d59170606bc262801107b239e44b8801590ae40e400a40178ffe08fc007800d000219ec00489d118ee32dc0039199002e28b45858af7077a092473c831f06520464564831b11a60834384401793a231dc8cc89db10f2273c61e89d7132e32dc11f861b188a0ef46ac8b83035e131400883d91cf2215c00ac23524b5003e3ff8005077a00345878a3516aa000433d80090c3627444eb89cf13b6328c63b8cb7000e265c61e8879071a39e46ac8b8315f6382c24583cd07d617041918acd00321c24026882d055a063407a85dc801b002400682c50182000a006c5310012186c1b3800f001a0ef400a87ff13a2275c4e789db18ee32dc4cb8c3d10f246646ac8b83035e131400883552b6900461de848b1376) (ReplayFast.packedGroup 4 0x3000e00040028226800f000c06980031052001c0058005001209fa005c0030002199c36a8cdb0ed6052400182470455001e414800a80070d9c00380030ffe273c61e894b000208f4000800515fe556c3488e9a800f003c0068013000a0ae4009800706ce00143ff89d118ee0044b229199077a35e45c184c50e5632dc0d789db10f2273c61e85b51946000424589bb0046005420189c5003e01dc1fe4015961a01dc583400786ce1ffc4e88c77002246641de8d791706131465b81af000e328c4e7803f007a02945774011800a0ef41b38d790ffe274463b8b83098a32dc0d789db10f2273c61e8ca316d22c3c59083ef138a0e3424585c308060f5400b400d801e00041de83670006199c3ff8d7913a231dc003800d2c8a2eec000960115f20fac5dc8317051900361b38005002600345b4400f80020d9c001823d0a62004c1de80050ffe35e44e889cf13b6328c63b8cb7000e278c61e8879035e2bec58087450e8e1cbc1c689bb0916566c0118bb904820c5c0ff400d800200940014009847a0006009800100120874006820f001e026c002825302961dcc131822b01d600444f389e913c23aac74e8c3d1376284c417844307ea06341f981050b86471a004c001001e0d940ad83eb0011))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314630 : (runProg 6 (evenMask 217) (s2314630,get4 s2314630 0) p2314630).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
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
  intro h26 h32 h44 h45 h52 h58 h59 h61 h64 h90 h91 h100 h105 h122 h123 h125 h126
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2314630 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z849,Z3897,Z849,Z849⟩,(R (R u32 Z1610 32) u64 64),Z2416⟩,⟨⟨(R u7 Z297 7),Z3353,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1031,Z3978,Z1031,Z1031⟩,(R u100 Z1839 100),Z2551⟩,⟨⟨(R u91 Z510 91),Z3566,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R u32 Z1178 32),Z4089,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u71 Z2002 71),Z2707⟩,⟨⟨(R u70 Z674 70),Z3764,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1428,(R u100 Z2254 100),Z2820⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z902,(R Z3921 u45 45),Z902,Z902⟩,(R u65 Z1682 65),Z2444⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3413,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1065 6),Z4002,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1883,(R Z2593 u122 122)⟩,⟨⟨Z559,Z3619,Z559,Z559⟩,⟨(R u57 Z1235 57),Z4128,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u100 Z2054 100),(R Z2747 u125 125)⟩,⟨⟨Z709,Z3805,Z709,Z709⟩,(R Z1478 u125 125),Z2272,Z2844⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3259 u123 123) u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z952,Z3937,Z952,Z952⟩,(R u100 Z1733 100),Z2477⟩,⟨⟨(R u65 Z399 65),Z3452,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1100 70),Z4022,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1923 6),Z2636⟩,⟨⟨Z583,Z3668,Z583,Z583⟩,⟨(R (R u26 Z1294 26) u58 58),Z4144,(R (R u26 Z1294 26) u58 58),(R (R u26 Z1294 26) u58 58)⟩,(R Z2142 u58 58),Z2765⟩,⟨⟨(R u32 Z751 32),Z3833,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1497 32),Z2346,Z2875⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3320,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z989,(R Z3962 u45 45),Z989,Z989⟩,Z1786,(R u57 Z2505 57)⟩,⟨⟨Z451,Z3508,Z451,Z451⟩,⟨(R u71 Z1142 71),Z4042,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u7 Z1965 7),(R u100 Z2683 100)⟩,⟨⟨Z633,Z3722,Z633,Z633⟩,⟨Z1375,(R Z4160 u126 126),Z1375,Z1375⟩,(R (R Z2193 u44 44) u59 59),(R Z2800 u126 126)⟩,⟨⟨(R u1 Z806 1),Z3873,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u91 Z1572 91),Z2387,Z2903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3096,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u26 Z860 26),Z3901,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1640,Z2421⟩,⟨⟨(R u71 Z303 71),Z3375,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1037,Z3982,Z1037,Z1037⟩,(R u100 Z1847 100),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u91 Z519 91),Z3589,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨Z1193,Z4116,Z1193,Z1193⟩,Z2011,Z2723⟩,⟨⟨Z682,Z3778,Z682,Z682⟩,(R Z1452 u61 61),(R u100 Z2258 100),Z2829⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3211,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z925,Z3925,Z925,Z925⟩,Z1698,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3424,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1073 6),Z4006,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1890,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z564,Z3629,Z564,Z564⟩,⟨(R u121 Z1260 121),(R Z4132 u45 45),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u57 Z2074 57),(R Z2752 u125 125)⟩,⟨⟨(R u71 Z721 71),Z3816,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 (R u26 Z1482 26) 32),Z2317,Z2849⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3295,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z962,Z3942,Z962,Z962⟩,Z1757,Z2484⟩,⟨⟨(R u65 Z411 65),Z3470,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1110,Z4026,Z1110,Z1110⟩,(R u70 Z1938 70),(R Z2644 u123 123)⟩,⟨⟨Z607,Z3696,Z607,Z607⟩,⟨(R u91 Z1351 91),Z4148,(R u91 Z1351 91),(R u91 Z1351 91)⟩,Z2161,Z2770⟩,⟨⟨Z761,Z3840,Z761,Z761⟩,(R (R (R Z1530 u90 90) u96 96) u126 126),(R Z2354 u45 45),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3324,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z999,Z3966,Z999,Z999⟩,(R u100 Z1827 100),(R u121 Z2519 121)⟩,⟨⟨(R Z472 u90 90),Z3515,(R Z472 u90 90),(R Z472 u90 90)⟩,⟨(R u71 Z1150 71),(R Z4046 u126 126),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u7 Z1973 7),(R u100 Z2687 100)⟩,⟨⟨(R u6 Z644 6),Z3746,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u26 Z1389 26),Z4164,(R u26 Z1389 26),(R u26 Z1389 26)⟩,Z2201,(R Z2805 u126 126)⟩,⟨⟨(R u65 Z821 65),Z3877,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u91 Z1578 91),Z2392,Z2909⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3100 u122 122) u123 123),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z875,Z3905,Z875,Z875⟩,(R u1 Z1650 1),Z2427⟩,⟨⟨(R u71 Z311 71),Z3382,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1045,Z3994,Z1045,Z1045⟩,(R u100 Z1851 100),Z2570⟩,⟨⟨Z532,Z3606,Z532,Z532⟩,⟨(R Z1213 u96 96),Z4120,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R Z2034 u36 36),Z2729⟩,⟨⟨(R u7 Z694 7),Z3784,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1459,Z2262,Z2835⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z931,Z3929,Z931,Z931⟩,(R Z1715 u36 36),Z2464⟩,⟨⟨(R u1 Z376 1),Z3433,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1079,Z4010,Z1079,Z1079⟩,(R Z1901 u69 69),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z570,Z3641,Z570,Z570⟩,⟨(R u26 Z1272 26),(R Z4136 u45 45),(R u26 Z1272 26),(R u26 Z1272 26)⟩,Z2117,Z2756⟩,⟨⟨(R u71 Z729 71),Z3823,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u26 Z1487 26),(R (R Z2327 u105 105) u125 125),Z2855⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R Z3312 u96 96) u126 126),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z974 u52 52),Z3946,(R Z974 u52 52),(R Z974 u52 52)⟩,(R Z1769 u36 36),Z2488⟩,⟨⟨Z425,Z3488,Z425,Z425⟩,⟨(R u7 Z1120 7),(R Z4030 u126 126),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u70 Z1946 70),Z2675⟩,⟨⟨Z613,Z3710,Z613,Z613⟩,⟨(R u91 Z1360 91),Z4152,(R u91 Z1360 91),(R u91 Z1360 91)⟩,(R (R Z2167 u105 105) u122 122),Z2778⟩,⟨⟨(R Z789 u96 96),Z3859,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 Z1537 32),Z2360,Z2891⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3331,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1003,Z3970,Z1003,Z1003⟩,(R u100 Z1831 100),(R u121 Z2528 121)⟩,⟨⟨Z481,Z3522,Z481,Z481⟩,⟨(R u71 Z1156 71),(R Z4081 u45 45),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1978 7),Z2691⟩,⟨⟨(R u6 Z651 6),Z3754,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1393 32),(R (R Z2219 u105 105) u123 123),Z2809⟩,⟨⟨(R u65 Z830 65),Z3881,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1589 32),(R Z2406 u45 45),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3104 u122 122),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z895 u90 90),Z3917,(R Z895 u90 90),(R Z895 u90 90)⟩,(R u65 Z1670 65),Z2434⟩,⟨⟨Z315,Z3388,Z315,Z315⟩,⟨(R Z1055 u69 69),(R Z3998 u45 45),(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R (R Z1876 u5 5) u45 45),(R Z2588 u122 122)⟩,⟨⟨(R Z552 u44 44),Z3615,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u57 (R u26 Z1223 26) 57),Z4124,(R u57 (R u26 Z1223 26) 57),(R u57 (R u26 Z1223 26) 57)⟩,Z2045,Z2738⟩,⟨⟨(R u7 Z701 7),Z3791,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1468,(R u100 Z2266 100),Z2839⟩⟩,⟨⟨⟨Z88,Z3246,Z88,Z88⟩,⟨(R u91 Z939 91),Z3933,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1725,Z2469⟩,⟨⟨(R u1 Z383 1),Z3441,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1093 70),Z4014,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u6 Z1915 6),Z2626⟩,⟨⟨Z577,Z3651,Z577,Z577⟩,⟨(R u26 Z1286 26),Z4140,(R u26 Z1286 26),(R u26 Z1286 26)⟩,Z2135,Z2760⟩,⟨⟨Z739,Z3828,Z739,Z739⟩,(R u32 (R u26 Z1492 26) 32),Z2341,Z2859⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3316 u96 96) u126 126),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z980,Z3958,Z980,Z980⟩,(R u100 Z1777 100),(R u57 Z2497 57)⟩,⟨⟨Z434,Z3500,Z434,Z434⟩,⟨(R u7 Z1127 7),Z4038,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1951 70),(R u100 Z2679 100)⟩,⟨⟨Z622,Z3716,Z622,Z622⟩,⟨(R (R u91 Z1371 91) u123 123),(R Z4156 u126 126),(R (R u91 Z1371 91) u123 123),(R (R u91 Z1371 91) u123 123)⟩,Z2181,Z2785⟩,⟨⟨(R u1 Z795 1),Z3863,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1549,(R Z2379 u126 126),Z2897⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3339,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1022,Z3974,Z1022,Z1022⟩,(R u100 Z1835 100),Z2537⟩,⟨⟨(R u91 Z503 91),Z3546,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨Z1170,Z4085,Z1170,Z1170⟩,(R u71 Z1994 71),Z2700⟩,⟨⟨(R u70 Z664 70),Z3759,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u91 Z1410 91),Z2250,Z2814⟩,⟨⟨(R u65 Z837 65),Z3885,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1595 32),Z2412,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u26 Z854 26),Z3898,(R u26 Z854 26),(R u26 Z854 26)⟩,(R (R u32 Z1611 32) u64 64),Z2418⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3359,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1032,Z3979,Z1032,Z1032⟩,(R u100 Z1841 100),Z2560⟩,⟨⟨(R u91 Z512 91),Z3568,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u32 Z1181 32),Z4113,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u71 Z2003 71),Z2713⟩,⟨⟨(R u70 Z676 70),Z3773,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1433,Z2255,Z2821⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3182 u61 61) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z905,(R Z3922 u45 45),Z905,Z905⟩,(R u65 Z1685 65),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3415,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1067 6),Z4003,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1884,Z2594⟩,⟨⟨Z560,Z3620,Z560,Z560⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4129,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,Z2061,(R Z2748 u125 125)⟩,⟨⟨(R u71 Z714 71),Z3806,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1479 u125 125),Z2304,Z2845⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3260 u123 123) u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z953,Z3938,Z953,Z953⟩,Z1736,Z2478⟩,⟨⟨(R u65 Z402 65),Z3458,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1102 70),(R Z4023 u45 45),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1924 6),Z2639⟩,⟨⟨Z592,Z3670,Z592,Z592⟩,⟨(R (R u26 Z1295 26) u58 58),(R Z4145 u126 126),(R (R u26 Z1295 26) u58 58),(R (R u26 Z1295 26) u58 58)⟩,(R (R Z2143 u44 44) u58 58),Z2766⟩,⟨⟨Z752,Z3835,Z752,Z752⟩,(R u26 Z1499 26),Z2348,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3321,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z992,Z3963,Z992,Z992⟩,Z1789,(R u57 Z2506 57)⟩,⟨⟨Z454,Z3509,Z454,Z454⟩,⟨(R u71 Z1144 71),Z4043,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u7 Z1967 7),Z2684⟩,⟨⟨(R u6 Z635 6),Z3724,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u32 (R u26 Z1386 26) 32),Z4161,(R u32 (R u26 Z1386 26) 32),(R u32 (R u26 Z1386 26) 32)⟩,(R (R Z2194 u44 44) u59 59),(R Z2801 u126 126)⟩,⟨⟨(R u1 Z809 1),Z3874,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u91 Z1573 91),Z2388,Z2906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3097,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u26 Z863 26),Z3902,(R u26 Z863 26),(R u26 Z863 26)⟩,(R u1 Z1644 1),Z2422⟩,⟨⟨(R u71 Z308 71),Z3376,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1039,Z3987,Z1039,Z1039⟩,(R u100 Z1848 100),(R Z2566 u58 58)⟩,⟨⟨Z522,Z3591,Z522,Z522⟩,⟨Z1196,Z4117,Z1196,Z1196⟩,Z2019,(R Z2724 u61 61)⟩,⟨⟨Z686,Z3780,Z686,Z686⟩,(R Z1453 u61 61),Z2259,Z2830⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3231,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u91 Z926 91),Z3926,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1699,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z368,Z3425,Z368,Z368⟩,⟨(R u6 Z1074 6),Z4007,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1892,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z565,Z3632,Z565,Z565⟩,⟨(R u121 Z1261 121),(R Z4133 u45 45),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u57 Z2078 57),Z2753⟩,⟨⟨(R u71 Z723 71),Z3817,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1483 32),(R (R Z2323 u105 105) u125 125),Z2850⟩⟩,⟨⟨⟨Z141,Z3296,Z141,Z141⟩,⟨Z963,Z3943,Z963,Z963⟩,Z1760,Z2485⟩,⟨⟨(R Z417 u105 105),Z3472,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u7 Z1113 7),Z4027,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u70 Z1940 70),(R Z2645 u123 123)⟩,⟨⟨Z609,Z3701,Z609,Z609⟩,⟨(R u91 Z1353 91),Z4149,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R (R Z2164 u105 105) u122 122),Z2771⟩,⟨⟨Z772,Z3841,Z772,Z772⟩,(R (R (R Z1533 u90 90) u96 96) u126 126),Z2356,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3325,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1000,Z3967,Z1000,Z1000⟩,(R u100 Z1828 100),(R u121 Z2522 121)⟩,⟨⟨(R Z473 u90 90),Z3517,(R Z473 u90 90),(R Z473 u90 90)⟩,⟨(R u71 Z1152 71),Z4047,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u7 Z1974 7),Z2688⟩,⟨⟨(R u6 Z647 6),Z3749,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u26 Z1390 26),(R Z4165 u126 126),(R u26 Z1390 26),(R u26 Z1390 26)⟩,Z2203,Z2806⟩,⟨⟨(R u65 Z824 65),Z3878,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u91 Z1579 91),Z2399,Z2910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3101 u122 122) u123 123),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z878,Z3906,Z878,Z878⟩,(R u1 Z1655 1),Z2430⟩,⟨⟨(R u71 Z312 71),Z3384,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1048,Z3995,Z1048,Z1048⟩,Z1852,Z2573⟩,⟨⟨Z538,Z3611,Z538,Z538⟩,⟨(R Z1214 u96 96),(R Z4121 u126 126),(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u100 Z2038 100),Z2732⟩,⟨⟨(R u7 Z695 7),Z3786,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1460,(R u100 Z2263 100),Z2836⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3236 u59 59) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u91 Z933 91),Z3930,(R u91 Z933 91),(R u91 Z933 91)⟩,(R Z1716 u36 36),Z2466⟩,⟨⟨(R u1 Z377 1),Z3434,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1086 70),(R Z4011 u126 126),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1905,(R Z2620 u59 59)⟩,⟨⟨Z572,Z3642,Z572,Z572⟩,⟨(R u26 Z1274 26),(R Z4137 u45 45),(R u26 Z1274 26),(R u26 Z1274 26)⟩,Z2122,Z2757⟩,⟨⟨(R u71 Z730 71),Z3824,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u26 Z1488 26),(R (R Z2328 u105 105) u125 125),Z2856⟩⟩,⟨⟨⟨Z188,(R (R Z3313 u96 96) u126 126),Z188,Z188⟩,⟨(R Z975 u52 52),Z3951,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u100 Z1773 100),(R u57 Z2490 57)⟩,⟨⟨Z428,Z3491,Z428,Z428⟩,⟨(R u7 Z1122 7),Z4031,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u70 Z1947 70),(R u100 Z2676 100)⟩,⟨⟨Z616,Z3712,Z616,Z616⟩,⟨(R u91 Z1362 91),Z4153,(R u91 Z1362 91),(R u91 Z1362 91)⟩,(R (R Z2168 u105 105) u122 122),Z2780⟩,⟨⟨(R Z790 u96 96),Z3860,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u32 Z1538 32),Z2362,Z2892⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3333,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1004,Z3971,Z1004,Z1004⟩,(R u100 Z1832 100),(R u121 Z2529 121)⟩,⟨⟨Z487,Z3524,Z487,Z487⟩,⟨Z1158,Z4082,Z1158,Z1158⟩,(R u71 Z1988 71),(R u100 Z2692 100)⟩,⟨⟨(R u6 Z653 6),Z3756,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1394 32),(R (R Z2220 u105 105) u123 123),Z2811⟩,⟨⟨(R u65 Z832 65),Z3882,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1590 32),Z2409,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3178,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z896 u90 90),Z3918,(R Z896 u90 90),(R Z896 u90 90)⟩,(R u65 Z1673 65),Z2435⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3390,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1057,Z3999,Z1057,Z1057⟩,Z1879,(R Z2589 u122 122)⟩,⟨⟨(R Z553 u44 44),Z3616,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u57 (R u26 Z1225 26) 57),Z4125,(R u57 (R u26 Z1225 26) 57),(R u57 (R u26 Z1225 26) 57)⟩,(R u100 Z2048 100),Z2739⟩,⟨⟨(R u7 Z703 7),Z3792,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1471,(R u100 Z2267 100),Z2840⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3247,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z942 91),Z3934,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1727,Z2471⟩,⟨⟨(R u1 Z386 1),Z3443,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1095 70),Z4015,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u6 Z1918 6),Z2627⟩,⟨⟨Z578,Z3661,Z578,Z578⟩,⟨(R (R u26 Z1291 26) u58 58),Z4141,(R (R u26 Z1291 26) u58 58),(R (R u26 Z1291 26) u58 58)⟩,(R (R Z2138 u44 44) u58 58),Z2761⟩,⟨⟨(R u32 Z745 32),Z3829,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 (R u26 Z1493 26) 32),Z2342,Z2862⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3317,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z984,Z3959,Z984,Z984⟩,(R u100 Z1778 100),(R u57 Z2499 57)⟩,⟨⟨(R u26 Z437 26),Z3501,(R u26 Z437 26),(R u26 Z437 26)⟩,⟨(R u7 Z1129 7),(R Z4039 u45 45),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1952,Z2680⟩,⟨⟨Z625,Z3718,Z625,Z625⟩,⟨(R (R u91 Z1372 91) u123 123),Z4157,(R (R u91 Z1372 91) u123 123),(R (R u91 Z1372 91) u123 123)⟩,Z2188,Z2786⟩,⟨⟨(R u1 Z798 1),Z3864,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1550,(R Z2380 u126 126),Z2899⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3341,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1025 u5 5),(R Z3975 u126 126),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u100 Z1836 100),Z2541⟩,⟨⟨Z504,Z3550,Z504,Z504⟩,⟨(R u32 Z1172 32),Z4086,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u71 Z1997 71),Z2701⟩,⟨⟨(R u70 Z667 70),Z3760,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u91 Z1411 91),(R u100 Z2251 100),Z2815⟩,⟨⟨Z840,Z3886,Z840,Z840⟩,(R u32 Z1599 32),Z2413,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u26 Z856 26),Z3899,(R u26 Z856 26),(R u26 Z856 26)⟩,(R (R u32 Z1612 32) u64 64),Z2419⟩,⟨⟨(R u71 Z301 71),Z3372,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1034,Z3980,Z1034,Z1034⟩,(R u100 Z1842 100),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z513,Z3569,Z513,Z513⟩,⟨Z1186,(R Z4114 u45 45),Z1186,Z1186⟩,(R u71 Z2004 71),(R Z2721 u61 61)⟩,⟨⟨(R u70 Z677 70),Z3775,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1450 u61 61),Z2256,Z2823⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3183 u58 58) u61 61),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z911,Z3923,Z911,Z911⟩,(R Z1687 u105 105),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3417,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1069 6),Z4004,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1886,Z2606⟩,⟨⟨Z561,Z3621,Z561,Z561⟩,⟨(R u121 (R u91 Z1257 91) 121),(R Z4130 u126 126),(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u57 Z2067 57),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z717 71),Z3810,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1480 u125 125),Z2306,Z2846⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3261 u125 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z956,Z3940,Z956,Z956⟩,Z1744,Z2482⟩,⟨⟨(R u65 Z405 65),Z3463,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1103 70),Z4024,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1925 6),(R Z2641 u123 123)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3689,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R u91 Z1349 91),Z4146,(R u91 Z1349 91),(R u91 Z1349 91)⟩,Z2154,Z2767⟩,⟨⟨(R u32 Z755 32),Z3837,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u26 Z1500 26),(R Z2351 u45 45),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3322,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z994,Z3964,Z994,Z994⟩,Z1798,Z2511⟩,⟨⟨Z460,Z3510,Z460,Z460⟩,⟨(R u71 Z1146 71),Z4044,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u7 Z1968 7),(R u100 Z2685 100)⟩,⟨⟨(R u6 Z638 6),Z3742,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u32 (R u26 Z1387 26) 32),Z4162,(R u32 (R u26 Z1387 26) 32),(R u32 (R u26 Z1387 26) 32)⟩,(R (R Z2195 u44 44) u59 59),(R Z2803 u126 126)⟩,⟨⟨(R u1 Z811 1),Z3875,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1575,Z2389,Z2907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3098,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z868,Z3903,Z868,Z868⟩,(R u1 Z1647 1),Z2424⟩,⟨⟨(R u71 Z309 71),Z3378,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1041,Z3988,Z1041,Z1041⟩,(R u100 Z1849 100),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z527,Z3593,Z527,Z527⟩,⟨Z1202,Z4118,Z1202,Z1202⟩,Z2025,(R Z2725 u61 61)⟩,⟨⟨(R u7 Z688 7),Z3782,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1454 u61 61),(R u100 Z2260 100),Z2833⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z928,Z3927,Z928,Z928⟩,Z1701,Z2462⟩,⟨⟨(R u1 Z370 1),Z3427,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1076 6),Z4008,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1895,(R Z2617 u52 52)⟩,⟨⟨Z567,Z3633,Z567,Z567⟩,⟨(R u26 Z1270 26),(R Z4134 u45 45),(R u26 Z1270 26),(R u26 Z1270 26)⟩,(R u57 Z2080 57),Z2754⟩,⟨⟨(R u71 Z726 71),Z3820,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1485 32),(R (R Z2325 u105 105) u125 125),Z2853⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3298,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z972,Z3944,Z972,Z972⟩,Z1763,Z2486⟩,⟨⟨Z421,Z3477,Z421,Z421⟩,⟨(R u7 Z1116 7),Z4028,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u70 Z1941 70),(R Z2646 u123 123)⟩,⟨⟨Z610,Z3707,Z610,Z610⟩,⟨(R u91 Z1354 91),Z4150,(R u91 Z1354 91),(R u91 Z1354 91)⟩,(R Z2165 u105 105),Z2776⟩,⟨⟨Z778,Z3854,Z778,Z778⟩,Z1534,Z2357,Z2887⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3327,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1001,Z3968,Z1001,Z1001⟩,(R u100 Z1829 100),(R u121 Z2523 121)⟩,⟨⟨Z474,Z3519,Z474,Z474⟩,⟨(R u71 Z1153 71),Z4079,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u7 Z1976 7),(R u100 Z2689 100)⟩,⟨⟨(R u6 Z648 6),Z3750,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u26 Z1391 26),Z4166,(R u26 Z1391 26),(R u26 Z1391 26)⟩,Z2214,Z2807⟩,⟨⟨(R u65 Z826 65),Z3879,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1584 u96 96),Z2401,Z2911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3102 u122 122) u123 123),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z884,Z3911,Z884,Z884⟩,(R u1 Z1656 1),Z2432⟩,⟨⟨(R u71 Z313 71),Z3385,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1051 u69 69),Z3996,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1864,Z2579⟩,⟨⟨(R Z550 u44 44),Z3613,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R Z1215 u96 96),Z4122,(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R u100 Z2042 100),Z2733⟩,⟨⟨(R u7 Z697 7),Z3787,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1462,(R u100 Z2264 100),Z2837⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3237 u59 59) u61 61),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u91 Z935 91),Z3931,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u100 Z1721 100),Z2467⟩,⟨⟨(R u1 Z379 1),Z3437,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1089 70),(R Z4012 u126 126),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u6 Z1912 6),Z2623⟩,⟨⟨Z574,Z3644,Z574,Z574⟩,⟨(R u26 Z1277 26),(R (R Z4138 u45 45) u126 126),(R u26 Z1277 26),(R u26 Z1277 26)⟩,Z2124,Z2758⟩,⟨⟨(R u71 Z732 71),Z3826,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1490,Z2329,Z2857⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3314 u96 96) u126 126),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z976 u52 52),Z3952,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u100 Z1774 100),(R u57 Z2493 57)⟩,⟨⟨(R u26 Z431 26),Z3495,(R u26 Z431 26),(R u26 Z431 26)⟩,⟨(R u7 Z1124 7),Z4034,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u70 Z1949 70),Z2677⟩,⟨⟨Z618,Z3713,Z618,Z618⟩,⟨(R u91 Z1365 91),Z4154,(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R Z2169 u122 122),Z2782⟩,⟨⟨(R Z791 u96 96),Z3861,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u32 Z1543 32),Z2366,Z2893⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3335,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1013,Z3972,Z1013,Z1013⟩,(R u100 Z1833 100),(R u121 Z2531 121)⟩,⟨⟨(R Z495 u27 27),Z3531,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨Z1163,Z4083,Z1163,Z1163⟩,(R u71 Z1991 71),(R u100 Z2693 100)⟩,⟨⟨Z656,Z3757,Z656,Z656⟩,Z1395,(R Z2221 u123 123),Z2812⟩,⟨⟨(R u65 Z834 65),Z3883,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1592 32),Z2410,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z897 u90 90),Z3919,(R Z897 u90 90),(R Z897 u90 90)⟩,(R u65 Z1676 65),Z2437⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3410,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1060 6),Z4000,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1880,(R Z2591 u122 122)⟩,⟨⟨Z554,Z3617,Z554,Z554⟩,⟨(R u57 (R u26 Z1226 26) 57),Z4126,(R u57 (R u26 Z1226 26) 57),(R u57 (R u26 Z1226 26) 57)⟩,(R u100 Z2049 100),Z2742⟩,⟨⟨(R u7 Z704 7),Z3801,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1476 u125 125),Z2268,Z2841⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3257,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z947,(R Z3935 u126 126),Z947,Z947⟩,(R u100 Z1730 100),Z2473⟩,⟨⟨Z391,Z3445,Z391,Z391⟩,⟨(R u70 Z1097 70),Z4018,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u6 Z1920 6),Z2630⟩,⟨⟨Z579,Z3663,Z579,Z579⟩,⟨(R (R u26 Z1292 26) u58 58),Z4142,(R (R u26 Z1292 26) u58 58),(R (R u26 Z1292 26) u58 58)⟩,(R (R Z2140 u44 44) u58 58),Z2762⟩,⟨⟨Z746,Z3830,Z746,Z746⟩,(R u32 (R u26 Z1494 26) 32),Z2343,Z2863⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3318,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z986,Z3960,Z986,Z986⟩,(R u100 Z1780 100),(R u57 Z2502 57)⟩,⟨⟨(R u26 Z440 26),Z3505,(R u26 Z440 26),(R u26 Z440 26)⟩,⟨(R u7 Z1130 7),Z4040,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1958,(R u100 Z2681 100)⟩,⟨⟨(R Z627 u69 69),Z3719,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R u91 Z1373 91) u123 123),Z4158,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,(R (R Z2191 u44 44) u59 59),Z2791⟩,⟨⟨(R u1 Z802 1),Z3866,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1560 u27 27),(R Z2381 u126 126),Z2900⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3351,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1027 u5 5),(R Z3976 u126 126),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u100 Z1837 100),Z2547⟩,⟨⟨(R u91 Z506 91),Z3563,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u32 Z1174 32),Z4087,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u71 Z1999 71),Z2703⟩,⟨⟨(R u70 Z668 70),Z3762,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1421,Z2252,Z2817⟩,⟨⟨Z845,Z3895,Z845,Z845⟩,(R u32 Z1601 32),Z2414,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3095,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z858,Z3900,Z858,Z858⟩,(R (R u32 Z1613 32) u64 64),Z2420⟩,⟨⟨(R u71 Z302 71),Z3373,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1035,Z3981,Z1035,Z1035⟩,(R u100 Z1846 100),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u91 Z516 91),Z3570,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨Z1190,Z4115,Z1190,Z1190⟩,Z2005,(R Z2722 u61 61)⟩,⟨⟨(R u70 Z679 70),Z3776,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1451 u61 61),(R u100 Z2257 100),Z2824⟩⟩,⟨⟨⟨Z35,(R (R Z3184 u58 58) u64 64),Z35,Z35⟩,⟨(R Z919 u27 27),Z3924,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1693,(R Z2459 u64 64)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3422,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1071 6),Z4005,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1889,Z2613⟩,⟨⟨Z563,Z3623,Z563,Z563⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4131,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u57 Z2072 57),(R Z2751 u125 125)⟩,⟨⟨(R u71 Z720 71),Z3811,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1481,Z2311,Z2847⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3263 u123 123) u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z957,Z3941,Z957,Z957⟩,Z1746,Z2483⟩,⟨⟨(R u65 Z408 65),Z3469,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1105,Z4025,Z1105,Z1105⟩,(R u70 Z1935 70),(R Z2642 u123 123)⟩,⟨⟨(R (R Z606 u5 5) u45 45),Z3690,(R (R Z606 u5 5) u45 45),(R (R Z606 u5 5) u45 45)⟩,⟨(R u91 Z1350 91),Z4147,(R u91 Z1350 91),(R u91 Z1350 91)⟩,Z2156,Z2768⟩,⟨⟨(R u32 Z758 32),Z3839,(R u32 Z758 32),(R u32 Z758 32)⟩,(R (R (R Z1529 u90 90) u96 96) u126 126),(R Z2353 u45 45),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3323,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z998,Z3965,Z998,Z998⟩,(R u100 Z1826 100),(R u121 Z2516 121)⟩,⟨⟨(R Z468 u90 90),Z3512,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R u71 Z1148 71),Z4045,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u7 Z1971 7),Z2686⟩,⟨⟨(R u6 Z642 6),Z3743,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u32 (R u26 Z1388 26) 32),(R Z4163 u126 126),(R u32 (R u26 Z1388 26) 32),(R u32 (R u26 Z1388 26) 32)⟩,(R Z2196 u59 59),(R Z2804 u126 126)⟩,⟨⟨Z814,Z3876,Z814,Z814⟩,Z1576,Z2390,Z2908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3099 u122 122) u123 123),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z872,Z3904,Z872,Z872⟩,(R u1 Z1649 1),Z2425⟩,⟨⟨(R u71 Z310 71),Z3380,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1043,Z3993,Z1043,Z1043⟩,(R u100 Z1850 100),Z2568⟩,⟨⟨Z528,Z3596,Z528,Z528⟩,⟨(R Z1210 u96 96),Z4119,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R Z2033 u36 36),(R Z2726 u61 61)⟩,⟨⟨(R u7 Z691 7),Z3783,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1457,Z2261,Z2834⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u91 Z929 91),Z3928,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1710,Z2463⟩,⟨⟨(R u1 Z373 1),Z3432,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1077 6),Z4009,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1900 u69 69),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z569,Z3635,Z569,Z569⟩,⟨(R u26 Z1271 26),(R Z4135 u45 45),(R u26 Z1271 26),(R u26 Z1271 26)⟩,(R Z2086 u45 45),Z2755⟩,⟨⟨(R u71 Z727 71),Z3821,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u26 Z1486 26),(R Z2326 u125 125),Z2854⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3307,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z973 u52 52),Z3945,(R Z973 u52 52),(R Z973 u52 52)⟩,(R Z1768 u36 36),Z2487⟩,⟨⟨(R u26 Z424 26),Z3486,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u7 Z1118 7),Z4029,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u70 Z1944 70),Z2674⟩,⟨⟨Z612,Z3708,Z612,Z612⟩,⟨(R u91 Z1356 91),(R Z4151 u126 126),(R u91 Z1356 91),(R u91 Z1356 91)⟩,(R (R Z2166 u105 105) u122 122),Z2777⟩,⟨⟨(R Z786 u96 96),Z3858,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1536 32),Z2359,Z2890⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3328,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1002,Z3969,Z1002,Z1002⟩,(R u100 Z1830 100),(R u121 Z2525 121)⟩,⟨⟨Z478,Z3521,Z478,Z478⟩,⟨(R u71 Z1155 71),Z4080,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1977 7),(R u100 Z2690 100)⟩,⟨⟨(R u6 Z650 6),Z3752,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u32 Z1392 32),(R Z4167 u126 126),(R u32 Z1392 32),(R u32 Z1392 32)⟩,(R (R Z2217 u105 105) u123 123),Z2808⟩,⟨⟨(R u65 Z828 65),Z3880,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1588 32),(R Z2404 u45 45),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3103 u123 123),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z892 u90 90),Z3912,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1661,Z2433⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3386,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1053 u69 69),(R Z3997 u45 45),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1874 u5 5) u45 45),Z2583⟩,⟨⟨(R Z551 u44 44),Z3614,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1216,(R Z4123 u45 45),Z1216,Z1216⟩,(R u100 Z2043 100),Z2736⟩,⟨⟨(R u7 Z700 7),Z3789,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1466,Z2265,Z2838⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3245,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z937,Z3932,Z937,Z937⟩,(R u100 Z1722 100),Z2468⟩,⟨⟨(R u1 Z382 1),Z3439,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1091 70),Z4013,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u6 Z1914 6),Z2624⟩,⟨⟨Z575,Z3645,Z575,Z575⟩,⟨(R u26 Z1283 26),(R Z4139 u45 45),(R u26 Z1283 26),(R u26 Z1283 26)⟩,Z2126,Z2759⟩,⟨⟨Z735,Z3827,Z735,Z735⟩,Z1491,Z2340,Z2858⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3315 u96 96),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z977 u52 52),Z3957,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u100 Z1775 100),(R u57 Z2496 57)⟩,⟨⟨(R u26 Z433 26),Z3498,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u7 Z1126 7),Z4037,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u70 Z1950 70),Z2678⟩,⟨⟨Z619,Z3715,Z619,Z619⟩,⟨(R (R u91 Z1370 91) u123 123),Z4155,(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,Z2170,Z2783⟩,⟨⟨Z792,Z3862,Z792,Z792⟩,(R u32 Z1544 32),Z2368,Z2896⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3337,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1019,Z3973,Z1019,Z1019⟩,(R u100 Z1834 100),(R u121 Z2532 121)⟩,⟨⟨(R Z500 u27 27),Z3545,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R u32 Z1168 32),Z4084,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u71 Z1993 71),Z2695⟩,⟨⟨(R u70 Z661 70),Z3758,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u91 Z1409 91),(R (R Z2222 u105 105) u123 123),Z2813⟩,⟨⟨(R u65 Z835 65),Z3884,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1593 32),Z2411,(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z898,Z3920,Z898,Z898⟩,(R u65 Z1679 65),Z2439⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3412,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1063 6),Z4001,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1881,(R Z2592 u122 122)⟩,⟨⟨Z556,Z3618,Z556,Z556⟩,⟨(R u57 Z1234 57),Z4127,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z2051,Z2745⟩,⟨⟨(R u7 Z706 7),Z3803,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1477 u125 125),(R u100 Z2269 100),Z2843⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3258 u123 123) u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z951,(R Z3936 u126 126),Z951,Z951⟩,(R u100 Z1731 100),Z2475⟩,⟨⟨(R u65 Z396 65),Z3446,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1099 70),Z4021,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u6 Z1921 6),Z2632⟩,⟨⟨Z580,Z3665,Z580,Z580⟩,⟨(R (R u26 Z1293 26) u58 58),Z4143,(R (R u26 Z1293 26) u58 58),(R (R u26 Z1293 26) u58 58)⟩,(R (R Z2141 u44 44) u58 58),Z2764⟩,⟨⟨(R u32 Z749 32),Z3832,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u32 Z1496 32),Z2345,Z2869⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3319,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z988,(R Z3961 u45 45),Z988,Z988⟩,Z1784,(R u57 Z2503 57)⟩,⟨⟨Z443,Z3506,Z443,Z443⟩,⟨(R u71 Z1139 71),Z4041,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u7 Z1962 7),Z2682⟩,⟨⟨(R Z628 u69 69),Z3721,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R u91 Z1374 91) u123 123),Z4159,(R (R u91 Z1374 91) u123 123),(R (R u91 Z1374 91) u123 123)⟩,(R Z2192 u44 44),Z2792⟩,⟨⟨(R u1 Z804 1),Z3868,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u91 Z1571 91),Z2382,Z2902⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3352,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1028 u5 5),Z3977,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u100 Z1838 100),Z2548⟩,⟨⟨Z507,Z3564,Z507,Z507⟩,⟨Z1176,(R Z4088 u126 126),Z1176,Z1176⟩,(R u71 Z2000 71),Z2704⟩,⟨⟨(R u70 Z670 70),Z3763,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1427 u90 90) u96 96),Z2253,Z2819⟩,⟨⟨(R u26 Z847 26),Z3896,(R u26 Z847 26),(R u26 Z847 26)⟩,(R (R u32 Z1609 32) u64 64),Z2415,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314630 ok2314630)
