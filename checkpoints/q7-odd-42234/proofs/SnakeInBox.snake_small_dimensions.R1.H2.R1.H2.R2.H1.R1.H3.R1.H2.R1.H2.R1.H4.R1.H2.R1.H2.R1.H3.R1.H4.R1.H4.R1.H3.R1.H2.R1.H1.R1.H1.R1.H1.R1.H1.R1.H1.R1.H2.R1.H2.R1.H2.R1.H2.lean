import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2473857 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7315742821) (lf 155653) (lf 155653)) (node (lf 6644129827) (lf 12482723847) (lf 6644129827) (lf 6644129827)) (lf 136902151184553) (lf 941365585509941392)) (node (node (lf 253969) (lf 2023651) (lf 253969) (lf 253969)) (node (lf 22542605918217) (lf 136349643374616) (lf 22542605918217) (lf 22542605918217)) (lf 4228341791) (lf 14564270233)) (node (node (lf 7822230218758660702340) (lf 3227925) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12685025453) (lf 138551887888456) (lf 12685025453) (lf 12685025453)) (lf 125908377215173) (lf 14967070927)) (node (node (lf 981871590655615122) (lf 3342685) (lf 981871590655615122) (lf 981871590655615122)) (lf 270245118056103956) (lf 12175328519692063703115) (lf 1062977070777794724))) (node (node (node (lf 1597603) (lf 110016824868412175078228012) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 15704342535) (lf 55528894341157) (lf 55528894341157)) (lf 279256166205636634) (lf 50583239802900)) (node (node (lf 927837191354318982) (lf 1121531562716496056) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128105521160359) (lf 102266661453876) (lf 128105521160359) (lf 128105521160359)) (lf 106115691421881) (lf 122610379350219)) (node (node (lf 118207768879251) (lf 3309861) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702699) (lf 128657491050586) (lf 11879702699) (lf 11879702699)) (lf 98531217785703672605851654) (lf 1810649)) (node (node (lf 12684861595) (lf 1089543) (lf 12684861595) (lf 12684861595)) (lf 34638307581975) (lf 5167996997) (lf 128108608413863))) (node (node (node (lf 1122439) (lf 909415) (lf 1122439) (lf 1122439)) (node (lf 8412526040113556504708) (lf 1572881) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 68723570860085) (lf 47834326425623)) (node (node (lf 5570224147) (lf 2072825) (lf 5570224147) (lf 5570224147)) (node (lf 10994736874783114616866) (lf 119858981978166) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 6644342851) (lf 68725718556701)) (node (node (lf 252219172996694036) (lf 3211577) (lf 252219172996694036) (lf 252219172996694036)) (lf 97318524526761) (lf 8486466157489704943750) (lf 106993846205060452603936802)) (node (node (lf 4228112407) (lf 1572869) (lf 4228112407) (lf 4228112407)) (lf 1107986675685179542) (lf 15906480325) (lf 136904835899593))) (node (node (node (lf 237573) (lf 131407344681134) (lf 237573) (lf 237573)) (node (lf 100616656707747) (lf 16643981329) (lf 100616656707747) (lf 100616656707747)) (lf 106115557138605) (lf 119311441764553)) (node (node (lf 46732801187861) (lf 3211529) (lf 46732801187861) (lf 46732801187861)) (node (lf 1053944579064422562) (lf 13423345736) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 55531042021443) (lf 14832803997)) (node (node (lf 7969822186296669536392) (lf 3342661) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3959840787) (lf 114912455614601) (lf 59380406698020)) (node (node (lf 10805829785) (lf 16643981317) (lf 10805829785) (lf 10805829785)) (lf 101717107974313) (lf 16040730831) (lf 495455339819909162)))) (node (node (node (node (lf 286739) (lf 68726792478821) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 13422362631) (lf 15235063971) (lf 15235063971)) (lf 9150449853405433594024) (lf 5704933395)) (node (node (lf 385055) (lf 16712130743) (lf 385055) (lf 385055)) (node (lf 31338833158153) (lf 102265856147496) (lf 31338833158153) (lf 31338833158153)) (lf 106115691405495) (lf 1794139)) (node (node (lf 30238247673875) (lf 3227927) (lf 30238247673875) (lf 30238247673875)) (node (lf 15906349229) (lf 126458065109076) (lf 15906349229) (lf 15906349229)) (lf 8412670170696942895236) (lf 122610245099727)) (node (node (lf 1286173) (lf 3318163) (lf 1286173) (lf 1286173)) (lf 103915996881045) (lf 120410282221763) (lf 61029808136231))) (node (node (node (lf 172037) (lf 139104127639757) (lf 172037) (lf 172037)) (node (lf 95119098552483) (lf 16912449543) (lf 95119098552483) (lf 95119098552483)) (lf 105016045559979) (lf 121510599237829)) (node (node (lf 401425) (lf 8389492796) (lf 401425) (lf 401425)) (node (lf 128104447385737) (lf 117659824472116) (lf 128104447385737) (lf 128104447385737)) (lf 12953575609) (lf 122060556427466)) (node (node (lf 100615985488019) (lf 3309863) (lf 100615985488019) (lf 100615985488019)) (node (lf 11745452199) (lf 128658162139236) (lf 11745452199) (lf 11745452199)) (lf 127007083520195) (lf 1777825)) (node (node (lf 14832378013) (lf 1089553) (lf 14832378013) (lf 14832378013)) (lf 279253966913847318) (lf 6241787981) (lf 9076870068535266394310))) (node (node (node (lf 1122313) (lf 909359) (lf 1122313) (lf 1122313)) (node (lf 30239321546787) (lf 14227767313) (lf 30239321546787) (lf 30239321546787)) (lf 68723570810909) (lf 47834259308566)) (node (node (lf 10403094675) (lf 16913465536) (lf 10403094675) (lf 10403094675)) (node (lf 129204361732267) (lf 136351656640566) (lf 129204361732267) (lf 129204361732267)) (lf 3615931174303144902723) (lf 12839492372788570325020)) (node (node (lf 88520954929301) (lf 3277117) (lf 88520954929301) (lf 88520954929301)) (lf 797232803100295312) (lf 44535120453641) (lf 15369789603)) (node (node (lf 10805829783) (lf 14227767301) (lf 10805829783) (lf 10805829783)) (lf 31339772813337) (lf 5436465223) (lf 1117020816129425608))) (node (node (node (lf 630829) (lf 7449747505) (lf 630829) (lf 630829)) (node (lf 127005875314855) (lf 92369177608216) (lf 127005875314855) (lf 127005875314855)) (lf 139101174472861) (lf 16711885015)) (node (node (lf 86321931657363) (lf 3195149) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315234859) (lf 15302393956) (lf 7315234859) (lf 7315234859)) (lf 55531042086981) (lf 139103053717661)) (node (node (lf 10404224882845128286226) (lf 3342663) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339638579237) (lf 128107668906181) (lf 128108474425541)) (node (node (lf 12953329821) (lf 139271) (lf 12953329821) (lf 12953329821)) (lf 106115288719513) (lf 14966972615) (lf 131407546245291)))) (node (node (node (node (lf 1204357) (lf 68726792478765) (lf 1204357) (lf 1204357)) (node (lf 1017906985415508131) (lf 14362001415) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 9150449853405299277976) (lf 6107586627)) (node (node (lf 1433745) (lf 1117028512710705334) (lf 1433745) (lf 1433745)) (node (lf 252227970163589128) (lf 117659019165736) (lf 252227970163589128) (lf 252227970163589128)) (lf 106115691372703) (lf 51133398278219)) (node (node (lf 47832447000599) (lf 3244315) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228259887) (lf 119861129461846) (lf 4228259887) (lf 4228259887)) (lf 47833655337027) (lf 1827037)) (node (node (lf 2214830101) (lf 3309923) (lf 2214830101) (lf 2214830101)) (lf 101167217803412) (lf 129206509461699) (lf 60480052314150))) (node (node (node (lf 1220741) (lf 1135037413930598604) (lf 1220741) (lf 1220741)) (node (lf 125905692565667) (lf 11274616849) (lf 125905692565667) (lf 125905692565667)) (lf 104466222637226) (lf 990910679573102740)) (node (node (lf 1450129) (lf 16980484285) (lf 1450129) (lf 1450129)) (node (lf 8560118009301034123428) (lf 128654940913716) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12953559201) (lf 122060489179290)) (node (node (lf 6715326495144419672198) (lf 3309867) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16040452263) (lf 136354877866086) (lf 16040452263) (lf 16040452263)) (lf 118211393151171) (lf 7181475939)) (node (node (lf 8117414157133615939732) (lf 11274616837) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 135802102669463) (lf 7315628109) (lf 9076870068535266164902))) (node (node (node (lf 79791760605864921497911300) (lf 7449960527) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628540153895) (lf 14630469649) (lf 56628540153895) (lf 56628540153895)) (lf 106115557187757) (lf 135804653068439)) (node (node (lf 29138736029715) (lf 3219847) (lf 29138736029715) (lf 29138736029715)) (node (lf 102816082649251) (lf 116560715481146) (lf 102816082649251) (lf 102816082649251)) (lf 13624729795) (lf 14832853149)) (node (node (lf 119307280507017) (lf 3244351) (lf 119307280507017) (lf 119307280507017)) (lf 3691421747) (lf 360328107062231048) (lf 15772442819)) (node (node (lf 14966579355) (lf 14630469637) (lf 14966579355) (lf 14966579355)) (lf 66524279136281) (lf 7449731147) (lf 1117020815994978472))) (node (node (node (lf 1679505) (lf 60480387940400) (lf 1679505) (lf 1679505)) (node (lf 127005875364007) (lf 12886147096) (lf 127005875364007) (lf 127005875364007)) (lf 9298023808194401697964) (lf 136903762043033)) (node (node (lf 117108525670547) (lf 3326221) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094009381) (lf 16913006716) (lf 4094009381) (lf 4094009381)) (lf 112713432342723) (lf 6376087639)) (node (node (lf 102814874558611) (lf 3293515) (lf 102814874558611) (lf 102814874558611)) (lf 29140480991253) (lf 8560226109437932765320) (lf 130307766132933)) (node (node (lf 2617548835) (lf 10200743943) (lf 2617548835) (lf 2617548835)) (lf 136901614297241) (lf 1712209) (lf 131407411765419)))) (node (node (node (node (lf 1335431) (lf 8389501005) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 15301640199) (lf 55528894275619) (lf 55528894275619)) (lf 34638710399003) (lf 51132995624981)) (node (node (lf 1695879) (lf 136905775456441) (lf 1695879) (lf 1695879)) (node (lf 128104447402149) (lf 128654135607336) (lf 128104447402149) (lf 128104447402149)) (lf 864796144299327646) (lf 423388948615282762)) (node (node (lf 84023517438318590189256710) (lf 3277089) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228243495) (lf 136353804124246) (lf 4228243495) (lf 4228243495)) (lf 56630687899719) (lf 14967054497)) (node (node (lf 6241361941) (lf 3187075) (lf 6241361941) (lf 6241361941)) (lf 34638441930791) (lf 1053955576194228418) (lf 135805726957799))) (node (node (node (lf 73735) (lf 1135037413527748780) (lf 73735) (lf 73735)) (node (lf 125906229469349) (lf 12214255633) (lf 125906229469349) (lf 125906229469349)) (lf 104466155389082) (lf 990910679573102740)) (node (node (lf 1812111379) (lf 901182) (lf 1812111379) (lf 1812111379)) (node (lf 8560118009301034107016) (lf 12886392886) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1597507) (lf 51133398294557)) (node (node (lf 7896026205551422750854) (lf 3309873) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3288719405) (lf 138555109113976) (lf 3288719405) (lf 3288719405)) (lf 7896134315035445444742) (lf 6913024067)) (node (node (lf 6375612447) (lf 12214255621) (lf 6375612447) (lf 6375612447)) (lf 135801968320663) (lf 15906480331) (lf 128108608659625))) (node (node (node (lf 7379454313395251101828) (lf 131407411994831) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 88858040197222780681601030) (lf 15435874321) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 103916399665309) (lf 1108004270018969750)) (node (node (lf 46732801122323) (lf 3318163) (lf 46732801122323) (lf 46732801122323)) (node (lf 837765199746654370) (lf 126456320278586) (lf 837765199746654370) (lf 837765199746654370)) (lf 46734143692867) (lf 139103053766861)) (node (node (lf 119309428007061) (lf 3178821) (lf 119309428007061) (lf 119309428007061)) (lf 3959873587) (lf 114912455614661) (lf 59930162520101)) (node (node (lf 8191210140627843104918) (lf 15435874309) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 66524279021593) (lf 4058707078566841499718) (lf 61030076801099))) (node (node (node (lf 1417373) (lf 811091) (lf 1417373) (lf 1417373)) (node (lf 8486322024707362447494) (lf 119856968712216) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9298023808193998979228) (lf 136903762026697)) (node (node (lf 117110136316053) (lf 3260687) (lf 117110136316053) (lf 117110136316053)) (node (lf 11611234469) (lf 125357748158536) (lf 11611234469) (lf 11611234469)) (lf 125907840311491) (lf 6376054863)) (node (node (lf 120407194820755) (lf 3342673) (lf 120407194820755) (lf 120407194820755)) (lf 33538661720085) (lf 1663051) (lf 1062977070778040516)) (node (node (lf 2886000675) (lf 12080021511) (lf 2886000675) (lf 2886000675)) (lf 101716973658265) (lf 114912858317001) (lf 1071986469458493610))))) (node (node (node (node (node (lf 286725) (lf 8389501035) (lf 286725) (lf 286725)) (node (lf 3615787041520735256611) (lf 12483354682) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 136902151184537) (lf 5839167571)) (node (node (lf 385041) (lf 2015458) (lf 385041) (lf 385041)) (node (lf 26940786663433) (lf 138548666662936) (lf 26940786663433) (lf 26940786663433)) (lf 4228309039) (lf 16711884953)) (node (node (lf 7822230220957683957892) (lf 3277077) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 15906250925) (lf 117661971955796) (lf 15906250925) (lf 15906250925)) (lf 125908377247941) (lf 14967070879)) (node (node (lf 981886983952629915) (lf 3162463) (lf 981886983952629915) (lf 981886983952629915)) (lf 270246767524872212) (lf 113813212455107) (lf 1892455))) (node (node (node (lf 873787397950718084) (lf 139104127639781) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88253503491431971867082756) (lf 15704580202) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 279256166205571098) (lf 46734747664404)) (node (node (lf 1187857) (lf 2072701) (lf 1187857) (lf 1187857)) (node (lf 97318121808009) (lf 12886376500) (lf 97318121808009) (lf 97318121808009)) (lf 106115691421857) (lf 122610379350171)) (node (node (lf 100615985504407) (lf 3162407) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879702695) (lf 136354072559706) (lf 11879702695) (lf 11879702695)) (lf 98531217821735768159698950) (lf 1810641)) (node (node (lf 14832345243) (lf 1106053) (lf 14832345243) (lf 14832345243)) (lf 279253966913945638) (lf 6241755211) (lf 135805726941383))) (node (node (node (lf 1237127) (lf 7449927759) (lf 1237127) (lf 1237127)) (node (lf 8412526040113757855876) (lf 1573009) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 68723570860077) (lf 52232641372183)) (node (node (lf 5570256915) (lf 16980582593) (lf 5570256915) (lf 5570256915)) (node (lf 10994736881380318609451) (lf 125356540198966) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 5033746499) (lf 12839352759550854397980)) (node (node (lf 252215324504653832) (lf 3309881) (lf 252215324504653832) (lf 252215324504653832)) (lf 106114751783085) (lf 1646665) (lf 15504023779)) (node (node (lf 6375596055) (lf 1572997) (lf 6375596055) (lf 6375596055)) (lf 1107989974220062870) (lf 15906611405) (lf 136904835899561))) (node (node (node (lf 368645) (lf 131407076245678) (lf 368645) (lf 368645)) (node (lf 127004935774371) (lf 16644186232) (lf 127004935774371) (lf 127004935774371)) (lf 106115557138589) (lf 136903762043093)) (node (node (lf 83417800140907063963435012) (lf 3227913) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1417261) (lf 14228652116) (lf 1417261) (lf 1417261)) (lf 46734412161093) (lf 16980353229)) (node (node (lf 7969822190145161576584) (lf 3162439) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 92484965266054652776169490) (lf 128107668906183) (lf 55531914428452)) (node (node (lf 12953329823) (lf 16644087928) (lf 12953329823) (lf 12953329823)) (lf 101717107974297) (lf 13893198023) (lf 486447590205374506)))) (node (node (node (node (lf 548883) (lf 59930565189709) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 13422878792) (lf 11476983971) (lf 11476983971)) (lf 9150449853405433594008) (lf 6107619411)) (node (node (lf 647215) (lf 16577781975) (lf 647215) (lf 647215)) (node (lf 2066251531580122365960) (lf 12886278184) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 106115691405487) (lf 52233044189267)) (node (node (lf 47830433718291) (lf 3277079) (lf 47830433718291) (lf 47830433718291)) (node (lf 8707709976289488486564) (lf 128657088397396) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8412670172895966150788) (lf 122610245099679)) (node (node (lf 1946378261) (lf 3342687) (lf 1946378261) (lf 1946378261)) (lf 846777897163456660) (lf 129206375243971) (lf 60480052543558))) (node (node (node (lf 303109) (lf 139104127639725) (lf 303109) (lf 303109)) (node (lf 99517145063587) (lf 16912539772) (lf 99517145063587) (lf 99517145063587)) (lf 105016045559963) (lf 119311307415701)) (node (node (lf 663569) (lf 8389361724) (lf 663569) (lf 663569)) (node (lf 128105521225897) (lf 119858847760436) (lf 128105521225897) (lf 128105521225897)) (lf 12953575585) (lf 122060556427418)) (node (node (lf 118208171532435) (lf 3162411) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819226795) (lf 136354743648356) (lf 12819226795) (lf 12819226795)) (lf 118211393167559) (lf 999920078052524192)) (node (node (lf 12684861589) (lf 1187973) (lf 12684861589) (lf 12684861589)) (lf 279253416822489110) (lf 7315529805) (lf 9076870068535266394278))) (node (node (node (lf 40134926082057) (lf 7449960551) (lf 40134926082057) (lf 40134926082057)) (node (lf 56627600613411) (lf 14228267092) (lf 56627600613411) (lf 56627600613411)) (lf 11658617006051033448476) (lf 51682885550102)) (node (node (lf 10403111059) (lf 3162371) (lf 10403111059) (lf 10403111059)) (node (lf 102815948431523) (lf 138550679928886) (lf 102815948431523) (lf 102815948431523)) (lf 13356277955) (lf 14832853205)) (node (node (lf 84122774184073) (lf 3309885) (lf 84122774184073) (lf 84122774184073)) (lf 864788446912544912) (lf 44535120437257) (lf 15772475619)) (node (node (lf 12819112095) (lf 14228168788) (lf 12819112095) (lf 12819112095)) (lf 66524279136309) (lf 6376005711) (lf 1117020816129425576))) (node (node (node (lf 9887797121271134814212) (lf 7315529777) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 100617059360931) (lf 98966247473176) (lf 100617059360931) (lf 100617059360931)) (lf 139100905971885) (lf 14564384921)) (node (node (lf 99516071190675) (lf 3244301) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288703013) (lf 15436611686) (lf 3288703013) (lf 3288703013)) (lf 97926090784102505085681668) (lf 9298154428528259072156)) (node (node (lf 10404368998033204142098) (lf 3162443) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339638579221) (lf 128106595131529) (lf 128108474425509)) (node (node (lf 12953329817) (lf 1187847) (lf 12953329817) (lf 12953329817)) (lf 136902151184567) (lf 16040714439) (lf 130307900137643)))) (node (node (node (node (lf 1335429) (lf 8389501029) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 14362402902) (lf 1351717) (lf 1351717)) (lf 1531963) (lf 6107586579)) (node (node (lf 1695889) (lf 2039929) (lf 1695889) (lf 1695889)) (node (lf 252227970163572744) (lf 119858042454056) (lf 252227970163572744) (lf 252227970163572744)) (lf 105015911309487) (lf 51133398278171)) (node (node (lf 47832446984211) (lf 3277083) (lf 47832446984211) (lf 47832446984211)) (node (lf 7449485359) (lf 125358687682646) (lf 7449485359) (lf 7449485359)) (lf 56629748359235) (lf 14967087265)) (node (node (lf 4093911069) (lf 3309933) (lf 4093911069) (lf 4093911069)) (lf 103366241058964) (lf 129207314800843) (lf 495452590436827174))) (node (node (node (lf 1351813) (lf 1135037413930598572) (lf 1351813) (lf 1351813)) (node (lf 125906229436579) (lf 11275477032) (lf 125906229436579) (lf 125906229436579)) (lf 104466222637210) (lf 120960776315028)) (node (node (lf 1712273) (lf 139104060407996) (lf 1712273) (lf 1712273)) (node (lf 8560081976655523119240) (lf 136351522422836) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12953526433) (lf 1810525)) (node (node (lf 7895918115861830975622) (lf 3178801) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040583343) (lf 138553901154406) (lf 16040583343) (lf 16040583343)) (lf 127007486173379) (lf 6778806339)) (node (node (lf 1302559) (lf 11275378728) (lf 1302559) (lf 1302559)) (lf 105015642742935) (lf 14027432139) (lf 9076870067985174806694))) (node (node (node (lf 110512261243017) (lf 7449960495) (lf 110512261243017) (lf 110512261243017)) (node (lf 56628003266595) (lf 14630920282) (lf 56628003266595) (lf 56628003266595)) (lf 106115557187741) (lf 1108007568621101254)) (node (node (lf 46730922074131) (lf 3227907) (lf 46730922074131) (lf 46730922074131)) (node (lf 129204361715875) (lf 117660227125306) (lf 129204361715875) (lf 129204361715875)) (lf 15235342531) (lf 121510733455565)) (node (node (lf 88520954912905) (lf 3277119) (lf 88520954912905) (lf 88520954912905)) (lf 3959857203) (lf 40136872591368) (lf 15772442787)) (node (node (lf 12819095703) (lf 14630821978) (lf 12819095703) (lf 12819095703)) (lf 31339638497305) (lf 6375989319) (lf 1925227))) (node (node (node (lf 1286277) (lf 60480387940400) (lf 1286277) (lf 1286277)) (node (lf 6715398561535624495238) (lf 109961363914776) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9298023808194401697948) (lf 14564368585)) (node (node (lf 117110136283283) (lf 3162383) (lf 117110136283283) (lf 117110136283283)) (node (lf 7315234853) (lf 116561655005256) (lf 7315234853) (lf 7315234853)) (lf 117111478853827) (lf 52232909938719)) (node (node (lf 120407060603027) (lf 3342667) (lf 120407060603027) (lf 120407060603027)) (lf 33538930286629) (lf 8560262138234951729288) (lf 130307766132901)) (node (node (lf 2885984291) (lf 10201653272) (lf 2885984291) (lf 2885984291)) (lf 106115288703145) (lf 5436465225) (lf 129207851638955)))) (node (node (node (node (lf 1597575) (lf 8389500973) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 15301927012) (lf 29140078370853) (lf 29140078370853)) (lf 34638576115755) (lf 46734814781461)) (node (node (lf 1433759) (lf 16712016089) (lf 1433759) (lf 1433759)) (node (lf 101716705222823) (lf 136350717116456) (lf 101716705222823) (lf 101716705222823)) (lf 864796144299262110) (lf 423388948615282714)) (node (node (lf 84023517546408279781031942) (lf 3178789) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7449468967) (lf 138552827412566) (lf 7449468967) (lf 7449468967)) (lf 56630687883331) (lf 1827025)) (node (node (lf 6241624093) (lf 3219847) (lf 6241624093) (lf 6241624093)) (lf 34638441930775) (lf 1053962173398221003) (lf 131407277777063))) (node (node (node (lf 188423) (lf 1957999) (lf 188423) (lf 188423)) (node (lf 125906229502117) (lf 12215001142) (lf 125906229502117) (lf 125906229502117)) (lf 1548349) (lf 1761367)) (node (node (lf 5570207763) (lf 770110) (lf 5570207763) (lf 5570207763)) (node (lf 1400875) (lf 109963377180726) (lf 1400875) (lf 1400875)) (lf 4765294659) (lf 68725718605901)) (node (node (lf 1253401) (lf 3326257) (lf 1253401) (lf 1253401)) (lf 3288719401) (lf 8486430125394151096454) (lf 6913024035)) (node (node (lf 2080595991) (lf 12214902838) (lf 2080595991) (lf 2080595991)) (lf 855785096552431766) (lf 14027432133) (lf 136904835915977))) (node (node (node (lf 237585) (lf 131407411994799) (lf 237585) (lf 237585)) (node (lf 88859811084653856798556166) (lf 15436226662) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 139100906021045) (lf 9076798002144061472918)) (node (node (lf 29139004497941) (lf 3326211) (lf 29139004497941) (lf 29139004497941)) (node (lf 1053937981860438178) (lf 128655343566906) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55530236715075) (lf 139103053766813)) (node (node (lf 6789122479188201341064) (lf 3195205) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3691405347) (lf 128106595147973) (lf 55531981545509)) (node (node (lf 1318945) (lf 15436128358) (lf 1318945) (lf 1318945)) (lf 11511025036863824265240) (lf 14027448523) (lf 61030076801067))) (node (node (node (lf 1679517) (lf 811059) (lf 1679517) (lf 1679517)) (node (lf 8486322024707295297670) (lf 125354526933016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1564735) (lf 119311307448473)) (node (node (lf 117110136348821) (lf 3293455) (lf 117110136348821) (lf 117110136348821)) (node (lf 12684992683) (lf 126457259802696) (lf 12684992683) (lf 12684992683)) (lf 125908377182403) (lf 6376054815)) (node (node (lf 120409073901723) (lf 3178845) (lf 120409073901723) (lf 120409073901723)) (lf 270246767524986916) (lf 50033081278531) (lf 1062977070778040484)) (node (node (lf 3422871587) (lf 12080701492) (lf 3422871587) (lf 3422871587)) (lf 136901614280873) (lf 14027448525) (lf 1062978719843958954))))) (node (node (node (node (node (lf 548869) (lf 7315742797) (lf 548869) (lf 548869)) (node (lf 11208532131) (lf 1572871) (lf 11208532131) (lf 11208532131)) (lf 136901614182553) (lf 6107603027)) (node (node (lf 647185) (lf 16712130791) (lf 647185) (lf 647185)) (node (lf 31339370061861) (lf 98967321215016) (lf 31339370061861) (lf 31339370061861)) (lf 4228309023) (lf 136903761928345)) (node (node (lf 7822230220957885309060) (lf 3162391) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12684992677) (lf 119860995244116) (lf 12684992677) (lf 12684992677)) (lf 7822338331541218279556) (lf 14967038159)) (node (node (lf 981886983818403986) (lf 3211615) (lf 981886983818403986) (lf 981886983818403986)) (lf 103916265447589) (lf 120410416455883) (lf 61029808365639))) (node (node (node (lf 1089541) (lf 130307900350669) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 16643981319) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 270248416591036442) (lf 414377900465750036)) (node (node (lf 139273) (lf 68726792364093) (lf 139273) (lf 139273)) (node (lf 128104984289445) (lf 109963242962996) (lf 128104984289445) (lf 128104984289445)) (lf 12953575613) (lf 121510733373595)) (node (node (lf 118208171548823) (lf 3211559) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819243183) (lf 138553095848026) (lf 12819243183) (lf 12819243183)) (lf 113812943986883) (lf 1810593)) (node (node (lf 10805813397) (lf 139269) (lf 10805813397) (lf 10805813397)) (lf 279253966913945622) (lf 7315497035) (lf 135805726941351))) (node (node (node (lf 1368199) (lf 7449927727) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 13422362641) (lf 1368103) (lf 1368103)) (lf 68723570860061) (lf 51682885648454)) (node (node (lf 3025491222364862709779) (lf 2072769) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 96218878664867) (lf 126456051843126) (lf 96218878664867) (lf 96218878664867)) (lf 5570617411) (lf 12839492372788973043740)) (node (node (lf 252219172996694024) (lf 3178813) (lf 252219172996694024) (lf 252219172996694024)) (lf 106114751783081) (lf 44535120453701) (lf 15772459235)) (node (node (lf 6375858207) (lf 13422362629) (lf 6375858207) (lf 6375858207)) (lf 1515577) (lf 8707854109071898132676) (lf 128108474212521))) (node (node (node (lf 368669) (lf 7449976913) (lf 368669) (lf 368669)) (node (lf 100617059377319) (lf 16912449553) (lf 100617059377319) (lf 100617059377319)) (lf 139101174472885) (lf 119311441764505)) (node (node (lf 83418980732527781374738436) (lf 3293449) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3020251173) (lf 14362869846) (lf 3020251173) (lf 3020251173)) (lf 55530505183301) (lf 16980353181)) (node (node (lf 7969822190145161560200) (lf 3211591) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1482805) (lf 128106595147913) (lf 59380406452260)) (node (node (lf 106113677893785) (lf 16912449541) (lf 106113677893785) (lf 106113677893785)) (lf 136901614297269) (lf 14966972619) (lf 495454789460115498)))) (node (node (node (node (lf 548899) (lf 59930565189677) (lf 548899) (lf 548899)) (node (lf 15235080355) (lf 14227767303) (lf 15235080355) (lf 15235080355)) (lf 9150418326558640242840) (lf 5839151171)) (node (node (lf 9961593105864873607174) (lf 16577781943) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 252227970163589156) (lf 109962437656616) (lf 252227970163589156) (lf 252227970163589156)) (lf 106115691405471) (lf 52233044189259)) (node (node (lf 30238650343447) (lf 3162395) (lf 30238650343447) (lf 30238650343447)) (node (lf 1433647) (lf 136353669906516) (lf 1433647) (lf 1433647)) (lf 8412670172896167501956) (lf 1004422578034032798)) (node (node (lf 4093878299) (lf 3195235) (lf 4093878299) (lf 4093878299)) (lf 103366442524836) (lf 129207314784459) (lf 60480052543526))) (node (node (node (lf 565253) (lf 139104127590605) (lf 565253) (lf 565253)) (node (lf 125905424130211) (lf 10200743953) (lf 125905424130211) (lf 125905424130211)) (lf 103916399583387) (lf 121510330671253)) (node (node (lf 1187977) (lf 68726725247036) (lf 1187977) (lf 1187977)) (node (lf 128104984289417) (lf 125356405981236) (lf 128104984289417) (lf 128104984289417)) (lf 12953559225) (lf 999920078253801626)) (node (node (lf 118209782145171) (lf 3195179) (lf 118209782145171) (lf 118209782145171)) (node (lf 16040452267) (lf 138553766936676) (lf 16040452267) (lf 16040452267)) (lf 127007486189767) (lf 1859683)) (node (node (lf 14832345237) (lf 10200743941) (lf 14832345237) (lf 14832345237)) (lf 105015777091735) (lf 6241755205) (lf 8781695141208057757862))) (node (node (node (lf 79790579942186610048679940) (lf 61030076833871) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 30239724216359) (lf 14362001425) (lf 30239724216359) (lf 30239724216359)) (lf 11658900734477227884572) (lf 122610110881991)) (node (node (lf 84672462880915) (lf 3187075) (lf 84672462880915) (lf 84672462880915)) (node (lf 129204227498147) (lf 12886425658) (lf 129204227498147) (lf 129204227498147)) (lf 13624713411) (lf 14832853197)) (node (node (lf 101715094462613) (lf 3162431) (lf 101715094462613) (lf 101715094462613)) (lf 864788446912512144) (lf 43985364631620) (lf 15504007363)) (node (node (lf 10671579287) (lf 14362001413) (lf 10671579287) (lf 10671579287)) (lf 31339772715033) (lf 7449747535) (lf 1049465172316979368))) (node (node (node (lf 1286289) (lf 7382859856) (lf 1286289) (lf 1286289)) (node (lf 127005338427555) (lf 100065759117336) (lf 127005338427555) (lf 127005338427555)) (lf 139100905971869) (lf 136903762043081)) (node (node (lf 117108257235091) (lf 3260685) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094042157) (lf 15705047146) (lf 4094042157) (lf 4094042157)) (lf 97926681079912863791333380) (lf 1826911)) (node (node (lf 102815008792731) (lf 3195211) (lf 102815008792731) (lf 102815008792731)) (lf 33538661834789) (lf 8560262142083443769540) (lf 130307497681093)) (node (node (lf 7084274890716363292816) (lf 1105937) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 101717107875993) (lf 16040845519) (lf 131407411962059)))) (node (node (node (node (lf 1597573) (lf 7315693645) (lf 1597573) (lf 1597573)) (node (lf 29139809902627) (lf 14630469639) (lf 29139809902627) (lf 29139809902627)) (lf 34638710399027) (lf 1744981)) (node (node (lf 1302663) (lf 16712130793) (lf 1302663) (lf 1302663)) (node (lf 97318121824421) (lf 125355600674856) (lf 97318121824421) (lf 97318121824421)) (lf 105015911309471) (lf 52232909905995)) (node (node (lf 47832447049751) (lf 3178785) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228243499) (lf 126458199326806) (lf 4228243499) (lf 4228243499)) (lf 47834058006599) (lf 14967054545)) (node (node (lf 6241394717) (lf 3285391) (lf 6241394717) (lf 6241394717)) (lf 846777897163456660) (lf 129207314768067) (lf 128108608643271))) (node (node (node (lf 1613957) (lf 1067481769849749676) (lf 1613957) (lf 1613957)) (node (lf 99517413531813) (lf 12080021521) (lf 99517413531813) (lf 99517413531813)) (lf 855787295844155546) (lf 118761551593620)) (node (node (lf 1204243) (lf 7449862207) (lf 1204243) (lf 1204243)) (node (lf 8560118005452542083208) (lf 138550545711156) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12953460897) (lf 51133398294605)) (node (node (lf 7896026202252887867526) (lf 3211569) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8781505959783715651750) (lf 136355146301546) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127008023044291) (lf 6778806307)) (node (node (lf 2214846487) (lf 12080021509) (lf 2214846487) (lf 2214846487)) (lf 135802505322663) (lf 13758980293) (lf 136904835916005))) (node (node (node (lf 6198790635083801870468) (lf 7449927759) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 56628540137507) (lf 15301640209) (lf 56628540137507) (lf 56628540137507)) (lf 139101174472891) (lf 999917878962077846)) (node (node (lf 29139004465171) (lf 3260675) (lf 29139004465171) (lf 29139004465171)) (node (lf 129205167055019) (lf 119859250413626) (lf 129205167055019) (lf 129205167055019)) (lf 1017924579749298371) (lf 139103053766869)) (node (node (lf 101715631349909) (lf 3309887) (lf 101715631349909) (lf 101715631349909)) (lf 3557187619) (lf 43985364631560) (lf 8634112179769926238370)) (node (node (lf 14966579351) (lf 15301640197) (lf 14966579351) (lf 14966579351)) (lf 66524279119913) (lf 7449731143) (lf 61030211084331))) (node (node (node (lf 1417349) (lf 7382630448) (lf 1417349) (lf 1417349)) (node (lf 8486285992611741450374) (lf 116558433779736) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9298023808194401632412) (lf 16711885013)) (node (node (lf 99516339658901) (lf 3211535) (lf 99516339658901) (lf 99516339658901)) (node (lf 7315365933) (lf 117661166649416) (lf 7315365933) (lf 7315365933)) (lf 125907571876035) (lf 6376087631)) (node (node (lf 120409073885339) (lf 3178833) (lf 120409073885339) (lf 120409073885339)) (lf 33538930286613) (lf 8560262142083443769480) (lf 128108474179749)) (node (node (lf 3422855203) (lf 11274616839) (lf 3422855203) (lf 3422855203)) (lf 106115288703129) (lf 5436448841) (lf 1071986469458690250)))) (node (node (node (node (lf 1335443) (lf 68726792429645) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 15435874311) (lf 55528357437477) (lf 55528357437477)) (lf 34638576115739) (lf 51132995510293)) (node (node (lf 1695903) (lf 16712016057) (lf 1695903) (lf 1695903)) (node (lf 97318121824393) (lf 138549740404776) (lf 97318121824393) (lf 97318121824393)) (lf 864796144030826654) (lf 414381199000682522)) (node (node (lf 87421443301523) (lf 3195173) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449600047) (lf 125358956118106) (lf 7449600047) (lf 7449600047)) (lf 56630687948871) (lf 1826977)) (node (node (lf 10805813403) (lf 57349) (lf 10805813403) (lf 10805813403)) (lf 34638307680295) (lf 1679437) (lf 135805324288199))) (node (node (node (lf 319495) (lf 7449960551) (lf 319495) (lf 319495)) (node (lf 6641602578041397330052) (lf 12482723857) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 33539064504365) (lf 52232641470535)) (node (node (lf 1812127763) (lf 7382745150) (lf 1812127763) (lf 1812127763)) (node (lf 58827831861283) (lf 116560447045686) (lf 58827831861283) (lf 58827831861283)) (lf 5033730115) (lf 68725718605853)) (node (node (lf 13745439023113) (lf 3277107) (lf 13745439023113) (lf 13745439023113)) (lf 3288703017) (lf 8486466154191170060422) (lf 7181459523)) (node (node (lf 4228112411) (lf 12482723845) (lf 4228112411) (lf 4228112411)) (lf 1107989974287311014) (lf 15906513101) (lf 136904835915945))) (node (node (node (lf 368657) (lf 131407344877774) (lf 368657) (lf 368657)) (node (lf 88859811120685952352403462) (lf 15704342545) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 139100906021037) (lf 1108007568553853078)) (node (node (lf 46731190542357) (lf 3350935) (lf 46731190542357) (lf 46731190542357)) (node (lf 1053944579064430763) (lf 136351925076026) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 46734412128323) (lf 14832804045)) (node (node (lf 7969714099905612644488) (lf 3227973) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3691405331) (lf 110514274869385) (lf 59930162274341)) (node (node (lf 1297054836638056464) (lf 15704342533) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 11511308765289750265880) (lf 14027448519) (lf 495455339820105802))) (node (node (node (lf 1679533) (lf 679987) (lf 1679533) (lf 1679533)) (node (lf 1384489) (lf 126454038577176) (lf 1384489) (lf 1384489)) (lf 4228341815) (lf 136903762026649)) (node (node (lf 6641530511650192507012) (lf 3326223) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 15906218155) (lf 128656283091016) (lf 15906218155) (lf 15906218155)) (lf 117111747322053) (lf 12913148743045081579550)) (node (node (lf 120409073868947) (lf 3195229) (lf 120409073868947) (lf 120409073868947)) (lf 270246767524986900) (lf 12175256455500821782594) (lf 1044961022799544484)) (node (node (lf 6644097059) (lf 12214255623) (lf 6644097059) (lf 6644097059)) (lf 136901614280857) (lf 14027448521) (lf 1071985919098699946))))) (node (node (node (node (node (lf 286727) (lf 7315742765) (lf 286727) (lf 286727)) (node (lf 11476967587) (lf 1572999) (lf 11476967587) (lf 11476967587)) (lf 7084382990303170461848) (lf 5704933443)) (node (node (lf 253959) (lf 16712130775) (lf 253959) (lf 253959)) (node (lf 26940786647049) (lf 100066832859176) (lf 26940786647049) (lf 26940786647049)) (lf 11732412989545260630046) (lf 9150562459341049888920)) (node (node (lf 1237015) (lf 3211543) (lf 1237015) (lf 1237015)) (node (lf 15906218149) (lf 125358553464916) (lf 15906218149) (lf 15906218149)) (lf 8412634141899923931268) (lf 14967038111)) (node (node (lf 981886983952621714) (lf 3277151) (lf 981886983952621714) (lf 981886983952621714)) (lf 103916265447573) (lf 129206509478091) (lf 56631493189671))) (node (node (node (lf 73733) (lf 130307900350637) (lf 73733) (lf 73733)) (node (lf 88255274414894044026257412) (lf 16644104312) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 279255615845777434) (lf 50583239688212)) (node (node (lf 270353) (lf 8389492828) (lf 270353) (lf 270353)) (node (lf 128105521160357) (lf 116560312827956) (lf 128105521160357) (lf 128105521160357)) (lf 106115691389105) (lf 122610245001371)) (node (node (lf 118209782161559) (lf 3227943) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040468655) (lf 126459138850916) (lf 16040468655) (lf 16040468655)) (lf 118210990497987) (lf 1777873)) (node (node (lf 12684894365) (lf 1187845) (lf 12684894365) (lf 12684894365)) (lf 252231819058266134) (lf 5436448837) (lf 135805189808295))) (node (node (node (lf 1630343) (lf 909391) (lf 1630343) (lf 1630343)) (node (lf 25841275035683) (lf 13422960712) (lf 25841275035683) (lf 25841275035683)) (lf 68723570810925) (lf 51682885648406)) (node (node (lf 10134659219) (lf 2040001) (lf 10134659219) (lf 10134659219)) (node (lf 102816082665643) (lf 128655075131446) (lf 102816082665643) (lf 102816082665643)) (lf 6644359235) (lf 12839492372788972978204)) (node (node (lf 252219172996677640) (lf 3195197) (lf 252219172996677640) (lf 252219172996677640)) (lf 106114751766697) (lf 40136939708425) (lf 15369789635)) (node (node (lf 10805829787) (lf 13422862408) (lf 10805829787) (lf 10805829787)) (lf 31339772813353) (lf 1695823) (lf 136904835670185))) (node (node (node (lf 630813) (lf 7449976881) (lf 630813) (lf 630813)) (node (lf 127005338443943) (lf 16912621692) (lf 127005338443943) (lf 127005338443943)) (lf 139101174472877) (lf 14564384969)) (node (node (lf 83418980840616371454885892) (lf 3178765) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4094009387) (lf 14631305306) (lf 4094009387) (lf 4094009387)) (lf 55531042054213) (lf 139103053717709)) (node (node (lf 1269787) (lf 3227975) (lf 1269787) (lf 1269787)) (lf 33538930286643) (lf 128107132035269) (lf 130307766132963)) (node (node (lf 10805813401) (lf 16912523388) (lf 10805813401) (lf 10805813401)) (lf 106115288719529) (lf 16040714443) (lf 131407546245323)))) (node (node (node (node (lf 9518817198302440767492) (lf 68726792478797) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15235113123) (lf 14228185172) (lf 15235113123) (lf 15235113123)) (lf 9150449853405433495704) (lf 5839151123)) (node (node (lf 1302673) (lf 16577650871) (lf 1302673) (lf 1302673)) (node (lf 252224121671548936) (lf 116559507521576) (lf 252224121671548936) (lf 252224121671548936)) (lf 106115691372719) (lf 52233044189211)) (node (node (lf 47830836387863) (lf 3195163) (lf 47830836387863) (lf 47830836387863)) (node (lf 3288719399) (lf 138552693194836) (lf 3288719399) (lf 3288719399)) (lf 1630279) (lf 14967087313)) (node (node (lf 6241361947) (lf 3228003) (lf 6241361947) (lf 6241361947)) (lf 103366442524820) (lf 120410416439491) (lf 56631426072614))) (node (node (node (lf 1122437) (lf 139104127590573) (lf 1122437) (lf 1122437)) (node (lf 99517413499043) (lf 10201735192) (lf 99517413499043) (lf 99517413499043)) (lf 105015911211163) (lf 120960776315076)) (node (node (lf 1319057) (lf 16980484317) (lf 1319057) (lf 1319057)) (node (lf 6789194545579406164104) (lf 126455917625396) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12953559217) (lf 120960977551514)) (node (node (lf 118209782210711) (lf 3244331) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819226791) (lf 128658296356966) (lf 12819226791) (lf 12819226791)) (lf 127008023060679) (lf 6913040483)) (node (node (lf 14832607389) (lf 10201636888) (lf 14832607389) (lf 14832607389)) (lf 101717107859607) (lf 7315497029) (lf 9076843046387410583718))) (node (node (node (lf 79791760533807327459983364) (lf 61030076833839) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628003282983) (lf 14362484822) (lf 56628003282983) (lf 56628003282983)) (lf 106115557187765) (lf 122609976533143)) (node (node (lf 1220629) (lf 3195139) (lf 1220629) (lf 1220629)) (node (lf 129205167038635) (lf 109963645616186) (lf 129205167038635) (lf 129205167038635)) (lf 15235326147) (lf 16980353243)) (node (node (lf 119307280507029) (lf 3211583) (lf 119307280507029) (lf 119307280507029)) (lf 864788446778294416) (lf 360328107062231048) (lf 15504007331)) (node (node (lf 12819095707) (lf 14362386518) (lf 12819095707) (lf 12819095707)) (lf 66524279136297) (lf 6375989323) (lf 1117020816129196200))) (node (node (node (lf 1417361) (lf 7382859824) (lf 1417361) (lf 1417361)) (node (lf 127005875298467) (lf 102264782405656) (lf 127005875298467) (lf 127005875298467)) (lf 7084401006900703232156) (lf 119311441666201)) (node (node (lf 99516339626131) (lf 3293453) (lf 99516339626131) (lf 99516339626131)) (node (lf 7315267629) (lf 16644571256) (lf 7315267629) (lf 7315267629)) (lf 97926681115943859833552900) (lf 52232909938767)) (node (node (lf 120407194837147) (lf 3244363) (lf 120407194837147) (lf 120407194837147)) (lf 33538661834773) (lf 7969930299079227113608) (lf 125909316706469)) (node (node (lf 1335331) (lf 1187975) (lf 1335331) (lf 1335331)) (lf 136901614297257) (lf 8781650092566125297862) (lf 131407411962027)))) (node (node (node (node (lf 1204359) (lf 7315693613) (lf 1204359) (lf 1204359)) (node (lf 55528088969251) (lf 14630838362) (lf 55528088969251) (lf 55528088969251)) (lf 34638710399019) (lf 51132995625029)) (node (node (lf 1433735) (lf 136905775456473) (lf 1433735) (lf 1433735)) (node (lf 101716168335525) (lf 126455112319016) (lf 101716168335525) (lf 101716168335525)) (lf 864796144299327662) (lf 52232909905947)) (node (node (lf 84022336846697872777953286) (lf 3211553) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7449468971) (lf 128657222615126) (lf 7449468971) (lf 7449468971)) (lf 56630151028807) (lf 1827033)) (node (node (lf 4093878293) (lf 3252619) (lf 4093878293) (lf 4093878293)) (lf 1499191) (lf 981897982156300482) (lf 128108608643239))) (node (node (node (lf 1105927) (lf 1135037413930401964) (lf 1105927) (lf 1105927)) (node (lf 125905692598437) (lf 12080783412) (lf 125905692598437) (lf 125905692598437)) (lf 103366643761306) (lf 120960574849172)) (node (node (lf 1543675923) (lf 901214) (lf 1543675923) (lf 1543675923)) (node (lf 8560118009301034123400) (lf 102266795671606) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7121298999747529801888) (lf 68725718605909)) (node (node (lf 7896026205551489900678) (lf 3244337) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1450033) (lf 138554169589866) (lf 1450033) (lf 1450033)) (lf 127008023109831) (lf 7181492323)) (node (node (lf 4228128799) (lf 12080685108) (lf 4228128799) (lf 4228128799)) (lf 135802505322647) (lf 14832738507) (lf 128108608659657))) (node (node (node (lf 7379382255801213173892) (lf 7449927727) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 56628540203047) (lf 15302008932) (lf 56628540203047) (lf 56628540203047)) (lf 103916399665325) (lf 1108007568621101206)) (node (node (lf 46731190509587) (lf 3293443) (lf 46731190509587) (lf 46731190509587)) (node (lf 129205167022243) (lf 125356808634426) (lf 129205167022243) (lf 129205167022243)) (lf 1613893) (lf 121510733455517)) (node (node (lf 119307280490633) (lf 3350935) (lf 119307280490633) (lf 119307280490633)) (lf 3557187603) (lf 43985364615176) (lf 1876069)) (node (node (lf 14966841503) (lf 15301910628) (lf 14966841503) (lf 14966841503)) (lf 66524279119897) (lf 7449862223) (lf 59930565173291))) (node (node (node (lf 1679493) (lf 7248412720) (lf 1679493) (lf 1679493)) (node (lf 8486322021408760414342) (lf 117657945423896) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9298010295745849426076) (lf 14564368537)) (node (node (lf 117108525703317) (lf 3244303) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879686315) (lf 119860189937736) (lf 11879686315) (lf 11879686315)) (lf 117111747289283) (lf 6376087583)) (node (node (lf 102815008776339) (lf 3211601) (lf 102815008776339) (lf 102815008776339)) (lf 31339638464533) (lf 8560262142083443753096) (lf 130307497435301)) (node (node (lf 6644080675) (lf 11275395112) (lf 6644080675) (lf 6644080675)) (lf 136902151184565) (lf 12396576851988690042896) (lf 1071986469458690218)))) (node (node (node (node (lf 1597587) (lf 68726792429613) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 15436144742) (lf 55528894308389) (lf 55528894308389)) (lf 279256166205636650) (lf 50583239802948)) (node (node (lf 1695919) (lf 16711884985) (lf 1695919) (lf 1695919)) (node (lf 128104984289447) (lf 100067638165556) (lf 128104984289447) (lf 128104984289447)) (lf 860289795624386718) (lf 423388398255423514)) (node (node (lf 100615582834835) (lf 3227941) (lf 100615582834835) (lf 100615582834835)) (node (lf 4058562945784431853606) (lf 126458467762266) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 98530627489893313900199942) (lf 14832836817)) (node (node (lf 10537361557) (lf 1105925) (lf 10537361557) (lf 10537361557)) (lf 34638307680279) (lf 5436448843) (lf 135805324288167))) (node (node (node (lf 581639) (lf 909419) (lf 581639) (lf 581639)) (node (lf 8412490009117514285188) (lf 12483436602) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 33539064504349) (lf 52232641470487)) (node (node (lf 3422740499) (lf 7382745150) (lf 3422740499) (lf 3422740499)) (node (lf 10994520702001000833058) (lf 117659958689846) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5570601027) (lf 68725718556749)) (node (node (lf 31337759301653) (lf 3178809) (lf 31337759301653) (lf 31337759301653)) (lf 11215841098488869093392) (lf 8486466157489772093574) (lf 7181459491)) (node (node (lf 6375596059) (lf 12483338298) (lf 6375596059) (lf 6375596059)) (lf 1107989974287310998) (lf 14832738501) (lf 128108608430249))) (node (node (node (lf 630801) (lf 131407344877742) (lf 630801) (lf 630801)) (node (lf 96218610196643) (lf 15704662122) (lf 96218610196643) (lf 96218610196643)) (lf 139100906021021) (lf 14564384981)) (node (node (lf 46732801155093) (lf 3178761) (lf 46732801155093) (lf 46732801155093)) (node (lf 1053944578930204834) (lf 138550948364346) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 55530505150531) (lf 16980353237)) (node (node (lf 7969822190145161576596) (lf 3293509) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3959840803) (lf 128107132035271) (lf 59380406698052)) (node (node (lf 106113677910169) (lf 15704563818) (lf 106113677910169) (lf 106113677910169)) (lf 106115288719541) (lf 14966989007) (lf 495455339820105770))) (node (node (node (lf 918828892453732484) (lf 6577340466) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 26940786663461) (lf 128653061865496) (lf 26940786663461) (lf 26940786663461)) (lf 4228341807) (lf 16711885001)) (node (node (lf 7822122132367603810436) (lf 3195157) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879686309) (lf 136352864600136) (lf 11879686309) (lf 11879686309)) (lf 125907840344261) (lf 14967070935)) (node (node (lf 837756402579759250) (lf 3277149) (lf 837756402579759250) (lf 837756402579759250)) (lf 252230719546621972) (lf 12175328513094859710530) (lf 1062975421309026468)) (node (node (lf 3422904355) (lf 12214919222) (lf 3422904355) (lf 3422904355)) (lf 106115288604825) (lf 14027432137) (lf 1941613))))))
set_option maxRecDepth 524288 in
private def p2473857 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f144ec8269078131be41d88b898d31c4c6168c3118d226d2618c3c5000226b408389a7004a03e4618815e98db1c4c1e28001135a041c332865718da26d407c871d02bd31b60838001135a199432c850f005a009c6358553138931ae3898c2d18d30f2c4dc89c1078a00044d6810700a6058c25583be98cf1c14295865a98cb26c41e783d5137226d44e08bef01f212941c7471398ca1c4c4da8bf11372041c5e889bd186a2702632c713136a2fc44dc8001135a0fa44e04c638ffe1de2623c2450f6530fe38e81628e271c4c00089ad187e300c33b89c8978b00b40138bc4987f00044d6866b139930c631a86330d6616fc0d4807f046a0e5421d846b11562792389cc31000226b408387131806272407c815f1382308e258838e8e27041c4e6871318462722389c001135a041c07c815f0c661c4c32b4c31800226b41fa89c0984f1cb412287aa97d71d2c3d44be5848a0f023c9c32904f50a2e33888a080c3309c4ec4001820e30a44f08001022226e403083d907ae26c44da89c105160f14440888d13b2311c21d8c3085172fbc23d8c3e80c32fac4da80010222043c14589b9111a276403089a5005600a4013837f17a2051c43d81dd122a2334479894d17ca121c18c831d0f26190c45b4bed811a121c47c899512a52fae0008111051627044dc83df111a2764083884117be22dc23d8643077609143c8428b800204444dc810f020e0a2a4a3c99b128d2dce5b9897c851727040148027028e0a2c5f589b48517270403089a50056009c4ce8bef07be11ec1e088bb1172091437c81dd122a23344798bed011a276418982690515318639b8c5f8a321e2a62ec745110500060838c2913c227340008c5d137227041eb888f17d72f444de8c3509120f9c1e189b1048a2faa62ecc2913c20f5c5f8c02b00523132000cc2913c22fc44dc89c1020e26d44e6888f17de0f7c1e0800107b226c413489d9094a30c2000cbf11372270408389b5139a223c5f7847b00c2269401480270002267445d81470386046c0ee890513322452612c5cb18492fb65f2847b07860efc12283e117d9260e4cc898297e32fc44e64c5b868a12da62cc44f07192fc661489e107a227044da8bf1111627645ef83a108fa2fac4de89b1089e0fcc618c38d0472309e5ec89d497e3009c0148c2913c20f440a3810d020e01844d2802d133a077448a88cd11e6309c45c88b7090602345f885d30b96199c6184c27934a267461348fd9316237604688dd11f9315e220842098ab05f43584c5390fa188a628c4cb0a75313e42a88b6989b0d441bf4c4b87ca2282624c17d0871311e1e289a7004a300c4e48bd913aa08e41c6846108c601fc232850313ca31163bf8c438ffe22a2620c5010ef130fe620888d187d31065f18269187f2f7c4ec4c3d908230ee397878a98731cbc3c74c378e5e21043c64c3589120efa619c2690f5530c62a789c4985f14bc3d44c2d98522782615c32f014130a646389c0984f211c424808c984b173445b4c2397822744610c6ff0cad2eae4438baa983f1b7460ec4fd0c5d24364cc890c98371f1c5f04c1983ae127260bc8bb0bae22e260ac6b30d55304e046816b11ea243e4cd890e982311542194c0f90262eca606c6450baa22da605c847116d302638085930d590a2e14589b0980f116c2194c0587121dfa601c02d00522ffa600c50300fd2ffe301862297fb22241f283be97f71c242c986b097f313dc3174bf7905e01fa5fac6ed116d2f06016802917812fce37688ba97e31bb432b4bef87be0efa5f6c9b117d700ac013828e97d31c2c32e4be5934a267445d88b90bae2f925f3c6cb0d552f9642b808c88cf119c03f4be387c20f025f0c3fb11412f7e42088b897b31cbc5ec4bdd89ea008a5edc81313a92f66016802b0ec52f5e28b878a97ab1cbc3b14bd3932e249a5e8c353179f00ac014837e979b14bc5df4bcb8a0215da5e4c52f0f5d2f1e47b8967932e259a5e2c5190aa51bbe30586ef0a3a19125e1c50f0f152f063028622977f198432c4bbd811a23cc466891503b92eee44483e507812ee61a9844106f52ede39c860d10fd2ed6273876297671cbc3b04bb19032206c0354baf8a0618ac1c98463175b118403f4bab8cc6195a5d4c96b133225625d3c77d0ef617042824b9b8bd62e6a5d2c2d70ff92e8e39888010fbd2e863118763019e084c1c94b9f910a220a5cec73110121f725cdc33301412e663a78022972f05d40be817b172e008c16582d100fe16140504b9782ea05ec2c4858f00fe0b1c0504b958b2a0b5c0114b9389ae187a5c8c74911052e3e08a8113169d2e3606786209717084c3bf4b89819e0dfa5c3c43303ae1aaa5c2c17d0d552e0e2468432970304441d24b7f84a20e8a5bec74b11052d86007822116c12dee36c807e96f3117c5ad4b778fee1ff418485b900fd2dd6197821096e7266c48b4b7191ea2dbe0358b6d91a223a25b5c83d0f192da6465800e96cf1d442ca87fa96cb1d443a9802296c7003c5b0c06b11962d7e4cc88e696bb23cc4cc897496b720ac414807e96b3113c2194b5788fa22e25aac52f0ca52d4e2928b518b1e13525a7c25504ae2d36007808d119e266c47a4b4b91a22d2647a808c968f133c26687f4968b0fb40b14b43824e19625a0c2690f5d2cfe55c8b3d87962a8a59dc0310192067c0bf808f00fd) (ReplayFast.packedGroup 6 0x232692c5190c91348e083815a99330f6464c8a329a43023c4f780f901e604c2456c01f02fa22b268fc56f148d347635988a69a37041c1d24d198ffe229a68bc8130ebd345610f8a329a2711044554d11887622aa687c251074d343640988a69a171cbc65b4d0990c61fd2683c0b1015e22ec455847b087612da682c0af015a0f141e583d1146e28bc3328d0381f20592680c83d0e6e1e2a67fc0f3072533f611c87ce99f7102407c840e8eab1d544414cf9843e2eca67bc7ef087133d667887f499e710cc51f4cf1907622da677c841116d33b63ff875e978f147c5e3808c99d714bc3dd866d0ae933a633688a099cf037c1bf4ce584a21e32671c12719c30fa40b147d98d3221fc45b85790e5a1f6441d87f514bd337e420883f14b6297c3a587f499bb049c0b14755803a007c3aa4b9993de26ac3a68b9899b7058c5174cd9819e037c1c78a3699af041c3234cd58222191a669c6030c3d334641f88b6999f11ec45d4ccd887622ca665c6030c413316035857d12d6239a64cc0b1015a0f141e88c98998309bc3d94cbf84de1eba65ac8c5148532b63988760919b166435448ad8b321ac244fc111145d035e52f873101ae28cc10f8a37113e2334656843b070e290c2328a6710121d7c65f88ac995b035c51988cd043e28dc6568cc5145d32b606b8a33043e28dc10983931982035c51988cd113e087c51b80cf195a044465a4cc989ca1d7a663c4db0a22154a65dc60d16d132c637686a8995b0f140a1804b174319cc52348cd81ae28cc10f8a3704260e3421d80d71466087c51b8cb11976297a44fccc101ae28cc10f8a37042e08741098a5f113e33241c6489f94be035c519821d042e087c51b8cc11496202c3988603042627ac4d380a3012601c403689ab198e299c44f8a2f195a1acc6658393174203fc270801f016a0324007859911962334473806b0d721abc5294cad901632b431084e111ad332e52f821301ae28cc10e8217043e28dc6608cc9998e32c45334cc79496202c301873113d6269c051806d135620243af8c9309c2291c3408a2f11ae1884360806b11ce2334465800f016a03fc1c9843b1971227e0ac83e30726227c51d4cc587ea290a660ca4f1982292c52f87310cce291c661c8011925330632f8a4e997f1acc26b8636997b1ffc4594cbb94ce32e640488a8996f09443c74cb594860f7c51d4cb38c0e18245b14cb188ca290a405c731101613a43af4caf850e051a656c7310ebe189c30f880b0c0e235a648c0cf0721235e4f589a70146034c06e8b62913f116c51f835910fd035e10980b1015a035c52d88d714c61ef444f82b891af235c52f8b718e622d7e400875e91af035c52d821314be02c405688d7147609a415783e71485233e4cd88ce92bf0ffc52148d996e2023246bc75d14b609f439889eb134e257c3df8a471926139426d8a4b0cee197c5178a4f07a2044446b83a710fa0d443248c910a8a0bac43b48d7822227ac4d380a303e2235c32485450a8e21dc4368143028a0bac189819104b601ac5af892291af27ac4d3887d0c1e0e94007831911ae096c46c892892bf135c10980b3016202b415982b9048a257c2738a470d02199c2b88a2f149e143c652c603194704443244c9183ea0d641ae822312362334465892b001e12f43ee8c910fc5257e52583c50cee197c5178a4f02220e9c1a88ca491a304441d340d794be1cc4400883d04fa084c4f589a7016202b4051875f0f1a1e2c436886f048a07c425d85a70a8a172417582af01ae0f1451b822307f20f8448d891d124228bc51d88cd11a2236465188cb11c2257c007805109d6034c0a140d784fa27ac4d380b1015a028c3c6878b10da21bc12284bb0b4e151415783c5195a234446788e912b6003c03584eb06ae035c304837d03361882656c30f014624d419f4cab86a20e92654c7e50fbe16942be4ca781b60df25ffc0df17fd329651b83f31485328e4f589a7014604240868b4e994309143c64c9f8dda1aaa64ec8e700d5326e40188a699330adc1348a3a992f180c64ac0df0c41324e273875e96972d2c4744c91862e0afa647c47b08612da64668b68991b14643224c8b81be0df2644c6bb0d7a01aa4b5c99912d511ce26685b50a1511c6239807908e1321e10283af072111a613482b688cf11a42334c858b7a16ec3bc4c8387ce0ef2640c5bf0a0931fe2df850a98fb1d0c3be4c7b87a631e6025814696f71b6c5bd4c778a62135263ac3ff03d6058a639c465071d31c629687a898d708cc0114c3181f219dc0af4bc584be0ad2389cc2d000226b408389a7133e009438983c5178a272461889b1079e0f544dc89b513822fbc2558c03139a31ac02c8c6d8cd6058a635c9a7133e1c4c6168c3113620f3c4dc89c1020e0f544da8bef091e12440508001135a19bc6334c31978a272400089ad020e300c4e68c310cd61962632c261078130c65e289c9180627346188001135a31944da866f18d531965e289c918ca31a660189cc98cb00044d6866b020e319432c8c31938a143c6184c658e260f1400089ad020e014c0b1816101d6196400089ad00a61c4c1e289a7133e00942958527004608ac4e084b503be0abc12f80a0978b1c4c1e28c2d000226b40838c65000226b433b8bc4986300b40138552978b30b463689cd0e260f140838c31136a0f2c4dc8c69138a)) (q (ReplayFast.packedGroup 6 0x37726f8c2550e761e326f7c7ff0f0137a61dc8abd0a8637a419b884110de21d42d58ded9492283445b88b9184a17dc0e2848316b937a646288411496272c5878667116e1bb46f4843b08a612c422888ab00fe1acc6f5c5ff0e5537a625b81e3141e199c52584310caa143c295878b01421cdc16a8b0a9bcf212c45b4b5d96ba02326f2cb070e5e210461b82451bce0cdc6f2886e9bcf2c1c15882130ec237964098de3918a2c3a6f0c2d70861377e3e388a09ba303242194651960637443284ddd908221bc43a881b184a023447a899b1bb723a448e8bb1044a036c1bf4dd984260dea6e8c7c507722af46e68aa706a2041c6e88a7507920e9c1228dcb141e375e6a081311bab07342194ce9910e33a26e8cdcd154e1f1433780531ba22c346e9c3cb06a20e9c12282b7056a12d41098b8902c9374644388a09b9710ec2578dca9b9b08e462c4651960e19445814dcb86f6084c1584d43839212c46a1465187722af43978a0f1496272c4208c37187a22e41ce850f118a2c3c4098d0d1152370c43f88b70d661a2c21d8651160a10c42198b97972e1aa26e1c8b70cce36e6376865297bb1cbc3b0886f0f1a084c19b8245055d0ee61f383b9077609146dc888f160622345848bdd15e6146462ac8410f212f761f383b9077609841328db9111e2c0c4468b0910820eec1228a0f14961e3445b87910dda1bc42878b0517ba02840f1817b03b12f7639b8b0b141e272c6e1859318aa008a5cac05303d61a040b143b99b720ee408383e7111e2c0c4468b09141e272c4208dcb160e22dc37686f1160a23145878dbd0a1e14645798bdd1b9a07345ca86ab1616373e3598c9a9b9b283c5258dcd02662c2c0658c1519352f763408bdc9b9b04cc06584390d620b542c980a097bb1f1408f8053056a15cc1168bdc9b7b36f43c54dcb9b722234584884107ce223c581872f116e231461e8b0f0c7a204c43f87611152084c1b68c59154d372621d88a89b8f204c4544dc5889e114c0814dc38e5a1cbc39b8b07161613d46e0c59109a936fe3058b049b7b21e43244db987ce0ef46dc82691b7721045844db987ce0ef41348b09077a09143c68db78e5a220a5cac17b025210e45ca86b09b6b13fc3bc4db3887210c40d08b769b630f141e58aa71b5f113c25b4dad8ffe21da6d5c7ff0fed20ce3c6879110f6190c1d34831906201f44194da99332258a6d3c7610eca1ccc2754da584d20ef26d1c35908fa10826d0cb571571367e13783c2893301ec03c8834892f126404d8496986722346194d9d8a32192a6cdc4851b331bec45d4cbf8e9e223465f4d97892a2e6a6cac6e90dce01fa372c6e30dca01fa6c9c5c90c89364625684a50779363e03d807d08dd3636401886c9b170e441c681ab01fd36262488123077d2e9e5d380350ef9361e2738af69b0b08b43bd4c2b808a30aa6c1c031006a18d26c0c35306a22ada6bfc6630c6535f63978731165d35ee4cc88f29af313342cc4d4d806200d431b4d339a9a34ca6bbc08d022e23e44ca890a9aeb0d4c1bd4d7386a22e026b8c809114d347e05980ad0a1e146468f4d6f8e5e345a6b6c4e70c3d35ae32185549ad31fcc3584b6596ca293a69ec6611a79359e36587d89acb1cdc4258ce49ac703cc1c74d618fe610e26afc239055d357606f86269ab70fa45214b658e422d926acc74311053556445801f0a6a04c432e4d458e5e204c6494b658e2226ac4f786b31a9a299c6a2888f0cae04b464d8b6514bd35166a68a670d6635146aa8a5a9aaf139c3134d559936297c6a8c74b1a9f222c4414d45947635446a68a670e221acc6a786530a1e28ec05880af108222ac3c888b916ae10ec128847b147e28cc6a28a431aa70ffc25b4d4f8f0635345338091012622046a74d519a9a299c38880910126195c440888b14b6353e43188410fb21acc64d88a7115622e45ab8a5f0ffe10ec23d8a3f0fea1a942194d4d8d9e1f626a5cc6b14b5352625b8d4788f622e26a2c08f13de350e0988d41819610ca3ecc06d00e21f6465a86ea99e7222c6794d159a2a0dfa3ecc6df0fb12d965b288829a7b222c5aa4d3b843e0dfa68dcd1b0cad337e41d8cde8fb31f64699ca5714ce34863598d0c9a0f05745174d0584c61eaa635c8410f151f663908cb500da01c43758a670fb21c4405780b1012226ac04986b31a0e34ec52d8c6b114e22ac52187ff0876218c4208c9b1172297c23d87450fea12dc2cb801f099a134431a8655029a03f2635ca630d661c4469d8a67016602b44d589ef1a4222044478a3b1a0a229c45587ff087634cc52385010ade18d43bf852701e631aa699ca5b0e2234cc69e862d01f21dfc5178213047228cc1288d3f80960a3a69ec6350eea0e4a699ca5b135627bc69987790ef6195427d8213047208cc519802304a20484147804b145d348669d8a670ca6195c5218d2109a6220a690c9ab13de024c29d85010c6a03cc690802307be08cc688838c9a77299c4458c5d1a73326c52f4d378096154a69ac4d70aa534ce4f78093179631443bc47d98fb234c65318d07918e290a3ecca4f196a294c53386f111261acc4648d07095a293c65a8a6714a61acc68c86f10c161f62679c5350ca51f663ec869b1176059c23d841d19e52f2e05980ad179534be44a88829a5b1d0c11c87b90ef934ae4008cac9a530e843c84d2791ee) (ReplayFast.packedGroup 6 0xcfa700cd9b04fa2924506883b10922104423883f1612023458587b911ea23e43a58b0713362654409897d123222a4453843b033607746f98a7503d612dc19b829f10ee1ecc2fa850f0d8637e6378860b0c8937ce08883d1028a23dc32586470a8e376e43c875e9b8b37146ed8337096a12bc1568d410f722c1c409886e9a83231c58683b9157a100413e8a49139228344e58b090f921d5c6e68aa71bba29d43358c7502ca350443a88b7020617c43768ded835a1caa6edc8c71b8a2c341dc8abd04fa283c52489c91b8610ec22784b1154e36c41a888a911560dec1be8813103606645838bb10f7223ac58489971be2247c1124dc5908220fc5848b7d1615370e25b871d0e5207ac6a186569b731ffc3bf4beb900622a25eec86f1152111c19f4b978a1e194a5cacb9716091e262878788919f36dc3b047899b7222da328c8cf001d10061dc8abd0ca20fcc553835108020ffc53a83c50a8609f45248a0d172a2c1c3e28bdd02220e9c1d28319090a1e2445b86f9118a023458788f31b86266440d8819126637b419f88748f13091441d8e010f112f765ca8b070f8a19441e2840107722af41f98aa707fe29d42a1827d16062f746e2888b17d62c226e2c65108020ffc53a83b9157a0fcc55383c5172a2c1c3e28b0317ba0d4413e8dc51612150c5f5c8c5161a37c41a88a49139228345878ddd11720c446e1881b17d60cfc4cd89349b872c3c4368dc3114d37163e2852f0e861ebc1228df297d7206c6ed4bdd97ba2faa5cac651078a10041dc8abd07e62a9c1a883ff14ea150c5ca8df902220e9c1d28dc51c03091431d888111221efc6ff4df987722af42a18b031b8a2e545eec88b1b752e5632883c507722af41f98aa706a20ffc53a8543172a37e408883a7074a2f746e24dfb867e2db60358b6d12692f76122811110761e2645a864b0a1e1e245ee495d932e25726fccb03172a0ee455e854317d637164628b0f102621b46868dc38b5237b25f5c83b108220fc5848b0b0a5e2faa674c311061e0e8a5cac65107722af41f98aa706a21efc584872f172a30f442088b70c7a21fa5cac7bf16122c0c61e88410a1e370a493c2131bdd23de37d88b5011a0ea41d288f706b6265c493825a92b7266c4ad496390022c2a328c3b9157a194431d8543139633a45ca8881118e2c344b18337096a12bc2198dc50f8a373455383510796372c6fd8a7502220e941d38245112223145878df91bff20ec45a8dfe9b9703240cf81029b8b2e544b184af086212d41a3833707722af432888c7161a18ec6748a49141a272c5838dcb071e2a9c1a883cb1bf629d408883a5074e0c641228891090a1efc6fe82b5009237140a180db118a077458789151026266443788f3108e02326ffc64b0a1e1eb26fec207048137ee029815a9b972e544b184af086210cc1a3834507721944463863b1102283c52589cb0192067c081807f18b208ac16d8dcb09e2162c26a8529112137464098dc8972b33a41dc8abd0ca2150c13e8a49139228344b18337068a0d1c2578dd1160e1f146e68aa706a237a44638b0d07962e5453a8111074e23141228b0f1bba2c243d5883b1bf321bc43a88191bd937de10584309bd31d143a48dd785b610c26e8c963066e0ee455e86510a86292450688c5161e204c686887710de366c2d48c250bee21245ae4dcb9ba2008a4b1c3b9157a19444b187c51b9a2a9c1a88dd7087612c44638dca9baf0ee455e89631b9a2a9c1a887c519d2194425b81db118e2c341e58dc5056e09141d38111172a29d25eec7b11611258e4b1843b08aa2f745874dcb961a36c41bd8dcb0426091415c83a700a6374e0888a7497bb371c5834963960e2f7467483b9157a194425b81db118e2c346e282b9056e084c12281db0a8609f452489c9141a30dc5ca8a7502220f440a283a700a221ec43e88df0ec6191c32489990df212ec4b1852097bb2f7421d84551b8e2c3a5eec3b9157a19443e38b0d0f7e2c2425b81db17ba3716024805314ea04441e8814499d3194431d83b9141e37146e98ce911020ee43e28a0f1496272c6fc8b0f1bee10ec229845100fe13fc62187789ba70ee455e8dc51b9a2a9c3e281070ca218ec5078dd7095e350409a80531ba5375e1dc8abd1b8a373455383510f8a041c328863b141e231c58683cb074e091415b8dcb00a612dc0e481369b8b194431d83b9141e33a46e24dd39bae2c343408dd29b8b2c1c50783b90ca218ec6fc8b0f1396204c6f480530d0207ac0b284b7018e37126fcc4551bef12dc6a081c9027137a609b81c91bd1375e34288a09bab0be42184ce9895e35046ea813897bb21044628bdd10262c3a328c3b9157a2c0c3288b090a5e1efc4458dd70e86373467487af0f522a9c586824510760d441e58df3874e041c5fa865c9baf2c0c3288b090a5e1efc4458dd70cba1bb45fa8cd110762fac5854dd79be612bc1a28b030ca22c2444587bf0a5e0ee45078dd7141e292c3378053024a15d405085df0ca537ce5838b030ca22c24445852f1be6231458788130cce22a432d843b1beb1c7425b4df39496283c5818651161237d41dc8df308aa37da6f9ca0f161e204c6f94df79a8612da6fac88b0f7e14bc3378053056e15d413386590ca604942ef80a09be7350c6f4cdc9096d194658186511bd137761e588411be20d4445c84850906))) (q (q (ReplayFast.packedGroup 6 0x2e3a5a7c03d169d355600d8d54919700ac4654b958e8a2e52706c83d18c1365e0238d969b4b22346d24d8987d23622705c88d1ab12fc61e58bf0823300ec08c41dd814e0772072c02901c9039e01480e6867f02a419f42278056089a111c02b044508960158224823700ec08d41178076045a12dc03d04b5096601e825884bb00f412e451f807e147a291c03f0a45148601f852089db00b427644eb805a13aa2fbc0ab0bed013e013804e809b009c0264051804e0142071c02901c537f617c8dfc9c130fdc62c4df3816237ca6e6c3f31b9931460238c50990300d46404c7f806a31fa5e6c88b1799150602385408a73011c29c453d808e14f229fc0470a7d14ee023853a8a1300d4284405980820162300c0b30c0103f601880fc820300c408040ff806203fa081c03102050d260588348869b02c41a6434f81620d3a0f6c0af03d90156020805480af010402b4b9b808e2e6a098c043026104ce0218132826f010c09b4135808604d213cc04504f109ce02282728273010c09c4505806a1412082c03102090d2e058834a848700cc1214277808a09da13dc04504f509d602282748a1700d42854507806a141a286c0350a1909060198240847f00cc11f423d806608f26e5c0311b9535e62da8d7888e700d42394e078f862282465c72f0e721cec00782251196266448d4df385ee0d2a6f2c07d08f1371602981628547379444082a3141e292c245848d014211ec4628b0f1b8a222c5818e07117622e43ff88030de220ec6f98b0a9c0f229c45d88b90d661bb4378883f160a378c5854e058b261fea701c5f90add380629b87b29be72c142c987f49bcb0a8c23d88b9107e2c2c5be8dc49bc7164c3544ddd8b261d2c42c87f49bb303a40d84dc596120a8c6e1c8411a8d36c6376872a9af7120c45c4d4380a60592617c88b185d35063788b04991308dc3bd4bdd89ea13525d8c4ff0f012e5641287f50b6a1de25b6c1d108652d2e3058b0291ef0b3c21848f3833222aa474cd7b0119239e17e82da8d170bcc1bd44ef8aaa155c25d84ee8803112445543b9863a0c6c1d142a387722af44638b0d08022bcc13e8a491392283415183c507fe0fcc53a8aa706a21a2c5818111074a0e9c2418485048a231458788f511ce22dc5b686f916962ec2473c4850906044413e8a49141a2104423883f16120234585874b1bfe23e43dc8995160e246440981dd1be51a2e2008af305460ffc53a83b9157a0fcc5538351078a09f452489c9141a2314587868b1172120c2428b6d103623d45d888e711d226644cd88f3126a023419f85f310e923d606d844906f91a2e420883f1612354458542a387722af44638b0d04fa29244e48a0d05462c0c34588c5161e366c45c88b709061be404688f511e6266c4cc88e91266380c4098bb1160e373455388ef86a20f2c419c4490f2622aa345c3b9157a231c586840115e60a8c5818833149227245068a4b139620ec4248841108e20fc5848b0b0e9623145878d9b011a23d44cd88e912fa1a2c19b834711de1ffc4098bb10fea2c1c0c48dcd00fe2a9c2da8351079611246ec878091df29244e488a910ee229c0cd85f50d8601ac378860b05e2111c3228aa70a8a37343b28b068d1729244238a0d10920ee455e88c7161a10046cd808d11ea266c474884113921a2c0f584b71b6210ec22788a911562a9c5d883510f2706641be468b84fa283c5248a0d1496272c53a805702220f4415b88f7048a335443e83a68547378c41988c7161a0ee455e827d1492272450689cb172a23bc440888b16121a2c19b84b5095e10cc43787ff10262c1c6e6877b154e372c1518ddd14ea19ac0b2468b9066231c5ca8b0d07722af413e87930876113c2588aa71b620d44454868b116d1e4e477888b161220cc20083b9141e292c4e584b7086207ac02b82b9056e3794116879291df20cc4638b950c762c341dc8abd08022bcc13e8a0f149227245068bdd1026206c5838dcd154e0d441e588b9116e120c242868b1b860cdc43a85f3011a23d447c899b132a23a44c38bb10dfa112464488aa8d171bb44098b070ffe29244e48a4b139610ec2298451115623bc1bd807f0d6607dc109887f0f021a2c2da86a916092f764198b9507722f7419b886e97bb283c6e48dc2972b283c52589cb1076210441f8b091616222c3a587a90f5614dc29a826704c60284011870703c605dc09581d89067378c46383b9141e292c4e5883317ba2c0c44887830f722c1c40988a9114e10ec35984330862350445b86ed0de22e526a0c8c7161a204c1dc8abd08022bcc45488a7033610ec6cd827d149227245068849108e023447a88f913362654474891903ba37cc53a81eb096e0cdc152887718b217d4553844700d52f764198881118e2c341dc8abd08022bcc13e8a0f14922724525888b16121f2442087571b9a2a9c1a883cb1be222e445b84830dda2db43ff8803161623bc21d8bdd066e12d41568d4091df206c455837b06fa08940cc892111de2ec25eec4b708621ca40f581e305aa350c05086550bd6178c3fa4b6d915221b45ee8449088e17d45b64bb780d623be4c488ee9067231c58683b9157a1004579827d149227245068dc51606366c70088b9116e120c37c808d11e626644998e0310262c1c6e687b9154e2c241a883cb0a322edc4198b8f1b79380e454886f05da) (ReplayFast.packedGroup 6 0x3b431787f713a6140c166807e8faf1f5c1604f2b8052009c00081429e5314043c04ea1911e3a82793c12702c13c963198b0c9e470294055837d019e18dc26b85011e43155c5224f1f8a0218ba78ec21516c53c6e27d862e9e330d4c747837d11b602e4489816a9e2f23a468986bf0d823a3c64e47db8fb60b02606c6f918193c562ea86449e271be46274f118582109226ec8e909ba2d22787c8850f653c363988ab09e1721045574f09907e2ac2783c4e70aa5137664e84dd0ca13c16297865c9e071cd439986509e031cd412e4eff999616b431143178bae180c37d887f0e6a1ccc18b4efd8c0e18243284efb8e8a1dea77cc20b05b139de2408e769def22340938ef29deb223c778826f0cba1c247674ef38cde14bc32c4ef184de14dc7674eef91c6013a776c0a501520a4a775c4e70c3e21e45da4ee986260c6c1464ee7898221fa18bc8d511a6244c693816b062e109a772c60901b2188226ec60709ba187a73ac3a5077239d408c4e9f911e3a7a771c74b0fed3b8627387649dbf21045754edd907e2ca276dc83f15d93b663988b169daf1d4c16687f69dab180c3234ed386a610fc768c0e106f93b3e00d801700893b3602582909d971f7c2d287e49d93243c49682c1084a02e40b54ec78e8a209c3bf4ec58096155a761c21f1ae93b0610f87649d7f21045994c13862e304a75ec5e51af13aee39c8eb98e762d3275bc6b51ce53ad641f8b569d67135c3114eb1866e21d2757c3d51d1f0d4c747461b86fe21e430d87629d5b21045ab4cb3842a086c6594eab8c0e18245b44ea995d21ed457546138c26234a753c5d111b13a9625d85229687223c5a14ea394b2287446c4ea18cca3a7e09386569d3b1cf474dc61110fd0af61a9873710fe184c3088e990f1a213c69388d3057a08541014e99849e092c5a64e978cca18ba74ac4d71d271df43bc830704793a4609383be9d1f10f410d837a9d1b0a4c14881f104b93a2e23e83a49d1317ac29c4e878e861ed444287a89d0b13ec26a4e838e861de2740c33b10e939fe240847f11b139f605e869e94a7294c00d80170032262273dc4ed001e25824b7c96f0afd256626385c90c42187c06c85450b4e256273cc35310fd39c6738816892b313b44ac8da916d21cec2904e7788fe35da73ac9091a4d39ce274861e9ce3243c5a44e6f95160f545514e6d9cda0f3c1ea8a9e9cdb2a141e58a869cd70d641d14e6985921fe2733c5df0bd215d2732c2d71b65398e07d8463071d3986088864a9cbf397c54383d914d9397e1e883cf14d1397656388091585396e1ec804b0525396619683310421395e13687b29cab027c2f287fd141e0b62729c5e90bca1352728c04700861962727c1d5026d39365378e3714d9392e2f4854096d71cdc5b54e499c8a2b32723c47d1571391671b8ab89c8738dc6688ac69c8320f43ee4e3f83a205fa71ec8090ebd38ee4cf89911c731cc43af4e3788fa22ea71ac03300620e42719c753110538c63a888829c5f13f42b74e2d89e615ba715c1d5027138a63a687a89c4f220c104838c80b302b402c4e259006204c5944e2393c6298c03f4b3b8e8a13ec2ca86370fea283c35788251675388653c81111581387e31a81ad0c5d387609683be9c37133427b8e0e982300746084e199a26229c4098aac8ac71eac3d985630fa1385e01880350c61385603d817e9c27011c02287b29c2319041d34e0f8fea283c41c4dfd9592274c10583bc9be71dfc505c2071415367e10f8bb8982303cc515c391071e0c1411f4a278b2a163435085070c5d288e33c8a1f8f76228250dc59509a9285e33c8a138f822282507c7f505fa1ff2505c2f90479281e5a387450a06165c3fa49fb843a2eca011c9cf004527de4e589fa93e7270c4fb49ef937627ca4f6c9e713dd274e4f189ec933f277c4cf499b938e266a4ccc9b71331265e4d78996932b276c4ca499193ae26424c7c9b3131d26364df898c9313274c4c44a03911a367a4d5c489182102864d580a092fb26ac4be4971935225c2020c02f008100de4d0803692af00944ab49ff806637f24d1c3211be50166017805880ab00bc02a4057805e015a027c0a5009d0136052804c80a30294028404f8072013a026c0390099014601c80508143268c050401b8036028200cc0190141005e00b80a08047284c01149fb941e008a4fbca07004527ce4ff802293df28ac01149ed944e008a4cfca230045266e5058022933327ec011499793e6008a4caca1f0045264650d8022931f27dc011498d9406008a4c4ca17004525f64f7802292e327b40114097812e008a04ac0950045011e0238022808b011401140418082008a01bc0370045255e4cf80228133026401140438086008a035c95700d5003e4ab800e9277255c49d408d931202324b6c98912e123964c488e491db265447648db932a236a46ac99511a923e64cb88f891a7265c469491f932e247a484c997121124064cb890091c7265c471474193361d024a6c99b12f924f64cd896c925b266c496491d9336247247fc99b11fd24ae4cc894c9247266449549059332248a47dc99912091d064c6874091f3263c3a048f193221d021b1c93d06c5023647d808c91db23e4046406b91e201aa475c8eb00d5236e476806a801f236c00748d591aa003a469c8d3001d2e963a98ba4975f00d45d74b8f8076)) (q (ReplayFast.packedGroup 6 0x2ba277ec3d306a6104c77e86cf0d8a3f947cc843b1ece2bb27f2cb0b0bb22c2277ecb210bb22c7a65ec3d30dda0d4c45a8e4715de27045208a051d5e329c7f28ae5111e3fb45718f9901be10ec1bf8215197a3d447b28efc997b1bd46128ae710da1b3c65e4fed8cce1b7c69e865315d63c7c2878feb987a2ba27f2cca7140a29044e086ed06a6104c37c86f11eca2b9c64b8f5995c61b163398f6a857b1bb44628b3907aa0af460b88b9107620fc4208849166e2ccc3a586c515061a047ac8b1b111614bc3d9865b048a049c7358aca9eb32a0c3408eaf07aa27945328a290dda150c1a986fb0de2349c5a48b2511c624b40278eff161e1b2c7f486ab165a059c10f8f59084d3bfe5a4892d121e3abc1ea83530c063b4c609887f16de3bfc1a9837901b20a3c0b581fd1ebd1b161ea86ed06a61b1458d8d3d1ed22c3c59680df1a751b161ea8ca713ca299451483530df61bc446e8b4913023e247f18b2d1fd616b45ff86c49e03037c31142bd8dda11f456582bd15061a047808e9f16353c0623e8acb15060fa434081eb116a11ec75783d513ca299451486ed0de22c940068b0f0d963fa43958b2d0be23b0c5c4c87508760cdc25b400d8de21be41a98ed31eca3b9400642bd916a11fc2408eaf07aa299c4f289e714ca28a41a9813b194e01547808b331f963f947a88f6511ba39fc4c5859d1fc62cb47f58b1b0dfa199c15e8b3717122c3c77ecefd19292e262808b891c3e01fa7f5c6f1164a325c5878fe78ce63fa27f2c6f5184a1be42e98b2510ea2c6c61e87910cce2cb413f8fe906fe037c5874f0187aa329c23e8acb116a3abc4f28a6514521bb41a9888d1fca3d447b28e7f1fc62cb43db8f010de22c947f38673192e2c3a7f3cfe710da16bc6698b0f1fd31b2c78f4fe78be2169c2bb850119a62c3a7f2c6ed0df23c0658d8b558cce2d5221fc8bb08fe11f4240854306a622dc41d8fe515e22bbc73789c1148228146688841108e2bb45758f511a4e17644718bd315d23abc10f8ec3087e39fc7f18815009e1d84780828e9fcb22dc41d847f08fa120423d854306a623145148a6516722b2c1ea8cd11082211c59b8b331ea2349c3a5888d11c62f4c7f28a83009e07ac34083e91d1a0cdc25b843b1d860df459680cf0f6e057c3d587a9023e09bc29489ec9fcb0f544f28a6514520d4c7c48fe3165a1edc3d587a9048a143c7f28f6916353f961ea83530c8a192c43c8f71042a080c20b837a9fc7087c40a837f0ec203447814fe18f1621e43224fdf8506155a6d5cdab10ed3f7642488b89fb711144554fd992ba23aa7ebc81b1fab0cf443b4fd388863f4640d88a89f9f24740258e5b0212154c11384db0ca13f3617988a8902320444544fcb8e76092c3c645d98e96208c3db85d90fed3f263178fc7899a16d4283495b92b62dbc10e8da69f8b1aac7b686369e8f1edc7a34fc391c623aa7e0c88b0cde2d527dfcb470a093ef62888fa29f7714047db4fb9819e18da7dbc6610c5d3ed67c48b48971314043308ec70c6a084c5c44fb38cca18ca7d8c31105213ebe36a86328faf08043eb4fad8d1e10827d5c68514253c665db893108820d4c78c4fa9867e21da7d3c77b0efe1f042824f9987a6322a78ccbb91e323e627d2c5010c693e8e30686449f432bac6f38aec9f3f0cf440d886e9f3b00a401583809f3702a443a4ee3857620ec42482c112622edc52e8ee314b13e66212821505813e5e44288891589287e4428a1e9f2b041c76a4f938c0619127c8c7bb185d287e3428a1e9f1f39ac55c4f8d898e14827c5c66d16a9288e4428a229f130f4c6538e8f16dd3e1e41d883f0f561d2c5764f858e5a2f0a7c1c50f09a93cbe05c8426887b0d4c21e8f2e9f0319e478f4f7f8bc616627bacf750d513df63288f508bb3282c3bd457b96de32745a48b69108e15ec2ec4f7b966a1cc459548058bea20144364f79809631ec0a280d1023539de73b887e9eef1a6c2d1869e9cef120423f8d2712ce24247a88f330c8e143c2638e770f52148400485430e821d5c3e84f7583a21aba7b9c2710f653dc608586510c1a21fc26386449edf09ac1de4f6d833e032407e4ea58aaa3a942ab4f6b8daa353431786330d561aa4067819f019205fc26685b506fa0274047843b0b322d6c459479386a61e4a7b4c7b7185d304e1a9837d0842107c06c81bf18253d967a88f650b522dba006c47f08fa12047a88e7709ba349c4768b6f001a259c4c386fd0c06192443f861f0e76138c2904f67904622ca3c9c43f0f253d9645a8f5110da16c45b74f638a1e15527b0c55514893d7e16084269ebb08541bf4f5b90461dfa7acc2c103f20a3a653c353087e329a7abc41f05761fda7aace9f15013d4e22188a905d2107a740c8491d013d46240847f16913a2e1ac8e8a9e9f19ec78f4f4d946e005c00d801913313d2e2f588629e93108434788ba9e8f1d0c6204f458afe25cc03589e9001d06ee0dd80bd02d53d0e02581449e8307040db81449e3306f478c40bb817202ec212887f062a1f5a79fc3530882344c45485b11d1e3cec0c784209e7b0d4c2208d13115216c474788f51e771b0c46d897e9e7300644c74f378422026c13c4f358032274a5f8cbf113713cce32586450182045a798c0b70c1e191a797c21b07013cb64478e9096772c3453189e316563c943a28b3b01ee) (ReplayFast.packedGroup 6 0x20644018215087a107c45c88411dc510f63c9835308823e7445a8f6b193a3c64491868f1e21097620f87d5117102ee7f88f89087a22ec12e8a61144a278405d83d3150219dc80740bb84ba02ec6058a61144a1d047a840bb88820d4c58680bb10cf3e6458c866b15011d0653089e1088219dc6cf425d88820d4c1ea8ec31a2622ec71b88b719a23da435984811082219c52a825d1e461d027c4c65b148222ec43388b6887b3fc421e88bb08f611f47c483c507aa0f4c58c8ac91e5a2a027c4c35308820df4067847f08fa120445b8cd11082219c12e900b0e81367e5408f89103222a2433c84710823a3c1a98bcf08fe11f42208d1311521e4c40c886711d639fc5e980391d1910f67f88d9f07aa0f4c54081eb1176367c1ea8a61144a278421e900f961a403645b884719af344c7e98b3b8d821afc73f443d9b3e0f541e98a8114c228944f083c508820d4c2098b3b1646182c45b8847087a033c66b815e887b10f46898e238d761af473f4b3b8c2a0f541e98a811ff21b2c06780f70c5e0e0410f8b2b0a062cec7114ec9911a317259dcb2b116e334441d8b35104e2cea6cfd00d117602ee764900f0c1602ec3a0ca490af71adc68940bb977208547478d9f116e211c7a8892d1082334423f848106a611041be8bcf10fe344c4548741098e1e4c35d8865017615ea807c47f08fa120476488b719a24044420825c9d9300fc7c98a0c84bb2ee410a8e8f201e09747648924a02322dc4238cd108fe12045dc82151d1e3d44764c35308820df468987931d91403e05280a905214036220835306fa033c805c63320131acc68950078c062a3a802c8c71fe9400e2ed8600a003156c7ffc4cb0a0d3ff65a48f511fb93fee77e8b489ff31b2c3194ff781be0f4c76981dd18f523f647e86fc9fe300347f88ff591822bc27f9c4d10bc614e27f8c8c700193fbe10f8d2a9fdb22dc6688fe390822cba006c00d151600347dac8c515393e6e4ba85f69f1f1c1c3828ece9ef3033c3114f71807200f450c821f051d3dae0558f9a9ed311fc7ee4bf7905a2fda7afceed043e29527acc1b503b93bfe3a28823006600d43bf4efd9e0621fa73bc6df0c65346e0f5866b19c51b1601f803b0c91176646f804e887f1cdc43f43178bee01ac4bc42bd89d2205476042018e863da2006c2bd0402232432d843f0bb21bb41a98e8f179e003460b88b9148228145708a71107e21044248aed15d60c5c572866b11161b145718ed3177a070c1d28cdd9d3e2ae25dec8ed1692261c37e860516de2e2627186b50c3d1b167508d1b15710c5e5028a4106a62f3c37684130df61bc45a48ae70d9e1b1457186031da6304c5b7843b09c63d9c3118ae901b20c5a006c6ed1c8e29c40068ae513cf19ac74f400d94e228145208353179e1bb420986f1001a2b9c57186c58cee3daa2ecc65b06a63a3c5e78ca70bb2305c45c8841109229045028ae115d6279c572888b19ba2ef457145d994822814570804b197a1b1221fc41315de270c5218a41140a10fc53888bb1c6e22dc6688e4908f6120423f883b1082211c5768aeb11da223448585d90a1e3ccc572866b024e0f0c13886570e0e3bc22ecc88d0e961ecc3d4827104de1f4441187f714160b643bf807d05f62d1c7b386df0a0910fe4e08a41140a2b8445d8e37116e120423f88471ea223b44858919087d080602c8353118a28a45328b3916020f5474785d91cee2a0c0f58201163619ac6718acb08fa0e947358b570492305c0e1831b107e023473a8931017a3d7a100ca8303d61bb41ea8e8f160227945328a2906a61bec37c86f1164a2e2445c8bdf107e212459b88ed1692244c7778b0f0c063b4c43f8b6f0bea138c30f854d0c4616c428880d91d821d040b58201084d3bbe33b86cb0d521cac2c98eaf8b1a18025c4c6f1164a2a0c0f586ed13ca2994514835308f611f445a800d15962c3c1f486770d96059439580cf0be22e241be4e7787aa3a3c4f28a651452012c65389e7163632f436288b917be2124599888b19ba2c3c5dec0df18f606e45de4dc19232077266ec04b0dda197c32986570a1e041c2aa81450bea06e47da4cbd984a174c2aa49e7994e012c74786fb0df21b1445c884911da2d2448c8f8903ba17d46b581448d8b22d473f85f510da16bc76245d996022ce44f28a65145201641a988bb1c6e22dc668848108fe2b2c41d8841108e23b45a4890b123210fc54181eb07d2176458d866b19b917665418acb16662234532847f14521204476890b166e1d2c02c8f330a1e1ecc3d4827104de1f442ec8b0f0c0639da2ecca6713ce19dc0b2816301da048c4f68ecf09f6370221fc3d506a6012c6538f8903ba17d40a28f790aaa3dc4320821510fe07f414742bd887e0af446485d90cb70f5457745d98bb232f437686c5117220ec41f884114e22bb45758ae50d021d2c445852f0f66196c12281271f1d1b162ec8cbd11721bc437c86fb0bb232f4376854306a6104c41f884915ce1b141a98bcf15de29045028ae31a4e3bbc77f4cbd8dda391c5778a7107aa1a047578cbd1d3e2b9265eca0514822704376835308261bc40068f5915cd176665e83d30dda0d4c5e78c17117220ec41f884110923bf437b85d9148228145748b491fc63e227f2caeb1a7a2b922eccaed0bb22baa77ec3d306a6104c77e8ae70d8a2b8c06f837f043e)))) (q (q (q (ReplayFast.packedGroup 6 0x421e19b85f110ed421622088a8a0a7414c355508384ca123c1dd5057806a00cc82b508187722d2283fc483077222e283ec2d50fed41ee6a689f6a0f31b5431b5077878a26a44d080150026009400883f307fe26644cb902901be32741bf82191d5621fc83ac75b0c4541ce760821f20e318741bf5069843e1d8215ec21f1352268401282bd20d22ed2837c7330e6a2da2836c075005e00cc15a82b906460d2a793c031005e3c9a835c8790c4541a6399873516c5226e44d872aa0cf275c832d01d1329418e0088013002a418646389f2a0bf180c66a486b90d60a4a82ec31d11b1416e274905989c22d8a82bc7ff10261dfc4eb50559186270a829c5e50d5d4146018802f03be048c0ad504f8cbe18ca826c2211959412e413882500fd41261288739074e044c469504787fa411607c838ea087146c28e8b4ca08311ac236807ea07f132c2a0503d85fa10da81dc43308720bec23c503988660bec21c5037838e1caa81ac433086e0cac473503384721dea788c72d1e221d7a4adc5f712b625da818c761205f21ec1bd4a279ff21b2c7b686ab144e1aba816c5a109d540ae11c8827104a0e341c881ab00fd2d8610c8b60a053111c813c81f1151408e39a835510fd40763978841203a1e2a80fc03f2045407642088b70ba6407c01f88b9203a071439788131ed621b447489750ebe174c2d385f6a04b221c3318652a0472dbc80850218cbe18ba80fc8410e5e204c43685450ebd407618c8c36a03721fc1d283a30e7204240868b4ea03311041be501787ea316280ac1cd0261404e3a6874f133d40462e9900f838a2d22806c3a506320e9a7fec60d0a2219227fbc26907de0ad27f8c0d106ae0df2600c6330c6a06bc6004bad9cc62eb27f4c7c500a615ca7ccc7730eea17127cbc4fd1f6d3df600c801b00853cfe28885151ef93cf60f581649e471bd46274ec387aa3b0a790c6590bd23142788c4d70c5d3bbe05580a51e413a3e37a88b69b3f07ac1f4816499bb181434d4cd7818e03f23eacd3d1635046e4838917023607740a040bb9fe2001c05d87d5117627d44d88a3108820d4c6898fd30d7e1b045b784211ed2305c0df8b4898532a6c4638a8a90cf07cc17282c08fab26c45188f23117502ee54588c713ea26c45188a9b01761f544338a8f18520f5c534866b1d1e2a42614c867151e27d44d88a3108820d4c66b837d0df2037c548866b14d1219e4fa89b114620d4c32f8677152229a437c83d71a263f4c47a8f648fab1bb4545847d150e27d44d88a3108821f541eb8a691d3e2a4437c86f11526219c66b8a8e90cf07ac454881310062a5454c8fe91ddd1f563ea86ed08fa2a1c24089f5136228c46898fd319ae1afc36086f916de2a4448b888f1d3e195c0ee8a69020e037c0a047d593ea26c45188866887b07dc11240bb888222a44098803152a2a6445b847d150e21047648a96800f3fc405d8893087a3fdc61486830cea19a4616835308821f5400383d313e229d453b8f990df63c42003c35308821f540038f3c985330a478b8d9f078e1a3c1e98f3f0dda344c7e986bf0d822dbc66e86fb0df23ff266ecf97118e33745724f3f98523c5c791c44106a6344c4548fd31e46108440c818f1e75367e78b8f3f1852001e68986c11fa61afc5db8931088222a440183531b3e107c7b4800705813cfe6148f171e463cfa805c0df02853e6637c8f9914ed3cf61a984410faa29d458186f11e793fde2208dc7088222a440188c715d2391c5768fad911231727cec8c715cd219e2208d1311523f4c40c879310cd3e5e4638a7090cf3cec37a8e7e887b219c341867511760d4c22087d5087a0f4c4f889ad201a29d221ec35308821f544498c2d08793e264638ae28fab28b47cc8a48887b110445488191fa6344c3c987d51a261adc21e47d5941a27243ea486790ce22ea7aac5450c453c66409887690cf11f422088a910263c644334f25918e2ba278cccef1f2e0f1445088c71d51219e4338f17918e2902433c441115220646898fd318521a3c3c987d5981639fa347c8c7140910f62208d1311523f4c4018793103211fc78c40bb9fe202ec21e89e1144a298434787d510ce0f4c540866b0cee2c6458686fb0df23c466898fd30d821afc78b47d5887a1f547914867887a3c443eaca61144a278443387d507a62a04335867716322c34747c6f919ad219e23f848114c2289437a86f111d22c6448a86670cd6197c57f8a811fee2c323eaca61144a278422083530faa335c37c88668fab29844f08b0d0cee3cf4540468f887a1bb434783d3078e2a0456487d50de23a3a3eac43d078e2b241e98a810dda3a7c58c86fb0df22c8c32d8a61144a27842208d1311523f4c35988191026200c5958b350faa1b0478bcb6f1ff91a3e3478f171e4711041a98fad1a253c5e21e8f1194c228944f08f3f1b3f11041a984211ed2305c0df8f168d1f10f434783d31b3e2a02771c81310d9367e5308a2513c2110468988a91fa6204c4018b351b3e2cac3598aef08fa2b245308a2513c21bb43ea8b3b0df23a3e74f8b189b3f2c8c37a8e228fab2c3479286ab1fd23db40f58eee8d1f10f434747418bea21b2347ce8f08fa2b245308a2513c21bb422083531a2622a43c9881911b639fc4bf86f50df21b0c58c8f991ea910f6220835307aa344c4548fd31f3a0dec7b487930ffe) (ReplayFast.packedGroup 6 0x1e34437872d1b713bfe4dd83971352268445c8c25116e07145f649df937600d400a8013002200cc850899513e60f9c4ef87c5138e3d5482b89cf1c1a267c3a28eff0efe27b43ff8d1d1a99415e32f8d829eab26ec0098015002227cc1f390a1132a277c3e288931396415c691888f1eaa049c6e183be9eab26ec00a8011002642844ca89f307ce43b44cc89df0f8a272c4e3899701be3d52691c9cb138e00c401789cf0d0e180c28c81eb1a46192282bc01300220054850899513e626ec1f38031005e415c4d78f2702c2273c08390870c0642a432450f383c61caa82bc013002a00444f990ed133242844ca80df13760f9c84389c71eab21047aa905721453d564dd83e7005e00cc87882af048a1e34436879110f23d52878c33721df210443749df802a004400990a1132a00d401780330f021df415c87ff0e8a0cdc4ef883d10dd421e01a802f00661f143c082b90aee1ffc84350ed937600c401990eb87c20e42874c1fb03e20dea850c035006642827adc7451eb5439e1ae860910fd41ae273906b1925415e00a80130022415a872c45b0725415e401881320ae267c3a289d6a1c71adc45550e19842262286fc6050d6e18824ddc9bb1385437606c80c4a1b710ec21950d985aa10e286bc8eb21ab247c11250d38ba61e2a868c3290fed433e199849c9e3b086c78e50cd8df2145432250cb907e22e2864c1c9027143163de88a0a18700d4018865f0c6142ee45d8c1711f9385e3289010937726ec46389e2982731744cf44038d06100a4ddcc13006200cc4dd89b7089e0e4a6f7c83f174533a64eb8015002600444ef88091c7526ee60989bb002a004c0088ce9131e37bc4eb88c51c2e27b283dc85111d1419e61285f69c2f0f2c1a889a9134200d400a8013004a004401990b31c2e276c63e87430f6e1dfc4e387ff1fa2229c45486b30892419c42383b916922dbc35f907a9c2f0f2c1a889a9006a00540098025002200cc12883a316d6120c4cf87450efe1ffc45388a90892111c420886d116e1e442d4901e9bdf42ec10f83cb06a2104c4d4802520520dfc1bd84492102327448690b31c2e03440b48def10f2204c83450b3890a0e940e188baa103207476090778b5a229a70bce171a1938ae05c81689c2f26bc1e5821f06a20dec224843b06fe40a44d489a1006200bc00a8013004a0044452906920e63b0439887350e6627dc2d6899f16d22dbc05b83a5201a11ec5a484310866171c16a81eb0cee02840e6815c9bdf0d444d0802510fe408c3998b69021203440624ce9a1861acc6a689bb2176430c6098e1720ee275c1e58def0d6609f41a888931352005400980250022272c35f86b70d82262471589970d0e422c64580df0dfe10ec22388a506fe1aa43558c9d11d615e40bd891f044a07c40fb81f3074621fc3f1847b19d2267c21885c7216538ae6098075006a00c40178013002200cc1ff81eb0cd6056c4e781391c56074c301809b02f621fc21c86ad0e5a0b6c3f5877ea0ef0f2c6f789c704fa0d444d489a1006200bc0129029218a272c35f86c109ce41dc5b7908111c226bc02681eb0cd6155c0ad89cf184a041c6cd900d169143166f789c704fa005400980110cee43144cb4e179bde271c00a80130022431c70b8996a10326a44d080250d7e037c1bf84e7193a086475586229c2f0d441e5908b11ea1acc4d489a1004a3f4470b89cb0d7e322c5b788a520ce211c8404fd1888e3f42862c3510796422c47a89a913420094409902920ce211c1dc8b4911d22dbc49990958b523ea2845c485021a0e92833c9a91342009445b88b910da071424185f30bea23626f7c6b3002a004c008908b1bde1efc3e290669bdf00d401780150026004401985770ae617c42879095004614bc4ca901d1082275c6f7886ca12b431484a8648a18f0ffc79e5095820e044484a89aea18b00d4018801500260044301863113ed422e1e58351002a004c00886810cce19cc4cb89cf1396322c35f86c1088e422a861d0bb006a00540098011006634344eb8c9b114e267c3ff90c18e8a1dfa83cc035006241e2674c9a91342009475588e903e207cc2418ce907720c7a85fc0df1352009464a8623033616b485ec44d11b62522609cc132175003600a8013002200344cc50bb802a004c00890a3918a27b2850c7b918f93d2646189ec8807100c79e4c13937e26ec60989b71e9242844f14f499376304c4db90a308fa0d644d489a1117238dc60b83a507460ee40e1808d12623d2285cc6bf114d3d261ac847d1ea600c400a8013002200cc1c8839307e610ec4c788a9083e092412e82c0982742e4220847d06b226a44d080251152344c7a988b91c6e305c7a487930b62304c79d4f3d806200bc79e50b9806200bc1e283c9079626bc4f186831e7912861c884a1072542de25e857ca16b344421950b385aa0282251c031005e128c250815aa163236c4a4844aa15f00c40198391095a0e4a856c65d0cc214ea855c17b0d5542a628c89c6a14300c401990a0a14f00c401990a588ca0e4a851c3c5079638d44db50a187ee0e4284fc44f0861427600a80130022426e46289f2a13318143105097908e1be445e5095806200bc0f5868102b9424e2d385a919a542460cd81971995423e37c8c0aa11b050c7ac8146a11726a40128603022233541d2900d203e1922844c3450669)) (q (ReplayFast.packedGroup 6 0xf9c4c7821f0e5e100c834803301420054009801113da41e44e580df06fe0e0c43e8353217d0286003901d13ad009600389d7002a004c008800d13760f7c4cc83e9132e26a44d08025023622ec45b831d014226243058f4920461914087810b2085028600389d7002a004c008800d13760f7c4cc83e9132e0f9c4c7821f0e5e100c8348f1302362f542d789a9004a0284019810f1dfe36743258ed50282146c27580db1fb1046e00689bb07be0f9c37c86fb0143001c4eb801500260044397898f13760e5c4d489a1005e21043c688b9049e2fb2019c00713ae0054009801105ea40a41c189ed01be0282018c44901b60e0a017c0150026004405d8998801b00540088013137600344468995000e275c4e1901d2145003600389d70236003400a8013002200c401787bf20c900c600a80130022263c00389d70236204c0068543080626a4018802500663434454843b03360e2c4cc9029210241a4760806b10f61ccc4b0907309d5233e4d78274823700540098011213a27b2017c00713ae26ec0178015002600440199050814341e44fb400d93c6272c00a80130022418c00680a1139e270c08d8d2313b6428c0098011002a270c00389d7080638d44cc8603119e26fc1a98bb9210a1d6443f48cf800e26ec2448da50fa1046e4f189cb000e275c4e384e7002a004c00880a1139e180c31189c3006200cc4cb80df1ba102864e389e3139600540098011137600c401980a11e4e265c467863b000e275c27380150026004406f811b0c46041c30290e08143271c4f189cb002a004c00889bb01420efc0838127132e18ec01880330236233a4d7c33121a1046e00389d709ce100c4dd83971352009406f906b0c4e188c0a085b110f2182477f8195176a046c1108b6e8143001c4eb89c71396139c00a80130022270c4dd807308f61224247849102fe028445d86ed19d227b48538999135e262436786aa935f181431180df0cd626ba674c007002a004c0088ce917f626243028c098d6e187a4f1d0571386278c33b8f3c93c700540098011139e270c4dd899713c6302408381330766073483689ab13da353435990b4a0db004c00880151c6a26644df8015002600447a4898920f2353480489ec9e93182c7a44c09802a004c0088e3513321854201800713ae270c4dd89a9004a30d41df89bf08f6329c251898920f227b481484411156302484249e3937600441de83c1092204ca4d9c21f1a7621ec5da400d801a418c4f1400d800e275c4dd802f002a004c0088033001a26cc828c2b504d2091461b8994919f0e444db400d801a271a15ec84b1171003613e8403000e275c4e180150026004415e89f71c6a266410f8fef119e2054409881713da41e4006896f89b61ccc3b1400d80220054009898913da26644d08025001a41441bf838310fa0d5c1aa818d03361a6c34e88d30b9e25ba828c9bb00e600540098011032e036c6ba89af131a41440c089aa801b004400980151332224c4d48025193a236c4a4906d001a0dea836c9a1004a0d5c1aa8b68801b003422648cf802a004c008800713ae38d44cc821f119d0af600389d7138600c400a8013002200cc27382bd1d8226dc853838b1b9227b215ec00713ae139c00a80130022204c40b89ed214e266410f8bb510f2188c06c80e105792f960838be49e931bc43234d8390761fda604c81d1e75128e37888ba8807270c1e280150026004420189f70946274c71a899907aa26cc1eb89af0cee431a251c3c5002a004c0088e351332128c4cb83d3136627cc8548995000e275c00a801300223d22251c67d1b05100e4e184030026004400a83c50946278c71a8999000e275c4dd80730912123c24889bf02fe028446189ed0882344c65c86b30d6e267c60489888807004c0088015078a128c4f18e35133241b4201898ea0db26ec25189e3078a001c4eb8015002600446d290f5132a41b47a4d01d1e91100e1e989f3080626ba87ac00713ae00540088013215226543e389c71a8a23044f650a9937600bc0198ff78f7a3fda251c00713ae0f144dd8031002a004c00880332152276c4e184a31b4a263c1ea8dd08947270c1e289bb006200540098011006611ec2478491014222e441d883f133e1d2c87a83b304d2263c1ea83d9136e26bc251838aa1eb26ec44683c10f66041c2878537139e43b63018648a15f09a46d289df055d42a64e18893000e275c30a83c50062005400980110066348c4cb83d71ba326dc853838b1ba227b2691c9bb005e346c79e86811a45428635490878bda1fd282ac1dd1dff06dc0dc88ba93bf0c941a543eb87d201de0938c3480eb049c3358c20800f277c4f19055000d00d61978274800f004c008801513be278c84389991376222403a803500ee00cc77f87c30f6a263c4ca8841000e26344f983eb09120ef412290a10efe317441b50a18e5a1e32843c9bb006200cc1f283909dff01d401a807700661e043be8745106d304e1ef89c293bf277c4ed8033006a005400980110e861dfc4dd888d1dfe304a7aac3e903d612da77fc0130022005403a80770fa6426c41b49df93be270a6dcc2750785277e00a80130022277c4c790af133226ec1cb89a9134200d40198841000e2f7c45b81c51b723bfc243886d12aa1ffc046877f0ba61cb43c54db9802a004c00889df131e00d401983190676) (ReplayFast.packedGroup 6 0x85e10b8a4b1a76347c6314c9982ca058c063813898c7180c52d8091011e024c3238f492226294c3598d330d9e187c3a18a6709ae318c45342179ace34ec4af8a471a3e296c31d91131ffa191c32588790c1e143c45b883b11760c7464c9111048a384451d888d04d21ea45198743042d444641d8dff0f6322043d84c99815e02b404783c519324444517801f1c52058c44681389a77446469d8a4b1ace18ba69dcd1f14b634ec3dc8a3312be291c4f580a30122023c4d380930c06191c7a4864913521bec8898a530d661b3c30f8a6709c6151445588a705ea42445b78e811691446626b9119223e292c30f86b32239447e88c8d67223b444c32351198122023c04986030c16292c52991190d96444a88ccd1f14b634ec3018a4b09f6023c04880930c16294c3b887b90e86257c52388b719a220ec52f87f71ff228cc0679119145e446e1ec804b02854466048808f012603e40768f4d017625f416b8a3e9a77257c0388a571a66444c45b883b0c8e3b5443c8a4b107e297c31784d70a0e33b45a342179a3e296c69982170c5d14561ea8d3a842f291c28a8a5713d6028c4d3807109ae141c3b184cf042e19445a48d9b222b28ec5e5c88d1105257e68f8a5b13d602cc05689a70a862f2c52b8d332226257c3df8a33222a192c32388b70a1e21e4307860d108e15bc29084d712ca1d8c10b8650a22b347c52d8bcb12be1efc51980af015a041c88a8cdb878a0f6466d5115820e296c3df8a331a66444c52b89eb016602bc05680a30122023c4d38093223228bc0ae80cf223628ec08a8113222a135c5d6856f0a1e191430188b71496212442380f916923d341c58650a22b033c048808f012644543118a4b01f244747a6511b815a02bc0ae80cf02c61efc51980b30122023c049911b07c615bc7a684d7223b087c883511994b634cc8898111223228ea88dc88d0f42333c1e1511999a2297c88bc88d16f944564f580a3134e21e430688b70ec6212488a495f9a3e2f2c699911314ae296c31d89eb016602b405189a700e215d42bb850f0996135c28591110c8a192c43c887d0c1e183408388b7117611ec18e81c112be28bc7308a3b111a0f0c1348a330ec6445610b8651108e2d224afc0af015a0244047809302ba058c06780f91e9a0dfc10f895f1465444e05980af1b61444605880af015a02440478093078a3264517816302ca031c09c80f912fa09bc7a682b707aa28ca5e5cd1f14b602cc05687b7179615d42bb8a4b0a1e135c887c603016602bc32286ed0e561acc30f510d878a058c64c8a2e9a3f33bc047809101261bc452980af0dda02cc39586cb1496180c3678a670d661be437d89eb0146269c30f84d71a3e188445388ab032e16bc17a8b6f1692215c885c791063222e2884c0f90c65441e3b1887b06fd40fe2ba903f0aed4416046892904b136be05880af1b5d440e41284f90fea17ac26a5101891243fc0cf8b58a1ff0f7c1c750fd8f7220e287dc45b086143e640087dc9c2321f470850f7956e359456d4035878200d41df50f5803e03fa870c2d70ff542fe1c8838d035642fa868c38d218f115c22c807ea1871d241c8838d0ef61df40d585c1217f0c2403f4b758ea61f9c1838b751b6542d616a843106661fda7eec3111fb942a63de8be0a14f229c4558819088a327284ec433087206bc17d807ea0fb0fec1fe8054a0f3114c0ba81b0a0e7136430e838306fa0bcc0fa835716c541b6199849f013a2182832c7490efd418e331862e8c27170c0d7807e8c2318443094e718d3e1a640de818f1ce1415e31b87770725414613387aa99932074664504b8882111c243892b1939410651d8019002e006c4f7502b8e8e1d244f7500f8d96413a7ecc02d00561d92623c47d16ae0e8c41d8c469f4728bc00c801b002e265a7c7c83d15613df62b48c80975b12ec7d14007800e2eb279ec00720813c9e0038f8e9deb001c7be4bf7800e2fda778c00720953b3e003902a9803001c6004e65800e3bc2728c0071d9d38d60038ef49c2f001c7324097800e025a04ac0070129010e00380428133001c04c4045800e0112709c0071ca1011e00380469ba3001c7094d95800e3652372c0070dc936ce0038db29b17001c6c54467800e119a5bdc00716f501fe003807e96ef001c5bb4b5b800e2d6a5bcc00716f136e60d781a30869357e2e085069a9b19cc78f4d238de222da674c73110fd304e2da859697ab0c041a54b61834205fa4f1c83b0f65276e17c82d89387001c4e149d787960d441bd49cf87e6357a4e5c5cb201d271e3a5888d0f65270e41d88411c2626524dfc38f07260fec11f49bb8e9626de44587b2935f07e412d49ab89d213845b045818632385a264c581099126a632485d30c8d268610e821716c5100e1f384891b490e2e10c835506fd046e1f383ba80e704440a0402581be26ca00ac12f077d00363a5885b20f9001e4dd800d000e304c4db4013839a04ca008c6f119a1001e00a8013002200344dd89f3000e275c1f3898f004a276c4468fef16fa267a012c025138500ce29d865c805f1af445540258f0600344dd8073002a004c00883df07ce00940118033131200bc4c68489023606044d5843313da10ec45586b30d6e430c4fb411b9376223c009809b025e36e2050c6f7117500ce00a8013002200344dd83df13320fa44cb800713ae))) (q (q (ReplayFast.packedGroup 6 0x10e421b848908f1257e3a18a5b0e8a297c2808e0d148d22f6047809101262e6403880330e8a1d1c2cc86a914a6035c32f8a4a81af1adc3a28d3880672e64048808f0126295c06b874b0ea61d4452d897d016a33e41e28d1f1e9a257c52588bd149e00cc51780df21be294c5c28a3f13570d4c80c4033910219bc0908032917b40a45d080e113d6028c4d388bd1356303a5d0c60313d6028c4d3838b1996188c36086bf20b1257e0498091011e035c3a9895f0e96296c3a8897d173218dc06480c70d56294c6ad8ba1149d384635d88a69ab71d443a5888121592e863058ba10de219125d0c5191741347e06b87510ea625f40388d1f1ab618dc33982169ab71d443a9897d14ae1d2c52d8d1f19f22e644518091011e01bc03680931496356c11f83930876438c5298b85095a11d26adcd1f1732228c048808f00de01b404983f3181e084c1c9843b08ea2e148718a5299f3295c3a58a5b0ea21d4c4be8cf91a3e0e441098c0e9a3f2e64048808f0126033c06480f30d56292c86f8a5299f3295c3a98091011e01bc0498f4d0482204c67c48f3889223cc1c14d07825a197267cc74b14b61d443a9897d016a2e6439689eb016202b40518091011e269c04988a70ec21d7c67c82210432135c2d68a33055e09143c784bb16d2327436086bd1496294c31b80c90d55035e52b872d14be035c66dc8090ec1336644083e7077d2e665cc86ed19a2297a5ccc74b0e8a296c80e8a5692bf295c26b88bd8e5a345a44fc6b7114d1f660838f4286c7133c285424782fa1aba10bc4cf0a0d04f62678d5e817f257c52380bf1f7a444c66c8b98817f04f410b81071a3e296c1b187b91466336c44f895f148e27ac05780ad0146024404789a7012602fc06780b702ba28bc087804b19b2302c45e8bd30fb2234c7a6824701b6037c4748e8d14960cf46b38639193a135c2fa8ec4917b02fc45e8cd9842e041c05680af019e0574517889f14760244047809311261bc48898a530d66359c3678a4b14ce232464b88ab146e10ec1ef8cd8817f341c09e8217020e347c52d83630f7228cc66d889f0eae27ac048808f134e024c66888bd0fb23d3468a88d311f2183c05f887e8fb3296c3ec8a3a848f0cec12382909a2b0d547ae48bd842e041c68f8a5b027a0d8c3dc8a33117a336e05780ad19b522f64af8a471a3e296c09e83631816227c3dc8a33042e27ac0518d15021e012c6938849067622f418c82909a2b28ec08380af015a28bc6ad8162913f347c52d813d06c61ee45198217020e257c52389eb015e02b405189a7022204540898a2f02c60574067889f1a2a3ef460589091699345610b8107015a02bc0888a2f02ba033c683d11317331acc6b38ccb1495227e1e7889e9213120c42488bc913f0244047809306b6290c1fa8f5d1e990c7e24188490676093418f4363842e041c05780ad0122023c0498a571a66444c45d836310fa227c1cd8111145e290c0b1815d07ea0ffc0678d151e99227e10b83630c82183430788791a3e296c52b8d332226257c523889f149622ec45b831d03820244047809314762e647a6884713d6028c4d38b491a4e194448482191e661d8c1eb84d707163336067863086c7347c52d8a571a66444c4af8363148e085c45d88b7063a20ec0e089eb0146024404789a7012643343228b491a4e143c2888ccd147622345cc87b31e9a09a48118a3311a60f5410f80b706ae0dfa666c9eb134e318e089839f1df92e6668f8a5b1a66444c10b87d9917611ec083888d0fb1227e08380af015a180c27386231a0e033c51b815d145e044451d888d117611ec3eccbef14850d8e10b810712be291c68f8a5b13d6028c4d380710e5a1d0c3a68b9914ae34cc28380b5222618bc525860309ce191443f8d070ec622ec288839f03ea3cfc46a8362827b347c52d813d0e961d0c52f8d332226334209ec95f148e347c52d8217020e318c31d80930fb2295c6999113027a292c45b883b113e14e4265862e913f041c05780ad012201c43d687a9111a18bc51d8507022200845178a4304e60ffc0b1413d820e27ac05780ad0146269c30184e70c8a187c311850f0a22033c0cc8f3102ba28bc088813d1476155c44685a90f5e09141348a3313420a3a3ecc95f148e347c52d821713d6028c04889a7199a299c3ec9113117622dc23d81c110760c7444f87ff1152229c21d819b1c22292c30186bf219a19145a4850f16de1eb43d484470886223451b8a3f148637dc6e682729c233c6c889863b012614e43d687a9111a18cc51d81111c6e28bc51f80ed1bee25f244fd1130c76024c6688a5f1c221de43bd84fb0a721eb43d48205111a25f43198a3b01da227a708c0711f7e1de23eccccd14ce085c4f580a3134e1acc45388ab05ea1f6445d88b703820c744238d6710322d24525909116dd1f666668a67042e1acc45387ff0fb2190c3658a4b221e34ee26b8778999b02440478093199a208c52f8cd10de2444c3678a52999b257c68f8a5b042e041c6318091011e024c3bc877b09ae084c7088f4d1a0e292c69d80cf0c5a33341c14d07815e02b43018623019e037c6834e118ef6084c3bc84d7020e318c52380af015a01c481982331466384452585050c06188c26580cf02ba28bc088804b14760a3c44682450f5d384627d897d01e634ee3198faf0fb1318e05780ad2219) (ReplayFast.packedGroup 6 0x28ec47490a71eca066c45487ff1006297c355817f1106007444682d91467218c3fb49098162292c52188c714c602fc33b8a2f0e2e32d453389eb0146024404789a7012622dc45d8c0b10922424529860b1f7e3354474808d12aa121c7e98e23214d242665a8a67116e210452d8cd114be22ec09f86ab0d5228cc3ff8dc9121128ce6688a5f116e20ec0198091011e01bc03687f714660b6451bc01d02fd28ce0be8cfc921311ec01987eb0862220c51f888d08fa28ea09fc0b11ace292a058c0b1027e02cc0578091011e024c3018605149e2d94529866b0dfe1caa058d10d027e24243418a630cd6293c65a8a6714861a045238c0d223e18544f580a30122023c4d3809301621b047539121147628dc64e88fb224628fc2448daf1e9a23a44248fdd117221d418c91290c9214642a48a5b1b4a28cc1ea8290a25304ec05780ad00da041c08b815b016a040a886c13f12121a0c531866b149e4434893c8bb224b07043235123934e028c5b789eb1cfe3da445d86fb169128de7e88fd3146e28fc6d7c4891b5d448660689eb0146269c6cd8d4b16922dbc7e8881b1fa628dc4548a3f08760bb417888771dc2295c6e6838f1466033c311854b079e0a4a753c9eb0146024404789a701260fa41fa8a3b1e9a366c6a58fd111b102c609f89090cd6293c75386f90df604fc3358a4f223e290c65a8a6713d602c405189a7114e22ac17a843b212232744748d4b1ed228ec51f84891ea93a9e65a8a67027e24243358a4f223e27ac05189a7211e229c45588b71176191c17a90911092070446c4909a23e290c09f8cb514ce02cc05780ad0122023c04988c714c602fc5278b651a361cac6e78a3b0dda294c35b8621019e05944f580a30122023c4d38093078a0fd47a68351216622ac7e88699116e24242248ea6a23f32d453386bf114e32d440c8a66a23b1b0445551198d7e138c30f511382ca058c0638102a2230fc4450510d827e024404780930df61bdc5278b6514a619ac6e750cd8ef21dfc15387cea15b1a6445385790ffe1fd2839c47b18dd04fe09f8d30a0bb17dc43b4d4b909235ea19cc0df070504fe4498cb514ce04fc35f86c10672180c517863b0c2a27ac05189a7017e303434385431a9621247df8b4911d22dbc4ba881b20ce22a480cc2ed10ed3efe08786fb0c8d352e65a8a67116e1bec6a58f3f903622a478ac2ed10dd352e4f580a3134e01ac5b789791692419c7ee88749a730f9c6d24d338bae3c52435c2330725174642b88b8827f0ce43018a2f0c7632d453386150066028c4d386210c3e325c45588a701ba135c2d78a3705ea1ffc409806b14ae25843bf8779042608e451985d10a8604fc28c8a5b0f6a298c34380be827f012c3248555027e21aa2e8ca57148e13b43db84c10976352a19ccd31145e0ce452b8cb514ce34cc52388130ba134ce65a8a6716ca293c048808f0126199c6e78a5311af204c44f45d189ce324c83588a9114e1d9439987350d7e0bc446b4339945e2d945278cb514ce27ac05980af0146024404789a701260ce4333872b0dda1bfc52986b70c0a188406e861f21c6229c66e8699116e22ec2d085d0867328bc8668fbf2032291c04780910126293c82e910d196a299c19c8f4d1a6622a445588190d8241ca699ccb514ce3f4406f808f0122024c5298b6513d6028c4d38449088228fc35586a902fa33f479f88a5100620643108a5f193a3aac2ca8d3899fb00cc45b8cd11076297c3fb85951a650ce665a8a67011e02440498a531126185467e88a9114e066c35f9111149e222c8568a5b1e862f7c0e28338a22300cc441510d996a299c30286b70066188406f8a370c3e438c45384d709c6136417a877f11ae084c11c8a3300960a3c0fe81fb10fd417665a8a6713d6028c048808f134e024c37686ff14a61adc302862101ba187c87188a719ba1a6445b88bb09c6174617a81bd0ba24172866c43b203228bc4498b65149e32d45338615016602bc048808f0126433488690e31156294c36086bf0dfe1cac3338a4720e633f451b510f84260a3a67eca4f16ca00cc038880314be1aa42ca850511061de43bf888b19f941ce4f580a3134e41cc629510d887632d44548a66a19b28bc1e283d707b20f4451b8a33148628ec11c84a5111e38746c550198ffe3cfc80c8a4ea15b222c6778a5aa0b303fc1c9501980663cce79988b69f7f28bc1e283d707b228dc5198f5d84720e3279fca4f1e8632d453388a70d821adc35f8f3f06713d0e2e585d710d93cfe01981c511723cce4208d4f14b50ce64f580a3134e1bf44c2898b16de237419c884910dd3bf62ca86a896831ee45a04e8d8f161e4439d82589b9f02cc057872b0dfe02fc5274d5b80662f2a69cc1ef12f934ce16b897c9a3f0e440638d8a98a70f5c64580df18a5134e269853a99f3032c3554ba189a615025ccc36110fd257e1e182a1077d00ce0198cb514cd00ce4af80330e8a373c52f495f80662d945cc895f1496180c038863b0d6602cc056809314ae0d8c30f84e7148e35c452f87510a821c842b74b998e8634ca4afcd67006522f60be843680672e6405780b300661caa06bc0cf21bd00ce047809101262e6403880330e8a1d1c2cc86a914a622f4527860b0e86296c3a4897d00de0b6c52f88a300da035c525843f12be18dc06480f31e9a0d441a98a3b147e)) (q (ReplayFast.packedGroup 6 0x474e229845100fd47463db8c70a39f22cc8e6c45f2397117403f4cfb871a33ec1c951c989120ef28e3c5190de22bda5bac2cb086100ce0198b748c2700cc309507d806641f284ec033213942fe01990bea1a300cc86850c38066430a003c033000d3cf60198f3c9e4f00cc7934ef580663bd25fbc03317ed3bc60198ef09d9f00cc7674c0180663002732c0331cc938d60198e349c2f00cc70b40198066006200bc033002d006e019801a9b2b00cc6ca4d978066365a372c0330dc936ce0198db288cf00cc2334b7b80662dea5d7c033175d0156019805480af00cc02b4b9b80662e6a03fc03300fd2dde0198b7696b700cc5ad4b7980662de28e2c2f52161470e301887ea383181c3048b4ea37f00cc72880170036006402387aca37b00cc36b86d300fd46ee3328634a3730e441158042835303e40d48632a35703e48d54cdb8e62336a8dbc305048146d61f68e909e6b00cc00d8f34a36717042e18636a36300cc11c90330efa170485f51af996e21ec1d351ad9102460a863c033218d46ae01990450722001c8d4c305035e11d28d3c309060e0e528d2c0f507ea0e3a8d1c03316b61fda8d0c6530cba19bc0984f398066006c79c5137806622341e087af226e1eaa8cfc1a32291467632b919b818e04c25b6c1d716d9466623e8af11c122b7a8cbc72f043e1d8a8cac33104e5464e31986370ce6141a8c8c0330dba1b8403f518f8da61aba8c6c033002e006c84d518b8ff61fd419682d8a31300cc00c8017003626328c3c7f50ff21d4c8c2c32b05b1460e01985011e3e1de43be8e1f0b860c1c03f50c5910a43128c0c09f05aa166a8bfc0210b220b6a8bec0330b1a01fc368816f0d552f263df8bc8a2f704b41e15179845a39628bbc09b013e14e48bac01f026545260e69148a2e706940f6517190062ac28b7c1d722d145b6273854ca2d71edc3d55169839e1aaa8b3c175086d459616787f6a2c714ac329516187a22a7a715c69d0d3206fc715412b825602528afc1d301990eae23e83590755457668b88791ad9456e08e8094a2b30994641515784c60ad28aac6690ca507fe0ff82c09c7b1cc471e51538a3230ea8a8caa106b22a7a8a7c5b70b31453635886a9034605fa8a5c81315ad4526065817ea28f229c4098ae8a28b00cc00b8ef49f1f3e3c5575143824a195a8a0c265077944fe01980190036005c4f6513d8a8244ee2b985750b76142a89cc7ff0fea389289bc1d3173544d602982b8a2670cc47285103825e195a728c0331ca13f3e0008fce988f0d64623495990f2256205dc3650175322e1eb8c8aa09b1d448814d73879235ca42fc80d20991ec6019819f00fd1eb63d887ac90bb217404f885e9f9f00ec7e7495b8156256a825c449209502ee13e80ba934300ac4d05043807e410a898c365017532ce0158cb29d3300f474c51038b06440a048c4cf01213a8e4ec8ea2a1f31cc487c4e558bda3952661c7311985272e05589caa02300fc8084ef391163bca72bc74f1cad38764478e1ca1c31d4c8704075911e01d2841c3e7210540b632f8e769df312f481647d785d21f5a742c7471d091db61948ef880e3178c038413d8eda04f24edc20713b540560659014a0271d2c809512f8ae617742bb512d8066006400b801b132944ae0198019002e006c4f94c7198e244a2009c0cb002544a60198017003600646e84c2b806630aa728c0191ca1448e11e877ea24322241f88faaa23f084c26b8780a22b11f4735510d8876033c1c750db803a08cc6c5502781a20dfa037cfdd00dd3d966bc86a89e67223c09383e3078103f600e80fc9d4f21e43104e2d803e05fa70dcb6f1395373e06f83c906f936be23d90da9acf03e41fc83909ab708e4698c3f3071933f617882ed0519337e3da8885114132d63018d6c98173b845e1c2870aad2d96103823e94cf116c4594a63978615ba52fc2130c4e033c1ca4a5b85ae1fda52bc2610779293e00e810294970fe433d80f91a8524ee49d833e948f0d441d34a43821a0512482c25b120a24cc19f4a3f8e6a07c43b04a3390ae22e418c80ae945f110c81349eb85e223624d3c731100225f61098760827f1cbc3af40b3803e03f2058c23f071902be397878c815b20243988cb90ec210ec109838c8127081411f408f902e3272038c4d10a7501be4248874806734c40588a4b0066291c339813f015e02cc3958093011e373c3868f1f14ae32d453386ed015a01bc038901d1072296c2978e2d116e165c66f49098cee340a05fc88f110501b630586f1191900ce09f80b1149600cc05980af00da293c32f872b0dda3cca051c6bd0d762dba048c4fb1c3501b652188c714c602c4525803313d6028c05f8677145e242437c86fb00da22e442488411692296c88a89eb134e04441e88ffd074a0d6c1ae865080db02c4525808f0122024c52189090de2294c37d86f9118e298c05f8677145e1c5c65a8a67027e27ac051847b116a01b451f86a90d5605f4519811107a2352c7fe8b49129a25f452f8c9b10062014454819b0d8525f60be89eb0122023c4d380930b2a25f40f782d70ca210c421d844f1fe23d3251dc5191b7928ce51f8cb514ce00cc048809314762d947ee886f0ffe200c52f859512fa356c16b8a3296cb27ac0518bec80db32d4533813f006627ac0518091011e01bc03689a70126104c23e847f1fa6) (q (ReplayFast.packedGroup 6 0xed4319530387be28aa979d2d108f62fcc9795301876a498297fc88f0cae194c8a2812d0a62011a97ec84b15d53d9604f8f64a5f7132c29c52f9819604ca97bcb3710962cca97acadb16e22b5a979d261039e0ed435485b5099a4b1c28352f18e02006a977c88911054bb64cf8b7113212cfe59f8aeea5d71abc70ac01b002e385428552e996c222ca973c1a122910ed606483b4a5cb0d64301843ea5c7032c80a83b502c92d7e5968b5f166d4b8671288a8a5bf159c2dd850ca5b701ec03e8474a5ab156c265850885bb0b748b7801925aa4b6a96ec22f06154b6e16e8d79259d4b6638b86a88c9b193429c52d796022cdc5998e0d16354b3671292cd16594b563a992aea5a70b4410852d188e64b3e96586a8a59b200459b52cb8dda333a964ca6916fe29b2957c33306561fda29ec1d7039e1ab216ec53d255e0b742b4809d003a414c1da8632a4434ad407d822f00fd0ed60cf817e85bb14f496487750e02378c04e809f093e1d245e5801d20a6220c0bf8889111e01e416e83b482a31f3c8ea922107ce0f0402b814b02a218ca910c7cf23aa0f9c1089221055d4b2604e853d00420074283807b02fe414a963c5690c65315e1a98c56a55f14f404f809d00424abc2c285db0bca14142b4849b258b12ac39552c3911e194a960c16102c6069408152bf8e6e1e3295ecb0b0e6e2c2295dcb37153a2b2c6b28b32a5731cdc67252af8a7a1c0495752b788ce22ca95ad1e925670f7c1c652b195a6180c56852a9804214148ea92a8a55f0274010801d0d5a4ab60bf807b033a14142b485670e554aae2b4855b0ca54aa6108807d05b94a9e25288b2a54b2ca45898b271c1a2be2951c3f520894a86594884b164d0ed64418211076a22428f5c09f013a0e341c980ff202e0f8c24e453d813e14f4829842f253647ac3a48775252f1f0c94b8882a53f0fec744529d965a2ccc54e919715694a6e3a78b9ea5332bac28c8ae0a52f222413c82109afb35f45948737164d14f604e91eb0e921dd429e90530a02140c217842b02ea220c108807f0f3e4754938830b252b0d1c3e7453da3d61dd43a4853d0e12179494a8883252e1aba94ac74911061abc3cf842f042114f68f587750e924a5429e87b711061aac94bc891085e0ed4108453da52a1dd43a480210a0a14f42da90e10d5a2174217879b04214a563ba8749013e008405f88830d521aac4458585085e141410887c504f147ae01090532522161435385db0a0e15a439584ab23d54a4e59b8d2b16594a4638086a8a51f0e341c983f901fd4a363988762a5172cdc5b88b2ca5132c1c5b88b0aa50f2c4c5b88b16a50b1d3c44147a1955e2aa45588e0d154914f63ba8749004214142da85bb0d5a17bc217853d0f420842941cab116e22ab28f5c585003a1aac217842b02ea22cc46488950f821f1c441820923d54a0622f807e9387270c420883f2026265292cc3c507960f0482047f1812e025404c88a310c2150c41d86cb117222dc23d86ed0d521fc44648be70d963fe40cf925902fe12c4218527f9116196293ec86f10da22a445385f5033649ee1768f3aa4f316a479d52778132025c16d899f00fa20fc2cc901b97ea1aa275dd01b10fe120c75d5275a03a26428b3d0c722cd49ce0e981cd087149c6197849ca4df07340658138a4db2ccc35b8b1ea4d701ec03e8476a4d305947038058a4cf08e41f98394a4cb1d0c32c86570bd2134a427c24f109e1e32931c8130ec149868298d790d5d497e669861f0c0a2c4292ec07f23d247ba92dc22b22ad4966395862f0b76180292bc5bf23d149563399242a4a71d0c3d487b30f7209ca928c7430f72493e1168ba6a49b135c696524b8cca4422924c235072946ee07c91baa48f1d0c3dc87aaa48b0cbc13951d18e864742921c7430f6e460a920c045078548fe1f483baa47b11045f5523b8cc2458a91cc057055d48de13283ba829f18dc0a7862ea46b1c5c388862ea4670d14157523182460eea917c535008d48b629b8d97092612548df4b418e862d0290ec5370922123c90e522b8a6a1eca914c3e71d21489e2448432a44b2f340969202a44744dc69c5221868e0b7290fc49118560f7c24791450781487600c9214a437216c42c9144a433247c475521787c2369290ac5350a6e005c02352138036005c00c8022a4230f8474851bfa37e44a43ca865ca41f09c4732865ca41b0adc15a82ff0695482e1f09140a41301fc281862ea40f01ec0d292058c021caa901c74f0e9a010a6c5cd8b01fe01e411f4d3f87b234fa900c7ab04e231c28ffc7170c6547f617f8348a3f719dc8c88632a3f308ec85f877ea3ef14ac32a51f595c62b4455e8b0908062a3a8bec70322f947ce1ff81eb02bd41ee191834890a7214c83d51f187d230d28f7c0f5071d3a46134888d0781319e340888f1e66049c7488d8918ce30aa8f6c6b70d3947ae04f809d00fe06042c9834d10620c2a8f4c46308c201fa8f3c6ab0d5205d48f2c58d00fd0fc61f883ef00a9478e22e88f6a3c31f1c33c83ef1141477e53883d11571477617d82dc96c7109c211835f06c211142218b62a3b708b43be4e8984560e32711c7ab1d121eba051cf690146388c747c8471d1d388e2408fd31c4623a485340a39ed23f4c45d8c170dee23a45a480a3214d47661698018a3af1ecc3d587b70a71475613782610f9d) (ReplayFast.packedGroup 6 0x22ec71e90c89deb005c77a8e5107854e6e23e8ac6a1932b7c23e8aca9c7b397423e8e3c9823059460890c902c14e6656f8b33166e2b2c9cac84b16ad38f671e8ad69cbb3974561539386b211f46d18b571d1642cc7a98c17088a0ee401d88d89c7b38f456d4e5d958e397471c538f8d5247ac23953839f8e141c2df86a8a6a3087c55a533d8daa31fa94ac01702fd47ae35492c7013a35e2889c841107e2cba16ec3f7071d097612e84cf1a5e0b725a3c7010bdd097616e825d0e3f1da4697425d84ba129e2df86cb0a150b76889935109f613d43ba82dd168e4cf426784cb099a09742df84d70da201fc9c9929526ea007c09c86d100fe11ec3dc8059272a4e5c00d849d0e024e3c35885f10e3e10bc18591eb094e4b049c1538f8e024e3a9cbc32b064a0c2a9cac47b08562fcc3585383917220fc9c152958dfe1ac4217842b0616220c192888b252a12729c9c4cf08f612245e59308a723200c576535185ba444c5a3825d0d964e425a3c4cf099a1fec9578b47085e1ac40eb9350a723097436782dd22264cf412e92df099e132c26686b309ae1c449bd88c90916006c9c7c5ef271b1e64441538b9116194a9c4cb0719a62c4a9c3d2cd250e1d7c99d538595860f2c556538395322bf47628a7ea7030b3c3fd511384ba1b2c889533d83ae4cf276cced916254dfe80a8654a6fb2c6c55a8acb1ae62a0a9bdcd7d16bd444e12e862905ba16fc26b8c7f19021da43ba856b0f6e1f14368807f22264dde95782cf26bb1fdc3fd92c98b26218a889c6cf0da21acc23d937726f64b4495d8e6d26124d9c455935d09524b240f59112a593189c1b780df259229f29bdc47b091202fc9ae937999a62b929bbc6cf21a212a4464537383a64512968cb3515362cc46b28ac89cab200c5634497a6e2008a16ec25d0b7e4b443b48775092e4abc16e93730d963e9a16ec02105ba39540eb801aa6e70974365825d0c52125c9688769255e1dd42df86b309ae32042ad87b70f8a3df43679373093e074c32a93759122220a9b9d2c326c64ad44644f7d8d421fd42f688628c5318a47be537199a627da9b7c3cf16fd0b7600f859505b9125e24b871104b94db6368807ea6832c3c3018b1a892f09749a08496a6d71c7c2f7535da6ba2c2a9b4cd1326cf326c558536598561eca9b1c4a1263a44c46698aa6a6c30e4c1c683e301fd4d7e1fa838ca6bb0af4584535b835a06bc1c9449784ba1b2c24b534595a604445374ce1a3d2499a24bd2d10eea1da412e85bf19023df47d3856b0ab61edc3e286cf092d128656892b10c3d125e2df8ce1092e12840d6934509524b94994d1e90719128624b86d1268a12849724ce18b7e4ca40d688c9256a040c08280c703d633829acc211012d4ca646486b308f61284994535795a244c45535329a65222e47c78d13264d4d56688830aa6a70f8c1c853518bda006a702c2cd00321d4c702534f83a6073c9a5534d88822a8a9a5c0cd01294b4612e86cb25a14d268f4838ea68f47a487f5345a6864b0c32a8d7903a6027c24f53438caa45243585341803e133416e4b5fa59a2d7a99fc8ab15e14cf604e81cf1af21ac299dccd3160d4b4612e871104ba11cc63f801f05bb0b743585187918e2bc28b4cb0f19a62c6a5afc8a716bd0b760d181cf02fd097623d82dd04ba461c968876922d213ec5f992af170a479c04c82cf0fee31743cc8862a2d34b2c12e92d10ed24abc8c382dd08f63bf45c286a922d2026499587b717be44b299ad0c707254b4696592d122de461c12e82dd1dfa2e148f386ab0d52025c4c88099059e10ac7e388b30ad244fc83987f710263c42985c7bb10c5461e8c3930b09f60b748b7825d0ed21dd428192cb255e11ec35586a91bc6059c0bf8593131a068445989ed0936127c0038c571e994c2e965825d230e1da495782dd1dfa4b3c2b4856722d24c2c6f1cde3002d4c2e39584ab13e54b3e99592cf0a094bce35486ab265605fc2b48567033a1caa8c3c2dd04ba461c8b792cb258f1aa43558fc7076a4b1a975cb2b1672407459852c595860f4453d518788e614f496292eb0d5239542f6836300fa461a975c47325d54b3e03e918aa58b0ccc7349186a54f27bc4cf898f1aca265212ec2dd259e097291ec0170bca091a7b2cb85260e1aa212ecf65254e11ec5f9825c9fc72b7459a8b39247a2aca12ed2f30eea3d94962850305ba13ec985825d093e025c04f8d79064a0cac3568173266a01fa12ec7750a06001c23d9339265222e47c7825d1fc54ce63b48bcaa66f47a467f400787be001c1c65335894a0c2a999c84b18bd097615e8ad906a6110412e9084a633180c98c52e5a6664b9455453339b0244c456d92b1087e2b62972caa1153e2ac455392e5155d43de56c90f715114b167b2847b17e64b14354533199a22cda997d13123114cb64309128a58b35e42ed932b0ad24b12995c5b5099a1412994cbdf16654c9e4208ad8a64b1da4441532395ba44c45595321a3d20e4a98fcadf22622ad298ecad322622aa298dccef16654c664018b16a62f14647c94f65a5963d9298acd1f07813d969858f6509354c4e79589aca623200c56d530fa5622b4c66a8a6ea61b2bb45728ae11c1a2baa985c09d1af214f25e8cbd113794c2657682bd15d54bce97982dd259f49840be92cf260f35e42668098a5ff197c97f53058d5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5e61a087750ed211dc6f192cf0f6e1ee46ee93f70a0605e46ee88c911061e643fb93b1266e4b1c35586ed280246249ee93ed27561c640d8807ea80344c471b8a9ea58f4b1c03f93ed25294cde99b932101f605fc4c689ef17e61aaa0bcc3410ed24b3c6ee87b727ee140c38186ab271a05e29fdd13127f54e4e7cf88d8a59f378c1a08769259e1fb428193f528024e4c3555401876a403c9ba53ff96ae2b229fec44127f72d5c54f53f981ee18ca9f9c0f723f542862c990a0a7db0b249e4c34306154ece1ac93ad879e4eca967c3411bc61da496793938dfe4dd25f9c47d17e54b3e94883410ed24dd427f93c90ab615a43ba87690d5619540658043247347649ac4de386821dd43b4825d1bc64b3c3f688c90a061f3c94893f524724c948ea91d904214c96021804502354b3e99c8340a31f22346ee932b259e463c3fd8a03275a075435650878b26421a979c2650776032c0218e59276148de1f0838c9bc711dc1a088c90f8a13fc3ba92b50a024d5c3db85670ad21da426b93ed1bc61bb437f8701263a180c31180cf0c8e041c37688b710761fd49d886a7019a21044ca4de38ace15a49f684ff0a021dd439581e9096a01fc18582c91bc64bca23bc3410ed248dc46493250f6e1ee46ee84d727ee185428191e91b024c7c9918e6d267a4e4c35586ed08ee47fa9c9c43b115622a42d88d810d12059c77793f303320df45509393153d4fde9958f75231d4c9691b83410ed24c949fb87ec88ef06ac23b82fb19e21fda9fbd2910a764b9c9ba53f3915222ac2d8881b1e754fc628c8fe08f271e4c79d52e78dfe197c97347eda656141496787f50ff64f8403d801d0fda02744315325a46e0d042b4855b27e2224499253f18dfe4b9e35592e70ca94f2604e93c90e161aaa91bc3410ed22f2c46483410eea1da49f887cf27e649ac94893f5246e48e61f3801704ca420c1a2811f24714fd6948870327921aaa9f9d1e921d616d49d453f191920d042b4855b0a021f1427f91e926ae4fc437f92c2a7e31f1427f91e909ae4c7494886030c46033c9f852918b264a429f8c5690ace4fb427f91e90f8a1dd43b49237003a233c9f881730d5603343768f94a7e3097423b82fb0fee20ec9f79149095a0eea9f7cbf50d5548de9ac91d905f648da9acc7f722664d6443153ed8e0643ca9f5ce0d15a54fa620f81bd02d54f9e43a82ef10d94f962128421062a0b029ddc5190f214d369a68acca71f2aec5628ac71c1a2afa99ecbcf13694c9e14f84b6a61f4afc59b52c780f205cc91bc09705b1463e99592cf27c2006281bd21904453b0e31181990c3d37461ac8ac88eab44a472b8dd086830d0499e87551eea3f1c2b485670e0640dc355475586824cf412e8755246e22cc96388c50e2e1bb43808ff9275206ac2c6807f05f63b0c3e58cf12762468c3cb888112be22dc45d8e47264d3b0e1a0933d246e22cc3aa92c70e2e3fe49d4858d1e7a1c0421d918f27ba005c00c91891e9a3cd479c8ec3132148de3aa8341267a0974285850908e64eec03d807d0ad215ac35486af27521f2c0bf91490dda1c0437f801d231622044628ef50e3a0574722ce451c2b4c3c55b4797818e010a3aac341267a09749c787010dfe35e435793a91f5e142c70a879700f601f43e5817f229222cc3aa88c5112211bc1f092369f5f1c5c7d747978a16142403d807d0ad215ac3df817f229200744598797118a1c74237815d27c7103c51553dfa0be2a029edcac316e22b1a9bdc703277147ae1f983908fdb05fc8ec85ed0d590d0625383410e064e0c35585690ace40da1a0d1eb094e09749ed86ed0e021bfc9ef87c90f9649d42b493e311021d4c04b937b09fa18cc9d480f10fda1fcc03f8341066a09949ea537b8dda11cc357937b27a94f8e93a84a727c211cc93a863319e24eae9f0858d27621fdc16493aaa7c31fd419687faa7bf47ac9ed8701094e09749dd918f0fa215a427e93dd002e451400c918917e611f43cb89eea7bb1d2c42d93b10fee0b249d58632a7b7129c35492c708e54f661e583d714d94f5e56b8b5715854f5645b93d390824f4656c8e37158949d600b913f225a006493a53cf8592025c9e6c25f042135be00b913f225a00646b78990a79708a410853c98136218c0bc53bf8136218a9dec8132109463e3df8ddd0e964eec7e3850727061fd48c7807b10b6074494a53bb8e96377463f850b08e601f43fd8f7523b2462a9dcc6ad0e56071c0bf4ef59dea4dee13283bd07860fb497c51eb84ba135c9dd937b09ae4efc8f59261277a1bb42b485070f9201ec9dc539ba7362b6a9e3c23507194f1637f8652a787407456153c195d62ba480e8af0a77f142c284847300f61efc35486af1eea38fc8a487550e021bfc94a8891210623229bdc6b30b7e141c3df937aa77709743e885692776129c9ded1eb24c24e7431953bb8f96135c63f850b08e601ec35486af0dda4ee68a487971c794ede2208424a76b19640638e12a76711f45bf53b18ea647643fb53af8ea60b343fd4ed78e061aaa0bcc16f02f23b5c03f53ad839a05e41e1820b01294eae03f82d901e2025a9d4c6a9273a1aba76bced7012945461da83929b0336048a853a796d62baa9d2c3bf077a010c1359144a7470fd40b153a188fa2af29cfc21f150d3ebe9308faf273b07441da4797911a220c3cb83c29c7b) (ReplayFast.packedGroup 6 0x9746878247063e23242278431271a025c16d538d889e10c4123820720b11c669c68334863f001c12e8d0f23324aac28487bf0a1616741238a6709ae37743a590e1001a484c3fa87fb13ee01144c7803712ae25c44f6860310761e6415d87191d8627bc606831f1b364e4a9d1c01904d64b4a6b7c097013202546b74719a74a0f0c1f18718a71f28cc46c537b800e097468791991c12299c96a92df048e1f2c9ba90e1259a21745a3927505a2097c19a92a7866e444c437519982f61c0c3564e09800e097468782470ed21dd495387b51f4e01ec1a0843b1c12091c533937925de1abc216937b22262bb49c788b917d646629c7cb6b15894a9e3ba800704ba343c1238a67254e1edc282807b20b22322969d2d300314dee122821113e54166227901720b14a9e0038a6704ba343c12392a70f9e37344645379a1c20264983c7f527c2218a953c7750f8a13fc8639335086210cc0ba87b126c20b3c16592a69a1f16d423990c70eea10c4219933502fa1ec416782cb260d001e00388c11a1d465e56b8a89232e2b6238cc71902654dd604b8099012a49d2979d01d15ad343e0038d0f0e3e129c33a8ff925e61eec99c535f84e20ef2979c0071a1e19d47fc871f094e4bcc99ccfc727514bce00388c7000e1f1c97992f8a6031e5c01a52f3800e343c33a8ff901e61c7c25384fd112a4a549fa92911c66025c93a4d0f800e231c68780070e3e14243e392f89a1f001c38f85090f761f1c2b4850b00fa11cc96f8c7f04ba231c96d92f31a1e082411f52f398fe11cc285807d00f64b6c1a78d0f047e081c102801d0ff64dec9dc885d0e020cd493a52e7a2622abc7568a9ea52b4ea49308d79231f02741da4fafa74e2bb2684d3e12142342238fc71f000d343e9d4839289430f941c88883041228aa1a0c393071a0ff407f4007800e1b3c003834109421edc68744a1800e16fc1a084a11a1e2cc44208add0eea1f149918aef256a4ffa250c00706821284687c6cb1901128631485bf0d661dd426b855b0a021f1425088c91a1e1bfc8f48faf0caa06b4063838d029a03fa687d31f0dfe195496181071b0239b48c78a8915b2343c55b518f9a262abc42093fa9f5f16fc99044a1a6c6128416492b52642033c3138b091d5a2af27b7c123228912ce9c888a685934de4571400786820b243dc800711664c04462918f2656382c7b786a885930b241a0800711664c043ba876909ae1a2446287cf252a3ebc35485791af2444c77788b715da12cc57552958eea4cac2828d8f25564b1c9d490ea9197231457742c985920d043dc800711664c043b4825d11662314465918f8a063cf497c48cba656463c3fa87ed9076119e6d08acc85930d0400388b326021dd43b4825d26721fb428188b308ce2b34459846727ea428429d92e726ea2bac2338f3d214209f421d933d0dda1aac5b081a1252a4bcc05a807f05920f1417191a310762b945028ae11546317c4658d74a67b3b7c45b533991664c043e753059d321e3a980c7c509fe3cf423392f9959a4b968988aa2a5a32c545628a7d255b0444745500f95b62a649d98ac6930f0ef40a683c28967171c6808b6b10961cdc15e803f048a1f940e28319057607e44768211130e026437e80b50a32271482144778cee44220bcc6ed1f41054672891450775001e23b81790682001c25981512602403a0a8c4b302a24cac955c6ff0d514aa641f927b900621ba259c15125524ab425948cda3d234c2259c50311921dd44668add22622acc25987011af24ea499048cd8c2a1a2446692ab096523366c0931f1cda4cdc41f933d1ed649ea259c503175e47a498288cd0bb61cac259838ca55b1ee496352a9a5524aae3768e439c86334456d52a982a24cac3544f6f8dda39220a8c151119212d62b3855b0ad21bfc395865503d2452435541518f6e1f1428092d109fe1dd446492e523d205449af813682a313fc28087b70f8a4b948f4877525ca15ac2b4815103d64e8a0a8d2e52226159c2b48e5f116e1bb439590f716ae076c2598ac5158e2afc53683951a02190c0678140800f05e41a087750ed20974003888f096a4ce43e792a911920f9c70e93251ede0542954c7cf111e23241f38e1d264a3dbc95444b5911e1bfc955400788ee05e41a084b5255a1ee49c78007260218cc33b92f924c1001e1a0825d0eea05e423b84b5255a1ee49c785031192001c26b86892106046c9308245053e475402283b505c205cc319807f05c60c2c21d8fe30c2a19dc77792d70f4222ac45485b127564f741eb93eb900629fa9eed3130f254eae56d8b6b15b14e3e995901ba226406a956c179068209743b4877508ee12d495685031192001c99b931f0c2a135c3448eef24f626f44d880bb136949ee4018beb193620fc437886d033616a493d533795b644c455852cf8196010a956c8c90a0a16ec03d932b0f9e4ab48a486aea55b01f444692ad17de4cb41a4926b0e023d541df868709661caa956c88d04e20f0a25ac47702f20d043ba85010f6e13fc42e88c9222622dc37685670ab615a412e92cf0d5a1cac2f792ad033a12cc25884b5002e032c03f83bb06520c2a967c5670ad235e404f85e50e5607a40f584b3096212d403f830b05c200741058133077511de0bc8476a58f444c9c78b571bc72b6c56793eb15b11c660ea81cd0d5911de04e8d791ee9)) (q (ReplayFast.packedGroup 6 0x4bb46bc842d25361174182809f1ade2dd49c14d6f8ed24a5a3f8c02311821fc25bac7c725c24a723f8c007004611543f8929b20c1265e22a8023000e097445989971eca2dd497649978fe210c41078d2e8fe33af412384d7133e27b44018e3b048e1da43da87c3132a263c9778d6513dd1156011800708aa265c5c286a90d56479c3f8817b085a0c142c980071ade1d4c9c692389adf164c04b8d6f0fee1da491e49978046230422a825d000e4e8c82f903b048e265c91ec74b26e940ee82f825d000e05342da86a708e63f1c8e985690c6606ac81d505f84ba001c011814d0ed21f044cb932b0b6a1a9c21c8c5d23a60b3c44b903b0356300222ac00704ba22cc22a88f723cd35be431930b0f6a3f1a22ac25d000e3784011845520be091c9ba8d61910a2df222ac25d000e008c3b487b520be3422155c8c72255008e1558023000e097422a93a31ade48f46b082470d5e025c04c842d10c61fe26b7c02326a2097400382ab08aa4e8c26b93a71ac222cc1238d6ea74f008c15590a1260e0974003905f08a94e8e87086a7063d4d664eb89ee9ac31a9c6b0535188aa0aac011800704ba1da48509277247b265c2da856b932e1a9c18f86ed08720b3c16a807f03564d442b5923ca6a333bc4ca5277a60e417e3538432932f1abc21687fa8ad7075406644558556008c003825d0d521aac8f387f10b260b3c22a8431059e05ec5c2830526b21d4c9ba4455800e0aac8f382cf0ed21fdc3ba86a90b26008c22a830b064e218a22ac2ab000e1aa42c986ab02f6479c16787690fee44cc3ba8b8508a24e4c4f942aba0be001c4cb825d26a23af47ba93a711660974003802320be265c9a88ebd1eea1abc42e87cb085a0aac44087010dfe0064448825f24ee4e8a155c00704ba0534011905f132e4d4475e86af02ea1f247ba93a708ba01fc27e8455085a10ec2b5856910ba1f2c26b82aa9deb09841de82a704210aae00e81030dda1c0437f80191dea097c937833505564b040f6934aa74f135c94592e1087610c4168870100314d469dc92eca69749bc941815d26962c3456493df16314d2e9448c5314fe2dc453d527da5c22bc282fc0070ed2265c44187750046097482f88b308ba4bb438086ff0e064e8c448505f8ed2220c3ba905f0f8a49f49768ebd1eea4d2c38092d2a697475412f88910e123942976c6a90d5616d40ba807ea4fb0b2c9c98431048a11447d7505f8f9e13fc82f90618dda3fb282fc6ab02ea01fc16593a70861265e01180071eca1bb475e82470a1326546f3899e8813102403f4023800e09742848ddd001a008c16b801902f610e2011c5090e96001c12e802311061d2c3cc88b323c61fd422f85b500fd1fc600391e70813117445940238a12008c3a584090f7e3f1c9c187f50dda33c2204c5090046001c3a5814d04ba135c3e8856908121bb4441879919ea1fdc2da84730d4e0b3c03f8633035610ca204cb8520c1008e284874b000e09740118e170f323172011c509000e00343a58bcb0f6e1ee402c8ddd029a008c7b3845508ba117c20491e700fe1bb438b871d0dfe1c0c281923d2082484c64c89f720be265a011c509000e00343a58ddd04ba008c3768cf50b6a1a9c219843905f601fc22981ab225607549a540238a12001c3a58bcb029a1edc3dc8689170a1aa48f3804713a62664021803712ae25c44cd89ef13da4cac17182cf1cda0d4430a87f710761e6445b865d1a9642cc01186f924fa2d243f8881916de19dc47a89968e33111c46c4509a6a2001c12e850924c205ec0be92ed27ba1efc38c9382a7db20fc436471984c61d3c3808019271a0b441528718a7bb49840ba87d109fa01fc9dcc2cb086211749d3c45111914bb626b92ec8a134d44003814d09ae142c284847300fa1efc1238f750d52090c9768701271b1d3c969826d00314d4600387690eea4e34930850302f605f40ba807f11061e7c9a89393859608429a8c0991eca1bb49a8538d8f6e001c3b487752656091c7ba86a90dda1c049a8c8830f3e4b4c668899ea54f4d4454e5277854a0cd2830c999132227b44c788131d81382660189c8998b2fac64d8803033621bc3ef87e105da1cf46624dd5859601fa18fc2d708710536003825d029a0c7c2df862d237a125e8638dd526690c7e0a6831f0cea3fe407984972536418224bc14d063e19d47fc80f301f6097423b80071c12299c24b8fc727063dd4380937500ae299c870801905a210c41c483871a5e1f34966820d254e0aba704c7690eea140c441889921a1343e22792a2863f053418f8569000e18ac68787172705343e3ba850326691a8e088911a863f0974003814d14ce18a4319831f01e6135c3518fc70fa24e0c7ba87011a1e266c4c889ed0fe22dc44cf90130fe9343e3a7822b04c64b4a351c633063e03cc07d84d709fa431c03f8431059e0b2c97646298c660c7c07980fb0f92125e27e90c700fe10c41659374863f03cc07d8503218e01fc21882cf059649da0a6c00704ba135c18f86b30b7e18a463f8c81218e1dd42ad843108660e4c1c6935b02fa1a8c3d880ff029a0b2c32a8496968f0e4c0ac838c863f001c12e8d0f1c12142c28492df25aa01f418f87c70f76091c533919926ea43846be885d168e49d41688431089e0d3c8898aeb19420cd29bdc2130ec90c7e704937b0a1601f403d800714ce) (ReplayFast.packedGroup 6 0x27b645c847b26c640aa1c2d06113da001c3bf91131a8e0e125afd1bd0c6d263e0be8b5f17090e1611c87cf04664d8c5a9823b2226428435586a902ea05ec03f8589131e26544cf80970e6e0b6c672843113de0e140a8525d8a4e13524f6d25d0f8a27b4830911327734e246a39362a7131d243a38881059202644ca899f008e025404b899b0cba4f224f6d11320c2351c92e800713da4e243bf822d21422e144e993878d561aa40ba858900fd27b692e87c510ba001c9c49327042608b41528299277210e4218833502fa05d40bd843b06c601fc9ed938713d94f6e4cc932526b14ee69b193b90d561ac42db909ca793383490953878b124e1a9dcc17500fe0b6c04b858921421aa29d3cd01166d4e2692e8007046e1dfa9c3c6a918ef1acc45549ed96662cdc580913f13da38342c78c7716354dc64018c9b0fc21acc9b6c5790d514976889934324ba40ac830936382fa2e1481c90a0a0571d243a388810e5a0b244ca8045131e0f0c672902aa4bb4d0c003925d02f61dfc5058438a687444c6a3525da64e4d0c5058431087206841b1925d00fd4d564969010a4bb08f41028a0b0f9e217492e8019095e0cd292ec00724b94d0e5059113060a351c2184b5396a60262993c0070efd4a5e2288df727254a26258872aa4bb17e42c290a10b8948fe1fa925ca2d3074c8b44f35802e3cd28b4c1ad019945468f390a18d9a4db271dc489247d341e365862e9023111c4084be9911e341c5f44d5586520eea101c21506aa092c1014be991020b2432e4b5f8d6216dc863871f886610dc19582da8ad3220c285c7470e9227ca282c2c911050d8e182847885931d1c3a480428047006c0bd86b0800f008c367825d252e008c2df86b3059240041b18007003e133435881a3229205fc28586cb09ae45a4686938886c74a2416480230b7e400412e92970d66135c23983630a1a15a49c591690da201fc9c08471a59a229a164c0230d9609743dc87b70eea1da494b80230b7e1acc26b932b0a0a007c26586b1034611c48a4817f0a164d8c85082c88a17222c5f4447180fe1ac45e5938102f60d348b48c9b1c750d369c5866b1aa90b865848cd31629097601186cf004616fc944825d0a164a5c36884730d62007c286856906c6400435984d705c205fc9a1809d260e35f49c342e1804616fc944825d06c611cc368807f270235f435984d716bd097601186cf004616fc94b877504ba1c7c26691510f86008400f87690d661ac40d1914902fe01fc04e809b260e09d417088c7069a0c2c2388bbb09664aea8a8c0230d9e4542978ca91162a2c5c95c8abea2a3097438f84cd252e1ac400f8023034605fc04d809d0b7e01fc94484f5099600843ba87690d66135c3e7930705c245448b482c9068e4d528a8c1a322921c8432a4e3ba64e2c5a2b3d0c706810b7e443915484bb008c36780230b7e097416f807f02ea06bc21942df8ed24a5c011825d22a2156c2b392fd10ba0b7c97885ee85bf0974011876922a213d497e807925121dd494b85bf0d66135c45693a722d212cc71d937102f60b7c04a537180324dc490953a78f8a13d42b48769017e4bb495d82cb1a2210c28a8c25d00464a5c94485bf265614143b4938110ba40e40bd915127471acc9a85151899601e48a8801b0e4617ba9a8c4b315e14d2e547825115794c9e6698b0aa62f4afc3c8851915f94c2e11a8390a5fb4e04978c6a520714bb602380430ca94ba68e98434a53b0cb419489b6a52f1c4401152898d96008a16fc2cb0871008e01184cd05be1aa2943c5ed10c148f6380870300350b7e01184cd099e053416f88c72471472e8e58e391561472e71c8ec1153145463ba84f91c77474c71d807ea14347a42048393071a05bc1fa80fe9ee73f741768e1a9c7f0f9c9938c8285bf008c26682df0d5110265b0915085bf008c266801f08120b7c3578f7525d138f61e78abc9beb2af44688a7485bf008c26686af0812133c0a693a91eea097416f88c9003e38fc0ce807916c21bb401084d71c7a08fc6fa8e4307be0e5271ec6ed0e02006c1a284b707ce38f238cc88d1ee50b7e010801f099a1abc71f807905be06747ba8b610dda13d438c8e0b1c8537d666893368e3321743e78701003623241a284b705420cd2204c71904ba008c26784cd029a102435781751bea13c4459842d0876135c4cb8a67003e040c7ba87010dfe006c37687c90fa2099c533888317961c5c38e8799066a0ab49a5505f954e087c5474997916613dc8e547f1932e1fc2204c023099a1abc0ba84090e3137d627c84089adf0444523471980461334267814d0d5e3dd43768d6f207605d482f87010036133c12e8719085a474c27887d11106099c1a2879906691c6626b817520be4284380801b061a1bb4944825d247a01fc2ce84f10fa2100c1a293db0dfe1c641f98df48e334a2c9669287115222dc6018603212230346cd8f091dde1b1438c523d858e10c2850c17520be135c94592cd1b9205d427b807f20be13cc3e8825d214248e6376903aa1430d1c380801b1c760a9c6fa505f8eea13e403f86ed20764bc42288e3aa07733445764e3b858e4f226b7c023099a133c0a6906096eb087c66d4997a5fa22da3f8cafd16162cbc98b8b1688ab2ae41e78a8a829b3dd485093e10035008e0118007029a135c22a899708761fc435486ab1eca))) (q (q (ReplayFast.packedGroup 6 0x17cc242841511f9190e344900f0c864e648898b571ca9190e9cc92c70d12403c88986ff11521fc45ab841726e22b1a14cc2ed203d054681581510e8a0a642a187c5263e190c3d08fe7017e4d5c89889f9136a28d498f931d0d42180c23f8481181a3f4c4748b3b214d1e863e2934315b2210445b88b9038a1e825e3c8cf281209ac9ae47a195b221045448aa1117228f450089bd0a86190c1cb8745017e4c747898fe726ae1e843ff88a9114e21bc35f833b20951e863a2877f14161fdc3fd859310c60c345f646439b0239b497382a9940228f456c8a89156e210467282511a9642cc45b8739074e1e4432185d3178d0a6681581510f9e0aa4694839704fa1d1471f86a105321e824ccd08515451e865148a6516662c0458d88411e265032350c8b90d420d4c7854299a68640ac0a887cf055234a471f83970e8a11ec3d088b7267a3c2c1f38353088242146898b8b0ffe1acc1eb89ed0efe084c1168299070226641dd80cf023e041c31b8a771daa29d23d0c47b04fa1d1437688b519f2331422090851a262e2c3ff86b3078a1dfc35486ab042608b411b858d0f422662662ca3513f22abc5528cc5155138fe3a280be971742145dc87ff171534a613e8745159e2b644208a3d14020e5c45c88b7038a02fc569851918be1be43c8873b0632441267ccefd13da2d863598d1885531f3c0a8902b26862d841544cc58df250325b0cd810e8a1a8423d90c91c8e11f45628a9f108211048428d13116e1ffc35986ed13da1dfc35486ab042608b411b858d27b61e860b9807e8d4322e47858ebf088242143ff8d82855340ac6c08acf15b22adc42088b9082a0aa456944158a3234a451d42a9a0562a841e58ad9108222dc37687cf02a21d149a182a915a210543bf8ec7104a46f435087b10c6d1056109823706fe46f47dc42a98c7640ac56c884115420f2c45c8acd08f642cc6a588b7147a28040a8868905521ffca0e42a987961f3c3a2902b268627b4866877f042608b415482a513ae0dfc673898d0876033c5378121096e1ca40b04151a056217420a87c527fa331467c83c516c21f1488988b908f61e8496b8fed261a0d4c2208d13210a1bb435987ff0f8a4d0c35486ab02ce109415d81510efe4e240658cd882a3084c1168299054a046c19a81cd019605442c7899896c340ac20a87c527fa331467c8b61156a0f5c03a8a8296c340ac20a87c527fa3314447911311723fb4376847b12be04bc096936928361acc355914916c2067471f939099f3444c45c847b116e1bb43e2934328421e8496b930d1a2642145dc86b30ffe084c3bf938919f23362a10d113117211ec45b86ed283f02fc44787c5271204b44af541d9e8623f2a0dd08511522ac420b9370998b444c34489bd140228f456f8acf15b22b6c7068803116e21b445c85f50be60714662831511f94ff6344900f22264e649fe8b5717d62b1aa0ccaa507962aeaa0bcaa707962af2807d113140228f456f8acf15b22b6c55b8e0d100621b445b88b90be6121424188fc882b444c3e7931f266e403c1cb941722622abc7f384150cce1bfc961850f1a0110569ab931f263a180c45c843f082a2faaa0bd3371006444c4de8a3d15b22a24550873710da22dc45c81c517d6326c42785a92095505612883cf074d0ec61c7846315dd06be355888301de06bc06683b1071d504e04a89f3012e0f7c0a8541186b24dba5afc0fb16bd503e0b986aa9b07107c45c82bb1b0550060e19400a81b146445c8c5f0f2211fc240873b2209502e08390eca813082c467540788820d4c20f540587d229aa824c73b2091500e1ea83d914d53ec61278fb0a80306e40a253fb8df622fa9fbc6cb08ed3b2e2218445082e3b2c73f53f587be2bba9efc7b10d554f7644788830e8e1d243b5930107214f265678ad915b6212c6808c61116e143c56986ed111e2fa4441535995120f3c55b53438ee20972807d0f7201e2ac45578a9f1aca2a12807d00f01762a5a807d00f10962d5c05d8a86a5fb474c913502b870a40ac7788827104a05d446491d321421abc3f58436a597114493bc2fd086140ae830902aa2d31bb46688b34a0570e1481588370b72170c35450878af21f72815c38505fa2324228934308611fc688988b88d4346f435545099602146458d4385800e0e1428487450efe27b43508b7b1ece117c03f858d048e4de2350c745060a4ddc97e8f668a1340ac3508385000e1b3c46287c50a122e1437686ff246a1fc2284c7490e8e14243769388a0571a841c291130d9e22cc4628179170a1aac215902a8d431a8446583848d430e14003877f0d42084c8899087045a08dc1538b7b116610ec22f807f22d249dc21593eea4ef26645fa8b849333026404a8097133205449ac5169a70e162438d8f98a10f0e14003877f0d42444c42e87cf141645a4118820516f622cc462845f069e01fc2ff85c50b0a351c84351698efe1a8411e830521831b3c459508788720cd40bd80188d43299c11d8b7a8ad7431c2194385870a1d1486092cb210e4c1c2ca86a10b1a15ac93b50c1800e0e14860874513da45a49bc93c90b1a164c16b82310fee479c03f8863255e36e28b4c17d26c62e143589377255e16342c9807f22d2005a9e4c00713da026404b88630fee4ee6167915093db165426a87f50bd64c1a1c2c38520c2444c4f687c52771) (ReplayFast.packedGroup 6 0x29452685190aa94f268e992d6a757332443c9118a7330dc4311539181fe0e529c4c1e107694dc622b93c6845308a4166830aa6d301342ab515fa6c6457c00b5167a2ce01fa5fdc17d26c62fec21c870b05aa005a70bc7531c2d4d7642a851d0f154b7616692dca4bb1d442ca925ca6ab122496b5347911e0faa79cc0171e714cee2e4878aa5034b5c8f19280a6033cf44594fdb8d823f6a97cd0c725af10cc218817521994b1e77488b906220c6414642e1961213a435f82e0a3f30f7c447852b0a4e487c70e93a494371d4450d51e5849e215c057516f8b621d7a8b4d1e90912440488ec431219b0b3c03f50c18d9a171283bc81d20ee04fa815c03f007a1e3a807c58d0b893ee65838a1914aa27546fe86bf26763e162d788a69ea7112488e4ef599da3b3e3398d0699db135c676825c8c5319cc365862f09e618a25b2c2f916c93b2e28781070ca937f637d8b4916de360e3609091115534a6274881d0ebd33e62e790b699c3170412e41c7838e06740f644eb92c213aa64fc1c511f92f8e54a8ce51585257e0838bee8fcb041c0a246db825a149c02346d9a43e0efa350c3d914fd0e1603e91f885d303cc31b40cba686032c17488230e8a1dfc1c286a1045a08dc8c58b7b0b1a3d9c95b807f03423b7c9f746a1a686032c17488230e8a1dfc1c288c51046430497c830510461d141198f3d0b1a462a174cc9f070a032c9a18ce10d420ba41f08239072248dc2368f3d17ee1b643bf88810e8e1d249d487970b0a257c5f1916f18551a861ef8465071a1dcc11d8b7b11650ba6670911301963e843768aeb15da1cdc17487ff17ee1dcc36d846d0726067c84386ac85d30e143f88aed1f421f3c6708c9f2226032c9a190c11e7a1b642ff85c50af22bac39b81c50dda1a243ee87e50d4234045b582e9062a07e42e989950c7a21fc20d8a3d26aa0afa670c0cb118a33843f88aed15d61cdc3e28ae11f42444c34481c518be1e2c3c6803f0a2e0c647b588fc99c30e1406588c525f1327e065838522262314233438581960e145fb86db02ea208c64f8fec97d32a645638ce5165d27b61f98be887631b0435f8c9c82a31bfc333865481974d0c0a88ce10762032c1f08be88197032c1d88b3126862ce48158add108205446708ab319f227b458c8a61144a278445c8f131ea242143a287ff103620643bf8b6f045a08dc0c491e5231533e61f38aee93db054444783b119c21d141cb80cb166221049a188b9116e11ec57786ed1c3a274c6fe8ef52649274e3a2859513da3bf435881a31de10ec60a8902b01962b748988ab327ea0544065902b15ba44c45598ce10e8a4d0c66289ed035e08ec119918b13a6163403f80ef076133860a880cb1662210459a8ce10f8a2bfc8b48e0d0d422c62670c0cb167205448158add22622acc57783df27ba2c6459a8b310e6e21045308a2513c2190e45c8f1305533b2c5f5415181962cc4420902b27fe2b72065c15105524d0c06583e10c862fa611c87451d9e1dfa321c239246e10ec87587c526861fc47f6847b0dda507c96b930d11521ffc3bf87470e921e5c66c40cb8c860544154902b01961f3a5e3c11f008526565268a1111f906be3bf839111021d1c3a493008197150c9a18be9035e2ccc42088b908f62bc41ef8cc50e8a27b45e3877f077608ec1198043019642849f741af8e8a4d0c0d7883b19c227b43bf87f70fea08ec11989db0b1a01fc4ca8097267a03bc9a349958e8a1dfc11d883b0fea163403f823313da1bb442090a1281e2652670c773104a4ad476f41af8e8a4d0c45c88b708f611fc24086ed19c21ffc4f6877f047608cc8c5858d0b2601fca098173035d2fa688987f11fda11fc24086ed17d227945328b33153a2cdc3508fcb0e6e340458d863d1732410a5f4cfed0dda120423f91130a863dac6708803165e1a845f44ce19fa63dac45488a710da3d0c22285a920ce25d44bb88e9133a2dba5f4cfd3090211fc40c88031442277458b8f1311d239fc7f390a70d822c2a350c0bf1f0a2fa2321c2a92056190c3e28d292791190e8158adf055205445448ad910824d0c34488b9116e1bb432186a10ee6209495a8acc8d431d144f6877f047608cc8c590a1131a1634a07807e8c872b644208a3d27562b6c12787371006340464d87dd20223d0c26185a3127a15f2154c15120564d0c32185430f8a1a841544cc58ee6209485f46a18d4233145998ead1595331666293d30bae22d467088411589338641d83591ea633843ff8ef1104e229c0c48b5f1082212454b8b09079e1afc8598ea299c30d643a289ed0efe1fdc3fa8d83047608cc15d89db0b1a10ec213809700fe059c07780cd071e041c1e28e8a998b2d5c45c88b7150e27f44dc8a39158a11fc7cf8fcb198a22a4453886d1e8611142d48e7e998b2b1451c89b913fa1d143ff881913da1dfc11d8233231627bc2c680b500fe0624475901f11a62cee39c878a85532b645448ab726b22104672887b05511a8688992bb0d421e868898fed0fe22d5c56389fd137228e45628e550e6e2fac7a18eca8d432b645448adb25722ada321c15120564d0c34487cf0472190c3a2877f0ffe1a843d08b3321922f7a3d0c2391d8e1d143bf88250ffe229c3598b3b27a61e8476f4b3b916e36843d0c6ed27be3382350ca01147a2b3c56c8ab7108221b445c88b71a96)) (q (ReplayFast.packedGroup 6 0xa843e58053053e06e400382e1239a2bac4208c9f08de079c0d58bfb02c9327e4208301060a30dc12282af17f70fb42334a63854206e4459897d8ffe2bac318c0cb0f921a043e580530c61233607b8ff88c63210443685f10e5e21046768a628ab72d6c45942a18d9e06e214fc1b9118a06e406587c9053e19cc7fc8ecf01f6156c6be8cec853f06e4367829f22263e8457686ed26da43e214fc0cb053e1f2c3e481b90c621b3c2ad807b26021ffc46682a104262ecc57542a188da48dc72286ed1dfa01ec980846d071a0e4c15080ef033e426c35687530fd60842466c6cf00f601e4940916723ce0cac16b87010e064632318c3f90c52156c6be86311e7a338479e85ff00a61a04367856f119a22c42e248cd8b0a16242a046318d9e22cc3ff897d0719156e3678b5b000e156c45946298d020fe407a81e71a85156e3678f3d11620b862ff900e853f06e406587c90f961b3c37f86ab053e199c37f93f71d9e156c0a892c320290a7e36792ab08e60a7c33386ff0d9e1aac955925d0b1a3cf4980882b16b61ec40b9839304564bb214fd1130af243e4576425da376502492b92a28373032c0dc8b27108222dc0dc80cb0f961f2497588c905c22c4c5968b271082286452a89d50a861bb414f8aad0c5229ec46686cb0ce61aac7b6863104ba1ffc4538e1b115123367e886f914aa27545838fb91ea6325c7ee86bf10ea2dbc4bb90668c532cb44208b13117211ec1ff868100a607ac0b28163018e1bb431486cb119a03dc03f8347096e1aac8e981cd076918a65568fd10df21bb40818fb90da23f7439584b58be221d214fc1b901961f2c3e492eb11920b845898b2710820a7c45c847b096a19cc31488cd1d9e3fe49eb922109e603cc4c844b5964e21045968b1314f622e423d86fb0df21bb458384b517f62b5c7b48fd31f712fee1f9844f2202506c9b19390896b180c42088b908f629544ea8ac327ae04446f88d4b089e10cc876904302ce0d7406980c4853f0fcc9fb81eb0d02014c583816502c6180c06781070c4643b426b850f117215bca11847b0bfe0a7c8f484b685c32c9c42088b70cce1bfc31d8b2d164e210450c8a5513aa09f434482e1155a12d453d83d71fa222e423d81c5193e2b0c1a88d4b11ea23f45fd8f43160e1ffc3658be7000e3db43184c9fa586149c1f3888f1c3a295c9ba4bfb908222e40e283d706a237c46a58ce711fa08947a1892110322eda25acaad0cce18ec50c8a550d120ffc0f5805300ea05940b18ac3270a033c092835106fa10ec45c8d4b216611ec47e84b70b8e0d148a242e18dfe12d41f986670dfe2c9c42088b908f60b845fd93d72586223c70e852b0a4e295ca094bfb87e61bfc227941b08664d8ca0e839485c322e40e2847b07e6199c31d8a1914aa1a240f5805300ea058c56193d7024a352c227843311fa3bd42e391448373232406592eb0f921f2c64f8b33102606e45fd8dfd155e2ccc40989d914b21a2445388a92052421445b8fed11761acc21d819b15b220ec424884708f6385c7ca8a7d05c2185479d859d25ad3e561ff81eb0d02014c0b28163096e1e5c1a2923d1df937f606587cb11920fcc64f87c925d62ccc40981b917f62c5445388a9116e22ec21d819b1092211c6fe8a7d05c23b3c12e84fd278e20e2170cb1513b2287452c8b0905c23b540e0810b1d462d2478193dc9bfb0fcc9fb81eb0d02014c5848f9502c52fee37f8dfd155e2ccc4539085116e3fb445d86b315b220ec77e847b17f537f637f8b3307e612d445388b71fda22ec359847b255611cc9e941b99666150c13e868903722c5437d86f91026276450e8a59114e22a40cd8e1b109223a4499897b1bfa18543618069212937f658a86f914b2287437d89d91026229c4548e1b109223a44ba8b0905c237f480cc5f7203112d646684b4837318ec599881313b2287452c8689114e22a47a186b30876386c8898849116a06e447e8aaf2556070c8428cab0b1a2b649aa8ac49c37066c437886d11720bb47ee85a91c3506e61f98b33102622a421d88a70d663d0c333863b0dda287452c86892226212494888fd25561aac0d981c30372163489684b516123bd453e942127fa2b12a10c3d12166050443d861d0ebd3bd61a281eb00a6059425b848b0769327e67780cb0f923bd464f510584be48ca64fd40f203a21045328a2913ca1cbc46480cb25d61f243e5827d187a30dc28785d328422ad464f9104930301ac4c086c6993f1bb45328a290d1218ec33381512586041c5658cab04ae327aa10c5d30a1e503c376884114ca28a44f2872f04fa5084882d40d0c061bec28d94252209508e3409422a20b22e443f831903f64412a12d0e7169d508e1f981eb00a605942b780f50be217fc43a807f066e4da2a10c3f30cce4b0c5658b5715be506c62c48cd89fa3b3a25ac6cb119a3b3ca0d84b49deb1cbc77a53d390761bfc333925d17f64f4c961888f1c3a295c0234bfb9c2e2fec9ba4cab879632aaa0fc2d70421069e3a98210834b06940d3838ea83b05d407f541b846a08ac8509387170a4dd2a07d01d161d503680e8b1aa81319ec8844b999d562e645b453ff865610ca9fed1f925854fd63018abc8c37186c43f53ef803a03fa9b4c3f3046a0aba470c8e126d14f7e44783e714ae387499253dd903e1d8417888a880ef223c03b53db8156) (ReplayFast.packedGroup 6 0x4372660c88d1981440622c910092b73f644ad515f82fa457a4acc03f12b1369e7ec8da6a4b3394492c44a78e42129a0d7c743035d4b8e1ef93fca12b26f484a434d8a6a0d3293ac1cd25c549a600d9274a45b223c916520f911e483a8dfd145237d481e0d692069f573eac93451af84a246ba019c2d70065094e39d8252a01f006c80750e98e0643a2a09c0992825125e03e8496a52b18b494a525180424942427c737109d319e1f18c66a1bb182486e4e3584e238d2466c67711994da61a39368a6bf22349af42038e76080a9dbc353276d4f1632f93c496ab222c5aa526591024992660c74f198145ae3a1916aa2f31d248bc51b5911e46d28bdc88f22f52f264458bc89a2b0f5468a4e6584e239929a4c749269133e62d08cf88c9b17a43264b41911a2d028f0c88923c145fe04f917ea16f168485b4c13899a304a309c3090c2544d61ff91349df7208c77d4253908a094c3c6542590862d22a10c0b927c94efe3a288230ef24efc3bd41a5918206925d8c8b117623cf236dc8890cda195c36d86528517221c145540f89ce2b3a6e9cdd3160506960d28887268619a432b940f025a1412a07c1a5110e4d0c4638c5d26132b347239308a18736dc11c82b9056a0d1413d41a5918e069244bcd11112d42fe11c92369977183c65d4db78466430a0d2c1a51b6e4f4c44483e52222228485f87210d55190e5758ae315ca2ae4538864315c136de56681a527a62b944448aeb15463b7c89883ef114219fc5708db718bd4446444868322214f4e5668edf1b414f3e1198ba6a77f4cac9d7d3e113b61fea9c8c3fd1f554e0e2028faaa687231c57888c726174b2457444a78e46129c2bb52c9a03a2baa94fc1c903d9129e2ba84cb094d00961e98024a31b0f245385189a81e2c1a85fc0ff071e0e4496d918899ff0c1403f40ff8192067c07f4899880a228244bc87d171a0e3a0d2c0cb1182069406588c715d506960d280cb2842231c5518acd0f8644c23b3cb2d16022c6c42091528a7f02749df44758b8620e20d2c0cb034a11d49a18ca488eb032c3b381a52722032c1fd87c708ea3f1c9c180070d5213dc41c862d234d11d606587c727a60fec18b853f11324dd43a98e3304564a7c44b862f0da646f48f490bf279e4ebc964847491330ba4079930b237914fe50d918d0a7d1d9e0d280cb27221f340658767000e13f4279883906120c1c67f93751c66226485f4767994a032a0d7c76b0ece06ba9c8c83122ab001c652c6cb0cea18ba321c5191949069632181a50196221c46391550a1e26566808aec8c87032c8c381a5019650843e187c126861a243218995272150764638acca5e3176c5ddc5b30c01265688992f11c1a5092321d113132a27145048a45159e2bd457e87370c85265688983e5111250745dd8ad3116e22e47b48f43090226525ddc5191776041c70690ed16152eee5dd9425918e2bb2a0ec7ff100606bc5858b1704664c6428c941d00692eee5dd9423848a2daa0d2c0cb284206945ecc74513a7221c44141a5a84231740658fad0e8a1f0c3e080592686226444b89d3070a33143bf82332316164c2c68bd900fe026c04b81a501de05cc64c813701992f664318bd8a84350848c380caa843407479280caa83b041c324493b802e24eaa0dc18900fd32461098c90982303e41fe867d18214f4e443866327a5128644484a0a00f401c54853fda43e4e92250c3e51c66128444180350ea21e5a9edc01f02614e869d08ad0a7a730843298071233d4e465468afd1aca2aea9b6c3c71565467e354919f0d614d5611b830aa69320bc118877ea58708ec3bf52b79cf22a8a602cc0511654a0611c90eaa4bb2bb487c8ae8a4af34ac574518d813a007c2c7817f0d61462618281a100fd426e15d909aa2df16b48b750e99de21f9c368816f0d59426e0b3842697b31d145ec4e418e6e390284aca3d2161419e2c98a0e98a73bc4629447596ee0bec23a502b8396074c0b142a185420cfa807c0170032204c4c84fb9822a32aa7cac3f326913bd61f9838e9bfb0d1c25b4d69961e2c6c64b8ab4993f3d34220918898a71d149578bd98fee276c3bf4b5f8b0a1aa24ccca5927b6291249dc01900362642465cb4f0f1d18c64cc8acc829b1d442ca814c8b9305f46b488bc862f01e45af42e18242010a14fc845015e0c3c43741b9a75218da065c1b901960a7c4628ae8854325b449c429f8372232c14f81b9118a2baa14fc0cb0f9206e414f87cb0a860a843678317222637f43ff827d05c20194033886f10da30f461b830f0b9217dc49d89788b033db4930431781961f240dc829f05421ffc5ad8189062e150c170c84117b22ecc09f8f6b10da30f411085a705c10c5e4628aa285c3172418b42a18c620a7c0dc80cb0f92001c1708d7d22260a842c08c9f165d16068898ecf1bfa22cc21d88c522262f647b5902b187a30dc53883d721d23fc45718c5309c23fb42c087f09bfb327c55842e1800e032c3e482a105c2032c3e481b9053e18c400382a1256e37f2722c63d116d37f61708ecf116610ec8e68a7115462b341a98dfc9c371c6c2b74dfd99162b8a676caa107ae29ba670c2cf117918c60dc88c50c6132c6194820b04f5327e87c8cd10af232c25fdc2bb174525f613082ae8c632bac4be863114c720045764301860a0c04157497d92fa032c3e4868114c6)))) (q (q (q (ReplayFast.packedGroup 6 0x1724380870324d2433c195945127fd0d063a28f7d0a16209c850916705aa1fac8cc849c804704d408280230682116c9e04023859204d408280230cfe1f0446084a1070e220438e8b530bfe13fc2bb856900a92d4e8639277106d1c763bd8779046608ec27f944c8ad30e1c44087c1289601ec36684ff1b9e406a29ec7370fbd0e1e9c894310ad200740be9039070d12867be92f8859304d408280230cfe22241f2948714260b2423d84a10fe10b2644480230cfe0f944508a1311820ef41df8341218e115c36685ff0126347c1c8811f0292226c3809269274a0b24278858910624302285d2af26ee1274850870323cd04d608280231fea19fc60d888128924c2a082c3630a1604d423d88c115e21fc43a28105255e1ffc77881751b924ffa082c745093a1c0c44a937721420412285c8c1278204d4444847b18ba1fc209ac13506c723049e042c991120b54718843902fa38cc04b4135804619fc3e088c10e3a2d4c02a8135013e40fc391871b170a142a09acb530e3a230401187c10a7a0b2413c813522561c049b183628593521c16493630e02005a164c88905912d4e38e80230f8219fc6248b53013604dc6ef817d019a517c9ff4ddf9bbe1d1c3a480969bbf026c04f8ddf012e097c11692d29bbf13d40e590a128664e1a5a9c0230cfe312438e88c10f8214f409a912b0e024d8c9608b53241a08b4a278ddf0efa37dc27f939300fd4b063a38749013148366c28b529bbf513ca2b4b5396a613d404c41358e0604d229ecddf22561c0429e4ddf8e065222624c8891bbd1c7646080230f821c749069379013e3124285801f02fa4ffc81c843908f201ec850859925ad142e285943705a210c421c92c102ea515c3bd4c49813e1d1416a93f506624e8c6249436a7474e8c6f054379d2613d404b53f585aa1d146d953a3a5824b4a9bcd12104f21f04460920d22561c049b183630a7b164c29e86d11d5e42821b1c50b06c64fd49d184f509fe1ddc9bc8098a7474e8c3be53f58ef64e8e505843086c74e8c3be8779289e0d8a9d1c4f509fe0264960877b26f34e4c41b52c1941650f41b1520d82f6521238ed1210f8219fc0298405241a026c64c871d26c604e4960520da41a09ec1168df717aa0ae296bc42d0d5d0d06219843102ea05f45b28340a4830b546d94567860e159a8afcb0f165a2c0455a8a9d004a2a0a855c3070481008e01194349f4f2b5c56c901d15bd008e46380229d5f1d141678ef10ff5008ea1988c70045373e0e587790b7201fa60ad3f5157d22f6a1b8b148ecf0d446e7464394fa407453d453d9dfa2e143a2937928aa1ab2011c8c10c862304011853d110222243b393a30d5215e4578911315d62bb439b88030fb91d9e3b3849d255e225641391508ecf3df49b192d725f21d9c4f9831f02ea3bc41b18fa68ecf165477e90a10c264e0229ec8c10a7a190e98587668a7b14f43598c5d11824d4229ecb91170a520c4f942c997224bbc3a382c92481008e460817b0046220435586b10d661b34850909d265622540e5876708e24ddc1678613086d072e3be83070ef1008e460817b0c861d9c0118e25182a229a082c17b1dad008e321809d0136230401181cb21561b3436890a11c660b3c9ba88bd22be431c08241cb91825224321868303961acca4741cb8396027429e8eaf0e55523e8c48ae515c232d4574548da7862b123b3c76716655226011817b26c60c7c04a4023813602740114643a90e5224321413582f64d8c09a81d90e4a1aaaa44c09d0d060784a44948b00b2523481581d307fa05749038103115b2e1436688aca91b4d8c2b4548b880a381aa44c09d02f61d147be86010e561b448508ef1059e4ddc21c548782f61254a42d03921423b5aa41c747110552065578ab5203a2ab2a3fc07b00f220e2a3ec3310ff951ee4ee8a2114ba2362a3cc9d51432295446c54778b8620daa3ac04700861972121c2431cb151ce55a8acb06a22ad45658a8328e30f24673546f84ca0adaa36cb33165a1cbc5da53ffa7fe10da282c65702421412a28d4510ff151ae0979144a8cf037c0a3545b8ca6195ca2d852b28cd0a2e1fe828aa8d310141454ddf87de377aa33d015229f1ac48a786aa8fcb1f9432e54658ae6133c89d514189264502a31c8b30b8a4732a30cac310022b1aa2fc1ab0209517655c8aeb15163594576545b8ca6195c26890150d61516632980710d51515e184847898cb049c632450d8b821432a2ac1751de1514e1ae88d28b9305f42e494510d6146268c48b08a8a31634863544f80f601e441b498f8e8a08cca0f4387931e05f4727871f070e0332a26d0c700fe05d438f544b87fa511a7bec745104a16349f093071a123df482686b102fa4de2a24c7c307f646c2a23d0c721a20e3c11d80f500fd51163bf80070ef5510e5d68520a88340e416d4b3b8a362cea027c8df193a013c10d8292a87f044c523543d82ea10e244cc7c71131008e2ca8022a877143c2b65439917622dc23d883b1c2d50dea068b12a7874f0c5655435918e0694a19c6ed267950c633f8a12a85f1f148d8542d85720ad4191827aa85706ec6d14897912e21fa4cdc017003600644cd483d907a2c2aa14c347046e44d2a13c0e10c414ff640b82211765429e7e990a6a4b3451492c41af8ed206ba8dfc88b237d469623191a4a3db18148f650dd86ae) (ReplayFast.packedGroup 6 0x15bc287925a854b11945e293610f2e08d4152807f096e13c41db921f0a4a380a947c68107fe07ac6a1513d8d0244f289dc681227644f607c8635281216fc7ca513b8d020ffc029913b03d6326289dca4b0f8a0474340810707fe014c0e981df1a8603d4a81807d2276143c2af913d0dca496e8c490ed117944f60ea872aa277074ca81913b0f2e13c42ff856ea277074ca8181d50f8a008461150c38c0a180c5884c238bfe15bc63f872a978b08ac232928e9497047434083ff00a62f1404e81250246077c8618a4b1846008489e4c238d020ffc5e281df1a8603d4092811d0246014c04e903f285a08d42ff807e978b308c08e868107fe014c07c80eb01ea05245e2879724b615cc2928527228a04e41a2946e978b00841158db7178a0064a7b852b2275496e3cb84f123d201fc1a394fe823b1a041ff80530f7e496ca80811d228a14b4a7d85750ae603e407587970bc213d4a328c33185e04e208ec7bf07fe014c92d8681023a074c0ef80951a8614a407a85750ae616eca81d1e91bfa01faa80c267068a0adaa7fd4fd056e12dc1d9827aa9fb027c04d8345056e30ac25b54fb87fe014c6a185750ae607942dd94f9a3d2492403f54f7808604e4a7ac22b04c20ad2611c3ff18461a046a14c2387fe308aa79c3d706ae409aa78ccdb0432217c3988d71197245bc1b6844910fe23ac3088f3aa9df1d0c3db8778a9db1f0433c91ac835303ec1fe867d03520592a75c657024a298aa74c38f21a203ec183807e920b07c418782eb1209539e44287430f6a0d048eb54e5956e421454f54e39eea0062a70c7431a9d4cc691c86ed118a4cc20dbc1b7036a0e92a6fc73d10fd3ee62428fb8a9bb1bb466854dba96a2c32a6cc23b0ef5535e849886d29ab16bc2d88cd2a9a71ee481954d1889e4164a628430933f006c00b8019133d533e54583d914e1533619d88e89b273d0c6c9886ca173206485c4c2790fe309c1d1549d910251128a7c4d10a71453600b914f229a005ca4e8598a9972c3c6868b06a94b135c3134a63802e298a833c5931102419c3fe94a5003a0b621d8cfd30762429a89ad135040a09eaa64cabf07962aa24d4c8eb193a234c4d481132019531e0b58424a56f2bb439b92b6a46f1d3c5154bb184722ec491b54c585f20b6aa61c23907f20e32a60c269248d201e403833d10dd26a64748b69022626a2a5fc03f007643b450854bd819e4392a5dc74f04c60d02a5cc4e70c4552de1a891c2a96b2bfc2738b2aa343007c8d054b395c2330c57451a18a4e468246cca3d11b124766bc8dce8447247411151d78e86475aa58c74b0f7a4142993c823264e3bea95bd2b7159951363df944ca95f2c0c5798e0d1611328665082b2a95b014c15954ab946a3d7c51854a990262a72206c40d096d529e5968c3b166535be58d8a83156a2b2c1eb8d6ea94b02742c9914ca947102c15854a193562b328edc7c523b54f665998aaf210a2b628b0d3d922c229aaa4fc237056137161ff8dc4a93b01ec2c4809502fd41961199064a9370bdc25b5487956a275c5654ef9a90e2b625d4cef9175242daa4cc4d11c95525e59b873116593f8629484d48fc71f8c58b4ec795622fac55a48cb84763b1a2e6c5191b3a3ef4646854d1fc2030408a88790b9a232aa4acb2715f2317c58947e58a1e15243f254938e9208c43bd549197ee01fc45983050ef5523e07c8394a9130fe48d85487955e11045995485965a2ad48348a9ca8eb1d0c1c38d790ef2513c6e7545f9cde0df2a2dc771000d2d463a68b51003551662288343096d515e1339246a8ab474c218545195d22bb45458fef1545467e8cf8599229e01ec8a4544d84ce1eb2a24d33508ae0be421b54418cfa522a788cf110d6635c2a1ec745230550de0768634a86b19e460d53a39f8e1fe47e3813d0ff94e1e5758ae515c22a2c9c38ab8a7234e1c28c887919454e1e28c8cb6a0a3216c8284f8b910a3e2a9bcc38709a2142a6c5cd8b14554dde38b88a0a4fb1ffc3bc92cc943f216c3fe49f387fa287a456c135115a46643a7874b13e605ec0eb936293e7231c4568701026a46644f9817d002e4ffc09a91990e861d2c21d88c124f927ce3a7874d13e54d8e04d92d6a6a32afc60a8644a67f17a42f687a8a5af510421c52c1864e0c8c3d5527786520cb43d548ad918e04d48cc874b0e9e1d3493b88ad13e549de09a91990e961d3c3a6809926c611ec9065269955a2c4c5618d7314f5483676d88b8a3cf14dc16f4df59bea2c0a8cccb9f02691b6e66d86daa2cf1acc99f50f9907e2bf281cc5590e55379603d8de4a037179c2f18cc09feb0b2c21b4f7d8a6613526efc50b18562e6c3d54ce1866621825a9c83f21f1011602280470f5d2d462998b5094c7006c00c94748e3b298c57446db9dc22bf22e4caad06a22b0a2b4c7af0f520cc44304567907e2c2a285c7af22661ea2250c0211dfa3d921c3c5e70bc61ea21a0c7ab0bd61eba164c4ff2399091e9e481a580fa1b348f34135918e008c37f81a511824f0437f8669110e2e4409a85050db63174a2d4135910e1bfc46082df0cd2516403886b30da242847579350804750d44638022820b190c5414023820a04d4164802328ba23041a08387048e431c41c807919c2159a123c6cd0b1a466412390cf093a2e9419593750ea21ff21c3c3410a161d4c3a8937502fa)) (q (ReplayFast.packedGroup 6 0x281c37889891fce27dc0208337255154764f58c9f225a5474a8d8a52aa3b44b43e285430036006400b897112ae3f9c4fb8041066e0d1c4318841217221d45ca886f0bee01fc40d897703122dba64fc9eb0032006c00b80471ca2547c5a091a31312410441d88b9116e2d5c23d86ed048e26324f5c63b05563cd400c801b002e011c728899b2a3a547c4c488c5227e548437686fb0df227ac5a087b90e8641043d687af1076543c45c8b571e9a11ec4c68247117d27ae13e91450036006400b900f115227ac4f792110806327a4f5d00f1152006c00c8017132234340cd8971006e352c5a488e9129a24cc4f586c300d217d47d449eba01e22a400d8019002e2644686819b0c06446400d8019002e26444b88957006e403c6a588a913d63b82a90c0170032006c4c4804712e2255c01b8e51116e22ec668883b063a11ec4cf87ad264a1ee48208991201e38dc6cd908f1a1a22a44c68b4903364f244a6859d0d862dbc1788ee0aa3f1bc430580190036005c023897112ae00dc7288c0d094622dc7a4847b038220ec18e93250f5a2d2482087b918c62642a8ec99b225a006c00c80171e2614644b88957006e21046778a3b167622e437d8b8f08f64c944f740418036006400b80411ca20adc15983c507e60f9c1ff82131e9a41047d1835119cd546e3788ceea9db53b450b549d81ee079c0ae4e2f8bfe38ba503ce511bce22dc896883b0f59173645d847b09ae18ec00c801b002e011c4b88957006e394450387ad225a224428c8c8d1b3a173462793250aa6183c0e08f39009635da503d45b0ee2281a993c0190036005c0239145242649fc976912d0dda33ba8d1c7b70f59437604c8095012e2234896884121b93c7e33986df1e3d437645b86f11fce26226d7c079059e468a478c01b002e00641e59213072e224c448883b008e39443d68fb921ba26341a883b90f060d944b8803712761ee43db8f391336211c41f8b49011a267c47f893d2a3208f44cf893b10f2006c00b8019131a0f2c4b880371b5e294c25186f11e9233547de8113225623c473888c503ee34542bf913f11e644640724daf91024544a4e93270dda1ffc778913f117622a40ba8daeaa3322048b2c82722c943761a883b9002e006c00c878312e200dc71b847d1d16175c31f8e6b011a21fc49481fd0176096a45fd213117e1be445b48bfa4263ee44cf835129be0f2c00b8019003625c44ab8037117e0e9c1d1811309062d24328873f10fe18fc45b48bfa4263ee44cf835129be0f2c00b8019003625c44ab8037117e21e439f8d7b169219440898cab1d1611ec4c692d702ce031486e80cf01a227dc7d188b70de22624a8bc6771ff122fea6f887f0c16545c5a48483201a18fc45f54df8c1a537aa8bc93d10fe32a430781f90ca15456445884122593ae6333852f0ca92e3e0898b8f0f221e3c4228eb8aa2719dc78d551193fe268c1574deb8dba37aa8cac88b0c9e07542854f918a5e33ac7c885e10ad145ee8ca87aea2f321f41eb837c808b2d0429a82690f72222c3a18341298245ec0228a0322f251aaa87c8812a1b0fcc8d8550b81f6415aa84c8891895541e44483ef1c0d4dc61f99370aa0b516c6524d8b8cea3fe2063ca2b018e362aa7fc73115d953ee21b8431039e433a6dfcdbf21862c0a723ce47159953de7359345075151f67108b10a8df437ca32c623286f2c042738b2c9b7f430c6df53978c1638829b4caf10d6e2b8a9b0c7070cd2195a28bc2510a2e210c3c85329914e22ac2d2818d23894a3e32c865303aa4a3a96fd1cd08654b569e3807e9e43198c4438f2117554a3e8cd81310c66007c3738506a3ef19f4a1b408f902a023a8dcc251148d468611d807ea27b09a45e4513b8a26145c5a65135976621bc51f82eb04fe40da2b2c56500b1441638291f69c071cfc43f4c239dba4f5a525c3870b311f1e3b6947c8b3723744b486031daa19146bb800b0a41149615b82b5068e090224fc74318662d042488b9a876f01fc5fb8db4854b1d347f0411d8d0204720a4c3ff00a644d415b411d823a014c63a411d918a052429282a5024a048408e8a4b0f8e032c3408c230302049c1ff8053093e0d1419782af26d208ac03f804309e2162c29383b709a9127e8a2849f0a56113c21b82cf05ae01fc02184f11c0514960a486811496047415287c504ba049409083ff00a620c42cd80430a4a08ac96f92d508e644148a2885d0e0a17ba2cdc68118460a94093825d023a292c3e380cb0f8a014c0108527076e166c2b784f123d201fc11a9369272e09ea611c3ff01ea2f160f28d428b374b7c26a85b30bb6166a1dbc2a50a4e0494093868100a6220426791a10ade177c61593690bfe48fa0a4c2a5024a048434083ff00a60edc29285270ade17fc34083ff0292350c0f294f882930ffc07a81492a051496021822b220a4514295856f0bf24ca21dbc2a5024a049c090811d07fe014c1db814903ca14948a294f909e2010c11591048a4b027c8dc802109e209ec9b4807e876f0a9412e8a4b0f8a4b54092868107fe014c6a180f52a0613c43cb822b220a45143828c22854b047452587c701961f1434083ff00a644ec091811f227a4a3c06780f502920a9429283b709ae462486186228a4b17f42ff9145091e540a1dbc05307fe1a04525913b023e44f494780f502920a943e2811d020e) (ReplayFast.packedGroup 6 0xd441dc82db08b24204814821f11e60dfc5b78c9d11d63cc45a4890120de175430d8e6101c9116602081a506ca20ec0bf912d0e96006400d8017008e1d5426282ab1e6a39444db89c720820b6c45d847b1b66282c79c83d506a20ee4909912b127623c48d191c310fe266c4fb860b0b9a26243bf882527910b6e1558f3500823ce41ea83510772484c7dc801b0032005c4b88957006e22d42eb8cab1692044c31f887f1e0623c20d2c4c5225605fc89680190036005c7a682db117222ec41d86ed237e484c251898908b2267c0d29013225106964409151034a4ee497c87f7060e12a462c4459a1960b6e89584c51e9a113c00d817f225a006400b847b05b620ec45b86ed08b2222c21892131a4626249dc886088b30b6c4308c5d16ba44fc16d883b00823ce400c801b002e13147cf841312e2255c4c8900f1a1a22a4436819b0b5242c216dc0171e9a006400d847b282644ac262844f08262d7489f817f225a011c4b8895708b244a4929872d20261d2c4c8843105b632e46b882e3033645bc858445982fe44b400c801b002e011c72887ad1e9a11eca09904122561314227888111162d64218921312a2116416d88e702ea01f400394d10b321b2c96c862e92a305fc89680190036005c0238e510f5a3d3402082ab059e254452981811e9201ec088923f1f452546167915125f205d435387f51de217043e88b651d9e4162262c0411e72006c00c8017131a131423d80bb08fa3d34a0989ee898b006c00b8019131a0aac79a8b5d227e05fc89680411e72011c4b88957006e22e460b88bb10761bb48df92130de21bec4c484c51e9a25443aa888d20820f3c1ac83b9170223a47d183b127ee27da4a8c17f225a006c00c874b2299144e1bf837b032e0bd485e417f82fe44aa1aecb8f13dd05fe00b801b0032428c0208f3905563cd400d8019002e05fc4c68e13276627bc6e1941282ff05fc5ef428d8d6e1bf20bfccef051a006400d801702fe27dc1558f3500823ce44b88957006e22d40e28fcb06ba144c1e7825119ca1764738887b0e7223741d388d3131602dc86f86fc8a270714209801b0032005c4b88037228a39444f78487171e2554447808d0df2484a1aec2ab1e6a010479c8fcb08f60a344ae80190036005c0bf89f712ae00dc8a28e5123ca093c241878d13de21e439c94131c76234c7a68fa3280603647728fb10c461afc02584ec851b006400d801702fe27dc1558f3500823ce44b88957006e4514728835d1e9a0f547a98e1308262f7c28988b7038a2544127848306221e344f7828d10f238ec10d8fa311d61afc64a495192a2349c243860d84a239c2289c0190036005c0bf89f706ba384c5ef8971006e4514728885510ae22d46938485038227bc76a8b8f111e484a262c041265d0d765ef80411e72006c00c801712e200dc23d94132082094424184851ce2349a0bfc2ab1e6a010479c801b0032005c4b88957006e05fc1e782511ce2131443d835106b20d741ad8ce51e9a263442b8d0f1f46144c4698d27090a04341d445138036005c00c817f098a010479c825110f61e3c6728047228a144c28d899b242654545df44c585563cd40208f3902fe094473883cf098a006c00c801712e2255c01b887f26de42cc39d8739090618346938c9f11a539c662788550ba61e4264fd21300823ce41558f3504a20f3c1d381091f461994993460da16641247898d2682ff131415580411e721e0c00d8019002e25c44ab8037228a39444f7860d193e220444792131e2605fc2448e3b28263e8c7a68fbf1ce221fc397893b21ba266c0368519009626242a980cb1d2939c643d835506ae234c74c8d2710ae1e320bfc01b002e00644f78c9f111e484c709801b0032005c1ef94131cc611ec0bf88bb09461bb45f389889c27006c00b8019131a010479c80bb1e99327e00d8017003227bc0208f39228a39449718f4d171e02ec4c64b8f89120f0a306c01b002e00644f784c5228a394439c860d25c60f0c7a684891cf22632306c01b002e00644f7888f2426210459d44c580823ce443c8b8f1c26327c30684c524261e3c44782512081384e43e80411e720aac79a860f0182484c44794152081327e5c78cef05563cd40208f390036006400b897112ae375c4f7888f24261bec64f4dd790fa21e467288b526dd327e43c8f13193d2e3e43c80411e72006c00c801712e2255c5c792131e26183c3068cef0df6327e31e9304971f006400d80170cbe384a5aec8c52255176612883cf0f1a21ec1d383a303821ce43c88fcb082a0444089904316d217647d84a638f721d0c3d7434b86060d2a22cc019002e3d3496b818100f211646eb4a0792f616c464e86c305e60ce24f5c60b0de239c432284c30afd0106020912a9387298c90940418082484c00d8019002e27ac896888b13862fd44458a6293d7010490982ab1e6a21043c1827d0036006400b897112ae33bc45c86ed08f64bb4992866b0cbe41047d189f707a237c45ab898d118a44fc9ba901d217237347a6835111ea339c7e890d68ddf1bbc3058c8d0a3234943798b8e8083006400d8017214627ac2a180190036005c0238e51114601049ba87bf0f5a20ec45b86fb0df2006c00c8017132225c401b900f1a1a21b443785a90bee3f745ae404193d6010464f951d1e2644b2020c7c50032006c00b8047133e))) (q (q (ReplayFast.packedGroup 6 0x494e3a5832b0e32453c50f5231a5422f8a917ca6909ce3c02909ca930c0a2a3a904c6530cb24a3c0ea919b0c6947ae2738afa804b009455451e58e9a4de2786c0cd012908367868aac82531eb43d4820d04e5010e09480429f1719b43dd852f1f1617b473051bf954a330c553496d8b9e0afc498896d011a1bdc67c4e3591163ccc0938d891c6946f627d877e9a13170c0d143298cde2d0a08fca8507ae29a47378e6d078a07ac4628a9d237a44c45448f2d15220bdc21d845323a6114408f8881111a2a5c194951b15250ca654b901d152a42845f58a990b1a3bc4684411f950a39bc1e28e6d07ae231454e9131151246f453481eb05ee10ec22891d308a636248f883bd023e0ca40c091bf17d62a628dfd0a1252238c49d243298872082c194827525ae1d2c6218d3085ef12dc8df82f7086146fe1a48321086146f6244913115110dde1bb8622a3471cec43f81fb0f1d05fe0bf8a74a2f745ec3d4519580421d249e751518ef213e403f514d81ea0f8c1c7514581de0e4a89fc0ef012944d641794d88d070ff43418cdea25b041c7a4512ba3420e32894c5e903aa005a879c3ed2461039e0a28147016e039a7bad17d1ee9437644287bf07de19fc450484390864cec43650d98e5e1cd412d41a5813a069226fc65109be2dba86bc7f70bce1fea700c8591c0142f61f38c34a14716fc31a509d8926436282cc67d07fa03e40b05053910e14dc99f9024a083027404f849aa0274ff440b9134a01f2c0457c901d15f5127621b8431039e12720d1d09d2596068c03f4fe18cea39443198f1b1f7f03c404a4fb986a251c25c2cefd170a02527d1c2d7086d215e42b847f11713a6e39c8e9a9e9b14048ed4f39802e09b48ec885b06693cd638390f29e631d3c1368e590f553b3e3a685351d2b4e2c3828e61a4fe46549c54e51a322482271dc1c90e55384e3bd87790476376e281807e9b8703ec37086328bd7396494388610bd64e2a6c3c83f14fd34c690d87f5001a161c00b4c9f8e861edc2854c63860e08fa285d33f0a151e9e3dc87a696a3143421d8097023a23144e18ef116a12e3e7ec89d496a31ffc5a88b8f18862cb4a1b8ddb1b852e3e3ff8b51019e310c5808b2d1dc2084c8f54b5191522c3a286c3f31dea03ac6318c9f1dea033c04b811d118a270c778850d0e961ffc29a84d11a620c1c23a8e3b0ffa2e3c7ba93a905aa2d425c7c213171e36fc7098d870545384e6df8b8f1b0e384a71dc74b0f46220a6c3c62321be361a64fcef501d6025c08e88c513863bc4286874b07e6327c1c64e13949228344e48b0501462b426c3cd871639370ea328b0e993f0c1c1158839012a16e426a4c63871a08ac04a4bf3891a10c25dfc85910b6005a5cdc48d002d2e3e5808b2d1dc22c3a529c6f11635270e03d807908c603d493388388f4f1d0c8d84097918a025a174cb1d1a562c8204bc0990b82170c1748d2d0b720fcc3ff80970876113c4e1822b0e9e0e449d48883111a222c3d349c3812e113c21d80990b8234b42e185b9012a1d3426a89c30a6648bc4b187ff27521e9a4b1c88d243e485a3d3c8a913ca29945148b2d15962c9458d90c9212e258a04bc0990b8216e41f9838f071a03cc11580950e9a13543d3879d1105025604a80968f4f1d345cf80990b8234b41f990450b721d347f085c3071e03cc1c6822b09aa48bc02b95010a66005c0d9850f0426033c3ff827d110622343d38f75056e0cdc5298a8116462b2458c8b5d82223d22529c78314a62d745088a4d16262c6c57a8a77157e2c44686876507a2352c43b86bd184a152c4748147122a07725aec86f116a37fc9cb864494a722e460b884910ee02ac5298b1309462c72529c76110f221ec39a8a53142229dc55f808d07a224a412d83a294a7128c710864881330fcc73191e925a9025e04c8097002d27de5088a4d139a2c6c56980a3162127be3788e3693870fcc1c78f950c26170431b49b78b661fd20b7c16f0d5d267e0f586811b89266e58686b716452646793865c931b1bc459249899ea24fec5a449718b2637743ff8ef1114e1acc82981750d522fcc55049639b36182c37884a31e920d746318b48804b29dc5488af5160600945894957a95a528a4a8c2f7069124ee5698359157d23c61f18f2c91cf03ec03f48bf9c6e18fc745480f81f21d5633b8e768bab1f14a4444c591165304022826916822e6c0e983c0837346f40dc4459807600f452389fc86bb22dc18e88ba85b7348c55f42ab8f8253b4280907d0aee1c8c7c042478b8218ba0d2c09f093905fe2738a72808f18bc31985c10f61010666888b715da1d2c76f403792c62c1a00bcb5d227e05fc89680411e72069400b899f006e2dd449d8247111a011c820424782fe44b43a1932c808f05fc89682ab1e6a222c45f4037802e20fc4cf401b8d7e203c453401785b622dc376824713862d7489f81a50032005c00d817f225a1d2c12391291ca2011c3d782db1172451489584c506ba120c45b81c50dda0d944b88957006e348c37c8989169211644fb86cb0d521f9c0038fc50b9b19dc31744599fa23d4ca6b8b6e848f0b6c45b86ed117211ec262912b02fe44b400d8019002e222c9098d23048e262216dc17f225a1d2c0208f3905563cd40d283d516ba44fc00c801b002e011c4b88957006e394441d89c70eaa26dc82092131f72) (ReplayFast.packedGroup 6 0x1ffc4e68a4d081b2dbc0cec86d1ed222dc4e588b8827300640668823112a1a2477881890ffe04e401e819d081a2c6c4e68a4d162a2b4c42088b71e8642e47e98e7f117106765688b0f139229240ce8b08881b1ffc4118ef103122254066840d0271158647483b0881b300c301803d181a103456c8b3314b214e67b490b91fa63a8c73f8d98881b180c6068c03007a21045ef8cef1ed6535c436886f038a0c644748d2712ea32745e985f7067a105428c91a304b1102673f8d9911d1006641390a11de24aac37f80190d561654136c173012904e60668139161203344118b33112a2b6477881890e8a42e47e989d914b228747b4826d108e3a8c73f8e6b11762b1437d80bf162909b64ec8a59143a2d5c45b88b9158a39fc05f86f9162904e641188950d123bc40c487ff02722b4458789c914920676420886d114e3f4c93c41399046225477881890ffe04e442088b90ffe208c344819d1de2062413642999b6e44fc1c7426d88fe120442088b710da3d0c05590b91fa61e4480f803f180623f20ceca2914ca210443688b71e861e4445c8f69090223f447490930a323e6a09cc9bd147a2b7c42088b710de3f7445490b90f220a6445c40ef85a6006408080cd1046209c85088950ffe1d14448826b042208cc98f80ef0fce1aa437688a919de3be2077c0ef091e18c2077c335066e43bc9ec401982020334065882721422254778882510461ffc3a292ab0dfe4a448be87eb0d5600643d881a1033a232471f904f04da0c5c2048233027217c4395866701dd1026108932125ae41ec2064317845a4f32136c8c9247e19ac39585f10c0204e41ff8d4282734c8c6c0813915b221044364139a2622a7c54293ad155d03be0108ba7232a493c10992a926464d5c6c08e6d19ce4b9c55040cd9046209c44a8ef1104a1d1406680ef062e164c3f587e708120064136813911161e743d54139803209b4010801d21421ffc8eb888d042204e4119822d0ee64c7c9ab87ad263a180c28785392332192437686ab0f620674a7281110aca1a04395856102b915969a2913114d5102618b882722f90c5e07780cd003a208c0808827214222547788189104a1ffc3a292ab062e19343fe89db0eda538c04e85c70e021ab483387b1033a10243d987ab248e474428785dd0aca4c7c9ab872b263a52fc464868721da041c38988a921723e4c0ad81c307d253946a589712262111c46c464d819a21648748018862f0b4c50f40ef819a209c8508ef10e8a4a44077816f1d0e0062077c82721424a4477888cd1fce0334010874522fa1fac3f3801904da03bc31783171f8a19343d6879d8ee60842077c7450eee0842066c82721422254778874501de3f9c4669291037202540b980f10d5e2f9c7fc904f22fa1f9c32680170e32393c06641b98b2a13ec0dc40ef904e428444a8ef10e8a03bc04a8efd0b2a48f437686ff0d5e1f1c42d81a1033a286c705879c9437286ca2d87ac8f3b225441388250a1e1e749a88d53247e2b947c98ae29aa738dc70a479d8996143c44a88270e8a165450f91851aa61e747184d5386423a4c9a88e371c92354c70a40ef904e42849488ef102e61aac38180170dfe1abc3f3801f1046225441287ff0e8a3de487e87730f6e14e438c86ff0dda05cc6ec80ef228a4cec0664dd9a63e4d5c7c094e50c0622a466a843b1c9a079c6ec4f7982e642843558703002e1bfc3768883111a3de407780cd026e079c0d8933b88761c0c37f86ed11524cea7bcd1990f5a099c7499357263a135c3018ed5020e3de406651998a1e46629a9cb1b1f262c3a8cccf811f264e8445d4f81957e38dc5694101904e42843a28101003a3f848cc4101904e42843a28101012a3bf42ca923d1fc204d444287b524ee287a080cef11f0204048fb813501f6362a8fbc745173d3e0641388250e8a1ec46c591989d0f476450f4101904e428477886af0d564a448be87e70dda1bfc00b91f71d0e04d446681011b153a1e010826d29cd040641390a1252222540808f81194a4bec74393d4a3ef22245c84895912a3bc40ba882721421abc37691f6a6772c6c08381371daa545c58751f78fd6333c21c51af8c06303282cc1eb0d021caa638c01710b231c2824c667220933fe43c88a70c2e1d7a65bc30300fd30461e785d9235e32dc08a887910f6412469983b91a4d19c604b94d2839303e41fe8059035207243388c110a06411467f8390839341641fe867d1a0607248fb91bb02714cbe07c935281233f1c0488d5f0fe9480e3dd8ef31f16048609092028ce30ff433891090e4a340a976d2ed0f2a048493f5327a43a12443d7850b0766483a8c6c463096d43760eb8dde9ac7379c6b18d00a18b437465288c10b02231c26b930b2515358e376850f2049160686e86750b010fbe6b192ec84831ef41f782409fef463455c4581a1ba42a42028d8b194a1b2c2c044058cfa10148624f8b9f1630ba120cff708d20bfc12050dd826a22b4463932721ba4cb676d8466a64f231c46092cd264b2ba45718ae109ce53fc3af5305918e3b6a854c88521514be61f790c4a5db1d343a78094a5c701ec24c93009c5314d471452d983560c141c4846ea5af0cbc13c52d594e22a8c1e98a8aa55329ac8988a6ea37f46fc556528f83f232a2927c749249d46368c68aa2a4cf05b45b6843303a619525e4c2631791)) (q (ReplayFast.packedGroup 6 0x134c69746838cd2370c4638bab253e226a145c669110e30fc1fe828b0d0644248dd80f90e4a1c4436e8fab20024092341cc3f118e274c34188c1026a2f64a39caf125db2e2425949d393a623049a1511198ca41ea4e9c669187e0a2c97689d2987f23041e38c3f118e4444a34c7bd2781444633483c7187e1f349768d4e987f231c4608af1078e231c460946915d22a8c9e08a8b1aa2087c66d8aec878f0f1c4438669291644446ac8887118e3174a2e43c7910e19a4a458059118e227461f8107024e0f1aa38c2fd08690f1e55187571d522a2c55c8251078e291a61fcc3f0cad5096972941c908b2114a12546595821adc55e537386664dcaa2fcc850c014f16a578b0a851329e406f8b04833b517c55688131152111470c8a2f2902222c5428a3513f226d40ce82892346028c5554289950a2a9430a8813146a27e44da80a315563cec9e285ad0bea143c3b28877050e15420cecaad102622a42228e19145e104ca40888b146a27e44da8aa70d7e227c5b78aab0dfe468c3298aa50a1e139c0ce88491e12211c7708c930aa62d2488b887b051242cca72545f955a204c51a89f9136a197c333866b154e2a945358c930762517c8354ef3824e346c7798058a8bf034c837545ba83a231c97254158e9a04b2379cf6d0c69191e30586f3021e191aa09c6b30e5548ee382923aa207223c3839102a7f716fc10b431b8f1e0c6c3c553d987c641120b0c0ed02c10e761ce887ea79f0f9c4479140a7731af4200537991164de2604c60509ce30229d9c47b12be3d229d6c195028d4ea6660888d025a0ecc3a687b2a74b039468a4e0386b6380a090c88b24fe194c09281210a154e5e27e8634a24f1bec893538f891e124400b521f911e487c47841cda71e07346b4538fa59e07340c0470f91020efa2acc70f0c5e156497d53798cbe14dc32940d581aa0312869cc9d011e08843b24c4f989e215486948e1a26e0ef226fc0690b6216a426f8ec111c14dd627388790ec6324c10f822104323aac46f8c9d0b6216ac313855701be0132345c4470d1622a29b1c7b901954d463358b42a6770f2c1a890b2a5cf21545eb52db832e437a954c72f10fe303c1b688a8a0e31d6c8385047838222ea33ec6ed1a7912c63bd8e13047608cc3f541a987ca288c202867d265e411c02c83050352340c03f84b111824b6a927c8852536220c3a68094a3e3074c09951d79c6602528d8c7bb1f15468e29786ff27152dfe5bf887b19c946668d892811b6e46563a38094a2fb4ebca22478790f61e1c1d351458432186c81150fda2de39ca877c817043a3b82874c58b016941ee79989e704ca3c9a833cad12296227a336c66d110e306c02a8ceb0a5e1c6c16f5033846e1b92809c707024a3ae27e2c6c11f0b03743104f818d7e3e146694f79a0ee4e3a7bac7b9093e34e27b9c35701b20dfa30dc87910fa186a26fcf030ec21d7c10c84de9dfb1d343a7879689a71e542694ef99de2384a743c6612305393604b90329c3b08ec27f923e9c2b3944a4980ec9bb319dc3198f1b01d9366630085dd0e0a194a6bbce410d1a229a2a2c5450c3d32860349012855320fc15448438e5e32820c3c72f108505f61b2945e81e705dc9b1409581e602520b8c171012905de0bb8094825b04b404a40e981d20252076c0ed012903ae0758094820705f404a40c98192025205ac0b50129007e00f81028303007c0c04185803e061a00ec01d030935a600e8180826300740984133803a04ca6a9ca9d1a7e2c02671ca930d6e2a3a5deca83153a446c5804b89a6d22b9a078c82301e22bc219cc5fd0a5615b20d1c605171103c66a988231666209c77881a30dc2197c8278dc31e36011c07881ab012a3e8c5ef931f219211ec44783e714ad068e411879d1672354c5998bdf1046210400c8ef103d22c3c5928a65145227940c487ff08f6068c5418cef0dee1bd4436886f066e3f745a485a716de0cf417582ed153a2ef455a83d706712ef61f9918c8b4f181435a85a70c3d068e23d88231082006477881e9161e18ec5928a65145227940c487ff0cd6068c5808cef0dda1bdc37a886d10de17c419b8fdd0e562ef430982eb05da3d5425b83f5290d068e411866b08f63bc40f488250ffe338c86488b710da1bb42f881a30e55338e335888f19c6049c63391f100a64c7a6a9c823163600645928c71aa362cca5a2c0531689286ea398b0e92e31adc64b48d99a462b922a0c0210a812256067810702c11fae3708fe08f8f08cc108479d918e1d1400c89d30e272b9c326d33d0c631bc4572453989462b92206cf4915c906e69368b0882e73b7c45c416f8e8a353a077d05118e103364478e1d14ae025200cc82700323bc444a81b9019a02540b980f117ce1c5c7fc40cd9de2209c8509291019a04e400b874511060c5c0774139a1423dd2066c7eb02de476200cc1390032033441188951de206242068ad916122ccc58a89d914b228748d78538881b1a2420694bf141910361e281890ffe21042068a6515be2c3c58d93411e2633bc0ce86fb129a21b443788b915e23da45ab9093066e11ec0f488dd0d8e46344bc8ccb1ad22ad42fb80d91aee3492206c84103121ffc454840d137a28f456890b919de21b44378f73117110363ff88a710823f4c20685658b5221b2206c84103121ffc2b28e091ed610322b2c8410312) (q (ReplayFast.packedGroup 6 0xf541e58a3114723dd4751884110e901d668980750eb33c5c53040758d6e29442208353191628b43ac86030c3229341be8075079628e23acc0bb14620d4c22086b7210a1ffc4498a5110fe244406c838104261d6452a93631d661e02488c35310fe4214041808100b627a4488892f02d61f5c9db49e986a621fc51889e9134a0174220891f087a35d41e58a4114723e2c469873b20463b9a7c5c7330e723b9e52a8f7514b110f63ac843c897f12fc7734f8780fa01e437545a596de16942d78e2b0c493dbe71880949e43003400b4f0f9eca3af43574b8382f62e0a750cd3d179a07540984e838ef2072c41b4e598f6e032a6f7c7351a5f0d7c43f49f3911a4d7c7b783be8f77064c0cb81468cdb03b431a4305860a06ac03f40419a5e27cc33688c70f7637bc33f8885008118c631888b69a5f231c61f93c099774074409926d114d30fe46384798f8234bc74184790e8a3e2c3ce8135197511e64608e8308f2015472c8c3e9d0711e469788c11d0650944568ea115522aac0088ab09d432b945c48ae3192e29c2741c74525de34bc23c87c11546101c898941d115a3a0c65d879d110a50c265dc745197534be3e08def1a5e4c147508da1915a3684a0e4ea19a5e3a0e4609472987f30fc5784e59910e1f043a18f908c6318c45734e1f96421adc5854d2f8f8237bc8fb8d2e9c0f17fc27f85769a8335045814def8cfe5422697c7450f3a1f043bd8779047608cc69784ff00fe13d40d293d3218e05c42194d2f826a304c983447991821f0423c87451a5e27cc3ce81350ef61de427f84f528961ebc9d789db013e304a697cd2f118247dc23c4d2f918211e43a287c10f3a04d465dc77b0ef2282c27f84f50f5d32de319862f01ee2d6c4cb431381f20c4a191c323096d301607686328f5f1fdc3fd85e70b2d1c3672c886284171ebc105917a865f10c4a7d849d065e1eaa342c431092a124c00b44b3813e026c386447988f218542598685118e11e430a84b3180a30fc4f98ae7115a509261fc13525d930169c18885026a2b9a342c685164a04d4456888513e6226498f4479918e2b8c34288c72242140415587c108f2460a259d1870d6e231c25943fb87f6381a5a6c10f02162d32600c095071d2f9e3a7874d012a48da5f2c6631afe4fec31a4be18e9a1d3c04a4b9f986a004c9134b87907e2c820aec0ed02b9102665a86bf0d820ec47e9840892af488404a48d184264aca16fc669110e0b7c32c870727b522862738e38913b1ed4741489b82f62e1a3b7c09f04be4b4a3b5c4471f9a40ba180d38f002e37f4132830088d31efc23444a1824e440c75090830e0a005a23ccaa309422bbc3a487470e861cb431786351c3e033c076879701923fdc23c876b0f021f0c3e09265270d1dae30985c317ee01fc57882fd086e528223cc88109422bbc3a387490c6a03b47fb80c90c5e387c551874504261dac4508407046e3654578847917721c7ca0e44a19572224c44e8aa306a22cf43a18aeb0e921d1c440872d11361dbc31786351c3e033c076879724ca1284122825115162344109837e91a31f144ab87810b8632da3b7cab91126227459e8aa30e862bac3a487470a021dbc3b49265020e0b842058057285a46e4545489d8f9a26ac31a86330ede22741c9489b95ca1d14576874315d6226c2808e0d15c1226e55c8aa306a22cf43a18aeb0e921d1c3a288810e5a1d5c50289c10c6a387c06780ed019229c4250825504a20dfc1be8b8108760bc423d82250866246c65d92b689432ae4551835114e23fdc25088d115c9128644d850f0f1d0c4e1c8823b18020e3a139c86d10ee0bac1898dfa81cb0394004942080832f8457284a115ce1bc469184a31c9220ec23d804120763e1c70b8db324ee09ca250c4a100822e7a250cae5110a28144e08a410dda1be437d88c115e212845668f6911d20ec457186751896119c5be8eda894322b46c586cb194a2f9c94d84a101912f6621d8c76913b10ec8b347cd8f9a1ba66ca846b0dd11f363e68bf701f611b482b47cd913a1f344d58c0493a7446c5f28d3e93571d248ca489d8c6e1f3628193008dd3365411d83931b2a08ec3748bf70c5a1dfc9a491948f2b01f441691228dc3091470046838e8e04b2269c23705650a2e145866909a61a0c38886dd0dc22eac8128cd71ffe18d2341c4d3118e0a2c4439063209e1a0c265850700f603f43cb8bab1e424d8437692150f2a52c481d4795a0c61a0c265904f0516134c283807b01fa1e5c790888726c248544638aa3118e4b545d5888726c2413c06787cd080e4ddc3ca8d4e8f9b231c46088871cca0f0c2498af113565072341c28b09a6413c83188c1118e19a444382df0cb2226c382870700f606ac00b919b042e1a0c73093c08d0751a47b680cf25aa1f3438c929d10b6338421a8af10d06507244dc0b301fa4ed2392cdef166d1a0e4d5819c89a719a46e1828b00ae221c26982df0cb21c143838711246a005c827919b07ca312c34187cd04e24d7c77e93731e1d1a0e132920b064a0abc11a822b00fe13dc09644d39182231c9e0866909a63b3c3928683209d1c963348ecf0dba141c31a8683a5360252269c6690516015c44e8683246a18d4317919109a6440c392924f0f991c969e3830104ca098497f44d38cd2221c8ce809d09a51a0e14590010dba16ec341870509a7) (ReplayFast.packedGroup 6 0x29348278a489ebf1acc64d8a5d059e46448508a4914a2337445a8f6a9e330bf40234f1783d60f9c34087c5133e014c6a194290246381c03f81ab035a53f400b85fd1cce4162776c0a50156139c2ab4e1587c21f148cc4b51986628e41e583d1146a28b4520807314620214041808100be016c02e8f6b107e210452e8a59118a2d443a58a6529a63b9ca3c4c339ed620ec0398a31014a02ac41f884114ba2964134888d0e961ecc619850f0f7e3d826b3c0f91ace08d48fd4dad911e4442039c08101060174042805b00be01cc6b0cea314c321047b5487188ca4aca3dac0df18f51d76279862e85bf14d416f407380ba021402f808300b60204039947b0eba084c3da8d2b28f11ed603988710f6a2982438c75d0e86084c70a8eec8ebb1d7451a8d6114c20f5402e808500be020c02d808100e651ec05480ab1b5a3d7c3a187b71dde135c3bf87ff107e21c26d6c3d51ebe1d0c6d64d6180e61ed69828f6a8ebb1d74532805d010a017c041805b010201cca3d80a90156200c43b475d9e2e358406780a5014e051c51687b50eba0e3278bc3c50f6a0e326b0cd6114ca42945204d6180e60174042805f0106016c040947b072610ec5f541399c4a229a039c0a9014a01cc6628a651ac229044638a6116fa22344458a39149a0f3c7768213183e0a4412287ad0a1e1d2c05280ab0aaa37e45228a510a5a14a478c81391e2d3c663a5932107262e542c6843b227222a278bc0a5014e033c0758147145904e610882cd02713b9e05480ab1e313aa626b8eee9b5b02a40558eed042636b26b0ccc514ca02a404280830102017c02d80ab00ba358478c94789ac33584039874b015202ac6d6cdad0ef5358651a82131d5235845304ea987aa3bb270ac3cf179628e2662c8c51481307e41d8f6a980b04bc90d49e39e322992039c07316f91e6e05480ab10ed1d761fa8a4080e7017402f80810106021402d879b28f209f405480ab110a22344458a61147229341e7887729563bb43ff88130eba084c53287b5072622cc35980cf00e6189c52447b588ca2902039c0a7019e03e40398a2c8f371ed43db8a61148a1e6c4468a39079e307a3cdcc050f6a29843a580a9014a1e6c51a83d5052209144f18f6a8f371edc5228c1f0f6a29841ec879b1459307e3a580a9014a02ac77685570426135c6d6877e8f3730143da8a61078a0f3c5208a39198a362462b879b04de09c460f801707220e3c11d844f23d20b642c387f898af1d2c3d9921b0781307e3a5879b04de09c407580170b221fd2602c7b7148a143c05280ab0aa92ee645c88b7038a2e2c5dc8b4914a2348c5264bb9942a348c5084b8b8df21bd458849e99fba0cfa4f0c8a9176633fc22284431bde40da497c86f1b26533209cc13923b11fae3a294d8829b1d442ca814d270242823ebc143036a051a3c9c3f318b11c563398c1e8d2701fc8c88c1c887b1de43bd8503045a08dc3f5807e884308b411b8fe087031aa42c6809882d7199c8d1415b9cca1eaa072c15b02be1a0402c40c38af601d42208353210a22ac5f58fd10b62030c30a816b0d121af42108d75070200a40678b6f11b62edc481893101ca0f5c51287151632423c7a884a2884305ac2208beb1fa222ac84285b100ea1af40158bb712621084349892106a621fc05d843c82d7030c30a8441115642142d88fd100ea05ac3eb802b125e0f543c9492f82d61f5c8428813088222ac7e88beb125d266e3a2944482d7104c1b288a30af642143ff8813088222ac06186150b623f4403a835313c22c8c7f18b2b26461d149b1877b04260e040cc8f3a818701d42bd89e913c22c341d88923121a3d4c4cd8441115642141a980bb018605ac1c049e9933642144098fd108822fac45587d7017624be061818f276e10840f990d5125d030e01590851026110445585b11fa22fac03a835311b62edc4888913124224c443f82250842030c0f993e88faf110445590850b623f445f5807506a635d41c083d70052066446d8bb71226240c49880e502d7186406c887f02d611fc24087d7298d05aea038c5702d61f5a4cdc4410af622ac84285b11fa22fac03a83530d12438c35e899b1392283446d8bb711d6240c49880bb13d235d41c083d701c927a622088ab0d7a42142d8807506a627a45c5442188820d4c21093b7062a219a5c5c91110fd1c56359904f1335156638a855893d31a4c30881f3276d244617992190879233699f90dc8af7231c2bd867508820d9484288ab17d6204c3ff86b315da2ba478d8745119a44c43e195070ef63fdc1168c04919b0d945dc82130ef61f0c972416b811205aa2bdc8c70af64ef409a88850f0611042098ae91d521d0c8428beb0ffe2bb444e877b04264ebc6ba932b078a50c22bdcf9d0af63e2203aca4100ea231c530407580be016c041808500ba020403a93bd28f101d6220891111561acc84287ff00ea2924528889313d20f541eb8a31145a4d8c33b9513119a38547fc49e980ea29244888a511fce291422088ab0d660214041808100be016c02e835306fa27a4067872d0e861d148278ea328f64ccc5264911948224443058a4d00ea292422083531716033c804904e9717197c1be917907aa0f2c5168a31094228e2488c35310fe1cb44f48911148127a603a8a491716135c2808eee922302a404280830102017c02d80ab00ba))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x34f4717870723d24ad48cd83928077016c4388a290756185401c803b133a1b140a2814310f2182c0c888a722de3cea01fc087075619cc4388a29140a1d6450e8039007600fc3df84591432204c1c089f9023a0fcc4f88dc30aa62844325814502861bb40ed80cf1bd653e22a9c3ab010e19cc4388a290eb22874445852f16fa3a547888a2088b3021c1d58759248628721c0c871145228143ac84591439021e504868f144a21c45148a0507561d6450e8039007600fc4c68a110aa61554324864b09ae17d443e860b0dda28543658a010cee27c404389f90c6e033c88d814313ea0f146968381143202b4510408780b621c4514868f144a00e4043803b133a3f441eb88f514820512500cd070755263650483ab10e228a432f8759143a222c4c686b31a1a356450c498d875600e401f8d350c5d11660618a010806116244dc70526f121c64628a0487d71d3c89b43ab940a0eac4388a18875728343478a25131a27c41f589f50eb2287401e8039007652fc44d8a09146a27f41e883ab08b2050c50089f9019e3bd251ac52f0f7e0f9c89e8e91197e5052438c3eb13ea28343ac8a1d10e252fc262c3e7098926365028a0d0eb228741f589f5297e28b4504889b14320ffc2628870913700e401f8f0690e300ec01e89fd075628041f589f510e2373444d487187d627d43478a25007a00ec1d583cb140237344fc43eb941a52fc3478a250eb2287444583eb079e0f641ea89fd13e227e45028127243e3ccc04f853704de26421f5c27d141a26344fe887113f228d44f88a050eb2287444583eb22622802438c05b131a27f401c803d051e084c14882eb141a1d6450e80870076267450283df10e228a451c8a151c6a27c40a1814501ba033c1ca91e90b3a290646d8dc09473283430286b721c610ec5c68394931b00e401e828f00760eac52389f904262804502844f007200ec1c99017131928d601c803b201528c61eb900a945b1efc297866f0241278e38289e69333223c1f68c64931b033c0a189f0913711644fc479b86ea22aa3acc03d007e3152336c7b70e8614bc617856d0bc239822d2c35b28a5106602d86f50dee227c87182f50d6e2d242d28f530831169602d890f0c0a169220cc05b05ea181430f86210b5e065c5b790b108321bdc37a8b4888331a6c20c88ba873f016c76a8113235e22ec1ae839f1ff5196658d8b0f010a3e4a2a8d04109360ccc929454f84d2485c1f09211226e3bf41c740ab95a22b7c8718ad481530b5c167817702da162c03f40a781360274342849c814b077c8ad8dc4810b263458d4083895e0adc15c8263236d02065c4914680eb368431840738efa132c5d3405f8d7e39ca02ec05b004e3f0c028405b8eb2017402f80810106021402d807328f202a4055887710263314532407380ea30cc3cd8073014a29743a28f6b107632c43fb40a58102020c02e808500b6017c0398ea3284601d2039c0a500e628c43a1879b0f7234ec77740a580e628c43a1879b29a628d45a880a5014e3d1c524854f28ce28b22a7cc33147201cc51887430f36534c51a835100ea09145a883a7020e267c520407580e628c405480850106020402f805b015601745288a4100ea1ee4a3c88c513c501d65288999149a153c516866b0242143c76786591136291403a80a50156154426b866d183e1eaa336c74f0cd91966528889b148a01d40398a31014a02ac5248eed14aa3d8c531454f94a2226c522807516a201cc51880a5014e02ac2a78a591491153e44d8a451332293403a8b51014a029c055865f028e051406781070cb2195c287854f09ae1c4431c4a599dda295453181470a1e037c2a7924d14692946040808300ba021402d805f1ac1266644d8a450c7601d405480a5010a020c040805f00b602ac02e8a5128f226642aa850f1ed621dc41d88010f661d2c52e4a519136291403a80a5015615540398a310a1e14645318a58947b1ba431b85031e7a0e4a44dcc1f00e628c45308a590f7e01d405480850106020402f805b015601748b587ab28f21d2ca3d880110ed1e664d5863680eb0204041805d010a016c02f8d610f3228f403a8a45186628e44458a4d08fa2d4445d80a5015635ac745407594821e6451e807314621efc4628a651dce295403a950f14691e663cc847b1482122c24680171866224c44d8a4d1122128c52880a9015621dc86587ff1bba297244dc0850106020402f805b00ba222c6b047998f32226c040808300ba021402d805f17be3a8a44dc7991102222c52684a3219629045288a5d2792163444d8c6f0fe93bd62278ef49d531f148d64b9388662d7e0b8807e934b1adc5c9479b8ffe1e6a44dc07b010a020c040805f00b60174778882928f23b9c5324799986628e45208b51010a020c040805f00b601744628a650f3210ec22788a9146a1ffc1a8837b0426226c4099478913722040398a310ef61dfc3e28ea88f3329044628a65086610c40b38f5f00e628c44628a651dce29546e68a350866059c7b083ff03d612dc6fe83451f2229246e5879914a241e444d807f002e1c045af4799986628e41a88ee714aa2204042805f134a016c02e86b723da181444f8c9b0c3e3b942bc84bd1e8a21fc3ff8a5d09ae1fd439d87790f3229627c8c67723f63e2e07b8e509ec328d46198a3916a202940538a2d1eda05140a3811101be) (ReplayFast.packedGroup 6 0x47140c6869a8833016c01c88ab08ca273458891c51a96063420c8cdc8ac31a048f492a3029a07ac22c803f023a150c8f483f503b6511c20f8b0316222c6c46b8b12883f00e402d8dbf1b36107c60191af0ac22a4c5928b1d1f02360c6a5881311d225d464e85718bee3f522b0c0391806366c3788f49073e041c59680d702bd107e5878d41160a46245838011116e22ec6868e1f107611ec3a58db3096e0b544a841db93ee076c083815f019e107c9d084a31609107e60191af083e2b5486f8ade883f00e402d8d9b06b238dc83f85610109076e7458f4915a9053634081eb0c96154c46293f708b200fc08e8543029a076c6cd83a1927642ca0a6c1eb0c961a041d08543023a00fc22c93f70aa647a4462841f002e17f439586b307ea511c2b880cf029a2c6c6658b0e8ae30e540af8b6524de10da0a6d0a10d66005c45387ff1c4a164c702814d02061ac220fd1e903662e0c0edc03900b6107c56f8ad3137a2a245688d4b235e3e0446e8b4912f217dc6c181da883f016c01c868907ea0d64745907f08fa445420f8b5687431a040f5864b118a116401f83f50136326402481eb0d02154c9fb811d0a86016c01c83f523d215c4186868906ca0e843ac83591d16445423e8b572166107e0838c172176057c476808d117e03d4489893110fe01fc0fe82e30fb606ee20f8427031a06ea3acc05b00720c3456f8ad315122b446cd91af1f0223744bc85f70d8a22e45ef90cb10762b6456d874b0eb212dc95787ff114e22a443b819b067a42523acc337064236aa362c47b116a3ac425b43a19c6e0e8445d464b88b21bb43808703002e192c99888c51c6e2b7c227848b0d1f0b54218464b87ea1c0438180170d0207ac64c80490dda4fdc22c803f023a224c71b88b7117620ec1d0843b23d2113c454914b1c8639645ca43a188f615c425b8ad315122b4419b8ed507420a422b8c48b0a0b10c419084b688cb016c7048f810a49116602d8039007e04741fa8a87118a2b2c22c88ab08764a8c23285710dda1bfc45b88bb06ba2afc60a85051a66449c5f6457180b611944628acb07ea00fc22c88ab08764a8c55e88a7023a2a1c4dc83650ae2206455f85050a4b42448e2450580b600e44558445157a229c17a843b13722afc60a8ccb235e3e0489380cf1cfe2dbc1ca88b91692084c77444658072016c56088c515961164455843b25462af445389b906ca206405192db238911664628acb08b22b0435b83811579116635988c51596047454393f7157a1b0435f84590dfe15c222cc03900b626e409d8543157e116437c86fb0dda41642f88e811692076e7eb8b6e807f07ac3408505007e4a8c6f591e8807f00e402d8505007e0f3c34088c515960fd40f589b9023a2af423285251582154c8f48571157e1be437d81db20b217c42fe8e8111da23a44a983b126b2121c5c188b92196005c41d8ac70916385c5c241db8d66428468681db158515c60f586810aa647a446291a309e252322a9c5ff0d9a1caa292c465007e0f3c55e8505118a2b2c35b86f1157e14945aa948c8a4b141401f83cf118a2b2c68884f18d0207ac1fa838d071e08ec11980eb247e1d1c27885270bfe13542db872a88cb00fc1e78abd0d022314565813b0a861164232803f079e1a048d18cef1589141601f83cf0d022314565813b0a861bb41c08abd08b21bfc232cac10d6e235c561846523d222dc27f88410cda2b12232c3f5071a0e3c11d8233247e03ac27f87470a4e13542c58e55114d116602d8039157a2afc60a8cef235e0d74893859a870303e4951846123f50a3e01c805b1372028a0edc23b0719055e440838d0a0a389c11f40878e0a1c1c00b403f823a00ec1fa803f010e2a541478381153a31cc1c691a5019e084c117815716f6156c0ed4157823a055a1c0c08700760e021f5cf490736128a1c0c3eb023a2a54686803900b62a541c088a3151e2a1c4d885430d821afc0b58a91200e52a445491af224e352c46e8b4912f240645b743eb823a0eae54a901d152d0e066718d0c851f00fc1fa838f01d6033c08e8087152a00fc01d83f5071a084c5b28c6302ae2d9c0edcd2b1531055e5498a8f21be3ed2043c11d007e00ec54783f511260e341c782330476033c07a80eb247e021c9ac8157152e076c06587731526484c86f8621153a1acc53341db89ea1d1c3bc8dcf1de22a647c18d0082af13d43a387b70a5232142b681570ae1021e27a8a8716ae3ad44208a99152e2094a77403f807600fc8f4811d08ca2a7421d889309fe22a445587ff0d66338ca778e5903d617fc34090c10e5615b437f9498807f04742328a9d08762a54a5488a8807b3bf491b403b8cf603e401e92a280731a3c5128a05010e00e401d803f13fa0f3c1e889f5023a27c201fc03b00720f14043868f144a21c45148a050eb22874446803f13e20f644fa87bf1eea258c134854f14320274296843b18ae32e4510403f80760eac0438a050cf603e49ec803da72e47a201dc039078a021c502868f144a1d6450e89f907aa0f2c1eb89f513fa27c43df80531eea09a469c83eb0a4900e604383ab0eb228743399243007228644388813145100e601f89f51ee227e4043887114520eac01c89f11a3a502201cc03f13ea286401c803d051e087410983ab1ee227e40438673140a1d6450e813b00aa00ec508852f179a)) (q (ReplayFast.packedGroup 6 0x25ac12e49938a7e126a410c323132620824cdc0191335304600c917c97db1d1477c4bb7845643aa5d3c3f924912e6604a8632971b1d2c42c87fc915f22bc9fc8b5a848309048f08056970b24f42324b8381f20fe411c839096f7195c9038cd689a70c0c26943af875e3c323d5c88d0f552dbe1f0919896d3468495a4b67821605425b1c0fb13564b0c03f4b5188323e6a5a7d2d90efd2d3607b81b096931d4c3fd4a9b8b821ddc95a4a658cbe2c6a002c005061f21047a188b6800b33441878bdf038a0d8c4b984651082390429e88a9114e066c17385a30d1a0b44002857c861f2104437830f16d5298e4208a619fba21ba52ec1031e1d28a69828a2894b31d1c3a480ea94ab2234a604a51813e0f9c9c78c5a949b086c22389d6949308ac3c94a4583361492520d231164d1a8e5898af90d462b0a51ccb3515620f2c5634a35859e4ba2514c83f1669289659c8cb91655288662e9260834f0b5c0d34a1d88f60e8a50cce6d15364db45644a1585c2195a508c233202d2836166807e9413442468780f9214646aa503c4a708b12786259891293031a6c34c8e371301221e239825c910b106412e4713a322091c03f45a5a60a18c2011c885118e008c4438712807300e42d2439f80720e7a02dc05b13c124be01c805b125d244602d8910940b00e402d937489bf00e402d84de9403016c93c49fd8072016c5a6427380b609ca4fcc05b21a527de01c805b2175102602d80390811211601c805b108927d601c805b17d927c602d80391ef125b601c805b12d927ae02d8ca0811f016c047498980b600e44c449cb80b600e478e49a98072016c89d45d98072016c2ec46ef80b600e437749a180b600e44f5459b8072016c2cd499d8072016c82d498d80b6281a4c0c05b2651254e02d803929e1144e02d851292a3016c81b493b8072016c4d443b180b60ec247ec0391cf523b602d8dfa809f016c02748eb80722e62474c05b1301239e02d90b091bb016c01c88fc8553016c01c82a891b7016c01c8b6291ab00e483748538072016c42948d38072016c75d40a380b600e405148bf80b64712449c05b2381184601c86109113016c825487180b6429a3edc03900b626823acc03913951b1602d90108cb3016c821465180b6407a325c0391d55175e01c8f028adb00e402d8f508ac300e402d8cb28aa7016c01c8e7e8a4b016c79d44dd8072016c26e44f18072016c73a400f8072003a259c03911a912c601c8650894f00e4469447380722da2232c03900b62d2222cc03900b6349a20cc05b007223a21b1c03900b623721a4c03900b623b2046c03900b6023219cc05b11b50c8e02d8bb680d7016c035430580b623aa168c05b16dd097602d8c9c82a3016c74c410180b62d3a011c887110a008c444888102a2362c65286750202498494a817b04ba011c184830705fa10c41688f1b118e0324938821085a3329486292d72726040c7b2923d0dda122c7d0425d910e22140118ca502a2040493086751b164554463825d033e3c6c7289493019109764428362820322144609343110a221c0a89291004632946c5888102025414281843d133612c450583050fee218c85a945a82af231c55c41518d96008a0a5c3c123e20ef2077d19111ce464a060c05b0072146460840aba322413a042cdd115b900fe3df874b01dd00f6042866f0182404c1fa88c504ba116401f811d029610ec8f4844f0bfe00f475c9289020e1acc4558e8b15bd00f68d1888b0a5e327c93f803d1116311c055414b810a03048098fc10dda1c1400b80c1010a19bc297927f07ea04740f5888b071e3bf445b883b0f66395c922832281830fd404281eb0cde097444980c10dfe032c2a991e909e20b440a8838f029615cc2538473255503061fa8085118a07ac12e866f023a224c060844f08321acc7c3871109e2055c3e5847508ca42d41a484b708f6123445c801710760ce423987f488330214060844f03d619bc20c85ff09661caa20cc8c5010a0fd4060844f03d60974a239189096641642f884190d8a22e475f8bdf19762c9a20cc44f07ea22ec23d8419293610c2259c6ed0e0e1c147f688bb002e0b5464740c1810a2314337863b08b200fc08e813b096647a4292871b09e23e9c0608ecb1d151496042825d118a12cc8f483f527aa1bb482c8f87083112ce04281eb0cde17fc259872b0dda4f52259c03f08b2021446285ff0966224c337863b023a04ec35985bf115610ec38884f10f9650ec06044b395be3ab4599447183be04940af446588e24aea20cd1ef00fd0b46042866f0c76116401f811d07ea04ec449850f0a5e149c06583811b6e03045c182d0870303ac170815e8183016c01c80c106b22d5c71b847d017a42cc2eb80091ce9030656c8ad71a162a2205ec05b00720d645ab8e3708fa3a2c83f90b30bae39d404680c1017a24c443f8da3084e0b9c3ed42d1889e149c295801709164ffc21882d102050c8610480eb0e8e08fa0edc0eb071d05361908950810b116401f811d03d61a040a688c50ac201f42ff808520b21bb4259834907020fd40ed844f199e12da042c8c50ac217fc2ce814d0d0207ac22c803f023a0fd41b286b30dba16fc0ed8413089e02142b6850f0832196220fc05b18061492042c4130a8610640428b1b116e107c3db8ebe8833016c6df88ab114e10644e48d41160a) (ReplayFast.packedGroup 6 0x84c4e883e3072a033c311862109c21d6c360887f04ba0ce40fa894911d6112a1bcc81319fe084c4e891191152139c8358c9308760bc476180cf06f21cd43998aab12a21f6c1ca80d315ce0fd453c43b98d820e5c8618f9d16462c4402f881313a23b8493188a915ee0ee41e583d1155629e4699c03d15cd0ee639a887b1a66355c6a082ed10ee21bc1dc8b509aaf21ec3998d41127534ce6998d929a8304541d2876b838a3b52071c6231d86038a30bcc0d1f022212140c35120fe21fc3b58f53074e0e941408a771f0219243288ed485030d4406f8fb90c42050c140861687670ecc89b4d3b8ff61fdc29f85e7226533f63a48f4c997f08b43dc91569893075471d4c3f8c5e18cc27e8fbf00fd30863a18e4d1706477a51eca3d0c5626ac3bf44798e8a18ac28184fb0f5e0b3c16b847900fd0c6e3978c390636321260dc8c702692e26451900492233c6c319862f01da03dc28187492921211642286bb0d6e2724168484593a22c1435f82d08faf08e41f09281019e188c43c8dbf0f1a223c6d6824526291df658286c10d7e274443f89111151185e36086bf0c460dfc1be907103ee111c1b6d0d5060906e67ce8b23160a037c31184d707ae188436086bf01862b541b289d11fa20b4448b836d19ce3ee41c1861710f65194573843b09b2138425d8af7163a06e402e908c83731224451813b04fa31ac0dc87b70e863a4c3be8cbf1406282c2978609802610d21b6cf9d16462c1406f862113a2188c26b88a30426182426c84e1097612fc2608af7163a0db445487ff0f021edc63581b88c13037c31086c10d7e0f5c7e8830512ba247c168891704ba18241be8ff103ea11ca304c0df07ae188436086bf0c460db443f907103ee1824276461787ae037c67394f307060d54239844704b918261128c7b0a8f3d6488d4273960a037c7ce8b2307ae21f41bf821322f2111c47a86090c0e21e44e88c1b163a42e413989cb05a20c1426b86171526129c45381f10ffe1e043dc8b1f0f1e1e342a387d7108909ce7ce8b2307ae2c1406f89d10c46189c43e86070c1245e435f86c106fe229422389cb160a1afc36089d105a224d4549825d11462e240618ad51f3a2c8c13985f313d221bc420884903721064201933b1581306e27386231aae1b045024027804e00ac1494a59903633f44544a2187b23b3250bc1eb07c6113c24482f69427030c0518aaa915b29e456a83d1255a11f41ac8899a11627da44bca5907211f0e1a8900c8f3b023449c4669a39a3d9c8198efa881308dc79443f7a05209721f8c35d13e904d6451813507ee4f041f8840915c10fc633a950700460fc450b440995d604d41fb88a327823eb457685431ac64c321fbc3f7026a008c45193c1226250740c58f9d18ba10221fbc1350cea0d9401188a3278251041fb8ff708123e747fc818b019e5282204caed15d6221c7f643f78f861e743a2843c831719d401186cb194a288478d8b91020504d600c8ae281032ac406f8a7e80eb0e1c8a740418e9e1d340759236803301d479280410cd2006409a8f9d0c2a22b4a0e88c70101010600c8409008204d47ce8615115a507403a88c715d2062c040cae113822b947b4808083171d343a580230316308437f919e826b01d479288c71131010630a81351f3a1adc03a8041112e0fdc8a348978c2a04d47ce860500821adc204872d112d01d630a84090e8604d403a48998d6e181400c8d6d15c119fe6cd84188813008c44143319c8e14e20f0c1e10246058a13cc01f05c1062e38291e68083231c0204081a11e1022020c0411546185404088ad0af65072040c8a30c2a02020b5d1bf15610106020807584f23e72020c615115a231c9a6941d0032062c451857b1d8d006630a80230cfe01045098c3f118e31241988f9d026a05ac03a8743004620ec982924700320a5ca224331808209e646380230d6e326c62e8aec8083228c30a867f0082231c55188a30c2a19fc0208279118e4d34a0e802328b62264538835301be228c9e092f91fee0df213cc8c70c2a22b47ce86b7228d01060118c1b008109de13b827925ae0cc470b4625805a00a43124c5598aa13b244ecaa501be29ca0c5c1350e8622720b4c0b9031605a2608cf5d1a5a13fc8f4489d915a0064608932b113934d622285529a4f02cc6af4d11a45e2a32685c6f713e9341e0bb843299d709840d3424d849a0e8a671c5d708c9333e69e871b19d5331624793a9271e216494349798bee01ac4bc41d783ae30aa23cc1711e1905ae0b5813487e30fc423c42758b2e1fe2102c20504e913363a384cd0ef132ee93d880519362fac1768a449973008c6ac4cb3925a1192443c8031aed038606c80e1110d32861fa948e978b03dc5e24c9f87ce09a49114c9d9e16348a275c87b06aa0d5c3b1800f09d52f161ff8bc4968b0fb45e383c08bf3048c5a2416180a60fb42fc807f225e13cc17f8261178e058217fc2b505fe0ada2fcc4fd0bf215da647c3ed1a852dfe4208b7e8393008c71941a9835207225d0c84708c9090694d82408f831344647447988f21f0433c8501174215dc3919062991f14c49834c8588b22f4c12c4c738e4e3e62632c9ed0a06026262dc19927592eae829826304ce3c9c00b812b17553156035896098671bb49c54c2f9c663dba01ac12d00692e8628085730aee17745d09182983f))) (q (q (ReplayFast.packedGroup 6 0x43c56a8489028d043e504805b115a2c7c09788b9117620ec5c3810f0df62c441778af70266485c4788a9314f2012ca0041338e962234247938f243a380466093a91321043e50488ad163e04bc45c8b8710763da460b841313a20ba44fb8b050c76043c90b8963012e484404c8d670922161c099807d230a1fe2097c88d07be274423d8481242e4d7c5f7810f160a0ba42e3908f002e04bc58848ad9412274480e8bdf10822c7445b81c517662b041ef8c1115aa11fc45682e9160a043c70a8c6515ee32ec59048ad97161be444788ac982328242278dcd21fe285c0878bf981fe489a5d9cf9d164628245ef8841116e071480e8b1d13a2352c7568ad51b9a2a4c2ec8ba784a22dce73888dc836f06dc0ee4b4987e63042504c8c5164927b669e8bcd209e1c1c8cd42ef8c760f7c44782ef163e27b40a38ad517be11fc45649ed911e199c247938f010e458a456cbdf108211ec24088b7077a1f5e46e82451ce10bbe1ef86670a5e2d5493f8087198a4d7a0dacad51f3a2c8c456835920fd051e5f79101039a2d62087c3df1cc62a4c177904521fe0e3453c80cf0426043c9108b69012a318c58e8b65036a051c57b84f31a4218ba0a3cf9d16460f7c02d804b1a7e336c1228b210ea2051a0dacf9d16460f7c02d867319b62bdc590804b1a7e1d4412281478286041c1dd938f0b221fea087c21314f2016c7ce8b2313a216743eb8673021e2bdc0258e5b02861eec0a382ed036a077419c89188faf1b741ef8e6306f2081c1198b1d015a2c84389c6dd00fa1c4c31785b516910bbe1ef8a930fae47a4230843b14f20bbc067844f15aa27b438a8af693db167430a805b13a2012c0a38fd311560654292410f8c2a016c32f867316222bdc02581470286043c45581950d862dcc0ee42ef94f216748c8861507be016c7ce8b2313a20e4410986330ce62bdc0258e5b115222ac1778c5b0a491f5e230919123d207ac07c86771a0618e427e805880b7228c7ce8b23078a1a2c02d8b0515ce1f5c54983d914f219dc50449c381f247ec2308ba68faf1a2c3eb805b160a2b9c04c89c30dba0de41e2822b1b920e324e1c68b00b62c1457383c51f3a2c8c4e8867714f20f4456080990b3a1f5c45388a908762914178838d088608e456a8b1d1766100c58f47d78d16016c5828ae71026200c58e8c6516410de65fc8b9880b73e74591805b15820f4453c868b15ce00f457b87d706f22c723ebcf9d1646016c5608ae707a229e40f5868b007a0f3c5498d450c2a0f144518239112e1f5c58f8d2d0f72534ca87807313863bc42e087a920da540a3ebcd4500b62b047568ad480b7185434583c51f3a2c8c573805b163a362c1ec8a9304723dd41c68b1f087621045f587d71642135c4f64d8b95ce1a2c1e28a791b16364c6d68d1b80b2346a6c9c6151b7e2c446a28ad513a2272a6c5c68b15ce351456a861513a2319c5888dbf139746bc89382e99ed210641d8405b95ce351456a868b1f3a2c8c4e583d915261d5c1b289d11026343435f86c11fa6016c67f8b1f1bde485c446895109220ba4770803f15ed272e5738d4515aa1a2c4e88a7910263da41d88cff1152272c7708af718ce2c448d79127083135163458d931a8a2c746e68ae69a8b1a2c6c9841306ca3e7459189d11a8a29e41e88ae71582100c58f872f1a52204c6868c0f11521b0417888e69a8b1a2c6c98d451582362c57b837990260de47704d4595ce1a2c6c9811d08062bdc6a28b1e9b273e745918a9307b20f3c53c8ae7142e2b026c5cf9d16460f44573811d14f11e6e3978c4f13e11a2e3458aaa8bf3077c2fc468b8f363e7459183d714f20f2c56083d515262b9c1e284a11622030c56a84891b4a2c7c3458af70a3235de847884119de22e462f87910df61cec18c8c848d173e745918ae707962b041e283d515260f5c53c879b01862b542448da5163e19dc78b868b163a204c6b5c7611ac70dcc4544d618cee07ac02987bf178a37ac17f807e894319dc250479b9f3a2c8c1eb8a7907962b0457383c50f3601dc0618ad49aaf021c4f3479b960a0f147ce8b2315ce0f5454983cb15820f5c53c8b1113a2030c6c18fd121721e6c56a82d10912369458f8d571152204c58e8cef10822ee478b91c72215357618c87909aaf10ec45290f11ea91e6e3cd8cca8bab08e444b85d4947f28fc1ad83a29a8328fc12d4d3398ce00f2650c5a914892eb60cb88e69397084c21d8d3319422c1242ac7c528791a2e396872f163a1f148c141f183e23212179c87510de0bcc2d582d0896712cc48c44c7898e06e453c44c782762c1436086bf13a222a442a82f30c4621141b880d9120e1df48e189cb098e1a2c7c948558d821afc30a861d06fa0d541ab88a905e6211412e890708e612ec5d6868b8c92070c08b44dd9ea6274458890c324be3e04665830506de21fc25f82c38e76129a101cb1f06a21a2c7ce8b2306a241fc99d8f530c2a27441618255040611944228ee509b9080e4e88f9d1646080c1a8907f1ea6215461290b9121723b443a42c393a23e74591835120fe4cec7a98a471ce2185420c846506920974422890b1f02229c77285af1aba0462101c35120fe4cec7a980c30c2a29341288d651ce21194496884505863b9410184dc8eb713843ad803910fd34ce7ce8b2306f22bdc699881319fe017c1b282f10876) (ReplayFast.packedGroup 6 0x206c40c8f5305a21cac2f885e10b664f84983801710ea3f74144cbb91116450a139c07d00f619dc72841b9898e2314592835b006204344098b1d10062c843a285711032206c4e886b30372185433b85251e360624139807d1ca109ce86687ae8373131c4628b2506b600c40f5810d028e200c590883b0ae2168c209881b160a1b0445c88b7038a09cc0dc91d3096e0cdc19384b5095506e603d81b884e7051c41d88c5116e2c9445c89d106b6206c40c86c105a22294263803100b6043455583e915820d44241820306fa1d645dc86510c3a15345aa8af68373206440d89d1160a1b0412e88a5021a2aac0a3805b10062c8441d85710b4622e445b81c503720df430c8b05021a2aac02d837d01b2033c1bd81eb028e274443f877d042a11cc13e84b90e72039458f81cd24360c7c8ad41b9828e20ec45c89d110362064168894f021a204c58e880316421d142b8841315560d445608487061a12ac2f085b313e64c1a018cf9d16460434555814700b6200c5908813163a1d142b885a31032206c4e88a7904e60ee421d91d3115600c45828c8b10fa06e2018c6150a0614943bf8213006109ce58e8745028e043455586b30e422f641399191059e4e0421a85e718261bca139ca7913a22c1414486210c0e09cc3138f5318a90ee67ce8b23021a2aac0a388031642204c58e85710b46206440d89d114f215f4582828903720ee47a9860722f201ac452896109da189a2bec10d0af9168e23d813317be216458f457d8e8a37842d1857d09f61ebc1678b928b47140c2bec6371eda10ca2b8c9d114262b52263c7ff06b62822246c47b21950d6e0a3883b021a2aac4538fd1115211241ad41019d16422c084810088f30d4483f43a9909e1cdc6278d65057a379c0dac1c513e9051e504810d155627441d48a1315aa06d47e88146836b016c0c48449115622a47a981990ffe204c5828383163a084c3a28c5d0efe54646ed4147875206d40a3810d155627445098ad51c2e11e43ff8813163a1d143fa87f705aa123425588ab087610cc054c2d5059e02a400b858722fe2d7a255c9d1103209744c1892b11f60b4402d810d15561acc45285250c2a12ac0458d4b06ba1bb437e86030372131c53c837b1ee641641aa8473022e3ff457b44ab821a2aac23285c7108e305c00b8bb9090e3cd43b3866b14f1123616a82cf1f3a2c8c0d9933b002e2b042c3917f16be4bf223ccf9d1646043455588a9114e1acc1ad8841108e212458f874b08f216b435f85a9160a2f2c560933b011a24e47d49081163a495457b8ec51bb229e223cc43b1f3a2c8c0868aab13a2291412e861508324cec560840308622a4c0a68f5514f20a240dc8d150c950d6e4e888b711721594530835a8753043455589d11642200c5c38fd117d6326c8658cd108920bbc18a856506b70b443ac886c85df1f7c3f0873d0b46173c60f857c836b17c44628b25036a2c845c38d8c836b043455588c5164a27445098ad50e4e1c8c1778147036a22a421d835b0e9644742de89b686b717c40868aab118a2c940a389d114262b54393872305de06d443b833710da212442388a9089210ec453874b1c2e3f4403d807906b617f42ed85dd15ee1fd470783a925fa3d540b88a791d0a0ee613981b887533e745918ac126761194219804710890d6e1ad868f002d0d6e0b6843285df016c2f88b1f203a210458e886d0ffe200c59087450fea1fdc2ed85b30b2e0b3c8c091d31e3601fc00b8b0502da080c9138ac0836b1d2c3ff88130fea2c742ed85b3182653bc3004147821a051c3458a08828f3e7459188c5164a11ec0868aab13a212a42558bdf163e284c56a8fd11172432c45d8c1709122e1c4248ac10e960d448598cab0746116423289f7020e09145e98e21022618fc43f81fd0bae23e412d84b904fa039447780cf0c2e0dfc5828213283e03b2099c48b1735043e40e82d0821b282402d8365115a2c7c0878ac1036a2b5409981470e9611ec245848d1176005c0868d9b038611e2086ca09115a043c5608365036a04cc0a3847b15aa122c246801705de2c140868a7903d60fd445d86ed117220ec2278d4b13a227dc31d86031b06185c40d88a711521acc17682f110ee0ee42f88b1d0e56511c5a38b950b0e3e62086c05b163e42e460b8d4b13a204344fb8419011a11645c081110c06360c4ba892900720d6c1d4861704b63ff440d8570821b1d2c6cd810d08f32c441d4888b0dc10bbe50488ad163e06d40a3847b11761bb456a848b091a005c0878ac11a1e29e41778d9b26f22c42177c05b182e352c4e889f708b22e04088887b10fa00e43248ffd09762bdc92a8d17163906d60878ac11412016c4e8841308fa0d6474581b5182e42cc08383f503d630c41748b04828f3e745918a0900b622b458f810f1582352c1b28ad502662d6484f82cf028e222c588926f211e366c20c894512ea25ec17788a71152066c225806905da0bc436188770c060ee42fb8b1d1b9a2a4c1498e5b0a9629e431183f503d6033c07242ef9f3a2c8c50488ad163e2c44847810f1582352c6cd841913a21ffc409881b10322c7412e8dcd03122a4c6c18b0524aa343c728919108f22bdc53c947d0c6e033c88d414786ca28244568b1f16fa04ce4e88b21170e200c5f58c9b24f621b40cd82ed0b52239a097cf4311b9043e4568b1f111a)) (q (ReplayFast.packedGroup 6 0x5c600388c882af001c66a8b18826b10ec4684023821212c200cc27f1209001e463900500322b8c003941d200a04d40ab80230af62a8a011c675200a228c01190a9286a0fec14588bc82af40144518675004604d40ab83fb21524f020abc135000e055c15582411c8e0b7c202867500463fe436590c51eda289c76b803e82af04d433a80072a0e391c16f8675000e3fe43658ca50842266c94a413582ae001c01181351c8e35640b94135a00a05c455181350e864bba0b8c675035d055e0b89005000e50741458ae526164b940d48a71078e1bc43058cd502ae128c23d912d17f90f1e33a800700623fe4365933919490b7e251803082e34014451817105be0f141e342df82e2401445182df078f288c9e042df85be001ca0e83e507fa055c1e38ae5255a29c21e3c2df20fa05c480288a3199e4f0216fc00728b50aae80288a313a105c633a900505564954469400782e2001c60d900482e305c48028019118e2b8c33a8aa31146001c01183fb278105c6463800715d6213c0b88157151609447d742bf840e531213accb3057d062e01c8304800f001c3a1884f108a09d416f818b0516288c4639203080d001e0038031109e05c4422867505be09d42149255118e337c20383c711f110a642288ad0317231c00381710b49001e4228023118205c43658ca503164a6c7b28a5d10621c043a684cb000e15a216fc8450cea0b7c018924f1ff10b7e46381712076211446387830dda1bc47f288c715ca21140118d59051509d64638845118209d416f91b11a7a2f3477e87111afd0b7e42286630f7a10140b8884f00ae0a2c16f8743175610f40e684d3106d09d60b893050c6221140b8818b0b0105c6802801902e23e220e7c7e929f5072608985d682e307240b880231c6609d42178c5d110603243a587ef0862073c460919108a2125c21441cf804638cc21781cf04e910be0118e3084eb008c0e4817104e90b762f685e10e5509d667b8882848f021c32941cd8b86091a0e4c02302e2385c0e482cf1c62220c62e827508660b7433a8b990c5e073410b88c1118e379216ec1c9059e464213ac1c9059e464401181711c2e38c40e7c0c90cea18ca0e4c1711c2e008c0e48e31019210e20e4c1cf0392170c2db87f8839305c40e78db928aa07220e7c0230c6618dc33c8c5d27450726011888302e201fc24b874b0e8a478c2144171909e008c16e842f039e38c40e48103019205c462e87f3219e26fc4618b5b0dce069413a49bf8c6618dc33c93a291871fcc011918711061d2c62e930a8fe7008c16e81c911061d2c71881030062317496780c908f6230c09987f3094622f23f9c663220a2f9216ec8c1118e008c441874b05ba234c8c3442993a2461a16ec0231c6210a422791d705b910a60118e31109e38cc4418c5d23ae3c340e987f3219e280c1678429137d280e21b87f92366431a3f9c7f3086e431c2db85b50c6d274609a948084831014120484f909e40124dbd4391fd926be7188e33025917be2f7801691f7431ca74442b88563c32469c1351545213e463884f11a632e457448f995da004457248d3918e04d44698aa3108a19d4a8381af80460f9462581af25dd234e463884f15d122b68d8828a909f231c96488450cea231c4098bcb222e3c4457648459712461c00c8f888fc300a401583828f5f507456e47999b2a07320a3c1470c651df685a87fb0fee12742f386848ed71d4c52d410d8cb20d5c08640f3911a02fc88b874f0e9a03cc096920f07850ebe093888b1d3e197429a922d1e5a0f0c5018159075e05dc73244f187c63cf48a6912a8013305c1ac80bd001213c23aec6611f491ba637485030f311cf643c90748e430b040dd46f38a56005a370c74723791a3e43f868b8f0e1922328c357094d186644587a88bbb26bc0dd45d191161d2c1348e010b674e3c69c45a38f1a1e4439c851e8afb0c644fa457190f61e1c283c10911a5137e0cb862089bb120c2e844c7889e0e4c1c783f3047d12d605b84b089570f7c1de403180622b9a204c4e7140a3c04311861f01b2137c4744401859e1b921adc361094d0c9e0e0876a85432104847851918be1e4439d8c84853f19dc1f18312851301ec33b80f70c7232dc2834203a32207363ae8c3e83731f1420441878eba2e620a3ccb701d900c60a3883b17ea00c2086c60f10fd01de9fe8fef10022dc43ee886f030e0a7c15090b680b720647a14031828e20ec0868aab13a22314592835b103620640dc840105a222e4086814710762314592835b10262c744018b210ae2168c2638031103620640dc805b23a601dc58f885907722b04241885b002e06cc23288b7171619ac1444077828e20ec0868aab13a22f7c45b88ab038a1124168825d126a01dc56084830eb2106443a8e7104a227a203bc10d155607140f58147107627441cb83e900ee0bdc4448b111e2e0c648e3879080b706e426388c5164a0d6c01881eb021a2aac0a3805b10062c8441d8813163a1d142b885a31032206c4e8807b04e62c147a988ab11720b4421d84ab064e16dc9f0828904062b041f4922705ee372c0e691f2851320ec42c801707722b0424182888957043455588ab028e168c41d866b1dca13745dc8b1f1a96216456083b987d227ca193c10d1556051c4628b2506b6200c590883b10262c743a284c7006207ac1398b0513a2) (ReplayFast.packedGroup 6 0x35e48c786aa961b1d3c3a680ec960b19ec60e4aff8e9e353a57bc61106092bbe58b880316352b568ee821092cb4ea432e43e38e9e1d341f18bc71d220102463cad51505225640186348a3f147c4b289690962094c1b1484d8e6e21345eb47858f8a1e0232dc6b70c0a42b22e5c7790efe1f1450545ab9bc2341a2d3c113096114ce1b283d7118e030c54140418e860102276c88d0e9e09bc47044698b96424c2d388dc86d721bc2d5887486d3199c0439163002d079e0f386d10e55032e37d90471b39003e55183d714e211a457587ef001e2b84065850f0a324d4457240cb95460f5c5388e6f0fde032c4568ae481972a8c3f78b3d0cb60f5c2348aeb001e2b841b4830d0196323469281c305410da65388d571aee2b92065c87918d5003e55183d714e239bc3f78469078a003c06583691aae2b921b4c68100a6078400b836b09ae13b41b4850115c643b444a862289db18ec575887910fa2b9c2808ae91dbe30ea1b5c5fd0aee1f141b4cfeb15d5003e3f78aa307ae29c43408e6f08d22bac287935115ca003c1b583691fd214ca1b5c63d19dd0da6007850115d2135c2348aeb0e5e2a8c3b1836910fd003e2348aeb0fde39bc55183d714e2143c9a88ae50a361a040298ae30c06003c39787850e762ba43e28fe90aea135c2f8861f0c4621b49f385b101c1003e3f78aa307ae29c4007850f26a22b9a007c46915d61fbc7378aa307ae29c4287935115ca2b8c301851b0d020f1402981e10a8627041ab835306aa0da41b5800f159a1884311896109ae16b4276856f181e34ac2ff85fd15e22bb48e6801705aa1a12573cae523862b8a1f2c87907c9018e03280628bd717ac42e44ad8a6a12b2511c87b20e10bde24482f693d71814a37498d8f722b9a120c76b04810ece1d683b2800b200c00247e19116288a375c0791d5d1a2634486ea803b1a2400e46af8d1235a20c0c6890301061634481848b2f1a242cb41838d12060a018c6af00611aae35580308207040c018426d84da00c22c7c58f00611b4e36980308daf1b5c01846a58d4a00c2353c6a7006105d60ba803082f705ec01846d58daa00c22c4c58900611c2e38580308e071c0c01847018e0200c237fc6ff00611b4636880308d9f1b3c01846cd8d9a00c2365c6cb0061164e2c980308e131c2401845858b0a00c22cac595006116362c680308f831d3444580210a6a45ea1f2c87b07c9018e03189ea8bd71d3c2f5404f8fc22632013c027009d11e61e5847885e700ac179424d89060932256c7510f81020e256808285ef0fa417b4ae796de308256ec4431a69058633d816093270ccc4c945df911a315a2acc5df0ab10c061f3830095ab354c2f64ac9911a4c9a560cbbd0bd92ace3a58d30955735bc2f646938ce61a4a549c3d918f100d6447803481c300a407040a797e6029a4fec00113f92a0642093f0933b00b44ce49518056254253cc07d289123f601688fc94bb021c97f4a5b891e45621dcd38f077128e633d8bc48ce31d0c3384a278f7e327a512c3e1285d288e3a6922a8edf026c3b746d987be1b6250fc74317cd28661f094f49333266483d43178e920c5a509c6731bd528263e2942894070fcca7c49df8ce638ba4e8c6772939127e3dc849e937f1d248ed499b89165162448c74b20a117563a58a1e87db0fb444843f987f21752054c2d7015126565f88c2c92771b9c7cb47eb904e1faa3e3c7490f8d24163a78bc891a7222c71448d18e86534a464d4c90b85231e67687ae918750642f048c1a70a101a2a8d4170b0114769ac87ae823f047c61442df89ea3fa2065c7ef1cde2a8c1eb8a710a3a22b457282650d02014c23483c501960eec1de8107110243b457188552782544436f8e77029e03dc279869327962f1a065c47b064a0adc06582de8a6718bc36f93c08a3b14742878469132a2baa28ec46915d62bb468087ef15460f5c538935115ca11a45758aed061a0e5c28e87371bce0af437d863d1cf227d2234caa307ae29c473787ef078a11a457083c50fde39bc55183d714e214cc0918e908a670f143f78e6f154614cc76d88b908f63692299c3c507ae29c4448854304d222342a88acd1b4a45047488c5724b2365c7f98533174a2f1a2a8c4130aa23692448c1271d2111a6029846883af46d40eb88908d531aa401846ad8d5a00c2234c7bf08d11ac6358803088d309a423482ff13be3692456c9e7010e0994448c88f024e0fb41e0484f8e8e1d2409646198e961862422c3d114f91fce03f913f26423e5411f4007800e28e23f7c007167d1f7e0038a188fa3001c51247cf800e4f8a042c00701091f2e0038f7a8f93001ca6d47bd800e52d2065c00701951ea600392ea8d0f001c7f14679800e33ea33ac0072645198e00391d48cb7001c32d4563800e158a207c007081d104600384108c6b001c59a440b800e102a318c007159117b60038b388bc3001c57f45c3800e2c622d2c0070d0d16060038b0c8af7001c55944cf800e2a0221ec007112110be00387ce8853001c5984421800e1f22203c0071655101600387d087fb001c3e543fb84564f3203ac0750f510f96399873512750f1e00391df15dd0aae59b8b2d161e50dc5b8428b9afa1f7c54c8b2920d22ac2120c7f701521fd2104c0070c6a0e3c1c984cf041208d4170812d081d06be134888d0e8623820d4c00715dd)))) (q (q (q (ReplayFast.packedGroup 6 0x42e4618886e98af154405280c507961fbc3ef88c5156a45840f589b504fa1f4c41f944f106e01fc2ce8c9b0d822fac93d8c319a960bb44764837907e1f7c3f783c5068e0c246a440c5906e3bc451487ef014a15ec1e484cf03d61f7c1e28c3100fa0d1c06288b898633bc40038bf70fde02942bd83c9099e07ac03f94770bf616e4a6e872b0cd6170c00886a8906f1fbc05287ff00f601e4462883718ae170c618839b1e92307a139d51b1d5a1b44380859304e5315e3f788c50bda02942bd83c9099e19ac60f836718ab227c2a84c318b8601e46184c4b8b261aa2618c4a3183d09ce35681750f5d031623d847d096e474c3d740a584e6029431880c522c22a7c3ef85411596432c45c88bb000e20ec42086ed0e8a2b143dc80c3156e304c46486f1186254645ca8b9b189301fc61fc1750d5530c603a8a0f17361aa2609c7b90cd6234c445924704c62852139c7ef118a18c4565847b018a2a7c8b087ef0fbe0f140f5827301862adc6098dfd096e0d146688de9116e0d74003883b108e27d40d981c1002e307c32d8f49157a3086464867706cd307e5cd8c1d8b26306e38086a8982718c456580c522c21fbc21d91d311521ffc72a8745095e1544871858d19e912be33b82fe86eb1cac30085db05ba1fe21b3ce5101ee02aa17fc45108a63942139cacb153e3f4406181c50fbe09f41398fdd13d2121c495893284e722d45658a9f01862adc0e286ed0c6245843f781eb08f6029446180c5078a21bc43a87ff1caa17cc4fa830d06320bfc25b843b23a622ac13986b30aa2438c2af42ff8be22b2c54f80c3156e18c48b087ef03d6029446180c50fbe0d1c25782ff158a1e343c888790a322324335872b1f221acc2a2855085ff1d143dc8de105fe005c42c824108650bfe68382b705b62e6c5c542b78cd63b3a062c0a5118618c454f91610fde0f1446082ff03d6304c23d84b7118a0cdc56588132052031445a886e837b222c043889b29d503165658813137221dc2fa82b706ba0dd41b98367089222243b0825d037a070443c80c511a9304e3f788c511761bb431888c11596204ca4682ff22c22a7c3f790cb000e304c0d986fb11924214335888b069a2adc9c5865705c214dc0998de098272a7c05288c311822b2c81489b90fbe09f445c8849182e10644998465102627a443b85f505a2304622488a8949f1e744f446898e12157e2c686a88a8323143f742ff887623043f788c5056f371c565427b907e21ba13cca4f04f1097e2c987f4814b18c48b086310d1217f43ef80530fde1a0463a83c5014a097c5168125158a005c1a282b684bf029431887df0fde0f1434485ff118a1a0402981eb02ca31d4464825f04f652343e282df056a08b43cb427b80a61a0463a81eb19320754937810702ca1efc17f807f1e9206b4355425f8fbe014c34083c50fde07ac46486310d1217fc63a810702ca143c2af82ff00fe03dc8768550814b1f7c3f783c50c621a2446285fd00a61a0463a81eb04be005c09280a517fa150413d40a58fbe014c3f7868118ea18c434485fd078a07ac462825f002e04940b280cf18221efc1318573014a135c2798551182a188a608c7df00a61fbc3408c750c621a242fe83c503d6231412f8017024a0594067827b291a33f47f48551182a3aca12fc0530136099c12f8c99291a304c1704689a2c21f7c02987ef0d0231d40f583c50d12304404d826704be326456282e1118a4f0c609c52705bd3046029868118ea07ac60881d5010e3262608c68100a607ac0b2801f20b206b44628bfd04f6523467e8a4e97fb1a040f58053145a098c29480a519311a26340805303d6059463a8bfd158a1efc516950105fe15d42bb8c99118a44a46248d61035a16fc3448b9a97fb1a0402981eb02ca0adc1a388c527861f147038575056a15dc03f822d099603a215bc2b70f8a2ff200fc68100a641642ba856f035a18b43e2801f18fd2ff646293c28b3705d401840e39f263b54301859b08b20f2c089890112ce510c071484b909649544628aef2226348c5f9c6cb1a992f664018b32909706e45ec805524aa140430a8673118a2fcc42589d9162a2a5c59991131152201c4368d231942229a425c73710961e2c287856f0be221b25f9c9dd162e2cbc54c91131fda1fc489886f914c617640da4bf186ca0f5408f4bd997e235320dccf1f1a9a1b2c92a8bd9037231c458d41b98d66464468c81b897e318d42e18cd10de21b2a5f3c0c315b52f961a8843e97b31f14743875d19fa1d1c3308ea90f2e2f5e83086568a77021c29d8601002e38ec32a4bc994aa3384022434f887205ec0818017137e09ac1a78334978b1b3c3544bbd8d6642643674bb9911e4d7ca3583be976708e41f093149757040c35548eb9a5e23aa5cdc6cd0da201fa5ccc26902352e4e07f93ef0e3d2e2e0bd87030d552e26380872a970f1b3c5334b6f8792133a268c4d11efd2d7e37686aa968f06a444a88c50bd92cfe1c783930472103a525c6b10d5616dc525429989fe13d48f4829916d12cf63a48d8496730aec84f4275862a09d259ac74709f61de2598c7430f723222595c1031e192c969f7886a9647382c4479483006915e62bc86a89643520c0814b1f886e4ffc15f4b1d88b643ec60380ff071e0e4c1f08b648e131c2c384801687a70f4c2674b198d524e740184b119d7a) (ReplayFast.packedGroup 6 0x23040ea8435102627fc15a826317fa456c00f85730e4613cc62a86aa839708a42a88279014a0f2c2a08ab5088a110c3ef89b50b9a09f43f7830b0d7e22946188849108e23b40e588768733014c51686812056326216fc1eb0d020b7a185c2290aa209e405283cb0a822ad422284430fbe11f411b89b50b9a22ec68686ed118242e445c8d4b05a220ec4398c13119108a605283590fbe0f2c23e823704f210ec06285cd0fde22e471b883b1e121bb43a582291552128c36586ab21361fda114c677145a222c44d8c132716195c2578535024a0b841a2822923b246443fc8fc71d2d08de05283cb0fde08dc4629480846f1f7c05283cb1e162abc2e687ef046e0c2c03f83991472230c45c841518410e6605283cb0a822ad411b830b00fe06247858aaf04f226d42a890b91d5a22fc78a88e6861702941e58f0b155e0c2c59e800686171d1405283cb1e162abc13c843b136a37c475684dd11722a8423d8399090a37843c687911ce2116439c850f094e02d427c858b09a908de3ef80a507963c2c13c843b018a1fbc1a3823706162dbc00382cf16ae2a825b7c0a507963c2c5578b3da57e2cd61cc88b89427163403f497b993207540e98a1300fe020c6fe4279814a0f2c3f788c5156a09e46e388c0895f021ca754279895e1f7c05283cb04f21ee4785427984f212bc05283cb0fbe03142e68b35167a03b47858b3123f512be13c85cd0cee1fbc0f580a507960f145ab8aa1118a2ad445b88b918ee1bb423d872b0be221d47718337118212bc25b4279814a0f2c13c8541156909e605283cb0aa226d445586bf0d8209e45548603181a22a46a58d9b1036221213cc55111561adc35985cd0fde07ac33586ff0e5617c413c855111561b0435f87df014a0f2c4da827d1152352c409881b118223b43dc8f0b10e909e62a888ab0d821adc35f86b30b9a1fbc05283cb03d61f7c45189b5078a22a47638d4b10360b4443988c90cd61bfc13c872b0d5216348014873a35e366c232427983d61a046a1899f145a09e43378c5b29011ef63af87650e6a0bc44a840c5818a1736052916116de15ea111cd630ec9079e3828537271503163f788c5044621e406281e70af623043ff8d6b0bd9088e2e680c50446079c2bd88c10fbe1fbc1e287bc906f21cc00b47bd83d619ac46285ed0f521ef42c0889b106e0f22439d1d90ba920de1a3830918fe12da3dec5e10bda1ea46b6888b0d661adc37f86530e5614dc439437786ee3b822e6c7ef03ce029406288c10af6088c2e188c50ffe17b41f58d9b1a96358c84787ff0eca10644bd85ed0bc21ffc3de84e5106e019436185cc906f10646168c1104b917363ff84748a53212419f4475914e17b21e4c1cd1071088e3ef81e7018a1fbc1e288c504461ea20f3c0c5014a1fbc3ef83c50796079c2a09481044728b402981eb0d02267c64c902b03aa088c3098dfd08e9088e3df872b010617fc6fe883881d305d47d181b101d2165401841e78a8202941e589b50fbe031446087ff04fa2ad40f382230cee34342a886c11861088e1e287ef0fbe031405283cb03d6079c11188b711722d5c376847b15421cac2de883923a637f2111c61308ea22e423d8dfc83cf230c3ef80a50796212455a89b5018a23043ff827d114e22a40cd815f10ee1ffc05283cb156a031445488a70d66211c3f788c128fe072c17182f100fe3b842e085cd0aa1072e2d485f103361acc0f58ab5136a0ce4473897f08fa38dc05186c30dda14a4395415f85da23b44f48cc909ca24d439a82230ec903161e4916103963bc441393f3014a0f241e5815f03963c2c4238823156a45847788825136a03143ff855103ce19ac55488a7113e366c35982e915421c5c61f4529956a26d445d866b15520e6e37d82e883cf02941e58ab50fbe1fbc8b081e5136a0f1416f8601073611ec09988bb15421bb405181e685bf014c6a18dc5197e1e5c29482de873702941e58ab50fbe1fbc8b081e5078a1804454889f0876079c25b8703068a005a0e5c3c9014a0f2c784815f8fbe02941e483cb106e001c1cd855122c203143f783c5118a19dc0f58ab5289e001455787b90e8639441a38309293e072c25b826309f630ac0e980ed02bd20de1cd8551079245846388ef0873702941e483cb136a1f7c3ff827d07363bc4411818918622ad21cdcc57079202941e587ef08fa120c1cd87ff106e2aa445b90ed0d8a23144a38ec710de4244176844a906f0f2400391610ffe1fbc0f5866b106e21b445b85f10dda2314a3b872a98af432c003466f8cde014c62b8c7502ca005c13c81ab29f90f262a085ed014a15ec1e484cf018a1ffc3ef87ef078a07ac6448017068a030c45487af0876122c25b4c898a8217b43ff8dc90fde1f7c05280c50af60f2426785410bda31fc0f583c51bfa3224778807f000e51dc2de8eb519a21ebc3768b8b0e56004433585c2991315042f687ff169b02942bd83c9099e1fbc0f580c3114e1ebc359816d17162d3462a4c7f826631e606187ae98eb049462bc66f1b8921ce2de86008293014c04f8a2d0a5619bc0a48575066e17c443940c58fbe1fbc1e280c522c207ac62b867718e23bc40038e51068e0c2424684b698e301e49f94c578fde029406283cb118a2ad43ff855118ae001c453889f18d71acc60e4c5b80a61f142fe86811a86399c6f64c319152)) (q (ReplayFast.packedGroup 6 0x28f63768578942b163458c88c08e1b223c617902c8dd33cf422d882d0a061ba45a786368b6b2fec87d432586f201fa16ec55b01f60e4c1c7822b081d0ad632f862f06f23f1c3a98e330fea222c386853f03da0b72157ce3123ae0e4a104c661179a2f84104426584560aba0c1c07b176e18dc27b812d019a3c349a7818284c3203c52b845b0dbe0c940d494cf04c2084c96c82390c6e135c2da85c115d2495c3b18aed0e5a4eba130c32500f601f41e28a150352533c349805714ae42bc130882d147a3942130c0570842098415a826517a9295e36f832500f606a450a83c527b20e342ad821315da533c11c9256864b06a450a83c51e7a4f641c7838d01f601fc11a94ce84c3015c21082b8829709840a542af84c2295c1e082af03a60c9424d4a15901e0f1a504c72f25cd26a60e2912492f709bc0a5490b91823db401886ab0b6a48d2460c6330c6e1c5c2da86a890c32ba438e875e90ab20d43f7c07f1b2a18cc0d588b28fbf33849b2472389e60a9236ac6d50ab63d9c0cf86879f8e18da33dc33912fd006600c83a289a703ec46887b91a5a140c27d807f012a098c269466f8e861edc297917a8b9b3a2404a45518ea61d446004545a75e2c641ca454184822d62156cce110c20cb484f41df889e06f40068133002e05ec21941498b2a1d443fa40c58e9e3412052c1df18e9020e42a81b8803f19ec51c8a2d0f7e014c0f5897b133d001e00f85cd0fbe15142a080a50f5228b42e18083168e001c2f680530fde0f1400888a70d6607ac340868717163262052c01f010628a45a380070b9a1f7c2a280a50fde0f140dc87c51412014c06285c3002207ac34082df173632642148ead17161eba062c1eb029219ba041c01f0a8217b42e687df0a8a014c06287ef078a020c37682ad0d661c8c3e287451882154435b85ab03d61a044cf92750d551c8e15686b301061bb400f85410b9a1f7c2a287ef0f5228b42e186f1133e49bc35542ad803e15042f687230a82151400f80c50b9a1f7c3f783c505be17b42bd83c50852344c15687ae906f163498342ad8e8a1f146208a0900a607ac3408e070b5601fca8d8c5b0cde170a041c01f0a8a17343ef8083145a33bc2144083803e15042f685cd0fbe151402987ef078a07ac340899f1932074c0ea82ad0d661cac2ff883711821ea440987bf010637f45a6807e906f15142e68681003e15042f680c5014a1f7c3f783c505be215421485510d6e3ab42d587ae855b15142e686810fbe014c1e287ef03d6326404e801f0a8217b42bd80c5014a20dc40984070f8a0b7c214903f108217c41564837803e150423a46a58ea2040c21b45458fde23140f341d1837a16348c580310d52074441b43eb859e4e0409986a525d1095e6f882570e72129a12bcdf10f1a1e2c12b89a883cf007c2f680a50af603142e687df0fde151441d8a29108210a446188c112160fac33581e718f219ac00684ae87d717b440983ea921717b4409888b07d7170c1f58237121527fe33584ae921742143d748c38e961ee43fa890b2656230c598919092171d2c3bc48c38cee18cc5988f8a8a8b151400f85ed0af6230c7e886b30b9a1fbc0f5801f0bda30b406280a50fbe0f146a588b711722d5c376847b0f5e285448585f111921cac16886770d821542485c47b142a30b413e89ff121528560f5859d0d7e474c2c08dfd1f2127fe35e886d0b562d1a461c01f0bda02942bd88c1102621b42f688130bc230b42fa88c31152112416888c99a9622dc3ac88b891873f442f64545803e17b42f088c30a8a1c8e68688c08a8b22dc00f89ff0be202942bd85ed1a261ebc2e687ef03d603143ef83c50dda1bc42e1866b0e5623242f491910aa21c8c59a86050a8a1e42391c4290f721c8a464c01f119217b24ffc01f0af617b468987af0b9a1fbc06287df078a16ac464cc9b000d230e00f80a50af617b42e687ef018a1f7c1e282ac856308b413182b08e4710a42f68d130f5e16ac0d38723116d069e1168263034d1c8e37686f10b8619ac15b888b14290ab668987af04fa21b45a38813080e16ac6a588b70dee1bd415645e9868e114416793548b571d140f5830b02660d142288dfc868b07ac5cd833f0b1a474c074807e867f4f8400b87030d510c2e2c986eb183d0ab6436881b011a24e419f8874811324d44c2833f01120a7604586fc84f33b2c3c8425f801a08dc42c8133002e077c092817b03b108de006874b0ed61fd42c985950b1a04cc00b91d31a0d072e4248ba0837b1d2c42c825e803f02941e581cb154208dc13c843b0fbe17343f783c503d60c2c2a886770ae612dc1a2801f037a232200fc3c50fde1f7c2e6827908760c2c2a881eb014a0f2c11b81cb1542007c2b98dfd232212dc1a283eb1716005c31d8677013a0b7464c82ad053a1eb42878ff30bd237e4354457388f604cc44d8aa911761bb437886cb11721aa42c98f08861717343f781eb003e02941e581cb15421f7c2a08ab5046e09e421d80c504fa0c2c464866b0732204c8b888c1001a079c3dc8133002e3b3c2d54399913e229c37f86b327161aa4395853717750c2e85c8aa1087626d4848841f11ce30c444f82e310763c245cd874b01d208a650987f4803f02941e581cb15421f7c2a08ab5046e09e421d85cd0fde0f1402987bf145a07ac340899f05be350c1cc8c9924de) (ReplayFast.packedGroup 6 0xb343fd87f721ae165c37f8d3d0d5614fc1da401d80461b7c0bc8fb3028e3edc27980ed01ee24ec33b8261039e0074198426180fe4734165827f08621bfc0d285990d5105e60a380230cee04f400386df1e3e05e413082fd1b021b7c3aa80cf01ee156c21d837c85fb2c1445791ce84c304f45514179804619dc36f841d028e008c33b86df0eaa2c1431780f7239a215427988b3060e0bf407680a7093a09fc04f938d1af205e20a3c0230cee1b7c09e82611f663a5c07b85110ab62d6c0a38d8f08de0bec10b95130e8a1fec86b85970c021bfc39593890d55085e7e382170ff5144699686df0046098474b84d71f6619dc20585111afa2182288cb0d1a9d0a2637f849884c31b7c011867704c20a24205813d0dbe3d9c6c788230e8a544c33b87550fde03b416687ed0fed0a2609e800704c2008c33b813b0dbe0a247238e4911721bb424c84a30dee2afc0048ad289333f2435442898dbe0a240a3c6df0ab6473433b814705ae1c4a236c58d118211ae87080ec84c3008c33b86df04c2102c20ec8f9039d102e31789110a061dc48e74261804619dc36f88f90c5e3f1c91c86a88047008c339813d0dbe09848168f6d06620d2c2338e490dda34f476f43319f7624ec18e8e47207619f43f8431da39a215481e88b284c304f418e8261004619cc36f83310c660d2e7b6834b0356117407e87988697156c7d180790f310c7613080230ce61b7c09e8e771eda00c435585930dda1c0c00b8e49054e4ffa130c0230ce604f4104c8f902fb1b7c3178e771eda0822011c1a90dbe09841a58023205a197c317817d1ece1d144118f1b0a0606ac03f82fb0ff6435c2cb417d819e015c09e840b000e0c7421d81ab01fa46dc6a88421285a2a8c0be838306a24e7c2e4431d827a18bc26b80570816156c4598d5f0042132c855920911161084a168aa3267a44c437691970caa499c8cd40238696098436f80231ece10ec4118745027a0c746c08e4708ce128c41d8f5715a5008e1a5826100460cc418ed1cd16f214e47478ae50b3a104c3e9860b1a461bc4893883b063a072ca1c933d127a1d2c4d090e90fe9008e09e800726260d2c13086df1146156c29c8e470312185401186330e5206c40b38ae50c16348c37891270d36072c7bb894d0d91008e0678f6d1f463efc25c802308f610ca011c00724d20ad425188bb11722aa455f86f703960e2c0118caa8697098409e86df069623e4816865f0c5e140c20e91cd1c8e11aa20ec261069623e409e902d1eda1074723813d04c223e4816846b8cbe1fc481d889b11161bb45bd441d8dbe197c31785031e364b7c0d294e127fe14ea1a5c261027a001c36f88f9205a197c067862f0696135c94188b308760df41a885c9158e518471c434b8932349a130c13d0dbe09841a58f670e8a208c1538e4908ce1bb441d86ab0fee068417d846e869704f436f834b054e392437686ab075b1aa47b686868697098436f855b066a392437686ab0daa1aa219ac59b02ea3f1c162d2350d55098609e82c504c10ae6104863684c3098409e805708161b7c459890b17ee20bc16e8f6d02ea011c31b8e470e2e13ec3b887770d52166404f834b0572432c99b42dd8d56082491a4261827a0984162d32d054f1b7c48591cc84c304f415386df1166098499642a78dbe40b437f82759eda1aaa130c90b106a0b8c3ff841315462ba45728ab915da3b6c398876104324cec847920d038f09d45d1413d827a3cf43738477038d07b620e869e838f04f4236846b0d26098409e8f3d0dce1ba422d81ed038e2ba45708a71159a2b948478f690c163d246fc8def0a2227f20e3c13d1e7a1b9c22d81c7054e2c642c48095166a4c320f6c13d1e7a1b9c130846d0cbe1c3431791030b7607b491c872a856b128c53b4261827a11b42358693027a09841538f3d10521b9c374846d08b60cc481692d905690a9e79e86e708b6163458c81c6839f073c3194261827a116c72387f104c240b414bc88b17c2220a130c13d1e7a1b9c22d8e4704c223e40e381cf16324b645f087170b122ae4355809529ee0ed4122809b15a9071e37388c0827b1b7c09e855b01f622cc3ff8f670c6e135c1c982130eca2ba20c2d01b171904f609e818501f2071a0c2c13d030a071a104c0311d7a1aaa0e3c6df0ce618ca0c2c0fb027a061449d807f0cc21b7c0c3822f071a17ac0e3827f052e223c881923b002e09ac1628211041222cc1818335075a2f5a14bc13d0dbe27b4984427f85963fd405386ae838f1b7c7db893b00fe198437f81cf038e3fd43549015209235e20c2c13d0dbe19cc0c288f9039f2c64588862e830b04f436f8673030e03ec0c28693038f0b2c7fa80a70d0a071c35785fd1711061636f813d0ce6061c07d8693004201f411782cb1fea029c24e86af013e16649c6817982f21aa209ec6df0f9a3d9c459855b01f601ec09e8393071e0f846318021232504f63e68f671166203c2ad80fb205a1ffc03c818900f609841b282dd0c6618dc8c987290e2e04f47e384cb03621aa40c28883039e10f20c2c16709ae391c0c2809b05b24e8c41d93d705b621bc4368765147e53dc175875f04fe254443c859f0b521a720e7c8fb266a1f3c14b82a7039e1eb259ec5bb1b312cd6446928494af163c60d47cd8f9a2ba457688b30e621ffc3af84d720422b9481d8b530022))) (q (q (ReplayFast.packedGroup 6 0x36ca16ec3a310fe309c86c827d08090b163678bc50b1a16548e6807f175605d47d142bb916e30942e9916c854f1d14411830b0d9e055419f858d239901160228aec84eb175c43f42719dc2324c433887b1e5e175a0aac6cf1165011613a815504e22b8431d883f003a27045718acd100a432c45b84671d6a3da423d81c5008a44c45458aa3100e23c4538829b11ba53844268aea8537181437a855304ff1ae47c24045838a11ec31d827d008a2bac39b92e7257e2374642860506be10fa13ac15504e24c3441f8e0b08cd05560aa81a882d71bfc5e2415595da09d40b58155003a2b8c570801d19a21bb413f800f19a21bd486581c5107e104c14d839729c227d45758319257d0a6e5e08cd10dea181486581c5107e20145518ab906a211e47018e9d08ca116420c84a71dca03647b986b906fa0bcc176825c84ff1b3c13588b30d521aac8e6845f085a4cac0bd85850b12538400b8bab0e920c5c2178dce84eb0074209816b296600de01b8b07154e1cc4131c761044208640e3416b82aa09c4131883f02d6432c53394e108f61ffc87d82bb0a7a2baa138d4b304c700745714159877a049c2084155835223e49868aed15ca007470486cf02aa3344376826b116610ec0ac8ae31c16423c3018cd1219607140038aa315720d4423c8e0329be098c1be426b987e2fda131c46501b212c20acc1592619051e0a38b8682b3055447c815882d71b945de823b2979056600e845b0d9e2e1c4178bf702ea1c7c6038b1f24a221ac23d838d01ea22ec45c8159081e1bb441d92071982178c3564155882600740aa8ae902d653fc38e8761044208640e38afd19262c2a0e3ccd1219620fc7a181c5038d098655d8ac719862af20aac15511f21b3a121cb0b00222c0a0aacae929fe0074574845b11661ffc3b0821311f20e34872815924724b8c22d88b3003a090c0aa872b0b7a18042ed8bc4848743d49f78baa82b305642d2421784263bea0ebc0d1021205020bec3550ca1054e2ca8722827b408c08640fd832e0dea079c0bf0e9e223c05f80f30e9a124c24a812d242a1972059c7510b161fd2011c2630f59007600e86df004640b4447865f220618bc0598b4313c6049c265801701da09ac4c3832b01fa3c7c1b392650462084207ec01d0046223c05981270dbe197c3178b430996440c4f18017205a03b413589871d3e075c07e8c51080a2c346ef40b3804640b436f865f0c5e0074881888f027a45cc0598f1f167a1cac62e86ed010e1c147f6888f0e8609c45e4841107820ef432787de8167008c816801d0cbe440c8b9813d0dbe18bc44780b3247613cc00b817d0dda223c07e8cd7025a01e40a9933c82fb40e432941538a5e24143a78243198103f65e694330cad02ce00e8023205a197c88191730dbe18bc4478b3d0e561bb481d91172679008e09e801d004602cc36f86730c5e13cc73b80fd01ee03b43498153222e156c5ad8753059a4b6469d821082a7008c36f8673003a04f4059841c81fb007407e88f9222e193207ece77027a3db400e86df02fa1aac88b943281671b7c339862f09e613f473b8f1f239a22cc07e82fd01ee03b413a831d10aa02cc13f8307060617f438086a90e5613440aa81530aea25f41fe40fd8c5e13f41a58f6d0639008e011801d0dbe03f433b95130eaa244431780ed01ee1dc43ba87690cc6394410882fb116503f610b80fd0046007436f88f911b2208c7b3874510761fd43fb8ff305f61db44e3933d116a073a07ec01d004609843a286df042e03f45e58593027a242c7b38823072e4cf437686ab0342524403f842f05f609f43fb883b10c622e41868ae115d607141508ae484c3008c00e8e0b2619085e01186df042e19dc2054217803a008c70586df027a085c14d88231ece11748e6845f0a0639441308636842f1b7c1538f6711660b740a3c17517ed008e01186770dbe04f43aa862f01ee3f1c0a38b1911f22d6c2ad8d8f08de0bec10b41478dbe008c33b862f1f8e1d5400e814704ea0a6c4578cb708d50a6e88988d884eb2c345e541478dbe008c33b862f003a3f1c3aa849900621bb43818701002e124c05991cd116213dc076826b130e22342368fec816722cc78c8684804702cc5728023028e37e494c91170039051e36f813d028e0a6c6c7846f16b60bec10b8637246a09d214dc1ab0342082631b8fc70061051e36f80fd1f8e1b5416240fd963247fc35440b3827a008c0a38413003a1b7c88b8179041222cc21d91cd08be16740e7829b019e02cc66b80fd016a09843178fc70b760cc48b994330e550cc623d87d3013a06cc983870f078a0df443e8ae50de2348c606835d039624f44d042618dbe1ca4393871704c10a6e09e801d0046051c88b86df041222cc22f8637132e3f1c8708421039e11ec14d8f0d020e103214dcfc721c246dc02b8013085a4e8c3fd883b0e5a22043878d23292a0f0c2088b150536210a130c8b308be47347b6862b19ae4274a318587002e12540ec42098046007409e81470dbe20ac5ad8b79105208247b6816d0c6e464c7e384cb04c2011c3f482d50e4e1c5c2f74261a74641cc2184209a22e10cc23d81cf89462f7c58a4179993a2aa20a3c6df054e0cd42ad4023827a082447c86df027a1c5c1d682dc803b051c0118179003a1b7c7d98fb709e603b407b893b00fe19dc17e8b5b0ea6) (ReplayFast.packedGroup 6 0x4b946ba87c5042d0bee01b820f0e8a208c02282a705760b2441d88d8841f051c01b801d041e2b8c76d8aed15ca2b3430191af0022432c2b6893d1c162bac39b843f167609ae20d8ca8841f051c01b804515da2b94008820f1c16217212cc45b217d083e70586cf1fda1fc4376847b04d6299c0aa845d239a17fc27f85c50b1216145d5834f041e172a0e4c5ff09fe09620a3c1c91c8e00dc0a38745104601142338e4910761bb43fa87f705f6073c3db8efb172a13344ed809f0b2d0bee3a288230fee1fd436781550b1a0bec03f81a10d550b263a288231b5e1fdc37285cb05923d9a14dc351296e3a6c39d84a702261a2a0e4c14702d600dc32682a682d700dc3a28823057601143db94ef1df613fc8e6866914161df20a3c037008a00745718edb15da2b9455c86030022119c66886cf028e2a8c376826b06a2072421f8aea828f1b3c22d8147170e10cc9ff816b206907260aa82c929dd05ae4168c19034a00842cc86ac80c72a244568a6e806f011401b81c90cce18ec00e89c115c62ba4193839704522bac76f872f187a30dc031850f02d62b347b4933d1172313c37684810caa237411e812700ce0a6c538416b882605ac74788b9116e0cae0e2857c864f2ba400e8ae3006e072455c832716ae2b340b5860511723544575872f073a30da193c03707fa0722175c6ff0ca508a611482eb10b6021a18ec52f13750bae1148c051d7108a63a5852f0e320baa0b5c3bd105605aa0e4c1c9035108863a5888d0f7e09a447041c9844200dc00e81c913822b8c5748ae5159a180c6f784671ed2449c88b8aeb0e5e30ec32c836115cd07260e48ae883db07f412d41c99076088401b80450a8600745718ae5159a3b7c3018841108e21243a5912703960d8c4b481ed0d9e445c55c81c9001e11541e38629045107b65728ae30c061bc42518df91f1a148457384c303d9072657289c106b23a2c0e48ae684532d6c114807d26010b161b58330847b119420c82d1011e13a409f4221882600dc00e8ae315d22b941628d23047a08845758aa30e5e02bc9ae86031172449ca5b857c858b007457186031382104c76f8847109208f437884a3224e0e7c4fa42598b1a17120fdc1fb04b104f631e813c8443116c3678b870ab620ac0ba82c527fe2db43808016806f011400e803704410bae0438b5484432ba45718edb15da1c74566854321963da4240832680ef138450340378e3a0074022822105d60c74209803715da35f4574911315d62a8c03b8605038d0c9e4368b71184a13a45a8431d84c6514217cc73301c1098e297866716aa24143df8707010e3b3c93f944d259e04b419690cf08710886175801d0e3a104c11041c7a046217c0e3422184422c5c5898ed904c62aa2110cae315da2ba4551860319d2495c1aa8221038d00de01b8b0a85d73b6c5768ae9241a11ec2da4045808a06a215dc45b14ce10043be416b8d9e05ac1de86ff0d56312c2ca845d059e05ec00b810308620ccc9d8427190fe4e645da423d8e961b3c195831d0e061c046d78229002e117c0ba93fe840f17d42d88876808b01145708271040e08f47238e3f159a12047b48397003a4efc5708ae51d922bac217827d054108f60228ae104e21d14153823d1a462b9405f804515c209c4153801d15c608f445b86f5040e0714302882313822ae4241845905762bac12b82eb09ae187c31186b301b2299c55142eb8e8a208c00e8ae31eb61de4109842f0472003c7b98aa2857701145708271054e08f4691816f15c908f600e8ae3054e1814209820710920d2c57291270479081e3a28823003a22e445d883b1dbe1bb43fa87f726563d6c17c82070dca0cd425194e115c909c600e8ae31382228c57484e704e20aec7238acd1ed2120419388b707420ebc18b86050dea3b0c20c82eb0aa50ebe56684811ed2237488b841087433da42738603211e334c69189891d8610644a686c7011e1d02193d1171dbd0bce3018fbd1daa52e46f784b485772ba4138847b003a2b8c273841308160e5c8f186e507422a8c17988b705761bb40e2840d13ea2b9418c83bd186e18145758f01075d0bce1cb841308f60074571883b1dbe211c424874b13ea0bcc6d983270c0a0b545728f01010e0ebe1d78a70881709c400e8ae309ce270455c8483090a102c45b86ed081a107418b86050dea3b0c20c825d05d7023c43782eb1dc1107637688dd065610465048aea881b348c8a9832b15d5102e55c8485003a2b8c4e08edf116a1d2c1cf8d4f15c90e7e301839e84e322e41388ae507fb354476f4271803a2b8c27389c10fa6180c84784a329723b0c45c88bb224e3b7c42481cb0dda1064496832b011e09c4566434b8e8a208c41d88410fea36bc99586e51eb63d9c109834a847b0a9c3a2882308f61f4c41d8841108e072c70b87f5048236bc49e932b180e1b947ad87791ece08f48e687b90b3a02cc58a80b513410ef637286ff02d61aac2c683ad82ea01fa1d0c45b163a45342ad431d90b6216418e835f8e06005a1a5c43b14ce02fca708ac513ae3c2a19ac74510460524114826d0d550cc64bc887486571b3c3a5831d1b5e0b1218ec85b10b2005c0bd86ad0b1a1f9c8e743178c0a3ada183c4e71ada155c76185f50d8d0c0e1d081158df6045476a42fd831a1a72114cb5b04510bce6d782c50e061c0400b82d50926)) (q (ReplayFast.packedGroup 6 0x7455a8aad102633fc1e18575a22e2ac202fd02900be085c2ba405f90f6017a193d12713e9017e43c87350e66017c193459f803a2b7c2018aca8b370d4c1a887af268e18c22ccc447115115766808b6b057a0c6432c455ba28a21fc8148f530ab5049e09390831aad013e1eb8f5322323254780887f09b20d541ab817d08e60c14223804f11510fde2cc83f70e5e3d4c030855d2046180c5028af487ef2c544ec8afb0c06139c7a98d6d29721afc06c827111aa0fda2ccc01d26822c04a1b8b330e5e09c22bad1450abb40a47a98d2904ba192c43f855b86ae26749cc87628a773d0445d4539803a2cb45809437228a148600e8a9d254e26cc7608bb51dd625bc81785b105ea038228fd1270c2d116e37f865687171aa42ca8baa82d71bfc5aa40f381e638940b58a7f114229ca0b5ce2507ae22a4223844908b6006c09c931307160972079c01d13ca2cdc54183d701be05ac56f89eb0dfe03ca1c5c0df0716192c3118a230a41077600e8af0804b007408f915f26263d4c0128a9514f62c4c57c80df17fe180c8938d1509b20772012c01d22be3d4c08f93130a3e3444814805f004a087c12e9127181a4b1c20c452190fe3f141aa835713390076462801c82d71cc48a2816b1cf1147e803821f0c3512d66be8a4086db12d455841e58c0a325435c86b51f721d9c178836c81eb0fd40f280f502c9146e87a80348a2313ec136403f8e9600fc3df852f11161c2c28544f3957e2c5c75a8ad289e34e3c5dc44e98d66529217dc2fb157913463a283eb0b261baa266cafb15763ab456744c388b2184446e44bb85e615b20c2c18506534e3c4f941858e962d9486b818518c502960938329014a420c37944b587ae29fa259ca7507ae2a9a256c8bb08f634e224cc00916ad124e384845c877b4cec1a88d4b0dea0c5c0228605077911be865883f08f62ce45d1446d964e21045f1446b9d5a2112233cead222a3a2c1ac847d0bb900fe482888b1e0a00fc80a812b08bf1654358445d98961aac0bd801688b72ca457e808120d5115656b8ad119262b3a21cc595095a1352216c6a90d5601c49bf441d8bae1d7a08fd403023d104658493a117bd103622c8465094e0b4435a8ee485bf0ffc16f440b863228821fec3fd0c4507b605d81ed2229100627394b907fb27e406c88d4878720fc6958b7116a6432c6688ba319d207cc18a82e5083625b21dec87f08ca106422c85d713f21d6c7b943b796164e8486543af872e1bc489384a306ba11ec4fa8d3922610e8646a825c873f334451e8b52873b2a9c3018aa8838f20040e3434f8c0a2d2a13acf69216611f471b8b571d1627dc0e581130c7e09d21a5c351022a470c6a591450e6611644b384a71f1a044c876433582263d22197c32d065e390c3788b16865f20fc19741dd80962a4c0a181dd021612ca199c88b1136197c69e8b7a86632dc441f93d6865f3ad416d432d956e2b4c9a28f48823312c4483846502321f0a0a3c0451782051a161ce9b058621fa193c0e10e7a0dfa18fd0150f2e29e438f42fb96122a3c95e883d19c90b261f087a68577243471541699dca181430f84e1204627840b442b3a16627da0b4c60502d10a9e0758390828f051c42f8731228a192c43f8357133a188c1b8928c84c71cc4406826282d318840b48cdc84c708743b0425991260e720a3c80b028d085e01680290056441c4da420b932a26d20d7c2cf0ef905ae405885f1da6192c12e414790be0972022c6050d72509a01bcb0b0e622c1a00ec147006e007471f8147003a223c0228667006e53848898aeb116e2bb43768b971a0105665848aaf191629f200ec045006e051c00e815927a61d14411866704021edc297888b0cda216477d8ecf05d613fc2cb93ae82b300740a38037008a4c240aac6670f6e14bc3a18e94803b051c01b8045003a208c3a2816b05760b2429f8155017e433a0aac217054e05547b391e30dc905563a291cd08be13fc3ca86af063d00760d78037028e0554a70801d111e2bac5ef847b041609140ac83c284172dac576401d806e051c022866702aa538422d888f003a444c5758bdf116e11ec37688f1180e03fc43588830d06195a0d7c037028e01143338155034a53842a1801d04b206bc31d911313822b8c5768aeb154629c4302873717be3c0421f88b71d1e07143c583570976147a0d7d1b50926355a0d2c88f0dfe02fc427865682ab06940aa81470c7601142a1801d222627045718aed15722bac5518bdf0e6e0d44242843f21ce181c627851f0f15055602281470cce00dc33684ff239a05520d2c045028e199c01b845b02aa517422d801d0f8a0fe411c8b3f01fe301c21b93ff034a30644d18cb1002e0acc0e986550aba26fc81a878082ab1edc29787431116098c105832e828f06a40228037028e0bec0aa81af001e445c3a28823078a0c9ca6784f100f61b8c2ff84ff20ca1714467858b178e0eec4c98c52835f06a400781af003a0c9c5728e0922262b8c5768acd15d62a2c30187371e2633bc43f878b0df60d8428d815182a21e32193c7c5176106be1e287b70e8606bc73794cf226a13c403d83b6842f1d1441187c51b6a19a2107d09312f105560a38037008a083c17d81550c9a1d1441187b7111a53bc77d84ff09ea4ebc1c3859682ab0bec01b820f104601143678155039210ec79e8aa3159a) (q (ReplayFast.packedGroup 6 0x2c4ca6e8d3c880310040ee4409913614bc7304401803a009415d8b370e9609043df801f1506289c5658b5d07fb354458d43778c2221fa15dc01d19a2004437687d48483150c12f80250c2a44c415d82c3152a2ba456b89d51fa24ee4747854306ee090445386bb05a225dc2fb886d03964cec37b8ac3117608a40e08f49162509063a589d50ffe2064006825d05a225dc2fb8e81083206cc99d8bbf002e2b0c89c82410b0e4bf21bbc01d13aa2ca49668edd19a2432c02981471a150b0e7e893b91d1e204c6868fd90d760c8c1688305127225dc4ae85f71b4e3b8c43b821f0a510aee00e8b2d04be2a747f78b37254e44c401286730c2a0b0ca428ec1206221e443d84d70a2a033c0cb86390d664644171844d06ee25142d082ba858700744f28543102a205c28982c310f621f41a884eb0ec62b2c25e822914a61a621fbcb8b079706f479043bd914e3f6481488a915164204522439f8b2a1ff20b0d127181a51e2091c237001a2efc381845c80a7007459693b9114e204423c933b0d7651e437a8851116d007e01283ff1472267c029801f2a02048c0b08016870722947154377803a065c4f28323129602ec22642c3803a279418082c283b304ac0ec43018332066c1c142c38cf61b2212fc01d0f06009430a8ab5136a2ab412f8a9f058609f417c8d0d102609c445442f99a1a204c454819b1d1e1aec17c8d0d0d76352c40982f105da336c3b0886f10f221ec39990b30356116449e85d717a615fc86c83a3074e22d473e42f985a2239c492835908fa445483f8a3f04b50b0e12f8a9f155a009430a801d156a34345428813115226d411e82719a96066c40981e710f61cc439a90b30356243c4968947129a1b0c03482c1089611f40dd8e8a82d3012c0b4425f803a2ab455a8d0d0d66097c138839f0ae90a3600e8ab5102622a400e840315423da455a844304fa066c40989b503ce28043968877144e057c5524271803a26d455a80a31542100c551425f803a009430a8ab5136a2ab4542823d1a1a204c45481e7222e083211ecd0d102622a40cd8e8f01461aec473822385e20cf43b288770526152c4ad41e783361d848b782f10a4905a61688305122e240482a80e6804b007401287a902d2079c01281a883cf0094079c007080e03cc2bd41ab88ca072c6128ee281e700742f693bd01e61eba0b4c01d004a101c2f685810af630b485c8813114e3d4c67f855b14460ff2079c01d0bda100c88b8c2916ea18d205cc6050585009600e8025231200740128b0f160e2a9c3c180b907aa0f2c06191f4817300745878aa715c6204c4e48d0d0186254c81488a915a211241518a8f20be420483492c70a4a0b4412e887910f61ccc46a8e8f08ca25ac052c5150afe017e05c86f70d3d0096012805f15d1022600e93c080bf009404480a5001e017a052c01d004a2bc2044caa3004b00742d88025011202944ea8b2d15f22c9c4208cef1ea6030c7e890b911720c14035832306720b440e288e31316255448c90550116121c362875928f2095c2aa8517009a0f2c0eb408b917207140458fdd063221d43c687910a320a344ac40a5803a022401285b107ee03cc0f38bf107ae049c0824089803a00942d88543014a03cc4ea8b2d164e030c7a98fd1217221045ef82d1116e07144a78147090e1b143ac947910e61e4443a8f2304a202220a3c08b1fba0b12052c01d004a16c40038bf107ae041434081eb014a17e44cf8053191e22f408380cf0c06496c311850f09ae15bc2fe85ff002e0c0403f81ab14a103ce02f801d00c23afc59980af1172529c45b872f27fa28cc0e285d3047a096476989f4804b00740798b2d028e16c457c8f531fa2275485c82d1122e41540618ad7004a18ec0b48ac31a964ceca3c81cb0be63a3c45b887510da1bfc04487ff1c4a1ed412f8a7a82d3100c9a38a950f6a29ea012c01d165a3d4c7e889d521720b440618ad71626180c893851f0396352c7ee8d23158649ec437840316521ffc0de83b9004903ce00e81470b6205a40f38bf10806088c2e883ed01e5088e13880c32296503c1114271803a2c04a1b934106ee52e41389023102a205c17c4169828e16c41de816900be085e00e888b16fa0aaa0b4c01d042e017c5809437268205a47618271081201a420043bd872e0ef402f801d228a0aac58094370ba214821dec01d042e017c58094370a724d0458d859f0c4609c48d791271ed203646714147803a16c418b8147165a0ef45618f53003a2cb44ea8fd12172352c99d82d110e651e40e58b13116e1bd40b543bd803a2cb44ea854301863d4c7e88ad708062a541a58b1302d608a4966889e8697180c8d7820f1d02147a18bc01d000e2fc44468403144e09a43a7874d168a14ca0a3c5b1069605ac0a3805f02d300745e08045062e181456583bd1d1e11e499d83511c6e05a420c887f144627e20a3c01d02d608a4966889f028e2cda1a5c5430f0616f402f801d18d22c6c56591af069516f602f801d26820f0c88b8b368b630074a408ab5136a2ab440985b1154a139c68686bf0d8246fc649906b1dc222a439a873305e21ef4168825d11ce09f43ed89231ed2067405c80b705822aa476a90ed0d8a236a2d8c01d0a862ab455a8813136a343435b86bf0d8233fc2d88a9f02d62aa42dacd4b115204548d7851f08320bb44ba905c8b63) (ReplayFast.packedGroup 6 0x132600e90c8895b007498f448f803a49aa1fec01d25750f2600e8e0e877b00744f24171803a05c21d0c01d166d0dde00e8aca860300742f642c3803a2ad2145c01d15050a2600e8b0e84bf0074599424b803a2c02123c01d1635090600e8838844700745964219803a20c20dac01d1539056e00e8ade821f207c087405f80be2ab400f802502b62ba20b0c7530edd056e00e8b2710822cb445b86ed000a2ca45ef847b01862b5c0ad8b132a3604f20adc01d164e21045ef8b2d116e07143768005165211ec0618ad71fa2197c09e852927723a3ca3c8d4b063252343c8888f172d04f636580a508ba163416a9454814b1b2c354405f803a007c012861500be0294a408061027a1cbc81488131a1a4aa460788a922de08640cd8af7148904f600e861500c2254c0618fa7205209f459788131a1a4c2c454819b027a14940f38a010b3a1cb47718877107627a470789330b2a164c46a81331c2e02d209ec01d1a1a204c454819b2616030c7d3902900c209f430a8e8f058614a4200832305a22c5449c89e910de072c0d986f7267626dca4693cf14b9048e091802f888a00ba091ca2f0e5e313c83b89f10aa6028205dc65f111e296c12340a5803a007c55a8025003a2ccc3978a33189e279405d863b0cbe3afc61e8bdf116e143c0e286ed0ca6116405288dc81770074599872f1466279458d8ebf187a2f7c45b81c5027902964478acb06a237c41bb405f804a185400f805f01761f4c0918061203a40a454b88131a1a087c84083010a4a097474780a50585048e00e801f290103f643e8361224e19641b184651bf225cc26484b08177017c00f80250c2a02ec7128d7d20d226c44a98a988177389400f8aaf15622a147c780af116e0a2c127824b027e27ec4548b9d1172105c4b6405f803a007c599872f153a2ad45198c4f01763afc5ef8ce5036a22da029c35101fa313200fc16113aa056c01280530d96017c13e801f04be18540618fd115ae2e2c1e587ff114e22a457484490806280456185c910da048c43b4161803a014c0ad874b00be09f400f825f004a18544098d0d171e3f4445481e708922914500859d0b5a3b8c43b876510762124423833713d2084c70789330b2a164c20c88d503664cec05a8017271a3ce49a6848f29c9056e012861504be014c00f805f02b6275476e801d259a229c43685a91fa22914970415b803a4b3413e8d0d01862e3c7e892e103ce29144a9887b0b522bb4771887702b6048e424884713d242cc3ce405f803e0094029825f0c2a1b2c02f801d0e963f44898812313aa2b5c5c58bbf07961ffc45388a915d229142ce8160824700743a58fd12262204c6868fd9077a22a4522859d0b5242044368a891076048c0b0ce0f1072164c09992ca80bf00747e880250c2a4b349708139171e11245228a010b5a21b48e58edc803f014c12f802500be007c2a18223211e0582111c01d0d962c6c532828882c30074578801d0c76150c13e86cb165a03444f2878302c22b2c1a88d4b216609d4046846508322b7c49488df02461ffc6a08a470222044c02685d70ec2086466384b082c31b2c068826902c212b437686a90fce3fcc4e34161837a16ca068c01d165a2cdc945872516a6334486583150b9e33e40e28b84803f007402f802500a61854580816b1636423c0688af1003a00943a587bf02d619cc3658a27003e4df4864847b02464b2c1e440d1803a2cb459b928b17522d4a02fc01d004a014c3658b2d13ca097c30a8a9d254e4c7c7f78b8b166e0f2c3ff94851d8240c402f887910f6299433b86730a2a30345418b01032e034427282230741017e00e8a9d165a0094a428ec110f6135c666851480a7097c12083fd27723f44294805f15f2014c0b08d5116251556464887480bf017c13e83fd0a52097c7e893b901863a3c012861510260b0c7ec88a912a61004168843b126a27a4437883b039606cc99d86f7117611ec2aa8acd15da2b9455c8e1711361a1416a8a5c8aab056c6a8853995a6100c55f415b95b6100c563405f87fa090412f8025080a017c120840507fa14a412f8fd127723a3c01289d5152a2be4029874b04ba0584589889b0cbe39840ad8ac30b920934859841882c3182c378835d02c114a640c8e1080a700744ea8b29259a3b74970805319a2432c40284eba4f61bdc26dcfdd1111017e7e893b901863a3c30a88131a1a0b0c7ec86bb12a60b4412e893500be1d2c20080a513d22a44437889b0cbe39840e5815b26762a1a052c96b1fb2087c83492c712de21e443d88d5014a1062200c6f11f7a100202fd3b91fb209744b58a992396087c83484db258e21e443d88d50afe51ec02f851487fb0074578801d04822c041e184eb165a3a3c12f852107f904ae4458ecf1122021c00b865702560b5c9394521803a279437884a31f7a3d2423d8401020e104c5cc90c8878700745968b3716a6334434a83c289d700741208b01165a3a3c12f8025080a44c454e92a7263e3fbc4b78b3715e200743a589e508022c6c532889b1d9e3984099815b1596275c21d8433086237840bb82d52429056e445874b22062efc0ad44018c161bc469184a3204626a41ae8f490396169c4fa424184be009430a854308020b0c57480250c2a097c2a18401058609043df8673003e29ec275874b144e2b0c2048b5d162513ae5948edd1a46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14fe4dc829b01710a76002827d1fa20ffc33585ab0bb62b1c4ee872711de42e43ea408180b6104c02f8397268e020453e829d09d22c2405d8e3f152e444c59788b70d6a3a3c37b886f0fe20cec4fa44e98c0a1dc214ed34714fa276444781a51612037c2748f5305362a5c48b90550f6a050457d81070cce116a040c05b268e017c1cb84130eae3f44040829d277214a44208bdf1e4622dc37b89f504a60c643c6887b0e722f3c12e892b049e1e54534429d80b602049a3805f034a0a7225cc6ff0d5605d4249855f183a1a1214ed347072e18ec209884117be22dc05c829d26260a6a14ec4131c7e0ea214dcfd121723d4c16840b9838a253c4c2829d090d02067e8888f268e122402f93df190602ec23a84b9048a0a8c5b590b91ea64c4c182817d017213a4185808080b7017c02d89b5155e17945508f0b17be028c45b847b090211fc14d8aa90df22cec1748aa70d963534552851918be28ec3c8873b020e27f4122940507750a6e02f805b155e00145588745017e179202dc53f00b6030c5e88ad915122b4c14d8ab71082176214dc3970de5016e29f805f00b61f443e985291b02030c74d88331fa22f445698ab70dde0c143058acf0536020c36f47d3872e14fc379405b84fa14fc3e987d11b02016c37988331fa22f4478990b30faa21046a58a4f06d51f4e1cb87d10de7030c7e88bd115a6423c4208bdf116e1bec4fa8fdd06321e343c8887b0a3220cc162453f8a7e030c7e88bd115b22a2437993b90a520b443e98d81156e09449b78a4703823c8c12684648fa714a4168894f072e093e4208bdf116e1bdc243806f049e051c7d885490f211bce0618ad9151218ec02f884117be22dc0e286f31b022adc128824d16e51bce4478c5d0de514fe13e853f0fa61f446c085291066030c7e88bd1156e1f564208d4b0aa91f4e29f87d10a524ee45e88fd105a224d4061827d00be1d5c4208bdf13d222dc23d887500c64f7c3ac84b904a61e5229fc27d0c7614fc3e8805b9b0220cc0618fd117a22adc6a593d52676210446e805b0aa914fe29f87d181862b6229fc6ff00be00145ef8be708f61d149ef85950d521ac45cd86d11c5a14fc50747cf97161f3660e80168f3b104c18693f513ea31ba0d2c65f0d9635340d2879c8f8719dc0f587a985fe0bda3d3c67703d61b2c17f8dd905ee10f45c844e987ce122406684750e8e163c52b853109d21352041c67301051e7632f86e98d961ba22d5c3ff03d616ac4138ef11736114c07447998df6120445d45db8dfe07ac365836717161cac354899b0bb6005a3cac323060a248411294f3094d02e635b8ee5017112fe25f857e8aab0b4447685548bcb2abc54f8ead154114ae28c8d5c875b0eb497e43d3a8060f4c2bd44a18e8e2c6435587970bca4e3c66c400f800e2fc4250800e8a4f149c295938f27bd030659789dd162e2b1c57e80c115311e062938bdc8eef0d3c1238aa914ee2c0c3b8c6b719291db625182468dbf1b7c553476981862b4a3b1cab701862a7a3adc4c90bd9005624a80148eab037c311911f19cd1d2686f83008e6b3f1445f472788260a8c1d4472595b22b4c0368ace8e472234900471f8d561aa40ba891c8e3b2a846c08a9f08fa41fc44c4719a67611e44fb44bd89fe13d48e992fd029a05d46ea810286ab180c39b843f17fe325c3ee835506ae16b425e88fc8e271cdc2bcc8a70fba1acc2bc43a9951e0ea4585470f8d9a1c362688b9a8e172bf488d8a7e8de7030c56c8a8907522b6a2bac25f0496091c2ba8c6107411ba637f842c8d0b474c03f82c70d091b9e1d48a688dbf0a240618ad08dab13e426a46cf8dae01fa195c6d70da601fa15ec2bd1bce0cac5b54599800226b210fc47b0945007600e805f035102ee05d848908ea14c49ef416d886a3db4827401d80be15ec2038301185a009430a801d0dbd05362448430803b017c36a85c30af6101c1808c2d004a156c40985990d9e1b944548449029a18c400e86bb0dcd0536180840710261ba4614821f115210ec3a58c2d0912489c21882cf029a02a47aa84cf0de616741e4807f02da2efa379c81311521124305859904ba1bcc43f902711a91bce409887b0ec11ba618084071026166461684030c62007435d86bd0dcf0b446918d9b03951b963a586cb171630745df801702664902367c05f0602101c367857a8dc71b2c2d9cc1d0b651b5602f857b080e0c0461680250c2a1b5436fc9530c691b5602f8d510ab51b3e9de87ae8d93211c52746c584ce216c24582d521111ae64298d7b083111d644790bd14b651aa00ec01d08e91ad600e8bd88d3f0074463469b803a4d4a299c01d0a651a6600e8aee8d2b007498d468b803a3e9a155c01d05551a1e00e947e8d0700743e8467d803a2992284c01d0a1119ee00e8e828cdb00743924669803a46a20cec01d0339198e00e8ebe812300740484105803a041232ac01d1581194600e8a1a8c9f0074807464d803a4da2325c01d13d518fe00e94368c7b00749a04629803a4e9a30dc01d261d181e00e94968c03007476345f3803a532a2f7c01d294d17b600e937c8bd7007455545e3803a22f22eec01d2525175e00e946c8b9f0074a3a45cb803a52322e4c01d290116f600e927c8b630074a2745a7803a46222d0c01d281915d600e92f68ab700743d44515803a4a2a272c01d2599) (ReplayFast.packedGroup 6 0x60407640478cee07ac36581790f9e30748a0909d13362204023834482f318544ec8953165d020602d87d1155d016e02d802b0b920014558808104ae2aa4785800719de05e437d86f901c222e212bce3f000d020602d85c9000a2ac40158aa101022aa412b811f03d60bf40bc86770b921d1436582a1183a2a94217945f1b622a0217ecaa9136a093c55342a18d963d3a12bcaa9136a001c1cb827d01162a9478b80830966093e789839b19dd022e06588570541020602d89b5014618ec02d85c9000a2ac43a28f0b0056001c0be811f19de22e442b847b09024f7c46e85950b8e3d0c3ff930680c7223c333852705d5016e015800700c6016c1eb8bf1000a0204127808b2a3629da045c3971e2e546c9dc8fd1000a273458b8af5203a210420988b711723c8c37b89f51fba298c1b587ff04ba17a44c1808b1f220a8a127c02b17e20f5c02d8063000a02044208d230bc50206015800709124d1c23a80bb27be04141b685310b2212cc3a384d50c0a2692031c05b00560f5c1ea80070102018c1274253a7ce27a443a424f97e2030c2998f170e49018e0618062831b1b2c3e78c1d0e2a1a1202dc02b000e016c1eb8bf1072e0f14002901d031a093c42085db1171093e0c68489004a29ec2f18b290d9604f40f587cf0dda266c54083ad0e2a2be20c6c489268e29fc0ac810482fb1bfc4f3405b8056001c420805b01021da467786fb0df22fc41cb80c30a663c5c45c8acf0a5627d2040c0c325e5016e00386ff13ce14ca015c02b136a2abc785800517be22dc0e2805b02f214a47478081153e13746f8846508b2184449e8f3f00160b4467286bd0e7222ac2bf82fc8017137420c89751266119449e84591be2184429480050faa27a435e8875115617dc0c682570d3a002c2bf4081800a2ac471f805e80b700ac5578bdf1e1622dc0e28005156226d402d805f01021be459d80e1153e13746f8846508b212c401c860f02261a3a070c74508f6104c1cb879d13ea298c3ff80e081032f7c45b81c508f60014558805f155202045428159153e13745d3415989722e6c3668d0909a102065ef847b000a2ac445b86ed155204f455390b9038a26d402f827d0b5629ac0408a9f09ba23746128c4f27ce21e47e2855481030c2c23a402b82b202040158b150de222dc015808102b2016c20985e5108e212458a860b072e0c9c0e74159810200ac58a805f02b22b1421e8351106605f454b8a4d049a423c6cd8ea3049e3174889417d80be00ac0ac8ac506a220cc0408b1500b605f445b86fb0df2352c1278fd11d45093e02f88191f022c243658d4d0e822bea0bec351162a444c2d58a7d170211ec06041598056016c0408b150826017c1cb8489018222dc84788b90df627d4188830d10de49ec3ff8b2f0e8a03861859307002e16340bd92fc818320ec88993f50e8a36cc3e782cf173500ae040805b0826017c3ab80e1018100a6014802b189a26e20a8c46506760b12070d3b90a523f44002884117be546c74788b7038a2734168825d06460c144a78465121a25ac4908d4b14c6094c18c824f0c221e34112887b0e720dec1bf857f070503060be808100b6104c02f8757000a21045ef88b708f61bb40a8839706a22f3c06080e10bb21bcc58140c18d9604f46a680c082a3210400284130eae0564070815106af38244e64151908222dc0e287191ea620cc581887b06ae3c4c59d81508e33210445b81c51fa2121c14d82d1160620647898a6313e9121e42088b7038a253c05c848706324eec0a340e19fa22a3c4d88a911ea642e459d80e082b3210445b81c50dda11ec3d386cb02b204f46a689dd162e2bf453f93171e262cec5b38a3a82fb020402d871900bd03861918305124205f48e1873b01c208941bf471984fa3f444208bdf0bb60d4426e88ef179e155440c90b9114e1ad6500886c8bb7210445b81c5000a09f47e884130eae05641518c69053624d44a78985017227a424386f90116360c1624159908222dc0e286ed08f61b2c09e8d4d162e2bf498b83190541020604081590bb6179656283510a523a3c4198fd11a964cec75145db80b6056404084130bb64ee47e8852910823a3c45b86f70bca0d4426e8bcf110917964dc8a8705a2253c12745db80be09f49dc8fd10a52104c3ab800510822f7c74788b70dda1bdc2f289b9158e27d42ed82d114c601bc0a381eb0cd626143ff85f101161cac2f49191054517967e885e48bb726e453689f504a60c643ca87390f190a7632f81eb07fe37f41b34159810218ec02d805f0dfe0a744ec8ac506a2056454b8a4d049a23bc99d89f708f6176c3a2813d161242e414d8ea3039623242e3886d0ffe4c1c2c691d3086202a421943eb88a20fac6f08baa8bb72cbc7f686b5025d0566040829d158a0d444ec863b00be09f42ed81a502b22c2422484470e32121424186efa1720a6c36fc1cb0aa9176e13e8081053a2b144ec805b00be0ffc33585ab0bb6444c5978b090d6a3d4c618429d80b6020402f829d0c76104c002884117be22dc23d86f30dde1b7c0d246f397be210445b81c51fa242e47a9853f06a2120c5e788dd0c1a1f52377c1c526962af4738848311b91b7e33586ff027a1b2c1b38be91bb208c43969296853b016c040805f04fa3f4431d841310822f7c45b829d034a0a8c85c8f530a7e17961a88bcf0fa9)) (q (ReplayFast.packedGroup 6 0x8043378e07177e0b5c8e980a6825729ac4da800f003e028c2948aa102560794151412b801e05543dc87430cbe226c17f812b28be4d9c359816c81bb00ac0358159001e007c06e80e1111626e45368a8709d22af429492550cbe2aec7e893b900960b4448b905518f605140678107209e1c4432b40dd801e038406e416d801e197c44d813311163cd40b69277002d03861a888331fa200a40c940dd803e1ee44dc8a6d09d22af432f889b0a521d8c0958e55158e22a441f8cd109d6432a015c06b02b2003c0b580e1041600ac54f8aa514d62a9c6a590b901ba2a14025811903020a8416886c1058f1eec45542a190360cf445482f11cb5046677f8a4281bb003c00f806b01c218ec015815914d61c7455390b9153e352c105874304fa046445b88b90182071423d81890d82037446e93671156189c2e381a70d8a3bc421d84d7002e10e46834119801e222c41d8f0928ae08dc2498827173503066a58f3f0aa900ae007806b01c205ac0ac863b1fa2030c105800f003e0574060933b1a9623bc150829b0056245c0e5846520aa22dc4648f4310ea1ffc40182c705c2046453f870f07ed0b86539889d195e3ee2163ca6f02322b3a150ca75151e2bcc13cc04b03020b44112c8190bea229c2d68ec48303072c2328cbd116d030655e829b01810576105827d0186026c151829b1ea6030499d8d4b005503067a9891720aa26140618a6d01be0504086853f0386305c37e409b956e2b4499d8d4b11de00aa035c00f003e057403589b50a52028c550809b154e181435b889f21c6137c45f406b82ba0564035409b9136026c09980c080d7003c00f8181044a44c42948e8f1fa24ee4014806b0327352c99d804480d74ee40148fd10672244c0358973157a181435b90e30c42187c64d8192844b089415082a30d6e18147478625053609e2150c2570d6e3d4c2948e8f1156110422389bd05a209e66a5933b08c9095e4e4825381462b42112ca2d07fe19ac55e86050d6e188464d88a7019e2b1c3ff8471177e230a0c0c66b001e007c445889b06ce12bc171830d0302026c8988ab71b0226f441990b3008906061a183ff0f72099ca4f415d801e007c445866b05d614d422d82e111162e4204dc66b03d6222c92a889b06ce0bfc02c8133095e01e4163809b086a1abc0c092cf02b9079630290e30e6a227a0ebc9b51e124d9c3008f9f0d7a239a0e3c35d116e22ec4238f4105d227d20e0c6f70a75064e715836f097d063622888f682b3003c705801e8233037c2a387b4821b245c82a88b7117605040e081ca81c31bfc3658333209d03662628ef280bf091c3c1854324aa0a2434d8f8d296d016e007860b075d01167478529110900ae7e886ee801f016c0158045036a097c161800f05160f5c02f83bd0cc622dc45c81c5021a0ddc07082472a36423c06c410d87ae0d441288dd71ce2141c52340e18056097c161800f05160f5c33188b700b6104c02f839701c23c8c15e8e3f0741038633188b908f6071412f8159031a036202dc02b095a0116015800f05160114123805b04be0b0c1eb805f077a198c5ef88b72a36423c0e280d906ee044423c8df11b7a1e1c08640d98826097c1cb80e1057a0e82022c05b04fa00ac12f82c3001e0a2c1eb805f077a18ec33188b711721bb40e2804506ee0d4423c8df101b206947918e9b08ca1064258891503ae3fc40c9905481b30ddc45c82c305160f5c45b81c500be1d5c1de82890ca21d9c0f282f111ba0894612891f126e094a022c8b908f6104c1cb83e708ea02ec44783bf1906171c1448107048a27d45188791008a01bc2a4824a80b700ac161800f05160f5c12f815b194e09f402f87570cc622dc45c8b5710ae0714264805b048e423c0458419049624cc4ba808304a60a2423485f680b722e40e286ed04fa223c022824b00b610640468915126624a482a82530fca3a3202dc3bd184a3d0c2e9884d0a9a4f9c2d78820808b223c33385270ca5003e022841300560b0c0078bf100be06d412f83bd0cc622dc45c86ed038a016c12386f1211e176415e80d906ed016e335934706ee094413c8a46808b00ac256800f801e016c015825f05860ef43318045048e04641bb8bdf116e0d440e284830df21bc422c85ab167637c425383a10c1e10fa08cc02b008a091c007805b04be3c5c1258e0d0196546c5ef908f01b303841d040458056198c007805b0276097c16183bd0c76049c003837717be22dc1a8847b038a120c6f880c10512071c74d8e8f008a046420680d91ee60bc41be41c78b5623740c6c5d30c51030633582ff0539003e015825f0586009402f8223001e091c33180c122a6092a060c02b004a0b0c02f800f048e016c00386630102088c12f8a390826071c1d0951b0319016e015815b0182016c123825f01da05e62648bde81db09f41cb8f170116092a060c02b00b6091c12f82230e5e0b0c1a9866310fe020672285ee80b700ac12f8127008f3ab41bb402b80b600ac0038aaf17e20f5c53e8127162a0e5c0238f1715f6030c8478ad909120204378860b09460d74193408193b216ac0608b2f1fda1fc493d880517d61bec26d404780b600ac0038aaf17e20f5c53e8127162a27641e28025164e204c0408413008e03b457d908f080103b624486770c2a07ac55789d9191e28e42fc895311522cbc21d8de1244e) (ReplayFast.packedGroup 6 0x29dc55f8a9116060d4499d8d4b11de064c14d80df1f7242e43db8465021a15843aa87ff1e8502e67e893132262003c00f8757072e02e406d85a5009e017403784491b0620cc47988ab14ea0dc40ae406fa62603dc53a86031f02147c893825d10920d747ee806f117224bc376927b0be20c643ff8a7f05220f2c2a581e32826334a07bd08f0096089407b82d102a9017602e8af2809f29a45468a8f200e013c5ff8f811ea621ec2608ce703ee1e5206dcfd126261d0c3db84bd034e150c06d8181028d069e22488f3124e22a20a3d08f0696069c4248146834f12241cb89f508ca432c45c82d1161620ec2ce823725960eb20c0c1b30df633c439140dba11e2a3c8038f530a3e083c03740b9a62644c453b8b030536037c7a98917021a415405c81411172070c0e5409ba63a026c06d416d805200e4007801f0056495498980db1c161b947e88193211e05b40c0933b1a9623bc23282d11032229c2d4886d21f208946c3418183022aea0b6c16d150d064e7e8931314ee2afc57a8a9106a2422c6a588ef04f1036e9899131263a2a245378acf1fa2423c02580f7044a0554168844901b622ac0aec195152505560e5846511723f7420540f78df614ea014c039001e007c3a1802b005205544da8aa90c161bc445b80a310763c2455094390cb62a9c07b8dd9153e1acc4c04155805200ac0aa80e181c226e40c94155807200a40f5802b001e22341f480f71fa2055461a82f71b1210ec8e990e31152090c3ff8ab282ab4ee4898931d137a1bc41ae820081ef0fa40f5800f003e495433b805902c6041c3d48f49263900a60f58039001e007c0158029136a2aa4542908f016e2a7c6a58d9b083203dc1ce8aa71b060ec428f8aa105c6206c7cf8b9b115220ec784843b03ad03de014802b155200e4847800f003e02dc54f8d9b1a961194496890f0e8619dc36586331bb203dc0f78e5105c608c40aa8573252d055654f8d81154211f475a87211d1502de84789b5001e0144550879905d20304553402983d600e4007801f005644c405b815d1fa200a40aa83512676352c47781e5034e080698e93572562147a0f2c15511de352c99d80291fa2016489881eb001e007c3a186770d9618cc3178dd9019e03dc26b8503189a01fc10981e517164a5c2548c9883cb4c745448acf211e119416888190bea2f0c43b415580523f44898800f003e1d0c55f8abb156e2a1c0c08c15157a4464893829b1ea6147c0e5825d1fba22e4497815508f61ffc18583cb068a05ec03e8a3482bb02dc0f58039001e007c015854324aa3f44014811706a24cec6a5815d034f069c8478465053620cc168859d1032474c45386b30b5221b441d856703af08dc0748ef0834f352c99d800f003e1d0c58189f7053611ec0e588c908ca22dc43685c70dda1ffc34c8345270201f42ca83ea82bb026c98e4117957e2a1c02e8abc816f00e4898813b001e007c015839700a24c7454489bd1fa2026c56780c126ae4ac414d8f53224e241c0e5851f11723f7403783190522152c2a486230c9202dc08b40c1911a1b2c5c88dd8813744c45448fd1137a007c2a1925526ae01767a9834a80a30fa444681eb186a0ee417b91c923a609bc3668a57178d00e6015809b00ba26d45548a6b211e00e425186f10146191c5ae83f080732aa4535908f136a003c00f87b904fa1d0c3c18f75153e352c6cd8111255a023422c8363154224a44b98051154a3ff401c8b81074e11ec122825b1bfe07f40fc88b7238632a43768aa7027a2ac2028cd4b211e366c20c891511be04442a1925500a22a9c0a28d8320a9017604d800f003e00ac02e81a7072e09a424f811b020e030c7a4853880bb003c00f87b904fa3dd402e820b0182075c6a5816d0dca0574151829b10e505b66a5933b1fa2082c47781e502da20642fa886d0d9221da0b6c2d102d907966a58afd21f2200c64d85650aa9075e007827d003e1ee47ba805d01823f441058abf157629b40c082a3182a0a6c85c8f53192e147c0b686b3061a1f3a0c0c6150dca395456388a7115220fc4028a4481833f44061820b003e1d0c6c0876314de2b4c9a2907f216635cc84788f5148e0234232824512720b446ff89e906d50176007801f1eea09f42a1925504163f4406082a3053642e47a9891700ba4154a338a6d030229da060c0c30ec62b449a292b10501026e007801f005607ac16f80dd013626d45548a9f211e352c6cd836312e6030429480a30022128c19a89a08183026c007802b003e07ac16f80dd153e2a945548d4b211e366c1a4891308b22f4c4da827d0256119c1ce8aa7154244646c185ab1e12030204dc00f0056007c0f582df01ba026c0d3c20b032506760d38dd92322209c598419381c214a455f860b1fa24ee416d912705a2072a04dc00f003e07ac16f80dd04fa04ac061820b01360a8c7e8829b1ea616ac85c816c8303352c439416d926a27a40aa933b1a961b7a0aace5504f62b1a095c3ff0f721b2c6ec82b1068e3e4206ec7b90e862234201826914aa127c5a090f31c460d042658bbf002e19ec2478a508057003c01583c5000e029c5f8811f268e03640ce8aa0814f003c262806b804a226c278402b801e007c0ac806b005603744da8a9f14d604ac02a8a85014614a455081d71a96029c552804b0542046402286bd058d029e44586670f6e))) (q (q (ReplayFast.packedGroup 6 0x1ac205bc7b911161d0c2b48535149605ec0818017045a1dba02fc01d003e009406e805f07961c345c5405f81ba474c4138ef1173602da00fc00f0852017c2e1951b001e15ec00f805f00ce1ebc2e184290ab603542f0804f0b86178428c8841005630a406e80c10c6209443c840dd8d9a0372015c5c319de1bb42d5802b0b4a2e6c06e83ad00fe18c40f48273240903763a288250b1a0c2c19f40d5801e15ec00f858100be019c2e1842901aa18d406e908f0579037621485c30c062f9206dc00f0c6a0c0444a85430b02170c21488410eae15ec3188f1706aa133a06ac543001e15ec00f858100be019c3d785c3085221042ad8c2d060202e461480a1018218c41a882511ea60e8c2428f9f0536423c0a840c1a3a60eb4167814c81431b3405040b980562e6c05091d300fe02de0ba93ff0f9d028641281c880cf030c180405f801e007c2c084290ab615ec012805f1852019c0508581060218c49a384e9099d019e007884106021bfc03380a78dfe1d1404d807d0dd6209c2ca859302660faa050cc2d06020d44128824d0746121467786f50051017e012800f003e160421488410ab615ec180805f0142225431a8737113e1bfc2bc40a18b02133c06f83010056437c04dc6ff1736157c624405f804a003c00f8581085221042ad857b0602049c318805f0dfe16ac033c8950e2618d202fc301185a33bc37a86f700bb352c014c29b08c9007e00784291082156c2bd80290b86007c0298c2900ba017c31a884b0e6e317c2f0405f801e133c00f84291082017c2f093912a3622dc31886ed091204f202fc00f0852156ca8d8bf280bb003c21485c32a361e9a029c00f0b86007c2ad84291082020c2f080532a361b2c45b86ed0d5605d47b68e0d0c6e18d4281802b00fd014e21485c31082014c630863480a7546c2d5404f9c1a18d2014c00f0ab610a4180865f004a0bfc0278c2900ba0694029857b1c7e00a4318919106a2094450e88f680bb003c214804f1852156c32f802505fe15ec2cd934706ce18c412883a308f623dc5b58634809f0094007855b085221041808027034a013c029c635110e379a027c65f05fe00a48c8802b904e17a2014c65f209e3c6c7b68fa3086e3efc1678e50804f197c17f8d4705390096007801f8af631e4180401988a6474c5bb8ef10a0637ca007c00f00520b0c00c83c5000e0c5c5f880a704963dd412380250446423c29086e301a1006601482c3001e007c02781b5226200ac123908f02b20ddc99d8d4b08ca24f402982890c7a006401384a30022028200cc247296e423c99d8d4b08b2259c3c1824b1f1a328c00c402786a201744a3802700d2535484984e3089a21dc2ab828713ad009e02e894d077a0b44363833d0436334c28982930a9621da00cc24706a20174847933b1a9611644b38465128e10641de87830a86017c013806929aa11a4226886d10ee275c45a801880bb42447684027804e0cf416840538052013c0da802b048e423c161815906ee4cec6a58465127a23fc22c9131001e007c1de861524aa092c02986f116ba128c00883351f7a268425380672749014e014800f003e4954125804f036a00ac123908f058605641bb933b1a9611941a884ad077a1b2c37283a1107e22dca6f8805100e1bb416886ab00a6059c10a84b10c1e044c06a404f801e007c01482c3077a1e0c13e8f7506ee0d440158247009e0a248e18115235e352c232808d127a24a40f6815b00ba0e8404d82df0b56092c25180a1866a068c4d0409b8ca217ac0fb825a80bb0d44a6f873f0962096ca1f404f8052091c0078f7506ee013c5ae84a300220a2c264819d0741013e0148247001e4954125908f05863dd41bb933b1a9602344948465127a1ee413e87430f0604ac145875b0bd617b408886e5048a096c6ff8ffd074207f4947402b801e538400f40298052001c015804f136a2aa402e811f0136009455390b9016e227c87180a3083d026e08f89b5000e003c04d87c31542028c060409b823e19dc30a81eb136a003c003888d078a2ab4409809b00b210140f08d9f02c63bf408383b31a1a1acc4548f490876079c7aa820d25821f3204dcaad023e07ac4da800f000e22341e2809b154230d48e483b905ee09bc8e98bc709fa160c152409b801e0f14003809b145e386435e86bb0652171c2a984a281371b2c194806f8e0217f482c405d9552003c02e8025154e127c5a08b990a1e502a02ec00f1eea18540078403154226d455680a3051a3432027c029000e00ac007831717e2100c29981eb01ba0094027805d0dc6182c0378c0d01862b5c4de840080df100c0618ace80bb030c9708ad715b60dcc695404f801e0e5c0618538807312040504029805200e4007801f0e8600ac02789b5155229ac542805b154a49543db839d154e3e046c1834b10363e7c52c85b5107609143d58a9e80b70a8402580f70f7622ac0ca81991525013e0148039001e007c015804f00ba49543bb834f181a016c086405d809e00ac01c802927724c4c74785291fa20384168805b14ee2a4457a804b03820552027c00f005600e4014809b003e1d5c0b693131fa202e406d810d0b4a013c02e806f1b0623bc55e410da11e3f4498987430a861edc08b83512676352c23284190536245453a8a8f1ba637d46b988f5048a41546ff814505060b1206dd313003e) (ReplayFast.packedGroup 6 0x10940fc8c3881871cbc43f8def03fe1964211878b116a1912040c02b159901de6f7872f26ba0d8489390fd10ae157403b80fc80570024015822304be1cbc627815b10ae091c3cc8459077a198c59d808110fe37bc1ad402b8056030c5938ad71d5a2b0a061c02b0012030c06d80c5018700ac06189d915b22b1406fc35904e9030e061802b00121cbc03093dd1466313c06a80a50f3227c42228fdb1156008e0118abc81ab2b4c55b92b115a204546c18616818700ac00480c301aa036e56c8ac513de2c5206ac0c3018b0184091868a8187001c01580090d9611dc06192d115b1030e00386cb08ee0024015843d0e5e41dc03093dd1466313c34580511c4a38cc03180a50f3227c422c844517a622ac0cc818f032a368c5368abb0a322a4c3c7831b03f607e421240a580d62afa031c0070ce6061a015c00900562c9c56b8b1313aa018c1278b0680c700240158063164e546c589406380562c9c00386cb000a33bc59486ed014a16542c68957232500ae004868b0056276458a8063161202ee30189ca80c7018c4ec80a280c7001c30a89d9145e343440988a90876291495985ad26f500ae0038813181e04d445440098012018c015863b04be056c111828906ee1cbc1ac887f0c0a01aa004c0630c7602ec5938ad713aa2b0c004806b88fa0d640358e368177018c31d901d13b22b6405180b995b22b1423e835927a201ae83f8c1700d502de55e93a106b20aca055c01921c62eb486f406ba1662372031c06303ba001c111825f111e198c05788b9048a11ec25540638112001c447863b00c62c9c56b89d510ae21040518bdf116e11ec24087d70955018e015901d15b22c244ec8397145e018c54b8d0d01463da485c86c102fa019c1688a7d15f606ac0259401038d018e409801904fa229c44f88a90d7e1b0403191eb0f79019e003888f0cce440c8fc82ea80a31cbc9ee88a7115204fc2228a4509c2097467f88ea805700ac028825f02b6088c0da806706ee1324a0840678cbe223c12f86630f1230ea028c06b0056018403380070cbe1b2c37f86330c5e135c3458051014a157c7e385950d5603bc0c383b5045e0b343a98f3680d7009c030806781461a2a013c65f0d96009c319402b8056097c111872f02b60ef431d8857189e019c1bb83591c6e4454859887f04aa130a033c1dd000e223c32f8dc300be296c02992b5003e034202fc007046a08ac8c883248057018434580a30055002601c81231e462b0c9eb835908fa44540048e9b0201014e00383e10cbe440c4478a5b0132021c00b86dd0306194c2fd853125121732015c65f0d9618cc34580270cbe1b2c31784d7005601467128d7d1cba1d7c9508b568057001c36586ff0abe026498540278dfe440c1da86aa804b1b4c7cb4023831e368a00fc6d30d1100760038e331c620254981401986ca001a007cb9b0d55001e0b8801f0032001c0078023003a0f4c7ba8c28803b008c007801d0b86007c00c80071eea19d43e1805100be1602011c00f003e03cc00c401d803e0064003800f00460364262801c80470064003801f078a01aa00fc023001e10a400c857b0602007c1e98c29004a170c02980270bc2546c06187af0056013a013c00f003e15ec00c83d31852009402985c3085221040118007072e019c3d780db1a4602e2012c00f0032007c1e98c29099e008c00383c50af6223c012848908ea02ec06687050a62160432980df0e9214c438280a714ae163c42e936a803f003c01184290032001c18081eb003e170c01386752a360bdc21d91d301ba22544544027801e007c09d8019000e0e5c2bd8c2d060209f402983dd0b020a6c4a0401f8032001c0078127003d008e007855a803f4d1c33a401d87a630a200cc00f0602007c00e8743004602dc2e186f10032160400880270c69017e0078301002218d43788743004f02ac45b40198046003c05b85c31a46009c00e801f24aa01640078023016e170c378860b004a1d0c41d8a291c16006431891652322017c6ec876b1f463bc493789d0816f0074a70801e815720ec32d405d8cce14bc74a4027804a008c00e801f001e15ec2018631004e170c02e8d23060220ec51480ab11861ffc0ce80288157170c378860b00bf055c267405d8602495416f858112e2133a013c00f003e008c00e830102de22540138029913e1602013c00f003e0074012816f0c6a334437680291116100c32f889b004e0ccc17f8657026602ac80a9471166100a644587b9107628a44698619018a515c29b9215010e04cc0f1817703b1008e007857b00be18d405b85c3004630a402e8581211e03541a8824d19a21bec01440d5801e02dc2e1908f00be28a401284130c6a0c0444a8cd10df6432c53089f480bb003c00f801d00be009431a87430af649543658e0b0c620d4466886ed0d561aa40ba92f100ba3db431b850309f6474c03f8bab059608c49c98431048a287202ec1eb0cee1caa011c00f016e170c00f801d00be009431a857b080618c4011805d0b0100a661680290601017666886fb0df230b402e830080471ee43a1800f24aa1b2c06a86ed0d521c7c7f985e70b1e008c5d540d599a218d205bc01f003a003c02f80250c6a0c0444a857b0c7602dc61480d506a2093466890cb090a04ba06ace0b0c6102de37f888b0e861ee420180b7013a52ec1c3834d0206)) (q (ReplayFast.packedGroup 6 0x174051818e80bb1efc02e419f81de05b40378001033e01540d3832d051e028c2cc8e8a834f001c339888b0a5e34f45e6923b13be021c3838dc30d264f6c2cb885b1cd1067e003871501310676339840881df001c0b680010e9601bc07787b729de1dec3f584ff09ea08cc03f94e104da44fc7868e4f0da21aaa077c06f000203bc989816d02d606560c78193814a1e6484782e9157a4ab453a411f8e96047c03e81d0823f001c1f991e9071a047c11582350fe5063e2a18ad122962adc56992b11f02360c2da40ef800e00043a5925502a6220c0c1867301de1b2c0c382cd045e1fdc3d2821083071d2c03e86d303a105b6003800100de0f7c0b7931302fa05b40c0c7b7053253ba0bec00707be22340de938f0db212ac9af8bb9002609bc021c0170086075422f416f80021d2c513888d24aa0072049c88d12f501be0038001007a0fd444683e31b120ca4049816f02fa389403788a70d6e011c4e480a282fb001c3db94ef1c3a1dea037c007007a00041fa83291c4a229c359806e82df027c000888d1dee2efc8e88357037a05b60ae8167914e058e35b825282bb028c8a54093800e0fd4194852d111a362408e925525464cbc21d84610126177c9704159843a239a0abd1290a15055606386d882a3153c0034147800e2b4456986b721c644346654141800e0f840a540cb937a2b4485c80aa80a7001c07c8c872605011e0038ad7015a2b6a004c01915ae4f74473400182e2001c004800104be032c331804717be22dc23d84c90de20f7c123888f016a12ac5f790db048a347c30d8213047200d434f40478002097c0ad804700120004065825f00a6546c1234053800e0f7c447805317222c8a065c0070002056c12f80090cc6032c45b8bdf0dda11ec264847d08fe0f7c01082470c7a30344c48b3b127a05041d0810b027e47a45b492b5049607a48a6918d0426022c14583371cb5050639b826b087d04fe00380a123d22da487f86d1033e1aaa065c0070002097c0048bf30d9611dc0658bdf099204ac2ba40d781ae001a09ec0070cbe370c5f6812700a210ba095c00707be398c0938b6881ef001c8f48d5a80e3001c1ef817d21b61bfc033888f04724a0452d8bb3256a347c07f89910d9a01c4356402b800e07ac1fa8c6c800300ac00080f702560a3c23e81ce825703dc000802b001204ac09ac357014504ae00383df1cc62da40939113116e1bc44e680a2824f140c03e8745104a1a4c079410b8d9a01ec08540f7824e00ac07b87a0824f002400080f7021b10f462e40f7800e00ac00483df01ee043403d807908c61b448a690ff21b6048e3d8913f0246165458c412396be3fb208fc0070b2a1512086c007001200ac00080f716d21674366810d06ae045c085c7450216163408f8ef1260d047e04e8701146e1ab208bd3c51fda1fc47e98fdb0aa646bc089c6991e8504362ff80a10d9a03dc0038fed0fe21bb4240905906ae043487f843b11521a6437c8beb05d22c2a080c00704721e1207bc0070c2a2fcc14f86cb01022da42ce85030c6e26ac98980f30ffe229c4548443148903ce0038e130efe08e421740b9800e140c27d877501e5020600386cb03d2118c07d81b10c6e21ac288400f800e042c5b440018c7600ac040800f007202e49ea86f5051e0d645ab907f1d1604046dd841900020ec205cc02b001e02d407b4035800e1d1405a83df111e199c512910300aa00d48fc84f51c36194a05ac00718ce049c68d400f800e020431d802b00121bfc035802127aa02e44dc8abd10ae21040028bdf1fa642e41d88fdb158e0b442a987450eb2171c6278f4310ea1ce439d87ff066e11cc98385950b1a02d48f4886b25ba1ec40074021800e0f7c0be90db0042118c85f8b228043001c0be83df21b6019c44786ff16d21b3401087f108f60efc089812c822b16541364113a2921624356410d81fe1aaa010cef10041042e03e87451de216348c5410188fa1262010c00700fa1d142c693e123161c24010906519021aa207ec38d000d03163858a98810300ac0048081018a03de98980a280a3001c2808fbb00a21d7206dc007250226ac05f40818012031404080cb8cbe1bfc01380da80933194003402b803200240158ad300922b447c080cb113e107c87140cb95a601249588ad1224e360c7c089bd15b22f7c061861705a2352c243404995a62b64789951b15a62b645f98acf0a32032c4208bdf082a15f43c8402b937a00ac568804901c31adc871889f0c0a0bd405585af0c3d035e06b90fe8093001c004863b15b221040028bdf116e2b6c0e2874501c22b3c05f8ab709ba23746128e710a2e32f443a82451512012419b89ce81c3001c31d806701422adc8f484dd1ab623743068a888057001c4de8ad90012197c6e18e5105c601f45b48ab701c23c8c01593d51082001437b800b15b609f42178bec81e70254990402b8056001a070c0070cbe370c728807d16d203145f986e881b71b2c21640c5800e0fd433283128187210479f4081800e14047dd875d004a01465b08b628057140404188cb21ed002601581dd00562ba40158aeb00560024397806127ba01445668ae50f321e6c7ed8ae280a3001c015872f189e28cc9ee806120ee0024040812300a22024572879908ca1e6c496844511561acc0cc818f032a11dc53881410216030c43e864127ca) (ReplayFast.packedGroup 6 0x60c0c481c120ca229c4548503033648840e3c07f05c6291450081c7032b07240ca886c83932a1c53682251575071e9f68ada8387001c31b86330eea2eba0e0c007000200243a180811c261b2c23b81830312419428192211caa4c445ab81959d1601ac0888d868313001c365809501721b8478d8b630b1231ca0c1c0070e86384c0c18b1902ce01fc2ca80b9059a475c3cf87c682cf001c4658b630d9e18da09ac01915a2107c569405d803222ac5d6862680130174712802725c2229c0cd8b8f00122bb40ca883f19a2185492e8f3f10da1a34500400980ba389445381350012031e35b82568013017409a802725c200247128b8f114e1acc0cd843b0002059c0d984050312001c44683df09da06f40634157800e0f7c4468bef26be004c355870302ad031e00383df21fe0e3406380cf04262fbc24680f8837b001c1ef888d00820ca41c38c1a8367001c13e816316ae22e40c7847b242d058e00c8e251dba159c0b190f882cf001c000863b0dfe01ac0c783df016a059c0d8c40509da031c0d5c00707be222c1e08bef0cba1244732418f84c2308a0b3c007242e11ec637818e826b001c013805d1c4a229c35992e1087600040d5816708ee06c444683df026a052c87f921724520254248917483630174197416780ba38940b388a68357185402e802725c200242218e25171e10ec4538001148a16742d6819f026a308c06f8e5c833f026400341959c4a4c920aec61502b9063e445921d12c9059e00386b300020a5c8274135800e22349ec813482bb1cc40f34135800e0f7c95990ff0426033c07c8cdb15f22a544e98a7a81f32bf453f89d3153100267128b8f027222a40cd8adb15ae1cc48b7800880bb05c40b380f900ba04d483340f982ce017407c80070302057445386b308ee069a0c0cbdb171d03e60038019004e0604202800100ba0f7c276930301f24c4c294815d114e22a435e843b071a08fc17180a311cd06060b3802700ba09f40c0813500dd06060008167023e09f402e8181051e028c23e84a31399060600c80010f0626f456b82f9156d047e0038097111a258c52d809910b201f42c387f913b60b6499781408123001c445874b07be13b45648bef177204b442c88d280eb001c32f8dc300be226c1f9888b249618bc02b8b3d1e6a005c133923280bb01740b8406fa296063a02ec0270002059c08f87ff171e22a4453843b0d660654202805d0302001c3a5888d07be13b4631839516321f9c03a405d800e009c08f87ff114e059c0ca88a908764a8c00091170c2a2e3c02e8443148a16b42ce819b14021014359874b10da20ec04883c90c6e16547f980cf012a1eb40f7806e832b001c013811f0ffe229c3598b8f02ce000413e80970b6606240c7c019114e22a40cd8acf15a22b5c0b1d0b909ce1ef208fc1670002054c0b18357023e06060c08189814a1e6484782e9160e037c55e4181804e0d5c5678ad122962adc5698ad708aa2a2418190b91b0643bc1f2411f800e059c000815302c6047c35986cd0da2229c2f98a032296033c66580a4823f047c00041638002054c30a818102c620ec9eb8d0d10263b8c79f8b8f194222a20c0c007000205f60c1809882df03fc501416d800e0fd433581eb24ea00aa0b3cd510001058e003874b03061fdc0a48b65264203ec506809482a7001c1ef817d037a0ca201fca2d007d050e00383e10441009e0b8800102a649540a180270ffe53841ab816682a7001c0a180270ffe054c01e816d114e4c4c0b1416d800e054c01e8143004e1ffc00088a70d6627b45c781a682a7009c10c81430ffe229c35b8b8f02de094a0a1c007004e1ffc000814302a608642d88b49030200f4454843b114e066c0c2818f02d9061659280068303382c10c4153800e050c01387ff0002054c7788827104a062491f8e0b29c205b698988a70a86064c5688ab715a64ac435f85b482a7001c0a18153007a06020a9c007004e1a1c000874b02861ffc44683df144e229c35988a90876054c0b5809318c60e5487a8b190f2e164c36c4153800e0f7c0c2838c8287001c01387ff0002185492a80970d0e08643a58153114e445c359803d1aa21c545c788a90ce6018c3499193033618bc0f782cd045e0b8c06784d704222804037c24511522e3c453805d014a44548478a6d150e2b0c43b8f6903ce1d94399828713fa050a02ec019156e09c456b4027800201bc02e8027262605b412986050d6e04e430f84d729dd05b6003802700ba01bc000816d03021d0c3db8b4929de1dec27f84f5047608cc03f913f04da3c340c78e4f026e02746bc86b0831f222c3374181a62606540b5800082db001c00083df0302001c000805d004e01bc0b583df2626150c712813925c210ec0a880470886066c0b68187907e3344865841705dd05b65858b1706962a620a8c7bf02a1009e02e806f00024954712802702da0cbc0038661052e3474319416d800e22341ef8883143e0fbc2528d3881df22349128882804f017400092551c4a01bc01380ef0ce61b2c31784d725ea0cc453f8b17255a2b1a077c0070cc23a8468e8186804f001c02e800124aa389403783df004e024c45386b300c5017603780010e9605b4077819f262601740c781a781460cb20c7c0070002222c297818f0f6e1dec119866e831f00048338c47051d017600380011692)))) (q (q (q (ReplayFast.packedGroup 6 0x9f400083c5072e006c11c8057013a033412f815b048e2f7c04580ed08f6092c68f8cd914490336003809d00ae006c85f91e9087602bc27f8c43020102be2ce80d702160d5c08b8de2813b001c02b801b217e118c9408001078a266487a84a50199015e003801b217e47a4231843b25020e5c13e80831356140c09a80f30ffe22a412f815b0496022c33e401b8d16062402b85a700c2006c2f180778c06027412f82230e5e01da04ec0610175006e2d3839704fa223c52d8087003602742e3836902fa097c111824b0cc61a542eb8bdf10ae02bc0e281f082fb169c2e38061014605bc09c87f125c21afc56e416f800e30742c986d10d9a05bc3584057800e00043458189078a398c04c807d0dba1a4c210805714320de432f817d000e026436e8001078a398c03e869308421a2c0c4805714320de4030865f0bc618540d591131afa1394952813925c2348c0f341ab8146064e00380990dba28520c4c007023a02d46b385e30b4e382405d817d84be198c28485ee82f3001c04b817c82db48749d441498b960f440824135800e4a044d58503039a03ca090c17904bd041e1e88aba81fb06d41e7837681f30ddc1e8828a81cf12ec45d40df836a0f64145401d800e01cc1e280ad003a02363508a9880ef01dc43f4073952a0f6453d406b8e020d7a032ca7d07a22b12029cabd07a229d2011ca6f07a22ada00dc007111e51ac36c4003800e234404b801a8003000c0ad800100e6008c0298377099201ac3b68c171ed200e41b189690692246448188b91076119444583590e86092c88a8e8b188e09142879247036a016412481dd0032041c31d83bd0f0600ac145804b021234dc75284b110d213647e7806501cd01ae1bb94e1048e423c7b48799219644547458349011a244c498806a80a7014c011c00300e6056c1de800104463da4011837709920d6475a8e3716ae445474590b3182e20ec1a4808d08b2244c494893100d6128c123888b05ba1a5c30881f9084d01ae1ac81bb03f20b0417380652855008e00181dd0006056c039824b1ed201ac747803908ca0f0c11183bd0002024412386f109460bcc0118288812302442e88404818f001c44683e104d248441f687e100ae099409640bd800e0f7c0a987ff1dc23244835407380060004039815b017a077400383770e8600f414592ad048e222c2978c46817b000470580738006056c0008073017a0ddc2648eb516ae445425183a11076091418e8246817b01cc001815b0002031c144860501aa0774003888d045202f412340d584460e84303866d2196106c43f40c7800e0004446807300060aec1d08229048e077405ed3b3094501ce001822302b60ef403580df06ed01ae0018001222e0342029ce0b0001009e23d895e8047001c23d84c91a7222341ef84ab17de09bc08380531456033c32a401b800e0b244688d2d170616c42e0805700fe134c1848b3e800705c40c480230ffe229c06380028013048411c80728007062401180270012006c03580031392300c4dc8f2b017901ae0c48023004e1ffc45380091152006c221819b030e01aa065c1eb0dfe19ac065406b96162b1c6a581a700d5032e0b6872b25e21ab205bcd5b000d006e01187ff03122b6c4548c9b0336006a004c023004e06240048001104e2094a708357014a02dc0c981c8816f48fc00340a5800e1d0c3dc950c804f001c3ff8189000200243a1888d07be0b2454d8385173622a421d90ff03560e3407f90db0ee6445c2d885cf21ea1ab43cb88cd17dd008e0c4802304ae1adc87188a705ea032c35b86050c4a028a011c0f90312008c45488a70336009c00d80a513ba3ad44dc40a5831203e401188a71152066c013801b08863da41db8187034e01ac5634027800e009c004800111a2008c45480d50886062407c94e106ae229c0cd80a51ed202dc0d3825d15e62a3c9d08abd140216b41038fdf1cd50356003800900022344a708023115210ec0e480d507ea3cfc07e883b046605240ed4023801200040c488191036008c4528135088a53841ab8871016f062407c8f69016e02940d3c6030a3d02de7b493a1157a02dc84b867e826b0624004800129c204d2011c0f9001200040c488ab29c20d5c06a8f69014a1e64847841905d2008c12e40d583120d5c07c8ab71a96035207cc007004e002400088d1031222341ef80d702a6069c45488a70876066c35990ff071a033c109801b088606ac98980f9030f066c0c341ab800e0f7c1c6823304761d0c19481bd247e076c3ba85851ef9006e00c8ad115b6006c41f8f3f2129069e013818901ae000498888191006206c7b48afd13ba2a645858fdb0672246482a81a70dfe02d40d587d914fd069e34c93190f32185a06bc25721c610ec06b41898012065400093130312382ca7081a681cf06dc07341c1800e41943bc877f1196464431b862f012a2d8c2c58c72832b001c1fa86770625062600380270012000433886150d96020423b931303121ffc77888a71152066c0ca8a9b0b82071a0cac007004e0024000867103121ffc45388a9033610ec0408ef10d9611dc98986150c5e197c0e08773256607242218a45140206520e4c02726262b3c5448a6f00b62b4a0e0c74318fa19ec109859d148a110c1768acf1512396c5374189800e1b2c23b80090002009c3389313010218543a18e130386) (ReplayFast.packedGroup 6 0x37c1ab80a3222e02347e9880317d6061c64d401d800e002400080271cbe0084446801d00360f1486d80df09e214dc382865d1a3e04b406b823b0b1e2e6c35680ff2292068487f4021800e009c00d80210002002402b802b078a007486d8e5f01be0d5c7e98fdb2172028c023810b0fe23fb42a9908f0225015e54783d914e9011e0038b6923d201e4368812321fd00ae0008a6f07b22a22010c01d000200240138e5f0036037c06b8020804f001c00e801b001200041e280270a3a03f401e807300ae3f4c7ed90b91ed2011c1ab82d100ee0f3c0154077950e21cc5484047800e016433580cb01ea1b3402340739c7a2a3a02bc0fd051e028c1e789b0808f001c8f4912a8083001c0f587eb1b6e1d1433580f507023bc48a84027800e007400d800900020f14011807b00820a24039888d065236240f580d9008e091c02b86f11176009c76a40738082007401180b5048e1a54378810b005e15d2020c01d004601ec00d800900020f14020888d065236240f5804701ae015e36687010b0a1ab2023c3b522920392020c01d0046006c05a80af00020f141ab802f0146051a017c5ff02161b348898bf520b1008e0038b6900f248fa00ec0070036002400083c5003a037c72f807300462234020802f01260d5c0238a2f1026343445486b3030e05541ab85c700ae0ba43cc8c1d162d010646b8256805f001c278870502d606c200ec0070012006c000813b005e147407e803d003a022c1e78abd137200ae05d8abe803b001c004802f007a101402c800101fa14741e2801d008207ac33582b7111600ac0b28381024a01bc03b809f0a6e04a441d8b57051d01de00380171bbe4b047988389096d01be003888b0cd6032c1758b9b0a6e08bc79889fe805f001c00e8001078a0ca42e380b5001201043c1813b003600bc1de815b04460a2431e824701aa3da43cc804d0de2039c071404d80a6307a017c01d00020f1419485c7016a006c1ab804d005e419a026c01b016a00241ab801d00020f1419485c7009a015c85c80471fb63f4c17485530f32432c57a8b13017a2c5a023c001078a445c02340578be631ac02b404d813e07ac34085fd0099015e5478b0710262c2c2b3927b050a32b2029c8590b26283a017c02f1ed200e41748465160e043c03a404d80d61cac3598139114e1ffc0a9401d800e006c00480010d16169c00e85e3016a34cc07e85cb0c9e0f3c04e401d8b4e382403b401b800e002400083c50036015406f8e5f1cc600745b4803b1c16001c03e80490dba140c2ce842f024e378c88987f11fda120423f86371fa626ac2de88a91e86111420b947b0a7a3a8a024c65f1ca100ee00386dd0ce649547dd85ff13be018c78d8e4b04664a24959401d8012000400d8e5f0046223400e80de8047037c32183d90755006e0048001078a006c02c800703d6242200dc03b000d0026000827d0036012402b800901f2014c01180a5258a01344098d0d0a8622a436086bf08862e3c7b488ed05a221bc43b8977108e17da026c01900a603e496288131a1a22a436086bf0f7a139c083817e8013001c02b8049003609f409d811d014a0024037815b06ee13241118289049618f412388bb235e1bc437d8b571a96072c22c894d11c601341834009800e047400d8057014a002410b406f800201bc045c01906ae3f4c7b480a3011642e47ed832305a2250c1ed847d1c6e21cc4fb8af5162606fc27388130f7a368a045c01901463da47e985f315e62c1c40988a9088a057c50088768013001c08e8057003619ac04587430f720022045c007023a015c024801b04fa01bc6a883b7031e4b847ed816316ad01d651788a7005e1aec1684057800e012400d80010c2a263402b80f9258a008c4098d0d115211142218fd9014614942ce809880cb001c03a919108c24f1a024c00700360b2490b847b0092022c0328223051218fc125851501221db405e4065800e019400d804901160b24066921706ae09f4037847b12c622ec45c86ed014605bc09c92e10ace1b040d940cd800e485c23d922918de05b2045c88d04d236440a84065800e0064024801b12c6171c90b847b04d20b24446839704fa000409d811d016a0f8c1ed893f12862394026808b00ca056a045c06f00cb22e441d87b30a1e3da420c879915ea2c4c7838b028093001c00d92170922258c91482c9111a00041e2889b00ae047c0a5917509ca1e5c1c790eb0876084c45485dc803709f4000801b00920484045806500a64f540118fdb10ae11ac42080c3217226e445c82d111da1d6443a402380460002045c0010036012406680ed04fa03cc1ab80f701162c545848ac502030ec47b48d9b211e1062045c0f7099a3ab40458abe81ef2b645698ab7159e210420a88b881e7000400d8049019a0f14079841127aa1fc485c939b000a200c5f589d915b23d0c56e40f3800e19ac11c889703d603dc412877f0b7616fc27c872b054e021c16983fa81db001c11c83c5007a1f146ad80f921b6014ca8691e90e8e0e4427f80c9019e04042dc861321be00c2066c0070092006c13e80010d16172c0a485a7023a193c090809d9fb63ab4041c019164e42e427388130f7a22a2024c01b04fa00041e2805700ca05240418049222602746f18b57099a022c279409d800e08e41c880fb0cbe394403e809880af270c003401b800e)) (q (ReplayFast.packedGroup 6 0x76044801d00020a8c0b08d7d1c4a000420988a900c204e436086bf02a10586000813b0036007415180ab0f9e01ac5cd816f02660632055c6b70156229a0a8c12527ba0b9c5938b29254214f209dc48b05aa06aa055c6050d6e000420988ab005b187c17a802d0b5e02aa02fc6bd0d761d849ee813b03ea07cc43f860b0d221f8a00ec17100be35f400080730312084c06c815102c2007434987612549046e5898b5d1585017e000809900e606fc0e581d702c238c421e800100e603640c4809900361224913801302360a5425b872900bd0586044801d000206fc0cf88a70d6601de32f81d0803b204c00e8b1310262c9c71280012a3633bc37686cb0f9e0e2c03b8160803b204c59389d5103638943ff827d000200742e5884117be121457482011d1e002a0e5c1510395073637b84851175007602e801d017e223c4d7875103b60efc0e6842a8403026403981bf033e05440e581db0da6075c41b90b508ba13dc72941ff80322a3a0fecb15000a2c5a0fdcb09000a2c2a00dc01b02e107e63ff84e501360b3c04e81f10ef9043e36986d7021e022c03f412d825a0cac10441f78ffe0f2c27241f18ea61a9200cc019047907be00c82f8800f0c7c0034169803205a20f6c297000d07a6237800683cf00643de41e5855a001a0efc1df000d078e157800683c3150400341db8aa2001a0ecd0bf000d075e2e6800683ab0fec00341d186f2001a0e7c3f9000d07368eb80068397131c00341c9942e001a0e3c019130106fe5248006837b284400341bb9196001a0dbca9b000d06ce5f0800683632da400341aba13e001a0d1d0ff000d06864358006833328940034197a88e001a0c7c1db000d062e1c0800683131e4c0034187a566001a0bfc7eb000d05f64d5800682db1b64003416597da001a0afd13f000d025604a800682b70fbc00341599b86001a0aace13000d025e04b800682a723440034151a6e2001a08ec11d000d053ea878006829715ac0034149aa16001a0a3c8fb000d04ee00c8950826b4a04003412d94f2001a094d42f000d049e4c78006824b006447340ad815a001a091c497000d04869ad8006822f343c0034113a642001a087d335000d041e33c800681fb4ad400340fba422001a07bd1e9000d03d690b800681e7436c00340eda34e001a075c019117d03a6863800681cf347c00340e5a202001a071d0d1000d037e6db800681b3398c00340d79b9a001a06acc59000d03361ef8006819703ec00340bd96b2001a05dc019089502c600c8226815f0e4c00340a3872a001a04fc38f000d027622b80068133113c003408d88c2001a045c23b000d020e117800680f708cc00340798472001a03bc22b000d01ce1f9800680bb0f84003404787ea001a01ec0070d9611da01bc0190d7e22a40cd87bd19fe1b6c27384e10c3a1cf41788abb031621fa013cb8f160e00dc0f340218dfe1aa200ec007045633aa00dc00707ea0004227801b071e530ca23807d071a0c8450880eb004e00740f58a1700420e841fe801119a2091c376866b19e5009e00383f50002113c00d838f019e530ca23807d071a0c8450880eb1a1e00740f58a1721be008417d8567048614d445b866b18650086003807b0002113c1c68ef1216a02cc8fe883b1a91007600383f50002113c00d838f142203aca2381eb0d9a2e2c52b81330a0a005a00dc0070002343c1fa801d00360ef40da82230512008430281eb142e00f41bb8059049618fc0d194b91d86033c8778d4b02ca0b443358873048d008600380011a1e007400d8289044606d41fa844f03d6285c01e82ab049618fc0108a5f1dd50086125828921de0ef400086b3004223a40cc8ec320d618f43ff87cf0cd61bfc2af82d506e9008640a85f51816081a00dc007003a00046878a17007a006c023801913922a3c58380730479006e00c8007003a000450b8d0f082600840c0801b2172009c45588a702721ffc45f81df032e3a9c2364027800e006400e8001142e343c010801b2172060420986c1004e4b8476e8f3f11cd009e00c80070002343c00e8a1700421b04359801b158600f46a590b9152a0f3c57c818103d60fd4227841301d2009c45488e705c63e7c03f883b0b1a2e940584027800e1ffc40d81df164e2dfc28b848528f1006e003801d0002285c01e8d0f004206040f5802700361b0400c93ab09ce0004209881311523b840ac87bc804f193c4e28abb1a1a204c85c86c119fe16d457a866b073100864e48b0700e62af4686881311520064138401d800e000468782a3023a009c125863f04460ef413e83f5089e104c28a801d0c0a068c3258ec3019e0e5410985d71dc225bc3c1859f102e023c6a582d10aaa36a4439884710ca148c8b6401d800e04741258223003a097c331802122a61682013c007023a000468782a3004e011e35b86050002104c686861f13aa2be4271802b8156206c44f4027800e006408e80011a1e0a8c13e8413004e389409c92e1171e1b0435f88e702c63cfa013c007023a000468781eb054609f400e864f00c200842f186031b06446404180270b96030c3ea4027800e45a43668007089e29443e74021800e0fd422793c701350076003844f0a1a077a00dc8ab114e0bd40008413103a139c02e4001800205c2004c007265e4f64334814e80030004004801b004e00ac010801d1cbe) (ReplayFast.packedGroup 6 0x1c30a80490036000404c80d7019a03940d180f30a3501860038033000e012671f800595d6001457640339c7e000406b80cd01ca00cc029804880bf220c5c887471755015e32f81590091014e03e808b01c500de000809900362fe40d1401d8002035c0868019800204ec04c801b030e03342449227040a004c1dd4015803600042098a7d0dce29fa006c60504fd001e00381dd000e088c0008413001a0e842ee85150cda2d4c66890cb062a0b940f9896c801b0054000800700360a2c006813b002e00641bb81cd1a962d74747841908ca091c0438b55000e0034144860500360a2c11183bd0c7e192c76180d3011e107200cc0010132100c02b40178e9604ec0ef87cf1a122e6c0298132802b001c111825f0e5e003414483bd0002104c34a866317be1e2c0e285d3186e28cc12c89f4801b001c0ee8017002a001c00d828b003200341bb8b5d048e35441e140198446000404b8189134e0e8200bc0070446097c39780150002198c00c8017037e067c36e81d0803319f43788694802b001c00080150dca034200ac0010446097c331872f002a005e0da816119ca0dda00ac0990d96018c5c581bf0312040c1098a570bba04ec00b400d82c20002003c01b000e060400a800d0272007435b8018803b05c4000800d000e007458381e91615007600a801d000e003409c92e1087601ac030819b0302000420986bf024a0bb401b805e80d70184013817080c74ffc03586aa80c30004359801b111605ac37f80211716101435591e502e2040c02b874f02620e1c6ef845b03ca37dc2b1405780360004913814d019a03fc5b280a2801b005400d800703020034055801980ae07fc583400d802a006c00e80070032018420780631152229c21d86b3000200343e782d527fe1a9c2ea400d8002006c355845d0d5203fc006858d01da0902031c0150032006c030840f003a00043ff81f7001a05ec0ed88ab087612745b68fa3059e0e2c04f86b1035a284a030d1170039006600080190039009e0008099003622340668b9e802b05c400a801d000e060400084130546100c05580251c4a4b8409c819b0d7e049417682f1004e017e5948edd24f500de97082f102721afc0cd8e250302009e67f93dd1dc2336c76c85b5158d009600080198276077c3ff81db114d005613e8007002a0064012813915d2193400e800702724b84712818102d600dc0134025802a006c00c83c704fa007400381810f0600940558b0703de2af2012c01d0e96000401288a9114e10ec359849310b6099c16a81d527fe1f84081402583f2000200cc27d003a001c0c0800108260a8c05580191c4a4b8409c819b0d7e04940b582ed02c621ba00cc001000e007415180ab0276077c5b08492802b0074445800100ba03ec07a9141002a11ec00b853718de4ea2003c01d0c2a001c012805f00c60064446806080c7009400381051c4a000420988a725c21af435d81810161018600d8001013203340c38489186a2d94304405f820a389400e88a70d6607b48274025800e041401288f9003a0414712802500c209f4003801b0002104c039819f0b3a22a40c081390d7a049479f8edd1b0e017c0568ed916ba2b1a030c01b0002017444680fb01ea050424a9175012a372404f4025803a00040b8809900e606fc0cf815b013e025427b853509aa16dc03b4007820a006c0128061000e103c57480ad15d9001e082802500c24b8471288a7003a1acc0038001018a19cc03181590e9e1a4c041929709520352030c0011c4a007468e812c804b00740828007043200040b8809900e606fc0cf81cb02b61b4c0e881d70c5616242e284d50ab21aa2003c0010036222c0308aff110603bc5e680250e9a03a400341058c2a00746a88107020a445c00cc01d0f06006c0c08019023629ea00cc01b1cbe00640f78a86820b041c000801d1aa2025c059d1170209025e3a5809900e606fc0cf80970396220c36e81d103ae18ac2c580b30f461352083c001003a1d2c88b814b026e22a421d86e50002006c207810716ca53ec3be87fd0b1a051a09bc01d222e00046a8874b00361b2c5c587cf177e04dc16a81d5073e0254595414b8e96445c3ff81f703be00340bd80310da61b5c07481af00fd00c622e8031183216340a540b195162ba40588aec825b22345e5928503661d3408182b8820b006c5388ab916ba2b92062c6b30002026406280cf015e18dc5b28fc703561aa4245806a818b006c5c780c502ba29ec3518a94818b006c53f8b17158e044406240b184c60492030c88b110607b457f874d020604b2019c00108260ea4584401d806600740308ae8803b0004019801d02c212d4030c0611afa38940008413114e22a49ee916f0113066c09240338066022405585a6811305c4019801b020a000400e81610b9602245ae85e2811300cc00e801b0002058472f80610c76172c30a810501122a5c00c8b268113073479184dd08320d8c48d8969203a2a54420825101863f2c2d180b11a7d00ce044816f0066178c000813b02a2076e35987ce82df000400e8033011202640b0843d1106078c5b281f0806700040b7809b0dfe07e404e82cf114e07c4359877d09260084019838a82df000404c813b09261acc45387ff01360634167813303e2435a0b0c099029a2d940c341518b4e360c03080010826229c45594d501d5))) (q (q (ReplayFast.packedGroup 6 0xa406680d9036201f4349401d8002006421488410ab60074011cd230b85007609580cd016a03cc01a4019800210a42ad80190c6a00743188ead0f5e008606b801a803b000400c855b17e6033400e8021013203940298b93034500860008003000a008400c863508520c3c39b87af05521fc200ec0010ab600740e4802f004500760668bf301ae01e40e78135033203f407980ff0d9a128200cc0010852156c00c810d014203dc05b8bf3027e008c07e801d00aa1dcc0db87170e3615da010c003000210a42ad801917e61ffc44a80a1003a043200fc001002a18c200ec0f70e8a03340d181b1004603f406080f3275e16540af401980022fcc33380670c62006431a801d00f2073c3e2807301ce053c22d401d8002006e6b28c28803300040338631005a005675687ae801b000426790150cba143c69b400b8946170a003c0030002001431a8407027205743414005800230b2001c3010003000c0ee801b00060a2c0058377001a001c0008b5d0031000600080990006006c14580050512002c1bb8007001a1d0ca708247022243b428780170742432c23d80bd01fe05d40d0812300fe040c2c486d4801b006c001828b077a001c000825f00160ddc07c86630d2a2f7c0ee848501ae06d41288dd719ca39c42b887908017000c002803703b9001600181dd0006006c00580f906ee001c002925504960a2c1de800101ae06d40258d4b023200341d0883f19a2201c4028cbd0832097400a811100335384123401584960a2c0da804b028a064432a400d8002006c14594e1048e2d74372400b800a382c0034005800a000c0ee40058006001c00080d7036a097c331800506ee002c95c83a08017000406b874501e2007413b81c100ae049c05c817e800b001c001801b0002035c002805504be185407280330362091c01d806d0495001600180070002035c00283fd000203c409d801d0926007c087862d02cd001600080cd01ca01ec02987171ca1000e0028003000e05c400d800101ae00dc72f40058006001c00d80010016035c0028e0b1cbd002e1e2800700360004a6783c700f204d40ec80e302fa10ec2818c44800b00041e2801b0132035c06a809f1cbe05f424480bf244e053400c80131aaa0afa001c00b002a000c00d93130019000e01080150016006c003800526264954001801b0002104c5768a71151600945704021802a002c00d9313004200362948001082600345f58c9b107e066c022400d803600042098a7f161614a400640258a522fac64d82a101110086003800524aa185405280150016006c98994e10a5200840088beb193620fc53b8a9115ea066c79f81688043006c53f8025162d00560b880050002001ca708027014a002c00d93130826005401090b90056360c0188beb107e011679f81248063360c30190b900364c4c53f8ac71532352c02d81a7103616d2015c699162e2afc66890cb1a96071409740218002104c2b38b03157a2c2c79f908f1b362fac64d86b90336251405d4015800a001ca7080a50016006c989861524aa0054010802517d6326c401883f03363cfc35a40259532016c57e40218016006c98993eb14fe361c53988a71152201479f8a44802b006c53b8699162e2a4457a88a7115220fc40282a114890036871889f001a03aa005c007000a002c00a94e10165005600d80011c160054207805301ba2e6c074807f02ea018a00ace0b00f2054c4128ef101d205d409093ff0061002e003800529c2000400d93130826009c0128529001600ac00d8b0314ea2d7455e400b800a009400394e10002006c9898e8f0a5202943ab861524aa002c23d82b5117222ec25188490dee2a4457a836300960a840b4896109de1af443288a6801702640c6919100160524778400b813210c405e80a91bc21d0c0e087f509f605dc5df4005800e006c000804900161fc47f6801508f60014376843d03fa026437880bd02ea00840c28b2080431b2c02f40158016001c00084130fe211ec00280d70042005402281fb0d6e1814871889f001a189440c80ea808b001c000800b0fe2001406b847b0042006c209865f00ae0564171807d01160144089842f02fa055498987ff114e22a435e86bb02490086000801b013202f40ba81a501fe06140918103173601fc2c48020805b1d14053809b013a0b3ca7d916480170124003810d00920184016800b267a1bdc00d8ae31dbe2ae453889c11e7e352c006804480170184024802d267a1bd437b80071dbe2ae457589c11e7e002c13e813c805b018402480070002104c06b807700d61adc30290e3005a227a035cb0913922af46dd8e8f17be352c242806b08b101de003800101ae04f2030c007000201dc99e86ed0106018423d817281071d142c68825106e4384358904d020501de00080a7000d01ae5478abd003629d49a58ce51be21e4439c84a702121e1a024c06b0092185401b800480c303a403b4049800e0124030806b18d20e5c000841315d60384634800108263b7c57288b91b063e0406182d1090d01ae024806b03fa07ec00380011fda444c3768d2302e201ee04c80e50346061c0d8922700f6032436985890d5101ae003804900c201ac5714077886610c40ba90cc80d7001c0248061072e001c0008aeb15ca3b7c5ef951b211e22dc23d81c50f3a1b2c3e740618002035c00c404980c2) (ReplayFast.packedGroup 5 0x3435586b322b90076007866b03d6011c037818a8027000400180150b02101c4098171113e000400a85810f5e00742e180130c62008600180050201004e007874b111a0334026938f065205b49af80930026010a00ec16b001d005600080150016170c84780010b86128c0008003000a1ebc203881300ea15b200ac00f00021ebc88b8085001e0004004800b0b86445c318847d185200f42678111079a0e92005cd51001d0026000800f001202940d440098002000c00a801d0052003c0008009012e06a2004c0010006007400a8029001e00043d7801d001218c423e81a900e60084032800a8043000400787bf003a1d2c251819d0b850026007814301f603d4134805d03a6177c5df80212082126c06392fb001245da010c00f0286024408f401d803a003c000801703510076000801d0f5e008400085810f9200040018407002a09f485c8fdb03ce22a2010c001032606a200fd117001d007600081a9001e005c000800f028618c401f87af02f22d5c00085c30b02211c00cc003000a366c17440158006003c00087ff1026054c203400f800206a400084290ab6007c318800f0c6a00840008631272a1eba007c001001e10a442080230002156c00c8429003e0054217817f0c6230a412880591082015c00e8099004e351c05e4027804e027c02080fe804f00042f083c5008e133c07f804b221e02ba00ac0010c62035c00a401f8002003c2148841004600042ad80cd003210a4007802b003e10bc013401f8002000c2f08135019e007c2e180db21be1602015c001001e156c2148e3f2a36170a00dc03905d1003e0008429001e18d400d8c2900563594318402b8002003c31a80190bc210a40158e0d0b8500ae000855b0032006c21780cd004f037c591401b800210a400c85e1001e18d42ad80d70f5e007c2e1801b004b3ad4318401f8002013a00dc1d9011a015c038400f800210a400c855b003610bc0bf800f1736007c09d87ce803b000400f8428801f00042ad8019003610bc0bf8429019a037c5cd8cef0dda0e2c35586a9022a003a00dc0010852156c06b87af00363ab4318401b8002156c03c80d7021603f200cc0010852156c00c801d0c62009431a801b0002000c44a81b90051009600080190852210401180010006156c00c80250b02227c00180010cce10a42ad8745004e006400e863110821ffc40d8819003e04ec0158055117200b423d84ff0bfe07847a5856e805b00144208d4b1e4622e40e6847b08ca0634a0d82d0805702643a28047037a065c0c7858b0f01009e0398128804b1d142808673038206ec7789191019618e200ec003000200642ad801d112a)) (q (ReplayFast.packedGroup 4 0x40d480090002000c00580190f96101c0038581002e30a46948761043a00040068009000600142038d7125c21b0409240178002003400c87af000e16042038017001201cc04c811d03122c7c07f809e800f002c0048006803300040068025002b0054705800e802f330c2f04015800206a40008003001a101c06680ac801b002400086348017002400180011129002600081a9000a000c000800b0b86007c318800d0de2182c00485810d6e071a004c001001a007c0048630801b003c00b8001035200043d7801f0c6211f400680150b02000c0028c17003500560008009801e00240ca84cf16ba004ea7085c2801b003c000801f0c621ebc00494e10b8600340108580801b003c00486cb01023bc40b28183038500260008003080e004c2f0800d002a00040d4800f000200246a885c3003e18c4006811716ba133a00acc090b01004e00180010026160400688d7080d004e00081a90002003c00680091aa2170c10f80990ce606346f08202801b05c40078017001300040018407102600542c0889f000200542c08407002617840048405001a170c65a86b3003200740d4401980021ebc8478581003218c200ec00f0e960334026938f0652055a006c0010352000400780030b02101c2f086ff0012101444580590f9230a404887c1003a) (q (ReplayFast.packedGroup 2 0x5c06b8c29082628a45f58c9b2172066c7cf81248017003c0068001002e001c06b8c2929c2170c00a8631022e133c1e6908f0c2a104c66886fb001621ec126834912fe2524006800317d6326c0cd86c300d202ea005c0090002002c0068a290d96334437690870d51005e000800d002a18c475a87ae800f) (ReplayFast.packedGroup 1 0x34000800f0006001c0088012800700040068009000a000c00c8407000e28a46b892e10d7a1aec022400782e200240008005000600340058581000e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473857 : (runProg 6 (evenMask 217) (s2473857,get4 s2473857 0) p2473857).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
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
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h44 h52 h56 h58 h59 h61 h63 h89 h105 h112 h120 h122 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u64 := (R u128 Z3264 128)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2473857 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u56 Z2754 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z811 1),Z3951,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1419,(R Z2060 u120 120)⟩,⟨⟨(R u7 Z285 7),(R u121 Z2936 121),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z954,Z4029,Z954,Z954⟩,(R u63 Z1550 63),(R u112 Z2267 112)⟩,⟨⟨Z471,Z3415,Z471,Z471⟩,⟨(R u70 Z1097 70),Z4111,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1733,(R u112 Z2410 112)⟩,⟨⟨(R Z628 u69 69),Z3749,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1294 u58 58) u154 154),(R Z1876 u5 5),(R Z2593 u122 122)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2778,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z863,Z3969,Z863,Z863⟩,(R (R Z1451 u61 61) u157 157),(R (R (R Z2140 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3102 u122 122),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z986,Z4049,Z986,Z986⟩,Z1614,Z2304⟩,⟨⟨Z504,Z3495,Z504,Z504⟩,⟨(R u71 Z1139 71),Z4135,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1769,(R u128 (R u112 Z2473 112) 128)⟩,⟨⟨(R u70 Z667 70),Z3897,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1339,(R u6 Z1912 6),Z2630⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u63 (R u56 Z2811 56) 63),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z896,(R Z3989 u32 32),Z896,Z896⟩,Z1488,Z2185⟩,⟨⟨(R u1 Z383 1),(R u128 (R u112 Z3302 112) 128),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1027 u5 5),Z4068,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1650 1),Z2348⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3582,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1190,Z1798,Z2511⟩,⟨⟨(R u7 Z703 7),(R Z3913 u32 32),(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1372 u89 89),(R u70 Z1950 70),Z2687⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R Z2856 u120 120) u127 127),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z926,Z4009,Z926,Z926⟩,Z1518,Z2251⟩,⟨⟨Z440,Z3352,Z440,Z440⟩,⟨(R Z1056 u69 69),(R Z4090 u32 32),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1701,(R u112 Z2368 112)⟩,⟨⟨Z577,Z3641,Z577,Z577⟩,(R u57 Z1235 57),Z1832,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u112 Z772 112),Z3933,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1403,(R u71 Z1994 71),(R (R Z2724 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2758,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z828 65),Z3955,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1423,(R u57 Z2074 57)⟩,⟨⟨(R u7 Z295 7),(R u121 Z3029 121),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z965,Z4034,Z965,Z965⟩,Z1561,Z2276⟩,⟨⟨Z477,Z3425,Z477,Z477⟩,⟨(R u70 Z1103 70),Z4117,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1743,Z2419⟩,⟨⟨Z633,Z3756,Z633,Z633⟩,Z1312,Z1883,Z2613⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2787,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z872,Z3975,Z872,Z872⟩,Z1456,Z2154⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z993,Z4053,Z993,Z993⟩,(R u128 Z1620 128),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z512,Z3505,Z512,Z512⟩,⟨(R u71 Z1148 71),Z4148,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1775,(R u128 (R u112 Z2480 112) 128)⟩,⟨⟨(R u70 Z674 70),Z3901,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1347 u59 59) u155 155),(R u6 Z1920 6),Z2641⟩⟩,⟨⟨⟨Z141,(R u63 (R u56 Z2815 56) 63),Z141,Z141⟩,⟨Z900,Z3993,Z900,Z900⟩,Z1500,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨(R u65 Z399 65),(R u128 (R (R Z3312 u120 120) u127 127) 128),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1034,Z4074,Z1034,Z1034⟩,(R Z1661 u161 161),(R Z2355 u48 48)⟩,⟨⟨Z554,Z3602,Z554,Z554⟩,(R Z1212 u120 120),Z1806,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z717 71),Z3917,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1378,(R u7 Z1965 7),(R Z2694 u120 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u56 Z2869 56),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z933,Z4015,Z933,Z933⟩,Z1523,(R u112 Z2255 112)⟩,⟨⟨Z448,Z3373,Z448,Z448⟩,⟨(R u6 Z1067 6),(R Z4095 u32 32),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1710,Z2374⟩,⟨⟨(R Z601 u5 5),Z3651,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1271,Z1839,Z2570⟩,⟨⟨(R u112 Z781 112),Z3939,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1407,(R u71 Z2002 71),Z2730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2762,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z840 u89 89),Z3959,(R Z840 u89 89),(R Z840 u89 89)⟩,Z1427,(R u57 Z2081 57)⟩,⟨⟨(R u71 Z302 71),(R Z3050 u127 127),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R (R Z976 u52 52) u148 148),Z4038,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,Z1566,Z2281⟩,⟨⟨Z484,Z3445,Z484,Z484⟩,⟨(R u7 Z1118 7),Z4123,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1748,(R u128 (R u112 Z2464 112) 128)⟩,⟨⟨(R u6 Z644 6),Z3773,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1319 u89 89) u122 122),Z1890,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z2800 u120 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z878,Z3981,Z878,Z878⟩,(R (R Z1476 u89 89) u125 125),(R Z2165 u105 105)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u128 Z3199 128),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z999,Z4058,Z999,Z999⟩,(R u128 Z1629 128),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z521,Z3524,Z521,Z521⟩,⟨(R u71 Z1155 71),Z4155,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1783,(R u57 Z2493 57)⟩,⟨⟨Z682,Z3905,Z682,Z682⟩,Z1358,(R u6 Z1925 6),Z2645⟩⟩,⟨⟨⟨Z164,(R u63 Z2820 63),Z164,Z164⟩,⟨Z907,Z3997,Z907,Z907⟩,Z1509,Z2215⟩,⟨⟨Z424,Z3320,Z424,Z424⟩,⟨Z1041,Z4079,Z1041,Z1041⟩,(R u65 Z1679 65),(R u112 Z2359 112)⟩,⟨⟨Z562,Z3609,Z562,Z562⟩,(R u57 Z1220 57),(R (R Z1822 u52 52) u164 164),(R u121 Z2531 121)⟩,⟨⟨(R u71 Z727 71),Z3921,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1385,(R u7 Z1974 7),(R Z2699 u120 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R u56 (R Z2882 u52 52) 56) u184 184),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z942,(R Z4019 u32 32),Z942,Z942⟩,Z1529,Z2259⟩,⟨⟨Z454,Z3380,Z454,Z454⟩,⟨(R u6 Z1074 6),(R Z4100 u32 32),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1720,(R u63 Z2394 63)⟩,⟨⟨Z612,Z3668,Z612,Z612⟩,Z1277,Z1848,Z2579⟩,⟨⟨(R u1 Z795 1),Z3943,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1411,Z2011,Z2742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u56 Z2767 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z854,Z3965,Z854,Z854⟩,Z1431,Z2124⟩,⟨⟨(R u71 Z310 71),Z3087,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z981,Z4043,Z981,Z981⟩,(R Z1583 u127 127),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z496,Z3472,Z496,Z496⟩,⟨(R u7 Z1127 7),Z4129,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1754,(R u112 Z2468 112)⟩,⟨⟨(R u6 Z651 6),Z3866,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1327,(R Z1901 u69 69),Z2625⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2805 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z886,Z3985,Z886,Z886⟩,(R (R Z1480 u89 89) u125 125),(R Z2169 u122 122)⟩,⟨⟨(R u1 Z373 1),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1003,(R Z4064 u32 32),Z1003,Z1003⟩,Z1640,Z2336⟩,⟨⟨Z526,Z3550,Z526,Z526⟩,⟨(R u56 Z1167 56),Z4165,(R u56 Z1167 56),(R u56 Z1167 56)⟩,Z1794,(R u57 Z2502 57)⟩,⟨⟨(R u7 Z695 7),Z3909,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1368,(R u70 Z1941 70),Z2677⟩⟩,⟨⟨⟨Z190,Z2844,Z190,Z190⟩,⟨Z919,Z4003,Z919,Z919⟩,Z1513,(R Z2220 u105 105)⟩,⟨⟨Z431,Z3326,Z431,Z431⟩,⟨(R Z1051 u69 69),Z4084,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1695,Z2363⟩,⟨⟨Z569,Z3632,Z569,Z569⟩,(R u57 Z1229 57),Z1826,Z2548⟩,⟨⟨Z735,Z3927,Z735,Z735⟩,Z1395,(R Z1979 u167 167),Z2712⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z2926 57),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z949,Z4023,Z949,Z949⟩,Z1533,Z2263⟩,⟨⟨Z463,Z3386,Z463,Z463⟩,⟨(R u70 Z1089 70),Z4106,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1725,(R u63 Z2399 63)⟩,⟨⟨Z619,Z3696,Z619,Z619⟩,Z1286,Z1852,(R Z2588 u122 122)⟩,⟨⟨(R u1 Z804 1),Z3947,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1415,Z2038,(R Z2750 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u56 Z2755 56),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z814 u145 145),Z3952,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1420,(R u57 Z2067 57)⟩,⟨⟨(R u7 Z286 7),(R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u125 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z957,Z4030,Z957,Z957⟩,(R u63 Z1552 63),(R u112 Z2268 112)⟩,⟨⟨Z472,Z3417,Z472,Z472⟩,⟨(R u70 Z1099 70),Z4113,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1736,(R u112 Z2412 112)⟩,⟨⟨(R Z630 u69 69),Z3750,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1295 u58 58) u154 154),Z1879,Z2594⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2784,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z866,Z3970,Z866,Z866⟩,(R (R Z1452 u61 61) u157 157),(R (R (R Z2141 u44 44) u58 58) u170 170)⟩,⟨⟨Z315,Z3158,Z315,Z315⟩,⟨Z989,(R Z4050 u32 32),Z989,Z989⟩,Z1616,Z2306⟩,⟨⟨Z506,Z3498,Z506,Z506⟩,⟨(R u71 Z1142 71),Z4137,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1772,(R u128 (R u112 Z2475 112) 128)⟩,⟨⟨(R u70 Z668 70),Z3898,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1344 u59 59) u155 155),(R u6 Z1914 6),Z2637⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u56 Z2812 56),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z897,(R Z3990 u32 32),Z897,Z897⟩,Z1490,Z2188⟩,⟨⟨(R u1 Z386 1),(R u128 Z3303 128),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1028 u5 5),Z4070,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u1 Z1653 1),(R Z2351 u48 48)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3586,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1191,Z1799,(R u121 Z2516 121)⟩,⟨⟨(R u7 Z704 7),(R Z3914 u32 32),(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1374 u89 89),(R u70 Z1951 70),Z2688⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z2857 u120 120) u127 127),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z928,Z4010,Z928,Z928⟩,Z1519,Z2252⟩,⟨⟨Z442,Z3353,Z442,Z442⟩,⟨Z1057,(R Z4091 u32 32),Z1057,Z1057⟩,Z1704,(R u112 Z2369 112)⟩,⟨⟨Z578,Z3642,Z578,Z578⟩,Z1237,Z1833,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u112 Z775 112),Z3934,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1404,(R u71 Z1997 71),(R (R Z2725 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2759,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z830 65),Z3956,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1424,(R u57 Z2076 57)⟩,⟨⟨(R u7 Z297 7),(R u121 Z3039 121),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z972 u148 148),(R Z4035 u32 32),(R Z972 u148 148),(R Z972 u148 148)⟩,Z1562,Z2277⟩,⟨⟨Z478,Z3427,Z478,Z478⟩,⟨Z1105,Z4118,Z1105,Z1105⟩,Z1744,Z2421⟩,⟨⟨(R u6 Z638 6),Z3757,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1316 u89 89),Z1884,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2788,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z873,Z3976,Z873,Z873⟩,Z1457,Z2158⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z995,Z4054,Z995,Z995⟩,(R u128 Z1623 128),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z513,Z3517,Z513,Z513⟩,⟨(R u71 Z1150 71),Z4150,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1777,(R u112 Z2483 112)⟩,⟨⟨(R u70 Z676 70),Z3902,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1348 u59 59) u155 155),(R u6 Z1921 6),Z2642⟩⟩,⟨⟨⟨Z161,(R u63 Z2817 63),Z161,Z161⟩,⟨Z902,Z3994,Z902,Z902⟩,(R Z1502 u32 32),(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u65 Z405 65),Z3317,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1035,Z4075,Z1035,Z1035⟩,(R u65 Z1670 65),(R u112 Z2356 112)⟩,⟨⟨Z555,Z3603,Z555,Z555⟩,(R Z1213 u120 120),Z1812,(R u121 Z2525 121)⟩,⟨⟨(R u71 Z720 71),Z3918,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1379,(R u7 Z1967 7),(R Z2695 u120 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u56 Z2875 56),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z935,Z4016,Z935,Z935⟩,Z1525,(R u112 Z2256 112)⟩,⟨⟨Z450,Z3375,Z450,Z450⟩,⟨(R u6 Z1069 6),(R Z4096 u32 32),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1715,Z2380⟩,⟨⟨(R Z602 u5 5),Z3661,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1272,Z1841,Z2571⟩,⟨⟨(R u112 Z784 112),Z3940,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1408,(R u71 Z2003 71),Z2736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u56 Z2764 56),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z845,Z3960,Z845,Z845⟩,Z1428,(R u57 Z2083 57)⟩,⟨⟨(R u71 Z303 71),Z3052,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R (R Z977 u52 52) u148 148),Z4039,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,Z1571,Z2283⟩,⟨⟨Z490,Z3446,Z490,Z490⟩,⟨(R u7 Z1120 7),Z4125,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1749,(R u112 Z2465 112)⟩,⟨⟨(R u6 Z647 6),Z3816,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1320 u89 89) u122 122),Z1892,(R (R Z2620 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z2801 u120 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z880,Z3982,Z880,Z880⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2166 u105 105) u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z3209 u122 122) u125 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1000,Z4060,Z1000,Z1000⟩,(R u128 Z1632 128),Z2329⟩,⟨⟨Z522,Z3545,Z522,Z522⟩,⟨(R u71 Z1156 71),Z4156,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1784,(R u57 Z2496 57)⟩,⟨⟨Z686,Z3906,Z686,Z686⟩,Z1365,(R u70 Z1935 70),Z2646⟩⟩,⟨⟨⟨Z187,(R u63 Z2821 63),Z187,Z187⟩,⟨Z911,Z3998,Z911,Z911⟩,Z1510,(R Z2217 u105 105)⟩,⟨⟨Z425,Z3321,Z425,Z425⟩,⟨Z1043,Z4080,Z1043,Z1043⟩,(R u65 Z1682 65),Z2360⟩,⟨⟨Z564,Z3610,Z564,Z564⟩,(R u57 Z1223 57),(R (R (R Z1823 u44 44) u52 52) u164 164),(R u121 Z2532 121)⟩,⟨⟨(R u71 Z729 71),Z3922,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1389,(R u7 Z1976 7),Z2700⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R u56 Z2883 56) u64 64) u184 184),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z945,Z4020,Z945,Z945⟩,Z1530,(R u112 Z2260 112)⟩,⟨⟨Z457,Z3382,Z457,Z457⟩,⟨(R u6 Z1076 6),Z4102,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1721,Z2395⟩,⟨⟨Z613,Z3670,Z613,Z613⟩,Z1280,Z1849,Z2580⟩,⟨⟨(R u1 Z798 1),Z3944,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1412,(R u56 Z2017 56),Z2745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u56 Z2768 56),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z856,Z3966,Z856,Z856⟩,Z1439,Z2126⟩,⟨⟨(R u71 Z311 71),(R u128 Z3095 128),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z982,Z4045,Z982,Z982⟩,(R Z1584 u127 127),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z500,Z3488,Z500,Z500⟩,⟨(R u7 Z1129 7),Z4130,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1760,(R u128 (R u112 Z2469 112) 128)⟩,⟨⟨(R u6 Z653 6),Z3868,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1328,(R Z1902 u69 69),Z2627⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2806,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z889,Z3986,Z889,Z889⟩,Z1481,Z2170⟩,⟨⟨(R u1 Z377 1),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1004,Z4065,Z1004,Z1004⟩,(R u1 Z1644 1),Z2337⟩,⟨⟨Z527,Z3551,Z527,Z527⟩,(R u56 Z1170 56),Z1795,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z697 7),Z3910,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1369 u89 89),(R u70 Z1944 70),Z2681⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2845,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z921,Z4004,Z921,Z921⟩,Z1514,Z2221⟩,⟨⟨Z433,Z3327,Z433,Z433⟩,⟨(R Z1053 u69 69),Z4085,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1696,Z2365⟩,⟨⟨Z574,Z3633,Z574,Z574⟩,(R u57 Z1231 57),Z1828,Z2551⟩,⟨⟨Z739,Z3928,Z739,Z739⟩,(R Z1396 u32 32),(R u71 Z1988 71),Z2713⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z2927 57),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z950,Z4025,Z950,Z950⟩,Z1534,Z2264⟩,⟨⟨Z466,Z3388,Z466,Z466⟩,⟨(R u70 Z1091 70),Z4107,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1727,(R u63 Z2401 63)⟩,⟨⟨Z622,Z3742,Z622,Z622⟩,(R (R Z1291 u58 58) u154 154),Z1863,(R Z2589 u122 122)⟩,⟨⟨(R u1 Z806 1),Z3948,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1416,(R u112 Z2039 112),(R Z2751 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u56 Z2756 56),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z821 65),(R Z3953 u32 32),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1421,(R u57 Z2070 57)⟩,⟨⟨(R u7 Z287 7),(R u121 Z3027 121),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z962,Z4032,Z962,Z962⟩,(R u63 Z1553 63),Z2269⟩,⟨⟨Z473,Z3422,Z473,Z473⟩,⟨(R u70 Z1100 70),Z4114,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1741,(R u112 Z2413 112)⟩,⟨⟨(R Z631 u69 69),Z3752,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1306,Z1880,Z2606⟩⟩,⟨⟨⟨Z35,Z2785,Z35,Z35⟩,⟨Z868,Z3973,Z868,Z868⟩,(R (R Z1453 u61 61) u157 157),(R (R Z2142 u58 58) u170 170)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3178,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z990,Z4051,Z990,Z990⟩,(R u128 Z1617 128),Z2311⟩,⟨⟨Z507,Z3500,Z507,Z507⟩,⟨(R u71 Z1144 71),Z4138,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1773,(R u128 (R u112 Z2477 112) 128)⟩,⟨⟨(R u70 Z670 70),Z3899,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1345 u59 59) u155 155),(R u6 Z1915 6),Z2638⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u56 Z2813 56),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z898,Z3991,Z898,Z898⟩,Z1491,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨(R Z391 u137 137),(R u128 (R u112 Z3306 112) 128),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1031,Z4071,Z1031,Z1031⟩,(R u1 Z1655 1),(R Z2352 u48 48)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3598,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1194,Z1800,(R u121 Z2519 121)⟩,⟨⟨(R u7 Z706 7),Z3915,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1375,Z1952,Z2689⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u56 Z2862 56),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z929,Z4011,Z929,Z929⟩,Z1520,Z2253⟩,⟨⟨Z443,Z3357,Z443,Z443⟩,⟨(R u6 Z1063 6),(R Z4092 u32 32),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1705,(R u112 Z2371 112)⟩,⟨⟨Z579,Z3644,Z579,Z579⟩,Z1269,Z1835,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z777,Z3935,Z777,Z777⟩,Z1405,(R u71 Z1999 71),(R (R Z2726 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2760,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z834 65),Z3957,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1425,(R u57 Z2078 57)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u121 Z3040 121),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R (R Z973 u52 52) u148 148),Z4036,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1563,Z2278⟩,⟨⟨Z480,Z3441,Z480,Z480⟩,⟨Z1110,Z4120,Z1110,Z1110⟩,Z1745,(R Z2434 u127 127)⟩,⟨⟨(R u6 Z641 6),Z3767,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1317 u89 89) u122 122),Z1886,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2796,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z875,Z3979,Z875,Z875⟩,Z1462,Z2161⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z996,Z4056,Z996,Z996⟩,(R u128 Z1626 128),(R Z2326 u125 125)⟩,⟨⟨Z516,Z3519,Z516,Z516⟩,⟨(R u71 Z1152 71),Z4151,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1778,Z2488⟩,⟨⟨(R u70 Z677 70),Z3903,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1354,(R u6 Z1923 6),Z2643⟩⟩,⟨⟨⟨Z162,Z2818,Z162,Z162⟩,⟨Z903,Z3995,Z903,Z903⟩,(R Z1505 u32 32),Z2201⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3318,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1037,(R Z4077 u32 32),Z1037,Z1037⟩,(R u65 Z1673 65),(R u112 Z2357 112)⟩,⟨⟨Z556,Z3606,Z556,Z556⟩,(R Z1214 u120 120),(R (R (R Z1820 u44 44) u52 52) u164 164),(R u121 Z2528 121)⟩,⟨⟨(R u71 Z723 71),Z3919,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1383,(R u7 Z1968 7),(R Z2696 u120 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z937,Z4017,Z937,Z937⟩,Z1526,Z2257⟩,⟨⟨Z451,Z3376,Z451,Z451⟩,⟨(R u6 Z1071 6),(R Z4097 u32 32),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1716,Z2382⟩,⟨⟨Z609,Z3663,Z609,Z609⟩,Z1274,Z1846,Z2573⟩,⟨⟨Z786,Z3941,Z786,Z786⟩,Z1409,(R u71 Z2004 71),Z2738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u56 Z2765 56),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z847,Z3961,Z847,Z847⟩,Z1429,Z2117⟩,⟨⟨(R u71 Z308 71),(R u128 Z3083 128),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z978,Z4041,Z978,Z978⟩,Z1572,Z2287⟩,⟨⟨Z493,Z3469,Z493,Z493⟩,⟨(R u7 Z1124 7),Z4126,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1751,(R u112 Z2466 112)⟩,⟨⟨(R u6 Z648 6),Z3823,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1321 u122 122),Z1895,Z2623⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z2802 u120 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z882,Z3983,Z882,Z882⟩,(R Z1478 u125 125),(R (R Z2167 u105 105) u122 122)⟩,⟨⟨Z368,(R u63 Z3231 63),Z368,Z368⟩,⟨Z1001,Z4061,Z1001,Z1001⟩,(R u128 Z1633 128),Z2334⟩,⟨⟨Z524,Z3546,Z524,Z524⟩,⟨Z1158,Z4159,Z1158,Z1158⟩,Z1786,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z691 7),Z3907,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1366,(R u70 Z1938 70),Z2675⟩⟩,⟨⟨⟨Z188,(R u63 Z2823 63),Z188,Z188⟩,⟨Z913,Z4001,Z913,Z913⟩,Z1511,(R Z2218 u105 105)⟩,⟨⟨Z427,Z3323,Z427,Z427⟩,⟨Z1045,Z4081,Z1045,Z1045⟩,(R Z1687 u105 105),Z2361⟩,⟨⟨Z565,Z3611,Z565,Z565⟩,(R u57 Z1225 57),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2537⟩,⟨⟨(R u71 Z730 71),Z3925,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1390,(R u7 Z1977 7),Z2704⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z947,Z4021,Z947,Z947⟩,Z1531,(R u112 Z2261 112)⟩,⟨⟨Z459,Z3384,Z459,Z459⟩,⟨(R u6 Z1077 6),Z4103,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1722,(R u63 Z2396 63)⟩,⟨⟨Z616,Z3689,Z616,Z616⟩,Z1281,Z1850,Z2583⟩,⟨⟨(R u1 Z800 1),Z3945,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1413,(R u56 Z2023 56),(R Z2747 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2770,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z858,Z3967,Z858,Z858⟩,Z1440,Z2135⟩,⟨⟨(R u71 Z312 71),(R u128 Z3096 128),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z983,Z4046,Z983,Z983⟩,(R Z1585 u127 127),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z501,Z3489,Z501,Z501⟩,⟨(R u7 Z1130 7),Z4133,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1763,(R u128 (R u112 Z2471 112) 128)⟩,⟨⟨(R u70 Z661 70),Z3895,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1333,Z1905,Z2628⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u56 Z2807 56),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z892,Z3987,Z892,Z892⟩,Z1486,Z2181⟩,⟨⟨(R u1 Z379 1),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1022,Z4066,Z1022,Z1022⟩,(R u1 Z1647 1),Z2339⟩,⟨⟨Z529,Z3559,Z529,Z529⟩,(R u56 Z1176 56),Z1796,(R u57 Z2505 57)⟩,⟨⟨(R u7 Z700 7),Z3911,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1370 u89 89),(R u70 Z1947 70),Z2682⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z2853 u120 120) u127 127),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z924,Z4005,Z924,Z924⟩,Z1516,(R Z2222 u105 105)⟩,⟨⟨Z434,Z3328,Z434,Z434⟩,⟨(R Z1054 u69 69),Z4087,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1698,(R u112 Z2366 112)⟩,⟨⟨Z575,Z3635,Z575,Z575⟩,(R u57 Z1232 57),Z1829,Z2560⟩,⟨⟨(R (R Z763 u32 32) u48 48),Z3929,(R (R Z763 u32 32) u48 48),(R (R Z763 u32 32) u48 48)⟩,(R Z1400 u32 32),(R u71 Z1991 71),(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z2928 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z951,Z4026,Z951,Z951⟩,(R u63 Z1547 63),Z2265⟩,⟨⟨Z468,Z3390,Z468,Z468⟩,⟨(R u70 Z1093 70),Z4108,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1730,(R Z2404 u48 48)⟩,⟨⟨Z625,Z3743,Z625,Z625⟩,(R (R Z1292 u58 58) u154 154),(R Z1874 u5 5),(R Z2591 u122 122)⟩,⟨⟨(R u1 Z808 1),Z3949,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1417,(R u112 Z2042 112),(R Z2752 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u56 Z2757 56),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z824 65),(R Z3954 u32 32),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1422,(R u57 Z2072 57)⟩,⟨⟨(R u7 Z292 7),(R u121 Z3028 121),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z963,Z4033,Z963,Z963⟩,(R Z1555 u32 32),Z2273⟩,⟨⟨Z474,Z3424,Z474,Z474⟩,⟨(R u70 Z1102 70),Z4116,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1742,(R u112 Z2415 112)⟩,⟨⟨(R Z632 u69 69),Z3754,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1307,Z1881,Z2610⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2786,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z870,Z3974,Z870,Z870⟩,(R (R Z1454 u61 61) u157 157),(R (R (R Z2143 u44 44) u58 58) u170 170)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z992,Z4052,Z992,Z992⟩,Z1618,Z2317⟩,⟨⟨Z510,Z3501,Z510,Z510⟩,⟨(R u71 Z1146 71),Z4147,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1774,(R u128 (R u112 Z2478 112) 128)⟩,⟨⟨(R u70 Z673 70),Z3900,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1346 u59 59) u155 155),(R u6 Z1918 6),Z2640⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u63 (R u56 Z2814 56) 63),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z899,Z3992,Z899,Z899⟩,Z1499,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨(R u65 Z396 65),(R u128 (R u112 Z3309 112) 128),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1032,Z4072,Z1032,Z1032⟩,(R u1 Z1656 1),(R Z2353 u48 48)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3599,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1200,Z1803,(R u121 Z2522 121)⟩,⟨⟨(R u71 Z714 71),Z3916,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1377,Z1958,Z2693⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u56 Z2863 56),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z931,Z4012,Z931,Z931⟩,Z1522,(R u112 Z2254 112)⟩,⟨⟨Z446,Z3372,Z446,Z446⟩,⟨(R u6 Z1065 6),(R Z4093 u32 32),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1707,Z2372⟩,⟨⟨Z580,Z3645,Z580,Z580⟩,Z1270,Z1837,Z2568⟩,⟨⟨(R u112 Z778 112),Z3936,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1406,(R u71 Z2000 71),Z2729⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2761,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z837 65),Z3958,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1426,(R u57 Z2080 57)⟩,⟨⟨(R u71 Z301 71),(R u121 Z3041 121),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R (R Z975 u52 52) u148 148),Z4037,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,Z1565,Z2280⟩,⟨⟨Z481,Z3443,Z481,Z481⟩,⟨(R u7 Z1116 7),Z4121,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1746,(R u112 Z2463 112)⟩,⟨⟨(R u6 Z642 6),Z3769,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1318 u89 89) u122 122),Z1889,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2797,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z876,Z3980,Z876,Z876⟩,Z1468,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u128 Z3198 128),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z998,Z4057,Z998,Z998⟩,(R u128 Z1628 128),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z519,Z3521,Z519,Z519⟩,⟨(R u71 Z1153 71),Z4153,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1780,(R u57 Z2490 57)⟩,⟨⟨(R u70 Z679 70),Z3904,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1356,(R u6 Z1924 6),Z2644⟩⟩,⟨⟨⟨Z163,Z2819,Z163,Z163⟩,⟨Z905,Z3996,Z905,Z905⟩,Z1508,Z2214⟩,⟨⟨Z421,Z3319,Z421,Z421⟩,⟨Z1039,Z4078,Z1039,Z1039⟩,(R u65 Z1676 65),(R u112 Z2358 112)⟩,⟨⟨Z557,Z3608,Z557,Z557⟩,(R Z1215 u120 120),(R (R Z1821 u44 44) u164 164),(R u121 Z2529 121)⟩,⟨⟨(R u71 Z726 71),Z3920,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1384,(R u7 Z1973 7),(R Z2698 u120 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z939,Z4018,Z939,Z939⟩,Z1528,Z2258⟩,⟨⟨Z453,Z3378,Z453,Z453⟩,⟨(R u6 Z1073 6),(R Z4099 u32 32),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1718,Z2393⟩,⟨⟨Z610,Z3665,Z610,Z610⟩,Z1275,Z1847,Z2577⟩,⟨⟨Z792,Z3942,Z792,Z792⟩,Z1410,Z2005,Z2739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u56 Z2766 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z849,Z3962,Z849,Z849⟩,Z1430,Z2122⟩,⟨⟨(R u71 Z309 71),Z3086,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z979,Z4042,Z979,Z979⟩,(R Z1582 u127 127),Z2289⟩,⟨⟨Z495,Z3470,Z495,Z495⟩,⟨(R u7 Z1126 7),Z4127,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1752,(R u128 (R u112 Z2467 112) 128)⟩,⟨⟨(R u6 Z650 6),Z3854,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1322,(R Z1900 u69 69),Z2624⟩⟩,⟨⟨⟨Z88,(R Z2803 u120 120),Z88,Z88⟩,⟨Z884,Z3984,Z884,Z884⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u1 Z370 1),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1002,Z4063,Z1002,Z1002⟩,Z1634,Z2335⟩,⟨⟨Z525,Z3547,Z525,Z525⟩,⟨Z1163,Z4160,Z1163,Z1163⟩,Z1789,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z694 7),Z3908,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1367,(R u70 Z1940 70),Z2676⟩⟩,⟨⟨⟨Z189,(R u63 Z2824 63),Z189,Z189⟩,⟨Z916,Z4002,Z916,Z916⟩,Z1512,(R Z2219 u105 105)⟩,⟨⟨Z428,Z3325,Z428,Z428⟩,⟨Z1048,Z4083,Z1048,Z1048⟩,Z1693,Z2362⟩,⟨⟨Z568,Z3613,Z568,Z568⟩,(R u57 Z1226 57),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2541⟩,⟨⟨(R u71 Z732 71),Z3926,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1391,(R u7 Z1978 7),Z2707⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z948,Z4022,Z948,Z948⟩,Z1532,(R u112 Z2262 112)⟩,⟨⟨Z460,Z3385,Z460,Z460⟩,⟨(R u70 Z1086 70),Z4104,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1724,(R u63 Z2398 63)⟩,⟨⟨Z618,Z3690,Z618,Z618⟩,Z1283,Z1851,Z2586⟩,⟨⟨(R u1 Z802 1),Z3946,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1414,(R Z2033 u48 48),(R Z2748 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2771,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z860,Z3968,Z860,Z860⟩,(R (R Z1450 u61 61) u157 157),(R (R (R Z2138 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z313 71),(R u128 Z3097 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z984,Z4048,Z984,Z984⟩,(R Z1586 u127 127),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z503,Z3491,Z503,Z503⟩,⟨(R Z1132 u151 151),Z4134,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1768,(R u112 Z2472 112)⟩,⟨⟨(R u70 Z664 70),Z3896,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1334,(R u6 Z1909 6),Z2629⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u63 (R u56 Z2808 56) 63),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z894,Z3988,Z894,Z894⟩,Z1487,Z2183⟩,⟨⟨(R u1 Z382 1),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1025 u5 5),Z4067,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1649 1),Z2346⟩,⟨⟨Z530,Z3581,Z530,Z530⟩,(R Z1184 u32 32),Z1797,(R u57 Z2506 57)⟩,⟨⟨(R u7 Z701 7),Z3912,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1371 u89 89),(R u70 Z1949 70),Z2683⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z2854 u120 120) u127 127),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z925,Z4006,Z925,Z925⟩,Z1517,(R u112 Z2250 112)⟩,⟨⟨Z437,Z3351,Z437,Z437⟩,⟨(R Z1055 u69 69),Z4088,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1699,(R u112 Z2367 112)⟩,⟨⟨Z576,Z3639,Z576,Z576⟩,(R u57 Z1234 57),Z1831,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z771,Z3930,Z771,Z771⟩,Z1402,(R u71 Z1993 71),(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z952,Z4027,Z952,Z952⟩,(R u63 Z1549 63),(R u112 Z2266 112)⟩,⟨⟨Z469,Z3413,Z469,Z469⟩,⟨(R u70 Z1095 70),Z4110,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1731,(R u112 Z2409 112)⟩,⟨⟨(R Z627 u69 69),Z3746,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1293 u58 58) u154 154),(R Z1875 u5 5),(R Z2592 u122 122)⟩,⟨⟨(R u1 Z809 1),Z3950,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1418,(R u112 Z2048 112),Z2753⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473857 ok2473857)
