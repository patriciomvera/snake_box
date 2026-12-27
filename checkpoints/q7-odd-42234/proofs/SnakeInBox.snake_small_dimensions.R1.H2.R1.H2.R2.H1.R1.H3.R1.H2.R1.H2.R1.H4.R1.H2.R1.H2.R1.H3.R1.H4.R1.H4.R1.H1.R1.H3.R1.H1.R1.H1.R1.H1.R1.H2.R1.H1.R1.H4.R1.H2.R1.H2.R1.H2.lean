import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2458313 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3187075) (lf 155655) (lf 155655)) (lf 828759099802173604) (lf 1053955576194228418) (lf 1071986469458690218)) (node (node (lf 1695919) (lf 14630838362) (lf 1695919) (lf 1695919)) (lf 3288703017) (lf 14430134467) (lf 1153052362329948336)) (node (node (lf 101715094462613) (lf 119859250413626) (lf 101715094462613) (lf 101715094462613)) (lf 4094124061) (lf 12765570287405265141786) (lf 3547567)) (node (lf 14966579351) (lf 125907840311491) (lf 6913024035) (lf 3342663))) (node (node (node (lf 873787397950718084) (lf 57349) (lf 873787397950718084) (lf 873787397950718084)) (lf 129204227498147) (lf 14832738501) (lf 15906726093)) (node (node (lf 3422740499) (lf 11275477032) (lf 3422740499) (lf 3422740499)) (lf 12617810068) (lf 121510599237781) (lf 2072701)) (node (node (lf 102815008792731) (lf 117661971955796) (lf 102815008792731) (lf 102815008792731)) (lf 8523341883) (lf 139103053717709) (lf 3277077)) (node (lf 3422904355) (lf 98531217785703672605851654) (lf 13134568224772871192612) (lf 3359063))) (node (node (node (lf 1630343) (lf 14362386518) (lf 1630343) (lf 1630343)) (lf 7315365933) (lf 16040730831) (lf 61030076833871)) (node (node (lf 10268876947) (lf 16643981329) (lf 10268876947) (lf 10268876947)) (lf 1405189058262794264) (lf 122610110881991) (lf 69826438225983)) (node (node (lf 2214830101) (lf 126458467762266) (lf 2214830101) (lf 2214830101)) (lf 4094042145) (lf 8523603999) (lf 3359011)) (node (lf 125905692565667) (lf 1646665) (lf 131407143297191) (lf 3539297))) (node (node (node (lf 1679533) (lf 1187847) (lf 1679533) (lf 1679533)) (lf 7449600047) (lf 941365585509941392) (lf 140203773485287)) (node (node (lf 118207768879251) (lf 138548666662936) (lf 118207768879251) (lf 118207768879251)) (lf 11584834534455804051498) (lf 136903762043033) (lf 17249067261)) (node (node (lf 2214846491) (lf 139653681234026) (lf 2214846491) (lf 2214846491)) (lf 14161600707) (lf 1144036915530088606) (lf 3506491)) (node (lf 11745419427) (lf 1663051) (lf 1925227) (lf 3342701)))) (node (node (node (node (lf 548883) (lf 3416479) (lf 548883) (lf 548883)) (lf 828759099802157192) (lf 5167996997) (lf 1941613)) (node (node (lf 270353) (lf 15436144742) (lf 270353) (lf 270353)) (lf 11879686313) (lf 8043744303020015894674) (lf 811059)) (node (node (lf 7969714099905612644488) (lf 136351925076026) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11658900734477227884572) (lf 121510733439131) (lf 3244301)) (node (lf 2214846493) (lf 125908377215173) (lf 15369789635) (lf 3260747))) (node (node (node (lf 565253) (lf 1187973) (lf 565253) (lf 565253)) (lf 129205167055019) (lf 1695823) (lf 139104127639757)) (node (node (lf 14161191059) (lf 14227767313) (lf 14161191059) (lf 14161191059)) (lf 12416508055) (lf 990910679573217428) (lf 208915598770236)) (node (node (lf 120409073885339) (lf 128657088397396) (lf 120409073885339) (lf 120409073885339)) (lf 12819325103) (lf 1135028616763703452) (lf 3227927)) (node (lf 15235063971) (lf 118211393167559) (lf 130307497435301) (lf 3490135))) (node (node (node (lf 7379382255801213173892) (lf 15301910628) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12684992683) (lf 14966972615) (lf 69826438291535)) (node (node (lf 14295408787) (lf 17046683665) (lf 14295408787) (lf 14295408787)) (lf 12416524441) (lf 118211661586583) (lf 1720444884026638398)) (node (node (lf 10805813403) (lf 139652607492186) (lf 10805813403) (lf 10805813403)) (lf 1441185969645944864) (lf 69825364451359) (lf 3195179)) (node (lf 15369314469) (lf 5436416009) (lf 130857387475110) (lf 3457381))) (node (node (node (lf 647185) (lf 10201653272) (lf 647185) (lf 647185)) (lf 12819243183) (lf 5704933443) (lf 140203773452495)) (node (node (lf 10671546515) (lf 116559507521576) (lf 10671546515) (lf 10671546515)) (lf 11584834533905444192282) (lf 136903761928345) (lf 3162371)) (node (lf 2080595991) (lf 8338874188302428700867) (lf 23623090256) (lf 3350935)) (node (lf 8486285992611741450374) (lf 12175256455500821782594) (lf 59930564976683) (lf 3359091)))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 1335429) (lf 1335429)) (lf 58827831877675) (lf 7315497029) (lf 68726792478797)) (node (node (lf 1319057) (lf 16644104312) (lf 1319057) (lf 1319057)) (lf 1378133375235407890) (lf 1531270608053633044) (lf 1851602)) (node (node (lf 7969822190145161560200) (lf 117661166649416) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 139100906021037) (lf 999920078253801626) (lf 3211535)) (node (lf 270365) (lf 8412670172895966150788) (lf 15504007331) (lf 3260753))) (node (node (node (lf 1613957) (lf 11275378728) (lf 1613957) (lf 1613957)) (lf 1053944579064430763) (lf 7449747535) (lf 15906676909)) (node (node (lf 945840594210685075) (lf 14630469649) (lf 945840594210685075) (lf 945840594210685075)) (lf 12349390998) (lf 1761367) (lf 141304224653501)) (node (node (lf 120409073868947) (lf 119861129461846) (lf 120409073868947) (lf 120409073868947)) (lf 140200551866527) (lf 6376087639) (lf 3424537)) (node (lf 1017906985415508131) (lf 127007486173379) (lf 1062975421309026468) (lf 3440987))) (node (node (node (lf 630801) (lf 15704563818) (lf 630801) (lf 630801)) (lf 15906250925) (lf 1712209) (lf 17114718443)) (node (node (lf 14295474325) (lf 109961363914776) (lf 14295474325) (lf 14295474325)) (lf 16711622825) (lf 972895731106496662) (lf 141304358887615)) (node (node (lf 10805813397) (lf 138553766936676) (lf 10805813397) (lf 10805813397)) (lf 4765294659) (lf 140202699612375) (lf 3162419)) (node (lf 56628003282983) (lf 114912455614601) (lf 6913040425) (lf 3457383))) (node (node (node (lf 1302673) (lf 12483354682) (lf 1302673) (lf 1302673)) (lf 16040452267) (lf 5839151123) (lf 17248936145)) (node (node (lf 7895918115861830975622) (lf 126455112319016) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015911211163) (lf 1117012018962432152) (lf 3227907)) (node (lf 10805829787) (lf 55531042054213) (lf 23622975520) (lf 3506497)) (node (lf 97318121824421) (lf 120410282221763) (lf 13355938164155175485482) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 3441023) (lf 1597575) (lf 1597575)) (lf 96218878664867) (lf 15906480331) (lf 13429720636300764741676)) (node (node (lf 1543675923) (lf 17046757502) (lf 1543675923) (lf 1543675923)) (lf 12684927125) (lf 119311307530389) (lf 17181909208)) (node (node (lf 50031738707987) (lf 128656283091016) (lf 50031738707987) (lf 50031738707987)) (lf 1135011022429847708) (lf 139103053766869) (lf 3326223)) (node (lf 88521290481808) (lf 56630687899719) (lf 1876069) (lf 3424597))) (node (node (node (lf 581639) (lf 13422862408) (lf 581639) (lf 581639)) (lf 3288703013) (lf 7449862223) (lf 139104127590573)) (node (node (lf 46731190542357) (lf 15435874321) (lf 46731190542357) (lf 46731190542357)) (lf 3825541145) (lf 1540282755446259734) (lf 140754468831420)) (node (node (lf 981886983818403986) (lf 136353804124246) (lf 981886983818403986) (lf 981886983818403986)) (lf 4228358201) (lf 6376054863) (lf 3195163)) (node (lf 55528357437477) (lf 8486430125394151096454) (lf 13208364209366475784230) (lf 3408225))) (node (node (node (lf 1417361) (lf 16912523388) (lf 1417361) (lf 1417361)) (lf 8707709976289488486564) (lf 114912858317001) (lf 16040911055)) (node (node (lf 47830836387863) (lf 125354526933016) (lf 47830836387863) (lf 47830836387863)) (lf 33539064487979) (lf 136903762043093) (lf 140754603065534)) (node (node (lf 14832345237) (lf 138553901154406) (lf 14832345237) (lf 14832345237)) (lf 13624713411) (lf 140202699579599) (lf 3211577)) (node (lf 127004935774371) (lf 936859236700815496) (lf 8121000009) (lf 3457387))) (node (node (node (lf 1433735) (lf 14228185172) (lf 1433735) (lf 1433735)) (lf 8781505959783715651750) (lf 14698586323) (lf 17248690353)) (node (node (lf 10330428900450345598996) (lf 139649252048936) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 103366643761306) (lf 1558297154224275530) (lf 3416479)) (node (lf 10671579287) (lf 112713432342723) (lf 6778806339) (lf 3195205)) (node (lf 97318121824393) (lf 129206509461699) (lf 131407411962027) (lf 3449251))))) (node (node (node (node (node (lf 286727) (lf 3219847) (lf 286727) (lf 286727)) (lf 792726454291169416) (lf 1053962173263995074) (lf 1071986469458493610)) (node (node (lf 927837191354318982) (lf 15301640199) (lf 927837191354318982) (lf 927837191354318982)) (lf 11215841098488869093392) (lf 14430134419) (lf 140753461969072)) (node (node (lf 119307280507029) (lf 125356808634426) (lf 119307280507029) (lf 119307280507029)) (lf 8389107771) (lf 122610379350219) (lf 3383707)) (node (lf 14966841503) (lf 125908377182403) (lf 7181459523) (lf 3162443))) (node (node (node (lf 1089541) (lf 1105925) (lf 1089541) (lf 1089541)) (lf 129205167038635) (lf 15906480325) (lf 15906726061)) (node (node (lf 3422773267) (lf 12482723857) (lf 3422773267) (lf 3422773267)) (lf 103366442385556) (lf 119311307415701) (lf 25502392428)) (node (node (lf 120407194837147) (lf 119860995244116) (lf 120407194837147) (lf 120407194837147)) (lf 8523341871) (lf 139103053717661) (lf 3326229)) (node (lf 87650737709102135901454371) (lf 113812943986883) (lf 130307497681093) (lf 3408215))) (node (node (node (lf 40134926082057) (lf 14630469637) (lf 40134926082057) (lf 40134926082057)) (lf 90673421238059478307651620) (lf 13893198023) (lf 61030076833839)) (node (node (lf 117108257235091) (lf 16644186232) (lf 117108257235091) (lf 117108257235091)) (lf 1515689) (lf 122610110881943) (lf 210015244632158)) (node (node (lf 4093911069) (lf 128657491050586) (lf 4093911069) (lf 4093911069)) (lf 11806195463340117327904) (lf 52232909938767) (lf 3227943)) (node (lf 15369281699) (lf 44535120453701) (lf 130857387704518) (lf 3375461))) (node (node (node (lf 918828892453732484) (lf 1105937) (lf 918828892453732484) (lf 918828892453732484)) (lf 91277957943850287122169894) (lf 1728595) (lf 131407411994799)) (node (node (lf 10671562903) (lf 139648178307096) (lf 10671562903) (lf 10671562903)) (lf 11584834534455804051482) (lf 136903762026697) (lf 17249067257)) (node (node (lf 2214846487) (lf 138555109113976) (lf 2214846487) (lf 2214846487)) (lf 15235342531) (lf 1144036915530023070) (lf 3522875)) (node (lf 127005338427555) (lf 58829979623499) (lf 61030211084387) (lf 3285391)))) (node (node (node (node (lf 548899) (lf 3441021) (lf 548899) (lf 548899)) (lf 1400875) (lf 7315497035) (lf 68726792478821)) (node (node (lf 401425) (lf 15704342535) (lf 401425) (lf 401425)) (lf 797232803100295312) (lf 1744981) (lf 679987)) (node (node (lf 7969822190145161576596) (lf 138550948364346) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12685107373) (lf 122610245001371) (lf 3260685)) (node (lf 2214846489) (lf 125908377247941) (lf 15369789603) (lf 3342667))) (node (node (node (lf 1122437) (lf 10200743941) (lf 1122437) (lf 1122437)) (lf 129205167022243) (lf 5436465227) (lf 139104127639725)) (node (node (lf 10403111059) (lf 14228267092) (lf 10403111059) (lf 10403111059)) (lf 12819161239) (lf 972894631594852500) (lf 208915598770236)) (node (node (lf 102815008776339) (lf 136353669906516) (lf 102815008776339) (lf 102815008776339)) (lf 12819325087) (lf 1135028616763637916) (lf 3277079)) (node (lf 11476983971) (lf 127007486189767) (lf 129757741859012) (lf 3539287))) (node (node (node (lf 7379454313395251101828) (lf 15435874309) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906218155) (lf 16040714439) (lf 69826438291503)) (node (node (lf 10537345173) (lf 17046839422) (lf 10537345173) (lf 10537345173)) (lf 16711622825) (lf 122609976533143) (lf 1720444884026638398)) (node (node (lf 10537361557) (lf 126459138850916) (lf 10537361557) (lf 10537361557)) (lf 1441185969377509408) (lf 69825364418639) (lf 3457325)) (node (lf 15369347237) (lf 114912455614661) (lf 1071983720075411622) (lf 3506533))) (node (node (node (lf 647175) (lf 11274616839) (lf 647175) (lf 647175)) (lf 16040468655) (lf 5704933395) (lf 140203773452463)) (node (node (lf 118208171532435) (lf 117659019165736) (lf 118208171532435) (lf 118208171532435)) (lf 105016045559979) (lf 1117012018962530504) (lf 3187075)) (node (lf 4228112411) (lf 1613893) (lf 23623090208) (lf 3375425)) (node (lf 1384489) (lf 12175328513094859710530) (lf 13355938164705535475786) (lf 3391859)))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 1597573) (lf 1597573)) (lf 58827831894059) (lf 14027432139) (lf 68726792478765)) (node (node (lf 1450129) (lf 16912449543) (lf 1450129) (lf 1450129)) (lf 12685090981) (lf 186922681532436) (lf 2039929)) (node (node (lf 1269787) (lf 119860189937736) (lf 1269787) (lf 1269787)) (lf 139100906021021) (lf 990912328639266970) (lf 3244303)) (node (lf 270361) (lf 1630279) (lf 15772442819) (lf 3342673))) (node (node (node (lf 73735) (lf 12482723845) (lf 73735) (lf 73735)) (lf 1417261) (lf 6375989323) (lf 16980484301)) (node (node (lf 1220629) (lf 14630920282) (lf 1220629) (lf 1220629)) (lf 104465954029718) (lf 1540282755446358086) (lf 141304224522429)) (node (node (lf 837756402579759250) (lf 125358687682646) (lf 837756402579759250) (lf 837756402579759250)) (lf 17114325167) (lf 6376087631) (lf 3490073)) (node (lf 1351717) (lf 127008023044291) (lf 129757741613220) (lf 3490139))) (node (node (node (lf 630813) (lf 16643981317) (lf 630813) (lf 630813)) (lf 12684992677) (lf 5436465225) (lf 16040943823)) (node (node (lf 7822122132367603810436) (lf 116558433779736) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16711622809) (lf 999917878962077846) (lf 141304358756543)) (node (node (lf 12684894365) (lf 139653278580836) (lf 12684894365) (lf 12684894365)) (lf 5033730115) (lf 122610245099679) (lf 3227955)) (node (lf 56628003266595) (lf 119311039013061) (lf 8121016393) (lf 3359083))) (node (node (node (lf 1433745) (lf 13422362631) (lf 1433745) (lf 1433745)) (lf 12819226791) (lf 6107586627) (lf 17248936113)) (node (node (lf 1253401) (lf 128654135607336) (lf 1253401) (lf 1253401)) (lf 104466222637226) (lf 1117012018828214424) (lf 3260675)) (node (lf 10805829783) (lf 55531042086981) (lf 1859683) (lf 3522881)) (node (lf 101716168335525) (lf 129206375243971) (lf 131407546245323) (lf 3375481)))) (node (node (node (node (lf 1335443) (lf 3473791) (lf 1335443) (lf 1335443)) (lf 102816082665643) (lf 14027432133) (lf 13429788191944442740780)) (node (node (lf 1812111379) (lf 10200743953) (lf 1812111379) (lf 1812111379)) (lf 12617973924) (lf 121510330785941) (lf 17181909176)) (node (node (lf 10404224882845128286226) (lf 136352864600136) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1564735) (lf 121510733455517) (lf 3178773)) (node (lf 88521156264080) (lf 56630687883331) (lf 59930162520133) (lf 3473749))) (node (node (node (lf 1122439) (lf 14227767301) (lf 1122439) (lf 1122439)) (lf 4094042157) (lf 14027448523) (lf 9298226494919463764140)) (node (node (lf 10182728842672787832836) (lf 15436226662) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 8120639529) (lf 12617996332616565440534) (lf 140754468700348)) (node (node (lf 1286173) (lf 138552827412566) (lf 1286173) (lf 1286173)) (lf 4228358177) (lf 8523604055) (lf 3244315)) (node (lf 11342749859) (lf 8486466154191170060422) (lf 131407143526599) (lf 3440993))) (node (node (node (lf 1679505) (lf 17046683653) (lf 1679505) (lf 1679505)) (lf 1433647) (lf 14027448525) (lf 16040911023)) (node (node (lf 10256524826167014998022) (lf 126454038577176) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 33539064487963) (lf 119311441764505) (lf 140754602934462)) (node (node (lf 14832607389) (lf 139653412798566) (lf 14832607389) (lf 14832607389)) (lf 14161584323) (lf 140202699579551) (lf 3326265)) (node (lf 11745435815) (lf 972888033719779464) (lf 8120999977) (lf 3539307))) (node (node (node (lf 1695879) (lf 14362001415) (lf 1695879) (lf 1695879)) (lf 1450033) (lf 14295916739) (lf 140753462198480)) (node (node (lf 10330428896601853558792) (lf 109963645616186) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 104466155389082) (lf 1558297154224275482) (lf 3449251)) (node (lf 12819095707) (lf 117111478853827) (lf 6778806307) (lf 3227973)) (node (lf 101716705222821) (lf 129207314800843) (lf 131407411765419) (lf 3473785))))) (node (node (node (node (node (lf 548871) (lf 3375485) (lf 548871) (lf 548871)) (lf 828755251310133384) (lf 1679437) (lf 1062978719843958954)) (node (node (lf 1187857) (lf 15301927012) (lf 1187857) (lf 1187857)) (lf 11879702701) (lf 14698569923) (lf 140753327751344)) (node (node (lf 119309428007061) (lf 126456320278586) (lf 119309428007061) (lf 119309428007061)) (lf 8389107757) (lf 122610379350171) (lf 3178765)) (node (lf 8191210140627843104918) (lf 117111747322053) (lf 15504023779) (lf 3195211))) (node (node (node (lf 73733) (lf 1187845) (lf 73733) (lf 73733)) (lf 102816082649251) (lf 15906611405) (lf 139104127639781)) (node (node (lf 10134659219) (lf 13422362641) (lf 10134659219) (lf 10134659219)) (lf 12819308711) (lf 121510330671253) (lf 208915598770236)) (node (node (lf 102814874558611) (lf 125358553464916) (lf 102814874558611) (lf 102814874558611)) (lf 8523341855) (lf 1135028616763703500) (lf 3162391)) (node (lf 11208532131) (lf 118210990497987) (lf 130307497681061) (lf 3424599))) (node (node (node (lf 110512261243017) (lf 14630821978) (lf 110512261243017) (lf 110512261243017)) (lf 11879686315) (lf 14966972619) (lf 69826438324303)) (node (node (lf 10537312403) (lf 16912449553) (lf 10537312403) (lf 10537312403)) (lf 1515673) (lf 119311441649815) (lf 210015244632126)) (node (node (lf 4093878293) (lf 136354072559706) (lf 4093878293) (lf 4093878293)) (lf 1441185969646010416) (lf 69825364451415) (lf 3424553)) (node (lf 11611218085) (lf 5436416071) (lf 130857387704486) (lf 3391845))) (node (node (node (lf 253969) (lf 1187975) (lf 253969) (lf 253969)) (lf 11879702699) (lf 5839167571) (lf 140203773485263)) (node (node (lf 118208171548823) (lf 102265856147496) (lf 118208171548823) (lf 118208171548823)) (lf 11584834534455803985946) (lf 119311307448473) (lf 17249050873)) (node (node (lf 4228128799) (lf 139654620758136) (lf 4228128799) (lf 4228128799)) (lf 14161633475) (lf 1144036915261587614) (lf 3178813)) (node (lf 15503515811) (lf 58829979639883) (lf 61030211084363) (lf 3309935)))) (node (node (node (node (lf 9518817198302440767492) (lf 3473789) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 32438747504683) (lf 5436448837) (lf 59930565189709)) (node (node (lf 663569) (lf 15704580202) (lf 663569) (lf 663569)) (lf 3959840803) (lf 186922681647172) (lf 203416228479026)) (node (node (lf 7969822186296669536392) (lf 139650460008506) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12685107357) (lf 999920078253867210) (lf 3326221)) (node (lf 270367) (lf 7822338331541218279556) (lf 15772475619) (lf 3178833))) (node (node (node (lf 1220741) (lf 10201636888) (lf 1220741) (lf 1220741)) (lf 837765199746654370) (lf 5436465223) (lf 16980484325)) (node (node (lf 14161207443) (lf 14362001425) (lf 14161207443) (lf 14161207443)) (lf 12752191654) (lf 990909030104334484) (lf 208915598770236)) (node (node (lf 120407194820755) (lf 138552693194836) (lf 120407194820755) (lf 120407194820755)) (lf 17114325179) (lf 1135028616360984732) (lf 3375385)) (node (lf 15235080355) (lf 127008023060679) (lf 129757741858980) (lf 3359067))) (node (node (node (lf 237585) (lf 15436128358) (lf 237585) (lf 237585)) (lf 11879686309) (lf 16040845519) (lf 13503516619794991923246)) (node (node (lf 117108525703317) (lf 92369177608216) (lf 117108525703317) (lf 117108525703317)) (lf 16711622809) (lf 999917878962176198) (lf 1720444884026638398)) (node (node (lf 12684861595) (lf 128658162139236) (lf 12684861595) (lf 12684861595)) (lf 1441184869865881632) (lf 69825364418591) (lf 3440943)) (node (lf 8412490009117514285188) (lf 119310502125765) (lf 8121016421) (lf 3408231))) (node (node (node (lf 647199) (lf 11275395112) (lf 647199) (lf 647199)) (lf 11745452199) (lf 6107619411) (lf 9372022478413690945710)) (node (node (lf 14429642899) (lf 119858042454056) (lf 14429642899) (lf 14429642899)) (lf 105016045559963) (lf 977398781112287384) (lf 3195139)) (node (lf 4228112407) (lf 55531042021443) (lf 193520355377184) (lf 3408193)) (node (lf 26940786647049) (lf 120410416455883) (lf 13355938164705535475754) (lf 3424627)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (lf 58827831861283) (lf 13758980293) (lf 68726792429645)) (node (node (lf 1712273) (lf 16912539772) (lf 1712273) (lf 1712273)) (lf 12685090965) (lf 121510599237843) (lf 25233924152)) (node (node (lf 50031738724379) (lf 125357748158536) (lf 50031738724379) (lf 50031738724379)) (lf 16980091053) (lf 999919527894007962) (lf 3260687)) (node (lf 88521357631641) (lf 47833655337027) (lf 15772442787) (lf 3375445))) (node (node (node (lf 188423) (lf 12483338298) (lf 188423) (lf 188423)) (lf 3288703019) (lf 7449731147) (lf 16980484269)) (node (node (lf 15944596496403) (lf 15301640209) (lf 15944596496403) (lf 15944596496403)) (lf 12752044182) (lf 1540282755446358038) (lf 139104127525053)) (node (node (lf 981871590655615122) (lf 126458199326806) (lf 981871590655615122) (lf 981871590655615122)) (lf 17114325151) (lf 8523604059) (lf 3522841)) (node (lf 55528088969251) (lf 127008023109831) (lf 1892455) (lf 3318163))) (node (node (node (lf 9887797121271134814212) (lf 16644087928) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906218149) (lf 5436448841) (lf 16040943791)) (node (node (lf 1237015) (lf 117657945423896) (lf 1237015) (lf 1237015)) (lf 136901614182553) (lf 999917328870719638) (lf 140203773386943)) (node (node (lf 14832378013) (lf 128658296356966) (lf 14832378013) (lf 14832378013)) (lf 5033746499) (lf 140202699612367) (lf 3277107)) (node (lf 10846892702916925472774) (lf 972891882211819716) (lf 8121016361) (lf 3391851))) (node (node (node (lf 1695889) (lf 13422878792) (lf 1695889) (lf 1695889)) (lf 16040452263) (lf 6107586579) (lf 17248919761)) (node (node (lf 18143619768341) (lf 136350717116456) (lf 18143619768341) (lf 18143619768341)) (lf 104466222637210) (lf 1794139) (lf 3326211)) (node (lf 12819112095) (lf 97926090784102505085681668) (lf 6913040483) (lf 3547567)) (node (lf 92919941079177) (lf 129207314784459) (lf 130307900334283) (lf 3408249)))) (node (node (node (node (lf 1597587) (lf 3506559) (lf 1597587) (lf 1597587)) (lf 129204361732267) (lf 14832771277) (lf 15906726117)) (node (node (lf 3422724115) (lf 10201735192) (lf 3422724115) (lf 3422724115)) (lf 12617973908) (lf 117112149942421) (lf 140754200232120)) (node (node (lf 10404368998033204142098) (lf 138551887888456) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4228341807) (lf 139103053766861) (lf 3195157)) (node (lf 1335331) (lf 56630687948871) (lf 7315693637) (lf 3490133))) (node (node (node (lf 1237127) (lf 14228168788) (lf 1237127) (lf 1237127)) (lf 7315267629) (lf 14027448519) (lf 1957999)) (node (node (lf 10182981046450943836164) (lf 15704342545) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 8120639513) (lf 119311441748167) (lf 139104060407996)) (node (node (lf 1946378261) (lf 139652339056726) (lf 1946378261) (lf 1946378261)) (lf 4228325409) (lf 6376054815) (lf 3277083)) (node (lf 125905424130211) (lf 8486466157489772093574) (lf 131407143526567) (lf 3490145))) (node (node (node (lf 1417373) (lf 17046741118) (lf 1417373) (lf 1417373)) (lf 7449485359) (lf 14027448521) (lf 17114718415)) (node (node (lf 10256777031044682629126) (lf 128653061865496) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 34638576115739) (lf 136903762043081) (lf 140203706269886)) (node (node (lf 8117414157133615939732) (lf 136355146301546) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 15235326147) (lf 1144036915530088654) (lf 3359035)) (node (lf 127005338443943) (lf 972891882211819656) (lf 6778593321) (lf 3178861))) (node (node (node (lf 1433759) (lf 14362402902) (lf 1433759) (lf 1433759)) (lf 3288719405) (lf 14295916691) (lf 140753462198448)) (node (node (lf 10330428900450345598984) (lf 116560715481146) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1548349) (lf 1558297154224209946) (lf 3482023)) (node (lf 14966579355) (lf 125907571876035) (lf 7181492323) (lf 3342661)) (node (lf 97318121808009) (lf 129207314768067) (lf 129207851638955) (lf 3506553))))) (node (node (node (node (node (lf 286739) (lf 3391869) (lf 286739) (lf 286739)) (lf 828759099802173576) (lf 5436448843) (lf 1071985919098699946)) (node (node (lf 139273) (lf 15435874311) (lf 139273) (lf 139273)) (lf 11879702697) (lf 14698569875) (lf 811091)) (node (node (lf 6789122479188201341064) (lf 128655343566906) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8389107741) (lf 121510733439179) (lf 3195149)) (node (lf 1318945) (lf 125907840344261) (lf 15772459235) (lf 3244363))) (node (node (node (lf 172037) (lf 1089553) (lf 172037) (lf 172037)) (lf 129204361715875) (lf 8707854109071898132676) (lf 130307900350637)) (node (node (lf 10403094675) (lf 13422960712) (lf 10403094675) (lf 10403094675)) (lf 12819308695) (lf 990910679573217476) (lf 25502392380)) (node (node (lf 120407060603027) (lf 126458065109076) (lf 120407060603027) (lf 120407060603027)) (lf 69823216705567) (lf 995415378645057692) (lf 3211543)) (node (lf 11476967587) (lf 127007083520195) (lf 125909316706469) (lf 3473751))) (node (node (node (lf 6198790635083801870468) (lf 15301640197) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11611234469) (lf 16040714443) (lf 69826438324271)) (node (node (lf 117108525670547) (lf 16912621692) (lf 117108525670547) (lf 117108525670547)) (lf 2039993) (lf 122609976631447) (lf 210015244501054)) (node (node (lf 10478020867438799962132) (lf 138553095848026) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 1441185969646010400) (lf 69825364451407) (lf 3457321)) (node (lf 125905692598437) (lf 5436416069) (lf 127008761233574) (lf 3424613))) (node (node (node (lf 385041) (lf 10200743943) (lf 385041) (lf 385041)) (lf 11879702695) (lf 6107603027) (lf 140203773485231)) (node (node (lf 14429659287) (lf 109962437656616) (lf 14429659287) (lf 14429659287)) (lf 11584825526706189451290) (lf 136903762026649) (lf 141304291885304)) (node (node (lf 6375612447) (lf 139654889193596) (lf 6375612447) (lf 6375612447)) (lf 15235375299) (lf 6376005665) (lf 3277117)) (node (lf 15503581351) (lf 58829979607107) (lf 59930565173323) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 1204357) (lf 1204357)) (lf 58827026571307) (lf 7315529805) (lf 59930565189677)) (node (node (lf 1187977) (lf 16643981319) (lf 1187977) (lf 1187977)) (lf 3959840787) (lf 186922681647124) (lf 1859795)) (node (node (lf 7969822190145161576584) (lf 116561655005256) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16980091067) (lf 999920078253867162) (lf 3162383)) (node (lf 2214830105) (lf 8412634141899923931268) (lf 15504007363) (lf 3211601))) (node (node (node (lf 1351813) (lf 11274616837) (lf 1351813) (lf 1351813)) (lf 1053937981860438178) (lf 6376005711) (lf 15906676941)) (node (node (lf 14161240211) (lf 14362484822) (lf 14161240211) (lf 14161240211)) (lf 12752191638) (lf 990910679573102740) (lf 141304224653533)) (node (node (lf 120409073901723) (lf 139652204838996) (lf 120409073901723) (lf 120409073901723)) (lf 140200551866543) (lf 1826911) (lf 3408153)) (node (lf 15235113123) (lf 118211393151171) (lf 125909249589412) (lf 3391835))) (node (node (node (lf 368657) (lf 15704342533) (lf 368657) (lf 368657)) (lf 12685025453) (lf 8781650092566125297862) (lf 16040943847)) (node (node (lf 14295441557) (lf 102264782405656) (lf 14295441557) (lf 14295441557)) (lf 12416524441) (lf 999917878962176150) (lf 141304358887647)) (node (node (lf 14832345243) (lf 136354743648356) (lf 14832345243) (lf 14832345243)) (lf 1597507) (lf 122610245099727) (lf 3178801)) (node (lf 1368103) (lf 119311039013063) (lf 6913040457) (lf 3424615))) (node (node (node (lf 9961593105864873607174) (lf 12482723847) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226795) (lf 5839151171) (lf 17248936173)) (node (node (lf 14429708439) (lf 125355600674856) (lf 14429708439) (lf 14429708439)) (lf 103916399583387) (lf 1117012018962530456) (lf 3219847)) (node (lf 6375858207) (lf 46734412161093) (lf 193520355377184) (lf 3440961)) (node (lf 89462576903014139050622984) (lf 129206509478091) (lf 13355929156955920744490) (lf 3506547)))) (node (node (node (node (lf 1335431) (lf 3408255) (lf 1335431) (lf 1335431)) (lf 10994520702001000833058) (lf 14832738507) (lf 68726792429613)) (node (node (lf 1204243) (lf 17046683655) (lf 1204243) (lf 1204243)) (lf 12416491669) (lf 119311307530437) (lf 141303956054201)) (node (node (lf 50031738740763) (lf 126457259802696) (lf 50031738740763) (lf 50031738740763)) (lf 16980091037) (lf 121510733455565) (lf 3293455)) (node (lf 88521290514576) (lf 47834058006599) (lf 8634112179769926238370) (lf 3391829))) (node (node (node (lf 319495) (lf 13422362629) (lf 319495) (lf 319495)) (lf 7315234859) (lf 7449731143) (lf 139104127590605)) (node (node (lf 46730922074131) (lf 15302008932) (lf 46730922074131) (lf 46730922074131)) (lf 1515577) (lf 1540278906820018198) (lf 140754468831452)) (node (node (lf 981886983952629915) (lf 128657222615126) (lf 981886983952629915) (lf 981886983952629915)) (lf 1144019321196232862) (lf 6376087583) (lf 3162395)) (node (lf 55528357404707) (lf 7896134315035445444742) (lf 7449927751) (lf 3375457))) (node (node (node (lf 1286289) (lf 16912449541) (lf 1286289) (lf 1286289)) (lf 15906349229) (lf 12396576851988690042896) (lf 17114718439)) (node (node (lf 47830433718291) (lf 119856968712216) (lf 47830433718291) (lf 47830433718291)) (lf 1531963) (lf 119311441764553) (lf 140754603065566)) (node (node (lf 12684861589) (lf 136354877866086) (lf 12684861589) (lf 12684861589)) (lf 13356277955) (lf 140202699612319) (lf 3178809)) (node (lf 11342766243) (lf 7969930299079227113608) (lf 6912811049) (lf 3441003))) (node (node (node (lf 1302663) (lf 14227767303) (lf 1302663) (lf 1302663)) (lf 16040583343) (lf 14430150867) (lf 17248919729)) (node (node (lf 31338296188951) (lf 138549740404776) (lf 31338296188951) (lf 31338296188951)) (lf 855787295844155546) (lf 50033349713947) (lf 3350935)) (node (lf 14966595743) (lf 97926681079912863791333380) (lf 7181475939) (lf 3178821)) (node (lf 101716705222823) (lf 120410416439491) (lf 130307900334251) (lf 3424633)))) (node (node (node (node (lf 1597603) (lf 3539327) (lf 1597603) (lf 1597603)) (lf 102815948431523) (lf 15906513101) (lf 16980484331)) (node (node (lf 1812127763) (lf 11274616849) (lf 1812127763) (lf 1812127763)) (lf 12349374612) (lf 121510599237829) (lf 16711876792)) (node (node (lf 87421711769747) (lf 139651399532616) (lf 87421711769747) (lf 87421711769747)) (lf 4228341791) (lf 139103053766813) (lf 3227925)) (node (lf 2886000675) (lf 98530627489893313900199942) (lf 59930162274341) (lf 3539285))) (node (node (node (lf 1368199) (lf 14362001413) (lf 1368199) (lf 1368199)) (lf 4094009381) (lf 14966989007) (lf 69826438324327)) (node (node (lf 86321931657363) (lf 15704662122) (lf 86321931657363) (lf 86321931657363)) (lf 66524279021593) (lf 119311441748119) (lf 2089087)) (node (node (lf 4093878299) (lf 125358956118106) (lf 4093878299) (lf 4093878299)) (lf 4094107681) (lf 8523604047) (lf 3522845)) (node (lf 11611185315) (lf 8486466157489704943750) (lf 127008828350631) (lf 3514795))) (node (node (node (lf 1679517) (lf 139271) (lf 1679517) (lf 1679517)) (lf 7449468971) (lf 14027432137) (lf 17114718383)) (node (node (lf 10268893331) (lf 136349643374616) (lf 10268893331) (lf 10268893331)) (lf 34638576050203) (lf 119311441666201) (lf 141304359002361)) (node (node (lf 1302559) (lf 138554169589866) (lf 1302559) (lf 1302559)) (lf 13624729795) (lf 1004422578034032798) (lf 3391803)) (node (lf 15503532199) (lf 972891882211803272) (lf 8120770601) (lf 3195245))) (node (node (node (lf 1695903) (lf 14630469639) (lf 1695903) (lf 1695903)) (lf 3288719401) (lf 14698602707) (lf 130857723101360)) (node (node (lf 10330428900450345582600) (lf 117660227125306) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 4094124077) (lf 1558295504352788506) (lf 3514795)) (node (lf 12819095703) (lf 117111747289283) (lf 6913024067) (lf 3227975)) (node (lf 6789194545579406164104) (lf 981897982156300482) (lf 1071986469458690250) (lf 3539321))))))
set_option maxRecDepth 524288 in
private def p2458313 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24c02d80590cae2b9c579c63b0cfd080e0ef820295e317c42f6840b07d12bbe30586a295d306cc049808f0b9a2ba41044aed832615ba575c2cb04112ba616588c295cf025404986e113a92b96233848c95c7077c15a47058e0a015256fc52f0a6a2b7a570cad70d4d25ce4b987f695bf143445946eb87260dac1ec46e98dd61ba256ec39909652b6656c87fc95b718243424ad993ee123a56bc80b0df61fdc34a4ad587b2229a50cc47f14312b4e037864d0e2e1ed43f24ad18422085427d84f9022a04641f383e313051e0e4008782959f0d6420a8390959b0694154829e959711e42874ac98d761ae42918a36958f077c1034ac5883e106c2d54ac38cb6078c2e24a9b876a2a6a560c42107192afe24083b30b86135432d865901de020a55ec42107212aee32d86829573195c45d4ab780b2016c04a863b0d092ad648f85dd12a52ace2c285ae9563010c07f4aaf927a13644974aad955a245c2ee88f0955b173c2e888e6955711fc28a850d09aa02ac28f81329553133c1e784d4931f147c4c74aa78756170a552c68f09552a8e3cb86f915431ee42b54a9f83ae0ac254ec1df05612a6e32c85c2953318242d54a9783ca0ac254ac5310ad52a4e32b85c49523213c3058846951f27d43fa47cb84a6018a3cec79d0b421bfc3e54a8d85a61a6a545c58d0b852a260e782b0950f1c0c3d084b2950b1a8c541c9ef10092a06270869e94ff19444dd4a7d8a76295453dc9db096529e63fc87a494e3266c2594a5f902a1e8252ec1c90b59293e31a8a41862a1ae251dc4790d2127762c3869092df072441fc5870c3a16b2417c82f149e214a218c42f08611c66014802709251bde03786f70e3120be41f80d512de03dc4178a40906f0c6c52a482f94e228744e982b701e60ae441781df1096297418d88251046008c52f8833060628ec41d84e3009220dc53c8703102629544ee4a798ed60d2413d85cf041207244234a5f86360cb452f885a94ef295453ac8130e061edc2b54a71856e1a7a4b7c0d5107e25bc52c49cf88da14c427d496f8326009401380ff0e621bec3b7872d0e06204c50e831b068e295442d86df065a215c1818832907f20fc06a89cf01ee2904525896f09b220ec371885b056e0ae44178a7113a528fe51f849294e71e5c40487b894e300a401386e510ae124c3ca87970f321c0c37c86fb10261ee440586c50ae21a9c351863d08a20bf4304867f03e20a6a4b7c8251046008c15c882f143a274c0ed81d712de134426784490306020a537c3570771273e41f80d50052009c012819301fe1cbc39886f90df61e5c3dd8a6f139e124c41d4a6f8a5e15aa324c6490d8529b6163869e94d70c3c35e4a6982620bea533c62f00c5299630e867e8e8b1fe43a24a63871216aa51bc633146d28ee51d8a1e94c325c43cc4a5f94aa204c38187b70a7615aa52ec6e510ad296e0ef85c494b30b1c34d4a57865a0bd252ac53b0d8d294e33486d6949f064c5274a51875a170a527c2bd004e009407f8a4d8e661bfc3fe869494970c6c50e4a498ad6291e3618a4593de1eda521c2730105290615b869a947f1e642b88a3d8df61eea51dc79d0d4e1bfc40749939326204a34ec2c70d3910c621886c2947320243e24a378c6a018a51ac7bf0e6528ce31f85b894631bec3fb473790021cda517c7f70ff21dba516c6c708721b12388c06f023a1c4439cc8030e7128ae34a89f10d8d28a625984370d85289e38188130d8d289618782f494470a642d84a1f8052009c50f4a218716018a50fc4650921287616382ae94370c0c35347478dfa1d1a50cc54f07f6145250bc37f094d285631c80629427195c36c4a1187661352507c7f5141b20244034a0b8df2201c3534a0989b21a7a4ecc029004e2762503c4dd0d31281629a86c69407072414d4a0187fa14524ffc6570dad27f6316868493f71fd434a49f985860ac24fbc6ff0f3927d6404879693e70b4434f49f18fe627be40a881293db154426a49eb90261c0c4f4c7f30d291d0e3f887428ebb1c0c3ae49e78cae17224f2c3ad13ad278e1c483de93c3189435c49df89c61a624eec6e310b5276e3d287f910311dfe3f8877e8a8711b42a1839d09652766233849093af11dc26b84d093ab195c34149d3858e0ac24e8c42100c5273e23b84d9099d27361a9840907d20ddc3bbc78310021dda4e5c5af0b5a108c3188062939316bc2d68423071926f622589bc938f08ac30349c583b2171a4e1c64f0c0d27062bb860b0bd526fe40287d3902a1f4a4dec277010526ee37186d69373164401049b78aee17c24dac21b05ed26ce37086da9363162c34849af8dc226b632e86d68fa31f9c3e8497792ee00324d5c0b3091d26a6198855b0db9269e37086d8934b04c428749a38726113a4d0c6fd0f91267e1b8848c933b12d4247899b93261e824ccc4250bfd265e30f85fe932b163434849938e061e524c8c487090a00824c7c51d00c52636300860704ae1064031498b8ca218024c4c6e10d6d1c1e38886ef80aa1bbc38346e98dd200324c3c59307fa18124c2c5930b2a00824c1c00d00aa1ba4400870492ff25fc38749818f0625fe400878c92fb18ac314806292f70fec2aa850c92f30eb4266497780de1bb4401871092eb1c4403749738d4625c637d880a92df1204241802092db077c2e3496b819e12aa4b4c0cf053d) (ReplayFast.packedGroup 6 0x2bfe04a80930d061abc33f4a49812a024c3728682836b178404a80931026205c38186f90f861fcc52488c30dca27f42bb85e1162e1a640da8aff0b412926049808f0d2a0adc5b78a49116d2dc656388a096df0254049807500e618b433f8b530cd92db61d684dd07b92dae26e869e96d3064c2b547cf8ff21f3a5b3c81d13ee12325b2c61f0cd927f64fe88b696c716342ff4b6181ce043a5afc0571052039c07680d28f3b016c02b852c8f2f01d4038856500b6015c296879d0a5e1e5a5aec01b003a165a5adc7a310121faa3cbc79711861b7c52c4b5988ca0e644cdc3710966266c2464b57812a023c03a886500b620a41df839107b11e8636f85d1163e1a6a3cbc8ab115e024c047869309de1e5c34a82b70576228410482070392077c5a3479788ca024404787f30fea1c0c37c87a10f2e12d459780d501660b140834b55865a0bea4dcc8651052163c4dc4b538b0a1a425a8c683169b1a1432b862d168f22ec4cec5cd116d1e7645588af168e230c4ce852f0122023c5a5889d021e042415b80b30f3a1a525a5c2bd03261a542b58a3d947a1fda538ca71165d2d1e03a807100b6015c2b2852d0dbe1a724cec8ab0a5e01d4038805b00ae1594296899d11861b7c5a3499d915e03544ce80b316952c5658a8110968f2d1c5a5869d11852d2e06a88af08ca12d43d087030f2a12341b58b4b169a229c1b888b7053e07245a7c5df11412d3604a808f07bd2d2e04a808f058622842ef8b4987be229a5a3c0d5115e02cc4cec46513392d1652f87f2968702cc14e4b4187ba229a59fc31b01aa287259ec0950126016c02c86e50d8618ec59dc63d0cfd2ce6232848c8f9306a434846eb8dd616643718af50dfb1a6c45d85d1163d1bae59488cb0a76138c455846503da22fc2bb8095011e2c5c59c87950f361c0c37e87a10f9212cc37585a09673138c59788aa966f18f43614b358dd612ca599c39307b12ca645385cf0bba22ec4508ae385962b8a590c5190a192c2618d86c695c7024c0478ac68df70b2c15840f983da22fc2bb80b301f2227437d88c7019e22ac57184e109d222bc453846506e212443cd86fd0f921684372859e95c7230c07c889d020a024c0478a498bb617344508ac711751e763fa86f90f2e2cba37dc5770c161bec45584e709ca2c0446146fb8f3a230c351880b0df61e645978b09115d1e7659084e9115e229c1b8879d165d03e60598599012a024c02d8059165203e431d8ae3118629243424b3185a21a6a524c8bf0aee07b459088af012a024c33f86e30c7a232c0c98a48965f11942474b2189b22bfc59088aa949314ec524418b831615ba571c8c70bb6173445088bb06861bfe4b9869489331be440386a28687024c04782b7158d03e607c86e10b3203cc1a180f900ae20a435d84a101a6006c00e80a90d222bd42cb40f981f20d0c24c86ff0d752b560f285ca8f8b07942e34733812a023c2ee8ad48dff016c02b86fe893322fc2bb81ed01e60d0c59480f9016601d4038805b00ae20a435d84a11156034c00e80a9014e100428a85650932230c57f8b2081f3232c05988bf0f8a22cc29a80f88dff128429340f98dca230c15e81930d2a1fcc3fe87030dfe204c39986c70d8603e418d863f0bb6035445d8ae311411f1624c86e51185126624c87c50df21fd4596c2bd0d2912663498b2901e607b445f8577012a023c03a807100b616842e685d906d622ec4538afb07b213bc2b283a709421264200850c96530d0c07988bf00ea016c02b88290c12182c4638b290dca230c15e81930d2a1fdc37d87bb0d7a1284293856b01a613bc23f852f003a029c595c4010a292ca61a18609117e182c35c88c6964f0c8458ec193068d0d0e1a188c305320a54049808f0bb608244504343816607b445f8577068622bc26c8aff11562c74590c5a10f921bf43cd8492963b22fc58bc0950126182430588c7160f1b9434247738b2e1a42397c81f068e1c06380877286870bf41a186e5052a1a6a1a1c0b3117e166404a809300b60164463863b0c160d0c45584e3114e2c2c40287031026173c45d867f15ea18f446586ab8a761b0a1a1c4650686123a0f6c1b50df21cbc3b68b1711862c840f6434394c21aaa0f6c1b3163a22840f6889d09d22c1a0f6c8a1164602cc0d982b9161e035414d82fd055e0c6c0c982b901fe07b41a14b258326010c15c80fe964706cc14f4b21962e0b1c4614b1f8596228258ec093011e08224b8c9710f8d2c6e163829a962f06d437c87f5162d2c662e688ba962f06cc049808f0bb622841048b15856e1a52589c5db11412c4623786e8961f064c07c4b0d858a0a7a585c60b0d492c2626f8b018bb2229a101c0b3092506d610188a1036a176c46141b5840622843cb81b3036a0b1c58088af09ba2c1a580cb011156138c583c5dd114d2c06232849115b702cc14f459f812a024c56d41b5840622840da81b90f2e2bfc457859f114e138c27488ab113a0dcc1b684651602123a582c2c7053d2c064308825010a02dc05c89828b3f167c40381b306e222ac163859900b60164580863b16071b9434d4b01853e0a6c25082fd16021a944634b018dca1ada57fc4dd09b2229c1b888aa95fb0c6c15a46ed90061bb257dc095011e2be61d683d895ef064c1a64ae983221c1e383806e840706cc57488bb0126023c1014af5812a)) (q (ReplayFast.packedGroup 6 0x15c02d8aab0a5a1254273889d0dc6232c29d81930ad61ef43df881d15cf2d4c59e4aab93222aaa3e3c7f90f8d2aae04a80930d06195c465859f118e14ec5c949918fee20a4432805b0a322c1c57a88b711961a44242899107222aac39989c511412aae3fb859f0a7614644558aff0c7a11941c98b4c930b1ea43df881d0d85167e3fb88af08fe1a4445781b50b3e230c3fb847f16be13545e384e115ce14640388057105201d402d898517922f5c0698367155526160da87f7115e11fc5af84d510522194076898497af11fc26a84e100e2015c414807500b62f2420080d315572aac163830f05392d7e457859f11862f1c26e8ae710ca01d45eb836316bd2f5e3fb8b41115d2d7e5af83b8978f167c461869d0b3e230c3728ae696ff2064398c7f90e612b9e457859f1186015c02d8b8d0a59167e457805700b62b9c5bf859e9753135c5d44b7f96fe14b22cfcbc70b3e1a4c37348078ae61a422cfc8c70d2a1fd440488070b3e1a8a5eac1430ad52d7e3fb847f17a92b9e3fb88af08fe06d457384d516be2f563488bd18b762bfa5afc8bb178e1fdc23f807300ea2bfc348866d0b0e2672573c7f70a3222bc5e3847f105221940768b5f17a22f545b286b315cd2f563fb847f17a92f4645780ed0fee11fc5e88bd593721a425e8c8af01ce1a4c3fb851908fe06d426684f301da025404788bb0b9a0f6445b837d17a12f1e5e38b518dc22d425e3c05700b62f1c2964bd38b121a425e8c82910ca26c40104bc9803a02ac5954bc7812a024c5e488bb0cae19fc5e3858d0b8618741d68b01116d2f1e57a8585178d2f262e685d3116e229c26b8bba978f1fdc5a0c47f0d2117f62fe82fa95cf1a441508363035200824fec1930ae11fde02b805b0a4e1fdc45b8bc9118627f40da882900b62f4457388af177a0ecc1d6838f169127fe37089fe95cf2f244618bc7116614c42368bd10fee22dc4fe8095011e2bfc573863d11961b0c40c87f90f4a12cc1c985d916812f465e488c30fee2d1a5e7c095011e219403a83dd07be0dec1df49f193e21b0a5e6c095012618f431f86810c3e22fa5e4c9fd17921a725b2c095012601cc03a8aff16ca1a125e5c2d511412f263728bc780ae016c2954bc58d46202c5e1c7f90f4a12ca5e0c10911391fde02b805b0fee14aa5ddc5d317752efe31e86c49777278c45347f78fee2bfa4f1c095011e278a58ac11111392a3e547848c8fef015c02d862d0fee193c2c388bb160e230c58a8526960f18b404a8093160d2c562e985ab0712229a3fbc62d0c7a27f4459809501260244047805700b62eec2c286570b561a1446586e51186149c29a84a50d86206440987f9102a1fdc3db856b03262c5444e4bbb80e601d45dd866c977b11dc2664bbb8c5a025404986e10d092ede2c281c90b5d2dbe19086c4969b29ec36144898036007c24447138e2601ba4fec8b3036a015c02d85270a562d3427288a716de232c37089fc96df136c45784e5114e11b42988bb716dd2ee603787150fc61cac06d4bb79032204c3fc88150f4a1edc2598bb3878a15a25a6c1b5169a230c27184d9114e22bc236853117662edc45d839909661ea43df881d15fe2cdc4654bb78dca025404986850c5a22dc5718bb58bba22825d9c4e3114e1b7c4fec6d7012a024c32b88bb0b9e27f25a8c09501262d425a6cbb311961b8404a8093169a2bfa5d9c89d0a6a2da43de87bf103a14d45b74bb18a6a2da21a1c2bf068622825d7cb6911392eb62b88bab8f7e1ef25d4c47712f12e6e5cd88ba974f00740988b2a97430f5c4534b9f8ca21b724dfc9bf0bd9283e50786ac973b0e0c2d54b9b8b0a22da4b4c091011e0b4c2738b8e8df3118c3484563973e15aa0dac52f173a2e6c5d086e31186158c5a5889d00e201d42af81b508f21b3c36982c5118e2d2c44e89690fea1be440380cf053a2e8e17e86a692d30254049886500b6016441486950cfe0aec4508969055e1a440e480df130a18ea5d0cb9d173606d45d088c3012a024c34c869b0d06138c1658657114e22842eb88ba9743231c04a80931742195c32888bb0d0a2adc30486a3100e1be43fa8ba3174b174c4534ba3812a023c1c483df09ca1a5415e889c974302540498682973f297c3db4b9d8ac606d403a80710a32157a5cdc56300ea01c42b24b93812a024c5c94b99812a023c2ed83df071222da5c7c0cf0221158e0da8b8f11862dfc2b14b9795061a9a2b1c563171e2e5634a88c297271a143418609172318f45bdc6a30e072a0c361456396f6158c4638b8f119614bc04a80930fe61fd438186f91026201c36186a30c7a182437386809693025404785d916912e3e0da8b8d89b229b25c5c56b17131a9c5c3ca0d0f712e16048808f01ce043e166810e8ac706d403a80710a32158a5c1c0c905412e0618782f296ff024404782b7057a227407384db021d2dee02b805b0aa214ac04a80930dc22dec3424b7d867615aa5bdc05700b61544295862d116e2dec4618ae716312dee02b805b0aa214ac37081b516f3136434c479796ba1a420dac05b00ae1e5c0da85510a4d06d63ce87970a5e016c02b88cb0a4e2ddc0da45f98d2217e417d4b778c3e0254049808f15fe18f4327868511761b9446186c310261c0c3f986950b9a175415b88b716eb22845b9c1c9041106d623f88bf119606d45b7c6c30c7a) (q (ReplayFast.packedGroup 6 0x10401f85ca90130324401c29f053a200612981cc8ff30ff41b447f189c61a7a3f7c5ff0496181a3f6c19305720d323f5c58f157d008642080208fd320f43f747e790b21fb23f1c8550fd51f7e42e87e88f7f21443f347b590721f8a3d9c82d0fbd1ebe42687be8f5b21243da47a990621eca3c8c8350f5d1da642287ac810720a43d4403b904e1e42015c02b0075008e0118768809700ac02540478056011a024c02b0091006600c8082802f005c0414015802a020a010c87d00411fbe43c80208fdb225401047eb912200823f4c89900411f9e44680208fc721d401047df90d200823dfc88900411ed644280208f6721b401047af90e200823d6c88100411ea643280208f23218c010407980f2008203bc077004101060208020807f00fc010403b807600823b4c823004101ee03d8020807b00f401040558ed20152006c76900191d6e3b4875a8e471da4391406f8f6a01ba385c7e30e151bd63f186f48de71f8c37947898fc61e423c2c7e30f111c363f8870c8de31fc437847298fe21ca238fc7f10e3d1dd640187de8ec7200c3c2474990061d2238ec8030e391c5640087148e4b2004392473f8ff21cfa3afc8090fd51d5640487ae8ea720243af4717902a1c5a0d1c81503451d4640a87ac828f1dd40a3474d8eea1d8a39ac7750e691d2e3df87b28e831efc3d442438fce090a346c7ef0d191cfe3f6868c8e2f1fa434642918eaa0a4238ac75105211c363a9829084c71d3413142438e96090a0d1c7410345051e39f814680df1c5c037470b8e2a01ba02ac70d00a91c2638480548deb1c2c02a400d8dea0032379c6f300191bc6378800c938f16544e34b9d8b1e2e7255fc019157d2f960208be4974f121c5d34bcf89c62f3a55bc093156d28ce2be8a3297c701045f14ac38b222b0a4e1c58d13850a0e0458282817b009c05e40dd806a037206dc03501b5075601b81d4873f00e41cf43a180720e821bbc02906ed273601489cc86eb00a41ba49c58b22271222bc08d08ad02ee01380ba883f025420f4b8589c22e12537c04114dd2b060188ac0957b00c455e43bf80820efa1dbc041076d0eee02083ba877b01041de43b980820ee2025c03b0095118604a846081a700b4069428b81260a2a0ccc0910331011e01d8046833702440cd4049807601224dec041137903c601e80f0871b00c41c641978122065a0f4c03f03d10e460188390871f00c41c741cd805e07324cec41513392b3e0188ace888319f422086848fb31f9c3ec4a0f941e1a52611cad7161530860228110983f27ac3554c1d88da29ea60dc54512451f5640487d498330e1c2d94c1782fa0bd260ac46d1241304e310862300c5304611182f28e1f1c3c0374c0f849608ba606c5410d8d302e2a28c0988da12ca603c6a7141a1e8a376c6ed00192fbe5f7856e8ef71fc43bd4c0584520bca601c2fd05e51de63c788030ef13006022810697ff06ac1794bfd8b0e162c11782f297f7091c1794bf98c7e1b0a4bfc45712fe01ba5fbc37d0b552fd629784cc97e7154436e4bf188da248a5f7c45107b92fb61c385aa931b0bec179814d1319299e3188a668f2f02bc3cb4beb83be0ab25f4c1e505692f9e40587bb17aa1a9a3e2c5910f892f961db843d089619fa5f1c32b13792f86138822e97bf148c290806297bb14d45a54bdb8a7215bc21684b297b3060c19b4bd7853e0a6c0ab80d297a30c0c48349c9939200c42d7441f883e11823f5c7eb0d192f2e1e18568979306f42d64a43807e290a5e3c65f17830cbc36c4baf8cbe0ccc36c499f88ce267a5d0c47709b212a25c9c6e314b12dde18786ba96cb22440414b5b8ab60cd436d4b358a1e14441b2840095ff15d42bb89548e1f2004387499d86b210023fbc94509c6244a3dec02d02ae28da3d2c68d16b612ca3ccc8bb0f32232c45b84951186176c450865715ea163452d4799836a12542cf853b118e1afc3738b92836b125446188b70b3e1fdc0da8095011e146445584650f7a22ec2ec88a713fe2bfc465863d0a761b0c40c87f90f321e9459a848c902727fc46547bd892a1e764ce88c28dbf0cb415a44958dbe125445d8b07116e1e8436f86e5092a2d9236fc79d0b3e125445d881309ce138c44e88a707321b7c465853b032615ac3dd87bd0ff21efc3d2881d09722d7e59f8a548dbf1b8c36f869a9027204c4658b1f8dc61a62409c59f092a1e7458f88bb09622f3c4538399118e02540498091011e01cc03a86bf0a762d7c33f863d0cda1aac2c38819102616ac3fc8815094a1e943db84b90ad603540c98bc096bf182430e88bf0c7e2a143554b1f89622c7c45b4b4d95de22fa59ec6090d452c7e45d85cf179e229a375c095011e0e4c1cc8ba08dbf175c58f4495892a06d459e8b4d0dbe1baa5a6c495167a167c465853b16ed2cf624a858d0fee015c02d8a3b0a59299604a80930c9e2992573c4e313c52aae530848c93231fe43cc46eb8cc21b5a24ac4950b3e1fdc02b805b0dd61a64371852d119611e429d8991102620543db8969175d264637188cb0a762b9a375c6e50d3112562cf84b10fee0254047882900b612542c78585116e264428c83910dd62aac34d8bd107b21ccc5e584ec95571acc34b8b429323016c24a80570a5a161445b805b00b218ec04a8093011e138c4538ab70cfe1a5c2ee85bd040e228224ac9910b3e) (ReplayFast.packedGroup 6 0x34ee15e8d3a9b1f05340994d8d8afa1cfa6c5c247045921460a7813482df10bc0b74849853a0a8416881cc8f5316342e5466385860732016c53b0ad1004e07782ae802316343318d40801f00b442480130022003c42882c70fc60b0c2ed87a89b1305e40784d8782f204d26c2c3991b0711b429884b29b030ee426a4d7f8ac612ca6bec3070d4d35ee07782b49ae711b46b94d798c7e1b126bbc45104f619fa6bac65f06521b72544c0d5151135ce2a284b49ae3061c6004d6f864a1c1a6b6c5450d8d35ae2368531096935a623284b690ab19942aa86dc82cb05940b386c680630aac26a402f84e607a2016c03110aa00b40178b049acf28343b64031802600440078d6700621ea26b3c02d005e3596161829e9ac715c421784569ac30c3c15047e58fca02ea6afc467091d357617e82f49973136c65c4d5b84520bea6acc229065e0bea6abc22f05f128be34a8a2f068d355613882fa909b19143874031806200bc2ea884c9aa718543514d518136046a5a2c695168a12da6a7c4790959353629a86c709f60c6c08982f48ecf1bd43b34d4b86a60fa2426cab31099352638b87f2864f0c9c6064d47881a2ce20a0cd45068e05045974d45828a2cba6a1c4df099d350611486008b3728342cd86a29a7f193c528459b93ea1d7c2cd848c9a7b060c0be82f69a77064c1a3876f14622cb20b9c111021a05cc0cb4d399936203a69bc37306da260a69ac717100934ce22285128d5b185c18286ac9a63033c14e4d2f80be017431d4d2d85fa0a82695c39b073a25da694c315062e018a4e8c6b90d6e0c5418b89d08f971ae435b85ad02b61f2a693c357077d349617a824905f5348e17a82f904de303a690c32d05e50dd6204837498d716346354d1f858e0ab268ec5590cd21b723dfc58f0b221efa0b7c16f12e9288625484ab02b6288268dc38519e9346600b80190079151e2a386489a2f193c2e24d15871616aa689c5470d85344623384fa9a1f1194686c4b51a172d1434a4d0994f212da683c8050ea213e24fbc9f70d19341623288e8942b18dc50a4d03807200d425b4d0180aa1e4a67fc321197a1b1a67ec2b9199533ee3dd8be718a903d653c899118f203d45974cf98572064c1a54cf786b210541c74aa589c60e2455285ae872b0e546754cf588ee135c2534cf389b612a2678c47708f22632677c8110e023302676c389095533ae23784b299d30b345404ce788ca12ca672c4e90d3d043e07384e1021d25e626e897899c71d443db4cd799ae1432670c6a10dcd337e1c48cdd8c3a16aa66dc4870d2130ee2c28c3a99b325742bb894e99af05f42894cd583ce172a545c937151624d2669c7530ed933464898ba91281333e62e88d6999b189435e4ccb86423302664c2bf0d29331e063815c998b0b84172828f023932f665e88169987104c2304cc186062c7265fc6950fea32f65068a1a978720641cc8bc2997716145314cb988ee12aa65bc155022132d654186c690bf0fac3c5805510be00320b4c4070ad1027e0b4809f023932ce02180fc9963005c3d44caf802e1f8a652cca511bd32b634a888e993332644074cab813211c425a4ca98c7e255a653c4530add3296297853b18ba24e2012c027004a20bc07d4ca3871216ca650c389094d28a6238809f0969152e2a58a28993f10dc2594a7b8a9629ec3244c7f8a7e31fa64ec81d1937064c64ccbab0ad5325e35d86b90c72263a64ac4df18b515e62bd85790dd9324e29d8c78992311a423586ec991f0dac2d74c8d8b0e16b2645c1ab0459322623f84e118b5321e232893c990b039c641c4df075a1342640c1e5076a31d263fc4310ad12e1644e8b85115d31f61b884928b0711a42c1873e98f71654110860098f3119425a4c7788ca1cfa63ac019002a00fa639c5850b591c4609e825f0e2131c64be86b898df11144ce4c6d8f1a115a56ccad90d2931ae32785c298d310ac1f54c6788d211ac3744c658a6a3092631c4750de1318645c88870e0d317e2ef891498bb11dc26d8c5b81ce133a62cc1910ad5315e26d84a698ab1c14629c4550ad13146316867a989f2b142304c4d81ce0aba625ca3105761a52543ca870fe531265d58568988f1a6c16684ec988b1c0440f4c438e3e1cea620c57d0c7e1d7c40b86c2987f112c1db4c3d8b0a170a61dc62d0b59090e07a856a837306e417f82810422090a61cc0d5055d30de08c8982985b1d7c61647e58e3e1c22326c7e50c9930d604680890add30ce30f86b68f131cf43c48456986324cc298893e916722cc00c8015002e1da2617c377001a1df2568c7510fa62b442f642438c1e090a616c817184930ae1b9848c985325d438e80ba984f11b425a4c2586421b1a4c6c98d157f14d429d8930931b24f42988948843b087430148998ab2156c00c489584562632448c5cd126922361e9867e9113254c2ed88f8910b299c0318881871616c243ec27104ea06c243cc1e30b9521d61158c130c0121c660985fe90db1124222836890d3010401e84d090cb11241df486392c2182c4a9485d81f222da42cc07d0ac92146017802d053d15862ca86908abb158403f855c908b0604268484180f601dc2b2483d88f6164c3484839830203c241ac58f0b8520c634881a90535012e047804a905b12ac0ac84a6905311f4348482781da0aba411c2450c01202600d8808902b)))) (q (q (ReplayFast.packedGroup 6 0x11b42c4858b0106025c2c388bf0b4a230c04288250182372c34a8ad90fea27d45068b390d4e1a8c2088d450c261f926e5c091011e0adc06f810697372a342d288c30126023c5cd807100e601d4347869d00b62a342c3858908021434459858b01062d1c4558dd319671694461858511760e245d24afb80e201cc03a868f0d3a016c54685870b12100428688b30b4a230c2c2858b01062bec44e8cb30d2a2d1c3fa88ab141a135c1dc84d50d4e029417e84ad0b4e0a82659c5a51186024c0478b9b856e0afc5ba4b4788ce1694461858511761a5456c87f50166283435382fd054207242ea88a095f71a3c26f80e11b012a3635088b70b4a230c2e688bb0b1a2a343738ab68d3b1694461807100ea016c34e8b9b196622dc5a385d9114e159426b8dcd15f52d1e2d288c30d3a2d1c659c5a511860254049807300ea16142c388bb0cda174c4538cb30cfd2e6e2d288c31b96229c2e985d91735372e6e8869d012a024c03980751bae22dc2c28cb31b95375e6e886a100b2016c2cc863b0b77169446180950126023c2e6867f07ba16ec45d4dd589f217943614dd18b1a22ec2c3879c9a031694579c5cd11851a7634e86a115ea22ec57988a719661e762d2879c9967025404785890b460f641ef84c110c92bd602c805b0b1a161431d4af38b4a174c4614a8d8b1a161457a47339a02115a367c78f08ad1a7604a80930cfe1b3c34245a5812a023c03a869d0e6622dc2c285870b12169445384dd077e0f642d18dd08b4b1ccc45b85850b0e37443048b07118e162403a83c107721a7434785a5115e138444e86a310162014407873113de2eac54688cb0dc61a6c15b81930ad614bc59884d5114203546594a8d80b601d439988b70b0e162420088bf0b0a22ec24a863f15e5169639988b70b0a161c6e885a511761a7404a8093011e2a3434186970412175c4504a8d8e6622dc2c284b10b0e37442d183c10b161624041869d092a19bc3478a8d09da374e06484ac9ba30254049807300ea19fc34286e30cd9373e2ca85930192020a58bca5f1b052bce56f86c28e67166434e805b15e6138c4538dc30b9e1ccc45d4af38b321a7404a808f00b6373439988bb0b9e229c26e8b168e67166434e8093011e163457985bd0b761ccc4508b310d2e081a579c0950126016402d8a4915e52c5e5ab836307b11a763478495162e22ac253869d012a024c03980750dc6373c45b85850b0e168c6e54dcf8d1e125458b88ab0952373c06489b89b9f016c3478495162e22ac253835d0b321a7437186e509520254049807300b201d406480830b2a18ec6e5c66d0cfd2fd66b38346962f1a7424a8095011e016c2458bf5116e373437286e307be232c4538dcb162e2e462e788ba962f231c45b80950126016402d858d117e18ec58b8b910cfd37361ae83909b971a3c039807100ea016c297853b115e1334267853515be0d8c45984010a1e165405580829b932c1c4634adf8d1e2b7a5fac587117e161445d85890d3a1a3c04a8093011e01cc03a86e50dc6231c465866d0cfe18fc30485a307be1a8c1dc880513de1aac3618bf5115d371e09885129b870d741c747a19b8622ec58387a1116d37161ae8d949b87195c5244dc18126023c0ef82c9040d36fe348847d01050a46379829096e314ec59d86c2969f0dac2d54b1394ba2d3a4f1c9e3114e36fc45d8093011e2c4c5b8853b13e12dc64f188a71b7e22ec31e8b7095330dac54c86a296e317642ef88b711422c562c28a5a96271a542ef82b716e1278e6df89e30a7622dc45d8095011e016c1ee83df07260d5c1c88b150d2a1fcc4f78a5f09720354363831b056a077c5894b8f8c1219fa58ac091011e0adc1a18b8f1139278e6df88bb012a024404789e307ba0f7c455839306d611946e087a30e8227d43fe84910d2a02cc15b834316293706232853b096536fe2588dbd8b6a025404780750ba6349c4534dbb8a1a22ca6dcc0cf0951349e1ee8d2707bd1bae1b586ea9b6f0ac401782ae9b6b00740694cd399a60b826d9c22b0c0936ae14f829b02ae36aa6d8c29b1b5f0c2c18680629b5b162c14f829b0b5a16bc0ab84231b57095c0314da985a20b4c0234da78e9620726d2c58b0b61318e212815b00c51c2e2398c628af31d5427c8d110d8e10d40b5809b027a0984385871312ea1cf4378857902360a343af47db86221ae20a1cc530ad215ac22981430e0d1d362bb860f042217bc172874d0fb5368e3628a2d02ca09744ba4d9f8b8a367c2e14da18c9e31ac2e28d9f874e07940204d9d80aa1f8430c4d9b8192034409a4d3388f234cc565478587d61e1439e4d99815a20e23d9c89d002e006400a87b29b2f0ab4158817f01e133ae14f80a917ad0d461a88cea93a301cc038807508c611e425985311165003e00789d09a53003c6944d19801e346250ac00f142931c60078c708f97003c3e54a21801e288264bc00f192d32060078c8098eb003c63a4885801e221243ac00f10e92256007889480f3003c03c4841801e2102438c00f10e101de0078076807b003c01e407b801e01ea01fc00f007d21a600788688083003c0204815801e20525efc00f17bd299e0078a669827003c6094bd7801e2f5a564c00f159128de0078a36931f003c4c749cb801e272a031c00f00c525f6007897c9b2b108c1c74d938a8a1b0a6c8c41507fd) (ReplayFast.packedGroup 6 0x3e445b88130f321baa4e2c2c30535204e0da8c9f01f222dc24a81c9036a16ba3ccc799092a01d4409847b08fa11dc04183b713892bae0e48aea92e7139c16ac2d50d3d1e6624a80f9116e0e245db44959142125446185df114e2e64272889d12e6332224ac8a10f3222ec4ea88cb14da22840da84e709b2227415c8193174a07946df88a101f222dc57388a7113a010c457849500e200741c1847b01e212b450e80b3063603fc5bf8a54974b136427380f9116e2b9c0da807100ea171c1db801d01e2274a3ccc0f9116e17542eb88c315ce229a37ec4e7177503e607c88cb0f321b8c3cc80f91196275437e4b91834e07323b3c76706112ca606784ac963308ac300479991861e6444e85cd0bb62e9445d49ed88fe27b2579c1d705592ade16784e5019e30823d0ca0d15dd1e6655b879911762bcc07c87a111952ade07c88cb16321b8c07c88cb0b32025404986830ca22ada58cc79915e622ea571c01b034a2f5a42ec4830902020a3cccb290f322c6445380f9119603cc2cc8657036a0254047805b0b8629441d384ef07220f7a3cccb19114e16642da879917222b8c0f28599036a36fc23d837b10b92e4641e80f9119619840da807500b6265423c847d07fe020c30381ab15c52ca607c89d511952176253885d09592c6607c88cb0bb2230c4eac6e313a92b8e0da80f91526232a524cb970d8903e607c8b29115d07b623b869081f303e44538bb501f2229c0f68ae3172103e625881ed01f218f45248bcf036a20a46cf4a49949222740c9853b01f207b45e682c716312f3631e809501262b8c45d8bcd118e19fc3048b578ad62e1c3514b199156292444e8193096203e431e8599163201c45ab801d003e03c46db4b1988ca14ec0da85c3072635fa524c0f903da18f41668b19117606d404a8093149219fc2e188c70c120e4c5e288ab1ba3139c34f4bc58a7611945e24b1983da14ec2588095011e01d42da896911562d6445384e91a4d07b646181ed1631373e3878dcd864a29526e5c23d04820d326e0c40f0ae107b646180f90c7a07b2653c23b0505278e16282ae93a314fc65341ed836a176c0f640f98b3206d459488af1b96230c2ed85cd0bb2278c45088bb0f32229c6e08a5b03be2274277864f0b8e0af407c8393079a1a5425687f314be27426e5cb29115e373457188a10bba229c29d82c719ca372a6e6cb29115e14ec45d85d10b9e228445389f309d2372e44e819314ea1aaa594c093011e2ca446185db0b9a228445d82c3158d2ca6163869f09ba2ca26dec5350d8536ee0d281cc9a1f206453c8c78979b1b945e64d01890e12140414cb386be0ee264fc4970d212ac6558828282db1b1c0b684b486df0dbc2464bbb859a1a7a5d2cdc111412e6e19682ae96e30f8430485fe93ab025404989d496a3166c1bb4b4d83560bea5a4c4850d212d1e06c854d09692cce21c8c9e8a97297c4f7854a934b121c4d24b0190c20214191832512e92be60e182a095bf0c8c32586c49373206440b8991141a2a642464813836a1a423cec3030d4916ee18283448b4b0ff4286459f86b61a420f6ca5b114106d60f685bb116e1694461805b1b9a2d2402d80750f3a22ec2c6858f0802167c46385bb036a26e42978adf102526e657c889d0b761e7445d858d10ba2d1c4dc88b70b4a230c3478b3319062c02599c5a5118616ec3ce88bb0b1a217457c889d168e1a543f98a5f00b607b46e688ab012a023c45784eb08ca2ccc25949b98f3a22ec4dc81ed1156169446180d501c2343c4574b478f3a22ec6e589b895f31e7445d805b0b7607b46e685a5012a023c07984ef15f213ca3cec5bb0f392bee14f80a517ad2bd61b183b8951b0d8c1df47e58182041a1a1c23d068907b61a188af0b7622dc2d288c300b61f946e181ed012a023c1ee83ad16310d0e0f685a51186167c46389e315e907b602d85bb0fca370c1b585a5118622dc2cf88c70ae6135c27288af113a37440f685cd11760d0c34a87f50fe628e44f785a10c122a3457acb5111952a3604a809316e11f962cf88c70b7606d434784ad116e129c6e780f88b7716142c3859f118e0254049807300ea18b433f86850dc219b22cfc5bb0fca167c02d80570d4214b23f2c5b50b0a1e622cfc5a5118622ec5d285bb0b3e12c403a88bb1a0222dc2c483bf012a023c1c483d88d3b04c417c45bb8fca169446186a10d1e016c34e88ab094e2a3445b8dc30b9a22ec57a85ba951b169446185850dd72eec45d469d8dd61f9434e85a511861a3c54685850b12162c45d8083014a133c6de4a8d8b4a230c3f2805b091637345a646eb8b4a230c375889d057a1a743f2868f095222ac2d288c300e601c403a805b151a22bc23286950fea27d42468afb1736161c5a384011b752e6e3f2836b0b4a230c5a6cb49116d2bee1b58095011e16241b188b707ae0dc44534a8d8b4a230c4fd869d0fca1a3c2668363099e12a4455807300e201d44fa8a0d151a020c055850f1166119c5a386a3091a167445b46eb8d3a02443f2868f095222ac2d288c3011e044408482b701aa037c4dc88bb0d2a1fd450686eb115e13341b18083151b162c2ca8b4d116d1bae2d288c30d2a1fd44fa8465168a1bac59c47e58d3a1a3c039807100ea016c54685870b12162c20080830a1a22cc57d88af173622743f288ab018632cc25647e5913a)) (q (ReplayFast.packedGroup 6 0x31c602b8c708f97015c3e54a2180ae288264bc057192d320602b8c80910b015c442487580ae21d244ac057112921c602b8870802f015c00b401580ae005200cc0570031226602b889897bf015c5ef4a6780ae299a5f1c05717c5304e02b8c128f7b015c3de47eb80ae1faa564c057159128de02b8a36931f015c4c749cb80ae272a023c057008d012602b8048937b015c4de406380ae018a4bec05712f9214617c82f302f621426a4c4651a921a526fec6591bf70eac2e44df9928e35b44b34df780ae023c00a8019002e01042e44df58cae2a4c2e183ab01212d861648b609be7187c3014df180ae146c28b80629bdf11ec23e829f037600f26f6c1531a61376e16280cf1bb537ae1648c4c9bd316242c587e29bcf015c69486b91bcb09541504caf80ae00646574b6580ae15542ab8b649bc71b6445382b49bc31a3c21184250959377e02b81c914ba16bc2118daa9bbb27ac6b64daf80ae36ba6edcd31053e37661298dd782b60c626e9c25704aa0a8a6e4cccb1ace1e726e2c56918b21cca6dfc05712fa1802658c057003232c26d9c0571a5218b45f648ab80ae0ac42e388ab0b8936862238d8b88fe14544f6850d1b13053c4ea4d7f865e0bcc13886dc982f060c60b4d358a2e144a5eec94f127e254c5ee88d89a570a541574d158c0a17fc138822c9a03015c00b801500321e42664c5ff1992180a393c0db01761c743934cc98b2a09bc1164cc380ae147428f8d2918e132ce0ac829c9917015c3168bed0f9531d602b8389194216ac2d7882d084a09540314c6188860d7c1ff43f9803e0fe41174c4381da0ad243ec1bd10f930861db8bcf803a03c25e6c66b0db927560bc89d4977704a417c4bb5875213325d2c27b040d03ae0758076973305fc0584b958a762d642328819102e20744c88a79141a2eac59c8b2f09661a8c353802d06e605141ce86170e652e1621d8cc296eb09141454b73841617b25a7cb6f15061e725a1c1e70b892c4e3af88170d991c0e3818aee960f1e745418c2495a727bc3a886c70d8613e4130843515a52c0620b840095cf14c42b44ab988ca34d43514a658a2a14340a781329487017429649d5815604ca4e8c057002a34624b4cacf0a2a14340a784210a59232e0ed82ac918f065c0cc8151008a0432461c2cb05f606ac0f448bb866622ea45fc5590cca1b5a45dc6670db122de32e88af80ae005c00c80150fcd0e461ed83dd08360e42455c17f1379229e13a808e914303bc267408f80ae023a44ec60b0ca224da294c0570296018a292c52500be14a243cc0391a5520964258c60902b18bc68a48138b1a36823f2c59110f11efe2ca8db28f5319843d4437586a60dd23d7c26d19151cb62218cb28b47168c6e246f9834e362a101c58d0f7d06d602b8017002a00643d7416f954e025207cc0ab1b11025602b80150032005c40a409391ea077c4ab409180ae290a047c01718e9020e4968967192624ea03ac7350f3d01c61668ce480b70dac2d9405781f222dc02b81c30129015e02b805b114e03e445b808306fa01d202bc057118601c404988a1057e227415b8091011e037c3f2409581f2275445b409380e20adc07c88b70126023c5b9407385fa2d0a038c07101f222dc02d88a7071201d2038c057118622ac07c88b7036a01c434a87f513ea12341b5807280e306d437c405781f222dc02d88a715ce0b1c4558b6b19ca22bc44e8193010a01c43dd89911b9203e445b81b500ae18245a78b38810b006c0e18bd680e301c42b5405b80b6205c55c88c3010a204c45082b90406227202dcab9118605bc5ba86e31196024c04a867f0c7a01d41e081b500b61aac58940859572230c40988a10bae22ec58388c700ae03e445b8a65117e184c3088ab9118605bc5ba86e31196283404980950cfe18f404288250d4e0bf418386ef040622740c98b850e5a1cc44f787bb0d8a274458042039572230c58388c7141a1a9c17e89f500ea0dac4b482d31156080c14e4b859572230c40988a1008603fc0598b7f858e0a7255ccb070d2605bc04a809315721b9c3424ab982de025404985d3157219fa589c8af0d220d6c23b838c960f03e445b8b07118605bc0da8b1295d306345744b75812a024c34249d5836a05bc2d648b393ea2ce203ac0f9116e06d4039c16f0b5501c6039807100ea14c44ea88b295d70cb415649d5836a34043484861897221764ed8a548dd7039c16282b082df03e445b86090c5a05ba24acbd715f6006c6db416f80ae231a02cc9b90d55015e37586a3101628c45ca86a310221c044078bab100a1d4440589910dd6125445586a101f222dc0da807300e2016402b807502de070c163885d115e119424780b3053a0c6416b86911a0222cc2988c590ad634440c9818d013602ec621811a90bb06d442e869082df204c45088ab036a2184042882513aa0bf4348846315d60a7c169889d03261fb4247848d0ae215ac1a3827f050202e420686ef02dd2bae23189ab115527560da805705360a8416980d301521a42375c49511561a8435182b701f222dc049808f0dd6230c15d8b748dd7202c53c8991056e03e445b8091011e01cc02c80571026228415c889d170a2cbc0598107053e0a7406a81c30632324c465832d055a27540f44495892a1bac461881381f222dc049808f15d5192629f86488f33033c167829e8dd7) (q (ReplayFast.packedGroup 6 0x3bbe76481331ddb05341504eeb933a0d6403d48698a9e006400a88689da73b4c6124ee986ae0eda773c95f0c7e2562772c2cf05393b8e01e8db69dc315542868edf890a121c03d4ec9814e3b2276ec6d30dcd3b6e242848700f13b664a9891f0b9e256a76bc05f00c20c6276ac4c1076d3b4e6228cfc9da308940d84ecf865e0cc400b4ecd84ee09bc3004ecb866a0ccc00b4ec9829604ca763c9290afa249a762c8ff08ca23f2761c5550a2132a6654895c9d83253431f894a9d7f0ce449a4ebd85a20a6a75dc9670a7624ea75cc53b12653ade29d893495ff2bfc4a6857d12953ad649e8b39125d3ace29d89389d63164434843138626018a757c3d31d5b106c1c64ca189363282755c06307ea21c2754c6010c42304c5ddcdaf17753a9e0bf817905f5169624285a49d4b1a3c2c284d1099e112457a4e67802e399a751c4791a6626742894ea18ca619544e84e9f9672123423389309d3b0a3c38b4e9b8cc21b7274cc1bd13913a5e24d8e9589b636e2749c4db1972033c254842117be34a40e282a29973033c65c4e918b0a171261bc115186d3a3e1d685c89d1b053409b4e898ab63a22745c6e11c4d3a262ac808e95570dc45554e878b0a05ba742c58518e939060be82fb182e092411747e583ce0ad472084cb0fc93a0e00a81e718853a063828e7f8e6e046a73ec2fb04da0ad24d3c65f134d2ed626b8bb49cf7076c15a4e7986660cd400c4e77895a040c2534e6f9cca156c7374e7583ae35ea739c019075e2262738c33501d20ad26fdc6691bf539be7328559002939066bd82b5188639047278e6d007935ee19a8d7a92db16144b64e6d8766172a735c9e51cd303b47274e67802a00643ef4e6581da120c26a4e63854e0a72128c6830cf609441454e618ab603bc19a807d17d2170444c84d5090601da5b9cb7305e5397e1618bea9cbb0bf414e4e5b8032005400b80209cb30b0c54e4e5783ce320426a40dd813203723b6c3031982282c3b64d198cbe197468c4e558586232a729c38b094d394648a891d16162462727c5910b1e00f2726cbd701a601740e64e4b8b8a39260f3816e9c8f0a2c5f24e4583860a7a721c1e706660ab2720c6690cd6274271fc15b0959226644c848109a913ae02584eb021905260838149032d2ede4ad88f9176e254a71ec32d0db938ee32a82870cfd38e6523856c845b180c2ff81af04592136323884c96fb2f1c36c865d13a11ad635a8b7c9c6f032c14e4b7d853a032c51b43398a7638dc35383390d2a1fcc3fe89ef175629de5be8a54867314ec19c833f14ed38de29d880b100a203c51889ef17561a5452a833d0ad538d62338ad89c6338c42874e3388f22b2c718c50d02520fd40314bbd89b22ef2608c311182138be27189f29c5b0b0c6d54e2b857a2372714cd9703ae00fa713cac91c0e388a712c4e3163d388e35c86b70a4234a270fc1bd0b5d38760dd829a9c371aec35b8e078c6634a261fc5c5187e171a442c1c30b61126e70387f5141a11dc24d893b110a385650d88fe980706040c18be8844f089c00b449b88ee300c499847d08f6008424d8633146e34a470f81bb1b0f176c475449b88ee11f423d80211b0e2f7c24d81bf062a0a826c3c477180624cc23c8931110a23fc23e847b0042262449e8321140a206451885db11d606ec34a82b7057a0a7c06788d4980711dc23e847b0042070c44e4b3d8cd61b6244ec89d062a0c5c601489d8542387c24d8a150d79221670387f50eaa1fcc4f784771b0e385417e8a0d1c3a381c3fa87550fe627bc23b889d1266361c70a82fd141a11f423d8021110a2cf470d48858d1e069c10f88849c430be40bd81349c2b11dc70a893c9c330ca400b4e1588ee11e449884631a99361e23b889d1266381c3fa875508fa11ec01084791262118c6c38e191c2a018c19682f305ea08940898121002e197436e852f09f5387e06882a09c330bf423b889d1266361c70387f5141a11f423d868f1c3238761898e1b8d4e24ea70cc02114ce018c70bc1c10b59361e23b847d08f6008423c868f00be018444281a5034e0cb415a8d8705f5385602e821f05e60be419881349c270c4c18880629c231aec35b8313142938261f1870698071a3c0318881942a220244ec477113a24f47048e070fe627bc3fa8a0d167a24ec35382fd05e60c6c67886c6967b11dc49e8479126211f423d80210d1e263450286c3063618f417982fb112a0c4c49b81350c7e05e45f48934913b11dc44e893b0dc23834564831117bd22767048e070fea283423b847d08f6008459e865d0cbe227400b86a50662300a59ec68f15de24dc59e86009c13381c3fa8a0d08ee11f423d8021045624dc7048e0f95de24ea704c4771c1224f423e847b0042087c5ef8e0d8dc22dda705c32d15d61b7415a82c91071382623b847d08f6008411589370356381c3f989ef0d1e382431e863f0b8a24d2704c6bf19e21b0a4dfc5771616182c4df4e078d2a0adc23b847d08f6008470382b11b2e033c6f78e049c0f075c702c2bb11d52ade49388f111b62adc48b434384820d0a701c13500c605ec188821f05e538063298655002937fe6ff88ef0baa252a6ffc5cd0bb623c2631c9510bb623da02bc05718c536a602b8da89b57015c6d54db180ae36c26d6c0571b59003e02b800e9a53015c6944d1980ae346250ac0571429) (ReplayFast.packedGroup 6 0x64c46e504983923592823c3151fe1411619986dca08701fc00e83f702661452820c253029a018a81fc0ef13a140f64c786b31fe140ee16280f0a073112c223836900f540de57a84d49b43112c6d047ef87f61fba812d0250db526661fa89989eb3017c2128f589ffb1b847fe4f9f890e3e7a7ccc5871f3140d60a68318a067105c28a50319596353c0bd8ec8a01b263c31a87da9f5b0fec8178fad12f537ce1fd900c84df09bc6f98503186540663709018a05f304c7cc502d8cbe1b626f1c4f109552df61968b7d1bc540ae00b80190f5940a66a78803053e06fc6f850278666269a78cc90511fe23ec7628adc96573c6400c8b2aa04b197c19a88aea0471fd45068bd0a0430cbc44a8078a03f11e42878ec9095940761998b9ea0370cb45cf50198ca21b5a80bc9591f0224b280ac01920293e8602e8fa0a02b00543c847f9890a1fe270ace1512751e463c887e699871b846614fe79fce2472070c0e10079404e162829c8e5f1cbc6bc5011826201ea807c97d0d7938a623f8e289987330c619500d8fde38ca714c485090e38a2805c595036140260a881530539401e4678a1b11c1401623580baa00713946dc4e9d98ce3a743744fe58c423f92800c6a712cd3e7628a81591f393ffe13782f49ffb14645648c330d6e28dc3de814d1d46353a10ecc130caa08727fdc01b01a53fe651b8a6a9fef14ec4884ff582ca15aa7efc6231fbd3fce1858f3a9fe307144e24fef80f610027f6c59307fa1fba7f5ca1b12093fa650d88fc9fcf286c47d479194361e427f2c3f50f7d3f8e1fa815900c52e667cf8b9900293f86094851497772eec0314fdf86160a2411181c504b13f5615c8b268f1f31642b486ef085a1e3c7ea4fdd825e34947ca48958b2a22526b7c3231add062e02a86ef0f2625d422b818a9fb731146124fd988ae15a27ebc32b065232ba7eac97508ae3f4e0c6856c9c6737c47194fd18c420fd422f83850a2e109a7e7c08901160d2a658c01519613f3622f842686273f0c60883129f9734a435e4fc99b5e3f0e17a82f302523f0a3fcc5930ff13f1e04680890ae13f1629f854112ea35f43774fc38446018a718c98f1c613f0619186c48b770a042dd4fbf88221a8a5c8c247172135be6be8d6e9a8b35143534fbd81aa0ac27ddc0ed074a0102716ce2d1dae27127dcc2bb057a23327dbc9050c7e241a7dac0c91a9d33367da81cb131e33327dac2530c4a161c0e18d2907ea34527d9c1cb131e1af27d8c7d9103525ae272896a9f5f037c01e496b88f225aa7d6c14f0a293e8623c80d11f413eae7c886909f5337c46994f959be22b2a779cef313493b867ca8ee09f4f15544d64fa5923a0e6449d4e198656386278ac9ef144e3adc6bc8f149f4729ac0e5898e950b2a143624fa19be212b27c7c1311f1e26927cfc131134a349417a85151be2056c7cec4170a5932be00a8cae9a8319546a04f9b8e5a13526c0c01913a236027ccc3fb0ca617fa7cbc4a7095a033c2784f919cca3e427cac3f700f53e4e1fb8018948701845214f919f1613527c7c515082e36bc7c6cd5705e93e2e2c4858b00793e262428019025e14527c3c53b12413e164b28a83121126d67bb856a86230c444da4f578a0a34946f84bbd89b22ef27a0c2871e811d0e7ab86c283ab1d0c0ea4f83923224a44aa89371f03119456e4681887e113434041e183c209e22fec6e3178d142e28585fc9eff23c431f88f29efb11946204f7b8a1a143c20a812900c53de62c88ed103c6005a7bbc19311b53dd611582fa97f736bc5fd8efa9ee70e2c77d4f7192ba176c4794ed19da2005a7b7cc931269216604088589edb11e479884a89ed7079c1564f6988f23cc4751899d1ecf01fc7644f65858e0a7c34881a910053d8e150829b05a6034a7b0c91b12ca24e47598bc314a92a0e50d8a8316dd3d7e07189d09ebb241c4af88f319fa2372080c2ad02020ad27adc32111f53d662888f5902653d5e3638f571e393d66243850c9eaf18fc7a94f4b890e3d2a7aac0ab00793d4e19089049d673acc4b24c87990e24ba786cb6f1e193d461908f4f8a7623fa7a6c2e705c205ac08e4f4b856a023c01f8f4983c20ad27a3c92712422b744874f45814a00f27a1c5ff04e218127a0c1db04f13cfe0e28d649e7b1b7479c850c9e77071414d4f39888e2672124c24905413cde1c28d289e6b165411086049e5b048c0968f2d00c53cce34880ed0b2a00f2798c50d1e46144a797c64f16c53cb663d80769e5724ec4ac8add12393c6e15a8f1b05593ca649b8f1d14a93c9e15782ad007a07844e84f25988a2c9a791c17d1d912cde4f78b369e430c84481438f99ee0e3c210850c9e3f0c844854f1d8642241a78dc2c51b313c6600a81329e27006c0e64bd19e0a1a9c5778bd0977b11e45de8f1309a1355e1948d569e2f088c3024f158a7624da789c54f13a13bfe0c18efe9e2335e475b4ea193a23a841fd86029e1f05fc4e84f0d8d5623fa77ec485003a0ff477e4f0b925a119449d4f0982b2056c1504f0782fe05ec05880769e0b286c4814f0381020cda780c24d049e0a8277ecefd0a293bfe03f817b133a145277ec14f02f604ca77dcdaf054121a623f88689df305ec03b84870a1d3bde13b821d19913bd64d28eeb0a193bce00a84451b8f121c6e34ef1882a0d641c6482b95f60ac2012c0251055))))) (q (q (q (ReplayFast.packedGroup 6 0x36b64fa8a0d1b5a1d7a5c7c4651436202c407899114f21cfc5d58a1f16722cbc6818351051e0a3462c856b0dd2064c42ec71b01751a0e1de90ab20ea21645ec852f143a03540c089d1087e1134341893b12ce3c7c42e80828d07287406a8d1f058e424c2328b8f096a1e8c5068fe70b9e1a7c34184ed188e040c0f481c916192e3e23280d50d3e13a425a8afb0f46069450681e90f3a07c45c750ab877a42a62ab8555214f4284851c9d1011e274a842d0a320ea4212852c1e903922bea851c3bd0aae1554850909aa0c733946cb49a79caa4182137c26f134d1a0e4a8906312a5107e341841f0cf94286199902ca13f2984351509d8f2e363a84dc0150032426a816c6e320591ed600a8019002e1ed284dc0170fd142663728b30a12f1b8c59847cb8dca1f2c34c4b1f89d22c7a84ac5550aae1b8c5d78d00a12733fc49e446f88de0e6c3d2478f80721e3a2bcc4670af137160138dc48273006c09c4d9788fe365a83ec01b20f921a62a988688fcb0ccc3f24e4183063902749c2cf1d25380e23384fe8f1f30d43c74579804e15e20c5cc350315371661a8dc4828730d40a14b9982622e626d1c08b1b4504e6701813894f70e7453d47e58cd61f92720c07d1c81379e0308de69f5b15547d64bfb80c22fea7b4c4a51ed13be60c18ef89e9712147a54e9388ee3a4a6c5c5511b15087602e821ca043199c8104f918d1e3e4277ecefd0b492b562c88ad49dab11dc5da4e9789623a5a43ec58b10f934d623c8d349903079c64048758b2a21d20e0c58b0381352e2248ed487f302041fc44098812352a40ac585102936662638d989b230d646c8405784ae015a517c31f031a28ba848c08901160d32646c625191914f629e908f831a15aa845c36b1671421e191864b0d95420e29d8bf89f3318747cc414987b20e4c22184b701aa041c0a4819702aa1442829c6dd055e197c32e8f5e9f77161c3128ccd0b591ac63588c191a513abe40c899120fd325e26e84cf1f7613323e5c6e5192e18b43e586b70b12263c129824f0b663abc3424d678d0a110423043bda0ea0ef23e5d0530c5a1f2a1dec2c70779332e50d8d6719953e6e36b86db1f4e197c7cd505f88fe27721dec3bd0d3e138423f90829b5b2e8c83f4d8d83922712588c4711621311e0e18dac950710842d543bd877a311c4ac893b12ce24b42328f1f14fa421c48e43bd877a2e4c83443bd988e421c1de8d15150623fc486853b20be276c78c4a83877a421c68a8c47058e1a7c27690851b1a24f482c8a829b1b423c34785890b1632cc6c686a721161e426c6c80b1b1a264483f8b2f1dae0534059907300c5423e2328ddf1372417c48f908d8bae23e268ac5870c3a16ac2d68ef10396070c68a508b85fa030414e4c47a10e2c7c3718c46a113070c4e44f439e861be4302508780e20b1c6cb9083a08232ce659850e9b1b202c40289ef20be321c6c68960988b311452a505d82ba05d40cc5035872611441ea4cb38a2a290c20b8dd7196614b256dcadb18f90ef65c983bc9f3711fc26e8d8102f605fc7cd8514877b0b1c1de905d12b2256c7a98feb100a27bc52a9035126941761de903520b941063e4829d053e3b5c82050358d3e138423f9034a0bb13d482e890b10ae224c462892d12a2259c49d8ebb1e3e15d42328c251032205c40e899114f21cfc3a98bab1856020c259828d051e316406a839b073a28744e986f30de209cc39e8709066e027c17f815f05ca0834389505d877a1a7c82e8d97206b143c3e4829f053a3d940e290349b2f121c2428d9720ce2f5a82ec4e920ba41964a985cf123d4176831905c8f93029c0a580d2877b29641de87c920d133be27082d48f931f2434f82b705a633ba3e4ca431bae1a5c26e84e120c90ef61de90830d3e11fc2668a431bae36a482d83a5157a0f7c20e852d02b23c243e48848a1070ef427084dd14b21a5c5218dd720c941fe34589ab0539419614e815901a6007473280ed104e0ee44e9827300fe0cda1deca5914da1a5c1de84ed1486375c14e829b02b2034c296801b003a0294210841d039a274c50e81f504e60f6419b807f077d0ef6274908309d24214832868b09d2290c6eb829d053602cc08181590182123c4e9852d0f2a26440d2842114be202c01f907f17a212141de5085a10a23f2832d08520ca421c8318950a10f4214831893b1d762d6448e4cef920a25644ad8f5311b633bc7f5506592a6321c48f857506e241e2831d0630b9e4192842c92d125e248429d8cfea0d324144ac906912b5420e486905da0ba240a840c5d711dd41fe75d8f2aa0fb03b46db507b992e414c694507993ee123283bc929192624da83ac6e5149e263c70d4e079c0e1aea839c1cb053d41c603b807b00f22caa1dec7f920860ef2837c03d13a541b67a28802a0d70dc448f502b802a40aa56dc1b315b541a675b8cfea0cf069401f50659d7233fa831cff719fd29f61cc8a7ca0bb23fc47e905d11f5341668288eaa0b711fc82d84cea0c30b1c2b08f650d2236dc2c98f44a0bf3ca431f8f0ca0bb14ec5ac505b899a1cb46845059927a18fc49b5057923218fc48f4ec19d82254a82ac9290c7e24ba829c6370a3a1ada6c4c9af195d34262868d890a2906160c2880b01aa3422828c98f0a0e18ac79a4c7798ee24e20e0c639038216c2827c4470801413651186bca097) (ReplayFast.packedGroup 6 0x205c36185410d8a408468786a71016203c3e78bab0b7200e419181930ae202341e2897ea04325447cec5cf12393aa616588cb1d51343e46885cf11b121a61658c8910d11f2e01187cb08fe0b2c5a088cb0b12162c4d3813101da209c058832b1a1e3bcc2a78f9c9dc73b8c4e94f8f93f23b8e0488a1c96031454580850e9d7b0c6c6bc4ea98a9e154c261808f0df5131626e84c515ea0d8c37d81d700f53a860d682b49c530f6c1ae839091970ca44654a458ade29145fc4d0f81da0ca4195808f056132260738a9e90d313846448c4d065221a2681cc8901ce0b34626854f1c3236da55ccb41059620dc2ca89a7104e04c4076832b1432024415849a7807a00fc1584993870216aa3c7c53b0d8e264c59742919a1e2fe2011c693013e0a448108291126a1a4c04f893d004624dc82c857d20ea24ec7c7893315de182c381880d100a173c29787d913de24442f686c504160c6c7cf82fb025e0b1c50e8ce501e11c360e48ebc80473b8c349809f1c02008a148d0951c520a4449389250ba223a2148c693013e0a442fe86e31f4e3d8436f4291a0ea269c2328e29212a2bfc349809f05ae0b1c75482c709ea3a842328aff0e1a1e3c55c86a31b5a202c3d189911a06287c59c8b2f06da02cc04e8803033a0a42714d09520ea269c84b8e29124e24944979055125224b47f2c53b0e0538a623282d120ea42544d38aff16621b8c7148ea992b625646d687a3102e2d7c6494e2989ea1a4c04f82d7212a269c83a82d116621b8c386846515fe1e3c55c8dad0d461ee440b880b132241fc59780b3053e06ec7548ed919ca238c6cb8e290326165c2b583670a5e145417680f914393aa65e285b70d551e3e232885712ce3aec449895f1dce31048418819102e29e43ea8c93096617b4050839b03420a42386cea108ca2bfc38688630c16185430b853b109e22f46d68b59172a1e8c3dc90870f1e12ca386c46510ae259c75d88c512be3b9c53d86c31882183c3068819102e207453c87d51756324c2598c5901420e6c38487050e1a1e0c0d08af09d43119457f895312a23b0483486aa94ff0a6417c49a78d26027c70089a7191e1b8c53f8fa70aae1b7a700c595045642a47548653002e04bc17c8fe51b5d269e84a8023a0de1a3c830906f212a164c34790750d26027c0118e010652269a700c9c71c020b442c980151de60fec7508ebd053e015c7a2860305d62872750c9c7002a04c434783fb0a2a10fc70082d10b263a8434e829d0bee3d1433f81f113a53a864e3801502620fec28a843f1de6380414c805701623a8433f82eb03e2347a4e3c32b01d22872011c9c70fbe01e403b802294e3119453850a98caa08a475449999332018a837ccdb106e00fc837509597263e3a02dc60900b52fb63178bec9f1f3b8c7c7508580ba072c4e550739b5e018c0948f8ca0d336b440b4f8f8d26027c1638c470d3e41cc347858920d213b460c81c90396169c0238db701f23e2c7c68f8f1b5e219422f83d8983336c43178c18a0d30b1c62390730b121a3c83481c91f773eec6db5069a0d218bc1638c47161a16cc060842110823bd2839c2c720c61a4466d8db7090a00f2834c2d32079418e1688ddea07b36bc6d8829d0396032c0314ee38b0e0b1c66d88370c3a311c52e8ee29f47161c3128fa30b5940862fe86e31f4e3d8472d46df811e274436f500d9a4a08ba7f0cbab00593eee06f8f8a9ec3155c19886da9c531a441658e28831f063c2b54e0796ba336a647cc8f0262356216ac4e905a9351e1fe8f88991f199c11490210b260ff43034bef8dca40345bb49c787f6194c41b89c700f5230e15788c305692cd636386c3063618f444a48378b262d2201dc3fb1fc240ba011c8af002a06d484d808f13a2006400b8e5b056a1eb4011803b172a20da54cc3fd045601da341c9f5141a2a6459c409f8d0624244ab893912562cd4759809f0aea15f42c0894f12ba3eec4b1409f927225947598957125611941908f61184a205c40c8a7909660e4c64980d5103a2eac62c881f0e02264427a8b8f12c6027c3168c8f1966162c5f782c51b6d2fbe46f84ef008e064c5f74cb38c5a16b46d98fb2991f41ec81e81c90d621af204fc39b0ea624ac232888f1182214c4a78c2b0ebe0a3c14686e90de21c1439d82ff013e0b9411a820d0692063443c4b358d0624244ab893912562cd42b985750afa253c4ae8fbb12c6336c3488a1b090a202c3f189910386323c59c4b358d062cd44b189898dc2293c4c78e0713112cd6341892b121224e42328957111e214c3508b8f143614bc29c880b101e264463b8bab16722cbc147828d06d602cc6a3894f1966337459a4cb386d60b0c65988f50bae246a66ec58719b932ce16282c311be13bc023819307be11442b84b35a0fe311c8398ed70632375c0a68cb31dbe2cd26a3ca1b101e2eac4058991100a30ac1b8836d1d3a1c6c3c684570ae2064c0c880ba8d071a0c1de9075215241a268ac42d1b891a0e84285730aea15f43418903120e0b1c34890631a2916062c0857f0aea1a1c18186a71016203c4c88a7917562ce450f8b2f1f02340c63c85690132351c61750938aae429a842d085120a24d449383bd0a5e41d45c78958a10b0ef434182c711fe23f476290751216425442c890d17b2287406a909319251a0e3419084a157277483050938f46)) (q (ReplayFast.packedGroup 6 0x3a8c1c1838b08c23e4c533812713621f8a793c95712363bb62e7894e820b04047d381050aa211e47938f891ed23a8c1c585570aaa3bb43dac1b50ba61ed2776c55508c23e4c53385a91dd93e4e32f867f050a018c0938ee30d213e2623c8f969e4f04046f4cde91d9f252c766c5d3122937ce2e689549bd317342ec8916973725642e68950819b11e46a784a709e203340618a671bd216aa082c5570aaa11e40828c6f1b8e2e6c1c189b121512e6e08085510aae155423c869102aa0d742cb81ad065e3c9c15a82c5107104162a88fa708f2353c25384f11cee04145cd4de38512082412a867e9353005c1128ecf05e50bde1678dde82ab155c2aa90bd002e165a080c10102aa417c08081550b1a11e47d685511d360bdc77e8661071e26a428d8c131d9a0cd46fb49a9a0623a6a17bc6610b1a15444208df3135237da0aac1010aa211e40aa85850cae2fcc54d90c31f610556080865717e60cd408081550cae2fcc17b851708f219ac1998df68cd7154404083b51cca3e4a17bc1550202195c5f9855108f2143467b903082ab04042a882f6820305542c6810108f219ac74d8efd1f5a0edc3d48bef866a0242335c1550cc216347c48bef2191055623c8b530cd611e46f18155071e195c41a4de38cae435428c85171f4e19ac08084790dba430c6f183331f2637da861c07f2185435e36e833303be37dc22185c8a1ab19ac08084790a1a33dc81890d38cae1b72860c58f0b2201da6f1cddb0192378a7eed0310db919ae2ab85550cae37dc5f783b72169077633581dd0b8a43042e44f898aaa155c04a4d35865e3d5a5e0c4790b1e1a42080c47902022d4c67b8bc10aaa155c8578ee90cae41646fb88351b8601e40988d34978321041c78cf70d3a3e22080c10105ed1a762c7869c85ef210471e832d0cd23f7436f41019f4e11e42aa85570cae2f046fb86d305ee353c25384f103ce0402868c4610cfd433e4ae894f0c16258a85bc5d90bb6239a17bcdf10a2e141410d828508c242dc17b50cd9a121004580805f13a9432e23c8994a19315542ab90baa18f07742e44bc1978237da862cefb0616091c17c50c38dba05ec580851506be20d2860c58f076d42fe371869a9377195c4dd50a980f21b7a59ec33316793e4e5328f9321523fba7d3c6e31f4d42f62aa8557003105561ab838e8057005400c802a82a3065c0a881550951429e28a879714c91fe63fc8fb500f1424e1688ff29f4f3e9c85390930db5429e19a90a6a1770edc82c50b983be0b2c4558bea9c9b393440150818a2a14340a790429aaf008c01f8d570aae0cc40978e9b21023bce0978e83866242ca6abc03f00461b8c2fe8fa71807195c6fb4bef83ce163c2e249d38cd601e41d3883490b340240cb4841865e2f3234ec6690762170a01fc0230d3a300c2c8858d007e04bc0c190b2807f2fbc0118c030b1a16442c7869d1082153c01f801506523a0a01fc5910b1e393c01f89d29083159442c8841089210fc22681311de617248068a4303be0a2c6ab90b780ae19fa85ac1e70b9142ce03e900ca15f2b0c00b5095972e1b0a601c69d004641f484a8ac31806005a84ac023215e1a4283ec449089a170a806d00d05f540ce13682710b892d2611186230c011a760118bef16921a3c2c8858d202204c44d28ba70a2a290c04083ed0d394046347909521652e9e0988ba713492d26011901120fa2d22808c023215e2d2432c90570b8614541d8901096932d24011832b1f611a76296822f02b61a7210fc21f05f12e9e8198ba6a15f121424390b09f63416404889bd0b893e7e2f58fb10d892d260118bef1f3e42bc23f909515363ac45a450af97de3e7c01190b3215e196482a85c30762079403d50b38b1e16442c282030fbe00fc01080410fce1eb429d85c90c7a1c0a857c02316922b0c00b812f2103420417d4b4997de3e7c01190b1090a42bc5a4835f1f12145432d81290b8a14b41338425083a19fa858c03f0082171a857c50d0a1e04bc82c90ad86be01025a4c0230b8e2d2401f50a9888e110c56a50998032005c55c50958b1e164455c50818356347a83ec1e520a941d61658beaa0df249449989531d72339a82cc5c7114e170a82bc4470886170a82ac5c50896171a7c7d0071f1d408682b89169f1f27447c750078596232a7ffc44307a93e6e2be85ec9ecb0fc42134ee38b12162c03c4ed98b12162c03d4aad955a2454840894a9d5303e417d4d818516091412782f29a8f18742c38d409a1f343c2d5841900c5343e2d782550b55340e069812f1f3e3dd403b40d380fa01fc6a340238046034c2a886e31f361a625aec32d0db5213e82a89268e0f213c44588bd0e0d2d064238883116a1c1a55cc041007a135253fc28703b6081a505cfeb12b10ef65b4900681a7008c06983bd0aa6153c1638ee309861a7a4b8cfff05f121a617e8a0a8f97137453640d381a61f2c01147e98d0a19ec135828a8f9711fc3488d03058e41f424a81a9134e16247b28b910f9229fa262c5890b161fa2069c02301a60f1626e89f281a7034c3e58ed881a71f2c84c802310d2012416588cb08fe2cc45a08ab90d3e15cc5ae84c51d5213540778d8108522bec0d981c5037641cc02f840507da116c069844f053a18f433982fd040e073c1e289271296245c4ac895506e2182c57789710b410f1681086a7141a) (q (ReplayFast.packedGroup 6 0x4264958929124a308c49641058b0a2d0a066c8ef0666397a055c98f0a0a0c42015c21d1be20414328851b182631ec7f6810901563f4423c802b00ee3cb406480b102fe1b72015c1e1015604143288fa7043a37c428d8c13019a31ec0a88ffd195e22bc0158d011436202c5188695056e0aec8618cb0819b11741fd80cc850b16340b7421d88f2041408486511e4e05444bd80ab20061ecc00b8fa7195e3ff415e86950fea283480a8479020a04240a8897b1dc2143a0f0c10502123dec71941518212407408241098aae15542978fa7015611e40f08b6513a2005c0158b4b0f66033c272815102110786082821d0aae11e4055900303323e9c082852f1fa219442b083d507120dec03c80c91052432c25483d3050a078409382fd0a2617d471d888d04f637fc46f88f50fda326c3b842859826018c142888c87ab11e42b08c8f0aa202ac2568fb50ff23cc44e987b4843b37c4281821c83c3049c6634105820a02ac23c87770a3637c428b81e107120dec2528f7b0d22379478083d50cae3ce432e85971a123b2c75043d5815611e482286dd0cfe3bfc22e8b2a83c31ddc6f8851b03c2299c10c41e18f2e02ac4b587770a2e37c428d810508f21a440f086570cbe197459583350db619c41ea88a115190f561ea83d909423cfc02341e18a2e146c0558479208a1b7419a8b2b03c2381c0648dfb170e0a9481441e18a3611e4821845d12d6145c6f88a65026641c46d281e1037e0f642508d65008d1e5e3bb8df1020a3dea3bbc105015611e4286850f13520e244ce807f0eee3da45da87971dd6363c34881a905412ed67b484790a1e02ac801850d133a2ed407c84431e720e2456a8e591bf63cf415288028eef11e4082850d0eee26a623c80ab20060414287850d1f6a3e8467a80f91a32195c32f865d1dc240c469a8d0f0b1616244d48fee9a6b1a4415a8367035a165a68cc1051fba041471e48a189ae22825c3c1df1bf52e0e6d28514907308bc69041e188ba3ffa0aac65f2089041605581050aaa155c00a81550cbe31bc0f083851d46371c7b6812700c60a145c1888c83c337c414280ab0712197c1998e0703ce172413c83cb049619fa0aac10502aa3ed40648df11bca08620aac5550aae041400a865f015611e47da80c91be212ac6f282851c0e079c4f383cf0cfd04162ab855501563e9c082838906f605545b2808f002e40ac02085cd13ce06d20aac0ab020a0dec32f807903c202ac1bd80790aa211e4801901e820b155c2aa80ab1f42041485e808f002e010401589e707b2117c0318d1902a908660e585b282ab11e40aa8690820b3e8405581051dc6299c5314105815625ac2a888391f4e15542978ffd08f2086428181051a6a1a4419982af1cf62a3415b804707b2114480d869512c615a45c38bd08433353c055896b0aa220e423c82191e621a447a4836700f1086619782af056a0a5413682f283c337c414282190666078280fc8391e930ccc7a4501b98921ff20f1c2c9008a29fa082c101020a2a4c0f180789707095c12a8b8295ef2bdc4674de580ae37927c9c07f07f6299273dc3331cf53bb61f085149b4b110c1af8b009353017c1f880770265261e0e18da48eef3ce471e437586ea1ddc20448659b5e26a23dac35f10c915fe20685688493257c2bb8950820b0e9c1b441018b1e164403c40ab815619442bf81010b0e18747cc8c4f0c0216b433f82650df1040605581010ca2261c7d387b501560404328857f1dda146c6f88517182609240828cae9ddb02ac080857f1dd9261e23c807f1e4e146c6f88517182631ec230867f048a093c1268987170601da124cc7b08f202041fd908100f6180c06486f904913c9e2d2850d0a1e0fd40918c131e593bb623c85a5071e407a766c2890cfd15fe0558101203511be2bf846e82033e9c05585550ca204043da8b6512ae246c2eb85cf11ea253c14385870c3a313c33f47b581561ed4731cd750ba617542c3861d14ba239a3dac0ab0202245c2ef85d911e225bc4a540cd8c06091433f40ab9d9a3e9c3da891b019a04047c9905b015637c424f8eed1a33072c31885b28157040423c850d0a1e1cb426a817901563b2468c8d8f1cc62fca766c1011f4e1ed448d89571f263b3428d8df11e4e299c0e585b31ed235942eb88f49ddb3bb44ab505f8cba38f27bdc32d1ef5376e5f9866f0db51ed608080cd1f261ed428c8df10a36417c854880b14621a5415b8ddb0092430c6ff8a67039616cc7b4829ea1870a240e28208a153145c6f8851b08f22f4435390850396162c2c482fd170641c282fc1010f6a14644ac85d312392cee2288b3a9f271ed46f8832d019a3dee71e8d250cbe1974770c12f0dbd1ed6066810108f21434287872d0f6a3dec26a80ab02f2274468c8ee11c7a407c4d88cf69f13012c0834f7b9ef63b367d38479019a14347668f6919ee12a427886910b4e2c327bdc479019a143c28681291d9a11e467b8ef51ef6299c70bc58b1c2d3b3623c8fa71f2d35d62e68ecc8f6b11e4066850d0102267403e8d75203d041614290d0819b1554066851708c237c428d8fa70202155c0828caf1236255c32f82850cfe299c776410582021554066851708c237c428d81050cbe0a1420f867f0da6299c125827903b637fa082c5570aaa1ed2066c5570aaa15440808fa708f204146578f27019a) (ReplayFast.packedGroup 6 0xbf430486830dba412410c829d0d1e3b641538a4301620a2c093867f08b614b2118ca0d17a2055405586830d1e16242c58b010f2204b480a41b1872202ac0a0898902aa256434e865d0dba08c434a85cd165a0aec4a888e111ee06c482480c11db108c627a8989098a050449d839112161a74214895f12b215f423287f50ffa27d43ea875f17560a3c146840883631a448428edf0462070c62382a503610866403868f1db2143c286812707da299c10c8062900f1a442d781c31dbd155e1618ddf20921a3c2ab44099126215c4628b2f167214f4059840912a241242ea88f688130db400686ed0f1625d420482130c8626da34ec98902aa22bc19a869d165a19c4470469d815605544c484c5028224ec45783350db61b7433787f513ea422c5cd85b30b56070c0e485890fce07a473841418722262405581411c2a202c32b8a310d2a0adc15d880711d5050626283910282055432b80ab0dba0cd46fb869d0cae02ac36e833517a2202c4c88a31165e1a5405982b7100e21e46fa90b7057623ba43cc5911005201e36e833514b62a7434790d71a11050626289890722055405586570dba0cd445781410d3b3a440f28edf16a505060aa80ab0cae1b7419a88af0d3a201c18d895f049205044a84807857a0aec47088f71cb207647d741419216224c42b88c508ca1a546a487f50ff61fcc3ff828d13ea28343808c2b167205041b8836d1fce3a745c38705037223da262c989072200ac49688fd100e1314493486585760bda262ca1b101628c434a85cd057a0aec49282f791a623a40e482f7161a03042624807805624b447e83030156195c36e831b1a76234c50d880b14621a5415d88e9077f396452d80df1c9d0e46015898902aa02ac71e832d0cae197436f8ef3025e1ed400f82fb16020bf418683bf034e06ac0d784630ce2272c57584ef0eee0adc1618695008e1fd41c889f5141a394424683711d9d1fe60e485b28f6b04bc19882f48f67091c11747979ec2362234cc1c9059e0a6a29cc39d0a71154600a808f0aa119c607189e28ccf00e401a8d6910f514e629c8ce683b316440ec90548b03246c1b8894e82ab02ac0aa45579d92143a2aac9cb038e018a2a8c2ad20760ad2137c2ff0ddd03362c290588157155c2aa80ab0aa2396c015909b0a5e03340da8989115e1b7c2388d00820b27e465840cd815615542ab8c02815702ac06681052059087601a8bb8820b00ac011858d0aae15547d840cd8056154408280ab191e027c19980cd126a175472a88ea819b00ac2a88105019a14bc0558c8f013e0874199826f0cce1a642ea8e63165a19c42c087968d3300ac29785510156323c082809f019a15542ab821d066609bc33387f50fe6283452f8c7901aa3d2c2e68a1b13ba2542333c5cd0baa240c4b788e48623187452e426f9416202c5a5899114f228c446d8b2f18f21a5418882c51caa02cc06a84ea843b00ac2a880ab191e027c19989270baa395447440cd819a02aa0a1c0471c51041605586670b1a2d0a066c6670dc209ba055c5550056197c0558023205a1b8c13982690d32172420f83cf157502ae2a8852f005603340a180ab013e04148138e151696202c46a8a310d2a0aec0f188ea820b03342a8802b0156027c0a1852f09ea409c082821d0d2a0c442ea8b2d0f2e19c42be8581120d1e5e5968671171e23940f188ce8ce323dc0f188e086232cb415d88db03c623c210ec7f50fe61ff41888a0d14be2eac5058c79186a0874483895f08e316045c7421d873a27d450f8039141a119412d857d0ebe087459c86a70afe316429e870f060a1c1210ec0a101aa096c485828d066621e415780d9058a2382082c83b115221dc4948ec7124e23f449681050d2a0aec15e88e903c6234a082c3030fea1fcc5188a0d0ea6297c5f3879d0c26184438281050ebe12cc147828d0439041639b868b08e22c4410a8f4c8157050c1e08551019a00ac12d852f0156041444788c112ba24e44ab892b12c61194338894f15de202c407899114f22eac6158ce70ad214f41ce897e83bb1734499410582861544066865f03ba19c40828dfe8eef249c2e689248ce307742ab85551dc62fb4842886520e508761cd86e88287033401585510286027c3bb802b0a5e154406689890286027c0a884651bd2087434a82b7188e3b6c33885d3123223ec48e857d171d19c64ac8905100e2e3a10ec7f50fe6283452f8fe715ba282a0a1c989019a154412d852f043a19c4429888f1272255c48d89631f021e8c53c8a0d0f761a9c29e8305028519c606685510ce21dde49a85d3122119c610e832f005626242a880cd0aaa14bc6f486710d2a0adc623877714d20bcc17d8ee300f236bc2828c4f0c5e0e047b2477784da2baa338c4650fea1fcc3fe89f5141a297c5d58f8319ce3cac59c86a30ad22cbc2bf8bcb0c263452281c91707ab17644a5421d805603344958151924e174c487410583b6382a055c32f01563832066c65f020a00ac2a8852f1312054456189d303ba08744a7895117a20334625880a843b08741ea895d1272258c4848577171d0f560f38e4313ce0adc1c9869506231fd43f98a0d14be339c70a421d91fa24b41818109056e390a0eec65f065e04c453482f504ca36bc22f867f00ae10646e341518aaa15440ee8151129e078662f88ee82a342dc48d85dd11e9)))) (q (q (ReplayFast.packedGroup 6 0x3fa0b8c5850b56196c32c8a5d210a0df41c080190096018c53682c72012201c0b887eb01de060c50e480781c6201a0cac0e3032a201e0658106892f125c2518f0682e32e741be84ec82a7054c0b881968fdf3cec03147e38396018a3dac0571c451e5e1c284ae8f03040c68f8acd10051bde0c0855e8c631bdc3c0846518f212cc5dc80090741160622f86310cb2108c33f456592762a544a3437986f200641d185808abf157c01585648cd7123c332c46708ca24c2318c3ab0b0311641ec45578376075c10243f784fe0c7467c43ed8b0a16aa1c8c09d028a260a088c0d10222138c1c48aa5105a070c1c84111822229b21c8c47b08fa1f7a088c11111c6247c068805f09b2064c82482c711f20a741c882b9008634a46d7898d12ce24342b587bb0f821cc438080fd167e33021c8cfa109162abc08888e301a20a7c2d483ed07ee256c1c882c70d1e034414f829d0b4e38fa1fbca6309c60e24347882c87db16141f685ab0b5a0e0c0e188290fbd0fb60c984b101a21824316896707da16a47d0898d0ad61ee41638a0d053a0bf435443ed80be0b1c6d5411192e6012c0884391923e2974846411181a20b4c2738ded022109ae1e985ab010209ac1c8867a87a716ac220868507230f4c627435f88ce2522189c29d1b62034412a806284632b2433786bc843324bc835895283e3160449541558c46208c33e4105839616b2055c9d1011e041204ace9b0666025204fc6110c261c22015c0ab013e00ac4dd80228283006485d41339e123d8a096c35f076d027e04f80ab043204b40a0813308fe00ac03f88550cca0fec50c897b1f26049c521852d1eb23322099c13302aa32bc04f87ef025b04cc10c89630282242404f8155015604b46d08bf3063607c44f68d8b07ee286c1818e6f01ce0a9c15588110fc6237c380819319820d2415c827b11ea06ec10041f1813e0504096813304320ea41da891b12ae173c0f8894e825b04cc4ae809f08fe05540558caf04622fcc31e80ef13da133c18989571bb60fb44a78391074a0f3458085b3025a419c6bd43ed8056086409989630282242450d880f175620343ec830302be2304447809f08fe02ac2e789bf1382246c10983e10dbe143428a88df1486048c0c980630ae21014215897e843302ac80c80ab135e04cc055809f02aa32bc11889b2828302ac71e865d0156055409983ed04320502262ce611af50fb63708796836304bc5804133813e11fc05581b1098a201c09981f11f5507ee318867e83e302ac6d0847f00fe055401583a908860ebc21e8a650a1a14546848a431582049c533867f0b660a2c0fd81f1056104ce40380ab013e06c46d08bf3098a11fc2ab866b005601fc0aa8969115e27b46c58e6f01ce0a9c1f6843b0f6a0f6402381330a1e290c6eb852d0c7605644b54133808e3b246c781331a5e25ae33f81fd054522be6d08bf308fe155c335807f0886429a335c07f08fe0ed433583ed1b15201e0d880ab20bd13160d880ab135d06c604f847f02aa02ac0d884c5066a2e7a3f7c3350ca22fca3dac02b09e6416a36fc0e51a8513160558155013e11fc0d8823117e61b6c189866f01de27b426784c507220e941e68b010b6604b483382b4898b027c055815508fe06c407789ed099e08c4189802b098a0e94580812d008239d46ff44c58ce213ca1c8caf514de16aa189c0ab013e055423f81b121a608c623f817f02f62e0c4f641b1802a42620a0c09f08fe05540558ba7213204bc779801f1601027e0158141036208c404f8661098a05040d880ab005608c404f8155012908c60d8814102aa02ac118839110aa155c34783128aaf0fec332802b1f2625ec28a8a43024e304c664431387f6199403f86071f5a40bc37c84871e120c4a262c3fb0b1a270c3f787af0b8910262b98dac872302ac0aa8141046206c45cf8efd1d960cd44578d01002a0c0c57082b7134d0c4e7778ec28463330c0a040959d3619842c68335012906c60a08155015606c410cc32d10aa340c36f41b182820554055832d10aa304418986df131e0fd4097851082832624055802b028206c44ab809f1c7a19744b1895d02aa02ac6578ef3025e0cc43da82fb05fa0c3410581a7035e1a9c40686dd0fb218f47cd89cb219d06c60558155005626240a0893912c624ac86981b11212286c4058991165e2ce4059836b066a32bc118858104320a946fe42318b0a201a10cc3350b022e1c43c8df4836302ac0a4c6571c7905064c480ab072205040a489351c2a202c5188695165a173415b82bb11aa24cc4759053066a155a0a4c1b107220504262802b131205541188695056e102410c85cd165a175403f80ab0292311c76f86911db2155c6db80df1199155e01585570392290c6eb89c48aa30304824414980fe11940558aff17a237fc6ba88d91b5a202c22e80450f4626440a4421988521a54232884b110e282c4828219165a0aec40588050f461ee447889910a7a2cbc59c80b320922bfc4a587170bb20db4147828d001a1bcc3c0872b0742036c25b4149965e2ce4059836b0291102634a82b70812311c3c885510ce20ab485282ae8f230cd473c8015134d102620485cd165a40ac46c869d866a19c2204c1b5165a0cd433888da846313140d8839113121fd41188219805628345e889f502aa02ac5978b390d4e1a8c32e80b306d6) (ReplayFast.packedGroup 6 0xd2413d8ac711ce23bc63e8b6f016618f4401887903ca17123c0c92f125a23f44698a1b06420c0c665819310220ae438088e90d930d240ef8ba48ce742fc01082030ce63e1c4974673a17e12f458182031d760334010867301e601c44318eb90a8214fc29d8ff7115a21ec70a88ff12d20dc4405880506420c0c345846b132227bc3ae8b6f05c60b84249813d04be30a2339cb03217e080c75d84bd0d9214ec4868a1b1016264433946c98d3e00842768b03217e080c75d84bd0a5e24f447f88d519960ae44758d972172077c54e858d0b1e37f486646739606008410184bd0a5e2cbc059829f1b2e410414e82531bae143a25ec20300422c0c85f869f019a355c4c684b109ba12f4339869b0d46202c3e389910d9214d4557821915c91b264918913127e250c63e83710aee02cc59185a08d37259c29a89468ce70e0429a81708407033458180210d3e080c339892d124233a446981930ad61ee450684bd12d519ce066869f217e2c0c01082030ce61a6c49e8ce909ba238c10c81930ad61eec3dc8991141a123450d8467121a355c4a4469b819a1a7c85f8b030042080c339878113ea26443dc880b0ad615a4351840f0d36385467483bc8d37033434f90bf1606008410186731322202c353824105fa27d43dc8c350f2a1d444f78d57053a1a6c67484bd02e2412c23384f907ca2bbc2f28883108e35bc36444bd98d6163425e86908d37264440589f50f7224cc0cc8e0f0aba032c060893720221a6a3c0c0cd0d3e42fc5818021040619cc3c089330fce355c74f866b06e202cc488829d00e20bf45c481988fcf33fc47f4781819a1a7c85f8b030042080c3398ce909ba1f9c24987810166200440b47e78fce355c409837111b2202449f481391a2244c404c1931abe15ac05987b9100321a414e47e78f1e0dc44688d391fcd1e3e46c8d391e091e06674849301661b1c18d8a1d17d6347c4138acd1c9919ce4b3893b19d213744708141032615ac3dd87b7132227bc2468c2508ce242c6ab8946840703345818021040601c4339892d123a050459c879513ea297c3dc8bb319cd19ce1018071096203345818021217e19cc4978219100e218c59c8d570f2a26444a48751101613e435183e10c123cbc1c04673819a1a7c1018673100a27bc52a831b143a2fac3c04673819a008410180710ce62f44635839319fe1e3a3efc8b30f451e3e258890311f623f4762899a8ce7033458180210d4e0bf485f869f040612c46ab829d0aba02cc06580c10206404434d867312d51a6e635864f10ea42b4438467394961e3a101c0cd217e2c0c34f8021040612c427686730ad6064c47188d319fe233c3d6869b1cbe077c54e9007065637f44e847ad8b22079445582ac8d3725fc4018a1d01660c6c3c7467389621a7c01084ed019a42fc3dd87b91322283450d867312a624bc4868aef165e2584059858d0c9e204c5a4829f21723c4a339c7b713de1ee450686a714aa0bf418d829b17d6347c50e81a512fd080e25888e1125a064c2b587bb132229e4597808319ce02cc06a8393053e0a7472c87c5100100860108dd10fe2012434f84d90d362c0c85f80cd1cbe42e40ef8a9d06361a3c2c6858f040e035407c86730b920e4c6a58b83131a26243d68861033224dc3dc8a0d04051eb647183810203064c5ab4021819a1a7c3f884d9004224cc47585dd12210086066869f217e37443f884d90042263408087ad0ad6064c46c88d10bba23323d6c7bb0f6e1cc453c89ef0d8e0c6c68f8a1d03ca03544018d730166263a080cab511f1008634f8b03217e0334080863d17820082101ce0f1265008640484d91352164410187df0fce00847f287ac935311e440489a8820311e44048bc1020226a675890b082031644860810100f637da4d3c8e111ee2c9448e498f91ae23b415c8b0e931324ec6fc89db097125fe40180a51c99130e54e850f0a26130c22286f692f724bc405880f13222eac2468571043211445b6496b924a2bbc4944969926624844888aab1c2922be29d8a5513b6339a431c219121a3ad45308a1a900f321c01585c18b821994490438190c6259a0b8c93f128e182c4a14141923a0dc44a840cd819a0b1c62340cd8b0a033400e838114da0b1c85c8171187a3a446cf83b306ae0ec40f384ed009616ac0a0819514cd05c652c80cd0cde05c22e0c66517e10e0652c80cd0b0a421440a838308f6018c2d5882d01a21a5c2568057053906665b488d4819b29641c085852162418c84286e50d2220a405480ad019a299c03185ab070e29b416384ed053a25a44e38318819b1b942c290b110521a4424383810dc6263405680a908c6418c02f8199187a033431e866f0b560b1c4e38a1d071a0a7418d807105fa1704364881d103e2eac380856b0d5226e40c988d28d53238447b8fd5121517064b388af11f106663728585216220a43488487070202bc05680a920c61aa440385c112d20664582496985a601c442c8f88833314942c2819902ba0a4c34f8e4909d91aa61c986e50b0a42c4348848707021b8c4c680ad0152118c2cc85b500fe0edc0388a6d058e271c50e83cd053a0c6c1f682fd0c1225a43638819102e29e450684b30d5224ea4b4c967176e22be471890d05721db242ac0810515201e2e290550cb60052066cc3d0cb203321c0c5852162120c348407580ea)) (q (ReplayFast.packedGroup 6 0x1b9452c435f86be24ba1e9c2d1053909ae1e9826b0b5925e626e83ad12f211344c44b0380ee0054743837d20712bf661c8d6a95b723cc30588ee959b0e0c2d84ac98a8a309245fc5ad0b66162456086bc8987130c61248bb917e22ec5ad8014958f0e4c55a4ac58b0e377a561c0cb196d2ae66d384fa81bf007c2c59088807f037c7c5803f00ed2ad631e8c3c84d709ac126828a95570a2c33f4aa58196404a339c6730d792a8e3f0861a818b031403b4a998c720412539cac50fd129be1e58eac94d311342af4a658a6a2912530c7e30535292e2248181002902960ef82c31cb2397c010831b1156259472780df014a238c14e82fd1a7528fe00f8591187d02f62d384ac813303f407f80990179195632986550029287e4f68b5294031a3c30084470c091066347848108fe1804303841907fd1a5e34b84ce93db120c240807693cf0ca46ad49e180fe3c0a039c7bb0f7226445068d5f00e61a9a4e9c19315451e16215878493a30cc41978014938f156c00a49c18a6a2dea4d2c51b0045031e06380768b4b16944d28076937b0b1c6db807d02fe07a468f4103988e0a7c4d48db7020602947a28afb1f160e0c2d749a98b0a2acc2d684231b5512162428a00934f08ac17c44878b0e3e6430e8d47169217fc30080151d562a6424389a51c6205645cc49a19a0e1a8a4cdc3891c3d263e7c28962931313443b084cc92f716b42d581cb0716018a4b5c58512d5095612a81cc92d741f482c45f38b1a106463085f292d3121c242807680f7135426783ad09e501e62c28dde80ef01dc03d8079002917ce2f985c2919b12bc256847709e1231e327858d0c4219fc20985fe8247048c28948b383be21f232dc65b0cb2005243ec58d1a2d21c62c688708f1f2544618878e90d30b1462648638fe627bc3fa87551ba921863168a5c90b335b44ed8d7290af003c428c5a30d2121161618ff317be29aa409c333066a2e1c00a48098ea22012354c04518b6039c5b08177118d167e58a86a903be25b44de817f056114a62f384f888d3151460e424b8d86098436341b5866a0052099ca73091d0066372801881572644597408f894e12a42118528807f167c2d54019861e1aec00c808f0056146401f4019861e1ae435d84250032006c0558c7100c6348c0538de6815701740ac8848811f0c3c35c86bb084a0064428824b17be018c0998159034e2122020c30f1c422e0200cc30f0d721aec4f08a150c72053c78481c31f19005e61f83610b8d00562348e67002e006400a8041015606d404789e69003184435147e78afe1232055d0a3195e02ac2ea8cb08f0311b42a284f909660d541f540ab83d602aa3b4cbbf0b9111a68518caf0f021fcc4f787e708d21fcc4f786c10ed11f9e4e8808f15fa1b1a234d0a3195e11a44f887808f3f0c3c6c644698032005c00a852f0a7614d4234479b9ae615144c247818d2a0aec05547698032005c00a86c714aa281429784699cb61da423f8ab8828305045728946883f107c23482508ec3132c0c090588e9b41f442290588af302e424741758af21b0a087c2d3021e31340ba88588e230b4401046c99cb239a485c46a992da0ecc0ef858520aa2c5462190b117d221f481f467388420a8478484a50a4d19061f286410bd51866458802b1191002650689f508ce1a9c351848d0482051420886f500aa1c843be87e10c3202ec004809d16a118664fa8467091a10443aa83710c3202ec04e809b0ebe179c70144338012026c7018d1108660faa261cc49103912f6163802088d31184030828a84930e040158170847301742954219a09615aa101c53519fd0086066869f217e2c0c0108203097a08644c6869b19d213740248781047214d446b87e7120108e64a488e3121a119c0c9897b14350866066869f217e2c0c01084bd0ce633a426e80490f02204c11c838112c2254c4b3891f043224343ce857710161f1c4c88adb0b4108e63398813217e2c0c01080cd097a1a7c1018ce909ba01243c0847f0a5e150429f871112a2238448e81410492257c78f81930472130c234879f0d921c04354446992163c7c44988c518fa12345b784690d16205c4ba875304260b82364c79f0e021b22261d0411216247444988c505fa130c4ba8213053a02cc24987950fa63bb44db44c392160bfc18088e10326215c46286ef08aa11a451f423991c2064c4858f1f123a224c42b88c50a7e1504323884d12ea1d3c2348a3f092611543cd879f13421cd438089a703d608e41a4826f860209ba11cc283047a08e42d044698e7223840c9890b1e3e224c42b88c509ea02cc05b80b9023a11a4246879f0e02410414e829f05fa094c6eb84c30d5111a63b1868b08d2324410a82e90ec22eac2b884550dde0fa417f874c8e2303345818021097a19cc4098bd1100a27bc4058991217e1a7c1018ce909ba01243c08711119e23ec481819318fa02cc4008808902711fc4ca48098d8a0c6c50e8beb1a3e2b344bf48018d82397435388110e020d241a3827b05722b1c4724711960612f4066869f217e0084101853f0a8219cc67484dd00921e0427a8a1b06420c0c4058805101e26444f7875d17563f1c3f3886711b223441b8848d09262dbc345846b05c61c4417047e7819a2c0c0108a1b10221c0440289ef101626441818321217e12f434f8ce909ba01243c0819319fa) (q (ReplayFast.packedGroup 6 0x312e25e90ce9893355c23c8b0093e303543508695168a1fcc2368a5f02e212e4015853b07010aa64d686a118862f5c3e28c49007a163c41a85c70c7a195c15480d517e61a841c0853b13e21e6c34a8171219e1fc46144c499886196c2e185c916060aa443c49ad875a1f1462480ef1359312635083ad0f8a27b46428bcb09aa134429784dd1696433a621c60905860f460ef8dfd17d62a740bf80150cb609a453f90c707a219fa61fc6a1187e1a545eb8c4301c63962621c2bd179530fe3f989ef1d721b0a1eacd7507a9300e2a9854f0029110633e84410cd92cf64a5860b12a926ee3718b3d0cae26ec509867b066a10fc6014c29897a008a611c94d0c22184c45a88470d422f9c02a87930ad2115c21684311b06092260ec7c513d926b632d89ad01d91ed61d983b50f69304616480e715391c1e29d86950fe61ff451889ef17562f9c6298c7f0d2a1fcc4f7824b1b9a15362a6894d0c2e1c1a2a6c6130c162d020b6c54d02d92fce49b860b12652fc6494860b12492fbe48c860b12292f5e5eb82b717e22fbc47b4bf197ae0adc56d8bef8576433c0108ce515592f5e5eb8adb05722f2a5ebc8f7057223825e5c8dd0c1623625e0c45d0cf52efe4058805146227bc34a86c70a6a25125dccbb902f2006a5dccf5502f20072574c5690ad6103c57445498a920c943634bb78726360a2cfc2cb0b3d2e1e2c68b8682c312f40b04bb59d621a442c78076951b05fc0784a898ac201da419c5411fa51ed607680ef215d0ef659f848e82c30ef4011890111fa1b944858a590dc6243429a81610f2a27d44c889ef0f72202c363847d8ad60cec35343bd877a0b1c5368a590dc61ed21dec833077a01c427189df0712233c02383df07b6064c228843d1c4a337433a890d1f6e298c2c58a8d08fa21be2978e38906727cc1658e2f212e1ed626c88ff121a14ec48288fb07320ef43c489070c3a161c64f85aa8f132fe440c8a790f9e12e45448a328efb377c8248c470d77162403b45638a62158c6c244398d761ed461943bd920a0ef4481843909c6173c47d47798a7620646e78cfa887327cc48189050ba223921dec8fd004624045c9890d077a233c29a81930ad61eec4c88160877b33a45c9890d120a008c47e8901120623fc1de807111f50ef62a28b5886e71bf4011436f8872097438741618916119c246836b091e20cc45186e5121612f4482837311f60dc41b7890319ba241c0b08f1919d2233c0c9856b0f6e27bc5fc8b931219058623387a314f228343aa87bb17ce1a9c35184fb0ad6090404d81611d010dce23386e512160f0441988a3097a24141b9879513ea26443a887b910162f9c27c85690d4e1a8c205842b04821cca1b9c6e508ce12341e08373077a20144078751175613e42b4857f06a610ac219c3770ef2115a1dec9031216119c246836b1abe0f0441988a310de1a9c3518241028a182420880550b561df42c5858906ee01c404b800b077a338c41343738dca242c233848d1abe122c1e08833114630ac1b6837315de35f435687050e6e1e0c21987550f72205c1de8dc5163e151c486443388ce13ec27c8433023601b41f5437391fa119c4058805101e26443a88bab1abe12341b8837311f62ed427d84f9013604f48478569023610ac3c44bb58a6a14c448688ff0dc6281a44ec89d1767070c06442478d2a1fd45068fbf048d20066be88010e0a35bc42686c4974f15047fa400993ea00246af4ba581aa35aa5b1c2c916a3137c3544b038b1e16447a249c989ae31d24c1c3c3091921c6064869080eb01d42474827804e260a1c8c0270721198600f8b508c8315f432042858cc20a12315c12b216515464b48ef4826b04d431544838c9e21c223ec9ed192d11ee3308b62826b41444b440c988f604d203bc0c900ed04960928076823f047c03b412b825601da076c0ed00ed02fe05f80768187030c03b40c1818201da098c13100ed02be0578076815302a403b413588fa01da053c0a700ed02b60568076812f025c03b401d803a04d200dc01b026903c600d80f0810b0804042855b0ab202442414085840202145f78483855e209c7c58690810b1204042820100fe020424183a91f2239945818bd7039207a2241c201090603b476c86908907120403f80850402133c72b8db7212e13ca240c20110d2039c3758335066639cc7448e57136207a42a8807684031a3c23b848313da120410082b1055e3d248338ecb1d1233ac4e484d38752137c269420193da11dc0738084837b06f41004b9d810201f42af901c9733251c298893a9713064c4704829905220f403b4b8799b6158403b4a8f904e2bcc03b4127824e01da543c465150e1a52123c465151e1a52020c15917be1464064824700812dee15881ad1b6d043e025810e8c5711ec2908bdf0c563cd41108a0107fd2c360678b0c930713ec27c813d06a6260a35dc6bb0a4631c20b9c0cf02e52db626c89f296cb196c2e4497992f229425b0c71100452d6e0ef85c8935b0ecc41a47db8662005231cce1117be18e43ed44198ab226b2113c9ed044e10625abcecb076a2b525a8c58b1d312cfe0599048965714d45fc4b2587ca38223c8cecb0f212c8e4f78c64962b187c3004b118a6a248a587c94108ce249a582c8e711d62b74478498994aa23aa058c0b100ed03a636c81830dad00f6074803c8dcb) (ReplayFast.packedGroup 6 0xb1c54886e512ce1fc434f892f100e008c2748dad131a238c556c7b916d12a461638b6b14410f5e20e83d690b712f43728967125e24f4464885b12b6008c4a48d8500121e8a51dc6e512ce24bc4fa8a0d143605846ab89490d4e1f6c6af4a2b83260ae407e4a21897a23e448f85d712b527c63008605088e0ffa212c2f306560ca400a40d980c210943f440d781b2035c4bb49bb93763a42420c08100fa157c42049db8dee0ad24e3c8131cbd1f7e3ef8ce69377138c74283890192069455949ad80ee0a7241ac5910b1e01dc43c44d988ee13645d08835095525ae6e689db168d230e2c7859100ed063e3dd88190a6a0a0436d818f18a9142e41b84790d2215842d2813113ce144c69980151df2142a3edc0b305fa2dfa3c8c64f0c011cce2cc88890b9a22cc4ad46db8a921c3c4268d128d770a7c0e58a2105391a7651d8d568a9b40cc5ba867e8997132c0e0cbdf062a0702265c89d099628540688317095a16a415044cb8a9a132c82686398b161aea2a6c89d095a132e1c58fca83832f7c0e582a117be072c2918a15094a070205ec639017a2f7c28c86af039619cc15081c18b62070435d40bd913a29ac50a863701a23bec05e8690848714c41218d6a81cb320c26f80e512d613321d1c58901d90e060578772855309dc78742a584160be2124c65d02e31f6c36d40738d4201cc5f78249219e05c40388bca82e31a8412490cf02e22fc40398bef03b3138c536417180e62fbc3508249219e1f2c35082a50702092486781d90916008c0b8846715fe2fcc2a281930ad61ee41638dac854b1a841248b93219d09260ec8dff00e62fbc1528bcb04920aa412486a111860e040158171054a2f2c167807317de01140f1832d0f222f4422e880b07ba29e41c983a91b062fca154c2cf008a078c2ab8671002a0abc22e8faf07460f72124c6a111860e040158171054a2f2c167807317de0aa454886090a9a139426f824917e22fcc2af852f14d2117433d85cd0da622d4157800901aa1e8c63c42a58d42230c1c0802b02e22d2c29b84ca84931a84461838100e62fbc0ec8aff059e139426f8bf117e609245c782a5065a414a2a6c6a111860e040af84cb0d3a2f2a265c6a111860e040158171135a01cc54884cb057a064c5a586950a661ff43ff854d17561c0403385711b961cca4d6c3070d4e202c51889ad0d2905ce1678172935b0aa42e6807317de1a840ec88c3070200ac18386a71bfe203c5d582b7057a2f2c0f181910ad614bc6188deb01ce134c3c848c3855226b43f989ef15be1fd450684cb0c92241c46149ad965a2f2c0398bef03b21a546ff82b7008a155c19c8bf309be27b43544907864a3032461cd7d0a9901ce35083c103b201cc1ea90ce906b10846e147b5858a34c23b4cbf50d4d01ce41a86a10f6a05c43b48bf309b213845f88bcb03260b1c039856b0a6a2e4c1c04835878207644f98aac8f6b1da45f981d9171a008a3b4c2a90732076457f86a1058e1da40b8846d1b06158c3d181931b5a2f2c37e8bf08ed31a8412482c705520e6401583810f12173c4a642498a7614c4124470782fa230a0b1c53102c51a5e2338dac82c71fd43f987fd141a297c5d586a70482058a20fc559138d058e3aa846d096a2f542b58fc70ebe13ec0b180a10e0a0b6c73f42a983b22cf2152c9070c16240a0ecc41f17e61a840ec8381054a0aa45eb84bd0e0e433a265c6150c222532154c1d9083e2fcc3b482a50782182452d8b5b0b1e2f941db84bd0551076620f8bf30ed20a9430486a1005605c42658335066600544dd90cf106a2d6c0ec83930d2a2c5c3f944cb8c1226ec35082a5219e397c41a441f883e27c42658c810f6a0ad2265c4bd0d4226b4867441f93e21a841da84cb002a0cd43b482a507821a5c0ef8c1f083d1a5e4f886a1076a132c00a8335070205ec0c180ef06361da415885c5056e1a3c5c181710a6a28aa265c9f10ed2182435081e7066609a426585c50f6a19f434782b10d2e1b9a265c9f10d420ccc1c081e7063614bc26582b1056e28ae3508a2b1895307e25e86e696032b5407682ab0b1e172a56dc269002927c63508c4b0ed22d6c41a82a48ed31a8425e90cf0cb61da45f989ad81de0a9472c88358bbe2b6a3b4c4bd0d42195c1c084b10cb618f415290cf0bb230fa154c6a1219e076432c808107021a543f989ef0552296c82a85c303ca0ec43b442a98d42433c0ec86950fe6297c4f780810b22163c15487698ed2408a154c58f0b221a3c32c86a103be17242248e5901aa3d546b98b8302e1076632c86a117ae0af40ec8a5b1796163c7d78e58854b18245f78c43054a020432c8bc108ba19fc25e82a88ed30a2c12782451b020be418d81311ada05c2154c6a1219e2f5c34a87f5141a0aa41c0828b048a093c6908bd085531a8435f86e6854b2fbc15284bd0d420e9c41a86570702433c4d68bf30c7a310c5eb8c1e854b2fbc4f882a50cb642d400a42a58f8a1a846218bd7097a433c15486950fe627bc152862b20450a9618d8335054a1da41c042a98d4212f486787c5055226b45f98c4317ae0abc18d8183066a05ec1c08ddd02e225a45804c238cb602442e449f187262fbc4d68bf30d42310c5eb8adb097a433c34a87f30ffa28c44f78a5f1756360c0b8802b070214ec2ed8c22855326b45f986a118862f5c154839313e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbf4011888b10fe14d431f90948007021441540018002225c00186e3006d01ae598886a806f040c43f846d006a00e4001853109761eac39a8001112e00cc598886b0bae21cc58f8a2b10cd000e44785cd1106040c43f85d510d6000c449846d006a00e46c187a3168a283415b84b70d4d000e2e688830baa21ac2e988730002225c258803700721b8431686b7191615cc00188770cce1e9c3e885b90c7a1b5c62886d90cfa03a421f8ada800b072400785b28007328c0e38bde8003040c43f846d006e00d401c854509761e9c3e88a331116000444785d50b9a21ac4b78882800300e401b810310fe11b401a854509761e9c3e88a330f461d54506806b000a000c00088210dca224c27c84fb024e1a8c35386170c2a04fc42f4127820621fc23680350072151425d87a70fa21b94449803714661e8c3aa8a0d1042013435186a709f213ec120840b027e3672081c103111e00ac44b8039006a14ec25c85cd110600dc3d387d11466222c30e85870baa297443541038b6a008c01588970a76040c53c87bb0dfa2da443341038056225c29d8035007212e2061c58b0b12030a046cabb04d2284a044c969024e02c2034c1df1cbe0b0c72c88ab16060a72033c7551a2101961158223025604841f9806280b301fc21240518dca2512027c78b07d5013608188c111721f6c45880230c3211e446488ad00ca019c0278069009a01444128059113e022404687fb148a22f471788a513ba173c5a047db90b6231446488ad00ca019c0278069009a014445c88250206230402c889f0112023427a87fb0ada1eec3dc8563132228344528e2f11521a9c3ed866a9193016444f810311820b2c08188c1141222e408188c100b2227c454802311623f1c3dd87b90dca264450688c51abe1a9c05982fd07a522e602c889f02061c44460485b8206216a072c9ed075a039245ac68f13da228e0d285ac802f1a3c00b489b838212b41c58d29054121be31c84ac8d93049403141038d92040c34a47fb8a6214ec30c4791949a03f23a3c2c30ef91b2615e889b00b2227c36488c90e8e22e43b8c1df1cbe396440986eb152628fc2c78fae8e8f0af444d82b700b2227c2e688b50e8b377c58b90488d9301a4033806500a20224026808d009e1b24456853b0ade1edc4f787470e8a20923a3c059113e2c2472f47458112023436488ad0a7615bc3db89ef056e016444f90830b9a22f456288b48d930af444d82b700b2227c034806700ca0144026804f0dd632240ef89ed104a174c5a888a4896f0bf450141ef8f3206ec064405983de23040328067009e01a4026805100b21754412410382061ff20f7c9a900ca019c0278069009a014402c882503de0adc15c889b19ca175c45241ef80b207ac0f790911f9e0bf4181831b11460afe58d8d1f034a07a4040826d084907be3b8810397563f1a045c2c7020629b2043c37b094d016602c84bd1182013c028806500ce01a4026879080b31d1c02c85df1149016615f86c900b216142e385c30c7a196c0d28657119212dc45681cf118206cc0438545144222c2043c08b010e1b0c40c8745057607ba25bc089011a03bc4f68be513ae21bc03d40598b0a1b9425b8c3d118a22a402c897911590afe15f8747819a230202cc4650b0a18f432b8059119112de4ef89bb0cde32ea15fc4b71976299c2c28389075a22b41d383930d920afc4648619152611b40d280c5019212b415d814f168a035405842bf8e8e139444d853b186a0afc51e86948e8f2ecc74244b791520eb445684650b0a1b245f683a7072606cc04580870396070c03180c505761a543fd87f30e8e27bc52f81ef096e073c06a83ad115a0e9c2c28e91152618f432d88c9023e364c0588969116126a637288c490b71b9446046c98d9212f446046c9809e0144032806700d2013436487918bb62d02364c6c90166021c044858513520adc34a87fd146a272c07f80cb11351b2615d86950ffe1c0469690908c4b18743c8437d991a1b2454c86250b563d0c1be84151de22f7c7e546c99f4633320aac6010cfa0554132828a820b161c08244e78b1a34fa1afcd630ad5044653681110e220d7c2458aaf09c6247c27388e30326256c2b1894902222f2c1af84e320c90d7e1af84dd09d2238c25e802314750d7e48f86c906be13b2364c0f309c2216a1afc92f02221b244ad802312920d7c3728bf505fa40044058991133e26ac824895297eb04442e7870d12a52fce07680b092ef223c42989769317161c4c54bf187321e223c8c58d0f212fbe015887e97cb27b4642402f8dd600bc6264bd7838a0a7c5eac83d00ed2f2e16580cd0efa008a5d0c6950fea28343538b8383920bf44e24b7582620be25a3c5d511f12cf615e88e28aa325a42a88c6f0a250f5e06484d7197233d4255882d008e01dc03183a507ad2ca63bd8376962f311c2c480c0954322740e08b289523034450a457b8a6e423a0adc57b051a1c5a091c96902b6055c09183fd016127c67b58f5f055d030e06184aa92f325e41d68c1c8df3306c490438796720dac2b4903519cd0df62c38c8d0c4a3d0c2d58d91070e0df404086f913e128864b48690822328845488aa109c60e243f881111b52299c1ef85b308be1f8a550ca21152203340118071058e238c5b58a3b8326263451d8aa095bf0e4c1ed4a91897a254c4ad85751442) (ReplayFast.packedGroup 6 0x22c104c051128e280c3a3866105a207243bc8049040a082413384bd107e430c4a09063128641244e285890c7e1f2406282fd0632292418d900c8ef307243a389231406244c02889470d7e210c67780cd126217044a0898d07322b7453e8a7b107e2f1453c83231286184c3bc4a0385aa235c02889470d7e0b445b58a03131a0bf42fe4707815a27722fec193171509260b085fd04921b5a226c32d0db211348508b7d03021c1a028c69300a11d86040807d0abd05660ac8317053907560ea86a881ff29445d489e50cb21d8206ec193057228ac06e80fe9477084c10887fa9443256446d8ed311e1281e3bf86a893bf3aa450e49d785f609b480649bb81da36da4d5c077137a2f3a4d4c22b10e125ee3c185b892f3156476a497788ee33ca4bac0810cba2aaa488c66718d908e60308238919306ec6b248c580ee12a2460c0cf16a60b1472280c8917b069414f45bf8b22163c076868f02f605f415a85bf09a9043606782cf09ca01148018def021922e62908633070a3f32458c52f0a6a2c844a24017819211dc0f2801690ab1fa46b3885508c1095e1c58256915b24442eb89348d7711dc06782c509b61aea0dac333036922163478885019122a647c8c6511c9229654d865b1686005244fcb6911b1225e27284ae91272e04480455182621542447c5890b160302443c8870029222e0e482c31831095e31785b28247222c091847901a60ff42c98cd71be2088c78b82571a79222e091801f025e01f4443c32b2019220e56b81b180e61a8a091c12f02463e541958d24824706c423c818303023d5c0918cd6836311e403f81b103063d5c09782fb0c5606ac60b8479025e3a8c256818103060a541594123825e0bd469283f51eea048c031487f93622774315487b8b12162c5ba48778456402a439c1bf038a0b147d78db690d7184c30885b890cf24e475985310056251242fc0e1099d0e1e5d5838690b733744af404f80aa013a426c94115ba244a413c299052a0822412c6e90b71208633385b8809b01344bb40d7809a3672000c001009a035a400c001009a2ba236dc001009a1b6a0c7c04d0002063a3fdc04d00022c921b7c04d00020dba3bcc04d00021de23efc001009a209a004c04d00111f6e000804d100109be026826e87230004026839082eb000402681748c63000402686308fa300040268d36813f013404f421d809a08723d5c001185d062e000818a8f4f00040268d6e8f2301340008fc48efb00040268c368ecf0004026884c8e6b01345ca471380020134569470f809a1d9a385c001009a2b42384c0010e151c160008da28deb000464846f38002319a006c00100191bc600086f28ddb000437646ef80021bc2374c0010dd11ade000804d12e91aa6000804d0e25199e02680010e1d01be000804d00dd186602686f480ab013402a45c9809a1c222e3c04d0ddd16e60268704896f173c46d43ab94ce25ea0f0c04d000215146c985b714e2339c3ef87a306da05d209fc39914e1042e85b81e081f70ac454682ac807338dc0314037818203840854035835203042c481cc806728547d94001806e223c01a886b057604fc01b888f006600e424d887b006a21ac0008887190a177c4394039806e223c01a886b0576342c01c4035806a03ec433803300d70b243be4035910600dc44780350bb221ca01ac001110e077c01a83ab074e01ac07d8867059227c47d78591115503ee01b84b680d700044438037111e2a7415b82c9027d00d6000888703be171c3e285c90b1e39640008887007a196a019c037111e00044438033006a21dc035886b0b72219c15e86950fe61ff452f8a350cce03ec05981df2092396444180ef0c3221cc32d8e8e8b7316e4035886b10ee000444387f314be30443334619806e176444745b980d621ac01b888f0002221c2dc88730d2a0adc2ec8079110516e6035886b0002221c25cc1df1cb2078c6fe8f5e80d700dc447806b13d212e401b888f0bb6220c2ef887310ee00044438a5f0cce0eb43e280e4897300dc447806b027f04fc43341278cb6392a035c0370576223a01cc035007212e46b5853b17de225a01bc001097a221a000c00110f6049c01b8a0710e6175c03545af975e107a093c127111d12de44782bd027f00cc01a81930f21049e09385d310e5049e000887b024e04fc4f684b709770b24644413f824e000443d84df0baa21ac16486a8824f12dc4338b2d0ffa28d415e8033006a173407d8b3f1105016e2d785b30b16162453380c5054100de01b888f096e000443d81271106016c44984bb10ce41240598037027e223c019803501f628d43fe8b2c897741241618c8913da2f4c060413f911e0adc15e82bb10ce21ac6449049018216244304127806e1734447405b806e223c2e686a1006e223c000887b1106016c15b82bd10ce1204373405b9106049c43b805b006e338202dc02b10fe119c01b888f0baa21ac0e486950fea27d4506848d00b61a8a093c0370d42000443d813f024d0f1626b8cec824f00dc44785cd1106049c3fe8a35078a12de2ea886a878b00cc01a81c920921e6405980fb10cd04fe44782bd10ce21a476e8c5c824f32b401bc0371106000443d85cf0ba221cc1e2886a8207145c8628df0806f0b1c000887b006e21ac5b585d710e500de2da86e511261b8c44b82d10392377c4e2877d0b0e)) (q (ReplayFast.packedGroup 6 0x193c2a6445590d22482019c88f053d006633289570032218434a87f313de28144a087f5141a122c612852f1d6e00cc50d8958806711fc31680331966137c2c5858910bd00ce23f80df00660d6439680e109a900ce83d850d0a2a1acc0a78033117d09be22a856704de0d1a332c6fd124e0afc43c401990c20c6c7a988690032256433289570dfa0afc493466590c23d4c18d886900323afc4ac4019858a40f402f8019061e255c3da829d0536249c05980330cca2b62430c895134a21844af8941161e0c6c19e89730a6a21a4089893509f6338c54a49a5912a249c15b8959057e255c15d874511e125ce18d8a251ea5257e44a892710c22504587895f0dca255a4afc2bb140a23c41dec3bd1031218644a802312ae0aec4788861111e412244ac06b0dfa23c415d895690f7236c3f2891690f31b944ac48778196223c4e545a59c02169242dc3e309f11f965b184bb13d91e1e3fe8bab0fe627bc5d3471989ae328234ec191171519863778786825b415c09644198b22163c060887882e32f1c20c841f02e113a66c280090f4510263f2841e87472d5c1da89ed06772c0426a42bf97260afa100c32d05962dac3308201055e0e8c34842bf822213a401082c7057e14d410486c70d86092c2a4863d08121ee42b58c7f06761aa4353871f0d35102629a8467141a1d546d686a3036213e42b98b708413206440b881d13222eac38c8208857f0b1c25e8467057e205c20489b8857f14d467f81610d8e092c2a4831b057e0bf4353880f0d362eac38d8c7f0ccd0afe38682be8d37119c4058805101e26443a88bab091e13ec5b48c59013602ea274c48b1851138e04d813d023508262b58193001105d64f787511a9903d63e987170bd617b414683e707c6084441240838dca01c625e84e3125a2e4c011802108ce01c44a889670d36082449d817501ea2d7c04142098f961a7207ac81d1756206434e84e3125a08242b584e901ea23820bac7a314f227d440c8b39091e0db40ba42099032082440e484d902e1d5440c8991091e04f427d48378a92092c35b477383ae21da34ec071123a254425e85cf12b1142e6da877289bb142c0918479106e26946f886550ac2304c11184dc89c712f44ac807112a21a742718f9c8d3b01c44a884bd12b227cc2e888f68ac71d9c2dc443188622442066ceb100ed01c6066893b00e224745c989671d7621342b184790d3a25647d289dd12be1e2416585d711ed1a762b1885b17122e4c0668ebb12ce161434e81610b3f29d4612456390b62e24066893b00e224745c98ebb12ce00842b1856b0b3e256242dc6fd109b12f45c980cd1e1624b449d8071123a3aec4b389590046405c53e8a7b00421e8c53c8321064a0c8c09f87550f761adc27d873918b23542424c5852171167e3dd87b714f227bc2b2cc0b158e364a066c0cd00e224742b288f70bae25622b2cb9319de23842cf82cb141224b401180210d36119c5b487bb077b26441de40718f960334038895912762e4c4b38b8914da138c011892d0aca1eec3db899113de2ce4841836b10b51fde8248db68def1bdc15747a1834a07a23bcc32d11291c463718a1286b316241ac85aa8d0718bc541444d829a2ee21c7c24d17262632178c02308f242aa126c2f1049a00ac08884bd00463adc16387f10bae3fda178cb6105961a84015811105e20584190852f08f225cc7178049089a158434885870b260e3c8618fa100ee0c64424444d889a00ac08886830e223ada341c02b022235e440b87a117963ae2178c02b022214bc6ab812308f21a0c226869105e2196c37e8779109a1bec1658f8f035a0abc223831b0a2a3c5409888050b121fda426c52f1aae1a0c17886fd0ef2048c32d84790d220b1c5bd47799aae11e409180f9179e14542238c4885e30b1c6ab86fd0d060bc423c86910d3e1de40d680fa8ef311e42978779159614547ca8417094243123bcc0f90262163c6db42f19aae11e4348844d024600ac088852f059625cc7178f8f00921de407c8a9d055e0c6c17682f11e2a21ec40287f795de3ae23bcc4790a2a3e5421d8de28d0711e4091852f1c6619542b0862304463fb426ec60302620fec4f38014849b0934475444d926e093629d8531022200ac010421f80860fdc12680dc827314845ef85191c2604e410f40c38712298c34780c287bf117c1ef438785920b567d782b082e701141678ac302e5093639486a8840b0814126820685a314d42978abf199e248a124c3051b96283a046c657011a0942045c6e305ae11341244051829a279a010c2c700420144476808b127e17444a04209932229e41c3405180a2248c71782091225014659884dd0dc6014446b808b127e0b444898ce9126226345ac42d180a20b5446b405185a201444a342d1a12e0b4426ec71112810b46104891313e613744c6848b0b820b44045893f0aea36b45564209811624fc38885cf1281022e52c808b0dc60442045c0cd01161a0c67482088d071bf404542098d7e01444a3820901161a0c4988a55103229e44c685c100e22132341c31b059a1bf45408923055e24c406a8c930f461a0c056c58b0b0a3eea045c0cd011608244a088ed0d2629b42eb87f681171afc1048923097a2504045877903860b1c4de8b6b1b6e2f3c498898d01aa02b44ee829112851de610488ed097a25042eb89128117) (q (ReplayFast.packedGroup 6 0x8fc0e4893f05fe251c4cd86950fea1fcc50689ef000e122c0b982d10d8e0c6c5f58a02800f001c4a342ff847e072449f803312020c3c01082ff128908fe1628033120208fc4058a3112e6251c137c30f138908fe11f829a800f001c353423f8066240417e830f0d4e251a019c021128a08fc4a3826f056e0aec15e88ed11ae19ac3398d65006600844a2893f0b9a17643de894107a2244a339c021128a09ec02f81c9127e17342ec8941122628dc1e8466b8042251434c893f05ff1734034894084f734a455287ee84df00844a2823f128e025419082d70d7e210c13789230d2a1fd43f987fd0ffe1e1c4fa875313de2eac3808b6f184a18f44c6866b04f6235c16286eb0ce6064436a805f00c210143d78341068a0bf417f829d0b72223c3b38dbf12850d06190870506821ce42e3823519891b561628d29154a2982339c347069615c417e82ff06020dbc14e85b901661034249427b8c7a0c840c9834b0ae209ec228862d0cfd19ae0108945012a1a543f989ef184a2dbc3ff87010f0e0c8449f866b03262c9c1a582ff04ba0dbc3a785db050519ae49f80950d7e00844a286950fe627bc612898d0a5e0c845b7823f128e235c07386eb0cd60b1433989410d0f079440189ed14220302339c2c50d7e263437580e70c7a16d46bc802f16f6250c0d58b148cd7039c01089451cb226e2137c23f128e00844a2809506421afc24586950fe61ff43ff878713de2eac3808b6f184a2954516898d0cd624fc16886bf004225143f989ef184a26342978b6f0ffe1c043fe8bab0642210c0c9834b0ae2097435b826f0b9a3342335c021128a210c0e087191d2e244c46b819313fa0d2c137825d0d6d08fe01089ff1289025611f894712e61fd45068a1b012a24fc11f8947129225cc3fa8a0d00422514480832d0cd6235c33986a716960bf42978d2114ae38f45cf87c917f62be45f04673920219ac46b8949065a025449f823f128e25cc3fa8a0d0042251424d86910c722fec3538b4b05fa14bc6bf8bfc8cd7252411f894712e61fd45068ba30721169e31c85a71ee516c634781c1071621ba2cdc58b0b0a223c7d782c50fed134e43481b501ce156426943a5861e0a84065888f142a19cc2d84391858a0cb45528a5717720aba11fc23f12910dc618d8868847f1b544d2403793ea28e424684930d0e11ac05d87210c3208fc12085a0800f03cc01089451246210c4cd8695060a0c1c3fa89f5141a1a8c30a85c90e3e001c24690050925001e079899b0042251434a87f5141a1a8c43c88ed059e0c1442183070c2a01543c985c90e3e16e43fe8bab13ea0dac1b8836d12260d7c02281870722067400380bb0cd6137c01b83a507b50e4650686a30c2a1bcc2cd839115b121e601085db128902560108945012a26e2330c0cf1dc9126e24d80c88a47162456643e98cc20fa2175c6510dc20bac36c4095812a25221d0ca07074112766908e3d0452107a24dc021128a126c4a3899b0d2a1fd450688790d1e06c435186a70c120bf457c81c3093a16c224dc021128a126c231887912863a2c4a48cf10a461fcc4f1452393de297c84186c7096a250418d80d517d104e6291813893c71a54010894505760af447681ef11ad25ce4cd8972937317344a0487993c6250401089451372173473188ed10f224fa526c14d003528f61818a0e93c702544f1831b004225144a48595147a1a543f989ef14be1a44231849b19e212cc36583930c7a2b5251ec2b703ca22aa4f1c59517d2079406a82ad056e00844a2869108c6126c6788d0c8f5305f47414095947a24041968021128a025420487a9128e266c34a87f314be24c42978a4d124631e45a580d513c6235a526ca3d12020cb472f88ed0042251400b8a3f8bb624fa00bc5850d22225400b4a3d804225143d4894713ff266c65f49fb8dc2284a3d4c0950dab14bc36a42d5947a0b5204ac021128a02540ef88ed057627fc010894513f605244808a0d1436251a04ac1491202195c4ff8e91128e24fc4cd830312e61fd45068b0b0f3a250c30480950f52110c23d4a3d8b1e39e41d885ca945701cc3ce4a1781de1352430c30f00d1021e064808710c1280e4898021128a174c4a046c9858a28943e48d60889b10941fcc44d05f50196114822300ca00541f783f90d9126e601089450bbe17542ed89131282225449f49b38192285c430499b804225144cd82bb11d9266e4cd893f039200844a282b7057a00cc46b499b856e1a8401089450b3217642e689131282266c1e88e5f1cb2077c697817f117e37f45818015053a374c465831882e713940b9810c806700cc6ef4877839221dc82449af889a0bca36ac6e1175e269420f86d50db229a401089450ce22d2c46b46d58042251437089a5036a1b5421f8e1b1696235c16286b50cf526964d989af0369266e01089450bb6173447688b3128125ce01086951289257e4ad802b128122562c288950d2123160648b52917f0aac4554895871203240e18ab290f3162c4cd486181922312294c89d1136128c31c85b081eb1d7c14780f482c71fd43aa8a0d0d4614a40b140c389ca030a340c38b15410cc60da832f8d0226ba175c331065e005432e861f135e111430182eb0d71217e39c84e28ccb27fc32b8a1316b611240da4625856e377c7dc45678d461a9c6be82410822035a2a6c5850c4a) (ReplayFast.packedGroup 6 0x1c047ae808b0f120e644688cfd11cd07660ec82c706c908160108161097a0bc4011800705da0dcc3728071057e249c46982050606064c84b8b8b0a6a04421b9c2c705e20bb41b2c6e500e22dac15f802102c2286c4078bab11a6064c1c7856a85e307643728b9306e60d9459882f086e72de41b2c2c7141200840b080710dc604441c78cbd004230940b042f1897a0444010816105da0bc40038c6500e2001c25e8111004205841c78a21103e1c0440e8bab103229e40cc846d1b0a2c1467e88d085db0b4c6e882d319ca0bb4372802102c200ac00384bd00e20afc493890f1436202c53c8d8519d22482176c111097a0dcc00385350dca00840b08cff00e10b2e2f68a3b0bd509363728071049a0afc5c68926849b1b940388b8d040b0afc47485d7121d048e1cc84688207069c3d9408b915a23aa010c021011611e4081883d170e1372081c2c700422824010808b08f21a4410281230b1616142c48b7b0d3e3d14081849f0aa1040e045802108f21a442c585890262040c256412381161b94038838f004211e4348802b0222048c2c8858f0262093418d8cb5036109367b5900c82470814045802108f21a440918b7b049a0c6c15681ad0b2e1bf45e7424d81161b94038802b02223c5440281b0840b022c0108205212637c2102c3650636008471782cb01162824015811102463e3c37e8049040a2a7478a87b70f8611e434886fb035a1b94038824d085215cc27a848b1a6604c4176858900e627140d9837507760f4c49943bb877612da1e9c94b17e225321ddc5a1078e2bb21bad021122a24647cf83750b41081615580f9040a3ea21b2d0070596022c01084790d22048c83a8af3055e40340988363177a0dcc07c410fa01a2ee402e814d1071022e045810e862706ac1fc8bfe821f043c04142cd8e6e16e210cc477107a3cca087c10f022212f40038021059a1bf429a811100e6126440b87b90d863b0410c811115de201440789ef17562fe44da42cd821e008416387f106ca0b343108daf06250d96010883d097a1a3c2ca8a8920c213641e9855d077636bc1b2803d1f1e19541f7845b089d0d9650e82ff85da02c2166c02110e21a444d48a011c32113450e410f8042043c2c38871038620fa087c0210e8e00845c68111000e14d401086fd097a0b1c62380c91b6e03544d580f9053a0c346d78a67071612b420e810f0d861b1c31e831b0cfe277c132900c821f206440e8a79175635ac0cc4021897a0b346ab810f097e16ec01082c7137a0bfc5e7870712fd0b3625e82cd1aae043c25f85bb004236dc0718faf0b261a441b2835b0caa2d2466e85ff039a18846d544bf821e008416384bd14da138417f84bf2155043e087808b865a1c44045410f80421b946ab85bf022201c415f80071622044415f89290f960afc08788d3032615ac3db89ef097a2cac49345bf9aae00843728071057e044437c85c11252001c16384bd124e213c5958703212a206449282fd14f2311c5bf8f47137a36dc7a28ce5179d16ee244856088d311a46b642019ede249a010c6e5097a01c415f8d570042249441d80070596022c4938111162208046a986a70d5a0c1c2e385471032207453c8bab0ad6064c4698cef19ca17047a345478a8e20da100c80b100a203c53c89ef17561b1c2b5831b03260abc46980d51ae61152010c071057e355c00382cb0d2616ec353880b14f200841f1832d04020abc5d28920804301c415f8d5716221afc03882bf0b760b2c84a8b8b109218f40c9884f11a6161c66e861d19ca00822ddc2fd0e1916a60c68325068d126e0b08908888f18e416843e3822225921d2c3e707c620921b7c3e709fd0c263028601088e109212cc28904b10bfe1588ae31b6d0b46256889b071616a47e542498b8e1b3a11fc41f1c7908ee2978e3c812b18742c38a63006b17fc5c2867a8067165458c40219de217fa003c021128a001c46b82bd13d2001c46b81930042251415e8095108627bc01a83230066251c34a87f50ffa1ffc5068bab0e02092411d856a806702544f780350636001c0198901144a0bfc361863d05a203e418d803312022894449830f000e08fc15a82c317fe09b40f483090f92230c24d8690861328946b08bfb172208bc2c28065132d0b4601a831b006624045128893061e0254003823f05860b446b081a7172227b45a989dd12822fe44a142d1861e1f246cd849b00fe305c077869105a213544618af485ff27bc01a831b006624045128893061e025400386bf0a5e263411f82c305fe1b246b0849b01a2366c1688691177201fc2df903685ff23b44c68021128a069c5c889ed16a617544a042d18f92366c24d88a0847f0a7415787c902f2366a01ac095120e001c46b80330d8e1b14516823f006a251a11fc1930042251415e809510861a545708bbf0ffa1ffc1828bab0e020d2c12e823b8f2237043514035832600844a282bd0d421a543fe87ff146a2eac380834b068e09741b7823b0e9e1d943c6830900a605142b88ab108ad001e0108945006a251c1628033120208fc81e84050b32001c47682bb012a210c19c86ff0d2a1e1c49887f50fe61ff43ff8869141a27bc5d58701063635f463f85bb0fb6035a01ac2c50066240411f903d00c2001c1878637074a0a7453580350d0508fe00388ed004228fc4a24007858a03cc04a8021128a)))) (q (q (ReplayFast.packedGroup 6 0x236a075c4a9095a135c6ca40bf817e22ea063c02112c624243b688de817f00843288c130d1e16542c980eb0bea19d40848559089e0ea407685a3099e02fc058814d029e12b455284f2817f008406380bf09e503ae075811f018a02c2084c0150cee17dc2c985950d1e188c60980810ca20ccc0768f4104f236ec06282a1029a02c2028cc130ca2014460981090b2a164c2fb812516a90426084810f0c12040404086510056001c2f08e3d065a1de45ce852f02f206b4351880b14f228c434a82b7055e035461381aa835b04040878081173506ae49985cd151505e61968a4b08920ad4157801503d20adc1648c1703b20bf450741098c421944420817913a237dc36e817d021105e63288274821f1944609810f004200ac003846d00a224e2087cc130ca201440874141883e1b4c60240519c7a1274028841e821f008408089630c1200ac00386a3100a1d44310886709f6044c084cdaf14ad040630f86e105d6194452786b9186634a436c84171991020e0418e968103194430e85870bfe040433f858701020994122831105150406015841308760d641ff40f1804200ac003893908da219c27c40818c3a262a02ec0f1065a00ac02e807d01020ad47a4826d03ce0bcc17d8381029a0072040c05d010203c4196802b089a09b41388aeb1c7a0adc297810901ce0404441824c82030084078805d00560204196844d021209c471e80e70a5e258c867810111bd042602e802b01020cb4226827106c90176196817905ea0bf402e802b0212043c0d7869104160c4c0788141035618f471e841f1e350506015832d00ba04241898aeb02f20bd417e82b7021e06bc348814101e206b4631417980560cb402e8109021e069c5dc805f02963bea0a0c14102f2295a0a0c32d15e60b246cc8e3d0c7a0adc0158313021e06bc10581a701e20bf40a080ef035607640d6c073141d06ae010896312ba26fc4a74179865a2bcc1648d991c7a00ac189810f035e069c0bc81418cba3b42084d00d03e626ba02ec225065a0ad401581ad00ba06ac1b982fb02fa38f43378b5c80bb008407881ad0c120cb415782b7056a00ac00386bf201a07a4607811300ba195c50982f30d2238f433b82fd0a5e390420f855f058a0a546d780471bc21604403810909f61ec43a58991101e1a940a041ad865a0ad41178691035a07a42c785bd0c5638f46fb843f04cf360433f422f804203c402e81499bfe253c4ab80af8ba223d202ec32d00562fa480680af00ba08bc179814d029101761968be9005601740a4c01d0f520522078c0f1065a0ad41338bff1a4209b4607822f00c20174122832d056a0bc42aa868f0b1221fc00a865d1c7a10fc33f4267865a03c415a8267035609b4177900c84eb41f471e4267865a0bec0a680f1056a00ac533822506ba099c178841f003e2fa40d283730b6601fc45a84d5099e0f341dc426781e20534533832d055e0ad40408f4904ea099c4f682930cfe16cc20d837508c20f2c268437588362234230435d865a0ad41ae82f104ea0d963b08e3c86bb0cb415a858b11450bc60f48657187a38f42248e411bed089619682c3055d03c6196802b01e20fe417940f181e20cb401581f304e238f43b080ed098e2f4a0f9d00d045e01745dc40f1865a00ac087822501e1043e753837281e303c471e810f01de197400a410f821e03c471e802b065a0c4c57582b7033a03540f986950fea283435382fd14ae19740bc801483e70084015800710a6257449c886708da309c3d18a790eaa126427d84f90c26179c3af8be701460e92078c02b065a0c4c5758181083e03c2087c32d005607cc1b28e3d021e0dcc11281ab083e0ad457580f1858a03c2087c32d021e0ad44eb810f05e200844b18e7b11ee0cb415a81e706b90bc6196810f06ca38f40f98015089210fc1ba82f3029a30f453382f086eb0d9471e81f3002a10fc224832d021e303c61e82f0821f0cb4015810f00560cb4040844d04da2bac1b28e3d058a3664348858901da1d821b2c1f3065a0d941ba838f1aaa40321c7c02b177201740a68be11a410dd619682b50cba229a1b2c1f3065a00ac1b2837385e6293417d436583e609c445b41f3865a00ac03f807d03e606040bc844d1c7a40944438103035e19bc2d641f3865a0ad40f98e3d1c8205f45a641f380420cb415a896303e618ac0eb8be911ee0d762ea895883e7195c03f801f0f52409419682af056a01f40f4866f059207cc0ec85b306ae2262185c68f0b2a164c09585f880cb180403285fe85e30abc15a81e903ee19fa176c0bf01610b4e2c98fed13310afe4b4818302fe14547f180b0849b2d2c470403b92d2300c50c803b0b2604c2102c22906523d020ecc02112c623840158b991695058632b8b5a82230084429890912ba046408a83a4817b11dc25582a106ba06a4076408b8616086c17c40839972108433087991d2636bc6ec4071861e02f2011c77d09f900860108161097a020c16986e519ca01c404582bf0046249c4878a1b000e202c53c8d85124233bc126408b8dfa020e041808b097a00840b086e5212e2db4038811100460afc5888cfe8107022c0ec820500420584176811101061b944f9807109da1d1c0398b0681070e3c04142eda12e022a163c02b000d022e5c986e500e212f40ec824d071e0814010816102221d0c1638a21103e) (ReplayFast.packedGroup 6 0x1d74380803b1212263c19083030112044c50c85150a1e01441fa8a43033a018c09d80af0d6e096c325825d002a255c1a282b701de2a5a057c7390dea047404d848e81130084484847f05c60b94345828f051a097c24689dd009a0db44a7405188fe1454242850f07ea290c03180c501da022201dc47f0b4a380452180510a2a0fd47e48daf0075014609482d3026100ee50c8971090a0afc00a4037804200441f18535000e14bc027896310a6286c353849b060a169470084871486253c6a9879104b600ec00a8d03025e034c15f4033804224ac00883e319fe126c01b86c30d8e2cd431e831b13da00cc04380af080a014417e8fc310d227740038bdd08ce04b2028c02100a102be01086c70636050442985b9060a01465c5819310d2237a019c0210c9231fc4ab87b90b1a283435186a70c1200ca01bc0211256050442985e1102e20745068bab0d461a9c5b48569060a103c06b859d006d013e0108963125600441f188530bc224e44338465028233fc24d804f000e0204182805100be10141fa85b90906255c53d80871032205c39a8991141a159c59c4087920e092c333408188ca1a9c5c5880b100a064c0c6899114f227bc2a5848f096a32ac032c24b043901460108853060a3f2418d86c7115e206440e899117562ce42bf8569078610b4124404f88ca00441f185e10412241c363804f0e2620143db847c809f008400883e319fe126c10486c70636364c31e8b350a8e078438e894f0d36161c30e86a7006701946ae40118042178435f802b000e02040808011010e00cc40380510196214c4b1894f12ae24e4433892b009e2d640a0812d06d602bc59c40cb8d7e201c0158007023e032c5cd411f908e173442540cb8eee032c61885311121032e5a580090f721fd42b585690d2a0cfc353880b100a1a6c4c887510e363a7c27c87830afe0d4c634404f80421afc403802b000e214c4b1894f12ae24e4433892b025a05045ac891b015e3a7c1b680cb0f761ee453c8a0d0eaa150c356804f01e1032e01088530ad22da422888df001201143d18bb707b102be3ca89f51322297c3dc880b0a8615a4356824880a300840a44033907a00ac00380810202004404380cb00a219440578033023e05cc6ba411f8056001c3288101010201440438011019602bc01981dd0a622d2c08f40338042258c49c886702d2237c0d7819300662e2c03b82c31cb905a601081730cc2246c17e8c071b0902be010802b000e032c6ff80af129d0506183869c825b185424c89a10f7205a2084cc2708da0284514868d0e9613ea065c02112ae24d42988b4b11b637fc010895702e6140a043c109010e032c0088101010200ac003812d173605044a58f05101628c46ba8b2d0fca23620a0c2c302821fd434a85cd0bb20af443d4141941a282c50d85750d2e23f2084c0cb0ca238f4102841e810f0084015810112c602044a780cb0022001c08489091436202c4c880871236267c495812d88ee158401582c3107a03b454480b1055e0a740bd8e8c810f00844b1812d08ee135c2b080870472375c1618bd5053904b601083c11212286c4078bab1016264440289570aea214c49584670fca237c2bd8c2b091a357c0c98b6906da02e405b835f0ae214cc3c682490cce1ba4106828d036e074c0d141098ca208ec010865100a205c408089631c7a00ac003841f028208a46ac82fd0c06044c35383e1101213f2065c0210022014408080810ca200ac00380cb02121b74297812d04520bcc30182fd07c2356408984fd0e96203c6ff86a712c504b601081090ca2020408080110dba14bc4348dff12c624240d688de82130ccc065c651083e1b7406581b500a21944221843d0c0619fc12289748197194420f8e3d083e194436e8011020202040da810901961352084c0510ca21a3c4f68a010bfe088421d897481970c6c0738dff018f008447a88df0572031a008c0510ca2032c008823f0ca2014423d812d0b1a04220f6c2cd023504b6010805101960044328803308f616340158aa71526170c14283a713a2364463086dd118e104c1338a4b02ee07e40fb882907be13bc0608c00821304b42e140cb80a211ec328858d0c0200ac43e87af00c2318463540bf8042258c48480f11012286a018c41f13da00c436e40518056188c02880bf0be621f43d789c2817f01443048101010200ac05f80cb035e04245cc824c821306bc351880b0f1e28c45968108835f00844b1890911be219c0d6c3030bf9032e010802b000e0204080860900a202fc60980f30196214c4b1894f1212255c49c88670d460c0c2ba846d09322e2c40588050e7e056c3d1818d051e302461381ab81b60e6c378872a81972e6c351880b101e29e45188bab0d2a032c087c8911265032e6ff80cb0b9a043c48140cb856e252c2ec8d6b01962a5448b80d51ae1043e2e68d75186211c40b98924817f02fc08780510c461884609865101ce22ec0158869058a032c37586d30f5e181c63084d5117a27b2087c021020202040878b9b12c5043e010802b000e02043048051021e02fc609813b0d46202c4078811132228c45d587010356214c4a7890912ae237c1818193069207b4495856b0ae2119c2e7857b185614cc1af82490f1a09f433341ab965a05e646d811f8b9a2362087c65106361b742ad8559044e02fc34841098b9a)) (q (ReplayFast.packedGroup 6 0x13541d980cc830311140c0865b0abe005426088c319a906061f1849b06420f140c081830813032c52a881f0e02033c17e8051164e0adc15743b7849a3c8c00343b598de26747b383fe87470f8c1ef86bd05fa0df425682e9000e05344ea837d041a126c19086c7103e1a443808e5902ee0bb41b0c051056e2c9a174c4151f9504261ef8a6a80db173c02740238b3207dc07483e30a6a008c084806d06461b2c40e8bab093602245b4805103db0c3c3da406d821216640fb8089004603a41f181690c1e18342bb82e902d214d436188170eaa0f94036849b034613e427e836108ea06440f6436182d20f9429a86c31c72205c22987550faa040427c84fd0be211b4089820b01960afc70982f885d30424174433b8322063441042e981d20f8c29a81690c1e068c5238800821303a40b4860f021217941f186470c8a14d40d184fd0eaa1ee4400410982d203a41f186470c8a16640fb80230936183c089810906362892084c3e30a6a068c363881d17562002011c0e907c6042407483e306420b5c29a81690c1e18342bb81a30ea61d5419d80230bd20ba41b0402381d20f8c29a81a302d21834307833b0faa1d542bb802286771d5429a833a86c313ec0888b1285d31a2c27b82e8804717c427c821508e6008a19dc6450c8e179427e8117022a2082084c81718c903a62cc81f70dc203a4713808881d316640fb80e902120cea074c0e90677062406540e98dc2182425886d701d21d8400a843f0cf504260b4860f0c1a15dc25882210cbe197400a8109058e11b40b481a313ea1d543af82e5165e1234688849b013a1f7c089819d1d05042632f865d002a0b1c23681690c1e15dc258822103461e8c3dc81090b3a2ce483c87950ea213e4688811302223a0c0ce8c590749044624d828d02210b963aa82e507ce13e2199c67b0cba29a418fc1b50ce10b963aa875f1a220a343be40b7816e00a216ac0b90491076616186bd138a0a740ac81bb038a27b45ef850a82bb1acc83f40318c1200c40ae81b5066605820dbc1b50cd210241d1416188c21b841978a41051505764fd8031802200c450981b50cd2294c2248c3d00e605841364031802218240ae86d105ca00c40ec81b700e6296c13641b7858a0cd43688333036a0b1c5a9827911823a1c21482d5055606dc05483b11879076636882e5006206d430481d9187a10f413c908512e900c619981b5076a2d5c01885ca85cb1b4436981b50d1e16140bb81d9076a0cea0ecc07303b105de2c8858f058a3ebc54e83d082bb004472f829702ba16140bb42978812347436e8bcd098a00520aece5f00221824163831f03ce079432b86dd02ba31cc0bbc07304d9057629785c320fa0e4c5258015055e05f40bb82b7052e0a4c34880c906c210cc17283b702ba01cc5f687e2863f1a4478d90d285cb24ec09d8a87125908d61d687c517c9062637085af1349059e18f811705ca0b8c1a28347046a0854345828f0312059c1d2850081eb1fd407a87f282c711b43fa81630c2212621d7c41f01de03b426683af00290f462c2841880d31eb415882ad1bfa116c0bf85850b1e2c0c00a906d053a0ca41e880690c663b5a034c2c3116601e41e88dd300c618ec18b806884e71bac139886888e30b0c5eb42d1913a0b42230c6e10cc9116e15388be832b0b140ca444f8b12166a226c4f50a55110e27a8526803713d400d401d89ea0072219c4f50a4910a627a8488880713d4201413789ea04da20dc4f50ab9001e289800687ff143c00341318262001a1fec517000d0fee28d800687f3147c00343f58a0a001a094c129000d04be097800687e3142400343ef8a0e001a1efc519000d0f561f8800687a7147400343c58aa6001a1e1c3fb000d0eee2a7800687730ff4003439187ea001a1c7c969000d0e0623f800686fb11e4003418f84fe063a1bac61d0a990dce233884c865f1b8419740e193da038208fc11f03450b460e082d0805700ac1c84365881a10ca1aec46710b500be162802e800320bc00040d9883a0362014c0290fa10d5e03090c4869b00a43d5433f9b0e032a13dc2c504f50c4e2c3837c8623163c73642f188ee2722176c58510690bae161855685a7196455342cd8586377a164c47707890afe2908d1a820b189c082428587820f5213ec73307c504d609a80c884f3161452e42759c5605a2136cc630275099e44483e284cb0d5c537425f81aa309a126c50d000d09162888006847f1454003423b89aa10f455483b884730b2415842278b22079c2c78226845f16242c580ec8453064c15e856f1aee0d32113c0ed0569089606880ea81c303841764021804232a2110c02110cd083601088b084130084466407b804201ea026c021009908160108cd883f300844c741f1804207c20fbc021219d07ce0108fd683c3008463b41dd80423e5a0e9c0211ee106de01084ea8127008404941af804232920d6c02111e9068e010885282e300842774169804225720a4c0210dcd04ee01089628203008448d40d3804213c2065c021127102be01084f28113008449540518042237a027c02112ad00ee010894e806f163457a40338042013c4b1801107c600cc2978535000e11fc01b863d0caa263c09785150a1e0fd42fd8a43177500de010801112c624ac027803307c614d4003847f0a8214fc2978853006e202c40288111322) (q (ReplayFast.packedGroup 6 0xa34181869d0749039600d803b00ca02240fb80e508ee098e26d80e71d4a1a420fbc0650112006c01d8609018503960328089003600ec07281d18d021b520a2cbc32105039606580f300ca02241f181af0d1605a40d1813b0c2618440a085b9010e20145d187b48157072c42a4065803602ac09d81d107c6019401d8169028a03941b881f70f2a27bc6bc86c7009e14d411ec38116a507de3458609091a0dac1f6868b091a0dac24780b30c12013c6bc881f0e020d0c15b8987053e072401741458d161a2400d803b02d21014207840b082212343ca89f513de1f4c3dc85690a6a0e045a9804f004235e45b785f10636126c1058e1305e503961f180f306e21a2c0d1861b02361f743f0877503220c443ad8819103a207c4c88bab0e02123c62c81450a8214fc1a383490d6e09fc16040ab83a2019400d86090d4205241f1803b02d2039402782c510d202ac75e40e584f2161463990851536070c3f480e5189d0746032801b01d200ea0dfc05d0935060e0c4813a81d30b1424040658d16006c01d860901960884074813b00ca0f8c0c1899114f2123c24684b501660dac06a8987058a00c43fb4183858e03cc345816903461dbc3d887bb09f613e42bd80a30bca17a41f383e50306126c088828d05ba00c411e8343009a1bb402782630eb207441604183861e00aa032c0e9003604ec110803b0c12019440c8c250936113c36a868314d5019611080cb01e61a2c53c84b50142060c032802c830729e4259842d132212344c1835106c90196065868b0f761edc53c89ef0a9605b4032408793de152c043411b80aa2a8a074c221019605a40d1814110d603a424d86a102d2017416283e301561aac322808681d31a245c740658d16032c1108065096902ae345868920d102a62918076814f2d4c5e989ba80fb1a2c29a8ab90d85008e09883f117a5006e30481690c1a183c2cc81f701d2008c0c1811b014e122c345849b07c6182c535807d0036358478480b3058a36d47fd848f1e8a02a43ca89ef1af22954363804f019614bc03d401b856e126c187848b0b3205a41f181a300b2040c0a7801b05860b140e68051069e01840c982a708860fd41f881310d22163c1b1804f09aa35e439780cb10321c3c0a280aa8037053c00d81bf06ab0f4c031407d8306126c2cc81f70c1205a407480230236029c03e83e282070be44b8810280fb0c3c245807d20fe1e544f78d790d8e107c027407d8a6a3abc363405980fa040c02c40a78936166418d835514d60c3c1628b81144a053c14d829d1722040c0d3827b00fa029c00e83d286ab0c6c245849b0b320d3e1878b81144a1f2414e82a105862e420cfc6c90929046e08d804f033e07562e881ac833f008c0cf84650196046c02781d5042f1f9420441d58046067c23280cb023616640fb81830936182418781d8833f03a41f1811b009e060c01181690c1e15dc39f88191af20f8c0b4804f0042310429f85410a7615dc3af87cd0e7e1f5c0b583230d6e1aa43a4877f03aa085c0cf800b1466173c1cf41d58d6e1d8c2bb89b715e2002c1aa8a330ba207520b5c53508ce310208dc183004605a4074834f08ce15dc4fb846707c614d4307860d0aee068c247873f0f62344409e86190e7a119c39f87b1103213e468885e50136046c0b586cc869f008c0b480e907c6183c306857703460d3c065822108ca1cfc3dd88191b9a316420cc5630d850d3e2cc81f70306126c011848b0c12022e1c08a6b1d621a441fc83d30b1e018c09883570116030458182ab00f50c4648387670d89060e011816901d2183c306831107c614fc2a08535030605a42bb81a306420d3c02780211af2206440b873f0b061d4c3ea846b0832084c21ec215009910661708af1060225ea1a7c3e30a6a122c20f431182d21834307859901d2008c0c182d70aee0d3c20c843d0553397c72c81df13c203bc15490af062203b221ec3e306420b5c21e805116d2289c3db42ab878a0eec00a413388ce04cc5b441e783ca27b40f382ab17b201ea21ec2c510d209cc37580e717b21a1a20cc3e301961194616434f82d2183c07480230c1a060c02782d707c631045fc846308ca20740658bab0879060e0b4841900530f8c010828d05ae0a3c34581690aee068c5b78183103220744c88a79175610fc297822107021a44014818118b621a426a84df13c22bd2014c0510af2013c2cc81a30b7200a437484910ba20d3c05981ad1192165a21fc3e30642013c16b8433070210f6214886904e60cdc5ec85cf0dbe0402219c1a3019622bc62c839b1049060606a80e703011066146828f09160f8c2bb81a30306106440c881d14f22eac20f8429058a05dc3488381071e032c0f28fbd18f110a65b48050883f14bc1108381082b1a44758858f082910661908c2516de241c516852f0442191c0268381069e1a44758841582ee03b403d41838d1614d463282e5102d060664980ca821305f409b40238b3207dc04480e90c12008c1be83df0d7a04240668181095a0ba4126800702fa42720c0c49b009e0bf41be83b7076a129c0c083ff088a060c26b84098b9e04020c1c52f07c60c840b4804f1af2207c380876100da19b408084e500a2064c1a48d77148906060ab8ec913aa05ec69540cd87c6126c19083df0d7a0df41d18157076e0ed4253818107fe3b244ea817b0812) (ReplayFast.packedGroup 6 0x2ce4061879481bb070c13f40c7861e29ac0818683029e110a061c9ef0e2e178c361406b943e2d4c3e284c917d1015615583fe80a7010c04486bf0016006c01d816903461824027802100d6030c0298071018e04ec0a486130c22015412d82870d0a037422882fd212a1a9c29f880f06762eb202ac089004205a402780710076030c063813b00aa044417e8a49063637ac80687c92091015602a803a8223363401d40dd888219f413b827105e5031e1c0857d01560154063852f05562fe414388170faa037408883f907a61acc03181c704360962088c6bd000e384c1f084130be219fc105827705f503761fa81310d7a16244c98e12818f01540638129026216241ac85ab0aaa108412640c787fe08fc1fc83d306b21004827806308760a240fd40538936006c01d800b008601ac06181eb02d2013c2be80210d7e02240d18b6f0642206440b881f0b061cfc3a9870103f21a845c1846b05c20b8c1098237042a1bcc377874f0fba1cec141861b0692014c0c6811c818705a4027816b011101ae0278043011205a4005801b007601ac24d807102d60e0434889b10b1208bc4dd813101860ffc1dd82ab03e639f2061c38113621a442c48131045e02c414a802387021a444d8802312e2221c1558f91047e0ea439640ab9c221ae41e98e1280e3032c1108f7c80d705a400580430112008400d803b16de01ac40e8065081e2eac16289fd00a101ae0d6803b03460194162805116de0c8440f870106a10196027857d00d620645958bf904420e04032406b83c21cfc23180659362029a02ac58b1791010e00d81690016010c02a806b009e019440e8bab102e1d4c40c87cf14f2014409d803b0c1206bc038849b0186040405586bd1c260e2c06380cb028a0e642eb8463146606b473b81cf0471031e23b8c56815704041ef81391b0a032413180ca80e304ec01d81c1064204ec01d81a30c121af417e82e10186084c11b81010986114c400406b8036005c01d4055808604ec00d803b001605a430480710382126c02a804f102a3f2a02ac03b01320c840c9872f1af20c0440e80551756370202ac1a300aa090408d4055864200ec0d1809902362c9c11b8cd28087006c01d8609008601540284065835e2fe202ac0c302021afc350814900d601940d685d7009d010e35f86a1029205a43088613003600ec0d186090326019402780210132010c17e830703f201543c980ab0bae0a9c0d640ab82d204041af838914c6328c3db89870b12040c4f78b2b0261026615c87470359010e35f86a102920194027819300861cba032c89504f202aa021c1a30e8e06b419283230d4e203c5d580428017006c0b4806500a2031c1f18111035a002c0c9868b0076068c04c832106460c9424d8071033e04ec309831100861ee450686a70f220c1c20c404383260c442b8856b18fe10c429d87910d52010c40587290e620372188c817103a28345d587910ad5026624582b903261a2c01d81a306aa126c038819f0276184c3b483070b9216e402a871f06221e4c40c881d0e622eac04c804306bd0d5615c81930076068c665813b113a0d5440e881f17561c046e0835086ab35e45a9804e86a30ae40c98dcb19820d1c180811a815731cc40a80aa86870df4348419f8c121014207840b0c2204ec70986bd07be14d42b68ce309f1002e00d803b00ca02240288609033e070c00585850b560dac3458075017109fe1c78b528173274c2464075943e0882005c0650112014408881ad0572031c1f181930d16006c0b481a3009e002c3978d790482206440b881d103e26445068bab0e0237041a5827f00ea15e408d40758f222da2005c0c707c60084027801b0076067c0e581c300ca022408881ad00a2064c34581690346182418d8321093601d409d81490686002c1b5804302021fa42d5845108be16245328daf0262040a03aca6b144a044c0a7807d06a9002e19082b903261a2c308834300ea02e404e886b013e1c543bd800b0bae0dda0cfc01b0076019408880c70d1605a43048c73009e02241f181a30c1216cc1b583430276067c5b38d78833f0f8c18d8321033e126a1a1c6130c220d42088c0c707c61a2c00d803b02d2068c30481110c2618441a1808904f2072402785b306d60d46246879513ea26444f787b9101631fc3d38d788687006c3a3803a854f072452e85a70b65044600d803b0c1204ec08881c9113a07044e285291ca634a2137c3f906a9060e09880b08223022400d813b018e0f8c345803b0c1209e40e4802104de126c1de8b6e81cb01c4187829d05361f2408140c7854e0b1c08885330a6e0394032868b02d2060c350805d018e126c147828d14360c7416e804d100a0f9c3a884fe854f0394032801b00761d1c001c03b03920b0c001411181ca044400d803b0062013c3a382c70c1207de0d681bf08ee135c1c48cf5130e20b40e083d700c211320dfc5d702010446163806500a2064c345801b007602240998b6901661ee43e087550e02412468884f9035a044c15c8dcb022201741968a2481cb0b1c03280510d16006c01d80cb04420394044817102662da405987bb132229e48248031167212cc023804f06d60e4c1cc83db020103960288221099602fe0c9813b17160c0c0df4065803600ec0b481a300ca022407282c70d7608840e8813b00ba184c24d80bf051e))))) (q (q (q (ReplayFast.packedGroup 6 0x3362ee8100812f34a444e8637071616c451184ac803f007c58680cf03da0b143da81d112ee094c69480cb011e040401d849b1d1618cc1f1806d0746043406a8e59012d007e028801d1d160f8c066801f05fa0c3c694849b057e0c845938c450195007e2658e8b07c601440c986bd0c6a28dc31980d105420a7416181cd1722007c07580cb0442167c24d8b77046219d421282f9170204a418d84030836268c23440eb88ee03aa066c1691d160f8c0288193003a03ec17e830f1a52126c3198321164e1cbc3b5804f13de319406640fb899603ec06986bd146e0344091c20909520d6c6ca40fb899611dc35e8635146e034411282a1053a007c33140f987220eda07bc83d15120a8205ec4d713ca230c05e40ef88ee3a5200ece8b0039010615e88d0803b03dc02080fb01f20afc02482b7003a3ee4134852100be03bc3488447040e18cc70d8123119212b41bf80ed151e02c4783813682470a640ff827100ee0d9c2138679104d03ee00e80f71f72010402f8a37108903e615b801d01ee3ee4020852104d203e407d814b0e8e0f0402f819b0916048a0a5cbeb153a230c22d41239f7207ac15e88d90b9a2ada086c32110b103ee29080d301f626ca07cc27701a612a207bc0410a420adc58680cf0f6a03dc13481bb095a0dfc7d780b102a6041c0fa838681ef010429080cf011e0074340810a81b70aec47c408f870a225a020c01d056e34a43da829d0536034403181c51f71007607c82b70082035400e8b0d0f6a094c04780979b760ac2047c01d019e1ed4586825317be25dc06583171a5207b407980f90082035415b81eb021a09a40dd82c1095a1d5c1bf8725012e02c406d815f026e0b1c047401d856e014415c81ad208e0074694806301a20a7200ec2b700a20ae40d68269208e2f7c07b829d04ee12a4187849b003a0b1c0a580d281ef017c07b8051146e0ae40d6904717be1af207bc051057206b48238bdf01f2010406a82b70f7a03dc2518a9f136503de02882b9035a411c5ef82b704d20c3c07c804101aa396402780f702460abc15881db03ae01dc41e836306ce05a41db842708a229941f181b5113211640ee4123856e014415c81ad04d21a4200ec2b9035a03e401d83e30642048c065801d040d048e1f1810101f2010406a82b9035a39640278123011d03e60e88051057206b482481c91b1a18e406888811a51010607c8041035a0ae40288b0d019e1ed427282531a522f7c3cb4041856e03e474583e3208e2f7c086826904ee034403182bf019603ec03b804107aa22e213bc29d1e6e12b207cce8b01f109a623b80c903de03ee0eb80fa81f300ec15b80f9019611dc00e8691040e06b41768b7b0572039c028420787be11dc15b8e93009203bc1878d29040e12b44648cf706fe03b412682b103b60aaa103c299076e07fc1ea807681df0adc14e80938d7a01660688a36803b11dc08082b702960344067805100920ae40d6904717be024c187884510620a6c807821f1a46016400e40938296033c02882b9035a0adc13b80ef01260ab419b8269040d09de72c806c8127173c04941ff83ae07fc579427189460dfc4d98a8f03ae07fe15881ff02fe09a419b414b88ee0adc14f829d04a60c3c694831717be25dc25484ad00a20dfc15c81ad11922a3c0768497026e02c207cc3e3056e023c020c4b10f36216418d832109360c3c0f682f517020a7414d80f902962e440208e59201e0082047c4b1056e09c40678051057206b4067837d07be034c0ee8cf7076e001c7f9808f14d509c61be83df020200ec15b829d095a0c3c6948423074601b2131c68b05ba13ea090c3210d9a048440b82110faa3e6a12cc3c3049908e608085dd007508de3a684cc843f387403b421b8b2a164c4d64213872218120fcc12903ee21d409841f78772164c2ff41f38bfe0e4403141cf8d862cec2b441c7855609320dbc5851535067e1c8824c831b04a4003416f88c6119c126416b83920b0c415414f82620ffa09cc5850cb6296c61e8b4302de3ba41d88e468243119c19086cd102e1d541ae82e4823b0b1481e411b87021a42070c01f0b1e0ecc4f68368813f1614452405387ba112c693404382420bd200dc36b07d9002e0b48053009e15f402183e3058e002c00d803b0c12000c745813b013e032c110846d0e2e1a3440287410e96286c3538d8509f6126c17e81010226040c651409f80860f8c00d800300a6182404f40c389f2338c2b540bf99720e0c23b84db197236e4210844d1e12053c0e180e0813f0b1c01d874703ee013a001c16900a6013c2be804307c60b1c005801b000604ec0c4808908ce013c065822103c241e423787bb0f4a2b9c1cc839d06c9000e02183e3058e0224233816900a6013c2be800b0036068c35086110006032c110907908de02fc0a084e91652027a001c1690c22184c350804307c60b1c044846700a6006c01d81a30c12017424d8a1b1016203c4c88bab0006030c088805103262da424785710a660b52088c2c5188e00ba001c03b059a113c00140c3811206b425886a1058e119c02e849b1436202c407881113221cc45d58701091a15ec1b58987005e014410f89fd085e2da203ac1b7052d014e021803107c5010e00d803b0c12014c02181c318e5010e00d800b02d2010c04480530c1200ec2c285ab06d601d450f80cb08ca) (ReplayFast.packedGroup 6 0xe3a0f6c14b032e00043f989ef184a1b1c0a78902832f065c59685d90d2a0adc3d6838f0d2205dc7dc81cf11a107461c084150d22089c155419782961fcc4f78c2500021b1c18d8e5f026e176c472418f8ebe30ac050821d0bb2064c218856e829f0c6c09bc30f026d052e29a81d1032e0e04000814b031e07ac3f989ef16de1b140a7890283d72cb446c8dff0fca37a20c7c1d1000214bc0cb83810296063c18d8321021207762e68904831f1b142e6881914622cb42ec88db192a245a0a5c5410a5e3b0436086911be618fc3238767031e0af415d88db1efe039c25d814b09a9063e3a786950ffe1c046ff8de90bb61f947bb818e83a3065c0e6c52f0702000420a41978a7624dc49981970b9a3ada0cbc53b126607347a781d116de206451885d90d2a065c7fb82b7039d074629d863d03a20af470283bf11a907462a087670e9e191c190853b0d2a1fcc3ff89ef0e0217642ed8ff71312063c0c984b911a9073e0ef8068839b000429d8933039e1a540e687f313de1b1418d8a2502520d3c7fc817707e21a420e7c8611c09073636086950fe627bc2ed88611311022e1c08eb101160c3c51b81291a45070670d8a4f04dd067e1e9819e8353344442f88368157384405583f91429069604385b8824305a42be800b034604820cecd791269065e19f893283230eb43e28a1e800b41240e48d8d02ae1ac450a8004831f0d2c6538346824725f409180611f95061e4f58b6e82cb00040a7c31b0211052e1b18596826f2e0472f8b910d920a6a09ac4671855048e4be81f2821b0e3c348410990d20d3a083c38f029d02364fd8813036a117404640fb9d4e0ad207cc191152901be037864c812f164c1f985fe811f0e44003807f83f204bc32a405982ae0534025c4ad19ee001a00fc093095900067458000803b0abc15883351b76065c0fa8106800301646948521003e000474b808f019e0c5418782fd003a0b1434a87f30ffe27bc52f8701009601fc07d8a05068e247c49e81871b0a35ac4ad80d511663e22025c01d003e01646948521012e00040478e970d2a1fcc52f89ef058a0c3c02580f901f70c6c0758afd127a309447f40f98fe627bc502810c809700041628b0d00b234a4290801f1d2e023c0678317061e0df4256863305d2024c126815313aa1d845ec8107056607d4025407f8c5214841be8391049a001c3b0817d0caa08b2000ce8b00fe01646948001057e0f042908097080a0c3c17e801f003a1a543fa87f30ffa1ffc07c875513de297c5d587010212048c2f080fb121a24f418e8a2f08da03ac0c98bdb122215ba091c9ef057e048c4a9890d127a25842bb846d117203ac38b83e105ba1402091cdbd0c7a1b04319822880ff01646948001057e0e142908097061e0bf400f801d06fa12b41db839107aa01dc75886950fe601fc4f780d301df254c2e6895e81a70c847a7874280ff1fcc3ff89ef0e020d1c82580d3006f3c443a1400180b2000403f8037003a007c34a87fd146a00943ff87010fe627bc518830f05fa03bc091891f003e01646948521012e17644a94123863601b47ad8f1d0642397c4678af7031e22a201bc477062e0c3c2b0883d15121a440768037016103be3f987ff13de1c041a38a0501a501fe02c830f1a52007400f8521012e1a5420282fd00fe03bc086c9530bb2247a077cf5b0bb23c8203fc7f50fe61ff43ff875313de28d43808025068a0d1c03f80d38326238a03fc165032606441a088ce800301646948521080a0c3c17e801f003a034c4d9819d00fe1a5407785e10fe6297c4f787f50eaa03e4084800101f736f419080fb086e302c47f40ef8fe6297c4f7819d01f204240778001921a247c49e831d0a62360c6b58395072e0002077c31b1b7a03bc19086c117d2097c47f40f98fe61ffc4f78701163a042203fc52106fa01fc07c84a8821323544678ac911c503ee192832306421adc47f87630f0101fe1be807f0951016674587b501f62f7c1ef80590996007c00e8ff11bca3c0444486950fe61ff44f78bab140a36f436081ce81f70164265801f0d7a08c431a82a1053a0b0c12a8dbb035217146ff4093800e31bc1ff4059803e016426580d101260afc0318ff11bfe230c07f409380b2007c00e84cb01260f7c5ef84a509423fc402388890d2a1fcc3fe8a5f175603ec56f8c0a81f703ac0cc40ef8e863d44502407f86fa0edc1da84a6806f042409b84d500fe00da02cc059003e07045ef8ff1021503ae2988535127901b629a874280b31af402c847710a201b202cc6bd01de1ed402c80ea81df2a4416840eb81a6048a036c47700b212b200fc01d003e10e407582fd061e1acc04b806d1d1634a421c86b3011e014415f80cb061e126c17e83e306423c9452a408f819e023a036ce8b09360f8c19080ef0196088452a8819103e29e43808b2700a22c34162806d08c6032425a81a51f7901b6080803b132a01b2077c3e308ee03bc41e8a89095a014467b8b27041a3f6a075c01f0c3e132c35e803b17be04d47f88995035a02f62e8804e803f007c5ef83150f6a01440c98ff1035a070401d816907be3a2c1f18535019a0f0405e80cb08da25ac2b580c30f761edc1f383e514f227bc6058b2b04960e8205ec01f07be2f7c18a81c100761ed47f881ad00a23a2c06680eb017a03fa075c3e30a6a05a40278c9d1655)) (q (ReplayFast.packedGroup 6 0x28c233807100ce25540568819132212342ea836b0ff223ca056c535140a151c2a48739015a1ee43fa856b067a1a52056c46713ea063a033c53508ce06a429a86c3049619142a481970d6e1a5471a87390fea138c03340a38052000403889270baa174c474888b121d01c600c80290c5a000461d8585018d00de2338b6714090066014801912c200dc03880b91e5101c640c8a310d2a034c15d88f2806f00a401b823d015500de00c8961005218b449b853b14d60f4c5a5811d11b900660568573023602dc056857d0ae6028c014807112b6241401b881914621a5400c862480e315cc0388c3a816f02b42b9811b015a15f401480a512b600a405b80a58c5a029461d40ad815a00a406e895b01ca2d1c069c1c10c5a29746c690490ff21a3c35980d281cb02b406e80e192b600a43cf8b4681bb022c01440ad817202b2055c38113621a442c4822f026202ac08382ab065239f2055c0ab0d66008a05cc029047a0e0431680010d22113c11780b9015e14bc1558743103228c434a82b71f72076c15840af87021a44117844f136218b426a84cf015e00141e680a70b660a4c0e5826f0d7902e6187802314d502b601480a3011602dc3168001006e20645188b2d0d2a0adc15d8c47071e02e405684651a0a23542278a5c815b0adc53c8991038218b439f815d0d7a03747dc80ad1b662c1206ec62d20921fe4069c3b5076d02e675b85d31fee001429d8e04806f034c01b40b7814600a431680010f3e29ac1fc83d3023a018c0728fb903961a546b086c90fea1fcc059831b13ea27bc597819c814b0fb42c28691071e079470b81a70f8a171409c8be301f5028e000892f0052022c427892701461b0c40c8a31165a175417b40a38a5e14ec49083810d22113c11784cf015e00142ea88e88117037461d407183860432014c0a50002022401483e302d200ec102800300e2022a04ec08908ce064c0998b690172030c05987b906d607c41f0875501c20eb468887c5022627b45f9408b88ce14d40b481a3009e00845958c410b9e01f440c8817103a0dcc05189910faa2eac615848d0c823e6c2bd856906da09240d0820f009901c6000808908ce0f8c29a803b0296206440b881d06e6264439f8755175630ac4cf848f09f22da404e4029814a00040b4803b0116013c1f1802901121a2c0388463028609cc15580b6828702941f181690002000c102808b0042013c04480290d1601c40a188170faa17ac1f0881d175607040288b69009e00ec297816f0d661abc0ec81d4816f316c26f84088053000405283e30112000c0b482050076022c027802101420e040e081431032205c4c8873f0faa17ac1f0802900a20b14139815d038d00a605283e302d20004001820501160084044803b009e02840a188170faa17ac1f088190e7e3e6c0d0820b132230ac1c08579016e09341dd8153093608440144153861e109205bc3f907a612342478063046602da0a1c3e316de1b140b2849a8143068c065822100e20a448418a7b0142206440b899114f21f546158ce71f3617ac1cd81a107d1022e05280010112022c23280cb070200ec20a81d11d621a441dd83c50b1e024432d80ed13f206b474780cc81170294000800302d208140a9814307020f8c01d80890346052c0458eb11032205c40d881d103e126c4c8873f0faa2eac3808c2b18b21a4420a81d1029e163c15581e700a203b412d82b113f20adc0d68b270372177416c818b0c8a17b20a1c0cb07c600ec00080890296206453c8c9319ce03541c98e59035a177408087c5071e1a440bb81710285054e05281cd0441053e6428c11020217740d6414b984a1b1c0a7849a821309cc15540a58212029409bc9530b9a256a052c109014a099a084c1370212052c0008153124a253434a81cf88ce065c0d4c819102e20744c887551756123427c856906a60f941e3836482a704dc0a981d30b9a1a542ec8955056e073c48c4153826e00040a5810902a62cb423385770d2a17640cb8819102e20741b989910e7e1d545d5848f026a13e404ec569013a0f9422b80bb0e461e4a0cbc4670d861b1c2a48c250c8a0cf441b856b0e721eec3dc8991031f1d5424784e31a21054e2ed877711d22cb42ec88d30972243a09bc10902961fcc4f786c30fea1d544fa80010a92309409b8925129a119c32281a9091d04de3f989ef021215240a58001026e24a423385cd0e2504de3f989ef04961b0c3fa87550db619143c6813706ba1ff45d587f513ea267c7ec41378fe627bc5fc8c250d8e0c6c0008927026e23f2084c19715fe052c000877702122cb434a82b71bfe0a146f481530b9a211c4a681eb11b22fe4499827b103220742328291080a18cc1e9899114f21cfc5d58a6b19ce028462c890307360a341a686e910ba12420a9c00111b61f9413d8045126a18cc1e9845f05d629ac35e838f1ea61d0c4578819072629e41ec8201159e024c06a83b702a63002084c19702961fcc4f78109129a2fe44a5410982121fcc4f7814b032e1d0c0b286c682131fcc4f7814b032e000457f87770e8604244aa90870ffa2eac52f87f513ea24dc83b84650a723e0461589070ebe10c4050856f03260872084c7fd17561fcc4f787f50d8e0c6c08489ef0d8619145fc89070496297c4fa8935040211940c74197832e07b4596869511b20adc0bb86910f5a) (q (ReplayFast.packedGroup 6 0x304c03f4029849a0ee4083400f8a762a1c34a83930fe62cdc2e1400d84e61e84375400587020aac002400788ee2ed2002c25907fe04bc00a400388ce3052000c003031200a400680070002022406582210006001437089a5175e18b4527800f005500360068028800b412400280190166040409f804e8053001c01d8029009e07540038001011200ec06582210052013c5ac81010586000c16380010dc2269470d8159088628dc22f867b0cba06d437b4029800e000c23081ad04721b84046400780060624003401b8586072404286eb1055001e00d8029000d00ae4c3828b03d20cbc19889da800f000c0038695056e311c0158fb91b6e1b5431b803e805741246c680051bbe055c3478a370dc2215c3fc40298002000c16386bf100e00a400387f513ea123c05990490ffa2eac2bd802b0dc226945d7862d149e14bc1458199065e0cc4338801480571ff45d587f314be14c46b580f9048632ac39340298036001c00089270baa174c4748005121d006e003800d8c5a003200cc2c300f1001e001801100060b1c00089a50dc206242978e1b000e2d2c46c82c50d6a0564221841d0665003600186e1175e27ec0b081b4800f000c37080070bb224640468df2800f001c00680030dc2386c00086bf0312201c4d2852f058e006400d8b2d0d2a173415b8159146e110c20e80d90cf6118432e8a69063e236a00dc5770fea1fcc3ff89f50eaa1d7c0ad8701026a2764246848f09f613e4131828f05ca0db409e811705b60f9437686f10c1e03d435b872104ba02ec15e83448033000c37085d911f602340ee400d8002000c2ed85cd11d21184493400780060004187832d00560d3a001c003000e00641894007801a00ec0038001001a022423383e30a6a000c2f08019093631942618819102e20741b989910eaa2eac247848d1856344427c8b6906da026c21583eb01761c8c3c54019800e0004006808908ce0f8c29a830f02ea1e543db848f16d202cc8098050801b000c006801901b625bc45981368033001c000800d125e119c001861f0d2a1fd44fa848d06d600642c385aa803300bc006c00d0576001c00185e100020064233853500360c8463284c3006e205c20683c70eaa13e41a9842b07d6260422b401b8a6a119c00d8819102e20744c8875517561f9c247848d09f234442bd856906a61e14271401b8a6a119c2a48a0504961b0c056833d00de10d4061401991d225bc4598776801b001c00185e100021a543f989ef0a920064233800c80331fcc4f787f50eaa14d45028c65063623f451281131696273c22a88d2801b14d43898c650159001e001800700320c4a003c0290006006424d803b07c6187c000801b009e15d403282b700c201b402f840507a60e440068381033e001c15589d51dee0aba006c3210d8e20745d58819009e02240d180cb03c211944578a7d14f60a3c146839b001a1e4c22b88330ade064c0384061844201841c08d291f961a442b083f90b26018c7f889ba80cb00a401d80030036013c2ba83e30032126c190861f0002019c363881f0e0201b41e986bd05fa2c9c2d4805100ca0424038c6c7103229e402780890346032c0f08465115e12d4147828d035501b601483e30006006c00c849b06421b1c40e8bab103229e400080890c3e34a47e583f916d2018c0288ff103020b145bd829b10e60ee47a140678036013c30f80611a523f2c1fc80631fe20752030c52f04420e040cf4029805200be001827d12a500a6001801900523c8400c832100360772014c02f0b6a000c00c861f00520aec15e85cd11de236413d806107a60e440328de903c6011411682eb0caa0e3c0be8006805316d400c861f0d2a1fcc4f78067184a2dbc52a852f0c7a00a40fb83f907a6018c2e6893307021584076823b1d9a37fa033c5cd120500be00180190c3e000400d8905005e0adc15d82bd11e2236c13d80650a5e1b1c6f488190fca078c53c820117b230e2032c39107a6187c01482450caa05ec338402f8bc21a543f987ff13de1c046128b6f145a0c9c2978eb70c7a01bc014838104ba0f4c2b0834b0326236c13d802e80533f2c02f819f0d1e048a00dc61f0c9e16342ff8391132a0fbc7e540198c3e01fc00c83d30722023c3df838e8033279c70989a705ea0be41c7832b0446005403183c307f20632001c0190002000c014801b0112119c1f1853502d2019402780210afa2cac0908c4100fa205c24d81130faa0c3c15285ec80cb0224233862d187616141f680c706d6126c2468b230f29006e00c8001000600a400d83e309360c840b4808901a6022c02780210afa35e440c8817103a207c3ea8bab0e0217b410a821100ce01b43458065058a10a2036c0671322022c027832101121cfc14782d90fce10cc1c080af055626c41398361014d019e29780af0441006e00c816907c6000400180890052166400d804f004202ac2be80cb0442420c2328819102e051453d89910faa17ac4e68b38803708f40524019803200a43168001003624bc0338695165a036c43b88e280cf119c3fa89f5091e1234059836b07da256c8248b468037019c00c80290c5a0004038801b0d2a166415d806d04ea21dc479406d8a6a073a00dc4670fea1fcc4fa89ef091a006c036407191fa319440c8a310d2a2cb4432406780ce01c4070406785ae0064014862d0b32) (ReplayFast.packedGroup 6 0x4172041c3fd07f61f8c77d404b86ae030c1be804a810305dc0f786908007003c001807d80220172022c381014a161c0158d4102aa0c2415585fb047d000e001800f10ee01140708585024604ec317811c807300e41c789dc80b323a42ea8926808b000c007844f17da0472001c003008a042a00ec17700390116001800f058a37fc1e8801d824e0cac3384009867223aa001c04500fa00740b983c101e601643f28777023e002408787a3102e04dc0018a051b7a15140b68b3304c202bc318401d803a011603c804500b30b3c02c4039805600e200ec01d00fb0b3c6f4805997d6077c0bb88aa808306ec3b940398456269c2ca8daf0c42084a00ec7e500d2043c19c80ee801f003c15b8059003a3ee401c81c92092363405c815700fa093c08480a9209236340ab8db5015a072405c87f901fe0e3201cc00f003a020c01c85d9008100e6007801d00b23ee44e385cd00fd00c61348979036a2bcc72a83af055d007600780bb056e016400e84811c0a0204163803901c200c432b86a3187a202c1c98a791b0500e600780bb003a113c0408059056e2fb4623908500720bf4353880b14f2024400780bb056e016400e84811c0a0b1c5d28db68177007400782b70e89007600e810b001e007402c82b71bfe0f44048c12705a60cd44f8401d803a01643b88de8803b01644e3801d022501162e6808c803b011400782b721860bac02c89c70022078c0b982c717a2202c4c887771abe02cc048807d00c60a8c00e80e306f23eba048c05909a60b1c0b9800300222f444058991138e1ddc246836b14f201140f18195002a11741ec83931b06043a02cc091001e0adc02c80bb0102381419c80da817701a40ef8e5f1cb22784455817f184605dc610409180b2003c15b82a91f72313413986eb13c22f640f289ed01ce28440484083857a236203fc2bd11b50166007805900fe020615d807080ff003c02c80db00fe0ce4702407f801e3ee40888dfe80b3003c02c808d057a026c2e6887700f10166052800f056e016403f8081017501fe00787471bd205cc0394059814a003c15b805900fe02066ef8d8d2092113c0b580ad02ae076c03e828901e901fe0078de90fca01ca02cc059001e020c15e88e30406233a02cc00f056e016404080bb1bbe1a3c03f40bb8242202c4028a7913de04dc7868ebf015f17342db906e81030164007808100e60e0403fc96f00fd02061c087e504e621a407382ab066e13540bd872d047d0166007874700b201ce15e817880b3003c15b826902e61ed458680ad0176071402c806280df1174329867e801f003c03980af0102032403786950fe6297c2c282c70cae2edc2e140af80de01d4007c0c9001e01cc042806f0032023e2ef8070801f01bc0648073011602bc0078ddd03220202007c073019201bc0458895011e1614093800f01cb0eb41c083c5142d032603980790192176404240c980e601bc03480aa80e71a543fa8a0d0d4601bc039860907da0dac037807301921614348846301c904ee0528a7310a90326039806f0246205403180d101922b5c35282fd02672be446240c980de01cc3048c7303862312060c8f90bbe247a02fc05f124101ce0608073019228f447d85d91205030606481330215024643486eb03ca02440608f06826b0df44ca4133916601ba091c5852109039634a87f513ea28342468fe880d3077c1618068819301bc06480310dfd0326052806f0192039434a87f50fe627d450689ef0d4618240918bd10b0a00641f6908506d61fa475a83cb156a3c32091c58d0c9e22cc5a1867d10460a2a072c0a500de0eb427387c513da1a543fa8a0d17a21a8c2c2896d0c1209ac11b40c9814a01bc44a86950fea28345e8858d0c9e22cc43e8c6b168607941d38251019201dc1e783cb0955015e1c480cf09ca33b425780c9110a015c57c406f81ca023409980e5011a01bc09a812301fe174c042413590ee048a07fc1c90e8e41246c682c315f602b40ab82af00c606d4144865d08ba07ea00dc747003502de46e80ff11a901be072806f0246022c046813312de02dc0c341338baa01c2072ccbf02462e84072407f839236348248877017216cc05681570f9201fc049412b87022772094c2f10c720b22070c0e1122e177c478412382261a543fa8a0d02433fac2e68f04822702342e68078801b0034586410d858611dc41e86910ac22a2410d80ed08e202c40a6807c8213075c0de4107842a0b9c27b85ee81ff14c40b140fb8aca0202009c32b002503e6208830501ad03d653385550b0e1102072c9050baa2392070c5d50ba6239a017c02f0111037643586a2801f003c04040d988ee1a444d88589045e01dc0c140d387f6018a063c47713b9030e1fd83fd00c502fe09580b0806b182400584e70c9e163401a4001800202fa019c00100650176000805c817700046ec40b9800238b205bc0011dcd02be0008f1e815b000476b40ab800209b2052c0010291028e000813a81370004470408f800224b2046c00112b1022e0008966810b000448e4081800224ea03fc0010a5901f6000831880f300044a84071800223da037c001121501b61fe8621011d019e56b80110361019630480730b1a193c0aa40619cd603fa02fc7f308da15144318712807f15243b38fc10db500de1c0814e805f00041f1813b04420204065402b8252)))) (q (q (ReplayFast.packedGroup 6 0x5627f82df0bdd004e001828f051a0b741b7804c801b000c00480050022013c01d800d0112173c08081690afa017424d801309a6032c1108b8e8027000c004800f000a0044005804f0076003404485cf058e119c0b486a3101a1f64320880f1756202c4c8857d00a2064c2bc8c2b0af60d7c165878d0c86199a006c009001e000c002801100160b1c02781690d4620343ec8641100a1d4401d857d00ba126c00680cb044203c423689cf0e160f9c0ad81170232190c026400d8006013c01d81d50006001401d804f08120b0c26b8030800b000c004800d000a0f8c0198012801b0024001800507c60034009c00b00422702006c003001a001402780150196000c1f185450b0e187453181010026361431e8984802b031c006400580060f8c02780050046009c00a8169001600842be800307c600bc17e8018804f000c011800d009e02e40d681bf0712014c03340238012000c002849b060600bc00183e30936008c5b78817141a286c004402380060f8c006863d0042004e0528094800b00341c08013000a008c00680d90027000c24d80130055006600486a3150a203418d87d916e5004e095800d8006004c006804f000600ec00183e30006002400780cb0a8a11b40968a7b02820064191864b210e292453e881d060a09247f04019801211b453d8545025a006424c87a30f72205c6c2853d086200b200cc009001e185c40085b9010e1eda006c003009e0f8c01d8013001a00540b4800b0042000c065808908ca15d40504015800600ca006c003009e00ec0ea8003001a004c1be803b04420b0c7f9801900da034c1be806d1b5e00a2009c003002606b405e803a8027000c006803b07c6004c29a8019015a00ca009c0030012003401380510326013c01d857507c60b0c00988cb002a0aac01c803302d2002c01081b10032173c5428499101a150419187b9102e1f642b885eb080e10c201cc003009e00ec76a8408804f000c01d804f03aa000c01d804f0006085a012cacf157a0932006c0030012126c01583e306420c0c0198027035a0034028819305721da2006c0090006126c1f1800d004900ae001800907c6002c0108b4e804f000c004849b07c60434012c22119fd0066001800907c605a40108702801f000c0d140098146000e007807d0006002404d82bd004a0064013806b0d29009e0048025001e225405c808f010900660128009015601e42ec80690109002600480250246009c00180190b6a003c02a804b1f72017434a87f513ea283401580c1008a1a8c30483ed02720dac0af8ae500bd00ae0048025001e048c2c28bed024e36bc031832b0085009e0078025001220546d780530265002600c80030012004401340098012006400180279f72220a004c01904ce042c012800309ce3ee434a80090ffa176c5d58eb9113d006601380190049009e01c8027005500e64598024805700ac15e88828057000c46c85d911a1009e0348025801e01f401e800f004a02342ea85d300e2222c0424025804a00f42cc800300563ee407080590072119c02080770d2a2b6457087f50fe6009c18389f5141a27bc01f4041801e161c082861d17da2fdc6a085ad051636bc03181c300de049400a832b05e900e6015802500063ee401e8039001e0164070803d0d2a1fd44fa8a0d0d4e1a8c17e8609008201cc001800f01661f24249810306d6016a01cc039001d00ae015802501060544233803d01be000c024896f001e0b3482482c314fe15cc05987c91b5a403456c881706362cf403f8d7904e9020e01e888b001d00ae01e80250006003c16690490d1e16243e4802a80ef2d1c4ad407395f20a8409881cb1f1901062c48bf6804b010401e8003001e02e47dc80e102520e2434a87fd146a0094029806701d62d2c05b406786fa020a029c0d10c720eaa020c03d0b0e1d1c66f80e0807b044c02080670006010408986950ffa28d401287f5141a27d401e877703622b8435185e100a609040878247167235142ce80d680a701040898dff1bd2029434a87f5141a1a8c304800f0586004c46586551782005201ec00f00fa00f44418041800601ca01ec0a91bfe37a4057810f08da003c7ef82c3008209a4052841b007a271414e80d100ee304c031837b012e0fcc22f84270d0a12840fe8052807b000c0078daf061a0e14310845f033619ec32a832b0616022c03b803d017d022e0078daf05fa0fcc1b4860507260bbc0c286a680d71fcc4f78a5f0116003c02580fb008b027c195806a805736341868a6712de00aa01fc03f008a24a201fc03f01b9024e06f8a1e809716145a9838f0386079406f87c51396012c2e2830d17c60bd202ac0190b0a193c1ba8cdd04ca170a022c6a70d4603e457240238702046c4d88589045e04c405880c514ce00ac0538295004625c402a402b91161fe45608092800b18742c38d4112de00ac0228005055608fc20b8dae81730724153825714ce034477d4083810612b200fc37d0d223ac4461858f0262007a054c00f015202e2025c12f1bfa2d947bc83a70261001e23b8343000e3ac42c78131009502e61be806d005636bc17c8b9101ed00a61be82c300823fc414e821b0052034410f8c1700c60dfc436855e815f003c056c4770586010434882190b26086c1578a8905fd02a61be800f00063f7c036802b1b5e018c17a80d107f6) (ReplayFast.packedGroup 4 0x126c515880f1756004a003c00500ea0002002c0030012003c00283e3001a014401d80010326001c0658221028200542368013171604b43db8305034900561be813506863ac400f88c30b1e0ff41fd813106ae018a003c003001200340288005032602941f1800100c200d400386a30a6a3262002c0030012126c1f1800d00a2000400281ad014a0ae40328dc8801b000400680cf058a1eb4401400d801a1dc4000400d8006005400681ad0076000400e80cc802b000c004849b014a00341f180f3000206bc0328b06801b020400040058006002424d8303172e000c1f1849b0642000452a82a9019500060018009000a00440058169058e013c00685990002032c110846d09321e8c3dc8d850202004c02b80890d462684573853910160f9c4c883651671004e0018221085100060018009000a004400582c7009e05a400086a3101a1f6432088110e02203c5d588050ea21d740448467001a15f402e801b01d2126c0d6805106060ae41fb87ed032615ec3b48281002500060018005001a0b1c0008051000600240078193001a026400282c7009e00440b4857d001601743a3849b035a1e74181880d100a20443ec875d0ea21c043208cc107ee1fb40b386a90502004c34581070e11004e0078003002600541f387fb022a051c17380b50879)) (q (ReplayFast.packedGroup 3 0x3c00880090d46201440789ef175600140008013001a0b140bb80908023000c0008007000a08d41d680510f8a02744f6852f00f61fac076400f80060014019800a800f002400182c70076001404480010066002c10281b11016201440787c713221cc44f78bab001a0e04003805103262da42b8852f00f60354007810103e231f41e485a1016603f40d982b7053d003e0048003000200141638033036220144f7880f175600341c0800700a2064c2b8845116d214bc1d6800f008e1fac01283d8801f01a4000400d80060f8c065822114ee00ba003c003007600dc00040058002005c0018009000a001c006801100ba) (q (ReplayFast.packedGroup 2 0x2c351880b14f2003432b8c3d0726003c065822119cd003e0008075001b002400180050066002c351880f175620144f780070002003404980090006000400380050066002c351880513de203c5d5800d036e0f8c2c283ad20b208d40728bb100a1001e0048003000a0224003800f002207c484f8ae48023) (ReplayFast.packedGroup 0 0x48003000e001404480010066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458313 : (runProg 6 (evenMask 217) (s2458313,get4 s2458313 0) p2458313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h46 h48 h52 h56 h58 h59 h61 h64 h90 h91 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1246 90) 91) 121)
  have good : Claims4 f s2458313 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3866,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z999 u116 116),(R Z1901 u69 69),(R Z2748 u125 125)⟩,⟨⟨(R u71 Z313 71),Z3962,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u32 Z1174 32),(R u121 Z2104 121),(R u120 Z2909 120)⟩,⟨⟨Z556,Z4081,Z556,Z556⟩,(R u32 Z1484 32),(R Z2302 u61 61),Z3339⟩,⟨(R u71 Z730 71),Z1725,(R u57 Z2503 57),Z3651⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3895,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1037,(R u70 Z1949 70),(R u120 Z2782 120)⟩,⟨⟨(R u1 Z382 1),Z3982,(R u1 Z382 1),(R u1 Z382 1)⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),Z2156,Z3158⟩,⟨⟨Z609,Z4113,Z609,Z609⟩,(R u32 Z1538 32),Z2372,Z3417⟩,⟨(R u1 Z809 1),Z1769,(R Z2566 u58 58),Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3920,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1077 6),(R u71 Z1994 71),Z2818⟩,⟨⟨(R u90 Z450 90),Z4009,(R u90 Z450 90),(R u90 Z450 90)⟩,(R (R Z1399 u26 26) u27 27),Z2201,Z3231⟩,⟨⟨(R u6 Z644 6),Z4134,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1601 32),(R u48 Z2392 48),Z3477⟩,⟨Z878,Z1799,Z2639,Z3764⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3940,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1130 7),(R Z2059 u112 112),Z2843⟩,⟨⟨Z504,Z4030,Z504,Z504⟩,(R Z1450 u61 61),Z2259,(R u120 Z3292 120)⟩,⟨⟨(R u7 Z688 7),Z4161,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u65 Z1681 65),(R Z2431 u112 112),Z3595⟩,⟨(R u91 Z935 91),Z1852,Z2700,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3875,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1003 u116 116),(R u6 Z1912 6),Z2753⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3968,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u120 Z1202 120),Z2112,(R u57 Z2927 57)⟩,⟨⟨Z575,Z4087,Z575,Z575⟩,(R Z1506 u26 26),Z2309,Z3375⟩,⟨(R u32 Z742 32),Z1733,(R u121 Z2522 121),Z3666⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3902,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1045,Z1958,Z2787⟩,⟨⟨(R u65 Z403 65),Z3993,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u91 Z1356 91),(R Z2166 u122 122),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨Z616,Z4118,Z616,Z616⟩,(R u91 Z1571 91),(R Z2378 u112 112),Z3425⟩,⟨(R u65 Z828 65),Z1777,Z2586,Z3722⟩⟩,⟨⟨⟨Z189,Z3926,Z189,Z189⟩,(R u70 Z1091 70),(R u71 Z2002 71),Z2823⟩,⟨⟨(R u90 Z457 90),Z4013,(R u90 Z457 90),(R u90 Z457 90)⟩,(R u91 Z1409 91),Z2211,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u70 Z661 70),Z4139,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R u32 Z1611 32) u64 64),Z2398,Z3519⟩,⟨(R u90 Z886 90),(R u52 Z1818 52),(R (R Z2645 u116 116) u123 123),Z3780⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3944,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1144 71),(R u57 Z2072 57),Z2849⟩,⟨⟨(R u91 Z512 91),Z4037,(R u91 Z512 91),(R u91 Z512 91)⟩,(R Z1454 u61 61),Z2269,Z3317⟩,⟨(R u7 Z697 7),Z1687,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3613⟩,⟨Z947,(R Z1874 u5 5),Z2710,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1013,(R u6 Z1924 6),Z2761⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3974,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1237 u26 26) u27 27),(R (R Z2141 u44 44) u58 58),(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z579,Z4103,Z579,Z579⟩,Z1516,(R Z2326 u125 125),Z3384⟩,⟨(R u48 (R u32 Z755 32) 48),Z1744,(R u121 Z2529 121),Z3692⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3906,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1054 u69 69),(R u7 Z1968 7),(R u120 Z2792 120)⟩,⟨⟨(R Z417 u89 89),Z3997,(R Z417 u89 89),(R Z417 u89 89)⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),Z2170,Z3199⟩,⟨⟨Z625,Z4123,Z625,Z625⟩,Z1576,(R u48 Z2383 48),Z3434⟩,⟨(R Z840 u89 89),Z1784,(R Z2592 u122 122),Z3737⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3930,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1099 70),Z2011,(R u120 Z2834 120)⟩,⟨⟨(R u90 Z466 90),Z4020,(R u90 Z466 90),(R u90 Z466 90)⟩,(R u90 Z1416 90),(R Z2220 u123 123),Z3246⟩,⟨⟨(R u70 Z670 70),Z4151,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u1 Z1644 1),Z2420,Z3553⟩,⟨Z905,Z1832,(R u52 Z2651 52),Z3789⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3952,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1152 71),(R u57 Z2080 57),(R u120 Z2893 120)⟩,⟨⟨Z522,Z4042,Z522,Z522⟩,Z1468,(R Z2274 u112 112),Z3321⟩,⟨(R u71 Z714 71),Z1707,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3618⟩,⟨Z978,Z1883,(R Z2726 u61 61),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3883,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1031,(R u70 Z1941 70),(R Z2776 u56 56)⟩,⟨⟨(R u1 Z370 1),Z3978,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u90 Z1312 90),Z2147,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨Z599,Z4108,Z599,Z599⟩,(R Z1531 u96 96),Z2361,Z3390⟩,⟨(R (R Z790 u96 96) u112 112),Z1754,Z2541,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3916,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1069 6),(R u7 Z1978 7),Z2797⟩,⟨⟨Z434,Z4003,Z434,Z434⟩,(R u32 Z1392 32),(R (R Z2195 u44 44) u59 59),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R Z631 u69 69),Z4129,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u32 Z1588 32),(R u48 Z2387 48),Z3443⟩,⟨Z858,Z1795,(R Z2620 u59 59),Z3759⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3936,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1105,Z2038,(R u120 Z2838 120)⟩,⟨⟨Z481,Z4025,Z481,Z481⟩,Z1433,Z2252,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u70 Z677 70),Z4156,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u65 Z1673 65),Z2425,Z3582⟩,⟨Z928,(R Z1848 u116 116),(R u52 Z2661 52),Z3806⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3958,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1158,(R u121 Z2096 121),(R u120 Z2905 120)⟩,⟨⟨(R Z550 u44 44),Z4047,(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2297 u46 46) u61 61),Z3331⟩,⟨(R u71 Z723 71),Z1720,(R u57 Z2496 57),Z3633⟩,⟨Z983,Z1890,Z2739,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3868,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1000 u116 116),(R Z1903 u69 69),(R Z2750 u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3965,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1186 u56 56),(R u121 Z2106 121),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z557,Z4083,Z557,Z557⟩,(R u32 Z1485 32),Z2304,Z3341⟩,⟨(R u71 Z732 71),Z1727,(R u57 Z2505 57),Z3661⟩⟩,⟨⟨⟨Z35,Z3896,Z35,Z35⟩,Z1039,(R u70 Z1950 70),(R u120 Z2783 120)⟩,⟨⟨(R u1 Z385 1),Z3987,(R u1 Z385 1),(R u1 Z385 1)⟩,(R (R u90 Z1321 90) u122 122),Z2158,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z610,Z4114,Z610,Z610⟩,(R u32 Z1543 32),Z2374,Z3420⟩,⟨Z814,Z1773,Z2573,Z3718⟩⟩,⟨⟨⟨Z161,Z3921,Z161,Z161⟩,Z1079,(R u71 Z1997 71),Z2819⟩,⟨⟨Z451,Z4010,Z451,Z451⟩,(R u91 (R u90 Z1403 90) 91),Z2203,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z647 6),Z4135,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1608 32),Z2393,Z3501⟩,⟨(R u90 Z880 90),Z1800,(R (R Z2641 u116 116) u123 123),Z3775⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3941,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1132,Z2064,Z2845⟩,⟨⟨(R u91 Z506 91),Z4031,(R u91 Z506 91),(R u91 Z506 91)⟩,(R Z1451 u61 61),Z2263,(R u120 Z3295 120)⟩,⟨⟨(R u7 Z691 7),Z4165,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u65 Z1682 65),(R Z2432 u112 112),Z3596⟩,⟨Z937,Z1860,Z2701,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3876,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1004,(R u6 Z1915 6),Z2758⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3969,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1210 u96 96),Z2117,(R u57 Z2928 57)⟩,⟨⟨Z576,Z4088,Z576,Z576⟩,(R u90 Z1512 90),Z2317,Z3376⟩,⟨(R u48 Z746 48),Z1736,(R u121 Z2523 121),Z3670⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3903,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1048,(R u7 Z1962 7),Z2788⟩,⟨⟨(R u65 Z405 65),Z3994,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u91 Z1365 91),(R Z2167 u122 122),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨Z618,Z4120,Z618,Z618⟩,(R u91 Z1572 91),(R Z2379 u112 112),Z3427⟩,⟨(R u65 Z830 65),Z1778,(R (R Z2588 u116 116) u122 122),Z3724⟩⟩,⟨⟨⟨Z190,Z3927,Z190,Z190⟩,(R u70 Z1093 70),(R u71 Z2003 71),Z2824⟩,⟨⟨(R u90 Z459 90),Z4014,(R u90 Z459 90),(R u90 Z459 90)⟩,(R u91 Z1410 91),Z2214,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u70 Z664 70),Z4147,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R u32 Z1612 32) u64 64),Z2399,Z3531⟩,⟨(R u90 Z889 90),Z1826,(R Z2646 u123 123),Z3782⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3945,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u71 Z1146 71),(R u57 Z2074 57),Z2850⟩,⟨⟨Z513,Z4038,Z513,Z513⟩,Z1456,(R Z2270 u112 112),Z3318⟩,⟨(R u7 Z700 7),Z1693,(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3614⟩,⟨Z951,(R Z1875 u5 5),(R Z2721 u61 61),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1019,(R u70 Z1935 70),Z2762⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3975,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u90 Z1306 90),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3052⟩,⟨⟨Z580,Z4104,Z580,Z580⟩,Z1517,(R Z2327 u125 125),Z3385⟩,⟨(R u48 (R u32 Z758 32) 48),Z1746,(R u121 Z2531 121),Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3911,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1057,(R u7 Z1973 7),(R u120 Z2793 120)⟩,⟨⟨Z421,Z3998,Z421,Z421⟩,(R (R u91 Z1373 91) u123 123),(R (R Z2191 u44 44) u59 59),Z3200⟩,⟨⟨(R Z627 u69 69),Z4125,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u91 Z1578 91),(R u48 Z2384 48),Z3437⟩,⟨Z845,Z1786,(R (R Z2593 u116 116) u122 122),Z3739⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3933,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1100 70),(R u48 Z2016 48),(R u120 Z2835 120)⟩,⟨⟨Z469,Z4021,Z469,Z469⟩,(R u90 Z1417 90),(R Z2221 u123 123),Z3247⟩,⟨⟨(R u70 Z673 70),Z4152,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u1 Z1647 1),Z2421,Z3557⟩,⟨Z911,Z1836,(R u52 Z2655 52),Z3801⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3955,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1153 71),(R u57 Z2081 57),(R u120 Z2894 120)⟩,⟨⟨Z527,Z4043,Z527,Z527⟩,(R (R Z1476 u89 89) u125 125),(R Z2275 u112 112),Z3323⟩,⟨(R u71 Z717 71),Z1710,Z2488,Z3619⟩,⟨Z979,Z1884,Z2729,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3884,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1032,(R u70 Z1944 70),(R Z2779 u56 56)⟩,⟨⟨(R u1 Z373 1),Z3979,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),Z2150,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨(R Z601 u5 5),Z4110,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1534,Z2362,Z3412⟩,⟨(R (R Z791 u96 96) u112 112),Z1760,Z2547,Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3917,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1071 6),(R u71 Z1988 71),Z2804⟩,⟨⟨(R Z442 u26 26),Z4004,(R Z442 u26 26),(R Z442 u26 26)⟩,(R u32 Z1393 32),(R Z2196 u59 59),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z633,Z4130,Z633,Z633⟩,(R u32 Z1590 32),(R u48 Z2388 48),Z3445⟩,⟨(R u90 Z873 90),Z1796,Z2632,Z3760⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3937,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1110,(R u120 Z2040 120),(R u120 Z2839 120)⟩,⟨⟨(R Z495 u27 27),Z4026,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1434,Z2253,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u70 Z679 70),Z4157,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u65 Z1675 65),Z2427,Z3587⟩,⟨(R u91 Z929 91),(R Z1849 u116 116),(R u52 Z2662 52),Z3809⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3959,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1163,(R u121 Z2098 121),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨(R Z551 u44 44),Z4078,(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2299 u46 46) u61 61),Z3333⟩,⟨(R u71 Z726 71),Z1721,(R u57 Z2497 57),Z3635⟩,⟨Z988,Z1892,Z2742,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3873,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1001 u116 116),Z1905,(R Z2751 u125 125)⟩,⟨⟨Z315,Z3966,Z315,Z315⟩,(R u120 Z1193 120),(R u121 Z2107 121),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z569,Z4084,Z569,Z569⟩,(R u32 Z1496 32),Z2306,Z3372⟩,⟨Z735,Z1730,(R u121 Z2516 121),Z3663⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3900,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1041,(R u70 Z1951 70),Z2784⟩,⟨⟨(R u65 Z396 65),Z3991,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u91 Z1353 91),Z2161,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z612,Z4116,Z612,Z612⟩,(R u32 Z1544 32),(R Z2376 u112 112),Z3422⟩,⟨(R u65 Z821 65),Z1774,Z2574,Z3719⟩⟩,⟨⟨⟨Z187,Z3922,Z187,Z187⟩,(R u70 Z1086 70),(R u71 Z1999 71),Z2820⟩,⟨⟨(R u90 Z453 90),Z4011,(R u90 Z453 90),(R u90 Z453 90)⟩,(R u91 (R u90 Z1404 90) 91),Z2205,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z650 6),Z4137,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R u32 Z1609 32) u64 64),Z2394,Z3510⟩,⟨(R u90 Z882 90),(R u52 Z1805 52),(R (R Z2642 u116 116) u123 123),Z3776⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3942,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1139 71),(R u57 Z2067 57),Z2846⟩,⟨⟨Z507,Z4034,Z507,Z507⟩,(R Z1452 u61 61),Z2264,(R u120 Z3301 120)⟩,⟨⟨(R u7 Z694 7),Z4166,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u65 Z1684 65),(R Z2433 u112 112),Z3598⟩,⟨(R u91 Z939 91),Z1866,Z2703,Z3824⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3877,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1006,(R u6 Z1918 6),Z2759⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3970,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1234 57),(R (R (R Z2138 u44 44) u46 46) u58 58),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z577,Z4089,Z577,Z577⟩,(R u90 Z1513 90),(R Z2323 u125 125),Z3380⟩,⟨(R u48 (R u32 Z749 32) 48),Z1741,(R u121 Z2525 121),Z3689⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3904,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1051 u69 69),(R u7 Z1965 7),(R u120 Z2790 120)⟩,⟨⟨(R u65 Z409 65),Z3995,(R u65 Z409 65),(R u65 Z409 65)⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R Z2168 u122 122),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z619,Z4121,Z619,Z619⟩,(R u91 Z1573 91),(R Z2381 u112 112),Z3432⟩,⟨(R u65 Z834 65),Z1780,(R (R Z2589 u116 116) u122 122),Z3733⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3928,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1095 70),(R u71 Z2004 71),(R Z2829 u56 56)⟩,⟨⟨Z460,Z4015,Z460,Z460⟩,(R u91 Z1411 91),(R Z2217 u123 123),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u70 Z667 70),Z4148,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R u32 Z1613 32) u64 64),Z2401,Z3539⟩,⟨Z894,Z1827,(R u52 Z2649 52),Z3786⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3946,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1148 71),(R u57 Z2076 57),Z2858⟩,⟨⟨(R u91 Z516 91),Z4039,(R u91 Z516 91),(R u91 Z516 91)⟩,Z1457,(R Z2271 u112 112),Z3319⟩,⟨(R u7 Z703 7),Z1701,(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3615⟩,⟨Z963,Z1880,(R Z2722 u61 61),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1022,(R u70 Z1938 70),Z2770⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3976,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u90 Z1307 90),Z2144,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z590,Z4106,Z590,Z590⟩,(R u90 Z1525 90),(R Z2328 u125 125),Z3386⟩,⟨Z766,Z1748,(R u121 Z2532 121),Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3912,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1060 6),(R u7 Z1974 7),(R u120 Z2794 120)⟩,⟨⟨Z422,Z4001,Z422,Z422⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R (R Z2193 u44 44) u59 59),Z3204⟩,⟨⟨(R Z628 u69 69),Z4126,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 Z1579 91),(R u48 Z2385 48),Z3439⟩,⟨Z849,Z1789,Z2594,Z3756⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3934,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1102 70),(R u48 Z2022 48),(R u120 Z2836 120)⟩,⟨⟨Z474,Z4022,Z474,Z474⟩,Z1421,(R Z2222 u123 123),Z3257⟩,⟨⟨(R u70 Z674 70),Z4153,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u1 Z1653 1),Z2422,Z3559⟩,⟨(R Z919 u27 27),(R Z1846 u116 116),(R u52 Z2656 52),Z3803⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3956,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1155 71),(R u57 Z2083 57),(R u120 Z2899 120)⟩,⟨⟨Z528,Z4045,Z528,Z528⟩,(R (R Z1477 u89 89) u125 125),Z2276,Z3327⟩,⟨(R u71 Z720 71),Z1715,(R u57 Z2490 57),Z3620⟩,⟨Z980,Z1886,Z2732,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3885,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1034,(R u70 Z1946 70),(R u120 Z2780 120)⟩,⟨⟨(R u1 Z376 1),Z3980,(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),Z2152,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R Z602 u5 5),Z4111,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1536 32),Z2363,Z3413⟩,⟨Z792,Z1763,(R u52 Z2553 52),Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3918,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1073 6),(R u71 Z1991 71),Z2806⟩,⟨⟨(R Z446 u26 26),Z4005,(R Z446 u26 26),(R Z446 u26 26)⟩,(R u32 Z1394 32),Z2198,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u6 Z638 6),Z4131,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1593 32),(R u48 Z2389 48),Z3446⟩,⟨Z875,Z1797,Z2633,Z3762⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3938,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1120 7),(R u120 Z2043 120),(R u120 Z2840 120)⟩,⟨⟨(R Z500 u27 27),Z4027,(R Z500 u27 27),(R Z500 u27 27)⟩,Z1440,Z2257,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z682,Z4159,Z682,Z682⟩,(R u65 Z1676 65),(R Z2429 u112 112),Z3589⟩,⟨Z931,(R Z1850 u116 116),(R u52 Z2663 52),Z3810⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3960,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u32 Z1165 32),(R u121 Z2100 121),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨(R Z552 u44 44),Z4079,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1481,(R (R Z2300 u46 46) u61 61),Z3335⟩,⟨(R u71 Z727 71),Z1722,(R u57 Z2499 57),Z3641⟩,⟨Z989,Z1895,Z2745,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3874,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1002 u116 116),(R u6 Z1909 6),(R Z2752 u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3967,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u120 Z1196 120),(R u121 Z2109 121),(R u57 Z2926 57)⟩,⟨⟨Z574,Z4085,Z574,Z574⟩,(R u32 Z1497 32),Z2307,Z3373⟩,⟨Z739,Z1731,(R u121 Z2519 121),Z3665⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3901,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1043,Z1952,Z2786⟩,⟨⟨(R u65 Z399 65),Z3992,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u91 Z1354 91),(R Z2164 u122 122),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z613,Z4117,Z613,Z613⟩,Z1550,(R Z2377 u112 112),Z3424⟩,⟨(R u65 Z824 65),Z1775,Z2577,Z3721⟩⟩,⟨⟨⟨Z188,Z3925,Z188,Z188⟩,(R u70 Z1089 70),(R u71 Z2000 71),Z2821⟩,⟨⟨Z454,Z4012,Z454,Z454⟩,(R u91 (R u90 Z1405 90) 91),Z2209,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z656 u46 46),Z4138,(R Z656 u46 46),(R Z656 u46 46)⟩,(R (R u32 Z1610 32) u64 64),Z2396,Z3512⟩,⟨Z884,(R u52 Z1811 52),(R (R Z2644 u116 116) u123 123),Z3778⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3943,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1142 71),(R u57 Z2070 57),Z2847⟩,⟨⟨(R u91 Z510 91),Z4036,(R u91 Z510 91),(R u91 Z510 91)⟩,(R Z1453 u61 61),Z2265,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u7 Z695 7),Z4167,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u65 Z1685 65),(R u48 Z2444 48),Z3602⟩,⟨(R u91 Z942 91),Z1869,Z2706,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1008,(R u6 Z1921 6),Z2760⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3973,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1235 57),(R (R (R Z2140 u44 44) u46 46) u58 58),(R u121 Z2942 121)⟩,⟨⟨Z578,Z4102,Z578,Z578⟩,(R u90 Z1514 90),(R Z2325 u125 125),Z3382⟩,⟨(R u48 Z752 48),Z1742,(R u121 Z2528 121),Z3690⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3905,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1053 u69 69),(R u7 Z1967 7),(R u120 Z2791 120)⟩,⟨⟨(R u65 Z412 65),Z3996,(R u65 Z412 65),(R u65 Z412 65)⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R Z2169 u122 122),Z3198⟩,⟨⟨Z622,Z4122,Z622,Z622⟩,Z1575,Z2382,Z3433⟩,⟨(R u65 Z837 65),Z1783,(R (R Z2591 u116 116) u122 122),Z3735⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3929,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1097 70),Z2005,(R u120 Z2833 120)⟩,⟨⟨(R u90 Z463 90),Z4018,(R u90 Z463 90),(R u90 Z463 90)⟩,(R u90 Z1415 90),(R Z2219 u123 123),Z3245⟩,⟨⟨(R u70 Z668 70),Z4150,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1640,Z2419,Z3545⟩,⟨Z898,Z1830,(R u52 Z2650 52),Z3787⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3951,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1150 71),(R u57 Z2078 57),(R u120 Z2887 120)⟩,⟨⟨(R u91 Z519 91),Z4041,(R u91 Z519 91),(R u91 Z519 91)⟩,Z1462,(R Z2272 u112 112),Z3320⟩,⟨(R u7 Z706 7),Z1704,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3616⟩,⟨Z972,Z1881,(R Z2725 u61 61),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3882,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1025 u5 5),(R u70 Z1940 70),Z2771⟩,⟨⟨Z368,Z3977,Z368,Z368⟩,(R u90 Z1309 90),Z2145,Z3097⟩,⟨⟨Z596,Z4107,Z596,Z596⟩,(R u90 Z1526 90),Z2360,Z3388⟩,⟨(R (R Z789 u96 96) u112 112),Z1751,Z2537,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3915,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1067 6),(R u7 Z1977 7),Z2796⟩,⟨⟨Z425,Z4002,Z425,Z425⟩,Z1375,(R (R Z2194 u44 44) u59 59),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R Z630 u69 69),Z4127,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1584 u96 96),(R u48 Z2386 48),Z3441⟩,⟨Z852,Z1794,(R u52 Z2600 52),Z3758⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3935,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1103 70),(R Z2034 u56 56),(R u120 Z2837 120)⟩,⟨⟨Z478,Z4023,Z478,Z478⟩,Z1428,Z2251,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u70 Z676 70),Z4155,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u65 Z1670 65),Z2424,Z3581⟩,⟨(R u91 Z926 91),Z1847,(R u52 Z2657 52),Z3805⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3957,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1156 71),(R u121 Z2093 121),(R u120 Z2900 120)⟩,⟨⟨Z533,Z4046,Z533,Z533⟩,(R Z1478 u125 125),Z2294,Z3328⟩,⟨(R u71 Z721 71),Z1716,(R u57 Z2493 57),Z3632⟩,⟨Z982,Z1889,Z2733,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3886,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1035,(R u70 Z1947 70),(R u120 Z2781 120)⟩,⟨⟨(R u1 Z379 1),Z3981,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),Z2154,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z607,Z4112,Z607,Z607⟩,(R u32 Z1537 32),Z2365,Z3415⟩,⟨(R u1 Z804 1),Z1768,Z2560,Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3919,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1074 6),(R u71 Z1993 71),Z2817⟩,⟨⟨Z448,Z4006,Z448,Z448⟩,Z1395,Z2200,Z3211⟩,⟨⟨(R u6 Z641 6),Z4133,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1599 32),(R u48 Z2390 48),Z3458⟩,⟨(R u90 Z876 90),Z1798,Z2636,Z3763⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3939,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1126 7),(R u120 Z2049 120),(R u120 Z2841 120)⟩,⟨⟨(R u91 Z503 91),Z4029,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1442,Z2258,Z3291⟩,⟨⟨Z686,Z4160,Z686,Z686⟩,(R u65 Z1679 65),(R Z2430 u112 112),Z3591⟩,⟨(R u91 Z933 91),(R Z1851 u116 116),(R u52 Z2667 52),Z3811⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3961,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u32 Z1168 32),(R u121 Z2102 121),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R Z553 u44 44),Z4080,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u32 Z1483 32),(R (R Z2301 u46 46) u61 61),Z3337⟩,⟨(R u71 Z729 71),Z1724,(R u57 Z2502 57),Z3645⟩,⟨Z998,(R Z1900 u69 69),(R Z2747 u125 125),Z3864⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458313 ok2458313)
