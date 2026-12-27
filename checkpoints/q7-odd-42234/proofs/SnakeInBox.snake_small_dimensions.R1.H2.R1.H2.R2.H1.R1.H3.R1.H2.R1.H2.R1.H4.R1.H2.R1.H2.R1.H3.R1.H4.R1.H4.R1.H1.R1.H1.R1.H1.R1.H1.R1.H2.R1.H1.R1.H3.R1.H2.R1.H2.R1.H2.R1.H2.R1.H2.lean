import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2458096 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 2040055) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 126458065109076) (lf 12013854883) (lf 12013854883)) (lf 35738222026781) (lf 16711885013)) (node (node (lf 385031) (lf 3277077) (lf 385031) (lf 385031)) (lf 6789194545579406164104) (lf 106115691389105) (lf 51683221241888)) (node (node (lf 7822230220957683957892) (lf 1089543) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12819226791) (lf 14027382921) (lf 135805189808295)) (node (node (lf 4093911069) (lf 12483436602) (lf 4093911069) (lf 4093911069)) (lf 34088618967062) (lf 13893198023) (lf 68726792429645))) (node (node (node (lf 1597603) (lf 68726725247036) (lf 1597603) (lf 1597603)) (node (lf 125905424130211) (lf 136355146301546) (lf 125905424130211) (lf 125905424130211)) (lf 95509714816837451367415836) (lf 122060556427466)) (node (node (lf 270353) (lf 3211559) (lf 270353) (lf 270353)) (lf 129204227498147) (lf 9445602263833815416992) (lf 15772459235)) (node (node (lf 48929945346057) (lf 14227767301) (lf 48929945346057) (lf 48929945346057)) (lf 12953460909) (lf 12175256455500821782594) (lf 128108608659625)) (node (node (lf 1302559) (lf 16912621692) (lf 1302559) (lf 1302559)) (lf 35737953542169) (lf 6107586627) (lf 16980484301))) (node (node (node (lf 1122439) (lf 141304224751809) (lf 1122439) (lf 1122439)) (lf 3154452519) (lf 139100905971869) (lf 8389369941)) (node (node (lf 5570256915) (lf 3342661) (lf 5570256915) (lf 5570256915)) (lf 7315267629) (lf 1613893) (lf 468429893160960036)) (node (node (lf 119307817394325) (lf 1187975) (lf 119307817394325) (lf 119307817394325)) (lf 12550824099) (lf 5167996997) (lf 16712016041)) (node (node (lf 12819095703) (lf 119858042454056) (lf 12819095703) (lf 12819095703)) (lf 136902151184553) (lf 119311307415701) (lf 16040943791))) (node (node (node (lf 630829) (lf 3227913) (lf 630829) (lf 630829)) (lf 26940786663461) (lf 516143) (lf 1135028616763637916)) (node (node (lf 46732801187861) (lf 3309923) (lf 46732801187861) (lf 46732801187861)) (lf 3288719399) (lf 8412670172895966150788) (lf 1892455)) (node (node (lf 120407194837147) (lf 15301927012) (lf 120407194837147) (lf 120407194837147)) (lf 103916265447573) (lf 14832738501) (lf 130307900137643)) (node (node (lf 864779649745649808) (lf 116560715481146) (lf 864779649745649808) (lf 864779649745649808)) (lf 105016045559963) (lf 135254830153926) (lf 17248886961)))) (node (node (node (node (lf 286739) (lf 141303956054201) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 125358956118106) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723570860085) (lf 1794139)) (node (node (lf 1302673) (lf 3277079) (lf 1302673) (lf 1302673)) (lf 8560118009301034123400) (lf 141300197728441) (lf 1859683)) (node (node (lf 2080579607) (lf 1089553) (lf 2080579607) (lf 2080579607)) (lf 1450033) (lf 15638077637) (lf 9076843046387410583718)) (node (node (lf 6241624093) (lf 14228267092) (lf 6241624093) (lf 6241624093)) (lf 1515577) (lf 16040714439) (lf 15906726117))) (node (node (node (lf 172037) (lf 140754468831452) (lf 172037) (lf 172037)) (lf 99517413531813) (lf 139101174472891) (lf 122060489179290)) (node (node (lf 1319057) (lf 3260715) (lf 1319057) (lf 1319057)) (lf 129205167055019) (lf 5570601027) (lf 15504007363)) (node (node (lf 3246879176145877778452) (lf 15301640197) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 434227) (lf 120410282221763) (lf 16712016103)) (node (node (lf 4228112411) (lf 105563317338136) (lf 4228112411) (lf 4228112411)) (lf 66524279119897) (lf 51132995625029) (lf 9298226494919463764140))) (node (node (node (lf 1122313) (lf 3162371) (lf 1122313) (lf 1122313)) (lf 6912598055) (lf 9298023808193998979228) (lf 68725718556749)) (node (node (lf 10403111059) (lf 3342663) (lf 10403111059) (lf 10403111059)) (lf 11879686315) (lf 11953868503918561476612) (lf 128108474425509)) (node (node (lf 7969822190145161576596) (lf 11275395112) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 33538661834789) (lf 6241787981) (lf 59930565173291)) (node (node (lf 1318945) (lf 136350717116456) (lf 1318945) (lf 1318945)) (lf 1116998273120764072) (lf 120960776315028) (lf 131407411994799))) (node (node (node (lf 1679505) (lf 3260685) (lf 1679505) (lf 1679505)) (lf 3837174995301750325284) (lf 105565935583406) (lf 778331)) (node (node (lf 99516071190675) (lf 3309933) (lf 99516071190675) (lf 99516071190675)) (lf 4228243499) (lf 15503777987) (lf 61029808136231)) (node (node (lf 102815008776339) (lf 15704580202) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163571348) (lf 1695823) (lf 129207851638955)) (node (node (lf 2617548835) (lf 128655343566906) (lf 2617548835) (lf 2617548835)) (lf 105015911276715) (lf 135254830006422) (lf 1153052362329948336)))) (node (node (node (node (lf 1204357) (lf 1121531562716496056) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 138553095848026) (lf 55528894275619) (lf 55528894275619)) (lf 35738221977629) (lf 423388948615282714)) (node (node (lf 1433735) (lf 3277083) (lf 1433735) (lf 1433735)) (lf 58827831894059) (lf 141300197695665) (lf 6778806307)) (node (node (lf 10671562903) (lf 11274616837) (lf 10671562903) (lf 10671562903)) (lf 11215908654132681342992) (lf 972891882010476680) (lf 66527500755045)) (node (node (lf 14832345243) (lf 15302008932) (lf 14832345243) (lf 14832345243)) (lf 8120639541) (lf 1513254010252525584) (lf 139104127639781))) (node (node (node (lf 1220741) (lf 1153060608667254972) (lf 1220741) (lf 1220741)) (lf 6641602578041397330052) (lf 139100906021037) (lf 8389369947)) (node (node (lf 1543675923) (lf 3309873) (lf 1543675923) (lf 1543675923)) (lf 1053944578930204834) (lf 5570650179) (lf 1876069)) (node (node (lf 88520954929301) (lf 15704342533) (lf 88520954929301) (lf 88520954929301)) (lf 483379) (lf 129206509461699) (lf 1908965)) (node (node (lf 6375858207) (lf 126454038577176) (lf 6375858207) (lf 6375858207)) (lf 66524279021593) (lf 51132995510293) (lf 61030076833839))) (node (node (node (lf 6198790635083801870468) (lf 3227907) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 127005338443943) (lf 4362592315) (lf 121510733455517)) (node (node (lf 1220629) (lf 3178833) (lf 1220629) (lf 1220629)) (lf 11879686309) (lf 15369543875) (lf 128108474179749)) (node (node (lf 1269787) (lf 12483354682) (lf 1269787) (lf 1269787)) (lf 2213861519564692815892) (lf 7315628109) (lf 495455339819909162)) (node (node (lf 2214830105) (lf 116560312827956) (lf 2214830105) (lf 2214830105)) (lf 33539064422427) (lf 14967054535) (lf 16040960177))) (node (node (node (lf 1417373) (lf 3211535) (lf 1417373) (lf 1417373)) (lf 97318121824421) (lf 1581121) (lf 6376087583)) (node (node (lf 117110136283283) (lf 3285391) (lf 117110136283283) (lf 117110136283283)) (lf 7449600047) (lf 127007486173379) (lf 495453140528185382)) (node (node (lf 837756402579759250) (lf 16912539772) (lf 837756402579759250) (lf 837756402579759250)) (lf 4228325415) (lf 7449731147) (lf 1062978719843958954)) (node (node (lf 2886000675) (lf 119859653066816) (lf 2886000675) (lf 2886000675)) (lf 855787295844221098) (lf 66526426865689) (lf 811059)))) (node (node (node (node (lf 1335431) (lf 68726792364093) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 138553766936676) (lf 55528894341157) (lf 55528894341157)) (lf 68723570810925) (lf 122610379350219)) (node (node (lf 1695919) (lf 3178789) (lf 1695919) (lf 1695919)) (lf 10994736881380318609451) (lf 9445602264933595545776) (lf 7181459523)) (node (node (lf 18143619768341) (lf 12482723845) (lf 18143619768341) (lf 18143619768341)) (lf 11879702697) (lf 1044953874766004360) (lf 1621353597059760168)) (node (node (lf 12684861589) (lf 15704662122) (lf 12684861589) (lf 12684861589)) (lf 3825541145) (lf 1712333) (lf 139104127639725))) (node (node (node (lf 73735) (lf 770110) (lf 73735) (lf 73735)) (lf 8412526040113757855876) (lf 139101174472885) (lf 51133398294557)) (node (node (lf 1812127763) (lf 3350935) (lf 1812127763) (lf 1812127763)) (lf 4094009387) (lf 15235326147) (lf 59930430971973)) (node (node (lf 119307817394327) (lf 16912449541) (lf 119307817394327) (lf 119307817394327)) (lf 3959840787) (lf 1053955576194228418) (lf 15638241449)) (node (node (lf 14966595743) (lf 98967321215016) (lf 14966595743) (lf 14966595743)) (lf 101716973658265) (lf 414377900465750036) (lf 7449927727))) (node (node (node (lf 237573) (lf 3326211) (lf 237573) (lf 237573)) (lf 1035920284480454790) (lf 4362592287) (lf 139103053717661)) (node (node (lf 46732801122323) (lf 3195219) (lf 46732801122323) (lf 46732801122323)) (lf 15906218149) (lf 14295867589) (lf 8707908163813707907236)) (node (node (lf 50031738707987) (lf 14228185172) (lf 50031738707987) (lf 50031738707987)) (lf 270245118056103956) (lf 15906480331) (lf 131407546245323)) (node (node (lf 106113677910173) (lf 128654940913716) (lf 106113677910173) (lf 106113677910173)) (lf 270248416591036442) (lf 16577667223) (lf 17248936113))) (node (node (node (lf 253969) (lf 3326223) (lf 253969) (lf 253969)) (lf 101716168335497) (lf 292768064666533920) (lf 6376104025)) (node (node (lf 117110136348821) (lf 3187075) (lf 117110136348821) (lf 117110136348821)) (lf 12819243183) (lf 14564253893) (lf 131407143526599)) (node (node (lf 2214830107) (lf 11275477032) (lf 2214830107) (lf 2214830107)) (lf 4228276247) (lf 14027448523) (lf 59930565189709)) (node (node (lf 11476967587) (lf 136352327729216) (lf 11476967587) (lf 11476967587)) (lf 855786745484361882) (lf 14564368537) (lf 2023603))))) (node (node (node (node (node (lf 286725) (lf 2023655) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 128657088397396) (lf 15235080355) (lf 15235080355)) (lf 68723839311931) (lf 14564368537)) (node (node (lf 385055) (lf 3162391) (lf 385055) (lf 385055)) (lf 8560118009301034123428) (lf 141300197744825) (lf 51683221176352)) (node (node (lf 7822230220957885309060) (lf 1106053) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 16040452263) (lf 15638143175) (lf 9076870068535266394310)) (node (node (lf 6241394717) (lf 12885426193) (lf 6241394717) (lf 6241394717)) (lf 30789681332246) (lf 14966972619) (lf 68726792429613))) (node (node (node (lf 873787397950718084) (lf 141304224653533) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413499043) (lf 138554169589866) (lf 99517413499043) (lf 99517413499043)) (lf 106115557187765) (lf 122060556427418)) (node (node (lf 401425) (lf 3227943) (lf 401425) (lf 401425)) (lf 129205167038635) (lf 1597507) (lf 15369789635)) (node (node (lf 48932092846103) (lf 14228168788) (lf 48932092846103) (lf 48932092846103)) (lf 12953460905) (lf 12175328513094859710530) (lf 16712016103)) (node (node (lf 4228128799) (lf 92369177608216) (lf 4228128799) (lf 4228128799)) (lf 66524816023605) (lf 6107586579) (lf 16980484269))) (node (node (node (lf 1237127) (lf 17249050817) (lf 1237127) (lf 1237127)) (lf 56628003282983) (lf 7084401006900703232156) (lf 6241820701)) (node (node (lf 3025491222364862709779) (lf 3162439) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 4094009381) (lf 46734412128323) (lf 486444291670442020)) (node (node (lf 119309428007061) (lf 10200743943) (lf 119309428007061) (lf 119309428007061)) (lf 12550824083) (lf 6241755211) (lf 1925227)) (node (node (lf 14966579351) (lf 125355600674856) (lf 14966579351) (lf 14966579351)) (lf 136902151184537) (lf 121510330671253) (lf 16040911055))) (node (node (node (lf 9887797121271134814212) (lf 3178765) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 26940786663433) (lf 516127) (lf 1135028616360984732)) (node (node (lf 83417800140907063963435012) (lf 3178857) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4228259887) (lf 1630279) (lf 57731273482279)) (node (node (lf 102814874558611) (lf 15435874311) (lf 102814874558611) (lf 102814874558611)) (lf 101716973625493) (lf 15906480325) (lf 131407411962059)) (node (node (lf 864779649745617040) (lf 119859250413626) (lf 864779649745617040) (lf 864779649745617040)) (lf 103916399648939) (lf 122060287819926) (lf 1153052362330144976)))) (node (node (node (node (lf 548883) (lf 1153058410315186392) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 126458467762266) (lf 1351717) (lf 1351717)) (lf 68723570860077) (lf 52233044189259)) (node (node (lf 1433745) (lf 3162395) (lf 1433745) (lf 1433745)) (lf 8560118009301034107016) (lf 106115557105825) (lf 6913040483)) (node (node (lf 10256524826167014998022) (lf 1187973) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 35737416622121) (lf 14027366537) (lf 9076870068535266164902)) (node (node (lf 10805813403) (lf 14630469649) (lf 10805813403) (lf 10805813403)) (lf 4362543157) (lf 16040845519) (lf 16980484331))) (node (node (node (lf 303109) (lf 140754468831420) (lf 303109) (lf 303109)) (lf 125905692598437) (lf 103916399665325) (lf 1810525)) (node (node (lf 1450129) (lf 3309867) (lf 1450129) (lf 1450129)) (lf 129205167022243) (lf 6644342851) (lf 15504007331)) (node (node (lf 3246879172297385738248) (lf 15301910628) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 3959857203) (lf 129206375243971) (lf 136904835915945)) (node (node (lf 6375596059) (lf 116558433779736) (lf 6375596059) (lf 6375596059)) (lf 35737953443865) (lf 51132995624981) (lf 1957999))) (node (node (node (lf 9739988966106397196292) (lf 3187075) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 88859811084653856798556166) (lf 1564735) (lf 68725718556701)) (node (node (lf 12013723795) (lf 3162443) (lf 12013723795) (lf 12013723795)) (lf 11611234469) (lf 11953940561512599404548) (lf 130307497681093)) (node (node (lf 7969822186296669536392) (lf 12080021511) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33538661834773) (lf 7315529805) (lf 61030076801067)) (node (node (lf 35736342749209) (lf 138549740404776) (lf 35736342749209) (lf 35736342749209)) (lf 1116998273120764056) (lf 118761551593620) (lf 1076488969238724782))) (node (node (node (lf 1286277) (lf 3293453) (lf 1286277) (lf 1286277)) (lf 3837174991453258285064) (lf 105565935583390) (lf 778319)) (node (node (lf 117108257235091) (lf 3342701) (lf 117108257235091) (lf 117108257235091)) (lf 7449468971) (lf 1695943) (lf 495453140528414790)) (node (node (lf 120407194820755) (lf 16643981319) (lf 120407194820755) (lf 120407194820755)) (lf 828761849185206420) (lf 6376005711) (lf 1071986469458690250)) (node (node (lf 2885984291) (lf 136351925076026) (lf 2885984291) (lf 2885984291)) (lf 105015911276699) (lf 1777753) (lf 1153052362061512880)))) (node (node (node (node (lf 1335429) (lf 9445854497302006923448) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 126459138850916) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311925) (lf 423388948615217178)) (node (node (lf 1695879) (lf 3178785) (lf 1695879) (lf 1695879)) (lf 58827831861283) (lf 141300197695649) (lf 7181492323)) (node (node (lf 10671546515) (lf 11275378728) (lf 10671546515) (lf 10671546515)) (lf 106114751783085) (lf 1044949476048404616) (lf 57731273498665)) (node (node (lf 10805813397) (lf 15435874321) (lf 10805813397) (lf 10805813397)) (lf 4362543145) (lf 14027448525) (lf 130307900350669))) (node (node (node (lf 1351813) (lf 7449862207) (lf 1351813) (lf 1351813)) (lf 8412490009117514285188) (lf 139100906021021) (lf 6241869853)) (node (node (lf 1812111379) (lf 3178813) (lf 1812111379) (lf 1812111379)) (lf 1417261) (lf 6644392003) (lf 59930162520133)) (node (node (lf 84122774184073) (lf 15704563818) (lf 84122774184073) (lf 84122774184073)) (lf 417827) (lf 129207314800843) (lf 15638241449)) (node (node (lf 10805829787) (lf 128653061865496) (lf 10805829787) (lf 10805829787)) (lf 106115288703145) (lf 414379549934633028) (lf 7449960527))) (node (node (node (lf 237585) (lf 3252619) (lf 237585) (lf 237585)) (lf 127005338427555) (lf 4362592303) (lf 139103053766861)) (node (node (lf 29138736029715) (lf 3211601) (lf 29138736029715) (lf 29138736029715)) (lf 12685025453) (lf 117111747289283) (lf 130307497435301)) (node (node (lf 32437539397651) (lf 12885426183) (lf 32437539397651) (lf 32437539397651)) (lf 270246767524986916) (lf 14027432139) (lf 486447590205374506)) (node (node (lf 4362346525) (lf 119858847760436) (lf 4362346525) (lf 4362346525)) (lf 34638576115739) (lf 16577716441) (lf 17248936169))) (node (node (node (lf 1679517) (lf 3244303) (lf 1679517) (lf 1679517)) (lf 101716168335525) (lf 35738356260897) (lf 14967070927)) (node (node (lf 99516339658901) (lf 3309935) (lf 99516339658901) (lf 99516339658901)) (lf 4058562945784431853606) (lf 15503777987) (lf 495452590436827174)) (node (node (lf 981871590655615122) (lf 10200743953) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228325399) (lf 6375989319) (lf 1071985919098699946)) (node (node (lf 6644129827) (lf 125357211287616) (lf 6644129827) (lf 6644129827)) (lf 855787295844221082) (lf 8120901657) (lf 679987)))) (node (node (node (node (lf 1597575) (lf 8389492828) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 128658296356966) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723570810909) (lf 122610379350171)) (node (node (lf 927837191354318982) (lf 3195173) (lf 927837191354318982) (lf 927837191354318982)) (lf 102816082665643) (lf 9445602264933595545760) (lf 7181459491)) (node (node (lf 18143619768329) (lf 12483338298) (lf 18143619768329) (lf 18143619768329)) (lf 12953460911) (lf 1663051) (lf 15638257893)) (node (node (lf 14832345237) (lf 16643981329) (lf 14832345237) (lf 14832345237)) (lf 8120639529) (lf 6107603027) (lf 16980484325))) (node (node (node (lf 188423) (lf 7382745150) (lf 188423) (lf 188423)) (lf 1368103) (lf 139101174472877) (lf 68725718605901)) (node (node (lf 3422740499) (lf 3178821) (lf 3422740499) (lf 3422740499)) (lf 7315234859) (lf 13624729795) (lf 59930162274341)) (node (node (lf 101715094462601) (lf 16912523388) (lf 101715094462601) (lf 101715094462601)) (lf 12550840499) (lf 1053962173398221003) (lf 2040041)) (node (node (lf 10671579287) (lf 102265856147496) (lf 10671579287) (lf 10671579287)) (lf 136901614280873) (lf 414379549934518292) (lf 13503516619794991923246))) (node (node (node (lf 368645) (lf 3350935) (lf 368645) (lf 368645)) (lf 1035923583082487942) (lf 516155) (lf 1135028616763703500)) (node (node (lf 29139004497941) (lf 3277139) (lf 29139004497941) (lf 29139004497941)) (lf 15906349229) (lf 15369609413) (lf 1044961022799544484)) (node (node (lf 10404224882845128286226) (lf 14630469639) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 270246767524872212) (lf 14027432133) (lf 131407546245291)) (node (node (lf 106113677910169) (lf 136351522422836) (lf 106113677910169) (lf 106113677910169)) (lf 279255615845777434) (lf 16577716423) (lf 17248919785))) (node (node (node (lf 385041) (lf 3178773) (lf 385041) (lf 385041)) (lf 97318121808009) (lf 292768064398032928) (lf 6376103969)) (node (node (lf 6641530511650192507012) (lf 3219847) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11745452199) (lf 15637995717) (lf 131407143526567)) (node (node (lf 1946378261) (lf 12080021521) (lf 1946378261) (lf 1946378261)) (lf 3422871575) (lf 14027448519) (lf 59930565189677)) (node (node (lf 12013838499) (lf 138551351017536) (lf 12013838499) (lf 12013838499)) (lf 1548349) (lf 2040025) (lf 1859763))))) (node (node (node (node (node (lf 155655) (lf 2039929) (lf 155655) (lf 155655)) (node (lf 12013887651) (lf 136353669906516) (lf 12013887651) (lf 12013887651)) (lf 33539064504365) (lf 136903762026649)) (node (node (lf 647199) (lf 3211543) (lf 647199) (lf 647199)) (lf 8560081976655523119240) (lf 141300197744817) (lf 51682952740896)) (node (node (lf 1237015) (lf 139269) (lf 1237015) (lf 1237015)) (lf 16040583343) (lf 15637995657) (lf 9076870068535266394278)) (node (node (lf 4093878293) (lf 12886089792) (lf 4093878293) (lf 4093878293)) (lf 34088618868758) (lf 16040714443) (lf 13429720636300764741676))) (node (node (node (lf 1089541) (lf 141304224653501) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 138555109113976) (lf 125905692565667) (lf 125905692565667)) (lf 106115557187757) (lf 999920078253801626)) (node (node (lf 663569) (lf 3162411) (lf 663569) (lf 663569)) (lf 102816082649251) (lf 4765294659) (lf 15369789603)) (node (node (lf 18143619751945) (lf 14630469637) (lf 18143619751945) (lf 18143619751945)) (lf 7084346957107568115856) (lf 120410416455883) (lf 1908967)) (node (node (lf 6375612447) (lf 98966247473176) (lf 6375612447) (lf 6375612447)) (lf 31339638497305) (lf 12470404363979179180050) (lf 139104127590605))) (node (node (node (lf 1368199) (lf 17249018049) (lf 1368199) (lf 1368199)) (lf 6912548903) (lf 9298023808194401632412) (lf 8389369933)) (node (node (lf 10134659219) (lf 3211591) (lf 10134659219) (lf 10134659219)) (lf 7315234853) (lf 55531042021443) (lf 486445941139210276)) (node (node (lf 6789122479188201341064) (lf 10201653272) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 837768498751226002) (lf 7315497035) (lf 61030211084363)) (node (node (lf 14966841503) (lf 126455112319016) (lf 14966841503) (lf 14966841503)) (lf 136901614182553) (lf 120960776315076) (lf 16040911023))) (node (node (node (lf 1286289) (lf 3195149) (lf 1286289) (lf 1286289)) (lf 26940786647049) (lf 106115691405487) (lf 1826911)) (node (node (lf 83418980732527781374738436) (lf 3178861) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7449485359) (lf 1468216364241534982) (lf 61029942616103)) (node (node (lf 120407060603027) (lf 15436144742) (lf 120407060603027) (lf 120407060603027)) (lf 103915996881045) (lf 15906611405) (lf 131407411962027)) (node (node (lf 864779649611399312) (lf 125356808634426) (lf 864779649611399312) (lf 864779649611399312)) (lf 103916399648923) (lf 135254830153878) (lf 1153052362330144944)))) (node (node (node (node (lf 548899) (lf 1153058410315186360) (lf 548899) (lf 548899)) (node (lf 29139809902627) (lf 128657491050586) (lf 29139809902627) (lf 29139809902627)) (lf 68723570860061) (lf 51133398278171)) (node (node (lf 1695889) (lf 3195163) (lf 1695889) (lf 1695889)) (lf 1400875) (lf 141300197728433) (lf 7181475939)) (node (node (lf 87421443301523) (lf 10200743941) (lf 87421443301523) (lf 87421443301523)) (lf 35737416605737) (lf 15638143173) (lf 9076870067985174806694)) (node (node (lf 10537361557) (lf 14630920282) (lf 10537361557) (lf 10537361557)) (lf 3825639465) (lf 8781650092566125297862) (lf 15906726093))) (node (node (node (lf 565253) (lf 140754468700348) (lf 565253) (lf 565253)) (lf 125906229469349) (lf 103916399665309) (lf 6241869909)) (node (node (lf 1712273) (lf 3178801) (lf 1712273) (lf 1712273)) (lf 837765199746654370) (lf 5033746499) (lf 15772442819)) (node (node (lf 3246879176145877778440) (lf 15435874309) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 3557187619) (lf 129207314784459) (lf 15638257833)) (node (node (lf 4228112407) (lf 119856968712216) (lf 4228112407) (lf 4228112407)) (lf 66524816023593) (lf 46734814781461) (lf 7449960551))) (node (node (node (lf 9740061023700435124228) (lf 3195139) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 96218610196643) (lf 4362592315) (lf 121510733455565)) (node (node (lf 12013756563) (lf 3195211) (lf 12013756563) (lf 12013756563)) (lf 12684992683) (lf 13758931139) (lf 125909316706469)) (node (node (lf 7969822190145161576584) (lf 12080701492) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 29140480991253) (lf 6241755205) (lf 495455339820105802)) (node (node (lf 2214846489) (lf 102266661453876) (lf 2214846489) (lf 2214846489)) (lf 1116998273120665752) (lf 120960574849172) (lf 17248936173))) (node (node (node (lf 1417349) (lf 3326221) (lf 1417349) (lf 1417349)) (lf 3837174995301750325256) (lf 105565935485086) (lf 778271)) (node (node (lf 99516339626131) (lf 3162479) (lf 99516339626131) (lf 99516339626131)) (lf 4228243495) (lf 15503843527) (lf 495453140528414758)) (node (node (lf 120409073901723) (lf 16644104312) (lf 120409073901723) (lf 120409073901723)) (lf 846776247694688404) (lf 7449747535) (lf 1071986469458690218)) (node (node (lf 3422855203) (lf 138550948364346) (lf 3422855203) (lf 3422855203)) (lf 105015911211163) (lf 8120901717) (lf 1153051262549885104)))) (node (node (node (node (lf 1597573) (lf 1153058409375531192) (lf 1597573) (lf 1597573)) (node (lf 55528357437477) (lf 128658162139236) (lf 55528357437477) (lf 55528357437477)) (lf 68723839311917) (lf 414381199000682522)) (node (node (lf 1433759) (lf 3211553) (lf 1433759) (lf 1433759)) (lf 10994520702001000833058) (lf 141300197630113) (lf 6913024067)) (node (node (lf 711652314142883974) (lf 12080021509) (lf 711652314142883974) (lf 711652314142883974)) (lf 11879702701) (lf 1044953874094915720) (lf 66527500754985)) (node (node (lf 12684894365) (lf 15436226662) (lf 12684894365) (lf 12684894365)) (lf 4362543129) (lf 14027448525) (lf 130307900350637))) (node (node (node (lf 1613957) (lf 901214) (lf 1613957) (lf 1613957)) (lf 8412526037914533249156) (lf 106115557138605) (lf 51133398294605)) (node (node (lf 3422724115) (lf 3195197) (lf 3422724115) (lf 3422724115)) (lf 3288703019) (lf 13356277955) (lf 59930162520101)) (node (node (lf 101715094462613) (lf 16643981317) (lf 101715094462613) (lf 101715094462613)) (lf 417811) (lf 129207314768067) (lf 16712016101)) (node (node (lf 10805829783) (lf 136349643374616) (lf 10805829783) (lf 10805829783)) (lf 106115288703129) (lf 414379549934632980) (lf 7449960495))) (node (node (node (lf 368657) (lf 3260675) (lf 368657) (lf 368657)) (lf 783718705347707014) (lf 532543) (lf 139103053766813)) (node (node (lf 46730922074131) (lf 3342673) (lf 46730922074131) (lf 46730922074131)) (lf 15906250925) (lf 125907840311491) (lf 1062977070778040516)) (node (node (lf 50031738724379) (lf 12886007872) (lf 50031738724379) (lf 50031738724379)) (lf 270246767524986900) (lf 13758980293) (lf 495454789460115498)) (node (node (lf 4362346521) (lf 125356405981236) (lf 4362346521) (lf 4362346521)) (lf 279256166205636650) (lf 14967054487) (lf 16040927409))) (node (node (node (lf 1679533) (lf 3260687) (lf 1679533) (lf 1679533)) (lf 92919941079177) (lf 35738221944865) (lf 14967070879)) (node (node (lf 117108525703317) (lf 3342703) (lf 117108525703317) (lf 117108525703317)) (lf 11879702699) (lf 15503843527) (lf 128108608643271)) (node (node (lf 981886983818403986) (lf 10201735192) (lf 981886983818403986) (lf 981886983818403986)) (lf 3825524759) (lf 7449731143) (lf 1941613)) (node (node (lf 3615787041520735256611) (lf 126456722931776) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 855787295844155546) (lf 1777877) (lf 6577340466)))) (node (node (node (node (lf 1335443) (lf 8389492796) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 136354877866086) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 95507501207548606221221916) (lf 121510733373595)) (node (node (lf 1187857) (lf 3227941) (lf 1187857) (lf 1187857)) (lf 129204361732267) (lf 9445602264933595480224) (lf 106993846205060452603936802)) (node (node (lf 31338296188951) (lf 12885426181) (lf 31338296188951) (lf 31338296188951)) (lf 106114751766697) (lf 58829979623499) (lf 136904835916005)) (node (node (lf 14832607389) (lf 16644186232) (lf 14832607389) (lf 14832607389)) (lf 8120639513) (lf 5704933443) (lf 15906676941))) (node (node (node (lf 319495) (lf 7382745150) (lf 319495) (lf 319495)) (lf 2751782947) (lf 139101174472861) (lf 68725718605853)) (node (node (lf 5570224147) (lf 3195205) (lf 5570224147) (lf 5570224147)) (lf 3288703013) (lf 15235342531) (lf 486445941139456068)) (node (node (lf 119309428007063) (lf 1187847) (lf 119309428007063) (lf 119309428007063)) (lf 12148170915) (lf 1679437) (lf 16712016041)) (node (node (lf 12819095707) (lf 105564391079976) (lf 12819095707) (lf 12819095707)) (lf 136901614280857) (lf 121510599237829) (lf 16040943847))) (node (node (node (lf 368669) (lf 3178761) (lf 368669) (lf 368669)) (lf 1035923583015338118) (lf 4228341807) (lf 995415378645057692)) (node (node (lf 46731190542357) (lf 3342675) (lf 46731190542357) (lf 46731190542357)) (lf 8707709976289488486564) (lf 15369674949) (lf 1062975421309026468)) (node (node (lf 10404368998033204142098) (lf 14630838362) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101716973740197) (lf 14832771277) (lf 130307900334283)) (node (node (lf 106113677893785) (lf 138550545711156) (lf 106113677893785) (lf 106113677893785)) (lf 105016045559987) (lf 14966907031) (lf 15906709681))) (node (node (node (lf 647185) (lf 3195157) (lf 647185) (lf 647185)) (lf 101716168319113) (lf 292766964886405152) (lf 6376071201)) (node (node (lf 7822122132367603810436) (lf 57349) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819226795) (lf 13356277897) (lf 135805726941351)) (node (node (lf 4093878299) (lf 12080783412) (lf 4093878299) (lf 4093878299)) (lf 4228177943) (lf 14966989007) (lf 68726792478797)) (node (node (lf 15235063971) (lf 119860995244116) (lf 15235063971) (lf 15235063971)) (lf 35738222026805) (lf 1777817) (lf 16510632114))))) (node (node (node (node (node (lf 286727) (lf 141303956185273) (lf 286727) (lf 286727)) (node (lf 15235113123) (lf 138552693194836) (lf 15235113123) (lf 15235113123)) (lf 33539064504349) (lf 16711884953)) (node (node (lf 9961593105864873607174) (lf 3227927) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8560118005452542083208) (lf 141300197744801) (lf 50583441113120)) (node (node (lf 1677910035) (lf 1187845) (lf 1677910035) (lf 1677910035)) (lf 8781505959783715651750) (lf 14564335813) (lf 8781695141208057757862)) (node (node (lf 6241361941) (lf 14227767313) (lf 6241361941) (lf 6241361941)) (lf 34088216215574) (lf 14966972615) (lf 13429788191944845393964))) (node (node (node (lf 73733) (lf 141304224522429) (lf 73733) (lf 73733)) (lf 125906229436579) (lf 106115557187741) (lf 120960977551514)) (node (node (lf 1187977) (lf 3195179) (lf 1187977) (lf 1187977)) (lf 129204361715875) (lf 5033730115) (lf 15772475619)) (node (node (lf 2066179465188917542920) (lf 14630821978) (lf 2066179465188917542920) (lf 2066179465188917542920)) (lf 1466419) (lf 129206509478091) (lf 15638257833)) (node (node (lf 2080595991) (lf 102264782405656) (lf 2080595991) (lf 2080595991)) (lf 66524279119913) (lf 1744981) (lf 139104127590573))) (node (node (node (lf 1630343) (lf 141304157634752) (lf 1630343) (lf 1630343)) (lf 6912532515) (lf 9298010295745849426076) (lf 8389369885)) (node (node (lf 10403094675) (lf 3227975) (lf 10403094675) (lf 10403094675)) (lf 7315365933) (lf 55531042086981) (lf 128108474425541)) (node (node (lf 7969714099905612644488) (lf 11274616839) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1482805) (lf 5436448837) (lf 59930565173323)) (node (node (lf 8191210140627843104918) (lf 128654135607336) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 864792845361676440) (lf 990910679573102740) (lf 131407411994831))) (node (node (node (lf 1417361) (lf 3244301) (lf 1417361) (lf 1417361)) (lf 2066251531580122365960) (lf 106115691405471) (lf 6376087631)) (node (node (lf 86321931657363) (lf 3195245) (lf 86321931657363) (lf 86321931657363)) (lf 3154468903) (lf 1630403) (lf 61029808365607)) (node (node (lf 120409073885339) (lf 15704342535) (lf 120409073885339) (lf 120409073885339)) (lf 846777897163571364) (lf 8707854109071898132676) (lf 131407411765419)) (node (node (lf 1335331) (lf 126456320278586) (lf 1335331) (lf 1335331)) (lf 103916399583387) (lf 135254427353238) (lf 1071986469257216176)))) (node (node (node (node (lf 9518817198302440767492) (lf 1153058410315055288) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528088969251) (lf 136354072559706) (lf 55528088969251) (lf 55528088969251)) (lf 35738221977645) (lf 423388948615282762)) (node (node (lf 1302663) (lf 3244315) (lf 1302663) (lf 1302663)) (lf 58827831877675) (lf 141300197728417) (lf 6778806339)) (node (node (lf 10268893331) (lf 10201636888) (lf 10268893331) (lf 10268893331)) (lf 11215841098488869093392) (lf 1044953874766020804) (lf 1908841)) (node (node (lf 12684861595) (lf 15301640209) (lf 12684861595) (lf 12684861595)) (lf 3825639449) (lf 1712209) (lf 15906726061))) (node (node (node (lf 1122437) (lf 139104060407996) (lf 1122437) (lf 1122437)) (lf 125906229502117) (lf 139100906021045) (lf 6241869901)) (node (node (lf 1204243) (lf 3211569) (lf 1204243) (lf 1204243)) (lf 1053937981860438178) (lf 5570617411) (lf 15772442787)) (node (node (lf 3246879176145877762056) (lf 15436128358) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 3557187603) (lf 120410416439491) (lf 16712016101)) (node (node (lf 6375596055) (lf 125354526933016) (lf 6375596055) (lf 6375596055)) (lf 66524816023577) (lf 51133264076821) (lf 61030076833871))) (node (node (node (lf 11342651529) (lf 3219847) (lf 11342651529) (lf 11342651529)) (lf 127004935774371) (lf 35738356244527) (lf 139103053766869)) (node (node (lf 801725406134829203) (lf 3342667) (lf 801725406134829203) (lf 801725406134829203)) (lf 15906218155) (lf 14295802051) (lf 130307766132933)) (node (node (lf 7969822190145161560200) (lf 12482723847) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33538661720085) (lf 7315497029) (lf 495455339820105770)) (node (node (lf 4362346527) (lf 105565196386356) (lf 4362346527) (lf 4362346527)) (lf 1531963) (lf 990910679573102740) (lf 16040960209))) (node (node (node (lf 1679493) (lf 3162383) (lf 1679493) (lf 1679493)) (lf 3837174995301750308872) (lf 105015844126878) (lf 6376087631)) (node (node (lf 117108525670547) (lf 3211631) (lf 117108525670547) (lf 117108525670547)) (lf 7449468967) (lf 1892551) (lf 468430992672604198)) (node (node (lf 120409073868947) (lf 16912449543) (lf 120409073868947) (lf 120409073868947)) (lf 846777897163456660) (lf 6375989323) (lf 1071986469458493610)) (node (node (lf 6644080675) (lf 116561118134336) (lf 6644080675) (lf 6644080675)) (lf 102816351084699) (lf 5973385241) (lf 811091)))) (node (node (node (node (lf 1204359) (lf 2072701) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 136354743648356) (lf 55528894308389) (lf 55528894308389)) (lf 68723839311901) (lf 423388398255423514)) (node (node (lf 1695903) (lf 3277089) (lf 1695903) (lf 1695903)) (lf 10994736874783114616866) (lf 7121298999747529801888) (lf 6913024035)) (node (node (lf 1253401) (lf 12080685108) (lf 1253401) (lf 1253401)) (lf 106114751783081) (lf 1044953874766020744) (lf 66527500738601)) (node (node (lf 14832378013) (lf 15704342545) (lf 14832378013) (lf 14832378013)) (lf 8120705081) (lf 1712335) (lf 139104127639757))) (node (node (node (lf 1105927) (lf 901182) (lf 1105927) (lf 1105927)) (lf 8412526040113556504708) (lf 106115557138589) (lf 68725718605909)) (node (node (lf 5570207763) (lf 3277117) (lf 5570207763) (lf 5570207763)) (lf 3020251173) (lf 13624713411) (lf 55531981545509)) (node (node (lf 88520954929289) (lf 16644087928) (lf 88520954929289) (lf 88520954929289)) (lf 3959840803) (lf 981897982156300482) (lf 136904835899561)) (node (node (lf 12819112095) (lf 138548666662936) (lf 12819112095) (lf 12819112095)) (lf 136902151184565) (lf 396363501956268052) (lf 7449927759))) (node (node (node (lf 630801) (lf 3285391) (lf 630801) (lf 630801)) (lf 8486285992611741450374) (lf 4362592303) (lf 139103053717709)) (node (node (lf 46731190509587) (lf 3162451) (lf 46731190509587) (lf 46731190509587)) (lf 12684992677) (lf 125908377182403) (lf 1062977070778040484)) (node (node (lf 50031738740763) (lf 14227767303) (lf 50031738740763) (lf 50031738740763)) (lf 252230719546621972) (lf 14832738507) (lf 131407546245347)) (node (node (lf 87045020344130017658339344) (lf 126455917625396) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 279256166205636634) (lf 16577667271) (lf 17248936145))) (node (node (node (lf 918828892453732484) (lf 3293455) (lf 918828892453732484) (lf 918828892453732484)) (lf 101716705222823) (lf 292768064666533936) (lf 122610177917086)) (node (node (lf 117110136316053) (lf 3252619) (lf 117110136316053) (lf 117110136316053)) (lf 11879702695) (lf 14027382981) (lf 131407277777063)) (node (node (lf 1286173) (lf 11274616849) (lf 1286173) (lf 1286173)) (lf 4228276263) (lf 7449862223) (lf 68726792478821)) (node (node (lf 11208532131) (lf 128655746220096) (lf 11208532131) (lf 11208532131)) (lf 846779546229620890) (lf 16711885013) (lf 2023651)))) (node (node (node (node (lf 1597587) (lf 8389361724) (lf 1597587) (lf 1597587)) (node (lf 99517145063587) (lf 138553901154406) (lf 99517145063587) (lf 99517145063587)) (lf 95509714830349899919622172) (lf 122610245001371)) (node (node (lf 139273) (lf 3309861) (lf 139273) (lf 139273)) (lf 102815948431523) (lf 9445602264933327044768) (lf 15504023779)) (node (node (lf 48930482233367) (lf 12885991488) (lf 48930482233367) (lf 48930482233367)) (lf 11879686313) (lf 58829979607107) (lf 15638257893)) (node (node (lf 8117414157133615939732) (lf 16912449553) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953542185) (lf 5704933395) (lf 15906676909))) (node (node (node (lf 581639) (lf 17249050873) (lf 581639) (lf 581639)) (lf 56627600613411) (lf 139100905971885) (lf 6241820749)) (node (node (lf 3422773267) (lf 3227973) (lf 3422773267) (lf 3422773267)) (lf 4094042157) (lf 1017924579749298371) (lf 486445941139456036)) (node (node (lf 88520954912905) (lf 1105937) (lf 88520954912905) (lf 88520954912905)) (lf 12148170899) (lf 5436448843) (lf 1908905)) (node (node (lf 14966579355) (lf 116559507521576) (lf 14966579355) (lf 14966579355)) (lf 106115288604825) (lf 121510599237781) (lf 16040943823))) (node (node (node (lf 630813) (lf 3211529) (lf 630813) (lf 630813)) (lf 1384489) (lf 4228341791) (lf 1135028616763703452)) (node (node (lf 46732801155093) (lf 3318163) (lf 46732801155093) (lf 46732801155093)) (lf 1433647) (lf 125908377247941) (lf 1062977070777794724)) (node (node (lf 102815008792731) (lf 15301640199) (lf 102815008792731) (lf 102815008792731)) (lf 103916265447589) (lf 15906513101) (lf 130307900334251)) (node (node (lf 725166411895472272) (lf 105565599039546) (lf 725166411895472272) (lf 725166411895472272)) (lf 105016045559979) (lf 16577519767) (lf 17248919761))) (node (node (node (lf 253959) (lf 3227925) (lf 253959) (lf 253959)) (lf 128105521160357) (lf 141300197744829) (lf 51683221241936)) (node (node (lf 7822230218758660702340) (lf 1105925) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16040452267) (lf 14564335815) (lf 131407143297191)) (node (node (lf 6241361947) (lf 12482723857) (lf 6241361947) (lf 6241361947)) (lf 34088618967078) (lf 16040730831) (lf 68726792478765)) (node (node (lf 11476983971) (lf 125358553464916) (lf 11476983971) (lf 11476983971)) (lf 35738222026797) (lf 16711884953) (lf 16712130791))))))
set_option maxRecDepth 524288 in
private def p2458096 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2484595c5f50bc92ca65618935024621e61ce8029004e0754097485b810e216c43c4b2788120f5a586c7fb0ed92b0e2fd8b0d1586211448e4ac388aa17ec082880115852c2e0b783f88247048c5854b138f3a01da56ac4391059204e3c487e682472b5448e85eb020a048c422881316252c963a0881095ab041422a8ad49647137436a4b218f421fb258fc7a116292c7634586ea95ff1a2c3774afd8f7220da57dc69f15d713bc38148a98e1e1c4445443758602026a1b9c723101500060008029004e2bec48e837506e60df457f8aeb15f92c6e33586850adb15b441a4b178f6e20d2575c029004e04bc2f58801101600ac013870f0e822baa580c3b7101d2bfe0148027108a2bf649a85f3025d2be61a885e486eb00040828029004e2bf457c8375025e204e58585eb10022c045458813125a0f0457f4af995fa000458b8af907120e641ce8911126a2c664008ab6962f2bf42f5812316262c2a58ac7a300ed2c4e01580271002203c40583c10e1e2baa57ec00115fa00b40148af907320e3c1ce8911122a24d4420893916262a944904b1390022c462fb811e961f20045404afd820a2bf257dc10515f6115457e4b0d90022c22585c5f312692c2639d880a960f13bc49646f38f5a1bca582c4d90b892c065458b00911723e44454b0387f611e2580c92d0e822bfe122891095fb17cc49a8ad5900217bc56a4afb872a000457cc029004e04ba57bc1c508d92bd641c8577106d2bce043815d10e2223647d888c95e3112c41c4aef84ce2442576c42f07e52bae135891095d31ce436b4ae789be01da572c403103d2b8e33985330c512b8626985c495bf1e9c03b4add89ce179a552c6410b750de63db811d8cd620d2000c11d00010d463328834823b047422a8379005600a41a88aa4920b195c4144351923a112c0a8845b14762462000c001126a0d4408e890495b717dc4084ad98bee203a56bc7b910792ac654085f70b0e179a482c80115a22454558891103aa24741db89050e1e2a4256ac92115822a02569c5fb10152b460158029159f0ca41ab4acd87822b2e3a08aa2823f1d04429400186a2047c08e81a7020a0002564c66910712b1633285e4800300044888ac5100624b4563c71512092b160008911120a1c3c38a8717125a24a434f84ef156b2aec38149058056009c13547af8cea17a2000c05900021ebc401892d06fe0cc40ad888d109e21c4372c90511fa20e441b85770dc91ebe016802906fe0c9c3f887f306520cc448a89190f5e24b40ea891d0766108c55a88ff004a0d9c1b4821f01e2008c2798a928f5f075448e83b308461ebc494822d06cd1ebe38887ae95871794560c66510712afe19184a0957b1c1455dc7ab106d2ae629a8628956f1d0440646e58f72021a1a8c351020a0df43724ab386460a22372cab310061b944964ab58b6e2482559c70f04761b9449684ef0e161eac2f4866510792a3e21d807686a32a3c08f811d034e04141bd837d06a12ac63a081d5123a2abe1e08aa390022a462fd881090a70eec408435183aa0d42333c69307a31eb43754351923a244411d802b00520d4448c83d1152224b4451892906ae24541d9842310a50d4648e8911047600ac01483510cce2a4449683d506ae0fec48a83b3114622a6429892891471a2c3d7485391fe009411683670ff60cfc19e86db09a2008a333c91107a308ec5514351923a244411d805b120a000c47e82e707a20d4448a83b30cce021c4388873109e214c45388a3052e092c34987af125208b439c885786460a0a3d7c02d00561b02333c2e70476016c02c800300022a44496866702ba224442b88a90f5e0a5a556c631103d2a8e548892d005a00ac39c89290d161b0254dc8f711452a3e551823b153624d40828245151d2a6e38a8a9b12592aae1958aa9805600a41ab4aa789de2a4a552c35712292a8e082811f04760914548892c95431e444154a91900600b4015802909de2a4c49085b70fde1b0454846e58dca20da54fc60110152a761db884510192a6e38788030e2e24a434f8a9989de1c2254bc873152b23dc46347af8f5e20da549c5f50bcd2a46494869f0e3e1c221a8c02b00520d42547ca8b1259199e3338838951b10e42504a8b900613bc2fd85e695130cac2048352950f0ca41c68356950b1a2c35f4a83886a01da535c55714d52a062fb85e494ff1b6c36b85630f3e01da53ac58914e929f63e1809a94f71ef43b94a798ffe1ff253bc68d0eee1d3253ac305013529ce355802294e3059c0b7816d14e2008c14f82a500ee149404d4a7182ce05b4294852f00ee0a6c04d4a6f8a6a0aac0114a6d8d1a1d52535c559105129a61f2862294cf091c1248a339466003a532c0d106ad298e0ce83f294c30fcc0e2862294bf05bc3114a5d88ce0fca52dc24506fd296635387fc94af21340074a41801e08645204a558ca601da529c4330f2d29461a083430045293e3b6877305b6156403b4a4d90e2292e031884f10c92926424800e948f1ab429a8770948b1ab435780229487003c520c063109223e44314a3d947a21ba51fc8cb147b23e446847978f321e5c03b4a3b8676108c1f94a3988b620da51bc413103928d627785e09467021c42688fb10e128c64388086945f12e425b876a945b03c42e54a2b89ba1712514c391072e273a513c031018e06340b8808900ed) (q (ReplayFast.packedGroup 6 0x2bc41f94bfd968e2fe25fdc999106a1eac3d689950e4a2fe605680ab0fd6208c3f34bf7815a02ac41f87230fd52fd641f8bf38e762fc64008ad297df2d1c3b54bed8eea1af25f5c4ef0e5217ec28b4be981be0d5a5f3c68b17712f963c587ca97c717c45c04be188a220e25efc06900ca198a5eec067121607ec1184bdb8dde2f66122897897af12f425c851294e7250448586a914e52f560ea868097a70fec40f4bd18e1e14625e7c7ab0fcd2f363d586ea9797193c3104bc987f620ba5e3c1cd0d092f16228883697872b0c4c24bc18a7218825dfc5390c512ef62288ac8977702ac053870f0e2e0a2c4bc4bb9848a1bb25d4c45506fd2e3619883809663112c22d849d08522602431c37f04c211da425c51f0c2d09962fe89990bea262413289a110931ddc410c641103509965c68979042e085410785fb104217d44c48975133a1c5c4be89990bd60234034806512160994068836101fa007c05780c70a722eb449e8907013a2ea4262800f1092212c43180630c8607442da859b131a2cc43144ba98d1a1af45d48775176318ac4174265933217ec4ce8b8d12f21c5c10b8215041e20842fa8989175a25d44be86b10bd601a44858bb1098213845d484a30c562e441328bb8976317ec5c68979042e20842fa897d17622ee421c83cc977320b442183cc976317ac5c68979042e25f42fd899d0e2e20844cc8989175a25d4107821504161a340468089128201a4032862b0cba2ec45d486190a7212ec2628b9104ca0db43fc8b6b0bd12ede3ba882e976325d41c4897917622edc1b64bb19282242c3fd833d067e008c25f84e309e626545d5c2450ddd20865c68979042e25f41058999176226843bb85f50bfa26245d583fb0c8220825d8cbb10bfa25d25d9c59d0b3e290a5d8cb8d12f217ec4ce821712fa082c4cc83b117622ecc5dbc3fb087210bc4c28981176b0754226847897672664045894106ce0dbc3fc87fb067a16fc4168255105e1f343ed88430e0a26145cd899484cb0fec21c826513092ec608b8717042e25f41078215041617ac4c48bab07f610e44c28bad04ca250448580d117220dac2518baf867a0cfc0114bad8d1a1de426386bc84cb0ec40ea847d04ca04ba5d5c06512160d9c1b7833f01f92ea634686bd0b7616cc3bc859d17212e9e3bb881c972324f4483809d01aa03745214b8d971a265410580ab014e1c9c142823b05162e4408287270d6201a448588030bea13bc5d285e909c2199425c88350f561c0a5c8c389070a0e0c22a83291721213647d884c974b02b4053872d09de144a52bc4551309213e42784c514ad2936526808696fb2df43a94ba385860af423e4ba186520e025c6c20b13321a345c687ad0156029c376823b173f1cfc1424b9d8eaa1d3c2a2852097371eb45834b9981b60d525c6c71117192e5e3d68998972b1eb43764b9387fa11e25c8c97d076626125c7c93d120e0274083810914cd2e362fd899c97170e8c19583fd06a52e261f88980970f18b42d94b8590c6018a5c1c44b106d2dfe332866916fd2e0606f85b496ff18844c64b7d85d60a525bdc32f1493212c5244b798826207a5bbc0df06a92dd641b88390aee19b45b9c0870f7621dc46f88f2851f0a3c14986110c1e05540ac851f0a3a290a465c8f911952dc625b855509c124164218b6f151e1e844824b6f905a20ac32c8b1e96db1a2c3468a1d0f7a28825b5c0cb02292a3e21e8a8e96d3157c2ad86d496cf1f14129870496cb29ac29b4b3b89ea2cea5b1c80316c3008427987030e121f1412a4b5f8ac213825acc06700d202b43d487ec96ab2d543d287a716b12d7634f86da96b72d543d187a116b3295403b8b57887a20b25aac829105610ec52a4b538bca13fc2f44b51836a070424e4a558caa29525a7c43906d12d362768702969717e42f34b498cca2d1a53ec7c514f92d1e3d58834968b135c0114b15832e159458a4b43864612625a0c4d10db52cfe1268286967b07dc1b34b3b8f861c0a59cc04f02992cde11d870c966b24c43bb892896670b9423d4b318cca1a02596c2d700ed2ca63d58b0788aa20da577c60710212b1e3328ac388aa20e202dc05b12592a963fb88b5845a2ba243cc8fb116915b635087fc80030004561893507522b42091c22d0e661a843c486d680b315ac2b6400182462b0c49a8915000221e448e839d120e00a40138025158e1fe4401892d00b2244409783b303922a9449c8439105620b425083690aca0c740cd8076954b07245618935073a0164488891d154a20e455f83fb0cf6207a563c91500022b1a55fc3b3157d2b1e0138029158624d41ce8123020a21e448e812f03922a945968838954b00ac013844b06fa116c48c8423093a126c18483b315dd0006594891d0002210c49c4a5986762962454c02d00522a92372c33b08460d9a02cc245158d00060138029158624d41ce8123025e2474084891500022c1c3fc8803125a01641be845b158e2464488842307660d9c454822d00b7228c494405980b60164001883710721b943dc87ad10de21c4425884f1166229c14b867b103e107419883da960f24740138029158624d41ce8123025e0724082802b165a20e441a844b06fa116c3d5891908462cbc4888ac704d62c1c496870f0e2e1c0c34f8928965f0ecc1918496960f2b1c5834b2d805a00a4332867b0b76) (ReplayFast.packedGroup 6 0x2ac04580671216250404680691812043c3fe8a73148a311c3d487cb0e761f9a604c97d065220042f28105011225044ba8115071e03241c0808d00d2306a5edcc2d17be295c4ce8207100217940448941181225d408a8b6b10021794064808d00d22f6c60dc44b08b62f0c4c04bdb9002179406489a117b62c064228b0097b7022c044808d00d2261423681d5072a2f0c4c0840308f12f0e61383f90ffa2dd63b48628951b1cec4084a57951a295a5a2c5f51895295e4d0862b168a02b405580a91036207c3ba83fb0fd21eac52b8836968b2684032806917b62d14331862b10362dd45e1898096eb1dd4370893d015a02ac04e845b066228e41bf87ab05de1f9c5ba871b0eee26425e1c775100630b40458067121625045e189910eee313c4cc87d30d4e30fa5fcc44b18492f0e48589410d3e1c6c3fe86d509ae29425a2c9a1185a081c032890b128201a431589951786112c22a845b130a26043318c451036207c3ba83fb168a306c4c88c5917f21a2434987fd1846266262cc08b00ce242c4a087ab0f5a26643508c3e98370b1c1fd845b130211544c2846108c6112c49e809d120e1a2c3c08bf90f6e20cc043887110de23ec47c886511a2018c0c085910d052fe605580a9092e1bb4375824509c625e42f483bf18b52d163ba8c2d132a02ac05480a70116019c48589410fee1fe41f983f10c3a05bc5a289910d161ddc4cc876b05561eac3e9825d0dda09144bc8b2f046e0a125a2c9950116242c4a0808d17f21f2c3e982ab168a1b525fcc0ad01561f9c3b58733133225e45f2c6930f5a2ee25edc06500d2302c3314bc397ca04144d0806500d22fe433187f7132a30b410380ad015618ac622881b103e20dc3ba83fb0f561eb43f389990ed61db430e8c1b0b7e178c271873f17862f6a60dc5350ff2242c4a080cf14de008c4c081f9183e0db44be4bf9840e019403485e50bea198a5f2c995134202b4055806500d218ac3318c0b103620dc1c287750f56091460d87e6966303c41b44a8d985a022c044864f13122f943fb87f9100626545468b31130a11b422a8b9b13321e2c5fc882718b20e0441b832906621eac4be89810ed618745764c59985a24f404e8907106e1eac3db876b0eda187414683f313020cc41ed883906fe06ac05c86e714ce16743fa4bf99662261422a8bf89663210c5988bf8951b02ac0548a8c97cb30b410380ab01522f942f085e9020a31a462c8c6f151b0e241cb8391130a25f44218a8c98df1b8449e809d011a01a441b838507021eac177823b06622dd438689810e86309c5394c59985a081c5f285e10bd20414634808b0112019c4858941132a2fe44138823108626142368397173620dc1c089990f560cc461f8981148a043c62d4bf9932a316441b4be598de2fe43d58c7317ca210c583898498e72654271870f17861baa5fcc99509c630b45fc870f18e6208c3cd8c59163a2642639c70f132a138c05680ab0116019c48589410fd2210c4c28b9b133230fc3448c718dde091460d4c3f8ffa1dac3b68535040a30fa637cc2d040e022c033890b1282023403484f318de1ff45288c650c5214e43c587bd0eda08141564c6f8dea1be45fc4c6d820a17a25dfc01f01922efa622c711132217d46224c6b8ed20fe2634c44b015602a422d8455130226142148497027a316a52bc44b093a295a633c45b070131960448065019a05c2631c0df0b7531863d5876c98bf242c4a08baf0ff931761df849698b702244a08c55822a2dac626c0c907e530b661682071896316c626898d1086315262dc995189a2634334883518b302b405587ab0f5a1fa43c5899897cb02b4055808b011a2fe45f287ec98af02b405587ab0fd22fdc3c58b97972e2652598c0ab01522cc21b9c7ff06e531564c28c538cd22b0a628c7291021313e05680ab0eea1ddc3f387bd1331313603280690cc1312e4018a3498930cec2b64c478e6a3102622c70f188130ae05680ab1855310e33488349883137405680a70a3130fe52882ac987b0cfc3fe4c3b8e622c8a61cc79b015a02ac41f872f0fd930de34f822d0e421b6a61ac0ab01520edc5464c338d1a1afa618c873010d30be38d86d4985b019403485f50cb930ae3cd87e89853116c41c4c27803e05bc5df4c2398462942612c1050701308e29a8a4707de18a2604c0a9014e0ef43028c08984325d407b83b5029d307e204881e983b1fec1f94c1b8e7e25e2607c24507052f0e3928731132a1a2c4c84ad990022b62103cbc3040e2684332862b181d30660448941026a031408a4c0f815602a441c8ac3089626145e9849c97871994607899d108a2f0a60bca3b1301305619d83f2981f023404486770c36186410389a10cca18ac4028847181e120c244808b00ce20d441c881b0f56116c3ba898107e60fd43fd83410ed60aba609c0ad014e1c3c38b8519182313744c84c0f840e2684332862b015602a441c881f181b112c1fd8496981702a4053838907220e744be89750bf2302607b814e97a302b40538bd0840f081c04680890c9e19da603c32906a530162718bcc97ff03445ff4c0381e20db25eac5f317a930061e480f707992ffe26085ca97f7085c542420797be199403480650cba186430d8bfb0f1602b40558207168e1fa25fec76507f1081e5fe878b0116019c41387d30ede1dac10387fb055a))) (q (ReplayFast.packedGroup 6 0x315254bca971006231c5004a978f56231c57d8a00918f1eac4ac898912461eb450186a10f121db415187e7055216642cb80770136057c65183f290e721cc02483b313a20ca44c389571006280434588c70dda092441a866d0cd6021c54b8cd4918f21cc4018a0100920ecc4e8848909220ca439f884319a2281a439c73f00920e241d989d10912124419483bf12b2261c4ab8843140e334c41b88351886118423186650cd627f4043887311ee231c66a8a0109de17a40828c4d0706045411d816d183a1c2266ac68b0dd61fd425784e499a7261c49087ab19a2280427787030d121a9c3fa8a030eee333a668c7ab12b2261c49089571312248c34587b70f721eb43fa8a03199e1dd43c087830fce16642cb8b0d05520a8c04d8077034205dc5264b0d961a0fc2667c81d10361af420d84190c8a12a4666c0630992219c45fc8f7117d332e17182e106fd332615483f0998f0fec662c0d106a922f647d88bc998710a44154cc1818e06340804cbf83f208da65ec04f028932ee10081ff07e132e6318881a996f18ac3404cb58ff20fca650ca5109d21c0a24ac2cb07e101260248a0109de1cb440184950d3e326c55187090e062744502823b0f560ca41c88c558706041436cc3510bd112560248a0109de200c4c486d9092a179c2f485fd0646126424f84270372077a24ac6d9131225640248a010646126424f849519411b6619189ff0092280439684ef12b2262424a86d918aa281c65583fb091e2e9c64787bd140532ae39684ef092e327440187fb0e122cec2f482510372026a62ac803131210a464e87fb0e062d242f446d9931225640248a01092a1cb436c8a0718aa323c24b87bd07f632565d38a028db310a462a8496892b200c39684ef0bfa013c144851704a2179c2f081110afa026a024c049192a1ce464d8aa313a228141948391092a1b645a14c99848e1a5c37646d99312248c1fd8429084e10941a98a0700ee082c26d881d0eea1b7a24ac3230e72326c4e88329154628141c88495135625644c389571312248c2f98cab07f6109c247842519320d4c5898c8f00ee08ec10587ab09b61bb434486d8892b17f4027814b029a034424a835704160a2a64ac98912463254191873f093232ce1fd8429084e109450380770b3220743ba87ec995b32441f94c95992a27fc0248acb140a1cfc1918cac996319a4657c7ad106932b64d585f31086281c4ac898712ae26244918cab07f6109c2478425103e2e9c03b8c8f0c5618c450187ab13fa0d4429686209957327424b87f914a207242738b1b0bd2199441a88390d0a1a043dc84630a9228f62c88a3d010d32a662189fc994f0aac1f84c9d87e6324424b4c9593fe0124491804f193a17f4027814d092a2c94502873f05120a2c11d820b1929325e19d83f0992b1a2c63984e319292c964008b248093041464b8739193627441948aa3140a01241c8838304760c8c24c828307f62996105835280931ce45518a0519362744194810514ca26ac1c78383047632641918289092e01240e485f30259299664d89d10e7217f40278ca5140a0e44194838304760a241438495041629940a74ca590022042651ca51193f134436a4c9987f6123464c4c9b845a1b9264bc98913fe1a2c5658a05192e327c4d5839d0646326c24c8ca1836a109c0ef4c9f992e248c0278c9d86461cfc24c828b0512108c21281f7046d325e4ff8acb140a1a2c08289591312248c64b89ab073a0c8c39f85f3193607240da848f03be04b408a8b6b00e2064c024801d06d208dc1454c9b8e7e0c8c64784970f560fec21186ed106e274411d837719330d4c105828298ab06d42478c54989b0d0c6264c9793fe1a2c4ac89230bfa013c08783230e7e0a2c144820b03ee008c2738c958a2a13043604c9389ce1782648c1b30316077a647c9891246127c24b884307f6109c2128a07103a01dc3ba8c8d8b321f9a645cb130fd932260b183f2990f136c36a4c8587f20fc40c78a4e9907108c24b4b138f3e2c4a461c8f911853206198845b07ad31fe327882d1503188c31082db031e29ac03b446b83820714540446988d602542344c7d8c8e207c0c0868098f70bfc1574c798cb2195c03b4c778c5a09fe3348bd484fb09fc13e851898eb01cc03a844298e71c443774c6f86d60d9c0cc80fc98d327a420189f698b700d436d4c59866211341bf4c4b84421b5a1bac04506e9311e01880350b95311639786de987f0b4c2214c358bee1722616c1c10bd1308e345868d1435306e47c886e983312dc29c4c09806200d42e64bdf8e4a313a476c8f911d92f0e1958352977f26645d7c7771035295e4858941175d204e05680ab0f7a204a522c601188d081e52b899d0bf6081c6168a57133a291440085e50c9e26240458089177e11b441f8207185a295c4ce8801148a193c4c485e5177e261422a880f071204140448941178604541de8ba112f92f0e082808d00d2032c0648bc3171a26025dfc089128202340348841186a203c4be83c3078225d408a8b6b12f2037c5df87fd0d4226445edc217150d29165228a57133a019403485f70cc529164d0862b17be2f6c4be8a451812307c4c04c098c5630b452b899d040e20042f285e1015602a4485894114a212ec25a86290b960f941f58c19092e2de44c24a45985a295c4ce8207100217945ef8bdb015a) (q (ReplayFast.packedGroup 6 0xfdc0b78ac913f929960248a0104ef25644c4846508ce026c2258597106e20e43d587ad0cca19a450184eb13fa03fe299858c80930c8c13b80ff00921c3c60e4493836a17a213bc32304ee124c07f849d12b2262453e8b510372238e401871989de17a207fc49304ee01243878989124603fc1fd8429084e109450380770e3227fc34f84db0f9a1b5238cc7bd192903fe24986e104ee03fc02488430f7a281c50188e3106e20d4230866b0e31238e4c48959092609dc53e8323092e076c0da8caa90df118441b475b809e053a249c0490e1e26244918a0109261d6c213842500ee29bc50287110646166464589fe8eb7124c500827700921c3c4ac89891246238c5028711064627fc24c83bf152e1fec24c83bf093a324454b83f506820bfc437875b19cd238e1e08b428927280413b80490e1e262449188e3140a1c443e689ff09262c641fd8423084e10944e880770652136c53286de9633280402488e3140a1c444ff82770f9a1c3c4ac898912462c643fb886e963301244718a0514021c444ff82770f9a1c3c4ac8989124621bc3fd86a50d421a8c1f8802305fe31343e5858b0b1217a2437c6d50dae21bc26d822b00ed2bae4018b3a84ef0c8c13b4a518d3e29c213bca51084a2624491842700ee09dc024870f0abd29c64018aea94df0f0458c4a51864609dc07f80490e1e25644c4892309320f041df8a0514a2328454b4a51893a1c3c50087110fca27fc3c48a030d2633ea13bc32304ed21be36a86d709a208845288c890045124e1c48391194509de024870f04ee12242478c8e84ef09dc4218a070dc203fc024870f12b226244918493106e20d4230866b0e32200c50186a714dd124e65083f107e6125c43784930316094412787e719e2339a537c70504a232ca438c69f10cb200c3fe427791c6281407f804912b2261c49089571312248c5008711108627fc503827707120ecc4e8832919c220dc41a8cd908c219ac334808713fa21c447d886519ba33943ba881f0832018c3be8a030d422c343b58a6f14e20d0c1f942778092280438889ff092e03fc38789591312248c65d8a030d2633ec3f3859919ea09dc11587fb00ee077464e4cfb9312248c3ba8b1303160fd4146874e84ef125c3f38cf5045601dc0ee82770a161b5267ac28b0a161b7a65dc7890d422c343b587e705520a8c2bc85990136076403b48e3878201243878aa281ff0c8c02480ff0f561c3c47184271312248c212855f00ed32d61fd881c91c7248c4ac80490e1e1eac07f8499078228141df88e31942262454b4ca18ff61fe465048e38f561c3c50087ad0e221f94501878913fd03fe024870f064603fc244848f0f56323a463cce10f66021c43888fb10ca33743bf877d00c503fe4218a0706461eac024870f12b2262449180ff14061eb43da87b314021c6424987e710de32ec1288ce707e21fec3fc8cb290df0a240278c9d0ff61fe438244938646165c249471984be261c49089570766274466c808710e221bc47d88f910ca238c66e87770e31124e24b84930ff60fcc64e81b3009e026c12882888927124c12887070a020a22249ccb301361fe467a40ff9086281c19187ab00921c3c4ac89891246231c5008cb50eea33c467d83bf0766124c40d862b0c6227f40b383f3033e0d0c07f4cfb8d4e125c0ee818b193a0fd43fc82a9196532d635387e7161a16642cb82a3055201dc04d8cb302be32d2463c845140a0c8c024870f0e22231c4ff4cb38e0a1c0c65d84ed09d232ca67cc4db0dbd33de3c9876b0aaa1b5267ac1b307e533ce0df83f2962b20ac58a882c99e31e343c7807699df1e5c4154ced85460fc2675c187103d306e60d808699d3149c3b54ce7859e0aba672c6451032018c671c2c506a533863238cdf8836207a66ec81d1036106c20c864500c5336e17882ef06fd33662318cd78cda20e2669c0db08360d52668c18706a932ce04d8a5119660fca435c06311be21aa667c7ef0d7932ce0b48022995b18c44fe455f8fca157c3f54ca399362742439c8010bfe203a36cc10507050df6322881a84ef327424b82890682324412e82fb07e901260248389077e0ecc4e88873065209dc1be8a010e5a0c8c2778c1d0db12bee33489fc8db3200c4c48a970ff62bea1bec049077e21cc1be87f906461cfc4c48c1d152d0df613b825f00920e241e08a05077e0ecc4e8887306461cfc4d585f3183a3264194837d0db130764c4892319650df64d58959130e24844ab89891246127454b81c914a2128c60e837d106d315634589fe84ef01241df83b313a221cc19489890f56315450084ef0e5a200c385870304ee1fec353869f0fd61f942af8a97085210943d44c558f56261c49087ad14060c8c39f87e50eea1e243c589ff140e1a2c66787f4983b04b4094804d01a6217c426c84d001d2a5e656849c90e721cc4ff87390092122424889591312248c54b8c1d0fee1fe41f983f118aa20d43328c4313fa059c5388b130c421b5426d866298ab25644c48923188627f453888350cca18844118a5505961b5a60ec049078228141df89ab076627442488489071221cc4ff8739152e0ca412f89871242255c60e8a010be620d441b866d0cd6118404386d910de0df447c885d009a04ac0698a670d2a1bac25787f48db30e0c378810509c61b6260ec73909de1a7c57dc7090476) (ReplayFast.packedGroup 6 0x2da638f8d8494a329443988839106a11443d587ad0f3630ac3f187e51b0e0c846c48c5b16d1362635089331209361e48f8b6513ed29465f08a509b0b1a7c41a87ab14e1360e10586de9afb2d145538a710b16070c33b4a518e6220d43d58a511af9360636d86d505b208c26bfc79b0fc535f64978995120a27d25b4cc7916d22a3c4184d7b880a35e6109835296cb1e445b28c79105135de39a880a96cb1e9c350882b05ae0b3436e876d0ee2135c2c28b649aeb148c4658b849adf1a843c8876b105220ac5358d6e9ae7116c69c4d718d421e44414882b0daa15846b7c19d0cb935b631685b49ad70c2c5264d698e5e1b5a6b3c45b14b5359643f888e9ac71a7c38e87ff0e05358635f8a310ef2292a6afc45f08ba29326aec8350f5a1c8c4eb4d5b90fe219a6acc0a501421a126a7cd4f0cb2195c3cb8a8f1055355e4c6801b002e006446e4d55924a256c4c589c1141e085c1d38d469aa7132c00788c09aa30cac3fa4d419a82056a6a7c829105a10f43cb4d4d910e30c26a5c1d710b2225a6a4c00f1191351e19587f506ae2f0c347869101c203642028a49170a351631f8d43898e16ca6a0c88d146134fe3408b1b0c7e293269ecd3d075a0e8c4dc4d3d937a0e9c4e74d3b87360e444dc496987fa25a269cc33106fd34de14e876e9a6b18c45074d338afa161c28b4d319a2a12f42f34d2f85563212696c5070a1a1f9a695c0f9086e0da2694c39d0736268a693c4b70c4d349604680890ced348e589807709be1b72690c2ff06060822129c2530e19347e1558cf10ed93476678876a9a3702642c18d198ee625741564d178e4a1c0a68ac0470086179a689cc2913d12e563498b949a1730a46854d11837e05c2687cc231a1b1ddc35e4d0b9586277a684c8fb11ce341e34686bc98b700cc62d4d0593ce0cc422d83d49a0700cc018836a9a031abc67fc33d0ff933f63e987db0ed533ee35687fc99ef1aa43814cf5867a1ff40fe836699cb0da41b7833d046533761c98395134533062e485c501f230640b88626997f24dc4ce8076997717cc4d74cb38b96066c2e24cab85921db258cc01d067e2c62651c07302e13286019803106dd325602380450e1925560fc895496c71a843b686d7040a25525b0c21715112c66078897186d60da416b823292db1804628496986560e7c10b835292cb18044b0c735102125763b582cf0ee525660ea83ab08f92556165823092a30cc4226839314b5253610a8a849293210c58c49458d522d8a4a0c6a916c124fe38888a28047248c011493b923e2502485c93b127d23fe49b88fe91f724cc47d48f9922e23e247bc90f11ed23c649788f091cf24ac47348e19226238246fc91b11bd237649388dc8137242c04d48db9216236a46cc90911b101060178040806f240401b48b9804a22e2481c0331929014601780508097027c025404d813e0132025c0390095013601c804c8137240c04d401b8036026a00cc0190135005e00b809a80472564011494192aa008a49fc971004523fe4b6802291f725a401148f9929a008a47bc945004523c64b2802291cf258401148e19292008a46fc951004523764ae802291b7250401148d9927e008a048c0910045023e0478022808f011c0114045808a008a020c041004500de01b8022917323fc01140938126008a021c0430045018e45c8062801f22e4007408791be021a434c8f110d12166478885890ab23c442a485191ee214244ec8f71139221e47b888690ff23dc43f486191ee218243bc8fb10ed235e47d88e6919b23ec46648a791f6229a44dc8fb113521f647d887c90eb23e443a48a591f22292441c8f911051a76470869c8b4b236c2d2487791b2169243ac8d70b4921b646e85a4810f21dc043486990ea021a031c86d00c5219e433806290b321a4031400f90b2003a42ac855001d2146428800e96c7006c5b14b6180362d82533c03d14cd2c560548b1496b7210c5ad4c738d1631ca64ec6a119ed2d660558b588de71a4c3794aed86762bb25fdc71317f52d9e3558b6695a30e44568410b8076042a188c0a3062129ee3538a7a861f028c18741d78142075a072c02901c9086e015821a843b00ac10e424b807a092a272c03f09c9132e01684ca899300b4264404b804e012a2c8c0a50b210136013804c81c700a40714c9b8e6a2a8a64ac2cb197d11ae400846a99230edc3724c8f8766326a409c71b10252d7e01a8b5e96d7010c5b54aa790062a9a07dc03101f503f601880fc820300c4080432581560c920f1c0a903c50146020805083cb02a40f241df8152077a53ac04714e90456021811484b7011412d4255808a0952081c031020508e6019823883c302a40f04259808a096212ec04504b9095e022825689c300d42704237806608da119c033046508d60198234846300cc1184c8b81523242644c031198130662aa8c1896e300d45b84c4d83aa0e8423c447f833a198c13bc0750891012623f804910062802024c277009129f6299862094cb14cc3b8447f809225644c4846508ce026c23f8a65064629f439385970fd5307627a870c96771e2c4154b1988522c542504a9783ba1282537c7e50afe1fb223fc04914ca1c9c4c4895908ce29f423f848508ca026c5a680490e4e26244ac846714fa248c3fd86a70d561aa4011804912b2262423284670136112c2cb87e719ce)))) (q (q (ReplayFast.packedGroup 6 0x18fc6bf8d8910d628c43fa87b50f720bac34e84ab07aa0d3c2db4de3921202745aa898e9bc337546ed859d0b66377e25587f49bb721544288891186205746ed4ddd926e26745aa8a169bb70bac1ed4dd98b6a16ec49384c71709375e60d8a31170a35fc26385ba9b9317b46dd8835106e19b4335845d18eb306c6188a31170a35fc2618dd510a1218e62b860918ea3724332866d0cd6218c4fc89851306254c48e85ed147220cc6a38dc51bad351e2f6832b042e1c5c6cc8d469baf36ec195882b10520fec31583d707aa2bcc6eac59f01b216d2261c59d098616ca431c3fd178631d4228832b07fa218a6e9c32b06aa03644b5899b1a9b0e0466d8d4d0215374639887e49b9b17f42f24dc9865620e422f845d08a227e44c2898312a624742f68dbb1ae234fc6e381d701be37441aa8dc907f620b26e3c893112a306c6bf8dbf80b219fa63ac32b0c1225dc4a389bd08a20ff441b88390cda19ac6dd835507ae0f5406c8af298af36fc1c68dbf147231d46e38c5706562d6c4398be9121d371e6df8a3918ea0cac1e78dcd185219944198dd31b8e20b41fd83d702a2188a6e3cdc50eea19546e383fd189a2fec58f890f125e17fc1b94dd390560fec5e14dcf8bf60dca63ac20b042e31d46e7882b105210ec1038a55006a31144954c75842e0f3c61486651b9a371463a4dcd80ca019c1038443105937166e68a810caa2c7a63ac3cf105620a463a86550886199441582d31052195410383fb042e1eac19583cf06aa037c6e2872f0fc937160368dc5135d374641583fb16ed373e6e68c5716b537363cd892a90e70f0c4394dcb8bf614626e4c6551b8f247c58f4dbf92f2244c6df86651502295432a8653079e28e43d588331b7a26f41fe8dc5189a268a6e2c8010bfe17942f08111021e05c43148581097614e468a87971b871abc6e0c2a10ed936fe6ca8dbd922625e45ad4dbb8656101c6dac0e106a931fe19c8bf318fe36d26dcc1b9093936de00d8017008936d66148da18cca0cac51c8833139628941d38a0706fe09146d04125824a09b26d9c74f0a8a1d526d1c69f0f12368a6d7c4dd0b9936ae34f8da38e361b5a6d0cb45143d31fe63f8da11409366e10b868b17f61ee46cd4d618d1a1ed46b04da1937e0e9c4ab8987124626246d086650cda19ac5408a551b4e27bc21d8b55105627fc3ba8799042e1c5c6d14da7865611441fe8da698ff193c6048dab18fe0e9c1cf899d16b627e263fcdab0c9e20b441482db07f630241e78daf0cca31fc311862100d202345138db10b9a26443c88c189b5f36ac327882d07f620a41e7883908a236bc6d8879b0c9e30244c88b5a9b63085c5e14cbf8eea13042b186c50e2e32fa6d7c64f105a20a416d8c09130a110c540818f0332189c2e685830f1630626d6c2170d89367621e8a8f14d6158c3138d9d0b9936ae3278c0912f22a04332883908a22d6c4de4da9985219945878105071a0cac6334af385d62bca6d3c35507ae11dc6268479016605e418580e510fe30c26d2c80107120e9440785ff13552a064168a811051368e6198a029b43248c4c48be116b627ba6cfc583183136760638d1086730ce45b289d29adf1c7c5ae4d558d2a1a5c5194b818f7a1c0a202c7b5106d0ce619583391b1e2e0461486690cda19ac4fe892512b6262c5088d550bda28246b78a311862306c44988ad080a1fd46bd8d7f109616cc2da84ab01c2036452588510a8e07bc3438b8b03ad35fe321863f149535ee1d38d71865635ea202c86113fa17b44c5895b124a0e9c19587ef0b3a167c428820d17160d5c5e180e101be16ac20281d714961a1c2c7853f00960c4439882671ae235fc0f88a0d0f561d526aac3a70bda201419582170e2e35546ccc3571b2f1fbc2d686c09aef07dc12a4b81985219a44fe8a0f1aee2e026b7c45d106e1eac3da8d6f141936261068213176535de4008669065635dc4d685ff101e0f0c6cc4d77842e0e945f44b819412294640085fb1aed249e2ce859f149121d638d8a70909717bc5c0433994a221d44ea891712fa27744e98669067227646a783d397c2273a19cc6691372249c4ed87170d1a25ec4a589150b4e20e441a845f08ba1ecc61888bf0672003410786bf0d821de426443399b121fcc19c83d3109621426c4cd890fea35762d18850924f19a46ae8d9090eb294443a89271b2d366e3608a310a9e292a4c6c78700c623aa493c92716ca2822493cc290cd2249c4c68a11141a353c6ccc96913e1365e43a89cb12f2244c4e089c70cd2353c6cacbe1137921d643a8d8f96ca270243aca5110ea28445b2c669185121d619588751b1e19a45048a0f0d1a085c2fb88011b22203c387838916c9364e5a28a0a9b2317dc400880a9b1f21d45f08bf30bea311c4ce890513f1304e4c9896314992ffe188826e90eb0cac2d383a717fe19a4504892513161a3410b87170fea1afc360835306ae02dc3bc877b0952101c43a8b8497ff17d45ff870f0e2e1c546098a13168a2a9c6be81c30d521aac33b88e71a66043c0284bff8bea0e9c195883908a22ffc3468d8d842e2d925ffc5f5188e264448289f296cb1b045ff835694a329443328669124e26345088b65141a2d145058d8b8f5a28e26c4c6991b0f16843fa4d8583ae1a1a5b4c243047e28ca528ca5116d2287c41a87ad144630ae35087891875) (q (ReplayFast.packedGroup 6 0x2d565438de6810319ac3368b5508ba02026e9c66b0cda374c714ca07130e255c50283a71c27369c42189ee9ba7374c05280a1133617b43434dd38cd619b43048b8b9716289422d838d1472374c1fe8de7908627e25c5c32b08b62b6401d803d070d2b661d38aab17162b626f0c20d06ad363e3c886dc97330cac2038b988103037c1d2866b0cda0cac5aa80811bc20d5a5b1c0a501421a1a5aac0df0bde0e941958d7b15560d5c1068dc9007600e40954ad9874e2d546f348738816207415d83d486732b6419c887313a2363c5b18c290c5619947094e278f062532633c33118cd38962288e2096c72d8c6144d8f95b2363c19c4e239072117422f881f103619fc427840b0a9629326c7c9db10e6274461489b90cca34ec198845b168a296c4eb48739372363c1cc8d8f1372388c1c989cf134a21cc4ed4e239a76363a710c4031c3f075423c4d8f88b6363c41c4e1d92fa005c00d801911f1363e4dc8d8f13b619045b1c81f081a102c40d845b106e2004335866d0eea25ec4a589150f5638745188a4b0f021df44ea89d90e5e1a845b187fc9c3b1eac3dc87b513ae2764353872314e1363e320897b129624542f6881f10362b9442783fb081610344e78d8f106e20e43d5866d1c3a387c09287b90f6a275c4ec86a710e904962f686411462306c0438dc9149622b44798009001a1df42a5854f06221eec34385bb0e2a2da40924e1f8f5625ec4a5891513aa1e043bb8a4b13b228c43dc89d70d4e37d270ec641103617b4427881f07f6102c2068ae5139e363c41c866d106e25ec4a589151b0a386e1778d389b0b213c60d8e011126152c6c24d8f8eea17b4320897b129624541e7844b08be11745188a4b09861e043be854b0a9e27544ec867f0d0e16cc350883303921fbc2cf8de9093a079c190831b055a1db43de89d70e2a2da43764ad995b2363c1c68e18995b19046564e1995b2363c56c833908b62b246f7c925131637ba70ac197029d36f622d8ac91b3a27f20d3c1a7017205726d2c68b0e261b0256ccdbd0672116c6d289bf15b2385270bc01911c12b661c48d3b15b2272270ac8390cd619b46708947122225dc34ec409183e2074322869c9c2720042fb8d910b8a384627d85e08d3b0cac5e183d5106e0b1434e4da5871a3692707c0b301c9383600c88fe9b4b36946fb8c1f0c560cac2048cc5186937de3048c1f0c5637dc6f78ad11269382e2c886849b4b38246d28d7199c220e44ab8987124219ac3368c1f0c8a35c45258a31106e0cac20482eb07a9356e6ad80e49c13261c4908609140a0e9c6f7c32b0812307c67083d7107219143368dee9c03292c7008a309c0f1eb450e4e0581a21722701c0d118693806335884f00b219146a586849bff1d2414b40018052009c000812a9bfb137436f4dfb89ba172a6fcc0590d0537de1958409130e36c44c7835501a236ba6f7c32b1ae20d5442c80b3112205726dfc009001a16926dec3391b3b190460f4a818e960a5a427c66b1b7d12ae60d8dbd14610ce61e783390956245c4be89dd109e27443278a810cca0f4c3278829105a3674540484f909e2fcc4ed4dc58d1a276263fc7ab1471213e4ee897b129624544dc85ed1bde371438b8837107215dc332866d18fe273c69e884f041e085406b830b0f7211ec4eb8803171a07544d240d78bda306c5188d7f1bd216d42d984c7098a2e1406b884c909f25ec4a589151bba306c518885d1bee26940ea847908020ffc6eb80d51b2e213a6fbc117171a012c401826b048a275a63fcc7f13b937d63928a709be737a42d94b8d8bfa17940828b8c9be302c41c04dc592fa245c4ea883710721eac3328dc5105620a452a82d31ba137be4ee845118fe273a6f6c2151b9317b460d8a311afe37246f485b49b93037406a8dbd970a130c4264c7f92fa245c5ad484f92d21fd43608337109d25a6348868f109912ae19c8c7f0956272c4b489b71b7a37245124deb9afe212c6f4c59d0b3e21326f1c5fb0bc937266e4821714a228626edc6a10dad37261d280df06560d5a6e3cc1b146230c44288b851afe130a6dec0df074a267c4b7832b0c120d5c22d8de098af07fc156496993960e344e5860918ae28946de89fb12d2286440085ff10161c744a88a1e9b7b18244e58c5710e62892562c1051589351e1bf8839106e336411e866b1bb5315e4cf896f18ae27ec2288b8b9bc22e2a62bc939133e11c44b781171bd22d566b88dbb041a37846e4845f08ba20cc6e344ab98fe12ac19c4a8787fa3132255cc5709562a1c69d89c8950f0e3425548638bfa13bc2f344ab98ae182443184711b7a12ac5438d471bc62d546f4c45b1bcd371e2f68dc703ae34fa6f3c32b06ae037c06c8d711b762aa441b88390cda19ac6f38c75183628c442e88ad111a05741ed81f100960c441334de785ca0bac177826707b6057444788610095351e1958aa90e2e37946a38039007a09aa6f2c09f014609ba543c45b09560cac41c88370cda19ac543899b12d6036406f8d4c9bbb0b9417782688d3b0bac52644ab88e20cac304802b042e08341098ddd0bda36ec6f18b551b923784419845f08ba34fc6e381d701be31d402c8b170f6619fc31f8d8910d61fd42db84ab0d3931d62f68c7496ab240449e8b5512bd37862f688390cd619b441b8dbb041a00ac1958de10426083410b802b0656) (ReplayFast.packedGroup 6 0x39c61da86e49cdf06ec08a4e6d8d521aac47d4e6b8ae606c45184e6987020bb41c14ae78b92172c0ce8ae6950734ac5414e67809e145268cc7fb1a31399626c8dfe9cc7006400d80429cc319bc58b4db1874e36c272fc7bd0e0939765098caf1429173e01880350b9d396e26085c49cb319bc41a4e578b36184272ac0c501f5381610b8e049ca70c441344e059c0a0d5a15bc1eb056e0a5a0f7c1ef0439394606f812a9c9f1eb441b4adf807200f44af821704d51e963d28ade9c9b379410b898e98ef1a343fa42e184de09ac1708310971b018c46a4a27874e0e7c4fc43d38672020463b8b8d07a61994334866d0cd6274c4008845139e11444bd894b0bf620dc2f084ef13ae1eb43dc89d9146225ec48a83cf15ca392431586450c8218843118a4b13a214b41598a2718690f4e42283d298a31ffc6284e4b87563892724c6471c8f103440f4e45917e219a5c6cc770102116c61486650cda19ac4ed897b129624544dc88371a760cc469c8cdb171a21cc122823d134a275c6e48b4513a121d634f8abb10e9390e39886a11645384e3bf881c98ef020419c89dd107e31da6e0c3ab03aa11ea6a3c5ed06620e046a6859f016202e470985b498ef02044ed8d3b010226e463b89a508b62e3641c8665171a200c6d389d698ef02044ed89dd1b8227444bd894b122a26e419c8e43139e114463b81d5176a20e457a847b08020ffc336830b1b92002400683371a8d390e42189dc9c831a5c11f86ec9b83020419c89db108602041e789cf1a7a11445f086650cd2274c32786230c422d142fa88371bfe12dc2aa89d71ae21eac51387ad11e603ac3d189d9171a23e43fb8dc09c7f21844334e3d83aa039271dc59b0b6538e60a883d89c6b13746ffc5f50b8936ee058810a9b5317e42e44d718c9e17220f9c1f31bfd19e63038960810319e46b880811b3a26fa040cd7101020cac19c845b108a26f441c8665161e04141c583809ae319e46d4845b1b3a0e346b84d958fde1b0233cc081067238d44e58977128e21044de845107fa38e44df8d950cd219ac1c58dbb0cf220da71cc0811c6a272c1e78e390cca19a44e0864f0bee2c3c31185c90376032447980f502e138e671a83390102272c6cac8411b2938d604083391b5220fc4b7899f140e21144fd845107fa0e7c5f086691c6938de2ff8ca49c6b20dc704caf51b7619e251ac5fb146937be3348d0a9b5336a4040496d8ffe25b256ccc3511e6188a34ecad90c410206040869d13920e346f74df78f121b526f7cdef1b3a28126f7c9c91bee34d460f469d9a7602046f78947122225dc22d883915ea19b4670869c9bdf02046ce8def08b62b2470489fc9bdf020461486691bee116c6f74df78b4e116c6fb4e338dba25543b84e3189a21b72717c71b0d3e1e6c36b41558c6605526e9ca210d1a285a6d0c6af0ff92d561fd8bb682ab05543084081810230a2579c69f10e92b660df8626912f075c43488968a931a142a4868091e7063406380fa810302041958339079e23cc4e48a2508b62d543348a0f0cca26d41c685f915b123ce04085a71b4223cc1d486690cca020419583cf1ba62bcc4e04dd391e60ea4335866d0cd202042d383391c5e256c4c58dd29c5f0ea4332832b079e2bce2fa8ad891e7199404088f315e6272c1d38b45143e38ae22d8da7848a34e2579c5eb0cd2199419583cf15e6270469d8ad895e70e9c332832b079e2b645a28d6714152b663278c090b8a1724311862101a206340638171096e15541aa809701120fec29c8797105d23ce335866d01020cac56c896f133e272c1d3845b1472336c6a6838106fe021c05e80b9048a23cc3fa83db0e961eea56ccaf30cd619b433485a706722b644ad898b1c5e270256cc62b0cca0cac1e786230c4205446d383a715b225cc2fc85c50b9232042aa80d1144e0fec1ab882f042e1e9c4c74da78cca188c0a8862118120f3c4bc89a30bf217142e48c81096e155407a80eb07f605c441780970f2e14e256cc32b074e38ac1d38cd1155635ec332862b0c460544335866d0b4e0cac6d3845b106e0f5c1fd8ad899a30cac6684af38cd619b433485a706722d8c579895b13822844717c3a71ba7369c6e94af38cca0cac57989cb136e0e9c2fc845b1a720e041228105143e200c2f24af396c6199432786230c4205446048af312f2268c2fc85c90b8a320407a855507f601dc716c7a3105d2bce19583a715e638ae01d803d07052bce1d38aab1af619ac33685a70656369c22d883707ae0fec2038ad9905e210c3cd878b13e627dc10b87171ac119e6195835507ae0f5406c81ab15e5020619c8679185219a44ad898b138228444fe8a0f01022b642288dd3908627c233cc3391ba619e46144e298f2220ba668c40719a119e6315832b0cca19e44df862302a2251c48889770cd619b422d88371c270f6c1eb82b905d62e2e6bf8a308cf319ac3368b8b074a19e47094de78aa2292a33cc3a50cf219ec06f8de7013e04ba6f3c6091bcd2e2e335866d1c5218241958b8b133625cc1d3845b070234e408282451326218e4018862971719ac3368b8a9ba70ce4614832b0cda19ac6e989771222251c4e489bf0bda34ec22d8a391baa353469c8cdb01be212c518835703d237a26e9c66b0cda374c1d28e2b1c27281c4c389571c2538ae30485ef16c6379e0408a2508b6))) (q (ReplayFast.packedGroup 6 0x3b463f78909120200942dd86c1030a3b42769c7ef1212240401286490c9616a435e86c10f063b461078bb29a1324ac00a8013002224cc3bb868d103634242d487f480df00540098011064e1fec4848901006a0094019806f12561b6c3c4870f0e661c6c49988e111e22e5434987ad0dd6090c11f87f5106e20d46f48e6a80df00540098011152223fc48583890eea207440d81890c920c9c036806f0d621ea43a18ecf11c21c5c7624ecf8712242448080150026009400883b3077e23e447b8e7d01be2e141ab8211124e1fd435bc6b70b6d3b160c48649064e24240128ec5122e0cec48d840b1852116c51c8a4b0aee34e466d88ef048a1eea762cdad042e16c41ab4ea39d460d161a28ebf802a004c0088a9111fe00d401885eb0b9617b4491434580d601bc2c483450cc53aee3de8df499ab1fd435985b28f9f0d5c35d85ba868b09042c48923068a18ac00a801300222a4447f8ea712561fec01a802f0eea1e2c66a870f0e2224bc6fa84ef0f9e144a66ac389002a004c0088a9111fe213c1938ea7125624cc34687f50b3a167c4848901005e00940198d090d7e2eb42d68cd51d76244c1d983bf06460a1447c88f7047630cc1088cd91bd60dfc2308a309d7724244808015002600940088ecd041e085448b8dd9109a0ed446988f71a9316440e8868699ab0054008801312020094392873f11e223843d68cd51c823522753c7fb006a0054009801100661b743ba879b1036242a1a2c345105538660d18a4c8b1317d46234241802a004c0088a9111fe1fec4848035006200940198ea711f216240118c470b9a18ac3ee893b1d8a3864485881b103e307c3ba82c707f6106c46f86dd12561ddc3c0839111f6292c120844b07d2318441b42418c5617ac4848901002a004c008849906120c8c4708217109e3364134824114613866009801500223a9c47c858900461f7449d8035006217343158c470bd63b1c41c86810896072424f849b064610a419c891a8fbb00540098011006a00c42e6862b16f2242c7638ac28b1300540098011152223fc75f8ea711f216241d389130e7e3b0a2c4c5890e7e004c00880151d4e23e419387fb006a00cc47087dd07f60d4c10b892b0dba1dd43cd881d12151f7675f80130022005475388f91d8a162447087dd0932112c193837f048a1c9449747dd864e1fec4808035004a00cc18487dd0dba24ac10b835704de037c06c8d970fea25a442f804a8b13004c00880151d4e23e475f8ec5064e1fec62d892b1d86238410b835306ae0fec06f890f1d9e0c2418d826904760054009801111c2169c47c87f90ff601b4035806f1c32237c122892f1d761c143d587bd0b121f4462182af013614e441588dd1d96198c3104ecf802a004c0088ec311c23a9c47c87f9064e1fec24c84a10896076c70c88df08ca026c12a837f048a24bc3e187049d8700bc0198ec29d8b00540098011152223fc3fd802f00661c3c62d892b0e2e3b1275fc0150026004475388f9123e3afc1fd8413121620ac3c5893308aa1fec41b8b9b0f5637d44974ecd8e2e085c35f4ecb838a3b260df83f49d7f005400980111d4e23e448f80150026004454888ff07460c9c5bb890f064e00c40178455070211e408281c902893a9e00a801300222a4447f806d00d600c4017833b1942246c1fd8ea71d7e247c2228d0b072e3b1c49181790bd617c4487814f039211e20bcc0150026004454888ff072e0c9c4848901004a32041ea883715ea34e41c0847908ee06ac17581f1017205e415a8a31149612ac4468635034d3b1e01a8031002a004c0088ec18b9a193c33488dc9d7f3afc00a8013002232841fd833b123610e4760890a9d8b244c761c32305153b0600a80130022207c640862b02a2302431189230c6e237275fc33b12363af63328c289d4f0cec22d891a95232a4448b833b1d4e32845f9806d00d620fc42284449d4f17ec7534ebb8ff21fec75ac7031d631c243e282549d4f3a9c7588a91122e0edc48f8015002600441dd88e10676246c2268389064e296a753ce9d12461fe44058a91122e0edc48f80150026004441f890b0c823a9a548c01500260044548890b107e3ad275cc68f0d22292275bc21706ad3ad63fc873b15a53ace122826895231cec5484bdb96d6179a548c7f917b60e245484bdb8ff6316c4958e9d12461fe41938015002600442fd881117b6037c48783c50786238448f821708260d4a5edc015002600447598bdb11c13ace19383c1123e104c1aa4eb18e5224ba757c14f029606d40f04ead8f161daa755c24511c13aa626384c514853a9e00a801300222b9446f833b16f223e2752c641103d3a8e1a2882c9d4307840d98e9b0c453a7e2c18626868b004c008843908520d1274ec5f7188d3a6e0dc81e09867086461947938f2a1e4c03b4e9981ee0da274bc07300e21ea274ac3fb06d93a4e39d85189d2310fc2208076965b20ac41486d7033a2cb2747c59b0c5a212a746c1670c4d3a2e0c883f69d130fcc16683f89d0f0b9c0f882949d0b30541fb82fd19cd3a0e11686d69d031a2472d86bc9cff1afc6bac7f106a51d1e2a084c889671fd4308861509661d1c33785451ae929061088a4097031a9c5c04e7d883239ee3c1881c9cf31a4419687f49ceb00fc73a4e77894a139273aca4b1cd539ce3fa838106fe1a54083810914cd) (q (ReplayFast.packedGroup 6 0x942d788191d9a36b4348868f0a9a29240588e691c01030e1948901004a1fd473c868f1492041c06980c280db01b42d682f2973f118c084838085e701b417985f3121e1cfc76042f387220ca44848901004a207c40d8ce119b2213c20c877505e624ac3c08ec485e700d401987330dbd01b612f82e7002a004c008890b00da0bcc47b4b7783020d162c8868685e700440098015079e11c41798344848300d40188240968719a441c8611089605441f942f38be60e441948909004a037c5bb835705862d0c17986430c7e246a179ccd90586213c179885d11662e7c0e8841e973f013409742f3921224040128927183607a40f584611996336c1794b4381be17c4484802517c616dc0c4854d1237107c2c4c859116d01b61df8031005e01b419cc5fd0295026e4218b4280db0efc173842907220ca4037806d00d600d40178013002200cc08283810706112c11d83f307e20a040dd82f502e60abc04d86730a661884315864f124617b419c81c902721a1c2c784eb0a210ce6018802f0bfa053a173c91b05ce0ce42c4890f002a004c00888ff12163afc47c83911a8e2e7a760c3bf1d85351e22d89091202009466b883715ea351a5cfc0130022005475f88f90722116c1988031005e008c04083bf070204142fc814a8b13005400980111216162476080228b1300440098015121623fc1ce8ebf11f2116c19880350066037c1bf8b9f12561e6c6d585890dbd2e7e1ab823b005e00cc10b891306462e7a760c0350062005400980111d8230a274ece9d00450ce62fd801300220054173890b1d7e210448d8801101e0f0419c45cf8c92206a2d7c5eb002a004c008862b0b5e173c01142e792360054009801105ce23e42d68c1e85cf246c22d833100de24244808031004a00cc1b5836d07120fec40f8e4910e60f5466c8af506fe19145c282e718353b4e25385209d9f216445b841c9d8f2d744974ebf80de00c40198eab88720db2753c42307e13a8639c86da99af117c66b4dd987522dda650c47b030211da62dc4091039311e0118a918bf2311a3eec455123d162639c8eab11e10d162c4802282f31d841fa406f802a004c008832700d600c4017806f1942242c421891f1d7e37643ee892302f211541c08105068a316c548859f0162041c2da890f0c5a23742fe8ea1028d316e037801100260054650890b1086247c22a8dd9064e0dfc11d87f90ff600bc019823d048e244c4978727050a1f643824345868a24ac3ee8923064e167434787f4952301bc0088013002a32844858843123e11546ec832712122404012884d19b220dc57a8cdb14610d160088013002a328448587fb006a00cc1a2417980de004400980151942242c421891f02f2237c22a8ebf0fba248c6ec862b067623e46ea87fb006a00cc41186dd12560c9c4848901004a213c66c88371a9a336c5bb80df0822103c6eb41798ff600d4019801100260054650890b00de208c36e892b0c563afc427806f0022004c00a8ca11216210c48f8dd9152223fc75f8bc50f56316c22888390cda1f744918327121224040128d3902f2351c66d83ff080237246eb869103d2365c3fa47dd802a004c008806f1942242c421891f0fba3b1c48b833b1a15376600a801300222a441cb88fe99433afc2d6832712122404012881f10363a9c1fd82c712561e044278dd90cda3b3c48d84091c92245c5258d5f1462328441b838919b53b3e2d68ebf1036207c1638ea712561e046ec866d109e00540098011152223fc19389091202009419d88f907223384762ca4b1d4728c470cc46119b620da6ecc84f106a20e44848901004a20cc1788c7d1c321a02499c909002a004c01280110f561ef441b883511e2118473a871116391ace154876c8b5b005400980110c56190460480228483193c2e6406f8b5a01bc48f82410712005400980110ff6242401a80250066316c359892b0db61b74399871b0eea1e243cd88e111e224cc4858b950d261eb43a6881d1036105441a824307a220dc20b85431ce91ace120838900de247c00a801300220c9c4848901006a00c435984550702376419d891b1a1628e457a81af19b628c442d88f51d46008c2e68ec70c562b944854ea38712336c1bf8901002a004c01280111d462384122823d0f7637a463b4ea3871224244808015002600940088727077223c447b82471bd239ca6ecc06f04822a4439f83c88d67005400880130ff216b43fd824100de247c359870511e20e24193802f006611545cd837f11f609144898285061211ec23b83fb1bb20ee447c84131676242a6ecc91f002a004c0088d0983aa23da669c6651a151ace1c483270d65316e00a801300222a4447f87f9064e1fec3878c5b12561c4449787050d6708ec5d445ad80de2ca448f43458f361b72037cebf04820e2400a801300220c9c3fd8909120200d40128033068a30244918ea3121601bc36e892b0b5a244c1d983bf11f223dc73e80df19a60d5c76782110c9237622d6c92b002a004c0088a9111fe0e2419387171a121d0c2d687f51da21acc762881c8d67192c32486910d1e0e2419389091202009440c87830d6a1acc5c283530b6e292448b80d5076a243a768ccd5103516b600a801300222a4447f8717064e242448080251da6206c40f87830f023b4435d85ad06ae245c19d891b081a116c6ec823d1a71) (ReplayFast.packedGroup 6 0x11e2776c83715ea00bc1728a309dd70cfc35387f9067a325419d8d1909761c0c386872704a91b16016802b0d893ba6018833310a13b9e03188eb0f092cde22d8a3906fe1eac59b4e9f9d3e188a47bc9750032006c00b88f69dcb0ca41c5837e9507074c3218680802300445414e9180223a42731c0111cc51e9600887a48f2700443c94cef802233ba6a7c0111a9d2cb60088b2c95cf00445734db7802236da691c0111a45347e0088d1e9a5f004469740918022024268ec0111a39023e008808e8087004402140938022024a022c011008934560088d14808f00440234c9580223252698c0111a612c560088b14929300444a44c79802231e2589c011162532160088c8499e300446784c6f802231ba5b7c01116dd2c7e0088b1e920b00444824a8f80222a3a5adc01116b529560088a5494ff004453f4077802201da527c011149d1e5e008879694a700445294deb81be075468487dd025e37ac42f804c9dc71eac3a64ee1833a06441fa4ccd8fea206c67084a90c8a19046664edf80221fe4021804715253b7630181469db7155429b4ed9831e05c276bc2cb0559219635388649dab10e40cb882c9d8710e44218ec30f4620aa761c843087220b40088ec30766236c5ad88dd108610e463c80230b3620ac3c58b1f0f3623ec0cd88e704661a341b683270fe93b1e0cb81de9d8b06440b94ec38022236c4218439011e02447618323064220ac0088b1f0f3633940cd882c9d8700444218439129211bc24c4ec18872210c5504ebf8722301a74ec36906da0eec1194e9b867611ba74ac8030e1939161ed81f10495290626384c5148136d635387bd0e0d363e3458d791a8e36146c74d47950a25346a34d8f96d228c413482c1149536161218ddd0dd935e610a8d47841e290a684c211065a0d5a40ac73d1029311e35387c90d65247e3c18917882a20723eec40f04320d6a2d6c6711071069626480db1c8901be2258e4e806b116452640338c42162c3b5402f8346069441c4025865e1fd200ac62b1035004e3508d8e80231f746238035123e009423c802f006a247c00a8013002217f46844031866a167c3fa4025804a245c037803100663a522b5c6870ad61642017c011002600540128917005e0cc446f8d47121601bc018803306da16b45e94d4780de00c40198d03885e0db2626c4c50b6500be01a891f08aa00bc623c025122e01bc1c48d02952318dc40f4923907e0dca017c381020a009448b8035123e01bc018802f002a004c008803306da0fec23c81c9028e3422487c59b0c6e16d2484c40f1af10af6207835300db0af423b406b87f60fca012c06d121e2a444918025006a01b44878909022201ac0178031028e3a6c2f2806d121e24240888035005e00c40a381b3036e07245488923123e0e2c03780150026004440088ff08aa351c46f8b0307e530962fc85ca921301b44878015002600446128c46804b00d448f845500da0e2c66c883715ea009462649018c822de2012c035123e0e2c1948cdb08aa01b44848901004a353451880d91afe103c1aa4c25806a247c22a806d06520e2c4848901004a30946268cd9107220dc57a867b19b611e4518840f1afd309601a891f08aa01ac0f0806d121e0ca41c58031005e30940a34c4d8652242448085eb1baa336441b8c0995ea35325c9c5730dd524de1548772925f0c14236492b882611da489c4111b6909fe1c5844d1725098e347885084831cac408406d802a004c008806d11fe0d1c01a811707960ca448f838b005e00cc2f981d51226242c3ee837f08f608ec184828111c2098c09780df0046090460488dd0c5609fa489c035123e104c22a8c4c80db00d448f8455006a247c0088013002a01b44858413189901b62fd883f100200d408b834700d91f7601a87dc901f07541c58128818718ac5bc406d901e202c3a083c6806b004c008801500da24dc74e803300da24dc061892b006a00bc40087350bf61b7c28c87df1015030e03689370186243c173c3c30c0e211439d88148187004c008801500660b9c0368937192223e4061891307821cf476140c381be0e3c1948eb680db0b9c0378031006601b448b842306d901b617380150026004403688e1018624bc4954d6f8f66306a497c035006636146b7892e9b0b361401a8015002600440198245172a23ec35087890db9361601a80330e1e1c5476340c3879e005400980110186242c2148d851166085c38b8391065211c41ab8353030a107c03082bf058e09bc7668dad0d1e22ec42e804b01be13226c2c01100260054485821707220ca44848901004a0d5c6658d851d9a1fbc348868f149202cc06c80b1004639a41208c1b11ba19a441a85710c2d36160088013002a242c3ba82f3908620aa061c2170e2e0e4419483cf1212009473e835706a6106c2e38b8510ce222c45f8ccb05e6037c069815b01861fbc66ac6c109521322665c463070224ce0d788388b8f1e046d684b38a9a206a179c391042e0ca438b835308360d5c1e7888b05e612cc2d7c0b302b512ce1c88e7d004a0ca41a9841b1212206c3c0886710fe005400980110eee23ec499877507f60d5c238806f120200d401885af0046039405b80b10fea12cc1c08e690d1223742258d850ed60fcc2f5861d0b8d16be2f68d9719a90bce1c8821706521c5c1a9841b06ae39f423889091202))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc405680ab011602343cd8f3a824b081c092448982de0fda092ca73133a1fdc05580a7024a1b2c3ae84890bda17cc4c4897514562d142f085e51bfe03ac4c8899509c612f427d813511b607f4639828b17b112263658a73133a205c2448989145626445c88711132a3cbc37c4b918d9612244c485c5024a28ac4c884b909821d743fb86890d7a1ddc4cc86af172112263ae86cb024a1fdc24486a30d4a2e4646d80c50bc91226320875d01a216d43ae81250d96190403485a71e6226445e8808b011202342cd881b1aae1ddc3118999091232223aec7f7024a1b2c2f084bd0bca2efc4ba85c913121904539899d0bda022c044808d1722236c06486231aae166c3ae881b0b66212c4c887770d7225f42448998977f049405486cb0b92262432087f7014e051c08785e1097a236c5c8c6a50d5e2efc4c846cb8112022c046812500d21b2c35086a30a7218846ab85eb0bfa25d43ae85f513112c66116875f8e720a2a3aec59b0c6e29cc4ce869f132a1fec34480ad015616d406880df12fa16cc548881b0a9e0fec163877506da1b2411687e712f21eac38a8e410dd612945c846cb8bd6049440b808b01120234365875f0d5e1ab446d8b1907121d7470e85f5131217f44ba80df121e355c52f8981174b0cac2048354972f1e0440d41038286040a5acc63b10351d762f5875f102e1b2c2fa84898d5a1abc46d89910d4e26545cb8b19024a205c3fd80ad0156022c044806700ca023403489891e622d64119836d07f62a446ab862114be1d743b1844509121fa25accb97024a205c3fd808b0112019c032808d07662d64105836d07f6111452f8a911aad2d6634480ad0156029c35f877517492c664c886a7132a1ab435788db0ff61a2405680ab014e2d6458c8b9706d6082c35f86c10eea13045d2c73f0a2630143f34b97824a022c044808d01a2031c07886231312243c6ab4b19824a1fec0458089011a2c644b8898901a2031c4878f2696b32644539899d0d4e265435686af11b602bc3a1868901160224033808d1c3a08dc5ac87810f062e5c4bc83a716c2085c3608d85174a0a642528baa8533241c04e8867127a0a6411f8850974b106c675835a853324f404e890710ce2e1442888a5065a0a640fa4b978156029c39f828a96b31a9c4ca86ad0d5e236c05781250d1224f405580a7013a022c0448907011a206c35f86bd17f6086410884c10a9a25e4140823b0dde12945248b850c9618f44c48d570b9a031c311475f902e1b2c4c886891332099437dc7770d7d1b2e4c88a73133a02b405580a700ce1c3c3888717132a25e435386ab1e5e2d643f386fb05120a1411b83b3108d0496539899d0d1201a43658b9713220494353899904ca1ddc35f871712f217d47988ba4824b205c53980ab133a1b2c2f58b97132226540568665106a1eac3888839162e1eb44cc875f0fd2211c2388c7d0fce1ee449e809d120e1cfc4bc85f50bfa389c4c489751a521904231812510351d7e22587fb0d1224f404e89070eea1d7c40d881d0d7a1afc1fd8189058615341f88d5f13012e5e33288350d3e1a845cb46cb9a4a02b4055808b011a3a044c8869f0e621b2c79d4e819a4a266440b806700d21ac43bb87a90df23a0479cc82113111be6539899d015a02ac053870f0e221f9c28b86f913293cd630787451069349635686af11b619943fb80ad0156349479a85c50b92031c062862715261d743b184fb0fcd3cd635389950d42264435686af11b602bc539899d0e221a2449e80ad014e0274483806913123cc42f686410a221464271873f18fa1bac3778979162e20e434087b9047e389c0d184aa8d9702b405387310d96144c2e885189e5f019c03486a70d3e1ea25c6cb8d0b21234e46985909e5318dc40d4a738bf629ca627c3fb06b529ce1038f2f1312171405680ab0116023453989910d3e1a8436386cb1e7529ce794883f134221141038f2f1312172439d8f3514e6313c79c4f3580d2081c79789890b8a12e4358873b1e5220fc4d088450b9202b4055808b00ce023479a8f3911b61abc3d48f3b8f961f9a79cc9a1130a022c044808d01e23cde51b8e1c9e6b1fdc05680ab011202343ba87770fce26643b186af11b6031c06286270cee1792797c0ad014e01a42d38f2f1e623a4a799cb470fcd3cc625c84e096ff1fdc0458089011a01a433285e10bca19a45bf84bd1aae14e431186af0192236a797c6a10d3e02b405580a70116023439787cb0fce1b2c7494f2d82de189a795c25d05093ca63fb8b089e4f188c6ab4de1865a3782385c7f70e153c960318a4b11aa28c4791c02f1c153c8607b85c89e3f1b043f88356990702ac0548c829e3b0c8c3f24f1b885e325a78ccbe513d13c5e00f80fc9e2b0aac3b84f0d86d60d9c0cc8f0c9e270cec1b38f11885610b403b4f0f867a1a941b583670dae1b6c0cc85631e1b0b6c03b4f0b8c6219a43094f098e56214a783c7f907e60fe40ce82cd00ed3c161dd83bd00a13c0e2fb85c49e0315940ce80769abb16846ae4eff900613bc5538df50e1633dc08786ab0089062e0c581729dfb19a42f68c430b66131c72b8839109e19fc0d482f114793506218882a8c2f185c30781a902fe350277dc82d105210cc58f44418f2e11044164ef98e4e3bde12887049deb2d1455381c302293bce42183230fd93bc640f8eef8cf6) (q (ReplayFast.packedGroup 6 0x1ff41da85d30bb617145ed84c10d792e2612b89a10eea20741fd8cd90112022c0468c210c62355c3238645024a14d43b08a570ffa305c225845b1711305e49e809d120e20dc57a8803132a2a143dc82c314992d56092876b0eda2d5479e88391852112c60b4c2192fa26147a1899d1e16262461082571342049440d881f175e1dd43c0878307f62664675884f1e920e2424183b312f21c5c7a5898114762f9c19d83f116aa1daa7a5ccd9127a02744838e4914720cc45c28cdb18353d264be89851e16262412b89a1015602a4045808900ca023424b844b1d3620e41b482070cca19a40788f4b1aae05c43114c218152029c2f585f318413c2e7a1899d04ae2684320806900ca169c331897d130a04940548f4908460cec7a58b2f12f21c5c40d8baf0eea26641f88a3b16aa1dac5f3c7ab0f7a2f9c4ca4b5582a2022c044808d0a363c2c5aa8d569e97022c044808d089620dc41c87ab0cca19a46ab862307da049440d8baf0eea1db44cc4f4984ae26844c08cd70c8225f44c280ab0152022c0448a39185211bc3358f4907122f4c24b4f4988b60cc4320893d013a241c40d8e4910e6336c3c08a4c9e8f210c24e4e9b8116022474d425792fa26141038256976f081c5db4bdb81121a2c4ca880317b63cfa7a2c01f01f53d0e4be89851e8321145f94f3f824a1ff279ec08b0112023433286691aae2d543114f3b85820b1c23e4f2f8aa2152c3434eeb857e0c3a6f6c66d1ad7116441c4bf79e4e08da5aac5351d012bb634586ec95070fec105836694e718c45d7497d960e081c0458089024a02346298d5712fa2654541868d1586266433288030c42188c29a8a730ff92a0e4be89951ad61eac5fb899d1bda25e46b58207011602240468a831c3a085c7668b551d7d2a0e044808b011a314c6ab8ac30cca200c541497d8112022c0468c531aae35ac3d58ded12f20e4c22a847108da04943d6824513321e2c3b5876d0a6a3a047728d3912fa2bb44c04d6b9ad6115423880ad01562aec3f387e90e76211a6b5c9a11bda25e41c98455127a027448387751036207466c8ac315ea0624322867b082a35ac23d4ded8d62049405680ab014e022c0338069160e1eac6f6899d0e7a1fac3f3883f0eea1ea44d08a3712fa0eec1448f2704ba3bac53c4f278156029c14581f70511387e145828903ee08da6f6cb070f560e5c40284711bda26543d689990e7e387a740c08900ca3a0400e82ab02e13a06045806711b605bc1564e1f815a02ac3f587e70f16211a6f6c12510061c9c382823b17520c9c3fe4dc98f1620a26a3c18308f134fe068835501ee25f2692c01d02e133ae05680ab0152206c40f877507f61fa45e8849c9913105c638c64b103d319605480a700ca053c0a680c5020130161cb838497b31c744064bd188962aea5dfc22706d92dfe22b8afc9507049431187fd06763192539c0cd18ca0d0446d44bd880620721e8c5350c41080e06f8974824b04944ca8069097a0f4479880ad014e13bc3928512824b12f44c88a73133a1c445bf81251342081c101898510862efa101c4bd132229cc4ce871107a226245bf85eb04061a2449e809d120e2a0c2fe897503aa0ebc5ea863f17a21af454284c50b6209945d1812f0d5e1ab443388db10c202bc6a3804c97a329cc4ce8b7f024a268410383d1131217ac1018a830bfa25d41d781d5127a02744838775105e0fec23c847d08ae11641608d3e96ff29cc4ce83d1097a264438880691e621a2405680a70a3214442718c7084072f4425e899114e6267438883d1131201a47988689015a02ac0538bd90416301435e84c516fe322410781e903da25e437784e30a26080c140838907052dfe1038b7e991332242bb84bd132229cc4ce87110d1224f404e890704ca1abc35688db015e213442888c509ca1bbc1778cc18cda30c2644c665097a2644539899d0e221fdc344893d120e1bac37684e30ae613940f485e1118a099442686af0d5a02bc46d4c0597b212f44c88a73133a1c441e889890cca1fdc344893d013a241c1628c050dd61bb4271857303d217842fe89750cda09246e44bd9897a2644539899d0e2219943fb86890d7e322437786ed09c62f642f04c89897a1a24539899d13221c4435f83d113121b04262893d013a3014375857309ca2a543368249186130161038b7f17b304944d082070eea20bc1fd882914e626742fe89751086261441983af1c3d2f4625e899114e6267438883d1131219943fb8689020a06bc2f285e909c6140c37586ef0bfa15dc177897517a21b042628b8e97a308ec1e8898914e6267425e8991127a02ac053809d120e082c0f482851bda25e25dfc8290eea1e2c1328a8484af210c56a42038dc2022c101873f04ad2e4616084768ebb20bc1fd847687a3081c3fb86f9097217d42e483d10d5e236c0628a93097a2644046808b0112081c2fa85c90df212e41e886af11b603c470e868914e6267435389950e221304360821712f2019c11b80ab014e138c27d8c7304760a121e8c9990eba17d405680a70a2e13bc4ca84e3097a2644539899d0e221a241e8475d840e17d42e486f90fee1c3c27d8a930bc2031439f89790bea1be426084bd132204944d082070d12022404686bd0d821dd410b882f12fa19dc2178cc08df3081c6ff46cb815a029c26e8512897b1a7c35081251342) (ReplayFast.packedGroup 6 0x3442dd4c1786821ff2608ce491abd303633486310cfd302e1a9835b17f30cbc0724bdf810226443ba879117bd2fde00e80fa97cf02044c887750f362f7e03489a097770edc64d4bb7873625e23d4c3911c391d7e06f838f06a91be61de8e3680d301a479c41ad871e2fa2034c081132201a40d646cb8102264405580a70442080414245c18cca2bc2034c0690d962654046808b0112170470e8975103a10641bc8bba80d301a45db808113221be4034875f0442236c07587a88ebf023404580890b8238740348081132202ac0538bdf0ebe0e241df898508260ca469f4bdf80d21ea45dbc3bf130a023404580890b823cda3d4c0a9014e1ea22e0c5c1176e00542e24bb7810230422e0c6f914ae02044c88069045a2edc2e08cb506d92ede040899100d208b40928ea08df302044c884d70df11b2e034808113221c843654069810226444bc80690e1e2edc4ca86cb89de1b2a5e0c4551dc92ede04089910e2a06b6522899c80d325e404e8907176e26740348995048a0e6c5ef86ef0de2207440d87f112821914323838306fe292c0d68bc097bf0e6c122893d013a241c40d8cd9103a1914323894114962f0441a883708c239aa5e0c93d013a1ee43db8a3092830b0c15f82689027080412a406990360224045808d0c62355c315812500d21eac6fa406981022644409871b011a01a441a8665100625045e04bb7810229144c84b8f83f208ca5c4c42f105d2d5642e804b04d916262c4842095370aac3b6497d8bd617b41038f21131125a607b836c912b0074080429988f211f4171830e84cb333c2d942638042138212bc3290705073634881e90d7d069606885cc81031ac405580a701160224033808d1e86267412b8e1d01021c3c38b871116aa25e44ca8975073a0ca40d2835317d20fec4c481cd07020e0c225845b04762604142823712060d041f841cd820a2a9a0d2c0811e86267438889950e1e049405680a714e213bc3de82650a2d0206046808b0112095c70e8f43133a0274483889512ea0ea44b48979042e02043f787f31d9a1b041a9835717d20b1c2a784a90349036e46084c88103036c4ca808d0116022412b8e1d12d225e47a1899d010226840e687f117be3b320e6c907013a3d0c4ce808d0116022412b8e1d112a25d41d48081134239f4670896912f2171c4338e79042e24f41ab87f501a6098a040c2071e862674046808b0112095c70e8969010226044bc8217112a25d41d4897d130a019c0328429039a0d5c5f480d1131220bc65f85cc839b25f44c28f43133a0234045808904ae38744b48081130210a44bc87f1176e3b3206dc08d0116022412b8e1d12d202044c0897912fa26145fd877501b626841038429105d036e06d808d0116022412b8e1d12d225e45fd82171e8626746d2854f0d1622544ba85f3127a02744838ce11cfa39e43fa8b8500c60cbc52488d5094a1bac3db81cd1b35036e046808b0112095c70e896912f22fec10b8f43133a36942a7889512ea0ea43458d8501021fcc254835306ae0fec16380db01a60a645db8777134125a67a1899d12d20234045808904ae38741958a9b0d161fd45c4889512ea0ea45cc8cd7127a027422d8c2914720e0469c866919b61eb45c78a310952223445386c1034e0adc1ed4a9b9e8626744b48b89112a25d4046808b0112095c70e83a91732335c195825f127a027422d8c2914720e0469c866919b628c4618888d1536069c7224b898cd630a24b4c125130225a43358b17106a26543d5872714e125a67a1899d011a022c04482571c3a22544ba8969134239f4670809d120e2eec3c08a4b171107360e6866d1c152f6e3dc883705da2bb25c4c3a9127a02745c44bbb99c20ea449e809d120e206c3228a4b17130ca45cf8ea292d30234045808904ae38747a1899d112a25d41d4897d130a1ac405580a9085225a47a3820712fa2614241882c92d3023404580891c3a10a419480ab0152029c0338065092e112c1bf823b0502082c11b890306ae2fa400e834107ee03444c481730bea35c244ac97d130a0234045808904ae38745dd8b890652262408b8f43133a24f404e8907072233645ed83bf12f2085c1ab80e101b2365c3fa8969110a225408581d71cd22c6c5184bdb9e862674046808b0112095c70e839112fa261419480ab0152029c5ed820b042e25e4140823b06fe0e0c2258105092e331c0a24b898c062e225edc329015602a40538ebf06ae0fec068849717f205125c4c08d0116022412b8e1d1e8626744be8985040e2e225ddc08d0116022412b8e1d1e8626744be89850bd617b410389891713302c1948b89077e38144bc4b89815602a4053814d029e041469f8c0d07012d5612b8f43133a25f44c286b100ce1c3c38b8979077e2fdc5dd47a98c06053a2e9c40b1cf5095e12b89a11e8626744be89850d62049405680ab0152029c03380690ba626643d48ba707f62d5438787170e2225e44ca83b305122cbc3f386fd1d361ff25aac257134226643bb868d1e162624610862b0d7e1af41328e5a8ba73d0c4ce81250ba61c3c38889950f7a29c22e9c97d130a174c3d58be7106e28e44bc844b13020ecc64145d392fa261478589890112022c0468257134230843188d570c56049405580a900ca2d543ba881d07f62e243b986270c423a04332801f107205c4225833b092e))) (q (ReplayFast.packedGroup 6 0x3c0650c8717139501960328f009e0b01947824f0780ca3c1a77ec0651e193bee0328f129df3019477d4ee980ca3c3a748c0651d211e9603287a48f2701943c94cef80ca33ba6a7c0651a9d2b9e0328ae69a4701946914d1f80ca347a697c0651a5d34760328d1c8033019400c401780ca005a00dc06500352526032894898f3019463c4b1380ca2c4a642c065190933c60328cf096df01945b74b1f80ca2c7a482c06512092a3e0328a8e96b701945ad4a5580ca295253fc06514fd0146032805094eb019453a407780ca01da527c065149d1e5e032879694a701945294ed7858e3b3a762c3f707e206f47624ec18b3a167c5334ea38e22086454282c706a53a8639287c309da197a74dc06500ce005c00d8019008e197a740c68b0e221af273dc0650ca2193403b46fb8d1a1bea737c2d7046d39b60328e9110560b641b64e0d80ca006c7064e6b8ac615942e64e6980ca08b474186db0ac63c32731c7f10705396e3fb8cea9c8b0194788401180ca3a641b5801105ae11160ce84449c4f0b6c16c836e99cb03cc1da8ce49c2f01943cb876c9c0b17842f485fd022936de032801b1c2d365e2f28d89818a0452679c1c519e535e6389868b042e1b0269fc7f90ff61c2467b830304a934c632686269a371dc43b582ff0559343e0328019002e006c46f4d0d8ed61dbc35782fd05591106032844110512cb6032879b190e2cb2675c06509ba28ac36a86db1966159416c807684831ffc12048158782211440a4ccf8b0212ec29b4cc7804214c41574cbf8e5a2a6265ac343068223e2641c62d0b363bf2520c1bb1481319638d870498bf06145254c5782ce0fda620c71113ad30e627585e093031cfc4c045af8c2a183c0d585ae9867044c0474c138382033a1c3c45b06620e1a5f3c10d011d2f7e1e989cc817f02fc0ad4bdd849e0a1a41ec45b10792eee3d689d8976f0b5c1f84b69907220d430782f10ae22dca5a6c68d1a192cde19889cc9633155c29c4a5793ca085c4dd4a4580e2198a520c0c902e126861ca8e24933b019400b8e6293332dc4314862103221584331480f81be203a4cac1990891264603280190036005c48549898a2a145c2ad84e0930b013c1454981809e0a224bec30300cf0194033497986622cda4bac25f07a525363a18d0e927b1dec619470b8fee34c2383c065031a01da32fc70b0e0d196e32d80730cbd24263f88ee891b700ac6bc4897805629023d4c34707a51d1e01e8b688d97028444b45df925a304a2ebc39f121115ee389894c8793162c68d43758e26389a129c7c51df1081e01f8e6a84071aac12941f38d5e3c520a3c4a70e8d049615d81f2815b0bec62b40ab83f23b5a054c0c91cdd029e3538e6c813b14542bd8518811b019400c8017003623c2045c0650032005c00d893a81132d34040c065002e006c00c8c9480d301941ba4067803236da032c08113221cc40328207131217f403384710bae01a41e58975011a022c0448e1d071601942f583290102264409280ab014e037c5f4820b0db60a2c260809d12f1019605680a70a2e13bc03480811322310405680a70a3213041018067011a022c04485d71c3a0e2c2688517065211c405580a900ca26041e583c9028e03440808357003a082c79543c9824a043c2ef88db0d961ff2101c067011a022c04485d71c3a0e2c4ce89890bda11c44bc83c9013a3194101406980d226840408c39132101a6033808d011602242eb8e1d01022644092806908261dd436b820b180d019e046808b0112175c70e87a900ce0e3c4ba40678f520e24040899100ce267439a8e368f53023404580890bae3874040899100ce267452289890e6a261409287a9078625d4194893d134201a43ba86d704162fa2483c42910591ea6033897d13391b661e08c9a80cf019c103898880cf261403389790db2268404089910e72241a36cc5ed0102264439c808d011602242eb8e1d015602a405380690c821dd43d48329132a25d41df828b0512082c11d835701a21b6465e4995811a022c04485d71c3a02044c880df17d216ec10584c10dbd260604089910e7202ac053808b05123c9c12e47a9811a022c04485d70f51019e641893d134201a43ba8981131217b4046808b0112175c70e83a704be02044c88125015a02a4053806700ca1b5c36a8bdd0462130400e8101013a037c4ba85fd0a2e051c2ef87fc930302044c88125164524f66418985120f02b40558be710861fb204ec08d011602242eb8e1d127a027448385b70b761fcc31f86431b120d5a2ebc981133a175c5db85d7071202044c880ab014e2c624c0c5d7071225f60408c9b1321175e0408991130226145dd8c83133a26044c2897d0102264409280ad0156081c4c485d70982134452b87fd100626545f38e8312f21c541228b9513321f9c76087ab13421bb432087ef0b65175e09280ad014e175a103c207010238d44c84981810226443988125015a029c4c085d78a32144c2eb84e718bd26060408991024a134452b8f3f100626545cd899917be3a0c4bc8cb51342081c401882f132a10bc22a82451a72260265ac97d0102264409280690eea320c74186d512f2130426e84d11312295c32087fd0b66200c3f98995048a2ea2641c0810e6226424bec081132225f44ce8a45131217bc4ba83bd193525f62f9897d12e9301e1c58c069843) (q (ReplayFast.packedGroup 6 0x170c28686c70ac2112c260870f09f61c947b4846508ce109419090151f6e3f141518a651fd93f167e28fbea02b39ec212833b14fa3a6416583f70c3602a42f14f698792142427d8fdb0c9e14344238f692029408e1a08234a0231fec3579010a02b11b40e081c50bc529f619d8a7c9fb70f247e3c73116bd30e60e0899c87bb0fa41ee82dc8d8f3f1c61c86c71fb240547e38c390d8e3f6428684fb1fb611ba60fc9eb183e276a810c39b14b5407e3fe8d01067e023a7e3c5c11f8d40763fc833d067e345280cd0191405406e5dd8a38a033393c5005017833606741b64fc7987213741e4850d09f6405c32a8fc6a02f158433181910bc60704314846f0132306280ac1c508dd299615080190d5e2992809c4090806273a808c0cf011d337669e8cdd13f1369e4f68a1f1b4e272a807c9e515ca27ca61ccc390792403c0e286191fc611ba807cc3909f614342f085e30fee0704806cfd908dd3fd621a83689873170461c4f69860a3da261cc3c9187213ec32885bd1f8f3f842f18c1903823f1a7f0c5e3148218a27efc097037a30643144fa786423f9261cc44b15820f245b88b5f003e18a40c881bd02e129f6722836c879317041e48fa718720f4452f8043008e14342f143c98b823e9c1e486c71fb230e41e8850d09f63f7c53e8fd58086178a53eca7d002d3cc67fa8622879330e47d383c91fc214342e48fdd0b82188a686cc2913c90f265b88fd51fc6328c31083c90b163cc403a8d0c99472dc465186269fc70c1469b8d0c9f4f30e47d38fe2a017297c7fb8620a013005c2c18f2ca00f30d440085f7018a179a601c33f18053ff65118a1f17ca272a7f1cffd08de02647f14f1993ce3c644dd500594821892801c43506d940064f589db06560f5a7ffc00112193ff604b8c191fa93fee19583fd07ad2aae55589189ff327dc72789f49f4f3e340b78fa71fef306425b809294af295c4e64bbb9776275a7facfdd1fe714342e44ff194461eb450f4fef87720da27f6c23505b93fae514838b13f1328e00d8017194613827f2c8430fd13b6676c882e9fbb031c7e84c3998723f8400c8fdd1fc93fa64f9841313a93f9e11182dc9fcb30e47f1cc191f4d3f860e28fdf837a188a7eec6af1fb13f6e0e085e29fb30c1417e876c9faf27244ba89ea9fab07140de86249fa7088c03b4fd1831a05c27e7c3d313d93f361958b269f971a4c3764c3998723f2604b8fc7813211ba708c50d1c213a7e32089fe987302641a08e9f07da30e435286d10e661c6c7d84fc598463ea6360894d13b2085c4e34c398b8230e2241c48309021fa274cc3b51d3130e67d48e9f07da1c3c31085330e4a1cfc1a084c10132112c61c87f704b608247e0c20b1f813f0e5108e4f14393f0661186c11f7f3ef441b4e079c0e28827deca150f5a284a7d4c7311f513eee5108caf14393ee619288470fd13ede50c8a1f139635e44ee4fb58d5629e2611cc23142a1a4c5094fb3942a284c5f289c29f63096c1044faf94463eb66578a1e9f570c7416e4fa996e23e9e2e086209f4b19042d94fa38652296a7d0ca371f3f206c32089ee9f3b10cc03b4e739006179a6aace730fea11846aa487983360674315801700361fe443c8f9d11be0cc45728c1f127623e41b483b311c2116c00b801b14b63e7a43cc0710ff206740c883f7055e01cc783844b0c56006c3fb881b106e20e43ba87ab0cca1dac29b807102ee01cc00d8017006e236445c83cf02ce188c3158a550ca23c1c0cd819d1322008c225846d0bda11c441c866b0cda3e7441b8821103e0b1c43c8f9f900623c243cc7b9146221e4525841d09860ca46ea8a6706fd3e763fc838907220da447c4f9b85463e6403b81670c52189c3328af11e0d3e6615187f700e63e527cbc5650ed53e5603b852d1a39315e19d876d0f1a33c47228c569f270c042364f918e222bb23d8c2430f621bb27c7c3230e4e0a22681c33b1a053e3674f8c190c4d331666285cc9f1713342898553097d3d4e03b84351ea52f7610f8bdc9f13158421a4f878ffa0cf419f80469f0b1fec1b54f838bf23c827c0c5f9184a03dc2e4856118f23a447bfc22906dd309607b8c249efb1a7c39087049ef713bc7ae4f798602095277fc7251dfd3dde34f871f19d53dd60b6808c987317d461c40fb8b9632cc07d4f73862e0a027b8c4f3008d3dbe4be87089edb13cc3864f6b951e20c27b4c2f90fd13d9e3e187c513393d9644e88669ec714d468d4e9b89e613d400b80468deb3a6c04086f50bd13d860cd80fc9ebf1aac35480429ebb1cb432f4f5b844e0daa7acc4eb0bc53d5e3e083190fcd3d5610081fb050935be3da8d6e9ea703cc1b44f518c6e18527a7c7e10fb60b7221ac437086a01da776cc351e0606642b180769bcf188c31081670a5a01da495c413125611e451b8b7905823bb40c18de69e9b20042fb85e099db10c46764f3d873a0e5c4d44b6f96de3cf47a5c82b1052195c7484f4984421b6a7a3cb470ed921064208d4e9e87087c1b34f3f905a20a479ec7a11d210a9e15380189e730fdc0de81729e6f109c21280769e5710cc793c43100ed3c56416882908661e92600c36718020db25b9c83715ea2dca5c8c2c7172101b6161806c9e270e4c199823d17513c460b98077037a10c414f83f09e1f1efc3e080169e1b3c2c4e1871514253c2e38887171389) (ReplayFast.packedGroup 6 0x253482c50638c42188c2aa816700ed418622a89f6a0bf1c94008900b0cca367c79688f1195e23ea82cca21142a276482c89c6a0bb161c2c5870ca05f40bc4e5505b91ce416610b8ebe9f8f11544fa46d185560fe224ac01107920cec3688fc70ac2170c73d8e45092a29f282bc9f31f7f11547df4fc78a1a3f1a82ac33b08463a62829c9f30eee27da811c4df14f93f1e368801107921c942e480f101f20cec26c8e4500ee0fc4151829f11f6402c4788fad8cca32ba368cfc70e761b42787c64114051b46392873109c214f40088b8907921b44796833b09821c3c39f8f0f03e6188434e86650ce6006415283f107f639747d690229e1f23fc01188e111e20244473803711b2242c049808f0d1617b43208f0f0d8216742cf88db0b76061440f5051940227bc5cd8a028da30cec2aa8b711c8a1b441f88c1514fa05bc38382a3053e3fda008c73b0021413e04b8fdca00b40142f2504b940241263208a1ea08f0db41b383bd01f9411640f9013139a2de44ef5033a0263cc44e640118e620042725c9e9144627dc4e38e4b1365408e8118a22a05b20e481987ad203d03260648042a05327b432089e0a03f279c22889f49f63115477840338a6600ca6b3c3310736359a1ebc3d907ae0ba414b4f318826277a790caa912293c3e00c89911f4a008a101cf65043502060408203192903160628042889b11344f74edd879a25c2715c3b306d535c63b582ff0ee1346651c89e49a2330a44f34cdd849a082218ac39106a9078676e814b077e0782166c22906cd0ac62c28c188023004427d850d056240b46e48b5b105e1f4c18a84d91ae23a440cc84431b860b346888e168ec711544ef4315a05a0c52158c0110792130415887630ac214345af85c31cf613ec39f83210e4a40a421a8cdd1a321f4c24e8b510372178a68cd0292086370c047833f0226033a66ec561086a1c945af8e7b06421cfc00883c919ba1f4c24e8499076a3b1a66ec56116be39ec2e18dc319ba14cc30c8d190eda1fdc7084d19886a0a741658017011a343c801836f11c20c9c1c48d6699bb34dc3b78d190156400a3b1c2b1002213043b1869d0a5a2dc439f850d0e4a33743ea87672052172407c80f1086a01dc7f3808e99bb00443b1869d0e4a1434296873f16e213042e4902901f203c466e47638e7e1d8a651c40907b11d8e00887630f561f043df8ca306a23cc23b1c0110e4a13ec286831509b217248208533054e1d8c3b68d118fee2d862f380c51a291d8e2e490410a660a9c822829d002e023468788e111fe0f4c7908d291c550a9e35782a70ed90c562708b7100e61884313876b1a2203243fb85e68563004426082b10ac22d7c2e18e7b0e7e14243928315012a2d843d58f0f0c3a1d8c3b39029203e3ec43fc808f019e25c408683cc9f630cf41118fb09e1f3c3c047816b06a218a2787c6af05421dc25b0c315108e410c3f482c905a20b4c3b687fb20220db408283d31b4e2d844f54315908e0c543e08f0f0f7e0064485893b11c2237c47f904b08060eb42288ef0862b370c3f482c905a20c54169876d0ede1fec299836d208d0ac639f82b0966f1a7429680952086188c0e180cf166e3ee2821c16102d6337659b8076856313ec28682b119ba1eac34e8b710b920d44311818d1482178a66ec2b100221c94284850d2086136466e85c8a087025427080751f710ac6008872505621eac3e08f0f0f7e00646db808d1c1a239c81cc2451f210ac600887251b4e14341e4904f09b2172479890410cca14cc82190490d5e1da4158903904b201dc18a8306a09f2dc46698620a09b27ac5e289f899bb130466e8665208640a61e99028a0971f046878be1011541263b69043054e411414e9047a0722642822c077055a03bc048504381f203c403b8dc312762f8446f50418c4240fc3135039802e36dc6878e0d1c3a239c8098db096c305c469d8b61205327944dd8a571b4a279a5b0c381089a27cc4de8b61139d33763118f310e0e031c59bcdc3011d0ac603984e10b9203d407c80ef19ba05c4478893b11c2237c2268a5a82e30ca459b4011802240b481c850d2082138403a8b710c4e01cc688801d05621c9439f83c904b206fc339817110521f4c81450419f1a35c481fc1bf1fb93eb64a68fac8023004481ec66509822d363878725169940de81b89e4a06326d42f78a04969b40ec5a68838a057116c4f64b4d88b62d32008c7250e7e266481590310e1e170c26c84fb0a1a38442f187f9020a40f41c48d29002234ea81ecc671e3140ee4f68a1f1b16288a5a6c9e5169a27a281cc62120562dc281bcfbd147140d64f6845113f53f0e2288fc2a06727a422889f6a06327ac22d8fc2a05f085c4ee502d8c9e2d7a0b8c01702e1369e4f68a25139627ec1cd844d1b4d40ae3108f31012e3062814c7e1060d408e7528a02a01f403c40f8baf18d140561db836887bb29941ee43c98e760f22532c33b20450f2653284d107910be617e82f905b93f0640185e08793299426783c88d8f0e444ea43c994ca12e425b86c70792405452a8fc1204f0a8c3b84fc1a02a1b1c1e48a550e4a13047ef8b5b08621c3c236844b05fa0be47e082dca04b2e6c4fc50158b8226622c6c58d0035299639f8a649fbf07147ef4fdb90061ff47e2c343068234527b4ca1b1f46271a532cfdb09ba0f247ed864f1cf6)))) (q (q (ReplayFast.packedGroup 6 0x272c37d894d175e2e9c3338bdb1c9e0b0c2a681891ce935ee6d984ad09ca148446688c4989f1eb481c4b7b8ae612bc2724a6d8e621eb4611870f1d0d23963988c230e1e3da440b8a6d132e259c4988a15143627644e38ecd042e0e9c3ba83c90d82313c2a78a03098a1d1c4fb884311ca0acc6bd8a5513d210a441848e5874e1e1c47288e910d603846f08b7b06ad1d1e10b83a70d821314766854f1b0a1d1c3db90ab08b242a2855c3a7183623943c3805d1d460cbc6c750a997221e1c47288e9183621ac01790a3882211e23a3c217074e1b042628d851c821bac3768835106e15cc0d882070e8e37a40124a6d8e623da4611870f14da27144eb8a131d9a085c1d387750ef61de41e48c4f14022d6c4eb89c5074e284c10b90a2989f193c2e6882f01a2313a851c9f5125a258c4c990a90f66428c41c84591ac20384208835aa1471ecc3da866d214542a64fa8835106e06c422b866b214724b44b189930bbe035c196891294db3da45ad8a6ca11b0ca43fa4a6d8e621c3c5ca8e4f0f5a20d43338d3d1846182482b908d14da11544de4a6d927a0bb42b98e4d08b63b3410b8a6c9ed31cc47b48a1f1432272c7f890389ed31cc438790a31ed1416641a86eb1c8220dc2b981b101ad3da64e389d9074e28546118ecd0f06286c4988967132e41647b4841b1772429e2318d9b8f6e366a851d0a3138a275c50990a5842e1bea851cc230f5a20d4332907d1d0f2ee44e14a6d840e1b043bc88a7119a1294743852114d941f65d7907d14ed42862738046a13f0eb41d789a2a13b279c3d689e8a13703c42e65099a13208bc52a8e28a1330b5c3c886a1044e3a442968d1aa12f27845e289eea12b18a40c88792a1270e444e8508181f24202630c28d18c14246204832b07a9423e1cd89baa11b2f944dc45099e6e189c3b085351f520fdc244844b06821422845c425059e0fc2844ce7b0c45421e29c8f2c89130d0c2445085971208bc52a50839c8a0fca840ce7b0b9941fe27384bea0fb18ac28d8620a0f705bc52f8e8907e618a473d819d0aae198a27dc95509f608c27a9c3b51ea5383600b8e0c8d671f043594cc99fb233225dbcbb7046141e629987bf0ed531ae2328c6a9c27106470950778832207a83ace891cf53f8660d88ad06210836106832d047e07d2297c52f0035291603a8a44969b30541fb82fd055d299650f89cb144a27ec4ee83ad1f45143616b84488a1323e447888ff11c20e6c7d144fb85ae0fd224ac6a30d4a010a1f1c01b02da18a21e4c011169a13ec2868fc0802300443988b7107c62d3483a86550a1a13ec7f080110e622dc41f1856109c22d3483a862902da2954218850909f60f2439f882b0fa61254532507580221cc45a68998a0e727e420989daa0e341a441b506f848a26fa836c9d916f227da008c011169a13ec7a64011899e00427dbc9fb143e2e6c511458d8eee27ca24ac29b0b1900465a683e30b7a158426e84fb0bc21fe43fb864f1cf60f24260870f0022125439f8f0702de18747ea9027053e0fc41fd8f371f6d3f560238fd4a0cf3cdc1518ca7046a0c8479b82dca05b09144e34fa99e6e0fd25a6c3e3169a2954838906d0c360f2433284c10e1e1344392873f1f522d6c8164fa9886230548334b4d87c615848378663033a41c430d86650792130438790730e4a1cfc5a68c151f5141ce268906ca0e341b45a48a2ea0df133c836c3e3079200442b0906d0e621382836c5610c363c1c2868e7b20da3a241a18d14a0db0d0414f83f8a0d719cc33a801aa07b0cec3fe4ed99db2341c4ec4ed99a0e36b44e34c6b863612721f1c3e3096e18841f184b7003e31ac81e86270d3a3b6281ec3e318d612dc25c803309a240f25a6c665169940b6816883498d70f8c2668c6a9e8f11544e74f2793a2085c4df4c6b87c612dc313816718d63c9c4174a659e9e29941f84c6b87c612dc25c80330d3a189c63587251e8d41a622a89f8a0bf2b0c4f94f4782ce3d1c82d84cd1e6d416e3328b369e8f0f2482d833b07e213347a38076a0b71cfc2688021046a133403b8f4f1e8f0a6c339801a98d71c946354d21872e0e6c4de4c6b87c612dc313869d02ce0f24635833b099a01dc72283f105360b245f7801a98d70f8c25b84b900661344260870f0e7e19947d44bef8afa162c3f44b37907220d47e387ad14d32b0c4fb40338d3a00cc6b8801a8c3f32bc4e343ef87de1dc21f1c73b0e7e2fbc1e4801120be29a430f87310e4a125428483e28c3f07cc30f86d087c70fec1f18b371e5a23fc47c905b11c12cde3fd861f18d50f8e2608d210aaa3cac690861f0cca0f8c1fc82a305521d9c03b8427033241ac59b900897df417c00883c917de329e1a08ca697df143400883c917de1fdc3fd83f302de34525f7c73109f61434534905f00220f243328bef0c3e2dc41f985c90ff22d821f1c3e31e8d348631383e70ee11b461a086d094d31cfc398849520be00446f382a30c4605b431085330e4a0f242608a6907e22c34532906894d3297c53482d720d61abc6978d21003141ae47c88e711e235e447050698faa0b7282fc73f20be1c9439884950e1e19942609067984620d472e8bbb0d82085c832c9c50f5a271a82fc7250022417c1a08731092a0f24260870f20c61cfc14f83f107f610c42128fb69f53308c72e8fa9205e1b027dbd0571f6e) (q (ReplayFast.packedGroup 6 0x1ab4012890b20f640aa012c68b1146231441a87b70049068e387873100c2035c534868b1146231441a87b90f6e20e422588e50e8623c42f68bc913ba3f3c8178bfb1b4a1dd42a784c520ce42ac6f381a3196d2f2622582c1205523c634588c5114623c25d9c64b1c8d29a634588a3118a20d43db89fb11e312cc012c0251ed1035e34580610e62239438788a3118a090c47480d7140e247c2598b17107211645188c1b11a242ca474cd590fd317b44c340d788e2211c41a80d70f5601d43c6852d0b321d1e7dc87e905ea1dba160c43506761d1c51d40d788e21a2c46288a30e8620e406b83750581217e1f9874787e2059c6a340d788e2090c34588c511461d0c58b883901ae0b06856874713b9035e259803480c32394387866511d2035c03089c514020e6c42f89e705822d6c4fa42c18cda24b44b189930e8611c47e38bc505822dcc10a8ddc90bf1e2c5f682a30862291c24488f10d5e0d0483c8cc91eea0fda160c5ed0cda2dcc41b830b1bba0bbc650847b1b82083c136867b0096217442f89271a86292a030c6650e1e0184488894712ee26fc53489bb0f522d6c4de8455178a1ee41cb868b058201b45c886be858319b43358a3110fa17b41608e871afe017c004826101c6375a534c78b17da0a8c2188a4709122384357834120f233241fb816d1b6d0b0641b87b91462306c52588ad061e3282030c39b0e1e0184160831196b627ba160c9870f16205c3a18455216202ec02f853d0cda261c34588c51146199441b8d9b13a23a44417862b04c226ac2fe90ae84c307542f98f2f0d0e151c74040bb8cda090c34588c50cd628c446b88bd11461e1c5258e81150a074c26484a50dd61bbc419826108f501863c58061014a028405185ed16b61a1c4c1862b179211f2030c70f04861a2c46288a3217a0174030857b042a0b046d2826f098a19ac33685ed1b1e306c2cf885d009603542da867b0fea02ec09440d791d21c3c06b899312c624b44e28a01143e4124410866b0cda17b440f87810f060c44534839b04d3377441b82e305da09a2534c20f0d7616ec2d9818517650c464b1899318360c442ef40d791d21c3c06b8911128e25dc4df89cb0cd619b42f68641096620845ed87831462306c85d8a6914962dde4688d4881af23a41cd80d694d319ac33685ed0c82306c700881f062323445bb40d78e1e035c188899f140e29a42bd821505823aca188d0bf06ea12cc38782430d16231445190c10cd619b45188c1b1496217445688d10c8e0c442c8881f03021a1c2f9804b20de09b2860c375217b1c3c534c2430d162314451866b0cda3a1c5348c3081af1c3c34588c5114642f44cf80d7140d42f685e90bf814a02844c385ed0c821a1a85ec37509661c3c121868b118a228c85dc66b0cda28c452590b98c8e105c40f50b78f562ee2121c2430f722bb2856c44b206a0cec72283f1194e0fcc15182330e0e0db26f9c5510d7936ce122826c9a8f0a8c03b4c71882e351c40f44b38f0212cc74048c5807e00f437740258d1641641ba88a3042e29b43608a4b170a219c26288c5215a249c012885098bf25ec1d38e4c91d3199439888e51426270c4748c5f13ca2d6c4a889f298bf1e2c5f682a30862291c24488e70d5e0d0465390790d660fdc0de801897db29546f348e9943227fc4af898f125223a43f78b6f1d3e19ac33685ed1042207c2d985b514620b1c2a78c5e96df1ee443748e993fe257c4c789290e861c3c74f866b0cda17b4410881f058e2ee43dc8087186228c44748a950f0a42b42a78df294db106c6384a69952a42b2472c7310e1e308c4728a6d142a271c6d98a6917da193c4828b6f13ee1f6c5f08b8913d12fb65118a1b106a1ee458b893112ce265c1ba8011184a26cc2f98c7d1e4a2e5e3228b9680231c3c2608bed002142ce52585910c8e074c3414a69938e286c50a8c2321662d6c53450b585962e3a859ca03144620e441a87b9162e24c44b38997068e0dd482c80351ed317b4410864118fa388c76b881e806b322401a4db394da271c50d8731142a24c44b3899711ca308c3878db316b627dc7b480d714053da63278b6f1bfe1f6c00840d7875a19b43358f69106e1ee46188a95215a035c858cb910af53da61d6866d0cd620cc22b8e411d0e30c42bd821505820b1c430826f12b2012a6d9ca23138e1c3c6d9839b0cca271c7b489c70e1e17d4857c2450dde0e1427181050bc53da63878e5390662ee26d9c39b14062f6c1ba893112ce265c7b48db315ea19b47438087041e08fc4588e529b670dd46d94f6994062f6c1ba893112ce265c6d98af51ed142b6006823f09ca1bba82cc4c70f021af27b4c2451e260e140d780d69b67280c4988967132e20cc82c4a6d91ca1cc43878a6d138a284c6d98f69143e37866f088389ed324b44b18993068e1bec4a68baf174e08542a6818910b222dc5c2883510721ecc6b78d5f08b210726d9ca130e1e18246d98a1f215a308c5098b5b13ea37845008f131ed142b63278b6f0fb642a61e48dfe9ed320dc3da80311ed22bd449689631326341c262885119813da641b87b515ea24b44b189930ef63a1e33680d69bc32d6c7e34db3925a258c4c986fb129a2ebc5d382c30a9a06240318b85119e313c53b866d1add313e2b78ed294db1c3c3d68a6d189e20d46d98b5b173626f26d9c9771222) (ReplayFast.packedGroup 6 0x28644af898f125228f44f988f9146e2de422b867b0c8a3cec85d40bb80221cc44728025079228f405d88a31072112c3ea8d0c914728f421a86650bea37fc2e58e7b01e20c840d28fd50b8f0a847f341a58d5a14d483f40bb8e6200444728025079230944e189af076228644af898f125228f44f98e2513ca1f5422588f91071004647280250022193c3c590a8802323940128a3d017606943ba878f19e239ec16083d30022287c4eb89e7146e14244fa40118e620b041e98e7b0eea1c3c34588a30a1200442e348a3939a3b344dd450982ce1422160ce7b210203e47f941a581761cc44728025147a0f2416089c5143e228c1e989d713ce085c1d388350f5620e4030844b13ea363c20981a506b5228e41c844b0faa3442160c70f0e6223940128a3d01760f242e382c11396228c1e989bb00c320d43d58060914725dc4a38911184a268c2f98c7d09662f6c58b8f250566420403b42c18e1e1cc44728025147a02ec1e482c107a628f42e3847118be20d43d5806114ae27347e783a704861a2c46288a309660dd44788ce1022e21ac5ff886680c328f40308dfe85831c3c1e485c7184a1a2c38788a3118a090c41c844b058240ac41c844b058223c4608cd590be625ca478c37509662c5c47889a70be631f479245c78b8e24444a38977139626f46cd89a3184a34f441a89b90f6e1ee449584b308b2247c6708a4c8b8f1a2c6088d3d106a1edc3dc88a318be231456189cf13f6085c67085c71cfa3c9443588670be62ffe458886100962ffa608cc25182136de2f989a898231a2c45188c5162e20e422590ad0faa12cc1ba8db7130630444ef4db797c225fc4d38d9b97aa17cc41a86470c8a1edc3dc891f1e49363e3158e7b103e0a8c1fd8b0c8fab0cec722885e817723940128a3d0cca17d405d878f1cf6422438385c881771cc44728025147a02ec4e285f50cda19ac50f892d12c6264c1e48d8f0faa279c1e98e49184a32cc2e289b100ee18ac1d882b310361e042ef8d5f1c3620da3eac3c90cca17d451e83dd1e6e1eac3e987d50f7e1f0441b808d08962d440b685e51e0e17126c7c8e5004a28f405d8a1f138a27d41d68d8f13ce407c2018ef09b1f23940128a3d017627144fa83ad125a258c4c98fc711f128f63c6852d0b321364326856681772394012866501761e3c73d90890e0e1a2c00885cc81770f2439888e5004a1c3c05d89cb147a17d4336866b12ee251c48884b317b628c46188a951b1e26ec7248a4b19660acc03b4d8f8d160f743d58aed106e1bac65bcb7b06ef0ddc3fa4a3d92ee251c48889bd0966247c5ed90ba81770f24345873111ca009438780bb1b1e394c34588c5114620dc51e83d31f9e317c4e6837519c219b46cd4a3d906e1eac121868b118a228c3328c25196e18ac73d82b31bae36dc05280a1147a25ca6ebcc250cca26dc2fa83b1215d36de57a84b3103e19b45188c1b1496234472481810b2228f44d34d8fa16e0f7679b866511d201846f383210546370c7f640619e6e39ec030906706420f7205dc70f04861a2c46288a30792009405d89fb13060dd4259866b0cda28c460d8a4b11a233843238591139e207c6128181135228f62f9868681770f2447280250e1e28f422a83ad0d162314451883721621eac6a480bb07a63f3c49589cc817719942d38743184a32dc31580ba9a930284051847a996f188c1e8909b0b9a410c7e840bb875a090c34588c5114632dc4db8261017532de25990ba947b0eb447287310e1e28f405080a318be11ec722833b0896217a51ec3ad0e1e1a2c46288a308aa23e61e488e5004a199441b87ab11d228f41e88a5f1bce370c47c892b121528f63158e7b05461db43fd806107f6207c53248e99c8a0cec6ff80619cf60a8c474876e804b1cc403080251426378450f8a01125a258c4c99049062317b463e8821106a20e442787810f060bc4792402580c21cc44728025062228f2650cf2b17931e2c4174a3d96b6417a219c3d313c90c463c583c914d21c3c18889bf0bda10ca2d8c0171b6d10ce4bb894712221a2c41a8b170f7228f4315863f0c8601ac79283d3056626ec03b8433105d0c463c583c90e1e16c4561831091d318741fb45b194d22b0c474868b106a1ee446285b094d31e2c29685990ca6159a2d8cb1711461a2c3c585ed147a18ac31f864300d63c942bd8215058e36942d88a6910863daa534cd3d06b6273a51ec6810cfe00bc60d88d10b22131c2a586bc81af217c6768f9c80d73a44417402580c21cc40128929131e257c4ff8a191d3e17b463e8821103e20d458b867f058e1ee42a58f24804b018438780251222251c4bb89bf139617b463e84b310422f6c58b87831e49009603088e901ae01844728025140e01ac4f748f189660dd47248b171abe20e2035c92112ae1a2c38788350f561edc259801106ea20e42258c1113c223c403980750f1a14b42cc8f950ace07cc3fd86ad0c56008c40f816f00d523c64ab8921106a1edc2598375107230444f0844b0582274467090a6834723442c8402581ae1a2c03088e50e1e20d43d587b70f7200444628a69004a068c29e878d0a5a16642b3862b0bda1a0433f802f1479068e41c844b0e1e23c4339867513222f244ee8fcf17f63cdc154877516190096387806101ae20e422588350f5623940d1807300ea14f47ca87fb0d5e))) (q (ReplayFast.packedGroup 6 0x20041de86230bf602a42f24e93a18e2782593c9e113de274419584510c4605445934bf1a1662a8a5c7d0b3108a2fc207ec0c7031a03f2222cbf3108a11143158567143d2d7e1e28810888b20045f988450c5642cc2fd85e11022138c22289e5219a0eec4dd8713048a2bfa222c801216617ec4088bf3108a18ac8648801216617ec40885e1148a2fcc42284450c560eec7828c9309ce2d7c74987df0fae1574331819b202e3a745c781fd0eda403c81d50cda192432e82289eca1930f4c1e2845b208a26dc4fd8a8713b9431e2268fd09c430e5471050c58e262f92861c5650aba1fb2860c3d313cd42fe180825ca17b27b44db89fb13ba40d45434cff8d4a33fa85bc2d105a60db27ddc0171f7542ce39d8010a16307dc02250af88b62782856c7ad140542ae1c689daa1531e9c11286dca14f08bc36e509593de273c5f489a8a103161429c507b83aa26ca83ac39713ed37ce2a68df2a0e7291431147d587a2291429a83d1212a1f524aec53312b941c60db81c10299419e1d9821f06dd40961d98ff4a03b0ecc1b44f978a5a3e5a809c31d092d3fce4a88a1c9fdb1a8483c4fe78aae18a27e8c9e120de34e2687ce1d0812343a650c42b19413f0e67890789f77006400d88e69f73186c83a437b8dde0dec3fa4f9d9e1e288a7c4d00f20523a7c7878777097a21244f74f75877e127a43cc01910f13dce809881c80671ab429a803296eb05bc5ba84889ed71fe41b44f69821e010a65bc66d05da216c4648cb692271fcc4894f638b9217144798f8c9e9f2e6c4d94f258be62692783c2fb03fe0972759c1a910753a1e0b780929ca714b47954e4794722c1c4ef4e1b8f2e20ba6f0c22900ed333640e8349199937762f989b69baf17f46128dd7099e40726ebcc251f063e2474c4dc393fe17c44d74db9849a3dca481c9030501366e1c88ba09b330aac1044d8f832606541b44c938ff2324c80e4d3d816e0392697c59f01c5343642188310942077458f45098f1a1422650c29f04463d3a62fc34107ed304e0e28db897ff0bf41f94bf985360fc221dc7a3087620c25e3cd990fe9004639f801094ab295430c861b14d310c415190270ff60fda52bc3fd074611da51ec6c10a9e1e1a0c1c1830531289e3c186bf0586207247fcf3710bd0d361a685b6804b1e3c01248e9885608a419d836691cb39f45c242a78d5e41e415380188fab00843568f62854f1f0415345d78d5a14d44ae456793ce2b944fa45098a5a07ca219c52d033601da1d5c64100450b061a1907b1826005a07fc1670c5101867e38836804b10ac18f82a304520b72008c0ff004a1e8c52a878b0fb6004477c806081ff00445128731142e03fc00880250eea27243988a17143a1e3c67883ab05822fec4ed43ab944a1dd44108a0481770eac5da406193d63f0c5ad89f8804b01845ad8011143a00948128a20804b01845ad8011143a018401289f90ace004403083c914d202ec4ed89c913f2287483483dd848a3b9205dce9100d620ac52a87d30546370c5238432804b2d6c33283c9034a27244fc802517da10c4151848911fe329c1a08dc307ee05b449740618022018405d40ff9f76199450e8a210f5a41f205dc9c90e1e28745f28a2080c3004405d8fd707ba1cc400880bb1392285c4ed82170bae03fc1e4806087bb1cc400880bb0fa903fe51e8a25079219941e989eb01fe0f7479b8509194e289a1eec3dd13b5175e00880bb0e620f2450e85d711d20f4c4f58af111ca289e0d288ff12b305bc1a1907b15c60fe433a82a9002d23e635783411a5d23a639880110fab27243ea8a168baf281451283c9142e1a2c4e4870f0cca0f4c82c83750cd627ac0d280ff0bae142445188ff11cb07cc653852d1e6d228e1a1907a8baf276c4cd896b126a27e451385d68fab276c10b8a2507bb41cc1ee45d7925600d622b803487bb301c4fc40bb80220f2405d83dd13d6175c614474780c6292c46a8a310b222f1a2ebc6650bea06946ff901d0b9639ec0788fd50d5e0a841118dc304121f0412d43dd947a1f542258839147a23a42eb87ab20e102ee00887310792285c50e80bb07ba27ac6148011143a1cc450b89c9144a281434580bb06ea0f241ee89eb0e1e41644cd896b126a19ac336845b15fa28c47248a4a87bb0cec21185d715e21f5451d83f10a5a0f740b682a90d5a41e400d45d78cca069407f85090faa28ec29683dc8a1311942338e0c81ff1efc2cb84eb01fd02ee4e489f9017614242b3cbe113d5142657887d500ea14b42cc8b47108e1d1a219c48911fd02ee51283c90cca02ec29685990ace18ac0d2862907ba2b944f543dd83e605bc47f40bb8cca28941ba8a0507921a2c387866b0cda069482c80250faa2e0c4cd896b126a1eac3dc8a31149605dc03b86631b86297c47f402592a227aa008c73111ca009451e801101761dd43c5878f19e2286473d82c113aa28dc62d89f30a12279205dc0110e6223940128a3d0176193c0358ca1086502ee1e487310022270c509895f131e00942d388e50e86286405d89d507a60e9c4f28ce107ba20d40308b1710721ee44f98459146228dc2098b7910fa235c322878504260c342eb835b12b22fe21eec731002202ec472802507a627941e48a3d0cca228c1ee87ab106e112c83388f19cf6379a451c7310022270c05d89d5074e239401283d313ca) (q (ReplayFast.packedGroup 6 0x1ffc3918ef9114643ac5758fb5010243ea089c7c30111020677c88a3182e1c8c3ff8081192a2ae4522811309d24392577caef18dd43ee77c88a3182e1c8c3ff8081192a2ae487d84bb07c618a43e281670e0a198c17b85650aba1f9a64ac045008e1c2255cc6210c4605b487284bb008d020645180810f7a33c464a8167157143ee77c8a45182e1c8c3ff87090e061f144be82af02da43e423f83f4a1f30cec53c4fb586823ed2879c01b0032010a875c6a90d56010a297c099012e14bc3104f6f86522752040c8a31dda311c00d8019008e3dbc0404d3f89d234fa872c70912fa1c0a86cc5850b021c0a585c93709120d04048462586862c2a1f0ce4507c201942ac86248b1b418422a858ca1671e2435086b2a15b3cb436a90798ab201da3afc3290ebd41ae01784789e5b1b6c16c86d49ddb372c0b688a30da2023a6e5c095012e42ca67fc0fd06d9305e7a080ca97ff42b45004103868605bc00b80cf126e06640814b279262259c4cb8a4c956f24a44af898f1499010e02380430bd126664ee832913ba06b44db450d8782211455b449584ba0a22089c097012a05b404783e3055e155c7d440cb8226032a0d2c9ed164e27ea089c73b0bf62004408811306763c141de87fd034a12e427584e721e60d7e19d87fd1b42011c0b790790cea177400b80cf06c224da0d2c3bd067617ec40086a119fe1a8c8768d150ce619d40b78017126e39141af90d8822717ec400873b1022044c1e381a5092a416c2fd88010e76204477c89990bca178409d84eb09ce372c2cc853921c9125677c873b0bf6200424a86730cea14344ac8d150d4613446c049598d4a305a286c34302de043c00b80cf01ce2c4c49b847f0a1a3cb460c8c44926f2ffc1fb44958bca178408784e7092a305c68a41a58bf6200439d881102260f1c77c8fc51b420694332893712b2345249bc6ad0a6a41ac3e08936834b26642f281a51ed1044e08988010e7a17ec71b90f296eb1ddc4ec411390021cf42fd88531c6e36845f9883f0226199433a8add12b32bc44ac4add9a2a045456e4113a1d63f5452f847f0bca43ac7ea811312b20d0c5ba8eed05fa122287bc81f103a3e743bb8e9e9b430d046d050f5846e3fb2879d05b21db17842f290eb09d643b27e2c5fb1002433c2b684d11f8943c61c08c670ec520ee6148763107538de1e28e36a1df27bc5d089d0a1db02a458cc6291632188a1d0c5ef074112e628a84b913112e861c58ba0a1d717842f284bb015218a2874c5fb164b1d0440545ff878a17fc59244d589aa1b525bdcb7b0de5439e29986268cf30f0c33c50e58c4218a40b38662a1c342ec5614c57866a2142284c33b0d5e0aac8728c570f7e00640b683f70a12391283cc16f16ea43843144eed82de11b400b8eed07e6019483c50e58f820aa462b50e3a16a08cc16b8488a1c314b472250df8b321fb26ccc6a10676089c6cc50dd80e208bc53f50db9c8a01dc0b38b4c990f1e7464350d98f3a136c62250d78e6e0eec7344efb8676391477d8369045e03cc03b50858d421e4484290d58dba0f2436b50d19d120aba42ec85d170a012c109826ea19f1cbc6fb4961878a2582863c1d10d01181e3038b5f8e822d7a859c53507c542a629a87729df320fc77c86530caa3cac58f882a9f8720e441a844b0f5623e2577c73b15dd03fe29980ff1f8540ee04a816d0c4618a42ab847f148a198c1fb819b0582404429c8021055d404629a82ab011d40261168ee91fdb0a2c14382f704b937de3508df68197334c0654feb863a08ac4c24b218b322c827c0c0e10c8616d2672c0e10b6933360158ccc918f1ed446341e1809e07820bac01d02e91bd640186f4965b1cc45964a69886e33923ccc79914d13d4635690109e230ee47c04edb8b363d42711c0651db537ae6ac8e2287430e846f547479ab21d1a6b0c7b31ac10b060b782c083c3180c0f041759e2205d27f0c0a31fc12d3619d8b4c8deb267437a4e6d80ea39b2672c07119c93e9e3888bda9d0b0cec7424975868e25d2121c71304851ec634987b0901f17bc4074d3f804234fa106c69704193d6e3d18fa699470cac6514eeda012297a76dc2db1dd932fe4018cbe9dab121c76a4d1f8d5e347a769c471218d10ee421843a989f1a9485445418a82313a749c3471fd5376e19e8f5a998f02646634cb58a823b4a0d9c33b1969062e0d9818a95af12dc76d406585b601924c2c3bf13092b4e05080a308f92a1e3c88dda9013115c56b47d58f123fb22b3c0b307ad11164128cf91d21032e5fa88012166032c2fd88451015032e8678ad31012200422290b3019640ec85984451002433c569880901962a1c1dd83891d26159a065c7d501953a4e74990d113be2e6c4f450d1a1a2434e3208ae4a1a3116c7fc4ad3900242cc5694a87a19e43444f689fb13ba3f3c81a8a868197179435087890ffa1b5c06581fb1fa943468648921130e255c4f789d1215e2fc2867cc9b08894336774822d05160a1c18b825c9dd3089c77450c7971e0e544d24d719ae202ac3b8504b877a19e20f1c19f036e078a710c3c50cf12fc61c5892a971f0e2c1c789a8889b27bc2268e20888b2e3c2228567943e412c2b3444597e22e3c22289ed13f640d486389dd1f9e2a1e54383c5136d431e4f683bb164f25444e5444597e22e3c22290c7164e43263209044a18f) (ReplayFast.packedGroup 6 0x13a461b869f1d6243ca05dc9b7139627ec05d89ec95331c8c34f87ff192a2bac54c8ab90d3e0cfc86b809504a92a66391869f0ffe2a625d2cba51e620d524cace89132a0fca6f0c81b103e15140be8ed69b73342c3328b0f020a36e2584cf2b16120fca6dcc17121e1364649b846c984f18ac7814bdd8682309a166c2cd00ed2cfe39e883f1b212c261a18ede9303211458446338c66431a3adccad142218b450345d99d721a643c2444f9cf20cb43c282738d361fd211bc0651e95039e02783bf225a0c8c7c7898500ce076c07382d905960b5c13985fd20e1039e027804506460efc7c78985049e17640ed8077046e039c85884e909a2144c2278f75094207040cc8144889f1f7c61740e7877e039c22745d980e601d42cc823709b62c4c81d85128b2716642c987c30ac61f9a25cc7fb097d01162fe8044862f0c8c4c0410d877e013c88c8288808b04341df804f02962ce407481db008a0c5c2ec85e309ce3f5218bc045021a3d62022c04f008a1cfc6994045821a2ce40ed804f077e052c07485d92142013c1df810d1672076c2ec814b01d20c5c25c80448bb3087c6dc8018808b013c1df810d029603a407b870b008a32fc39f90cd131112e6010870b1ce6179c400867700223fb47c58de0892b159432e4317877e03cc09cc1dd0eb5043639f81110bfa04342ec813909d6267209cc5fd0bb204e418b8985043e043c27385dd0085043608685fd077e013c07b80f3026212e406284950ab7139c28a44b98042087c7748b3f003213ac4c44495818a133421a8077063a1252086c5fd077e013c3968bdd225a04344ce84ed0bb2145c28a80f7018a15fc26884b914e1043639683bf009e2f742fe810d0382076c047875b09d203cc28b85150ab644be21a901300ed44b612883170511164e27685930a25125624a87018132025418b828900d2125a2ecc3bf009e1d6c28b851503ba156c19cc4351efe01da09cc3bf009e3dac09c8289091617f43ad41398bb20efc3fc836b04e2087c7b59025009e076c2478339009e04e489682510e02019c2c98516a25b0974181855e8bb30efc02781450bb21d6a227c10d03b632f2185c30b089e3702895c3a9065e034c1ab4c2f8d3e30ba521c0b5030a290a894c7350c02396a74ac10f1ebe3dc474a51278c9e19a44f15125872a26d2655c78f19561f92891c22f0dad44860ae83d69d071c8474148fb8036005c00c88faa23f26f41d889a8a23b1fdc86a4f7583b63dd2823d017208d35966b280e2963305b458c511b8f3e1f9a879c69f0e361c0a7cbc5f30bda26aa6e6c1111b99379e00b90f283ff07fc12a48799dda26443fc87f7190a0a8c6f388791f2e198a88cc98503ee097288bc6ab12e1445611686dea2270b2c157511181a2340a702c01f1c09443e2f689e098cb1a7c632510d84520db2702c4e71c0917460279008893f29fc1158076888f1a9c39585d0832b126424f8f37086a0b6c0ca84469b630ff46d84b258e5a2c92885c12d12e53b1e763849ca1d743ac3144e678c06399a884c4f70fcd441e0278284a20b1c9400851038e4a197a726c97b1c9a25da1e5c285050e0c741e5510194322c7450f50ff87960a0a87ece931452276a7a4c7391e9126961c8839d134943ee09f8510a1f31c7c34f8f2ca1d7160425d8b1896730efc59c50d986763ee22a3c54d0a8e19fa868ca230d1a2862843c4e9097d410e08988f09fcf0f4431086230a5a058467890429fb71a847964bcf8b1e2f3a112c6a5044a1b5a7bec3b91cd13be650c89dd1d9a272a367c16b163109ce18e849704e60b721e4c6cf07913b7e1a08ede98bb076c62e4ef79442285c3bb8a249d0f09447be4b2584a2197a54fc1d308f129e619d8a7d08560b2c1fb49618c0a258251ac0170036010249dc6a119d520363008b248c4b1cd454f45d5867e29e22e8c7c91ded14963ff8a3484ef436425d90e482071f243b94081982e020429286a90d561a9c081816d038a2d9a081cc170e46149404087ff04ee211454e880d1016174433985d5020517467af8a8a84ef3be460b87230a4a1a9c35586a90ff6020433287ff127605bc63780990f8a24dc13b85d10cbe01a431245d18bba17440678361102109de13b847f210d04ee34f87ff09de17ec25c85e7102204ec028493b8d561aa4561893a98df11b41f0462585f618925b3c095011e0d0c1f04aef89d21c2255ecb6700312ae627790e48a4b020433a8c1701021ca43ff8a750a4a439255ac45513f529d62c3858b0e0514962e884f31fb50f8686883f885ff0bec17f870482270a8c3c7876c8103305c3ff8ef901021aac35390eb02de297c0898629148a02642928c6e822705bc55c8a5e8103305c39187ff14ea2d9c04080970225020660b87ff0e4629d45b383410102112c451846702da2af455a8aef1d0e391421583e10b320c947f3903b8dfe1f9a743c341003a0fdc0fc9047202e188a577c01d0776087c5774ab58e461ffc55a4abd94ea020477c8341182e1ffc39188a308ce05b42258e8707ee07fc55e4fe78ffe2af2743c47f0c4509de039827694eb305c39187ff14ea1f0c86c87030c5213c47434a759df2020460b87ff0e46228c233816d089629d43148343011e12ec55a4c6f8cc60abc0ce8488984f0a7c1fb4ab99fce309a53acc1721f240ea451d0e500d229d43824081982e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdc033828108960c8c5168b5b011a00444c887b7050a0a246708c1b0416008c1a98419170a14f4259885f1f761fec3c48b2285031eac1c0810706fe2e7c00d8019002e236445c803710722bd433286f51bce02343fb8d551d82410c011414586522e7c00d8019002e236401b8a3918ce116c6148b991a721eac66d8af50cca28c437a888d114e02340d38e4f048e0f6c64082b9052d029e70e8329002e006400d8041133a019c47b80a7077e0fec1a9835504160344140848b0289029e00c801b002e029c485831d1c3929563968010863b23dc1df809b19b2112c194837f0702006c00c801711b200dc41b883915ea1eac3328d4d0dea02f404686e70fe9029e47b8e1d0032006c00b804711b200dc4ce80a7089620dc41c8af50f56199433685e30dea0ca41bf8d4d0bf2023437380310045029e70e801b0032005c46c80370652332c05388df1a1e2a2c51c845b06aa02cc60440a794aa23dc1df801b0032005c020806707e2029c157831d05960a02545c01b0032005c46f8d0f1901029e3a180190036005c52a88f7077e387451a88dd08e2238402083f110be0a8c29e852d15161a84053801121e92a2e15182870036006400b8a8b11e21ff43328b471f352a2e1948ccb19c2236445c803700460eac410881f0eea10643b58e010f5621ba021c7f90036006400b88390cca010a52ac7f9064e005c00c801b1c3a28d446e847116b626446708ccb1bce23dc14380190036005c0238037133a199441a883916960bc41d58a54946b0a1c238801b0032005c01b86090cd22b2433b883508960bc41948ccb1852237c51a88f7077e2a2c485842901352a2e334863119c2295642786cb0d0128d600c801b002e011c4ce8e8f004617d42f14a2d8e4e36d2144c01b0032005c020806705120a141c483b3077e082c70e88f706522fa2470c8e10032006c00b8047133a2a2c2fd8c170cee178a470c0190036005c40088e091ff18044c048e18bee345243cc45517e11d7600d8019002e26740238a928e8f2c1c045470ba2522592143c01b0bd6005c00c828710023452143c5eb0032006c00b8047133a39cc14385eb0036006400b80110cee3f52143ce0d0bd6006400d8017008e01044ce80670a2a17b47ea870b0046023426e82868e171c2c40187088bab006400d8017008e26742e4870b1ce63f542e28d15011a199426f87f9185232bc46f88fb09f23cdc41a88390f56112c089870707e513e6561808a8923210c59d418b9006023421183f10fee006c00b87ab0f5a23ec0c58f9910bd062e51d842302e6062c039818d165e14dc53e90b50f121daa244c8f110f10c4600b80190036236445c803700460eac18842878cee383400d8019002e239c34587110982236445c8037008e28d433286bd0d8232bc6148775058a23ec46f82871322122456188390bd6022c2258d1513121fe426c88fe850f082c00c8a351c1a006c033801714aa2e2470e8391042e238414282870612124404584550eb912462148491106112262598c7d1f4e2c5c5618cd90e8e38020d2c3bb18a102ee40081a51716305c04090bd1e1206945c58081217a02ec60b41a5891241c40d244899002047c244907b143d12264008b5f0dc227ec4db81d5217a17547db89dd13f60e2c22a84f91606122227cc46b0cea3bb2244c4f909d636844c882a909122b7227cc5e10bce19d433980a9133a2dac49b41a58bee20040d283c7151906960d285f70e5e28b20d2ca1f0bee20047db81a50676368467d84f9121603c4841c5cb0ac230d2516cceb0d461a9426e8a2d121513e62fb88011c8a368427c890aa0f71ffc2869071980627ea81dc8030bba070c872500f81ba16d2803c3bb15953d9e4318df502223d9a7f6c7f307520d527c7c4390f360bca77ac56106da405c2e1865c91d31fe484145d989ae173403286dc89970ecc474444f8b362a4440d85b3058e06142a78b8510b2018c44088c111d6132c071834b089e17643fa44cb801602d476884ca889f16cc2a78dd5089e292276dc00b01663b6c72b8beb8ade148a27cc33b003a03c427c85cb0b923a742b0837380e21982185cc510776205c05d860106e63c141de872317d62d142778aa71dea165c3eb865f0386401c034867721b20c2a601cac7168913e68718c028617214c27c87230ffe2a7440d900f0eea2e0435387bd061612ec3b54f758cd228427acd07b13ed31462fd8c509e63183c3088deb1bc1214e39187ff1e6217ec42944b58d5212d2798c62b10923cc462883bd186a03c477a4f318c022122491ca99107112d625a8eb4909302ec2fd892281771c8c3ff8a9d01762e2c27c87230ffe2a7479889f313de13bc5c0884913ed3cc639186f91e62314c4d64f318e461be43ad80511e623d2e62989fc9e6307542f786870b1e2faa5c5c9fb0bab314c50840bb8e461ffc54e84f9128a020405d830b201e27ec561844d8cca1492185c7230ffe2e043538d010baa011a05dc7230ffe2a7404086f920521d8c2268a07136e272c4fd830b12de24e44cf80bb19b20ffc57a8b8a889b190422689aa9dbf0fdc1f881bd125d3ac63d58e468ec7116c3b14ab9941228443bb8a0c953311544f844f98ffe13e48798a99044e36ac3e68bf289f32ae434f87231532089c36d87ff09f2202a55cca99044e36ac3e68af295332a643ff872309a2) (q (ReplayFast.packedGroup 6 0x108c2338169182923663538559199e2362470c6c51251237e25c836691bb1fe41b348b988ce0fc23e4c7c9002d0ce6233801684e3011445c872d1006210c21c809307662b542b28f6106de0da483383390ff63dc40cb870904e2128245cc84308720ecc19f8b4f06ce03b416c80770aca2b5242bc1c5185909de34f8e688127024c0ca85630aca426c1d98277059b093c10f872710ad09de04981950ac6156404780918d52421a047c08f012106561d98d2b086a0b32049c7fb0ff20cf419f872d192a133c39687f9067e0cf43fd8c951172241439683230ff20cfc19e87fb192a0ecc21a84e9210e1c0c13b87cd032902460498091002d065625081b7032923663ac870291731564843485f8f7a1a9c3c687e70aa61daa41fc1610c4d1d7e3e287c3002d1d764dc8747848a31ca37ac4ed1a2d17563538e5e8b631a9c68e4573964a005a27cd10721fd122e4fa871513791226199833510a2147c30b43e7958a319a1e5c79b11690eae2f689ee863b1584188c19d0cc10c3610880091a120d4c0c28d5a85e321346f484a50b6d0a1e1dc804f0e7208b47be8ee920122d743fc833f09a23252106c111154d06ce01d803d04ad06be41a82f11071062e2b185c4811b0264236408b867610bc1fb8b4d00e201d4167865d1711011e41f842f105a011c045864f0101011e217882b105a1594023833b003a023467780771d0a031c736408d80e2066c74e408b885e20ac4168565008e0cec76282cf18f201dc823819b03f23a72033c33b085e3ce478d4047867610bc415882d15421e943d38191202e089c5a640418e2e4292011c64900371df440d401986ae0d4c0c282c71235005e00b8023011a20d433288031bcd005e00b801b0032008c046804700ce1eac88140378a8e16ca011c8e11c1a01042d8818b01160eb438a82870032006c00b804711b222e401b899d048a1154789838517521fc43f9833515860a2441b86ef0cca06bc3dc8a3110d2178c4268889094a042c2fa80230b6637041868d7e8317083400c801b002e062c48581b311be0ab62148490841b238470680410b621c545f288fa8367010400b801b0032062c4858ec30f5238720c5c1b30032006c00b818b00460a1c4708e0d008216c438a88b9006e083441c839b048a40841c282810fe224241bd84a51f4908364708e0d050e01042d88715041a2c5c00d8019002e09141cd81b3152a062c01182ad0dde0c442ce84e486230a1c4708e0d008216c438a80190036005c01182450dde22e401b87f5121212941d585b2855b008c45c80370fde1fc434b86950706214405883ab0b6908360d980190036005c0c58023050e238470680410b621c5445c8037106639041cd824505022ee43f886950706214405886410b6906ce0d980410b62238470687150036006400b88d9006e09142308463051230c20d9c01b0032005c46c8037106e20e457a87b91981062e00d8017003206cc19888df065238744708e0d008216c438a87f117720c9c023899d152617d40c585c11fa906ce4708e0d008216c438a824505120e6c0d9801b0032005c46c88b9006e1fd48108ccb0d161a5c34a84611f7630c4106885085132c5c3db85730de1083602085b111c2383400d80170032408422d88df089609141cd8383008e267408388f7169617e43fc85d51faa3ee433b41b391c2383402085b10e2a1fbc10681b3095e2eaa106c7f3008216c44708e0d017a0e6c60741b38eba1fe43fb88e11c1a01042d881b311f61fcc00d8019002e236445c8037051220d458b88390f561ee4225839b199630a461888df10a232140c5828d041a3872144c8e11c1a01042d882818fe61fbc38a8bb9106640820d9c0410b62238470681458e2a2f9206bc7910d4238ca053c6150a8a206a021c3a312550106053808b1586029c0a281b30f562384045801b0032005c02080670cca19a441988dd00861bd4008846d1bce02345cd87f711f61e2c3b5876d0a5a035c15680ab05920a120d9c7ab11c23834045801b0032005c4c8884709f21994334883311ba1bd4008846d1bce02341cb8b9b0fee3bc447d84031956122446f41458e8e029e00d8019002e029c7618991063a237c2118c8f11ce051433286690502237441b8de720fa200c14488fa828b006c00c8017014e0c7446f8c8f11ce0d1c0d98423028a23847068ec313220ecc41c8311089634ac0ef8b2e8503006c00c8017014e23843d583b30082019c33488dd1ef60a0218ec8e1002e006c00c80a7076601040338a3908b630a43d58ac90cca237437a828180222aca0a2c045014f23847068e1d0722387400d8019002e236445c8037146a237419480a7173e051446f8281084a10a479b83fb132214f41a9875f103a33840118775058a2e1418e88fb118e20dc41a84610cd6306a18ece7b0a5a23c4313866507ce20d43d5876e8503006c00b80191c3a28d4053814511be2374140831d11f60f2c3538067197d0f2e41b8289906a112c47080110036006400b86651bce1fe41f882a3064623c41448022863b387405382810036005c00c8a3511c2051446f88dd022e01040338743106e20d422586651bce1fe440183f100220abc16583ca8503006400d8017008e019c3d5828111f61eb47ae808c85032384706832919b6006c00b8019146a051446f88dd173e011c46c80411172) (ReplayFast.packedGroup 6 0x27ca808cd0f0eee0e4c4fb4b7596ea2752804d00913960e644db50099a1e0e647fbc9b30eee26ba7eac32100ed3eee39285970fc52e4e5c981bb00392e4e06481bb02e52c5e58b87b71725338e20c8ce310393ede39080109f4b08443604f9f87220ca466540ad8baa32ac0564f9b88aa010a6b5c6711ad5202e2f789eb072e277c2f789eb07220e7484789cd008a269a2f7c5ef1016277a2f7c5ef1f3321146e7480b97ea27b440585ef08e20c2c82248539a02023a405cf9913c218045fa89ed0bde214c4e687230ffe24644bf894f1016211443c89de92db0f044b64f998b4e2fd48144f318d4e3c1639485248bdf17bc6dc89bb1f322734798872f13ce0914300870b09ba3c14867851513d2138c3794f999e62279c6dc89bb048a3e644228625a25218927ccc9df0ec63b92652c5f71949228e351808e846f228c11b84409e6327942f789e71b7226ec3898f309b7317dc40085ff023e14345c78db89e63279c4f285ef048a1cec2fb88011016211457f84e319a63d322f7cf99134e305c4f089e30c5a19a42f78d0b08e2166c48c897f129e2fd44f68c7d10963cc27cccc1713c60b9c62989de9f2f18144084f9584223d5473c4f898aee0b9460d4f7d867e0db276dc59b0c22183c76d815b010a148a325c64b201d3dee06880ce806b32240118b85006a35bc41b4f7189663e9c5264f6188ae20da7afc66d005e1a02227c44f121d3d7619780d906ad3d563f787f3178d3ce626785c49e131aa435580c49d8706ac0d8900096cf17d46754a43902e3b0a424c8171f1116c60148a42896b008425a41a582d22d9a0b7c7bd0b6103c60d28848811f03c4047416382c6023a0b4c169011d03ae075808e81d303a4047410182de023a066c0cd011d031e063808e815f02bc047401f803e04020b9c01f02e5007600e8172822b007408a4437876610da77ecac313f53bd61a1856c985b1cdc6164ed385520c1a762c9fb03aa26da61ecc3d19f6023a761d029097a3e7a757c04512ed05960b2808e9cdb3ba407683689cd3065c24e434386820d0a044c0170f8e0222033c19b18f2193c07882cb00cd397e3f98e338bda16d22d4c7ef103616a435e42d585aa01da138c43904e220aa705c5491c153636194868b071a1c4c6c64e1d812a2d2a5ecc39312552cc6451843114a631e441448a3905a1964677483b810602143dd47d98ffe2f623ebc72910c61494087c10f1ebd10de21b84968dff071445146cf92ca305a27ece7b0b8a17247c684d90e0d13b607b8eae89d3180454642798c0220520b5ca6b0c0205aa120c7fb166238720dfc75f0cbd05ae27681bf0f8a1f0c0b540fb8d9e18a47fb80fa837f13b439587ff101609043eb81bf04f21bfc28b41bf8e5629ac27687ff10161f5c27487d90ebe38dc7198709037e1ff4367808f01f613f47aa41bf8e5629ac27687ff101609041e087d709d21d7c3d58665038a06fc41d8fb516cd13b6120872b1cbe13b40b5852489db13b432f82790b2e145a0b5c16b002d397e1288f7a82d7387435587fb04820f040b586cf0cca07141f08d0a9c6f18141e2824094d7305c5358e368a4b14945384e37982e1ffc2868081200e2fd47c490bc8d9f007c04b86ce9c671ffc7844e1d8d521aac0474e158d561ff2221c4f319ed0b5e0cc82d706ca110a6a0c3f7126e0aba3d3cf1518f21e9c6a043018602096a706c9ef1c03212c4d44de782be0fe256ec021003e20042fd84e70bc2179c0e18adc9bc707c45ce4b8f9da62e3c4e74dc5849e32fa6b1c69f09de14946b14dc193f643244f74db59382166c4df465d80ea01c432e843a9b1f2d944e64d87812e02543e54d6993e211444f140cf819e023a6adcdc513a908160c88ee107e6081415742f786060bdc3f245258bf61ca427785250b16246a643c731190d34563f3848d0fc5343e4e387771385330626b86dc98bf0cf462f4495905a12544154c9581e6385219fc33d067e023a642cef5105d03b6076808e98bf0cec19f8d1b096e023a628c6a10f1235a2535c72b1c6d035e535856101ad2c2e5858937040a0d0e1a1808e985b180449d4c1d95ae16143b64c0f8d4236842b68d810686135c04746f78042007485886f70dad30263df87c1002d023604b808c97730cec1fb4ab18f8e30721afcab110020cec04c82a9126e0fc418280a917720db41b48da10ffa0d7c11988f70d5a17dc03a8d37010214da5f8c76d0ee6156429b435f81320cec6d087fd0bce08cc47b86ad06be01d429b8d3697730cec49b8801018e03f42fb8cfb1b423452558cab110020cec5a590b505560db43fe86ad011e031406383f31772005c0e28de29773025c2364ab190020cec6488423076e42d41b483f111720fdc232801701fa02a455843619c8a0d842e485610b952eae62989ce97332a6441b4acd810227f45668b5f98a627ba5a5c3f707e206f42364b3b900243a2077c0ef011d2c0e21483f0835b0ca40d64ac587a2297e52f808e9567135c36d4a8b8d3e2d7436b85631df928d66c781de8fab0aac62f42c18d421f543c490b302261dac3b680171f2a404452f8bed03360b0222ec7b908ba20da516c6951b0d267626e8f4889d313a44c8c4cf0a1d246e739903b1f81242e48485eb1eed24267cb903091f71a7c38f88f091ef0b6411948f194ea439213bc72104ed239e7b884f5002e))) (q (ReplayFast.packedGroup 6 0x12a46ef50d78c7a207a867c5af0b71433673d8fb91d1202a458750c7899e3d142e550bd82020fda858c34307ed42967488c2106d9402e8058d9f0c4d42861a58e5e8a5f29142974a5d82da297284dc33f0ff941f60838382a0f717f4288851909de004208acb45154e070c08a50098bea30946ff85cb19660144047807709ce402283bcf69019d376e6ed8f68a0d733cc0e350538e3e004219bc691066e1fd241fc19d033220fc29a80cea08f03ac2e5503180421abc2c24a6b8efa29aa729c1010c4e394c4084c1d8f121a8436b89550daa30743b850118d422a1c3c88d710daa2b5c26d84d1013202ac2c24d3f86861ff21b0cd3f067d0d7e1b0835ea013157428845d981ee17627f3c0eb0b913b560de801c9cb30cec3578361011e0db22c2c76d0ee2161429b41df836e3b540ef4d418c023dda660c08f06d10f0e1e18f96974b1fec35586a9011e445a5c7c9f10c6227ea395c9f512c6264c4968fc717b1111e39588010d4e111c3de8aeb211e3f9c00b4ae78f7a1db2530c4c50d8128a607680ce9023204449b86230c4e160c00b481182da2982202c45708091b266b58c1b1ade396227cc8f313290b564e7832905aa27e435286a30b8a172c65980d101d6031c5c784f9188a1fec03285650f4a01dc4fd82cf07ee2e9227cc7f705aa27e435186a50b9603ac5c780c70b8a32cc4e786a10ff6082c3648811078e08ac63c89fb08922a246a085ee85ab32144e78a2906520b5438784dd0b9632cc0688b1309f21b7a16ac805190a273c1948a290d3e27d435286a30fee1a2426e85c50b9632cc06880eb15ce08ec12289bd05aa13e6105835685ab1ce427c86df0aca0b52642c8a31bf52b9e73384e30ddd17662ec822f15ce172c1b484d7067d17661b585d906dd159e07280090acd17663fd85d9067d313e63c843f189d228e35288a2989f196463c87a5045e313c1b687fb19820cfa627cc79045e19643d285c3189d1e9e3d3833b201231e43278823045e32141b68c4f8dba313c45150098f362e2247dc63120ed0806277869f10061c7c3848eb504021ff2431c80310c617f408888fb1f813fde4a283429f773d1c41b4fb58db61b7c35286a316261e7c21381631a81399e7a28bf716c135ee0cc83f4996f0b3c1fa4c6d8c7a219a61cc3051871309e66c88c6971b1af440d84c1184d2dde3348b36889f18dc22744ed877213b2242c4851572414c5bf90a506f237b485c901096eb191c40f499189ce264259ac45920d52ae640b820d1e823bda106c485041a308c55c8711142a257c4c78fbd06f232bc72786690cda2cd47fb8cbb16ea0bb417486f31af61d525bad0a52022306c3238b76966b121455c8711142a32bc3368379041a3c34852804516ea1b1c7b78ce11c324022594c4e7099e399a55cc485041a308c4628379157228544c78caf172a393c65b8666957312141bc8b35214a1ddc3c1899716522ae40178f710c8e060440f4b29890a0de41068b350be617b47fb90311bae2dd46708cd9208d2ae67d38379157219b47b88c1b0c8e23441a24ab998fa2e343424a6b8efe32bc7278e750ccd163631e8cde890b41f4106c48520a6205c1068f991ded12165948817041a3bdc242884520a641ec40b820d1dee1c8c3ff8a6b090a21142c685f7102205ac18583c68b1b205c1068ef714d61214422858d20a61c8c3ff8e371f2e0ef41e985ef18a620e455c866508863d347da810121d529ae40b820d1dee1214422905314d641ea242c817041a373c77b420d890a414c1cb90a51f7608342c68cd9158631c441b8af50cca404440182df05de005c60284f518d93eee2429053072e3eea106c817090a08348508ff70222200c04b905321362b0c55c86650f5e13cc58c50a1890a08340d09053072e42940ea858d163631c423d883705ca4042106c5f30bda42c47fb9031041a1d7a242c485214217cc2f68ff7041a40c2850d0a10f5612140d090a5102e426c55c8a39106a20dc85e866b08961184859901119c22dd2850c485102e431c55c90a10c8240c433a8b44a143205c8638ab9090a1c94850881f1f760fec233816d07e61fe42218342a143121404b8725102e4282863d0b121354286687839d01ce3fda84dc6690c6231f442790a0890b433400b875f0e4a42c440b8485157213d4575865f0d560954863909aa19b1d7c3ba87252162205c2428ab906361f9c863c58f181942c62f985ed1fee3bfc8184fbba17a0cc422d86e11c3242c2242c7750e4a121485e881708b61d7c277865f04763eec6878d389f771d7c1918b250fce34562cb8016890b1dd4392875f1a2a119400b8597090a3eea68ac7750e4a1d7c4018443218e0d0c1f98f370b323452863c75f1006110c08086ab15d62af2859c16d147542868528cd9214142c657a8839214a19b480880531c9242cc85850bd93d242ce3bb89e4a163259c5b950a58f021df450a50a1835e4042242c4850fcd426e19187750e7e1f9a847c6750ce6005a3e5c7e514de1f2a83eca130eee286a83dcc53157129ae60b80f1010229ac1e985ee84e70ccc139410f900639cc2f08111021e23c2838c75f0fcd40468048a150f062c9a804c77f0eee2ada687d0112012343a823c7770f06265c7b88a1aa063280c3bb89fea023272c804d01120120e6c1738ef6a02340444e5839313f5404668790110726) (q (ReplayFast.packedGroup 6 0x2fd44cf88450616260c133897a86d7200c277825f024e1a7c38f87091a2e1f146bb412780aa01f402b807b00a601e411c8b27024e25ec1b5899b0752267c020898f0752267c38d8dab16ba1dd426e8821130d0ea6093897b06d6266c1cfc3a700aa01f402b807b00a601e47178ab7042e1c5c6f2436b86d62fd44cf436b824e25ec1338f991305099e209839f15a5049e093899b17ea099a093c05500ae01e403d807d00a60f5c55b82390752267c1b58127164e2e9c1fd836701a20e241e883b087af0dac0688127013e028434f871b15160e2453f812f01e625ca1e8c09f01420e241da812f12e50ea61d4836b01a2049c04f80a1025e25cc1e88367076a0ec61c5898287530e241d683670872260a1b5c36b12e60ec41d4436b87ae0ed41b5412787360ea4068812701ee1fa2093c805013e02844b98909154e041409343a984720ea44cf836d07a30fec21c8ad313050ea602a807d00ae01ec0298079164e0db41fd8ba7103a263c3ba8daa874b121440d423990060f644cf872504720e941d4899b0d4e0f442f685f3130e375c4b943d19ab22d8c332862b0c62262c1e8909a87531ffc54e43a593060e941d4899a874b0f6411c82678616267a11cc23904ce368c4c7426784ce25ec12f86b1074a1ffc4cd8717074e39321d2c7250d4e097c2ea82ff03fd099e4bd872500fa01ec03c805700a6015418a8ab7042e0e942ba83fb04ce08ec2ea87ff1d7e266a1d2c05500ae01e403d807d00a61c9418a8ab70ff20e942ea457580aa015c03c807b00fa014c18a8ab712f615d41d2c23b04cf085c051809f04ce0e7c1d383a51306266c17389728aeb1c943de823907b2267c4bd86a70cbe08243b68a7b0eea1e346788ccf0976206c0b280050c5620444bf42398d4e097c4aa857504720b6457343158f120c522bac25f12aa1c946fb86d3062915ae3d4897e8acf2a1c808908521310f66392825f17ea266c15d884307af260c1d4c3ad0717028c050835988aa11ea15dc6a70f7a1e2c3b6876b0fca1f8c65582f50aa60c9413cca8f092108fe26785ca83df3fc488041a98d42448a0aece41047e2bfc2ba84e481a71a9c75d40c18ad61a02041c53301061acc00b40ad87661b92041c6ad0d5e04043fd87690a5a3cdc1fb407f8a6a0d0a003c409103e034c8488fcd03d618340034005815a102440f800507223342002cc5b0812207c2a880d3058a00ac13f832b10b2219c4358891113a22ac3d4825f03de1fd40028279000e00240f583d507b2117c0ae400781a6316c1628409103e154413f802b10d622ac433889d10b22244195821d174e0f5c060815d010606a45194005800a01fc003821d155a2e9c89040ad815a316c204881f0aa2034c015827f065634d43048ce112ea07bc3fa80d30056316c204881f0aa20b1413f8859112202b41a383cf190203040ae8ec3185109e60698c5b058a102440f8551005609fc13c8c6c824b03242f440d384fe102440f8c5b0aa20cac1ac802901a61ac40c382bb1dce04943fa845b0e92424215dc32b0fb10496069832b08120d6440f818718b61dd45e180ad04fe16ac05b81250efe0aec43983d9035218340ae888f10fe03941d483a51442281450789c90d4229545914125816e16ac0c3862b0aa203440148859110203941d48daf1409034e195840906b2207c0c380291786034c2d580b70c4a102440f8c5b0aa209fc195887b1102222c42c82bb10e60f6422f860d02b9034e195840906b2207c0c38c5b0aa200a45e180ad04fe1fd409283a901a625ac50b8eb911c904961958c5b090a1d0c2048359178602b41a381250d8e285a092c409103e061c62d8551005209fc1958e7d1cf221644358891110222ac2b383d70c6e29b4204881f18b60cac2d580d90fea05740d490911f9a0e2c09242798812207c31e8c5b0aa209fc1958279113d28ce15b9090913f07bc3fa471d93fe18dc50446ff92d624d451942798c1a35740f58ca283df0b147b281ee82ff29d437f40ad815a05fc13f8409102e0cac6708c5b103e1dd42a8862b0e3a1ac4544820b00560b146228c5110d6227c3d4825f04f208745c781eb1c723e32544c71d081202b45e183890e151c76204881f18b61544670827f065612143a1871d12523b9c3ecc45b10e51c7662d84850e86102440f855119c22ab4056817f04fe39f438e892513e221ac42c88ab11021f6410b827913811f662d3840906562f0c1ac838f0acd1c7662d84850812207c31580ad06561c7470183588e3b316c204881f0c5639f43a1855119c209fc195802b042221ac45583d702a23af4311438b81060572056cd9d071636f460b87ff0812205c1e78c5b0eea1c7435890f70d4e1ef44228723015a1db238ec40918b61dd460b89ff0e3a1a7c36b820b17860e2442287d88c4b0e3c072438b82fe205c1a383cf1b8105fe1958a3708a22de43ba90911f9a0a340bf86b1090a367418a838b1402305c34590e313f90e2e5bc862b08120cac30085c901a20e2c1aa43158d4e2b9a0bfca37065611444398b790aa209fc7e6817f07162aa44358a892122227c0f58975043909fe18a8983014209fa18acd9d130e0c544cd884521b22a2413c8977042e18944c750d985ce0e3c4b9431588120cac86c80d10629438e30687f4a1b336744c38409103e18ac35ac5f50b9107be35a81ee9bbf) (ReplayFast.packedGroup 6 0x1b840ec8957182e256c31b82210db2254a110cbf516f225ba0ecc737194a0e240d9412d8366252a093cdfd045631e2052c6a50d46411a051c71f0d3e13bc538850f0afe246a050c33318ad027e4f089ed1522278a041c2ab054605a40af852b00ed01e63c58bf5108601f44ed882b10862fd40418079142d020e3508b2c80f301e45fa88431a9e28145ad80570b3610a46a889ea80fb10e4415407b8e7e3c7203cc84317ea2db4345868d143a2884392878b1e3a0aea02bcbf5141d01563248d42809b001c0138e3f0099014e003802700722932003c053024e25dc0038acb1335014e0938977000e266c05180a107120f041ac8982800f015402b807900f601f40298221156e001c3888993046a027c050880309de020c4c385ed1ab219942f085e90bfa099a041c05500ae01e403d807d00a6088455b80070e22264c277870f168a17d4332810f1821001e003812712ee08ec11a805500ae01e403d807d00a6020c5938b951326093c12880a5130604b40ec844b06fe0e1441c8329020a19944bd880311ce17a20ecc0070476015402b807900f601f40298083164e2e544c98803024e25dc0528983064604b40ec899f108610a458a849c83b3001c09389770476015402b807900f601f40298221156e020c5938b951326093c128812d175e07643d587c30ebe20d453b81a50cca146c30583e31315076602a805700f201ec03e805304422adc5d7862b024e25dc3938007049e09440ec898b0886423c52f41d980aa015c03c807b00fa014c1108a73156d04b6003823b046a0f62041c235000e08ec1ec81d91306015402b807900f601f40298221156e08d4003823b025a177c7c887ab1e0e049c4bb8083089642fc1bf8d1f0652109c4bd8bb9031a419a041c1d913060ab44cf805500ae01e403d807d00a6088455b8235000e08ec09685df1f221eac47c825d012a02640ec89831e0e08e41fd8f370846207c3c6897b0c561dbc041832915ae262c6628a91130d08e602a805700f201ec03e805304422adc003823b025a177c7c887ab0d163c1c1fa83f1161a1fec19383430eea1e34678878f0ee61fd425b87071dc216a42e6898683b3015402b807900f601f40298221156e08d4003823b025a177c7c887ab1e0e316456983b112fe0fec22583f1161a0cec3c5897b0472267a096c803025a001c11d823503b20f666b9897e83b3049c4bb87270646217c5c087bd0d4e001c127825102263cdc03b84431d360d0c0b1846703b230cc83543d78f562bca13fc4ef10c50886096812712ee1ccc03e807b00f2015c02980550442210c4cf827f130e17d449d84dd16ce396c7bb85cb164e1a9435185df018a1eb457c422187ae267c1108b1304fe261c17bc5f509ba32ca13fc5ed0c822d8a110c12712ee0c8c1eb899f07b21ccc0038a6f1e3a0bdc3f6897d0ad609fc3fb86fd0dae088412e456ba11e304c4c583fb155909fe5a98b51086a3cdc13f897a87b3049c4bb87330f3a437a1ebc12712ee0ea6399879b1de60ea42ae882887532a3c415412f989e173426f84d71d223df2003c007025b260c052c4550761001e11a812712ee027c05080a5062e25cc003899f108624144c385f3025e1a1c06f862b15aa25ea003c12712ee0c5c4b98235013e02840038105075204b2003c007014202941d486850d0e19943208b2b130d0dae39c822d06ce1fec5a0833e800f0dac4bf823508b6001c6a48982800f0dac4bf807900f6015403e805300ae200c2ef8007130e116c1988235147234e437387f50b3617b45b1898b0c822d6c4cf4007824e25dc22d873f06621fe403e807b00f2015c02980550bea0e7c55b868b0762260c19189050fea267c0038a391c9e25ec3d58997032a1e34646436b86d60f6422583b113060f5c4cf8b5b131619a46ac43d986d6112c1d483b113050ea609383a912ed0dae3fb807d00f601e402b805300aa0dac40185df0ad6393c4cb85ed130e20dc41c87ab0cca410c1ec456b80f201ec02a807d00a6015c2ef87f91c9e265c1eb899f19da3564564866517da262a1eccac913150f5e3fb807d00f601e402b805300aa3564332880316c6177c31886411c9e20dc4c58987132e1eac82143d1884640721d8c2351a910dae093897706d611544c183a98be625cc18bc3bf062d0e7e39c8e5a8717058c03b436b8ff2201405080a508aa260c3428b630cca19a4419862b1316200c008862302ce18841b5908b20f10dae310862302ce05b43fb812712ee0dac4c7911d215a08ac831436b8a3601f403d807900ae014c02a8b5b0106267c53b8b2684cf0414885423587220e741cb897b12e6260c7578127846a266c1cd807900f6015403e805300ae049c2ef80a3013e08d44cd87151b6508e62098ad2846b08d47a08982846b0e4c1c5412786d625ec1cf8983024e266c5fa8267133d049e1b5825f024e08d438d83d31fee25fa11ac36b12f6049c02a807d00ae01ec029807904722c9c12f8234873f0dac4bd812700aa01f402b807b00a601e411c8b2704be3d044cd83a9046b2adc020899f073e07ec11a43a986d625ec7a0899b024e1fec12f871b075207ec6c084d1068615aa1d4c36b12f6049c1cf8b5d133e13441a1827f84fe25fa1b5c12704be1c941b0412786d60ea44cd81270416015402b807900f601f40298ab70e2e0e6c6f243a997e6)))) (q (q (ReplayFast.packedGroup 6 0x116c05c8ccb0aee00246a643b793ce27943a389ba8173001c01c8331147230a422d8c671c32332c2bb8d4d010e02f405c88ab0fea32041ed82b915010a9611f8805008a0ed40ee81db220a0a941db84ef09ce13ac19f801706360f6409f80e91dd23c341f1859920f6158c15387e718fe3c621f1c43500ee088c1b343d989ce0cfc1da8ff503b613ac00b831b09ce0cfc4029105054a07742fe8045076a16641ec83e30cca179409b907b0aaa158480243e386d2123c5a3855e87b313ac00b831b09ce0cfc3fb8f6b0bb6321c4b8848f1a4a430c31143b7a20a0a940ed85fd076a0edc18d83d90b32145c2878137027e158c2f387ed091e3daa1ecc1dd0bfa375c1da84350cc601dc1ec836f1ed6088c2f3813714823da4693851487b317f409f81310a2a179c3fb90dd16e241021e8c5fd1926178c0988368854b076c1e582a5076f423c00b8597076d0a9619d8423076a119449b8c9705360aa415290db06d204042cc813f17ae3e2a1e5c33b0846139c275801708ca24dc64b82a502010ede2fe8fc10bc6004409b8516847f2d6c21c8dd7008a08fa1cdc1fd01d21a8c11942ad81d20da2135c3fb0846207c4f6423f90863e3c5348494846b2bc424b422187aa0f6c0be81a6841b119464b82f5092d06ce2cd862d1c6500ee1cd803a825b088c074403f867e180c01f403b8bfa00ec022833b137630a43328c92807f03dc11f403b808a375c4df85ed008a375c1da803b13962d3c0688b5b008a04b201dc03b007e375c0d941d98d56200c2778b3d0e1106ce0d986ab008a076440d8ebb0909076632089be836701144e189bf022e2714785868b03662c5c3208039000e270c488881f10360b1c3ba8485054e14240d089bb081a3dc20d9c007007226fc488844f138100ee01d83b506d203a40688045007e00ec6eb83b5100a0d9c10590b511ee06cc4e2812d220a25120d9c9c30d161c4435f812d16b6291c687412d937e27046da8d6c807f00ec1da836706d2089c11780e91ea600f63518c868077375c022843913960fec75289be807307644b5823512a600e401d839b073a088201dc03903b209ac4b5403983b225ac11a8953036600e401d85f31286375c0964039855a00e44b7823512a607644b5803f12c6034c106403b800e06cc01f8963168a1994156895f09de07644b5803912de08d401e88fd1972256c847881b103a20d441c8c7d0c8a1eac592894700761c5c4a0845b1d9d0ec619f8e6c807300e4156c1b3007e258c11cc69f0e3e2d9a01cc1d912d600e411c839b128d08e60ec896b0472250c1358f11036508e60ec839d12d500e601c812c8077257c0ec896b0e2e2b7a01cc1d912d600e401d8239128617cc15680d102550ab611a8953007a00ec1c18385064e0cc42258b4f1d56253c58183b3216908e611a8953087206cc01e803b1d320c9c1c1423583b208d44b541b383b225ac0d98953046b00f401d82348367255c0ec896b055a250c2f88239128e00f401c803b073a0e1c0d983830256253c4a5832701a20f42156c03f12c608e4133894684d70e444a5423983b225ac156895304d61c5c4af803f0472258a156c26b0e1e07644b5871712be0ec412f8957076e250c01f89630d3e321c0ec896b0be200e401d812b055a200c2778af301a2252c38487c506c235dc80143b7807e258c0ec896b04d61c5c13f895e876307641cd896a84d707644b5839b04d50ab60ec896b007200ec2f88e5084d700e401e826b12ae07644b5803b070e095c1c1838512960c9c22a85ed0416253c4a98423007200ec1b68e7101a204ac4a142678e5a043e27785fd021d076601f89631b9e2fd40ec896f007e258c422830b12a6252c629895b04ce251c0b580c3088d099e422803f12c60c2c391825f15461f5c1e3423988aa21d20ecc03f1ac6258a01fc03f03b2099c11c895f0e262cec4a34267807e0764462868b14a2257a11cc03f03b2294201fc03f12d508864a38045128500fe1108943073a00fa110c03f07220e5c1cd894b12a601144a3403f807e08e44a3403f807e00f4639895f00760e1412b84550442252a11cc71503b200f401c803f04da1bcc57f86f10612259c4af87ab0f123742110c2bb12a507660ec803d007e088457f895e8443099c0ec8221129600f401c82bb128e1cc411c820b045e0ab41d884d109b60cfc03b8e6d071209aa1d8c1d9007e37dc3338966855b08844a5826703b200fc21a848d0f3a166464387e70d122f3211cc2670442252c1568221129607641ac84d1067e0d9c1c4823886b31b6c36f87fb0d4a1a8c58980ed06d90aee1d9836b0e6608b415641d984ce08844a581d912d61c3c38a8711128e257c11683b306d60ab621a879d19f1099e110894b03b225ac01e803f04ce25bc639895f055a1c3c38a894707961e6c11687fb1bfa1b7c22289570982136c41785ed0c564292156c95303b225ac1cb823884cf076440b8846847300f401d8e63118908d622a8c04844307644b58391036507660ec884512a600ec22a8ba083b307644af8801007a00fc4a58aff0e26251c2fd811e83b308840ec8801007a00fc39783d30bde1bcc4b387891bee31444aa86a10ee212dc77a422190021b84110895b182e08d440386ce846b00f401d8ca507120edc4a984550709088664d83b718a6254a0ecc1d9200e252a0eccbf512de) (q (ReplayFast.packedGroup 6 0x1c7cd444f8072001c22746db800e29aa364c039000e1b2236cc039000e309a367c00700723e22365c00700723dc2342c00700722f6201ac039000e00d2178c03905e11226003803909110c36003830c8b6300e400385b08087001c01c80428cb700e40038ea88c4b00e400388788c2f001c6f04019800e0062101c0070405183601c80071b8d179e003898c8bbb001c42e45db8072001c87045d5800e3b3a2c4c00719990e8601c8007074115fe01c8fe08afb001c01c90ba8aeb001c01c8b728ad7001c01c892a8abf00e475c45538072001c6b7453d8072001c6aa452f800e3b5a28bc0071d81144601c800716d1143e00385888a0b001c01c8c8289c300e40038616895700e46ae44a18072001c46d449d8072001c44b4207800e081a24dc0071ce9126601c8de8891f00e4493448d800e35fa243c00700723582237c00700723822223c039000e31d2222c0070072357a1f1c0390d950f4601c800709550f2e01c8dea876f00e40038d4c801f00e4007439b807221521b7c03910990cde01c8850864300e452443138072001c51843078072001c61842d1800e00e460d42ad8072001c42d42a58072001c43440878072001c043428f800e2162131c00710d5018e0038062847f001c4334235800e292a106c007170907f60038039118d076601c8007051d067e0038a66829b2e0c77641498ff21fdc3b8877319e22f446f38c08827f27544f98b79143104de4eb89c50e56287a099c423117104c6521881a825b07cc2ab9030816310bc745849481470cc44f5409f8ee6160c5f8407390062ac43e4403d8d521aac619403b988628e44f1401d8bfa375c01d8045047e076400e83fb086a108c29e80730d62136c05180390eb6207c5088939140e27b450f81b30b3617b41988a2d0fea16cc01e86970162354a039c3fb022e027c1fd875b103e28445038a190b360cdc05c403d903e0e0c4e58245143d00761da801d007a139c039403d876a007446e836f025a17f42f38133007a01ce19f8366807b1334288855311bd00760968075008a0ed400e8233007a0cfc156401d841604b40ec803b008a0ed408b822703f207dc0fe801d00e604c409b84e309d60edc33b84671d9104de78686650bfa04dc09f82350b3243ea09fc5990a1d04de26085630aaa1dc461186c11cb904c62fe84ef100639cc82e81110ced01ce19e812d00e607642fe803b008a0ed408b8f6b0262076c0888148803b0cf41da836903fa07e4113833d03ce0084096807303b2375c01d8045076a045c67a8137100600741fb813f076e138c1e8413f8bfa045c22283b709c6178c0998989041a1e3480641378bfa045c08888b90bc6138c27783b68263079c00e83f70cee160c2c5905d0ee61112096c1d90bfa0ed40a6812d0262067c0ed86771a6604dc09f8f6b0bcd067e098812d03b217f41da819f0292179c07987f911ba01dc16882cb0446125c1ec81c502e60a9433b419f826204b40ec814d047e375c32d85fd008a0ed408886771a6615f42c581330a1e0dbc183807704c6067c77484d101910c1e1da836f05a2389c3f342a587ee3f22098c12d03b205346eb85fd008a0ed464983d11f82178c088836906ce3d4c079813304160b2c16c822f05a22e4c28a8f0d092e0fdc2608b7108de3f8c61186c1206d04b60ec814d0bfa00ec02283b509c613bc27384eb054a0c1c0ee8077026217947b5812d11b904c60988f6904460dba183c3b5022e0f6477483b7060e044400b84650636125a183c1490bca03cc7e988dc854b0ed433b85dd03b607140a4849701e63f52131c263046505360a681dd00ee076c0ec803b008a0ed408b87250e620c841528499060e19dc00b83d108ca138c1db43078bfa13ac1e8830705b22fba152c3210e4a00ec38781d903b617f402283b5022e1f6c24387d3054a0f4433286770b060c1c165876f1852325c78c430786de237409885e6854f2e4c2f342a58fa61cc439284e309d60edc00b8ca105360964183414d8bfa0ed415284e709d614141ec814d029e0444079801700ee0c4c111849709421f6c17c42a58e1e07642fe803b008a0ed41528c931f82178c2f0810506d20d9c7a987f701e60b2c16c82d11726125c25083f708961f4c1c0876d06623c62152c3b50cca08d6578820d89361f8424b41d9900a44142fe823f054a0e6c21a83cb088e0ed40ec83d9054e005c1068235192508361da82a5073610d42fe823f0796111c0ec83d9054e005c1068dd707c608d6332831b04690f8e2238435076a0da47a98fdd20e50a9e2fe8dd70ce6324c2978f5283b317f4152839b086a0f2c2238dd7007601141da81170042079c19e8ee903b2138428783e3088a165c1534447822219d42f142a7802e0a9c18d87df0941111678680b91e310f8e52e820d1a290f2e2fe803b008a0ed408b880509c613bc2738011067e0f6477483b714ba0f2a1cdc2a507350f660748f6902910e6e03a85fd076a201488285990736108c19d8a5d041a0f2c847850f0ac2418a1cdc045100a44141cd85fd1ece13bc4a28e730d563da21cdc599100a44142fe803b008a0ed408b839b02920f6428784e309ce376c1db43d980e629042aa85610c4d0e6e2cc8805220a17f408b839b076e138c28785550ac241021cdc07500e62c4c64384db07361b7a1dbc00700720edc1988a391852) (ReplayFast.packedGroup 6 0x2004710850d0a4a21340658c5300ad2136400850d200e273a292c5a70c82032c02b859b18a638321b5c36b186e136c21a444d881a11120f2c10707fe100430641938326079205dc525089a02ea292cefd1f3202ee29280bb182e3dd43ad8a0700ae166c42589b710720b9c55a45258bf61cec40089dd16021be4292484582d20fca1e1cd6b035e0c4a05dc3c31002180447f80ba907f154c10641a380b20b440d147d789fe023a1e1c8010c0e1cec4e5880107863e5c55a8389077a27747d187d7143d149605d85f7182e2e2a065c73501961a7c29240a5814a33aa17dc801130107fe17d81fe90271a8c25b86d4867b0cf45df481181b2038437f407f8c9e386c0b38e8d00fe2042406c02f07c5052e0758f69029504e607a8138900f2d1440184ef0cea23c2402c659163d05d632b8c790c9e3cac0ba8bdc8fff13740528c3a8d0b195c63c864f054240c21d3c3a71d6d189639f85990a3104e61df81388bb7097478387c10ed913b602783b9192a13b21e0c26311610e3620a8f3b10390d7e10b8329071a0d4a1aecbe51415015e1e0835f0bde0f4c1ae8a09100a015c508830b14160d7c2f783c1138224942ed89f117c20dd45bf8ae50cd619b43228647027d176e07889fd0777200447f435f81e227f440088ff100a015c508835f13a627c41e089c1124a2a64342435f81e227f44028057142227c41ae830b14160eec50683c11002180427483bd06bd0eee3d683ba81e3201402b8a110b4e1d6c1ae8a09078227044928f4113e22de44e980f114161a2c389837516fe41642ed43dd8e262f1a1e0c80500ae0f743ad83c087bb2004406880107ba2c444e943dd924a2cfc50888450c4a27c21e2c801078a3e5a1e0c3c1200e274a1e0c8050782015c50843c195960f0440f841313e10d76528835d108a27c21ddc47117310d763ff8d410ffe0eec4e08a0b06ba0f744e9473792aa2eda1eec47115320f721aeca0b08e21cbc4008a9915b61cdc3fd833f06ba2aca39bc8010e6d1ffe5fa8a1113fa1d6c48089d301e2282c5fa8a111202274c57285ef067611c44008a990e6f393c3ff43bb97ea284449283bb0c4a274a1ddc73707762a8a3ffc56d141912e625c83428fdb0cec75343998732296a3f0c6cf04191ebe5478faa8d3b37d45a28aa70e4a1f0c81d45878b0e365a2dfc605077a176216dc2db0a4516f6465820c8ab33b2c33b41278e72049a281c7391c6a049e17b87a5024d0dce03a837289ff0cf470a449387723dfa212c08f0b910f865f380ce85f30be45fc43c98cca19a45e58a0e85b7233418941a589be069213ec4dd0aca157413e8dfc85a703e445190a700ed0b3e3988dfc8593070c5b5422588f60afc287421393a63c6c4f141b98d461a9407441a58f3a1b7a0a1c21308323afa09ec92d0f5a24c207dc21f0159004604a816d044a008409e801106760f840e281c10c464224875864d14f216fc2f14011827a0894010816d0022193c34e8623201614a43f08f2b1c59004604a816d027a004484790eb1e99004609e80fb034a0894010816d012a211c8478623211243ac31581430ff2200c6c3801103720fdc67382c90fc906e609e81a501f605b404a908f21d6188c3158143100600446c39089108e0b4c16d87e482871ebc0828143074a277455a8d9a828728944fc8b7913b504f61128dcb0a6a1ab434e8e7b0546409c16d8eca81f70894010816d012a119c1e483e10ff2050c875849301f504d6510839113b103ee23390b302da050c311864d1f52422416483c9012e18a460c8425044a00840e38497026a17d407d4135827a04d42e541438792119c8598225004205b40dc82cf0d3a402c29485cd0b8a1f8479b8fa900e20b247a28143092d0b3e11280210792119c0b6809507c21fe43fd90b3034a18ac3278e7b0ca2193430c84251f520b3c16484ff0ab2204c62e90c689ff16f425f90870a0613fc6c387e68fbf1de400c45598cca15643928aee8ab33ebc55c881a8793119c112816d0a6a1a746988e7b05463ea2112c22502da0f2484482a30c460d0c74484671c3a01942ac87f717a21db22acc16d0792188c1a190891d1208940e08da1019e16fc2f243c9844a0d0c0e281c31f721fb434e4225812e19d458c41a582da025c1e482250fbe0d0c3f48e8907f21fdc73d90890d3a070c3f68539034a15640fc90d48fdb05b41f98e890a5a1b4441f80768fbf1f7c3c48a4700660a8c73d47df89ae1a8c01083c9044a05b404a83e106761f7c3f090888fbf3cb47db87de8fc3008404a8e7b055e1a742e68ecb0a523cac0cc8f3708910f260b68095100225641e48e7b21121a740e287e10b9a1fa4294853500ee0abc0cc8eca8fd3256477a81a48fc3135c77a8f8c879320040b683c909ae0d0c77a8fdf1d110f26400895902da0f2474487fb06763cb439b87df89f61b7416d8cb68793071439a87de844b05b40e290890fc208943ef8011038a05b484487e121f208960b681c5211207041e48fdf09ae1e241a18225019d1f860b681c50c4642242e190530fbf025c7968fdb0d462c623edc77f0efa08323eccd3b215627223e9d0b50ed91f2619b830687370e6c448474988222a7a38ecc551401185e308860f1852185a37fc321041904fe168820c81431c7409f403980720282003c0070dfd1d1e0038ee68e57001c6a546fd8072))) (q (ReplayFast.packedGroup 6 0x283c492801305560a3450888371f862bd43d5866d1a3e1db40bb87750f12207450487110d960b0c5424013813e282c096844b13c6004c504836514222414234436580ae283c49288390cda19ac724858a825b027c5058057141e24940968a09051a28441bc836513a615bc4f185d319ae3924365456f91f20aac3d587ed17310d9602b8a0f06f2249473e800519c2278c365866d1f850a36146878b0d0a3994818428d851a0aac4f182a118f20d9448289f086cb1e2c41783fb08a20cc41ea412d8d5e008402b8a0f0026278c1558ca70da20fec0c787930ade04b403a83651a46274c1058ebe802716f45088789118a1a14113806b09be004a462c73d07a516f602b8a0f013e282c357800513a61e2445a8d671381162e2e986ca813f027c5a2424f8662116c42a81cb985219b40e1ce190ae9027e40186af0042070c33b858b20ba027c12781fe8387070c5534129941228342428d068213072c084812886cb391426f86dd06ca173228acf390a29140639c85008b0b3ce4212456f9a8e16122a1c305038a162c00b452798ce2e7c083819e87170ca470c42e9906e0ba42a1408385520a8c04180170a4e331c1c545438e9e1d4434c85430ade16f4290433988ca0ce244fc057141e1c5438b8a0b0472282244ec16307e5225e3c0823490f30ecc1b5486b85762702434cae10849215602b8855141d219e0d186cb03021a1a431c68b162e1b2a42fc04509db180c2768f828c6b274c02b8391141d0a1e1168635050d07360e6833306fd17461dc87390ba121760c285d488df0ff419583cf00ae283c1d184711ad22f145f0847908ee00bc367887b06aa11bc7fd81d303aa383a42dc54b04692136456830e8d772494162820d0d76169c2478cad0b650f46505832910b6338c02b8a0f065238647cf8a6d0b4e249442e824706f20c4c4268dd507a121764928057141e0ca470c8f9f14da095c1bc85a705a20c4c152820d109a222440d8dd50a9e318c085485b80ae17b450745cf8c92173c5bc89d28b9f015c507864915ca278c19d84710b9e206c0118a090eea153c50685b30d4222d43f989c110e2282c54c90208b9f1e042e74859803a26b242ac391073a0e5c4e989ad003a27c2412ca070fff2de44f742af85fe0aba2b1c69f1d6a1c0c38482270dee400c2b18b5c8e7b1a944ce45158b8a172426c80ef00ed00ce598864f00660d0c72942fb867e30f2053c63b014d01fe02888010e6a259430084dd05f614541e384e7190a3e1a019c64f00fe209401943c58e7a0f121e5cc7d0cfe206c40f83cb0a9614ba058c6030ffd022e217833b092a02c480b819103f2022a428d09f223d114e124845306fd2136426863b0c6e248411a484d924a27f432482348f43115457a8b7f0e5e408418383350e83221c085472f848a3012013c027005609ba31ac1b91f09187e1cb84551dde2b0a118c2311bf915761948dde8a3b1424562443b8a3a18d430742f3877e2a5a03ec84300f9065e21d855d032e0bca2aec1970f5610e454784291776157484e8fe506461ea221dc43b0f5a187a21dc43b17ea381c421874120ca1cbc547807710621dd43cd8fbd18463b3453489d68e5f210c397474190861eac3a0461f90861eac30f90650e830c8c1df8d0d151e1e8403d461f97ea381c421825f0c3e1cbe3d08831087210a45dd87a92139187e12f843b10862a3c03b88310eea1e6c7de8c231d9a29a44ec46079ae608f405c4197963e19545fa8e07100a1e6c7de86070f5a282c334819700ca1e8c4218c29213a31ac57882048c0f280c2828a0c8a171c445c8806d150913e630f89c485ab0b5405084f9182e3d2a27cc817068e36e41428817100236e456e834309f2112c046846b063a2b048764501845637f218ec0170cee17946c480a90b92172c18e8936850b2b741a18801185a368427c90bf011a11ac00b8c0906320aa44288741100239bc71182850fce14042858b610b950b561a380a11002205c4f786010e760b543038add1b7221543158b8f109a37fc2e48ad91b422d84077908f09ee33c47ab42d5868e02844f786010e7627d416a89f3137a1c4c3974855868e02844f786010e760b5440b880109d20f1c56e8db906860e946d084f9011a11ac00b82a9103e0fec428d0bd126e156406485e489f313e42e485cb219a1584330819114c50b5626e82d516cd21363158f63171d006e322801a8e5f27d43d485ef137a02844f78347109a1cbc6c689f28e5f20043978c0e909b26f44fa8be513ed20566b58e6105a10c064ec80df1365007e00f8f6884b722340ad425984b2096c180830311f10b9e01680290b7104ee2608c2081e302cc0bd815a8197068c34140a1819604ec39d85a7182e015c33485fb01420bec07886f9183a2cda078c5fb01420bec64d80cb078e04ec2d38c1700ae19a44008d0b0cd20cec2b68b368143032c09d80a10bf6169c60b80570cd2166c320880101e20d1c5808c53123a185a078c13b0b4e305c02b8f4101e22eaa050c73b0b4e305c02b881705ce1be409b80a10cd2166c41c8f470bff1a2c846413b8e52032c2d3813b1e0914963d58c428197169c065808100ae14942fd88150bfe03c62cd864118a63802065c0cb0b4e2144334884d01e121462fd88151a15149606585a70a4a213660b8f3102d514963a08aaf00ae401c5d540cb8b4e) (q (ReplayFast.packedGroup 6 0x3d7c241caf5066202e400483b688eb0f641b58a11002627c423789d31ebe11d45048483135a3c44248c6071381120e02b8a0f002627c45f08665178a114449281d5176a11ec1ff84010d9e08341308d9288eb004c4f8846f13a610766278e3487b3004c4f884511072004c4f88057141e0f4420083ff0c56114449286650cda19ac33d8bc508f60b943678313041a12342a8854d13fa38d45048e811b250f462288eef17c10dae00989f108a221541aec403051b3bc441c426f91461b3481141e78bea37ea0bac7ef0d6d04a614b822081b3045c02b8a0f13fa17b400989f1124a32b420a841710361e0411f887f01b216cc69785ba81b3274c08b8057141e004c4f8881b01b227041dc8415124a105c3c0806311aa08342f684c1098a0304027873f039204a40f385fd0ab60f62094c81b0f02123c76885b10b69036600989f1082a249420b878100c6235411f886100ae283c42a85ed0e2e036410786ba81b30304025847504dd026e07b8fee801f003c43640859662208c58682a318f101ce19783368027004c4e98855071601cc508809b141605d4094801313a603646708925141a006c709806311aa08d413880850cda3c8a138c2490cd60c4a127c66d107620d2124c1fd106905d633280731422026c505801313a6249441a80d30db228320b4ccd90625036604d80d3141501ce0398c2913c620e4225890504e101ce0ba809b141619945a28073141a27f402b8a0f0026274c04d8a0b0cca04a4335866d124a0ca470c8313060e221c0b487ef0d361a647c0844706de03647ae82c306a905a6466801313a60ca44fe866b0cda199449280310fea167424c8169022e042c1c082571066378a0b4c9fd0136282c401801313a626b438c81ad020a07a412b40738136282c40186a70cca01cc4f184ef12f104a602b8a0f0bda2d144fe40738852026c5058057141e004c4e98329072204a403984f509e605a2039c39110061a9c2f4810504ae08ec386870900e606ec1f983f50ece384425c4169994e0d0c1f983f102d20aa46ab412990061a9c2258339156208ec1bf409b80ae283c00989d3124a026c50881290852093c4fe85ed051a112c19c856906520e447278d9b06fe2834123824915e219b428b83071f02221c2238ea3141238a43158dd517c6042a146c09b1422093c09482718cba210c2148495120e124458a8c6b0409077e37686f10d2a1392094c057141e093c4fe81df141a04a4504868b0e22278c04d8a110026274c1e98d5108ba335c1bc859d055a2324421878b09ca2f3403d424f8136241450841df9b16278a0bac0130c6904a6094809b1422004c4f186e107a61ce480888430f360c8c32e807b0f962c841828a8f00ee39a4418412993c6026c50880131c6a049c1e9409b80ae283c00989d3124a33841bc809b141239f466c86ca8137026c4fe81291c69057e0888e051ed104a631581290cd619b404d89fd00ae283c00989d3124a338440d881f0eea10643658a0916de0b443ed8e43141904a604d89fd0026274c66c8057141e249409485f3135a015c507892519c2206c40f83790eea106405886cb141104a663e881b103e0de40d7867f0832216c189409b90aa1b8400983d113a500ee083853c802705d421183cf02520a34505809b10aa16f401d8a0d068e11c44928cd906f22dbc1688313060e093c0099055135a057c3d587bf1812326419c8a3b191605a459784a313820dbc01c824520f9057e01d8a0d002605d40ef87f702be044c1388cf10f1203e4135427188461fdc3b5876d0af214c4041808f1476120c7b5424f942227f43ad8821103e090616388b311a2107402f8181018105d60948a0b13c633641bc817483bf04a4505803b141a33641bc817513c60cec21181df181222e43b2903c83bf026c50885bd19b204a4505837902ea278c0af8423051a00ec50682410d421ab43578125049e0a8c135808f13fa1d6c0ef881e84d7108c19d836d06d20ecc119424f97721dbc0b18cf0824b1abc35687690b0616040928bb8848340f44f1415f884600ec5068339194e1fb451d82a90106355c0b4815f0d5a34720bac1291416026c5088057141e24947248d670b1605d20efc057141e2084163833b124a40f42b68689141241647d38866825300ec50686a70dc2093c4f188032079026e01d812d1419022e3bf840b103900ee120874300ae283c00e803b07660aec0458a110872210c04d81df157d022e40b808a807709043a1826b00762844045c129074a13043158dff0eb500ee4e08057141e00744d6839d048215bc3a1808b13c62f9401d8d7314161eac11d910284d709ac7c78a1084d709044e0856f102e0d7402b8a0f003a26b41ce873110060d84879869f0472158c3d587c30e1225e486e8c870eb61c1c01d81ff04d60ce41fa42418ade1d0c02b8a0f0e1e0a344018271142209044e0889f0e2e27f4504882121e61a7c3ba87090dee3ad2120c7430ade0a34401827114220ecc1b58a09074a2e9c3ad83fb04821a722dec057141e17cc42c42718116278c63f8843051a1c3c02b8a0f21e6197c1388a0904a21c5c4e042718cbe1c0c355827104a9022e4218907120a022a2b7c4e309de282c146866686cb18ac1d2428d80ae283c50587110e2a05d64358a08825b10e4248409f8cb205d2009c12d0896027c50586af00ae) (ReplayFast.packedGroup 6 0x226019808117ea02ec0508afb1f8600cc5fa80bb0142280415380490112025412a86a70066020400988011a7e14947b640898d4e00cc04088010e52022435382a9188e2364081418d97ea02ec0508033054e0124040833b0846324480a90b517720fc409980fd031a05cc76a80e8854f2fd405d80a1006606f64f7808118a6004a046c62d13dd01960ff8f7907e900ce03280331002368404681bd02c60bf20dec5f707bd023618e88011b420194019808d00ee0a140de82a705fb0d0c5fe8d3e854f2004046807719f6134c29582fc837b031c67d86ad0a560fba046c31d100236842fb8033054602342e28c35037a1fec1a184b7204d023640080330bee0c741538431054601d40468e890686291c330408d900200cc2fb831d054e10c415180751b420f940468660854f0a8c1f883f50ff60d0c8138a4709760a9a18ec80100ca1d5c3ac87fd1a7e133c17ec4e70971019603282a305fa1fec1a185f7063a062c03b83df899e32ca0c5c56503150c763b58a2f0a5632cc03b42fd806623e403282a305fa180428a42fd806601941518c7901760bf41f9862b17a50bf60328801006623e467d82a302c6031c03b82fd0ac218042e542fd900200cc47c8cfb018e30d2032c03311f22004032808d0ff642a41a1408d99f604041fc4065806623e44008065011a06f667d80c707f10236046806500661fec19d83430ee612dc2e286051e8a23cc6bd408d80ca00cc770808d037a1e5c33041bd91f22c343b68e451e563cdc3fd86ad018e2652032cc3500ca02362b285570edd01960198c351dc201dc089803300ee1fec6768661186900ce17e803307da20041f58cfb00ca04040638163037a24bc678876f011a14dc56b85570b990bf6400803307d6019467d810102c6031c4208c35050a1982032c8011b4100ce01980650faa0aac357801305fa109c2928a4e85fb019401982ab0d5e00840468bd117e1019601988010776019467d86ad07d211ac4978773097614c433b8f4c80cb0d0c4008d3f05fa1da41fb806516623cac41385551e050bf65e888011a7e0d0c1dd808d00ca1e6463c82fd002e07047a880ef0f2e386c1ef876e85fb0bf449b8a530edd01961dd808d10020d0c0328033089217dc235831c88930d0c07584df019e0dcc0e084491b210a162fb908280cb200419d8cfb00ca108c429901480cb200419d8cfb1b4240f46248853019e0704032892f050a0a8c1ef8e9c850b2ee43b78e6b1c8901963b48bb91c8a155c2aa85cc80670044032846d00660bf45dc8e450a5a34c2032c33921ce14cc3268e7b0c523cdc151854307ee1fec4ae403390023684008846d125e019431385351a7e137c35388011b4200cc2fb828480cb20046d080331cf6175c69f8b0b0d4e019469b86190bee2c3c7b48285850a0f1c2744449833a112226fc6051fcd13163898b8c892b33a403b43c39cc20f0a248c0a108eb2fd405d44218bde27aa1d1cc790a290e166648b4a85bb0c7c16e437d914a232c14a8cb50ea104be2e6812f09be1b4c0354345846a234a06cc41307462de440e86470c8a1dfc2b582351bda115c13840578d5e2a6a009c01313e203644e98bc106fa015c507834514160e14388801313e203644e98ded16fe0de418983a3084200240068e791f2a21da210c057141e0d1450583850e221a2c00989f101b2274c6f68b7f06f20c4c16883a3124a0ffc2108749106e08343748df304c20ca45d0837b08df02f41db442180262a621ffc7110d160e8c751850b04320cbc41986c106de129458e438580262e641be8057141e004c4f880d913a637b41a28a0b16fe0de4183888705a222b444c83a310660ca45e08ba114b60af4123830f043a11ec1ab81d51b750df60098922868b004c54c834486d70bbc4074345802627c406c89d3107219945d082ef820a238a132c38d04270b441778c7d0a92083206cc0131532004c4f88ded01b226b41328839106e2bd41a2821314210d1600989f103aa015c50783af0be62494778841508f60b94177c57d044b3cbc1be4213802627c40ea8057141e0ebc2f98347102e11ec23c86cf057e22cc468842100be06241a240d984ca278c19d834700ae283c00989f1022e2a6406c8817085e08943d3809b180242d44e082131dbe38740468f930ab237b43d08a0b0bf2200c27f8e950bc9089602b8a0f002627c41cb8265124a27f42f68ded158620dc57a836b016a16d4321867b0c7e089430f40b585de21ec05a80e3030a2a7a05ac0b51be10bbe44182d11b760bbc1c2436b8fe60daa1ecc5ed0b6a397c1b5c59f076d036602b8a0f002627c41cb8a99068e249450883d913fa1d6c2f688210b9e3d7c63880d9103e105457a836a87b3015c507801313e22a645088397022e09944f1833b124a03dc7c18c250c5615847228a7d0136082c4e0889f1072207c33684150f4209a4505857d1006006c52c8a0c86d700d43a340d994221d6c06c881e84cb015c507801313e20e5c00989f100ae283c23789d304ca17b42f989fd135a217c248426587b2004c4f8836b142211447af8bc504ca120c3d5801313e211440ea847b0d0e0c242c7879b0e621f9a132c057141e004c4f8847517c22f141ec8f5f13fa11444928a09092a07545da847b07fe100417286cf041a22b42638f2f061e1c5c1324495802627c42288bc507b2))))) (q (q (q (ReplayFast.packedGroup 6 0x18d62b7856d002d18a622882310c4f210c311c82b1052160c5474621879e028a30ec643201d063e358835f037a2414358835f037a087c3ba82310c3218742108451031e11aa2f4c4510aab087c235ce4f0315063e2c9882f031e06641e382b10b8a334c2f78a410bf2200c2f488f309e61f5a1e3c5f7207e004a158cd9f1832413c2f7418f8462164c41785cd0b92063c1e3846a831f367c2aa82b10bde01ac696818f187d18762c9882f06823caa30dc6031609073e0e981cf027d18661858ac885fb0bf40d5446b97c210821f5c1ab08d617b41f54393872e0e4c13e46098e4a043a303c251037d0c36198830c82bb1c4c0ae4003865a000a05fc7f3017d04de32381368c0b1ab472c40818bea02020cec0710339020e02b80828a1b200c28646018c1219822fdc6090ced05ce30481728a77182429d45378c1214da009c627002517de31080128bdf188c00941018202004a0b2c1650025177630c80128baf193400945cf8ca2004a2dfc655002516f630e801282c3058400945b18c36004a0b3c167002505b60b680128b27193c00945298a52004a2c1c653002515be33a80128a6714cc009456d8ce6004a29ac535002514b62968012891318dc76d430d8fe61222013c0270bb90576006815c8007000c186438b87220e2a2b5cdf71f6915a640b90f6829b05342104081807e0202226c40b089915964038d7c840b17c4325419d833a08122b1c75d0355127e77c81c488771ccc24f412f989e04ba1cac59b087504261ca81088ab701d43d74559805220422a6c8b91c39150e35586f68a7b1c942c940e78e5a039a298c3b3225d1496016865a840700ac101451d80ea29e209cc603027114363548f6c82670cec09945098bea264227ec69f174913d63fd8c5e89d31f0c37a44df8e723faa262c6a51e9112ee6ee81c4850f0ee414344b995a209521a0c6571cc9027e1a0809e83531e540d444b78d563712221c8030885124634f8e8288eb443c210446b9e4a06aa224d075043d10ce363816a8857424c0de44259e02071220dccbb02d50fbe49f825487db18a400943eb816227421f4c0b109ba180c6598b1287cb062c657821e87bf1f9c3f1831b03f100460088e06826b004409a43cd802243f21e4c0110fb10f1e00883c8878b004476e40a38022028a003c011000d0ef60088dd2877700444854373802224221afc0111ded0c760088ff286230044532430b802241a217ec0111d250b560089000859300446d342c18022307a153c01118010a6e0088fd6850b00441e6427d8022272212ac011126908c600889f8843f004451041f98022211a0e2c011144906f60088a04835700444ed418d802226d20c5c011143905ae0088a16829b279c63989e48177087c66e40a1802211c456186650cd2004c05087ab1812053482640a19586004433480130cca28945028641126a2de4572881f13b6108420a833b0a3a14241608a45142e2e5c2be82df0142005c776816d1b9602ea05fc60f0c2a06ac05f41418c62277209bc1d30d01047e0088a2513da28646d889ca820703a465e40ff82b6184a077c0111e7a44944fc40dd86862112041c76d01061daa06dc2ad11e902ee0e281c10c5210cc06740a1a11e2b8c07f86ad020101fe7628e0a80c317c42d985b501ba196a023c42b05362ee2008cf41002217bc02383d317ea02ec05080110bde011c030800513a101860088db8808f011c03080110bde01fc4fa89b1072a2fd471280ba80ff01fc06d80610022200460b8bf516221d8c7278e4a81b7018406d8c1700fd036e3008801008e020403f8cfb1a0210944298e7b0b961e3c85b873b002217bc6858a390cca1eac8848f4c81030cfc64984e705922a4a023c3bd008d01fe0088def002501865fa816a808f20042fd8a8c806707e48894021828228d2008c011006600847a090571e8201fc2fb803317ea011c008880100c227d409b80810e1e1be46298013158e43b2040c03300222fd401080bb00fe12146118b8c80c3011c019801100c2419403f802117ea02ec2428c23098901867a0807f006600845fa80bb090a011c0088c2300c22c1c26289bc80c33d04008806080ff00cc5fa80bb014200440408bff1951011e03f8011008e00cc2fb88010a1a047c5dd8fba80ff011c59f80bb0bee0044400850d078a0b52023c491159900867a0807f004200442fd804717ea401c05d80a105aa2742023cc9b00fe00840408013002200cc1e3804701760284044cbff188501fe400867900422004040904b17ea02ec3ad80a10ffe2742010c80100fe008435184d7011216fc4b087351b01022603f84d70d4620042fb8cb30b9640f47a2407f9002256403f80c503cd01fe04483430bee00cc067808f01de03ac385873517ea036c27e807f0f3e140206dca2b06e6198413e818b0461022604480c703cd02264008958802300cc0088103090a11d2008c723011220040de801315b6036c12a818d078e0224008875f1dfd09561dd8088837b2fd405d881b17ea18c405d418d808e05ae18580ba81b702244b680891c6e00cc06d8f05022a08e45538add0ff600f40b58f0901920a146378c35062224da081c2390111036e59f808989223e640de4033806602040098bf50176028449082a7009226fc0448fc513fe06344e88f2706520d7c20d8419145a36945cb806301b5) (q (ReplayFast.packedGroup 6 0x44408689850fce3c1c12690bf0ab6166400f8e6f03b600446218a3908420fd41f881010ff20d4470241db8ede2c342108b650a6a1db47b487f71d7a2d4a00fc73f09be0fa403b81dd003d04460ed811087ef1fec356810107ed0e467838902871f2d9421043718c8618fc20f828f116d078662386a700ae1dac29985350a5a0ce400b8f3701b904e635387c70c9904d60f0876a81d70f2427b826701d5039e07380970ab503ae1c889d702720fec0a784f707920f341c4832301d61c3c3888433009e0c0c26f810d0e021f9c0ee859900ed03ae1c889d701d604d45dd83711f9503ae1e4839102720e2427b83cd029e045c238874301d610cc1f5838f13ba0de466c8b6f087a10ae15688eb05a2190441082c704821e1472483e31e5d03ae1e4839102720e241e68915029e11c4075842b0bda0e3c4ee84b30c8220847d3837919b21e0c168820d0bfb1034120437186e220da235c76b022607862968076827311ac075c3c9079a0c8c27b873f062e04e43048b29130a04340fb80951ed203ac0f04497860601ea235c42b07920e440a783cd07120e3c75289dc871f0c8c42189491b1e188a179c835179e19fa0a7c4f707920f341c4814f06460a2a16cc323163e210c179428b809e1cfc70f82d90515053e3c4814f07920e3c1c889a508d60f340738bba887b0fa4215414f906e0f2439c838f07220f2422d89cd134a11ac1e68389009e0c8c58980e7021a07742138700803f17f4027843d0222053c00b801f03321c021c7c46b07920f341c481ab071e1e6c58981c5031a1dd432c81dd06461dd424b84270ca5196619c865398b61082088c111087b17f459c42f3887a0bca235cb130f3a1e2409a83c90e660f34191809908d62694313810c88d70e240d5838f031a0774329862708d5194e225845b092e3cdc210464d8a661daa313c69f15d515e629685f6803f225400f4303862e1cfc1918303021a1f0c073455b8e7e0c8c04c859720e2043229cc167002513de4d281ab071e063226bc33907e5135608085ee880f118416843f9905e0b5c2e6407d86d20db411682848067135403e803307f206ac0b5840709ad12d634f871b096a1b5226bc71f06c1135603e803310e205aa214c27f06e50fe6203803300fa05ac214842110e20d0c38f894485ff0d0c00b8abd05fe0fe21efc6650ade18d433f875f0b1e0f7a214c7a9080f01f40b58033080e1dd4214844b0e421a7c22d84210daa321c2688f3709ad10a643a816a880f00cc03e816b0eea12440d587210d3e08c418c88030e0a08ec5e043198f56193a128c7210d3e1f1412883190cbe1f9c27b86d4806700cc328429f9f5a01ba04ec5b1020220bc35184d51e5501be399865b00de059c08086a310261b5421d85610bed01be39985ef07da16fc2c188130a72420403b8579063e446a019c77500fa05ac01986290c4e087c0c5809d085220bc2df858300ee08ac2ad829f00de101c3fb8ae8880f2ba43fd840707e5027603e816b013a00cc10f81bd0316189c64781ab038a0954727837919b211841688a6d0fb5189e0088a39084100ce00880330c9d155678a882b0b063caa019c27d043e062c1228b950c9a062c387855508c2118c225809d037a087c12a8775006606ac31381c50c82337c32946279962189a329c7db06f20b42019c4710842087c04e81bd00fa05ac12a8775068e108c19d86530cb20cf41b6822f0fda30547c7803318f607141ef877d0b3201dc0bb81670a5e2a4232cc3b501fa28ea329c4210676108c04e807d02d61b941b486531df606e4643409d80fa05ac04e8421047219360088a38813b01f40b582390139135e1a1871b0d3e10ec32d889c813b193403e816b043e004432c877509ae02c426e873118760b3c2fa81e700a202743fd86a51146198619c873689af062c3ba873309ae0d0c32d81010cbb20d47278665089617bc1f985d71e6d196e3528c4a8cb332c40c544d78d46135c36a464d843e01f4326816a84df1ccc137464d8c9a08e40c5426f845a22d413786de85fb16fc17e4655978a1082329c0fd031d057e0af85e487f304041fc46518022193e18588368c9b0c2c72746298022310a310c6690795153628d85f6880f040435187fc86bf20dc3da817a85fb160c03b418f977224dc019417b9bda2bd4189415b812a00cc2a6411d8f66047203ec6b106be087c3ba807d031632c4203855500fb01f40c7821f05fa0a44316859b0cd21dec3bc82550b6a395c0bd828f1122166c3078e570e8a02cc759815a85fb1ac41af807d08421dd402382fd080f189c185404790062e2419d84ff0ffa16fc2c186a900ee040428e80471e1218d447142fd8d620d7c10f877b0ef21dd431382310356095441b8af505aa1ed40e7820d05fa428a16acded0527154c41b42918b4e054e304837282a30dac0c6407d8d62063c10f835f0ef61de434687750c4230a433286690cda19ac03e86290356087c12a815107aa1934203883e82a306ac1e7821f04aa0a441498313046a05dc070840705aa05440a985ef07da001c2c184a300ee14e484085791eb60bf41aa464d87b61d540a8851b07d901f610f807d04621144235823108a219a433286b10c9a0cfc55d84f389e6200c67b850d0e4e08ec1c98d388c9b238c325c8030ffa1aa427f8f6901923c242f783c50b7e160c748910d00ed) (ReplayFast.packedGroup 6 0x160c03b822f1a060d9c8528285098206e436e417f80121e6c0bf81fb166e07a44e789f51ff20ca43b187f5053e0a044de41e982fe07ec1e68b370cda19ac16782e308aa00c45cd883713ae1ed41948ee50e920af41db860d03d206b20fdc17f03f627d43d68e4700121e6c14f8145137907ee0bf8b3702fe0024171879b0cda19ac22a8397173600c441b82d506be24b43da88ad03f61fcc24c83b71e26075409741fb8f6a24b401883970cda19ac13987f506de0cc484e8b890c5616fc2c185b5098601dc10382b30bbd05fe004879b1c5e1c6c34f8c2f069a21c4401862703f6306406686650ade18d40bf8d0b0ebe3a1c04e84fa819b38bc0fd869f0f3617dc1f685bf0b06033421d84b4869b1e6c38d849106830d8443842ef90063192171c03f13de002422a9019158620dc38d86650f5621c4221833f05dd0026004861900121944004803f05c605460d5830b107208c4332860902a206f2171c009077a087c0198231078e108456186090cca0c2c11888e30c9602a419f83ed09e6146c771420783a60614060847d08f2234417182d083e31dec5d186be81e31a343bd81f080db16d40788e568013081c004803f035e01b44f789f7011a0e542f6867f1ebe068a10ac1af0d92234441a87b31c15081e1038009166d081e03689f3001227dc346803f13de247441a81af1a1633643d98313078e0f344e783290fea12647ca82110e2e425413389bc83e3085435f406d95860026334803f0cd619b40048c2300da24744f789f713e627d43d687111f963fe409ec51706ed01b6004803f027a0f340f88fbf059e308c03688371f8e3d1c388820680db0b3c5dd806d14361c441a6413d801200fc0f88b07068e308c09e8fbd106619b4335806d0892286c3dc83130a1612341a08117016a0f621a0c5ed0cd619b415688d513663d6413080c080db20cc2f6866d0cd61ed42a9831310f622b41cb806c83e32ffc58340098cda19ac332803f001224744f789f713e60fe41e689cf068220dc346846106520a9415683130fea2224467859d09322e741088d0903e206b46dd838286830d044e743f9878e277c0e780e3883a3482004c665007e038c50a83f9079a2c1c4ff89d50cda19ac33288330f6a0dac2f689d5074624a47b782bd076e002422343f9878e0fe44f240e3960e1b84336866b0cca00fc41983ff079a0bbc071808507162762071c8330cda19ac3da855306be22b443d868d0bda0b3c036c06d0e2e04bc0e981d50cf600c40718329076d0bbe17790ee87ff0f1c1ff89e90892073a1ffc3ff0726107613380ee87ff1ed41898553007e0ffc3d581cf0d1a17b4401891900da1c3c221833f0c961c621ffc9e107f30e5c0e7c2ef18cd038e01880e307b101b64688bad00da16440e7406d8ef601b435f43c78136011c2178b1f02ce3a121e2c5830af10e8e4898f80840f1a2c2f686eb1f2a20dc5bf820709320ffc7c08d4509350d363dc87b70cda20cc7ca87490a16111a1a0c66510660bbc6cd42d7805a00a40158f1f12290b3e25c8914839f073c2468686856311042df85831d2233ba104c42f105506ee78a85550b7e1e920ccc32f0a4a0d343604161842e166c3468c77065a0cbc49e86c10a4a166c31c8ce4829b31044ea413594061a344ff412f88f63bac23c4127872e316206dc797026902c615580dc810b036c3dd4067845e444201fc067007e1e44721403f807e019c11c82310022021432a403f807e019c05889cf010a277c28187a88163019c01f879b010a137405882cf07f218ac09383d3224e2f544d34073865a01ca07ac5810a6d019e0428def00ce021466940c781a6275a033c5931bfe133c2fa85c9010a019c1a0803f168a17bc7ee88f3018e1c1c0b081bb1b9a1abc15083c70bc61fe470b82d709c61eac104823b14720532042c12f0cd20d0479585f5007e2b2441a844b0f560ac404280f503310ac61a08b370d3a2a9c77f86a901522c22005c00b095a1382097c03f0b260ac407a85f51bfe04bc2e440f58c06186c2e48f2b01ea0f1a158c5930f1620bc79582378a5a004c0cfc19f02da30220ccc5c911e608dc0cc843117ee0e8a11bce1b0faa01c41d1412f91e6027a01fc03f06823a4204dc80309fd019e15885c8807f019c01f809b01ee04bc1b690b5078a1074564859280cf019c20e8c4f0b2608dc6f7441d9792019a17cc1470ea5019e033803f013625a420e90b505f2164c56483c588963c6c3b1406785f2019c2c983c51bdd0be603386b4813f004c6cf85ee80cf124c2c98def100a170c2c980f9068201dc2fa833b013e019c17c82a7011e1cfc27385090b2e14ec00b84bf19e61fdc2f0449381f20f1e58f882e85630f1c15885c4878b313c32b8c79013e0cec53e8229078908de3c58685046e209c63c833b004a0a9c03383c4887f10fc2494393872634841184587812e161a262c5f509ba079c39c839f05ee13145b38b130d4637f428080c500ee17942cc86250cca09ec7994653907a1082326c5330bed156e39991148a43063474781aa89ef121441044df8ea61d3c3d98520887b1cfc1414433867e3d0c04743f18ff61abc3568cc0879314b43b8438786ce1fec718833e83bb020c51d419f82ce044468f8100829f067c1838741070d044629a86ad0ed503ae1e483cd064603ac0a784f70712039c39f8303062e))) (q (ReplayFast.packedGroup 6 0xbf4416407b80120c8c39f884316422a3c03d87cb1062361c1828ec6820f07ec0d68107011206b42cd8c230fea14147b741fb80120c8c39f8843164209e20d6c72700120c8c42184ef16422a3c095875f0fd62c9468a412b96a2304c4714107835606f4747818c809b037c425863f0c8616dc0d68219093a0134083812a83d3002442186230f462c7c17e8b56839f146c30741618bda05820e5c3d71885053e198868b08ba1fd4018859d029d071e2418a38836318d40ba41938b3618b45a1417f8c5617ba0bac64d0bde05b400b415f985219940e74081832a1fe404040db8e5a1a9c2b240cd86a217da062c1b1027902e678485c8815315640ba835680db02a4062851d1699019e79f842f0676082458f90170322063a023c62d006f19a42cd8f5f0a2200dc2d9860f035e398425382da807f148c51f85908013011c30c80b9008e00243a1803f00da24744f7808d0756273c2cd86691baa0ca46148f5f0fea019c28886970d2a0e6a036c009008e1d0c01f80cd16be35ac2cd86690c5a14445de806c8173011c01f80b902be27bc04689df0b3610bc19d8b428173002406d83cf0171057e629804681b7011c01f80da82730e5c1d540db8c3201ae3348b5f0a0a417a023c009008e1a843c5806b0172036c0d584210f521ccc32d8a870daa321c11584d10271036e004878b008e01ac05c80db07a61ccc543865b04561a8436a84d1190e04e621d81651d7a05fa055c31504a202aa06dc3cd02e21d8c004803f08ea24644ef89e117520e0411d80db13ce40842298ac3024f19ac33685170395036e3de82ee81731cc42b3404781b60c2c023883880d700243c5819300121e2c0cf8f2b0faa02e40358af705520fdc7ec406b9e560fd41518139105d011e06d804703560ca4075830b04620024332866d024e01ac05c8421063a0ff41ea8477178a0bac15a86cf109902e63c5819f1e5605fc1f682a30a6a42c2035c0d30011011e06d830b0012011c05c8389072603bc0358839024f19941e2406b85621e2c748806b0b7e01dc18f843f0452171c1b382dd01d21fec783853519fa0a0a05cc0db061620e406d803f024e0dcc2f580090172108418582310f16199433e83c519263a4403585bf08f62f1403b83090f56171c088815f01d21fdc21f87d306d9049e06d830b1072036c00480b9084205ac023818b061600fc0de823104aa1e2c332866b0cda0f14035862b0b7e01dc1598127038e1ee45e241c785a2083426385b30a2e35ca0ddc3a30d161c4458b8f9503ca0c1c2238073043229820c9c583046d05fe1e285ef027316fc03b40db801200fc06d80d30756071c2f6809c824f074c200847881b700243a1803f02fe0f34167819303761d8c0b8809d01b627cc4e789df13ea1a2c1bf8d5119ae0de428b40db879a05c41678e471bda2bd406d8139024e1fd428b837e8377064c01f817f079a0b3c00481c713de27cc4e789f5065206ec230846303cb1a2c38883791f2a1fd424c8312839719ac33682a5010e2224458812f03aa19ec6dd85b4838f002422a81bb8f1620dc41c87ab0cca044402b84d50b7e160c03b846b1e560a8c1fb419382fe0f3400487430dc2064c3b18d0b037619940e789de837705c41e68e471bda336c2ba419380121e2c3de86a70ed614b4088819f188e015c23583431e560fcc57b85bf09a905fe004803f008e02e404e876302fe24744f989df13ea1a2c1988b6f10721fd4335866d0b3a167c28b814f073a35ca0bfc0090172342c01f8047001202e404e87630e86036c09c8e470f16199419883c500d616fc03b82b30cda19ac5bf82d1115a0e5c810830f08f6075424141278dce049a09cc9e512320e5c3458b6f107219ac336817b0a160c1c24681390fea145c5d441398fe6313401c40db93ce0e5c19881ca813b27bc5008455072e278484b8c2912a2117466b857709060b4404e40b98f16067c2178b89177216fc2c18d46808f00243c587bd0d4e04e475681110eda14b419f8e9100d616fc2ee85bd01b611ac15082cb053a11a41b6801701d203140c981c68013011c30c8008806f18fc01b4009808e08c4004864f1586004433280b880db18b433483c31ad62234033c59b00d9011e023803f00ce03362f68b5e80cf011c01f8b5f16ee166c004879b185e13045c34047808e17b4004803f008e0dcc13f9050808f019c4fb90610892011c4f48e4715ea37b41988cdb09060b440429021013b0754037c8ad025d011e033906113ee00240238a1b013a2764194806f2042271a04ec067007e280c004879b03d207ec31a40478f3621c440180470686276403784b480cf019c0bf869305c6002404e8e471a161d2c33280b913ea275c68283fd13cd02e63cd871b185e21c440186271832033204ec7630d361a4c3f886890f3622d41c98e4715ea1ed43a5809d13ea24b468289e71bda02e40f290f0813b1c6c1a0406780121e6c171817f0fde019c1e682cf0d361a4c3f8809d166e27d44eb8fc71bda19ac70c8749057a111a04ec71b10e202741a18f471576110a04ec7ef0f3638bc617820b098235d42d983fb1761019e5c4862b0b7e160c2da806700ed01be0dd879b00de1ccc32d8635013a081c41789370b7e160c3fd843a840f0fec4138c07013e360a0fdc33b085e2e242d8893683d300243cd833b085e2e24037862b0b7e) (q (ReplayFast.packedGroup 6 0x15143608f1f0fde1a4434785af0c2a223c059833681cf001c6b589390bce083406dc5531ec21b22065c04d08e2032c16b80db0f061e042c6838b046a3e7c18980590cde18c442786830be61caa06dc00705ae11c4370902f06523e7c1e980190cd21de42a785511b2a1442065c007029a1092054c18703120d6a026c027009a02a400389dd0196206c003847113ba1914323881d19b2034c4ea8915004e169c4ec8d5b01b6154c45d820d05860ae417c86c281b728e43a782b90ba902a660189ce809b001c4ee804d0152206a026c007009a2774013807b81b61212026c00713aa26e438b891513ba013407389cf1e8e247c5618f13106e2bd463886650f5604b440d881d1ee618ac81985ef02ce04d46f9823502f601ec16f81b0826b1a246ad8cf1010504b63d580270dc21dd424287770f021a9c10688ed0f760b7c70c817108d6173c0ba40e7800e01344ea89b90e2e24544ee86e108e2032c40d881d0c560fec0c483d3139a191466c85d5058603c413489d90aea1ef422581e119e2059c0bc85388197001c4ea89dd0dc21dd424287770f7a07844e6817108b6332c0e1404d93aa1b84065804d139d032e00389dd0196050440d40cb800e11c44ea891513ba1e04054881f07a614bc3348cd90302031e0d780ca8153001c0a04089855206c203dc00713ba247c5cb89151036191c10682351bda276476c811d06be154c22b837c809b001c6f689dd028219a46218ac914e6207c0d7808508e637e2025c8210379009e075804b000e009c11880a10ca2009c0a8404b800e009c0d581bd00960dcc19481c50c8205ac148818b009a09f439f83230606055c0278317077e04344c287e70722093485f8e6f03b60e92026c68b042e0f72025c0070096062c0e28641035605ac03d827d0e7e0c8c026818d0606055c0278317077e04344c287e71c3e093485f8e6f0b1e404c0e48686809b05ac06f804d000e0714320881f083229b40b58d0902a901ee345864106ea085c3898bc70fe60cb41978a6d0a4a16ca03cc15701cd012e00380e10389009e0758026806339f467083790111009e0038027140e27fc4e8892100f2001c50389d119c22e5c4908e7d046a22bc11f8861041a00144f08471009226fc793871705c2012c895855f0d8215740964027800e031c013892914323a7c2f68b7914da207c1d2881b08321d0c3a3854f1e5e3d7c42785bb01a6037c5098b6f07c5009e2f68031018e009c0ac8e7d026a3c84054807b0e2224044fa4159800e24e450f89fb16fe37b40dd40278062031c0138fa1029b034c2424027800e00c4063893913f60ca4013825f04ce0e844db4031818e00c42f6800708e2053473e8a6d026a3c84054807b0e2241244108b971ebe213c3e7834501be1cac3434135800e29b473e87f10fe60cb419781350a4a1c4482485b2829b001c49c8a1f0e221a2c7ca8bdb065207943fa8ea30cda00bc7af848f0a92190c10640318bda001c063814d1e4205645368e7d01521fd406983a51f3a16ac01840a98fde1a4405441978f7a07820acc00708e205340ac8f21018e034c13390d1136e26643fa8dd907162e7c10882190932057c1898371109d0566063802701c3034c27b40a98d1e01540544027800e3c8421289cb205e3e541d38353178e2fa47aa8f5d01c21a3c6a2855f004e0afc2ac414d8652031e00389dd122a275441086410bda3d7c2428783103e213c0a684170d96031a0a6c00713ba19042f6884f103e27543c184851ebe2454069814d13ae2f6c36582d10bf9055e19183bf051505562cf85250b7504d67ca87f51cfa29b40cc412d80c60834460832109923e92083c16719e2067a044cf9f0d9501ee7ca8e7d14da4164106848f03321fd203cc6fd13dd00c619480310fea008c684859d0dfd0026389869d0315001e083800700123e3c0444007825a001c03c800880cf064c0de4007825a0ef410f816b025a06f403d827d04aa02240f480670c5a166c33480a30842194c3da87b3072a05540ec860f0c22147c0ac8157000e128411e81f4825b002404480d700ce04b40f48669159230a468990af1232058206bc01d06e5019e004812d1086019a044c107011201ec14d80d70012210c3cd81ac81af02240048079011205ac10f81e9037a01ec13e90c503161824290408980122414004884301121e6c0d681e901ae01ec09a837307d609fc0fd41358012210c044879b035a01ec5ef8009108602243cd81ad03d2035c03d86690f52344c167816113c10226004890503d202240a9808900f60f4c0698135008e280a09ac0eb059e01ec0048471102e05844e889ff137e04d41948f270fbe3b320b0c669106a1ecc0d7862d0b3606cc72b860f1ebe09cc059851f0f910226075807b102e3c34044874302c217b449089d113fe26fc38e8a0106523b3479382451af20e9c75f854f128206142f3416180f63c34075805b01121d0c0048471102e19a402383d313a227fc38e8f270d7e1b0419485470031022603d8f0d001219a46218207011213e47de8bbb032e05841804207988606cc5ff40d78012210c03d8aa11b92035c54741fb8f52427462141ad99860022083c905001101ee0048843020e0ea403d41078012210c21c8b15157d01ee00489050012210c03d82d9092d01ee0d681fb00f61e8c00483230e7e210c5908a8f020e) (ReplayFast.packedGroup 6 0x332c18982a5156e21f444d8dbf0c8a087440d8acf016e03942d285f309463cbc1a18119029a0fca007c00708e2000c50c8019142627544948ce106f2003c62186690c6232e447d8cb10f721d1c2a58c0d0d0617cc406400f800e000c50c801914260de44ea800513ca009c2388929006202f40838f370faa3dbc0078b6f19961a2434a869706260dbc057812d02a100c60038a191f7a285424288350cda043a007c0070006286400c8a1313aa009c2d38f6f001e106440e82c51d7d003e0038a190fea0de45b78ccb054a36fc16888930626226c43e8ce1156e15fc322881b0a96003c10e8acf016e03942d285f3095e19fc79781590dd5003e140824504da1a0c33f83830242075a001c0070032000c0078a1f13ae27d42098fc70519003e0018019004e1c4402d80070e221a2c00789dd139e289c6f690b910c5003e003803113f6003c3888bdb0d162c5c6f682d1115a0c4c46b830700ba017c20881d30532085c5fd8da506a61e1c03984a50ccd003e3888bdb0d162c5c6f6831310fa169c007840f04323a8c3ee8e7f065e38f479d400f8e222f6c3458b171bda0c4c11a8df304c21c443458b17211a1fcc22a883708de366a001c00f00060104388801900b600c205ec5d70f1a08da020c00f00061c443458a270032016c01385a709662c5c7d3810b0fe601043238baf103e05f40c0803f19960c4c15280bd113622f46df825f04363352096c5350cca0fb205ec7f31372158c1228383095e02f42d2403f8c8e19a42d08613007e1a0a085c0030e22006402d868b001e1fd419380411c92191c4e683a5103e0fec5a180ff820e0fcc49b83390c6a014e29983ec80831c443458a270e2233644314003801e04b43f98e19004e169c00c89d71cfa24b45cb8ce1051e04b411f80410e1e3c3419180031b7e001438b820d1196229411a88ef1142092c14a80ff049e014a07fc7ef0eee1d4c25884de80a7279c4968235110a0a3c3f982710aea177c50d844b020e0e0c05e810b0b4a17cc2518b1b068604641f983fb1fd9000e33484ab000617cc03c404188e20e2c73e892d172e338411a88ef0fde01041278777129a162437d40419cfa24b45cb8ce1051e001411a88ef041a222c0298dbf114222bc11f887f0082092c44287f30fde177c1c180bd021616942f98ddf109e2c6c35e811910320d52029c669188629cc2d18631035e1eec2b8883b01fd01063f987ef042e01041708ecd074e3afc134824f00a6206469e85f3109d04b600c812d13ad04361df83171652013c086824d029504b64968005172e338473e89e7046a0834477812d06521fd43448c230d1a157c083824f02a219ac1c585de82a320d47e187ab015e14d43b983ed055218d2096c66914e618c41278510801f001c2388019004e169c4ee8a1f0e221a2c58b8bdb02a21fcc7518155079e04b466582a5055a021c6df88cf11560a540ab8743020e003c74084a90b4a02dc05e83551b360fec22587d507ea02bc154853502eb18d41f6400f800e1c443458b1717b61fcc66582ad11d60a946df88b711023a8c49c878700be37cc2a5841f06aa02dc69e800f0be612bc797867f163a056608c88331b35055e0038a231fe207bc2578b9c825b1c445ed868b162e32c466c812c82ab001c50f871102a21fcc7518bdb0d162c5c4f68cd7054a021c44888ab205635cc6338e4f159204a61238128825b16840964151800e17fc50f414d8896366a017c71117b612cc3458a27029a00bc22c8c71078204ba0a6c7110d162c5c5ed8863010e105c4588183103d04b6003868b0e2224e4156830711d601cc3fa8ea30956084451e8a8481532054106841721ad016622d83e71071006600c80590259013600389fb13da40d419583fd178a2f8452b8b3505ca1b3c45682bd061d00660038019009a02a450c89f3146e001c50c81f9028102a601380e7015105063ba84850d4e1ef439280c78eda32ac3f282f5064902a6003805907a6009c0268425139640bc4f680a9093e36b43f890d109820d5c06381408153009c3ba80a882831a9c3de8c4708d604d62e781b08153001c30480a88033016400c812d804e047e393869d168a13bc553803d0c0e18d200cc007004e00640738a18821f001c50c881d0832206c32386451252047412481fd05d22ada00cc01901ce009a00cc00707a6009c02c804d084a272c81789ed0032127c6d687f121a213041d38197018f034467885cf0b99006600389ed127211c43ba8197003102a625d80070e4a17d42b28b45154e3c2406383de8033288c3bc8329003101ee2fa800701a615945a28aa7007a3c242e485cb0ebe17ec2b085970c023a5c3f3405980b202a4013807b1971039e069869d0bea2a9c1d28f09018f18ac2e44079997218c43ba82f280b302a40138059000e27ec393810f01a62d1476284bb1446199410a4059800e02a4393804d004e3e7c1c58079136e12ec3348c290c6620d406387ab0346016429f8443022a18bc1898613015e096a06ec0dd002d031e003802700f212ec33f80b98c561a7455385f5017102a605480c701b7001c65c8a18818f001c0a68a18815302a465c80c6819735ac06d40c7800e02a424f80d321a102a60a680070196013449c8425205e27ec08f83cf1ad604b409a80e703a602a433480c6826b001c4fd8ab5172104b602f854f0aa2)))) (q (q (ReplayFast.packedGroup 6 0xc8c39985eb06e60efc18b8985009e07dc12e8099003e136c31240dd8e861d1c2a5854f0cfe16cc332859b00a5009e0018019004e0374358817101b206bc05f825f021e2dfc086814b034620e4194837f024e2e820d7c0030d62190441088a91ebe207c42782c7035e275c4e78c8916fe00d4168874710f6153c79785b30b76075469741af8c82207c1fd82c7115224045368185002641b20c2c743008e1d1c083854b0a9e1f5433f85bb0cca034406f83ed135214d41a1907681b327440728921140227bc0d98fa119c20de420980d916fe37b432282d10e8e21ec1c682c503aa302a0b8c5ed0756274407284130c3e207a06ec25f014a0224864804c8113039400289e0804f009c00c80890091032608386d10eda1dac2358111055214cc21380dc81130c8c00187330d6203240a5810d017e0de404481470d2632bc727866d0652386409e87f5055a1bcc2ce88c909c902262f687430d421e2402381070112199402985ef07da155c79b4089906a0bcc3d5862b01121db2064c5ed079e0c8c23880411042190445487751ebe207c42782f307f60b1c332805300f627644eb86931c9e006c5b7813d0baa0ab43798185119239dc2dd407b9042190440f82c70bda213c7af88a914da032400985ed115219043a3854f1e5e2dbc2dd80df07c5014e08383ed0a6a14cc1a184d6804f11c400c8053004e24544e8810d13ae27344ec86410bda20841e5808b0efa19ac72484451c9d009e0138005017e051c0ac8e4e804f27840bc807308ea24644f389e91ebe1a4c124866b004e207c72788c305a242841768b7b0fe9014e19180030e6600643c4805313a204344eb89cd07d619040208f5f06f2117404382a51156224403d405380061e24350874300a60cac00280bf01ca17b4023837919ae1174152889102b2319c51c8c610441014e00187890d421d0c39989e102f211d46fb86d70cb6011c260822b0b76346c06f85330a5a269c1df801e8033000c00c81ab0316131413e8053018708c41228bc080a7006400184c507a6030c210402799c2006c013401399c2004a00cc019000630ac029404393b2418402189f680a7137439885f503ce014c72d8cb31caa416c2f240318b9e01da00cc01907a600c2094cbe5028d030e06180028063000c06180308193338450d80139c26006c00940c389ba1cc42fa81e700a62d9c72d8cb312b2399c3fd84eb0cc215aa018c9e71376051461589e8803300640968031000502964e7810d139a40cc1e8904480631ccc26e85f51c6a0bdc58985011bfa01dc312827b2185006600c803080f7275c08689cd02e2406c22d8d7318ce1d0c439812880cb091c14b4031800600c42fa89cd073e016202ec08b003608d200cc019017e000c399805d0062056202ec4dd1bee393c0a340538bf2029200cc003003200c639e83e90e6617d45b38e3505ee079c1cf86a3162639545b085010bca161c03b83390bae1fa42fd401986460062013ce13041900661f487330bea38d417b80191626102428089a700ee17cc02085d6803328ac315881e8013044c24a40038006002400c82311806009a00cc003024208c40d5816b0316017400c8033146d00660d582310242095400c86650cd2041c06185ee803337b41bc8809062639f45cb8ce10469004e03d820c8013000c0d5816b004e014c3878013031600640188421035e09f410b80090d561aa455384ef186603240df832900ca0fec1a941af8006009c0b580530026062c387832300bd02e62a9886f05a101ee66c81fd106a20dc335840680bf01ec08f4031800606ac62d81208033034c01940138356004c10f812104aa39f45cb8ce1046a0de46578e4f0cda118418940138356048400c805d1972004a00cc12104aa0064210801302420954670866906f206bc02f40198f021e0c00c803106f2335c2228afd0625014e001816b004e014c0c581c5043e000c0b58121004e02e45d741c58006009c0b5805301a6062a003c0070c01028600380a08387001c25d407f800e01fa0ddc007219506ce0038824835b001c76241a3800e2ad20cfc00721a106660038f9c830f001c1884183800e3fc20bdc0071ff905e6003902882d3001c1644159800e40aa0abc007209105560038fce82a3001c212414d800e11fa0a5c0071271051e0038a22825b001c0fc4121800e0712087c00713f5043600389dc8217001c4db40e5800e281a05fc007143d02de0038662815f001c50c4079800e272a039c00713d9014e00381c50dc2014c10f801118862ebc3158caf0cca17dc28d8a7680a7001c0d581c50b4e017400980531971017e018816880a7001c0e287810f0618c41e7825519c2207c1478891047e22fc3458053145a1fd42648fa50955014e05f834b0692051c78f40138026041c19c856d00a5017600381ab038a001421040318f06225a00cc40916e9003e41a881b0c161d32001c007000628640078fe9000e27cc50c8fb120bd004e05e81071e6e3ea41f982a3068601dc29a85cf0025003e003800314320064013800f0e1e3c34191805d083600c4020c66900f100c600180191426009c007870f1e1a01741bc89d5135e1c54494803100821fbc3f886e3173e00ec1c1405d8bea0c8c0864041800e000c50c80191426275401385a7000a279405e81071e6e3dbc3fa8ce3000e2864670837916de) (q (ReplayFast.packedGroup 6 0x50e50090af1fa10216001847101ae021400080ea810b02ac042413f803a000a042c45b038d0196001843500ee08bc1c3800280bb000c06e80d901ae00747ff80651a22392466b866b066228e470c831300ba0212032c00301ba00ec06c80d7003a3ffc15d80510e62117405b809f02ee335c1bc8313111a229c02e8064816f1cc426d8c870b3237dc344851309c6199c81686ee813f000c589843500ee02dc11781a921ba1b7c3fd8cff013d037608d80030076037415d812780a2022a075c0c301d5046e026803a80cb319c0d3833108b635cc1ed887300c9036606c89e108ea05e4410881f1ebe030c4f3837908e209045b782d081b300ec06180d9123211c4075804c81bb000c1da85f90bb1013600184dd1c6a079c09482d30c56013206cc0030be6375c4d340c995ca00fc25e8e4f010f2e442a88746807f1144638403b810e00ec3b1803f13e6279420189f31de2417a01fc08700761d8c01f80d9019224b44fa811b14010326043803b01b21c4402d80c881b31d8c4f3891913be1c4406e83750e5e31c44998862812b030c548885d121d00ee00180c308e200fc06b8095142627944948d1913fe3a7c22e8cd906f20cc46b98c670f5a207c21585170075025601f809513ce28042e986411c9233645cb884f0662049a04ac03f0d161c441f78a27012a036208dc40315ca31c432485d317c22f1459a87e108ed036606189e713c205e44f284751f4e20841bc881f04823d7c168403f8186021c06c8f0d00b6046c5b289e71376279473084b317ca0dd466c8aad18a618c433486cb030205f401f411b82363c3402d813f1426359c4e1413f8ba603246888b971c92335c1988e190cd604fa08dc0031e1a016c4f389bb13ca3c645b7824506ea2e5c66c83791f221b2c16887ab02ee191c4688cf1103e04441fd841703020cfc4ef8e99134e17cc0604087829602fc03980af02b21c44345833116de2b2441b8af51c9e335c6b98c67010e0a942418527115622446ef8221056e1b0206cc25f01b2037420183d115c9036608d80d916ca020600180810253175c73241279c32177a08dc0c313be279c48c89e50d161c445cb8a27162e336436581770c8e207c1d28baf07f606040be8cf1023619a401fc03f0c2d046e00183b307e2046c3fc88dd032a14b46b8411b80060ecc1f883230ffa340419f85db0a6a35c421e410d8186106c075c6310c4103764f38919005e279206cc9f5123a27cc4ef87110193174c04a40c3868e000a00cc665003102ae22f85ac814b2fac24440998db60062001c0eb000502567248cd710c5022e39885f503ce137471a819b0a32166400340898d26206c3a6860b195d01ee2a784150e8d01363ba881a808702a4189854f0a8a223486740278e2a268a00fc81b103e103422e86da8033206c3a6862b0a99004e0d18836800b26fc0a28a028007000c00c81cb000a06ac090801f037a19040138b790461001600c80030396006400282010005001600c8005003e004c086825f009a054c0878ded01ca000c38d869f10062bac12980170c6a05b42f781a30c562bd441b83291baa0dac1db401380061c6c34f86b100f6054c4018aeb04a618d400b81a102da0b3c2f783ed0c5605342ab80b71036207c4278177058e004c4e889cf006a034c4ec40139036207c16382cf16f206cc0c28013008501ee82280a50c820222029c7db16b20832002c0050296009c00f80e50bda01063168161006d009e002800300321c6c34f801f004e0f4c039804100f5009e38d869f004e057c039801b9006094c31a8052800b006400181cb0006006400d80050082007c38d869f00f7200c575894506720bfc04a856f00a5001600d83d3000600645ef8919000a010618a89551b45006e00c801f000610a4191871b0d3e0104013801b00921904410877504a20bcc332805395d60ce400b816d07da17bc0ce8557016d006e02989cd1c92006a029caab0009009e3de878903c202ac6d1401f800608e400c401b859e00144e689d919ae28e4045801b107d0016002801313d100660018019003e0f4c01381ab031609f406181bd024205c421087890d420484320804f0b3619a441a87ab039e1daa027c107009e109c79b846b0a5a1f040ba404f8132014c18d8634804f000c3588019003e009c06c83d3009e068c0c3404f8bda19040d781ba804f006400f80270006013c0aa810d017e01e438a81290e2a17b41bc87430d421e240238329048a40847cf8e1908960ab406488c90f56077a027c019003e009c2f6847100061ac432088211152207c1fd804f00f6275c4dc83cb028a1994334805313b101ee320881f07f60b1c2f688a90d62338406e84710d6201ea06fc1451345013e2f68641103e2084163884f1ebe22a41e989bb2182273438a814519c21d1c2a78f2f0b6616ec3f780df069e36141f1402788e227440728921140226fc38a8ce106f2009c8378b6f1f3e050c12b82d1041a15fc449864504da206c797811b03ad009e1bc89bf0e2a039423885f320de2dbc7cf814305a215fc5aa401f8032009c00f82310142194200fc1bd024206ac001801f009e049c0b8c0331041049e19181210e661e2419481270cd2190417941278f121a8404c83fb1e6e0d4c11b820b0ac21b7a04cc10700a61f542b686350bb60ce43e08ed2809f048432082c0803f) (ReplayFast.packedGroup 6 0xa08bc42d00050446211800281e70d8c00140e9845e000a064c22d000502461d9800280e30ed40014037806e04fc098801d00e204fc04840b5800604b419d86a1020e1acc06483850c6a1d9c1f640b39892000a01ac0c30c6e166c00e83cf05ce3ca45488c891ad60b1c01a40a7937e1c54500403595ea00d43a380a70a9e15142dc85af0166359201bc07107d2007409f80910c6200da048c003025a0a1c19d80910f121a8409c810701b2032407483e118110246001833b01221a8c35281b9020241da048c0030e62321c86e8e4500ee059c079833d169901c60618071029e039409f80af01220444087814b022e00741e78ded03462bd441b80b507b21824321861f0c7e055c285850e829f0074081813f00e204c207bca011ad603da054c637011a18ec49089bf13fe28041ba8b7f015105364df871713fd01c6048814d00e218c409f8037903600dc5af40f7882e218a038c01d000603dc6d48c250c5613641d28e45000e29f403881910faa08ca0a6c13f025a024400e81031a4204dc0a08725103a046c40d8e9f1e1e050c38b8821137d050e061868d1036062400e83cf0d8a341c6f98a2700c6098c2ea88cf115611545618b070a8207345be41379e1a050c09b84f7003a03fe09c80fe82870eac56185ed1e1a016c4df89ff14020dd45cb82430af904de02d89ef137e27fc5008ded16fe0dd45cb813710c5040e00180f70c063e0c2e585cf0bae133c03b8a7d0446040428e40918122040c09f813183462b2208fc0cb00a502460818631022e04c42f6859b0121040e0818003018604fc087801d022e13b4072811f03462b0c66c883715ea099c33280b503060f64083817e8273000c083813881ff000c00e8107067603fc0a141378afa04da0a2c12b0749046e001801d020e04e4001801d020e0cec08d8143977224dc60a8af708da0fb40e087670ed214d43b0807308d5040e09884f700060074083810302730aac3ea86af1c8a1e341e4410380060074083813f09da0ee419d80ff126e305457b846d036e0fb40e08535020504c6001813f09da097c4f7892113fe0e5c0178267140104ae74f871102ad046e001801d1c8a166400e81070f1a14b43f18b4907d903fe001801d07f6391440f85690f1a18ac11b40e3803a02ae0018423067603fa04bca010e2227fa048c5b3005a113a01ec003103a2a0c35f401f90be000a00ec03d003a038c00f40739452000a01ec003003e00f405540458f8616543f3403d8006011400e808706461c9c40184ef00be00f43fd833f14e22bac87287ab10ae0d4447181b5086e14c42668091188614a201ec003003e01cc27780e7010e0e2404e83230e4e200c08d80970256070461981b5007a10dc65f85311e2e3e2c13a8e2a812f000c191809709d23a846c48f85204a09d429e411b91c6034c2778485023604ac794856e82571d7c2b9411b81a61214794856c82331d7c67b409d859a000a00ec01d0ec6007c08f81190236027208fc397021d046e001801f01de1744690409d803e04e404e8397003e0e744ef891d13ea27cc32088391ebe19ac0a741198006007c07784ed1a41044608783ad00f1007600e801f027e039e1ce810a80e70e744d54045808a000a00ec003003e0074055406580063d4c0388064803b000c039801f057600741ce8cd71c9226c448689af06f2162a06cc731193d033e2cb87bf0fcd02ae00e8d2880e7202c00f404380060ecc13b403f80061a74304811f0085007e01f807302be007a01bc59b0bda19a43168f35006d021e43c800280bb000c40187bd0d4e340417d850d088614d439381ff14f5010e14284fc807f00fc021801f01a621247588af28087000c01f801f0e4a200c27780d300861a7c57988790c4e321c38490e51d6a10d42a187cd0fa204aa021c01f074a057c0bc403f803e00ee11c80e6803f000c00f805d007605a409181831c8d007e02e80cf00ba1d8c00f803b01560364021803f01b21ac43a18086808700ec02e87630156010c06cc00313be0cc48108e4f137a048c4fb40ab803e00ec05580d9185600fa06cc0ab007603642628110815701743b1803b13be0cc481084c5137900fe228803f097a2b947308e4f015611745c88551164d044600f8919213a27a44dd80890e2a1dfc3be87b10151021e2288403007e2a4425e8ae51242021a021c01f1232278431b859b103e206c20a84171cc235ac5bf804281b330ac01d40d7940217c44d8405980061e2435081112135007e02e811b019e007c38a8059137e26f486989ba80b30174096803b0262391c3ba80030f56048c3998aa50ab642743f1850700b1007e02e803b023604b40678e470f5604c43ba87631c9e1cc400f81430c82207c63486a1018d007e001805d019e00ec35881230ba2007a064c731018d007e09883731ffe035c06489f713de190400f40d793be27a44f08b7f19121b6a064c4510191033e4f389f5203e0d7204fc70f01b9021607285ed1962011a02ec05d00e600ec00180bf0576359c03c405d810a000c02e870f01b200ec35882bb003a037406b81431ffe2ecc6338105013e335c4108641103e213c06780230a9e08944d981190b75033e205820d0e8e1134149409f80061a843c481a91bee321c36b84d109ea027c11380ed02ca033a06ec00316ce228c0f3405d80ba021606e808501b1))) (q (q (ReplayFast.packedGroup 6 0x2c07280370216003408785f1035a2c6c6f683af015e052c5ed82d1055a0c4c45688c9002601e40ae84990c3a35141068f3b0af5004e087825f034604ba006c007001a051c01b810b001603942f8814b02c2001c057800b01ca00340a38bad002600dc08585f10296007466c811d0172234400d807901e20834321803d83a2030200dc111027e1c9c048801b013a1aa40ac8101031d004e00380bf001a051c0c18007015e1a2c00580e502962c5c5768caf018a393a006c743000e00dc085800b01ca17c402380e28017001c0068131001a004c003800b033e051c0078079000e02bc01b810b0296070c62186691592047431980f10f6a118c1838487061a083c25587f4801b004c005800c805b043c0c18b068027004c003800b0057060c6214013800e002c0c18013000e002c0c180bf015e00ac81c80788057007408880070016060c09f809101f606540a785d7011e14a4066400b803a04fc4328019000e02bc01b80bf0d16002c0878bdb162e205446881c30cd201fa005c00703ce01e405f801d048a0064057814b079e2dbc639828903d20c1c54a86691592057427284ab00150066018801c801b007401b8803013601b455381290d5205d40014007800e00ac2428019103a23841d28189001a18ec0468637082a280c00ac0cb041900360038037001a21440158485003220741d2819902863a7a006c02b00320e94242881d04be062424288e103323a7c37d868d058637cc10681a7119600340f584de800f00dc00e83cf08e200641b9802b090a0e9440e88e10312001c01681350c7627fc5018015137d00b600c802b000e00dc242881d074a066474f8d290285001e01b800706e6121440e83a50312238400e811108e20f3c39380910092027409a864903360acc0c280fd02da04040c3875f0d5233dc157870509e201a40e5402b81a6001a00cc03b000d0056078819a801f00740888037027e1c9c0ca83230126011419c81ef07e5002608981dd00ae0ce40e780f90011001e00a80071846121402d800f005a206c40e86bf0c7618f420a802b041a01540658a1a800b00145004015803a001c6118485002a00dc09f805b00320a1401e4019984612145098a151f7a0064657402d805a27ca02dc007002a11c47d9802d80b6308c242801d079e206c40e8a271be606240cd4007800e1d0c00a806100b6018c054881b103e0b1c03a802d13de03dc4ff4075802a00dc054881f10360b1c02d8db7082e01d402a80a5806e035a03ac0371b85018e0308007002a04da030c01d0e86001c23880ab006e0dcc016892101d501566b58862800f007401880070c62005401b8285003a04fc40d881f0eea0fec0ed8cc9169642d40bf4031827e02f40838175126e06d40d882a3006100be088813308ce02c2003c015006e007402d8471079e02ac02a881b103e1dd4086878102f205dc2fa8007005d015631585f5005d001e00380750aae15840f981c6805f00742e480f903a6347c1558133181100b62cd8637003a0f3c09a881f0b66105c20a802d121e206c2a78063051e233c44885af094e029200ac0611846121400a80db04be00dc077881b00b6207482b802f03c606242d48055144e1afc0f087f480c31d0c00a80db04be00dc07f80ef00b6078c31b859b1522206c163802f089e04d44878e3b191203542a7874700c20ccc768402f83c600dc6db85f1135e00bc4d841e3806e26ac4f789ff03ea280207fc01d002a036c07f41358c6e04d440d4015802a121406d881b003a19040244015803a036c02481e31e5200740f68015036107b623282a90395078e00e80db009211c401b80e306e604d62cd8637003a0f3c40f85b3058e00b404ac54f0129036e0f181351972036a007cc23142a3ef400740db9846036c0f185a704be206c02d9057103a062435f8a271be6069c1478dbf03da1fd209ac1e3003a32e409a40db83c60074088809101f602b40fb820b03b2079c61181f90d7e036a0fcc01d035e04fc0ca80fb022200dc2eb8529030a322c2fb81570ada0ce20fbc1af039d07d61d7802e83df322c0ab41e380b612140f181e718a600dc4d485f301d507a633884631071079e00e81e5804a04fc088809101f606540e781db03b2134c295907e83c7121400e8037027e009405e810702ea065403b83f301f2173c0f14135827e009405e810702ea01dc49b813483c307b40d3406d827e1ff2001c06d0005063e0c7800283bf09bc00141dd83ba000a0edc3f10005026e04d800283b310cc001407d80fa000a05dc0bb0005008601080028247048c0014125824a000a0ebc8690005074e2c28002839f09ac00140c3818609020e6ca59000503ee07d800283971fb400141c9867a000a0e3d009000507161d88002837f0aec00140ad815a000a0ddc359000504ce0998002835306a400141b98c0a000a076c0ed0005023e0478002836f0cfc00141b59772000a049c093000506ce2488002832b065400141af8996000a0d5c8e90005069e061820283433664001419d9bae000a0cdc0c30ba9061e7b58002804b00940014185969a000a0c0ca7d000505fe153800282fb3d4c0014179818614ba0bace45000505c6695800282d3323c0014165982a000a0afcc3700050566372800282af2cbc00140f981f2000a0aaca3b0005054e1b68002829f0da4001413f8676) (ReplayFast.packedGroup 6 0x1a005c001031610840068001037a116c66b8379106e1ee41688001000a05ac5cb8001000a002c0b58bb30ba60832006c001014610840c5808104fa00340ce818c801b116c1cc400b80020952002c12100030004011800b0002003400281510346097c01b810b021e0ebc0d680d3028e0b54202806e801700340a58001006e0074007800b077608e4072803502c2051a005c00f001a00dc0a5800502a2002c07283730081003e0008023003a0004006800502a2002c071801a801b00340118000801b0034002800f029a005427b400f80760002006c01d001a00040d980c90f3a060434f80050e1e29fc0af84d1096e03b2006c00f0026003400a8485074a207431b808d0c7a1054490811f140500560698000801b00542428013074a207431583fb00020014387801d100612dc277800d02da0464080401580260014387812d0235004e00e800f00920444009801d027e064a009c091001e038c00e8111006e04fc0ac814f01fa063a007c00100160014387803700be045418f8014801b04fc49b816515ee17ba005c00f0003002c002801d000202fc38a807902d2048c01640018002006400586b1000a0034053848b004a166c31b802b004e16d440f8029082e004a013c005014e00dc05285f1004d00ae002870f006e007435081a90f12321c06c817500ee0a140e240258002003400c800b004a00ac00e8005014e002c01b813f06e6207c40d83fb0eea00e402380050e1e00dc00e813f01a203f42dd818f098206ea015c01d000a1c3c09f86a103521e2408381390166321c06c86b3025a06ac03b8325018e01cc5378c38804b001432080a6801b00dc00c83730016048c0648001000a1c3c00e813f20a2003440f83fb02a604ec0dd400d8002006432090508003002c00c8025000a00740b480a7008611c401b83cf06e619040068001103e206c1638775007200ac04a8e3a80570074088813f0056011e0e48153020203a40c2402b803a044401b813f01fa00ac0c7815880731a8c06c402b800a1c3c00e813f01a203cc2dd84c10ad50096002800b003a05a4088870f0d4207b40d482590f12321c0d080d900ee07140178163002e055424080ce8033002c04f800480170064002800b012e04ac1d28025000a0064005870f025a01ac08d4025804a001400c800b028a025a012c0370032002c00e800506e6025c09584710156166c1738e3b19721ae40864019800a02bc38880be80170064005800520ae1c444968a1b13ea2cdc2028b97123e15f200cc00b000a3c3400e8025027e00543578da1055602ec0a48b4b02ea13642ab8dfe802b17d4002870f003a04fc28a801502ea01dc0c88cb3126e0594267846d038201ca00ac5f509b216642e58509011d002e0028f0d03ce007409f809102e206bc07d8037032a073c04780ad022206140ad8c8b02e6001e0ab85c1001500160038023006e0014085801901ca17c407380bf0296001c00e813f0056043c0d18b7f17362b0c00a883715ea0c1c18981470f561a843c481230106015c03c8f1320421cbc14087f1066a00e4082837b05e2128c7bd402b800a006405f8007003a05a40bd80850155006600382390032001405f802b1962051a015cc2b000d0066002802b021e02fc00c8b9b028d00ae0028007008e30ac0154047800a001c00e8169006205ea002c005000e010c01b80ee8087007401b81691a51004e02180131405010e06580530fb6245a002c0070046001201ac13f00861a7c18a871b0f121ef40ff8df7032e1dac32f8c9d145e03d2011c01d027e21c2009c63715223ca403d8e3a8017175c29485f6800b002c0028007006a004a00ac037003a04fc0264013806e004c59b8665002a322401185f11ffe011c202804f1f8e2bd420285f1104237b40ea877f0425013e34987ad0131011e01b8fff0046011c50d404d966a04241fd80d100f9008e01b8f4f136100564fa891d13ee3fe43498b95162e118c09e4013800e1ac431b859b15223ca417382c70026322401185f11c76153c00a8746804700dc4d880231365004e01b8db7002500d62d386b1006e007409f804515220fec03e80d101fa243c1f985f11b6e112c01a40458f121a843598123020e02d40d8863507da155c0ba403d80da256435184d480471eb4011400b801600148288045006e0074003803d024d011e5bf837903aa37b4132403d81921ccc0ef81a5162603e40c0402396fe1b6c044400b800a00dc003812300a21a843c4801d050a30ac5008731016e03640d48175038a01da002c037000e00740b48005001600342f88fff0c82206c40f8641003a17c423883cf1ebe213c0238a1b004602e40bc88d10079011e320884f1ebe007423883cf16de0b44061400b800a00742388007001602ac009c0371ffe00741e786370b362a44227881b1c7608142a78178800b001c00e81690026001401b8051011601160268006802700dc00380131ffe004c3508789003a11c4075804e802700740b4800b000a1cc406e400d806e26c406f89b2801700dc6158372800f001c006810f0016039401b810b0026051c20280af175a067c1d785f1029606b46f6811d03e20b4418988d1091a0302009c01d0e86001c00580e5006e042c006810f075e17c40d680471bda041c00980bf008a112c0b28175022e14b40b74045906e2ccc2ba4013800e)) (q (ReplayFast.packedGroup 4 0x10840968007028212f2003c001000e08c4004800e800f00040058629000e002c0048001000a1e2435081bd0c6e1cc46438039035237dc0db817d09820dcc71d40098012310c005400980020024003400b8002001c008800b008a1942005c001002208c4210800b000200441188421000e048c00640118002004400980ab0029004e000801100260056019800100960012009c001084228e400080070f121a840df827d0f5601643b587f90a5a0004210845b0146062c00983990319004e03880648023000400280070316004c055821f0066004440d862b027e32bc32e866502ce00f458987f71875004e00080070842116c41b800998560042003c001000e08c462980010012001c1188013001f02840074013800200c4007c011160d002600080070462108400580a1001200042108001001b0c7413e400b800217a2004c01f000200140c6823113421082003c001000e19a4005800d027e04440338669106a1eac00785f50011003e3348cf10f1e03e47e181ce8013079408881ed00121fdc35681db037200bc85a8017024a1dba006c001071e001a005c00107c9001e00080050016001c0de864101560e9400240078002002c0b5818b000e09f4389803117ca087a003c00b022204fc04880fb015a06540a785d7017a075c0ec815b0042) (ReplayFast.packedGroup 2 0x80070006001434f83191be900160038003010e0802001c0050002001c00180e10379000e00382390002001c001823118a600fa001c00b022200240038803039a01b404d8aa70d52000a005c00108422d94004800700ba00142fa811506ca074a004c001033a08c46298103000a000400f819d0462)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458096 : (runProg 6 (evenMask 217) (s2458096,get4 s2458096 0) p2458096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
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
  intro h27 h48 h58 h59 h61 h63 h64 h91 h100 h105 h107 h112 h120 h122 h125 h127 h188 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2458096 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 (R u107 Z3028 107) 121),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z832 65),Z4117,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1484,(R u100 Z2263 100)⟩,⟨⟨(R u7 Z293 7),Z3417,(R u7 Z293 7),(R u7 Z293 7)⟩,Z998,Z1618,(R (R (R u48 Z2458 48) u64 64) u176 176)⟩,⟨⟨Z472,Z3897,Z472,Z472⟩,(R u71 Z1153 71),(R u100 Z1832 100),Z2640⟩,⟨⟨(R u6 Z647 6),Z3988,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),(R u71 Z1997 71),Z2770⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z875,Z4159,Z875,Z875⟩,Z1506,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3500,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1037,Z1639,(R u121 Z2519 121)⟩,⟨⟨Z536,Z3917,Z536,Z536⟩,(R u120 Z1204 120),(R Z1874 u5 5),Z2677⟩,⟨⟨Z686,Z4012,Z686,Z686⟩,Z1387,(R u57 Z2081 57),(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3303,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u27 Z903 27),Z1526,(R u48 Z2341 48)⟩,⟨⟨(R u1 Z386 1),Z3641,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u6 Z1073 6),Z1693,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z566,Z3942,Z566,Z566⟩,(R u121 Z1260 121),(R u6 Z1912 6),(R u100 Z2693 100)⟩,⟨⟨(R u71 Z729 71),Z4039,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1419,Z2158,(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3353,(R u6 Z263 6),(R u6 Z263 6)⟩,Z952,(R u63 (R u27 Z1552 27) 63),(R Z2379 u112 112)⟩,⟨⟨Z440,Z3773,Z440,Z440⟩,(R u7 Z1116 7),Z1744,Z2594⟩,⟨⟨Z610,Z3966,Z610,Z610⟩,Z1307,(R u70 Z1949 70),Z2736⟩,⟨⟨(R Z789 u112 112),Z4079,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1457,(R u107 (R Z2217 u105 105) 107),(R u120 Z2903 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3097,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z840,Z4133,Z840,Z840⟩,Z1488,Z2276⟩,⟨⟨(R u71 Z301 71),Z3427,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1002,Z1626,Z2488⟩,⟨⟨(R u27 Z480 27),Z3901,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1163,(R u100 Z1837 100),Z2644⟩,⟨⟨(R u6 Z653 6),Z3994,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1375,(R u71 Z2003 71),(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3205 u122 122) u125 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z882,Z1511,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3522,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1045,(R u1 Z1649 1),(R u121 Z2528 121)⟩,⟨⟨(R Z550 u140 140),Z3925,(R Z550 u140 140),(R Z550 u140 140)⟩,(R u57 (R u27 Z1220 27) 57),Z1883,(R u100 Z2681 100)⟩,⟨⟨(R u7 Z700 7),Z4019,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1391,Z2122,Z2804⟩⟩,⟨⟨⟨Z141,Z3317,Z141,Z141⟩,(R u27 Z916 27),Z1533,Z2346⟩,⟨⟨(R u65 Z405 65),Z3651,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1086 70),(R Z1715 u36 36),Z2571⟩,⟨⟨Z576,Z3946,Z576,Z576⟩,Z1274,(R u6 Z1920 6),Z2707⟩,⟨⟨Z739,Z4045,Z739,Z739⟩,(R Z1423 u91 91),(R (R Z2166 u105 105) u122 122),Z2845⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3376,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z973 u148 148),(R (R Z1582 u91 91) u127 127),(R u63 (R u48 Z2385 48) 63)⟩,⟨⟨Z450,Z3816,Z450,Z450⟩,(R u7 Z1124 7),(R u100 Z1775 100),Z2613⟩,⟨⟨Z618,Z3970,Z618,Z618⟩,(R Z1318 u122 122),Z1958,Z2745⟩,⟨⟨(R u1 Z795 1),Z4085,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1465,(R u107 (R Z2222 u105 105) 107),(R u120 Z2909 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3102 u122 122),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z854,Z4138,Z854,Z854⟩,Z1493,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u71 Z309 71),Z3446,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1019,Z1631,(R u57 Z2497 57)⟩,⟨⟨(R u107 Z507 107),Z3905,(R u107 Z507 107),(R u107 Z507 107)⟩,(R Z1187 u56 56),(R u100 Z1847 100),Z2649⟩,⟨⟨(R u70 Z668 70),Z4002,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u27 Z1379 27),(R (R Z2034 u36 36) u56 56),Z2784⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3210 u122 122),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z892,Z1516,(R u48 Z2332 48)⟩,⟨⟨(R u1 Z370 1),Z3550,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1055 u69 69),(R u1 Z1658 1),Z2541⟩,⟨⟨Z554,Z3929,Z554,Z554⟩,(R u57 (R u27 Z1229 27) 57),Z1890,(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R u7 Z706 7),Z4026,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1395,Z2135,Z2819⟩⟩,⟨⟨⟨Z188,Z3321,Z188,Z188⟩,Z931,(R u63 Z1538 63),Z2362⟩,⟨⟨Z421,Z3689,Z421,Z421⟩,(R u70 Z1095 70),(R u100 Z1722 100),Z2583⟩,⟨⟨Z580,Z3952,Z580,Z580⟩,(R Z1290 u154 154),(R u6 Z1925 6),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u48 Z752 48),Z4052,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1436,(R u107 Z2201 107),(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3384,(R u70 Z277 70),(R u70 Z277 70)⟩,Z978,Z1587,(R u63 Z2398 63)⟩,⟨⟨Z457,Z3823,Z457,Z457⟩,(R u7 Z1130 7),Z1784,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R Z627 u69 69),Z3976,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1327 27),(R u7 Z1974 7),(R Z2751 u125 125)⟩,⟨⟨(R u1 Z804 1),Z4093,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1476 u125 125),Z2239,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3178,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z863,Z4151,Z863,Z863⟩,Z1499,Z2304⟩,⟨⟨(R u71 Z313 71),Z3488,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1028 u5 5),Z1635,(R u57 Z2505 57)⟩,⟨⟨Z528,Z3911,Z528,Z528⟩,(R u120 Z1196 120),(R u100 Z1851 100),(R (R Z2670 u36 36) u56 56)⟩,⟨⟨(R u70 Z676 70),Z4006,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u27 Z1383 27),(R u120 (R u100 Z2049 100) 120),Z2788⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z897,Z1520,Z2336⟩,⟨⟨(R u1 Z379 1),Z3613,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1065 6),(R u65 Z1676 65),Z2553⟩,⟨⟨Z560,Z3935,Z560,Z560⟩,(R u57 Z1235 57),(R Z1901 u69 69),(R u100 Z2689 100)⟩,⟨⟨(R u71 Z721 71),Z4032,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1415,(R (R Z2142 u58 58) u170 170),(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3327,(R u6 Z258 6),(R u6 Z258 6)⟩,(R Z948 u91 91),(R u63 Z1544 63),Z2374⟩,⟨⟨Z431,Z3699,Z431,Z431⟩,(R u70 Z1102 70),(R u100 Z1730 100),Z2590⟩,⟨⟨Z599,Z3958,Z599,Z599⟩,(R (R Z1294 u58 58) u154 154),(R u70 Z1941 70),Z2729⟩,⟨⟨Z768,Z4058,Z768,Z768⟩,(R (R Z1453 u61 61) u157 157),(R u107 Z2206 107),(R u120 Z2894 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3390,(R u7 Z285 7),(R u7 Z285 7)⟩,Z985,(R (R Z1610 u64 64) u160 160),(R u48 Z2436 48)⟩,⟨⟨Z466,Z3866,Z466,Z466⟩,(R u71 Z1144 71),(R u100 Z1827 100),Z2632⟩,⟨⟨(R u6 Z635 6),Z3982,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u27 Z1334 27),(R u71 Z1988 71),Z2759⟩,⟨⟨(R u65 Z824 65),Z4099,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1480 u125 125),(R u107 Z2253 107),(R u121 Z2938 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 (R u107 Z3039 107) 121),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z834 65),Z4118,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1485,(R u100 Z2264 100)⟩,⟨⟨(R u7 Z295 7),Z3422,(R u7 Z295 7),(R u7 Z295 7)⟩,Z999,Z1620,(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨Z473,Z3898,Z473,Z473⟩,(R u71 Z1155 71),(R u100 Z1833 100),Z2641⟩,⟨⟨(R u6 Z648 6),Z3989,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),(R u71 Z1999 71),Z2771⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3198,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z876,Z4160,Z876,Z876⟩,Z1508,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3501,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1039,Z1640,(R u121 Z2522 121)⟩,⟨⟨Z537,Z3918,Z537,Z537⟩,(R u120 Z1207 120),(R Z1875 u5 5),(R u120 Z2678 120)⟩,⟨⟨(R u7 Z694 7),Z4015,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1388,(R u57 Z2083 57),(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 Z3305 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z905,Z1528,(R u48 Z2342 48)⟩,⟨⟨(R Z391 u137 137),Z3642,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u6 Z1074 6),Z1698,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z569,Z3943,Z569,Z569⟩,(R u121 Z1261 121),(R u6 Z1914 6),Z2700⟩,⟨⟨(R u71 Z730 71),Z4041,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1420,Z2161,(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3372,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z957,(R u63 (R u27 Z1553 27) 63),(R Z2381 u112 112)⟩,⟨⟨Z442,Z3793,Z442,Z442⟩,(R u7 Z1118 7),Z1746,Z2598⟩,⟨⟨Z612,Z3967,Z612,Z612⟩,Z1309,(R u70 Z1950 70),Z2738⟩,⟨⟨(R Z790 u112 112),Z4081,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1459,(R u107 (R Z2218 u105 105) 107),(R u120 Z2906 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3099 u122 122),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z845,Z4134,Z845,Z845⟩,Z1490,Z2278⟩,⟨⟨(R u71 Z302 71),Z3441,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1003,Z1627,(R u57 Z2490 57)⟩,⟨⟨(R Z496 u43 43),Z3902,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1168,(R u100 Z1838 100),Z2645⟩,⟨⟨(R u70 Z661 70),Z3997,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u27 Z1376 27),(R u71 Z2004 71),(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3206 u122 122) u125 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z884,Z1512,Z2329⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3524,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1048,(R u1 Z1650 1),(R u121 Z2529 121)⟩,⟨⟨(R Z551 u140 140),Z3926,(R Z551 u140 140),(R Z551 u140 140)⟩,(R u57 Z1223 57),Z1884,Z2682⟩,⟨⟨(R u7 Z701 7),Z4021,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1392,Z2124,Z2806⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3318,(R Z163 u36 36),(R Z163 u36 36)⟩,Z921,Z1534,Z2348⟩,⟨⟨(R u65 Z408 65),Z3661,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u70 Z1089 70),(R Z1716 u36 36),Z2573⟩,⟨⟨Z577,Z3947,Z577,Z577⟩,Z1275,(R u6 Z1921 6),Z2713⟩,⟨⟨Z745,Z4046,Z745,Z745⟩,(R Z1424 u91 91),(R (R Z2167 u105 105) u122 122),(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3378,(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z975 u148 148),(R (R Z1583 u91 91) u127 127),(R u63 (R u48 Z2390 48) 63)⟩,⟨⟨Z451,Z3817,Z451,Z451⟩,(R u7 Z1126 7),(R u107 (R u100 Z1777 100) 107),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z619,Z3973,Z619,Z619⟩,(R Z1319 u122 122),(R u7 Z1967 7),(R Z2747 u125 125)⟩,⟨⟨(R u1 Z798 1),Z4087,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1466,Z2223,(R u120 Z2910 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3103,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z856,Z4147,Z856,Z856⟩,Z1494,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u71 Z310 71),Z3469,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1022,Z1632,(R u57 Z2499 57)⟩,⟨⟨(R u107 Z513 107),Z3906,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1191,(R u100 Z1848 100),Z2651⟩,⟨⟨(R u70 Z670 70),Z4003,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u27 Z1380 27),(R u100 Z2038 100),Z2785⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u63 Z3231 63),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z894,Z1517,(R u48 Z2333 48)⟩,⟨⟨(R u1 Z373 1),Z3598,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1057,(R u1 Z1659 1),Z2547⟩,⟨⟨Z555,Z3930,Z555,Z555⟩,(R u57 (R u27 Z1231 27) 57),Z1892,(R u120 Z2686 120)⟩,⟨⟨(R u71 Z714 71),Z4027,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1412,(R (R Z2138 u58 58) u170 170),(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3322,(R u6 Z255 6),(R u6 Z255 6)⟩,Z937,(R u27 Z1539 27),Z2363⟩,⟨⟨Z424,Z3690,Z424,Z424⟩,(R u70 Z1097 70),Z1724,Z2586⟩,⟨⟨Z586,Z3953,Z586,Z586⟩,(R (R Z1291 u58 58) u154 154),(R u70 Z1935 70),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u48 Z755 48),Z4054,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1440,(R u107 Z2202 107),(R u120 Z2890 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3385,(R u70 Z278 70),(R u70 Z278 70)⟩,Z979,Z1590,(R u107 Z2419 107)⟩,⟨⟨Z459,Z3824,Z459,Z459⟩,(R Z1132 u151 151),(R u107 Z1786 107),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R Z628 u69 69),Z3979,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1328 27),(R u7 Z1976 7),(R Z2752 u125 125)⟩,⟨⟨(R u1 Z811 1),Z4095,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1477 u125 125),(R u48 Z2242 48),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z866,Z4153,Z866,Z866⟩,Z1500,Z2306⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3489,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1032,Z1636,(R u57 Z2506 57)⟩,⟨⟨Z532,Z3912,Z532,Z532⟩,(R u120 Z1198 120),Z1852,(R u120 Z2674 120)⟩,⟨⟨(R u70 Z677 70),Z4009,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u27 Z1384 27),(R u57 Z2070 57),(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z898,Z1522,Z2337⟩,⟨⟨(R u1 Z382 1),Z3632,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u6 Z1067 6),(R u65 Z1679 65),Z2560⟩,⟨⟨Z561,Z3936,Z561,Z561⟩,(R u121 Z1249 121),(R Z1902 u69 69),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨(R u71 Z723 71),Z4034,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1416,(R (R Z2143 u58 58) u170 170),(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3328,(R u6 Z259 6),(R u6 Z259 6)⟩,(R Z949 u91 91),(R u63 (R u27 Z1547 27) 63),(R Z2376 u112 112)⟩,⟨⟨Z433,Z3703,Z433,Z433⟩,(R u70 Z1103 70),(R u100 Z1731 100),(R Z2591 u122 122)⟩,⟨⟨(R Z601 u5 5),Z3961,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1295 u58 58) u154 154),(R u70 Z1944 70),Z2730⟩,⟨⟨Z771,Z4060,Z771,Z771⟩,(R (R Z1454 u61 61) u157 157),(R u107 Z2213 107),(R u120 Z2896 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3412,(R u7 Z286 7),(R u7 Z286 7)⟩,Z989,(R (R Z1612 u64 64) u160 160),(R u48 Z2439 48)⟩,⟨⟨Z468,Z3868,Z468,Z468⟩,(R u71 Z1148 71),(R u100 Z1828 100),Z2633⟩,⟨⟨(R u6 Z638 6),Z3983,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1336 27),(R u71 Z1991 71),Z2760⟩,⟨⟨(R u65 Z826 65),Z4100,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1481,(R u107 (R u100 Z2257 100) 107),(R u121 Z2943 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3052,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z835 65),Z4120,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1486,Z2265⟩,⟨⟨(R u7 Z296 7),Z3424,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1000,Z1622,(R (R (R u48 Z2460 48) u64 64) u176 176)⟩,⟨⟨Z474,Z3899,Z474,Z474⟩,(R u71 Z1156 71),(R u100 Z1835 100),Z2642⟩,⟨⟨(R u6 Z650 6),Z3990,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),(R u71 Z2000 71),(R Z2776 u56 56)⟩⟩,⟨⟨⟨Z35,Z3199,Z35,Z35⟩,⟨Z878,Z4165,Z878,Z878⟩,Z1509,(R Z2326 u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3517,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1041,(R u1 Z1644 1),(R u121 Z2523 121)⟩,⟨⟨Z538,Z3921,Z538,Z538⟩,Z1210,Z1880,(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R u7 Z695 7),Z4016,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1389,(R Z2086 u43 43),Z2796⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 Z3308 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u27 Z907 27),Z1531,(R u48 Z2343 48)⟩,⟨⟨(R u65 Z396 65),Z3644,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u6 Z1076 6),Z1701,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z574,Z3944,Z574,Z574⟩,(R Z1263 u91 91),(R u6 Z1915 6),Z2703⟩,⟨⟨(R u71 Z732 71),Z4042,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1421,(R (R Z2164 u105 105) u122 122),(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3373,(R u70 Z271 70),(R u70 Z271 70)⟩,Z963,Z1562,Z2382⟩,⟨⟨Z443,Z3810,Z443,Z443⟩,(R u7 Z1120 7),(R (R Z1768 u36 36) u43 43),Z2601⟩,⟨⟨Z613,Z3968,Z613,Z613⟩,Z1312,(R u70 Z1951 70),Z2739⟩,⟨⟨(R Z791 u112 112),Z4083,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1460,(R u107 (R Z2219 u105 105) 107),(R u120 Z2907 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3100 u122 122),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z847,Z4135,Z847,Z847⟩,Z1491,Z2283⟩,⟨⟨(R u71 Z303 71),Z3443,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1004,Z1628,(R u57 Z2493 57)⟩,⟨⟨Z501,Z3903,Z501,Z501⟩,Z1174,(R u100 Z1839 100),Z2646⟩,⟨⟨(R u70 Z664 70),Z3998,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u27 Z1377 27),Z2005,(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3207 u122 122) u125 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z886,Z1513,(R u48 Z2330 48)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3545,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1051 u69 69),(R u1 Z1653 1),(R u121 Z2531 121)⟩,⟨⟨(R Z552 u140 140),Z3927,(R Z552 u140 140),(R Z552 u140 140)⟩,(R u57 Z1225 57),Z1886,(R u100 Z2683 100)⟩,⟨⟨(R u7 Z703 7),Z4023,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1393,Z2126,(R u63 Z2817 63)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3319,(R Z164 u36 36),(R Z164 u36 36)⟩,Z925,(R u27 Z1535 27),Z2360⟩,⟨⟨(R u65 Z411 65),Z3663,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u70 Z1091 70),(R u100 Z1720 100),Z2577⟩,⟨⟨Z578,Z3948,Z578,Z578⟩,Z1277,(R u6 Z1923 6),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u48 Z746 48),Z4049,(R u48 Z746 48),(R u48 Z746 48)⟩,(R Z1426 u91 91),(R (R Z2168 u105 105) u122 122),(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3380,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z976 u148 148),(R (R Z1585 u91 91) u127 127),(R u63 (R u48 Z2392 48) 63)⟩,⟨⟨Z453,Z3818,Z453,Z453⟩,(R u7 Z1127 7),(R u100 Z1778 100),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z622,Z3974,Z622,Z622⟩,(R Z1320 u122 122),(R u7 Z1968 7),(R Z2748 u125 125)⟩,⟨⟨(R u1 Z800 1),Z4088,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1468,(R u48 Z2235 48),(R u120 Z2911 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3104 u122 122),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z858,Z4148,Z858,Z858⟩,Z1496,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u71 Z311 71),Z3470,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1025 u5 5),Z1633,(R u57 Z2502 57)⟩,⟨⟨(R Z521 u91 91),Z3907,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u120 Z1193 120),(R u100 Z1849 100),Z2656⟩,⟨⟨(R u70 Z673 70),Z4004,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u27 Z1381 27),(R u120 Z2040 120),Z2786⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z895,Z1518,Z2334⟩,⟨⟨(R u1 Z376 1),Z3599,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u6 Z1060 6),(R u65 Z1670 65),Z2548⟩,⟨⟨Z556,Z3933,Z556,Z556⟩,(R u57 (R u27 Z1232 27) 57),Z1895,(R u100 Z2687 100)⟩,⟨⟨(R u71 Z717 71),Z4029,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1413,(R (R Z2140 u58 58) u170 170),(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3323,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z945 u91 91),(R u63 (R u27 Z1541 27) 63),Z2365⟩,⟨⟨Z425,Z3696,Z425,Z425⟩,(R u70 Z1099 70),Z1725,(R Z2588 u122 122)⟩,⟨⟨Z590,Z3954,Z590,Z590⟩,(R (R Z1292 u58 58) u154 154),(R u70 Z1938 70),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u48 Z758 48),Z4056,(R u48 Z758 48),(R u48 Z758 48)⟩,(R (R Z1450 u61 61) u157 157),(R u107 Z2203 107),(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3386,(R u70 Z279 70),(R u70 Z279 70)⟩,Z980,Z1601,(R u107 Z2421 107)⟩,⟨⟨Z460,Z3825,Z460,Z460⟩,(R u71 Z1139 71),(R u107 Z1789 107),Z2623⟩,⟨⟨(R Z631 u69 69),Z3980,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u27 Z1330 27),(R u7 Z1977 7),Z2753⟩,⟨⟨(R Z814 u145 145),Z4096,(R Z814 u145 145),(R Z814 u145 145)⟩,(R Z1478 u125 125),(R u107 (R u100 Z2251 100) 107),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z868,Z4155,Z868,Z868⟩,Z1502,Z2311⟩,⟨⟨Z315,Z3491,Z315,Z315⟩,Z1034,Z1637,Z2511⟩,⟨⟨Z533,Z3913,Z533,Z533⟩,Z1200,Z1860,Z2675⟩,⟨⟨(R u70 Z679 70),Z4010,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u27 Z1385 27),(R u57 Z2072 57),(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u27 Z900 27),Z1523,Z2339⟩,⟨⟨(R u1 Z383 1),Z3633,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u6 Z1069 6),(R u65 Z1682 65),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z563,Z3940,Z563,Z563⟩,(R u121 Z1251 121),Z1905,(R u120 Z2691 120)⟩,⟨⟨(R u71 Z726 71),Z4035,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1417,Z2154,(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3351,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z950 u91 91),(R u63 Z1549 63),(R Z2377 u112 112)⟩,⟨⟨Z434,Z3706,Z434,Z434⟩,Z1105,(R u100 Z1733 100),(R Z2592 u122 122)⟩,⟨⟨(R Z602 u5 5),Z3962,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1297,(R u70 Z1946 70),Z2732⟩,⟨⟨Z777,Z4061,Z777,Z777⟩,Z1455,(R u107 Z2214 107),(R u120 Z2898 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3413,(R u7 Z287 7),(R u7 Z287 7)⟩,Z991,(R (R Z1613 u64 64) u160 160),(R u48 Z2442 48)⟩,⟨⟨Z469,Z3895,Z469,Z469⟩,(R u71 Z1150 71),(R u100 Z1829 100),Z2638⟩,⟨⟨(R u6 Z641 6),Z3984,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u27 Z1339 27),(R u71 Z1993 71),Z2761⟩,⟨⟨(R u65 Z828 65),Z4114,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1482,(R u107 (R u100 Z2258 100) 107),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3096,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z837 65),Z4121,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1487,(R u100 Z2269 100)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3425,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1001,Z1623,(R (R (R u48 Z2461 48) u64 64) u176 176)⟩,⟨⟨(R u27 Z477 27),Z3900,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1158,(R u100 Z1836 100),Z2643⟩,⟨⟨(R u6 Z651 6),Z3993,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),(R u71 Z2002 71),(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3200,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z880,Z1510,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3519,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1043,(R u1 Z1647 1),(R u121 Z2525 121)⟩,⟨⟨(R Z548 u140 140),Z3922,(R Z548 u140 140),(R Z548 u140 140)⟩,Z1216,Z1881,(R u120 Z2680 120)⟩,⟨⟨(R u7 Z697 7),Z4018,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1390,Z2117,Z2797⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3313 u112 112) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u27 Z913 27),Z1532,(R u48 Z2345 48)⟩,⟨⟨(R u65 Z399 65),Z3645,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u6 Z1077 6),Z1710,Z2570⟩,⟨⟨Z575,Z3945,Z575,Z575⟩,Z1269,(R u6 Z1918 6),Z2706⟩,⟨⟨Z735,Z4043,Z735,Z735⟩,(R Z1422 u91 91),(R Z2165 u105 105),Z2844⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3375,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z972 u148 148),Z1563,(R u48 Z2384 48)⟩,⟨⟨Z448,Z3811,Z448,Z448⟩,(R u7 Z1122 7),(R u107 (R u100 Z1774 100) 107),Z2607⟩,⟨⟨Z616,Z3969,Z616,Z616⟩,(R Z1317 u122 122),Z1952,Z2742⟩,⟨⟨Z792,Z4084,Z792,Z792⟩,Z1462,(R u107 (R Z2220 u105 105) 107),(R u120 Z2908 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3101 u122 122),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z849,Z4137,Z849,Z849⟩,Z1492,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u71 Z308 71),Z3445,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1013,Z1629,(R u57 Z2496 57)⟩,⟨⟨(R u107 Z504 107),Z3904,(R u107 Z504 107),(R u107 Z504 107)⟩,(R Z1186 u56 56),(R u100 Z1846 100),Z2647⟩,⟨⟨(R u70 Z667 70),Z4001,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u27 Z1378 27),Z2011,(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3209 u122 122) u125 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z889,Z1514,(R u48 Z2331 48)⟩,⟨⟨Z368,Z3546,Z368,Z368⟩,(R Z1053 u69 69),(R u1 Z1655 1),(R u121 Z2532 121)⟩,⟨⟨(R Z553 u140 140),Z3928,(R Z553 u140 140),(R Z553 u140 140)⟩,(R u57 Z1226 57),Z1889,(R u120 Z2684 120)⟩,⟨⟨(R u7 Z704 7),Z4025,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1394,Z2130,Z2818⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3320,(R u100 Z187 100),(R u100 Z187 100)⟩,Z928,Z1536,Z2361⟩,⟨⟨(R Z417 u105 105),Z3670,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u70 Z1093 70),(R u100 Z1721 100),Z2579⟩,⟨⟨Z579,Z3951,Z579,Z579⟩,Z1286,(R u6 Z1924 6),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u48 Z749 48),Z4050,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1428,(R Z2169 u122 122),(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3382,(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z977 u148 148),(R (R Z1586 u91 91) u127 127),(R u63 Z2396 63)⟩,⟨⟨Z454,Z3820,Z454,Z454⟩,(R u7 Z1129 7),(R u107 (R u100 Z1780 100) 107),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z625,Z3975,Z625,Z625⟩,(R Z1321 u122 122),(R u7 Z1973 7),(R Z2750 u125 125)⟩,⟨⟨(R u1 Z802 1),Z4091,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1471,(R u48 Z2236 48),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3158,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z860,Z4150,Z860,Z860⟩,Z1497,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u71 Z312 71),Z3472,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1027 u5 5),Z1634,(R u57 Z2503 57)⟩,⟨⟨Z527,Z3908,Z527,Z527⟩,Z1194,(R u100 Z1850 100),Z2662⟩,⟨⟨(R u70 Z674 70),Z4005,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u27 Z1382 27),(R u120 (R u100 Z2043 100) 120),Z2787⟩⟩,⟨⟨⟨Z88,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z88,Z88⟩,Z896,Z1519,Z2335⟩,⟨⟨(R u1 Z377 1),Z3602,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u6 Z1063 6),(R u65 Z1673 65),Z2551⟩,⟨⟨Z558,Z3934,Z558,Z558⟩,(R u57 Z1234 57),(R Z1900 u69 69),Z2688⟩,⟨⟨(R u71 Z720 71),Z4030,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1414,(R (R Z2141 u58 58) u170 170),(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3324,(R u6 Z257 6),(R u6 Z257 6)⟩,Z947,(R u63 Z1543 63),Z2372⟩,⟨⟨Z428,Z3697,Z428,Z428⟩,(R u70 Z1100 70),Z1727,(R Z2589 u122 122)⟩,⟨⟨Z596,Z3957,Z596,Z596⟩,(R (R Z1293 u58 58) u154 154),(R u70 Z1940 70),Z2727⟩,⟨⟨Z760,Z4057,Z760,Z760⟩,(R (R Z1451 u61 61) u157 157),(R u107 Z2204 107),(R u120 Z2893 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3388,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z982,(R (R Z1609 u64 64) u160 160),(R (R Z2432 u112 112) u127 127)⟩,⟨⟨Z463,Z3854,Z463,Z463⟩,(R u71 Z1142 71),(R u100 Z1826 100),Z2627⟩,⟨⟨Z633,Z3981,Z633,Z633⟩,(R u27 Z1333 27),(R u7 Z1978 7),Z2758⟩,⟨⟨(R u65 Z821 65),Z4097,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1479 u125 125),(R u107 Z2252 107),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z873,Z4156,Z873,Z873⟩,Z1505,Z2317⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3495,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1035,Z1638,(R u121 Z2516 121)⟩,⟨⟨Z534,Z3914,Z534,Z534⟩,(R u120 Z1202 120),Z1869,(R u100 Z2676 100)⟩,⟨⟨Z682,Z4011,Z682,Z682⟩,Z1386,(R u57 Z2074 57),(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u120 Z3301 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z902,Z1525,(R u48 Z2340 48)⟩,⟨⟨(R u1 Z385 1),Z3635,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u6 Z1071 6),(R Z1687 u105 105),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z564,Z3941,Z564,Z564⟩,(R u121 Z1252 121),(R u6 Z1909 6),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R u71 Z727 71),Z4037,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1418,Z2156,(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3352,(R u6 Z262 6),(R u6 Z262 6)⟩,Z951,(R u63 Z1550 63),(R Z2378 u112 112)⟩,⟨⟨Z437,Z3756,Z437,Z437⟩,Z1110,Z1736,(R Z2593 u122 122)⟩,⟨⟨Z609,Z3965,Z609,Z609⟩,Z1306,(R u70 Z1947 70),Z2733⟩,⟨⟨(R Z787 u112 112),Z4077,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1456,(R u107 Z2216 107),(R u120 Z2899 120)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3415,(R u7 Z292 7),(R u7 Z292 7)⟩,Z992,Z1617,(R (R (R u48 Z2456 48) u64 64) u176 176)⟩,⟨⟨Z471,Z3896,Z471,Z471⟩,(R u71 Z1152 71),(R u100 Z1830 100),Z2639⟩,⟨⟨(R u6 Z642 6),Z3987,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),(R u71 Z1994 71),Z2762⟩,⟨⟨(R u65 Z830 65),Z4116,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1483,(R u107 Z2259 107),(R u121 Z3027 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458096 ok2458096)
