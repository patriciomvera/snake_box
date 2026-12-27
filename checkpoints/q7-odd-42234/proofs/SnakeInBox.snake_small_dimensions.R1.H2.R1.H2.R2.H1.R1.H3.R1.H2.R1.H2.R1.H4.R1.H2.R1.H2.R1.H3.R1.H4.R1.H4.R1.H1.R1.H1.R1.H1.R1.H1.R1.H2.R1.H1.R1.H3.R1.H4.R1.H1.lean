import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2446607 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3178773) (lf 286739) (lf 286739)) (lf 1053937981860438178) (lf 14832738507) (lf 1044961022799544484)) (node (node (lf 117110136316053) (lf 3342663) (lf 117110136316053) (lf 117110136316053)) (lf 1532083) (lf 12544200349672429731860) (lf 9224444023324234498250)) (node (node (lf 14832378013) (lf 3506547) (lf 14832378013) (lf 14832378013)) (lf 103916399648923) (lf 121510733373595) (lf 132507192090831)) (node (node (lf 125905692598437) (lf 136351925076026) (lf 125905692598437) (lf 125905692598437)) (lf 15369609413) (lf 53332690051161) (lf 2072701))) (node (node (node (lf 147339658756124) (lf 3359011) (lf 147339658756124) (lf 147339658756124)) (lf 11879686309) (lf 7449731143) (lf 1071984270166769830)) (node (node (lf 18143619751945) (lf 3424597) (lf 18143619751945) (lf 18143619751945)) (lf 103916265447573) (lf 14966907031) (lf 62129722662989)) (node (node (lf 12819095707) (lf 3473789) (lf 12819095707) (lf 12819095707)) (lf 68723570810909) (lf 51133398294557) (lf 13577312605488510992432)) (node (node (lf 11342766243) (lf 131955623329876) (lf 11342766243) (lf 11342766243)) (lf 15637995717) (lf 8302034753247350751392) (lf 1153060608667254972))) (node (node (node (lf 3422724115) (lf 3309867) (lf 3422724115) (lf 3422724115)) (lf 7449468967) (lf 1513262256791076940) (lf 15638257893)) (node (node (lf 50031738724379) (lf 3514795) (lf 50031738724379) (lf 50031738724379)) (lf 101167016493206) (lf 16711885013) (lf 139104127639725)) (node (node (lf 6644080675) (lf 138548666662936) (lf 6644080675) (lf 6644080675)) (lf 12819325103) (lf 121510733455565) (lf 811091)) (node (node (lf 57727112224777) (lf 126459138850916) (lf 57727112224777) (lf 57727112224777)) (lf 1044953874094915720) (lf 15504023779) (lf 3187075))) (node (node (node (lf 46730922074131) (lf 3506491) (lf 46730922074131) (lf 46730922074131)) (lf 132503030849705) (lf 1745107) (lf 16175145129)) (node (node (lf 1286173) (lf 3457387) (lf 1286173) (lf 1286173)) (lf 136901614280873) (lf 136904298930329) (lf 7584211051)) (node (node (lf 1351717) (lf 119858847760436) (lf 1351717) (lf 1351717)) (lf 14161600707) (lf 1826911) (lf 1693419987324829752)) (node (lf 1400875) (lf 129207314768067) (lf 57731139018789) (lf 3293449)))) (node (node (node (node (lf 1335443) (lf 3227927) (lf 1335443) (lf 1335443)) (lf 4094009387) (lf 15906513101) (lf 61029942616163)) (node (node (lf 954862087519273109) (lf 3260747) (lf 954862087519273109) (lf 954862087519273109)) (lf 12550824083) (lf 121510330785941) (lf 9224435015574619766954)) (node (node (lf 1302559) (lf 3408249) (lf 1302559) (lf 1302559)) (lf 9224227824150620029098) (lf 9224371956933029675210) (lf 131407411994831)) (node (node (lf 1026915284316102818) (lf 1835104) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1630279) (lf 12986944728738600517712) (lf 1711436585126035516))) (node (node (node (lf 13691617436) (lf 3309861) (lf 13691617436) (lf 13691617436)) (lf 15906218149) (lf 14966989007) (lf 66527500755045)) (node (node (lf 84628054252200188107210760) (lf 3227993) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 828761849185206420) (lf 122060287819926) (lf 68726792429645)) (node (node (lf 14966841503) (lf 92369177608216) (lf 14966841503) (lf 14966841503)) (lf 139100906021045) (lf 68725987057749) (lf 13577312604388730732592)) (node (node (lf 15503532199) (lf 125358956118106) (lf 15503532199) (lf 15503532199)) (lf 14027382921) (lf 9445746396616225063072) (lf 770110))) (node (node (node (lf 5570256915) (lf 3309875) (lf 5570256915) (lf 5570256915)) (lf 16040468655) (lf 15101206733) (lf 132506789404841)) (node (node (lf 102815008792731) (lf 3375461) (lf 102815008792731) (lf 102815008792731)) (lf 31339638497305) (lf 15101272217) (lf 139104396091597)) (node (node (lf 6644129827) (lf 116559507521576) (lf 6644129827) (lf 6644129827)) (lf 4765294659) (lf 139103053766813) (lf 2056419)) (node (node (lf 89464347826474012186542088) (lf 138553766936676) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 50032947060803) (lf 15772475619) (lf 3260675))) (node (node (node (lf 29139004497941) (lf 3162431) (lf 29139004497941) (lf 29139004497941)) (lf 131953275027624) (lf 1794259) (lf 61030211084331)) (node (node (lf 2214830101) (lf 3285391) (lf 2214830101) (lf 2214830101)) (lf 1531963) (lf 51133398278171) (lf 62129856897071)) (node (node (lf 29140078370853) (lf 128654940913716) (lf 29140078370853) (lf 29140078370853)) (lf 46734412128323) (lf 6376087631) (lf 140754200363224)) (node (lf 10994736881380318609451) (lf 5167996997) (lf 13134550210374361710628) (lf 3244301)))) (node (node (node (node (lf 1122313) (lf 3162395) (lf 1122313) (lf 1122313)) (lf 7315267629) (lf 8707854109071898132676) (lf 13208337187768711561254)) (node (node (lf 10268893331) (lf 3178833) (lf 10268893331) (lf 10268893331)) (lf 29140480991253) (lf 8117540287063797563540) (lf 68727060930667)) (node (node (lf 6375596059) (lf 3506553) (lf 6375596059) (lf 6375596059)) (lf 9224227823600260169882) (lf 9224362949183415074970) (lf 1080995317913600174)) (node (node (lf 1368103) (lf 1966192) (lf 1368103) (lf 1368103)) (lf 1695943) (lf 12986944727638820388896) (lf 141304224653533))) (node (node (node (lf 148439304618014) (lf 3309863) (lf 148439304618014) (lf 148439304618014)) (lf 3288719403) (lf 16040714443) (lf 66527500754985)) (node (node (lf 101715094462613) (lf 3277149) (lf 101715094462613) (lf 101715094462613)) (lf 12416606359) (lf 53332287332377) (lf 132507057873125)) (node (node (lf 123705863954585) (lf 116558433779736) (lf 123705863954585) (lf 123705863954585)) (lf 139100905971869) (lf 68725718556749) (lf 141303419347177)) (node (node (lf 15503581351) (lf 136354072559706) (lf 15503581351) (lf 15503581351)) (lf 14564335813) (lf 6778806339) (lf 141304224751841))) (node (node (node (lf 12013707411) (lf 3473717) (lf 12013707411) (lf 12013707411)) (lf 12819226791) (lf 1080987069898670284) (lf 136905372803301)) (node (node (lf 120409073885339) (lf 3359079) (lf 120409073885339) (lf 120409073885339)) (lf 1405189058262794264) (lf 15101272277) (lf 9298240007368016167116)) (node (node (lf 12013838499) (lf 126455112319016) (lf 12013838499) (lf 12013838499)) (lf 5033746499) (lf 139103322218701) (lf 1859763)) (node (node (lf 97318121808009) (lf 138553901154406) (lf 97318121808009) (lf 97318121808009)) (lf 58829979607107) (lf 15772442787) (lf 3449251))) (node (node (node (lf 10182836931263069331474) (lf 3350935) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 3557187603) (lf 14698569875) (lf 58830516477995)) (node (node (lf 6241624093) (lf 3408241) (lf 6241624093) (lf 6241624093)) (lf 34638576115755) (lf 12765561280206010400794) (lf 61030076833871)) (node (node (lf 10773132750418941878306) (lf 1523770) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 1459221259950268482) (lf 123710025195727) (lf 1153058409375531192)) (node (lf 102815948431523) (lf 6241787981) (lf 128108474425509) (lf 3162383)))) (node (node (node (node (lf 11275534473) (lf 3490077) (lf 11275534473) (lf 11275534473)) (lf 11879686315) (lf 7449747535) (lf 131407277777063)) (node (node (lf 1253527) (lf 3227987) (lf 1253527) (lf 1253527)) (lf 11363446580124630417428) (lf 990910679573102740) (lf 59930565189677)) (node (node (lf 10805829783) (lf 3375485) (lf 10805829783) (lf 10805829783)) (lf 68723570860085) (lf 53332555817037) (lf 62129856946281)) (node (node (lf 1324083581899038754) (lf 123159530176596) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 15503777987) (lf 141302345490641) (lf 1153060609606910140))) (node (node (node (lf 13825851550) (lf 3457321) (lf 13825851550) (lf 13825851550)) (lf 3154468903) (lf 1712209) (lf 66528037642281)) (node (node (lf 7969822186296669536392) (lf 3342687) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12819259543) (lf 1549291054346960920) (lf 139104127639781)) (node (node (lf 123156108132504) (lf 126454038577176) (lf 123156108132504) (lf 123156108132504)) (lf 1564735) (lf 123709890978005) (lf 9445818464107210014896)) (node (node (lf 22542605918217) (lf 128657893703776) (lf 22542605918217) (lf 22542605918217)) (lf 15638143113) (lf 6913024035) (lf 141304157634784))) (node (node (node (lf 14161240211) (lf 3227961) (lf 14161240211) (lf 14161240211)) (lf 1450033) (lf 5704933395) (lf 136904835899561)) (node (node (lf 120409073868947) (lf 3309929) (lf 120409073868947) (lf 120409073868947)) (lf 12416524441) (lf 14564368537) (lf 9298226494919463764140)) (node (node (lf 15235080355) (lf 138549740404776) (lf 15235080355) (lf 15235080355)) (lf 13624713411) (lf 8265136760400524181660) (lf 206716307046488)) (node (node (lf 8560081976655523119240) (lf 136355548954736) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 120410416455883) (lf 57731139264549) (lf 3383707))) (node (node (node (lf 117108525670547) (lf 3227973) (lf 117108525670547) (lf 117108525670547)) (lf 1482931) (lf 46734814781461) (lf 13355938164155175485482)) (node (node (lf 12684861595) (lf 3359091) (lf 12684861595) (lf 12684861595)) (lf 11584825526706189451290) (lf 138003676373211) (lf 7449927759)) (node (node (lf 99517413499043) (lf 125356808634426) (lf 99517413499043) (lf 99517413499043)) (lf 117111747289283) (lf 14967070927) (lf 16846250203)) (node (lf 129204361715875) (lf 7315628109) (lf 128108474179749) (lf 3293455))))) (node (node (node (node (node (lf 548883) (lf 3195157) (lf 548883) (lf 548883)) (lf 1417261) (lf 15906480331) (lf 1062975421309026468)) (node (node (lf 117110136348821) (lf 3162443) (lf 117110136348821) (lf 117110136348821)) (lf 1466531) (lf 12544182333624451366932) (lf 9224444023324234498218)) (node (node (lf 12684861589) (lf 3539315) (lf 12684861589) (lf 12684861589)) (lf 103916399583387) (lf 122610245066907) (lf 132507192090799)) (node (node (lf 125906229469349) (lf 138550948364346) (lf 125906229469349) (lf 125906229469349)) (lf 15369674949) (lf 53332690051153) (lf 208915598770268))) (node (node (node (lf 1417373) (lf 3391779) (lf 1417373) (lf 1417373)) (lf 12685025453) (lf 7449862223) (lf 1071983720075411622)) (node (node (lf 48930482233365) (lf 3490133) (lf 48930482233365) (lf 48930482233365)) (lf 103915996881045) (lf 122060287918278) (lf 62129722662957)) (node (node (lf 14966579355) (lf 3506557) (lf 14966579355) (lf 14966579355)) (lf 11658617006051033448476) (lf 68725718605901) (lf 111225344864161882050265136)) (node (node (lf 127004935774371) (lf 136353669906516) (lf 127004935774371) (lf 127004935774371)) (lf 13356277897) (lf 9445746397716005191840) (lf 7449862207))) (node (node (node (lf 5570207763) (lf 3178801) (lf 5570207763) (lf 5570207763)) (lf 7449600047) (lf 1513271052884099148) (lf 128108608659625)) (node (node (lf 50031738740763) (lf 3195235) (lf 50031738740763) (lf 50031738740763)) (lf 104465954029718) (lf 14564368537) (lf 139104396091621)) (node (node (lf 2886000675) (lf 98967321215016) (lf 2886000675) (lf 2886000675)) (lf 12819325087) (lf 139103053766869) (lf 811059)) (node (node (lf 57728186064937) (lf 128658162139236) (lf 57728186064937) (lf 57728186064937)) (lf 1044953874766020744) (lf 15772459235) (lf 3195139))) (node (node (node (lf 29139004465171) (lf 3522875) (lf 29139004465171) (lf 29139004465171)) (lf 132503030833321) (lf 14698586323) (lf 16712016041)) (node (node (lf 2214830107) (lf 3244397) (lf 2214830107) (lf 2214830107)) (lf 136901614280857) (lf 16711884953) (lf 62129856929871)) (node (node (lf 29139809902627) (lf 123157382692916) (lf 29139809902627) (lf 29139809902627)) (lf 15235342531) (lf 6510338139) (lf 141303956185305)) (node (lf 58827831861283) (lf 981897982156300482) (lf 59930162274341) (lf 3326217)))) (node (node (node (node (lf 1597587) (lf 3277079) (lf 1597587) (lf 1597587)) (lf 7315234859) (lf 14832738501) (lf 61029808365607)) (node (node (lf 1237015) (lf 3293515) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 121510599237829) (lf 9224444022773874507946)) (node (node (lf 4228128799) (lf 3424633) (lf 4228128799) (lf 4228128799)) (lf 9224227824150620029082) (lf 8191345281055680184474) (lf 131407411994799)) (node (node (lf 1026919682362613922) (lf 1867876) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 179225630400578) (lf 12986944728738600517664) (lf 139105067180253))) (node (node (node (lf 385055) (lf 3162407) (lf 385055) (lf 385055)) (lf 15906349229) (lf 16040730831) (lf 57731273498665)) (node (node (lf 84628054252200188107194376) (lf 3359067) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 846776247694688404) (lf 122059885166742) (lf 68726792429613)) (node (node (lf 53328528777241) (lf 98966247473176) (lf 53328528777241) (lf 53328528777241)) (lf 139100906021037) (lf 53332555767837) (lf 132507192107217)) (node (node (lf 11745419427) (lf 126458467762266) (lf 11745419427) (lf 11745419427)) (lf 15638143175) (lf 1859683) (lf 7382745150))) (node (node (node (lf 82814444134824463330082835) (lf 3375413) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11745452199) (lf 16174948557) (lf 16712016103)) (node (node (lf 120407194837147) (lf 3391845) (lf 120407194837147) (lf 120407194837147)) (lf 66524279119913) (lf 2040025) (lf 139104396091565)) (node (node (lf 87650737709102135901454371) (lf 119858042454056) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 5033730115) (lf 123709890928845) (lf 2056403)) (node (node (lf 89464347826477860678582280) (lf 128658296356966) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 58829040083011) (lf 15504007363) (lf 3293443))) (node (node (node (lf 46731190542357) (lf 3211583) (lf 46731190542357) (lf 46731190542357)) (lf 131953275011240) (lf 1728707) (lf 59930565173291)) (node (node (lf 4093911069) (lf 3309935) (lf 4093911069) (lf 4093911069)) (lf 34638710399019) (lf 12765570287955625001034) (lf 7584211023)) (node (node (lf 55528357437477) (lf 131953475846196) (lf 55528357437477) (lf 55528357437477)) (lf 55531042021443) (lf 6376087583) (lf 140754200363192)) (node (lf 96218878664867) (lf 6241755211) (lf 13134568226422339960868) (lf 3260685)))) (node (node (node (node (lf 17716936713) (lf 3195163) (lf 17716936713) (lf 17716936713)) (lf 4094009381) (lf 1695823) (lf 13208364209916567142438)) (node (node (lf 10268893331) (lf 3211601) (lf 10268893331) (lf 10268893331)) (lf 33538661720085) (lf 990910679573217428) (lf 62129722712141)) (node (node (lf 6375596055) (lf 3539321) (lf 6375596055) (lf 6375596055)) (lf 1548349) (lf 9224371956382669815962) (lf 1080995317645164718)) (node (node (lf 56627600613411) (lf 2031736) (lf 56627600613411) (lf 56627600613411)) (lf 15503843527) (lf 141302345490653) (lf 141304224653501))) (node (node (node (lf 1433759) (lf 3326247) (lf 1433759) (lf 1433759)) (lf 3288719399) (lf 14966972615) (lf 66528037642341)) (node (node (lf 101715094462601) (lf 3342685) (lf 101715094462601) (lf 101715094462601)) (lf 12819308711) (lf 66526426865689) (lf 139104396091627)) (node (node (lf 123705863938201) (lf 119856968712216) (lf 123705863938201) (lf 123705863938201)) (lf 851282596235411612) (lf 68725718556701) (lf 132507057856721)) (node (node (lf 1035923583082487970) (lf 138553095848026) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 15638077637) (lf 6778806307) (lf 141304224686305))) (node (node (node (lf 14161191059) (lf 3506485) (lf 14161191059) (lf 14161191059)) (lf 16040452263) (lf 1728595) (lf 16175145189)) (node (node (lf 102815008776339) (lf 3408231) (lf 102815008776339) (lf 102815008776339)) (lf 12416622761) (lf 136904298930389) (lf 9298240007368016167084)) (node (node (lf 15235063971) (lf 128654135607336) (lf 15235063971) (lf 15235063971)) (lf 5570617411) (lf 139103322218653) (lf 1728691)) (node (node (lf 101716168319113) (lf 131957099724906) (lf 101716168319113) (lf 101716168319113)) (lf 12175256455500821782594) (lf 8634112179769926238370) (lf 3482023))) (node (node (node (lf 10182981046451145187346) (lf 3547567) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 3959840803) (lf 1744981) (lf 13355938164705535475786)) (node (node (lf 85837127663781805736280084) (lf 3441009) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 34638576115739) (lf 12765570287405265141786) (lf 61030076833839)) (node (node (lf 10773348923201055662114) (lf 116560715481146) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 1459221260487139394) (lf 123710025195679) (lf 16980599019)) (node (lf 129204227498147) (lf 7315529805) (lf 130307497681061) (lf 3211535)))) (node (node (node (node (lf 368669) (lf 3178785) (lf 368669) (lf 368669)) (lf 11611234469) (lf 6375989323) (lf 1071984270166999238)) (node (node (lf 1237139) (lf 3277139) (lf 1237139) (lf 1237139)) (lf 11363464594523139899412) (lf 14564352199) (lf 68726792478797)) (node (node (lf 12819112095) (lf 3391869) (lf 12819112095) (lf 12819112095)) (lf 68723570860077) (lf 68725987057755) (lf 62129856946257)) (node (node (lf 1324114368627277863) (lf 125358553464916) (lf 1324114368627277863) (lf 1324114368627277863)) (lf 15503843527) (lf 141302345474265) (lf 1153060609606779068))) (node (node (node (lf 1204243) (lf 3162411) (lf 1204243) (lf 1204243)) (lf 4228243499) (lf 53331750412365) (lf 13282196226605860044900)) (node (node (lf 7969822190145161576584) (lf 3408225) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12819161239) (lf 1549304248956297240) (lf 130307900350669)) (node (node (lf 1335331) (lf 128653061865496) (lf 1335331) (lf 1335331)) (lf 4228341807) (lf 123709890977997) (lf 8892402629997261095088)) (node (node (lf 31339370061863) (lf 131956428636256) (lf 31339370061863) (lf 31339370061863)) (lf 1044953874766020804) (lf 7181459523) (lf 141304157569248))) (node (node (node (lf 7748434236364146507923) (lf 3359035) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62125695672361) (lf 6107586627) (lf 15638241449)) (node (node (lf 837756402579759250) (lf 3359083) (lf 837756402579759250) (lf 837756402579759250)) (lf 16711622825) (lf 136903762026649) (lf 9298240007367613317292)) (node (node (lf 12013887651) (lf 102266661453876) (lf 12013887651) (lf 12013887651)) (lf 14161584323) (lf 9298167940976811278492) (lf 206716307046456)) (node (node (lf 8560118005452542083208) (lf 138554572243056) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 120410282221763) (lf 59930162520133) (lf 3178761))) (node (node (node (lf 117110136283283) (lf 3342661) (lf 117110136283283) (lf 117110136283283)) (lf 12550840499) (lf 48933972254741) (lf 130307900334251)) (node (node (lf 14832345243) (lf 3391859) (lf 14832345243) (lf 14832345243)) (lf 11584834533905444192282) (lf 122610379350171) (lf 7449927727)) (node (node (lf 125905692565667) (lf 126456320278586) (lf 125905692565667) (lf 125905692565667)) (lf 125907840311491) (lf 14967070879) (lf 16846250171)) (node (lf 129205167055019) (lf 100344827939109294114947140) (lf 130307497435301) (lf 3326223))))) (node (node (node (node (node (lf 548899) (lf 3227925) (lf 548899) (lf 548899)) (lf 3288703019) (lf 14027432133) (lf 1062977070777794724)) (node (node (lf 810733705035423890) (lf 3195211) (lf 810733705035423890) (lf 810733705035423890)) (lf 1466515) (lf 12544200348022960848916) (lf 8781713157805590528170)) (node (node (lf 14832345237) (lf 3252619) (lf 14832345237) (lf 14832345237)) (lf 102816351084699) (lf 138003676356811) (lf 132507192058063)) (node (node (lf 125906229502117) (lf 1736788) (lf 125906229502117) (lf 125906229502117)) (lf 125908377247941) (lf 53332690051105) (lf 208915598770236))) (node (node (node (lf 1679517) (lf 3457315) (lf 1679517) (lf 1679517)) (lf 15906250925) (lf 14027448523) (lf 1908841)) (node (node (lf 84628054252200188107210772) (lf 3539285) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 846777897163571364) (lf 122060287918230) (lf 68727060930637)) (node (node (lf 12819095703) (lf 3539325) (lf 12819095703) (lf 12819095703)) (lf 103916399665325) (lf 68725718605853) (lf 13577312605488510795824)) (node (node (lf 11745435815) (lf 138552693194836) (lf 11745435815) (lf 11745435815)) (lf 14564335815) (lf 9445746397716005126304) (lf 901214))) (node (node (node (lf 1812127763) (lf 3211569) (lf 1812127763) (lf 1812127763)) (lf 11879702695) (lf 16174948559) (lf 136905372803303)) (node (node (lf 50031738707987) (lf 3309923) (lf 50031738707987) (lf 50031738707987)) (lf 104465551376534) (lf 1843417) (lf 132507057823949)) (node (node (lf 3422871587) (lf 102265856147496) (lf 3422871587) (lf 3422871587)) (lf 105015844126878) (lf 121510733455517) (lf 679987)) (node (node (lf 89462576903014139050622984) (lf 131956697071716) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1044953874766004360) (lf 15369789635) (lf 3219847))) (node (node (node (lf 46731190509587) (lf 3178813) (lf 46731190509587) (lf 46731190509587)) (lf 97318457409704) (lf 14295916739) (lf 9150666052579048063144)) (node (node (lf 1946378261) (lf 3309933) (lf 1946378261) (lf 1946378261)) (lf 136901614182553) (lf 1794139) (lf 7584211047)) (node (node (lf 55528088969251) (lf 125356405981236) (lf 55528088969251) (lf 55528088969251)) (lf 8338874188302428700867) (lf 6510338127) (lf 141303956185273)) (node (lf 10994520702001000833058) (lf 1053955576194228418) (lf 13134568226422340206660) (lf 3178765)))) (node (node (node (node (lf 1597603) (lf 3424537) (lf 1597603) (lf 1597603)) (lf 3288703013) (lf 15906480325) (lf 13208364209916567371846)) (node (node (lf 1252017190694215698) (lf 3342667) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 33538661834789) (lf 121510330671253) (lf 1941613)) (node (node (lf 6375612447) (lf 3449251) (lf 6375612447) (lf 6375612447)) (lf 9224227824150619963546) (lf 9224371956933029675162) (lf 1080995317913796814)) (node (node (lf 1026919682631049378) (lf 1884262) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1630403) (lf 12986944728738600452128) (lf 139105067180221))) (node (node (node (lf 647199) (lf 3211559) (lf 647199) (lf 647199)) (lf 8707709976289488486564) (lf 13893198023) (lf 66528037642343)) (node (node (lf 88520954929301) (lf 3391835) (lf 88520954929301) (lf 88520954929301)) (lf 846777897163456660) (lf 1777753) (lf 110016382146554406048989228)) (node (node (lf 1297054836638056472) (lf 102264782405656) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 139100906021021) (lf 68725987057741) (lf 141303419363561)) (node (node (lf 127005338427555) (lf 128657491050586) (lf 127005338427555) (lf 127005338427555)) (lf 14564253833) (lf 6913040483) (lf 7382745150))) (node (node (node (lf 10134659219) (lf 3391797) (lf 10134659219) (lf 10134659219)) (lf 12819226795) (lf 132506252353741) (lf 136904835915945)) (node (node (lf 102814874558611) (lf 3424613) (lf 102814874558611) (lf 102814874558611)) (lf 66524279119897) (lf 1777817) (lf 139104127590605)) (node (node (lf 11208532131) (lf 123156577386536) (lf 11208532131) (lf 11208532131)) (lf 5570601027) (lf 139103322218709) (lf 2056371)) (node (node (lf 89464347826477860678565896) (lf 131956831289446) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 58829979623499) (lf 15504007331) (lf 3350935))) (node (node (node (lf 46732801155093) (lf 3277119) (lf 46732801155093) (lf 46732801155093)) (lf 3959857203) (lf 1728659) (lf 61030076801099)) (node (node (lf 4093878293) (lf 3342703) (lf 4093878293) (lf 4093878293)) (lf 34638710399003) (lf 12765570287955625000986) (lf 7584210991)) (node (node (lf 55528894308389) (lf 136351522422836) (lf 55528894308389) (lf 55528894308389)) (lf 55531042086981) (lf 12913153249393756454942) (lf 140754200232120)) (node (lf 102816082665643) (lf 7315497035) (lf 130307766132963) (lf 3293453)))) (node (node (node (node (lf 17717067785) (lf 3244315) (lf 17717067785) (lf 17717067785)) (lf 7315234853) (lf 5436465223) (lf 13208364209366475784230)) (node (node (lf 10671562903) (lf 3342673) (lf 10671562903) (lf 10671562903)) (lf 11363464596172608782372) (lf 972894631594852500) (lf 68726792478821)) (node (node (lf 6375858207) (lf 3187075) (lf 6375858207) (lf 6375858207)) (lf 33539064504365) (lf 1810525) (lf 1076488969238724782)) (node (node (lf 56628003282983) (lf 2064508) (lf 56628003282983) (lf 56628003282983)) (lf 1892551) (lf 123710025179345) (lf 141304224522429))) (node (node (node (lf 1695903) (lf 3375401) (lf 1695903) (lf 1695903)) (lf 4228259887) (lf 16040714439) (lf 62129454227497)) (node (node (lf 101715094446217) (lf 3277151) (lf 101715094446217) (lf 101715094446217)) (lf 12819308695) (lf 66526963769369) (lf 132507057873101)) (node (node (lf 88521290514584) (lf 123155503644696) (lf 88521290514584) (lf 88521290514584)) (lf 1135011022429847708) (lf 105180088500219139439820828) (lf 141303419314385)) (node (node (lf 1384489) (lf 125359358771296) (lf 1384489) (lf 1384489)) (lf 15638143173) (lf 7181492323) (lf 141303956250849))) (node (node (node (lf 10403111059) (lf 3522869) (lf 10403111059) (lf 10403111059)) (lf 16040583343) (lf 6107603027) (lf 132506789388457)) (node (node (lf 120407194820755) (lf 3424615) (lf 120407194820755) (lf 120407194820755)) (lf 12416622745) (lf 123709622493337) (lf 8855504637150434525356)) (node (node (lf 11476983971) (lf 131952670539816) (lf 11476983971) (lf 11476983971)) (lf 6644392003) (lf 139103053717709) (lf 137454121795762)) (node (node (lf 6789194545579406164104) (lf 136355146301546) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12175328513094859710530) (lf 1876069) (lf 3514795))) (node (node (node (lf 99516071190675) (lf 3178821) (lf 99516071190675) (lf 99516071190675)) (lf 3959840787) (lf 51132995625029) (lf 13355938164705535475754)) (node (node (lf 10805813403) (lf 3457393) (lf 10805813403) (lf 10805813403)) (lf 11584834534455804051498) (lf 122610379350227) (lf 7449960527)) (node (node (lf 99517145063587) (lf 119859250413626) (lf 99517145063587) (lf 99517145063587)) (lf 14295802051) (lf 15101321423) (lf 16980599003)) (node (lf 129205167038635) (lf 6241755205) (lf 130307766132933) (lf 3244303)))) (node (node (node (node (lf 630813) (lf 3211553) (lf 630813) (lf 630813)) (lf 12684992683) (lf 7449731147) (lf 1071984270166999206)) (node (node (lf 1302679) (lf 3375445) (lf 1302679) (lf 1302679)) (lf 11363464596172608667668) (lf 14967054487) (lf 68726792478765)) (node (node (lf 14966595743) (lf 3416479) (lf 14966595743) (lf 14966595743)) (lf 68723570860061) (lf 51133398294605) (lf 62129856946225)) (node (node (lf 1324114368627269666) (lf 126458065109076) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 14027382981) (lf 141302345474257) (lf 9445872513899808129212))) (node (node (node (lf 1543675923) (lf 3195179) (lf 1543675923) (lf 1543675923)) (lf 7449468971) (lf 62128917192783) (lf 132506789404901)) (node (node (lf 7969822190145161560200) (lf 3440993) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 104465954128038) (lf 15101272277) (lf 130307900350637)) (node (node (lf 2617548835) (lf 131951596797976) (lf 2617548835) (lf 2617548835)) (lf 4228341791) (lf 139103322218715) (lf 9445818464107209818288)) (node (node (lf 26940786647049) (lf 136354475212896) (lf 26940786647049) (lf 26940786647049)) (lf 972891882010476680) (lf 7181459491) (lf 141303889133792))) (node (node (node (lf 1220629) (lf 3391803) (lf 1220629) (lf 1220629)) (lf 1369121227842879528) (lf 6107586579) (lf 16712081641)) (node (node (lf 981871590655615122) (lf 3391851) (lf 981871590655615122) (lf 981871590655615122)) (lf 16711622809) (lf 16711950553) (lf 1957999)) (node (node (lf 15235113123) (lf 1474612) (lf 15235113123) (lf 15235113123)) (lf 15235326147) (lf 9298154428528259072156) (lf 206716306915384)) (node (node (lf 8560118009301034123400) (lf 138555109113976) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 129207314784459) (lf 59930162520101) (lf 3211529))) (node (node (node (lf 99516339658901) (lf 3211591) (lf 99516339658901) (lf 99516339658901)) (lf 12148170915) (lf 51132995510293) (lf 130307900137643)) (node (node (lf 10805813397) (lf 3424627) (lf 10805813397) (lf 10805813397)) (lf 105016045559963) (lf 121510733439179) (lf 110620845065368920025317422)) (node (node (lf 125906229436579) (lf 128655343566906) (lf 125906229436579) (lf 125906229436579)) (lf 125908377182403) (lf 1008928926708908190) (lf 16846119099)) (node (lf 129205167022243) (lf 14027432139) (lf 1062977070778040516) (lf 3391763))))) (node (node (node (node (node (lf 141841429446674) (lf 3277077) (lf 141841429446674) (lf 141841429446674)) (lf 3020251173) (lf 14832771277) (lf 1892455)) (node (node (lf 954848893111279762) (lf 3244363) (lf 954848893111279762) (lf 954848893111279762)) (lf 12550824099) (lf 12544200349672429617172) (lf 9224444023324234301610)) (node (node (lf 14832607389) (lf 3375481) (lf 14832607389) (lf 14832607389)) (lf 7010609527555859234970) (lf 122610245001371) (lf 132507192058031)) (node (node (lf 810742502202319010) (lf 1785946) (lf 810742502202319010) (lf 810742502202319010)) (lf 1026937276964839618) (lf 53332690018385) (lf 208915598639164))) (node (node (node (lf 1679533) (lf 3227941) (lf 1679533) (lf 1679533)) (lf 12684992677) (lf 14027448519) (lf 62129454243941)) (node (node (lf 84628054252196339615170568) (lf 3178841) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 846777897163571348) (lf 118761350283414) (lf 68727060930605)) (node (node (lf 14966579351) (lf 3383707) (lf 14966579351) (lf 14966579351)) (lf 103916399665309) (lf 53332555767885) (lf 13577312605488242360368)) (node (node (lf 127005338443943) (lf 123159932829786) (lf 127005338443943) (lf 127005338443943)) (lf 15638077639) (lf 9445746397715736690848) (lf 901182))) (node (node (node (lf 3422740499) (lf 3309873) (lf 3422740499) (lf 3422740499)) (lf 12819243183) (lf 132506252353743) (lf 16175145191)) (node (node (lf 10404368998033204142098) (lf 3342691) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1515577) (lf 16711950553) (lf 132507057823917)) (node (node (lf 6644097059) (lf 1376296) (lf 6644097059) (lf 6644097059)) (lf 1597507) (lf 139103053766861) (lf 203416228479026)) (node (node (lf 89464347826477860678582308) (lf 136354743648356) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1663051) (lf 15369789603) (lf 3227907))) (node (node (node (lf 46732801122323) (lf 3277117) (lf 46732801122323) (lf 46732801122323)) (lf 131953275027628) (lf 14295916691) (lf 1925227)) (node (node (lf 6241361947) (lf 3342701) (lf 6241361947) (lf 6241361947)) (lf 1116994424494424216) (lf 52233044189211) (lf 62129856897103)) (node (node (lf 55528894275619) (lf 126455917625396) (lf 55528894275619) (lf 55528894275619)) (lf 1613893) (lf 6510338079) (lf 141303956054201)) (node (lf 10994736874783114616866) (lf 5436448843) (lf 13134568226422340206628) (lf 3195149)))) (node (node (node (node (lf 13020446866) (lf 3490073) (lf 13020446866) (lf 13020446866)) (lf 4094042157) (lf 15906611405) (lf 13208364209916567371814)) (node (node (lf 152834129715218) (lf 3457357) (lf 152834129715218) (lf 152834129715218)) (lf 33538661834773) (lf 990910679573217476) (lf 62129722712165)) (node (node (lf 4228112411) (lf 3473785) (lf 4228112411) (lf 4228112411)) (lf 9224218816401005428890) (lf 9224371956933029609626) (lf 1080995317913796782)) (node (node (lf 1026919682631073957) (lf 1917034) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 15503777987) (lf 12986944728738332016672) (lf 139105067049149))) (node (node (node (lf 647215) (lf 3227943) (lf 647215) (lf 647215)) (lf 1433647) (lf 14966972619) (lf 62129454243881)) (node (node (lf 84122774184073) (lf 3440987) (lf 84122774184073) (lf 84122774184073)) (lf 12416606375) (lf 66526963769429) (lf 110016824881924623630434348)) (node (node (lf 1297089471455674396) (lf 1245208) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 139100905971885) (lf 68725987057693) (lf 141303419363537)) (node (node (lf 15503515811) (lf 131956025983066) (lf 15503515811) (lf 15503515811)) (lf 15637995657) (lf 7181475939) (lf 141304224751857))) (node (node (node (lf 10403094675) (lf 3424565) (lf 10403094675) (lf 10403094675)) (lf 16040452267) (lf 16175079633) (lf 15638257833)) (node (node (lf 120407060603027) (lf 3457381) (lf 120407060603027) (lf 120407060603027)) (lf 66524279021593) (lf 16711884953) (lf 139104127590573)) (node (node (lf 11476967587) (lf 125355600674856) (lf 11476967587) (lf 11476967587)) (lf 6644342851) (lf 123709890928797) (lf 1859795)) (node (node (lf 128105521160359) (lf 136354877866086) (lf 128105521160359) (lf 128105521160359)) (lf 58829979639883) (lf 15772442819) (lf 3416479))) (node (node (node (lf 46732801187861) (lf 3309887) (lf 46732801187861) (lf 46732801187861)) (lf 3557187619) (lf 14698569923) (lf 61030076801067)) (node (node (lf 6241361941) (lf 3375473) (lf 6241361941) (lf 6241361941)) (lf 33539064487963) (lf 12765570287955624935450) (lf 7449960551)) (node (node (lf 55528894341157) (lf 138550545711156) (lf 55528894341157) (lf 55528894341157)) (lf 1459212463857246274) (lf 15101321435) (lf 136904768684216)) (node (lf 129204361732267) (lf 5436448837) (lf 128108474425541) (lf 3326221)))) (node (node (node (node (lf 11342651529) (lf 3277083) (lf 11342651529) (lf 11342651529)) (lf 7315365933) (lf 6376005711) (lf 128108608643239)) (node (node (lf 10671562903) (lf 3195219) (lf 10671562903) (lf 10671562903)) (lf 11363464596172608782356) (lf 990909030104334484) (lf 59930565189709)) (node (node (lf 10805829787) (lf 3219847) (lf 10805829787) (lf 10805829787)) (lf 33539064504349) (lf 53332555817045) (lf 1974385)) (node (node (lf 56628003266595) (lf 119860995244116) (lf 56628003266595) (lf 56628003266595)) (lf 13893165251) (lf 141302345490649) (lf 1153060609606910172))) (node (node (node (lf 1695919) (lf 3424553) (lf 1695919) (lf 1695919)) (lf 7449485359) (lf 16040845519) (lf 66527500738601)) (node (node (lf 7969714099905612644488) (lf 3318163) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12416508055) (lf 1549304248956297300) (lf 132507057873069)) (node (node (lf 123156108132508) (lf 125354526933016) (lf 123156108132508) (lf 123156108132508)) (lf 1135011022027194524) (lf 105181121531399715726917660) (lf 9445818464107210014928)) (node (node (lf 26940786663461) (lf 126458870415456) (lf 26940786663461) (lf 26940786663461)) (lf 15637979273) (lf 6913024067) (lf 141304157634800))) (node (node (node (lf 12013723795) (lf 3211577) (lf 12013723795) (lf 12013723795)) (lf 8781505959783715651750) (lf 5704933443) (lf 16712016101)) (node (node (lf 120409073901723) (lf 3457383) (lf 120409073901723) (lf 120409073901723)) (lf 16711622837) (lf 16711885013) (lf 9298240007368015970476)) (node (node (lf 12013854883) (lf 136350717116456) (lf 12013854883) (lf 12013854883)) (lf 13356277955) (lf 139103053717661) (lf 2039929)) (node (node (lf 8560118009301034123428) (lf 138554169589866) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 113813212455107) (lf 59930430972003) (lf 3547567))) (node (node (node (lf 117108257235091) (lf 3195205) (lf 117108257235091) (lf 117108257235091)) (lf 11289668610479358230546) (lf 51132995624981) (lf 13355929156955920744490)) (node (node (lf 10537361557) (lf 3482023) (lf 10537361557) (lf 10537361557)) (lf 11584834534455804051482) (lf 122610379350219) (lf 7449960495)) (node (node (lf 125905424130211) (lf 123157785346106) (lf 125905424130211) (lf 125905424130211)) (lf 15369543875) (lf 15101321375) (lf 16980598971)) (node (lf 102816082649251) (lf 7315497029) (lf 130307766132901) (lf 3260687)))) (node (node (node (node (lf 630829) (lf 3277089) (lf 630829) (lf 630829)) (lf 15906218155) (lf 6375989319) (lf 1044962122311188646)) (node (node (lf 1253401) (lf 3391829) (lf 1253401) (lf 1253401)) (lf 103916265447589) (lf 14967005335) (lf 68727060930661)) (node (node (lf 10671579287) (lf 3441021) (lf 10671579287) (lf 10671579287)) (lf 68723570810925) (lf 68725718605909) (lf 13577312605488510992464)) (node (node (lf 96218610196643) (lf 128657088397396) (lf 96218610196643) (lf 96218610196643)) (lf 14564253893) (lf 9445746397716005191888) (lf 1139548160517701820))) (node (node (node (lf 1812111379) (lf 3244331) (lf 1812111379) (lf 1812111379)) (lf 4228243495) (lf 62128917192781) (lf 136904835916005)) (node (node (lf 1269787) (lf 3490145) (lf 1269787) (lf 1269787)) (lf 104465954128022) (lf 1777877) (lf 139104127639757)) (node (node (lf 2885984291) (lf 136349643374616) (lf 2885984291) (lf 2885984291)) (lf 1432179320012783646) (lf 123709890977949) (lf 9445818463007429755056)) (node (node (lf 57727649128485) (lf 138553498501216) (lf 57727649128485) (lf 57727649128485)) (lf 1044949476048404616) (lf 106993846205060452603936802) (lf 3162371))) (node (node (node (lf 29138736029715) (lf 3440955) (lf 29138736029715) (lf 29138736029715)) (lf 1369155862660497452) (lf 12470404363979179180050) (lf 136905372803241)) (node (node (lf 981886983952629915) (lf 3441003) (lf 981886983952629915) (lf 981886983952629915)) (lf 101716973658265) (lf 15101272217) (lf 62129856929895)) (node (node (lf 8338730055520019054755) (lf 116560312827956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 13624729795) (lf 9298167940976408625308) (lf 1693419987324829752)) (node (lf 8560118009301034107016) (lf 129207314800843) (lf 55531981545509) (lf 3227913))) (node (node (node (lf 117108525703317) (lf 3227975) (lf 117108525703317) (lf 117108525703317)) (lf 12148170899) (lf 12544200349672429731908) (lf 129207851638955)) (node (node (lf 12684894365) (lf 3473779) (lf 12684894365) (lf 12684894365)) (lf 103916399648939) (lf 121510733439131) (lf 132507192090855)) (node (node (lf 99517413531813) (lf 131953878499386) (lf 99517413531813) (lf 99517413531813)) (lf 14295867589) (lf 1843297) (lf 1135045110511911098)) (node (lf 837765199746654370) (lf 13758980293) (lf 1062977070778040484) (lf 3490067))))))
set_option maxRecDepth 524288 in
private def p2446607 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11fa5dec6410bf92eee3298aee977311842514bb792121d7a5dac68f176716bc2f347f58fea00c2534ca690eb12ec631e85fc917f230445f4baf8d221e0a5d6c00b01b22d9a3c4caa50f110c163a983e1141e0c142894bab8d1a17fa5d4c3190f0d2e9e4f6869f12152e96524891891df249c4774ba38e261a025d0c90b0eb52e7e32e87ba973b1dec5104b9b85ba02ea5ccc6df0b6a18325cbc28106112e4e02e8b92972b026454e4b9386ce12525c8c16d14892e3e2578758971b0a041854b8b8f5e2e2632e8a9a970f1a342f24b85872a192c26583c2970712bc4f44b8180da0a6254aca9511f5235648688d496ff192c3b4447b9096232414c847b0bd12df6259806d113f227c2404b43896601b45a1875e96f7026405d4b7984f20c2a5bbc0090016174a5bac16d05392c8659085e696e728ac2f34b71835e188a5b7c1af0c3d2db63ba853d0f352dae37087a496d31b543cf4b6787ca144a4fdcb5313f623325b2c6290eb12d8e31b875896c315842844b5f8a521e0a5aec7b30f412d6e346879e96b3115c22c8a0c96af017458e4b558b5e1a5c1b685e496a71a543c24b518eea1e5a50fc5af0d1e18cc2f247c3922e1f0a3e2c7c506d6287a50aca1500612d3e33c867507da0f4a5a6c069052d2d2e377860e9693193c30d47e58fca00825a0c3390f4d27f65a08786921727f44854b4780da12025a2c4ad0eb11f06166875c8f7f1f043df4b4392221f542404b41923e1f463e8890b0eb91f3e3c187cf12352cfe0368296967b17944fe88cc95671de42348ab2967700c437e87f9116e23aa59cc049018d285e3a58099142d220e48a8882966f0d641ff8386966b118c2864b3383520772598c46908c21572597c707035a1872596ca3107c52c661cd8b189657027401c4b2988160e1a593c5c10c010e9625283a5095528762a48a1c964b0e4c30d4a9d89862a72591c56110ab1b743d247d790aa1f5c3ad4b2194561d623e7c7cf12121d6258fc1a105812c7613c82a8963715d41c884a896331c1430d4b178706126258aca7712112c4e11380289623005c05c4b0f94ee121a586c4e30edd2c2e52488c890db00c419f87f711d221b2584c1830caa17fa583c5c30ea92c160c186551607170c35885fe8833105c20c47d78fae244a3fdc4bf09491f3601887cd0ff52c0618c82f695ff1d443414ad188d22b4257ec74509052bee3bc875495f30b5c3b74af78d8a00a241bc90d106d2bd60948af384a20d12578c2db0cc61dba577c3830bf92bb636486cb01fa00a2567c6c9159d2bae4fd884e95d31b94573c5ad0c192b962d6861095c716b437286270c1d2b860d4861c95bf0e5430d4add8dca1e9256dc25100712b6616b876c95af159456ac58f083310643d24ad38df21e92426c91d10992b462b784a4919724744654acf8d9600a2407c8c1101d2b3632e876895970e5425446158dde1852564c37f091d2b1e3e8890a902324544084ac58f52108c3d34ac38062031c3f98813922e204a560c3390f512afe37587a4957b0ca41854abb8dda1e9a55cc7b105ae13743b64ab7891e1d2c3cb483984f20b5c15f47d38fa620e255ac7471096249c47c4ab38af20f7c289437986f2123a558c6cf00512abe37c8aad8aca1e92555c5610f492aa61cc84aa954f1e1c552c9091547247448d4aa189821dba54fc4c10ed92a7623084a69537132c3b44a998cc629d254bc7750a192a563e788d29527198c5394a918ac61ea2547c57b09552a362b087a89507118c5414a8b8dba1e9a544c3e10a252a1e1c78a04950b198c3b54a838a72143253fc7d710a9227e53f889e9503213453fc7cf14fb24243ae4a7b921224744268298914709e416982c08fab1f544514a798532228c460885294ef247444f4a7589961dba539c2e10edd29c6467885094df16d4536c6ef0c1929ae37287a694d31834533ca49120d2996485890d11e520be482882e90b70bd43ecc7d910b5298e1ca8a5294c3194c1c183c494bf1ae452ec7730f31296e26b876894b30e5430f487f920a21fa52bc5b50e8d29561c4860c94a7118425f84a6945328a44264a5184f20b5c1604a4f8f6a1da2526c3950c96132c30f874f094d292e13683190529292649388d0948f102c0144a458b5a179a518c4011461290e23084c1094908c611881e490eb220c48a8874948318042ff840d0d8e00a251fc435146d28f60fe868a947716bc3478674947316bc34a867291b7249c46d4a3784aa00e251ac5af0cf128ce0c8815e9463100c3cb4a2f8ea60c042864a2d8b8e1d52515c8cb145324744844a2791ee235a500ca01000d2896083830a9447036428648cf8fa6233a510c5c90ea9287e3e180069417001c0b78a0a943b151c0144a1b865a281a50cc6830d1608ac2018028942f13342534a158fe6284e01087c50fcd284636f860e8f7f1efc0034a0f8b9e0f843444a0d800e282e01087bf122a1f92504c7f1122a2242503c6c10d7e00a2502c75113dd280e1ca84a2940300c43e189170fe527fe3f9803093fb1e0c4fdc7d1123d27e61ae83590d0127de16c80ba93eb068c30f49f38132129a4f8c62d0eb527be0d4861e93db18cc3ad49eb810212524f4c62d0eb1279e0c1860093cb267431689a093c70e0c24749e193c2271c4e7862713b127864f089c10c5a27124f0c6290c6627324efc0f70051) (ReplayFast.packedGroup 6 0x11941be8364996b170457746978bce27fc34b8a1299670cf419d8a1499631d4415f4caf8c8a1daa656cb7f131932ae3b682dd125d32a626d8ca4994f252c4d8816d05961d7464e8908994b0b743b64ca384da2262650c2830365327e09687cb103d222609683d51112207a64ec26d14ee213444c829917c616c42d9806f00ce0c543df87e50a4e326e1b6847e910f1f1c4434c99903a04b2648c5b11921325e49a8c931265325640d812c9927115428b85890b1610643f5881f025a038c07484ed090222844574c918b66280256bc58b15ae149c50a4c8f928e0b2c4ae4c8d83de1a1a645c9bd0a3626c2644c42908660f0a643c00f06c6129a642c9470c6a2642641c1fd1431320621f843d142931fe369802918fb0e143014c7b849e094c0af4c79835a188a63bc9c716a6275263ac1fd18921a0a462c68b118a07fa639c6470c352d2e2da8b4a98e31b7c3394c6f8246036a636cbe70d2a1792635c5af0bc92af655e89d30d2a2712634c5d104fa1d52633c72d0e621a02632c4650b9e1d52631c37507792fc62e5861a975b18d431c89c695d30a9c156827d03112af6348869f138529c623185c306fa0f8424b8681118a144435d89de924f255c4c0896d121a271a48ec9b5096a24da48bc495020a123a48ac09b057d23f6004827f11f9243618c869f11fe2416575878492071a0446286da9183170c46086830c06230e0a788c2920318e43ad48ff82da292a47ec07b11f30aa41538227031123de26b8bcc91d3135c463c6570edd2316340821f0d15230e10d8186918327e42e1838507c61a0245bc16b148922b63158a7091571df45d648a98c4e2ba2438c777157900864388020906721c441947e390e21f8a018c8b70061001e45b8006911722dc44547e1916e1f823f5c8e90fd51f2e47487ca8f9323a43e4488991d222223fec9050ff91f1e48287c6913724144544859920a2162413c905104d20264828808900b241440247df920a1f7a2dfc9170b7d1ffe48b87fe910b245c442483d922e20f2401c917100521a648a88689077245441d482b922a20aa424c90d1091226648e8bf08ff324743fc404b923a012a44bc91d1159217648e885c904b249c41247f7924e1fda439c9271155218e439886281e7230407947ef91821fba1fdc8f707f5052e47b814a8e8f240c3a3488f92021d1a424c8fd0e8d209647c8746904723fc3a345bf918616fa410c8c70b7d206646285be88bf226c22f47ff912e117a3fec89908bd0fee44783fa84ef212413b414b904a052a3fcc82302951fde410814a81e72064079404b8ffa012a3f7c7ff009500c63fc80308fd71fdc01840218fde00823f4c7e900411f2e3f58020800f1f2c00347c98f92001a3e3c7c7000d28f62e8877b14792e963138ba494331dec50c4b0b8b5a2c2a5b3c47116cd2d0e1668b42975b11c45d64aff8ef62bfa5fac5ad17e90c163bc83048c2b16d430a4c0d8506303255ec27b15792e463158b90965f17345974a2f8e9a28ba118c65714e908161028230941f1de45074be587fe2f92630c6590edd317e1408c0e98bb041c2af8027066d316e37087a694af0e6c31148fb923a23ec52b4c598e7210ac39f4c5787be1724384868098ab005c1e148e191ee2382629c395098a0eea628c91b0eb930f626284a291bb19f4288484f921a213a3f9c91d11b91f9e62086f500621fcc48b87e7187a1a7434d8020989f0e04302491b92362422626c1230615312e02f80a498931ad435b8028988f281c3cc4c4583ea0c223f8c7f10061310e10f8200988314bc61fc3210f0d30f63c2878306420c7c29680209877159c3d44c3980d20c8414b4c3781de0a5a3f6c021116e1fb261ac7410bc930ce34887849863146c4cb4c2f8712128a60acc150e3d1f0e3e1800691af243c47b88d71212247447d85ad0c1a1d1c616c35307152bfe57f830890f3241443c4877922e21da615c68f133d055e0ab8155061130a628d87829237247448d8784984f086c1844c258ac6308e37787a49843110c504ca090061307e0fe8308983b0ddc2fe4c1b871a128a12cc2590322075260cc4690ea923be1c484390779234647788d0982f1c8460ac785154623c257bc3810bf92866188830901f22862369c6c715ed1b4636880270da5304e2f385eb0b620dba608c7790d05303e0d482bc981b06bc1624c0b804a008c36a4c0988c6150c3cd8b35180f14241158c0581f2300e518802898030e4c30f4bff923e22f4297878701d6162a5b7c5cd16dd2ff61a18a3e97f7155c2aa80288aa315442a9802897f30094013833297ef04a41a24bf58c521d6c533861097e70aa41528103010d2fc647d874697df05dc2ff4bed84460cca5f5c46117d313042494a7182da29c45c84be78b5a16bc4e54a958e8e2a5430647f1922a1fc2538ca7105292f961ac83e49617183458585e497c709b414a4be18d2a1e0a5efc68d0f052f7631385e4914324344504bc38e3e2f0c47848cd921a2332406c90d101919fe33f8512973f1db45cf876e974b1a7c5748ba50f052f2e25f8bca97b701ec1534b67801601545b34bd98cfe0c425ebc28501b52f562e08bd384f21d525e8c2810ea92f0e48e8bc2979f05b414c4bcd8c961dba5e5c46114052f2619c82bc978f170c5e2c77b0ea92f0e48d87829783158c3d248f591ee23d25dfc759162a)) (q (ReplayFast.packedGroup 6 0x1e9c19d89ff067225644ee884d197e1fcc165846304da139418b82ed05d6284c025829900be2e4c4eb87790b861d541418285001e0d1c1f08cb70f861ffc1cc88990b7227425c9cd170b762e4a025c46304da0a4c02589d70ef2170c3aa8283050a003c1f0838d196d012e3f98d170e8216ec2da8b9313a200ec025808b0956303468cc399001d345e33a83ed0cf1235e2b285670ac225644ee84630596339c484884d197e232c13689c90c6e1f5c18b88d719e6342246bc6370f4e0cec3e6888111ae342266dc61d0c0217f40a68cda9a2b204c41e81e705f200fc0634d138b861af43014d118706125a687c5c10c7a17fa673c75b0eba189431b8631095a12d44e489d119ce2502686c75b1a1718c4684cbcb13a1341e683898499e705b42d68b910df633ca34bc5af0dee1a5a683c947190a34161658992990b251c1748c848faf05b431b87d717c5340e5b589d8990b1dd42a1879b0f2e08ac346846313260ccc60380f9020614442498497085e12b41b38be50eba1ae435989091316321446585eb82da17aa67bc09319ee2652680c9db0dca274267bccf713092b0e11e8ac299ff0b1c164876d099e24c2603c7750f361e5c603850c99ef1dd417485430f3633dc3cb4cf9885e2f92604c7750a861e6c3cb822b08c630245f48103005228c4288804f18dd2fa6231854317d133de1158beb02060cca049c09312b933661ca809909512e4e2de87c3172627fa653c3950c8e325e37f861a8127024c4c44b9386761bdc3d34a5d858e0b243b684cf1269024e0498947192e0b2c52e85630ace15944cb89b3194e12bc4d4875d1212243c4888a77109a1fcc3e988bf19fe27fc3fa87f11036210c5c98cbf19a6066c23f848100de284c1f7812d0b21334e2958527142532fe1658cbd84da334a5c9c7df132e12bc165826d0e82115c22c87c702c60a645f1806f00da11dc18a812d1426164421c83e7087e004c4d7825f0ca6071465f8cd9028626b436e867894bb251c1658985095e1d7448888bf0f4a2e4c65389a913661b7465e89ad16d61bbc4d78a5d1355329e16584af0eba242442688cb0eae09b40b68637194e324e14c84798e8211e42f44b938f520cec19e88a519251e763408b930f39325e4ca8c970ac6265c4d88cf919ed33fe19d87a70dba1bdc65e89ac99fb058c0b48b5899f333e42b1893302da09b4164806d0532212c41285ad09962dfc4d54cf98ac61584136845319f224ce4998cfb899e329267cc16d059201b414c8851144e132c5bf8b89094626ac4d783891151325e4c389930f4a1b743d4833b067a09b44c284550a2e33e44528cab095a133c49b8c97197a22f445d893b1092225c33684ea914b145c22a826d059201b40cd889d114a21cc53f84ed05da0a5a67cc16d099633e253cc2c914f133e63b682c7195629e60368a79033533de4d484cb199933d622b84590f7d33b64c5863f13192d1e2d68cac94bb170431e8ade833712c45a340939312024c4ae414b88ba1f1a049c14b0126251c0cd898b129605b4165826d0c6e1d6c484884d052a11843d482ed14ba26cc25f8cec97270f1c5c94cf38bd227fc1fb8a1299db213414c805d112e124c4b085150e8213b252ec16d0596213414a83130c6e118425f8a5c9997263c3b98a6d8f321e6c2ab8a0694bb213414c805d112e232c24a849312c20d9c28a87410bd613b43468a5d1359066e0cd894b8ac6261a0cdc19b132626343fcc4c116fd066e4c9860714b619746634093829629b44a7894b0336189452d89570c52254425f80928337158c0cd89570982308c5bf8950833730944a88cf317821d6466586f7105e066c48485af04da2264676845d0f8e059c0f187f899e712d4494809914c5332e2b18bc10dee1bd43fa833d0f5129b60a5826d08c2332c67985610ac626a44d885af02da130452d84a30eda18941c482c712c2234c5368bcb135533ce6658b6b0f4a1bbc25f899316fe2e244e64cd784be0732665c4bf1996189431b86311382024e5e58a6319c6049c2e585cd0afa003c64480930031332e25f82cb04da11843ad8909131616bc0b68960972714542774961919621342f48b930531052e6678cd70ac225844df894d134e26f44b18ccb059615a42b589b91796052c4db4cf188c2130c677c0990949258666b8561199e158c4a58961136626c41658ccb135a2f2c25f89ab0c621bbc2da875b121e289c30683891771052e318875b1212052c4874ced8b7633ae22d88988297289c13685b51132117422d8ce50c1e1bcc3fa87c703c6058c0a54ce5832a064c5004cd799ae33944e887a50dca1bbc4ed89d719d3170c3588bba99cb19046724ce78706298c1ca8495015e0f0266bccd70f4a1bbc665898e99cb17043d286dd15bd338e5e58a6315be10dc093857c99c3273c662895099af335c3d286dd131a337e2e08ade99bb0d9c30085fd19b708a40c34cd98d861cda66bc6410ca6331a66ac099057d334e18a81690529332e3b986b9199633465fd8796999f1304666c6570ed1030e22e845b01862802665c6cf0b861dcc3cc8227043a180c341868906fa10c45964cc986261e82663ccbb0f493316165875c9987267c5b589a0997b170c3b986b90d021e5c3cc8a3119793306611899e997f170c3b986b90f2e1e642fe840b197b041c2ac4cbb931a32e63728990996f) (ReplayFast.packedGroup 6 0x1f6417b82f50f4e1ea411e88131a6a12c46a84d358a522ea448c87a90aca159c3d3831904da1f6417a823d05ee247c42788a109ca35243f589ff102e031c037829b090204fc68d4d2b80de0a6a409c5650ace15842948ba9123e2b1c40989571a6a347a409c4e5102612b425784b11a55355e13687ff052e019c06348138a522ea448f884f114209b418c89ff10263524063806f1aab0a6c24081631a35352622c80670901351e2948ba9123e228449188bf109e09b418c8be30ffe32f414b816300ce351a684c0931a9226244a38d091aa714a45d48923117e247c42788a106760cf4136831917c61ffc65e829702c6019c0368d471aa312b46554d49928e0cec19e84e51a9226f41658d4d1a9f1d743ad84b30c6211a449a8d37136d3536165826d063224244838aa3109a21745d48785197e2f8c3ff829707f2058c03384770fca1fa43e38825102220ec2dd80c71a97079c17c4d499a0a14a45d4891f158e347c4c94d4786d234862b28d2086d31fc41b489fe8127024c4ae4d458eea1e6c3cc86cf1439019625787f113fe334c68d889f08fe0db41b587e500ca1f0a6a1c64715bd350625787f113fe334c6a08d1b113d3506035806106d31f941b487c29a7f0e5425547c59a7a20942f482730f8934f62d985b10f8534ee2d9819c8127024c4c44d398b82170c4db86ef137122e63e688b90ad934ce4dd86e11371024e04989949a37115c22c87c2808b01140474c9d8b8617fa53cc469099e33ba0e2c01303890d4e257875d1212213465e87ff122222fc0b182931a360cf419d87a30481024e1a9809314f232746998c8f12ad34de04c8d229a6b0b3456b89289a67327453c8d049a6311a442184ab0af200e2691c4cd072a129a56bc5611a49210e1cd8038848312bc691812d15ad08de13684af0eba2424426829900da019c65e87ff122222fc48787d310ba1e9c3d485670aca08dc67387f113fe1f6c40d88430fca204c669812d018e164417d843f0286004c12f81c4846f08dc11e8241038a0bec06388150fbe004a697c2370482071a696c23d14290d3e44c8483069e2062673c4af0eba242453b8ce6852712bc3ae87a90aca159c3d38909109a1ffc42e8a7702c609b4696885d14ee05a40b1816d04da149c6698cfd0fda27fc44c86f70df608f440c834f05ea0a4c2414d2d9a5a34bc22b847f069e2262697c7c90f8e205c3fa80c7047a0bea68dc4af0eba242442687ff14ee1e943d385670aca0cec673c7f10fea27fc3f28cd306d234b43e34c9d94f21dd4272894719ce15842b38565132612bc234875d121234bc3d18c9d1a3634c264ec84d119612bc136816d0c6e324c64e4d318eba242442687ff10ba09b43cc87970626145417b82f51a5a2b0a697c4af0eba24244268cbd0ffe29dc13687a706761fc43fa89ff0fca334c1b48d2d0f8e058c14c806d1a3a24ba696c45900ce227a1b4c45706d211fa695c46919de24fa693c93f1a4b11a468ec099099a1292673c77504da1ea419e833b132612bc3ae89091222232c42688bf0ffe32f456b8d23025a01b468e8ce7052d348e40d881d0fe2334c690c4190b113476036829902c6347268fc4af0eb929e64a38a791a130b246844a79928e29e4690877504da347c2b087a31a46349442f8d270f360c4c17b80bf08d21432693c5491a4d348e17487750dba1e643cb85490666088c10e8d230dba264437086e5131e26342e48c109a47197439c4d1f928e34846918d270a9234ac68f898a9a571dd43cd8313128e1a3413688ad131a34a62658b7e9a4f2b3c5038d169a4b1dd4466884f17c6339e1898ce70f35348e36e877505d21e643cb83130a2a15245f1833310a6080c11188bf0f520cf419d8d090962162c2c4812b0872320439e89909a4305a40b1816d0eea34842b08d231a37346c3678a1d1a15346e2348c070a922b3c68d4d2382da058436e877505d21e643cb85490666088c4c58cb91a4617fc4c885c10dca2632691c6510e713486136898b19721dac16e892f1a3a347e35c86c3131e2dac4c84d1d8f321e5c18985151a3932e64c58ced0ca232e268ec4b100da0a5c42987d5117e066c243858b0b1233d409583ef0fc9346e50389c50dc2270a68bc98f0dc2264253cc9470f4a15842b385651a2e1e9c19d826d0fd627fc2348d091016301c258806d0a2a287414c8a790406214c22c87d5101e023c24380a50256284c1b684cb199a262a68bc7a50aca159c2b0894702da058c0b487a706761dd4136898b0fea27fc2348cd3180e2874367879906263424036829710a61f540cd845708b21f1a685c469180d06fe38f81bf0e49342649784cf1955341e2718b7e99ef132c1e24ce78d1a152450e8a07159e1b3c4c78991131616bc0b686350bcd32de22b85bb10912e4e50388d78ba207cc60847ff84da0c5c037829686a7024c67b8d071329012e68589a511ae15942b3856106a6012a349c29701ca0bda1a9c6dd134a118c1a989d70ef2170c3aa8283050a2f2c00789d107c21b9434086b113b50d4e4d286ef1a11012e4ac89dd134a118c1658ce71212213465f8911117e243c51387d30fe62174272826d0f4e0cec4ff87f1006233c44218831128212d40258295052e058c02f80691a2a1f0c50983cb0b762264339835307f21a4c1f9860d04be16440ce80a10395012e4d28cf11282))) (q (q (ReplayFast.packedGroup 6 0x32aa0e5c5bf124622fc48c87d9109e32f419d833d039619c62b28d21083214b464f858e83970c644278be302c623fc1368297197a20dc3f580310fea27fc403881f1062211c46c87df14263454039812d0a5a010c2c88849190216d412f8013039516fe18c884f17c6058c1368297197a0cec19e8ba918821e1429688bd0fca284c3e5883b103a201c096807300861fc44248565028e0be443088bf15a9051e33581e6808b139442f891f06e621444258853119e1f4c40785bf175214b418c87851882139402287a506321e145d4852d0a2a310419d833d09ca1f9c0b48ad30dd6261423187a50676051c355860b9972296a0a3c7e50fda20ac42388e504be1ab40b684c114b6123c3128367038e051c2f4416986760cf43f589ff102e05a2022c33b067a09b42b285850fd627fc40b880b1426082c17c80c7008a312a2dfc4e506e621443e9884b123e2ea4296851506321e14620885f06760cf4431867110261e940b4cba90a5a0c643c28c4106760cf41368a130fce05a410586ab04220be406380490002000c41285bf0c12182c0e3467186760cf413683190ac215944ff85d71426082c34e82f9017e2cd43bc898e8baf29e44984373923e20820e2c31904da071448f884f052e01745f1816311fe32f449188bf12321f6449088e1158e20dc19d833d09ca175c338875b06e618c431c801d0a5e018c07480e505f21ff42c68833883230823fec4b5095a15842b280310fea21043e381e70b76212422987fd19e22f2c49c4819870618123feccef126119c625689a3138e118c337c38309290dce18c891f109e2f8c0b188ff04da0a5c65e8923117e24643ec892106760cf41b9852d0b0222f450987e50f4a0be44ff883b08771bd40f34373896a0cec19e8373142620744ff812d0aca10642c64373896a0cec19e826d06320dcc3d283fb08761bd42c68d1519310fee3f589ff100e34540398043007e212433782f886e712d419d833d04da0c642b285870fd61f344ff880710f63454039869b0006010c01f837310920be433883fa8baf0c6413682970eba175c2978c3901d224fc56b858a8baf1d744d1831917c6058c47f826d052e32f427287fd0a2a175a3fec33b067a09b418c8d210fd600c43fa89ff103e20c442388d91426345434d87fd0b161e945b5812d014218ee377825f039718ec0ce81ca8ffb15843d18cf1127e017c3e385bb079619ca0e2c33b067a09b418c8ba91882145429681c5109e2b1c5f18cbd052e23fc0b187ed0f96017440385d7095a160440c84b500e6000c02187fd109120664d1846309251ff63ad86310ffa20622ebc26d06320a5c02e88ff0eba268c4e384631a2107160e283191752310419d833d05d2175c29685150f0a12b425a858113461e9423489e30dba271c4938c770d56276450989ff15a6273c2e48d428baf13944108a7f122621443e9884b10be0c643c28ba90a5a1454620833b067a1d744d1846310661e9436e87e713aa1de42eb86ab138e170c5388b398eaa2a061418285001d175e3d286dd10be1a3419d833d09ca09b450987cb13fe205c5698ce10b9230440f082f9018e175c024882490670cec19e826d063215842b289ff1426082c34e82f913aa02fc3bc8b349043217c5d4852d18820cec19e826d06322f8c65e88bd02c6284c3f682f913fe21042b281e70ffb1f9c3d241c5975214b428a8c410632071449f89310fae118c49b845f095a278a22fc33b067a117a3f0cbe3197a058c506445f8eba24244268cbd142627fc2b28812838b217c5d4852d06321e14620833b067a1394136845f0ffa16043d287e7038a0be41058a130fda27fc42088e50dd6079c3568149156a23fa0e2c7a506760cf41368319117a214442587d3104a175c0b486ab04222a04063800100062ce4569881910421f84419819d03892ce601887f510321f7c30581c49503205440b87df105e1fac56981c5028f051c0ce45d794261fb43e5882d108a27fc472881715a61bac063825f0d5a00040b685d7033a071a45ec26d197a0a5c3e5803f102e031a3fec33d067631045d4852d1502204c5098cbd14fe244c3ae899288bf2ea429683190f0a310445e885f175214b418c878518820cec19e826d0b021e943f387fd05f2082c3f687cb1082079c000800508bd1ff619d833d0092031c40a88170fbe20bc3fe87eb0f9600145698169197a08440ce88510fa6071245ec85f06760cf413688631502204c509820b16720be2409c8bd103a204c4ff4a8186760cf42b0856519e227fc4d18a1314bb2a0465f4863917a205c40887eb10361594409c419025a163a334c0931a12204c4a6866910c629743d4826d0632044417b885f109e0a5c0368bab99f624d2431c669129a356443182c70f4e1bb437d89bb195e26da431c7a704da0c6437686f70df608f44dd89b9136e0bd42e4864510be218c427892517c623fc3c28161175626d26acc669129a139452e8d389aaf09b448f8919109e21243ec82f705ea052433781e7003605a40638d4f80ce0a6a69ccac51a6b09b418c87eb0fe2205c69a8ba90f0a14c429987e510b732f4105885b109534d6136891f1232213c3ec8d5705ed19a64a6826d063226f416587d7136a34d44848aa310ba1e1417a87a70d1a19a40f086dd1a7230444dc4d35937a353c4a6481384da0c642948ba91232) (ReplayFast.packedGroup 6 0x21342b0826d05d212fc5c4c4630eea150c2478493166a142402e80f7009e036c1ac83ff052e00d418983e5169b281c3cf4ad5929608da149c26d05252a3e36186b31316263c0b686370d2d252e2b0893399e224ba11bc237131123963208ade869f218c5a683f114250bee256835284830cec19e88b8846f08dc4a5894711ca26143d488a515aa26c4295852705f508de4998237128e09041a789848b031ae43cf434f8a56149c4c982fb80da12c416487a906760cf43d2826d0f8223644848a77109a0a640b68163151e1fb456986f519fa0d3a120c24113090a4e18b8c36848314ac4c987a906760cf425788d9048108de28a826d0ac2159c2b28581046e25644ab89490eea11a428680bf15ae24a416687c100da2424426885d052e0c5466988630f4e0bec17b8209047a334c4ff4237852608da5a6c7a310c61c7c1fc8a12846f158411b8a5c958720f40f342378ac2349c2c0856509ca23646698863046d24ce4998ac3128e261456ac7a906760cf44c984b10f822a3c48888bf1a412b0e4a382938526261254fc26d062e2d32149c4e5153e264c03684b1059209b43e08909109a0a4c14c4a9f867615942b38993151f01b425882c904da1f0446c890914ee213414c81631a8124ce4a388b111cb261449988e513252a362348099057e0b0c60682850362003c6988399151d29c617c81e1182123963d4833b067a23644728241998a244445f824094bb3494498435388d233ba11bc2cb06a608da499c4af13252396165875d14521ffa46cc2cb14b922c62b08d25125d222618d878504160bd2431c33d067627fa42dc6ab116d0116022895c8ffb1ea419d833d0f0e1e0c2c48d2106360fcc50a45bf923e246443984ed09d60314179841d192221221e4c4691a6d024e1e484ea808b251c2df804505960b2404987fd152224cc4d840938b7e0b2416580930ffb2eac4de40938b7e0b2416580450126216c3fe8d050b7d216e42d88611752247c48c892310e622fc49985630f4a26142b188a1067a09b422a884909d613b420e866d06aa03046a8847f0b1616241f7888890c314a4618485b86760cf413689a31362322c22a85631752247c48c8923109221cc45f84eb09da1e9420e866d06aa03043e687eb111a207c1ea812d07ce16322dfc9470b7e2622334c90910ba0bdc27387a88c170e0c59345bf808a024c2df8a7f124a2ea428d89868b7f16fc33488ff130e158c30587a490a734842c587f101d23252334c5bf04da0c644c3851b1752247c4278ac7052e23fc02e86691325207640e84ad106f0e0c410c461092920762b18d210b1227fc50987c307ce116c2754693820202f2334c75d0eb612d43188461095a19bc49b8d37138116fe13683190b7e2a444cb8529175224643ec82f50f4e1ea4562823d0ace34d22dfc5bf1aa626122dfc3190b7e265c4d1851b0ac61f5c5d4899b123e2b1c3ad87a50c4a18c436e8cdf133916fe19d833d04da0c642948d47175212bc48f89191362213c439856308aa2f8c14b87a509d621240b18067083a0d5450045358b5a18ac2f4443b821e22f2022c04513110dce136831917521e141fc843b0142039c07782f7052e213c42f40a18a6a1f2c45840458cd21394049804506e6252423185bf0f520b1c0508a9f12ad028616680a1125116fe3d4869304da0c642b385650b7e247c48c884f0fb20a5c17b82f50f4e00fc56145bf8aca159c2b0869306322ea43c285150a5a16042df875d12ae130452d848f07422ee22dfc26d1212213442e8be305ea1e9c10a8d2c86e70dcc2df82cb05921ea43fe80a1127d16fe2df869384da0c643494813896a1f022dfc4e504da0c642df891f1232213c3ec829705ee1ea401f8567018e2054402863b00e516fe2df87a887f7110c2c7437386e633fc1fd46939882247c48c884f0fb21a4a1fdc4e504da0fec338863b0f5119c66208aeb187118ee2b2856704da0c642df891f1232213c3ec829705ee0bd43d3805f158516fe2b2856706322ea43c2852d0876284c3f689ff11ca1e9c13683190dee08f437682f50d5a217c42788fe887709b442d43fb951a175a1b9c4e513460b2c1b9875d0eb612d4318893108d234dc4ce437384da0c644848aa3109a21745d48c4105ee1ea429685671179011602289468147130c05140458cd2024c0228373130a0b243fe43cb942619c44ff4373812619a468280448397194c59341c58fd60fec403800100e5028e04c82bf153a0a0c142848f06ae003a050c56119e101160e28045095a0cec19e84e504da0c640e5884f17c632f414b816300ba354461c80a300be261423184930a2a2ea44908919124623843ec88bf0796163464080a08397139442f891f06e62ea4428884b0b021f4c3d284e502d21bac050cb8913210116272804503960c64136884f052e017c61c8be302c623fc65e88370eae0cec19e85bf1242246449188e10fb222fc1e587a5014222f43f282f9107610ec3f840a18f4a0cec19e826d063214b4690858b0b1200c44ff80a1190220c442388d90c7634521e5c33b067a09b418c85650f461fd44ff87c7142634541e5869b0b7619ca2dfc31904da213c61c88ff197a0cec19e8ba90f0a14b43f287ed0fe223942b287a50fce1bac35641cb909e0c6413682970eae13942df8923117e072c29780e90b1615842eb87fd8982)) (q (ReplayFast.packedGroup 6 0x267c472899c96b726b447289aa953f18e44c9434f8592158413687a3132618e43ad8909121e213447a8a27197e2a7c6a78985103a01b4189829902c62d6c431834f1a8d2d6e2b48419130e1c7c29e877516b5353e262854d179611845dc898d13c60e24454898a971313445c44cd989be33626a3cd1b168535062688d3b8a72118c4f14a03898a280a696c7a906760cf413687a50dba26544c98c8f132218e45b586e50dd61d6c4c7898d10c61fd4484890f11ca1f7c41788cb109a1f4c4c58cbf02da1f5c18b8cb31a4e1a8400985e71a760722693c16d0d420a642f3805f1a793426322876e99ff14bc18e8786951f0a0c5474cfd863633ce353878499c3194c2e18aee99bf1a743c24cd38b72064c30748e58b921dcc35c864111ca1a0a65ac877142605ac6094caf808a257259fc64119692bae2c4810d0b212b0e22a847e957f0e0c046c461097e123a01ec03d0119229623185430925214e3b98580808b01144c441478292051a31dc33d06761fc444885310a6632cc353825b08821c922ebc16d1a9e34f211ec4e3118d05a63f68841063209b40b440e98d4a1c7a025c9ff0dc22b0a022c947114a012c02280e910a62a4418c87a90ace15942eb852917521e9c13689190fb20bd411e82f7123e213c01887eb13fe210440b8d5708b2346c06381631a55175e31d87a90ac22a442eb463b8c761ea2456caeb1751214e18c878104da0cf419d87bb130a14a45d4891f1246228442788bf103a24bc4568d2110c6355442985610ac629e44c348ad85ba12b43f3481d85922cfa2ebc5d7132d19c6575829688772afc6594169949610ec65740e9914a1e0402580450f7605a42b0856301d118ee13682c90ce2158c31d40e9930e118c2608cf11772290c49780e901360b2428a85451752021448f8495109e0d5c47f8a4b001e262c0b085c70ca229020b4c169125e136c16e87e78cba1dba0b4c7a904da0b243388319067a0cec0b489870a362ea448f89191246213c43988bf052e292c65e88ff00ba017c0b1881d131505a616481690f4a09b4164867115420c6413686451972263445686ab0df21aa4659416988c60c6413687670eca05a414b8a4b11fe01740b0898b0926151452085c10b860abe4c68c23131d05a63d286dd09ca0cec19e8851109629fc3e987d9124a1f9c0b4898f15a61de4157898c979f096c353872081d32f3c52140e3803609b407480e3053632be17c816303cd252e31f876e914b251c0258045129622944ca4a958c962b7a452c7af152a26444c289870ac61ea43d288a50dca24bc4c68c9f85ba2f3264cc87d07152f362718bcc973702642678b9a952b1dd44c8826d152a1ea43d385610dca26342348c958996280a54ac985192a15842b287a310c611a426584a50946026c1c4838d072a003c4c6813b050618bc68d87550b562a5264ac7a516d61b74372898f131a1724325861d0c3606bc1c78b9391b2003a4a5c94b17262652648c2c9153e32f45094b93808a2e4c0254c8b8b562952625c42708a12e4e3d789871322158c5b587a5131e1b743728773131a23dc157c5c90eca187415781af0eaa319456ac467001d252e4ca894b0f4e012c17486dd08c6150c3ba87a90ac213042848b350926123c1ff8359186201fc03b89df01b600d40078b9317c9252e025894b00892a3626b89e292970ce4625894b15aa26543d287af13220b743728a8d1319312e04f8ad50ac226542a184c114862ee45e7c09b0982118c5f5848f186202141ab8b350a1600943bc8bab885a0f9256acad50a86265256ac7a508c626543d7877513222dac372898f131a17243aa82850506003c1f0851118622faa096c12d0a11012e022804b0f021ee254ec6b10bf923ae2948d1f154a2ea2472c8c30bfd236623882850ea9230602e8bce903f10cc2be404b8096262234bc2830b1f17443aa4519850628b222fc4ed07d613ca025c04b1325104e1ea84f28097011402587b887cf272411bc5c111c9012e0258946825b048c288404b808a23ac022823700962eac1f382cb0f4a1b74136892f025a11842618099153a10cc3de8d37131a18c4377875b131e24243b986b31182262c0b685ad12c104b617484630eea150c09684ad091e124c1ba807f00ee15e40078c6f050614443aa85d117c904b63d482cb06760cf4662890912222b1c42688bf15aa117c20987eb103e04b42c783f10b15104e3d284130af6312a1f3c2cb0f520cec25a87c111b22424488884d112e22fc54f88eb0d2e261c6458863142614642c483e709d613bc17680c302c62f8a645c41315a615f40938a6313191a5e23187a9096a1f041658909109a2a7c46588d906760cf43d2857b0af2312c2a1877508c612fc4f1869698971dd436e8ad30dea312c4c6898f0b921acc3aa868118ef0a1414183e1001d312e4e989cd0b921d541428283001e0e6401c8c378362188a5d5c04b046e24cc3d4809f0672118425f8bb9094a0e441c6809d0136003c14182e700722a3e0d582bc91d71c5c3de4697806223ac5d58a8f138a05b467986970df92a3e1658a8f13161e7c18987d6975718dc5d589c4986303dc0278084975718c431b8625151e262c65a898c95ab1ea419d833d04da0c5c1498853052d012e4c985630ac208dc2398ad512b2012c4d94ad595aa0b3425a875d1212158c11b8987059a) (ReplayFast.packedGroup 6 0x1dcc35985c90f39067618982cb04da0a640b6812f134a26744cf88e5133504be09787b3199504461898149022205240718909109a0c4c165826d053205b40b4c1690f661e8464286c3135105a64d98d3b1391044602e8110829326944cb87b30ade342a0a0c19d04be071a097c9d1153e2722088c0e31ab2124c4d980f38e9603963d9879a81c7153429c89b2818700b44a340c1896601b43e080a794520a5a047c13f040e079a031c633129d012e0a08172805b0d3c65784e700c6264404784dd005a0b1c18c826d1a561e9c562804b02da18d434f8785123e2464466884f0fb2179c14d82f505ee05242d88111007e2802025ccb90edd00b6053831904da00b402580a70186212c06040c39752147c39240c1814e2ea42998cfd121a14c43e588b506321e14346851f005a09b42bf8a4b052e058423b856d02220bdc42f88490b561e9c4c58cb90bfd00b6016802f0ad234e2053c31904da15fc56280a70097247c48c884f0fb2292c65e82f505ee34ac3d381630222012a053c8bd06e5023e26e808e812701b4053408f80c61e8c4c8857f011e0394061891f1242233442788f5012605b431a869f19b633645e781c314261064449844081270c64061891f109e24643ec892111ea248c072833b0eae15fc09786a50d4e1a4404981690ad2218c659883d00de038c06080f282d303941648561125e0d4c4c340938ac2145428f8092825f228416487a306760cf40e184190c761fc444888a70482115422083ef097611fa061c3190f0a1a7c06140e58f460cec3ab831904da15fc48680c3123e248448c884f11ea1f6440e87ff14960a5c65e816300ce039409781bf0d4a1a44659856902d104be450833b067a10643f88369114e12ea072c26d0632213c14b8067197a1ffc28f853102d232dc3f040c38ac20c645d487850a2a147c34880939316263c4c387790b8611a43aa8c770a11023e031808f059215844998984811f018c3d1833b067a26442b08757063209b42bf89850126247c4278a4b052e01746ac89870ad2218c3f887eb1036229c4058933192230e4352812f0186203402f808f096e02a2061c1c1037a305a049c9850ac20c642bf8ba90f0a33f428a86a5012603845f58a43009a33c40424093814215a4659406389ba1ea44c8843b00c61e94375826d0632247c42788cd06760cf44ff80e502da18d434f85d70bcd018e3d286eb0dca2dac04982c906760cf418c80c30d3e247c466863502da179c2d887410bd6213c136829b123221cc3ec89ff00c6200c44285bf168e0fd42094063919a18d40b685e70b6217ac427826d053627fc43b8d3d00c6071400f836e8e3316dc424443b86321e1434f80e581262b74061c2c719da1dba049c33b067a0c64136843b123e246442787d910e6292c14b8cbd0f4a2dac0b186eb13fe20f40f382f901ca00fc5098d150f86148c061809288770c643c286910d4a2ea467e843b06760cf4136829301ce214442587d30fb20be43d286eb0e3a1c6448081e7124b00c4420490182c6050c0e344e7869e139c49248bd8ad615a45d48cfd0a4614945098d5a8e4b0c6413687d905ee34ac56281111a69070e38f81c30e4919a634f871e89cf26444c9831904da0b2c48089091546213442e8ba90f0a33f414a8d2b05261a94348816309ce0bdc33481111179139e149826d06321f940b4883b09ce352a492c34f1a0a264449289930f521e943758cbd063224044848aa317521e1414986a51965249e29185251965249618c826d05d2212c53f87d9124a244c3d487a516d62ea43c28cfd12021b7437589d50d1a1a9449385c3196614940738a7113612d1e06280c100e50d3e1a7894691831ec42a684990b520ecc3b4434f869e32bc656899509ba26443d8856104da0ba46ae8cab1182212c4c38ccd131632fc4c28455168e209265fc7b10a9a32fc5218d4f015a168a6a7c7b10a9a32fc52185a3009a03f40424cab859232aa460c9870ad215ac66688c1130a11544c586351a9e356a460c26d1316230465f4ccd8f6233326aec53d0eea168c3cb879b01fe08ac1994d5b93fe218c55d4d5988c614e42494d578c6a2ed26aac6ef0f4d32b61a78caf132a13744c887b10f4a1b946564bb582da2ed26a9c7a516d61b944e5434f869e251a6a8c5770aea00e26a7c16d04da32f43ff82991426019c66c8d3d1047233c4114d4791ea1c7a696c09b010934ae19d8aba95631b345584cbf8a9a16062308492869f16046578995069e264c68289910c72240448488cb109a32fc3d487a516d61b7437286eb131e2634472898b0fae0c4c18b8ccb196633644c24d0b8a7a342a3f7c45504da019c06287ee988f1dcc6234b5b8a9a2d6a0e4c1cd039208cc12f4d278882008444a4cdb84da0c5c6954cd986da1a842f54b898d1e17925adc79b0e96124a54fc3830b82190466d4581995e34b43db834f93220d3c2c085610f4e1b944978cd9131916062b083390f46264c49782cb0c721d6c26f890f144e33bc04c8753058a12a40c88389072a184c4c6434f93220b241a78a9f0b021d6c4c945818592158413689091196213456287a70dba1b8437286ed0b0215ac5ad898b13fe349c6484b5b931e23944c64581859209b41748581130e2e244c2806d053205b44c54581859209b41748b5b0a7a1dd45c48d47103a0c4c2c0898e9a8f)))) (q (q (q (ReplayFast.packedGroup 6 0x13745bf4a4b962a120a456c8ad149523063bd85c90e1623023f5c54d0fd51d8631b876098971ef43cc4c438b92329a61dc4610ea930e63d88822982f14943c34c098ad61ea25f5c09d057d2f3e0c882bd176b0ce46aa4a578e12295a176c64d05d92ece28484370d01042e085810d0f512e96123826696b702642648ad0968f09440d94b2d84e22262589c65b0c090a560a2813d05292bb62c8841708852b3619482aa955b147c3c34a9f88aa147c2404a7f89862082538c1fb06212996413817294c3107c3064a478eee1e7a514c64d0edd285e3e183149423093c1884a0b8dc228ea4cbc419088117ae35485eb12670fd43c1488f849608023eac31f19e51d1e07584430b211786447874711321f5453f890909060a642f0875e9227118c24b490d8ac61ea42768339017e0c2a485c5310f05219e1a583d28c6b1f2c43383228baf18d42eb4905904a241a480c64f15c123b619e8c3a918b1d4c46248e58dd62ab217fc2ff03fd234618c8c50919b242c3ae48c589921292460c1fb0d05176e55185db0f0522f623e82988bb729dc44c85db08fd22d6221812b0b21229e31b816d10bf2dcc3ad48518252048c18648498b6216cc3df4837920a0a5a411c4dd0ed102f605e80b9023204da40ec3c118960f1240dc64b0c3920361b6836b1419202e4128918900710bc28847eb897a16023f0c16f17651f6635e86bb00511f5e04082a68f8b0cbc19880288f3b1e643cb832f0662291a3c7c7990f2e17fc0838b128f1b30242a1879b0f2e0cac196840d00511c9606885108e3b0c2c10e83108dfb1c7c532875a8deb045c2d0467796f20c3c1268c428c77060c2ff45d78b5e208c5da45bf888232d444944f38a9a1e5c3cd822b09e600a4204856d8b3e16a408e813489e703fc08188c089cf0fa41b744bb82ce282a25bc5c9192d11e618f845f8d561e12209c5b304de22621b9c69f0b5a189c37287a506e618345858ba511a623541fa88cb154623cc52287850e3e03c410980210832160c44a844086e71b943d383730f4a189c2d6869f082623cc47888cd154629142f287830f0a0fd40788213079110ee16b82bc88271b943d2841f0f4e0dcc08a86270b5a1a7c38f87f10f9a224444084130bca233c490878307e2160c2204413883e0f9e1a4838a8793284c18a43738dca189c34f823f046a2b8c468872086d3172c1a7c5cd001d0c5620f811513fd0bb60d482db03b5090602f8271052d07162da8a1083871d343a888c4837b18dc3ad419d86fe0232071c56915a502be057819d13260b2c071833b067a0ce449781bd0a3e2ea448f8ac70eb618c44c680991a6e30340e0c46d08d6003a0dec2cb130e35343ad8631079226320cec0af01c60c6413682c90182264a057ccaf098a02ba0b4c6ff0c3902be07183190672030c6578d05132626143eb898b02d224bc329819d070602bc28a854f17521b4c48f8605109e058452540af8706278c24c8753016a02bc15f416986321f5c4c581bd130905064e08c231385038e0618caf01c604be26e87b51599038e65784c501c504462b487a481c7030c65780e3132604444ca82cb06261f5c4c587b304da0b2c18982e90d86050429e81070f1e261c1998455043a089c687898d0c621d6c484812f1132263c2d58d130d121a0c21883591659050636187b304da0b2c18980c10f2e1dd43b98141130d044616581110fae26544c587b304da0b2c06086c314be1e843cc81bf028311544c7892f025e24243ad8631131a0e5450b412f909a226414a85b502c2343c4c64111932a1c5c19d831502220b2c136816d0c6e1d6c484890f120e232c42687d30532019c23c87c5113220b442285b30b5a0502088c11113161ecc16586c30f321d2c0978909198a1d6c259863102d104be3d986c30f42145452f82ed062a0c5c44b81bf08aa15a4278812f131d06fe29e898682230b2c0888cc50eb612cc318898b0f661b0c3cc874b02d324bc69b898c82231ecc1768315062e242444b87a50222145429e89870293115427641118f361e843ba87730d8626a44e184550dea117c65940e39326030c65780e3130a158416581110fae05244e48d0d059609b4484884d052e017441b41498f661534227859e82230c4c2b089950f6615340b485a315da1e82071c0c3195e038c4c282cb0fae030c1368caf022205244ca41bd813e06f20a4c7b30a9a05243a5878d0926017408187a5052e1b7453f89130eb6189439c87370446113401441498f2e1b0c4c5411185961f5c08889950a9a0522088c2cb0fae06fc3ad86250c6204420dfc09f05961f5c1368909109a0a5c02e8169139206f600c819d889e29820b4c7b316b5038e165831301c62b1c3ad86250c6218dc4c2811190aa04420a4c7b30f361e843a586c3159e124c03f8936825f0f34659411182220f9c4e841118f6615343cd87a10e921b0c56f89c081c71e9446f88af05d60bb418a831706260b2c19d833d0e2e04443ad86310c6e038c4c2812f19661f3422f88ed0e8206f2097c6dd0dea04ba071c14901c605a2088c7a511be22bc17582ed062a0c5c19d833d0e2e09b44848907109a04440ce886319661f34476845f0e82117422d87c302c61fdc67281bd8dfa0f3433b83f909dd06763d286dd115e0bb418986f90dea107427984ef08a614540ce805d092626944ce899f0f66) (ReplayFast.packedGroup 6 0x39863cc87970aaa1f1272fc7770ea939760bb86009cb705d41524da18f361e5c36487c4924f24245518d2b1b42249c088c6eb0221249e19e8cfd124e1fc46b04da19a5624245518cfd0f522b142b587f113fe36846b041f983f200e272ac75302f20cbc15549058b6a241263ece55065e0cc463e4e558ea61d2c1558e5509122ac43cf47358e6a168a72cc30f0242037272bc341007139563a980830555394e196832b005139463cd8797065a2ac263ec74f00522ac463e4e4f8e961d3c51e8683143608ac20186da9a8f1ecc6a34e4d83e20c224a7ce4d129e18c44e04e4d8c5218dc4a84e4b842e18d2653c30f061204846534e498c8e1c141c986209c8f16b431485e496f70b645bd4e458ee61acc3434e438a8a15040144e418ea6119423382a91c7f05d40074905920a27c26c1c5af1b0538f616c8cd49c771f143cc8e3984520aaa71bc7790d0118ee0c1863b0c0210346b14e35844e041c19a4e33845608a41564e318a522f821dfc64b077e0eec27180189c5f281c3414d918582187c6c8861c9c5b03ec6ff4c4d82523132715c54b0a9e00a242fc63310bd38a63448681049e07fa713c5470a9238963e28c469a7334e43cb4e238706278c2fe8601122e103c710c2290051387e216835f07c53876326861c94b3193c52c4e1b82ee31ea610c6291782145c22a86e5184137fe08f8dfe9c3303f409a4e178252048454b4e1581a20c3a709c62912cd38461c884a29c1f198439f4e0d824a016a705ccaf12b5086610c82649c13131c2514e078dde25a259dc8730f521e942758243083a2cea702c40107c9380e4bc816d12893806011855e9bff015406d49a78b5a269a5eec5ad17b9269e306862b0c4e2552430c8611332147c4d34dfd884a0ff42284dfb966e144c28480fb0816157a6fcc09709492c460d282bc827304dc09c80fd162137de08183369beb0b6c1888155036537ce1e083c3080a0e1a6c8c125147d35d612980389ae3027425240af851602ba016c1b500590116145804487af173c1eb4c6d88c2364248ac66718d91f8634c87e08e1f0a1448a470d8e1a00dc3874869864221a2057c1b5015d030625980c081870a2c06143d787ae35d2453c2cb114d35be2d78d6e8147118405148b78c5622da643c74f190d216e315885a9a271c1c6894c798b9a31e26b5c7771ae1315e2e88d6a89cf1de462b42ff8696139a0a3c20b028d056e0ad82fe995b053c6564df18782109c1e24b25964a00e26f7c9570352273a6f6c1870c0537ae3888d049bd31ef43cd4c198eea30626f3c2d704613796004817d17e5378e02e84869bc30a1c3aa4ddf99fe32ca6eec27901320b541604ddb801202126ecc27917e62bf40048d6c9baf0b5c1524dd58efa1d52466c4af0a52233241bc319106d08f616e823c958315845604dd381020b7c1544dd186321e120e1c35f0385373e0a781889b9b0ca43cf4a5594aa0ef26e5c4d9092537260fe8682986b29dc4658c349b8f068415e4dc5896a2d926e1c009029a2fca61acc3508fd04f62d9813d0bcd362e31985af1b15370637d87a7047e36ca6dfc43d0dd61bf222fc31b08bd36f646585e49b77002c0424db98c96186a6dbc36d177d36d616b8a749b6716b43074db1831e057a6d7c279087536b63bb8bd09b5711a45e84da98d2a16bc5a985e7062605841524da7829a06226d2c6a30fc9368e35987969b4314942918a129b3f14cc3c3448586ce12126cec2e31799328615f8ca10585366e19c8a8a9b3311bc3aa420f8d4e1e1410787209b2f11c406c877d0a1936560be82aa9b271a7c31987ce9b231d4c23680870555108e20b84230e3d363e1f0850893df190c4f7435b86b61d526c6c7750f3d362e3478b2095fb0aa40268bf281830b34060806d15f9073e16281cf057d36263ac8a2b0bd1361e04d82c49b0b03641874d838d2a179a6c0c6a90f052cf634f8b3c9aff147c3c14d7d90aa1cea6bdc0d90a2122561b385fc87f70084509889513fe042c1fd4d798102124a6bbc031106206626bac6bb06f61a0421a83649a17190c6854d738cbe0b6c3b54d71865209ec1844d6f8d1e19ca6b6c2c1168e0afa6b5c77b03fa1a226b1c2a9054a040c6b14d6984f60a946b3c325064e00a26b2c27d0b8e0aa415285ff0c02040c2068d63845600a255dc235157535863c187870d4a0c743f24d5f85c20b8c00c4d5d80320efa6a7c4611a9d356e2e386029a9f13042474d4d881e041c014414b88b6052a6a5c27b0fad30862b18b8f095e24244888bc1177e225c45f836d02921ea46908589021e090c6104d479a761ddc2a98551159e34f619587989a771ddc3cd8797065a2b3a69cc773140e0cc43cd4d358f361e843a5874d092e17ec1554d15889e13442cf4d138c9234360d3861c90d30c6418f833f10d21f92685c6490db5341630e861b071e33ce0d7800e99b7008447386ac99b327b45158a1e999b01ec04180dc9007118c4018b349997040c04240538552014c5f94cc5820e03ec1864cbf9a8e243a65ec9050eb132e61ff83e285ff087417f4cb781f2036a65ac7b30f2d32b610d81fe994f03ec06e4c97854e0aac170818889770db41b584ba992308fc50b4c858b5a32446428c97194d321652288b71909329e67289ff038e08445094c97832a34bc3074c9182d632160b28a0c98ef059c1378298962b)) (q (ReplayFast.packedGroup 6 0x193c7b187a50ac23bb27c9c3b519e53e3e0bf82a49eef0dcc4c84edf93420dcc4ce4ed18ac2319e6a98ede967b26d476889ba8c2f0ccc56083670c4a0ed41d0861718ce33cc28a8f691eee32bc78e897912fa25fc2d78b3c9eef19947898f6d894e3d9e04d800e9e2709f476a4cf39ece3b0c7c1849298cf185c1d083b50cca3b9c2bd85790ac213e401c84931f32215463c48d788622f9230bc66516520e1c59b802511ae14440968dff17ae185a46bc66511ae186436e838716522aac3a68025166e142c6ff82c491af1d2433283a10c460ed467987018136129a199cf6d0e023dac19987790e9e118c6d18b3718cd0cce7b683a1076a1de43808f6b1b461e7c3968f1306fe22943e281030666235c7cc4f139ed63dda380cf6d0ef20d9c3128f930e9e1d4c231847116520e1c59b80270c8e198471b868918ce38a4380814f03f23c4c2b98f6e9e273c4c0128eff1e793c4e657898112f22514789895b12f60b2c7c74f9b86320be27ccc4a71f2f01340074f958ba207e46084f778ef23dda7c0c0cb01aa3e040144eaf858a0af4757800e9f273db41d083b50ef23e465408f8a9f1f1d6c51585349f1b00a403c800e9f17129c3aa809b1f1317440074f878a123e0c2884f858ef214344ef804f1f03235c0074f6d88d23db27bdc2bd001e06ac01c4f6d9ef63dac7b683b507423dac7c087751d8622947c1c1231de13e067b587751eed3dd67ba85108c2f1d5430b82c49edb1dd47b64f739ee60b1c1568c8e9ef73ba456086250c8e15841b38f7f1ef6264a7bfc5790af61c3c7bec039151e003a7bdc2c71ee71d6c48488cb0f4a3b947b9898e9ef32ca47bbc387166e14440128f759bfe129a7b9c6ef122a27427b8c9bd127e12c44d14f6f876a0ecc2cf4f6d8a123d9c59b4e078a16168408b8e069ed7150c5944f698a722ca27b3c5091e2200d45f24f6593162f844c74f639ec61b9437089ca9ec7273437789d29ec30934123822c9ebf1df45e84f5d83ea1a227adc35d1b553d663aa8f5785123d56143800e9e5709ec7954f538bde36aa7a8c77d1dee07d4608868907be1c4a7a7c27b0ea93d3609280389e970a045e34f49943a0cac6a24f4789ee38dc21b87129e8b14fc0144f438ade157c79d8f4184fa09fc0074f3f8dba188a79ec2ab054a0b540434f3b820a041c1554f3985a62c7279bc15f001d3cd64b980c312bd3cce16a8b1c9e630494090800f050a016a797c31912b93a5612a8e949e5b1eec56c448b8742122c7764f2b9ace0aaa794c121001e11c42864f1188c63c442864f2786560cb41c080289e4b1df45118f150a113c8e01c842f1af71df42388d7a9d4726044ea89dd13b23a8c4b64ac195823ba2790c97b0dca25fa78fcc8f0eb53c764c180c312dd3c6e13c8afd05813c664c78f179aaa263278ac359001d3c4e701895a872f12f41cb4e0788c63c4c2854bb99c0e259a1cbc4a5177200e404d8397001d3c4e7788492968b2d142494f119de23c3e1da84929e1b275c37789d09e170b7c1534f0981b2003a783c4690a213c1665b879e9e0703e46ff4ef1809e3bc2780c46f08e2003a5c4c9c913ae2e244ed4abd957a1e1277fc025004e0cd2779c7491de53bee55e8efb13913bf60fb815e9df7275c34789da9df31edc2cf4ef784aa09343414ef592ae2604016896c8a17142c3a5850e9de71d340af4eef9dde32bc4bc897b06e625fa778c0f701b53bbe6578982960309b45804eed88d2128a525ca4b0eb13bae2da860e9dd311a4773c3b50742128a766cecd13353b964e186ef13813b8e4ea8c23139d396e1708e5a9dc30b841524edf939a308c4e94be797ce270c2da89c09dbb275c76dcc2313a13b662e38dab8efa36aa76bc9d312aa27144ec896b0b5e229a76ac5cd0ea93b4e3de87969da30dcc4db4ecf8342057a766c52913693b2e2d78d889d931e0c4c2852913113b1e19680289d8b38642d04e159ace3852343c125023e0c42342c6870e921a1263ac77b18e9299e3148db314ce1d6a6c7c77908de363a511c47114451b7e34886df0b6a18b430686750fe6234a379c1950de6183a365c32f0d961e62566c27b15993b0e231880317ca1442760c7010e0600e275fc6550c753af613a88249d771d441544e9d8b82068c74e4eb988c23ade2618d789d6b130c75980810926102c5fd87c502fe0ab2759c08114fd3ac62e086430c3939d61ca8e749d5f02441734ead8b8219047114eab82460a041888c4d043a0802754c285007206c46c34ea781ae00e2752c31104960b12751c3191865384625f8e109d4306941624e9f834a0b0a543c64f150d27be2e089ee9d3b190c30f496192c2242274dc3990c453a66531809b06d13a5e5e584bf0852318a74ac2470e7928de21b8129146d3a4e04d846d09553a46385870900713a3e382870700713a3641387e89d170f847144e8984f20b4c6074e8781fe04d2742c27905a639b2741c1b11087210c2554e818c72254273fc105010d39f600c83c284cf07740ed822104cd39ee13c82d3162139e65f980870046062273bc61d03622c9273ac64f0c4139ce0be82a89ce306146b186029cdf1c0c130873a83ff1a1c340815d03fd39b60d482c08f8312cc3e04e6b8a1a142406883dd005139a616e82db0031399e2608bb8988b1dec1958c449ccb198c26b82db0edd398e16982791ac5) (ReplayFast.packedGroup 6 0x14347de83b50766235c06b80d103e20c2419582230e7a1ee42d0835302693efe0ac8fb4810b01e42348ac103de3bf46ea8fa71da20a1c3be85090a1a2cdc06883b500121d5424981591f6a02126eac07908d237547d34fbd8efa142428683ff01a200a26eac5ef1ba93e9e23480791e4a3e7e67c8f7d9af6003a77ec0790efa2b0477e84e711823df414381fd1f0b00e406b83109efb3bf403c85c91ef711a47b7c77d1ed7003c7b4c2890ea93cf63be8f2b9446003a78ac8551c6d3bf623480790efa3bf476180d9001e17346eac2871ba93bf6320846900f21df40f78387166e009c3278d7b025a14240c7800f0af2369e14385cd1b4e3bbe0d680389db71b844ed4d939f3e2682613c7f30ce917e60fe831083df01e43be8ac104f607bc2fc840b091a390c6b38c271e5517e61da85f893f7262c34a898e8bf32b0403c81ef08c6124c03d808304f61df41bf8d6700520c240f8800e83df01e43be8ac103de102c5948d6716f203642fc41ef876a07ba48ac529133d07be1d08079158207bc6bd827b122a191c0078c571b2611a4251857913f5364e2e6877d006a00cc06b8711062205543114cf3895e14a46c949fb84f61df42e6803903ee0c442818754922b33cc03c877d1b9a2b040f78d7b04f60d9c312800f18ae11a4284812d0ac215e401c81f706120c4c0a0898f1db627ec48a4ec581ae15cc2854da79dfa00e2679c079158207bc6bd85f897af315c00747639c6e3ba438945f98bf209ec3be83811ace2de40688f3c83df09ec3be83ff166e359c2fc830916f23cac06c89df03e23c5203ccac103de3f1403c87751ed61e5c3cf87630eca1ebc5eb8bf9070e118c679864b1efe3e125ebc1ef00f21dd47e28f6b0f2e1d8c3cf87c507fe2f5c2318f8711492f5e03c87751f8a3dac0f7879f06621f141ff832f0f2e1d9456086630c962f5c6d3407983de192c0f7865d00f12ce63a68bd680f307bc33180791f8a2ce47774d7986e625e259cc07903de0ed4796407983de192c03c450581862592056c1b1057901e60f7865d03de0ecc7d384d31ab23f147b48ac1015a01e407e85a90b421d942b885731ef902b67e281ef0cc635e41d98fa709a635647b48ac116723f0c7bd874d0a0a3b147b785a10eca02b415f4b399f8a07bc3318fa706fe0ecc2698d591ed2118c56087791f023cdc01c84d31f7a2ce454787511c0f3e5c6b64d7983de3e9c2698d5900f6118c7e28f691af20ecc7df8fc31ec63b145558e069f7f1de47dbcc69001d3e9e7e281ef0cba198c3258fc71dde3f1c0f78fc50c96198c32e83b5070e009459b83b316522b047bdcfbd1ef61d343bc82bf1bfe142c2b08fbf1f593dee5eb82bf1f4e37fc28585110ae211c47bd4da78876369c7db4fc783de3f143318ac1070e009c13c82d70876369c77f82a49f8b195c0f74fc388c63e1c7618be51f8300d47784ec597ca141401a84251d892e8e3bc8ee917662e8a7dfcc2313193ef63b282dd0ad92c7613c82d7163a1d540a988f89f3f276c29489ba9e433e7c4e84c8d85560a94171808697af1d4c288812d17ad07be31281ef0bde32341da8f210c82196c3298fbd1f7e3bd27dec53d0a863efc2348f35195e25dc4bd8b8f121e289c7de4fbf8a7a1dd43de879c9e4307bc32081ef0ca63c827decb390ef213e44be8fbb89463d0e1c48a6e9e4332340f783b50bf20e841c1865b1e863bb42b0856f1e413d0e1d083b508163d0c7764fa38f0e3cbe79789709e0711a47d14c8d83de32343ba87970f3e1dd41da83a10ca63c0c3de4fb981862572646c1ef0ca632327dbc27919aa37627dac2bd01620b127d9c6910e41323664681ef08d219047688ee69f6325f45a5897a9f5f25fc061896a9f5b25f406189689f5701540074fa9930625dc29489729f4f049c08f850a991b07bc3298c8c97671de41ef8bb29e4332bc79087a49f4b07e47884f9384f20b4c1524c8d83de0ed41d083b30cb63e4c6468fa1995e25c2646c77904f232327c9c7b70ade167a781c56f08d2143478184a89f033cdc3bc85731f0214327bac3b5074215bc7764f378ef20f7c2b885089e2330446ba8f36991b11a47c54c7985ea043c06341e785f20bdc11d81e68deb1d4c0d582c48b2f1d4c63d8f008a1f01b452541719d1a05c20f7c46903dd0cce01c8c79001d07be2878f6b0eea0ccc0f783b507661e5c3de85730dea2a5a053c0a70eb507be2878f6b0eea0ccc5608f931f423dd43cf87971e22165c2b085711ab23e1c08183dd005208740f7866510aa3e547178f97191907be2878f6b0eea3dd47c98fa11e221e5c2cb8d591f0e0f742b881ef00713e8e2b785089f43143c7b5877506663b4a7c9c50f1ed61dd47c98f758a1e3dac3ba8387166e0e8401283b51ee9143e234850e81b715cc06d4f9f8a5226da7bcc1a504ad3b7e4cd8edf13493ba6340824f0d1107be2e4870b1f2a30440f78f8d0925143e774857b0a1d32363a881ce8a1f143c774857900720ed41d08f7906fe15843bc8f9f0926390c27b885519193e7e2bc80391f3e3e842b081ef10aa30427cfc02900f23e7a7d0c5d11f313e7e00782830ef23e2a7bcc7791ef1067e0cf815e9f0300cc3898f809f0b1de428483df09263c447c28f9d80661c4a06ac0d5001d185e34f8dd08a1f11a430b40db8a1e168408b80da8c2f0ccc30b83b50742))) (q (q (ReplayFast.packedGroup 6 0x3e1c7cb83d9039e228c70b8ada98df194c1578f491ec626343128c6f0ac2243c5138c8a9e93196c32981571e553cd61418c189e573ee44b84d458f3e351429e87bc93d714cc29887e491e7144c07d87d887a70f4c4c946df89b223ca1e9c65b07a61b7c329862513d631ba6b1c091001d282613c8603055217142e38e0693d727ac4878a270c4a3d8c5118c670ac2282464589d09413319c2b0833d06763d8c4878a270c4a264450486911916272a504c9091546243c47a87830e3e108c1f88583132f28244cb4c8b9dfa322c66143d38cb6055c4c186df0ca618944a283d318df1d6c1638c6e87a725ec4bf86e50c4a1394484890f15461fcc51387a70f4a0f4c4f5c5c31df90f4e4bd86e51f6225f40ca85b50d2229bc5d78673062a21a41a883eb110a0f4a2fbc5f70d76358a479c46313d521a6211841f11e6235453746df82ae194c36f85c30cb63c744348f2b195d21a6312865b1f5e17d44bd86e50f4a15844344d4189562f7e1d584a490d325144ad82cb0eb6242455185c308d21d541418285001e363c3b1851517bd1b7e0ab86530cb604367b186251f5e3c747d6869110d2030c65789671286350479a84c50ade2d6c776810d12560e2425986df0f4e0bac6284f2b88d213142b78eed0eaa3c961c68a8090d33eb47d786911ec625ec4a2895b0b6a0b2c4f886fd0f4a242448787a71546289c08a8c33175e1bcc1f888689dfb11a45e9411388c6020c79240a9822602a2757c31904da0bd2086c2cb059e24aa054c10d015131be13c846917a617142e385f11c0e3aea2fac5f500f1055e0ab85ed1b552f5e4848aa30f0a2652511cf630f4d223e2b08d528f57390c59a41ef81a20cda0abc0791dfa055c2e186031e8a1eac4478f2b03de2874429832d00520f746bd8bd683df170c1138f5103de214a447c5c30caa1cb44618c108f573d243cb4507865628720abc65b1b56194c77e80790a0e3b4c50e832b1ec62d043a88c6f02ad141e2e385c50ea23d8c29e8dcd0f3e0cb419580290892104451185610a0e1eac19c888e9447288c0ab4e578686395a447c311111e3aba753c2870622095c7534d85851236127a2cdcd030a2872795c46f0ec53bf677e8e378b8636aa3b1c3e106ca38dc21a87629e4b390c24b4f23871a0d9278acb5b125d3c46237850d0a1203441ed80289e0b14541e385089dfb194c7268dab0e9e1d440ab8ed11dc70364511871d0616144c7218dd5020e10042af4e4d9ec62d02700c7530621375629d8f449a0714e42474cdf863e337a661ce9302ad32de38e8e428fef1bec306416382c609bc0c987f698df03641854ac1804e38024fccb79061e09341004501844e0cda0abc5c50b8e003a042c46f0072035c2894079810a102c0ab8501070e11bc03c8ee68a033d4c1bb8fc489171df43a984ff0e390ed66b3827b191907be3be8f5d0a0207ba0abc0790916021203cc15700f21cd41da835d06ae3b442b089158f4a1b7461b47b7849e092c311473d8ac20aba1dac157076913d6553875882af01e404284f9164627e203cc085158201e420584f909ea1cf41c38f5702ad1cf627d84f91c8607be0f78ee30e3907be14381f106210216042846f03de3b9a39ac5790af600e22f7c4370e210ece48a89b883df02141ac835d028207bc1d985610c96319a0a0c77902810ece32e81ef810a11bc0f78ee686031cd42d041ef810a0d64237800b060207bc3ba8511025a3c120f7c08506ce18941d987790bde0ddc2b783750ac207ba2f7c3b30ef20ed62b08647055d0ece042835908de1444180800b18de03d41ae81410ac20d9c31283770bde1edc1da83b306ea16a40f7ccc31df607bc39e8bb3895e262239ec1ef0eb22424465898f18d6262a2f7c08506020d641ae814106ee11bc288800b18de008c0968cb71f0e158400683670c4a191c33081891ee6264a180cf5b010907be68189d4828311bc0968bb31dd200e2042c46900f21df40f78ac1010a050451185091e4a28bc1808b37076a124c5e88fbf19950c062f78bd082af17bc3aa414180f21df423480850e7a33e428883011f3e3b542b0814118cd021639e808508d201e43be8ac102ae3c947de82871c99055e3be8cf9025a158432e8f9f050e055c18481f702ba00e421984370c46319a46bcc2312a51cf623480790efa1cf446b8a230a1214347358a2f01ae089c1ef800f0ba23e9246bcac100f23bf47be8ac100f23bf4234877d17b23daa39ec0790efa2b0460f8f2b158201e43be8c1f1efa1df42838ee30615050632e8085810a11a403c8ac102823bf446b8dd50e793bf63be8c570a0e17e26eacf7d17b31d443be850717b1235e04280790efa2b0446b8c1f850e307a46bc0790efa2b0446b87511e120c2a46bc8d707420ed40a0808508d2158478a8b371f32124a39ecdd507fe1df46ea85070bf23b8c18881f503f600a4081800f0e7a3c8a771c289001d235e32988d69bab1df4288830386061a2246bc5ef0282021477e846900f22b045d9877d0ec6141c7b785f9850e17e239ec12700b50506042846900f21df45608a230a12143473583df03ea05047aa8308828307d406b877d144628bc1138f891e21021604286610e7a3bf46ea81ef0c4a15841b38ee31e3e24244658be70f4a05045dc85e902da254437789528e7b021403c8fa7050e11a43be8ac10a12) (ReplayFast.packedGroup 6 0x16b408b8f1f14562e1a089ce4308c6044c0418f0e839b13442d480fd1ab103d64c686250e2e0bec02380a900ca01e407a8117928e045c78f8c8f0f4a242448789110df21bec4658aa30fa622fc4c4895d132a05b462085eb08f20fec3f687e9096a211c3ef801319ad045e36f81170eb2262425a892e822f24244658aa315a61ea419c8995022e24cc42d89891bbe25c208bc27b1ace029207ac0791a05019617d8047015201944c640a98d6a0f74225837f0a821042032c2fb008e158423187790c4a019435b8e430f56277c05488cf121e2d12054c5ad170e244a032c9470c4a02a4032875a815318944878a271b9e24244658911117e2a8c03c82fb008e15840548717132a262442d89330aca159c4ff87f114262244620852f088625743c386df01d624bc25a85908153118c3bc84d10a722a0c68a83011e6e363c398872d01ea045c03c81351f2a124403bc077001d011e4c68047021a0bec054898b0d6601e411a87170c4a3dcc1088949129a2e3c25789091222232c45f894d0b5a1de43d28ad30df6073428a85270a5605941fd8caf04062514014832d0f3d08467b986b300f21894108429d882a1832108c985046a1e9437d8989171e242448888cb109a22fc10842358d660f7422585470821084656985ad0d661de438b8989095e073428a85270a5605941fd88b702d6085c29a847d191e0a744ae41cd8b16162408587f11122110c1b683f30bc906e60528c451d8d05963e2879e81530434054898a814b1de405240a9928e2614054862502ca2e3c4c44165808e059416580a9132a242448888bf15462b1c49987fd1311059605480470c4a1d6c48487a50df2244445f8aa3158e26544c48933165a1ff2054c56f06a60bea052c30b061203440dc404785f63cd4054898d128e189403280470eb5019616788b0808f2614312890f144e373c2d689091196244440787d314ee3dcc032801b003e22dc0b582110a6a07341b589890aca159c2578c850fe211643ed801300c212042c28899008e0292032c6251ee60192054cf350ac20bec38b8625015225444ce89d11e92242448789110c2229dc55187d3117e26dc7908b5f0aca159c25787870d521aac1e58165046a0b3c6928938846b34bc3d38235047e071a0b2c1650bc6121c5df80ed16b10f2e3f88747142902a679a82fb0e2e1894054894912b218444a685650ace2e3c25785291212243c4888aa31266289c45f8b5f1b821aac4ff87f10796284c44888b48c2315841a9c44f098a2b4404e8ec10c221adc3988d448153158431280a906a61d6c1678f55171e29721a9c0a91e6a158438b862506a60b3c52e8f5b1a4a25027adc90f144e373c48488cb10b63d6a52ec56114b93d6e4848933122222fc55185611eaa0f2e2b28567095e14a43f883cb0f0e1d1e44887469eab349449a43538e2e265448488cb10b624cc312890f144e373c48888bf154615847aa89990aca159c4ff87f11426224429784430f0e03ac2c884ad096a0d4c4984f559212232c42d862500cb01944c4461188d23bb42528391071a026c7ca800e80cb243c5138dcf0b5a242453b85650ace01947ad87f48153189405486110eb502a679a80a905f5373e0ca86fb1b652b161fc85e481532614312890f144e37042bf84e51b9e1e9c56286dd117202a4308c2cf1e2902a631280a8837307d401440a982122444407890f144e242446585ad0ac213145ad8eed15a224bc1c48391071a026c2598611001e02a47ca81b90d1a179a499caa311961aa44998e46965b16b448488cb1ea6216c4878a27154605b46cf85e914261f943f4836b10fa3d5467a8b2d0f8d373e2d6890f144e37043d18dce97bf003c04d8bdf1d253df63bc8a1d1cd53dce3bc853d0f66368a77ec7791df93dbe1ee84109b3f0c846cf4f5b90fe3d526e7c1150c1a107c45c4d818a5a3602681c46309a2340a5c3c62506ce2e1c03c4bff8436373a3fec4af16be14a45ff87fd1c961e1a17dc2fb131d3a9e3be8ea680cb159c0324f55800a064c1c586109ea70db435485e485f70bec4c64f5180f202327a4c5610eb21d6c25682cf06a624e2645c41b10cd0bee08686251e6a0bec4a3486f9b521d4c3a68c8a85f71bbc5f38f49059e24bc3d2856110de0bec3ac486f9212243c513886f169536a64658aa31b513d26377875b14ce1e94484890f144e21be5378d550dde045420f87f3032a00c43fa886f10fe0cfc6168f49113130b620f8c2c9e9309d41788ce506a228d279ac10d13153c16001838a9ce3045c731c0f50269385e22784c50b3d21de43b836e9a8b37542cf4c8b8fe62a8c5f08f0514710436086899298df026c1c6800e87a727345a589d282af009c738410d82ae0434329865b07a52f5e7318eff1f250f4e2fa86250efa1dd43bc899117ae1b7c4b88947132a26344c7892f0d2216d416783d30eb52f5e3be87750ef226444b88947132a26344c789850d2216d41e9875b171e0b3c78a898887a73d8c4848bd70fe619d41758a22821b196c0ab87750efa1de4329810c855301ec48941cf8552322a0abc65b0bea0f4c0e786b90b86180c329815718dd322e0c28a1d10a531be35c85c31a8a089c1548f35030d0aa611386b90b8605f43e283dd1c51073e4c9815707a617d47a4827918de0b4c0c182a91f260cc43e28ab10a8e180c3a785c50b8e)) (q (ReplayFast.packedGroup 6 0x8e43468775140e03844ae82b1014e0e9c5b2875b095a0b1c234818d011a0dd41d08ee71efe129c15c8f8a874f1b94484890f0482232c47a8a27148a1c8438f8ae302de08cc64085670f49029e1588047021a19945a28a83012201944ae85ad0c4a08e449e89bb102624244658b87011a1dd40538a1b1bd10ac60238b4515060244032868d140e03844ae86250afe0ac443b82418dca242448788cb11ea289c5228e470e3e22a40b783ef04810ac62bf85ad0f021894272893d059a1d6c48488cb14ee2e1c5228e471a0605bc4d084b306da12ec01085371a91090620a8d2684731a340da84e50a2a150c50e853d0d8203044b38939133a1f04484891114ee213440783a681830ee47b1896b12c625a4158895f0eb2242448788cb0fe630d447a8a2716aa35bc39088a918ce355447288671576221418a406581222a0c5a28775021a011c31284e500f201945f38f63047203044e689671272272c166868f0eb6336437e885f0f4a242430683ef082e059c3f984531ade2264433834b04e2221a060cf630eea090414a89910182244c618888f16690eae5b2818d831a0eac49840c18f7a3324060429592d625a415883170eb2118c30642419ec61dd468183171b1a0c4c060c877132224244878a77109a289c4548ae3125e0b3414a8241130a03041b58d531922288a43bc75b059a24ba18bc96b12d2257c495868f09662c843ac81611212243c30687f3144e1d3c3a9846f08e228ec571800f03c228ca11cc04700ca04345f3809115062d143ba86650c4a14542a185470a7a26347b181b51166029c18b8239133224c44cf8973059a1a3c1368cd9120a29ac37e8dbf069a218c1f78876862f258c4af8b8f1212243c51388a9062e2b8a459ce53189508e611c87c107572e3c49a42399212243c4658a77109a1fcc51388a915c60eac49a893b095e1a3c50f8a3b184635546a4813d06d608e450b43b9932222cc1dc890891672d94354c18d125d0ee6426890f144e22a4497898507570b340368b4318ee346c6a9887d1859063625a84b313310196312810d008e19940da8b4501220634541896712720b343ad890914ee2134488880f00ca0e9e49c82cd0a2a150c50e853d133a080c4db88b300da2d0c63b84871a3633d41b687dd0fca005409580aa862f0eac3d240a792d624f44dd89a112fe204c16684b300da09b448485e10fb6029c53b845708b2059c0b783170f8e12ec3f48527090d06360238b45031a0244032c7751da601e42348065166e15bc2628f810a1a398c1d385a08757107c4b1895b0ace34ac3548bce8563258c25a892a83ab07d46c2418d808e18944c886e5031a12b41dc83ab0eb2243c5138ae303222aac5a2853d008e1ef4086807908d2019450e87750cca1e6452a8e931a820ac42c7800e831b011c4c886e5155606341d78eec831b0434023866500f211a40328625168a14f43de899111ba2ddc50e854717e6088c0ea82c7031a1d6a46ec46903422f7a306c9090fe635bc5b583c716c106362348909121e232c51388a911de0e2422884290945024602380911ec62b5c3d2409193262d14048860d11ba2d4434686bf140e1b0407f810304b206344c6425988c6372a0c6c10d008e199400b8a830c4a063412c8b65095a2dea12cc6e5002e189448788f5144e1c8457182d904b12d460238b5b0f7a02445a88b4494ab089c11181d491bb011c4c8460d81222d143ba804716b637a20c6c161031a00341c3898d0b5a237430648ef8c4a16b43728b8714a918362d686e5148a23244658a4911e21834477871e81232d1408680470cca189450e853d0d822ddc603821d0446283c16c801703aa26444c68191002e2b8c513890f03421d6400784ad012202ec387811b0271301e0238b450a7a1ef45f9c549188d2dde0238b450a7a1ef450e8549044e311a46ec4ad16410f2e06888dd07952cde2248f6e95072d1408680470cca2a0c5a280470f7a04343328b371ec611a45bb8aab180d2dde2a38a1d0f8a2d7e0bf8f92966f1dd47138d3895072d7c23484c50ade2a0c29e87751e062cdc5ad8c1b18320b4c7768b7706c6174c0a98bf2983711a4262856f150614f454b87751e0601941ee87c502ca1b0450389df019e38fc15548b3936e12d449c4537916614da5e7c7a7113208fc0a28d7696bf3dd46814b5983fa057a5a2c047021a2cb64c5898d1eee2652587c5d102bd0e9e1d38eec95a303f407f82a69507306c7a04a5d808601ca467ccf51d7a1efa45ac38915c922c6143830e90b7093418547fd84da20923efc1ed061119e60f086788fb7232c4268c9311311d1e00480868e672c3c48440478cc2011a398cb771ed113de3ba8a1d09ee13ec19581f51eba1d4418746df8522292a35bc97704da258a354c7cd110230b2308c2831b8d178e0d280388b230a44241458d88c6123a2c2c4790fc912463bc800d0b9e3a2a23ec0ff0b49110e082802888230ce418843fb85123b8c7068038879709ec70a802886a7234c5e78b4a860311a43bc80d905123b8c559831105f715ec0fd8038846b17441438c828423042c2c641cd85123b8a08bc07b1f6d044e1a18038808f011c4c940f59b6602a60c882bc80cb173c1f08f22808f04344c582fb008e01942a186b31ea1019617d804701521c5c03280f50d6e1cc43998c491c8607344c681130c4a) (q (ReplayFast.packedGroup 6 0x36427b8ab3061e0bec11c47258ba2173c007406580ca141a27bc7951ca60f746bd43059cbe1df423482870512003c1f08305140e1e443924305828213dc18246718ce21e1a65bc3df1e0214425d1c1831dc10f2e151830e83ab0ca41e581d5001d0f2e50e8a550d7e0f2a3b1c46f07c22e8c3b18ee91e8e37ea36bc0250dad0ed62ff8601081a0ed436bc0230dad32962e1827b02fa2d6264ec023030a2902649c6c515ed324613d8d671ad20a9c0c2807d005117b6645832904f61df416b85ed134e0a947a28ab101a213e2645c77d0b861ae47a2860300f217fa295c71d040104ae295812b0b15141e3be87970a0e1e62642c3e10109320e1f0868a88772b0421d4c8185020afc6fa82c498eb1ea43d283390dba08d2638c5cf1b31138e16e84e30fcd231e26e88c698df3ddc4c54a9d8b862a7262ac2d91d3d312e3bc853d0f621ae43cb4c458812114261ac4df089e3152616c06f0901307e351816f1489306e67e8d6087971de41e543fb8efa0fea279c7b109e517d600485f4980f15fc0224b7782522dda5f9c77d1e212f7e3be81cc96a30b7c5a8414187c205025e7c7731a712e1e1428d868d971ecc36585511b410f2e1e5802887f703641fd40db9d8a036a279c4d309e517d614285f4821b189c08649f984f627e21cbc461072d2e060fe8e4e96ef00cc7554b71804e38ea33bc6291b8113e613d8676805b0a2c01641978b72065a14ac4f90529073e3bc81ce810b1df40424b67891a3f0a5b0c1291e512d6e1c88e968de716d43794b578ef639aa5a8c4611d6920de13688368f1b1dd43c64b45836234c20eac77b03a905062e7814096871dec7ae41638b72058a59ec26d1f352cde13e8e5a966b1dcc6d14b218b9a2dc2575c4611c212b5e314875e958b171c70d4aab8ee638ba54dc5d118e9160e2e385828b1b150c2c643e987d2322a541c77d1b0929d63bd8c1e8bf31dec2fc45978e9e165a52ac7771b99219e1f4886694670d6465c488784563532374c6b91939065e37481970c1d1e4e01f81e68a0b1e4c62787c482af100c36a4057910e015a0a8c4cb094a31bc251405780ae05443d88fa102ae0b6c53a415182ae2a6a02bc15700ae131c3b782d702ae015c263876f0ed21ed416d8f2a80af295416b815709961da43dd84690996128c1c6850502ae015c519899480af11a425287790b861ac43aa85ff00ae05440074a3394aa139453c82db1c1601144b98977146612c44974a5584621412519c98d131214a47d189211232248c47088bf1a420abc4c785670b6a1bbc4ae89710f4e1ff419d845713fe285e4428d1b03c62d3a504c1831f25269e0be8d6492ff0ec439f49139dd232b434448778b8a17f2282c98d10ee131c48981570a0924ae16b876a8a0b14143b7491390ee1ed40ab88228a0b0b5c16d850491df2cf44df40f7809e03dc043487782ae132c3b782d710ed221e0ab8db490ef25c416d8cae8c1b103c203873e8beb026c6b645ed8cb217d43ba82d70bda11c4237800f04f205f46f28e73141201f45584157802a055c3ba84691a82132c04d860d09460d7c216800f050630642e883e5004a151c6ff8a9680a308a47198051054917b632c82d70bda2f4a028c051010d055e4c680150cae0054331887702ae14167d78f1d110e0dcc28246db8dca276a2f8c0351f3910ee20786da82af10ec00a82d704f223bc2fa86590bda055c7218d4e8bdb17c42f68a0891df005421d887711de1b4403c88f309ae3cb2479c4630a72134c24748ef88c61de433188128877005432b843a916709f46f247e382fa003a21dc0150cc610ec4e485ad10ee276c3728469002a189445984cb1df6128c1c489a711a6232c2f3816105ae1f8a21dc43b131523767cb88f8887700543318877116610ec00a48b388d200543bc88128877189421d488f82c22d5a443cd7912fd10ee16b83730876274a43bc65d002921be2708ca490570534007481385ae31a413c8b1d0eaa35b42e78f9688771bbc13c886f11a62d2c6aa8191067210ea3f1ca791bb119fe377899e8c1b142471685128b071b3c0bd86028a6f061430144fb930a25745c0892e897710c41f2449183063ce220ac3f515890ee602a8b670a26100428643b387c2363c4798490875716d463843a78236049405d436f93161e0c34f89908123024412e41cd88e2073218bc4010a250ac616588fe852b13ec65b42598766275a120cf651d9a0ecc4c28e31131108e63a780d90cfe3612119c07f04b1043651388f50dd236cc119872081831ba438d8aeb13fd02ae2a184630eea1e6c3cb83290f8a103420180a79f0e244a00ac0151e690246445884680cb281c2a48775008f286c3cd401593262634312810d008e19945a28a830122019411c868d0eea06d427280a71ec60a541588991018211cc231801516ca12b4034c493031a163200ac909121e24441d382410c1a232c513880f003a24ec72388a9059a04ac03484b5069202ac1b780150fc621ea060c3ab1ec606d448783a7048223d438f80c10a56160c66042b18c4a011c0868b451506024433280650472029c7b182950d1a06d42bf899110ee0906484890f0482232c47a8a27003a2914390871f11522b8c0b38233082a1104448882b03310a562d68775062e0a542688d591a0606366188ec2814f189408680470cca2d14541809100ca) (ReplayFast.packedGroup 6 0x15c06d81ef835e30020e9c77d1e022f4206dc08500ae036c3da86451045036e02b864b046a0a1c0f7877d00ae036c0e98da70066035c388830f02aa18720e9c287029a053c30e83010611036e02b8085046a07bc18184dd0ede0024270877d048a074c6b38327053e357c29d84491b4e036c5f283c483a700240e987631b4e00cc6f541d3850e068c70e8711049231ec18081d317e5091604284dd001a00242708057076a0c142ff85fd02f614041ce8dd501fe168211ac0570c9607bc02b8f0106060c5c68c41ef80ae192c02b808509c207bc11a82451b3607f4143877d09c208d421d80d7061e046c51e861b0c3a2e0427e814d164e13741dfc39d0b4108d63f38234848b1c1c0f7c0570c96021427080571e0207bc5b682450efa10ec5ef8597001e1af41f080390e16240a122cf010efa141c7b540858efa015c1228b97010a1d3c2e685c906d203646cb83170a262b0401b83d9077d0c5e3be80d9062e365a1dfc55f0402041c5414245848a1df4042874f00ae17342e5800f01b2144c21684311bfa17046cb8b290c9618840d483be810b0914042833900ae192c02b8037006a2a2c5924707850e1df476a805689cf07c41874317862e22aa263c64b00ad10ee3988adb147e18721fdc3fd07f50c0612a8710848b395c04241b988de003a042c77d00ae06e43228b9717be11a41b48b190fc62e5c5ef80570c8a1df421d800f08de131c180835f010a144c38380d10c3a157c122840f080e1cea263c77d0a12143406b873106be003a21dcbdf0efa165c624800f01a23c045444301972e2b0402b86450efa187c30d800f0e0e35d4237820101ae3d3c62e830c83db10c42168b2083731df402b84c708d207b41808bdf087637ec1b481b909ce1eda3f1c2871da91ede6f08ac1001e34641b284010abe33143db82008603015c0f6846906020e6c26584a28603151c18085c911560da20f6c77d08d2365c1b48bd08373015c0dc8bdf06d206e45ef84c70efa015c0f6843b0c96165c181838f1eae003c3aa81ad09fe284438845978fce08e6460803883db06e45ef87bb0efa015c11c864b0ed60c0c1c78f57001e1d540d687110b2e31bc0f680d106120a7c28043038c3e186c129871084732f7c02b87e71b1e003c11ac2350e1600e20dcc0570372172c2e685c90472151c517423980ae17342e58f3c83731df411c87e3098e1df402b8d970372192c181875308de003c0d6871103da165c184832b1ad6063a0d6c77d0c3a06b40aa8f84945f22ac00747e394f2015a181c77d0eaa142454b87e31ead06e63be8a2f0ea606e435f83dd0f3e0c0c2854a2f8efa1d547be8a2f0d821e7a53cc2db18bd1f8e1af80d70e63187c6ba861a898f015c2e08daa876b18fc2e087e30769122e218842d0c3508e650e848b17a107be013853b16ad015e032856f00ae131c09781ef152608e20f7c0650ade015c270877d08d238246438391071a29e43868731001e0a1c3aa815d02b23934143877d1d4e0c24188822303dd29e62348a78990f1df4234856f0bea0542642c5b50ce91b5e7bb898c860b1b5c1824c8384461cfa637c77d03da38042864bf3806600dc3be824f1aea0c4418481d901a214020f6cd9703ee07b45f9800e98c3170c0fa87d90d112db66ea8b56963b31bc4c64a798efa0a04638858f001e03640e6851310b70f7c72b47e78a0e035c5ef85f9001d141e0198035190913863be87b10a7a2db4283832d1ca6102451885a50b3e3b1427081348cff01b414d45e38cfe2672135c18f18f5022613081a503b90196032826b0112015c2bd857905ae178c24e87e684d7022402b8561055e022402b80651f421de42bd85790cbe0b6c135876e8beb171c6f043fd90b60c3a044c4cb00ca19743b78b970efa11a41408dab05ae39a42fa80890bda1cc41c8838d001e395c0ae830914f2317425085091bf60f941fe8cf681130a0423485c50b8e02222fac2810efa11a42c78c7101130544044800e87971cfc39b824904c908e6234877d04f61d5411c82d70bea37640a9800f0b8a2c745ff80f707952e5e3d785071a76152456746958f0e1e1412c86951d99163e143858e963f1b4c2fe440587860f04202845096230b8c58645e38bc62942542c4cb15e1178e56d883880cb019402b83638ac2331a135c49d0bc60b04161875105060a141a2824d04aa320c00740658996019204dc5131c0a1432032c06501361eec38683631da20a043be84691dda12940a88391013a395c01c81f703560c24135825686c70b6c542409b80ca1df4234809b0e62132c032870d15e21cf41b14a79990e056416245ed87820d746f9436388d236b4140877d1dda0d8c007815902ba0e4472b8ea7061209ae111826a87730a041a08b108137132c18085c70b8a1d442f680650efa003c06c83b9011315e42bd803901b21df4234823901360d0402d830b0206022227bc2db18c10ee623484a3094a0ee42168512860311a46d640658efa11a4032827b18d231c40ea830080cb01943c084f70b9e1744180c00f060203645598e568ec7089c0c744f780ca38dc3be846909ee37847bd47258492077227bc7810efa11a41f087630876363c288873501a207ec3458255172e0c16115833685f7026458f406580ca265211cc28114f20b7466a85791cad01962348065060a01943be87510e4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc3c09082d7054e32fc666840d043f135c2c6421b81b6295419480271735036e027807504f60ca43bb879105c6329c06d8bfb0436375a06dcc1b029e086c00780db020a087c15385c50eca0d6c2fe40db801e021c01482a7192e102c3b28876809f0ca43bb879b009e036c171c5430109013e19487770f321e6c2078b8704f6002410f8c47005213e40278b70843f008c0828c9681b70ca43bb87990f36103c5c3827b194e087c5fd8029183604140a78c9680eb09ec194877705c6352c15282a7010a01f403a84cf043600a406d8799081e1e6a06dc27b06520b8c15380750f62036a267c27b06521ddc59b40db9622133c17180db1bba02641d78d25094d01663d787b10652262402c82e31a9602144c385631b3a331a02cc8bb00b2261a47ec27b06521ddc15282a711fa2ffc0418b379cb235aa35fc27b06521ddc1708b371f1e0a9c65f807b01061afc27c80dd006604841008d6a91771ddc19487b1131224bc45d854314aa0ca46a7840d17370b5c65f40598eee0ca43d88989125e22ec2b187af132209ec3bb8b6b0f522e6c4c783390eaa31d4438805908ca003a615c4c1072a192c5e58c8908092e6e4c88b6b0f4a263c2e48cba917709ec0428985130e145c258856308aa22ec2c4843917362274439890c973711fc240836700ba0a9c6af87650ece0f1245dc4550a2e09ec45d889712192e1e13d83290eee1e643cd8a5f15621b3c07d8f3b02fa27e2595c69f18512b2e58884cf01b602641d784a8958b17440fc8682955730ac4cd44f18d361e0a1fac3f508fd083610686ac87db13c41f68782954f113c33083c2841b286c1064a9589a215344f148e7804607d4555465f8eda1dbc32f87ba861b13145654307861a1d34183487b959e020c3f5478984f218ea378c4a1024e1cc22dec1d30e62049c25340db85c609e45cd8cd50236036a181c395170a2a5421583028b4f00641e2459f93de0e640d486430b8230043db8b87001e0a0c6068ac5165504062cf85a7020204d22ddc789171d0dc61e786f10ce501c6553875a8083221c08385cf0c0617fc205835900f200a42ae821d0ee61a22001caa314ee1154556878308fe085c07683f70fca1f2c010880710f6239c0018071051e16f42dd88988007000c02085db06e116f653b847f07ee35242de87be9a8b134c6ac4d0985ae34224d9c563136534262658d08860b392401c404d91f20134182449d998239b424e850c9a77265428f89849a731c746fb830a9a63359c1bf8eb29a5f14546a744e7850e139a522cf8f00511a863508da4841b1e6c3608550836f061401441718352296209eca450e4204f410681b702e134963a9846b10560a92430c861136626fc28b89a48d5b1ddc3564d158eee1ec4356c7990f2e0cac2a845bb909216ec35645bd882609bc35685bd113134364438e609a07172432684e0911f223c241448b89160f9267ec02915622bda66bc0990172332e03a800e999311241de8b290b4133160ba81a103b533063a68749181e06a46c84be1859a09c402f8298851b232c6c181670fc22a8c2d78be116a61054146832111321fa40a580a0977b17045de43b192fe17f412483b10e6d25fe4bf85fc997f09ec1538d69010638824c0c981106e25b265cc5c30fb2180c0c2817d1c5210040144b678eea2d9a646c5c10ea9321e2bc8395060531be0c285fe98bf251c167892e92171a944854c1b9e76323204dc0d701352fce363873a97e3031c09f82f893d733f44f58c1a8f9f3bec4f087ce97bf16bc3198cbc975b031c17c4b978b9a23e25c0c1830c092db60be8f0096af086c100409584f202523dbc1a91d61025604a87b6947f018c4ec8a3f1389018e5d6806312ad2cbe4db862d13752c9e520818100512c962948fa2963325c43fe895c9583355c4c541a78c9e069a54bc9b9136a258c6ab894c9527253c3ad4a8383420b12508ca110a2529ee16c8017011129e61308f78947f18dc4aa4a3d910e38e2518c9c915ce2742517c65b1cb92846216835f0135240e0be8d5a90eb29ec3ad42ff85fe21d443343f587ea0fbc2c448ab93ae16bc4e4481b871e0d923f3cbf90f3d1ede16a82be83bf098c0bf81de82f7171c0bd85fe8f1b2ac4014879f044e17fa3b4c9db0c6627223b1c68f197e1d62392c76500f21e3436841a7834e1882383c35f17e117b62e587548b370a0c76a45998b86388a2cbc0391aea1c922cac4d7152514ae3c6858c8157118c2a180ab0f361e3466584968a071c2c68644e183520b6c6c88c0e88771ec43b443b589160d7c39843059cf223e206dcad1026d02163be8057010a036c2e585cd0b920c1406b812905110c1602b80db010a15e41b4803906823aa2059c5c10e9e0e5426585ed094e1dbc0598018835b28c46bd40db810a158402b80db0c8a074c18281291ebe1d4c0d68f00851300cc007828904890c5e5978038860b015c06d8645010a074c1ca8730835b21540d641d3886610dc30d40db81b602143be80571ebe1d4c28181d3060a00cc09483110bf20554388881a860b00e40fb83110c9610ea122c52b062108d62ca85990ed10736125824f0c39036e02b8085086e10cc6dc408580ae036c2e4874f010a0c5c1b44085810a138402b80db0b9a172c3a7877d001e03640e68d970a2610c4216864b0c420acc3b5859b0edd036e02b864b03a6) (ReplayFast.packedGroup 6 0x204799434f8ef62f42172c27b1a621f5a05cc46101320b7414089f301720ebc58641378eee29b41958a1b19a102ee1988ae881730afc05d80b9074e01fc09b42e18c9602ce1ca80b316de070402a42ad88c6390c24784931d860dfc4ef40bd810202f213fc4d7173d087e3da8d7283df308c53785610712399a0d6c75117b60da204dce8f0c4101d63be809a80d30b945e6405597462b7a028c06900a2287403a81ad065e01540bf82e11dc20ab413f8e7e835b2a14028853d03590146028807580d2327c02b4055971601a402b864b08d232540598c8680a301a43ba805700a207bc03a800b1e8211c40058009010a0b5c10f804d00aa193424e8a72843f20e45288b6115e501d6028847100d2015c3ba80750a2204b402a821e850b0b6c514421f968a293203ac0750f6201a404280510016015c3ba821f09760f942168fa10c9a06a4310421f88061f9a0f7c05100d2015c3ba85c111b101d60348d2900ad0146034805706d20144042877500ea18fc0f78ab116721e343cf85ff0eaa2db45fc41ef80d2015c03a863f06d2014414281ef171601a402b8075043e0064012834f08a22e121a7c05705c71ec458a42858c7e0da43ba800f1e0204b4284839903a5087e034828500ad01d65c580510eea01d4605879f01f23c1a03ac05100d2015c0428775167201d4007846f0bd901d6028806900ae021459c85cd183101465c5806900ae087c03a83db001e17343ba80510f3e02145fc8f411831087e03484c680a32e2c03480570eea100c03a864d0c7e1b54605822b0f361ec43b28051035b01a4055c0851f4101d603a8707069e122a03ac4310e2212ec0198369076901a6034821f16ce2fa2034c77501561ec42a1846300d2136c24788a51d8601fc06b8137013206b2034c07509ae150c231877500d106b616e876f076e02ea055c2e3010a14ac3cd84db1ca606b405546cf988e2fec3678d3c935326144c4819b125d07e60e0874b03f226a2623c7771ca129660d18a5898371dec7ac4bb1932a2614592898892ff00d4019871480b7016c007426592fe09942ff4ba38996192c1ca8c95086e127a445c41b03ca210444580310ad60fa257dc46915f52e6e3298c9296bb0df43014249849200e25a6c54d16b92c1e3b98b4c8d2701f4349442b8ee62c1a1d8c4cb0cae2e141ca8237085610120c3c5c7030d09961d8822104c92e1e2e08bb096f701f416a82a696e32e1c3b986b9179e297c3ce810719712cde3678c6e836f06dc1524b2991861a0a588c4d70b312bd651984310d0520ae53a80f90bf118660068009105618642ff4ad1871a27ca565c27905ba33546ee8af5159521be3d8886e956b00245b78d05086a1c42553c1c119191dae32782db0ed61dbc544c4dd0f750a7631386e7053a1c7a538c27b061d28163a5874f13f31a0c218868893531d3c2358469122b1a0c345840307c523f63a78d670542124c205849491771dec1a08a70916300d401b83448d472814736413d8c4e307c351813c90ef363c79e485588de2a223c7c77b03fa22c237dc6fb06761e9a398c5b719d5165e13380330b2d119e2338465001e1d3c395c383145d1c061ba83ba8c17172c1cc85ef894615d424fc4a70de2128a199c6410665046608c85a0866702b425683331d5911b6041854f09250e1e63d85ef0e2210d4251433388ce1194007817d0c1502b625683950e021d3c235846d001e264c056864102fa22cc74e82370bfe0b1c00c86dd0d1a0f0c21c872b0f5e1bf431c892909662522056c4ad072a1aa4380846d08d602b42548b1b0ac20cca056c70108d611b400781af0e02127c25683950d52264c3a7846b08da003c39886470f5e193c31287530e96188c04e8e910dba00641c3843908561e3c01c8301058e02b23d7c93d096626821c3c3bd16520e1c77c478f931e1bf43b3c68f13151cc66f9861f034600621c3c38716521034664879f02323a1a199c57710aa0cca380c6a9072a12b425384a30ac2049c2ba870100720da448a46a98d523dc2380c4ad072a1c0235fc5c10c82074e0e987308be7190c2f940538ea6014a32cc9b50ac626a231dc61d18021c422f9c5c10c7516361d6862081971de4065851082d306a4324816889c3268c28f89b0899f35442554393872631ca0b4c5c902d112264cd8633134110263a58df886c30b5466a435b931a18c44a342a989be005c55341358e9a2b4409a4139858e24bc3c482cd12b9047600b8cef01322dec08e8138850b19644f785c109c2090e14282831a31029e72180a684371e9412187a883ab196c57741218b861ae43b987970bfa102c3c740db8ee61e6c2a98c46810f2ad427d405997f6122472a404f80b2013a03ac07500160024042846305c6365c6bd82a903aa33e203ac04f0f5e01d413d83290eee036c52a812104360b5c153808701ee302c187867b03fa003c2358bd08437013c13d832906b60a9c3b3821a86b7036c52a86cf0d720ca409080750eee03dc4fc82d71165086e03a832904f62e8c00c80db14aa013c3bb82a7159a1d940be85fb0be6003c3aa83610781048606d8a55009e0ca40908ab10d9a020c65f8acd0ece17ec24c41218436036c52a804f0f5e09ec194812109ae0d6c01486d5010607f464b435b809e01d420684090b1a1afc00c88fd0eca0f12090c0db14aa09ec19487771ad6)) (q (ReplayFast.packedGroup 6 0x25c41638cfb131a03644c5894712ba16b40b6826d010d14ae295805692db395c184495b8f76333a05ac65707062a8405a8a7e9297003c15349358e9e070430d861d07363bba495caf9151224aa496c5cb0b9a003a3abc4d70ead136e16e84da911f232c53b888f0bd121de4c3851b13290d3e3bc828118e2118c3bc834f0d2e21dc78484050a22200c01c8b6117b10eb6140809919aa35b41d781fd1cae0eb451b842f0d1508363b987b1041923ce3708d6e8f271d4c24745838c9e2cca213c63111f62eda1e1cc311a710f0603980010f25061e1c1865709ae0f141e08427030d0ade531839507860adc39786208433073410c873a865f2fec19785828dab171c36a45838aae2fec55881850b060aac3a88b5d1e81160e5fd81850aae2ac424686030b061b5246ec0270d9a37b235fc77d0621133669184cd012e1afc25148d98b8a3d9a468c9db1416275a45ec5250fd122ee12a8f4c8d0f1724140834f0ef6230403d8c5703fa07b472b80390d0e3032452c5cb1ecd227e44f81ef91a607ba44fc8cb154617943c183671a5d000e28f8002817b0b7c05e4357802e331422784df186a0f141ab8cd68e030e3438048878aea2baa42dc5771ae11f5e16a87d680f301e447943c98d3a308c6aa83c914dd21562278e0e909f149461f48399e12016a311c5751795091e5908f670576172c31141a78352392406e8647181e39b409280391d1e091c04481a707521cea39cc73918b21c5241bc6a3094d090e16c82428d471d3c4fa81c08487026435182431cd920ae04c81af0382348a08fc82b023e0022415cfab023e002a3f3cad30df229823edcd9105791f665518d9e8f1b1d645528d9e8ed713244f947658bbe22f23b1c4cb0eaf1eec5bf471188ce388a387c56117951c1e3288a4e830f0e0c622845115de181401381868db71e2424889a70dab1714007465f94da34345e742db85b6197a35ec2d704fd136e26d876e8d6f2e2c326467d950210aa326c563198d14f60b3853d082518fe20a8db68c4f3d0415546118382377426381a51aa1182e265864b15f117de0c085508bdf31f40be807a8bdb15dc04b830c8a6714cc035c06b113d16ee49986771429165e2b084a11e7e1e92085c5670216162a001ca7700062a7a08ec2d9099a04722a7c27100ce0a6229ec7410e8a1f6a287c375091d140e2e585cd1f2d135625f8e22899f1d2c3a48395098a17ba263c4c919dd04f603d8754803f007c09e429d8b5a0a72258c1c1099d12763ab80ae890b14a42dd44758c661d8a1b8cf4111b90bee2da837085070a0c17d428981a60a22095c4b1025511c63138c1e814f09f4053446f84f22dea21cc46b0c1505460e08150880b0a0445d436184f20d821fdcc4b00a103765438a8080f7119456a400f80f6003a066c0cd001d034e069800e807700ec007400b80160372004c00901b90ece69d8986875b0e4426684a883f322c41a2825503f10bb6259850e84cf27c43ad863112a908ce35c8994827301fc2a784d5162d029600b89f680d304e435c80a50fb21ac42e1806913a21b6c78e877b17a21e9c19c882b038101a6052895d0d6226144c6899100d21ac434685c30186099c119862f128d08ce11e80190465099e2298455069e25d2119c6e50cae08f4497898700da147c6bf8bc3123e10e4450848519ed06e607180c30f4e1e940cdc11510d904e632b8461162103664c384551309029e0be815e814b09e416b85f71b6901a603485c31df901a62e1806908c61af405280a70ef2236434b800e80d304e44c986b90d6202941338f1d0b861a3435c80a501b201a40dc863f0466099c3bc83ad1f5225cc4ad892d0f0612c4036891f1142066c243845305d90eb606c8267195d0bb62cd8cdc84cf1ac435c876b037108ce4bb8963137e1adc49a89991ba20c64036891f106e213c16382c90cfe252c4a6816113de0eb41764069827206e435c86b101b202940348ef50f76341a034c13903721ae435886bb0d7a342c0da86070b8601a400b82d91bde08ca09cc13912b908ce281826682731ae44ca80a512e21a3435c80d90eae06e435e86bb0b8632bc68582330d5204e446842338d761af435c81b901b232bc68586b1046612b400b8237072a1c24202423383721ae406c8caf0d761af4685868d0d62170c46882c715c206a400b8c010b2d06e635c86b101b202940dc8991131a265434686e50c5a3cbc3c28c15123e2b1c4f487a50b0e26220dcc6b101b202943bc86bd0b8606e44ec806508c6029c28c8b9283731af43ec81b90466015c4c942339c8608ca0dcc1b90d721ac405287790d7a1a3402b89a313ba273c77a896d127e11a4372806d0f4a1e9c4c0856106720b1c1d983d78e1e184400741b98d7a390c4c984631519036635e8dd50ef21f642348f030ade036428683e1019f033c007419f82ee067a06cc5c305062bea053c4630ef20f841be80a6814b03643ec86bb0502158406887790f5231d419c81b9014a041c65b41b981a21de414088bb007231341a18107062219f40658d7b037103663ec80d101b217e43c7810710b6142a06cc7790fb2034442a8f570d7a1ae443b80d9001e221c082847107f5036643b877d1e020f7c28980fb01b200a41eb800e885b131458d43db8e8a12bc24043b78e821e0c23a85e4875f1d4416081591ad90e6613d8bc486d3) (ReplayFast.packedGroup 6 0x15fc426829708ee00fc0504015800e2a8c6e8821506321e1c1fc802d10ba213413682b1093a0b2c58082970526336c0258477002900fe0038aa31ba2085418c878707f2181c45e401589d20282003c84d04da0c6414d8be3005a21745518dd10f0e0fe407780070baa005402187cb19b6205c4038073059a226433582f505f2043c01f83c1018d01ce136821f002a00b455183190f0e37441fc884d0536001c2ea80ef0086336c3b8868d00e624fc0368b3f134501ce04f8aa306321e1c6e883f9109a09b414d80ef0086284c42b802d000e175466d801517c60b44025caa31ba2087c42e826d113202bc3358eae80872134136831905362a8c3c380ef1ba22f8c10f885d0416222417c810f007e010c28f867f018e205442c8073109a09b418c8aa30f0e21746e88889008619fc34e868d17c60a2c647892f08e61e040258f150765012e2948473067214543c08861137205045408e3c808721341368319053621745518dd104160be405f8015000e1a340ea805d17c60b1c1458043059a226464785ab130a195402585ff0bfa05dc1be8a8100b6358c4974043843e010c4d14073815e0b42021c1d5154637443468007043e1a7467089d4802b001c426826d06320a6c551878701de374434681d517c6087c42e84770086051c34e820b11120be408784e9018e20544028073059a0b244ea89a31362255c2e1801515dd051e021847708a603bc28a83f900ba1f2c4038073059a34444d1405f9ece016a003c84d04da0c6414d8aa30f0e03bc5f1821f000e11dc021805f00e60b344c9405f95460c643c38dd107f221741368801100e20443e5820b11120be419e84e9018d001e426826d06320a6c551878701de37441fc8be3043e226400382cd00be271c4248584800f09b444c8aa31ba227ec333884d06320a6c3c380ef07f207545f1802d043e217414581e1138e336c1058889191e05a417c89c1007e16e42db87c9000e205c4038841028e0f06556807283c32a8c18c878701de37441fc885d04da11e420987cb0fda205c40388410782079c28f861683ab00b44c8404b8e9e1d4c03d817703c23b3a016c21f10ba213455183190f0209b414582e90e2e37443c38c330faa1a341fc869f09c211cc41d8525005a2f8c14d87cb0fda201c42083c1059a0b2475189c703aa255a016c83b10ba2a8c18c871718661f543c38dd107f214943f6884111fe13a4414826d113200b4025483b89c211cc55183190f0e37441fc87d5109a0a2c41d88c7036a0b2c65782930afe0282463c83b12562a8c6e8869f06321e1c3ea8c3310ba260241dc2e905161e04551821f0e2e3744346869f09c23a8c4e38ef503ab170c0ea44e19546087c4d58717134627ac41d88111b3e138418c87871ba22174426826d005a25d4463829a9357138455187171ba21a7c3ea831918661e1c42e892b005a26064ba80e7167a23fc09f8a65107d25d65518dd10d3e0c643c383f90faa30cc42e826d0f961fb42ee88171052210444c817311fe012409f8c788c2f2a8c6cf83190f0e374442e826d08ee019c44c80c7021e185a495caa306321e1c6e883f90faa30cc42e884d04da2f8c14d82cd01de1f2c3f68817100e21041e088c788ee019c44c8617028f0cec19e81471759185e7578b010c2e051a270caa30632087c38b87871ba20fe43ea8c3310ba213413684e5155a149427087cb0fda1fa44038841005a181c5f1829b059a0f02303caa306321e1c2928dd107f221741368607118d023e0478eae91ff0c6413682f7167a08ec04748c78bba2262204c4c908111dc647d89ce8c0f13a40a5813f1679177610a8e8d009507860f0815517920bd210fc21f0bba181c2698aa31322374434f898b09ee030a10fc5dd0c0e087c3b8898a843f181c2ee87b509a6213410f8947195623fa3b8c4d30e0d185e01580c68c0f177473280448bbb177402b884d15460c643c0826d05160ba45d889850c0e185c4c886450f6a13743b882c7052e01b464f892e8c0f015c303884d15460c644c58ced0b82374434685ff02c22f8c16388c68bbb2a8c3c083b31751012e2ee804a904714940384733838234da371c2791bba2d1c66a469b86ea36ec24a43db8f8a0a9415582c700ba1ccc3ae428f851e0f6a00ac6490029197e3a98d95038119666b1805a8c5f1e8469a8083156111d63b9865e887b16cc139c27310490f2621e86e308e90dce32d8120808f1dec023879681973c04083810301960f8402d430380ee125206cc00d0ba2036211ec69b079107e61138103005106e602a8b2c8157370c0fc8dae80d323bc32c80690ac626cc1b989aa80d326bc2b189ba80ab195c41180ab0b860154034805712561dec795405580aa0e545b781c0815702ac411823d0032345c181805712ba26544c8898f130e261428f8baf123e23544a3898d0c5e1bcc0dc492b8b8625d42ff48238156195c49543038cae170418143b188920e041e240ab9bce02ac411823d0cae0fec3bb89811a2e00641d88989131a1e942b189ad184a261a4c0c5c30dd21ae44bac8c30bfa2bd434448239bce25c465783fb8cae30e2055cde707f602aa01bc5c30ee61ba435c89130bfa28cc1c08377006e32b406c41138ef60a0441083c51862111469c84050225152e2e48c1a889b11342a5856c81b31a0c344843107c5021e41186570c96))) (q (q (ReplayFast.packedGroup 6 0x1e0402b898500aa256c59640558f0201540978b2d05f7134c27b88e9199e39a42c342f38ef6318202ac0570f0201542ea812f1dbd015602b899b09ba0152170c5cd0b96332c5cb420b83f61042080c0390aea040202bc47300ae137410580558e0e2bc402a420b80ae04bc02b84dd15e211cc1708b1c8373225423f4057837211cc105898700ae021468485dd12e1082e0dc8717131214a422a856304160ba417d88730f521e9410d88ed09d613b420e80c505e627fc412866d06aa2cec2dc87c285f726243c08529113a24643c38fa3062609e41ac420b9312158c22a87810a5225c41058281113a24643c3831305f625741acc2d7054e017424084ad173d0bee4c4852908e6227422a81b909c626a2105c8730f52082c3d242e38ac621cc3d4821b155e13b4087886c8417086c27584ed021e107443641b9950a082c3c08473037108361b38de284171e043b14205919e2242043c99510de265426e843b0cc6251c4ca8b8b1322021c102898e810f137455c843b0cc61ec43b682e3041608343b984f3010d081626e8ab90876195c31282e30416261c2bf895d05f609bc138826d12e23454346898b0dc2355c46488cb11b623c44798a3b079e0f441e687c30f8e224c41f8441040a1c8a17dc2e3131a1b8426e843b0cae1894171820b130e262c3478d570bae232422d845d1492236c5738cd305f60d621a7c1a107e1044e14084c10cba2be416d801908c216143bc811318e20d3c34b848d1ece20e215bce650032130452d82b715411a1642485e8846b00646158bcb170a192c11a44339e1210145598038825310cc160812915b519fe2488d6c86b31f0c64c414d829a06ca13ec5c506b217f208fc27d1b2901be07c811e80cf019c0378a0c83a72f2c1ca857b03a507ce1c181e7177503662aa8bfb0a861dcc0f980d883bb0b2c0ee466b8e9e124a313ccd913751866330844b0789185e03d8492817b005c16f86930179137e4b0875a83bb18dc0b6887483b7076c11081dc814b026426f8661186a29ec0528131072200e21abc66106ad161626b877b050231942308c431f221a5c1c881511ece15f401983430b09181e37589fe8bbb2a14657459d8502013c3bb85c90d0e04f436081af03fa36c22c5c4610982353c48b855a8b0f1ed402a865709ae0e0c1e2859d1a9d135623084d4816b2a145c580b500a916160918c808a6f350c5e58a630c8e1c14378453190f62d32295c6c90f41141e26b874b0e92195c71143fb95023d9c6b6418787d60f5205ace6517160fec0c380b5003113a654082c4842b196c55f81731562085202cc05900f5138613c87d6899b003c24944b78b921c24345449d9ec21f7a05ac0b5030d11de04082df1c823ada217c5cb10350fae44289fe8783195416986da8757020c36a853700510bde3298818837718b40dd86e510d21e920ddc62d0dca10bc5b581bb11be23843f98ac7124223c43ac87830e3e161c17b41bb8c5a0f0453581150fea20bc4ff86e5075632141f5891f1242235456388f516961d6c3908143037606621f5c7850f0603c410483eb142510be31683c10dca22443d287f1022a35521e0c5b50dca316c55d823b07823eca210c6e5121e23d455d872087f317142e38cca85871b743db8f62848b0a041228038852f060c16982971ad1028607880a0825b118c39a8a111ccd01d6161807508c61df428383e10b9e04b472181f5168608ac42842c380ea003406b80330efa0a04122c3430489032e4a78ba080eb035c03a877d0f563d5c1a1871c80eb01d47ab84630efa04a40938295019604b203ac4630efa3d5c01a807502520a5409683e5004a035c35f828902aa3b0c6268127092e123c1fc82a105850fe626c8dda81971df406b830b0e3a0f742fc80cb00510fc60fe8b0e8783309c47843bb8cc20eea1d9c68b085e24521bec63113990be67a082f88607047c25342f999960a9a17bc3f108810bd64a486391341091e545824685a3186430f42c99d1e39da158c3950c9e1a8c50142438c9e090a14dc6dd046d0a0e16c8282852f1b1462742938b8a2f4a10fc1830f3a181210ac81903022fea105c05709a61ec429541e78e9e171c2e2830283c309e40d48e8905a63a146c88503054d075601a896c839f0a0468141c38a62326a0dec3391d1105de0e08395099905ce25f838308ce245a0a3c32f092e0e141be87c50c4d050623389e2827f0e4457e84a302ea0702077c2d30cb61b6a073c5c91201031e0e18a80817f196c3c440af95020dd43c940a38ac6319a047ce8f046d01ce16581bc80971ac454e85c90dfe304434283ff1c3e12da01bc6e9006e322c0e74049843a154201fc09d1d2100b67868a308057334c0c98ae508420e2a00acaed0b15001e0148e2b159100065518015036a001c6cf8000802b012455183190f0e21341458c07191e011400a802c800f012455183190f0e145442e884d04da06d400080e705260bdc16382cd067224bc051898480032a8c6e883190f0e0fe4003821510ba09b43e585dd102e2264025833d007e00ac0008bf080972a8c18c8787000e21747578b01027e13a40154049843e264a015c0071546374410a83190f0e0fe43f688410fd2209c3e5881710ba09b40b98b5303ce0124063802b021e023a021c1b5195d00b6149826d000e2a8c18c87871ba20fe42ee8899042a) (ReplayFast.packedGroup 6 0x178c5e04085928e2b044c74079930a145c4c4407583ea1dec18483070ea23d5c5a18a0f06be0c0a037c77b0b6d013e1408085009e1df4231807500de319434b843280df01bc16e82d7009e0144140877d010a118c3aa84d7055a008c34d80790b8e19bc78483c3068204b203cc085009e1df426b82ad004601bc16e82d708c601e46ed8495017202cc32e87248173013c028899500de021416b82dd0efa135c156802300f2376c6a2828108c61d5433585151eca2484470849506ce05740ac87e3027627ec10182350b5601d417482950612128c1118aeb09960e2475380390dba08bc3d285670aca27fc41e81e50cea272c4e189530c562c2a059c04f00de021426b84631cd2395c15a8c89094901e603782d705ba021426b804f08c61df415680230d3639a4140875500ea174c784864b0e3a0d0415a803900b6200c2468df080df013c028808511d2135c3b7865d0da201e413f4055820e0cda027c055132a1ddc042828100de04f402785cb0166073c03d808709823d9c52184a716ee207a027c055132a021c03780b30eee0214140813d00f6013c5c58e6509ae062c0c6802301f6174c05c869a81f70cac3bb86c103ea08b424e826881670154059899480df01544ca8777010a0a040378461145901be0428055132a1ddc07d87e30b9a073c0898b8b0c962ad46008341039a01bc37a40fb80aa021c4c389890ac6015407d411380aa2654042828102b2118472f40fb98ea16744ca406988c20a043bd8c650b1e3d9a02ac0850502015414282b70f020b6c03487bb1952044c3bd8c6508c213047c8858f15b20e440a880fb068615f216dc2b70f0201541428987010a11ac26082db0996158c089c7810f4a044c35e8bb889a72a8c61444cb97ce27ec4da89b9136e2534315889e88d7021402a858485fb0bf402d42b78f020154042895b0f0201540428651070623a47348cf70896162a142c2850c8a021426d82b687670a045ce4285810a1e0402a8756849f0a043bd84611441015604282fb00aa262a11ace650109015604284d300aa1ed436b8285193e08d202ac0850ff20152042c085016b265402b8984806b00d40198244810b0214059c04f016902163c08087171602144c380b3031f345c5e089888167132c0598781010e1ddc0278b8b150a02140c7824f1b5a163c2e781511ece3e441c883b300660d0c0698c8087671e04043857c849f1ddc5c5850f038211bc72b824f0e25063e3bb86c11436063c33d874f038211ac0fe851d14ea395c15d8391095213c41d9467b9436281c3bb82811b5a163c2e7867b019a0c3a059c64b150a02ca2cecb8b18cd073e0e7859c8c931b540a3445d8eba059c0b689470c92241c22e88250b5a263222ec45b08ba1f0c2b18a910f4a263437c886312e119260d486490ac62a443d283390dba18743a885cd0cff172c2fdcf67058906365fd818c88631a24341843112d90e1613c82c11b8635b20a3c497028e0e142fd816488df17446e441b58332050c0028b4e815306d431882e701522d2a144c28117a228842e685cb05123d9c74182c4836f0b5413c87c508de06da339c1af11f207045548cca8c2712fc33743f98b8e17041fc8d6305aa19fa2efc7410bbe292a040c0811e15121609b8791090916de3cf848595fe07d45fd443f84e21f1a191c60f0c2616dc1c5431f847e21b2075c31f0d4e1212060c6e7018103a621f80e8802b085c4328891064600740758014839705f40e5450f838207f450244f1886e17c42be439984f217241cc81c1035e07f452b896c899b07d42a8435586aa131a188c09d0955063603d850f09e101de32d818c801f01dc00782e6853b01ec28784cc821b07ec2e18a1880df0a044b6806f062102464f88909119611c44878a2711ea1fcc3168d570d1e33643398721053a043404888668d0f0454336c23f1171198e22786530e6d066e31886f30b6a1f9c6aa819b1845185e3b0863702da2dca1bcc07b06f213322eec1750546185a23bc5ad0fce16ea05ec4d9017a11da2ebcd51098d107632d8183083a1e221e5cc9d079503b607686348b4f196c2e18710849f0a041278253080a0c2403782c48b0f16e43e3451d850e2d62283c1c1095513de27b83068a0319042e084d483f330c40fc830e89ef073410043b5857636421b2c6410b820e540e0809d1ece0ddc1da836489e71a2434185f1086235d2093c5c70e550466093811889e301ec247849306fe3e32266c07b099913b648888bf0216348443643ed8a460fb2271c6d303e5137613c8a20873317241cc41f389b207ca21dc2c70f12317a1f6c8af123e0fb210cc4c50875012e2e0804b0dfe086221dc3950c8e2dbc21c81c11ed910761fc8eba88230c4c31284f48303194c1c184d1089e05041e2818100310506329838309a2113c71581410b4d0fc672988530bee1ba21e6c3cd0a3a13aa08ec11d06ab0a0c0e0410b922222fc08541ef91ae254207dc3c3092603ec24a418d83022062089c055131a044c1aa40fb8816156c07d8a248227015c4c284610f0209fc26b898905160b6c16e8e69128e32bc4b88113131e06341f88aa303de308c612862b0ac2261c4c58ed902a10fc614084d70cba0a2c3c08f650f060e0c283868d1042245c6f885f5103230c4122850107f90636230851510ee0234249877d03190d6629684f086ab)) (q (ReplayFast.packedGroup 6 0x7040fb86f503562a3c04c819e893715dc24d85a0827704ec0a281c1185e1852328c2d51921193626b846917a109ce13988ce8abb009c011855c8c970e2461e419f814e067c13f46458a3a14cc01445a5973600a2223c4470a761692317c1bf14a90d7e1af8baa8c57136c0df87968c270d9c5c3444d889a1f12007ca81001e381a308c3810f89122e16a89a707f1100617d850d0802122a27fc1a90c7512ee2ce850c884b195428682fb0a92151c13e83e5097600a4212826317e50c5e285859d1cae3a92122c46909ae0a045e885f509fe0ff4122859d0722330a183c4d7188e1e642a38e52829f343c31e817b029e0c5c01480c9060d183e2e38bee817308ec05c45e38a92178a305c56f00b50b460e08cee82ef17043208177046e0e54168460388d232321fdc74917750a4e5ea829307f50f1e1e3850889ff15bc27f85c50ea9178e2a3802881f729c41fe80fa8b6f00cc07d81d486a30ca46b5887101ee0a9c15582d317fd00164ff88850b5e28d45a7800506a229bc30a862b1aed16762aa850b00710aee0d781c103620aec5fb8d3e8b3309e416a836104a2377404c8bf70ce5165604e8d3e8b1f191c0c0458b8b963d9c69f40df8246037a2c2c5091f0614422c1ccf917ca3f04286450389b22b221ddcbd10512173416e85cb0a1615bc122435d88c22f442538f6706ba318c1dd801889c73a645e8406180c220321b8c9910ece263a0cbc4bf0b0104f62e685cb04f20b546b18e6d027906061ca8b6f0e6505061c5887d11021f0c0cb87cc8273050409c84e2828306040a086c705ed0cc62fe86030cb6230a160c45510162ab2094c74d0e9602644f9812919dd04f62e0813c834f191c13c858305820af472482b9024a17042e5850300720dc41538341034e0cc43648efe8b0717340d787da8afb1c841f9872686630b4c0b48065034e38cc01486d9066207822bdc4db0d9504fe2628d51027e00e2128cddd04a20d822bcc3890551076e4ae82cd125e323c18181db003f35441aa401b8036007a1c3c3870e1900ae315802a875b1dec1d6404b8c7a012a24ec7430ec907960f2849c828f17bc0a342b9856a0ae20ddc69103750d3e2e2834e8ab71ddc36742f380460bca272c4e50ab515ce272877e8ae313942be455d89ca15722acc4e50ab1002627280088017139400543e389ca0f8a06fc4e501bd144628889868a1314244c3450d8a1a261a06ac0d5130d15be7848986819f033c4c345418a82261a2a2c545130d15262a4898681a303444c340d781ae261a27fc4ff130d13f627e89868a87150c4c345478a8e261a2aac57b130d14fe2b989868a7715c44c345398ade261a299c53f130d147629d89868a2714e44c343df87be261a285c579130d0f661ec898687c30f844c343dd87ba261a278cf01130d11a6234898688c7118c4c344db8eea261a26bc77d130d132e3bc8986870f17341c3402b800a00aa14ac781052910c63bd843080971ac402544c18f021a5224ec8ab1711074e0e98ce288cb119434d444d804a1132244c4b30a65001e2688006879b19545934147865e051a1dac45507990ae615c83b4852f194c14b43f985aa1b8a1abc2d506ad0e5e6a88396869f3d041fc4287850e0d3a05fc2d3017d11be2e58e9a88d712fc3804283850618420cfc5c7033d0e4e3828392886b172452b44338b8e28ba20ec77b08dd1026230861285bf0b7c20e43c38aaa06721c2c5770811029e2e380a6866f173452c42238f5e088a0e7c489039d0cce597823483cb1da40f2418b923a062a170c9e5039d09a6647826883b7323c0d2895d059a24bc0ed8f2505c1076e4ae82cd125e0c0c647828303821daa00bc0170c9e076a182c50b130d0c0e4ae82cd060624ba044c64f03b602241824303823a323a17dc513130d076e0d480dd0b06076c5d28c0e849b026414181c1098e1dac6a881a518aa0b8412682550ea21d34540835f0d150b9e21a8d750e2a095416242e181320b6416042dd8ea217340d8867e85b717142e38f66815318b4307404d809a02a2007c04d001d0b5e0268a3e815b013405642b7809a0cca156c04d0d510a5602687ce80c701340314285809a3b5a13fc04d05cd09a60268956846b01344de4231809a264a117c04d0f7908b602689d4844701344ec41fb809a1ee20f2c04d13b9073e02689a2839b01344e7418b809a271a0acc04d0cc9054602689e0825b013408e86a88103020475c411385023ed41e140d397ce2a4c48487f30cea254c4e188a712d102d61b38dbc815707ec1a08a78810f118424a82ab06ba054c7b340819d66102c0408dd316a2359c71a4065835203742e087da80af11845e8828100ae016c78480d300720d0415f82c51d42092c4b687fb009a15f425e88fd05cd015e140815900a3395c162404f865e18ba026c1130c1604b40268987009e015c35b8994809b0134305808700ca014435e404f930a135c57c865d0c161934096404d82a2062c30582d7016a1dcc13c804f153208c41c28813013a02ac026418b88c2062c2ca860b010e0b5c409877304fd062e26b86570b3105460278087159502ee011807d017504f63a882e0825f1dcc5104113810e2a14089412d810e2622089c04f1f41021e0438057130a04bc73282fb010e1e0408988f71659044e16b804f1e5503ee0a78b56817324940f240b39332) (ReplayFast.packedGroup 6 0x8b63b98469031a0f8433e42258aa21dcc29c8469031a14341ee80d10051085629f803883f3349c39341f38ee6281c21a41ed8b861ae417981bf03da195c1ee8e5283db136c0df879e83d7170432187b70b3e095427f41cd88aa15a4659806b8a4201aa0d5c4db0c05063629c81bf08d214220a3c7770f3e15442a9814682bb2aac4cd895f0b5e076c3ad885f1212243c0b781670fe623d4027413786c20d42097c2bd013209fa07ec30b1cae14ec0f68304817303f4317404f96d6316c3708423022a02e2022c74701ee13e2011c4f10899001e0278007004625740978971042a0112097c007009e008c2ad822f0d862eec0f982f70ea21ddc20483c3042a230c0fc405984de10fa011c4610462008c02780070606016403f895d131625c4657897104da262425f87a50dba0474057892f131a32ec25a86290b5a117426f40af94c62f2c1ca8d371d3202745908b490ae23d9c00c8b5a80ff158c4c44059825e008c2ce85610a8602341ba84bf0926016426d87a906723e44057807f0d2e1284750800e825f150c25f849309b6013c2868cef186101fe0978a8100df0f84217402388c2001c01182350786394c03f8137053a08bc2b186b30f521e9419c86dd00dd01fe0038023046a1ddc116807f0ac6308c27181cc80ff12fc3bb804f0a8601fc0d5402383d60a8c2b183c31ca612fc003804f15221e9419c86dd0046121403f822480470f0c72984bf0eee013c1408bd1061205740c68023056a174c5688464856b229453142a383d60a8c2b083c31ca612fc3bb80070f521e9419c828117a20c24626815d0ae206341c8842903ea2e541ae8d328547001c4da83c31ca612fc0f5804f06061ddc5e589b70c521d6c4878a27054604dc11786b30cea07d415a8ec10e5a1cbc0ea846b1ead0ad60fa83c311ce39142e78aeb07c50a8e4da89b70c523eec4dc41eb8eee001c0278543053a01fc25f81ab811a07ac249407f8eee136428184931ca601fc0d5429d8a861ddc09b822f0d66291c12b8e52818f1a5c063875484d72f442e68bd10512172c1a083431ece210a12bc3dd0a2203ce33280d71d81001e12b87eb08c21534079800700fe2b3a0ecc1a503b103ce3d9854d09a203ca12bc26b013212f412b426b88c22a543f584bd08c2216c70c804f0a9a123c44380af06ea00e414e856104ae34b47b3802304d6331a14ec3bf094509ae1ca83370b9a09ac590425788c2298c1b184a4802f0b6400b40fd81a22ac2079c44f0ada16a407e80ff01e6124a112c58118620894081832b1bb60632112cb070f1e008c0c641eb986205620cbc463020603e4091c159092d02e605c8a3a809f0a8c02740d982aa13ca041c27505e228d41e883cf1401016623183fb0925013e2708083009e1dcc02c84750f2203642ab80570a85020e0278b0701061dcc3cf86b308ea1fac117408783da12da027c4e1009e021c0cb854317f6016425f849506ea3d0415581791ece294c252805b0722048c2b84197809e065a0acc51119f21432043c54d09a20cbc14e849309321d2c72a837f0d962da2027c087009e020c1e1802916be07ac246801902b2095c0f8854282b312fc11281591039095e4968536844b12fc2308395077a24b432785bc83d7021c0278083078600a425f8461046219fc2c1808d053a0fec1b3837502f23d040d5874903d614dc0f8c0df131107ae1c381eb072a2c820f5c0a30c4d06ae3cd868f0f3d021e04183c3005212fc230854d0a62023414e837502f23d04152838710b6221c01c81ab03d6057c77980870f3e089412b82b50e7a12920a3c77703e2139c0ea8008809f013c0a3822e8b071ddc3488a5487f7136c23185850b06123a06fc563055d015e13c84bf18ca045c7c88f670722015c02d80df09490de61bc8028865f17bc54a42a387861f120a3c6c307f6051a043c4bf14c624b404341478d860cbc2f78165028e19243cf8025004e0a8c63f467f878619fa348c79b0d1f2b3c11742b984f2303c736892d0c9e0ae2345c9911b16262a33fc23104f20b1c3e284e1054e0a94041802902fe317a313c9b90c4e26d233dc98b06e2179233ac02917f6124c081879e8ce712fc23083830812196c09381730866135436985c5103201dc7cb8029094a112c30c856103a235f2217c375085d08ae26d87970f3608ac2848c050a1919be1ef85088cc319545c045bd8b7a128a0ebc66103ad19ae3a885d10b9e252a332c0d10b4e2a6c2b745a789960f842e78680824f169c093414b82961c643e346578ef63ba462b803909e214fc28442f38ef60f7c1798c570cad181e37686068aeb17243848664886b1a041ee8028834715d41cd84350946068c0e0425d8dda0972332c3df0d01197601480d10a19195e32284f108cf0f7c29d850888b30f7428444518dca18b42578b8314d232f456e890f08ae116420f8567144e0502203c0d10a210ef625f808d1d660e545e58019077a101c214845085971c3c5b5426985160b2c13441278a02119c25f81270812196c26a85c51f2e3b44252460f898a129a283cc0d0a0d168e0c182d31e35129e32d860f0382129c16d8c1d1ecd113626b856f0a190f2e584844f0ca60f2a1d0c4c710b63a1c2d140078f661e8425e87eb156e040c2268007089e0e84641444d8fd6040c25e87b3094e1dac2268d2c8c2b1d2c65a419f8ea6)))) (q (q (q (ReplayFast.packedGroup 6 0x24bc22786530cc6026439f897f085a0922024c0090026351c3d986c30c56001c4c28455003a26344c7804912e2257413681db084e251c42a826304c2113c33185510e2a1e8421b847d17d9012636187b30d961d241e5401380121c5c003804917ce01340058985131e262c4c6897108aa18a4041895d03b62c6465188c9106a212c48388d316aa1f843ff875f14de284c25987dd108a24bc0098579128e05b40e44083800e26143658083095a12cc053892e81071b2c3a5898d131e001c4c2898b17ce1ecc0418ad7058e113c262885b014e04d408080bb18bd020e31486ef08aa243c0418a270ac2192c53740839212241c3f98899087a1eb419d833d010503660528938817716a473d878b1d29029e1b082d5025102463f087e480eb11542908c2c809b002c02480090f6606fc2bd804d09b60abc2b0822b09e21854072800d159e03e407f8305088e0f92024c2190011007e3b986cb0d661ecc0038d470b86297c3cb804917f2007c2a840518ee61acc37f85c90d0601263d98b350092036a026cbf90a5501067098964803f089c4fc868900820f8a00dc0d70a7e1432005cd47001308c400d87810012002c00f82330ee6170c795801d00a22f4c0e081790c22240a00fc01b003a002c00484c5003e3ebc6478f631f5a2634316826714d61e9448783390ac2289c5cc895d0712030c25484a3128a02643a9804c803b131432084391502007200fc00b098a006c2bf8279003a26440288c5f1ec6007c4c64051836e0fe436683811205007e316826714d61e94484890f131e04542b087f3144e16d43f38b4b1732064411f83890f9a22e4251888103820e2c05383d10cf1007632084cf026d002e004801b000e196c05c800b0ee61ae42e1822d0dd2183c07d8913071a0e445fc83e2801707ac0ed898d132218b47b1857f14d627c43d2898f022a243c2b085b5144e0d5405487e7028219b2004c01b0eee002c35c85c3003a0a7404885f100123bdc5e8850f0e25002606c81ed0d721314004885314ea15442a981c100e900262e18e53065a0e0446e80090bf1002e00d801f00a2002c6474051803e006c3bb8281026e02ec1408051131a27c43168a6b121e0ce4513811f032204bc162411f9696263a028cf630502274c4aa89cd0c62099c4878a2707a61e9c0c8833900a2013205dc01f003613143bb818d050204dc194828b0eee0ba40038f630176263453587a5067215841b0887101ee197c08f8bd311b2129205dcf6313a626844aa89cd08aa18c413387a51212243c2b085690ad623ec513813b0de629bc01887cd04ee2204782401f803613143bb818d050204dc00380bb003e05060ed8f63132226144c7898d12ba24bc22a85b513e218b453584b305da241448787a5022204545348271144e0d240a0401f850238f41a0801e831b11a429c8bd105b6129209bc641072a2dbc55340fb8f3e17dc2ff40b98cb612440c18a09017e040c28287491562087a032c2c70c8217040328c8f18be2cdc0db802519f9002e1408777058e0ca405d82a7054a317c03e80fb02fa16dc17c800b017103662e186b90cb62bdc1f840bb86522822048c5c30d721dcc47386830aa20cc47938852803b006c2e186b9053a19045de86e907020ddc72983f11eae230c218401b846202440d184c50ee6001c4c8801b058e26144c581db007e06344c68cbb026e25c400e84b3125e093404c80bb1bba0fe41d78a0701b100762d684550eb22b745348cbd1212243c20f856b04ea223c513836b0281006e4c88091034613142bf80070eb6242448788cb11ea289c4c2898b007e263465d85ad11522b8c00d8389044a25c46958cc70f4e1f9c2b0833d095222e40c48099003a24bc25981cc844b0ba411281110f4e1e9408a831e84ab11a429c84a2831b1dcc2348539031a12941f082298d2e3d9a01fc229007e1c2c6a8403f845200fc18642298b9208a2028c281013210b40284229872a2c8461b81c11aa2280a0d1c4c50c4a054416b83950b92068c351849e844b0894360825481bb172432781a901ba1f6a102c773140e07cc013816483f315f40fc418993fe1fc450986a106da2f720a2c145033102460038091016208c20a3c469140502c6058898b028e055e3198990828f15fc4c28d17131e26441b881db12ba25c42d7885f0dfa1d6c3d28cd902ce105c48383ef06d6081422040b193161314058862502a20b5c21c8395066e051a058c9851a2e263c4c8837112e215fc62d8d2b04f20ce419e836103120b1c62f82bf1cf6027409f409186e2001c058815705d22644118815102ba263c0a88be713163d8c4c681db12ba02444f884550545062637e8cd908320db44cb415782ae0dc4042c2d7050a08c478f8909119602144ae404f8a7a013a0abc395098a0cdc3278439028f3d9c41b40b1800e02c47b18007026d02c6194827b0eee051c6058157159a0a9402280b10bda10b46918da70381055e0a38c0b065209ec3bb80fb045216dc0148157089210340c68c530012193c0c44137968209ec09b4147865209ec52a862f0d5a164c0a381c114050a8e484890f11961fcc20988f50fc2013a0aec15d133d0a7613d832914aa133421842558ee606fc234818d044a14e4286866f07c20cac0fa80d7007215bc7ab830904aa2b120bcc1c10f3e15442a9817918d908d63b983290731) (ReplayFast.packedGroup 6 0xafc16989470056346c0308024804f09e40038009001600140328971012226342d6808316ca243c51386290fce262447689850d661dcc3d387a90dba15842d3804308d214542a4854718d200a47b3803b09560e941c48bf51a82064439d88a30442251c1ed836b19c90096359877302ca0f740138065004a07fc1258e44804b1dcc0b2802504f2169c10285d10bf5029e13c83390f46299c234819118d21d5416285cf1ecd010e3b98165004a010c3a7820481231acc3b986ff0b9205a43408caf07ba137427e816480cb1acc3b980f300ca151c1ee825718ae13c2032c40505021dcc729878f06160c3c278834303ea00e401483df0a92101a018c5ad0c521d744848aaf0a7a32f468d89fe800b001411840138a4e0fd2002c00b000a1b0c0048007002600c41568177176602ca018c013001600143618009000e2614018851701221d7403280de812311544848a7708fe184c0f84023933e12bc4dc4013800a002c0048091014e004c15785611f4211a426d800b000a1b0c32a80230ea22a042fe837b04fa0f342a48508804711a426d800b000a1b0c21286550122004c28c87550b8a0b6c66183a5019e0354173873b04c62fb401485470f3d004e26d84690a320a045e885c505b615bc00983170045004e00987950489029e005800501221cf423484db17a60b6c28c86c30956129432980b9073e0a4c302829f030a178c3cf409188d206ac0478a810aaa027455440618a2a15242a3847f090200a41018060800b0014118407f919602443f08a770b5e14f403f40a388d2029c128859c80ff33d444c8271101a120c1488eca808f16bc34c807e800b00240038047000a26144c4898b184212bc5b1898d0eba251c18181bd15210016023800500161c5c00480071212244444b88bf043626144c4898f00f20ed42578589021620ca023c005055e002400287a90f4a0ce436e80a3008e021465740a388d2136c00287a90f4a0ce436e80a30b3a06c416e846f0b2e13a2023c46909b609e4023875505ba167203fc16b0bcd0016004807f000902160d48e74800b001c01885650ace02145f38985131e262c4c684af0dde18a45b28a691212243c3f98a271dd63c6411f831510da001417881e31a362262053cddd0132064445a84aa810b11a4018856509b615840048007130a263c4c584af0b5e0214181875d1212241c3f980a70f4e09ac0518b1910c6115c50b40a7930a12bc181875d120e2424426895d1316263c2d785670aca158437b89ff04d6028c58c8c0704da346c121816709f5028e135897081232d54048408588d2136c023cf1304f2162c3aa40438ee6151c22c400b8462002c004822f00862dc402386dd131225745e0801312e20dcc60340478ee61ae43cb8a5f020e170c3418681043a300a021c04300160024117800702a226144c48991131632ec4c68c21009225743d28b8f121e289c57185ad0ace15943d38451047e09b443640438016002411780430c820482021c0850f4a002400380311322262c0428bc1001608bc024830308d217242b08565014625c4023870b0e12010a051c6331a56028a042c0310012001c4c28991131618cc5c784af0016172411786dd0dd61bb40428303014625c4023851709da2a42051c95d130a2e3c484884d11da301c13687ff0a7a090c673816f09f502164c880090dd600c40038985131618cc5c789071212225c257800b045e2f3c11a80490a2a25c42b18455152205242758bbf10c610f4062834b0f85011e47381f30a92011a024cbcf0a92151c71240438b2a00e2018c0091311002e1188009000e002c0188989130a26445c1898c80630124004800b1ec608bc484890f0fe6289c4c4898f1322263478c80a318ce239431685b517320714234823f09b6004c2b0856707120c544b88031198622144188bd3008606d2024c00b0012001c0a880490eb2020e5d98984809f04b44a6404980162f9c0a880091ec6001c484890f11961fcc51389851312263c4c8898b06e2263433d8049095e319c51d8d6f0d16108405482e90286081c445401f8fe6232c00f8a1e8017002c02789710012345c4c487a503d6158c6578279035501463208180809f001c004800b009b2614024c9891a2e263c4c8898b12e212bc1e486330eb224243f98a3b11da34ac3d382f103c627fc68d8bde808b090c49b401f90ce23ca005c009045e1ddc0058c47003e1e64729840b1779007e004822f0016311c558818f0a91002e3bb8009045e001c005801f06e20122005c7770012001c3468c0b00920ca413d800b081e15640148469147a3c4c3aa80450b96332a024c2e9010a012402682430559013618182e90eba01344da89c513862dac62d85610ac60ce42348288809b0c0c4ae898f13221a2c319816f121e23d448487f3009d01264d081cf02b9007e3bb83290f31004e62383070a922ac2005c0090652160a004c2310012004c00f87730d961acc3d9804900a212b4259804d0016262c4c6897112ba076c49785ad0c5209b4126894702da020c22a87fd08f5020e0df84690a720e843d040518012004c024801f0ee61b2c3d9804d1a8e262c4c6897112ba076c2d68ad71212328c22a81bf0a72385a026c00900a2004a024c0071309007e35987b3003e18aa00ec271101a16442f4401380121ecc00380130d8600744c280490966)) (q (ReplayFast.packedGroup 6 0x21c4ae800709a200bc32780cf018211cc2bf80bb01a30b2c4e140bb8c6602ea067c005005e193c00384d1010e0b2c4eb80c18b9211843118395093d00be2bf808712ba001c2398063005e262c05dc75b12122a8c3ea884f121e23d446581110d3e2e9c29187ed14261fa4423889310f2110460986690e5205b412e402f800a272404380630eb62424465895d12b2355c01740b38aea08e200dc4d70035021e4c88045000d013e3ad8ba11212232c55184790f0a251c2f580a0808b3a6429b40419b0217ac4a64011974e1a7c4f6890915461e140788111124e2cac291863513da243c47a8909119618cc12d85bf0e51001e11880050022010476f8005002201040a8804f000e272476689b512ca27144e084af171e03ac3c689091546242c022400988aa0022022c005138a244445f89c912122a8c3c18a13018221f44878a27021629ac4728a15002708fc1914007802201040278013060600140438151000e12bc47740138022013c04380410606004a020c9850022013c0208965016609a41668044816700144e48ecd136a12bc4e28d1f11d624244b88aa30fb21f54485800513922424551878706263d94472810b142a086c2b1801c8083013c181807f0022013c043804102ae001a020c2ad095e090c0204087800a25bc4b18cf312d5013e4c58011009e01ce0028b2c809f004403f800503b626445d38d3b007500be01f89d6803b135c1d984f114ea07f40438e56802b1e9408a886b067e00bc55d81f8802700140a8875b1212232c4878a27109a34044ed89d10f4e28c43d284711b82045420f81890ffe21b2008c0110461001e3ae890914ee2134551847900261d0c003401180220c0c4c2898b0022005400e8005095e26fc039804e803b00443ae8909109a2a8c53b8015016601fc23c801d000e004c05cc629131902ce008875d12122a8c03f8ec9188627ea009c0130eb90076002875d12122a8c6cf847914ee1d0c3a2826f04e2007440686291e4211fa020c0731299001e3a085b30b62070c0034015800a25bc4b188cd1a3e00144b78529122222fc2578d2112122a8c3c3890f144e259435589fb02161c5c621804112ce37042dd87f119fe0052008c0110461024e28a851f0a72009c045401d919629dc551853d113211e46cf801c80cf1dec070884f0642312429c846900e203cc033401180222612048c0d1189203ca008c0111315022e2348539098a113c2d08e710a19004610c8011013e022c4a7862901b1022e4ae801100fe076c10c875b1212243c551853d144e11e46cf8073011624cc33b87ed106206645fa83890552251a045c09f01b2254203fc0051329004e484853d017100464ae8219098a004c0488625129e18a449c84b300da1f04484891114ee00044078a9f12f611a412a80a709ae216c5e8838d0722022c7b3803900fe054c130801103b102460ed8093005b12cc4974013800a1c5c4a08005096627441668ad7121e289c2d68629098a1f9c0098667016612cc1668ad7121e289c31489090a7a213453b88cb0b5a01b4048863f090609c41b580590f86238c416887d07ce2b943fb81450c2e2dd410b86ae802700144e88ad7121e289c4848629005a275c1c4801304a9024e3ac8909154611e453b878d0a7a02e43a087430b5a070c2ed8093127102e63ac8909154611e4465878d1ea61f9467a8cbd04e2203436f8d888007000c3ac40b388a6115412a80a709960e3411440738c6e05b4039890911962a8c426853d08f2367c2f5854f0fca203434240a98a7211a4263400380062422053c53908d21292051c5ed0c8e34dc747893481271f943ae8909109a29dc0368c7719ea120c24e8091091209bc138880c812312cc03685e0805700ac3d2407f859a024a03cc29b178101d6128814d1bb90196234859d00c901be4f689090fe625344a98b6b11e63364472856305fd019e28a850c80cb19bc28680d70071018649e84b513750126231806e8087193c2e481d2807714e40a3403796d623cc2b083c680630b5c4e289d312aa16bc2f28a2b0ec100961ff83e2802729dc03a807e80131cc42c38898800f019c14c85d90bbd00161188009000e020c002400b8a2e004a002c005000e0024005802500620c0c3ae86670e2e26244c28079002500c611880250016001435986670e2e00240038985131201e40418013171e1d7431280311316170c01b85fd087629542058650806330845b1898d02d2251a009c56308aa24244838911021629dc44b8b3b117e004c23f84eb0436038c1a58186804b002c0028025006211a4215403180ca170c35987731502169c1f087030d12244c0ad86e90e5a297a012c025046100ae2b0802788d23472012c005001600240038065130a26244c58971010602444c688ed0df60094181895d04da00c2012c0070012002c002806512e202444c6808316ca243c51386290d6609e401282c7004e0ce401587a50dba169c05183d718bd00ae19c87a301e9009e01282c704f200140248009000e020c005806512e202444c68b65121e289c31486b30f4e1ea436e85610086028c2a485470f2a291462f402584f2002c002806512e200244c48007010602444c68b6511da1bec2d6890f144e18a43f387f510fe27fc48888bf121229dc4c286b30ee6009c19c80a70f4a1b742d38469014631a44978f670256) (ReplayFast.packedGroup 6 0xd400f826d00fe3cbc03785ab05822612037c00b006a03cc00f826d02723cbc00089090eb601bc2b087a5131a261430482c080df1314329844f0b4204cc36982d102f6169200fc0f30272007c4bd89731e5e147c0388631014a251201ac00b0076002c079803509ae13140c64035846201fc4ae8469001614e401a806f00f201dc049875a80f301bc00584c5089e14e407980a500f209543a48391071a2e6c1e683e50a660c1473885a080f313142348539014a022c12a84a50a3a14cc1af8dff05f501be234800b0a7200d4265806f0eb601e4049c98d0c62252426387c1125101e626580f3001611a422786530d6239bc2e184c5094e216c76080c680df002c4848aa300de024c7d140779212243c0008a2712f625140cd897c80db000453e4035801604e4079400b8462262400580f300f2002c03b80fb01e601b46578035003d01b6005807701761d7448480f301f200d6234863d0b8201b40478555006903ee005807700fe02ec3ae890901e6170407c84d708d2344c2ce826a81f32a8c7d1895d0a5201ba01ac4d701ae00d4006840081770ab42348d3680ef03cc280800b8462262403b80bb130a32bc005807e80db024423484d7080a018c036400b895e002c4b840bb8462262403b80fb025a2614005807e80db135c140840500ca00e405d83430615002e3ae80f30baa23344ae8909154614a43c38313042e244445f8d21021629dc3f982e90fb20a3c4c6800b131e3c642da86ef184a03e2005c911117e242453b87170cce1dec0058cdb012211a41f983f70f1e1624243856100ba01b417d892f07c23d5c32c40fb931203ec257898481f71d744848aa312ba01bc592807e80df01bc000897281f323ec07c886d08ae220c11d8b4e81f331041ac80f880ef01dc07d80f282030a0423084d717a217d42e282db001e182a07dc4610706194c25f840909aa03ec48b8ddb0b8a003a07fc545005101de05580f30caa0e0c25f8abf02e61b4c03b8819005218640e8860c81f7118426181e7122e2c7a07cccdf0fc903d6265846681e7001c1184005800a1572075c0050ae5039e00284e480ab001402a40e5800a38d2070c0051a75037e0028edc81b7001476f40d9800a23ba06ac00504b1034e0028bd681a300146c940c3800a3bfa05dc00518b902ce0028b30815700140fd406f800a2692033c00513b5017e00289d080b300142af402f800a0cd2010c00512b1007e0028982800f262c002801f165a007c4c6802f000e2574002899500b211cc230802080b318a43ad8909154631044c4402193120014314875b12122a8c2d688cb009224cc010888d0fda21043f48805120e243c51384770fca00046e087e7112e21342b387a50f52308c4c789710dba0ce408781e90ef631d4140805900ce02cc4a3809101560c2c38e805500c90166002800112e20a043bd889900de016404883471a72017a059c45b0a360f5427740678e8a07740338a5c810f135c2a086b504ad01be28d82e280cf05b40b1853517c20d343df40638b3a013e1ef82fa805f007c03f8b1d00fe00bc003804f0c521d6c484857f08e6018c231851312ba00041468971131e135c00d80910a1a14442b0853b07c21ea401c8f570415018e314875b121e289c2d687e71212232c55180490afe11cc021895d12e20a34427898f0b7604242b58ec118ea02ac1cb404f803e2632024c6ab0f0a084c2f340438c521d6c4878a271212010418e882280832a8c22f86290b5a1f9c49985bb19663022017c07f12ba007c0178b1d003e2a4c484894f121e289c3e98007131a251c00284bd08c224cc6e08717154611e400088cb02da2e4429a868d06ce25c43bd806708ee284c08488451d82097c20e81c7072e06441a08113092900be03f801f0afe001c239802f13f62f9c4a78a93114e24241468952805f27ec00f894f12ce25a44a18bb90eb6299c3d280d3121206540c988cb15461fcc72388b70f0a28e43d382eb1115007e003895d010e00bc05d80410166010c23980d1174e27b4024852d121214bc55187d511ca0084446801f131d012631989ed12120a344c74041817600bc043871712ba001c03180c30eb6242455187d5009e01bc02089b512f2310447289b509961d6c4848aa300923d5c387821b0f5231d419c856f06160c4c03887850a5a1a3450a810900f50106037804f12ba021c05d80630eb6242455187d511961c5c061802f0d3e01043c283210fd221e43ad890911962a8c020800708c611cc0248c130a96380a037c005009e257404380bb00c61d6c4848aa30faa232c38b800708e63bec54b8f65188214b43f4887901a21d6c48488cb00de05b4609404f8176001c017808712ba11cc4c5857f00c61a7c02740bb800a001c0178087139227b448488cb0fe602ec0598043000a021c38b8f1d005e27244f6890911961fcc05d800708c601242a540bb800a272438b89d703ca23444798b6b18b608ec20d83e9022a0faa059c02f007501ee26b80b2805f021c4ae800708e600bc03d80bb01aa26d42b18b6b0086270a06acba7019f146c4c440bb80c61d6c4848aa3109e1f5405d875b122222fc48480c1136a284c28d85631782134c303871b042102ee59580ba80f7001401780870e2e001c4df8bc10dba3b6c4eb80e7000a26fc2b187171e3a31d403d80ae81831a942918ba0805f))) (q (q (ReplayFast.packedGroup 6 0x1724046409780020b4c06e408d8062033c004803b02e20b5c3ad890915460dbc4c58ec901131a7c0684031801200c40578009013a00c2030c00104f20b4c32782b9181e3ce474281a901ba07844588301024a0224072858d0bb900c6067800908c603d416b875b12122a8c1b7851501d627ec4c780010012118c0758eb7012e0234165836700c200c2075c0eb000103d6000827905a6193c15c8cc11e720374153817f01ca065c01740f3872a06046ae40eb89961372057c0eb000209e474c8c3a813b1184531803f013a3a4405740ed8a16009a071c0010b82327206fc00103520b4c0d340cf819e086400440cf8002033c05580090c8e0e542c78c4316de02b40e0875d12122a8c1208ec90b8227bc34682650b79033e022800880e31d6c5528abc80db11540dc4059819e0dba015cebf0001002603f898d001201644b88991124e27c2004c98d00b200ac004807100d903162168ada80db00044b8898f130a03840368631128e282416f8313125e12cc4fe40718056002402c898f0dde2f0409c89888013000438b8059005617543338b0501da25c44c2894701c21154318807117421d6c18d831d12122b1c66d83ed01c6037c37d80c505de00243fa40ed99d200aa03cc99d096624e202cc98d00b215fc01580e900f218c400084c5014e0b6c05f894680f31d6c4878a27055e263c2da8b4b1aaa1f9c3434059931a01e4015846901d203b43128631128e00040c180bf1412124416f80d30c0a1d24061810301ee01640ac40ed805603a44c6807912e226244c789850a5201b203cc02b00f2028631280a081d311a42e184cb011d039e0008183162502a61be89548143000426a86d5081101e603c802a811f2f4c000407980020e0c55f8409011e0eac28a807880df001455680ed153d00ae015807e808702a426580a1011614cc624402b93162634015857f0c521d6c484893312e2010c03789fb00e6010c2bf86290eb62424499806f0d1a02862658469098a216c12a80a71d820e441c68ac51ecd01be314875b1212232c2d68aa30092241c5d087851c8e0c74050836b0fca0edc139402b80fe00ac073894f152626344c5890915463b24355890f144e01ba073c02b025a1d74484890f144e26344c5862915463b244c5898d017b1aac037c97100de2622015c02b00fd0296000817f02ea38ac1bc402b92e200ac4c68043131500ae015809788c212f42898581091e14e442d82551de2143418284cb17ca0f641af408f8a820672015c07f0026001c00ac00100ea0da2009c001017a001e4c6898b12e2262449786291b8a24244878aa3144e117c037400585160006118895d00fe076c0038013000a26440008639128e002e2e081708003076c00289910eb624245518015130a00044b888970026001c2e0802b01c2002c55684550f062ebc49783130d1a263c3bd801311820a04218890d03fa26240e085d68057076c3ad8909000225c426b8281000e180c009401583b6001c2808013846201fc0ed895d01d2004c4f8898c802703a40158013131a15fc535862d12122a8c3ea890f11ea00044c28d9f014a0052015c1db000e00ac07980f48057004c0ed8007000a025a009c2310056023c03f8303055a1d7448480e705d226344ae82ad060603a44c4875d12122a8c3ea8c410025023e18180070056023c07acabf081204146dd8ddb001d023e1818007000a023a015c98901ea2f0401540f5800a32ea079ccf10ac2001466340e9800a2642073c07f12ba000407c897680ef1dec23485390c8a01dc32e40df867a3022063c2371646031a05dcc290175031e1ca864116de0d9428340bb9afe266200ac6e50029002e22a800a816f0a042308bc6814b1f544858d9f1425028e00d80f50071025e25e8126812712b40938222811f12fc0934013802629aa03bc46908b1004e3ae88e5121e289c47a862d0dca2b740748567142621b443e8012800b08c40ed80048083010418e8c1680df2a8c67f88ed08ed00d628d89988067194c25f840907062afc08283c50896039a005c51f16f9001607980050c7a002c0198577014600d202ac34317d500d622784c5072a0ac473e4033811e03ca002c0050461007e3bd85c30d62194c54e8b9b17a20ddc0e0850f07c6315a002c00b01e601bc00f80350126001413f8033013a0d0c6504005898a04e4329844f0aee00cc0988385012e23142d084a9000a015403b81d50746230c54e86010b8e0802049c4c50502216c04e83431506070203cc68d174101de1d88443016d01be4ae800b01e600d4037807f00ee147c22a8b7d125d01de09c898480df2634079800b098a007c0378281013210b401c8341033e0b1467782530ac2043406f406f81e6002c01a80a5098a04e400f898500de1d6c3188281013210b401c8341033e0b1467782530ac204340f7406f85d224244878aa3144e35fc4a3868d0336263c2e1877b00de3b04594403d8da619541e685c30e71007e118807f0016007c28a8035007a2572036c75b174201c4487831d144e1bec11e403d81e604e42bf897104da01b418c8ba9115a19c448f892302c201bc157856b00ee15a44c686fb007a1fd203bc4b3130900f644d8809063209b401e84b90fde0b042dc814a80df194c581401f92ba002c00f80f3027225c403f800112121d74016c02d1309007e079800b0272) (ReplayFast.packedGroup 6 0x3c008804918be0102023c00f0086001c23184d7009a01245e880d30a820272021c00f049e001a00ac00f0022010c00a80ad0eb224245518f6501c2003c01d8011008e010c4fd800f002a02b43ac890915463d9446580d51d9a31ac1b3800708d2135c3238059072a03cc74786210776111456d4013928e262c009898e8093118c26b808f0b3603ac2e5856f0245011e06f800e8087310c007401781ae191c724809b1b4e0e3c2b74015808a003a009c0470179003e039800f002e004a007c057001e00540244017801e2f9c4fd800705d21d64013890911962a8c3f98f650a4614940214015801e2f9c4fd8015002212b462f898b08c2005a009c015001e27ec0098049000e135c00882ad0116145462f80ca8027003c0098049802a004462f898b0ebe24244658aa317ce27ec00a800705d2032c0138049082a03c405e401388c6001c26b800f17ce27ec00a801118be004c289808a802712b400880170315003e039800f0026015c004898480af00440164023802201e2009c0070ef60244009807700de07d4067401388d2004400782ad0025003e00a8007004611843bd801100ea1a5c0348c65001e016c0668056804711843bd8075010e024404e83fd019e01940fa80fe802b008c0398063002a001c03a804d00da1d644848a771546261454f8aad00ba0c4c03e406d800e01341dc807500aa00e4008806d0559018e003809108d21dec03a804d00aa1014031803880131d644848aa30a3e00243c14043817a012410489c113863b9464240418a2a2e82004c4550a3e001c174875909ea2efc484821707ee002200ac0150047262c026800700ea263c4c680b306a5005e5d0875b0a2a242405a848e802b001c230877b00ea013400b8bd100d2173c08482bf01ee0bf2008c011000e008c021806700ea335419c8a6b002a017a002c005129100d601a80a880230104008408181123b32008c015002101ee346807b06e1005641580a480230044011800700ea010c66a8339075a288a008c0f90022008c0a8800700ea036c06c8529095e1d6414a84f512120c4c55187830d1a010c0528099020604740d98155075e10c2008c00700ea020400a4005800a0042000c9030001015e02b8000821319ac000410794120002082c2930001040e128800081f72c1400040f985be000207bc117000103d60e5800081df279c00040ed8be60002075c92d0001039614b800081bb0f0400040bf817e0002069c1ad0001014e0298000815b02b400040cf94e20002063c2b70001031624880008187329400040bd800a18d2059cda9000102c679d8000815f3a1400040ab9d120002053c8b3000102966ee8000813f0014725409d9ace000204bcafd000102565ea8000810b0a8400040838556000203ec2a7000101d613d800080df0c940004061864e0002028c17d0001013e0c18000809b0b4c000404385aa0002011c007004600041a78b9b0ca1008e03f80230083001c00082d504f6377466a809900aa031201ec9490c6e266a011c03d0082000438b8007009a008c323813d0085008e04f894f0046000c4c2402380020b54003827b19aa0eb419c8f170045013600082d505ca001a021c2c906860252020c00105aa001c13d8cd501da395a01ec00106ae0472017c75d154a3d9200bc00102ea0a1a009c007012210140098001000e135c0488b7906720d0c3d480390ac2013a009c0010eb22424551800709ae0c4c6b384f509821ad428a8256801329dc551806e800f004c004801718be014400340138012005c03f8c5f058e00bc00940078002002400b8c5f000e166403940178002002400b8041007a0b1c0c1827915fa001c05f85c319620b0c5a040418002001c0398e891d0a22c445d8084807b0004077800700c201ca00bc007002e000416f800700e500d63168e80806325241678930804f246c3ac4007800209e40038009058e037c62f8cd504a237744588bf7035e070404c8aa90061001e00482c7000e009c62f802f800209e403a825106c202642648f33054a35441a2811b074e1294254807d01860ea4059849a804f01fc0008027000e09e400482c7050600bc32a802b1412060c24888b30b460b6c06180d30206069425880290cc20e8c0ef402f931a00d4000800705062634013803d005a1d64484890f1546289c017403d8012263401e8759121e289c02184c5131e3d0c12a403d800211a41418279058e12b442d80a7008604fc4c78bb51cf500d6314898a804f002400382c7004d00be4b880411315009e000846104f212f442d846d014a0a94017826303ae06840d28396800f01fc00380138002002462f8279058e005403a825106c22fdc01380350106004c24584110549004e041894f0099001e03f8001015609e400482c70026001c0158a0909220d3c2d180c30206069401782630079001e08e8006809b1d64484890f1546289c4c6804d017a262a009c0010782004a040c0810001023629d821480db000409f842c80b30e54234855506210026004807e809b03843c1403f8d1a01b201ac51f006900c600083611bba06bc56d8ccb1e61002600480310c8217041ca861f0576031a018c0cf006200fc058803f0062033c026403f811a033c004809705ae1d6c4848aa3007e0162046c001011a00c40678009016211a41208d37123e02b43e8408d8012)) (q (ReplayFast.packedGroup 5 0xa004c00b001200040ab898a8017002c001400981be000e0018001000e002402f862d0c62019c07280208013000c0008009001e00d41708013001a005448f8aad0626041a00ac8a1153e0174062400d801e000c0008035000e003400a851d003d00560038015003f02740834015800e135c0008625070203bc21980e70e9e17142b784030a21004e000803500060044011862d012500360018001001e00d4027800905c20044003807506660ab4294800d0eba27f4466890906261a3453b8083041a039a007c00106b6000c07280068013000c002c0a10001000e00080b91315000603f80050022001c03a8001058e002400180010022263462f8013001e00142e180be80270014163800700ea004462f804f012e00ac07d8cb1176a263a006c01118be001c163804f00a603947a5800e801303b462f400380020014008867318bd0006000800d0026000c009800d0e2e00544c24003800603043ad890f11ea2424551800705d200246198baf0dc203c400f400380062682004c75b12122a8c008800705d2274c49d899f01822ab40048d7e801b00340008005004a00b6003807509ae170404a84f100a206bc0af81f70c8218ea012c005000e005e31e84d70b8201d404a84f100a206bc5b78a41002e18740308bfd0615007e10780bc8013002404f40018002001200ec00b0b8218f437f804b153a0e7430d4019800e1dec04a84f1035e030a009c00d0a020012001c0110446000a006c00d000a0004007c98d131e06ec4c840018022001c03a80b700022f1c35d81c1013a029c06182b314e900360068005001e1c5c0028007002600562398011005a000a009c07509ae11a432685f50b8a0b6c2b7805b01ca0414042824507fa12ea006c985000a001c06e81010272004400c8033000900062e1877b01d22f440e0850f001a00040128c56801f001c00f80e880071d6c4848aa314ee001c174851f08aa2ab40018ba1158612241fb809e80131154259806a800b01fc0078011002a004c056875912122a8c01c80091eca007428f8004803b00440078013015a1d644848aa300123d9400a87f3003900c626b807501f9009e26b807507fa0234286401d800e135c234803b0a2a035406880371d99002601c80150022003c00980ad003a0024002c031133600144d0401d802600540038011001e02b4020802706260072020c0070ef6004400780ad0d1a01ec46080d706862e342fc831309e213d428a80a30101004e01c8041008627ec00a8011000e0ba462f875b174201c448485250a46232c0094039801e001c03a804d015e02ac1dc8055067200e41cd82468083010c023800713f6) (q (ReplayFast.packedGroup 3 0x1fc00180010c4a0044004800b018e17040028c5f0eba242453b8aa3000e147c01f8782800f002c0038003003200b2002c007000a002417a8000800f0024008800b0006001462f80c7000e00743ae89091546005c000862501c6170403a8b9b05920e4c04e80290686032427b805116de03d40a78c0d01620e741cf868d023202ea002c0050017002400082d70006004400589fb001e02b401e8c5f119a3144017800d0626145428f80030002189400380130b9a00c406b82c88027000c0008625000e13c400d80270592172c2b7400d801a0002007c00900020b5c0228002801b26d431b894c8017002400082d71886) (ReplayFast.packedGroup 0 0x462)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446607 : (runProg 6 (evenMask 217) (s2446607,get4 s2446607 0) p2446607).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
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
  intro h32 h58 h59 h61 h63 h64 h91 h96 h100 h107 h122 h127 h191
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have good : Claims4 f s2446607 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3412,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1053 u69 69),(R u70 Z1940 70),(R Z2591 u122 122)⟩,⟨⟨Z463,Z3651,Z463,Z463⟩,(R u121 (R u91 Z1255 91) 121),(R Z2140 u58 58),Z2747⟩,⟨⟨(R u70 Z674 70),Z3840,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1460,Z2311,Z2835⟩,⟨⟨Z884,Z4087,Z884,Z884⟩,(R u100 Z1731 100),Z2436,Z3158⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3477,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1095 70),(R u7 Z1977 7),(R Z2645 u123 123)⟩,⟨⟨Z538,Z3710,Z538,Z538⟩,Z1307,(R u107 Z2214 107),Z2765⟩,⟨⟨(R u71 Z726 71),Z3877,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1500,Z2336,(R Z2881 u64 64)⟩,⟨⟨(R u91 Z926 91),Z4119,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u100 Z1828 100),Z2483,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3524,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1129 7),(R (R Z2033 u8 8) u36 36),(R u100 Z2676 100)⟩,⟨⟨Z590,Z3763,Z590,Z590⟩,(R (R u91 Z1372 91) u123 123),(R u107 Z2252 107),Z2788⟩,⟨⟨(R u1 Z802 1),Z4030,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u91 Z1571 91),Z2360,(R u57 Z2926 57)⟩,⟨⟨Z967,Z4147,Z967,Z967⟩,(R u100 Z1849 100),(R u121 Z2516 121),Z3318⟩⟩,⟨⟨⟨Z425,Z3595,Z425,Z425⟩,Z1196,(R u121 (R u107 Z2093 107) 121),(R u100 Z2692 100)⟩,⟨⟨Z633,Z3806,Z633,Z633⟩,Z1416,Z2268,(R u63 Z2808 63)⟩,⟨⟨Z845,Z4054,Z845,Z845⟩,(R u65 Z1681 65),Z2382,(R (R Z3078 u58 58) u64 64)⟩,⟨Z1004,Z1895,Z2557,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3425,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1065 6),(R u70 Z1947 70),Z2595⟩,⟨⟨(R Z473 u66 66),Z3666,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u121 Z1261 121),Z2150,Z2751⟩,⟨⟨Z686,Z3859,Z686,Z686⟩,Z1476,Z2323,Z2844⟩,⟨⟨(R Z894 u66 66),(R (R Z4094 u32 32) u96 96),(R Z894 u66 66),(R Z894 u66 66)⟩,Z1746,(R Z2456 u64 64),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3495,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1102 70),(R u71 Z1993 71),Z2649⟩,⟨⟨Z552,Z3727,Z552,Z552⟩,(R Z1319 u122 122),(R (R u107 Z2221 107) u123 123),Z2770⟩,⟨⟨(R u71 Z732 71),Z4015,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1514,Z2341,(R Z2885 u64 64)⟩,⟨⟨(R u91 Z933 91),Z4133,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u100 Z1832 100),Z2487,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3560,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1146 71),(R u100 Z2048 100),Z2680⟩,⟨⟨Z609,Z3775,Z609,Z609⟩,Z1389,(R u107 Z2256 107),Z2793⟩,⟨⟨(R u1 Z811 1),Z4037,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u1 Z1644 1),Z2365,(R u121 Z2939 121)⟩,⟨⟨Z975,Z4151,Z975,Z975⟩,Z1857,(R u121 Z2525 121),Z3323⟩⟩,⟨⟨⟨Z433,Z3606,Z433,Z433⟩,(R (R Z1214 u72 72) u96 96),(R u121 (R u107 Z2102 107) 121),Z2704⟩,⟨⟨(R u6 Z644 6),Z3823,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1428,Z2283,Z2813⟩,⟨⟨Z856,Z4058,Z856,Z856⟩,Z1698,(R u63 Z2396 63),(R (R Z3099 u122 122) u123 123)⟩,⟨(R Z1028 u5 5),(R u6 Z1912 6),(R Z2565 u58 58),Z3375⟩⟩⟩,⟨⟨⟨⟨Z141,Z3441,Z141,Z141⟩,(R u6 Z1073 6),Z1952,(R Z2618 u59 59)⟩,⟨⟨(R u91 Z503 91),Z3689,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1277,Z2165,Z2755⟩,⟨⟨(R u7 Z701 7),Z3863,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1480,Z2327,(R Z2856 u127 127)⟩,⟨⟨Z898,(R (R Z4098 u32 32) u96 96),Z898,Z898⟩,(R u107 (R u100 Z1777 100) 107),(R Z2461 u64 64),Z3198⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3505,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1113 7),(R u71 Z2000 71),Z2656⟩,⟨⟨Z556,Z3746,Z556,Z556⟩,(R u91 Z1351 91),Z2236,Z2780⟩,⟨⟨Z772,Z4021,Z772,Z772⟩,Z1526,Z2346,Z2896⟩,⟨⟨(R u91 Z942 91),Z4137,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u100 Z1836 100),(R u57 Z2496 57),Z3302⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3568,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1153 71),(R Z2061 u72 72),Z2684⟩,⟨⟨Z616,Z3784,Z616,Z616⟩,(R (R Z1400 u27 27) u32 32),(R u100 Z2260 100),Z2800⟩,⟨⟨(R u65 Z826 65),Z4042,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u1 Z1653 1),Z2369,(R u121 Z2943 121)⟩,⟨⟨Z989,Z4156,Z989,Z989⟩,Z1869,(R u121 Z2532 121),Z3333⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3613,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u57 Z1226 57),(R u121 Z2109 121),Z2719⟩,⟨⟨(R u6 Z653 6),Z3827,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1439,(R Z2301 u61 61),Z2818⟩,⟨⟨(R Z866 u2 2),(R (R Z4077 u32 32) u96 96),(R Z866 u2 2),(R Z866 u2 2)⟩,(R (R Z1716 u2 2) u36 36),Z2410,(R Z3104 u122 122)⟩,⟨Z1035,(R u6 Z1920 6),Z2571,Z3382⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3456,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u70 Z1086 70),(R u7 Z1968 7),Z2627⟩,⟨⟨(R u107 (R u91 Z510 91) 107),Z3701,(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,(R Z1293 u58 58),(R Z2169 u122 122),Z2760⟩,⟨⟨(R u71 Z717 71),Z3873,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1488,Z2331,Z2860⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4115,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R u107 Z1786 107),Z2469,(R Z3206 u122 122)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3512,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1122 7),Z2011,Z2665⟩,⟨⟨Z577,Z3757,Z577,Z577⟩,(R u91 Z1360 91),(R (R Z2245 u36 36) u43 43),Z2784⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z4026,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,Z1534,Z2356,Z2907⟩,⟨⟨Z954,Z4142,Z954,Z954⟩,(R u100 Z1845 100),(R u57 Z2503 57),(R (R Z3313 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3583,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1163,(R u57 Z2074 57),Z2688⟩,⟨⟨Z625,Z3799,Z625,Z625⟩,(R u91 Z1409 91),(R u100 Z2264 100),Z2804⟩,⟨⟨(R u65 Z834 65),Z4046,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u65 Z1673 65),Z2377,(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨⟨Z1000,Z4162,Z1000,Z1000⟩,Z1880,Z2545,Z3341⟩⟩,⟨⟨⟨Z454,Z3635,Z454,Z454⟩,(R u121 (R u91 Z1246 91) 121),Z2126,(R Z2726 u61 61)⟩,⟨⟨(R u70 Z667 70),Z3833,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1453 u61 61),Z2305,(R u63 Z2823 63)⟩,⟨⟨Z876,Z4083,Z876,Z876⟩,Z1724,(R u107 Z2419 107),(R u121 Z3148 121)⟩,⟨Z1043,(R u6 Z1925 6),Z2583,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3413,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1057,(R u70 Z1941 70),(R Z2592 u122 122)⟩,⟨⟨Z466,Z3661,Z466,Z466⟩,(R u121 (R u91 Z1257 91) 121),(R Z2141 u58 58),Z2748⟩,⟨⟨(R u70 Z676 70),Z3841,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1462,Z2315,Z2836⟩,⟨⟨Z886,Z4088,Z886,Z886⟩,(R u100 Z1733 100),Z2437,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3479,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1097 70),(R u7 Z1978 7),(R Z2646 u123 123)⟩,⟨⟨Z540,Z3713,Z540,Z540⟩,Z1312,(R (R u107 Z2217 107) u123 123),Z2766⟩,⟨⟨(R u71 Z727 71),Z3878,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1502 u32 32),Z2337,Z2882⟩,⟨⟨Z928,Z4120,Z928,Z928⟩,(R u100 Z1829 100),Z2484,(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3545,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1130 7),(R (R Z2034 u8 8) u36 36),Z2677⟩,⟨⟨Z596,Z3767,Z596,Z596⟩,(R (R u91 Z1373 91) u123 123),(R u107 Z2253 107),Z2790⟩,⟨⟨(R u1 Z804 1),Z4032,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u91 Z1572 91),Z2361,(R u57 Z2927 57)⟩,⟨⟨Z969,Z4148,Z969,Z969⟩,(R u100 Z1850 100),(R u121 Z2519 121),Z3319⟩⟩,⟨⟨⟨Z427,Z3596,Z427,Z427⟩,Z1202,(R u121 Z2096 121),(R u100 Z2693 100)⟩,⟨⟨(R u6 Z635 6),Z3813,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1417,(R u100 Z2269 100),Z2809⟩,⟨⟨Z847,Z4055,Z847,Z847⟩,(R u65 Z1682 65),(R u63 Z2385 63),Z3095⟩,⟨Z1022,(R Z1900 u69 69),Z2560,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3427,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1067 6),(R u70 Z1949 70),Z2607⟩,⟨⟨Z474,Z3668,Z474,Z474⟩,Z1269,Z2154,Z2752⟩,⟨⟨(R u7 Z694 7),Z3860,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1477,Z2324,Z2845⟩,⟨⟨(R Z895 u66 66),(R (R Z4095 u32 32) u96 96),(R Z895 u66 66),(R Z895 u66 66)⟩,(R (R (R Z1768 u3 3) u36 36) u43 43),(R Z2458 u64 64),Z3192⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3498,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1103 70),(R u71 Z1994 71),Z2651⟩,⟨⟨Z553,Z3733,Z553,Z553⟩,(R Z1320 u122 122),(R (R u107 Z2222 107) u123 123),Z2771⟩,⟨⟨Z752,Z4016,Z752,Z752⟩,Z1516,Z2342,Z2888⟩,⟨⟨(R u91 Z935 91),Z4134,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u100 Z1833 100),Z2488,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨Z391,Z3563,Z391,Z391⟩,(R u71 Z1148 71),(R u100 Z2049 100),(R u100 Z2681 100)⟩,⟨⟨Z610,Z3776,Z610,Z610⟩,Z1390,(R u107 (R u100 Z2257 100) 107),Z2794⟩,⟨⟨Z814,Z4039,Z814,Z814⟩,(R u1 Z1647 1),Z2366,(R u121 Z2940 121)⟩,⟨⟨Z976,Z4153,Z976,Z976⟩,Z1858,(R u121 Z2528 121),Z3325⟩⟩,⟨⟨⟨Z434,Z3608,Z434,Z434⟩,(R (R Z1215 u72 72) u96 96),(R u121 (R u107 Z2104 107) 121),Z2707⟩,⟨⟨(R u6 Z647 6),Z3824,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1430,(R Z2297 u61 61),(R u63 Z2814 63)⟩,⟨⟨Z858,Z4059,Z858,Z858⟩,Z1701,(R u63 Z2398 63),(R (R Z3100 u122 122) u123 123)⟩,⟨Z1031,(R u6 Z1914 6),(R Z2567 u58 58),Z3376⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z3443,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,(R u6 Z1074 6),Z1958,(R Z2619 u59 59)⟩,⟨⟨(R u107 Z504 107),Z3690,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1286,(R Z2166 u122 122),Z2756⟩,⟨⟨(R u7 Z704 7),Z3864,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1481,Z2328,(R Z2857 u127 127)⟩,⟨⟨Z902,(R (R Z4099 u32 32) u96 96),Z902,Z902⟩,(R u100 Z1778 100),Z2464,Z3199⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3506,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1116 7),(R u71 Z2002 71),Z2658⟩,⟨⟨Z561,Z3749,Z561,Z561⟩,(R u91 Z1353 91),Z2239,Z2781⟩,⟨⟨Z778,Z4023,Z778,Z778⟩,(R Z1528 u96 96),Z2348,Z2897⟩,⟨⟨(R Z947 u67 67),Z4138,(R Z947 u67 67),(R Z947 u67 67)⟩,(R u100 Z1837 100),(R u57 Z2497 57),Z3304⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3569,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u71 Z1155 71),Z2064,(R u100 Z2685 100)⟩,⟨⟨Z618,Z3786,Z618,Z618⟩,(R u91 Z1403 91),Z2261,Z2801⟩,⟨⟨(R u65 Z828 65),Z4043,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u1 Z1655 1),Z2371,(R u121 Z2944 121)⟩,⟨⟨Z991,Z4158,Z991,Z991⟩,(R Z1874 u5 5),Z2537,Z3335⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3620,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u57 Z1234 57),Z2117,(R Z2721 u61 61)⟩,⟨⟨Z656,Z3828,Z656,Z656⟩,Z1440,(R Z2302 u61 61),Z2819⟩,⟨⟨(R Z868 u2 2),Z4079,(R Z868 u2 2),(R Z868 u2 2)⟩,(R (R Z1717 u2 2) u36 36),Z2412,(R u121 Z3136 121)⟩,⟨Z1037,(R u6 Z1921 6),Z2574,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3469,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1089 70),(R u7 Z1973 7),(R Z2641 u123 123)⟩,⟨⟨(R u107 (R u91 Z516 91) 107),Z3703,(R u107 (R u91 Z516 91) 107),(R u107 (R u91 Z516 91) 107)⟩,(R Z1294 u58 58),(R u107 Z2198 107),Z2761⟩,⟨⟨(R u71 Z720 71),Z3874,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1490,Z2332,Z2862⟩,⟨⟨(R (R Z923 u3 3) u27 27),Z4116,(R (R Z923 u3 3) u27 27),(R (R Z923 u3 3) u27 27)⟩,(R u107 Z1789 107),Z2473,(R Z3207 u122 122)⟩⟩,⟨⟨⟨Z368,Z3517,Z368,Z368⟩,(R u7 Z1124 7),Z2013,(R Z2668 u36 36)⟩,⟨⟨Z578,Z3759,Z578,Z578⟩,(R u91 Z1365 91),(R (R Z2248 u36 36) u43 43),Z2785⟩,⟨⟨Z792,Z4027,Z792,Z792⟩,(R u63 Z1549 63),Z2357,Z2908⟩,⟨⟨Z956,Z4143,Z956,Z956⟩,(R u100 Z1846 100),(R u57 Z2505 57),(R (R Z3314 u96 96) u127 127)⟩⟩,⟨⟨⟨Z417,Z3589,Z417,Z417⟩,Z1176,(R u57 Z2081 57),(R u100 Z2689 100)⟩,⟨⟨(R Z627 u69 69),Z3801,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u91 Z1410 91),Z2265,Z2805⟩,⟨⟨(R u65 Z835 65),Z4049,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u65 Z1675 65),Z2379,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z1001,Z4163,Z1001,Z1001⟩,Z1883,Z2547,Z3351⟩⟩,⟨⟨⟨Z457,Z3641,Z457,Z457⟩,(R u121 Z1249 121),Z2132,Z2733⟩,⟨⟨(R u70 Z668 70),Z3835,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1454 u61 61),Z2306,(R u63 Z2824 63)⟩,⟨⟨Z878,Z4084,Z878,Z878⟩,Z1725,(R u107 Z2421 107),(R u121 Z3149 121)⟩,⟨Z1045,Z1926,Z2586,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3415,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1060 6),(R u70 Z1944 70),(R Z2593 u122 122)⟩,⟨⟨(R Z468 u66 66),Z3663,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u121 (R u91 Z1258 91) 121),(R Z2142 u58 58),Z2749⟩,⟨⟨(R u70 Z677 70),Z3854,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1471,Z2316,Z2838⟩,⟨⟨Z889,(R (R Z4091 u32 32) u96 96),Z889,Z889⟩,Z1736,Z2439,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3483,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1099 70),(R u71 Z1988 71),Z2647⟩,⟨⟨Z550,Z3715,Z550,Z550⟩,(R Z1317 u122 122),(R (R u107 Z2219 107) u123 123),Z2767⟩,⟨⟨(R u71 Z729 71),Z3879,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1512,Z2339,(R Z2883 u64 64)⟩,⟨⟨(R u91 Z929 91),Z4121,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u100 Z1830 100),Z2485,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3546,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1142 71),(R u100 Z2043 100),Z2678⟩,⟨⟨Z599,Z3773,Z599,Z599⟩,(R (R u91 Z1374 91) u123 123),(R u107 (R u100 Z2254 100) 107),Z2791⟩,⟨⟨(R u1 Z806 1),Z4034,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1584 u96 96) u127 127),Z2362,(R u57 Z2928 57)⟩,⟨⟨Z972,Z4149,Z972,Z972⟩,(R u100 Z1851 100),(R u121 Z2522 121),Z3320⟩⟩,⟨⟨⟨Z428,Z3598,Z428,Z428⟩,(R (R Z1210 u72 72) u96 96),(R u121 Z2098 121),Z2695⟩,⟨⟨(R u6 Z638 6),Z3816,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1421,Z2276,(R u63 Z2811 63)⟩,⟨⟨Z849,Z4056,Z849,Z849⟩,Z1687,(R u63 Z2390 63),Z3096⟩,⟨(R Z1025 u5 5),(R Z1901 u69 69),(R Z2562 u58 58),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3434,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1069 6),(R u70 Z1950 70),(R Z2615 u59 59)⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3670,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,Z1274,Z2161,Z2753⟩,⟨⟨(R u7 Z695 7),Z3861,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1478,Z2325,(R Z2853 u127 127)⟩,⟨⟨(R Z896 u66 66),(R (R Z4096 u32 32) u96 96),(R Z896 u66 66),(R Z896 u66 66)⟩,(R u107 (R u100 Z1774 100) 107),(R Z2459 u64 64),Z3193⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3500,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1105,(R u71 Z1997 71),Z2652⟩,⟨⟨Z554,Z3735,Z554,Z554⟩,(R Z1321 u122 122),Z2223,Z2776⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z4018,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,Z1517,Z2343,Z2890⟩,⟨⟨Z937,Z4135,Z937,Z937⟩,(R u100 Z1834 100),(R u57 Z2490 57),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3564,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1150 71),Z2051,Z2682⟩,⟨⟨Z612,Z3778,Z612,Z612⟩,Z1391,(R u107 (R u100 Z2258 100) 107),Z2796⟩,⟨⟨(R u65 Z821 65),Z4040,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u1 Z1649 1),Z2367,(R u121 Z2941 121)⟩,⟨⟨Z977,Z4154,Z977,Z977⟩,Z1860,(R u121 Z2529 121),Z3328⟩⟩,⟨⟨⟨Z437,Z3610,Z437,Z437⟩,(R u57 Z1223 57),(R u121 (R u107 Z2106 107) 121),Z2712⟩,⟨⟨(R u6 Z650 6),Z3825,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1431,(R Z2299 u61 61),(R u63 Z2815 63)⟩,⟨⟨Z860,Z4060,Z860,Z860⟩,Z1710,(R Z2404 u43 43),(R (R Z3101 u122 122) u123 123)⟩,⟨Z1032,(R u6 Z1915 6),Z2568,Z3378⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z3445,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,(R u6 Z1076 6),(R u7 Z1965 7),(R Z2620 u59 59)⟩,⟨⟨(R u91 Z506 91),Z3696,(R u91 Z506 91),(R u91 Z506 91)⟩,(R Z1291 u58 58),(R Z2167 u122 122),Z2758⟩,⟨⟨(R u7 Z706 7),Z3866,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1486,Z2329,(R Z2858 u127 127)⟩,⟨⟨Z905,(R (R Z4100 u32 32) u96 96),Z905,Z905⟩,(R u107 (R u100 Z1780 100) 107),Z2466,Z3200⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3508,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1118 7),(R u71 Z2003 71),Z2660⟩,⟨⟨Z567,Z3754,Z567,Z567⟩,(R u91 Z1354 91),Z2242,Z2782⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z4024,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,(R Z1531 u96 96),Z2351,Z2902⟩,⟨⟨Z951,Z4140,Z951,Z951⟩,(R u100 Z1839 100),(R u57 Z2499 57),Z3307⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3570,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1156 71),(R u57 Z2070 57),Z2686⟩,⟨⟨Z619,Z3787,Z619,Z619⟩,(R u91 Z1404 91),Z2262,Z2802⟩,⟨⟨(R u65 Z830 65),Z4044,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1659 1),Z2372,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z998,Z4159,Z998,Z998⟩,(R Z1875 u5 5),Z2541,Z3337⟩⟩,⟨⟨⟨Z450,Z3632,Z450,Z450⟩,(R u57 Z1235 57),Z2122,(R Z2722 u61 61)⟩,⟨⟨(R u70 Z661 70),Z3829,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1450 u61 61),Z2303,(R u63 Z2820 63)⟩,⟨⟨Z873,Z4081,Z873,Z873⟩,(R u100 Z1721 100),(R u107 Z2413 107),(R u121 Z3137 121)⟩,⟨Z1039,(R u6 Z1923 6),Z2579,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3470,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1091 70),(R u7 Z1974 7),(R Z2642 u123 123)⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z3707,(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,(R Z1295 u58 58),(R u107 Z2203 107),Z2762⟩,⟨⟨(R u71 Z721 71),Z3875,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1491,Z2334,Z2863⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4117,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R u100 Z1826 100),Z2475,Z3208⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3519,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1126 7),Z2019,Z2674⟩,⟨⟨Z579,Z3760,Z579,Z579⟩,(R (R u91 Z1370 91) u123 123),(R u107 Z2250 107),Z2786⟩,⟨⟨(R u1 Z795 1),Z4028,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u63 Z1550 63),Z2358,Z2909⟩,⟨⟨Z963,Z4144,Z963,Z963⟩,(R u100 Z1847 100),(R u57 Z2506 57),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨⟨Z421,Z3591,Z421,Z421⟩,(R (R Z1184 u8 8) u32 32),(R u57 Z2083 57),(R u100 Z2690 100)⟩,⟨⟨(R Z628 u69 69),Z3803,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 Z1411 91),(R u100 Z2266 100),Z2806⟩,⟨⟨(R u65 Z837 65),(R (R Z4050 u32 32) u96 96),(R u65 Z837 65),(R u65 Z837 65)⟩,(R u65 Z1676 65),Z2380,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z1002,Z4165,Z1002,Z1002⟩,Z1886,Z2548,Z3352⟩⟩,⟨⟨⟨Z459,Z3644,Z459,Z459⟩,(R u121 Z1251 121),Z2135,Z2736⟩,⟨⟨(R u70 Z670 70),Z3837,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1457,Z2307,Z2829⟩,⟨⟨Z880,Z4085,Z880,Z880⟩,Z1727,(R Z2432 u127 127),(R u121 Z3150 121)⟩,⟨Z1048,(R u70 Z1935 70),(R Z2588 u122 122),Z3403⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3417,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u6 Z1063 6),(R u70 Z1946 70),Z2594⟩,⟨⟨(R Z469 u66 66),Z3665,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u121 Z1260 121),(R Z2143 u58 58),Z2750⟩,⟨⟨(R u70 Z679 70),Z3858,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1475,Z2317,Z2839⟩,⟨⟨(R Z892 u66 66),(R (R Z4093 u32 32) u96 96),(R Z892 u66 66),(R Z892 u66 66)⟩,(R Z1744 u66 66),Z2440,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3491,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1100 70),(R u71 Z1991 71),Z2648⟩,⟨⟨Z551,Z3725,Z551,Z551⟩,(R Z1318 u122 122),(R (R u107 Z2220 107) u123 123),Z2768⟩,⟨⟨(R u71 Z730 71),Z3881,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1513,Z2340,(R Z2884 u64 64)⟩,⟨⟨Z931,Z4132,Z931,Z931⟩,(R u100 Z1831 100),Z2486,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3550,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1144 71),Z2045,(R u100 Z2679 100)⟩,⟨⟨(R Z602 u5 5),Z3774,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1375,(R u107 Z2255 107),Z2792⟩,⟨⟨(R u1 Z808 1),(R (R Z4035 u32 32) u96 96),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1640,Z2363,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z973,Z4150,Z973,Z973⟩,Z1852,(R u121 Z2523 121),Z3321⟩⟩,⟨⟨⟨Z431,Z3602,Z431,Z431⟩,(R (R Z1213 u72 72) u96 96),(R u121 Z2100 121),Z2700⟩,⟨⟨(R u6 Z642 6),Z3817,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1427 u96 96),Z2280,Z2812⟩,⟨⟨Z854,Z4057,Z854,Z854⟩,Z1693,(R u63 Z2392 63),Z3097⟩,⟨(R Z1027 u5 5),(R u6 Z1909 6),(R Z2563 u58 58),Z3373⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3437,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1071 6),(R u70 Z1951 70),(R Z2616 u59 59)⟩,⟨⟨(R (R (R Z500 u3 3) u27 27) u43 43),Z3675,(R (R (R Z500 u3 3) u27 27) u43 43),(R (R (R Z500 u3 3) u27 27) u43 43)⟩,Z1275,(R Z2164 u122 122),Z2754⟩,⟨⟨(R u7 Z700 7),Z3862,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1479,Z2326,(R Z2854 u127 127)⟩,⟨⟨(R Z897 u66 66),(R (R Z4097 u32 32) u96 96),(R Z897 u66 66),(R Z897 u66 66)⟩,(R u100 Z1775 100),(R Z2460 u64 64),Z3194⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3501,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1110,(R u71 Z1999 71),Z2654⟩,⟨⟨Z555,Z3737,Z555,Z555⟩,(R u91 Z1350 91),Z2235,Z2777⟩,⟨⟨(R (R Z763 u8 8) u32 32),(R (R Z4019 u32 32) u96 96),(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,Z1525,Z2345,Z2893⟩,⟨⟨(R u91 Z939 91),Z4136,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u100 Z1835 100),(R u57 Z2493 57),Z3301⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3566,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1152 71),(R u100 Z2054 100),(R u100 Z2683 100)⟩,⟨⟨Z613,Z3780,Z613,Z613⟩,Z1395,(R u107 Z2259 107),Z2797⟩,⟨⟨(R u65 Z824 65),Z4041,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u1 Z1650 1),Z2368,(R u121 Z2942 121)⟩,⟨⟨Z986,Z4155,Z986,Z986⟩,Z1866,(R u121 Z2531 121),Z3331⟩⟩,⟨⟨⟨Z440,Z3611,Z440,Z440⟩,(R u57 Z1225 57),(R u121 Z2107 121),Z2713⟩,⟨⟨(R u6 Z651 6),Z3826,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1434,(R Z2300 u61 61),(R u63 Z2817 63)⟩,⟨⟨Z863,Z4061,Z863,Z863⟩,(R (R Z1715 u2 2) u36 36),(R u107 Z2409 107),(R (R Z3102 u122 122) u123 123)⟩,⟨Z1034,(R u6 Z1918 6),Z2570,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z3446,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u6 Z1077 6),(R u7 Z1967 7),Z2624⟩,⟨⟨(R u107 Z507 107),Z3699,(R u107 Z507 107),(R u107 Z507 107)⟩,(R Z1292 u58 58),(R Z2168 u122 122),Z2759⟩,⟨⟨(R u71 Z714 71),Z3868,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1487,Z2330,Z2859⟩,⟨⟨Z911,Z4114,Z911,Z911⟩,(R u107 Z1783 107),Z2467,(R Z3205 u122 122)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3510,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1120 7),(R u71 Z2004 71),Z2662⟩,⟨⟨Z575,Z3756,Z575,Z575⟩,(R u91 Z1356 91),(R (R Z2244 u36 36) u43 43),Z2783⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z4025,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,(R Z1533 u96 96),Z2353,Z2906⟩,⟨⟨Z952,Z4141,Z952,Z952⟩,(R u100 Z1841 100),(R u57 Z2502 57),(R (R Z3312 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3582,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1158,(R u57 Z2072 57),(R u100 Z2687 100)⟩,⟨⟨Z622,Z3789,Z622,Z622⟩,(R u91 Z1405 91),(R u100 Z2263 100),Z2803⟩,⟨⟨(R u65 Z832 65),Z4045,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u65 Z1670 65),Z2374,Z3052⟩,⟨⟨Z999,Z4160,Z999,Z999⟩,Z1879,Z2542,Z3339⟩⟩,⟨⟨⟨Z451,Z3633,Z451,Z451⟩,(R Z1237 u27 27),Z2124,(R Z2725 u61 61)⟩,⟨⟨(R u70 Z664 70),Z3830,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1451 u61 61),Z2304,(R u63 Z2821 63)⟩,⟨⟨Z875,Z4082,Z875,Z875⟩,(R u100 Z1722 100),(R u107 Z2415 107),(R u121 Z3138 121)⟩,⟨Z1041,(R u6 Z1924 6),Z2580,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3472,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1093 70),(R u7 Z1976 7),(R Z2644 u123 123)⟩,⟨⟨Z527,Z3708,Z527,Z527⟩,Z1306,(R u107 Z2209 107),Z2764⟩,⟨⟨(R u71 Z723 71),Z3876,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1499,Z2335,(R Z2880 u64 64)⟩,⟨⟨Z925,Z4118,Z925,Z925⟩,(R u100 Z1827 100),Z2482,(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3521,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1127 7),Z2025,Z2675⟩,⟨⟨Z580,Z3762,Z580,Z580⟩,(R (R u91 Z1371 91) u123 123),(R u107 (R u100 Z2251 100) 107),Z2787⟩,⟨⟨(R u1 Z798 1),Z4029,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1555 u27 27) u32 32),Z2359,Z2911⟩,⟨⟨Z964,Z4145,Z964,Z964⟩,(R u100 Z1848 100),Z2511,Z3317⟩⟩,⟨⟨⟨Z424,Z3593,Z424,Z424⟩,(R (R Z1187 u8 8) u32 32),(R Z2086 u43 43),Z2691⟩,⟨⟨(R Z630 u69 69),Z3805,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1415,(R u100 Z2267 100),Z2807⟩,⟨⟨Z840,Z4052,Z840,Z840⟩,(R u65 Z1679 65),Z2381,(R (R Z3076 u58 58) u59 59)⟩,⟨Z1003,Z1892,Z2551,Z3353⟩⟩,⟨⟨⟨Z460,Z3645,Z460,Z460⟩,(R u121 Z1252 121),(R Z2138 u58 58),Z2745⟩,⟨⟨(R u70 Z673 70),Z3839,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1459,Z2309,Z2833⟩,⟨⟨Z882,Z4086,Z882,Z882⟩,(R u100 Z1730 100),Z2435,(R Z3155 u127 127)⟩,⟨(R Z1051 u69 69),(R u70 Z1938 70),(R Z2589 u122 122),Z3408⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446607 ok2446607)
