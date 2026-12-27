import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s2314630 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141303419117745) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 3539327) (lf 11208532131) (lf 11208532131)) (lf 4094124077) (lf 122060220711062)) (node (node (lf 385041) (lf 3547567) (lf 385041) (lf 385041)) (node (lf 828759099802157192) (lf 15436144742) (lf 828759099802157192) (lf 828759099802157192)) (lf 106115691421857) (lf 1008928926708973774)) (node (node (lf 118207768879251) (lf 3473717) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226791) (lf 136350717116456) (lf 12819226791) (lf 12819226791)) (lf 127008023109831) (lf 130857387475110)) (node (node (lf 499741) (lf 3318163) (lf 499741) (lf 499741)) (node (lf 855785096552431766) (lf 138553498501216) (lf 855785096552431766) (lf 855785096552431766)) (lf 5302214727) (lf 132507057873101))) (node (node (node (lf 1597587) (lf 25233924152) (lf 1597587) (lf 1597587)) (node (lf 1026915284114751620) (lf 12483338298) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 139100906021021) (lf 1794139)) (node (node (lf 1695903) (lf 3293455) (lf 1695903) (lf 1695903)) (node (lf 102816082649251) (lf 12483436602) (lf 102816082649251) (lf 102816082649251)) (lf 9445602264933595480224) (lf 123709622460577)) (node (node (lf 10330320810210796666888) (lf 3277117) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 132504104607919) (lf 117660227125306) (lf 132504104607919) (lf 132504104607919)) (lf 114912455614601) (lf 8120999977)) (node (node (lf 4228112407) (lf 3539303) (lf 4228112407) (lf 4228112407)) (lf 8120639529) (lf 8781650092566125297862) (lf 8855504637150434525356))) (node (node (node (lf 581639) (lf 25636356158) (lf 581639) (lf 581639)) (node (lf 100617059377319) (lf 15704563818) (lf 100617059377319) (lf 100617059377319)) (lf 4362592303) (lf 8389353549)) (node (node (lf 3422740499) (lf 3277083) (lf 3422740499) (lf 3422740499)) (node (lf 7315234853) (lf 15704662122) (lf 7315234853) (lf 7315234853)) (lf 6778560579) (lf 7181459491)) (node (node (lf 7969822186296669536392) (lf 3342661) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3959840787) (lf 131954281152576) (lf 3959840787) (lf 3959840787)) (lf 113813212455107) (lf 61030076604459)) (node (node (lf 53328528793625) (lf 3441009) (lf 53328528793625) (lf 53328528793625)) (lf 136901614182553) (lf 8265082710607389065360) (lf 110620845065368920025317422))) (node (node (node (lf 237573) (lf 1157563658807279808) (lf 237573) (lf 237573)) (node (lf 3825541159) (lf 12214919222) (lf 3825541159) (lf 3825541159)) (lf 105015911309471) (lf 6510338127)) (node (node (lf 85771907383428) (lf 3309863) (lf 85771907383428) (lf 85771907383428)) (node (lf 3288719399) (lf 126454038577176) (lf 3288719399) (lf 3288719399)) (lf 56630687899719) (lf 15369543845)) (node (node (lf 120409073885339) (lf 3424597) (lf 120409073885339) (lf 120409073885339)) (node (lf 31339772698647) (lf 128657222615126) (lf 31339772698647) (lf 31339772698647)) (lf 630859) (lf 68727060930667)) (node (node (lf 123708011454617) (lf 3539321) (lf 123708011454617) (lf 123708011454617)) (lf 11584834534455804051482) (lf 1761367) (lf 7584211025)))) (node (node (node (node (lf 286727) (lf 9445818464107209818288) (lf 286727) (lf 286727)) (node (lf 1351717) (lf 1106053) (lf 1351717) (lf 1351717)) (lf 4362575917) (lf 136903762043081)) (node (node (lf 647175) (lf 3227913) (lf 647175) (lf 647175)) (node (lf 32438613270563) (lf 16107233392) (lf 32438613270563) (lf 32438613270563)) (lf 141300197744817) (lf 1004422578034032798)) (node (node (lf 100615985488019) (lf 3408183) (lf 100615985488019) (lf 100615985488019)) (node (lf 1450033) (lf 109963377180726) (lf 1450033) (lf 1450033)) (lf 1646665) (lf 6913040457)) (node (node (lf 10805813397) (lf 3490145) (lf 10805813397) (lf 10805813397)) (node (lf 3825655849) (lf 136354743648356) (lf 3825655849) (lf 3825655849)) (lf 7449862223) (lf 130307900350637))) (node (node (node (lf 73733) (lf 141303956054201) (lf 73733) (lf 73733)) (node (lf 30239724216359) (lf 13422862408) (lf 30239724216359) (lf 30239724216359)) (lf 1135012671898730668) (lf 12765570287405265141786)) (node (node (lf 139273) (lf 3162391) (lf 139273) (lf 139273)) (node (lf 837765199746654370) (lf 13422960712) (lf 837765199746654370) (lf 837765199746654370)) (lf 4765294659) (lf 1153045214564909216)) (node (node (lf 10330428900450345582600) (lf 3350935) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 132504104607913) (lf 126456320278586) (lf 132504104607913) (lf 132504104607913)) (lf 936859236700815496) (lf 7583899689)) (node (node (lf 10805829783) (lf 3359083) (lf 10805829783) (lf 10805829783)) (lf 66524816023577) (lf 101553310987325458780586000) (lf 1957999))) (node (node (node (lf 1630343) (lf 141304224751841) (lf 1630343) (lf 1630343)) (node (lf 127005338427555) (lf 16644087928) (lf 127005338427555) (lf 127005338427555)) (lf 4228341815) (lf 794653)) (node (node (lf 10134659219) (lf 3277089) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 16644186232) (lf 11611234469) (lf 11611234469)) (lf 97926681079912863791333380) (lf 6778806309)) (node (node (lf 32437673631771) (lf 3342663) (lf 32437673631771) (lf 32437673631771)) (node (lf 3422855189) (lf 119860189937736) (lf 3422855189) (lf 3422855189)) (lf 129206375243971) (lf 13355938164705535279146)) (node (node (lf 53330676293657) (lf 3391859) (lf 53330676293657) (lf 53330676293657)) (lf 1116994424628641944) (lf 712787) (lf 132507192058063))) (node (node (node (lf 9887797121271134814212) (lf 3219847) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89462576903014139050622984) (lf 12886007872) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 864796144030826654) (lf 6376087631)) (node (node (lf 47830433718291) (lf 3195179) (lf 47830433718291) (lf 47830433718291)) (node (lf 4228243499) (lf 138548666662936) (lf 4228243499) (lf 4228243499)) (lf 98530627489893313900199942) (lf 6913024071)) (node (node (lf 120409073868947) (lf 3408215) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638307581975) (lf 123159932829786) (lf 34638307581975) (lf 34638307581975)) (lf 893005) (lf 68726792478797)) (node (node (lf 8265006124671624741008) (lf 3391869) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 103916399583387) (lf 1540282755446358038) (lf 7584194609)))) (node (node (node (node (lf 9518817198302440767492) (lf 811059) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6778331173) (lf 1187973) (lf 6778331173) (lf 6778331173)) (lf 68723839311901) (lf 123709622395033)) (node (node (lf 9961593105864873607174) (lf 3244301) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831894059) (lf 16912539772) (lf 58827831894059) (lf 58827831894059)) (lf 141300197728441) (lf 1585320401457250336)) (node (node (lf 6715326495144419672198) (lf 3522871) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 62125695672361) (lf 125356540198966) (lf 62125695672361) (lf 62125695672361)) (lf 5436416069) (lf 7584145449)) (node (node (lf 1302559) (lf 3309923) (lf 1302559) (lf 1302559)) (node (lf 35737953558553) (lf 136354877866086) (lf 35737953558553) (lf 35737953558553)) (lf 14966989007) (lf 132507057823949))) (node (node (node (lf 1122437) (lf 208915598770236) (lf 1122437) (lf 1122437)) (node (lf 56628540203047) (lf 14630821978) (lf 56628540203047) (lf 56628540203047)) (lf 1564735) (lf 14899962010)) (node (node (lf 1187977) (lf 3375385) (lf 1187977) (lf 1187977)) (node (lf 3288703019) (lf 14630920282) (lf 3288703019) (lf 3288703019)) (lf 6644359235) (lf 6913040483)) (node (node (lf 119307280507017) (lf 3473729) (lf 119307280507017) (lf 119307280507017)) (node (lf 450611) (lf 138550948364346) (lf 450611) (lf 450611)) (lf 1663051) (lf 13282196226605524254760)) (node (node (lf 12819095707) (lf 3539307) (lf 12819095707) (lf 12819095707)) (lf 106115288719513) (lf 132505178595533) (lf 7584211023))) (node (node (node (lf 79791760605864921497911300) (lf 141304224555201) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486285992611741450374) (lf 1187847) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 4228309023) (lf 1024029)) (node (node (lf 1220629) (lf 3178789) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 100065759117336) (lf 12685025453) (lf 12685025453)) (lf 125907840344261) (lf 7315693637)) (node (node (lf 10404224882845128286226) (lf 3244363) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464596172407341076) (lf 128656283091016) (lf 11363464596172407341076) (lf 11363464596172407341076)) (lf 129207314800843) (lf 130307900137643)) (node (node (lf 88521357631641) (lf 3539315) (lf 88521357631641) (lf 88521357631641)) (lf 34638710399003) (lf 6107619411) (lf 1080995317913796814))) (node (node (node (lf 1286277) (lf 3285391) (lf 1286277) (lf 1286277)) (node (lf 97318121824393) (lf 14362402902) (lf 97318121824393) (lf 97318121824393)) (lf 35738356162593) (lf 105784551419033653416149022)) (node (node (lf 47830836371475) (lf 3457325) (lf 47830836371475) (lf 47830836371475)) (node (lf 7449600047) (lf 109962437656616) (lf 7449600047) (lf 7449600047)) (lf 118210990497987) (lf 61029808365639)) (node (node (lf 2214830107) (lf 3539287) (lf 2214830107) (lf 2214830107)) (node (lf 11437260579666835849238) (lf 131956025983066) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14027432133) (lf 68727060930637)) (node (node (lf 3422855203) (lf 3506557) (lf 3422855203) (lf 3422855203)) (lf 855787295844155546) (lf 122610110881991) (lf 132507192107217)))) (node (node (node (node (lf 1204359) (lf 2040037) (lf 1204359) (lf 1204359)) (node (lf 125905424130211) (lf 11275378728) (lf 125905424130211) (lf 125905424130211)) (lf 106115557187757) (lf 1008925627905540248)) (node (node (lf 1302663) (lf 3162383) (lf 1302663) (lf 1302663)) (node (lf 102816082665643) (lf 11275477032) (lf 102816082665643) (lf 102816082665643)) (lf 141300197630113) (lf 141302345490641)) (node (node (lf 1253401) (lf 3391803) (lf 1253401) (lf 1253401)) (node (lf 91882494582086001678942224) (lf 136351656640566) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 114912455614661) (lf 8121098341)) (node (node (lf 6375612447) (lf 3457381) (lf 6375612447) (lf 6375612447)) (node (lf 4362543145) (lf 138554169589866) (lf 4362543145) (lf 4362543145)) (lf 16040714443) (lf 139104127590605))) (node (node (node (lf 1105927) (lf 140754468831420) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 15301910628) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 4362592315) (lf 8389402715)) (node (node (lf 1204243) (lf 3522841) (lf 1204243) (lf 1204243)) (node (lf 3288703013) (lf 15302008932) (lf 3288703013) (lf 3288703013)) (lf 13624729795) (lf 7181492323)) (node (node (lf 101715631349897) (lf 3490115) (lf 101715631349897) (lf 101715631349897)) (node (lf 3959873587) (lf 123158187999296) (lf 3959873587) (lf 3959873587)) (lf 58829979607107) (lf 59930565173291)) (node (node (lf 14966841503) (lf 3285391) (lf 14966841503) (lf 14966841503)) (lf 136901614297241) (lf 123709085556937) (lf 7449960527))) (node (node (node (lf 7379454313395251101828) (lf 141303419248833) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 22542605918217) (lf 10201653272) (lf 22542605918217) (lf 22542605918217)) (lf 106115691405471) (lf 6510338139)) (node (node (lf 1946361877) (lf 3162407) (lf 1946361877) (lf 1946361877)) (node (lf 15906349229) (lf 117657945423896) (lf 15906349229) (lf 15906349229)) (lf 1026932878649892996) (lf 13134568224772871192612)) (node (node (lf 102815008792731) (lf 3211601) (lf 102815008792731) (lf 102815008792731)) (node (lf 1387141673934684180) (lf 119861129461846) (lf 1387141673934684180) (lf 1387141673934684180)) (lf 1053962173398221003) (lf 129758144315562)) (node (node (lf 123708011454623) (lf 3424633) (lf 123708011454623) (lf 123708011454623)) (lf 34638576115739) (lf 6107586579) (lf 1076488969238724782))) (node (node (node (lf 1679517) (lf 3416479) (lf 1679517) (lf 1679517)) (node (lf 828759099802173604) (lf 15033491552) (lf 828759099802173604) (lf 828759099802173604)) (lf 11806208975238779568160) (lf 123710025162959)) (node (node (lf 84023517438318590189256710) (lf 3309873) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040468655) (lf 125355600674856) (lf 16040468655) (lf 16040468655)) (lf 127008023060679) (lf 15973802182)) (node (node (lf 2214830101) (lf 3277149) (lf 2214830101) (lf 2214830101)) (node (lf 105015642742935) (lf 126458870415456) (lf 105015642742935) (lf 105015642742935)) (lf 1695823) (lf 110016382146554406048989228)) (node (node (lf 6644097059) (lf 3408255) (lf 6644097059) (lf 6644097059)) (lf 4362575931) (lf 122060287959238) (lf 132507191877809))))) (node (node (node (node (node (lf 286725) (lf 1153054011731837136) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 57349) (lf 11476967587) (lf 11476967587)) (lf 4094124061) (lf 123709622509769)) (node (node (lf 647185) (lf 3383707) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 15704342535) (lf 1400875) (lf 1400875)) (lf 106115691389089) (lf 1008928926708973726)) (node (node (lf 100615985504407) (lf 3506485) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040452263) (lf 138549740404776) (lf 16040452263) (lf 16040452263)) (lf 7896134315035445444742) (lf 130857387475110)) (node (node (lf 10805813403) (lf 3342687) (lf 10805813403) (lf 10805813403)) (node (lf 104465886920854) (lf 126459138850916) (lf 104465886920854) (lf 104465886920854)) (lf 6375989323) (lf 132507057873069))) (node (node (node (lf 1597603) (lf 17249018073) (lf 1597603) (lf 1597603)) (node (lf 1026915284316102788) (lf 12885426181) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 139101174472877) (lf 6376087579)) (node (node (lf 1695919) (lf 3326223) (lf 1695919) (lf 1695919)) (node (lf 129204361715875) (lf 12885426193) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933327044768) (lf 141302345375905)) (node (node (lf 10330428900450345598996) (lf 3162431) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 106114751766697) (lf 119859250413626) (lf 106114751766697) (lf 106114751766697)) (lf 119310502125705) (lf 6778593321)) (node (node (lf 6375596055) (lf 3178857) (lf 6375596055) (lf 6375596055)) (lf 8120639513) (lf 1712209) (lf 9298240007368015970476))) (node (node (node (lf 1122439) (lf 210014103650366) (lf 1122439) (lf 1122439)) (node (lf 127005338443943) (lf 16107044869) (lf 127005338443943) (lf 127005338443943)) (lf 4362592287) (lf 8389353501)) (node (node (lf 5570224147) (lf 3178785) (lf 5570224147) (lf 5570224147)) (node (lf 7315365933) (lf 16107044881) (lf 7315365933) (lf 7315365933)) (lf 5167980613) (lf 106993846205060452603936802)) (node (node (lf 7969822190145161576584) (lf 3162439) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3825623061) (lf 136352327729216) (lf 3825623061) (lf 3825623061)) (lf 120410416455883) (lf 58830516477995)) (node (node (lf 53330676293663) (lf 3457393) (lf 53330676293663) (lf 53330676293663)) (lf 864792845495894168) (lf 8855378520966094717072) (lf 132507192090855))) (node (node (node (lf 368645) (lf 3162371) (lf 368645) (lf 368645)) (node (lf 3288670245) (lf 12482723847) (lf 3288670245) (lf 3288670245)) (lf 864796144299327662) (lf 6510338079)) (node (node (lf 85772108734596) (lf 3408169) (lf 85772108734596) (lf 85772108734596)) (node (lf 4228259887) (lf 128653061865496) (lf 4228259887) (lf 4228259887)) (lf 47834057990211) (lf 129757741613220)) (node (node (lf 102815008776339) (lf 3490133) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638307680295) (lf 131955757547606) (lf 34638307680295) (lf 34638307680295)) (lf 7315497035) (lf 68726792478821)) (node (node (lf 7084274890716363292816) (lf 3187075) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 11584834534455803985946) (lf 52232641470487) (lf 7584210993)))) (node (node (node (node (lf 286739) (lf 1153054011731607728) (lf 286739) (lf 286739)) (node (lf 2751766563) (lf 139269) (lf 2751766563) (lf 2751766563)) (lf 4362575901) (lf 119311441666201)) (node (node (lf 385055) (lf 3326217) (lf 385055) (lf 385055)) (node (lf 58827831877675) (lf 16643981319) (lf 58827831877675) (lf 58827831877675)) (lf 141300197744801) (lf 1843297)) (node (node (lf 118208171532435) (lf 3424567) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737416622121) (lf 117659958689846) (lf 35737416622121) (lf 35737416622121)) (lf 4899528773) (lf 6913040425)) (node (node (lf 12684894365) (lf 3514795) (lf 12684894365) (lf 12684894365)) (node (lf 3825655833) (lf 138553766936676) (lf 3825655833) (lf 3825655833)) (lf 100949364644900102929465414) (lf 139104127639757))) (node (node (node (lf 172037) (lf 140754200232120) (lf 172037) (lf 172037)) (node (lf 56628540153895) (lf 14362001413) (lf 56628540153895) (lf 56628540153895)) (lf 1135012671898730652) (lf 122610245001371)) (node (node (lf 270353) (lf 3211543) (lf 270353) (lf 270353)) (node (lf 1053937981860438178) (lf 14362001425) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5033730115) (lf 1153045214564843680)) (node (node (lf 88520954929289) (lf 3375425) (lf 88520954929289) (lf 88520954929289)) (node (lf 7084346957107568115856) (lf 128655343566906) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 972888033719779464) (lf 8120770601)) (node (node (lf 12819112095) (lf 3391851) (lf 12819112095) (lf 12819112095)) (lf 66524279021593) (lf 101553901283135817486237712) (lf 62129856929895))) (node (node (node (lf 1122313) (lf 141304224751809) (lf 1122313) (lf 1122313)) (node (lf 127005875298467) (lf 16912449541) (lf 127005875298467) (lf 127005875298467)) (lf 4228341807) (lf 8389402701)) (node (node (lf 10403094675) (lf 3326241) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 16912449553) (lf 12684992683) (lf 12684992683)) (lf 112713432342723) (lf 59930162520133)) (node (node (lf 50031738724379) (lf 3408201) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094107669) (lf 123158724870216) (lf 4094107669) (lf 4094107669)) (lf 129207314784459) (lf 13355929156955920744490)) (node (node (lf 87045020344130017658339344) (lf 3424627) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1116998273120665752) (lf 745555) (lf 132507192058031))) (node (node (node (lf 1286289) (lf 3227907) (lf 1286289) (lf 1286289)) (node (lf 97318121824421) (lf 13422362631) (lf 97318121824421) (lf 97318121824421)) (lf 860289795624386718) (lf 6376087583)) (node (node (lf 30238650343447) (lf 3244331) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449468971) (lf 100066832859176) (lf 7449468971) (lf 7449468971)) (lf 98531217785703672605851654) (lf 6913024039)) (node (node (lf 837756402579759250) (lf 3424599) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11437260579666835947558) (lf 125358956118106) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14027432139) (lf 68726792478765)) (node (node (lf 1335331) (lf 3416479) (lf 1335331) (lf 1335331)) (lf 105015911211163) (lf 1540278906820018198) (lf 7583965233)))) (node (node (node (node (lf 1204357) (lf 679987) (lf 1204357) (lf 1204357)) (node (lf 6778363941) (lf 10200743941) (lf 6778363941) (lf 6778363941)) (lf 8389107757) (lf 136904298930329)) (node (node (lf 1302673) (lf 3260685) (lf 1302673) (lf 1302673)) (node (lf 58827831861283) (lf 10200743953) (lf 58827831861283) (lf 58827831861283)) (lf 106115557105825) (lf 123710025179345)) (node (node (lf 7895918115861830975622) (lf 3227961) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 62126769446957) (lf 126456051843126) (lf 62126769446957) (lf 62126769446957)) (lf 4899512329) (lf 8121016393)) (node (node (lf 2214846491) (lf 3375461) (lf 2214846491) (lf 2214846491)) (node (lf 66524816023607) (lf 138553901154406) (lf 66524816023607) (lf 66524816023607)) (lf 16040730831) (lf 132507057823917))) (node (node (node (lf 1220741) (lf 17249050861) (lf 1220741) (lf 1220741)) (node (lf 88858040197222780681601030) (lf 15033171973) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 35738356244535) (lf 14698496154)) (node (node (lf 1319057) (lf 3408153) (lf 1319057) (lf 1319057)) (node (lf 3020251173) (lf 15033171985) (lf 3020251173) (lf 3020251173)) (lf 97322144410151951708749891) (lf 7181475939)) (node (node (lf 119309428007063) (lf 3522881) (lf 119309428007063) (lf 119309428007063)) (node (lf 483379) (lf 109964048269376) (lf 483379) (lf 483379)) (lf 58829979623499) (lf 1925227)) (node (node (lf 14966579355) (lf 3195245) (lf 14966579355) (lf 14966579355)) (lf 136902151184567) (lf 123709085573321) (lf 7584210991))) (node (node (node (lf 110512261243017) (lf 141303956250849) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486322024707295297670) (lf 1105937) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 96111964126363120197550110) (lf 12839492374438240419868)) (node (node (lf 1677893651) (lf 3195173) (lf 1677893651) (lf 1677893651)) (node (lf 15906250925) (lf 102264782405656) (lf 15906250925) (lf 15906250925)) (lf 918844288368394372) (lf 7315693605)) (node (node (lf 10404368998033204142098) (lf 3342667) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1387141674337452068) (lf 131954818023496) (lf 1387141674337452068) (lf 1387141674337452068)) (lf 129207314768067) (lf 131407411765419)) (node (node (lf 106113677910173) (lf 3252619) (lf 106113677910173) (lf 106113677910173)) (lf 33539064487979) (lf 5839151171) (lf 1080995317913796782))) (node (node (node (lf 1417349) (lf 3293443) (lf 1417349) (lf 1417349)) (node (lf 101716705222821) (lf 14630469639) (lf 101716705222821) (lf 101716705222821)) (lf 35738221944865) (lf 123710025195735)) (node (node (lf 47832446984211) (lf 3178801) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879702699) (lf 117659019165736) (lf 11879702699) (lf 11879702699)) (lf 127007083520195) (lf 61029808365607)) (node (node (lf 1946378261) (lf 3359067) (lf 1946378261) (lf 1946378261)) (node (lf 11437260579116744491030) (lf 136354072559706) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 15906513101) (lf 68727060930605)) (node (node (lf 6644080675) (lf 3539325) (lf 6644080675) (lf 6644080675)) (lf 103366643761306) (lf 122610110881943) (lf 132507192107185)))) (node (node (node (node (lf 1335431) (lf 2072805) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 12214255621) (lf 125905692565667) (lf 125905692565667)) (lf 106115557187741) (lf 1117015867454570648)) (node (node (lf 1433735) (lf 3211535) (lf 1433735) (lf 1433735)) (node (lf 102815948431523) (lf 12214255633) (lf 102815948431523) (lf 102815948431523)) (lf 7121298999747529801888) (lf 123710025113761)) (node (node (lf 18143619768341) (lf 3440955) (lf 18143619768341) (lf 18143619768341)) (node (lf 106114751783085) (lf 138550679928886) (lf 106114751783085) (lf 106114751783085)) (lf 119310502125765) (lf 7584129097)) (node (node (lf 2080595991) (lf 3408231) (lf 2080595991) (lf 2080595991)) (node (lf 4362543129) (lf 136355548954736) (lf 4362543129) (lf 4362543129)) (lf 14966972615) (lf 139104127590573))) (node (node (node (lf 73735) (lf 7449862207) (lf 73735) (lf 73735)) (node (lf 96218610196643) (lf 15435874309) (lf 96218610196643) (lf 96218610196643)) (lf 35738356211759) (lf 745549)) (node (node (lf 1543675923) (lf 3162395) (lf 1543675923) (lf 1543675923)) (node (lf 4094042157) (lf 15435874321) (lf 4094042157) (lf 4094042157)) (lf 111063963566275) (lf 6913024067)) (node (node (lf 6789122479188201341064) (lf 3178821) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3691405347) (lf 125357211287616) (lf 3691405347) (lf 3691405347)) (lf 12175256455500821782594) (lf 59930564976683)) (node (node (lf 8191210140627843104918) (lf 3309935) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115288604825) (lf 132505178579145) (lf 7449960495))) (node (node (node (lf 237585) (lf 1157563659344281824) (lf 237585) (lf 237585)) (node (lf 2751782949) (lf 11274616839) (lf 2751782949) (lf 2751782949)) (lf 106115691372719) (lf 53332690001999)) (node (node (lf 204821) (lf 3211559) (lf 204821) (lf 204821)) (node (lf 8707709976289488486564) (lf 119856968712216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1630279) (lf 15906676933)) (node (node (lf 120407194837147) (lf 3342673) (lf 120407194837147) (lf 120407194837147)) (node (lf 1387141674337337364) (lf 123159664394326) (lf 1387141674337337364) (lf 1387141674337337364)) (lf 1053962173398212802) (lf 130857655943338)) (node (node (lf 106113677893785) (lf 3449251) (lf 106113677893785) (lf 106113677893785)) (lf 34638576050203) (lf 679957) (lf 1974385))) (node (node (node (lf 1679533) (lf 3449251) (lf 1679533) (lf 1679533)) (node (lf 792726454291169416) (lf 15301640199) (lf 792726454291169416) (lf 792726454291169416)) (lf 11806208975238511067168) (lf 123710025162911)) (node (node (lf 84023517546408279781031942) (lf 3375413) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11745452199) (lf 126455112319016) (lf 11745452199) (lf 11745452199)) (lf 118211393151171) (lf 15973802150)) (node (node (lf 4093911069) (lf 3342685) (lf 4093911069) (lf 4093911069)) (node (lf 104465954168998) (lf 128657893703776) (lf 104465954168998) (lf 104465954168998)) (lf 5436465223) (lf 110016824881924623227781164)) (node (node (lf 3422904355) (lf 3441023) (lf 3422904355) (lf 3422904355)) (lf 35738222026797) (lf 122060287959190) (lf 141303419347153))))) (node (node (node (node (node (lf 548869) (lf 1153054011731837104) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 1105925) (lf 11476983971) (lf 11476983971)) (lf 8389107771) (lf 136904298930391)) (node (node (lf 253959) (lf 3178761) (lf 253959) (lf 253959)) (node (lf 32438747504683) (lf 15704580202) (lf 32438747504683) (lf 32438747504683)) (lf 141300197744825) (lf 1008928926708908190)) (node (node (lf 118208171548823) (lf 3522869) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040583343) (lf 102266795671606) (lf 16040583343) (lf 16040583343)) (lf 8486430125394151096454) (lf 7584145509)) (node (node (lf 10537361557) (lf 3375457) (lf 10537361557) (lf 10537361557)) (node (lf 1515577) (lf 128658162139236) (lf 1515577) (lf 1515577)) (lf 6375989319) (lf 139104127639781))) (node (node (node (lf 873787397950718084) (lf 17249018041) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 12885991488) (lf 1368103) (lf 1368103)) (lf 139101174472861) (lf 6107586587)) (node (node (lf 927837191354318982) (lf 3490067) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167055019) (lf 12886089792) (lf 129205167055019) (lf 129205167055019)) (lf 9445602263833815416992) (lf 1153045214564909264)) (node (node (lf 10330428896601853558792) (lf 3211583) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 132503030833321) (lf 123157785346106) (lf 132503030833321) (lf 132503030833321)) (lf 972891882211819716) (lf 8121098313)) (node (node (lf 6375858207) (lf 3228009) (lf 6375858207) (lf 6375858207)) (lf 35737953443865) (lf 53331750412361) (lf 9298226494919463764140))) (node (node (node (lf 1237127) (lf 210014103650366) (lf 1237127) (lf 1237127)) (node (lf 127005875314855) (lf 16107217008) (lf 127005875314855) (lf 127005875314855)) (lf 34638576148527) (lf 794701)) (node (node (lf 5570256915) (lf 3211553) (lf 5570256915) (lf 5570256915)) (node (lf 90673421238059478307651620) (lf 16107315312) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 6778593349) (lf 1876069)) (node (node (lf 7969822190145161560200) (lf 3211591) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4094058533) (lf 138551351017536) (lf 4094058533) (lf 4094058533)) (lf 129206509478091) (lf 13355938164705535475786)) (node (node (lf 35736342732825) (lf 3482023) (lf 35736342732825) (lf 35736342732825)) (lf 1116998273120780456) (lf 8855446076609906966672) (lf 132507192090831))) (node (node (node (lf 368669) (lf 3187075) (lf 368669) (lf 368669)) (node (lf 3825541157) (lf 12483354682) (lf 3825541157) (lf 3825541157)) (lf 864796144299327646) (lf 52232909938767)) (node (node (lf 1237015) (lf 3457321) (lf 1237015) (lf 1237015)) (node (lf 7449485359) (lf 131951596797976) (lf 7449485359) (lf 7449485359)) (lf 56630687883331) (lf 1892455)) (node (node (lf 120407194820755) (lf 3539285) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638307680279) (lf 136353804124246) (lf 34638307680279) (lf 34638307680279)) (lf 663629) (lf 59930565189709)) (node (node (lf 8264866511433774596240) (lf 3219847) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 11584825526706189451290) (lf 47834326425623) (lf 62129856716849)))) (node (node (node (node (lf 548883) (lf 1153054011597390000) (lf 548883) (lf 548883)) (node (lf 6778298403) (lf 1187845) (lf 6778298403) (lf 6778298403)) (lf 8389140541) (lf 136903762043033)) (node (node (lf 647199) (lf 3178765) (lf 647199) (lf 647199)) (node (lf 32438747488291) (lf 16644104312) (lf 32438747488291) (lf 32438747488291)) (lf 106115557171377) (lf 6510338129)) (node (node (lf 118209782145171) (lf 3473719) (lf 118209782145171) (lf 118209782145171)) (node (lf 62126769446959) (lf 119858981978166) (lf 62126769446959) (lf 62126769446959)) (lf 40136939708425) (lf 8121098343)) (node (node (lf 12684861589) (lf 3162467) (lf 12684861589) (lf 12684861589)) (node (lf 8120639543) (lf 128658296356966) (lf 8120639543) (lf 8120639543)) (lf 14027448523) (lf 139104127639725))) (node (node (node (lf 303109) (lf 2072701) (lf 303109) (lf 303109)) (node (lf 30239724199971) (lf 14362386518) (lf 30239724199971) (lf 30239724199971)) (lf 1135011022429847708) (lf 14899962058)) (node (node (lf 401425) (lf 3227927) (lf 401425) (lf 401425)) (node (lf 1053944579064430763) (lf 14362484822) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 6644342851) (lf 9445746397715736690848)) (node (node (lf 101715631349911) (lf 3408193) (lf 101715631349911) (lf 101715631349911)) (node (lf 8855234388183685070992) (lf 131953878499386) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 972891882211819656) (lf 13282196221107966115880)) (node (node (lf 14966595743) (lf 3441003) (lf 14966595743) (lf 14966595743)) (lf 94300641436780481776779288) (lf 114912858317001) (lf 7584211051))) (node (node (node (lf 40134926082057) (lf 141304224686305) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875364007) (lf 16912523388) (lf 127005875364007) (lf 127005875364007)) (lf 4228341791) (lf 8389402653)) (node (node (lf 10403111059) (lf 3457315) (lf 10403111059) (lf 10403111059)) (node (lf 15906218155) (lf 16912621692) (lf 15906218155) (lf 15906218155)) (lf 125907571876035) (lf 59930162520101)) (node (node (lf 50031738740763) (lf 3162443) (lf 50031738740763) (lf 50031738740763)) (node (lf 3825508373) (lf 125357748158536) (lf 3825508373) (lf 3825508373)) (lf 120410416439491) (lf 13355938164155175485482)) (node (node (lf 87046200935750735069642768) (lf 3473779) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1531963) (lf 680003) (lf 131407411994831))) (node (node (node (lf 1417361) (lf 3252619) (lf 1417361) (lf 1417361)) (node (lf 101716168335525) (lf 13422878792) (lf 101716168335525) (lf 101716168335525)) (lf 1581121) (lf 6376054863)) (node (node (lf 47830836387863) (lf 3260715) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228243495) (lf 102265856147496) (lf 4228243495) (lf 4228243495)) (lf 98531217821735768226848774) (lf 7449927751)) (node (node (lf 981871590655615122) (lf 3473751) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11437260579666835947542) (lf 126458467762266) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 13758980293) (lf 68727060930661)) (node (node (lf 2617548835) (lf 3441021) (lf 2617548835) (lf 2617548835)) (lf 104466222637226) (lf 1540282755446259734) (lf 13577312605488510795824)))) (node (node (node (node (lf 1335429) (lf 203416228479026) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 10201636888) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8389107741) (lf 136903761928345)) (node (node (lf 1433745) (lf 3293453) (lf 1433745) (lf 1433745)) (node (lf 10994520702001000833058) (lf 10201735192) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197728433) (lf 141302345490649)) (node (node (lf 7896026205551489900678) (lf 3277113) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 62126769446953) (lf 128655075131446) (lf 62126769446953) (lf 62126769446953)) (lf 5436416009) (lf 8121016361)) (node (node (lf 2214846487) (lf 3391845) (lf 2214846487) (lf 2214846487)) (node (lf 31339772715033) (lf 131957099724906) (lf 31339772715033) (lf 31339772715033)) (lf 13893198023) (lf 139104396091597))) (node (node (node (lf 1351813) (lf 17249050813) (lf 1351813) (lf 1351813)) (node (lf 88859811084653856798556166) (lf 15033475168) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35738356244527) (lf 122060489179290)) (node (node (lf 1450129) (lf 3424537) (lf 1450129) (lf 1450129)) (node (lf 4094009387) (lf 15033573472) (lf 4094009387) (lf 4094009387)) (lf 13356277955) (lf 6778806339)) (node (node (lf 101715094446217) (lf 3547567) (lf 101715094446217) (lf 101715094446217)) (node (lf 417827) (lf 117660629778496) (lf 417827) (lf 417827)) (lf 58829174300739) (lf 61030211084387)) (node (node (lf 12819095703) (lf 3309933) (lf 12819095703) (lf 12819095703)) (lf 101717107875993) (lf 132505178595529) (lf 7449960551))) (node (node (node (lf 6198790635083801870468) (lf 141303956250817) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1384489) (lf 1187975) (lf 1384489) (lf 1384489)) (lf 106115691405495) (lf 1826911)) (node (node (lf 1677893651) (lf 3227941) (lf 1677893651) (lf 1677893651)) (node (lf 12684992677) (lf 105563317338136) (lf 12684992677) (lf 12684992677)) (lf 1026930679425286276) (lf 6778560549)) (node (node (lf 10404369013426501156891) (lf 3490127) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1387141674337452052) (lf 136352864600136) (lf 1387141674337452052) (lf 1387141674337452052)) (lf 981897982156300482) (lf 130857723322570)) (node (node (lf 106113677910169) (lf 3375481) (lf 106113677910169) (lf 106113677910169)) (lf 33539064487963) (lf 5839151123) (lf 1080995317913600174))) (node (node (node (lf 1679493) (lf 3326211) (lf 1679493) (lf 1679493)) (node (lf 101716705222793) (lf 14630838362) (lf 101716705222793) (lf 101716705222793)) (lf 96716463925156082222497824) (lf 123710025195727)) (node (node (lf 47832447049751) (lf 3211569) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879702695) (lf 119858042454056) (lf 11879702695) (lf 11879702695)) (lf 118211393167559) (lf 13208364209366475784230)) (node (node (lf 4093878299) (lf 3391835) (lf 4093878299) (lf 4093878299)) (node (lf 105015777091751) (lf 138553095848026) (lf 105015777091751) (lf 105015777091751)) (lf 15906480325) (lf 68726792429645)) (node (node (lf 2886000675) (lf 3359103) (lf 2886000675) (lf 2886000675)) (lf 104466155389082) (lf 119311441649815) (lf 141303419363537)))) (node (node (node (node (lf 1597575) (lf 16913465572) (lf 1597575) (lf 1597575)) (node (lf 125905692598437) (lf 12214902838) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472891) (lf 1117012018962432152)) (node (node (lf 1695879) (lf 3244303) (lf 1695879) (lf 1695879)) (node (lf 129204227498147) (lf 12215001142) (lf 129204227498147) (lf 129204227498147)) (lf 9445602264933595545776) (lf 141302345490593)) (node (node (lf 31337759301653) (lf 3473723) (lf 31337759301653) (lf 31337759301653)) (node (lf 106114751783081) (lf 105565599039546) (lf 106114751783081) (lf 106114751783081)) (lf 110514274869385) (lf 7584129065)) (node (node (lf 4228112411) (lf 3424615) (lf 4228112411) (lf 4228112411)) (node (lf 8120705081) (lf 138554572243056) (lf 8120705081) (lf 8120705081)) (lf 16040714439) (lf 9298240007368016167116))) (node (node (node (lf 188423) (lf 25636487262) (lf 188423) (lf 188423)) (node (lf 100616656707747) (lf 15436128358) (lf 100616656707747) (lf 100616656707747)) (lf 35738356211743) (lf 1024091)) (node (node (lf 1812111379) (lf 3195163) (lf 1812111379) (lf 1812111379)) (node (lf 7315267629) (lf 15436226662) (lf 7315267629) (lf 7315267629)) (lf 1613893) (lf 6913024035)) (node (node (lf 7969714099905612644488) (lf 3195205) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3691405331) (lf 126456722931776) (lf 3691405331) (lf 3691405331)) (lf 12175328513094859710530) (lf 61030076801099)) (node (node (lf 1318945) (lf 3342703) (lf 1318945) (lf 1318945)) (lf 136902151184553) (lf 132506252353741) (lf 7449927759))) (node (node (node (lf 368657) (lf 1157563659344281792) (lf 368657) (lf 368657)) (node (lf 26940786663433) (lf 11275395112) (lf 26940786663433) (lf 26940786663433)) (lf 106115691372703) (lf 6510338135)) (node (node (lf 237589) (lf 3227943) (lf 237589) (lf 237589)) (node (lf 1433647) (lf 123155503644696) (lf 1433647) (lf 1433647)) (lf 47833655337027) (lf 15906676901)) (node (node (lf 102814874558611) (lf 3375445) (lf 102814874558611) (lf 102814874558611)) (node (lf 1499191) (lf 125358687682646) (lf 1499191) (lf 1499191)) (lf 1679437) (lf 1941613)) (node (node (lf 123705863938201) (lf 3473785) (lf 123705863938201) (lf 123705863938201)) (lf 32439015923739) (lf 565269) (lf 7584211053))) (node (node (node (lf 918828892453732484) (lf 3482023) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 828755251310133384) (lf 15301927012) (lf 828755251310133384) (lf 828755251310133384)) (lf 11806208974138999439392) (lf 122610245099727)) (node (node (lf 87421443301523) (lf 3391797) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819226795) (lf 128654135607336) (lf 12819226795) (lf 12819226795)) (lf 127007486173379) (lf 130857387475110)) (node (node (lf 270365) (lf 3162463) (lf 270365) (lf 270365)) (node (lf 104465954168982) (lf 131956428636256) (lf 104465954168982) (lf 104465954168982)) (lf 6376005711) (lf 132507057873125)) (node (node (lf 6644129827) (lf 3473791) (lf 6644129827) (lf 6644129827)) (lf 35738222026781) (lf 118761685827734) (lf 141303419347121))))) (node (node (node (node (node (lf 155655) (lf 1085498367919390896) (lf 155655) (lf 155655)) (node (lf 93469629776035) (lf 1089543) (lf 93469629776035) (lf 93469629776035)) (lf 68723570860077) (lf 123709622509721)) (node (node (lf 385031) (lf 3211529) (lf 385031) (lf 385031)) (node (lf 58827026571307) (lf 16107044871) (lf 58827026571307) (lf 58827026571307)) (lf 106115691323553) (lf 1008928926440472734)) (node (node (lf 118209782161559) (lf 3359031) (lf 118209782161559) (lf 118209782161559)) (node (lf 8781505959783715651750) (lf 105565330604086) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8486466157489704943750) (lf 8121016421)) (node (node (lf 12684861595) (lf 3440993) (lf 12684861595) (lf 12684861595)) (node (lf 4362543159) (lf 131956697071716) (lf 4362543159) (lf 4362543159)) (lf 7449731143) (lf 130307900350669))) (node (node (node (lf 1089541) (lf 16711884985) (lf 1089541) (lf 1089541)) (node (lf 30239321546787) (lf 13422362629) (lf 30239321546787) (lf 30239321546787)) (lf 864795044787617948) (lf 52232909905947)) (node (node (lf 1187857) (lf 3522835) (lf 1187857) (lf 1187857)) (node (lf 129205167022243) (lf 13422362641) (lf 129205167022243) (lf 129205167022243)) (lf 1597507) (lf 1013431976446263456)) (node (node (lf 10330428900450345598984) (lf 3277119) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 132504104607917) (lf 125356808634426) (lf 132504104607917) (lf 132504104607917)) (lf 7969930299079227113608) (lf 8121098281)) (node (node (lf 10805829787) (lf 3342697) (lf 10805829787) (lf 10805829787)) (lf 66524816023593) (lf 62128917192777) (lf 9298240007367613317292))) (node (node (node (lf 1368199) (lf 141304224751857) (lf 1368199) (lf 1368199)) (node (lf 100617059360931) (lf 16643981317) (lf 100617059360931) (lf 100617059360931)) (lf 34638576148511) (lf 1024097)) (node (node (lf 82814444134824463330082835) (lf 3244321) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879686315) (lf 16643981329) (lf 11879686315) (lf 11879686315)) (lf 6778626117) (lf 6778806341)) (node (node (lf 1269787) (lf 3227975) (lf 1269787) (lf 1269787)) (node (lf 4094058517) (lf 117661166649416) (lf 4094058517) (lf 4094058517)) (lf 120410282221763) (lf 13355938164705535475754)) (node (node (lf 53330676293661) (lf 3359091) (lf 53330676293661) (lf 53330676293661)) (lf 1116998273120780440) (lf 8855446076609906933904) (lf 132507192090799))) (node (node (node (lf 630829) (lf 3195139) (lf 630829) (lf 630829)) (node (lf 3825606697) (lf 12885426183) (lf 3825606697) (lf 3825606697)) (lf 864796144299262110) (lf 6376087639)) (node (node (lf 30238247673875) (lf 3162411) (lf 30238247673875) (lf 30238247673875)) (node (lf 3154468903) (lf 136349643374616) (lf 3154468903) (lf 3154468903)) (lf 56630687948871) (lf 7449927779)) (node (node (lf 120409073901723) (lf 3359063) (lf 120409073901723) (lf 120409073901723)) (node (lf 30239992635415) (lf 138552827412566) (lf 30239992635415) (lf 30239992635415)) (lf 630853) (lf 59930565189677)) (node (node (lf 8265006124671624773776) (lf 3375485) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 11584834533905444192282) (lf 1540282755446358086) (lf 7584194641)))) (node (node (node (node (lf 548899) (lf 811091) (lf 548899) (lf 548899)) (node (lf 3020234789) (lf 1089553) (lf 3020234789) (lf 3020234789)) (lf 68723839311917) (lf 136904298930377)) (node (node (lf 647215) (lf 3195149) (lf 647215) (lf 647215)) (node (lf 58827026554915) (lf 16912449543) (lf 58827026554915) (lf 58827026554915)) (lf 106115557171361) (lf 6510338081)) (node (node (lf 118209782210711) (lf 3506487) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737416605737) (lf 123157516910646) (lf 35737416605737) (lf 35737416605737)) (lf 5436416071) (lf 7584145481)) (node (node (lf 846764701413228692) (lf 3228003) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 35737953558569) (lf 131956831289446) (lf 35737953558569) (lf 35737953558569)) (lf 14027448519) (lf 139104396091621))) (node (node (node (lf 565253) (lf 8389500989) (lf 565253) (lf 565253)) (node (lf 56628540137507) (lf 14630469637) (lf 56628540137507) (lf 56628540137507)) (lf 1135012671898615964) (lf 122060489179290)) (node (node (lf 663569) (lf 3277079) (lf 663569) (lf 663569)) (node (lf 1417261) (lf 14630469649) (lf 1417261) (lf 1417261)) (lf 5033746499) (lf 1153045214162190496)) (node (node (lf 119307817394327) (lf 3440961) (lf 119307817394327) (lf 119307817394327)) (node (lf 8855301943827497320592) (lf 136351925076026) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 972891882211803272) (lf 13282196226605658472488)) (node (node (lf 10671579287) (lf 3457387) (lf 10671579287) (lf 10671579287)) (lf 106115288719529) (lf 123709085573325) (lf 7584211047))) (node (node (node (lf 79791760533807327459983364) (lf 141304224686273) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6715398561535624495238) (lf 139271) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 4228309039) (lf 1024077)) (node (node (lf 84672462880915) (lf 3522851) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879686309) (lf 92369177608216) (lf 11879686309) (lf 11879686309)) (lf 125907840311491) (lf 55531981545509)) (node (node (lf 50031738707987) (lf 3195211) (lf 50031738707987) (lf 50031738707987)) (node (lf 4093943829) (lf 126457259802696) (lf 4093943829) (lf 4093943829)) (lf 129206509461699) (lf 131407546245323)) (node (node (lf 87046201075363972919820304) (lf 3506547) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 34638710399019) (lf 679955) (lf 131407411994799))) (node (node (node (lf 1679505) (lf 3260675) (lf 1679505) (lf 1679505)) (node (lf 101716705222823) (lf 14362001415) (lf 101716705222823) (lf 101716705222823)) (lf 35738356260897) (lf 6376054815)) (node (node (lf 47832447000599) (lf 3309867) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449468967) (lf 105564391079976) (lf 7449468967) (lf 7449468967)) (lf 113812943986883) (lf 7449927719)) (node (node (lf 1286173) (lf 3490135) (lf 1286173) (lf 1286173)) (node (lf 11437233557518980268054) (lf 128657491050586) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 15906480331) (lf 62129722662957)) (node (node (lf 2885984291) (lf 3473789) (lf 2885984291) (lf 2885984291)) (lf 104466222637210) (lf 12617996332616565440534) (lf 141303419363565)))) (node (node (node (node (lf 1597573) (lf 2072825) (lf 1597573) (lf 1597573)) (node (lf 95119098552483) (lf 11274616837) (lf 95119098552483) (lf 95119098552483)) (lf 95509714830349899919622172) (lf 1117015867454570696)) (node (node (lf 1695889) (lf 3326221) (lf 1695889) (lf 1695889)) (node (lf 10994736874783114616866) (lf 11274616849) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115288670369) (lf 123710025179297)) (node (node (lf 7896026205551422750854) (lf 3359035) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 91880723694654925561987088) (lf 131953610063926) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 12101424440460528091144) (lf 6912811049)) (node (node (lf 4228128799) (lf 3424613) (lf 4228128799) (lf 4228128799)) (node (lf 66524279136281) (lf 136355146301546) (lf 66524279136281) (lf 66524279136281)) (lf 14966972619) (lf 139104396091565))) (node (node (node (lf 1613957) (lf 16980484285) (lf 1613957) (lf 1613957)) (node (lf 88859811120682653817520134) (lf 15301640197) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 35738356244511) (lf 794715)) (node (node (lf 1712273) (lf 3490073) (lf 1712273) (lf 1712273)) (node (lf 7315234859) (lf 15301640209) (lf 7315234859) (lf 7315234859)) (lf 13624713411) (lf 6778806307)) (node (node (lf 119309428007061) (lf 3391811) (lf 119309428007061) (lf 119309428007061)) (node (lf 417811) (lf 119859653066816) (lf 417811) (lf 417811)) (lf 58829979639883) (lf 61030211084331)) (node (node (lf 14966579351) (lf 3342701) (lf 14966579351) (lf 14966579351)) (lf 136901614297257) (lf 132506252353743) (lf 61030076833871))) (node (node (node (lf 7379382255801213173892) (lf 141303956119745) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786663461) (lf 10200743943) (lf 26940786663461) (lf 26940786663461)) (lf 106115691405487) (lf 53332690034775)) (node (node (lf 172051) (lf 3309861) (lf 172051) (lf 172051)) (node (lf 15906218149) (lf 109961363914776) (lf 15906218149) (lf 15906218149)) (lf 1026932878448541828) (lf 59930162274341)) (node (node (lf 87421711769747) (lf 3178833) (lf 87421711769747) (lf 87421711769747)) (node (lf 1387139474911428628) (lf 138551887888456) (lf 1387139474911428628) (lf 1387139474911428628)) (lf 1053955576194228418) (lf 130857723322538)) (node (node (lf 123705863954585) (lf 3408249) (lf 123705863954585) (lf 123705863954585)) (lf 33539064422427) (lf 6107586627) (lf 1080995317645164718))) (node (node (node (lf 1417373) (lf 3350935) (lf 1417373) (lf 1417373)) (node (lf 6789194545579406164104) (lf 15033171975) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 11806208975238779568176) (lf 123710025195679)) (node (node (lf 84022336846697872777953286) (lf 3244337) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819243183) (lf 123156577386536) (lf 12819243183) (lf 12819243183)) (lf 127007486189767) (lf 131407143297191)) (node (node (lf 237595) (lf 3490139) (lf 237595) (lf 237595)) (node (lf 101717107859607) (lf 125359358771296) (lf 101717107859607) (lf 101717107859607)) (lf 1062963875027697860) (lf 68726792429613)) (node (node (lf 3422871587) (lf 3383707) (lf 3422871587) (lf 3422871587)) (lf 1548349) (lf 122609976533143) (lf 141303419363505)))) (node (node (node (node (lf 1335443) (lf 2039929) (lf 1335443) (lf 1335443)) (node (lf 774711505958748292) (lf 12482723845) (lf 774711505958748292) (lf 774711505958748292)) (lf 139100906021037) (lf 1117015867454455960)) (node (node (lf 1433759) (lf 3260687) (lf 1433759) (lf 1433759)) (node (lf 129205167038635) (lf 12482723857) (lf 129205167038635) (lf 129205167038635)) (lf 9445602264933595545760) (lf 141302345441489)) (node (node (lf 31338296188951) (lf 3522875) (lf 31338296188951) (lf 31338296188951)) (node (lf 132503030849705) (lf 109963645616186) (lf 132503030849705) (lf 132503030849705)) (lf 119311039013063) (lf 8121000009)) (node (node (lf 6375596059) (lf 3457383) (lf 6375596059) (lf 6375596059)) (node (lf 3825541145) (lf 138555109113976) (lf 3825541145) (lf 3825541145)) (lf 16040845519) (lf 9298240007368016167084))) (node (node (node (lf 319495) (lf 25636487230) (lf 319495) (lf 319495)) (node (lf 127004935774371) (lf 15704342533) (lf 127004935774371) (lf 127004935774371)) (lf 4362592311) (lf 745501)) (node (node (lf 1812127763) (lf 3244315) (lf 1812127763) (lf 1812127763)) (node (lf 4094009381) (lf 15704342545) (lf 4094009381) (lf 4094009381)) (lf 4899512387) (lf 7181459523)) (node (node (lf 7969822190145161576596) (lf 3227973) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3959840803) (lf 128655746220096) (lf 3959840803) (lf 3959840803)) (lf 12175328519692063703115) (lf 61030076801067)) (node (node (lf 35736342749209) (lf 3408241) (lf 35736342749209) (lf 35736342749209)) (lf 136902151184537) (lf 132506252353737) (lf 7449927727))) (node (node (node (lf 630801) (lf 1157563659344150720) (lf 630801) (lf 630801)) (node (lf 3288670247) (lf 12214255623) (lf 3288670247) (lf 3288670247)) (lf 105015911309487) (lf 53332690001951)) (node (node (lf 86321931657363) (lf 3260711) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719403) (lf 125354526933016) (lf 3288719403) (lf 3288719403)) (lf 47834058006599) (lf 130307497435301)) (node (node (lf 120407060603027) (lf 3391829) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638441930775) (lf 126458199326806) (lf 34638441930775) (lf 34638441930775)) (lf 5167996997) (lf 62129722712165)) (node (node (lf 123708011454621) (lf 3506553) (lf 123708011454621) (lf 123708011454621)) (lf 11584834534455804051498) (lf 186922480205844) (lf 62129856946225))) (node (node (node (lf 253969) (lf 3514795) (lf 253969) (lf 253969)) (node (lf 828759099802173576) (lf 15435874311) (lf 828759099802173576) (lf 828759099802173576)) (lf 106115691421873) (lf 122610245099679)) (node (node (lf 100615582834835) (lf 3424565) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040452267) (lf 131952670539816) (lf 16040452267) (lf 16040452267)) (lf 127008023044291) (lf 15503769766)) (node (node (lf 237589) (lf 3277151) (lf 237589) (lf 237589)) (node (lf 101167352037526) (lf 136354475212896) (lf 101167352037526) (lf 101167352037526)) (lf 7449747535) (lf 139104396091627)) (node (node (lf 87650737709102135901454371) (lf 3506559) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723839311931) (lf 999917878962077846) (lf 132507057660081))))))
set_option maxRecDepth 524288 in
private def p2314630 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x23961ec811f005e00ac41089d513ae220c43c89f512be21042f185de90fb21f44724c6f902a23ec4fb89c698cb19f462bc5510c691e6e3cd807c87b3315c21880e507b231945118c6f143631c61d9837c98df066c0308a0b000211240a888bb10ca230c0e78c6d902e31ae3238a4a98d323ec44189f5107931960cd80610002280c21c843f02a203ec45e89e511550f6662b811f03360184016802b0002280c5238c6501f622ac43488bd02a20f646274c67875e0df2632c36510da291a631c9eb13d131864108c5f93ae21e447e835a98af000c08f819b00c200045018c5101f622ac43488bd02a2315c0a94c5d876e315262bc02d00560ccc1ab890310fe258c6074c55848a0dfa607c02f0056303a629c853107e1ebc5214c51805a00ac198835706d630ce3c688fa982f196442048718caa17ea436c02d0056313a375c67f0c0108de017802b10d9018e61589068007047c0cd80e500c621c407782371436285c112806100060004501843105da08cc46d8869117a05441ec83d107020edc523802d0ccb31341a9423781ca018c43880ef1436285c112823718a108e63d4883e846f03940cd811f10e203bc50d8237044a0184505800114060ccc50f8151186622f42bc88691136208404889d505de304211bc11f00c621c4077822503360184505802d0056000c0008a0306ae23ec441891712ce271c4fa86eb046e28ec46c88db10ca21a446188bd02a2054c2e88c170cca195c11c81cf05ce30b61fc83de8dd71bac3778c2c98a3291c622c3b706fd24162a9863491bf2204482487180c6089408f819b01ca018400180011406314c50d80fb115622bc4348871117a237c0a88233046e0ccc17682e718a2291c1ee88fb1106245c62283df07f2288a629ca2b00c6285c08f80e506ce0da46298a47044a04645068a05004e315451d8c0b00ae289c40c8a370e36290c62b8a330392288c62dc3bd18b30ca413f4c57941a281430286ff0df617ec28087cb0cf6029262ac02d00561bbc40c8a370e120d5c51388fb0c12220c2fd89f50caa2112629c22518a2314c51d4c0593f6301443d89ca98a700b401586fb0f5230bc1ab4c518dde3102627c357189b23f443c8c4b93ae2082211c42300f9312643f8962988f262c4814c3f93d6257a61ac9d5183b27dc4fa486d9862275a031c225023e066c072806304be21b40778a1b183a291c61a8579044a0184505802d005600045018c4702a222f41bf838310d20ecc218889b14460244177883f13ea220c47d835b081a30fa623c3dd066623ec4418917188a288c1fc843907bd31161d9837e986b30d46198a23143e0fe41ee88fd10f224b4621c43908ed3076112871514761bec3d48c1d04720bb4620c83f187b27d4615c8831843275441042399416000c50180910472227446ec9d311b9307638a8a3b0e4e290c50d82250df61cac51386ff09ee30cc50f8a0d140a1f2c05285e1037a051c0308a0b00060004501808f0cda08e446c88db10ca21a446188bd02a618842e88c2b086210e40dd81cf0d161a02436c063044a047c0cd8061141600045018a2b183a291c61080fb115622b4457886910da21c445e889d11be054419983dd11f6220c48b8c3d01220bb41ef8405187f205c5254c3d844a307452380031406023c11c870b183d30861128c1d148e08ac6108a3a983b1c5460e8a3a98770bbc41f4c3987be30de4418916986730cc1c14c35941a28141d9838108ba116c0524c33941a2814230845f014930c643c895f0bbd308e2f3858710790f7619983d7805a00ac1ab43519026177a031c11f033600b401582e700c60f6c1ee83d718461bbc1a88c2f982223ea616c8450bc62052611c19b05ce018c1ed822500c2282c0018001140628ec611823911b6237446f886910da21c445e889d115e054c04880fb0cca1744615c6fb0dfe1ea426d85e718532114613c96b184b276c4fd4c23947608940778a2b183a291c610cc0b144e1c8c60fc819146d30763958c0b144d306e44e894793a6251a60cc6b91029305e2f384db0dfd305660689d498272754608c88313ea20fa607c5cb0bbd2fc65f888fc981b220c4fa8840981713e437f406380c60184001800102a20a54604c8c111db26e44764c07866610141a94c058b962052601c2df052924ee255855f0a7613244a689e312752fde2ce8bf6980308fc37f4bff8f861d6a5fec6b30ec61d125fdc6b30ec62f143a28bf993ce27dc4d44bf7860a02925fac6b30e992fce2b7863297e327ac4eb4bef81ea03cc5f54bed81b62b724cfc9c5133d2fae1178231177f2efc0084be982b20fba5f3c1690c61266643e899897cb03bc1b64bdf97be259a5f1c87911fa0d525f0c86901ae219c0084bdf910625725e5c01104262f2a5eec7570eb60b642b7807c97b7182c2fe4bd98602081a5ebc89b17ab01a45e9c869111d2f464318010979f154c3ac4bcd80222f2e034886313c622323c6c9f7120d1e2e3c6878b00f92f26224883e978f1db45e2c40d10612f0e27c85f8978313bc2a684ba977f024443389e511352ef64348bbb913602425dcc87b13d92ede4fb89d4976b12dc3aa4bb3876a050a5d8c1070bf92ebe27c8bad848a1bfa5d5c05304f92ea61c98820974f0e341ce8b0697432e845d2cb8917222e8e3828b9a97432e845c1870d170d2e863838719171d) (ReplayFast.packedGroup 6 0x2e5a68fc88313ea2f2268ec35706b20e141fb84a487a316f41e84d1b875e3466122827e884710942114d1784921bfa68ac7cb1a27092437d4d11875e0dea687c1df0d5133962808ce49a1b13fc68686f90c021f2c3e4810f0149343601184ff0df21bfc3e5824e9a17342c5a58605168d342e304860f16b534266808d0915e21c745a64d098e521c6c57c4d078f96202a682c06d00de02dc3d2880c9a0334045c34d03873e01340944d0196a61c8c57f4cff99fa2d3c3918afa99fb1c243858af099f717ec28f860099f306a40da84a099ef16642c6880a99eb0eec0f0814299e718443564cf189ee1be2666cccd06ad33be194849c99db0e744104ceb901a0be44014ce9847a0dfa673c67909ea17fa672c7c90df1338e218884099c313e42fe4cdf910627d46634cdd844a1c0a66dc4db0e0533662248cb299af28fc3b18a3699ab0b9423d4cd38f5231ae21f883e98a7089437d4c51948e31446298c6a9993220c4fa8844998731e45154c7b9106259c2f34c6b870a20ac40b8a4b0006284c30986471465314e6288a4718d60e1407283870732286c50b8819102e0df41bf8a37149610c41228a3b0c8e28cc4298a43178e314c63bcc1d13cd31b63d78c1098a3291c6288003142631dc5158c7b105631b43098a3298f70ee450d833118f531de0018a130c1a33244154c51948e03946288c6d1466215c42488531446292c5218cc318ed334644189f5199d31460018a13005a00ac1dc83bf0782286c5118a1706620d5c47d888313ea10fc628883f044a08ac3d486fb1475333e32e8cc6999b0cc450d4cc98006284c30680e5005a00ac1dc83bf1436288c198835711f6220c4fa8cc8999710fc23b4cc98bf61954663c43f108133166598c5f984e179a62ec9db12d52f7e5ef85e6989f27dc4b34927837a050a11bc09108a6227c4dc89268007000c52383a3005a00ac41089d710f223f41ab8813046d25f6016802b0662313a2bfc57d0afd245e4f1897c91470c7424d487793061f96048887711450f563f28690800703940018c5d01de286c62f83850736288c65b8a1f07aa220c48b881706660df45258431195f10141f04c7d8b4e1a4262fcc5d01de039450d8c7d14460ecc65b8c5f143d31ee63d83d698fb00b40158c7c98eb220c4fa837d086232ca62eca2b01ca31d46578609144e206451b838b073e286c50b8c5d0e1228ea657c385195e0e2c50d4c75945631d43028cc6994323fc1f0887b123531d651580e5005a00ac6628a2318ea286c1988357120621fc4b18ca1198f31b45194cc581ca28ac016802b18da28cc40b8ca11496258c206887f12060d6a661c431087e0df450d4cc1904a0df2635ca2310ae212c6358a32997f136c3004cbd82d20fd265dc79100f932763be880698eb0ecc65748b78f7a20f2030c6611085000e0018061116e291a638c79510190f463c8880c86cf1e5464e406180060d9c0778a1b01ca018421883d118e2288a5dccbb911fd0f462188147073622f41fb83d118e932e65dc896080c303940cd800306ce03bc50d8061070a0e6c5118cb7143e0f5444189c7073e0ccc50b881906fe28dc12285c914761ac440a43d592ba31e2030c029005604a445e88b310f223f4016806114460ecc65b8a1f07aa0d5a65bc45506f932d612286fa80c300a401581291162220c4fa88b510f624bc0304cb38cba2102030c47b00c2282c0008a03108220fc336866705ca0f621b3c00306ce22de1d188b6996313e437c48b7805600a445b4cab983a261245ec02d005600a4094835b10d321b44594367948e01840cd800114060d9c1ae80fb115621a445e815302a228ac00180e519560e1465786050c6e28ca657ca0d140a17ec2fe837f06fa06e42cd8cad86020292655c02b005204a4459887911fa0f72652c86d12590d9e001802b0052286c1b3835f06ca3292654c661194f1a442bfc57f107922de09488b710fe277c410486d93d623f21b3c003005600a4436836106ce329609488b310f223f41eb4ca38c0617ea650cc0f145e327e33985fa932b27ac4ca4c9d8f2e01f2436c00310d9326e4ef8c99931622da436c38b005e00ac0148129116222cc4418879120e257c4364c97984a20fa64ac7af107d324e27c85fe99230fdc1f74c8f8f6a1bd2646c90713ee24aa645c87b13b13226377883e990f23cc45dc9e3117532164ec89db125d320e0dc846898ff21042c4883e90db0d441b543d98122054c44d811f93ca22f2001c19b01ca047c1ec80ef000631fc519886d0862320c6368a46981b303447d4c838cba315a436ca23143621b46388a4690db288c519886d1042275444189f500c200046418151117a21a4492865d108220f417884529907292c41089d710f223f40168c0690db051c4368333143e320620e83ee98ff018450580010d16073c46188651176054462fc02d00560ccc63d835698af305441048e58f6220f2238c329094511be33a8c5680070f640778a1b0006047c07288e508e211bc218802d005600a462f8821148e0d6c47e887911c609a450b83b706f9317e016802b18bd23961ec811f005a00ac4728a4718fb205c5258c7b081a0d6a63dc90310fe258c63c4c77805a00ac206835b11f623f463b88fe98f300bc0158c7298ef220c43c887b13ea24b44f6883f08ee1f7c4184c7587de287a639c5c90bbd)) (q (ReplayFast.packedGroup 6 0x385e32c8e158f6a20f2709c2a707d9384627885fc9c1f06bc1f74e0d834e060c0f24e0b837a1a42704c18307dd381e3b688309c0b1df43bf881c9c0721642df880a997713bc266852a8f3f0fd41f6818717b91e4e3c98cba8f3b1e7403d879e9287278c4a14e01848a0dea6ffc2451a2137f619c844907c137ee5e4883f1bf310e4583446584960e0a231c465013e118a6fbc8211ae617b26fac4511be719bc4204c4395ee2df45928315188537c6281858f0b3a201a6f7c46117ed37b617f82aa8af7196c348857b0bcd109e03c807b084d37ae22e810306f937a659583ff167d379e2b985c09bcb0e3c6f1c33908660daa6f0c9c9102932b60238cac9bbf0ccc1988b049bbb2a340524ddb836a18026bbc6b10d662e326a4cd491aee35c244cc9e31131376625b85569baf20546bb85e69ba3136c6e84dd5812203dc44f89b9115d374e19983529ba303942f54c9d816e02d43e18c9c92c3276c4b04dcf90322ae24cbc9db132d37364b7898b13fe20f245ac9db1169372e05b80b50eba20326e4c9ed12160db2488c9351221371e3e1806e9a6334c441f4dc5886212826e1c44906d937063868abc976f2edc55c4dbf8c061c945544dbd804213fc08886009b771ea43ab4db98776126a6dbc719159136d610883569b6730d441e4c25902a20f461289ca9b6308fc37d4d8f816e02c43868d8f0a59270e4e289c29b5f051454a4d9d9b3a179a623c81b1571258e4b18c4706a936b621c883e9b571ebc2708da998be20f26d3cd7906d936963c6895c9b4718445544bef86da2fbc1b5489d913a024243cc3ab10f22a626d0c713157926264c5898897f32fe43a34d9f9532346c55e4d9d989e26126cdc205055536664f988df06a5365e22a8aa09b2b0cc41a94d938f5e20f26c8c9fb1079363e27c8abc9837306c0484d8d816e02c427c86090a59362e1048d8981b60d5a6c3c8171591361621f8cc706d6360e4fd890b93b6242a6c0c9fb133b276c4ce4d7f820e0ec40a14d7d820e050a6bdc3a9104135e64b7898b121d35de4b489eb139135d640b8819159a2ae4206821106b521fe43f896f0bd135ce62789d49ae303bc2f44d6d9ada0d526b7c0b501620edc68c4d6d989e23ea6b5c7ad107907060e0869090f302d40588385072e21e26b4c24b0e05359e12586fe9acb155c31a4d63816a02c43908281153124ce5008479110322044994d618aae18ca6afc7ad1abb197441e4d5b887e0daa6acc0b501620edc1404d578ba621926aac0ef1aa710cc1b64d51887e11e26a7c5cd0b9e2f32483c90713ee22c26a6c7631061352e21f836c9a930ce440a4c9786d6325c4854d47907a35163d486f89a870e146a0c33106dd14362f5850d024934fe0e280d9024534f6218838290cf27944334bd797ae024269dc0ef0bd534e615f82b908f934d6198836c9a5b1d343a385630a7534963da8c6a98e7070c21e847a985703641aa49f581b631ca4d4c3f908f1220e0728600906b0e7419983f906a501be03788171592220c552881b157220d44d48707157926a640b8ac9073a206c55c8ac10e3e1c8438c8aa915322b14615881b15721acc05b80b513ea26a4419884d100e2ad43d4883d107e197421f8aad175e2a724d4c9f5135202dc05a880d10161d743d48747107e0a0c218843907da2a8241ac06f102e2b2440d883515712f461228382910701bc40d8ab9102e2b244418835906a20dc5db488d911a01a25dbc0b7016a1c6469648839582220c03749678caa1aaa441c88310362ae440b8ac917a22edc4b34bd1816a02c4390870715322af468d8a9d177b0e344104967816a02cc4b38bbd094a213c3d68ac4977b1ea405b80b5090a1eb44058ac492cf27d44afc431107d220e40d8ab90d66205c56480b50166128424d8851109e0e1455a8ac50ebe1eb441089d5110626a44fa8745107a14c432a86591a6901be0378ab511fb191c566487984fe091454e406f959a259c34a882315922ef455686030c0e2aa454a83a301b6208456089d700de21e43b0876b11fa257c5628859154a10341aa865110262f442ef4bbd92ce208c564869515822b345288a0d016e02d40538d2515521c945628859154a0e7441089d500de220c3ae87690ed627d440387a90ca220f441f80690cda19bc2208bbd111d34962e4896710462b2434a8611152a349469bc3a3104134d63168ab09a4b275c43c895f11fa2b2456683a301b620742ef806f105e12f43ae835b1a0b08243714bd194a2283405384c3097e1774034835b06aa22340f8833710c901be4eb887913d2275444189f51582025c04a806f00da20c431e83f7081a10145588aa5154218b442c8557158a008c3d682ab107e10c41f64967816a259c56488191a49259e05b80b30d5619546828967155a180c5e88aa892cf341405b80b30d56195405885c917a22aa43088a950746036c41089d513ae220c43c896712be179c2ef84db1a6712f42944bd1816e02d405887250e562b1454c880b101a1ea436e883d050227d41c28c2a90cb21945e84d3188620fdc2504d2f89c2179a696c80d1589341605a8ab91a0a34ae38c8ac493b327b443dc87b13b22082694c3331a4f036c1aa4d25957234143078ac51a471c6c55449bb81221f044508981137525364f1894c885712dc2b684d6885310ac03b84289a431ac43598b910f86) (ReplayFast.packedGroup 6 0xbfc18182069d0b09243814e83971235345cb4e7d9c9e1d52715c0a30b2e1d6c50882a89bf3166c2cb84ba9bc3012402285fc822b06dc08a4c818b36141a544ca9115112ee621c8449160d2a464208a851bf12a365428b171ad62c52544cb1d198e2c1253cca79172a1d8c5c34a8588922102341c09f0d0d1a0634180a10d012a060db811294fb1c743938b88921b02c402c41ff83fe243253cc7610eda2e1253aca55162129c656d80ef161929b6086837c94d30b1c3ab4a65880a1db452a8a61977220c252ec049008e1c0a2f2c5e506dd29663aa8a110f4d28161018a0494ab08446034a5396220ee456f4a3186660e64108835294231d54166875a941307241d2847c940b0b2410f49f7991a11da012ca450049276e51689da93a728944e949d1943a27424e7ca4d139d273651a89cc939729244e549c79482271a4e2ca29138926e650a89b8936728f44d949a5947226924c8ca191321263e510898e931b28c44c649eb88aa3202052ca110149262e508898a9303283c4c040438062010a01cca07007124a6013892893cb00d471549e385e639f202cc03100b10156018805480af00c402b404f8152013a028c0a900a1013e01d804e80a300ec02840a59412029200ec01d0149006e00d80a4803300640524025951200924edca710049274e534802493a3298401249cf952200924e6ca790049272e5468024938f2a1401249c594da00924dcca59004926ce5408024934b29f4012499194ba00924c7ca650049263653a802493172954012498194a6009204dc09b0049026604c8024809301240124047808e0092021c043004900e601c802492532814012409d813a0092022c045004901a64948068802324a400848cb9252232a445c929111502464c0809090e7260443948939372224a43ac9b910e921be4dc886e914f274c453486b93a621aa4bbc9d31349244e4e9891291ab274c46a48ad93a622b2444c9d3111125d64f289b2929f27944a748e993ca23a2469c9e511a51b0e4f186c29247278c49148e793c6239a46cc9e311b122a64f188a891e3276c478497393d63782259c9eb096525be4f58974923327ac48c48cf93ee233a49ac9f712e5227e49a889e818f24d4063491f926a247a45cc9351171162e4c5858a9143262c45048979316225a4aac98b12ed24e64c5896e858b271416241ff938a07fa40ac9d1102924de4e7881491e3272c40a48cf938e2052466c9cd10291b0e4c686c2914f263c36148a593221b0a2c5c9550b1512ce49b84b2914324e425942c591e20b120ffc8cd03fd227e46781fe818f229c0634897914a031a048c8a10121224e44f809080d3225c0344891912201a243ac89300d1004643a801090e721cc008486f90de0042435c86b0021343600e8d0c97d700fc5f54e8190422dfa6f8c0491be136f600e8dbc9aeb0e646ba4863805a218a69fc39b1a7d323e35c8c8e9cff0f047164def809237ba710c3c11c4137ae1d88dea9a1f2144687497d871a25f207cc03d01f10c660568318839702ac0e541cf8156073a0e6c0ab03990c5e0568316842b00b410a40fb807a03ea07bc03d01ed08d601f8234846700fc11944e9808213a2276c04109d913ae02084ea899300bc264493b805e24ea2d4c0af0b51013e014804e8b5702bc2d5405180520142715c2c91c5539f605a8e7c9bcf02dc6f345c7816e171a283c0490a0d140e02485028a0b012428244d5806e135202cc04300b1170605b85c08b8b02dc2e245c3816e170a070c03301c10cb605a832c865702d419541e38166078a0f4c0b303d10156021805480af010c02b4c038562300a0f2c0b303c92fde0248bf6822301140884113808a044a08ac0450229093e023824e822f011408b44d3806e134a071c03301c50cbe05a832e844700d411141e78166079a129c04704a50946023825089af00dc26b44d9806e1362110c0350441087e01a821e9c1b02cc70640cb8066032a6ecc56d1bb110ae01b842a90c71ac435d86bd0022085443189e311a139f6163832e9cf707241cd84789cf301ec2174e7780a6050a73ac5010e05306635586a503c218724e4c9eb13923062739c1db094939c62cf8591101539be4028593101939b62a8862c9cd7014c2964e6987162f924d7c9c5135d27a64f488209ccf13e43004e6585fe0fb2731c44f107d398602981449cbf08741404e5d987a357272dcc1d1ad5391e1a988ff93b623fa4d5c9eb1355226e0c1849e911f19343dc8091113627944478e470ed61da40344e59899a12ea4f4c9e913ad395e0d383ee9cab06cc1f74e538b7a1aaa728c0d30245393e3c0878300f9393614f83ec913322640484e4b859a0aaa724c2c106a5391e41884150826192c0344e4585e20bbc1b54e4388a23906331884081b3036420a83549c7f05fc1aa489580d2260444a4e3d8cce17442f34e3b8ec220c2350c6a1101938e64028573101538de0d684a286d30da40914e3583be1282433c86700212f4e18b806917a623d249fc9d3127d38ce15283ec9c63082470d4e2f87ee0fb249ec9e5127925ae4ed896b0bd138b630a882a99b71ea441d8cda8197032c0c280e099b7336c2f64e2b84060882714c0530275389e10283ec9c4b1ea4711c4db0df1388602986150285387e029852e9c3b31dc41849e993d627a44184e1b8eba1b8a70cc6091055))) (q (q (ReplayFast.packedGroup 6 0x17342e7815310d60a241f24f838bbe1b1c4674f7396323cfc5638a8b1592292452383330caa198432e8b651f0623ec61b8f5b080218c4316814707ca0a2c5cb854b084620e438e8f729f070ccc1ab8f0d81b63c327c0c36d16313dde7b88f41107e32cc7bb4f7f87c23df60a386309eef2d943d48f769ef7041c2fd860b1ef31c8c5aa4f779e7e1c8c3858b5519622e427bacac71516291c7778dd31e360fdc5dd88390f761ecc5cb8f738efe2e6a7a0cf3f158e2a2c5648a49148e0ccc4fd89f911fe3c7c1ab85c901b62d94573871d0e461c2c5cd8b551e822e427b8c46d066600b4108820b041e3cfc41089d713aa277c61f886d183a262479c8f651eda3cf41a7883b089a112c74d8f670396036c7ad88b70f7219146a788951edf25cc2ef84ad11493db640d8a7a869f20844ea8c1d10821984331883f13ae21b479c8919187e083c1058211005a0ccc3228f1b1a9e22545dd89730f761efc17588a5095a0f7c1a785de9ecb206c55b4f3f90362e22756c333152e2a6450b8a1914b62c0440d8af91042275c4368f3f06ae3ab406d85c9159e2bcc383871f0e322bec5788aff1e83182c27c86f90dfe17e467287cb0cfe006c79a4f3f9042275c48c8a5b142e2a5c1998f3f1e7a3d0432a86630cc220ec78d86311776051c17583e69ec70fdc0a383e09e832a5c50b8a5b1042275c79f8f3d10da3ce44ef898913aa30742368333108211342258e9b1ece072c06d835507ee20e47ad87b10f723d0279ec82113aa307441e883f0cc619847b24d65902e3cf46b28b430e423d8a7b5c82113ae21b47778a2314ce2a8c41f8f6588963d6e78d8bba9acb205c79e8f650cba198433186550c423d84199843907f220fc7a48f5b1ed61c84518870b15ce2d947b48b1911f621b45c88107186e24b430083e11dee13fc28081470efe1e546b24f6b903618c45c4814707c22084645891a9eb70ccc21c83f91e92188440b8f3d1ec220fc3d48f650cba198433186551eb6374c47d88df10da30dc4f0892d07c20f7c23c8477028e05c417580ab06120c5418788211736291c5458ae716ca3da440488991632223431a81070aba163467d85c09eb7188440b8f3d1ec210e441f83f91eca198433183330422206c5c48a7b156e20847ad89d69ed30ccc5458ac71ed223ec3c68c3706da3adc05f83e09ed30ccc79c835501ae2a2c5638eb71ed2242275bc36d1c8a3adc07c4f6992320f841ec83de9ecb3d841998841089a112c21c8b431546299c511882113ae277c43689891e723bbc74d8f671eca072a7b3cf1b11893d9606d835704223d8e40d8b3a9ec327ec6458f5f10422d0a7afc9fb11fe2804440843907f211dc1318dd29ebb3d2c14b4f3d8666188454b8a5b16022bbc21c83f91e7a208441f884113ae198c3308f5b90da246479c835507c20f7c06b83d89eb31ebc59e4c0982a6302414b4f57970e1eb45c24f55967e1eb45a04f538d662d827a8c3bf07662b427a7c19b06d93d36304852e9e97173435f88f09e93036c73d8f47994a0d5214ec29d0ead3cf6500888113f623fc1fc8439142e2a5c3108dd31e863cfc79e4f458b9217a27a1c3f9038611e27a0cafd0efe2bfa79fc2131e113cf64fd88ff1e7227e448c833308720fe41f08355017a054c460864510e93cee2e488f09e730ccc2018e3e9d47280444089f9123227ec47f833308720fe41f083df06aa11dc05e815305be3a8a79bc1ad09413cd600e8019008d158e3a385630e993cce08f88e9052e3cc61f28f2f817a054a796cb9d0f5e2e4a1ecc2eb07b13cae79083e09e532dfc57b872110362dda793c4f91e4b1f0c37c4f238f5a2f22790c91f14013c7e1088eac9e3b206c5b54f1b8c9219145ea4f1987423bbe1998eee9e2f206c5ba4f1590322e2a789c7af1791353e105820f1a9d3c466198a309e1f205c5b94f0d9de62b9a785c5cd0b9e2192784c81b15f13c1e083813e9e0b036c56745d98bb221aa781c44d10813c0655d8a7f17ad3bfe3958b4c9dfb041c2fd4efb8bae25ca77cc83504c611da77bcb011dc62e6a77ac31508ed3bce1d88ef1820e0df2777c401041e0d4a776c31514113a7e74f881b1dd72dd4774c637170131ee63d89d49dcf2ee47484ee591022802771c315073211da612c6b90f6a3092770c9f910793b7e2ce85029dbb35c458b4edb8b1e170276cc44d08962f5a76bc0e506f93b560a78bcc9da727e44204ed188022242767c867115603da60dc041089620f42c38c1b09d53b3605780ab0d212ac6558801d0032006c4c64ecb899200444a04ec9866625ca763caf516e63b161d088209d5f18dc5bb4e9f9d5e3a7a761cb250c6e2c8a0a8cea302a13b0643588be9d7f112c6ea4eb7915a2272757ceb71d5d3af640b8b029d772a1475cc97313f13ade31b881717013ad60e5887511913ace020858109d600444a44eb1902e2d9a757c81716e93ab6199886d12e60d5c6e986b50d6e037406b840110ca19144464e9f9d3e2dfc755c63716e53aa621c8c0d14613a9e5768ea58e422c9a751c11f17753a7e74f8af71d4318dc57a4e9f8e422ddc31b8b6a9d3b172c2f44e9b995219145eb4e99873a0e845774e9787420e345754a3187f228c274ace9316d2199c5ad4e938cb219745ac4e9186720daa747c5910b3614b2746c2a70f3d3a2e07785ec9d132c543b18b109d0f) (ReplayFast.packedGroup 6 0x2ce457b8333080a3e6456e80db06aa23ec48188df189227cc418864f0ca23e6c2e488cf0bbe1b2c7cec81916ed3e6e202833306aa240c64c8b3907662acc519881916ee1ddc5ea88c5039e340c685882a9f332bdc5598a3314ee101440c8b7714aa23ec46f8c4f183a27cc418864f0ca21ddc44688991f0a2d6c2e48c238cda308a7cbc5870bcd3e563368c5f116d3e4e40c8af89f23206459d4f8f90322b7a7a8cf51103220ac3068b5c9f1b3e343238af69f1b112c22686210c8e29dc5198ab316fe3e2e1d088211f130e84199840513ae2754631886d123220c478c8dd31e720d542b4820b01ae176c446889110d6233c45d88e70d7e054c14b83e49cdb39b41bf4f87856e0f927b9c4f90e053c7e35b86b510cd3a7e32e8f44930b26145c088171e51382e5bc87b516f5260e1cc83f908720ccc47d890310da30dc60e8c49125a0f841ef883f108211e423b819f05d616240b8830f11322eec3f288c3111a047c4c181cd02a619c406d85d50ace177a6b2cb7d0f5a2dea4c2c3331d3e3594581898515d20e7c7058b45087238aa74dc5cd0b9e219a705c0db06660e7c74d8b9f1c160d544818c9911f6307478f8cb310822d9c32a868f1a06048c5ab80e50c1217ea79ec0bf01f53c7e1cf8acd149a0f34218844916360ecc40c837b06fa2e2c0728123037a127c25182d105ea10b43858187172618cc318824b036e165c79a4e0b9ee610041fb80db073e292c5658a8f06660d5c48088fb120621f460e89891c1632cc420883f16ce198c33087a91eb61efc17282ef172609a40268cb116ad382e5258acb151e10c4226844908962c6c7ad83b30cc215fc705849e9d37036c1cf8a4b15962a3c19983cd1a6e275c4ea89df10da1c8460e89891e723bbc1aa835717160fdc1fc834f168a3cf4218844d08961ea441d8f5b1d3622dc3dc87b1037a2e4c5cc8b9d09420c9c190877d0eae1bec768c205055126165818a4b151e0ccc3108ed1070a0e241d0839916362e7c5a2898510323e146f58b8b16ce084432e85c91e3e32cc4fd89f911fe3174478891906b217a435b86b507c2037406b886b033622fc0a94f1f8b922b345258a4d15962a3c1998431089a112c1bd837d01ca17a44b4886d12e60d6435b86b10d6a035c4338b931e3e2eea75fc44d1d7d26165818ed107422e7c1c48b1b07322d141c28acd149629345658a8f06660fdc200834b10323e146f58b8b16ce19742e48985196627ec4b08c5d11e2177c2f385e90d621ad478d84c501ca2e4c4a284eb06fe3c7e1268ca7849615e479a49858b921974218844d0896127c1be81bd01ca17a449c8c4f13fe26146538f5a9da32c0c19986211da22e7c78f8b4508723dec5188f149ef723ec4368c1d196621045b386550c1a17ec438810716353dce1088f149e3f18845818ed1173e0efc5258acb151e20645c58f7b1ee63c7c7c28b6690e324244fc836d108203944384f1f99663c7c4fc4f85877e3dda7b9ca4b15962a3c21884491ee62c6c5b3837d0cba039478f89690bd13dee3108b031da22e7c1df85c916ce3dde306882a9ee710c42248ef116353b465658a8f1042275c4368ed1168a10e47b8c34f10693b465258acb1042275c4368eef08da2a3c08c8ead009e112c22689d5183a277c4c48f391e813ab641089d710da3bbc79c89df1312275460e8f73069d35966b28e9e9c570fe47a44d658666205c6b28e2b16023a5c1d1881b159e2be47568ed1108227ec4fc8c5d0e0e1c7c38c8afb15e22bfc7b68af30b92179c4b984db0d661be43e18afc9edb041c6704ed195f20e8c56786550cba2bcc08385fb0c161c7c5784ead90362be41d18acf070a0ccc218837d06f6039408380ff15e619742e485e912d224e44b989ff0d6220f457d871f0f52092c37c8af109e62642715cd65070a205c1c483a107320e7c5a18ead16322b9c7bb8e2b1ef62d92736cf750496180433e8f349c5721044fc891913f6317479f8ae7158e2a2c5648a49148e2c6419983cd0b9217a447885e701ca1acc35b86b10d6a2e5c5c88e2b1eda066c07883e110d619243228ed09c570b746f5837f04963cd43e68e2b1cd93db679f89fb11e21ad43588961158e2a2c5648b191ee23db422d845d0af237727bdcf3f020e3de4670870b172133863058ce09eef3cfc32a865d1ef62d927bac24b0a023cd2756cf3f15ce2b245248b1906660f342188ead1ee220f43d48deb06fa0dec072810701fe2d942e485e912d225cc35986b1172e2e44125824d008a3cd42a98e2b0c593dc64fd8c5d16322b9c7568ef316ca172476b85e89edb1f9444e8949115a03dc06b84eb1e1b13142ef4ead8cba3bc45b24d65902e0ccc3108d6508da3ab47b88f0d1042275c4ea89df10da30744c483d71e723bbc1ab80db0e423d947b6804f1ee711342258f409ecf302c5a64f419ece072c74d404f866620844eb886d06ae036c06b8eef1e720f5c4ea8c1d13ba21f448c883f1082198c3308f5b05ca0bac177826907ce054c39588bf1112013a786cf7708621134224844b159229247b88f411ee620f43d48f0d0f621ee45cd8b970efe1d542a5842310713c367b88f411ee620f479f8ac71516291c1998621113a3dd447d890318923c342e488cf0d6e1ad443580d71f053c3661b8ac715162eec08f889d1632291c1998b651e1a3d6c03284011f06)) (q (ReplayFast.packedGroup 6 0x2eec78d8401041e0c44777890111f6240c6248ca10fba0b12650ca8b148e1ea414182890eae3a6c3c28f8317110f7606d839f1082112c226883d066634dc5e789d713be30fc436898907ba0d5c766821104163fc444a8089116e1ee46a78f6e869f20f43d488410872112c2268a850c420ccc3248ca1173e291c5458ac716322b9c5a1884f173635ac3d88b971776224c08f8f1b11923fe4200820f03962d942e48df706b2035c0a98ebf0bd225a448c897307ca3c7c141834e9bef20f43d78841089a23ec4818c4f119e26242f386910962169c60d4ca1908210e4225844d08622a141d08bcf1d8a275c4ef886d13120f747668f4114be37dc7fb468d8666195433186610d1a2a5c50b8a5b160218c40a380cb19422b3c1d18d3701b6275c436891906aa100478d8fe11d5a20fa650c65d15e6296c50b8a970cc2198c32a8ca1107e3ab448d8c8b10423a647b48e969d5b0f9c1f082b505d63d6a650c4491fde2baa346c68d1d5922f62b48bd48d1b0e7c34780db0d1a02a4563812919363b12346c39f0cc2198c32a86210666021c5cf8a47151618c40a3868d107e3fcc5a1884f17361ecc5dd8f1b08023284777468d810e2a2c52386450c920e7c346866110763f847b58f1b109e10047778b9b120223ec4818311138630dc64c88bd0fd93dc647482969ed3041c2fd860b121a3fea756c68f0c423ab47b480ad158e2b2c54d83a11d8a11244f0888108f62a8c427872715853da632e86610cc63dc45cf8a4715162c64224838917923da41fc840116863c6c4278bbb0f662e6a7b8c66106660e845e78ec513ae2754436878d07ba3c6c7b8844914be3f82756c68f0cba19547fe8ead15262aac08385fb0c161cac5534ffd86662b9c5b281070c6217ec0a380cb0c1624347fc8ffb16860fe41f08c3712560e6423c4ffb820e0ec409d848b1de13fe621884391de20ec45a14ead8c8a192432e86610cc61954310833307422f3c76289d710da24641ee8f1b111a22ec7fc804f000e295c5378153020e0f842fd83f90c163ab27fcc43108723f847fbca6714ae3bcc53740878cc2198c7f8844b010d3dc6027803d007e0dcc52f404f87423b144eb886d07ba3dc40274ff584160d5a615c333080630aa7f9c3331c550d3e3ab87851711021e06d839f0cc2198c1998d371fe2275c043886d069e0d5a7f8c0db073e34dc5e789d713be21b464c83dd1eb600f401d81249fdf1974579843108723bcc5774fed87ca3fae14187569fd309941ac4ead87423b144eb886d07ba013c3958a6a809f0e84756804e9fcf0e844108bf11e712f3e1d08bce9fcb17ec0838ae69ed720ec21c86610cc63dac5a14fe3880e20c415b83de9fc311342258bba9fbf0ce46e14fdd87be0f8c1a081529faf15ac2e049858c8e3f62142c285130a3f5c7ec4fdb93ae275448c8c1d07c2188c4204fd98c7a2da27ebc64713093f5663b88409fa7206453d4fd190322daa7e7c19b017e054a7e6c19d1f513f2e47f891a9f93006c4c84fc7801602f41ac86d304293776778867f0cfa116c6ee4fc58036272a7e1c97d14353e9e1998fa69f8317b42f380c301ed3ad65ea8eb517753efe3da8b909f7b20f445b87a91722201437d875705ea0c9c12582a89e7b083c1ac45a58b4a1a4275ac6610afe192c75a86909ca31ce414b4003805600a40018124917b112c224844d0666198432e868f11262eec45e88c1115e2f5415b83e502a63cf47284fbb820e05027dcc90319320492365c439089611343654df7808200f46fb8a8a9f6f374c7778fb584162f327d9c5d5017e17a2365c82113ae21b47778bd5177619843654fa986663bbc1aa8875017a23040a946cb93f6261c46286cb17752f3e6268f188d9715fc0e586908af7072c2bd42858666261420286cb0c8e28cc5598af71f460a140458bcf07320e7c59c8add1f0a2d6c2e4866f1f6a21025e7cbcf10823edc4fd4bcf866610140cf8fb907c10a167d18af7156a2acc5198621066610147d982dd1f520e241cc839f161e2ce456e8f8516b617247dd883f13f627e44788c63123220c41f083df0c9e19443ae873905060a1443a8b7b179e23043ab81530eb202e42cc89cd1bd6006a7ddc2dd156a28d419984050f521ecc3df82eb16fa2de41ef86f90df6247c12589f3106237ac3ae8f350b1e200a7d4cab314660ccc2028fbb1f5220fa7ddc333080a0bac1ef8fb992363ede47f8a551f393ece7d18af7156628cc53b8621066610147d58399073e2ce456e8f8516b617247d98fb593f627e44788c63123220c41ef864f0ca21ce40fe82b7112a23bc14b4fb394ee28cc5598405107e31fc4498091113223044778fb11062193c328888d0eee3e727d8c33313da279c47f88f1186e0f841ef81fd0e7e0a5c032820f1f5f054c7d6c0d706b13eae19984051f4a31fc7d4c9fb13f223fc48c8f391dde0f843278f8d117622327d2c333080a224c44c88c11f4a20c43278651111a3e9e77782b7187330e447d4fa5866627b44f388ff186e3e341f04fa395ee0ccc2028b7f07423a044eb89d518c6246460e883107be20fc3ae873705061ea43ab8b7a9f431cfc14b4f9f81ba0d627ccc60d1df93e361998f391e5e0d52365c985089a112422584391f1a191c57b8b0f0d960e7c56e8b39161e0ecc40c8f9916ed3e6e33685e89f331c8c7168b4a8d97) (ReplayFast.packedGroup 6 0x404e05980b70d5d3be680c8ef9173640745a14ef98e4e40645a08439108227ec50088ff1df140463d6883ea01f4044809900ea05318a40a7814b0c762f327cfc33308063e7a813c3f7093d40465cd9011173940964fd8c8b1d89408e77e8b06a043181c77e501f8e522d5280ec4391dea3b94420501b8e562d4a80cc3a107322d0a80bcefd16693bd61fc8ef4a02b28c45b55013903629f2808c72110362e1a77cc8811df136d606d8db49787180c5e14ef796860fe477b4ef997363be45a0500f973e1c9c5ce500d880e402e3b98830a0131ea46205005858220c2801c76b10613f0607b85e89d5b0ce41b68eb7017e3ab2621c60b1df9260e44488908d9713747f9434f9152219426e8fc0850b02ec07c404f850a013c3658af718862e041a7885513062ce2750cea10399260e5198ab314ee18f44c18a311f390d3e3658285009e310c5c0840515ee2acc5198a7706662df41a79003108231fc41f87b3200a27b44f388ff186e0f840cf8bbb1f62172c8045003880a27e463190029ca307f4728468d91fe0d521a7c285009e1b2c621886116fa2e0457b8449161e0ecc1a78655201a2b7480889ed201e1a3447f900b16b51a36306868ca01729dc5198ab31fc21014199900a86231134225889912ae193c3288ed90ee60c4439485a90fd9403e32a900ea02319542248b0f080a2acc5198a771062193c32887731db2403e7cc866d16b540361cf8a651f390d3e365804f08922c3c218828518862e042028af7156628cc53b833320023fec56e900513da279c60e883d0f623f841a78a3314ee402e2e4900991e220645bb8fad84223eb478f5007866610147fd84490c9e194476c892701ae3afc7a25005880a400e418876d1f393dee44a88ef080a0ccc7bd5001880a23ec46f8c1d13e620f441887b10c9e19443b98ed898872bdc5598a7706660f34425884716722df421c83f90732310c497892d125623fc48c8c1d1dde374c1f083df108231fc41f820b033e0bac7b8cbbb0f5a3dc27ffcafb19622bcc7fecf8d0df11b2e32386ca9f630ccc4f38c3707be0bac1f089ed11fe3fbc0488893177623bc4608fb10b9e3a6c0a9820b1f3d3fee1cf8d269ff31c747e94ff790322e1a7e6c8ff1a4d3dee6038fcd1ef53fce2e985e69fe3318c4384fef805600b41ac4c1b908211345428c1b1d7e17ba7bdc3e504160a5a754c39b1fe53a8e0a081430312079a365c04f1d7a013c1998285102e2a3c5658fef168a10e41fc83991fe62ba475486590cc6198432e8b671ef61b2c3068f3916363a8c5e4887112320f62754cea91e293fbe42a8fa3973a206438e8b8a9f1b136c7c1c5c90bcd3d863828b929ebf3a6c4b94f41896213aa79ec60917853b8e1cf8c2b1dde2f52755c4391cdb0fe47714ddd887221025f0c58f0b891b2e32a865d0d95249e19984011e791b2e7cc8b668af716542ab41cb9e8218b2027c04f03960b163238b7e8513219c7f041cb809e072c53b8a3315662bdc1d08fd90c423a047d1844d08963e220e5c647009f1b2c16282851f062c045cf81cb070a0e241cc839f16322d0c573884f051219740278b650af639b2144cb9b1cda3aac3728ae7168618842bd8649051115ee5648ddd1fdd0a265738ac71516291c58089ff131227e448c89fb18ba23fc1998b650b92179c7a2897309620394493857b023e3f3c78d8401041e0f941ac828917c1249e28485a7121a185c493869083970a141628f831d560a141628f8306662c045cf89fb1ec2213c0e58f8d15ce19745b28655158e2a2c5238f5f163239b47f7c10707622b245248ef10c0237ac1bf845b1ee93d7e330866311fe3bbc485833308920dac1148f5a83972c047b0884f039639b65cd8b010e222e426e1c6b11e7d072e5808f61109e2e6c1998f8d15ce2c047af8f6113f623fc79c8eef158e2b245248a4713fe262462e890b0666370c5aa85a71e361a4446281cb032211340ca836d16320ec47a28b651de2041c22d8e6c9b872b9c3728f5f13f623fc79c8eef158e291c48583330a12370c5b289fb18ba27e42e485e712e63c6c258857b918a25142bd84ea9f1b27ec47f80db06ae084479f4f8393f6322c7c18ec516053e0e4fd8c8b1d8a208474c884f1e132bfc38c8f089b8733847b68dc29edf2e5c3598b888af727fc4c489fb18ba02342bd4dc381ca370c58c4f6b88720fe473d4ef987f23be27b4c5a702fa1a427a0c1b30c653ca60e58ea1912623226fbc5650d21367612687029a9f03940924ca1848e0dea043c08710411f8645480fa858b0b14365cf2917011a362248efd161d0f66199835507c20f7c06b819f07b10f763938b7c869f3bc45ad42c5858a013c750834f0c6e2dcc324864507b90d3e42086370c9219145178a73155e2dcc1d08ec519161b2a043c9df13123b32027c6590cc228bc5398aaf15ea2dcc0438bcf009e3c6c7f042c5850a18843468841107a11342258439058a2c0c54b8a1714b62c045778649109e2bfc3d88bbb023e3c6c3f083a31a6e2fc41a747e1907a1ebc57d8a8515d62a5c420844b089a296c3d88893119210e457787a908622b3c0e583b11de22bcc2e487e10df21a4426d8d9c869f100419988211ba63e344eb82b312320f92162c34f073e210421c844b089a20f419986490c8a036c1ee8b9f148e2a2c5638b43109e2e6c6b587b1172e)))) (q (q (q (ReplayFast.packedGroup 6 0x40345328c1f1fa6112c80f8ed90f6220f44fd89f911fe246431e8f7aa0a71014418900d0ec2407c3b8844b200e40043d88f7b1e4220f280fcf3911f630743eec7dd10793fb62028333150e290c5618fe5108227ec4fc8c5d18c624644188fe307c205dc2b4887511823fb41cc839f16822b9442b863d1f9e3e147a28b629fdb05dc2b48895136a224447f84050666295460383550ef2082c05e8f4b10d53f962248439162e2d04784c3b310ae20aa77cc2d10659099675e8405009e3be47848727148e2a2c56382651fca407c7f6839f15ce18443038b5516ca19bc3368f719ee20a362e48405066620c480686510c9e1db43b0887511222f544608bbb205e27ec4fc8c5d11e224641ef83e1051a054c7e7800d0bd61384453501f8e4e3f945638a8b148e101419986671f022d944f6860711fe3fec5734fed8e4e3f945638a8b148e101419986510c9e3e9447d8ffb1e562b9c337860716c93f9620283331fca27b447f8ffb15ce184480f4fe5887211345638a8b148e1014199868b106240343b890510ca219b443a8b651192180c30381cf16aa2b9c77bc0db1ff621a468142659e121c9c32a8fe51dee0e7c1c48ae7163209943338fec84cb3c24393838916320e7c5738ac7151619542028efd16ca19bc33682651ee3279c60e8fb1107d09965638a8b148e10141998831201a1dc4328887517aa23045dd902f04ca27ec4fc88ff12320d6479783e09def3f947848727158e2a2c523840506663bdc334866b1f0227b44f388ff186e30746038eef07be40bc41f820b1ee13e063358669080a0ccc80686230c82190c1f08bd5123e2eec500902e9def3c243938ac71516291c77b8fa513cd3bde7848727158e2a2c5238405066620c43b886511f4a24ac47d8ef706aa3fec0688ae703c23cac0cf866f03460f845b2891b1e0e242c7c04f2b880a0ccc7d58fa91e5640ba7d2c405066630dc60e83e1205e31fc0cf8fa49fcb3f947848727073e2b9c82989ef1386112458c883b0caa3bf45b2866d20a9416676c82651f3d099e13387eca0ab2b1c5458a470d160c42829d00d08922c645638a8b148e1954803866d1fdb3bf45b24fe59e121c9c5638a8b148e10141998fe511f6237c61b89f3106240343b8876120a62dcc3348feca0a7112458c844b158e2a2c5248a470caa1944803888d0cda239c5b28c9f0bf218b4318810d0972051c02283e503d60a5a7f2c72708722d0c2248b19080a0ccc6038355041603447f289e720a6199c82c5053986e0ccc1aa80d11dde10e45a184491632112c2268ac71516291c7fd8f3901ae2b9c0f08f0716ca19b42e48fe1119e3ccc35f88669fcb3bbc2248b19158e2a2c5238655080a0ccc4188f390ee23b643368b651ff63f92784c40506662e6c5438a4315860e843908ec5179e275c4ea8c6310da246460e88311e7215a444a89b50ef23c24812c3df0e6e20fa784c9d718c61014418856910da0e8479c844d08963b643348f889df33af42028333009e3be482a90250e4e291c5458ac71e1221044fd89f911fe31746318919106240341ef83e10ee21d840bb8bd5111a22ac45d9061073e0e24573860716ca414c7d1cfcf1e893c263938ac71516291c784839f15ce18443038b5516ca3afe2e4892713f627e462e8c630bce137c8284927a0021724224883d0f62249c82880d713da3afc4b54f098e4e3e8c20283331e123fec5b2860715cd415675e84050666013c812905b108227ec4fc88ff18ba318c48c8fef106240341ef83e10eba1dc43b687610506051c0bb906107422b1c5cb888d0eae1d6445d88e70b3218f45b98fcf0c6219cc5b285c911e241542f7506182ee0ccc2028fef180e1c9c1058ac7111a239c82fc2970c7a022c7d4505b8862112482d838507420e7c5238ac915162b1c58c8ae706fa0784072810716ca400460d905d93f631747a2505b889210141998fa306aa03443938b191e1241667fd8b6515ce07847835025973641648128840a0b32b0c5218a8720af112c2268ec50c7a3e2282ac4b103fa1b0c14b86e505ba1f5a829cc5d0ba205340a788f101ee07f42f784b110c93f062e480d71f81306e2e48333107a1ebc3d8892701a2035c0a28ebf00b2142482889ed18ba23c42f784b1183541468069006924f249c803c6510c9e3b627f6c6410c863b62784c63d08963bbc19983d7080a3c244fc8c6312321c9c4188ac70ca2193c3b08f7a9e13401c7848feca00f1c9c5454fed907a1ec46b5844b089a301c1058eef06660f5c7f08fed12d2401a827c91f13e53fb6199840506aa246479c8f329f47101419988fb11be30dc60e89f3108220f46b58831201a1c9c3d487b1172e1d743b88a4715162b1c76c81771fd93c263938ac69e0f0ec47834ebd9e123e8c75e504d8bbe312449b504b861a11da824c6b311e1349e1cd8d269deb10e477a5047982224aa822c85720870efc4155041a0822eea43bc8770ce1410678f88cea07f3ae441f503d809a172406d839f0666258445a88ff11e2177c092835718563bbc26184ad01d23ed280ec39920393e8e78488171f4540ee7a58c5d0b923d1447880e90d8221aa81cc5cb184940de40b8b9ca01f1c945784f09a01e2c0c7848b00a06b1c6457c50338cf619e479a503181b6340a817c44b0f371ecc41f47998f321e6a816c1e10762127a815c195039d) (ReplayFast.packedGroup 6 0x22960f782b3052d144638c835303de0acc10a431195fe296c50b8a97080a0ccc224843915d62bbc1888f090c2618143078acf15e62bc406d85c9114a20ec336905113da27bc4b088ff1386177c1ac90070ee60ae428887ec914b172406d844b089a1014199900106b2299444e809120a227b44b08c5d207623c42ef85e703e6131425684e1114929963d884df1b511f761d9882a86232bfc58083110fba299452d8a17152e1014199882113ae318c436905106aa19b406d8af30c0e2b3a3eec83b0caa11245758aff14b6285c54b868b0fba0e8c5678efd15e619b4333900f0a1241444f38c3713de270c4f688ff089611343f2895b1fc2047c20283330c9e194480385a90ee61fb415c82b1180f3cc41ac47dd8d16276432a844915d610e42268a5b142e2a5c80690510c9e19443368bd515e6231477e85fb039e2b3c07280db1a6e326c091431196022bfc18887dd14cb0e8c493cacf0c22403a3eec4051042275c4ea8c63183a1f74418431196022bfc18883a3124e27b44f38c5d183a403c41e87a90f5e3ffa493ca5b152e285c8008acf08922bac2268405066620c480690510c7a193c328876d0f622bd45ea8895107a22ac46b89fb124e25fe57986731df9249e62e85c91f8223c41ac850b83e60852188c43915de11245758a5b142e2a5c202833320020d5406880db159e0ec40f08f07027e2bcc133c0e504cb17242f48d731041022675e8333009e1a2c132881f0a16249c13380890c261814307831114260e7c62843118666101477b8311073e295c56c8ad71d7e19bc3338f708d8730444f343118666101477b8ebf062227b44f388ff186e30747fd83e1107e295c56c819f0cce3ec2188c40506663bbc31e864f0ca223ec7fd8a5715b219bc7954089880a0ccc1888f3301110c467f78c1f11be1db44f9883081131c7404441fd9f5a2eea044c40506663f4c04489e7186e30741f0883f18fe067c3118fb0811302241cc83891fa60e7c32a8405066620c48068f810c9e19443b0887517aa223446083110cde19b42e48bbb205e27ec4fc88f112320f7c1f081fd0d850c467c7831120462cd2044ca6520b6299460f8405066602246038a65183e3bbc49588fb1dea25fa777c651201a193c44a88ef080a20c43b0863d066630dc60e8fa507be40bc004829692ff19448068a65183e193c43a897f080a18f404483330d163fec1aa85db1dde3ea4795867107c2010401e891b18ba17aa777c19f0cde068c1f0891b12160db41888f9081130234044808f0cd23eaa603c9ed13ce23fc61b8c1d180e3bbc1ef83e1205e20fc105819f0f5a0a5c4778fd30121099e493850b0d16099c309860f1ea20e7c3948ad69ea30ccc2028ef7103e314475f8f511206237c64c89f320a200f401d8a571ebb036c0924f51880a0ccc7fd8eef14ae401a75fc66d0e52342a133c50b124e1c743458f5d1d7e27b44f789c313ce30747e9905b04ce1dcc3b88333080a23fc7f7839f0caa3d4433690589ea3112421c8f8f0622405c5dc43119f1e215c7a842678666101447f8fef1076099c2bf83109ef7035c4354ebf880a20c43b68ebe9ebb112c5328c1f1fa6416c75f89ed13ce30dc199840511fe0d5406b8eef1e7218f43278f7b1e963eda75fc44920b63f4c60f84310caa0f34828863d0cda3afc21c8f909d7f215c35481d903be20645888b6b16ba0ecc3188a6d02d5249e2858a8714862b0c4938f5d0c262b941cf8ebe9ebb2b0c5218a871d7e0e641cf8b41208a2b9275fc40506663afc4f689e711fe30dc60e8c0706aa3bbc1ef83e1107e31fc10580d7033e0bac44e809110d623bc7ae4ebf880a0ccc418864f0ca23e9c44a8bd5136a3afc3bc8a5511f630dc60e83df07c220fc63f819f05d62eea75fc333183623fc7a5835501ae3eda60dc91b13f64092493cac3150e142c20283330d16113422584391fca184c302860f15ca2d8c5a98ffb01b619b448188991932230c6818651039d142e20283331836184c302860f0a163bdc493884113f627e447f8c5d18c624647f78831201a0f7c1f087710ec205dc43a88c11d7e0e7c56c863d1f453afe19984051fde05dc44a88ef180e082c82f49278666101477b8927073e295c5098ad91d7e2b5a493c333080a3bdc40f868b18a23fb44f689e711fe30747fd8a57124e2b6277bc0ab15263bdc5534c51805600a462883d71f72284a7f6c63d080a20c4806901f0ee2113480e887520a6232401e803b14ae29bc0e78f45024e3fa645c89708a1710141998ae516c62d4c7fd80db0b9223ec4818c4f1892179c28585de983710141998fed183621044fd89f911fe318c48c8fef106240341ef83e10ee21db43b0817720b621d444a888d118223bc7e9863d03fa0a5c785808b11e21b0e0a9800d0e221b0a0fec8ff041607f41ac85db11e1306e7f68c1b1e671c7482d4c1b9fda3fe438e8fe913ce3074199840513da23fc7f78f33073e0e14224901d10322cec55c8adf10ae078460d8f509fd34074224840510621db482d8c1f1fa61dc48068f33073e11341998651200e400443a87b1115e20f44fd8c5d10322cec56f88571ea23f047f44f3388961134202833314ca3f4c60f905b20aa27b44f388ff186e307460383551dde20f46b5820b0f622eec474829707ca05cc5ea86411e65416e40c8ab6a0ab101441887610ee2)) (q (ReplayFast.packedGroup 6 0x4641cf8bf101b63fec5a188fb1206237c42c8c49193227cc418864f0eba12b430e8b550bc214441a78f078bbe3bd625e86e2895b307421c8b4310b22b1c54586c50a1216fc3018b65100617243d485df119e20f425684c90cda24f47f0497f851210e42248431051a013c77a8e8312fe1c84526497f967621644bf4e83880a10e42248333079a0e7c5f88ffb148e2a2c5638b1916862e2447d88df183e216460e89f30b7e20c4741864f0ca21d743bb86a51db219547de4ef588721124218828d009e3bd47838a4d968621645264f0788721124218828d009e3c1c3f0c72b166621643f04f07851210e4225844d1dee18f45118a6715463e2a77bc04f051a216480985bf0d5e078450a805518d13bd6144840508721124218828d0666013c08c839f17e2036c7fd8a4915922d0c48188df00aa216464c89f3106218f43ae8b7318d22d546818511037a128435786a9064216dc2de8677003a3bbe26986e29dc72b9c653c72115bd326e3e186fa98d3216480985bf0a5e1b6c268880d064e01f40ef86ae983f307c5aa87231711307e3908efe949b2c648168ae68fc32c248168ad68a23237c4f08ec50a221c5c5c84511809a237c4f0890319320e7c7628d03024a2c640de80e509421194193821e869f01341cf8d03024a05f40e780c30fc2230a144c43908920a34199804f0512205c58d8b45069e0fdc28886130c0a183c5748b6716ae036c7fd85c9120631242ef84c51e29144642987dc869f205c4298449163610e45a283b3159a292c5268acb151e10c41998511093e12741cf81bd03be0c9c03e855d01b61f74302860f16ce2d5c81e85c91a0626b44fd88b3187e21b42ef8ffb1dc60d5c26283cf1fc208245c58c1f0cda326a188c48d07a10a2621c8449051a0ccc027831118d20fdc1a78a8f1596292c58d8b45173e0e8476289d713aa21b4627835306aa082c0688bf101ae2ba4308860703c20ec44868b5716ce04ec2e480e51e8a17ac33684dd05110d3e1fb8439089611242268431066621341a78a4714922b245458ac716322d0c21185bd0f2a206c5c48bcf15ce184430381e1076237ac5b28c1909460df41bd85c90caa0c840728f4512d221b44b9870b03fa329c5c84bcf9ff623ec5e785c90e462d943018b54979f233c6908802869f21341fb84390892113419983a11d8a2f3c39089d713aa21b462783d706a60d541058fe701b6035c40d8b3b14f628e455b8ab915be108c308860703c215742de8b4d16ba1aac4468655069d36a6334883c98d310e42248431066631a45478acb14962d145cf851110b20e847628bcf13ae275461f886d1356307461580db17e21c841ab83cf171608241058da9183e326c3368b670c063afe3958b56983f1d743be8c1f173131a621c844908620ccc4268c6916322d0c8168ae7073e036c40d8b8904220d5c47d8ac91492213441c877f06ce1c2c5cb81df17221acc25088cf0ffe1fcc2e486ab0df217c45b24c69909a10e4224843106660e847628bcf13ae275461f886d135630741eb8fe70e42206c53d8ab712fe036c5f88357079e082c6d488390eba1dfc5c28c1f8f7220f42c18748924f199c5ae4311887210c41468333009e0c445248ac9173e2d0c426892707ee108c2de87950d4a1abc32a849303c2202457387a918d23fea493ca49124d0c4621c844908620ccc1e683a106220fdc5f88c1f159a2c6c5a28ae910b201660f083b109460b44216818d0d5e05142df8058983f0ccc1d083f717e21c8421c8449103621348098b3b15be307c0f08ebd8b7a1aba60fc423006200cc50e8a1503c20ec40a24311874210e4224843106660c443908bf10a22213440d897f96762c448168ade86230e8421c844908620ccc20184010e4225fc5478acb149a292c5668b451716144442c80db1d8a275c4ea89df187e21b460e8c9906ae082410583111b52307c64dc83d116e1ea464d8b929b533b647f085671d36177a64dc6f910061b8c2df85bd18a312d42694c1f8caa1a9435485bf037a340c5ab431190b20c443c9497f88721c84218881b167628e4493c84d202620e41b3831183be0c42288cb1b168a2ba442c902c862312843ff86ae851b0ccc0278ebd080a022454b8a1714b62bfc188851112fe249c5808c1f0c2618143078841205e20fc63f8acf15e62bc433786670f5a036c048828d11de27b44f388ff186e0d64608c8a507bd25fe202833313ae27546458c63183a4034420864f0ca22f5460849279a6e249a288ca5b142e2a5c20283330a222c0460f8841205e20fc63f87ad12fe27b44f388ff186e0f7c1f0819f112602445dd88c111de22941ac8f9f01ae054c2e588f11e3e3e4a4bfc40512fd307e20289f918c625fe418876d1f25144652d8a97080a0ccc4bf8c1f13da279c47f8c37183a0f7c1f0902f107e31fc0cf87ad1776047c46988e90a22229474c8e9707460d647cf8acf01a2035c0f08f0702a6199c5794c1f8caa296c50b8a97080a0ccc418900d1f02193c3288875112a2f5446088d7182223fc64588211d2e0e8c5678efd15e619bc3368bbb205e27e448c83e11f8e054a608c91b13f60f848178c7f033e2eea5f8c0db1a6e2fc41aa497f942e2a5c2028333108227ec4fc88ff18ba318c48c900d07be0f8431e864f0ca22bd443a88951182235c7e785111d2e0e8c5678f4512fd) (ReplayFast.packedGroup 6 0xe3401b8031002e0054009852b09b641b44ed84f921331c344d9506d8b9241b46b9c8211ae617aa836c0e501de41b450a5065871a0cc400b8015002618443018821137228b44ea8bf10c9e19443c68c4f0826419284bc38d066200c400b8015002600d4194902504f60eec11289b9104227543c6836f01de276c83f8037006216fc301852ea1271c7c51c507d806e00d4371503b943a0e341988ead002e005400989cf083a41f44dc9093148a213c06d8017002a004c41c881b0efe28e452086b3212a17244ed80370062005c00a80130e3e1c1c81d89c4a12b24dc40a8c4911be177c36a8356a127004c00a80171ebe273a846c41710ea2482841c6cf12e5420640d8a38a0fb005c00a8013077640940128f5f903641f2677c84f19dd3ab650e8017002a004c5109081139e42344e58f5f071a28547568a35103628e48498a19077631a43089082a127004c00a8017139e206c51c90918e42272a756c449141e281c013882113ae275448c8c1d0f1a32cc720883f18fe3ab27afc017002a004c4e58f5f139d423e4f088209ebf206c51c80db072e112419c8a0f140e009c69b89d713aa21b460e878d06ae2a1441f8c7f06da0dac0f681a31c8a039c5dd8f1f1ebd42360098015002e4204845c817139d42263588dd6a10f0efc6345085802e005400986050c26183c51689b9145213147d3508194422874840907ea1071c7c5145081802e005400990812106272c20284490672283c503882113ae27544368919183a20fc5428c7f1fb63ce41ec5083a10210142248339002e005400990830c0a184c51689b901de036c7c0508390ae112400b8015002620ac1de89910112005c00a8013077a26441df89b921020ce440c8a3914aa23ec3c6836d06d6039407782250456276c51e85fb19ca1bec33d87cb014931a6019803118d142060198031070a0e2c1c68a151492184c634507f8c8e28d283ec71914714006800890ea0f703d42f4507982ce18d43a983f4a0ef01440925075919e27527a1c4371e8539062268e40a0e70e8c5f850718cce3d12837c7b100c141b6019803103c2184409e417b88f605ec23b4181830241ae0be8478a0d3182c2fd50678f62198441e4cdf99be2752532c66d14c940ae092902b0251419650780270b9203bc6b8836d149a307c2f550638486418618e8306a0bf10144f450598482116c1c050578866288282ac21308120d4a829c2c117ad41462278e45107d41161528756a07b17741ab503b947a32c427c87f10a5140960188035204940b62df852ea04b0ca414050238c62263280fc6b50d6e219280ec073006200d413e828105ea0cba80bcc3f10e13eee01980311f75403e7ff8024a00f19cc3188e83193d3fa67f4812494c329841aa5001927234ea7ffc705136535b62e480db1ada35c27f7c037006201d45f0c52b17c214ba7f6c70500493f9e0d886349fcb1db40124fc7898e13045e64fbd806600c40ea810302753ee60d681e69f6f1e243c3807c9f6301e403b87a49f5b13942738bbe9f5710cc7c4836c9f532424618c5c901b630c26d2c36f1b4a177a7d3c5c901b6258e4b185de9f4b16fc2964fa3896a141a7c5c5bf0d5d3e264b989089f0f1ea44024f8186da2f8e5f189089ef30fbc16583f49ee30b9c0fa82949b9310fc1988dc917893d461b68a4d087a2262799c81106a53cc60d681e29e572ad400d801913993c5635b833511e12f2e1068bca9def104c3bb88309dc71adc19a8972983f01045ea8c1e9d0706bc0884c1f8b0a2f3e0d28bba949b0db4176836e8a23174c26e85ea895b09141db827c869f034c19b83548513014c2954059851220b4146804f079a0d3c214885900b212b42888b89149a3b8c3088f78949b14445c4840506660e7c52a88df149a307a288c721146e29ec55b9056895b0f34416842910b21124218851114922b2458c84ad15ce184430381e10762243425182d1064210b40c6813b020603fc31e8b730fc216dc33a8c188fc3006c00e8044895b2b1c523840508721134199868b073e036c7fd88fb1206237c61b8c49193227cc418863d0c9e19443ae84ad16aa01346818125039e230c46288bb17aa3f3c7c34511880a112c22683331d8a275c4368fef0fc2144431e86110e562a9c5358f888fc3101419983a117e10166146804f079a0a24416834f08522164224843120261f845e7872100b22c625e7c7e1051a013c1e68289105a0d3c2148859202611242188b1100b32f3c02c8ee2979f1f84144828d1d06013a3f0c28d009e0f34144882d069e10a442c9013089210c43f08bcf163201645734bcf8fc20a3402783cd051220b41a7842910b211242188ef7121a1cac5848bcf15ad3bde1e6882d1dee10a2634c1e102892f3e1d881e109460514168818d08591f86146804f079a0a24416834f0852216480984050872112c22683330d1604641cf805517e2036c7fd8a4915162b1c47d8903189e32643f0863d0ca22d545b98d03037a073c35488c30caa19cc44c8b6509be3e0a4bfc669116d1f861468c69009d0d3e144840508720a34199804f12fe1f841cf8bf11ff60d3c5a18b8911be307c42c8a4d93e616fc418875d179d1f8621c84490862293421c844b089211342188ec50a2218443f0451193ae18f4199840510da3fbc52b8a931f110d3e20284390892113421883330d16))) (q (q (ReplayFast.packedGroup 6 0xc401981b5027a185c09d50b980ea07f47dc8369142a01c401980310026079c08b8469027a04ec17b83010c2f42e44138fb903fa185a85cc07506d2285401880350c2a09ec1e250b1943a07f41b48a15066201d4512838700e200cc018836d01ca42c409e42b988120d4c15c8476818f035c06350b1837a079c0d581a721553ee603a8a25143a0e1c1b48a15002e00540098fb90c1a42e2855c075144a28741c38017002a004c23c89a907ee42aa7dcc07506d228540fe90b1020a01c40188033027a3ee42fd50b180ea289450e8387002e005400990b12173272c41089d5183a01d45128a1d087e07f451a85e11c8620fc63f90b8a16301d45128a1d087e07f403881e706d228541988387006600c400b80150026183440b813d139e0394858836ca17301d45128a1d070e27543c683311c8a275c436843f03fa28d41b48a0f140e009c75b8bbb01ae3c6c2048354a16f0a941fa505391aa08520fec075144a004c00a801720a6273c2068369142a07f44ed8607143a0cc41c38a0f140e00cc018843f21620db4072813d037a11e4497892b11fe30741aa883f18fe419405d8eb6a16310345078a07004e24244858c6310da24bc4fd8bc506a6429c23c8841107e31fc160856902fa0b940cc8bd6a0a7004c00b801503fa276c858865500ea289450e843f06d228543038331070e00cc0188cc713f62804485888106da0dac072813d037a414c23d50b5992a26ca858c075144a287421f8013002e00541988387216203941b6891113c2205c41089caa1670bec3ab50b186d228540098017002a07f44ed90ad8c0e17ea855c3ef131d42960fc8d5191ba08d24bac2a50eb51f7e182846883fb42ac00b801500260da450a8d510bc2184c85283c11322172450e833100ea28941c3843f215a273c857883f18fe37d40fe90b106d507f65078a07177625d420680271212242c631886d12e624bc5e283530e6a07f485387df0582193c3bc50b1802e00540098369142a178485283c1132228741158a3d044a01d4512843f215e20fc3d486faa15f103421f8331070e27ec50088ff121622041a9836b04ae429a856c8171aa142ae00b801500260da450a8d510bc2184c85283c1132228741988075144a0e1c21d830b04520dac485892f214e422a854c6671b09429e2068476a0af0cc41c3843d01ea0db27dac20f1f6938fe2058e3ea0a70c241128031006a097c13d8a189ebf208464284789aa30da450a8d510c2228a400b80150026272c50e8075144a0e1c41089d50026005400b89d718c621b460e878d087e2784440818106620db407a8f5f139e206c84944df8cda137c2f34f5f80ea289450e843f06620e1c5078a07004e103441f8bc506a631fc722864f20a526a61c384331351354600b80150026272c50e85e106d228541988075144a0e1c0398071006600c47af8a391036273c217840d175227544f0878d1102354409e80e5022e06bc1b681b507de415a6a8c075144a28741c381bd1aa13d7e00b80150026272c362881d002e00540098f5f0e3e29144e28037006240b2852c0330062004c0a081450352045a1b4ca1d066201d45128387002e005400983691396429485089cea14b01d45128a1d087e206c51c8a1d0662036c03a8a25070e005c00a801306d2272c6bd89d710da0d5c1088a1913aa1e3408c83c7006200d41b5822504f9428e4208c7f10ed42862068bf0a00f036c09446578cae35c21b4ca1d00ea289421f8075144a004c00a8017102e273c2068369146a287419883871e91352e09181bd0d5114362e480db1f4e0d5447d8903189e32642864369943a0da451680ef066201d45128387002e00540098817139e103406d835511f61e346a543698232005c00a80130c0a205c4e7863d200e263203ac017002a004c03a8a4906d2422a84fc6050bf5421e092890706dd0da61b48a3900ea20645244369802a004c00b807514920da450a83bf1fde28a43918a19204a1c6c01250818c26421a7f7c3bf0c2a421c7f78ead90aa20aa1b4ca1d002a004c00b8ead00ea2924236909f147a428c4c883690eba1db43b18a45138e1f0c840875686d30cc41c580db04220d5c47d878d20da23fc4f68903193230745078a07004e428477b8a6104521054323864f10ea2f544648bbb039e0da463f50a381b60e2c1988031002e00540098035077a09f48128225004a1db45308415082642841ab820d141e281c01386470c9e28d444688571e1620ac302860f145a28a407784c51b49428600b8015002623ec3c6836f01ca03bc323863d13b628d44c68605193d427e3828a450e1628641de9024a13b1c844c85081854a1f0c81dc24f0df501d67568a1d00e600dc00b8015002600d41c6903b13221c8451c9081139e1c9c39587150dc629144e28a3d0eba1df403a87cb0f920aac05284591c5e27a203ac035006e1b8c3be8ead00e2005c00a807500261be437d8cb109ee093c17a8557013e115c17d8e030d0e0fd4316816ca1371ee444c5081802e005400989910e424202832c45106da068c420503b943a40ec8328eaca12f059c318507d949a2eea832d06514521c94522832921260e3441089d50f1a0cc40398031002a00d483e877d04f61d7411289e906d60fdc21883ed05f60aaa805c413201541b622880eb06d9419600b80150026425c012907f20ca) (ReplayFast.packedGroup 6 0x4c7dd4fef9fde28a2520c27d048a2902849c7b5107d42165038027066e0cd44325081861211da811c1330e0e28e2400c8010501289600a8013002e04cc51c8a25139601d401880350e42286413e8245204540962db8802a03b3a7c516500f8392048a7f7c1332125289600b80150026422c7f78a35002a004c00b8133147228944298025203a1c744c84a259fde28d400b8015002628944e2860f105528960198a251fde28d400a8013002e10340998a39098a20ac8428613102626e406d85df12ca258446f89ed06b61b4c5e24fef802a004c00b8fbd8c8e422a7dcc44317ad11be3338840806711bc4f689e718ba30747dc8a49006600540098017070a3ee45248133147226e41cf839b1432274c7ddcfbd148340948074033870a01d400b8015002642642188033210228d465989db0c1a3eea038c07508aa288451a8a41009d00ce1c2807500e200cc0188a250732286485c8feea13300540098017070a01d41be80e5020e28b474f8a35210228941cc8a191f7a42644d94fef806200d413e446f870a3ee4524807500e200cc01880351fde11bc51283990736286450a827d21730de409d81410356184c0f3446f9fde005400980171f7229240998a3900ea01c422a845b08ba28840b580a5102e273c2028d4d0c8e18f44e38a3508de26327f7c0150026005c7dc8a49217226441cc839f13a628540998a391fde431e3918a28a17301d47dc8a49070a0dec1be81331472005c00a80131c0209044d98fed002a004c00b8385026628e403a9025144a0e6c50a88170206273c0528bc50eba1d8c31e89c7131a42d62a887c50ea942662e480370062005c00a80131d3e17ac51a84db09c22714307852a9f7b01d4018803509593ee61c28133147201d401880350e0e28f47dc81330e4228e2520c0751f7a01c400b8015002610c422a845b02d602944208cb3107e19644ed898d020e31941bf8a41048a1ed44d950238e0e26ca7dcca19048a09f2668c5c90bd504ce03a8017002a004c40c89cb19a200940998fb907422864122909898d318446344fb9802e0054009881b139e3ee431e898c9f73005c00a80131032272c40d89cf1042275c6318fb90146408c2a886470c5a19d451a50a18c5a167c3aa5023a16a005c00a80131036273c668802500e629041558761217220c27dcc017002a004c40c89cb19a2009441089d718c63ee44e9813300ea408c052824d2131408e0098017002a206c4e7863d131a191c51a90b519a201d433b863102ce06bc510837d075e0a327dcc81b002e005400989cf006e00d470d8bc4826742d400b8015002620644e5881b19a201d41c1837b01ca0e147dc8a2d104227546278f450caa19748118a3502260ec4099812d10ba1aa27dcc013002a005c40d89cf216a01d41bd83850706039440c89cb19a200943628a0f004e041c4dc80db1042275c4ea89df18c621b460e8c992016048c32886470c9e22445ea88d5118a42fc0e7846d081a42847dc835b066a095410a50bf832e06644205023802e0054009881b139e06bc31e9022a16b005c00a80131032272c6688025216a42fc3938990a17f01cc85d8075006200d480e837504f542ee17b832ea16b00d401b86e30eba10c400b80150026206c4e78cd1004a01d40188455144210141468831075e279c13e8c1d048a42d2668c017002a004c40c89cb006e00d4863882113ae318c66890bf1449334600b8013002a42ec4d988191396334438a8990a18f005c00a80131032272c1ce83a113a6334450c50c58762430e0838cb6a17f42fc37150c1820e181c64f50bf8026005400b881b139e1d745e250bb802e005400988191396206c4e78037006a1b8c3ae90bb144a0e7485ec9d9178942ee00a8013002e20644e58cd113220e8440d89cf006a00dc371875d00ea42ec22a905f144142ee00a8013002e20644e58cd113220e8440d89cf006a00dc371877d0eba01cc85e87cb217542f60098015002e206c4e78035006e1b8c3ae8819139601d403986fb049a42ee15589e92173004c00a80171036273c1fb840507da263a858c83118c624b2855c3b103c2126a84ec22507053ee603a837b0706041c1e54cd583b21a9a668c075075e40924b3c2ed12cd28760fb81ed06a5259e17084768c2f42744e54369867a173c4b940bb81762f320fec1bd12cd01d603a8a25143a10fc1b481fd217a280444090b083fb3ee451681fd146a01d451290b914390da67dc8a2d03fa28d432e8075144a287421f8369142a0cc41c38a0f140e00cc0188027217633446768a490c2a28a42e486171212243c485886d127224bc4fd81811e8a137c32282b91086039407a8bd502762eec0de8cd48c2f287419881fd06d2285403a8a252176185c21f838700e200cc018836d01ca04ec0de81e7034e42f45008881215542f603a81fd143a3ee45168a25199e28d2668c075144a28740fe8a351f72334451650bb9f7228b40fe8a3500ea289450e8387002e00540098827217542e6485908f93f6333a30bc075144a287421f8369142a0cc41c380330062005c00a80132172027c0da81ab0276185c112824f06d60f04488908f1395185e85c81ab06d228540188033036a04ec04f8075144a07f47dc8a2d143a28d41c38073002e0054009861706560f0485dc9cb1042334666889d48c2f42e40d58369142a)) (q (ReplayFast.packedGroup 6 0x36bc5564e7b886239ea877c16907e543b6436841502fe0d6a875c1690c6543a64b9890917c94396713824ea1c702cc058809321cd437e26d8f24a1bb02d40588245076a09fa7fac3351fe93ff622787b3108536be86d8abd1b5e039486e882113aa307462790df107a1ea486f8ffca1bb02cc05890dc9b5f36bc55490db157a178405a80b30162024c87188210e560e1443c8a99152a09fc0a28143048a4392871d0e321be36ca871cdaf1552436c55e85e1016602c404987a921c62084395838510f22a6454a8cb521cf05140a190e58192045a871c7a90b922af44ea8c4f1c4617aa870cd451b65437e05b80b321bd36be86d8abd016e02cc058852d0a5e136c25e85c921c225a449c8c3f13be177c41080d1070a21e46d750e18b9202dc05985e721bf195432e86a7156943761c2814310f22a5286dc5e10dca02dc05880970e262aa47d1c52d1f4614ba86cc787099e1d542ce84baa1af0ca440250d5884a1e2a869c75f0e89179640985e4a1a30a9c3ac50cf8cba20f42f3858709d52f663a782d717b21e7a3cdc2e30f35433620d8161031d2f3625f85dd06b60d5416081f1066e2f322ecc30508d602843ea45d78bae1762865c18302d9432654e84f90c0616fc864852d1962339437f87cb217219ec2ff81050216015411f8042a193008c37c85f90dfe1f2c00941518c5206740bb8150a18f090c37d50b9953a006c00c801d13a142ce427909986522032848c83f18fe42fc1728bbaa11316fc42c86aea10b1bec37c84f304960122841c369067621aa83fc069136e1de283bc6cd1e6526e654a801b003a00644dc504586624222819c331070e0daa811c31317ad3fce2548ff2a03b0fdc23e4013802640ca3f0c0130fc11e6600987989f6f004c7db4f7580263dd279ac0131e693a360098e8c8137004c04d4e7d802639f204cc013013101160098044813b004c04e40478026011a6f0c0131bc10126009804894bb004c52e479380261e4a3cfc0130f3d393e0098e4e86cf004c1b344238026108a03ec01300f92f760098bdc8f17004c3c54fff814e28347f7c0db0392352c0948f1b110e01427dec66710793eee3d48702979f0b241544a35802628d25e5c6671b6529160c484a0947b30f45424a398afa2f3a51ac7a90f5e29744d94a2d83ea08d2510c66f0886210a50cc4c709822f2a50ac7c30df9283e2df8528941303b433785e8940f17a40fe81228c2f06f43554133875e11547004075841a0cd41ab4071875e0e02013c0ef0245005e3078eac802b043c1be4013826628e403a8017002a004c0388027142a0ee41da86168e031f3c822430f8eee103c4184037835e044a01ac6671ad500ce3f886aa806327b45e24027826628e40388075002e0054009802713a60ecc1d78616804f036c0998a39023201c401980370062005c00a801308da009c2048d4b10da24b44eb803513220f2c1878a090e4628d44e2860f0a5e16fc5038024804f11b406d8133147204640388033002e0054009802704aa08441e5870112ca237c1ad840d21151c065108a3d01b6009c2368071023209541e58701141e177a380c1331472005c00a80130b92276c38090c6941f009c2368071023209541e58827026628e4013846d00e2046412a83cb002e004c00a84c5138a00dc018852f140e29142df8fbd1469281e099871d1471272e3d48c528e0300dc01884f90c1214aa013ca21147a01c40198075002e00540098a19076e272c01a89d713be32640134035802e0054009807500e20edc4e580331041009e50c80db026628e450780370062005c00a8027002630fc4368fbb06ae38fc1068035098e13142608bd5138a281c44389db00a213e4094852b0392180c51a4035987e01d41228133147200dc0188017002a004c01a85df0b921c7c4ed8719138a13e413d8529148a1fe43804a218026005c00a807500e228b41db8a209f77036c0998a39141e009c40985df098e13142609085110a223402881c50251281e5078a07004e22345ea8865110e03a483b4d4b8812084c1ad4ce38cfe17ea634c5d10cce34ba524c0e507050976093825d08f529062e588ce945b004c00b8015026628e438589909453043c1c14a2581b60d6a510d0231395029633688b680e3289405280708a4f317474f4071802e00540098991026628e4038871d004901c600b8015002601c44c8407394920942038c071145228940998a39002e005400990911d5a183c83f4071944a00cc0998a39002e005400989cf102e272c41089d713aa21b460e8c4f00e226e40398a21066602946da8990814b04cc51c80750062005c00a8013006a2902039c017002a004c5128817139604cc51c80331042275460e8c4f00e2277c64c89d700ea01cc22a8cb713d610741f6837b035e0bec0528e0d093e126c427832d004a09147ff40a5802e004c00a89b910da30fc0998a39144a28a40198075014a180c51681130b92036c65b85df14420ccc8418356814b28944288017002600544dc8a29006601d429380a506fa039406d8d4a814b214403a845b014a16cc35245278caa338c03a80370062004c1be837b022617dc33c8527014a1a6c17a84a280e328a45128c69146a289403a807106fa0394083901c94930c0c8594a29945228940998a39002e00540098fef14923eec39189909f7704cc51c8017002a) (ReplayFast.packedGroup 6 0x10fc41f8a9d087e27ec053c90b11fe02d40588387066240cc112827b04fe08241e08d89152901ae6db8bb7014e2a541e0860d00d5029e54e843f01262ad452880a7141a07241c88bf10cc2198c64e892f08f211ec15d830d1eb5327654e83910e3623fc45a8093156a09547ff4bf18722024c55a81c9087e331c4ff8a01131222043f5c6910fd611ea5dbca9d01262ad4556865d0b922edc54a8d71179b31748474bb78782438c30a8d22823b103404bc33106a9025600f816a81270474049861315921844554809701292ae64208aa1834217a21d3c66f177502ce881900b17ad025e5db8acd074e2a9408e80930c262b243088aa9012e275460e8607016e02d405988591832195442084310942128c6e583f7070a27a204bc0b501622084389872b157a2a6468d838d153902563928ac481270e9c5528bb7159a025404980972026215c5f88ac8874f2edc56686510c9e32744f08881023a35d43038aad0b922edc5668d97159227546118c1d154204643458a51014e28346cf8ab910ea2f5444c88c921e237040e6883f157a0b9423d83a707262f3264ec11d1aea18445548d97159234cc6d04ab9881e294405389d713aa318c60e8c23106222643bb876b0ee6110455c8ac1158a20fc64e87bf1579367e08e8d750c222aa46cb8ac915422edc56681190d16029c50688c3111a07346cf83a707262a6454e871321ba2af26cfc40f104227a44f082bd110211f26bacbb7159a365c5648093012a025c5f84aa188862edc566811d012a024c04b8d9715922a8442089fb18ba322c6ba4d97816604743098bb7159a02dc353865500d60ee41e08a9d153242bc663406b816602c40358145028603240704d759a662af46ba8aad0c0e2fc65f890bc9aeb04742e490db1a5e368a699c11d10422ea41d38bcd953a437454c4aa1823a025404980970cde19ac5568ab10c0e2fc24c5c39306e109761869022823b097405b80b501662a8456286ab0caa047441e87a9101504764c580b701660974355865515422b1480985c913f6258462e8c8b0bd2179c26d811d0c1e2aa46978abd1e4a01ba08ec5c9152a178405b80b115921874410811d1a66177a550ca95131617245db8acd15422b245e689d5189e28246118c1d13ae318c12e8a51016e02cc0538a0d201619443278bd50d562eec32a87b310792a863ed8bb7159a262c12e90130b922a5405b80b30c1e1aac55486551b562af45508aa50b9202d40598d75153a03bc6b88331071625c4286891107ee37145f24d75816a02cc6b783b3051a365c2514aa1952a172455486551b562af46658a9d1ade2a643918dce84bb262c54a8bb7159a09745648857154a2a8454e8ccb8722036c206833117c643ea550c25d1592215c5528bb7159a2a545508abd1ade2a6406d8ccb176e2b344298ac50eda373a665cbc513da23fc6ba4aa184ba2b244298ac50e0a373a12eca9504ba0ea41cb8aa51b3e2a7212ec81f176e2b3432786511316172454a85e114a202dc05980a7141a20844eb89d513be278460e878d189e32644408aa1153a03bc6b885eb1f361954353861d0a12332c882840f111a22447a888112106139412e843b18760dc212ec0a714a228344468f51067622544708bd5183e2eec1b881bf04ba08d2882c0ef1f361a2c52880a7154a21645628a092206227444988891192073c093872700a1440e3d98e62999720844ea8c4f01de17ac6b8878d176e2b340538a0d13d2332c552885906622b145268be50ee6307a665c82113c222044ea8c1d014e283466582bd17aa2944053843f212211e2550c98b104227542e48c2315414406207877313d12a864c58bb7159a2a544108d9f154a278444089d5189e307440f8093012a025c31e8ab10b92178452880a71b5e282434a861d220243c46e08bbb107e2af417287a908ee42141ff8be71541440654a8bb7159a20846cf8aa513ae21b43278651014e28345ea840f13d243fe1608a249b3f216456280b501621c343938d9e9f2f16247cb4c23989e307461150f194a2029c22084431775370652880a7014a2eec6dfc4411b1f1efc41f4bcd904221e46e0498b976e2b3405b80b3012a024c04b8aad13162b243028bcc93172ab45db8acd016e02cc04a8093012e262c3018bcda1fe1a9a4c5ca9521e244046c78aa9179a21645628aa9155a44148838bb7159a20844eb886d187e262c4f487710ca2440a4c5cbb7159a275460e8093012a025c5588405154218c431681691b7e20f46b587a915821d5c2a9898a979b2a548788bb7159a2a9441089d710da318c61f8a51014e28342068351178a130c3288bcca20f2edc31e8acca20b2edc56680950126025c87f5101955a2edc56680b70166025404980972201440e52880a7141a2f341a84d8f955a2edc56680b70166025404980971b1e440635590ff8ce642f631e8ab09b1f43c43ae8bb7159a363c5628859217a2a926c7caad0e4a2aa43018d8ea1fb0ffc41850f187462a526dfcaad016602dc32a8dbf0d4d2ede5db884921e22b2287dc43f17c943e62a9862ca1ef0aa43ad4d2b80a204a25dbc81715922edc809881b00de2ae43bf8d2a9b0f0e7c7d34bb79b0e206c5db50f1909a43c2635cc6b153943d646181cca1e334ac6234bf1816e02cc353867321e1262e153898a86a30e8c5f880db06a143ce15e8476a1e3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ee21f86f30d7602ea45ec40d125e27b44fd90a708f22f1415e909102fa22f2652c477194a0d4a8bdc3b9076e01528bcd17915aa0e4c568517987520e5c5834f318d5e3cc435240bb881a0e1c198883f13f627e450088ff1216318c440836b06da2f1415c8355143a05fc2b480baa2ef28c43588c6e9dbf1bec76f86fe9fb710141998fda87a727ec4fc89ab11e20f4c3a351758546006a8b9c41b083201f28b8c421083e01f28b7c53317ad43ce22a837a937720fc63f89ba85870b0c879438f871e0cec1138d5aa2db1f143e38018a1ab435457c871517054356383872115f500c601890d497b300c45ec40138062004a3f0c0310fc11e6601887989f6f00c47db4f7580623dd2746c0311d1939f60188e7c803700c400d40198062006200ec03100391e4e01887929bdf00c46f7479f80621e7a727c0311c9d34360188d0c86cf00c41b344238062108a02ac03100a9015e018805697ef00c45fb407d806201f25eec03117b91e2e018878aa2d745a45c58817171145a640d8819173d459e2e49075a0ea20828b2c5cd0b9e2faa8b1c03107da0fbc14f816100f945863e484f70df935f61da8d7ca2bf22440a4889ca2bb0b54110515b876a3bc28acc39b069d3f16018801d1f89455e21f8b40822b17dc08a5155961e08ac5bc5153987a11ba8a8c0310f161d5a8a7c5f90c02182c08840338fde00ca7e4c031003a3f226e7c03106fe1bfc6e786fa9cab06e472a514d8606093a8a5c021003e135c03d8220a29310fc42151478eb21d5417f82a8a28b00c400d8019003a263a8a1c3bd1d5945062ca84b90aa944fe011854f055544f6018854b00fa056c318513b821a0e0a89cc2191d0d44de35486ab0c06170a809c1af20251fee35487fb0d4d44d64268802a26705841f95131853e1d5a897c2f7100d44b633c8e82a2570ca47014cc58b923312894c85921ad449e1948e70a24b236446851238062200c2de8423107144860858098a23f00c413a80549faf16347eb4da788920ce46d3511d88920ce41b9511b81fa026288cc3b3222f06dc0dc837ca22b0b1c195511380621a6c0ef8e4f101144461208d10a21f209c13f510d8c122eda885cdad18ee43f2884c23f04f9441e0858165019d441630285f8a1f7093437d50f18892438e4b989f9108943762cd8c46a0c308048308222a1b70b541f650d983f60a5a869c66f108206842f750bd8062154c2a5816102d201f45ec809aa11f0c844025083a1fa31dc6ee50598b7e183c35250298c1e14926a9c3871aa5408e5968b270e0a2ca253aca7515d5404e066816aa01f1c243828b529fff00c400c87e09f83191c5bc4fad8a3a14842bb4f518c5a17162c6856b0b893cd6215862c9e5309041bd4f0181b60e6c80741e983ce07a40c4805302813b4601882a50f3d3ace0c6842e97df17246eb881509ce13944888bee9d0713d42fc4a078662172407780db07162f944878c991272281a5f1cbe317c939a6018801b003a00644e74e518a5614b42b884d69b9f06d45fb4dcb80a60a026e4c05304fd371e1818acc9b8b043c2fd4acd80622b32044c255011135b61c890fa8fa70cc46b647d18fa2028c3e94dc18b9640a26dbc811210536be06d8fc080b3095402c4a19805a28626d1c0411f5936862a090d89b3f0e1c6e44d6d871635b26ccc0ab1e51365e51d8f009b2b1acc8694d8d895e3aca6bac7cb218d28e60578a389adf0ebc82c4d63856e39426acc2fb1da12ede2ca8bb6979f080c5e74d43819a3a0a699c52b0b1e14ba4d9c0310036006400e89b293a700c400d8019003a274a691ccf1195900de0668036995b00c400c801d0036297264ecb01048a2e42623c03119592b3600d8f3495933a7c5b34ac59172259255ec2091de92ab62248e90955329242f54aa5881a024e1c38d948063024c0184a9d896e134a018cacd0062311a54cc40514c12a5606d838b06a9283633088b690f310144184847887e40ca2f2c5e51ae102de64c8128816b0a9c3ab40b1847a0dea037c01f01c101b623c847d05c60c62035c0230a0500c60358ac900da275c4368707108e00c455e8a9d152a21e41988d8900622a544238a9d00d62b2438c8ac50e3e2aa43838abd0e422a6403689d50f1a02dc05a80b10412358c13d82251a8603bc5568cb109f21f0c037852c80db01ac5648d37152a00c60358ac900622a94362806d0e422a641dd8a0d1ac531ae3ba8bd6956b0cc473440938126191c55a4ac1857a0b0c23e42bb85760c622d2c6610b49294633188fd88862102018c031108f211c556806b15921c8438387191b5e2a6455e8ac51b8e32d2423c6c500da211c56488fd157a1c2c54c83b71ab22836635822091fb211c5648d6f1b1a2a643918aa8908f1c84383871f15322af45d78aa8814f0ee4089406b81262ad440b88fc806301ac40b803115321c84564406b80622a6405b80b5159a211c053876d0ec62b14560806b100d029e54e8acd0062029c54c4847959a2a740188a990eba029e1c78211066210346cc8bc480d71f0c3858abc80632a7405b80b500d62b1450687a914a22b244058807108e1d74566843f014e00c2635c0b501620a04100827e97e30a0413f8201044129460358ac5141a1ea440f8a50976f12e42824a5188da024c05b80b51016201c419885e941b2a745068ac9072630f46354a0d953a) (ReplayFast.packedGroup 6 0x4852989cb9726231c8457e530f82ce19dc3175215a42a006a986d0d1013a4c2e3aa92a70fad4c2674f8b5e8d07028c34153078136027404c8feca60b1c145935303849a0dea980c28d20454bfe2028ffaa5fb2e0c57d8a3116794bee8f08b66a5f32e7497bc64716f94bd67e08b92a5e71ebc6d64de584563792978c405256d4bbe0818ffea5db19cc3164f599bba3d6441e52eb81de3f7a974cb1f08722cca0bec17d08f949fe420927f24d94b9e5668fff070149fe3da92d6951b2a3493f8b2aa5cb077c8098630a5c719546d952e1851a2cb296fc0cd00894b760278b24a5b72cc496cc64716494b5e594843916794b460db92d0a5ab2c3c32e8b0aa5a710fc58e52d1835e18ba950d2a1107949fe6b58b2ca4bf49fc6d6925ea50f4a1c41f50a18aa24282967c31b05b501c6022804700e14b36592865d16413d667ac8b40a597274c6ee9144a593091c03952c785a210b2962cc1d15114a5e05092970cfe18c2961c5510cea18b2960d1dd16894afe1ef819d02a54af65af8d7115c14aee5ad89f515b94ae61f283e105d20a5a95bc40d1639226e0c3889aa56b2c246978b12948b063452252b380ee057c04d82a8a5633b3455952af893a12841dd8e0ca55b242c48d52ab968210cc58b4e8586722c6252eccad1d0a2972954c0f31b4549169228b048193032402252a78eaa0bfc3ac52a5871a0e8c56852a3964e2f2458852a1a53e1ebc58b8a8516594a7e5948a8516253fb600c89b300363fb294ec23b040d4a6e58b838d06a94a665b389f515d14a5e04f87d705394a560b28098a5271db443c47e18fc248a6120837b07060ed491452918ce617e2947cb110e0a2c5a946c70516814a2e18e849ca3cf2ddc8f38b7ca5132c74943c43f16094a160ec9088a5073c841ef5281880a0f928bad1750ead0a760ad8165053a01f293fcb351aba2ce214ec29d013149f65b38b931a5e2d5a93dcb6116f649b4659527986fa0dec02282471ffd49de3e58321240d49d612683828fc300643f08acd070549ce5988449163549c65938439167549be5988439168949b65958439167d05ae00c816aa4d749ac3d787ad171949ae5c787b5172949a633a85a0a4cf0e345884f539ea62d7291ac01b246949965b38b1b156a2ba2931d20b053e1d5c3ac85510fad49860da8ffea4bf2c946ae8b20a4bb17245b3525b866641ca929c0a124a54966590925781de2b4a242cb5717261c3c5ce4483890612143565255836a06c40678098a3430c148d05253814611aa908cafb24222e0a928cb11072e2b7a6c0cd812125493e00c859721d5095e50e8256a3772cbc5cb8b9f23762e6a8e0c3332381493630085f90c1a350a925c7d519592a762b68a9ca4932cbc19983e0a48f0a3459840038006284a922d1fb164235c4569524396662cf43878b40a4830ccc1fc83e0a47f2cbc5cb8b6517220ccc2e4923d8d723ae4849523b87f241ca91ccb3f21262cf291bc7b51089360e5cc8b1b16ce2e4c57487b5156a360c42252358cfa007400c8de0a4673ffc086923189f60122917c6b3165548b654c8b2ca45712d42815229819a044a913cb990f6a2e4a912c7191659488e00c8024a4432e9c58c83871685487e0c39012a43b247c40a5205819a350c9028144a43729e44185219881a2cea90bc5f10a05484e53c9213171548561508206a4272e643af8b9ca4231c745c7520f8e422bca906cb2f20e62b4a905c30505fa1d5a904cb0101122cba903c85910113f9e0dc8fe6a40b06140b55203809e2cc2657c333195d48060a08143031203828ffcb2d16822df47548ae4a3fb17245b15155a2aa2bda8fdc5c916413efe7df8b96a3f32e143da8b82a3ef2e2c5c991f58e162c0a8f9cb670cba2e028f2d1e516b947c65b1865d16f947be5c784e116a547b66bb8b850d722e0a8f5cb650cba2dfa8f4caff170e1c845cd51e78e0a2de28f2c65d16ed478e3238b76a3c3191c5ad51df978a47763238b38a3b715c426951d982c206341f951d797d60daa7f6cfed1349475603e854b1cf9474e1808468822f06bc0668116a3a32e4c31e8b6c888f01e403d842c888b11142238bba9d7b216475e51cf8ae21aba8e6c31d2397116c25145e592d224242f24c4d989a0d528e4c7c50f8e3ffa679c5bf19e5471e02986110289471606881449dab052c76a51c3885614a21eec3dd15ed47062028879237f413c1f051bd820e0ec41c051bb880a38ea8dcc241070546de1208380a36b040c1c051b389fe01228d8c40d08f146be2808def08be118465651ad9b8e1bfa8d5c10f08ba0e0a8cec50108ba116c8ce51a9875e31528d3c45507dd468e12283af234546962118838a347373c6ff51a185ee20228cfc10d0c01467600d9194a3371f3c3e68ffea3331f243e58ffe85a7202c40182d30655465e46a8890a28f154c8a3519589fe140400c8048a327062c0f149db803a006400d89da8a8315042d08571097546463938afa865f09fc13e82cf065d463e03c81890b861a9a8c6c6fb049a348a8c5c58f0a0537c61958df0a31324340a1513d8cee44f28c3c7c7063e201a379c1ed05ce0acc379518583661a1a8c1c0ef1b121f4c32386490c8a3c04109908ca30317246eb517f85ea0cb284dc7bb213545f61d88cb6a24b18c431681610a9601f212bc40d12ce11dc1a982b904ae1bce11a91250429)) (q (ReplayFast.packedGroup 6 0x2e2c58d8b0323e61ac41c48beea9532d3438b8af8a94f4f8c0278aed0e16528aa52cb3b164e2ddc56f84391d51528e0278b28a9430e241cf8ad093ef27dc81952019ffe0064900549f841a3022a4ec6310c5a2edc926549b851a4c12a4cd00f170e525e3878b4ca92b0c0412954938f5e2e72a48c7af170d523e42b849ca91b2cc45c08ae9168a49bc75452238036488aa45c54b0c59512e00c944aa60b4c1459652fda3c61c1497c45ab957629fc51d8afb16522cf496b92fd073216aa97fc33325fd522647d8a30a90f1c8c5795485927224daa41c201008d52062e48af2a8ff1814a3ec5f9176e18b2a3dc7b516c151e63da8b50a8ef0b3c16a84a0a8eb16f460c547381de0e541b75471843a0b6aa37c4331d513e0607980d71f0151b648d83e0a37f0ce41ff90fd086646fa79dcf3b16c951ae6c48ad4a8d32c9458e8f0115a5519e2cc8556a8cb061c03e4c0988ee11e416f81931811518e2ce859909760272a2fcfb70e9e517aa30d13d0c59517e0ad862ea8bb1aec26440cd819a18c2a2dc55114b151660d581b502853f9600c801b1fca2692a2bc32309355146a288b9082d7069c0c1816aa8872cf45948b1307fe510aa2ac4052289514e72790b4a8a3379458c544f867225caa26c3a114a9512e00d801d1349511ea238b4ca8934d9c5cc544797064d2c5ae5445968e1724a09544386720f82a20cb3b21fa2c9aa1fd2db23c64d9c3b190fd23b950f60ef86aaa8770eec2514c8782a6321c18c50a18aa64282a1cc9cd139d50de0808044a86b06540e649339266424aa19c5c91dc1222e4458940a84319cca105287a50e2d02a18c3a315a550be17d820504a550b60db86869dc33b24770542ba8562102943d427165937ee6fd9287163950ae63f83d8a8530e7459e542788720fe419993b2a84b15748b1497b80d225ec329427793ca09daa11c38d1a694bce5ce8b4525e62cc2a10c6030bf1507e2dc86a4a83b1c145b152af883a115c95783eea8370ebc22a8380a833195433981df16ca12842e4843121c53cde0dc8f36a82f44cc0b0941585fa0fbaa09c333119d444e19087c722250fa63bf90b5282620e431981cb07d24a9c212816aa8271dfc2a591a49e5700747955411a2e6115c250540f91ce3dc2a06cf711a59502e8b88838a7ff10c421c844916864ffc58c5409828e4902a03c3af016229b4038540587f20e7423b540386662c82a00c33316494ffe21183af19dd4ff61a485dea7f721e496d53f9a16a4fde9fb801aa28f008c8a353f78f8e45d29fac64f20fd4fce1dd81e109494fc69bc81010bf54fbe0cf8876a1a3152c86849cd8c8e27329f6c1610c6931960b48be718ca0fd433f82a500314fae45e8fb988823ee22d5c8ff117907060348bd512b62eec2d581c0a7d3118422f8fc4a1b30f8c86c83e0a7cf45cc8b153e5815602b423d53e3809e2c9a7e4c0191f914f8645b8ed910814f7e4ab85aaa7bb03940915399a7322c1a835c9e1110210448354fb98ca23ee29edc563095e13a429d894f12894f6642c93d783c233ca9eac41d10714f4e2058478a7a318449e7c1a7279b060c0f153cb8b7e180c35253c9866225ca9e3cf710e994e4e22a83ec87a727e41e99392a78b04342788048a7872ca43da8b2aa78319dc31853bf935e27f29dec65d16693df67be8caea7771944327888c9f9b3f3445e53b981fe01129dbc75d27654ed61c68b08a767246c4fd83df107e36ee1418dbaa763101419983dea75f41cc57053ad8cde21129d5d173234d4ea6420883d264e1ebc99153a7a4d620fa166c419059a0fb2242c9f918c61214921cbc524854e9660e9352a7434e845ab53a382c210ba9d0c6471695493e9278be6a73f242c819539d88c2117c00d430787ea0c1c0b3801aa737434415382070aa21d5c18187d6a733430456a53978c6218b40b0854700f94e561c2837aa727318c71d532f8832389c9974bc1978202727e2c0191f894e463d48c12a71f0e0c4e84e33a41638ca9c6d20b2715436e86d821ea7171f1c768535f88ae4d7a801c41320054e262a6801ca70f2e4c5818715173d4e1616a842ea70700740b38634a70347949a7537f8bf2181c6de537d881a2d0a9bdc76316754de602480450bfd4dde58f8af1169e2c246f28b32a6d34da45ce53758cfa19fc00e53738b3e1f529b8c6750cee00729b7cb5716064db63918b8aa6d7191c587536996ae1c6c5c553678c8e2dea9b2cb63162e1f4c572536387da0bcc24e536196a21c8c57e535f864212829aec83d0f6a4d0a9adc329075e126a9acc5c916c949fe93f883ca69b4d345a85357967e2dec7808ae2a6ab03bc6a052cf88324b3a9a9c841268635ac99352cf85324b3a9a8cb19087e2d0a9a7cb3b198e2c429a6cb8d16c24d2e2e48d2ea6930b1c1f6534785320fb29a2c5910b3e20229a1cb3f198e2c52850c1cb21424a9c00e533f863a4cfa9a0ce1515f90fa631983e90eb14cfe11d8306a67b2bec3da8afca67717246125339a4d620f299bcb15087e2cfa99ac045008e0e141c6838113a14cce0b383f4a6634854124801aa65f0a6c1034bf98ec22fe471d532d84222c0a995c09b013a02649255329907e4c9e8ab8b16a64b216460c5323967a10fc5895321881a38ea98fc1c915c14c7614d807ca6370a9c1fa531996761d8c59f53178476485298ac01b048e) (ReplayFast.packedGroup 6 0x9fa6abc5d51aad43f694c856712f52f8e06d838b17c53dfe3d78449107e27e448c8c6313f61014328864f1efd43665e48b0ea05b184c7be502389ca323a7ccc3ff1f313f963d7910a9f0f10e41ff892f13da27ec23b90fd107e0c243ae8f869eff402c43c888d1176239c7bf4f999b5a45544fc4f7d878220aa6bbc4391aed3b3e5828ccb15a5354e4e489f89a1713842e488ff18ba23c41ac934b0bd61aec35e80d703463b3a286d2a7179e1d62090c1210a1a342c3028b8b1726530ca66947e9a1714345c58b930242342c2d5885717164164a614d0b8a1a2d9c2e48b9317161ac459881211a164e849794d0b97162e4c69d85ab8e122d5a286c1210a1a16ac3028d0b10ae3df2685c1210b5614348118d0b146e2e0c5c38ab716760ffca489271221636b4328864f0eba29e43b0877313f243e4961948b112a246494b8fe50c6223bc16e814721b1342e2d5812128fe16ac09085e10a1a1a2c3108d0b171e2cf43b690fd13ce307461b92d71aa63e645708abb14fe28ec6bb4d53a5ae2e3c55d8a7f2752510c8178c7f27dd342e2d58121220a13c427a86050bf603942868d531f32342c086810f26f23fb493c824705ee526c13f85210d4e4f343184d538e0a290c5438ac316822c5c9558cb986720e1c6a945ab8a1a04842d58cb917062e1c593949710ae183c800c82b077a0a3265cc50d204604842d590430a1a40b45c78b5f20022b843b68b4f098a10144fa8cb91061410e42b86132085400642b9000a05b143480781210b56215c28690018c1e3df641583bd260116ae2d58b83164e1434a489271107e27e448c8f7c9eff242c19c8dfd11e20f7c7e78d63046244722d5c50d0b56408a6f2cb8f0e362d3a2d5c50d0b562e3c59e876d07fe43f44f38c3706664b5c7bf4d7787fe0ccc7e64d5586720e446aa45ab8a1a1ac42d5870523f9342e1db949a8b57101419988f113da486c43c875d0eda4a1a286c12110a6531c1c285ab076641641de83bf28fe377c67f8b2716222d7456f8b4d01de101428645ab8242214c2d58605299651fa2d5c121298e16ac1db8d0b164e2bb43918d769a17531c2d5917b07720edc09084051a162e0c5af8afb15c20ccc3918d87169e12f4307902c9a17531c2d5840506ba342c51b8a7b156e2cec529833324e23f32685d4c70b560ee409083851a165334a224d0ba98e16ac1db81210c1e33fa2d5c121298e16ac59391fb160a342c30983c1299a2bb43918b1e9a172c845948ad31a1635de58f8d3b8c1e5332685c4c509c234ec61889688b57531c1c28d0b17062cf45898b5f08660ce42e48d7717ca2b841e085aa9aef0ffc484890b18c625cc6bb93b71061342e09094c7070a342c51b8a7b156e2cec5888433067240041e08af91bca4dde48588bca0030e145ae85c920022b7c0778be5121e24e42f584e1299a2d32800c60f0c262d3456f84e120022f92685c121298e342c9bb94cd0e122d1a9bbc6b10b9252d41e08ddf12e62424a66870926ed52d61c294cd299252d2a66c853299716fc3524d0b8242531c34594cb0e12342aa65c60f0c2652d41c294c99772377c2e486b112e624245f287091611531e09094c716522c9c429882b0c1e1c2458f54c78242214c4158605298e184c30780570d160ccc20286a129922bec5c18ae116be2d3c2628d86a99352a435894b52992521c68554c981b6101419985c9119e25744f388fb13ea21e436b83588d430ca413f82810402457411084a505ae1a82a63c12110a620ac30986050c1e101419994c9298e28ec53f8abb167a2b8496b8fcca9930ccc2028a3714f62adc59d8adf08723f32a63d445296a0e6c68e5445880a1ac419994b501b60d5447d870928894bf61c3838b15a9048697a812125fa53165c594c38e0a2e72a19cb6723e650ca97ec12125f9502630a925f80a63cd47a8852e98d723c445e4121824250245c08a3314ee2acc5928b3907fe10e463594011f9a2b747cc860d161e17ec1c380e51aa722f44858d529f9b0e6c7e6468d8d1a22f2635d40916f22ddc358812116722e045928ab314ee28cc5ad85c928023b2447889f913da497c0528ddd23be194418787bf0cde31aaa60c33912e624246b65409a98204843238b31168a49bc1998ea915d23e643068b1b070e21c431889192811530697a81210c8e2cc45c58b6723e62d1435894bf8b9252f66ee93a19d9227e28aac9191efd34763848b32824304841c283bd07660efca518d1d17022ddc5928af7161e455452a8c33889230cc7484d1d9a3a4e84a5dc5fb2957350c31853a18c1252b268ec6472955048642a846d105652ec68e8b81146629dc5598b77164a2de45ad9401080a1ac42e48ec9119e22cc4b4895d11f6194432787092742185456e92bb01b628247fd835915ee08241098a1906520a045ea80e9009623140e781209a3b52ec68e92f4a977215441586090c6218b4a4e8bb70c02043c809807900ee226c22d8fff0aa216642c687a5100552e61c58bee9a3b2154415881f0c624b6c97d8333297218547068647151e2b2c8b58ae90d6219242e480db1d92233c4b4895d11f62b244fa80e91432362468e839f06522c0aa5cd2fb27421384323916b23e61ac48c054b785f21f62a5ac70915ad52ce593870b15d952c65bb94af8e162bdaa56c04f19fa2c9aa55cb6724e6377c5258a8f1596))) (q (q (ReplayFast.packedGroup 6 0x33aaa76cddd166553ae59d8d2715bd539618f880498db31b440b94e525e938de42a83bd065239c434381b91c6d53a640c8b26a9cf205c96d54e58d62205c40c91e31715533e4058de79bce2012636cc6d102e4bd2a5cc9f91bb931b65d18c6d29723ac68f08eb0a97352e4a678d0aa9c71c2c57f54cfa972195440b85c9299e191ca658b7ca99f524ca1954b9902e4b6ca6794b8a9c30efc30a8eaca99f0efc42a804f065239c434381b9299d52e640b865529724bec40c83330caa1724a708a7715662b745c08b7701b63b242028815119e25a446f895d1e8a0d644fa80e90ca22862a70c5c910320ccc42a864715962a3c5748b8b1d922054467896911be257456492990c9203a450c8d8922320e7c3439127160552e697d94b915ba2e0458784050fa552e6199864714962b2c5478ae924e652e458d54df806e0df2a6ec61500a63a3c34381b7035a3882a6dd3a11eb153662ed8354a993006400e801b13894ece1cd8ad098db2e8c63693b3297f205c59854758efa482a9d9cba318da195440b8f3f968a52fc5b34d0b90324c12636c82d25b6195419991e10b9223c432389fb180f377459c4ba382422e44a648ba318da301c5cd8b2f0c421ac45c486b910362e7c2028b970d7a1aec236833316ca17245458ac7148e48243d780891efe2c6468581191e7e1d7443c89ed13ce23fc60e80a5205e20fc2268fe1113a219c48980d7075a0d5279fc6210b922b1c5238f7f16323cfc3878b549e7f43e40f083af0c22014c3538e6119ea16cc08180c91ffe44e48ba4d0ba412522c87c92c30c6200dc6b787d71f8a0a740ad8fb6892f125c4064c078d622e2435c8b970efa2164597881b173e10141998a8b158e291c5b28c0711f623fc60e93b3014a1944218844900b23f843278b1916022f541d78329055e12741e884a3031601f2603c6b117121ae45cb877d10b22cbc40d8b9f080a1af435d833316ca17245458ac7148e301ca308ae727ae2d54a3a8f9521f218c426981470dc608241ac80d710ce3f8465793b31232342c4fc86e71791301e4ae8961186e27b46034c6d824231b45c4881b02422cbc1998b650b922e445cf8405119e205447889e711f6247c79f91bb10621d7460354d7864608746e54f3f82422cbc1998b650b92205448f88cf11f6279c4788c6d17122e4479f877d180d518606d89f5157b2af41ac4c0793f62cbc202833315162b1c52386211062194405293b30c9e3b647f0844d05820adc08f8c069e7f0484597833316ca172447889fb119e279c5c88a8b158e291c79f8b96a5670b543714f3f880a20c43289093014a1dac3b48ed898db2e8ca648121165e0ccc5b28b910d8a31b479f8ba0a47f26bc4664f3f90a217241f488f10e122e5c31689ad16aa1ed429885bf0e8a1aac3ae88391b87124c4064c6d8d8a0ccc5c88b9f080a2e945b285c9119e23ec4ae88590e122d549eb8ae701b627d436a8358974704845c88c6d1b8631b40908ba31e7d3e664fc8dac974753246368121165e2d0c5b28b911f322e8a7f2c61103ae1aa27ccc3f9066617244268709119e2d5447d85bf1a4e1a943088ae698db048491f8b9f168604845c886b9172e1af435d86b1165e2a2c5638a471f322e6c32886bd0d761ac463687731fc915f62c4857d0fd931b61fc83330c9e535447d843918d93e660908b89165e2a2c5638a470efa509c47f8f990ca20fe419991478c9e53527ccc77d02422cbca64843906660abc8a38f99291618c4a3087a900fa4fe495987569cd718442df8e6aa9ab2234448886511aa035c1aa83590732085291fc1211686048491f8b9e886f10dc920523f82422cbc1fc8b650b920ccc46789e710621d744788439276648faa64c12117225324a69c6b11712206ca68cb7f0c8e2e7aa64c12129922cba638c5bb18e1533e0ea84a2a99353245c854cb8f5e3b82a64cb650b920ccc8f58ee10dda4602760cec1165d3f362068fcc911f1eec44743d38ec20f4a830d06104412f8e1988be2a6ff1a2c02740c7866e031a8ebc36d01ea03cc8eb4fef87363fba1ecc58907b1070676681c0a3070e2c8c14cb9887e32e2350c8590d4102ee01f80baa12302b48484f4987363d224fbc38713ed4abe18e92aea0c327948304f9589ce3e529b1c4ff26fd48a622b9362a40b06bc9025113813e48a27f6c01d1fd942f63a890bca0b3215482c4bd9854e2f6234ec69d2225517e33b945ea98f1174688512390b2448a54cc3331531031e2e780c687d3213c1f452b382c24aca940c333250147361d791cca05316fc8144ff587423fd27bac24d1ee952d623692fca42f166c90b513f814644fa865c1a72195372e1dd8dcaa93702ac056847c9d831884760544588821efc4215443907a1bc48b34ec1948e2a2c5c88b7f16ca2d0c8f585c906660fe421c8ddd13f627e462e88f112323a7c35d86bd249219247e78fb31d814fbe32e8e14a16b1df485a4121902e0482974d2e916962ccc7548ad69ed72d2c5998f6b15ad4c069808b2c9e4310e46d68f21248144362fd910d0c013b768fe8b6315ca47c476e52bda57a2c4a9e6c56f0f414f1630485fb278a17e29dbc71b16654c065a0843923fd4bce4068e6f0b814aae1aa941311f538ae5878e2b15a14a5e45d8152824320640905287a50e1c5c3878afea50f2d4c3888af0a2ab0a4c696511d9b8e) (ReplayFast.packedGroup 6 0x460e5658b1b11722ba27c3c819102e479c32388191f0d25c6a6e940891730cc42e48d7112d225c443688b9230546de2a88632a0bb417470a5147a28e2e1a19ec33d10d5451ea4b8b82a1072e0c5c3871115f12fce5f987a6a0030bec13c4fd59ef20aaa776c40d1dd93e2e21d830d08f5222e028888b09912fee0b083f489670cc41c384b317f52fbe40c881717dd07060e48df7038139ee45a88ff1fdd2fbe5f78e7b1f0f53145c94f3f8aa64e0a73dc64723cd31b672a8f791d66033a635c841107a10c43d48e8c97f70cc421f838718d52fbe40b92fb102e2fbc63685970caa15e440f825b0c422feca2981610c6536be7ea91de97f747b45fd8b811726292c5478acb22d6489c5cc86490b9220f461289fb13f20cd419b8c5d135619142f384e510d62544448853b0ece1d125fdd2f523c64774206864716f6385463b8d4c97df205c97d881718da207c12d8f351a162fbc5fd8b8117262d145258a8f159647cc5cc85c91c2a309432489fb14020cd419b8c5d1102191493e8ac90bce16d407284db09ca14a4292886b22f61854448837d15d2102473d4bfb902e4bd48ee91e326ce18b43da853117f5342e2a893ed28a52fbe6368817103e096c318816128a62fba636c817103e096c68586870d0639540d981b703720fd47bc8633085e01e40c680cf18d9342e40b881f04b6425c6d78d0b08be18c43f08ec19d822e4c8fa916a9d834bd475dd1e30c8e52ba6d7c81f04b6205c84b8d0b1c062fbe8f68daf16ce2e4c5a28b1b14962a3c56591f3087e0e1c1988bee9b5f4bec2e48daf06624daa701d38d0f0644926d7d1ed119e25cc4f389f923be4e043b194489a1739a43238f2a83cf079c0c5941698db309c2ab80230555309e2a982a701312e8e07a92a892d70ce475d469d850209f417a82528a4f149c4fd425b8c422e8c32a849716ca291c5638b91165e172434e86770cea3f14613825b0d621ae45c48b9710362e7c6338b9b0f5e3dfc146883d163235bc4fd80e512d5319e42c83210efa1f1c402425b86662d942e48b910caa3b2479d8969135a4d2c5aa825b10362e8442886770cea3f1419085bf1c0620343d48367106e506212dc6770cea3f142e48655173e096ca658b9a84b710142e48ec912d24d2c5aa8333119e23ec4fc899b05ba2a2c5638a4710b20c842df8e03101a1ea43e3875d108a2e5c3a38449089a193c328828b052622544488ed911c222b42738daf0dea0d6412d8232984f125c5d18b2f16ca17245c88655184e1ac435d86bd1712206c5a1843907f20ccc5458ac7148e2e7c8418ddd0ad219444fd89f911fe318c48c8fe329a9309ea5e8b428d3b125c5c894d3092e2dfc597833316ca17245c88ba30caa1a74764918112d227e474f94d1105a03948b586ed0e16211458084310892319c58c469d892e3b0229fc3b5236d125e5d18c6d092e14fc59486b129d114fe33a86770caa14fc40b8c2716be26cc5c984050d3a2e3c1468f3f10621db46854f3f93da279c62e8c1d1e8a4a7c0728d6e8d3b26cc5af88570caa410c1908ae10fa62c4c1d9881908b647b434e84a2984f205c40886b1184e3cfc40c8dab8d62203c5ae8b871b562d3279fd0431032015c5c58b5d169a2b7c202934b12d221b47fd86a115f1309e42b860f0d2e4002529c3bd105514fe40b88110cea19dc32a853f14762aec4d98b3d17260b7496b90831082193c32889f918c624647f193b1112a23bc6b1453f8caa1ac429f881924e22d745a68841184e4d2a29fc6550a7e3d644fd89f911fe318c48c88190d7a1aec3588811171649c459d8ab714f628dc20286511fc6451a29fc60f10a620ac40c83850d6220445c58b3b156e29ec51b8d771f0e294c48584b38176356a24bcba318da19d432a849716be2ca42e48ec913f212cc29f8817172514fe5af85c916520ccc49b8c490a7e410c34b8ae1169e27d42628d0b90322e0a29fcb290666233c4f38ec913f22aec51d8a7f171e21e47708651201621042b487b11db112ce6ee8b3c892f2e8c63686750cee195424b8b2123f645142599145164214fc58f84e12302377c1d9845b06f6090438b8aec8a7f1a5c68544b38c42205c58e82dd153e287c5318b311e7e2c7c270934b23023e544b48c5d066a0cdc4fd864f1082385422187e51776254c433853f097e12ca79fcd0b0c1e2c74598885319d61d744158bc513da279c4788c1d1bbe49fc1db877d2965125e40b84968fbb183c7c5449786662e8c63686750cee195479f8857092e2d9c2e4893712e624e44fc934b16ae183c34b9493108a1f749394697a086521a24bc6770cea195479f849710ae1954821828d077a20ac34b860f00ae47bc4ed831d0946311c13f51ef866617246eb94cb23dd125e79f83332086125ca6d9487288d536e40c8b5ca88f172449b89391032511aa43c60f0b7e450c9f0c0551f45125e362849727c22d1c02b86a1290d4f8630791430e162bca24bc3330b921c24467897313ce27e432888791dee193c3ae8497154e289c53593e0892f215c30785bf2112125c75646a1877a1a848a14f3f86663cfc5558a2b14de2cd45b3843907f2193c3288ddd13f627e447f88f118c624642e785cd0bb63f8c1ef8359112207bc43552cb98de349a79fc5c906663cfc49b88cf12e624e44f389f9269621e4965875d29da536c675c8530b7e)) (q (ReplayFast.packedGroup 6 0x4c8c993843f201d443687c9306a01f1c1459d4485a4d6121441f5001a17e11e27c3cb93201e2e2a79fd28f16253b060e0816717ce4c6c04c41c1813e028479f410b82ce4f02039c0730216070440c8ec10c123e1c8a194a69d83206403981c1024219fc33e810b283a3794a5694a29bcb21541de914306521834a67805722392f5e06d83588383207c0e0881710323b0251fd10d1079271651f8a83157e2f5a4d2ca3714f62adc5eb49758092011430045ab9322271439189a4838301cc08583bd0b5620648f7867d0cfe25d46f286091d5a1f447f68457063a480c0e082a104760c1a0e0c1c102d23de41fa82212001480e0298dcb04fe2794100916c9bcb0ef46f291430652183402b827f0502311c56682fb047645b68ae83ec92eb01cc40c810b102e0ef440f89750c123ab48f386471726530c8b5497580e647bc33f867d1032042c40b83bd22da450c19489750c1a015c13f8281188e3194a4151ef80e616aca4e881900e6042c1de85ab0c123ab42fd94092955477e58d833116362ba48e4c38b1b1145b68f3864726d133fe5ce8ca18e362d5a2d5c10b08aa01cc1d98cb7021e29b41bd8ef1103216ac33e85f725ce49e417a82fb07da0fd48b9862b1c1a12ec25184cb10aa37922d5c5ab0216115440c83b300e632dc0878ca119fb33f467f8b8299fb33f4a544ca18c124f147418ca1003516ae039810b076632dc087845514da0dec91a8f2901622b3403884678a9a18b2085c0730216205c40c846723de18342d59203009e4f8ca518b1d160a1ac4a5845ab80e6042c0908655102e119c8f78ddf103219fc33e8f87103e0f048b691c9287e16ac97a51c9a58a279a2d5d26f168a489c58d8e690b560e1c64b831f23bd45b66ef86210e6645b48e48b92a2db45b44fc8a88a3bf08946e4516d98c624648ef875d25b64fe48508bb9276250e4141916d0ead47268b5926f16622d1458d8a890d620fe41c3896b13f627e450085cf11fe24644408f391ba60ae46d7d241293e0f7a233c8170216119c901864725b92fbe08383b917dd119e40b881900e6042c090867f0cfa19541db846704820dec6d7837f020e52348e4943e9b5f10c4233924f291a36bc905446788ce4b9a954c31f048209fa927c10717df2fbc778520197261c245c551efa91a191ca4c51c993ce30747e08e1526cd443663b94bc9d7750541f949758aa64dd43e389748217042c40b881923ee3aec7e050ef88be4e2a7a4cd1d1679380e406880305f20caa0f3c72316ad042e0398f872392142412a881f0216205c7088e030caa19f433f81e72932191c5c98a4b22d62ba45a28acb27da4d720f3c6090782014c900831f03ce3724710814505f604048ec80e09c0718248f78e830bf217ec1e0909709e204047ff8de1063e08ec6e4410b80e63e1c8e486090a12206412a88171c2243bca4c8e030cfe191c5748b451636042c21f8331054e4fe47a48e4f07ee44ca701ce031d0617ec84b8ffea1df18241e0805321de380c7419097240143be029867d0cfe48049c5831f188e3722708c609076e48d48868f291d06261e0878ffe838337840888e1082171f6c5c98a4b15d22e2c5a28b1b15962a3c198843f1cf63d244c389fb07ee1024205810b0caa511442187bd0381042e2fd92a926f2042c632924f05fa43baa62cc1d295d52f641894490ec6478aa59d24d0c6952c6198840d087e0e1c438938390da48c6a6c89729b5f1d746d745ab8b5645aa34ec2210d39472640b92f5102e2064a5891c8a21b48d41db8c450c0244341be823d0c6a11846238169246148d61db8f29246a0edc79493829a3b347459d54b18c8e16ac5c554afa6ba4c8c4205499946629dc5598b3917022c3c56e843f292f0cc47e654938c8e2c6a3f5c1c90fd54b4e1b68fdf25a5521e1fc8d26a5d34ba458f545396ee2df438d8b4a9e870fe44978f4308ee1914324825ca88f2b34197541d90323792943d287171e2bec3948b4ea83310fc1988c96a7db39ec4fd51ef8bf603348f753b7973a451e38e8b029c330edc70c4de5a28e52646f253838cfa19fc2f98acd188948d633e867f24693ca622f8f28a7034edc59d4d35870e34d2655c69119563852843c0db210d21a64348f00a5772c1c5878f0115a14aa62fc85fb0972350c31a529f88be11847f6527d85aa088a8f7c5fb212e04428c1c2f904fd41e622f8461159a0dfa758c3ed1b370b642174bf385b22fca674c10719d12fbe623837e80e701cc758455f96ba50745af4073902e4bd40398bef1f0e205c40c881f04b60f346cd91ed0b9241e45198ab316ee2dec5c08b0f0f6a0cc438489c9119a20544678b4b121225a44d788df12ba53845fe92bb15ba157c1c580ef1ae22a545f280d9149a17ac2098c1e9b37207c12d8bef1f0e01cc6cd8819230647265bb87091695366e22a83b306fa0deca7080370c620fd47bc86831b35460e3238bef1f0e207c12d845507660df440b881917161c243858b571606538471b90d1806e18c2039c81f04b62fbc7c38819102e4bd486894b1103e096c5f78f871032205c03992f5079a41e63239078a1a3215419483bd1c6e342c892863100f601dc3c1841902ce4e3440684a5159a17046e481e4a0f32e2c52591f3230653842d5407397de207c12d845507660dec1be93e700f201ec3c090d123aa01cc8e48e3720f1) (ReplayFast.packedGroup 6 0x125c02485419d1a1f3c00d4497a35a2972242c6fb049208149998cac890747c49b243c38e362d4218dcb5d23ca3e0a183c6ff1b8e1be210bc5031802085a17ec5990b2a1be213ac6fb0b3a1bfa10bc503008e1bfa090d4b52765042e039881f0216125c33981208217206440b8073021619cc30285fb212e085c42b82751d064164a0f8fff08ae0bf213ac67328f9085e039810b0ce6181410b94cd021601cc3028673042e3a0c2fd90971ffe09d488284f11032205c183843123a61f7c17b831b297652b41e08dc886371a74892926314b201dc6cd8dd0860f3cfc33985fb212e3ffc5f38dab12ea1f448f682a1060e08ec84191f729624a3213ac817278a3844087939d262a2814a5183ec842f042c039867328fd042e40c80730216215c13a82170caa19d433b83c30d2e3fb418d932e878720641e184572896276c4d990b9299217242709044878720641e186a119f90f0e42b8f3f1fda410c2af910d0fa60fdc9218cfc842f042c03988571032205c10b860f20b2507c17e845908ae3fb42d9848310550bf68b9863117ce0bf41f6816702c21f443ce92ce85fb1a749f34217903233f40858275103201cc3508f3f0662085c218845917b247b42af85c911e23e1a10bc0730216206435083bd04ea215c3188be702ce0584821821722e601f4191948e842f1a7410b862c84eb01cc42b8455076632dc1bd82fd04ea19d433b92e685fb0bec17a83f50946078401b42758766115403990431889042e40c881700e60bf4429810b0cea19dc24285410c1e16fc4158fa304ea0f0c09c87dc84eb4cfc98682748a83206467e848500e6042c33b86750caa0bf44298819102e1a2c7948057249e0c7c2a0900f267e474c3ef85bd04f6539416b87a4a01f0c7c40c881726ce403c7d894e48a8318849c5938d054a10c43ae8e4f21fa5114899448580e6042c33a82fd10a6121430785bf105645ec7d1448580e6042c33a8677090a136640c8cfc890b13642a0410b85fa20640398d3b19fa042c03982fd1a761214794805720523ca4429863102ce4f3c23491d30d520c7c88750299e52214c40c88170c62059c0b0900f249e16dca0e500f863e4d9c4028e39268e1e92085c07310320bf469d810b19f93d26a3c8b4e821701cc08582fd10a6136479485410b6e4a2a685d3cf0d553116a6f86308a833ffc622448585fa206440b80731a161a7424291250f064e342a08f29212e4ea2794c853205915066859097249d121640c807321de042c00e8fff0a0e135c622902927f10bf640c881700e6121432a86750cee3fb417e854109b2403a2a0d21323ee4ce44fc8c6324362f14946921889b30edc79442fd903219dc40b86751fda1364152854105fa4d743ef8f488a830fb41fa81610c56366c875448590321504242900f9e7e0cc479f91ed0abe1724478900f1f0f27ec9d344858a821f442428f8700e6206494f91130b2a18b27c3c073021620642a087d1090a18c45f38f872179444e2d9860f103249a42158524a17b206484192110e0a538a7c3c3b70fc2444c0589389260d150640c881700e6150434e8dab29964d741828f498f4e0b6452c8dd1a17a3aea6d5c69d0c622f9c0b0916321f2366c9c2939b260d1a7603d91248a8301cc40c854125864a7a2a0c073102e042c40c86310a824b0c7f682a51da20fb46e394a68a834b0c3f04485902e20640398f87090a195433a86771fda36ac26c92130d39136622f8ed1054a371c65e838306f60ee45404485902e20647c393a30fa2484c2af84850b923d24218843f178a18c45f38f3f13da059c62e9287076e13646e8837c89b320641db87e101624c1c2a6854109b212ea9d1c0731032042c5ec4307860e0fb41fa82d1274548069008b56a65f215c3078a5320864f8218dc5b90d3645cc18d941700f94b3e4f2807d265e4b3c98393891fd909d673f8275249e202c40682ff1d633ec4758533f8fbe4cfc234530d9cfe09d492787c710150bf62a5930f0fbe11a417e875aa1d743ac850930ca9a71ae43a353b7a76e2e2aa65c10b08d14d76905926308d219dc89250fd96ce292c5658b4516362ba49ae8ab5081610244848c3f21f952b6909926b23ee20fc4fc8c6310624864206928da51a2cf2a55c3311d714d765a2843f26b94e262d984ef271249a2a54cb35160e2b542e48d7097832f04266809ca94f2f9c05190f901364854a51ca0517f72fec9c2549d8f5e325a9b0d3611709526671a87928d43214c350902d00ad51161fb8e1d9c3a2102a1cc383006e0fd29bdce89266e10fc9bd541da516184c35254158e462c0a9fccfc928961c8ca6453ed86560b1c9e0c2d107d94ea67e4944b0e1626ca9bcc2d704414d1e6cd9346a6cf027c05182ff1b8e0fd41f6827b02c24e129aecb6717c62ba299fc2f710154b163be938ca5171aac9e78630a4f32f9c1508299272e026a927c9d31cd2276c85c8ccb13710c6e18d9410a4870ef49455235853e3edc3ac4dab9e7e4ea42af89fb13f21724631833111e236ac59e8b83178e2e3a622c3b7188a311c1be520391f6024a34ed33913f2318c921421780ae1f4434e917300fa48a419193890502085c983469d80f6150c34e8fed08ae0a8499f51ef8b922c2a88ecc1d1be92a561988a94a21b2b84572870515bd2f665f3862d25864494886801b17b238cc16a939aa01f)))) (q (q (q (ReplayFast.packedGroup 6 0x493e10e82789cef0eec73b524b973a1014596516da2da2ca2921cb990d662e2a90cc4f30975484602a8528a3ef1db48e051d5a1f218b4318854b02b6393c14e51d38e1a1c4c5a94e5f8646397a8c1c7070e262d328bdc70d223145e6192828105ae201a8b6c4051725458e24f92c7094544663928b4ea227059431850fd9a861802877d179104140ee3928b4c85b71c6c5c4426d8646126c13682da9bd3484c63189ab1f5a486c6f48bfd28813eb65ce8b991b2a2e2a767c87916493ac663189191cb62f148e08b1c9cb72cc49208b449b7307546dc4e39972e2e243b18b9e9c5f1c7c3908af09bcb13cc2924de18c5a155c31880792025358612186fc9a2b071c23c4cbd83922b7a636c4b90df13196590925716092feea238dc723052fce1b68c8d23612a0687582fd0c6928fe3e790c68fa7140c1834683848a0edc6e78e008c573b3c58e45ab963e2cb43948aec89ab0bf425c8306890b09141db86fb0dfe2fdc70042498f9e1d6a0e0c90b1a69029e0e084d50cee042c12480a70cfe38dc0dc8167013e446424287c3263640ea242c10b014e092426a809f038219dc33f8167037238dc88c85ab21d6205c32a85c7090a39541fa87a910320fdc10286ff0a06538451f87d28b8f027c7ea45ab8046093c37d87c31fa9135608581c1049243ac26a85419a2a006a26ac0a70216092442a81c121d60c1c26a8687103213e46f284ff2052444c75885aa89ab43ac26a801b1c5d13563e583211a0e38e434d94108493070412480a7037213549f3854b039513560e082490372059c04f810b1faa027c0508bfa87870b1c15542498492205c0e0810b078643ac81483070d0e13fc2f88c651bc220645f9801a8787042c33a9029060e150433a90fd1c5d092640b810b038243ac814924b17b232f48868307014e0f0c011933104920fd41f688190c5645cc3ce927d077a09fc7d6821709aa19cc2e385768787042c0e090eb2052492c5ec8cbd060e012434191b309e60fb40858bd9197a07040539043150219541fb8419103249d411093651a224dbc90d89e71cb64d82053c1c10216029c40b90eb0786008c68a801b02ce06e472a931b1cf235821e1c10b0382029c875881707861f0c792848323aa058463690eea2672d1421f8b1aa21f2c2c8f785e6a1df40a487e8cac8787042c0e080a70786027c88743c3a1d6205c81483c3008e0064758cbd919790f0e87590290042007434187cb17b2443442988191d622012053c81721de070408580a710320f0c04f816703724c6c5fdc7d509090f0e814801b26620a845f98bfb07852fce38087cf054a1d6c3158bf31d751a0e34391b3060d029e05390ef0382042c34191330d0e0c1c8148c65236544ce341810b0382059c636cc6d008e154c0e54c6d836e06e463651138d0e46541834683814e43bc0e0810b0fa2444c04f868317b240a465e91b2a227042c87781c12496443e0b381b91fab3f541fa40a7821643bc0e08677060e40a471790fd1032029a87ec7cf054a1d6c65e8553009138be33b937114bb006402340a7821643bc0e08677205219cc9258bd9197a29747179303014e49d2717c1c10caa43f49db8e2f2435443617c82f50df543f69d289e694bb0704085867721de492c814830704861bec17f8cbd009213cc17f916d14b943be08581c121d7167c2cd86f8a17b14048825083a086215c307852d14a601520e0c10b1b560702816c9970db20d244784697988a53aa0e0c10b0d2e0702241c29f0f061d5a1e1c20104061bec80783ec8383120c1e181c1021618c40b3801b04920a849988819102e1f44814848505f20fb481682d510ae410c11183bd04fe20ac2918056a05b008c73c85570c5934268d9910494bb0be49b382790782015a34ec8191a1107060e0810b224a40b47608a5d05ae4cc20e0c81702161a74892908303822f9c04c5083a0522f9c52e80470f12154c00e87cf14b1418637b88069cf301e473c4dd185360fca1e1cdd1078541169b58b1a87870f0c085902da12e40a61838c4717ee1bea807c3050fa93fb63d6875f0d6638463a293bf107d0f0e1e1810b1b5638425e6d1f317022d9c5a28b1b179a179a708c10b0d2f120c68a90970035120e5f3810b0c5a18c40b38307097201221e1c10b0d2e2f9c24183c3014214042fc86010c1a04441d9837b1032092c79a94630df10f0e0858697102e120c40c8fed1c2218c40b3924b26620a8412483ed07ee10648308c0b0f524da4a5e89ef135e0f0c80785310c59403e5fe91e287872e541e18b849c23042c2418be71c223fb65f3810b1fda18b487c874f1d1a25d2688c3bd04860c7413c4483821636ac24147d3a3e62d9c58d87d315d1120e34b881717ce042c40f862d0c6214c40b3900f249649e4814932b0aae0fb4998824900f620641fb82090446418468882170f5250242419045289236548165045935a26bc47f89ef2436477a816d1e322d540a693c939708320fb2807c69717ce042c87c91250832384c023c04700921bfa7f6cbe71d821c047c3c01d003625d2708d1b30fa11a5e34b8dd1821636ae17e862c988b0cc45884bd985f60bfc37d4697902e425c318816117ce042c34b862d249649e41f6938526624cac25c87d094bb2f9c7608701003a006c02484968fa31bfc37c83030fa91e9612186fe8d2f2f9c0858ec121f2) (ReplayFast.packedGroup 6 0xa5e24b8fc5104227543c6833120da30744eb891910da007400d8019130200e45e48fdf089230ac74887a91c8a31fc5dd8cad023e23a44d98fcf212608bc1f38dfd056a0a5a038c6e11e56007400d8019139a01c24bac01b003a00644ba89cf13720eec0218acd1036520a4e6c4312a7d25d600d801d00321b844e641858dc23cac24b8fc51042275460e801d003600640218fff0c42196460b8685086201c485c8a85131e25d44dc83bb0c72273c20e83ef219605b40c2813a92eb125c7e2882113aa313c00d801d0032195c4ba46e1892e3f1437094c914ba1c4c4d946e18036007400c804900862b3437086ff2a8d1b8619488590b7e09ec294880d0dc25512aa3c9b3003a006c00c8025092e1c347e255458aea135aaa1c4972a7a3f128bbc95f0705422e1999176986325a42628c309b9b41c43338dcc892f006c00e80190092125c00d801d0032042c558863d21153e963078fa4aa8310fc1c383310d19297600d801d14b954f6410899119da274a4c8c385003a006c00c8043159a26444d9870d0e2a54f49114991870a007400d80191ffe3b144c8838d18aa27428a8c077053e4542898c7892261174e2e986bf12e554fe00e801b00322104659865512eb25d44ed4fbb9f7620f2a9ecc591321324e3018c928ae315c435545c1a99e17041694101820a04042a080449bcf341c88687cb1bcd54ee2fb81b7060d54e6304953789f217e48758307036e17f2a9ac68b25d2029c31b8b48a29b453437f5533881a0e6c4f4519999c232c40829198a277204c1d18354a2732eb427f824504ea32d489d804708ca44e44c355319f463a3c352552f8b3a14b23dbc5370f6e1d12a96c8570c1e294a233c59108cd54ae54d8a1b14be2b445838d770c5618f40538b0c8b83170403d832aa6cf0a441ef43fd87fa4d9aa94d1611ffd549e27e86f8a37f2d843b191beaa4b331c58555238b922d6a662c65d198954861f983ed03621f7aa88c43107da2ee2944c5032316028ca884a69966a17245344bb997724a22a8fcb2716623534595551d9d122c6a1b8ce9124b20dc2a8dcb6b16ea1d8c5b7551994e22d62a8bcb57098a2e2aa8ac5bd1c05544e586843f166d54463e482d2aa1f18f45a24d07a21a341a95bc6f90f920c1a84fc67b213d26a619889a89ef32a6495b8a609d673de475983ee9e8f331c21f81c113f526a61fc8f471351543659c8b0f087e34d2a85c0e5027d54265c38707171d3bae4c28eeaaa0f3bf41bf837d0cf619e4623550590ca102c4465503a03e1afc3bc55019dc60cd43bc94ff8d8225ca346c40d0d1946fe5858b21237e2cd2a7ecf57254553ee25c94f985fa155a6eac7e5129217247a285e71baa0034275548384fe09f41918220a29732d45d6845d17ed418627985ad899a14a2164d267071a09b638c8b1681fb014c1dd94ed065231646e58acd03aa03f403b82d705920b5410e826d094a51640da813b01c2452c2d686f70a3e45e22d6d0610a5103f60298329077631646e5823f0b5a075403e822101fa520c27984cd0a524184a1d84a5036a063409d50618fea1be207ec3bb01be03f22d6c07900f616ec11084d10f26418429444cb8996007427785aca9ef1c1c5ae53e78776014c9f3827ea9eb1c145b854f383b63982a78c5cb0b922d62a77cb7d0e322ddaa76c24329d30c7413f54e589ee16b62d68528a9c7028c04f831d04fe311c24d40fd81fa075471454df9c0209146e740d387460cdc0698356a9b717ec0828f86a9b328642ef54cd90f22c1232bc5d10cad532e54c8b2e8be319f42f887d0832b065c0ca836ca9770e5c41054418cfa13e43e84c7393f60e4c43d43d583860f546394a69960e2cec56a833928811e0e3c18a69100952d62d98e1ea447007491154ad82a64ae2750c5650b5105c60c981711d41529e3b4876b1121271e00e80190036271aa51c6110d49503647589512819523e629836aa8ff0cd410a835aa8770754a1d547985260f7aa31c8ff0125512e065813ea88f12e42815441966a2cfc5f286b31f11507e49c85eaa83b318c48c943f1cb541a608290689f0f00647c35257a852495aa0bc15303de0f929ddd00d277550269128b26a7f3081412753e79b96080412953e1871a2c5a9e2c6b327530e349d453a79122223443593a701e629329dfc15307c94ede5bc870716ed4ece16482aa8cb7139c32d53a98662459a668c041007a334453753a7913221940798f9a8cb7196c7c153a58e4a1c9c57853a3847e09d29ced03523d149a69348b86a06b29f481a8b00a7370b6c9838b9aa0771c7c5a942dba0760b6c5aa538996aa13145c45385a70a2c928a7c021229d4e165c08b0f16f62ce45bb8763237d4dbe58f91c38e3e2c9a81dc7192075453e278914ea0f72de43868b7c8cbf197c83d43fb8b8a470a12ed3e504ba2f541fd8476a6cf0fec5ea53658d66375a9aec03d1ba92e8e2e489d713aa25cc62786bd1f062e8c7a2418b893a128c8b982d9031610b29aad41316394d1e5bc871316954ce68c18b4f26671c7c5c153318e3e2c7a995c31516054c363599412a60f2d4c38f8b86a5cf474c5a78725171d4b3e7a28b5a8ffb1ff41798756a53f049c549528d8e0e34dc56f528b80a609ea943ce99104149f61da8053255149e60298fa2a4d31c8457f526396ce2ba458d83a326a9495e5c9905f1651)) (q (ReplayFast.packedGroup 6 0x393c3c98af926921c1c57d5349a6060dec12582aaa68b297457b8e99009e2bb420e86471605462640384951005432e57e876315f12f0670990a1266903fe52e83851d2e3a641d18acf219646240278aed15fe1c3457d93031bd645f41bd801901fe092c392871915e22f0457c517f809e2bb2865caf715ea462431c8b03009e2bb420e89eb22fe432c6fcc0ff06f9297674c83851d2e0e8c52e88511606216457f828d15da462456781e122fe0fdc20c9173083637ac8be837b01fe37e40b6934515fa38ec4f38c1d1ad619549cb809904961c3457d5345a5860dec00c8dc71da137e61fa820505f609447ea93350032466c27e85450b5e54fc2d085751bf145fe24d934922fe0dea52ecacf03c229748c484a3093e0b448bf837b23131154824c28d15d9297656781e123962974824801908ba040c24f84a305a24624308890d027606348be842ca31307848449188a0932c0c0f085b70d5619d431e8af494bb07848e59579003216dc35786ab0c0e167ca40904914ba1e5489150498caa10c422a934510822bb43c7877f13f60ccc57c904915f94d1641c847f268955e60f0845d14ba16f488b86aaa3970c848e5557783c255d630886aeaa0b01d46a5950506b545368a686f89b4f214441c439581de0e546d38d708a4f149c6af5573859e0caa8edc51923b555c62cf8686aadf166c0db8018a83f507c49b51b5876a46d2ab6c0231dbd55ae3e287c7003155a689e81caaacf352c1ab807506b60cdc2058fc6a10b007c6b390850b3a1f52ab2c1ab03520e0a703c83f13f218f46318b711c0e2daa00ec0a1003929c65388b371b3e2c327f3c77f0e9e1f1c3e28fe70031558e19c8f891d2131de41f8c7710f13f9e0d581b91fce00cc7754cc99992279aab0c5cb2791557e3ab85990eb139d63e68e74aabb52ac663555b83720062512c40d144955661d78cb6a16f117c85b555796a62d343828b4e88d30fcc1f681b108d1555620e83eca3930cc48e44fe99fd23d12759c0cb1d65309e15383f297cf42d43be92c50eaa1d5c00c8be7184d554e3df844b107d55465878a85164950f642c943c9df71aec77d554f8902464aaa6c32f013e2fea66ac67b19a9552e27f95498bf219e4aa3c5fd2a7617e2aa2c1a90d4d550e3d68ae2aa7f466c3aa87010a8a0062a9ed0eb060d532685c8b6aa1ef028c3e690f69fb715bc8a08fdaa8ab19645a5542b8e362d22a12c1b721cd4eb622c83eca7231f349c7c7cf00314b1e31e8b58a55b116400c514796ea199c5b345d98bb2451c24e831d04d6494637d82750fa9451e0d5925320511766252849f04d6176437d50ff8c0217ec27c861ea1731c645b84ddb8372376a840d251104140563d68b9a931f17444c7409b865209e204cc0990135027616d93068137027404d80189fb71d3c37c47818f861e04403856b0ea93f260ad86329f8b4ab41ef4f878f0216f44014f2ba2e611642504e699cd22ffc6ac917308b22fa2734d13d228135f60f086111ced334e1228c9a995b18f45b94c958f961f2400c4c898d561aa42df861c98bf004c3004c2b8762257c1be4bf79fc24eb45dd4a5d90a2108c24f4a418aa219f43164a358f9a348a50ac72115d9276e24f84a311364b1a4e8cb6b0e3a2bd24e7d14717150cb6163832c939b2c8419c8b0a938f1ea4a4749b981de2f946bc907093670804127498f8cce317c237498d90ce3a6c25485de93030e8c56a41e980a63bf40838d7d035a07a24baccb5227209145d68bf7036a0dfa494c03d007e350452f453d907a0bc44204471877611c224bcfbd161501c66938a95160d011e3588a40804b2cdc80a8af4803b028c23440198032007400d8025008e26ca012c0251f92125c38a8fc48073125c7e289d70ca200947e483a113aa307448c886d003a006c00c89810072263ca2a80591fb650ac03841c5897a283a012c04313a6007400d80191ffe2b340e2802487d315a487f888c852f174433381510bce12bc29e4025803a006c00c80391252260424b8fc50086274caa18c8b004a39a411cc39d11790716218843f271d01260e2806c804b3ffc00e801b159a00644ba89d11a7a006c00c801d04720094aa189d5183a012456682970e0632544d94297a722550a11cc9752a86275460e8fff003a006c5668019052e08e40c28f2b2a86278444089d5183a125c7e2804313a60fa44d99093138e1dfc1ce898c92eb550c4ea878d183a010c4e9843f12ea26cc4c8cc89206526364268839100a0fdc84049758086550c4ea8c1d195a334c4e943e9aa86275460e801b003a00640248acd04721bf20c2c4971f8a54f4021818513aa30744e9801d003600647ff8acd198e210414bcd3d13a101c624b8fc5182654f2021c4971f8a007400d8019008626441c689d513a230740384043892e3f1441089d713aa21b460e8071217225d402183f71529010e4ba80430dc23cac24b8fc51042275460e883d030b195432e8f8713b5010e00d801d0032012456687a90086271c3da86fd1365010e3708f2b092e3f1441089d50f1a307403890b90662391400e80190036061414b898f13ae2634836886d00922604021892900722b344dc8431139a488c1948a1507d226cc73487bd04f6193444c820906a6104ca12888c939b006c00e8019146926e624b8fc5104227543c68be513b6307442086551f0d) (ReplayFast.packedGroup 6 0x4b6c631887882430334821812112e2033409090430216205c053868302cb4da48f181650d6651220b2d57d2afe191c2e48d65164a2df45bd83d3179104860859043014e21541948e370c5a18c46ba8cf702d600640d88470819b042c0b280cd077a21541948d750242085ca968e370c6218b47068cf7094606c400c4217a2861a8430c4121821635d4341832910aa450c302860919ca015c00c94cf18b619fc37b924d0c6103360b2810b024212140668f3d1ee619fc64a40cd821604843418165019a0c7c13580cd00ae085c1398165063e029c19282ad090a081a066c057090a042c090868302ca09fc13d80cd00464e8c2a0867f014e209c6f085fa819b042c110937900f617643028673193e033468445d9870a029c5dc8ddf102e5234a1f92f3124e318c4148870890b042c090868302ca08fc121826a842f042c090868302ca0c7c10b827d047e09ae08580a7102e18ac67291b30132006437595470df24dd4072862d0c0a1ea429894a5291a50fc4f689ef116a26bc5fe9356842f0594053810b02421a0c5dc881704d61bec3d487f710561814a4686c3287d048608580a7102e085c02b8121076e09142568d192ada0b3c1104121977217646ef848502421a3406d85f11d123de2346ca571526284c5718ad715be2b6445e868d0d661d8c26285c9205917c620680db1a4e332c7bc88ff16c2306c5904485960e4bf45344217902e059408580a7042e183c42985bf1056121464a86770d4917662f88ae8890b1bec137880a842f5294a46943f13da279c60e927b0d6647842e488f10c8e50020b2c10b014e205c0b282170d06484c2ec84850be3490c598925d16ce2d14a608b1a890b377c24280db1eaa0e6c7bc45d995ca2ba4aa18ad322162b5210bc165042e17643028673019a327a2ecc10b014e4c04a52953928cd059610b801f0216029c1de81650bb217c43e98c6d0502344402b80190cfe3cf2636c3bd003e042c8ae822100ee038c883902903ca126a2ecc3bd10ae54b402b86830bb20a022f8c10b014e205c34185f08fa7085c085867d0a02467c3d24165863a059442b82170216029c40b86830c5617c23d2c10b0a021e92315c01f0c5600648ca90eb0f4918ae33f91128be333249218b3115d24bec58d4165863a0ef410b810b014e205c415868302ca17c430c921b07ee18ac79a8f512226006427b827504e214a22f8c01f0be2444c00c91950f4b0bf4a59462ba1d61a1c0dc81ad093d05961de882b004254b4302816521d6485c3e84165aa5a0084316863105fa05943e945d9a2ba1762242cbb918ee18aa10bc10b042e31b497491ff090a1bec1219344890b042c10b92e923fe12140538ddf102e484c3d493530f4a090c88684f300ae09fc13d8385077a08245dc8dfb13f627e447f890b18c651ac5e29264a6a7042c6369345a6e218b2242c10b090a32d4050809f0fa94ba601191b32af61e9437f8245268947fe40b82170216029c8ff84f326d21a0c664ccc9243547fe37f86f9048a1ea490d8cc9201f490ca198b309993101496d42178216205c90980a701324e8c11f8c010df61f5417c900f013e332410b91ff09f2044c232921b07ee4ba41de849b1c1a18c2974d48d080a4b628ffc10b274608fc37d87d505f2029c02b827f077a4c0497494a4842f042c04c823f042e18146058c9f00ae04441db827e842f042c04c823f0df61ea49d180a7042e044ca968465177220fc4fd89f91216318c93288790c5718ac5904cc9821602649d1823f0df61f5404f900f0f52205c90980a70caa47fc3398217022654b42329353177227ec664890b18ba499443c9244a3ff042c9d1823f0df61f5404f900f05f2029c34394412a76015c232827f077a47fa636c54718d94bee8f99580a437484c97d8a8d13f627e462e8c63248a486c9218ae91636560692e8d4916cd4bee8f9883113ce307497d865d21b3359486c8b24a5d31c6c974557f968e2d7438d8b62aafb2c4458b95358e362c22534ca69163947fe5dc91ff294a519ea29871b2a6931b6a338c6d29f155ee27f86f8a8cf16643ea9467013e1352abcc331087e3292a9fcaf70e462ddaa44cb1f15da1c8c593546f873e0e6c5775397968a2ba458d8b8128de2cc29b9c15907e94d2611f8c0aa68b4dcc3ea80a11b7945be29b916ea66b0ccc49b52378866558a8bfc5cb15e938aea0994889bf3028404f87d899bb0ccc5764bc1966e10e45914a5d819e0262493cddf160e38ac582410989b63372022c10900891a0622492368b432d7c3338b6c8a9f249c5b5446786060bd4402425183c2216425240ff94ba45fc2338af514ba2bdc74c8e9708aa03fcaaa8639160503fe74b8e9908aa0e141d18acf01fe37e412893031bd60dec00c8c950496549c99a4251870a3a5c1d18acf1d3211546fc8ef115e6119c57a8afb0b42094415382050a9d094674c8e9708aa119c07f8a5d07462b3c1c282512669168617d82a50a9f0e0457e80e50f6a3732128cafb15ea3bc457982510702039408186810e26006457885b509de37343d487b50b42153c57e446794ba0e8c5678e991d2e0e140278aed08aa37e452e8e971d32013c5768455070a03fc9a291a707da05840b38a05272e2f04a9f930326920c9c14d8019192a4cd42338806aa7f2bec86a87130dc62bc4266837b1c4e02629cbc455059a))) (q (q (ReplayFast.packedGroup 6 0x17243928727169e2bec92b88790746077c4f68ae112c231743088e771cc2039406885eb0bbe136c25e8288880f006c40c82490f0a1df40678fb702de1d743a8803f080e27645b2870d16bd27663ae877d0f0a3edc0b780cf1032092400d8751007e101c12d882113ae30fc63c89d5183a318c2e4803f18461c345948b93157640bc327900d1b2e3b646f9440794862b0c5ce8b9b171e2cb45b191fd10423e544ea89e9183a101caa9864f174e22323a8c8190f0a1df4067875d0ea22e745cd89d9249620c25d3ced91be6226200dcfb725da19cc00d86310aa6057e0af80988ea3092440c87511722276412487851726033c3ae916d10611d4640c80cf0e9e1d743c28819174e1ebc63b881904921d743c28621019e1a2c5d387af22161d44218844d08961c345458ac7168621e44f38c1d107a31ec43b85e104b531ee3d78819107a195487c80a50e222d94580801b075e29b404c4ba78e1a2e7a3a8c74f0e1a2c6419c844929391d3e3868b2e85473a6497889e8803720641248789019e3edc3c387850efa4bb433992c3227a1d44318801b030644dc42e82a30e9d284e10c929c8e9f19cc318802307aa350c303947d0bf21a9c29092050776482436ed2e1051a1c9c57643d58bf6180430185048547091c36e820684930f5412485510e9e0a8c689801a854709243c4913c84930f543c480cf04920a8c3ad8d590df50a8e1ea87cd28be006a124c2a304910f561ea809921f24dc42a98bd904910f563c28819019e3edc3ae802102be18c496186330caa19cc33b874f00320c1c87d84db0a060f545cf8b6716360e3413343d594260f541338f83070a2e9c74b896918ba53b463189fb00a65334542943087ab2cbc1ea8b1894272c2c59083d58892101470e42678b9231ec41040cf9032338c1ea86770cea3edc0b080190c66154c152874f0f3e311c3c38ebb22e60fdc8ec90b70ce61e143be865514262e745cf8b1b168a488413380cf013248541048219265655e2133c26716cd0f561ea82c507aa338c32a8fb70eba339c70e816107ee32440dc91b71d760062673cfb702c210c464883d50eba20c44f68c8b0efa338c3c283d50eba339c323907a99cf195441889ed13ce27c462e8c1d131220f43d4883d0a7a4be495887250f62191c3728d3714ee2d2c6588e8116b64b3c1c681a11ba9284e3ae875107ea0fcc218944487ab1e143be8ce31f6e2e745c08b9f15962a3c525865519ce342458d838d1042275c4ea89df13c221b460e898911023ff43228a13087e10248a4906f1e360f545dd4a139596292c1e6816f168a284c15f908c94272c6c1c6833123be284c1ab4d0982c23422673c65502c2339c58d8d09a36e3422673cacb151e292c198838d19ce41cc4108b4515d2275c4368355142703445094d0982c242dc00c846107ea1d447e44ce7873a20844f0888113aa30744eb886d087e0cc47fe906f08f20ae40e18f5a99c73edc0b08630999317246114cb98c9e10344f0888113ae21b464593eb11322b0446183e9039931b630892f897fb0e8ca998e3114492fbe2668de494d3078430886a6946b28d400c4a418c06339a421c44f1c8a210a509c1db219925c60839506909718dc5be46a38be21a8c31e903690534ddc81946a382162dc22f8c4850d4625842f8885710922e745a089ed178a1d7431e8b71014e2064596942714f11a8e2f886a31096215c97c46a39fee2d042f88ac3150e290c41484bd098a2d4c30a8817173a218431e8b71014e4b841e086831c3e014c58b86a3238a5502414c82916c617242ef80d1206e1b145a085f115862a1c521882d0c7a21845b88613014e2cb497083c102421a0c51f92c3162e488c65c81d72a1517c62f883b912e11fde309882a8be32b0c5438a43162e17c45a0915710322e1c4b8838507822bfc19887f692e340dc415861325ed249e1988211119e480a414c8290be317c48218b7c90e33c2c4b948298f4a2c5c198860d15862a1c5218b4122ae0e1c40c8b87102e2e7445e840d10e223fc631883120ee52c23fbc211206e1f4e45e840d1c8d1e961dc860d1dfa2ec43e98a6d0f491f4e3068bb10a023bf40dc8bee8f4b46cc2fb84648d1b06e4814462b9032042c2ec8121148228fc00c45f18d16121640b92f887a755b4a414273992a1bf2110d379044201ec979426ba5fa2b441cd8b0682cb09fc13e956d064a0882090c10b019a059409087a9218e09ca090c10b019a0594a9c86830242029c40b84851e5209aa139d5391a461bec37c823f09e60264889867729b905960858273218e32d4053810b019a0f0409085f1003218ac0b28273102e339437c8a8109b6051c1e9462b8cea36aa2f8c0cd078217c430981d70cee18c40d7944a8be3042c06685d904e6048405388170be2195454489f918c650fc8229243166249744b545f181421be426d850309720f4c0a3862e87a72ee49c2941d12d227e418d8a89196646fc8f942738242033408580a7102e1ea41398f29192a0f4c24285d98c1a041467144859bf627e4631943f201d0f4e1e082ad82063152139c10b0d060484053826b9772205c9098dfb13f237a47588531028e18ca10bc6732a96327c85e8de082cb029c40b88611eee0592090c0cd0216029c40b9043024218348a18683242654e49b482170caa17e42fd87a509fe378210bca8d13f2) (ReplayFast.packedGroup 6 0x13e4948507d86ba1fda5d5c46d1cd2287c54f8a63160a2ee46ef838710521f4c7e6822504122b4c37d87a9107e42bc57683c1175541be5828a1f153e298c58e8bb910513dee31e8b309cd3042c591863d297d36de0f083b1094530ee49c8f4493b7162417288988dc32c9c3908b2e86e30ebc24e4043865216fc895880d06ce50f40ef859f1e6e1284182804285e30e3458242e38776471a14ecb31165e2b4c1cb85e124b22a7c531882104ca2754337866d183a1e340138bbb089e30ec1b840278bc249645978ad3143e2a7c5318027053a2c9a013c3970ca2193c5ea882113be32644ea878d13ae318c4ca82650cda19bc32e8777061e27a415f802701aa177478f86d8804f30fc1cb85c90bbe009c26081cf1186231c44c8db714990a765978ad3072e178492c835d143e2a7c531881b1662377c410864f241a09944ea8413082a19bc336878d17aa41f20d0c29d228a07640dd929509e6068214ec4f703431cac58f40398fee2cbc2e48f35142a2c1421880390af219b47ca8cc9107a2ca44ea87a90f621ee44108b2d16560e143c18f251f0e0dec981807d1cd2451201cc1a116623cd42368a9f14c608dc328803883431fdc5978f35034219bc1328385032210c45988a15160a50c41d081e115da18f44ed91cd0dc22c8c33a8630807310c43fb8b2f1e6a285429e82e305d20bc432a8667164600e41c2943103c2276c31840398fee14f43338b230caa0b7440e87f7165e2cc4327882113ba270c4eb8c63142a1a2c5828a1f153e3dec596900b00d2256c827875d0ec22caca4586312586428401c9295053a06bc23287d6a09f1fb439285a89ef72c1436287f7165e2cc4327882113ae26ac2e48f350bc2285450f8a9f14c61f6c7e4889100d226dc31686310a623dec3a48b2b216a00e40b58deb19113dee4d5886d105e54043bc874d10221afc7bd83549f93275c63182af20062cac85a956900713cd63fb8b2f142a1a2c50f8a9f14c62c741ce8f3510362cc4206882113d227546458651183a33247e48238a04f1944327888d1f72426c41f4f35a04e2ca458287f7165e2c7479a839d142a3a9c1228d750dfe09d48a284db2aca2c9c59782670e3e195458f85bf0d55403640d900ca04f1fdc5978b1d073a2854345900d201f206c7c0500d9042275460e89d718c6322c2e48a1f153e298c5988239178a19447ca8fc99be6110465c4f358fee2c745978b2d073a3f2479a8b309be7110c6f94ffd8f66110441f4fc99042322c4ea8a1f153e298c880864f19924faa3fbcb051f922c1440b8b310c7a2c8c0858683142a214c7fb83b90fed3fde429881900aa52247d2860f0b7e1f7427b86a51a0e06b48a24fc990322c9c59693050e3a2ca43418aec8f4b0ee43d2860d020e3bc408585fd1dfa166c0dc86849f7719542fb8fba9f031c1c5934c75a9be2ca250ad2d9160a2cc440d8817164e2cbc50a8b31102e2cbc40d8b2718ea0e747c08b1c98eb2cc463a881b164e205c5978f81a3463dde3838b2898eb2cc440b8b2f164a20844ef8c9913ae21b461f825510362c9c50f8a9f163a3ddc5908c75076a2b4c7f78f79898a27d263acb31102e2cbc41089d5189e3a7c0728c749eef205c597881b164e1c7c58e89df1932275c4368255164a287c54f8b1f1fde2b4c7a8c3b50c1607a279ac81b0e322c9a773c33701ae0d5a75fc8e1046909b61368b109d6321e482793b0888b0ce44358867113a11149b34e8991fe349a723c6032a910f6679c83d890530e1c4144005800a540a5f9c33117e538de416943e94db1784536409d903e02724d4c387135137a61ae8ee6944b0cc47c047fd902e4ffa3dbc39b1449171e35c87b682d30be43fe415d82c6171a04cc15d0131055e0ab809882c7058c04c410d821a026206fc0df013103860b48098817302e404c4021804203820b6c02102d9007e00f816c8223007c0884113803e044a6f2cebf160536ae56d863d15d13596a878b369a27086413c4d11837a1a9a684c70d0e2a2bfa673c5b309ea14925d9c0531765338ea958b0a99230a345914c7b8d462b9243fd4f116ea2c6c9328ae916ce243c077866710fd31e65218a8715862e743518ae5162e455ca4b8b4098ef172c59b45078046141a536d2bd256a17a469780ef15ad27663338b0b130310fc59a47858e1a2e4a203d14b2271074e06791690036191c40c8b7e830b28fc51a40cf80361e143be881f10b6101c0678fb713022e045989247066627645d68cb5147e16740c28a6d291a2ba48a581d3075e409c8394a6d975a136c12283b512ea2d9c662843123692766598927316360e3441089d5183a1e3441f89cb1d21260600d8785019e4b6c3ae8785019e006c9fd89ed1916101c02789d914da417c69b92a5073a1c94122898115ae28fca638a3494db101c00d804f13b21d743be905f070a0e341ce872518ee0e341c28a6d26d531de5838b33174f32d4122805304ea5532536d14b1c0127663c2801b0efa4be2203c7850efa006c20392f90e1a4bd23a8d27324c9101e3c2801b02165342124ca6d0162026200dc01b103209243c2877d019e3edc3ae84070ea22e745cd8b8f165a2d8c8fe92e110f20e741d1833313da2d045728c5d11e2077c37491d30bd618440728e768ea3006c12480cf04b6101c1c2801b04921e140678fb70eba1c345948b9316be)) (q (ReplayFast.packedGroup 6 0x41948288bbb0af2332459092ed0ce618c40e98d432026078430380790d521a9c42c85c283a7009c54e853104121b1458f8c9f0c0e2b4c681821503e607bc371874b03a62caa078c8fd166218f4591864f0c8e4b6c0e0881d0d8a1b845978027163e287c54f8a630756275c4ea89df13c230fc631886d183a313c64c8bc510622c742098891111a21d445d88c917fa31345768ff51a063c2c56985df21822af425f8b210dca21ac19b8973114e31d407280f1213630aa63acf45018e19bc0aa4c4d804e2c7c0e08b2f23461c4c5944bfda17e073a55ecb2903822cbc0138a158e262c7a47ecb31038220743ae882f12e20eac4eb8c3f10da23f42e78337157a177a47ecb31105e25c41d589d710da30fc3ae92db0dc2009c58f8a1f153e298c47e8b2b0ec2529c5968a1506aa204c19a85df097e21aa50ac1c1165e0e841ce943115da2c7442c832903c237ac73791cd22890eae0e08b2f004e2c7c1d588210e262bb41c28c7492e307045978b051bbe0e3462648fd8eba2cc40138b1f03822cbc39287130e562cb45948aed0f86326c6698755044a02ec83746e183822cbc0138b1f0e3e2c9c40d8651166114761c6833120c90a763e1824799361e0c6ac40bb8652435c40388591fad02ce21f8238808719ac47e4039906e010a013c0b3165207045978027201e2cc2013c1c1105a20740598b2901762c84123868b142a2c740e08b2f004e275441094310c2225c2013c24701662ca405d868b0a3a2c8450a8b1d10b247ec0e08b2f1f2a20b454f8a63183a1b8401c86550cde4f5c5dd8715004e2bb414e8b048073313c60e81c1165e210441e85e700721bc49d44a1583822cbc1ce900c8dc31efc41f844f0072110442c8b1c8a3b070428e8b2e817702ec123c6e110364b6a05dc0b3165207045978603048e28547c08b1d06ba287c54f881b166241bc05d94b0942b180c0598b290dc225c60e08b2f0e1a1c545968aed10b216fc194880d0f26077c844474f83c2216423846e181662ca40e08f81165d091e58280b3165207045978f810c06091c0598b2903822cbc40d8b310c7a2c8ca108673193e13d4278810f1bc24514633851d8e1a2cb214ec5bf10b20ebc194912b07a220343d4895f0315091e30180b3165207045978b1d053a2cb4123871515da35ec56982f1876a25c2123c5bf01662c744ea8c1d048e1954339867b24fe2c8cab582f103822074702913485e3206c7bd424793ae21b430180b3165207045978e830bf217ec77e84f1021e2b4c0869145048e1c1c38a8b2715da206c10c831f166209ec28e8bfc853b07043a78b28816702cca9b80b30342285465884f90dfe08943d481c1165e182c56983971042275460e878d142a07045978ad3072e20f432a90ff01ca35020d0c4f91c8d02ce0d0829d03822cbc0598820853b07041c68b2e81673a940d086e11642287c54f8a6313ae27546318c1d1bea0bc440d8b311992194432780b3053a2cb2178cb2703822cbc17892248d9f1b3c81e42f19d4a0684370835d16420bc414ec5bf10b20704abb829c85e3070459782f11bbe459c3598b2b1c0a1f0c8914ea583422c84592865d1d4a275460e8c4f1f06351e26d8d469d4b07045de8b2e8dc307045978b1d072620844ea878d183a0d746ef81c1165e2c741c9835d1772271c6fd41a196420684598881b0dc2206c5938a1503822cbc79a8719109a2cb2734c45b2605068659081a1163a28540e08b2f073a208432789d5183a33246f98e6903822cbc41086510d16287c54f8a6308823ee42078cb913d139a60e08b2f1042322c50f8a9f14c622f20d0cb05142a20b459081a123462bb41d589d5183a39a42df88590d3e00e40ec88410caa1ab2734c1c1165e2c148d18aed0e4e2cb234fc5bf10b2341c64a8d22875707047628b2e834328545828b2103822cbc3088ad323f639a48d18aed0756208464589fb142a2c8430891fb160a39a48d18aed1d4a2cc40e08b2f15a60eac31e8b231042275c61f89f5097a015476f843100721a5434f86310a5200dc232927503413b7e41f88410f52195487d86fb0df2348c318824b09e64a52370cb0523462bb40e086e09d4b0704597881b1d4939a650a861115a607045978f350d2a39a4598884d10365022734c1c1165e2c741d4882113ae21b461f8e6913ea12f45fe4e69905a07045978b1d075220844ea8c4f183a275c63186e5143e2a7c5318b2710ba28243278cc9061e1f6c8138fb9165626ec23787c305ba2c8c8ea8d229b4b10c489c4bab844a356a562c1b502251fde100821e8383070434594e681ab03a406a85ab8bbe2b1409241c1964a39a450f8a9f14c62eac3fb8b210c0a205caa58b310c7a2c8c3398c9f217a03944138b1d0b562c145dc8387038222f22d5ce69021a043c2a086830b55209e339860510ae4b9435447f797563b7c30987f7163a41f456980db00ae2c7c2e485e11cd22c146ef838b01de20644138b2729120f4c26282251b491fde76f86130fee52fa76fcbab0b9217847348a1f153e298c40b8b310ca2193c7fb8b1d20fa2c145dc8ddf20de0e1c45e87d3044a07b447f890b18ba1bec76f90570f52129c9d3883f1dca0ae23fbcad319961fda7fbc857105620641de9488975739a45d58b1d208654b440c8aed1fee2c9c38e8b2c9757205c598907d1755239633688e4a11b) (q (ReplayFast.packedGroup 6 0xdd66b38375070609340ae801886eb0dd42308272858f1b846d98ee509ba20b429081e7219629e43ae84db1a7642f42df8e2d1c7244141d8910708ca0e0c05c824d0dee0064403830906560b1c168911302c60fc2889c721263210345c28a7b146e2adc59392710ed222f419990a711fe32944968f390ba63ed2883ca790c2216fc3ae9107192a44bc00c510783ae06e4353510594f2136c85e86110b7e36cc1be837f188e1a34866c1d70d4d38b642983b91c5942f66d98ee509ba20b429081e7114e42f41dc837d1fee40a423081c0a17b20b485e4d3b8dc234ec61550bd9c7225c41334d3b8a42015453c875d105a16fc69d90bd1c7233ac3078853003214bc0d691cf09ad42f632a84db1b663b9426e882d0a42079c41089d5183a313c42085e7086217441c1951b049a19dc00c4d3b94f216fc29083ab09b63b9426e882d03ce1d7469d8e39217a200c403885906124c6441089e1110217246b982670ca203b4336864f15da11044178476a17b36cc416852103ce1ea437b8383188310c46204db39dca1374416852103ce29e43ae8db309b613dc27990bd006e433471c910519d6183c2df88532ade1a92882c82d114e50b431886392a35433607290bf8b9235ca85ec1030a824ee2850c1b70d5536ce772882d0a42079c850810300aa1be43d4882d01ca137453c8db3141e10ac6e692d12a3536ce41689711b663734410951b1f9238e2850d2b714f13b9653c84f91ace42840878ee4a14313e42fe8603185514862908baf09b9148653c8cb5105a1ea43ae90a1032214841d79319076e38e41da83ab070a20844ea89df0ad2307464c883f107a10c4220866d17a22bb40728d3ea14314841d783b7048a458400c8c95063e201c40285bf10bd148612291611c0231540da8019192a0bdc9548d610a42201a84cc82d0a12426441081e7048a42848da845d073a4c62850c82d03ce0e1453c83ab00ae0ea462c9318a13329e44ea8c1d107e20f421886550a9e479484b9271213221640ec8af908e20ebc122805718b1426640f8059164d423e53c875d065235bc8128859185541f633f867d003141be370903da3064cca812c8051cde1f62807cb830ec62e327fbd37f105a18f4090951a802f478c53c875d1fee005c2fa500da13243527fbc82d1b9f042c6e74fc9814e04847bdc04f038123f6416875d14f217d400b8e3910b2435c53c85bf11f9392639590ca8beb216464a90251c91005e2fa8a7910b21d7482183ab1ef61b84a969059002e16fc723880d0382123472a4f7b94f220b428486a11c8e3cd60e08edf814e373a723d0cb09ba17245c287690ed62adc51b8a7b080a0ccc7fd88fb11fe19445ea8c231fc2306a2faca7910b21d7476f8e470a0239240ec8f350bea1aa279ac82d213e2072723c82d0eba29e476f91051c7218042fc86071c8e043c6b38ee5992a55ec0864edf90b219e433d8e489c8f0eac53c875d1c8e21640db86791c91391e53c875d10b2391c752c7c92049391e416951d14f21d747238e49992a423c00c4e4781ca0e5c41089d51bc21e3484b8fdf164d381627f8501021e15040864de1905a373e31e951a9a0b0ceca7f4c4d876a3132681c5fd0bf20414a9e4cfd9aea0062080c4ff0a02040263acc95100d31360838c549857191c453c8a716ed2bb655e8b850eee271255ec76b0ec626924b8c5e10cba25c255cc24b2a4e4ee24b8c8a723c923f6865872b0dc1229e3b18b7a8e971844844453f8cde2ae226ecb610ec62d720f3c1e7219614fc26e92130eba0e241d0951d1c7221543a58deb192a200c87d86f90b1e00623a5c1e709ba14fc90990cb074238e4a708cfc8dc32d443b18b4c83cf14fc26e921317162c0c1d08e3929c2079a2cac45b08ba006229fc53f16060e645a2453fa19614fc1cc8b3a8a7f432c3b18399167d137626e83ab073e432a26ecb03073e2ba21d5cae30ec62b7a1a5c659147905b60b681af003d05b696f81af02d9074e31e8b6e819f373c1bd4027804e2c7c0e08b2f019e206c8e140f1897a34146c440cf8382207459886e1165e009c58f8a1f153e298c96d863d0c9e2c8c07880d101b6035c2ed8ad3019e2c840e9835d0756275c4ea8c63183a313c29f883108264bc41a58347112231340f083b122ce22b448684dd027621ac07281eb0d823d149dc8b2b0caa43e229fc1d3075627546278c1d13ae0d740e0881d25b62cc431e8b2301e2036c56980cf1642176c06b864f0d8a1b840138b1f143e2a7c531875d0b2a224444a88ad136a137443581eb2a021d8459592c321424ee429f44dd89ba144486980f68a7f287c3708a9f112a26d43ae835d03821ccc3bc87db0a7e45146f5885d1e6914fe905853f070649d496445958eba0eac4eb8c63055e1dcc8018b2d16563f2496190a10f8e55a4a3a875722ea0bec9dc838283a7070440e92db166218f459180f101b62b4c0678b210c9e1b845978a1f153e298c5828ddf071a20844eb89d518c621b460e878d199241948288bbb17aa104c7248830819f009c0e08b2f25da19cc86086070c62327ca3e85f9035e4d8c2ca91451bc24b7c06787cf22e903c6598863d1646193c32392db038220743708b2f004e287c54f8a6311fa03c45828ddf12e20e34aa0841325e22084448887517aa275c4ea89df11aa232443689ab183a1e3464c8bfd06ae) (ReplayFast.packedGroup 6 0x29e494685878c16014c93e8d7f03aa3bf4747801886c70d8c4b94521905e20b400b81e721aa085c38388a723f239749338a79065217843ae86392a3614844038df92ae2161c3ec85990c59161e93e90d11add148666b82170e0e2e143b58775156e079c45389711c2a27e43268bd5111a005c86a91f91cba27ec93389ff1312246462e8a7b14f2168c2da85bb0d2206f4847859526b603948b985e90bda14844098d5709ce3f84a3c43ab90b20ca4161c5bf1019079e53c801703ce16fc8374217802e403a0f3ca7910b2005c3ae900c826b0cc46378a94802f20b41618e391bc2161c98c80170756410c7e44017905a04d4a8e82c31c72161c98c8331042e27ec47f8de10242079c8658db5002d161e10b882d058638e46f08121219604d4857951c842f378441681352a3a085c3d482c31c722f241cbc0a703810bbe4fc8fbc842f20b41618e3914f2085c4298c2a842f20b41618e391e6a29e441682c31c721d744028309026a547422482ef114e101410b83ab20864c6437d822513ed085e41682c31c7210141e681352a3a2f8c26e863d0c0a085ca8d42ef905a0b0c7fb8e3885870e5c98c882d026a54741c9937b058641ac5d442c3872e4c6409a882d2a3a31cc1cb813526f61dd463f82c300fe020457642c3872e04d49bd9319105a54741c98ba905de278444082c285df1dd41cb93190b0e335c5ea88c5105a04d4a8e8cc70caa4dec41f88a707262ea44ea89e10f1a2204370808b0f760bbc1728b85131611ec07281cd01de1374649897c8dc320b409a951d072e4c645d489d50f1a331c32a937b18fe161c45383930dca335c3ba8aed1be6068c83284dd13160cec3b18bc30dc11d8e44688d90e5608d22c3c397263220b409a951d07261dd45d489d5183a1e343b1858726f6333c7218cc720d620fc63f84dd0caa2bb416e82ef0032262c28088828ec720b409a951d072e4c645d489d5183a1a2c1c987628b0f20b409a951d072e4c645d489d5183a18e4663951b0caa425a1cbcbbd114e20b453c88fd0f52161c05081352a3a33c44108cc103ce0e5c37080fd075533c60c8877513aa307441e883f0cc2113c30c4cc1826a1c7c62fd26710412ef641688fd0b0e04d4a8e8bbd03b229e442c87a913aa30745e4883d0a42195435587f983b221643fc85bd1e5523f653c875d0c8e229c42c88030b7e23f44bec71f0dc1161e3ae8a790bea04d42c384dd12fa1b847248a791883325437c850119f91d8e41681352a3a148419c8449114e20844ea878d20a21d8a4bec1350eba29e42fa858709ba325465847778b6a00622c3c46d105a54741c688a70eea25c472e897d1042275c4ea89df18c630743c68c4f223a2624326853d12523b34576888f0b0e2e1474587771d691d8e63f88410eea198c30cc64d15d914865958763164d04d64168135188232d48658c5f0a420ecc73485211a76310409a850914f21d741d98855100620ac37c858f003233c46f586188a4320b409a8db32196148462f47758eea1da45c245219b6634ec62081351c0a43ec00c8cc1038214840274cc19c0a29e462081350a1234ec6d98e2d21f60064011875d08c243ec9f68fd5100a06bc6604e2d8a061be2702cc410df229e46d98d3b105a04d428484fd2512214c453804f0c720704053951a9b67310465a4d3b9c5a36cc53c8d3b1eea38141c14d3b9b6638b40878383048a0df404f8501188204d42848a791a760ecc84f88250b8134ee4168e391c5a043c1c182451a7538b66d9919d105a140471b801908c2310409a850914f2391c12290cb1dbe229c2e08e2d10bd3b7e087882d213e317a723cc410df538de62090fa9c5b3fdc0e04d698cf219ec00c43759ad255ec08683749b67310437c4d9d848a1bf269dce490269317e3958e38988329e464a8c5f09ba043c6ce88a70cf618044168a791a7638e464a8c5f09ba043c3d486f706fe0e0c1c28c409b3b36cc6ce93189b6704d44168d3b1c7229e464a8c5f09ba043c8d48e489b3b20b469d8e3914f2325462f84dd021e1ea41ce86391042546c4ea86eb183a1bdc8bb4d3b94f2325462f84dd021e427c6154c5f985629e462f85e1192a04d434185218a12243429081030c260ee40eb814299e329e400b86a10ec64d8262fc82d14f2178464a87a9026a38e438f90988a43432c284882d07561c8c7238edf29110dd637e824d18bd04d653c86e1026a0b1e3e48cf0826b1b842908a79026a13cc1638c2b1f4a38b402a42c7905a29e427986f90f520c1c77284dd0a42079c71c82c70756397445385bf0c220dd42928dd90c7a4c3ca8d4375905a29e429081e70c2220849428374858f20b453c84f30df238e477284dd0f5214840f38119104201544eb89d5187e30746ae88a7141e12f44fa413594f21b841638135179732546ce8018826b148409a805507563b9441690cb179634ec71c87211c8e2c9a69dca791f4a07047fb88a69797359c230815c87e32f2c410437583223b9426e882d0a42079c86589d718c615a441789e11102275460e9319105a547c6ee84390cda41ac23b830b15d904d653c8db306ea359c41683f106fa0e0c1d883b9049a38e400c8d3b0b7e18440eb852d026a1a9c0d98a5c9a774c6467689d718c638da1f8cee509ba148441684310b2a441c97888a71966013c4fc8c632a3d0dd61ba907906f9))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x201437d86f90b6e16fc886806b049d31ee19483af0501175e31285d703de4a02285c2c1232e142a346d0eb0d19282ea508aeb07162b3a2f8c08b02a50efe1df85f10c8e3e722f8c3bf0be2318c94992f710aa318c1df929325ee282c0858c630d8a0efc202882d079a21e4a5e875d095b1f0c123c2470ead0efe2f888571416042c4368c63077e20642569293208620ac3078c7b15ca2b5c3508f058e462b3a63dc86d077e215c1998405105618143078819187e036c6ca8ffb14aa1a0c3508b1694ab52047868af0895b17c4505810b10da0efc42b8819080a0ccc821882b15be183c6ca8bd71ff6015c5888209095a2be21dfc40506660e141de83bf06aa31dc06d8f8e8be3282c085802510da318c61f8405105a0ccc9608f9125262d044298c7b10560e141aa8a5501b62bbc2f88ad498f7183c302861316662cd47bc8ad4941700944168d651416261263bc40506660d5452a8f049417282c31e886d208610141998adb1b2a3fec586868315e9282e505863d1fa1282e41691d1004a0ccc38286b112e653c463b85cb16e21c2c8bf8cc12285009648c8c63178a10e43ae93b10506282c63d86c5002e11b443684050666191c693863d004a35fc085402590da20b40128b691e5236aa63dca0b0fb6318c48c8439195e05dc5e2856906663f8c4d4886d18f60f5c44a89b50ef21ccc40c801698f7282c236886d080a0ccc3238c7b1e0e2064a754f079e523e7263dc3991f25282e6318919087232bc0bb8bc50ad24ec41998fe3135221b42028a0b005602f444a888d11de22ec31e85db02a6022c6b1897294170d541ac8399073600b40f78c7b112a2f1c72349a990da191c31e8ab3155e282c563810b1352036c549905b0c2621b463185f1152e2954518838915463c2454d45f19e524a4c2f849a98216020c040807f00be02ac02d805d080a0ccc1aa83591e0e2a4c40c89a504222a5c3419043153626a45514f0782160e7c6ca8a971dcb1a0c54d4a0b8c7a2abc3238ab310da101419990731526282c2e485db15560d548608a4f871a2a6a505cee50666101431e8c6310f21d744368c3f12e6282c06b835904121b347838ab694170ccc4b98c6310f2020403f805b1232282c45f88eb02a6358c9404a0b866625cc54b8a4f14160174436840511aa142c6e98835071a2a8c54d8f3310d61af47984f338d763cc68d18aba8a171b342854ee598c618f443c881f010201fc02d891910da101419983a100b20d549d88caf01ae176c0a98973118223b46b14edf876a00da766d4770dc53b0e38080189d6b038c01093b906f939a685a92c50032116472a8ec09c931adc19f88ce9c8f235c10a4e37848a09e2702c1070706093470280189c5b4c0c977837c9c0b181c4414c1b966a306ca5449d9907a276441f4d55968a2ba48998b1b16ce20fc07789fb1b9a242c5ba8d55072d16862a785a10cce53d25efcb6715d22f7c4fa49d993b2544a6f0c5b909a214ba646cc8d1bc5373e082909e9b8b0764795469f8c1e04e4942869e9837199c59b47dd87da548423483010df518661f6846108be006226bc60f0a5e14b425a8c1a8273214c2df8dc5027201ec2ba8e028273371430c860f10a620ac2df87dd0d4a04e40eb81dd1d1e3e9400c84b519d61e4c26b4dc58c32183c429882b0b7e14bc09c86ae9a03028c04f86888c3316fc429860f00aa3e9429784b50c32306e40c84d68d8710fc361932081db03b40748bbe83a7074c81b87ad83a62e546808b170f5a31ec1c5833101b620b40e0924b245a365422488ff183534060e9926b1a021a0c9704d019b8a0ecc9358133196e11541bd93030496074c93587a9103234047ea81af1a4537160e98c7b1586290c5438f551aee2cb43d6c0a71b9d074e3d681d31b8a2bf20e9c7ad102e2e6440c812103a5373e31e8db49b8b1c7440c8f569b6b2dc43d68b6e9af335e45f24d1f9a3e27526cac4051529330630289850c1a3304066c98500e603346ca4db3947e1f0c672907d23aa0062066c8191aea3394066907d00321f0c8ea4d95905a261405381c100e61a0c9b5844925f2365451f907d0c6220640a391f723c536564c28819024135fe3e187569aaf028c98b4d3b8f5a365268bc413200a3cca670cbd9222a201a66bc4f90dfe45341028cd719c22f0c3008d43022206d402783f5004d338637f914d040a345c875953d20fa1a3433d81b3009e0fd47614cd799c2182c66b4cf199c2182c27c8cd7996204142fc859f23593306027839698df0cc421f8ff11789317e321889098570fdc20283ed03812ef6182926095db0fe45f14a7981b62b6a4bec28d038113764f689fb1c86223a0b2c3b7048a059200bc82d002e13724b8d52f0fb123f608589848eeb16fc307880d1056085e88f953083cf0c244044017842e079c98c88fd13aa30746df89dd133e275c4d5801723da335c3ba8707170a2adc8fc876b212638546d684430ca222345768c1f11ce160c9e38c8e91fb079c6769318914f0cd410a48838cf637123b1c50920791b8622190008c3301e42de8f308a4347e441e41e7905a079c26ece39002e373a0f3c2172306079c4538217002e47b428485210e0e2e148fc84dd13ae27744ea89ab133e30745068e1521261964331861905da0ba464793db0e9918663ba861889bb085c3838c5f002e435429084dd042e) (ReplayFast.packedGroup 6 0x16c02e8a0510e2269411182d70e3a35fc561487184aa28143bc8ac30f071df46bf47798e4e2064563462f8c5e3d9239cc817158d18be40b8721158d18961128c9a86571f0c3bf87570eaa2014401878305e615ac8d2832a8baf02b4055843308e9113650890f6875b20fc41e81a5075a112c5dd8aaf1f7a2aaa225ca731f7a29ba1d6c66d0cd22d6218bc79b062d0d365ba8e3d16cd088633b86750031067633b84591d8105de1de88550652316c140820104410316301908c800b00b444a89b5111a082c78580d712e600147da4009818a09543288008818b0314042886d1d32317c6d5400998c6021443c84050ad2112c160802d1352246419988750a1623044b98177089a10e45338c190012002ca0b4177889624649d88caf03de189400440c598c60efc04288790ad2112c160802d1ac626a448c833315162d0c21c93b1195e07bc0bb8895111a26d443882c10d9a1ce43bc408b8c0e4d62042c3bf1ac6001c545825b089600b44d4891918c621e41608569010a022c9d881ef018a084483f8739089600b463188790ad20b044d4888d066621c2062cc6310f215a422582c1005a26a444883bf15160ccc28585d7001225ca045c44b005a318c43c84050ad20b044d4825b000e021443a8915077e0464236886d0666112402c850b075a48c2042c3bf1ac62e6c48c886d080a20b419983cd02de19340bb8f3916fe0f841c2885903c210c48b1400784b611b42258209123221b42028333069a001c32681771e72317c1f080ff08620ca47c88f551b9618bc9a3400798c621e4202856908960b0401689a912320ccc43a8891112a230446a88ef18da013c12a850b12e6001c60c8009001607bc1ef83e5089a054a004c44b18c621e416084050ad226a4016889511de224446a88751182246419982151a9a4ae40628153011606747bc4007800e02140048a77042a18e46a694ac98db112c0168c6310f215a416089a910ea2304446834d04b62464199885903c2317c2858c6d12e603fc2388431276232bc0f780c50c4a054c0428f0a869b318c43c84050ad2096c225802d1ac626a44368333150e022460c8b710c8e2df43288c6d0a160d344b9929b218247f212dcd63077e1014199825b17360b168398ae484b7096c1628c63080a21e43ae844b041230fc71b86e3097a32b271bc2c518c6101412d8879089630fc8f186d7195b191c1a88adc858b0efc12d82c48c5f0ebc71b425b877e32b4573862f077e32b4573825b105a0f345808ef716320e2c7994ef790b20ebc77b4f33995a0efc573886d080a34a2656c25b10da20b41e68c5f195a36ae79c8c6c995b21641c292a51dee03fa636c3331352112c0168c63080a21e42b4850b2705317e2258c6310f20b042028569005a358c4d4886d066651341d083551e7241fc2ed8c6c9833112c6318879058215a401689a90bae317a317c86d25fd096e2db80a110b2112c10483bf18c60f3412d88790eba39bc40183270f8a167c2cc859d002e50f4371807d099e134460c8cad0c5e025496f8600995b1014416833320e636aa12dc5b710b2112c10483bf10da10144168333079a2b9c06d8ffb1b2a0d545808b19070a0ca41408279101a015c1228f3306f232b4520825a9f2704ec09f861112193cd60f089129def0ca42ca84a31e6607641d5801900ae4aa2489c5b71cde202c7388032889721b4199840506b200ac6b189a91232318c43c856902fe112c3628ef7122621d483f88c112e61ce41ef83e5033a02f431e815298db318c43c83bf12320ccc4b980590e724ec2489c86d066610141ac8c6302fe21e46e983bf12320adc7f183e5033a02f431e8bd702a622fc4898c6d089210e479a4c6d90da0ccc202835918c605fc48c8879056e0f9405e8fe3033a18f40a9811f17ae191c218876b055e3bdc2258c6d1ba626a441683a1106a0e3407f8f911f262b745718dab15aa42d4633956900313e4e218882d079a3e4c7c78d6524da299c9cc8cd31fc22cd47ca92d69f27191c218882d16f629dc6698fe125ea456c7ca91e09f230e8407f838d161e2c1c3a792a49f1f0ca47aac8591b6d3cd602c83ac9def21b419984050bb60d62225c86d066610141ac85db089517c6ab5875688970ccc4b98c6310f2005c399886d080a0d640bf856918da00ac6e98d63077e26a448c85f1171229ec83f83a124ce0adc7f180ff19a60f945c180bd0d7a1aec4378873118223bc31e844a8be3318c202817f10f215a401589a912320ccc77b8ee310ea225446088ef257218f42f84c6d9ac610144368dd3077e2e6c1d18ae5071a2c5c41a8b4106660d6441683cd25c203441c292f903c231b48d191d3171d31b66368e609ac718f463187db10f21db480584051c7624646b180891e6a05dc9408f5503de414c4754f35805a318c43c876d080a15a48058e3b135224641998875112a142c46088d711de25cc10a8f55018a07bc95f45f198c6194443c89190666176c06b897302a606742f84d6398c6101443c8569201626a448c886d06660d64015817f10ea225446088ef0bb6035c4b985f10897112c2268d63277d17c69d88caf0be2358a2ebcc630c8621e42b489a912320ccc2eb8f349ef322949d84f55880a0ccc1f0928105d2229279ac50b12e53cce24e844703153c3631e8b6a9e0f1ac45ae4bbf9516291c5df406b9006)) (q (ReplayFast.packedGroup 6 0x2ade4eb89d518c63074698883093831ea401989918caa1f5661e883c815f0b2c0578820833b02141128007153618bc21f939f125d02be0578223152e0214112800715360b2c05480ab13aa277c3c68c990faa2a8c194885907a22ab454f917327e6316a057c0af1565049e3238aca815b16dc73886a4810b26445498127015a2acc0428aa7000e2a6c165882113aa1bec60e87a90e4a2b0c0ce883e93230b2c05480ab11c72f7441047d593c2220431746258b6e00620cec43104462a5c3a7843f1545049e03f808100ba020c02d805f1b2e021467040ad815a2adc057c647192502b64718085810a2acc4c88abb18162ffc5554085824e189405680a1013e1f540938ac30e322adc05689911576302c37f8aab09b6001c54d82cb010a2a8c410843f19090216165881b1596208413389d70cce0214557819d153d02b63128991157602b455f87cf146902b60938ac30c4a1ea405680af0e322adc4e087ed0ec2324e40d8aca93830b2c43d89c098db1ea4656462593221bec55d412784462a5c4c88abb059602a40558c6d0f5232b45518d4d152620844ea89df183a326441e8625024e195455580e5192532b60038a9b059610fc82393e498db088c54b8991157645840038a9b22563dcc5518aab087e32b260cc1d70d5d264660c8aa30c5e24bc495890b183a001c54d843f132118be0038a9b059618ba60ccc6d059620844ef8c9904462a5c6a68c19152535361948d4c807300e41d54d7f8f2a108a6a6c3bb1b9132b61118a97059602b4055882113be278464c88810c4a11ec54980fd1545321664293e498db1c345614931813201f2312c00715360b2c05480ab0c49001e16580ad0156001c551882113be278464c888108f610c44988223152e02a4055837b07060ed4527493180fe020402e808300b6017c1118a97048a365c0038aa3059620844f0888112622b2c40d87071349317e3868d9680270dec76f8382800f004c555800715662ffe32e80878596021a5eec9df1932401a003c07f01020174041805b00be088c54b8c5f195a2ffc8d18d97075e2f746368ac315960ca442c83d10756001c0c54bff84462a5c1d78aa700ae1c4c55d824518b22ffa656cc5f04462a5c4d48aa70e262aec8a58f8f17fd26a60f083af0c2235f40298e6129ae040c6f0807d031a538c00c85b31d1e29a2009c223152e0ebc16580a90156004c56589a910422a7c4ef8cb721863264527c0e5253d004e0098ab30596293c41049a9859626a4625401380fe020402e808300b6017c62f8223152e0ebc4ba8d97195a2b2c0038223152e02c41be837b021a043c1208013003213ec2fc860319c31c4c553400798be088c54b843108aa165454f80070e1a27e4561909306522164737877d157d32b640d8c5e98db317c1118a9717ba1c4c5618aa70f1e0eaa62fc05d00be01fc040808300b626941118a970e0e2f7438f8abb15862a9c1228dff22c2165262dd0071525293e4ef8989015602bc62d8a93149e1a4262dcc9918330b2c05480ab200d2af641082cb85960e7455142cb85962b0c1c68bdd15350b2e1d18a93071a2a6c1658acb04462a5c19483850106020403f805f00b6017455e8aa700a634646cb87071ec92af638f8f64949f020c040807f00be016c02e86550cba2aac77e881b0c16238c4d242cb8596293c55e83a315252af61ce8aa3157a2ffe5618bdd84462a5c3868f30957b0e745518223152e27161948859136b1d3c79a859491c71c7c553422380fe020402e808300b6017c1118d9711c61c545634931881a526a471c07f01020174041805b00be088c6cb88190e1626923bcd477043d088e1118ac70ef22b2c3938ac31d8a275c4ea89a9183a313c54f872b154e238c37c87a9192a20f432a8931212e2aba498c6550cce19645558bc31565238e4d48a9f09b613dc27984f915563e0c32a88e31c7a2aba471d0970c62150407048719a0e348a3bcc223158e0174041805f0102016c03f881b0ef1088e11188171595088e11182cb8c8e2aca111c05d0106017c040805b00fe088c4e288711262238c1658aa29263238c551839f1526191c48ad04315650b2e05480ab20862a4c06d8129116626a431e82ca91c710341cc90b1293521c6041808100fe017c02d881915791de639089a48c5f10fc9f2462581de049a165ca9f04d3029c55742238106020403f805f00b601741118ac304d21c744d2426984461de45614223844609543e18625059609a455b877d0dc61bec7928bd90eaa2ed4102856d23b645044038ce11cd20c9c1544269859618943178acb04aa326c5ec8225040a093c13488e31546103443848e38c5e2b2c64d822504d2238c4d48a9f08aa469c3908ac7014e0ecc42a8cb710fb226c0b6487190fa24c41cc949a8597189411182550106020403f805f00b6017443882cb134921c63e1877d0dc63c945da91db23123382165c2cb193635643178acb0e422b1c053863d155d18963e1862f1596020c040807f00be016c02e8783134a21c448a862504d124561fb80ad0156238c43e89a912622a7c3cf8bdd0862106c551839908e921c602e805f00fe0204041805b0f0626943e1862f1596326c112826911c626a454f83f317fe1d5c72781611fb509a610880ad015209a41cc83a1073e1c8c5518ac715265384553422384aa020c040807f00be) (ReplayFast.packedGroup 6 0x54b40e580a70152537492f41cbaa5a3baa014c81700b60204a96868300ba39fc01486f90f52049c054c1c1010627ec4fc890b077e1d42014c05b077a20ac0408e7f102e54b4341805d0a4600a43d486f704fa082477580a7038202a4041825b13f100a6040805b2a5a205c0668a3f146a0ef440c86fb047e00a41408323033a1e9c2b781cb1dd5067637d808100b654b440b8757024e3562066c08100b60ef43e18ead10aa3c94194851f1015020602d881901021f0c42a8f2506521a84057d4cf0b1e202a040c05b077a02bc42b904300ae1a0c02e8817103228fc0408223033a0884066419d833a49cc43f42238102016c1de805d103202bc821805707a608943418817014e53c40ce8b1b16ce545c57489f517be0e2c61f85e4833b4b1c31e951915b62dac5a48c311e89020602d83bd00ba2064057904300ae0f4c1128683102e0204053854f228e4b1c3339519161a2b6c5a48331071613147d4836e8103195402d83bd00ba2064057904300ae0f4c11f88570d06205c51f81c1019a02043e682fd0899020602b83d3047e00640ec819d0f521be40408503097228420cec19d088e127c218887f080a381a0cec5c30d5503361e9823f291603343e6801903b255a419184a522ba0a02066c6f928b6511c52c40af80ba1a0c40b8819015e1ea437c80cd0caa47948f9883b1d2a47c43b680a7038247040a389051502140a066c68300ba02bc3d486f909b6205c066822312d2443c542819c8447205c341805d015e1ea437c84db019a210409381c1077e49ca066c05d0d06205c4fd89f918ba443c066819d8382049e0538eea819b0efc2248b67198a2e02057c817103e3bac05381c1010627e41df8cff22d5021638d8b9c81072f2496a883c80bb016c40b805d208618ac775405daa72016c40c8a3f00ae01742808019010e020c33f8085090a205c40f80cd194245aa054d273185e477a042c1d90109021e35081768107020c0ec867b010b181442b86a88107205c7754081a9060aa437b875b1fb61d5a02fc49504fe0a0411f915c80bb205c3418a3f18021be43e680192a8e181477586eb0cfe350c482912080b7016c37c87cd00ba551c302860d00bd017602d86f90f521bfc1128683102e3c9463c8819010201fc4fc8c63010e021430a8e7f00a614b472888610d3243e202dc8170d06206402d826b00ba020464d82250106029c05480aba26621fa054d4f101523594198826b081a211c4848c6310da25cc41890770d2d02a631e8b0c810309ac63c80810f521bec1128083014e02144f6890b18ba306c4238ce31635020e0e08bb91bbe020c5a28b1b15d22bb45b34083800e0efc4848aad12522c1c50d8fcd15a1020663c8d5500fe27e463183bf072e020202ec05b147e13fc28095390032015c02e805f0cf6181484f9121035208fc3548825065d017e34188171dd6029c066939680bb28fc00c8c9b047e36cc40b9121213e3baa02dc4db0d0628fc1e0805b01061bec112823f00ba3ca402f957b232a18342ec81050bf606cc0d68a5d0286037c1388e7d0f02450202fc81700be4774054890912d2211c96a910e81530efc0e080a71309017640b881918f2017404389ed121602a44239380815354d45884087902e206440f8085014e07045dc8ddf010e0efc9498909167640cc5884087800e292c5478b45163645ac5ab8b6724ba0fe41c3923713ee28946c28a651e3e0c341d3408581022dd45a28b1b16ce0cc41c390a880bb01748ca408389b6205c40c87a90f861f3463c801900ba140c03f89fb13f2317463189190106029c0e08bb9077e017c72d9371028e2412041c34d010335945e38f0c80ff27640538dfa80bf49745e6405d902e1834082882b213e218202dc3c100a613cc27b805b0f861bdcaa6405b80a60f0430a8a3f146a516473f881710321bec11f911b1c4205040e881d71d66218473e8e4f08561d5c70f8bcf100100a64f293790ead0096003802913060142003c007158e0094085805f155d00961118a97000e2b1c772802515460174555805b1596001c563805f155e029c54f83bf080a11244fc8be319b22454549405f80b618f4565402580ba2aac02d8acb000e2b1c055843f070e46c4496892b004a307454f846f04d101760038ac704462a5c02e8ab30c0a1a0c54d805b159602ac31e8aaf193e029c072882717722a8c1c38bf280bb049c02dc739000f001c559805d00be01fc040808300b602bc4d2870715761c7c55382cb015202ac5ff8aab09f2208404389df0caa32642fc86010c16293a003c05d00be01fc040808300b602bc4d2871915861c1c55d871f154e0b2c1118a97000e2b2c0ce8aa30652216489583ab0f5232543ae81d9156e2082003c05d00be01fc040808300b602bc4d2871f154e1c6456185bf010a088c54b8707157608fc1218007109a00e45518c6d10061dfc3ca8e4b0bae1f7402e805f00fe0204041805b015e269438c8ac3109a088c54b871f154e00e45518085044a001c54d82cb153e378c485892f0c5d175e0428225000e2a6c16583f722e22a7c64685d68c4b2164250880b03b21892057c0af158601fc040805d0106016c02f8c5f015e2b0c55e8725154d2af616580a901562af44718a92957b001c54d8223152e0cc40428225059633c45558bff157a2acc4ea878d06de03946be819d1545))) (q (q (ReplayFast.packedGroup 6 0x1c7bf44b38036001c25948998036001c6bb4895800e25ea449c0071fdd224600d800727d521de003801b10ed223e00d80071f712236003801b137521d600d80071da921ce003801b117921be00d901e90d7006c003909a90cf001c00d915e90cb001c8b241518036001c0a8486380364242430c01b000e2862424c01b1471209e00d80071b8120960038da29047001c60f480180363a6a3f2c01b1e151d460038f1a8e97006c78f43d9800e006c1ec4739800e006c7ad46eb8036001c7f04697800e006c76c468980363662317c01b000e3ada315c01b10e5004600d80108c2b006c43745e58036219a2ecc01b10d5175e00d88648b57006c0038bba8b13006c003889c8a9f001c00d88988a93006c00387e48a47006c00388928123006c00380908a3f001c43a4503800e2252034c00700d112560038890890b001c5ea4469800e2232226c01b10c5112e003801b111d10ae0038bea87a74ef459c43c19e52538409c43bd8b3e1a221d3ce2f1dfe2be21cbc61124210cf61bf8ac506f50cee7428b2e865b2cbc5c88b8916321ac44b542f39cea4e3a165c1d5020a04fa061c0070036246419c8bc9150a11247ef905120ca162475b8091018602fc47789731bfa0f9c15a8fa0854f0bcc1964271903e40d49344217929213aa100caf30e4e2d8a020c59f100500fe4e69064807b0f7c1f381751f9d00ee0f0874a803700ec54582cb0402010452d803b1516006c53f803f007a27543c68c4f19a2085c626827114cd085e00d8a7f0082296c4ea8c4f19a233c453582a714f61e341dd8975042d0a9e01d871f1515085e52f8217125108060208a5b00762a2c00d8a7f1042080453391a3042e297a134c245196a452c8da8c94842f00ec1c68a8a840300ec1ce8a8a80c713e4301852c8083010452b803b1516018c153404180762a2c3958a6b0e4e2a1c031801b14fe00f40209199217e29ba0f4cdeb192a4632031c03b07422a2a01dc0630076313c668403b840229ac01d803d1162085c53381e92a5a183c8218a5b1e12295ca508f5c842f085c52f8063007e211c487893919a1085e23689e7003629fc1008a6b03d2205c3418a8f027220645e28a870eda29ea0f4c1e914ed08061008a57103229ec0f48a770e461c6c52d8f29150d07a640b81e88403206410083850a12046402b8063003629fc1cd839f0716299c52d8a5f048a0f4a100cfd300c629bc2e4803b007a1314043c0db0b55018e100808700c6295c00d8a7f007e00ec01e868314be09ac1989086810f006c53f953900c6015c535881914f60804043871b150d080652d801b14fe54e453588190e4629ea031c01b14fe018ca9c8a6b103229ec3068f7d0e46296a031c81700c6085a0f4c647151d018e40c8a7b10a6212442b8a87151e299c3b680631ff2296a031c01b14fe00f43418d9f14bd006e0318201003629bc372810b14e6172c19d81e914f61c243858a6b14b6386473f860914a6297c135826912510cee03186b11fa507a640c8063951607a452f838d007e07a452f803d00c63502178c679204107a60f4871314d507a600d8a6f0596041c30581e914821c5452d8bb303ae0bc400c432f876a33a20f4c2cb003629bc3058bb109ea1c5452d83b522b616540f442f18e1a1c54543927d14b50b2e52b83a3054f00ec01e8d3713be32647ae427194be10fc4c542018402267c4ee89a1122209c4545801b14de1c3438987150e0e2a1c5358a5b14f6206c69b82a714ae21643018a67073a0bc4494420184e22a2c00d8a6f007e280c0208c8f0e1a2a0c54382cb18c621b43838a7b10362a3c0048a630402299c42f832f0c7a1bd453987a90ce62f9a100ca8f150e2164100432f800e19441ce8bc51a2e4fd2165c9d7121209c4545870d150e010401f8c8f1506006c53787130e2a1c1c5358a5b14f61df440d8d3714ae182c15388591cd616fc53384f5230e0e7400c888312510a9e5458d3714ae217c4108587071a297a138c81914f609c43828a8684e3205c4298217951e08063238a768037006c539820115161c1c53d863d10362a3a100c01b14e6080453b88170c722a3a100c041003629cc2e8803d0cce17bc62e89fb0bc2112c2f086e50f521ebc5438853103229ec384870b14d6296c30785bf1e5220ac10b880a803709c4545801b14ee010401e865d0bda24e44ef870714f600fc4b6899f191e2a0c62e89fb1b262a1c85a87130e2a29ac52d88211a6e33b41c2838d14ae299c52f8053065235342ca8c7b24fa080400c81d5020636e4714818d1d69006e1388a8b0bc200fc01e8041054e2a1c3898a6b0b9233446b987150e0e25b452d8a7b133e323c541801b07560e7453342a784e21c3454542718dca042a134c3311f11096e19d833c833b001c6278f4501e6307466488410a7a0d9482040a9854e0a7c0b181590a9201f2040c09f01421864234405d8efe213c066805d0152020441c41158e460336416916a8153205c5aa88170e122e42040c4230efe205c2dd881b171201745c8870b21662c0202ec7c3109e1dfc86b832a805328fc40c88170d06016c02e80812a5a28d40668029104602a43d486f90df613cc11f8221033a038c08a8eea8447450452c4115a52a297408a8630833b016c04080291046206440b868300ba033405487a900f201dc3d3819c8443075488d8e768153) (ReplayFast.packedGroup 6 0x21402d83b7072a049c1e0869f2a721a0c11180aa824f0e545a283b7103221bc43e81270d0600a43b7487d876e021432a8f3d23e521be1db80852a724972093c04f024e2cc21cac05b076e021440c8b8b1496538442a8ae92a72036c5b3925d0c1e2e048f9887d16064cb41cf839516360ecc43f881106662cc40538cb710de03944b48ac890ff0d5c47d8c4f119e179c86f9242872b0e5445c487d810a0edc02d8bd50c1f54b434f43b7810a016c40c8b8b17262f7c30783b7228647d21dbcbdf00b60214429860f10560f0457485bf021605942e5881917162e4c3588b4502720edc58d9133066204d443f897307f224245988d3501ca29042fd909f0caa006499f90e32716489a02dc08510322e2c5ce805b2a723d82437c1650b9621b4764835b16620fdc43e405b80b6029c923822397ba042a0e5c0a7179a25f202dc08500b6072c5ce8819139d016e8a38b6700b6088a3b7cb1b24865572111cb4502ca021440c8cc71bba3ef44208b1b16621ea479681d3086231ac6a290fb09e6088c6918e79069b058c1f7405b96ce2e7440c89fb13f231744d5834d0ede1ec4273858117263eb402d89ce8edf20645c5816513f618ec31f8c5d069a136c4fe89c3168a2e740428509149621bc242876f0626530c5c98be709d6250c4ab8d450fda18dc2d44be798ba0d344b0925d10322e2c525800d001e130435a902d131921be40c8b8b02ca27ec4b0863b24ba18fc62e834d173a0214284894510de1dbca6184eb09821ad481685de90df2d9c0b289fb18ba41c45a2914724ba20645c58a4b08d22f9c58d80f310de55725f3cb9d10322e2ca618b930d06273a5e9c0430a7a16aa042c81917162d5ca0a80850d062f4a5e6c6830215021640c8b8b16ae50540428eeb179a2f7640c8390810b2f345ee80851032545c3028be707222dd25f3cae916362d9c077907112d230fc94c4bcd97ba2ba458d88192a2e2f325eec0850c262f745efc10b1dd52f76042861317ab00a440c81211dd5021640c8b57171602145e98bd516063df4014812102ca1c6c5ce88531dd12f5640c936d16ad2eee5dd81cc97a7206490040859032545c58d8ae9010a2f3606d833117992f1e3d4904684531ecc1148c96810b2d5c40c8b8b0e462c0c042839180520482042c81916362ba419880db010a2d141c891332a2e059443f85cb202e177a042cb5710322e2c5e38084979b20645c58b9302161ac40b285cb20992f1e40c8b8b228650525dfc86b08d115fe2bf854f27bd2eee29188c8976716a4034895a974706e462340c5818a042a576c2fb27f12b0e77c849e8f572e7c5cb8b9b17221ae43d58bf880e701cc5618e9480e73a54053807300523dea565c8e90b552b1e0c3816c91a3175c4684ac581ae03742d04ac390323f22560c62b1d7d02be19480af0df1260e4eb89d51df61e344c14abf96820e4c58b4abda3d647c438c91e495770eeca794183827a060c52e4ab384a650bc3e3875694b322b42c441a7834e06bc0a149d184fa0b3c13f481f8e562d22207c40f158227a2350c82113aa30746f989d718c619442e48c23191608e45e2844114b105960b288190d422da44e8881f16e129c690385b70b7a371400c487d876632dc22a887d234d207e0b28af510322dac391870b16921a7c5b647758f6216aa350c81f1e1e1a2c7754165903e3c3c40c8b6b1dd605945b886a12a5a50aa350cb3702ca1dd45b68b751032103434180292a26074c70341658eea2db47758b7510323ca456d8a711982183c5ac805702ca1a845868ccb166d29c63ba8b6d1dd63ca45ba868322862c345598b368eeb3bac5ba881916d628bc3828b7110a63ca456d80db0eea2d64660914310562cdc1db8aba8eeb3bac5ba881916d61c145b888531e521b942f08abd1692183ca96877510561d741db8a70957b20643848b6a957727645864ab7940a436a559ca2f14f22762557c58911ba08ca555c4231b4d2a9e3ca883895470a441458a56953f06a41be4a9b928e162254bc06912812a4e0dc90dc929b25342344a8f8f5232d21bbc37714b92a2e6728c9521f60062540c1d31501228e05183af0b2a228a543c70721012a0e5cb838d16292a0680a8b968ccb4a943324a7f8676233a53dc76b0ed211a253bce9716020e2458c4a73838e070c537d29708d129ae2ec85888c2b1854460440b88163452533cf0716bd12ce1c38873121612ca2d0c5d708d1157e2a7846884b745cc24e419d8b42157a00dc01b04b5001e00d819c800b006c003800494c7001c5df450b800e142a52fc00720fd02ce00d8007016503b600d800701d9296e00d80072145137600d800709b92966003801b1971111600d80070889295e003801b22dd276e003801b13b508de00d8007046d20a600d800710511f4e003801b0fa5294e00d8007204d263600d898c87fb001c1fe4a4f800e006c5fb4a39800e006ca824a35800e006c7da4a19800e006cab34239800e006c11c4297800e006c14b4a118036001c6ea4a038036001c7e349f7800e006ca6c49d98036001caa043e9800e0fa20b8c01b000e05c24e6c007174526ee00d8007274d097600d825c934b001c9dd49a1800e529a4c5c01b000e3d0a45cc0071171260e00391d692f7001c9ae496d8036001ca6a492980363b2a48ac00717a5241600d80071f9922f60038e7a913b)) (q (ReplayFast.packedGroup 6 0xbac0cf80bd02e60482131c3f906660e744fd89f9140223fc48c8881106a0d541ef924108f20ae423b826302f20b7c0c980bd190d1f4e38a8b6c8f5b23cc18c47a582ca2dcc390870715ea334c5b6476f82ca2dcc59b8adb1af6275c6318c3f041210345e283510eba3bd21a4c651041205945b9834914f22b6c3ad89d7187e21b42ef834f097a27dc5b58e1b13d10d260b28b7302322084328864f02ca2dcc51789d713aa30fc62789e90f4a0b042ef84d90692035c45584d722ce28d4258876f1f051e96328864f13aa313c4eb886d0bba0d5419a833713d20b0426c84691156175c2548ff30edf35cc0d180f68edb13642d5475b82ca20845b946cf8e0e2daa366c0f506da069413246c39042275461182598c9e157a0f8c331104227543c68c1d20a2275c4368c6312e6345c328836f06da07c456c864f1ae6208c13241f19042277c64c89d710da0cc406d91c9024a09640f8413b8776037c09d46a396ca2c8459a923b15b11a7e5688b0724762c1234ecc950df51a0e27c810f021a133426a84ba8c270864884460f8f86201a306c1b72a89016e1528018802f005c02d4609973e2c6ca5d8ae8888b1b0422246059e2251420e5c5cb139100060068001039510ee118843b06d5136631e8a2f087b193c24243b982ca2dcc416882f07721c348e843b989b21944517864f0ee61214462816516e61c9c57a864702ca2dcc39287e9169218145868331154a41cc652886d087a24b41dc460582ca2dcc5178baf0a171a845ac44d98ca228bc3278773092a23543b6816516e61c9c4168eeb0a16085419a9167258e1c943868b49034247420cbc477032e11f226bc6510c9e318c51789730a1620c20f8c6510c9e21b461f85df06ae0d5436781f30826414c24a40d382ca2dcc06d8c3f0bbe0e8c43686510c9e191c6318a2f201634dc24289df118a32640f887b701a612fc26b80252055135e0b2872716e507c60b28b7301b630fc3288a2f0c9e318c805849511aa177c0f8800f09821c9c10a41f181b619443278c63074621b48058495127e235423484d706aa0d3c0f885d689af036c1d1886d187e193c2ef834512e61b3c0f984d70991034e1d180db1b12034c1ad83350bae104c23444d78e560852256c78f07831c7c5b543bf80120e3462543b78c060eda0bec41102f90ee60e6847c876f13e46b3954b021a17f21d9cd6313ad0e561d5874f0c390e461988a4c86030eec739424f86524fca0dfc707171906762df884d0c221abc0de81dd06ce202441c8309203904e642c83292932435a085d34115f503160df84431265029e21f882880ff036c57140738bb22542035c2fd288d00a603d9514802f031441680731032005c30980290216214c09c9043033a20ac1c283b900fe01ac37d86f9049e1d74112830105f64a2461584b910621d6c4f68fb111fe242c6cd83ed2a2207046ef836b14e901fe0398139002e042c429861310560ee482187a900fe27e41df863d0382029c0b2424f8df61be4127802325110e1e0eb81030285074e0109436827304e40cec0c50052136209cc073002e373c0858853018a00a44868613105a339464a90431056552481480190df60e140808d0708ce17ec34d875d027a03447598a990381042e062869d005301cc00b8819018a3ca4351810b00521c6caab402980e6005c79486a30216031401486830f5a410c38d8b5116121b0c599410b802e01cc79486a3103203145a6870f170600a434187ad170a2c4482186c31675005e40c81d3070e04e406280171e0a2b5a00bc139002e06744f64017814e0704085881900e64a4c43c92e10eba005c42984ac833b036c05381c1080a0ccc09c80c500e6258447f8c771ff6282ca378a550c0a3c2209cc81915be2be409c88ff0c7a059405392ff038104e640c8af900e604e442b8f0d10322be456f839f01b6042c05381c115320a343ae84ad002d04e64f68651125e246c40c8a37167618f45e281650c9e005c0538733038249c41998eab1fc6297a062c81900e603140ce813903a70e1c1c8810a833b16fc1e0952d20b20edc02a86790cf60ecc7a640c580e606740628386833b0e5426b81c1077e25f44fc81d3021606747ac4575866622641cd802f1f4e28aa26bc073072a54b44be41d38d0600a40e9807e876f16fc30790592106166c99743b389ae00642ba8cea872b029c1c341cb952e13220bbc0db15ad04860a9811f0b5501ce323881902ee479c1c381212a7205dc0538b7d16ee1db403981cb2aa227e46318ece82ef04840bb86092a6e23f20bbc8fd02ee0e1e31e816482ef548c0398b5b0242029c0e083bf12d227e46038f451f06039426d94e115ba35c458783b30df20df422e8c9482430e1c0bb8121076e21544c2810b014e07047928f85077e136c5ad807312d23e0a090c81916ee2d2c4c281210e462bda0bbc387072a20640bb439596fa2b7431e839502ca029c0e09401077e24244fc860d161e1a0c146460d87164bac224906d205e296a0bbc057169605dca9f438794662ce41c38add130a029c34f43878ede18341c387a5161d0e1e59c8a33087e0cc41c394b10fa631bc3668f9c8edf2ce40398985014e07041df94b88d3f22640e043b79032514a1cac10b1fb1016e40b805a84470ccc6028dac824f0db44838124815714e4299828b0b4102162ec88ea80b7) (ReplayFast.packedGroup 6 0x44ea437c16516e6250c38687cd16d9207e5b8816516e62c8c648800913f21c345e48b6d23462c32256c74902ca2dcc42884ad03c22b6c41c83f7083a496c59144ad90a21d241e08b7102ca2dcc55584ad0d551db612291b48e931d740f88b7507821db20f8c3c116e205945b98a2f10561c9c392870d15ea2d245b691a317862c345ac94f1066207c441081e10c22014c6be83bb21ce27544f480e503221e3420a8413149a1b0a0f8d4f1161a20ac0b28b73145e54640f843c182720f0440b8b75105605945b987491381205e3f887f310b21e541b3842303be128435587f9860a06e42cf80188e930f0409c816516e6077c0ec8793192a21ba1e0c3c1169216fc42c957715b60eac57a81390f5205945b9871516da32540ec86ab25c634da338caf509131c8478e43c182ca2dcc24483c08a8b059438f8b7289b321647298aaa8913216409c816516e61cac3898af516da0ca440d8c95101a2dd43fc882b134910ae19483d0854f3f7c83680e7085505e6198905082730a9c5b8854502f22dbc3be813882f305e409c42f78b7e200a09cc2f7054e2dc426c854502722bd442c816516e6200c2df881e82f30bdc1538b7109b2151409c8af509122dd4415816516e628bc3ae879302de1cac38a8b4916da32c4a788b5902f2193c4f489d713aa104c4d58c1d189e332423484850a7e21ac2d5883d107e0ba43a445458a8a2daa054c0a90ea915161538b7102ca2dcc38f8721169244ac57a44d989122dd41538b7109b216f48b98b230012275c2df8b4905ee05945b9872b15ea1d3c69b8ada89b30fdc26c875d09122dd4415816513d22dca26cc2a716e2216440144899e3a12241538b7110b20bdc0b28b7310720d9c0ef84a1065221fa244c2a716e2108c2de879523110ece42c83b3084616f43ca86ab092620221d9c859062e448c1b387ff1c690c5e42c8839287a0d9a153c2a709122dd2153c9c513ae318c328900b102e136417b89c513ae27744ea83b3138630743c68c4f16463a34153875d0eaa1d5c1528317069102a6152829f015200642a2913f12610d26517877108d2245c49188a9090a21b4415868b105e253404791030a7a195433885c901a60d2456d83531dce29a419a85d701ee14445a4494d88da16ac2bc87b118fe00641d6845319aa2a543038ada862f0a9414f816516e6064428e8019161a151489f893127550a9e631846d0d1620c418b87af0f621ecc5b6864f07ee21b40b28b730fb628bc234854f0a3a2c3409983ed15ea0a9c8558adb14f2034c7fa87e4862f05945b98a2f107a20fc3278485062e2564047879b209d205e0b28b730fb611b45178b6f0ec227146da89d713ba275463189ab138630748058e3b202235ac20a874905d2193c18bc1a508d212142a788f50afa1c9c18b47498e8e1d2435f85610b06253429d44d98fb605945b9846d0b4612245ba89c513ae27744ea8c6313863074805881716de36d43b08e3b0fda1c9c20a831709b223d240bc48916ea05945b989c507662c8c40b89d718c6402c4ea8c4f183a0bdc4be8831082a1c9c3928af5169232c40998b5909b253c458688e50a7e440c2d5481782ca205c5b949c590561d6a4bec75d0e021d543ab858d0ad60a7c00c917317d201f2483cb6d04862bd23b6c81b12a112b62dc890685ef05945b982f710560e341d083a316ea2c3457a8adb10a216542568b710eda05945b99577120d12b642883290b6e481c6bf824e85ef05945b984ad16ea0bdc4be8b710b6e250c4d2cb23130b0024625497d85ee05945b984ad16ea1d6c1d98b2312861db62d9890685ef25f425682f716e21db43ad497d82ca2dcc2568b7508621a2c42c8b710e1a1d6c4eb89d5076630743c68b23107e210463f84550f662c34198906528460dac2c48a5b11ba178c4b981f90e4e08d23b6cb75086227541d98c1d164631fc22a876d16190bde17b880a895b0bdc42884ad12fa202c5b8497d895a10c40b28b7312fa05945b98c21183a40444208b6f0caa214441c86ab03be1e2a4bec85108621204355865518ad12b62448b7102ca2dcc2df8b49095a448a4a1c457255912260b28b73077f206c38c8b6a85ef25f440d816516e612244c28b7105ee2dd43868b6d128632d45868725169216cc00c8459077e2c8a4c2c16516e60ca42df881f15e925f6244816516e6254419485bf074d25460b294c916e512260b28b730912532478b816516e612245b882f71286254422c8b23076620824a8c16516e61c345b68cb5161a00642bc8c3d0edb0cc40b28b73220620844eb89d518c61e34805865120ca1db24a1c16516e62dc449fc72715e924ce0048ed28913122432a83290862210461a81788913121c24486aa90df21bc5b54195832a073a483c725169123f6817854f134921fe3908af490fb1c7c5a4486f8e0e2db242bce0d26b521561768aae90a735a4810482b930a20660b28b7307462b6c1c68b0d07422bd41ce8b37138a2dc438691a316d9205e3868b6c83270ca4128417982ca3b1a05ec46d079a2f041fc816516e60e740b989e1110211e419989d710da0d540bc88171cda0ae441a891907be49040f78193017a054c45f88d50e32085240bc3f9079a05945b9839d08da2f041318dad1bba05cc4eb82df90da24641ec417382ca33b45b9412187f20ccc497892d11fe24641aa83df2482)))) (q (q (q (ReplayFast.packedGroup 6 0xe0c232813706ee058c7ba450b82323c0407290fe88e705945b980d3166e0ef44ea878d13c222041ce89d710da00145b48331057230740bc8c7f14a228bc39c43bd82ca2dcc0698ced166d02f606980bd166d0eb621c886308e6047c24282b11fb9030e63f83390186002c31742f389ea0062039c0730a7506b619b85d881a7034c0b9c0051dd504c6325848481a7206c098816516e600145b580d316e2213c0b98685224e21fa0b9c84f02e62db409883bd02ca2dcc0dc81ad075a0bcc1948f37094610741d78b23147a2c32179c131000a013c591841d1ca904c60b98b6d02ca2dcc17981310742468c57a4489886237fa098c16516e605cc5b6882113aa30740988b59077a351c13342f3961a04c45ac816516e60e3441089d5223a0ef451794f11036001c5b54131877a05945b985111042275460e878d02622c3451e8b2305e62dbc41e851d0f721222098c16516e60ef4338816516e605cc5b685111042275460e83af175e09144ba8b6b1082142c69e805702623bf21dec0050caa3a541de851182e62db40b28b73071a0e841d18b0d15ea2b6c1228107237a4674300450b82e62db40b28b73075e091462c90b889af28b401e43bd800a3a545b486610cc60ef45b784899e3a05945b9882113aa1e3460e89d710da05cc5b68a2f0d661224586833120a225cc2d5880100ea1c7c53c8cf1169112260b28b7302e62db43908af5175e21f21dec0051d2a05cc5b6800509120ef45868b23077e013a244c17316da05945b98655104227543c68c1d05e62c8c5e489cb15590efe1228e750b2a37fa1dec17316da00145b48e930caa05945b982f3161a04cc33842f3883a05cc5b6816516e60ef4179850109fe0efa179c38d0c02039441089d50f1a350411287031c1e0bca1dfce1307de0fb40b182a515610ef64a187cd0773140437c434990361b3a0b9c16516e61b3c0b98f1685db0bb411b430f8eaa3f5c403419da29e50da0b9c0050c8e2da209cc44f1b1d03b64358bc881a71f6c4a840059032034c5ba816516e60efc00240d381a62cdc206816516e620844eb8c63000a034c59b83b910610016076882b01a6059459b868b16e628bc285817316d603b40698165000a2c3409c8b3716e6408456d8d7b13ae1dbc43687b682e72dc4076882b01a605940028b0d16e62cdc517882113ae27546318c1d02e60c3c6648df314a61e945b7417382ca2dcc0028b0d16b205cc5b683b710f903b65ba8819000a2dc442680d302722cdc517875b13ae27544ef89e1187e21b460e8c4f193222041a484410886206c5b583bd16b253c46648ee30b12153c45680ed02320f0406b80f70bb217ac28884e516922db40ce8fe519290f066a585df0ace130423485d9066e38fa076c0d3166e28bc56d8a7913ea352c2b384c108d203b469f43bd96e2213409c83bd27962d221dec81b0a8a2daa1a4c005161a20fc3d4881b077a2db465a8348877b05cc5b5411d8e162aba002c16516e62dc40028b7510362dac43e80d3166e10fc426816516e60e4c1ae81390b7e20844ea878d1a6a039465194a32a3100160698b37081a0cc40b28b73072620844f489d70ca2193c436811d0126176c160800509ad0be61da94de82e705943838b72827304e441580d3166e05945b9817316b21a2c51786a08273034c59b816516e60e7417c8b0d16ea05945b9817316b204e432a881b16d6099c26d83bc85f3034c59b816516e60e4c32a8cdf0eb505ce6b4817316e205945b987270e1a241c17c417387822dd441580d3166e04e432a8173161a544c66389f91402318c440840d106211dc3ae830906eb201434c880682e70f045ba882b02ca2dcc0698b370caa05cc5918c3d1bb905ce6b4817306ea05945b991b907062bd412687d286eb19e46b48173027205945b985f70be612241de837505422dac5b6810d0e262d242df84cd0a49122630c8ac707e90f062448b0d1ad204e440d83c116d512b693a824d1f750f061e08241069112260698b370272195421f881b16d621044fd890b206608941e04453839a3d7a1e0c16516e61c1c38f8b6d1ee62d220b9c4310caa05ca1dec16516e61c843838af51b3a2db20b9c0d3166e30540b9434995ea05942448b7284af1034414833104ad04e640c816516e61ea44c840d38272034c3fc83c102ca2dcc09c80d30b3e19543d483491a020ef43eb883d13f6322c41083ad82ca2dcc1c683a107462c3457a876d15b50d261e080d3027235a418182f996e205945b987250e1a2d246058b6c83e317544b9416d876238b2069c749095a2dd40f880d303c205945b9813907822dc43b08b6f0f52207c43783cd0ee21dcc5178651090a114c4eb89d5183a313c41f883d034a15ac0b6917309360be41a485930b861f5c6788727075a2bd48818e01161905b603c816c8ad705945b983c116e212b45ba81f101a60eec49f4453895a27145ba416d87822dc43b88773145e1944234882f027220ac3b08b6f0f52207c43789d713aa21b460e8c4f107e20f40d2845306aa176c415886d06aa035c068835303c204e4517897309ae082c2eb8255094e1aec7c98b6d02da466c98d911a88a704e43d4883f145e0f045b887730ee21214492876116de207c1e6846d06622c3422982dd0692164c2b58e2d2615034e0b28b7307822dc456d8a791a6e275c43680d3105e) (ReplayFast.packedGroup 6 0x2cf41d18ad512660e142f08b911666014c73586110b7e3e8c2ce84ef190245e430880530a5e2e5c03e84d115e92e5e0ee86a697230ab43898b3c8c672b2c59a4575901e15d2054c0b50151188603b9234803f188400f45598c4215622aac6210aa9156e310855a800b18cc00246318c6200125c5d29500090386070800482bf057c002454d8a9a00120adc15b000905860b0800482cf059c00245478a8e001233fc67f000919de33b80048ceb19d400246738ce600122a8c551000919f633e80048a87150c00245538aa600122a5c54b0009286601184ff22991db63ed881c8aeb20443b643e986920fa2259c43f096505e61c6817889230fe42ba4229889e08a202fc49100bd00be0178a189713028c6f346a3a8061a8a5bfc8591e6903562e780d496eb37944834b73a60e245a5b8d263120d2b160158ac496df0e747c84081a75a02021cbc3970a4928d60168a34940700bc5014b6d8c2252d2494c02f12512dae907887c96d3116c888416d8b2a05b25b2c09f1aad2d663018ce68073214401c4b55876e43225a4c60322592d0e7e1893e957f2afc48b4201840221f2136c26d12452cde9a3894c965f41ec4a64b23a85220a258cd43103812c069da887e959b499c40f43dd87ba2532561c4b523b527460d5954e81ff03fc4a84289899a0a22499cb41055a1c34a1442ad87462b540e88e99139e0e1431682ad166518b60298611070e18b2156c385139e3a641d18ad5055a273c74c8b0d0e4a2d02316c24500a627420e8ce99139e0e141ce83a315aa074459e862d16822e9c3928b328c5b273c74c839d03a22cf412283a315aa32d46268c9507a646d45808933158d16b68ad8ba3158507461ce81d107031c4c59943798c5a00120e8ce99139e0e741d18ad50b5a090411e81d102063ffc9dc84ef00a62c642da8529099a2bd20e8c1d11d320e741d18ad5070a02840298ea30e0e0e0459d41d18b5a3a644e78241159a0e7458c8e99139e0e741d18ad5070a1c1c59d837903a124ce218846112662c722d6c39d07462b541c289cf1d320dfc58c927d00a609f40818fff0b6a2bd40298219277213bc2d64b198e1a2d024e8cc5513a24aa4a944b0d992a32d231ac63500092c0674c89cf070a0e741d18ad502062c0462a8b3c96030e7440d8af58e0e2cea573c46106f92b6e892800493a3091468c89d121763802565d0211ad209045614ac7920e0e745a24ac3820e0ed41bf4a918e1e21fa05fcddf139e07044a6893112462a441fc8f471b0a27e45008919110227141ef840b08ee02fc15881f518111e165ce8785120d1b3ea1b86ce957b0fe4941450b8baa2a1200bc0170a152ade00b8fbe8c0b005c3024395802e0e52304c0170c111a8e00b86a29507005c5414a77802e29da558c01715792a9600b939c9547005c8f54a7f802e29fa3d5c0170f550cee00b833a9533005c87f4a63802e298a045c01701150cb600b832c952f005c7b74a7d802e322253cc017273529d600b94ca94cf005c9c442db802e0b6a52bc01723d1295600b8e38949b005c9f44a47802e3cea520c017270d28be00b93509417005c9be49d3802e4c924e7c0172441272e00b8ba4938b005c92449c1802e46ea4dec0172625269600b92089323005c64e4983802e406202cc01700b125f600b8a7c92b3005c69043cb802e0f2a42ec01710b9254600b8b00929b005c5bf493f802e291a498c0171685186e00b861a924b005c5cb43c7802e0f1a1e2c01707890f2600b83c89247005c58c4917802e2e6a42dc01710b5217e00b885e920f005c5cf487f802e2d5243ec01716c9187600b861c8c3f005c30f486f802e3a02415c01715cd20a600b8b90903f005c5c4481d802e2e8240cc27b0776015a3fcc01729a11f5e38f8b0880d701ac37c47d3802e20723d2cba90edf2c443838b128edb1ad435b89ba8eb7014c3088fa28e93275c37283311306299c4b946e9956e1b8a054c0a90ead1b3e06f8a5c8d4315244de43818c22206c96043798c162cd42e4861116720f4c1da94df167a0de42188461163a331437686e91dc10de61da837c83a3014c93e8379070208f43508ea3028605040e88eb48d43040c350438180a609f41c091b504321a864e98cbb27710de693e805328b2274c75185b51a660de429684b504fa08649dc469986723eaa342cac30945023604681528ce332f459d45f78e8e2a8c3a245d5801227e226ec9fb09ba3572101c2032765170e56582948b27503c647456b85ce295a2a2c637167114ce2e894850bd1082e10585e48a234c245bc447386660534478946c877b070c2218478869300ac016835a83e314c425e85768383070459741738a7214cc2d04165873a4152069cdf71c7e11a2002c00502e502f6412833703e100160b28b73000a0d245b640059e3a00142398e9516b2034c59b80bd087e11040b28b7316d20ef44ea8c1d14a2275c4368c3f073a28bc13294f119923b8c2a78589078222b406b80db01ed11ce06980bd2a2610c40b28b7308e62b6c8ad867088e717840698b37017a10fc220800516d20ef44ea8c1d14a2277c4c48c9913ae21b451781c9195216ac2c488ad06ef3c043a880fb0812456205ec00516d20ef44ea8c1d13be326405e8b23196621045ac865508e62c3409b8adb01a62cdc0028b6902ca142a09bc1071dfa180427f91af1de2)) (q (ReplayFast.packedGroup 6 0x24c400785c910fa2474414828f0daf3d4429dc70910fd0a3e49287670eca24fc36b882a81d7003c48e8ab7105202340e089250d8a2e6c52a87670eca25343ae835d01d6198442289fb12160a3c1b5870b12a204744e7428f929a20a449f822f14e504764278329255e4092075c5c910fa17342e786b317d61d9c4a6893f023a198c42289f9135603ac11785d9281903ae4a68663108a27ec4ce890b06e6323c38480e501d6136c43f8bdb105504765f5893f10ca36042e485cd0eca1acc64787090da613a44a28949129e20042a4853b051e2fd444f89b0801f247441486c514aa02344928b9b0ece1acc3ae88f113f6424c4a68925038220a455b8c250cc2198c32e86b312e6266c47889ad17d60794498843f088216ac2c488e9128e047414a81f5001e323c38484e8823b16ac4a786b317ea34b400784af023a323a5f5c94d0cb240e248ecabd12392f7e7b680db1055247604681c10d8a24945cd8a550ece1d94359894d127e1d7448e887d1546172447889fb03ca24c46f98649177e20f248ec6c514aa02340e08b9b124a1d9c3b2875d123a10c45ef8be703ca28ba5f3c137020e49d40a44bdf8eba24fc41581e512622f7c517491d8d8a2e6c52a808d038224943b38765129a1d7448e892f13f607945ea4bdf97ae05240cd88b317bb30fc43686d697af35d422f824d07960dea5eac931127e20fc63f8bd50f521eec0e3846917424f4a5eaca5110d620fa5d2c16707dd24763b38765127e1d744b088ff123a20ac36b81e512611b5e06d839b1c7e362403a84690dae1f942ef491d8d66253449f919910fe192423481e5079e313439189508b4b04dc2c0c1490f9643ea1e7c8ff139e23c42ed80750fc9079642793d483372534415815395320394780408d8d8a24945cd8a550ece1d94359894d127e1d74199808d0caa2a8c32c86630cc2066c0f2858111fe0f3c3a885ab052223c435985cf0b9a1694034851f12a623046968153174a26c22d2c5cd0b9e1acc2018f9f07be083448e8011135e254c69643cf91fe1acc3dd88f11e96173c1e74581924a24fc48d89ad0b020f7c5ea8403177d16064a68925127e0a4439c41e588921604491419b954625343308663124a1acc4148ab70336213c2d289fb2126112449181e5009d2f561f3874d0da3051c29886348b4b24943598ab7033620a447f88f11e96173c1e782dd0e162544194902489c7187c2fc43cf927e16ac5318485041a3e7a0cdc9311b5a10e41fc89fb13f223c47a589190b9e0f7c148829314c5023649286c514aa2e6c199808d0b49052633f867d003102360a487670eca1acc4a6893f079e02343dc87bb09c621f42e488f1266a246c49c86491e8a121434b85ab03360f9a271c7a90eba1b446068a6f044e25440ffccb1071102361e781490ece1d94359893f09c61b4455e8bcd0b9e17340ff8845041a27ec4fc88ff123226ac7cf83e700d2147c4a988c1011a34b25e6c6b321c52af631b894c8da3253431b8581887224c42188ef3151619fc0878a9889c71acc4a6893f10fa17249b288f121c626b45fa86490b021a5a1e7c1490ece1d94359894d127e0a4c55e843108720f3c49886d11bfe21f44a885c926ca084440a88df0c920d6434b84e315891b4621c8931086207944a882111de61d9c3b2894d127e29cc41580db17ae240c62486d10bbd2af614987370ece1d9435981fe94df25344988ea9146220ac62689508ffb25441c4c72310fd07fe4a6893f14e6438a0a4c6e50ece1d94359893f0eba248c22481ff0ffa0a4439b90e3108a173c2e488010fca27ec4fc88ab11b611a447f890b1232100c79c8dfd152a0e240a4823501f20dca3fec1ff12461124359893f0cb61ff442287a90f721eec113895114ee0844537840318723e7a537c48508d216ac3f288f1102a246c4888f4f07cd1ff64fd89f91e9624641b485d707be100c234465b924611241e68931157a2a220ffc92308920f34359893f00160a4c106896b0b96196c0ff822712622a241fc946313f5089e42790d683ff248c4a88a77044e07fc748465b8f523254422819113f627e447f89191f3e29bc1f345a5924a0ccc4148ab70b4a248c359868113f623fc22490e314021d9c3b2893f0cb61f9423486d31f3d196e3598293041a08bc44f45a58d8a295449286b30ece1d945cd8333156e20a42d287fd266a438c49c865b03ca219a5e0c39f1055196e4a6893f10fa196c32486968ffb24fc4a687670c6e1d942e4887d0ffa29ce3f2864908d11ff635987fd10cf1c2c4a847fd8526079442289f9123226ac3a6853110cd07961d78329109e10c43fe84a300f2456c1be810f03c9219e1f381470009169649f8925129a2adc31b83cd126249fc0278ee108720fe479089fb13f227fc2e785cd1d5229cc5238919131220ac7a883df10fe0a4414985a50bb2219a5d2c91f07cd0f961f283df02961a5a39dc3e50e7618a25d1c33b21e1025e49189cf012d071e0e381c30abd2e864e78983196a25421fec3df07ce0ff45d043e387ee0f8a5d0c14d0b552e7e9d2901b15fd2e6e49289170ebe207a3b0c9250ec2245a5c8cb6704ce241a58cc0f30bc92bd6952874f14ed24ce0d980188d3b0e8c58c800915d104fe1dd84a5031a04fa319cc470d3913be19992aa819f092c06742ad83a2273c74c83a315aa18cc0e88e99055a) (ReplayFast.packedGroup 6 0xf3449f875d03da10c411583d110562a54480899f135e185c2fa88290d7204d42e4887d0ce618c40428d43197e323a30bc1670cee18c21e8c85903c211d41e880190cee2e9435585bd22e50f460f0885906420f44a0844758b6e19d4355422b924e248c0f68451089e10c4116800f01da0b8440d89070ec22164492893f0eba0fdc20a8a7b0a9e15e411581e126be0e3e5d28018845721641158019086607641e4849e84570c8424e83c91aea26da0f6c75d001e03b411682e1124e206c48387610da6248c1988481124a1dac49f84750c2e0fdc20a883f192e29ec4fd890b1e960db4072822b1056472407381ed0bad08ae42c81e1049e08ac2fa81670cee0e3a369c859124629dc1c58329105639bc4a1874e8c2f0cc442c881b120e1da43b5875d08ea2a541aa882b03c2185c36985c9011621f433986a88da70cc481f46178d7e1b4a23ac3cd127e240447d89af183a1e34422836b06da19540728085119e1ae441485f502ce07641c7c4590375021640785cf0b9a0de4298874d1ee207d404242e1845a03b43ae8a5503ca2e6a116c925124e03b4491800f0eba24c451789cf066225b452a881f152e2e6c3af87650ece213441c83f722e216f41168e3f11f61e34467836d0b92039443e86730bf618c4355808b279d08b6198868b127e11a424288c511ea08b43f288f112e6233c497890911f60dac170836c845b0cc4106809311f621b43c688cf125a0dac1c785c9045a21f418c86730c2e11d24b6c923139e28bc49286c522d20cc4498893f0ed61da45058873014e276447f8f4b143a03744b649278c7a249c8b48b9a924f2fd4498863d120e172c4928923001e1a2c49f87db1036207c54b8a2f139e1d943b3833112e6233c484892d11f6211c69a8e3f090a231447a892707ee0b8654a943505c1249e426875d10710b86493847505c20c625fac0ed0c7a241c007875d17d721449ea4a7f82c606ea39ac44f0a9d175638b887e89031d840078859124a24fc3ae87a9156e17d4402880303220c9c2de886b00fa05bc53d443390b20ca40ec83d11e5505ae218874e81db05ac483863d02d6241c45d843306760704491800f124a1d742408beb0bea03b439a81758baa2f22076c191127e2054478891f13f629fc22483e707be05d40768a7a97d712040e089230892249419d923d10511206007816b120e22ec21985c910fa19cc31885c910fa19cc42c8923090201e40ef86a906f2181c25c90fc8903070422484808e6f0e2c415457b8bf2180430380e510560e2c1b644b9897215ea240c1c1028e404c65785fb1236181c47f8d9510550f5633983790c62061c8098ca30c0212e45db85010aad05ae219800f1176216419d81c1124624943ae8bdd103e2a5c2248beb10722aac1fb84250e6e172443e867309b20de431884810a8e150c809816b07661f2c1ea4737902a247c1ef8dfd0e6e051c8718bf38caa18c25f5c4490b9623c44fd8815123e1d9c3b2893f14fe0f9c1ef8175029a03b42344bdd905a45a253fc8f113f61cdc5e448bb97361d848b446d38d822b120a5c91b13f6052a219c9cf124607044988433124a1b4c52a89070d8a002449689f90de7241c4988923127e21cc84988ff04ad1b4e0e0893107f2273c49184330676003c492882d0da6206c8b58a970eca1d9c45d86f3041a0a4c61c8092917707041aa84ef11f6172461b887d138a19cc5ee46f383820fe4219893f01ba2b142348f4b0b9a22ec48d86991f9e2712369c82d038224c41fc8923124a172c37988290d7229fc47d80930da645aa379cbeb04aa172c0e0893107f2273c49184330676249449f86e517e63b24a0988f12ac627e447d891b01260f7c16086f30eca052a5f9c81b152d2fae40d89510b96070449883f91246207c54b892682970f841ef814d02961cdc1488469108a19a42a74bdd828e18c25edcf630c6129ce4a187511433059c33f86308ea300642a08bd90ea1160650c85811a1904ee0ed813a9033091492841af82ba3f5427f81af0366180204dc3291032026a52cc1490c6126de8128805060a39924d8c87d15464cea115c9511052248c1158ab714ee325a2e1c22b28e5169617485c28ac715742d285628ef7223c849419d9dfa17ec834819c8ea303841fa45a5850645c41f6453580d226dc3bd43c3866607021dec647120d003e00787f8838f191c4a640cd8e9a02362988378801f03343ae86c514aa2e6c04681c103ca003a075c45507da43cc914849d1c4e0f0a007c00f102602340e089250d8a2e6c3b387650d66253449f893101d60cc419a833712461d444fd89f91402258462e899d135622044d883470686037406d8ac5077a11dc23c851f0a0611a4415886b115e23bc07b8c031d3e1d3443e85390a6a12bc2d281c71052259c64749b1929a192450185de8ea324c449f87511239251632a8a98923b20fc3dd889f94a231fc2d5428f813e080c04040eb924a24c44a6893f066a0cdc22184410e721ee4330883d13f226ac324850308d223bc2eb82950a6a2fd2007c6c514aa02340e0892517361d9c3b2894d127e1d7448e8829001e173c2e4887d01d610c40f28931145e10fc2208443051e20ac0e48bdd0736036c45989f90246283452c80fa851f456c43340eb8eba1b1452a808d03822e6c0f280eb1246249448e8829212627ec4b088ff10ce))) (q (q (ReplayFast.packedGroup 6 0x29ec7ca854e87a319444834261a12627ec500899d1102323c12f8261214d0bd643e88290d7224fc1ff84391b5a27ec500899d1102291c3288341067e29ec2eb84e5191e097c1308476840f241c498845b0c7a18c40b38379040e0b442a68a4d0fc1081e11e8219040e0fac00942d58a8e12dc959807c85a3038431842cfa042220c8c986a884070454414814b001e1d7452a881f109a20e410180410b6e028442686ab0d4a464c308853a840704543ae800f14aa213410187d905ee045415bc81f0a7620a2101c115001e295440f88290eba2134101412d909a0b0c42685bf23420c7c17a85bf109a0e0c1bd83cb025a55d2101c70b0e12254443f831f058504560a58115056e0f44167807b0eba003c04282d5013e080c1688907090e12e41f289071262107c1ba4487822a0adc3ae800f010a052c16a809f04060b444838931083e1be21e8c2b70eba003c042814b022a0b5404f820305a2241c49883d1083f1ea4050861908b50b5664a8cb521f600642db9573100d0ade08a8a55029602143ae86e3083e2a2c16a807b056d107e08a8a550eba241c0a58a0b0dc624c40508dd9090e1be45d08ac3083e201c0e08309087200244968476890f04540a587a90eba295437180a11bb2241c498841f08b70704214c0091f31107e08a82d1120e39541f2c63d06f10b4608a8a55120e052c042800f0eba0b4437184291cf20b5404f846107ca107c6b38fd50c7a059a20fc4b515861bdc26983830a3618321f2ccb50df24fb4561880685ab325437c90fb1a463142168c08505aa0b4464a83d1996a1fdc37d42d1810a052c08a82d5013e080c0508429085e29349b942b7992a32d437c90fb1a4648ac27e8df0822b1d74007884d1072052c04281150b96172443e86730c6240849e786ab0b7a45c41ea41158eba003c4268839010a1b940a58115083e0b5416881c11036207c54b81ab12a22644161827904f60ed402b41ab9c5624c208ac75d001e21340a588391d4a02141fb882d126206ac2df85bd10fe01f48b8816f038210e408a83d10fb60adc7008bbd19690ade199887f127e0ada08ac333126210e42de807d02de16fc43f882d0fb624fc08a837f07ca0ade1da882b01b6349c47d89030ad230dc62483df0bbe0adc262853487cb21fc1e8c9510e4645aa08ac6e5022a26420d5c75d001e2134406875d001e2134752808507a20c7c00c81ab037206dc5e841ab8d5606a40d58bd087a31d74007814b109a380a1b8c87f105a0cf6384916a85330fb40e0422d93f61dea115c4ff0975052e0a5800f10b202143ae822d1072241c11586ab0b7a16dc2ca84a1093e0c9c19083b100fa006453e810f0c7a056c0dd422b845a1d740078859107229540a5808503b2078411581c10bea0a6422d848720490a6649288290d72078441581df037a216441c89070012101445983710d4a0a644a8903110fe0f4443e85c906790a6614c839486e3078441581df037a21642df85bd10fe01f4818832706e225421e8c8590b7e203419083ab27b2015417b860312e10a6681083af075610ac02b8e5f00f908b6042822d0296003c42c875d05320f441db8a8b08ba076408791390d56119468685bd0ef23bba1e8c22d0296003c42c80850eba0f941e89021075e0ca423fc3ab00ae4aa481243e588b611fc81243d1810a08b400788590eba0f4440188050b6e0c8424683db802a00621e8c75d001e254441488591bf20f44190880d0b7e17521e8c22d02960214007875d00323bcc11581c11056249441486b912a20fdc42c85b7287a1aac4e8848f09260df490390130b3218d42e5833d81b60e7c27742998296003c42c875d14aa108c26c85bd1b8508b60a5800f0eba08b42db8298845b052c042800f124a1d7411686b9105221642fa81d91bd629f2116c87d0b9208b214cc8591b861aaa116c14b010a003c11681c122e6107452a842b12a208ac42c816d03c233cc2ea8828845b21f41fb80850b2a052c00788590eba0f34199941312ba23ec1168a5528c220ac0f083b11b6e472c1938019085a040c44d81ba845b0fdc42c84230b7a1aac35281e1072a20ac7fd89508297003c0428925127e1d741168a55103e2a5c3b28767067a21f42e483d107ee10740e08333266a20544788955123e0a640a580191bd6445c415838501b613ba0a5c6550af219d41f2814b07b61cea1e8c85910710cf642c86731ad2172c41c829988b60c847aa882b01b621641fb841d084607042de83d1272a13ba116c81b010a1d7400788590082241c116882905320064190880d0b7e1a6c43f91cd05c31c5c4a840418b6e010214cc82910b237e486b82f70baa2542116c5f50c7a19da115c00f10b202143ae845503ca29542f9822d174a469c1f6816105c201f4193829914e200642cf822a85c3115411683ed174a21642de82e1003219d42a18378845b115442c91730b7a08b41fa81670ebe00dc339833d06f20f442a180188ebf2164188837c8857216421545f38eba0794240c63d120d0f46190830310110cf68b985bd08aa21648798383091e3af42f986aa845b45cc2de841908aa216417082ab045a081419e8383091e428408942e186420bfc404422d88320aac6b482050d56123c879422b8b320de20f6c943093d03b623a8018810b248c493822d001e03b4170881b120e1204492876b0ec2) (ReplayFast.packedGroup 6 0x7841c294570b6a3edc03e8a830ae600d44fc8c630bde270201acf231ad6070432a8ba50d4e00d4303887c8b6b273c1c281d3071620ac0f08a77091a245c40d890706b2027c2f989f90b6a181c6b485af231e0b2a2dac87d0b6a2f247de85f5974a07022f9c009038217be31e8ba48b6b05bc0c8893f0f661ec42d585b513f2318c004900b038212143208ba48b6b21f42da844917d207022dac84108de1954247c15b0c610d660c883310eba10c44a181b903820024202887923823ac44fc8e1d13da404441f8c7f205e3c4c47f89250f52148c2d588291f6e2304474848f02de229443e83590cce3cba2d7c1050b3f182c73b459983aa36e408282d928ca06ea2c6c32305b24fca296c053014633c427a860b10524f9c730852d1d1e0c2406585a30b1a1fb431a81cb137d123625a881b120e191c0e9838d0919141e2a88378896f014c2d986111d1e1a9a246c48d03a629dc4e78385122e25341c5882b03c212dc3cc8fb7120e2a0c54085991052141c2cf807d0b5e29a4548459f8d721d7403d8323083e384431e808c8b3312347db8a8115061e6448389cf03a60e2c41581e10662245c05180a114ee0e142cc807b0646493c16c841f044a08fc24d883f08d627ec4fc890b18c60dcc71d841503a60e2c415893f0a0e18f4327854710fa116c16845998f32241c03e856f0a0e0f922a3c5c9066203cc1af883f13f627e47a58c631a0a175c29ad00b08d1146e2e483311ad627ec4fc865118ba3d2c6318d051e8a402c07985a08a0f18f433a44b7891a01e403b881b0f46253440d89070c7a121a212c425060112360e98a77139e0ca43c7848d096a25341c58b7f105512d61c681d2891b074c1c683bc883f10c4224849b22e607020e9c48d2926248c2468b1b14ee107c0e98b17139e0ca49528385161e2dbc0f0885904a210ac21891731bbe2c1400489f9108220fc32a87a90d52435c303875d0efa47bca668eb1150627b439f88f0892701ac1bc448f8c0e55ec37d823f27e1123640d841e83a7074c58087251245121e2a884818cea0de222dc6072a95107e0e98b0112461c7c56644118a960de21e8c8590846109420e83670b7a494c8d0955b09b1088604f80a32051050e0a194250d51074e1e88923254a088440d9044834f04140ea9459034e19fc0dd406f80de074a1e8c92307a20b221ffc5510ea9045e08b818e87a3248c952822114ee0f444e783ff0f1e41121ffc3eb21ae213c82243d1939e29dc49192a507d60e140298329159a0f445f843eb9a9a0ca418193e70f9203f21e8c05322f216d407e8b130e0e248a13fc329014616d463a93e684a7075464a42438c6e2c3a110c92304fe16cc53b8053139e184467a83850486088408294e900310886121892307a229dc4e783850c22014c0f0814519ea088437f8f3f051209f410c80c8844329dc0298611070a273c0f090e712460f449f0827d04da1c3410c8b1309e60882121ca77139e0e1449183d104fe16cc029861119ea07841218019020a0ffc1f5850704a50ffe53b8053139e184467a892304fe16cc1c281e107a2090c00c83ff047e14ac11084cd04d90ffe49183d127c21c34589424380a6090a13fd2a507a229dc02989cf0c2233d40f0838504fe0ffc121c09f048608ec8738b13286e4a3c278828887ff014c3088cf503c229a40db8d6921cd0fae30881e100a633c411f84f30442439a13fc61100a6078467a827f162633c430690e684ff184402981e1028a09fc191928f1bc214b413e852f00fa086425a80de87b7214435743d1a54a29dc4e78af527b239ac5498d4c874b213c19490b30f2a0d9c2118300872f058400242f59d7235aa14ac7110e1a2542130c3a101fd097e69b8ae107461c34572420792860fba020c0411175080e27285d6822b45c41f740cd9dae41c2062c5cb06f1021698183da8083045455b800f010a052c101881b00822494483876b040e408441587690d8a20a4498893f0902098447f899d04be031464784db0bf2180c417865110fe268438b88d50f6e229c69340c5927e03344d7835d08520312066c9fd111e20fa062c3790a621ae449f80cd0e9a23bc47582e703ea140c46e8091046610441d280c484bf2494042814b1262045441482030eba003c40d89070082081c810882b156e120413088ff052903367b880cc811f023c35c85850b06323c3a68f7103ea0ffc21c8233074a097c23b42958af20de46ec86e304121eda130c7690ed61ae449f89ad13f608b43288dad107e20f42bc808f0b0629ec0e088230e9a239c1418f71052a186464781fb07ee266c4368d26840f206c483863d0ce5010643e875d001e02140a581150406206c48382070caa24943628829127e38544fd8c5d2696194443f89a10b7e0bd4130869505ee203402094b685eb25dc3ed873084c321f44148e1513f631749a5887f0b7e3e3412a8e1513f631749a5887f1262194447f85c9184a1da43b5835d127e14b402a811904c213945058983066a2b1419b8a3506b5098670a865114f622a44fd8c5d0b9230942f782610182110c07b4207822a249400780850296080c40d8931156e081c4a888290baa241c4a882f5038221f43b4876b10521ae449f85bf07a2136c27284e7072e08b42668a470ca226840d681eb0c7a0b421e8c829120e21f4130844308821724483893f07a2)) (q (ReplayFast.packedGroup 6 0x2aec719809488b7273c01a82f503da022c21684b5122e122c13e845b1545122e2e4887d08b733c440e42f5896a2f7203dc81b03da12d40458a7708b633c443e85c9139e00d42168aa3129a014c48b838504fa18dc03d427d83a612d41988a83152e0bd203dc07b083e152c13e4277939e12d453b83850916126413b95550b920cb213bd42f04ed116e25a891710361db213ec50d0eb2356413e442d90a2369cabb85b90845022e04584b5122e20b443f871b22d50b660d9815b03620de4a2b82d8883f10741ff87010f9a0e3e4a1838e882f15444a142d58c92191420b851f1241022e25a8917006a07b453b842d01161ea454087af05aa20a21afc60705910b5653c8755153a1b8c10c8a3f08b601aa045c42d096a241c43f8917127e00d40f681d314ee273c1c2870f14f220a404586510c7a193c24282d509e60d7c41f42d594ee07b401a84b5120e24fc0e989cf070a27e44ff80090382123416a8a830caa19cc43e854718750d7e483863d0ca2245c49f825508da112422781c106be195441e89fd1386193c48a848d00821fb21afc63d05ab0de43188a9d02ce1b8c10c84d505a1022e387882903c2241c1c2900b0ee627b44f789e718ba270c60e883d107e2f2432a843106be070404587ed0612127420f849b091e01e416a408b8b46143c353808b0c0e17ac43e44f3a20620f4424883e85ab0de416a82d0893b086411f827888b7181c6b4845a891f1954333887d0c0e116e22d93f086470c8c20c829f28e112360f084871286123420c9456891b0784235854b22e6063c03e446ba54e006422bc67706f110b625a87f8884b059c0dd43ff8e0202d43aa85510aa6152c4a1801922e60d321f2c7b30ee90f6e8818e43107a1ec4344438d8f9a0ffa1b9c9df0c7226241b9869087170b643aa435980a633c4308945921cd03260f08611019103f607e80a104fd0c063aa848305b3152c03e42c99ad2536a144c1672ad602a2128c3eb21ad088660e8cc91bea16aa08bc1e1096e01ba01ac1ed14ee273c1c28035159a045c194828904421c7c5804221844225344e78a7703da045c14983bc8443273c53b81ed022e0a4c4838385065221640f0874f04a21634110842d128618f423a422183da0e144e78a77006a2b3408b82c906520a24149874f04a221642c6822103c2241c43f8fb108363f9c0e0800912960b6435585a317e21c2402588291c46145a16cc6931015088619482510e9e0784144887f1d7a1fec8b981b908d6088416bc70910510b261c28a7703da00d408b89cf06520a24533429386520d9c42784248513014c5f882d7050107b60e992a50e6d050e07a80f314c5045e01a811714f1031e06385e4822f29dc0298289006a273c1c281170c22067c01881ed139500c60f088510f1600c41808d0f063a35a40a1419f83c2067c3ce4117806a0a243fc89170eda33c41648a77006a1db4678887d129a074c1988acd139e0e141498c3f12e62a5c363878b0062076c2ef80d1022e38a2164c5c910f90a4e4b489f919660d7c74f4289806a0b220f6ccf100a607843088d7d21ce51640db86a90d4e017c2dc94570f4d067e428858d0f4215cc1ed418f82c2309c0c780df0aa6001201ac1d3071a00d2064c0531cc239dc30980c909e60a220c3c1011a0501be30580530b3e16bc0a2801900de0634a714035891a074c53b89cf070a0cc41c5882b006a0ca43c787930f221df448381db083e2a0c415893f0eba061c4a181c10012101443c91c11d6227e470e89ed033e0a4c148883f18fe16ac39f880111e1061e0ed83290eba126c251874f07ee106c3f788311c3a07044f3865515463ac460e8599050620fc00c9063156d00d60e9838b10560cc4246875d14ee273c1c289171036241c01a894d10b6061c0ea81db00323edc18e8a830c7207b44f38c1d1c8635ac16c8655031615bc1bc41ed920e20c44e083f7128612720c3c81b006a216c483848d0eba273c1c2818713f2318c004883103820fdc0f64187903600d442d894d120e245c0e98331091a29dc4e783851c86061c18e801905b2127c1ac84490382106c8b98fb70ade2a0c6b5863906e719541bc4359929a404442089250caa19642478fb685b31d7421889432022210441f8c7f0382249432c87b30a4616ac202887923823ac47db88c111d227b4452816f11fe3eba0c3c94d094a128c16c84311286210421686550cb2061c31840359036241c48b81d3071620ac246875d14ee273c1c281e1006a006418e837313f20f9424d843106b10f961c289cf0eba206c48381d3071620ac0f0848d006a006453b831d06e627e448b83e5038211241ac43e590361d7448383f7106227c44f389ed070a273c0e9838b105607842468035003229dc18e837313f20b7448b8331083645cc7db85730ade2a0c8088d6b06be114432a86a70c0e022c43e8c2311e23d2c31e86c10c6a298c0a380d7112d0dce6318009106207041fb845709350d6641f87a90f5e431c414403583a60e2c41589cf03c2206c4838917066212343ae8a7704aa06441ac803507ee20c44f689e7121630741f287871f6e45cc0c381c108923ac4420902f1e2631fc32a8589037623740728a2d06e50f9640d875d120e00d41fb883113ce307416c891715061e8c6b5856f0caa0f9201ac9cf14ee074c246838b1056245c40d890706b2) (ReplayFast.packedGroup 6 0x2e9a14dc4610375007e1ce82ac803b01f48b8829b003e0fb4339801d0aae0de21dcc43916490e3e21c8b2c86c311bc5b1435995a6195c590433d9f7a20f432c8b5a803f0a6c6e88081003d0cb65bb82fb8e422bda115c22b0ab202842cb8dbc85eb153424042d9887e4042165cc1708de2d6a14cc2fb1c9509fe5a0827d8e322cea13bc7d71621094e59d823b8e3e2cca0f6c1a5154102ae3998041127e1d14055874683a7248c5d181c0836b21340c98681034f19549e541139052044c1b8419390fe1c2440f4113905200e44a8881b0e16207a07ec733122e2a046af8ee113f60704478871d0662254409989228177500c1f08b2081471154125837b07060ec408940958046028c6d082aa811713e48a6406f92b21d5a02fc54b0eb100d6380838e804312d401080951546253453b89cf00be0ca401a81ed03a60e14037805301fa0fac6a693e704a2201c11d884f0b4616ec483808b15662ada045c83d02ea27fc0e0898922e61a440de94e280df022c25a8021012a2a8c43e805f03a621fc0c987a900de1f0c05d882880df064c3d4808b096a008404a8aa300de29dc4e7805f065207b40e98a830296069c4148c95107a27e463189ab0e8a14c40ea884f120e05d441881c107ee06d20eac1d508e206e40d88634834f12d40c987a910fe022c0108095154621f405d81d2832712d404a805f006a29dc0c989ce817713846c88c5d133a02ec2f64193929a089c1de408b896a008404a8aa300be074c198803503da29dc4e7808b101e03f41f58d4d105250bc61287571249022e0c98095139e12d443f880f00422a8c4a6887d00be24fc0e987a9107a27ec4fc8c5d18c634bc2f486cb105203cc3e18a8301161b04801864b0c9a16820c9c4b500be273c01a8a7721ae213c48380950652201c7eb887f101e0084551894d00de21f449f81d30eaa2a0c36086bf09ba31742f484df02860de400282dd0b2224ca04ac9cf00be29dc01a9129096a273c02f838514ee07b40c981e100de1d3c1e88907012a45cc0e0800913f2494c21887a9060a211400c8655027f06c431840bb86c21bd204ac859088e11d44a1406f94ee273c02f84b503da0e140378907012a07840ce8192812b12d40108aa3139e29dc01a805f00de241c045887d0ba2074c198822703ca1ea487881c08117241c02e9169152d01be25a806f0382273c53b81ed00be0ca4045874f16fe250a045c639129901be25a802110fa074c333850a804301bc53b89cf00be12d401a81ed070a022c04a88290176008429d8acc8043181c3a7885903c2025419490d718ce2dfcab58bbd1ad20b2c2ff813f0042141205dc4b5139e29dc0f6803500be01bc04581d3034e02ea0edc5530ea902ee19480bb100d06d622c8db8834f01744a689070f5255ac3e2817503aa04140e08943034e06ec31c8166834f253448386390cfd02ee02e890706523f5c05d80790b62069c0e081750f5239f20d3c329128639f4ab587f5287502ee7eb92f30fea1d5204ac329012a3c943c08edb0c1d022e02f84b5006a07b453b89cf011602544a680bb03ca241c0d381b5192a1f2c31c810508b2052421241b5939e29dc02f808b01760ee44a18cfd013e36c40d741a783aa310205dc9cf14ee07b401a805f0116025425a814b00de074c0e080bb21ae094c0d340bb88922534427890702ea10148e086391c3a1ea40a38655017618d20d3c1d3096a07042248385139e29dc0f6803500be022c04a894d150601bc194833121ae20349798471094a1ea464a8fd7088e06e40d8882d0c6a45ac32c85cb17990256194874f22522dfc64a8bbd0cf642b2045c4b500de074c55b808b038205d404a419d87a21d3a04ac4b510520cf443f408b896a20a4037887f067a12d402f89cf006a191c369894c80df29dc4e7805f065212d401a81ed03a60e1407e83eb1a9a435c03d93e71b96201ca17823b292a213c13f85bb120e01bc8ae8757156e05d414c406fa9ae01f40ed806e80f707542d7405f896a07b453b808b00f606744e58cf1012a2a5c483891700a6074c19889cf070a122c31e864704fa23c44a6865513da078430883590d522704873805f1749067625a809515020104541807b120e245c0f68a770116014c0e98331139e0e140d38d6b0c8e27e44a68c6303c218446f0819d1382439c8b984590be5069ea6b8053127e069c43e8aa30c7a17240f086111bc2032473090e700fa20a4a2c818d113a17d20d3c3310c8e25340cec1e10a5a01ba04ac4b500f6241c0f68a770116014c01a89cf070a025432a86470c7a253424681e10c2235f49028630812b12d403d8907122e022c01a81ed14ee273c1c2809519e220a43d7883d13f200240e381c10c7a123204ac4b500f6241c0f68a770116014c0e989cf070a21f404a81e10c2235f487381b5036e3f9435385b9033a272c02f945700fa17cc4fc863d150a063c0e0419d811607b425a807b120e245c49f803503a629dc4e78385019220a42e4863d113a12340e04095896a25341de807b83da29dc0458053096a074c01a89cf070a10b44a6807b08460bd441c845b012a067443e85c90c6e069c13b832d031e01f4a2b829f2abe250a0d3c42d129a014c0c2841f03aa070416c8449000a331426d83fa833b33c44e54095929a014c32a865915460de4318860b034e1544065819d0032))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8424c882113c222044ea8c1d107e21043d48655096a11bc263cb470e3e2d7225ac84d0c6205841b381e790720fdc8b884770b7a079a24ccb3f16762cd49e28b06886b10d421f8276886b008441089d50f1a307441f88410f52195437d86f900d6089426d8379131e1662024c81b00910f963399020871f456c22f8852868b15945d942ff90420b7e13189d710820b7c6d642bb8b7213442cf425d92620e6c4c1882b159625420fcc1f915c1085e33985f883f32b2c57d4049893201240bdc603103a13e4aa440d588f60aec23c4049842e012406a838500422694a6f881c81ab012448b8931042e070406a8dad1402220443e85c9103e1264345817b134a07e41fc843483f324c46d689fb103e207462e887d0b9224fc122839d0dfe20ac24784db1f0617ac33680e90b561d2c1a2417b926207046d68a01110227ec4858439127e0cec4918c9711e24b4c6b681f90d621ad4079874b118a05ec38e8ac082f70c347c5817b28690356024887d122e085c3d487af0f621ecc41480d513f62e8443e85c9103e12d4485833b124623c496986b705fd035648b87af10521ea45d089170f661ec44988df30a9e230c2c4888903820f9421c87af0f52172440f893f0932142434584eb12460e3c495897d0fc611ec0bd825d00a2073426380d50e965302275c829096b32d44d2438f92460cec0e0878d1c92233c96982ff8d6a050a024c2170932012413f82ff24e220fc4fd8c8b1af6208440e84eb15490bfe40e82ff1b5a4892024c21709321ea40248b3b16ba52445c1838f13f6322c4108aa5072632d4136438f970617245c387b30f622c9c9388b3b0f5214243458df30a9e15244618949154a1f8c65a8b1107260ce4410916713aa27847a0878d189e22042f581811ada50d423d436183f208d2024c0490e322d02024c81d042e012438c8b628093126402482ff93f6322c552871906c1012602486e50f521ccc24c8df3154a1c6417f8cb5165a0e3c4108b17111a275419c878d20a1085e10b881c891f21f42e4848e842f085c43e85a1096a27ec60e89f90b92207c49880490932156477185a30b5e2a941a2839d10221b1c517858c8b5f21f44fd8c5d11fe258441590710c7e036c4fa80e91a96280a240c5c9126224fc51789231a6a40cc38e955d01e612022d1c9310736273c4c185a3105512d625a80488b43085c43e85c9103e245c498893f009212643d487af0f6620a42ac86670b4227ec47f8f1517422a944be8345196a204435a86c9124636147738ac08b470e744a845a1905211bc51782ed996a2a9210bc21704fd088e2e4883f0a7e4ea417642178092085c1118b5d003e20844ea8c1d0969088e38c82228b3f152c2bb41f783ee08ca10bc223079a012424c85090f5e1ec43d9871916ba2e0c2e4801f0ab2208433389d713aa099c4b78c1d008611bc2a4800d042d16664238b0a844701245b191fd003e20844ea8c1d044612d67de85591039088e5b1882113aa313c60e8f97103a1564021822286c30bfc410427d8cea0062111c7330dca156426a844106c1012624c827d009216644988925122e2a0440f8a97038210e47f6822309691666301859916763d5c5938dad13f6322c6bd8adf103a13e468145998c06207455287192a9613e45e1934905fe2cb42fe8655021a28f458b404984fa1264024893115022a5c43e81c11b5a17249d04049903a007c024871916763d5c5938c3d1b5901260248b628b2f0f646d644eb87262b7c1d4c39d04d90bfe5a08385157e0ea43168ae484fb1264043881d154a13e43018bc3269219ec6b4954b0bfa358496f810d05fe1f7c1fa40878932207413e8925122e2a0440f8a9710fa1c744a8834513f6021a1a2c5c91262258447f88f10662248c1ce882b01b60e6c4fa86d5005d021e4a885c9122e24c449f850920223ff44728a21086228bc2a78e0117a20e741a28885070a039441584c100a2021a1a2c6e50a1240447fe88e5086216245e88947035a0394275941e84fb09f45b1871916b909f6024827d00921c645c28f57003e20844ea89df183a332464c8a2105b240447fe858908622224552850904aa0e7456f8bd100a2036c6a740499682290c5ca8b8714ae1acc12a801f275220848b38b1713ae278419b839d187e21b44408ae513ea036c260802f1a9606b41a2886111ee01222c8c82b01b60e6c4b1458d8d6a1adc2e5895d125623ec2ef863b05722b122acc5590a8e19dc33a91510716006421081611d75001e2e480068ae706b48b345478f9e1f342a3856f8cee00622acc54722a213ca2a3c7cf0f9a14b600c851782ce18c201fc517072600fa28bcdf3161500fe01f850f8cde03d4132438b8f160e2a282c019054a117c3cf44f386f2152c2a9917100fa0b440b08c2689bb1b3472284d58d421f02182ccb522720c1440c44b58a6212be3398378893712fc0d64499903629e2247ca0910550b6659d8b85170e0b64588448b8f52136c6ce41ad866a06b221bc14d086d10d621a904a89031ad4560441f92de3b8c20f8150801b0034257815088e3549459a445b82c20fba223cc4d105510965bb871f1695107e29c85e487730ee459c43eb9672331c58743e18a960a2400243d1848209ea1dec82113aa307493f8667166a2c845af947b1b5902ee3338b3516423d4c1fc84392826189c05d439d876a) (ReplayFast.packedGroup 6 0x2cec58e82ad166a172c35983330cce1c8484a93650e3e2bbc06d84db0b1a2cca0b8c2f103c61a2c1328e9902e249c421c833a84cb1a2c122801f02e210c421c8b210cce292413241718b96454c7a9940316420fe4764907311e224b44fc891b280a11e46d68c7f24820b940b842f183c6213421382f10ce612bc810863109724f3c3008475021e2f2a178c84d03c6109c11d82f115de1c8459d42f1909a078c213823b1d321f6c013843907f20bc417f8b2685e30bc4359931085e31c845798cdd22cd08ee1228cb50dfe325425c845683c7078c59d82f1076e08ea178c2d30e422bba169ccb505a6118464a41e3826a21340f1843106da069c17883cb17ae0dec0428d69049616dc6858fd485e30bc4702436d826a078c22084430862007c2e583cd05a60cec51b8b5d170a199c410826704ca275c4ea80e512de3074664846524ea00347de85891faa06b40a391670e7a18a219dc9bd0e421acc22085cb15e6285c8b3866710420cdc4eb89d5183a332420f8bd285a7213465a82451aea325437f8383236a5594ab78a7c83c7007c0f183b71042275460e883f0f5209f665a83a683c7454c16981b5a01232d20d3c24514522a2a0a7ccb5048a1ea41c180e51b9904d64268617192a32d402380bb907200a48b840478c2e0d9c41b81611d7609f4318401d8092011c517801d1036248c19880210efe1ccc498884d103e091c41486b1017607041fc81a70b964cd44788815246e1a6409a84731272246c4fd88df046227141ef80711ba6053c07c88a511da22ba0d3c1c112460cc43bf8499148e246c1ef84dd0506053633b85f08177207c35883310efe213424b938d0b9623c440a897313f624444b4836d01ca01c443e8d69194614ea038c66718d2211443f87a905ed007640d8047124a248c4988049152e00744148ab700e2070419d80bb10fa12640e589f9036902ee0e08923109a1724a6081d3032620ac32a85bf294501c602388290092248c517884d066201c443e84990b96064c0d390e280e3011c491881f0e1625441988a2f0b92064c871866709690076023881f152e24940208923145e24c449f80490dca00740e0833b017621f424185cb12e6233c40a88f1121223ec48f89ad00420fe479c9241086e01c42fb814f0f7218ba05dc33b0382248c2e48973119e205449b890911f6247c4aa80bb00420fe469a88471e7228c492083df143a3f3c1488d51117d02ee2e4833b038224fc33381d30c761ee43dd83fd05161d04314863f029a2efa00ec047103e2a5c4928041124628bc498893f0092008419880bb10fa00742e58973119e23c40d08909132623ec4d68a671ab638fc36c822504261bec3d48c950e8a1d1c0c8856a81770cc454b85c912e624246ad82250df61ea464a90e30cce185a023c81b077a159402480bb077a12640f180210e661f6c2cc8bb91bbe16842cf8b11008e2c4a2d0c0211841167e60e878d09d637ec377836a8b331dbc010843f1042079e3bf884d13aa278460e8881107e1ea40f343bd8092078c123c77f109a1f0c1de824689d730743c6804307af414444641e390360f5c3b783d7009202ec24c81e3004247b441089d713aa30746fd85cb289e4f0a1ebc1e3177202ec024881b09060f5c01088211bbe008437287db13aa30743c68dfb20ca41443d4888d196213ac59d8b1d0b964c32275c39313ae275460e878d1bf61ea42758811291d13ae2e5897306724dba241c84d0ce612bc31884270972120c2fc4427884e2a9a0f1c049103602ec0f184eb093116367358ad48acb2cec279c707167913ae3b791ed00422084ab089d68933213433984af0c624f2c5db8217090718043038d4283c7012440d80bb003a008441089d707ae078c59f8b3b0b961acc9e441e3887e078a1ebcb5504ed078e01089d5183a1e3441f87a90662523a00ec049109a19cc30b863126c60584070801d0b7a1a94355860703c502ee40d80bb0042126441084830092275c43680211bbe0f5c5dc89d5183a246463f88410caa13742378b0b16be172c3a444dd8efe213441c8bdb004d125e3bf884d07c2502a241c04901761dfc4268021093220844ea8c4f183a120c991883922e20f8426e82f70f52125c7de898089bb137421f8d1c89bb2c246348b0a8907012405d877f09322134420883f0caa1ea424184f308de0bdc8c18b5e8933012405d80210e661f6c37283bd1772208401fcddf004227544f08c1d0f1a22046fd8c7f007e2cd426e8b06807f377c010803f09aa0b94828847707f22c121dec7c30efe213441c8f8722e102ee40d84990176008441084eb13aa307402483bd0b7e213421a8655295d13ae01089d5183a52bc333866914562c2c5af85cb087e1d2225ac0490b7e213430b933f086a19d400c831f18e2202c8b88e64886b1a9435593d10c610b4e5b58b5c81770b4c1de8049004216fc426882113aa02ec60e8dfb15121ea432a86f910060de43ca94fa8177275c4ea8919183a02ec54442d3877a012424c80210b7e21341638d070032185c21a84b505a510d602483bd0b7e213468382c70032185c24c8021086a12d63d4882113aa307441f843f092d10d6024884d1a0e200c6d888371c961f721dec0211042275460e89d7123221b421a8499295e13ac41f84b527860ef41ecc3f907b113ae8c19322886b10d424c44b58092)) (q (ReplayFast.packedGroup 6 0x537a043c0ab003a021c05e81d1104227543c682db154a2ebc6058b11188a2eaa096c13702a62b7a05ec7190155021e00e808701561c648f2883c810f1ea417680ab0f5202ec4ea80870f1a1c645888847044a3dcc53c40bb975209b2043c0ab010e1c645888ccf16b902ae05589fb191635ec5d4809d15ca0ea455240ab803a02ac05d93290093012453c40bba3e220f2055cb870f5202ac658903a81571ea400e91f105da4c9c420408790360074a774071975e2d2a014c81b103a206c372801d005224945408041122e253454b881f0e3621fc03889fb13f227fc5008c5d1356262444087450e8e1c742988951010e33c45d78931105609ac51787eb0caa19641bc4087929a24fc43e8aa30b92149c2f38973018207ec6c64071805200744a68917124a357c43e8a81005e207c38d887f00932ebc552402f945e20fa014c81b103a206c014801d154a074441089d5183a00bc5c382d90e4a09147b3402f84fe1c644ef8c9913ae21b412a8b7d14862dcc38f8cf111262b92014c81b010d008e0e88820803b0124426801d004624c4017877f1036207c12388290d6200a40e0833307f201c405585cb211620544a888df1596349c41540ab817a12bc33988390c062edc318921f0c0101c60e083f9066610e441486b10efe213443e8a470b92246c4fd8ec907be25a41418071029a1372014c049004600bc3bf801d271a02ac426883922e216f46b4902100521aac8c989d12aca06a41be826f101902ae3bf8497048e20a440d881f1262213441c83f722e216f40c982f70f5255ac0c880ab0c223062055c5cb0d6220ac965882b01b60e6c43e86670b9624fc19b83350b5e211422088251c7a25a431f8c3f10da27dc1ad402f80460124498801d109a00bc0e080bb10522adc09680ab0caa199c43e93cb06e102ae2e589250d7210e487188450c7e0cfc1a089f9135602aa096c92510521ae455b804106660fe409684af0ce614c4810874510563a244d6412d866620a435c843910fa291c2e4891b135a438c92087450caa1b4205dc023005e0704492801d105a04b42e5815122d60edc43f893107f20ccc05d84c512a231342c841518046172c00e882d10fa199c8b58333126210e435980bb26ca438c2458950825b008c0e08049003a2134213881b103e04b41db867310fe18c4810872307aa4f3c4a88839006632d2096c0230092206c40f8a97003a21f411d85c90356254205dc6b3035500be0118049003a20b48b5802f10522adc05d8151025a14ea0a8c5cb10362a5c416916b124a0104426887d0e1221fc2df8151107245c417789ab019a07c43a2415190fa199c40d8a97105a45ac1b3883702de05444b489f920e22114072843107060fb4102829882a3010443e870910fe199c2e58925127e26ac0e58ee3019a1c2ca6985c7066e12f42608a0312a20a0c14385e50c320fb42d58b6d086230a424740bb905220b48b581e30a7500be0118049105a45ac00e884d026a0b4c01780ba826b1b941db887f0e4625444c881a704ea2932066c995187e25cc9fe86d8805f20dc3cb881b026a2a5c416916b008224c4426887d05a625444c1802f12d238f426d8d670df237b43e48618805f08444ca886d0e461b6443f802f0b7e0b1c06d8d07003220ac72a8fe4817b19cc16788388047206c0b88565009200740118171017a1ccc3ed8ced13ae27544f0886d1232307444080cd008605446df897f0b5623a40138439036b0ccc1fc8c111069054696b8b29111a20fc1729404819b1dfc4268027087237746d686550f523fac0a840bd9036159400f8497103633b4066877f271a21340f3883922e243542de855d07ee33b44ea8c1d1b7e010c4bf85ab129e153c4eb8c3f181e27844408c4f12de0f34399863f08d21c1c0da8b5d1c7a3ef414b86f1001602f20dacd6915961aac56f81bd01b634e463040cd903633b44ea8c4f13ae21b461f84970b961dfc4268b831646079c31f843110720fdc8b881b5019a00a20dac0db22b227dc63040cd84aa07e45708b5f076a03320b8c049003a008c4268cd3065505463188839028e0f8a011c81b02e215940a8802302e206d20fed27d10a506d62e591ed19da275c7648f77164d05460b8856502e200740248151267204b63018883109a16fc5a4801908be1abc0968367106e38220a8c01f02e2008c99c8509079a172c8f68ced13ae275461f896f12e630746278c0f066a0cdc0fe8707171a2d7c0da86671c7a33242208d8d02a107f65ae91f91f7906d68a9909316bd008e0b8801d009221340da8673095e18c49e59021176e015c9e7860108ea1aac08780190b7a155c01181fd07aa20e49bc87ff07a243520fec84d008e502a0dac1710aca06d40b88ced13ae275448c8c1d24fe19543188027028e10e492041b5809205c400e884d008e185c41c9171005215941fb81b483c72134023883922e216f430b84350cea04b400c41b58b7a078c00f85bd104227544f08c1d189e22040da41e3858610d4401831f0cea1f620dad1ed036a10c4221844103fa19549a6883d1c2a2d7c51d81e322cd07f631883790a861f820f1c7b910761ed47a4858916be1b2c0d641b5908207f423c4171803a01240f18171076e094c1db83a7189a007c41089d710da06d45938adf07f234a20dad331087206d20b8c049003a0bc40f18171167e) (ReplayFast.packedGroup 6 0xf2a00dcb0f07d60e4c4fd8c8b10dd005e00e80170cb22ddc04280170cb200743338b5b16ee2dec59c86550052006c05e8b0f017627544ef8c1d193236b40b840bb9af61c8405d8adc817b10fc0c9401b8cb22ddc3338b5b167219ac33487a90f7615242c4894900e2006c58740bb989a2bda038cb770e42109457b82451ee5006e3728a33072620842e586b313ae277c4b9801b098214e4450871f09d9005e00b80710ac9025e432836280e3005c04b80710cc6198401487db003a074441089d513be307464c80bd017647e45c1883f1b7e10c42c4888921aa1d8c38a915b00a22b7c33890068177007401487db00e2005c0e886610cc6025c8f6812d037e20844ea8c1d107e1c1c2208589086220844eb89ab10da28ec96b86490ac602ec6cb412d83a202f4331883b037e1ed43dd886b025902f641089d5183a02f45c28b831a4a2c4205ed1ed017a05443839322817b02f40df415182a22c440c9cc73107d0546609814d8e0e2ea4589412d91e620844f0888121aa4ce43908f51263e035205ec83b0cc6198432e87b50f7621ac58988f307262ea44eb89d513c21e34440872101aa07240a64017812e01c433186610cba1954014801d002e288c59f8b3b0d66074441089d713aa277c4d58c1d0f1a326405e883f025a2c1c09b817126aa1bac2e68801129e4552096c9ab10da1acc22783310a4615242d58973115e254c2e688011a5a083403a81f523920a141b740bd83a220844ef8c9913aa1e344eb886d16762cfc3598a230cc6198432e865510761eec29185ab115e02f4583813702e24d549bf833310023134106946a817b508c1b480e5017a03e200bc09700e21954014801d02a22e140e8882113aa307400b8dad107e2c9c21f81371621005e41089df1932198c330865510761eec00b8adf032604b462693e2832720844eb886d13c2220451b8c4502a70ae439c4151812e1954014801d02a2074441089d513be307464c8dad02e2074441089d5183a20fc21f815282e304dc0b88f6d266105c654c80e528d104de09b8a9917ae043c64a801919621404271415383a220844ef8c9902a605968cc87d682a74aec0728a9882a31b9404b80710cc6198432a80290fb6007441d81d1104227544ef89e1183a1e3464c888102a213541728179002e501458a8ae3026e2caa0a8c83b0f52198c330865d0f7621ac0a88cb104f9054647986b31042278444089d50f1a275c3ed871f0e4203540e4814d16124664568414d86d20cc431740bf93ae275460e878d1fbe030c07280bd82322a6204bc0710cba2d847a9865d14562d7400e83d30cc6198401481d11042275c4ea886d1356307432480971b5a20fc9668431088216242a7856308d202ee0b28767102606b426080cc812f0f4c0e8882113c2220433187db0f7620ec43588f30e42021e34780d480e300745bb8071010b1c1c5bc4071810e00745bb8b7b1672074441089d713aa21b448c8c1d00e22c941dc83d91b5901c64ea8c1d03a2178459c8655012e20fc2188443088210fc43b8b0f0af204dc042871f00e20f2a04bc5e10caa1ee43dd88770332068c4ea89df0f1a3264a86813715ba2fb40914087803a2dec00e8b5b16ee1acc04381d12802459a043c01d16b619bc336952316ee1acc59c8a33105a021c0e8886f22ce275c4ea8335187e21b44d58c1d107e10c422085630a4616242a78979078203743294087803a2d6c337866d2a461acc59c8a330f7621ac41d858911860744437916713ae278419a8c3f10da22041e0818101b60d1c22940299036207440d8087003a253431b8097029a27ec47f88b5010e207c48b801d126200a43998151017e02ec3e79391029202f40cd40bf9262070421c8a6f017d054604b814d140222044fd8c5d121623fc4fc8087103e00744a68931005221f432485c91d3e191478a815102a628bc21c81710381054e9c881910b92246449f815302e207049208ec91f663f3c35a861482e34e443e68167149a06aa0a9c93f12460084198955d057215d20a8c029010e24c40a884310872054c0e04151803a00a404386e50326025c0a68a01110227ec40f8917129a24c40d3830d08ee11ec1fb83f9037a07240e0882b22a2063c1c54097829a27ec45a8087103e00a448b801d12621954551819b017a4e4404b40bda0d21c6c43f4097803a021c4a68659154602f40a68a01110227e448c89fb11fe207c372893100521ccc0c980bb081607040a8833307f2490404b82b906a60f7c06b949e829b05340b8883c83570fd43a9800482e3053441f80bd803a021c4a68659154619544988029145e10e405e81c082a30704754882b189a26920a6c087103e245c00e893100521ea43d787b10f66064c0a6817113f60544218843903822af40a94151803a021c4148917129a069c31b808700521ccc00e8151017602fa0d3c90b105221f42e48cc51e2a136c24087030e3a26420c9c82905da00820b8c01d0052021c498814d0052021c00e87a9129a24c442084310872070431b8153a2a20e2c210845a82a3021c48b801d129a24c449f80290176070453788ff1315053648b87b10f5225345518659107602ec0e083f902421f8c23b40879036207440d808704fd02f605d81370f9e1f344c38a98817745441c5842102c218c475d8148810f021c4fd8c8b104202ec55280ab870a))) (q (q (ReplayFast.packedGroup 6 0x8c2b2403f900216aa017c6610cc6024447c80868047001c014801b003a074441089d5183a008c991843f0e0e2c42011c77f107e21043d4865503b602d4168401b803a074441089e1110227543c68c1d13ae246401480070efe1ccc3ed86e50f861d5c1418017177237ec544803f003619542f08b39160e2c7433180be8037377c0e88dfb003629444468e4505ca5014582401b985a2c9200bc00700521dfc3e187550a96076c1448701016a45c41f78c8305a100465c18b13165205341c98339147a27543318c1d0f1a0f5a007c82113c222044ea8c1d13ae21b421f883f0f760cc40a9400790360074003894d0c6e001c0088ab71052207c492801d129a24c400788130b9a17242e789b1002e0d7400d882b0e161b5c4a8401b927e07241cd80db0046006c70a8cab13f622d447f870b02521454449401b8cc2198c00d402388821c2c84989fb0e1222f200dc0db0736148c53188af00ea03ec43440178b9e1724409801d129a24c449f80290fb628bc491802f0e1627ec500890b1102005c08c80211a6a40cc21d822f100222ac47a80f90386035200bc923102624c449f882b04d6072464b843b01aa08bc40088f4801f001c0088ab71052207c54b8925003a003c4a68931002e178400d835d004620ac038867d0b5a219a038cefd0c1614ea011c93f00e6008c70a89fb13f222d447f80cd0e1601c2039c0db12e6233c459895d11f61c2c2ef8071898a224a011c6630cc219540118441011a3842011c335066e162453188ad098203ec06688b31e01006e49194ab005d005e4a6893f10fa2a8c4d8905d27de3e5406089fb13f231744d586451f06534c3a284e503f601ca008c007152e2494014801d001e24c400885c910fa005c00d81c1026e19f40a48a4d00e1006e4a68439009e3aa422340178b9221f4409881f129a24c449f8a2f0042005c42089fb13fe28044cb88ff1312220432482b9003620ac8cc8a670c8a1b64234820d0fc9006e47f894d126224fc0e483cf01a5005e4918a2f0b9221f42e78813103e253449886550cc2198c00b81192332299c00d820d0db2264c60e878d0c5e00ba00dc5cf0b92173449f880114c622ac48e80f913f6242c1c8401783362a6445880e50f1a34d2008c023000e2a5c4928029003a003c4a689310022006c00b89f91bba21040e08431017501c65f38bd6802f207c43689731dc6033400b8649066e299c501882b17be0e6c6a540118dca207c00e894d126200a43ed887d00365574008896913f214fc7c1883d108214f426d87a90f7210c46ce816512a204643918a10802324c44a68649127e21b44b98ee3019a191419b84c1098a218400889a70e5e260c2ee8a388047001c00e8aa30caa207c54b8925129a24c4014801b026e070421c941311f629ba00dc931145e248c010833112e6233c49689f911f60ae43228bd4802f466462687fc800f00740118007003a1514003801d1d5e001c00e8017003618dc5bd401b803a275460e8e150c6e2de400e89d5183a20f43dc853d0d66331c3d48071161d001e003856519da001c00b89d5183a148400e89d5183a005c00380290fb647b400d80ab017a06fa07bca5112e615fc0608691039225ea05ec9df1312275460e89d706ba3854420883d0a7a294451d84310f72148c2d588af017a17840a890d522b62b8205ecc1d107a1ee470a8a510a7a313c5af85110b9202f2055cb7b1c2a2de200dc7a5298a2752003c01b1676001c07b8721104202ac57740f7800e0d7400d8b3b167e1acc00e8b391446005c01487db13ae27544ef89e1183a32644c48881108220f43d487b901ee2cd40b8804f189a091438f8f731ed503de60e853d189e30fc2e4853f1d3e3e0c4b986450b5608dc1a0833f0e3e25ec4c6857f02361a42003c01b1676007400b8023160e2cfc359801d1672288c4eb89d510da307441e853d1c861ee400385ab08e2074419889731002083438f946b19e22cca00dc01d0046007400b801b01ee2e14096835d146e275460e8ddd108220f429e8a51164e10c43d487b90a4616ac45781930bc205445f38ade8327074429188af0b56275462789d710da0d7451b8b5d03260c6c74f811909b625ec6ce8ee715f2083c39c412da69e31cc58840f7803a008c00b801b025a27544ef8c1d1932377407b8171802e00a400e8841086205c4256814881ef005c4ea86e500521f6c07b8b61183a20f429e8a511992135207bc01d13aa30746278841107a14f452884310f521ee429185ab115e07440c986b306ba046407b8721196a2bca07bce9f22ce030407b419393ae30fc66189d5189e0d740b2815115b1059674f8f8301ca136c1be8d9d079504b6014812d02ca1c7c5d490ef23322c220b2c9d5183a4d0c4ea8c1d025a17840148cc7107a14f45288a1b0f72148c2d588af02a20594568415193be32644eb886d06ed04b601487db003a008c4ea8c1d2686277c4c489d713aa313c60e86b3107a14f46638a5108e21ee48f78e9f017b25cc32280c112f61c7c0e4857f0d2102ee09681368037005c00e8b77003602ec41e89fb191602f205dc01d002e006c5bb8b7b0d661ea43dc87bb00e301c405d412d97ce2f5c0a440bb803a2ddca918b5b017602f6390886f01562bda05dc35d13ae27544b98c1d189e37cc4208f451f0610c407280c109b60df44bd8d9d0232) (ReplayFast.packedGroup 6 0x4562ca8e2c81ab001c22a955480f7041c06a807b1ade0bca06ac60b176102d61d18ae28163001c1d7841d08aa27ac70695551146515c05882aa813b0ccc83984010e7101be2448840807f01bc05a803f0042035458b8b2d16fa208451e8663017e542201fc719162202d4593806f007e00843868b8301a633c404e40d3a3ca28f205ac0b5170e034c5ca86b3162e00fc010833122ce2d8ca8480f999e229e2069c0b500de034c0088aa481a701bc42540b5816a1c6401f8021170a01bc08c882113aa30746b591e50e4a034c07c40b5954a1c640378eaf0023001c20e80108107052409b403f807e2a9203fcf13155a3f7c19c844909ad00fe0378021168620844eb89d5183a1e34041807f151a4364a7e86630cc21c6401f407f810601bc010882113aa1e3460e89d710da2d0c1e694ef016a198c330803f00fe2ac201fc86d00422e1c58b8b9515ca1acc19880db12e605e403a803e80ff01bc010882113ae21b44ea8c1d0f1a277c04183cd29de02d432a809d025a32644d5807f103903e63868b8280ff008427c8a9901ca350c31a853107f6012c03f8d3b1eba2b7a03fcae300fe049205acb43004202d458b8b9515ca0cc4421907320da362441e82bf0f721ce205acb430042001c236882d1ad62c54571833120e6362415f82d4810701bc010882113aa313c60e809d0a1202d4a7780f91dba046c81780831c82419c3d78589128e2ac4010882113aa313c60e89d7187e04545688b0b23de27d47f990ce81f301bc05a809d01f2053432a881d02a34d2473381851a8644842a98634829b02d4010882113aa30740a6809c81f3008441089d5183a53bc32c80f9029b4a8441e87a9196102d60378007083a04b4008c0b51c6604dc0a48e552ae200448a8838a826f141c296412d8c6e53ba08dd2cd248904566278c1d150a491205fc5e113aa307451e8bc90892195405f4011800e10740b083970c62154400840b5800e20cc3c592af016a0e5c2a8801881f320844ea8c4f183a0cf4165883b2aa209b451e835881ab2c5c8f88a3d165900c600383bb00a610b4018819e80b7001c428894300b65552069cadf19e22d32068c7250e1a20845a789a904bd03362d5863b090903261dd80c880df206c03740c18666199c436891912de3b242e9863f1e3218ec3608827090a21d429b87430dd60f9a037c0bb00dd016e05a805a817b02241b08aac817705ec53c40938e3e2d42043cb69003101be037881c80e72c449d48b5c80df01bc00391a304e101c6043800680df01c40378a790a120084372882113aa30743c68c4f0e322c445ae8c450a1e01cc2ac8e3d19924ea48818a9b1e8101ce5888b27254611244e3407180de001c4288021000e20844ea8c1d0e323d5c5c28b5d29fa3ef420e8071107101be53c8021000e21445c38b1723fa0cc40398b9501262a940c280b500de35f40db8fe4816b001c20e845910720fbc0ac878a8127001c5528185010f19dc20886311556056c3c540738e421acc57f909501a2036c57281e105c501c66b590110caa10c41bc82cd279901be58b8b2d16c62b9422489b8805f35e46b840298ada155200ed23f0e8d004672a8686800f00740088abd000e00740148011005e206c31b8b771672074441089d5183a275c48c806f087249043118ddc80df074441089d5183a2ce40218b2500de02144ea8c1d107a14f439987db0dca1354664871f16b63c9c5a5406f8caa199c5ad8137010900be40d80110052001c00e8abd004200bc41089d5183a18dc1f5402f80421ccc3ed865916722ddc58785cb0662208421f89d713aa25cc35884ea8023206c00840238f0635d45e7401797522784440802e8023001c014801d002224c44a6881f002e006c0e0843906663aa4415806f0046260c4a88cd31052210435889fb0dae291a011c01b03820fe41998439129a1ccc011882910821ac44fd89f9140223fc47889191102192415c83530b9e36ba037c011003a25344988029000e005c00d81c108723aa4415881f0caa2a8c77e860b10fe0b5c011c01b0046070200bc011103e24c401480070efe1ccc517892300420cc400b807103820fe4420865b13f627e4500828311fe2464440806f012638fc15c8dfd06d2527a038c029000e1dfc1f0800700521dfc1448073022a482c64140178022248c1988021145e207c00e894d126224fc00380290fb6195455186610cc6005c41486b100e6070430283f900e2246c49789fb07be11dc6d682eb0562276c3d640738efe0a2431840178052001c3bf801d0f86005c79387570eaa07047eb804f1aea36c44038325055101c648588f110ca37a2008c00700520074008801b00e22cec58e802309e501c60148007002201c400d8439004d01c601480070022006c3998073010e33b44eb89d510da246460e8f812aa601c444f40878052001c008801b003a074441089d713aa21b448c8c1d010e2ca41fc85971bb9021e00d8023004d01ce008801d16ee0074014800700362c94042802399a6013a00dc77f05120f8485b917107de0fcc230829f003201f42a883968023001c39980290fb600740e88b431042275460e878d0036008c5dc8ddf00222ce459d8b07163a2cf4358836b282639045068864802307449db882113aa30744eb891910da37ec5288c7f00221efc2d58f8100e323a40da40238036)) (q (ReplayFast.packedGroup 6 0x24e33b817a80e3001c427807080f72424556827680eb004402d8093010a00c40038329109e012c03a92af00f62d7c05887c9058e02ba058c007083a067c4a18e57003101ee018805b010a024c03d85c9004202745bb8b7b0d66016c587801106622ddc0108031000e42545f68293034e109204ec65d04ce208426d90e080f747b49d48b1280eb00846ef802700f6027403a8f5320e901d66ef802120ea1acc58a807516f502760698b1080f70084a9191ef00f611245158821147a275c4ea86630cc230743c68bc920a2027406140938126021437291ed0062016c010882113ae172c4b987071889024e04286e523da00c4025805b0022008441089d713aa30740498007083a0ca4427811d06ce0e5c0b08cf7040d024e0108ddf004e25cc8f7807b28f62f22042c011000e00c405d877f0652213c0d1933880f7548c8f780758cba28f202dc0310022046c00381650022046c03d803100ea016c31b8b7880eb001c8d1808480b700c403d8011012601ec00880750062012c372805a81271b94042d339000e2da41d78329109e31c48128423052633bc25285951c1a39c467b863480f7004400383af0652213c03d956b08ba2a7c251407b8efe089c0034075800e0ebc20e845519dd016ea7b91ed00b61c1c8fc405b8cce17443838ee1164d00c60038011109e012c43e805d103e2a5c2e4805b124600c401c8a67066224dc62489f5105601c60f0819d049d00c6491804b10fa17240088007127e213c4a68aa300621ea486b82931056352445c403180962a8c43e85c90022001c02e89250296074c018829303c9016e008800700ba2a5c40f83af00b6537c414405b800e0ebc025887d0b92004402e89250652213c37287b50e12044c43f8aa318e2108c677843108aa0f0c871402f889200ba008c81b002100c6491802100e1004640e811b007e207c0188011124a2a5c01f804b154621f400385c901fa2532008c031007e248c0258aa3129a1b9440f887d127e172402d8e9f01e6008419886370022070466c844912d627ec4fc86b70d6a1d2c48589190bb2236c55688bf017a0b9c01e405b809600fc4a6887d18ba27ec66c81c10c6e0042018c0072346016c53c86110061016e01f89230042207c0258a7900b601044928a97150201c643e882b01de0cc406d85c912e62054874801d12d2237c0f684491f3601d41aa82b50b49016e415892306620084025887d0b920614050805b03821124017866700e1018633385328097206c003804b109e0184149817100f60942030c04b012604b40b88199034e0d9c0b780070652213c63884230a1202c40da8125004e01840428b83162247e468f8a86810b377c010836702de47b40428b431042275c4b98707162606ac5704061a3da207c030882a824b0ebc5b484a502923834318406186662adc414894d127e09540108923024a17340d58060836b001c0b092af14b106ae19880db10da2a541ab8075057e1f94322846880c3112448489f906d6018415341a7800e0ca442781a398e24692058c04b02e2066428481a3012647b409685cb034e02c431b8b7728022b745f683a32129069e2e591ed04aa0084757870716f22c4c0928ae0834704b455e4199800e0ca44278c7108461dfc86b90b32ad633e479b8cfa82e3024c99c82b682cb00e499c4153800e1074075412d8126012c00380392672044e0898006818b076422e84a28127031402580070652213c0498cf109f231c4211812d192a202c6b08776825b33e479b8a98824b036c1988937102a312464c88df0c8a19242ef91c90426218401280e70249024e062812d000e012c1948153004202ec427816505260e940f282271fae377c3d48c9503aa50ec218809316ee2c441a58b268127172c04986b321c61c7ca2a4165800e0ca40a980bb02e23abc0b280210486172c198871f02ee4252096c00700960ca40a98021018a02ec427881f14ce052c54b89230662066414983a503ca089c7eb81c1192a112409685cb03a90666003804b0652054c4a6863702e335d40a48a991a8618c207cc8152ac6237c07c40c5818a001c02583290072054c01080bb109e35d46728d69003207641af817b0b9605c451b8b11170a2b7c6228b4d01b6067c01384490326177c25f84d9102e1bec11295630d8206620cfc007083a066e4a184a08333036c2e58007007211240c985df0c7e130c28984d9024e205c07386fb0bae08942348aad08020a2c7e2419392ba25943c688df155a03e68e4822501f105ee00381d90c6213640ad836682e300842e581650e3e05dc5848331212905963598092818b001c02583290072054c05d8a970189054e1d78c4d00ae3462062c021018a248a096c8cd2ac6266411286d901f3082404d40c5800e012c05d8329109e35d46728d690032076435584d90b7a205c41b8f2b2af61bec31281c129f2089421880c52ac502ee003884f0f861dfc86b404b903602ec40d803f122e207c38d887f00962ebc40e404b807e245c40f80f9124a1c6c43f8021103a00fc40f894d122e33c427c882b01b618dc0a984f9153203946a186350a620fec69d804b135a22d409240f990362a9440d8007025a03e440d881c81f3206c07c803f129a18dc53c815182a213e40a9c67f2a7900fe40d803e829b0e8c7ae412d877e207201fcaa5103a00fc08dd1a3000d) (ReplayFast.packedGroup 6 0x49920ffc00716e107ee0038e7883f3001c52041f1800e47ca0f6c00725f107ae003922683d3001c96d41e7800e49ca0f2c00725e9078e0038d8283ab001c94c41d3800e49ba0e5c007248d07260038ac88387001c52541bf800e21720dbc007173106d6003885a8357001c42f41a7800e2c6a0d1c007120d067e0038b44833b001c574419b800e2e720ccc0071725061e0038b80830b001c5ab417b800e2d9a0b8c007085d05ae0038b0282cb001c59841538caa18d2069c8592ad6200c40285b701a5019e12280671cea4e442824135964204cc585412d830e011a092c38d1d85047659c8b0f087e21ca035c06b072d019e0b3810f0cfe1184ab281ba80cb001c5a28a4b166249bc19983f904c636b46ee8c7f02425014370847905ca276c479831900ca019c15c8fcb0759046e21f82568213001c5b38b1b15d22dc40848e8a8227001c58d8b7102d60daa07ecc4f183a17443338fbd184614fc29e84d481db0d3400c40d5854a020a069c3210031030e5c581ba81770084058d1a304c102be00387f8815b215c8d3409395ba43145924011802209a402b4085800e2cc40998b1a80f721640f091cb10a501d6194912b10b20ebc06282790482371c6b48e8280e718f4339806198860182038c1071ade214a031c1611c9e0a22030c6730c0616fc9e586a70c6221649e7405d904227546278c1d0a7e1b0a026c04b166a02cc585404b989e1e3460e85c90c9e332429f8485112216ac0bc8b06808f19cc2fd4039800e1f4a018c673178500be20d819a8037216419483af018a2c32008c3291a35001e40d802f000e006c4288031000e0174008832b21a900c6003801b10a200440188951103e2a5c02680930226011c010839f007220ac211883703c216f493b80ec808f006c0498113192a011c0e0801112a2001c02585c903fe21f2026c01112a2006c003804d073e20ac01d8388809b172c0088951000e006c42881130096070420e81e5102e0d9c0ef935f009a1c8c37c86fb10fe13dc4a190e4809b001c20e885106ce077c9af881708aa27ac06a8135076606cc0518e4a80970844199941311f61c8c6c4887f007f00ec4154031800e006c42880110062024c86a83a7192a16fc4384039800e21446d3881706ce077c23a859509420ecc190856e8063006c008803106ba008401f8af915fa1acc19885cb0e3e2bc40258039159d012e06d9094807f00c400d80110e4200fc593804b0036001c20e835d0042214400883c915be48a406d90d500b616dc1638b4d062e013432a867916ba03bc7f4405b928600640ec849e807f006c00884490e2a2e0c01f804b80720e9a01fc00700362144008805515be0e9c2df8a0700c62d7201cc03b000d00c600d8011000e00c401d83a68063006c008800704c200c457c8afd15d62b3c35985cb01b6425466e89eb01aa1c1c57d83a717d62f64163836702b20062018c039194e006c018801104c201543908a37164e172c06d833321aa0e9c5aa8b5d0cce03044b48e3d1d3a136c0748a0f097a177c31f895d12ca504c46f863b0d7e28d41ab40398e422e12018c0310e422c42018c011000e214422a89eb01aa00c42df90d51a0e2fac5aa8e4b006e1192018c011074d006e40d80310022001c00d805d1549006e018881f0036248c198801112a2008454b870b10522a9401c81c1089200fc43e8aa30b92375c71290e2807f0844391887f233213e441586ff2392089461940398062006c491881f00222544492870b10522a5c02082110662253449f80210c6e00e443e8aa30b92375c478881509b626b446f8723229a1be477381eb0f5236343a2403980b6001a018c81b007e0044018804b0efe07940034031803600840188011065a20844ea8c4f0f1a30744eb8b4300722d745c28b11063647942e48f450cbe01cc0bc84b11a0a03cc6648a6a807300443908afd15d64f145794031802200c401f8007009e009c01c805b80b633944a1405b800e10740f283ef02c20d9a01cc01121a900c631b8b7700220bea00dc81b000e00c442780110072006c030805b083a11544f580d5218a38344f2935f09420c9c1558e272356485467290d480c300c4003877f03ca016e008804a8037001c018884f0036016c20e845513d603540a983b1006e38341c1935f0942081419382aa80b700e4008804f1d4d006e00380310efe006c0f280110c6e4b7200dc0310022006c025c04f004d00e6003803100ba207c54b8abd006200444a8804b038200e402d8389058e13e418385811ace19fc5c5863080b71c2c414404b800e27ac0b0836703c900e6003803110fa1724551801112a2084402e892502960ccca0993651326136c38587230db220a443f84bd03d2015430d852a8063206c017c03f103e00444a8871d122d004640d80110096001c018805b00ea00e4038802f0c3a4ce40038329109e35d405680b0808f001c20e80471b4d00be0088075000e00e40258031098e02bc33385d1010a004400380750072012c02d807100620ca44278ddf017600bc6eb806109b6089437e82730f52205c0ec90e3216610c42de8423094100be6ef8021005e48bc593402f80f61acc588802f15bd01ee58a802f15c501866ef80210ba201844b9807b18c902ee8f6948514d902be008805b00ea01c4003803900620ca4427804b0c3a4ce46ba80ad0032)))) (q (q (q (ReplayFast.packedGroup 6 0x3dc07d800b0fb606ac0e4819f02ca074c41083f905bd072634581ad930a4bc458e91fb1652287c59081978c9e20847ca89e913ae27544f08c8b0ca2224416082bd10da3074440840f0f6e065c6df8bba83571a2c01c80f3038606641038165066606940f581b70d72504c46688fb135e3ce438a816b07561d743a387450516158444a41a590b216fc00b815383b219dc35540fb8fb603ec079806504aa07e20a6c057033a362c13d411d8ce6121c1bc8bb70aa6180408793f7021903ee00580ed01ef0214079c985004d03b642c86732795034e38a871315e102160cc803d8e260612017c329085621648b989b70f26077c23a802e8047285459440178efa034a005c0af0046061c31e8023030e005c59c840d1466002c41089e913ae27544f08c8b0ca221b40048c1d110204744398b250dc2110401e8b5b2a463324361854f081e230c1f481cc804718dc005882113aa307401180170c8e02ac02781650356339401e8cd704222e2441f87a90b8100f650c8a8a8047002c32380ab0016005c32387db04aa008c0324017810a00f400b409782f214744358da90a9d024e3208468807b18f40c34017810a28cc0c38039001620844eb89d518c6002460e878d189e19445928017005200f45bd8b5b2a46400c29f86c305ba05e429e8b0f0caa115428b8c950146006437c80931fa9005e0c3882113ae00245928c630ca227543c68c1d1466005c0998b7b00462c3c8018b5b2a4605e402e40858c6e191c0e1846d0072002c41089d713aa30746278085009e0594014803d036e05ec0f8820703923324659853d0a7e162411b83311a0a03cc2e985d8810b20844ea8c4f0f1a30744eb81c3002e06dc04b808502ca05e4198802302f6081c0e485d3044202fe6828b18804735d40a48022812f275460e8e41012e02ae04e817a812f02fc8d181a6812713f4070403d99ca160453940298f861e0c3be83ff0eaa281417e86e3176a00a2011cce50a59005e19487c30efa183c00b83ff00461b8c28c86f8802f1f0c135400b815e002c00b8b790e2a2bda00bc00b0c8e066400ac71502d5003e06d8715159d002e05782550fb6002c00a800f16f2061c5198b39081a20844f489d713ba27544f08c8b0c9e194463189ab133e3074440811d047202cc6df86e1002e382c5bd80ab0d72400c53d8a53104623642c18c8f0e9a07d41194017830e2ce431e882113aa313c4eb886d18c61944327840d13d228cc01c86c50fb61ccc0318a5f216e00f468b82c1026e2d6ca9191671dce19542f383351049003e3ed800b002a20844eb89d513be21b460e8c4f1932262432381c30332067c5068dbf14a216ac29188af0126178400b81b72126003c218821122b60ddc0ce40178fb620844eb89d5183a313c4ef8989033e36fc049863704aa018c00b4093941a05ec0f882070392333c7c1934b107a191437880f6802f20844ea8c1d033e36fc31b803d0422069c00b8840807b42dc0414015802a095431b864700c9002e01c846d00160f3401e882113ae27744ea8c3f18c6267c60e8c4f1986024c5bc818716b6548c328864f199218f406a8b0f012e382c5bd86b9200627241118495204606b204bc77d012d035641089d5189e307429f89d718c6194443681392752345c361409788aa018c04a83f50f521d4c0a9883c812700f4049882113ae30fc66189d5189e3074323819902f607c40e481a7196614f41b289cc8127002c01e882113aa307401c80930c8e09b2049c45513aa30743be8637012a018c3d493ab107a152c0a9403d987a002c04b803d16f6382c519818716f211b4055883f034a20844eb89dd13be318c4cf8c990ca2193c801851f08d223240e78093161e0cc409c89c9104602b63f2822f191d024e1e690c52ab2024c5f693dc807b025c0c38b7900721df441089d5183a1e3401e8b0f0272147431e85e114b610c404a87c701050256031931b0eae1d5418081db054a154420d80ec807b1df4191845504be00f4a03955f012a45ca04bc5e1007220844eb89dd13aa267c60e878d0c8e070c0cc8a0d015a06dc35c8e151c2e424c331843101aa069c1989051012e25cc2a48c8f0b9a252438984e881ab097c01e940722e6153427d84cf097502b64ea8c1d0efa18dc0318bf3107a1ea406a8756807b115486280ac80170054005803d104227546278c1d0666191c0cc817b03e2510c7c1403d8c8e059200ac187130a2c92005c0390d8a00540f48647033206dc41089d713aa277c4368c1d19322834720955321260244291858903ce1c4c46b88af1112002c0c2401580721df419486c5004e0ccc32381991042275c4ea89df0c6e21b448c8c1d0f1a32645068e412aa60244291858911ae23044578889007a0ebc005830f0f8a55ac2ca8014801709542848051001500f60d381e71fbe2f246dd803c80170ccc2f0825506ba161c0ce9073029a362420080fb00160852132c9d713aa318c60e864d04c909be99b8239167d0996801864b04ca11a2136c19903e238540db426b8efa0c3a134c6390105099e4358e630a9d0996721844b107a20fc330873484bf55645b48986800f001c3794253800e2dd2128c0071721091e003869c8487001c5634241800e1e1211dc0070c11089e00387aa8427001c8ef4211800e44ca106c0071d65081e003925c8317001c0c54205800e) (ReplayFast.packedGroup 6 0x68c00489f9125a00ec3088931087237748d886551a21019601c800f00160194035c61700e6030c64a806a818716fc085805520c2030a085ccfd22c219d417a823f05a101ce30b8c95021601ae08a8c95003201cc249806b0f2644341ba411580e6044e33a8492821716fc3088bef01870b1c06140f390b210ac8b9824e80e7339403985810c2e030e319875080e733946ba813680cb003c372800b0fb601cc06180f30386067c0bd816503a601941fc82631bba36b46f9833318fe0484a0284790616276c431888d1186042c0ce882113ae21b42e98dd3069e082a085c68b023206040e640ed99922242061c00b001e01cc04680f3033a067c0b283f924b50236303812c80e71a2c03980f3038605ec0b2808d030a030c0ce872b02d600440d381e703262f8c0ea84030802130c44a40c381e601cc0468185040e026c03140a58762078442c84750229026e0c28165066600e400e81b702f6070c42c86c504aa004412781a703ce0fdc51280a5121225a40898fdf09be089407a809b0412374c47d8c3728261afc22240a5866621b448c85d31a0a374c1ef862b0566391a046c8590b7e0b1c6838153003101ce01c801d006219cc0798165030a00bc0d3807311f61e347ef8aad0e560394112816b0c021bec215809b09fe53ec64a8219171618d2039c02f034e00c40c2885919ca19cc395816b065235d400c835f03b2067454a83f7027e1282031c72b02d5018641089d5183a1e3428e817914b500be672867300362a2c2ca858103b2043c23280c2803b216414e8782801f002c01c801d079a003c0d18829005e24c4030887d020624940208ab70d722f144f689ef13ce291c4d78c1d066a534c6f980a5107e16941418431055e0fb41fa816102e1018600781a3005e282c4988829003a002c34585e10ce6018c4928041156e1ae45e2803f13de24b44fc89af0dc220fc41e8745088206aa017c00f105200740058039023a2adc01789510baa2544030887d0b92047449286b902961b1428485bf007620ac02a806d121225a44cd8073124602b429484db011902b626884cd22e64eac9c98161263a0382046c4550bd61bd4072909c80e70cc42e1406d8b921ae461f89ab139227d43a28335066e159c255892880c303b42ea403f935602343a2400f803a0f340058039001e042c01f8061147606645c68b3d16be1034327882113d22754645876b1992223c11c406180c2070c0cf817b040e06dc4108f950d7227744ea93a922ce267c60e8335066e36fc6f9882501221c5464788e103ed018634586c50fb60184410840d13ae27744ea89e1191630fc631886d1356267c60e8881198619445e28dbf0dc202cc2b480730f6a400c70a89a114f608b4281851f0e2a237447388f91192023c0e6806c80e72d8452f82331992103c08c8bba80c3288c59a8b3f0b92193c41086b90f6a3e544eb89dd13aa459c631899f183a313c19a83370ca2400c11184690406323a01fc10b001e002c339803f147606645c68b3d081a01845a7882113ae322c4f48c3f016619444d08b1320422b849d7849b06a1018659e8821033228ec64580b300e62c4a01fc10b001e02b40f581b7007a002c33980390b7e180c0308d370e2a06740b58c43172e014c10881a71bc20cc403e803f192d01860cf867313aa30746928061034d02b6005810b001e00741e680390d8a1f6c0fa88210ce6178434589d713ba27544ef8c8b015a318c43689ab133e307464c90210ca2000c1c08bc51b7e08e432783790a6208cc35c87b52006385453d874d1046164a119cae314be0b043db41f59042002c00e800f021617841e6868b00e602b64eb8c630ca2278444089d5183a27744cf89ab10da322ca5780ad081a2f146df86e10692296c43b826f1076160c2c286b9200629ec2c9874c815b275460e94af13ae318c328878d13ba267c5118b07167e48e419881790c9e400c4e48823015a11a209bc6170031042e0058039003a040e3be938d01ef121c00c8677026d035685b80190cee075c081829a81a716fc3ad400f803a002c01c86c5023a00bc0078a3b03322e3457d80d516be1724327882113ae275461f8c63135630746278cc90ca2400c29f846900d21b0c4358941107e0ba4069850900762b844fa893b09921afc3a640d581da034e3958b4e801f00e4005801d023a00bc069801d0072002c08e802f002a00e4005801d023a00bc01d80f70a120f3423686c5189630fc4d5800f0e2a20844ea8c1d1986042c99e8af329022bf4337866d107e03542ef86b9046e24ec174874c823b1df42438943012a185cab540f7803a002c01c80ed00c600bc06940638ce6018c318403f843a0c94112928a803b002c345803901ee068c49f882903820ccc0048969133627e407d803f10fe047443e85c909c2137c32881f5124a052c55b86b9191e0074173828b087a293a0e4c859065207220fac0390efa00fc43f8859034600244fc882903ea20fc3d490d705c107d642c844900b2248c4a88329075e072606280168357160c43b411d8ce6178401c81c1007e068c34581a51246408441580db14ea1d7408e814a834b00244fc8909066611240ba90651c8a296a07dc1a3001227e44968405127e24c43288899087236b4370847918fe1efc5dd403f8346101441480ed034a21f449285c90d7213bc06d803e81ef)) (q (ReplayFast.packedGroup 6 0x92c27e880327721e4c06f8f92802b079c1024011801e001c0058011002a0164019805b0796010c03580390016003c0038011002a016402d8033079619ec68680431786027c41089d5183a1e3403987a90df6089457680650eba1f741fb89e9033e069c1988d5a80e720fc31e821080cb2bb44d986e309a607ec3ee405b806600e4005800f000e004400a805900ca016c035cb43124628bc0d1893110560cc4482405b8072002c00780070022005402c867b1786015c0198065078e184c04f882113aa307402d877d0f261e4472580730f521fcc03582810dbe08aa039c1592af6448452e818d0101016e02b8065078e184c04f805b0f521f0c03584ff1bb606ba035d12102c62974071818912be06ea032c4612271016e672957b1b62058c8908a5d01c6063403c855509a61b8c3aa828e806700e4005800f000e004400a80590cf62f0c01780651042005c4eb89d51a1a0f2c4368c1d00b600cc3ae82a3033e0674199948680b71bec3d48dfb021e0dfa019c82113aa1e3400b83cb044a37a40198ddf0d3d00ce087824b06fa4954071807900ee134c10f86e2802f20844ea8c1d0f1a005c3d48dfb1b4a20fa00bc6fb196a08945dc8ddf06d61a7a00ac03919ca325400c8a8b060e40a42a08cb12af635d48868bd9121a0f1400a801700661e4c04c83f48067201c56186e8802f377c00b875d004e00bc82f819f2476067200bcddf0072201c56186e3041200bc12992f10cc90056abd8607020205042fd80df0f260dd2008c007005e002c003800f0072005c33d81d9013e21646728011128610cc00a8d0d0052156c01983c900b6106c8b985bd0ae21e4c2bb406380c60612019c10f08ca29fa008c039002e19ec04681d90322007431e81c302ca06140db80110f2605bc02c819d00d6079c0d3806301b6172c199846d0d1603e40c986bf0d82177c2898033024e1bec07382250bb22ab4463890f039e02da035c67b03b2006c22e810f1a1a11940ab81ba802300e400b808d10b218f40c285cb02ca0ccc00e81b703861b9402c819d00d624244fc872b02d6004486b832903ce069c3d4942306d603e442280e7044a1afc3608623029a2b0447d8291186e0f9a035c0db187e21b407885de80b3027c672835e802f21646728c9500322a2c18390290a8232c4abd86fb1a0e0c846ba84670b7a24343c9818b148a0f2430381010305003e0398017001e001c2e5863d038606640cf817b0cce454c7ca82510faa110422184e50de215cc2c440238b7e18440698e6b00a60ed42ce8de122f201f40ee84b6802f001c0528017004500f6107835a802f001c052800b0b7e005c007800700d6067c0e18603032200f4441819d034e34dc19889d50c7e41cc60e840912fe36fc0664043821e2b9a01ec6030cf6433200bc007014a005c011c0070c7a00f200bc00b0072003c0038017014a008c31e81f88047008c12a85090d8a18f40cf819d036e35ec2e580db0d72275c4ee89d5119e30fc4cf8c1d0c760cd419b83310bbe36fc4bf804312522abc2548c8e802f00e40058007001e005c03581f8802f16fc0fe8e6b09ea006400b8059014b18f40cc40598c7a08440d381b70b96424c1988d52802f1df48c340158cf6076442c8058801f003c0358084801f002c00b8007007201ac0cc80a50072003c0bd86670332005442c842b075603cc19491730f26077c25284a1075e10c40f1406b8c7a001a00bc01700e5016630386a8802f03d40cc803d01ea030c035819f07f20ccc0cc80170142001c005907300b2067433d860303ae041438a816b2042014c231813d019606ea07ac98501870194003408d83b221642df808c80d7005c0058007007201944c28199007a261442c81d90b7e02340cc803b21121aac03581b90efa0e5400a40a58efa0eac00a405982f616fc199907322a6067402c861124f205aa046c67b0c061ab200bc01700e7001c017c63d0345008e2df877d2ad60bdc4038b4902d2006200bc017010a005c4c28022802f005c017800b000e1a2c0d6817b03a6454a00bc02f001600e40038017007601ae2e5806b066626140e1819902f606740f581b70cce036c35c918109de438c2738403080218ec34b406b96424f0c1f8402f8072002c0078603000e00e40328985005d019631e8164805f0ccc2df8199033e074c1fc85cb005e501423c8309037a1a9c32a8c25036e1df4ab58374805f24bc49588f1183a1b9c6d6400f8c0616fc42c90890d4a077c6b4879306420b0a003c00b0072003c035800b000e19dc03281c10346003c039882b018619dc0d181c1001224242028333127e00e406d889906aa24c447d8859003a00bc0ec8c370d56248c6fe85bd0892051c2bd94fb0c6901ce032800b001e001c03981910346070400489f9125a1a2c08c8651011a24c421c90a71bba03d46d6408d807202340eb867703460704004890910b202944e989230b7a2ab411286fb0fe218c41bc815b03622a74766807c80e707040188677034601cc41580c3892224c442c81d914f9001e03281c10072003c0058007018503d68d889db21e9030e0078c9500ca068c00489090016030c49190fb0032339408940c398a62ab2003cc950346070400489f9125a242420286e50d8a1f6c658887d231a248c22492eb1fbe2ab441580f5007624c46fd800718fe259c26a40738b7e) (ReplayFast.packedGroup 6 0x1ae805864f0ca21212032c0010e1a261459440578e1a00060038b8f1a12001c00e800100420e8c5728043808600e2000c255000e2e3c00e868b08da00e441086c513ae27544ef8c3f001230746278c99165a015c57280db0c7a1944000805f16c647f432789f500ca1c4c264888b128204a44658bfc80cb129c2728ff31ae6195407282d1047a506a000c007148620844eb8c6315ca00e43628b17066200ec389882113ae21b48e489d5183a1e3428e81390662194406d89df193227744cf8063116e1ef42c28001101e173c2e686f5045e234410a40019042275c32880db187e177c4b9864f00021132031c5230b12232444481951a55017e1d7845504920bd412f4057800e20844eb8009165a00e45c7801d0c7a015c58b833100b62e544e491fd000e007402c92e680b70eec0f0848d1f6e106c0c740598776045a02bc00700720074021c9a925cd01063378f028077104c41882c10cc900de14a91908067001c0f6401d801a006e3238007165d0036003800b83321c340cd4007800e008400586e5001a090c00d89311742260c1cd87a90f8632544a88991105601048da84612216070200dc007003e0036006800b000e008400d80ff003a008e1d08bc0803b001c010800b001a00cc01c400d80161b940038021001a0744121893114162e841cc839b0f8632544a88991105601048da8c4d08622a8c70e400d803a001c0058021234603fc1cf882b070a008c00681c08047001c00580212346013a00ec0070176002a006c16d21e645f43e48ab88017001c0108385001a010c005882b073e0e6c4a889310652216401c81c9085611fc42c87930316077c00e400b8016010c43e882903460034003802106ba0e1408c8037130624c44a88039004621fc27085c91f2a00ec49280410d722f144f689e718ba26745238c1d21a6323c19a8855212500ee2e4887f1f2a13841ae877d007625a44fc90d318d217ac08180e5038236b43d487bf06fe076c4bd823d017100ee0d180090c7a040c0e040378086001c0068037007620a42ea80fe807700ec0064043801a001c1d18261003e00dc57080070746098400f803710b20ca401083850072072421580b50086091c4fc871321262b5c218818b0755010e22a825a806f21641948007136a008200ec9130b29003605780070746003456e80070746191c0ce400d801a2cdc3238084801b001c010800b03a200e400e82611a9a089428486c5001a07c40bd8187033209b40f581b7040e27ec35c8c2512c2267437a833506860cdc32284e51252177a006c00704c2008493e81d11a9a08f401c94d7001600741558053001a115431e802987da3f548b9816709960382006c00b03ca00344fc864714662d6c5928b7b2a463e5435c90932826279c32890030c9e1a5a00ec77d04c20ca46e580531a9a535c0148187003a18dc01b401d847a356431b801c80533f04014863d006f11543be80951bd655aa014c77d04c2353411e83291b96014ca6b8d59004e0ccc00489f9003a0cf431c82cb0dce1bb45ad883b2301007602f850d00fa154c9dc813a801f275c006c00903d1002e00380210016003c12e800700420e1442c807b10560e7c4a88329018a00e4215800d00ae4aa472f8d69003201f42db943c801f001c1c2800b003e008403d826107462b8401c800d0e262b5a006c5bf0c060eac00880750dbe1492005c0af0016001c00783a315ba18e40ce400b800e0e140108039001e09840e88329003a002c02b861f255205242fc85fb021e48ca005c00700420744130838506520074008800d021e0434005854d010d007611e8d12801b00340a48600802313c427a8595280d003e003802103a2041c0068039070a09842c3800f166e18e4042400f865e0ca408381490c023bc42ca859d09f6163c403879302be1b3a006c1d1004235bc130400b89e23962003c007005e002c00e8011000e18f40bd821122a5002e236800b079a0074008800f0dca001c3ed802f0b9601644108b430cce275c4ea896f183a313c61180fd0a7e11bc29e90711c7a003411b80bf0b5500568018643012e024a005c01d0022001c00a800b177200bc31e8036802b00bc41089d50f1a18f400a400b8016001c014803b005e18f403140298016003c0038011007203242e5863d01350076008800f000e00740148059008632d45d68def029d016631e817a808700bc94389d5183a313c31e817b1f7a389471e4029803a004400380430052004400e800f000e2eb426d863d03a6263c0bd40438c7a074c237817a806f454c0bd402993f6322c31e9287034500760088039001e002c42c80330086007430e802903b2216475e8a7d03664eaa014c01d0016003c00d8007004e00bc4c28062803b00e4005800f00222164019804308ba006c02a85bf20c20074014815d08ca033c01b91a706224eaa00ec00b0072003c00d80330022001c00e805902de009c01780550b9618f40e1817b036e05ac0ce8667018225a47a28e3d01d2136c0e285cb038605940bd81b702d606740ea83331b0e25744678401126a1afc3608173104d016600380390016003c00888590066010c05085bf00360154830801d0ab61e4c161832700fa13442bb4043992a463487d86f90c3a006427e859b23161a92019c01b10b207841d891cb006602840b64033992a006437d86f90b6e))) (q (q (ReplayFast.packedGroup 6 0x2394001806100b50096003882113ae00f44ef8c9913aa307401c80050d162e7c631900b000611b428480ad008e1c9c567806b0c9e23140128bfd200d011e631841521da38c4418403d800e20844ef8c990006275460e89d710da30fc00080390d8a0014345846d16c62b9457f91fd008e27d406d864f0ca22c5c22a803d00ba1214034853d118a250432a8bfd02460394232872b0992129c168403d882600f2013c63d009e009c00a801d1042275c4ea8c6310da30743c6802b00b61474881805100df001c100405b8e4e2baa027c027003a001c58b80478662001c5b18a4323fa208432889d713aa4ea42878c6310da30743c68d1720a21b0a013c007002a0a3400080050076009a021c0070db900ee1d88cb702da43cc12582f52771005600a801d000200ec8d1806f000200148d1803b04aa1a2c2368509168620844eb89d513be318c60e8c99201601ac3278651118a00945fe900715a2010c56c403b8002001c5218b6315ca20844c289d713aa2cb4631886d183a1e346278133162e0cc4077851d156a05e406c803b1a82089466d883d0cda096200ac01d002a000401c80050192468c5a1882113ae27546318c1d00d61c945848043168d005600086e5000e290c5b18821130a275c4ea8b2d18c630743c68133162e011c00a80fc808f001c00080391042275460e878d130a2cb40998b1702f2275c6318b631486001402d8b95200647f4328805c803b007401082610002101c01c401d8c7a00040028047006200740278007173e01be41089d718c6402c4ef8c9913aa30744368b43000a1a2c23682550e4a2c2456b817706620364035864f118a00945fe8128808f18f4023406180d6440c28e85aa808f001430380010072001c0188217008e13fc280943705922e7c1dd831d0939013e003801d162e18f400383311486000401c86c50bc200143458031034a2d4c596804f15ca0b1441080610ca20fdc20989d713aa10c4227845110da26ac60e91c90c9e12142d5872b15fe01bc3d4883d0b061ea4521849511aa08540f981ef0e9a151c5ca406f8df236c4863957b069a4652027c0310c0e085c02384ff0a0250dc16482a114262e7a00ec63d0002001401c8407000e00c45cf4005800200740108005034e001c0cd818708da013c0bd81f1104227544ef8c1d0f1a313c88e898920ce440c41e85890f52251c037818518fa3da41ed8119021101be0bd86e50a1209447a093a8809f001c002801d0002066c027803300af08ec4ea878d183a00840d3833100ad013e0038001000a066c6788032803b001c0028187003a067469b89d5189e3074000835d033611b4833807302f607c4659853d00de013c11b82070a7d01ce00380050336000401c840700cb1c9c0b5401d800a001c0cd801d00671c940c2401d800202ec0008005030e3db4055400f804202c40004005800202ec00e80071042277c64c89d50f1a30744eb8c630066000c0398001000e007441089d7001201941ee80330002001c00e80391042275c004806500aa18e45cf800f0c3602b42978d330b8a0de48c2800480670074003882113aa1e3460e89d710da318c019802b00e7191c5be8b0f16b6440c28e805191ca01ac2d54033803a001c41089d7001227546278001007206d41d88033164a2d6c65b90f302da03941259071277213f42a684bb099e1b6c8b9838d01d500ce0038001036a00e4410805100ea275c004803300e6001c00e8821006618e41d88001036a115465b90f302da4c0c1258685277206f42a683730b4e02745a340758762003c22a8cb702da4c0c06793b90d0a1334097812b29ca2f82039c725163d01961ae8133196a04d459287a91cb9014600e80071042275460e89d710da318c00091a30056191c5be8b0f16b601ac021d1030441007600e82611042007400389d5183a2e7c02180010072007400381b5196213e43d486ff107e20f418184310caa01441e4808b0d0a2a640d4811080a313e46b386830c01010e000801d000e33c45cf401d800e000400e838500422ebc4ba8a78803b007441080010072101c4eb89d518c621b460e878d0056010c02883312206147402b80650e4a2d2a032d00b0c9a419c09885aa80af302c65882250f520dbc41e80e512890146000840726d50076410800119e200e420389d710da002401580430e4a2d2c5848b1f04ca00745a84043800200e420389d710da00ac004800716fa2c5c5968265172a007651f82688003001c0058057003a0004010826107462b8400380428023180c0088216800318f40008037003a000401c805700e62c4c328805116be019400380750faa19bc33680770c9e365c3b9841313d101de61e910280eb0cc45af926b00b62b8469b89d50f1a2f94218805e80e7000401b8007003a00e4032805708aa017c0288b5f00021f54337864f01a2275c631900b0ca2095451d868b08da147c46481cf22f61c944d4802511c62b8202fc7a924d600b676880f6805700ac0168ccc80a3000401b805f00ae2c4c1988a3b00020074345846d04aa01cc57093af01b6105469b89d713aa277c6318c1d193201ac44388c517fa04a4392805080e7015c000801d00b2446202fc0650002007402b863d218a2b8451d868b08da34dc06d89d713aa277c6318c1d1932017c328806b15f623145fe903102462d3c0728603008d) (ReplayFast.packedGroup 6 0x260d180011262282c31e8007122e24fc418806b0eba1d8400789f90012070424380d517f602a2008c0050002003412e8002801b0014003891710521ebc0d18705139600045058931127e000c34581bf01f60704006887d0e1e1c4400889ed13de279c47f89c3183a3ff451088e5001e153c4ab864f0b5200643b983130fd9006646984851c7e0374a3f4011800a000c4148001000e245c3d781a31262282c31e893f1062402c327806b0eba1d843f487e7001e121c98589ff140214c444090a7111e139c336858a801f3ff451088e50b55003600389170f5e068c0008931001627b44f388ff183a20f441f865508621c3c14a887f22b6180c41588830f6e1a9410485b3003246e42fc84f1262a0432005c1a30002282c00388310c7a1d84339800f003500160028011000a002c00089cf001a1c3451d8b13004721ec059401180020042002c00b0002273c0068007148621ec002401b8ce6009404182d12262086c743400b800e002c000801f00362084011800113ae27546458c6320161c3451d8b3d16be193c076402380061a2c0038001171e290c5a091fd16c610340cb401d881e0b042a787b721e9006e00d80370036000c000801d0e1a2cf45658d7b15c1007612a801b00721b14001800113ae318c436800920161c3451d8b3d165210343278651071e4ebc24a8ae1066a235410a87b6803720840038001168210345218b8f00721b141ae800313ae27744ea89e11916318c43689ab0012267c60e888110e6194431e8bc5165a36fc370843107ca193c572805f0f6e0fa441e82c111b2239c2a7808f14bd005649184b30bb62762008c70d167900160008007264e21cc5a04003800e006c1204001800a005401080010006008c8d189508007000400380050006005401091a3134a007401d4005800220a4003891715220004014882b0006005401189510022001c48b80270d8a00841ae85090066070401f802f000900ce414887d0b923e543d7893f03460ccc004896913f2193c29f883f11fa1bac4f6893d12c2291ca2e89f48023000400a8029004625444148007122e2a4400a80210002000c0d1863d002100a600380011052245c5488003000220a40038917004e005401089a90529009e00080071395005600a801d800200ba00ac001002a21fc0038917008200d200ac00100822544019887d0006005401c8007003a2a0401383cd124a245c0d1803d0cde19b40148923066208a432880428053115401d8055005209345ec9438805302b422a90850052392c374403d800200cc43e8041002a00e4003801d1502009c4928917127e068c6b589f918c638ec1fb8047007a248a023c455015a4e4c5d28a0517b2028c72586e280830004019887d0006005401c8007003a2a0401383cd124a068c48b893f0266248c19885c90ca2010443f8a65007a19bc021910313f627e44858c5d1e96318c682864f201626ea021c5c9066224fc0d185ab023e01ac0aa89ed13e63d2c47886c10286031a020c1a30662194412a887d0d8a1b94345893f08da1424064882b01b603bc01e866f0cda01044fd88b512160e44031404184ce268c396403d8c9e146a019c003002a00e40008007003a2a040138917006221fc01980358e522542019c673026600cc05093a305fa4d8c070863480671f4427f863102ce038400c821916c9009e0038001034626940e081752346248a00ec039002a000c00e802722e600cc24380348067009c8b9803d1f6d0076000801d10fa00543728007122e068c4d281c104aa0ccc004890913f2010481788e50122148c47088c12346248c2858fdf017a01fc2f1921c803b00e400a80030d16001c00081a30bc200744d281c1080e069449140158002068c31e8001000e245c41480151521009e3c3854b090e11aa00ac001000e245c00a80271052272c0018033124a010c01f8294808720a435c887d0b9224fc0d183310ca227245238c2513f227b4327866f0cda099c29a403f8002249400381a30ec2142443e85c9122e20a43d786c50d1624fc2368923135220ac0368f9512d226fc4fc848f107e08dc3cd82e90fda089c20a8413068900ce0008007122e005401381c11052272c0018295000b0014019917300fa00f60b08ebb01ed00ce3c382ba804f21f4414893f03460ccc004840513f2010481788e511fa27b447f8a4706aa1aec35e80d714c500560008007122e20a400a8294803b009400e84170c41007601284191c99005600a8001000e245c41489cb0006068c00e882b007a1d844928a910d72036c12a85e10f5e1a2c49f81a308da009c01789230ce60cc401f86510066298448489bf13f2104c836883d10ee15f43278914807b00140178024806708c42278c96804f097c22a8b59099a501a012c67315b500760008007122e20a40018059152100560008007122e20a43d78003034626940e0800902ea27e4491883d107e01c41d78655086220ac12480db14ea18f43b0800f8aa60de2002c7890645000e0578001800202ec00180070336019400080390006001c0cd80050dca09548d181a70662003c0bd882122ce143c4eb89d510da30743c68cc9220602444708015019200ca00ac21303fe07cc11a400f800600040028007033606840194003801e18f400e8015004e010c41089d713aa277c6318c1d0f1a326401e802500de)) (q (ReplayFast.packedGroup 5 0x95c82b892d1256318c60e8bc5201623947fe80128017000c002887d000e245c0008931127e068c65a87a9001607042e4801112d2317463189fb00d6003a005c001000a24c421481a2801300040028931127e068c00186e50012248c51780a710e6089447f80390d8a1bec5e3811a801300140038001122e24c40d18003002a002c4a88729001a21fc0e08f6d001220ac4968eed0342253200ac003000e0122009c77102fe157a006c0070111002e0018007000a068c65a9139060a4e4434681b10c7a18c2004c0050346318c00581c6800b0014003819b0e4e05ac000801f001a05ec41089d5189e1e3460e8207033e00240d380132751002600180110011004e82b80030dca23947fe8847214a1622008ccb5048a2eb46f784db155100360068007000a066c0018725030a33c40d08056801b0014003819b00061c9c392816b175e0612004c001033e000c003816503962a3c6d640058002007c625800d002200140008c63178a1fa400f800910da00ac805882113aa2784645888102fa0132006c00d00120014000801f00261c945848a270045004e0018009000a000400f8cb109f21ea437f8225283206849b5400d80120014000801f000e290c993887b10e5002631e8001003e002400688211916275400280110e4e2bcc50b864f19924404448400d801a00240018007196a09145d68def0706004c1fa8bd9103255bc3a98634802300142068001003e001c5218b631042193c32389e913ae27544f08c8b0ca221b460e8cc9110221cc3708010801b0024000801f0006001c00687270e4a005465a87a9002e0e744c28b1e802f00340028001003e1a8c4109101130a193c3ea8c8b143e19b444840119122110400e4009800600e400380110e4e005c0048b9f0062191c1ee40178002007c00a8003007200046268016802b001c8244011800600e4003800d00122e7c01892f6801b000400f8007130a2cb2002c63d000a001c000801f16821944511800d166a20844eb89d51916318c805804a801b00040028b070006001c5a0872516661c9c5778a2319e200c40a88ad516722cfc1328d36800b000400f8003000e2d043928b330e4e2bbc0028cb5175a2ebc1ce84db166a2b542e48d7320e603949788def17a10026001800700ce0c12002c00700022d04001801f10260ccc1988b1d160e1c9c3928aef166632d41228bad175e37bc1c184db166a03946b94003800200140d1893f126220a400a8005000e245c41487af139600044988003001a0e144c1839b12a220ac008887d0e1e21fc02986111bc20e1c00489e7183a36b441f81c1086208340a281dd00fa087414089e32781) (q (ReplayFast.packedGroup 3 0x1c00289170346000450589310006002401c800d001625444d283150e5221fc057800f13f228046318881178a18f4853847d0eba1d8421881bd024a19dc008400f8002001449881a314160024003800d0072002c057891712a21ca418a89a510fa24fc6f988e51ffa16ac03589f31102429c23e8431037a18f40038001000a245c49f81a312623ff46f988e50b5601ac4f789c30a92256c345887f0006003c41e865500221d8475087ec802300b49c8816703764c6c1fa80450ea6133490c400f800a001c3d4802d1501003601c86c5000a002443e8007122e0004498893f0346000c3728923145e276443988ff1216) (ReplayFast.packedGroup 0 0x14000800713062544010800312620e6c17c882a800f))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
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
  intro h26 h42 h44 h46 h52 h58 h59 h61 h63 h64 h122 h127
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u106 := (R u42 Z2117 42)
  have u110 := (R u46 Z2329 46)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2314630 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2905,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z821 65),Z3886,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u26 Z1486 26),(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u7 Z286 7),Z3339,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1003 u116 116),Z3968,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1616,(R Z2429 u127 127)⟩,⟨⟨Z504,Z3568,Z504,Z504⟩,⟨(R u71 Z1153 71),Z4045,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1789,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3756,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,⟨(R Z1373 u123 123),Z4145,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1971 7),Z2782⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z896 u90 90),Z3912,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1517,Z2276⟩,⟨⟨(R u71 Z312 71),Z3388,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1041,Z3988,Z1041,Z1041⟩,Z1637,Z2479⟩,⟨⟨(R Z549 u44 44),Z3602,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1198,Z4080,Z1198,Z1198⟩,Z1832,(R u52 Z2662 52)⟩,⟨⟨(R u7 Z703 7),Z3792,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u26 Z1390 26),Z2005,Z2802⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z929,Z3930,Z929,Z929⟩,(R u63 Z1543 63),(R u46 Z2337 46)⟩,⟨⟨(R u1 Z382 1),Z3446,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1076 6),Z4006,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u42 Z1701 42),(R u57 Z2506 57)⟩,⟨⟨Z577,Z3641,Z577,Z577⟩,⟨(R u57 Z1235 57),Z4098,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1879,Z2716⟩,⟨⟨Z746,Z3828,Z746,Z746⟩,Z1421,Z2059,Z2829⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z3314 u127 127),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u52 Z960 52),Z3950,(R u52 Z960 52),(R u52 Z960 52)⟩,Z1572,(R u63 Z2390 63)⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3505,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,⟨(R u7 Z1116 7),Z4026,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1754,(R u122 Z2587 122)⟩,⟨⟨Z616,Z3710,Z616,Z616⟩,⟨Z1330,Z4127,Z1330,Z1330⟩,(R u46 (R u6 Z1914 6) 46),Z2755⟩,⟨⟨Z784,Z3864,Z784,Z784⟩,(R Z1451 u61 61),Z2170,(R u52 Z2865 52)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z2909,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z845,Z3898,Z845,Z845⟩,(R u26 Z1492 26),Z2257⟩,⟨⟨(R u7 Z294 7),Z3353,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1009,Z3972,Z1009,Z1009⟩,Z1622,(R Z2434 u127 127)⟩,⟨⟨Z512,Z3574,Z512,Z512⟩,⟨Z1163,Z4065,Z1163,Z1163⟩,Z1799,(R u52 Z2650 52)⟩,⟨⟨(R u70 Z670 70),Z3762,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u26 Z1377 26),Z4150,(R u26 Z1377 26),(R u26 Z1377 26)⟩,(R u7 Z1978 7),Z2786⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3097,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z903,Z3916,Z903,Z903⟩,(R Z1529 u90 90),(R Z2302 u61 61)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3422,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1051 u69 69),Z3992,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1644 1),(R Z2484 u110 110)⟩,⟨⟨(R Z553 u44 44),Z3613,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1207,Z4084,Z1207,Z1207⟩,(R Z1848 u116 116),(R u52 Z2666 52)⟩,⟨⟨(R u71 Z717 71),Z3801,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1394,Z2033,Z2806⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3302,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z937,Z3934,Z937,Z937⟩,(R u63 Z1547 63),(R u46 (R u42 Z2342 42) 46)⟩,⟨⟨(R u65 Z396 65),Z3472,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),Z4010,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1716,(R u52 Z2545 52)⟩,⟨⟨Z583,Z3651,Z583,Z583⟩,⟨(R u26 Z1277 26),Z4104,(R u26 Z1277 26),(R u26 Z1277 26)⟩,Z1884,(R Z2724 u61 61)⟩,⟨⟨Z758,Z3835,Z758,Z758⟩,(R Z1425 u90 90),(R u57 (R u42 Z2067 42) 57),Z2838⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3320,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z972,Z3954,Z972,Z972⟩,(R Z1585 u127 127),(R u63 Z2396 63)⟩,⟨⟨Z478,Z3519,Z478,Z478⟩,⟨(R u7 Z1124 7),Z4030,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1768,(R u52 Z2597 52)⟩,⟨⟨Z625,Z3718,Z625,Z625⟩,⟨Z1339,Z4132,Z1339,Z1339⟩,(R u46 (R u6 Z1925 6) 46),Z2761⟩,⟨⟨Z790,Z3874,Z790,Z790⟩,Z1462,(R (R Z2193 u44 44) u59 59),(R u52 Z2872 52)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2927 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u26 Z860 26),Z3902,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1497,Z2267⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3375,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1019,Z3976,Z1019,Z1019⟩,Z1626,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z521,Z3579,Z521,Z521⟩,⟨Z1176,Z4070,Z1176,Z1176⟩,(R u52 Z1811 52),(R u52 Z2654 52)⟩,⟨⟨Z686,Z3773,Z686,Z686⟩,⟨Z1381,Z4155,Z1381,Z1381⟩,(R u71 Z1993 71),Z2791⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z916,Z3922,Z916,Z916⟩,Z1534,(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3432,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1060 6),Z3998,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1656 1),(R u57 Z2490 57)⟩,⟨⟨Z562,Z3617,Z562,Z562⟩,⟨(R u57 (R u26 Z1220 26) 57),Z4088,(R u57 (R u26 Z1220 26) 57),(R u57 (R u26 Z1220 26) 57)⟩,Z1852,(R u52 Z2673 52)⟩,⟨⟨(R u71 Z726 71),Z3809,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1407,Z2040,(R u63 Z2814 63)⟩⟩,⟨⟨⟨Z164,Z3306,Z164,Z164⟩,⟨Z947,Z3940,Z947,Z947⟩,(R u63 Z1553 63),(R u46 (R u42 Z2348 42) 46)⟩,⟨⟨Z421,Z3488,Z421,Z421⟩,⟨(R u70 Z1097 70),Z4017,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1731,(R u52 Z2553 52)⟩,⟨⟨(R Z601 u5 5),Z3665,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u26 Z1290 26),Z4108,(R u26 Z1290 26),(R u26 Z1290 26)⟩,Z1892,Z2736⟩,⟨⟨Z766,Z3841,Z766,Z766⟩,Z1431,(R u57 Z2076 57),(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3324,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z983,Z3960,Z983,Z983⟩,Z1595,Z2404⟩,⟨⟨Z487,Z3531,Z487,Z487⟩,⟨(R u7 Z1130 7),Z4036,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1774,Z2606⟩,⟨⟨(R u6 Z635 6),Z3724,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1347 u59 59),Z4136,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1944 70),Z2767⟩,⟨⟨(R u1 Z800 1),Z3878,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1478 u125 125),Z2201,Z2888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u122 (R u121 Z2974 121) 122),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z875,Z3906,Z875,Z875⟩,Z1509,(R Z2271 u106 106)⟩,⟨⟨(R u71 Z308 71),Z3382,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1032,Z3982,Z1032,Z1032⟩,Z1633,Z2469⟩,⟨⟨Z527,Z3591,Z527,Z527⟩,⟨Z1186,Z4074,Z1186,Z1186⟩,Z1826,(R u52 Z2658 52)⟩,⟨⟨(R u7 Z695 7),Z3780,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u26 Z1386 26),Z4160,(R u26 Z1386 26),(R u26 Z1386 26)⟩,(R u71 Z2000 71),Z2796⟩⟩,⟨⟨⟨Z88,(R (R Z3208 u110 110) u125 125),Z88,Z88⟩,⟨Z924,Z3926,Z924,Z924⟩,(R u63 Z1538 63),(R u46 Z2332 46)⟩,⟨⟨Z368,Z3439,Z368,Z368⟩,⟨(R u6 Z1069 6),Z4002,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1679 65),(R u57 Z2499 57)⟩,⟨⟨Z570,Z3629,Z570,Z570⟩,⟨(R u57 Z1229 57),Z4094,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1869,Z2707⟩,⟨⟨(R u71 Z732 71),Z3823,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1411,Z2048,(R u63 Z2820 63)⟩⟩,⟨⟨⟨Z190,Z3310,Z190,Z190⟩,⟨Z954,Z3944,Z954,Z954⟩,Z1563,(R u63 Z2385 63)⟩,⟨⟨(R u26 Z433 26),Z3498,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u70 Z1103 70),Z4022,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1745 u106 106),(R Z2566 u58 58)⟩,⟨⟨Z609,Z3690,Z609,Z609⟩,⟨(R (R u26 Z1294 26) u58 58),Z4123,(R (R u26 Z1294 26) u58 58),(R (R u26 Z1294 26) u58 58)⟩,(R Z1902 u69 69),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z775,Z3860,Z775,Z775⟩,Z1440,(R u57 Z2083 57),(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3331,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z999 u116 116),Z3964,(R Z999 u116 116),(R Z999 u116 116)⟩,(R Z1610 u64 64),Z2413⟩,⟨⟨Z496,Z3550,Z496,Z496⟩,⟨(R u71 Z1146 71),Z4041,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1780,(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨(R u6 Z644 6),Z3746,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1365,Z4141,Z1365,Z1365⟩,Z1958,Z2776⟩,⟨⟨(R u1 Z808 1),Z3882,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u26 Z1482 26),(R (R Z2217 u105 105) u123 123),Z2895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z2906 u116 116),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z824 65),Z3895,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u26 Z1487 26),Z2254⟩,⟨⟨(R u7 Z287 7),Z3341,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1004,Z3969,Z1004,Z1004⟩,Z1619,(R Z2431 u127 127)⟩,⟨⟨Z506,Z3569,Z506,Z506⟩,⟨(R u71 Z1155 71),Z4046,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1794,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z661 70),Z3757,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4147,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u7 Z1973 7),Z2783⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u122 Z3090 122),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z897 u90 90),Z3913,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1522,(R u46 Z2280 46)⟩,⟨⟨(R u71 Z313 71),Z3390,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1043,Z3989,Z1043,Z1043⟩,Z1638,Z2481⟩,⟨⟨(R Z550 u44 44),Z3606,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1200,Z4081,Z1200,Z1200⟩,Z1834,(R u52 Z2663 52)⟩,⟨⟨(R u7 Z704 7),Z3793,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u26 Z1391 26),Z2011,Z2803⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z931,Z3931,Z931,Z931⟩,(R u63 Z1544 63),(R u46 Z2339 46)⟩,⟨⟨(R u1 Z383 1),Z3469,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1077 6),Z4007,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u42 Z1704 42),Z2511⟩,⟨⟨Z578,Z3642,Z578,Z578⟩,⟨(R u26 Z1272 26),Z4099,(R u26 Z1272 26),(R u26 Z1272 26)⟩,Z1880,Z2719⟩,⟨⟨Z749,Z3829,Z749,Z749⟩,(R Z1422 u90 90),Z2060,Z2833⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3317,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u52 Z964 52),Z3951,(R u52 Z964 52),(R u52 Z964 52)⟩,(R Z1582 u127 127),(R u63 Z2392 63)⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z3509,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,⟨(R u7 Z1118 7),Z4027,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1757,(R (R Z2590 u113 113) u116 116)⟩,⟨⟨Z618,Z3713,Z618,Z618⟩,⟨Z1333,Z4128,Z1333,Z1333⟩,(R u6 Z1915 6),Z2758⟩,⟨⟨Z786,Z3866,Z786,Z786⟩,(R Z1452 u61 61),Z2183,(R u52 Z2866 52)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z2910 u116 116),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u26 Z847 26),Z3899,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u26 Z1493 26),Z2258⟩,⟨⟨(R u7 Z295 7),Z3359,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1013,Z3973,Z1013,Z1013⟩,Z1623,Z2435⟩,⟨⟨Z513,Z3575,Z513,Z513⟩,⟨Z1168,Z4067,Z1168,Z1168⟩,(R u52 Z1802 52),(R u52 Z2651 52)⟩,⟨⟨(R u70 Z673 70),Z3763,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u26 Z1378 26),Z4151,(R u26 Z1378 26),(R u26 Z1378 26)⟩,Z1979,Z2787⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3103 u116 116) u123 123),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z907,Z3919,Z907,Z907⟩,(R Z1530 u90 90),Z2317⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3424,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1053 u69 69),Z3995,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1647 1),(R Z2485 u110 110)⟩,⟨⟨Z558,Z3614,Z558,Z558⟩,⟨Z1210,Z4085,Z1210,Z1210⟩,(R Z1849 u116 116),(R u52 Z2667 52)⟩,⟨⟨(R u71 Z720 71),Z3803,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1395,Z2034,Z2807⟩⟩,⟨⟨⟨Z141,Z3303,Z141,Z141⟩,⟨Z939,Z3935,Z939,Z939⟩,(R u63 Z1549 63),(R u46 Z2343 46)⟩,⟨⟨(R u65 Z399 65),Z3475,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),Z4011,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1720,Z2547⟩,⟨⟨Z590,Z3653,Z590,Z590⟩,⟨(R u26 Z1281 26),Z4105,(R u26 Z1281 26),(R u26 Z1281 26)⟩,Z1886,(R Z2725 u61 61)⟩,⟨⟨Z760,Z3837,Z760,Z760⟩,(R Z1427 u90 90),(R u57 (R u42 Z2070 42) 57),Z2839⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3321,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z978,Z3955,Z978,Z978⟩,(R Z1586 u127 127),(R u63 Z2398 63)⟩,⟨⟨Z480,Z3521,Z480,Z480⟩,⟨(R u7 Z1126 7),Z4033,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1769,(R u52 Z2598 52)⟩,⟨⟨(R Z627 u69 69),Z3719,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1344 u59 59),Z4133,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1935 70),Z2762⟩,⟨⟨Z792,Z3875,Z792,Z792⟩,Z1468,(R (R Z2194 u44 44) u59 59),(R u52 Z2878 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2928 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 Z863 26),Z3903,(R u26 Z863 26),(R u26 Z863 26)⟩,(R u26 Z1499 26),Z2268⟩,⟨⟨(R u71 Z301 71),Z3376,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1022,Z3979,Z1022,Z1022⟩,Z1627,Z2466⟩,⟨⟨Z522,Z3583,Z522,Z522⟩,⟨Z1178,Z4071,Z1178,Z1178⟩,(R u52 Z1815 52),(R u52 Z2655 52)⟩,⟨⟨(R u7 Z688 7),Z3775,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1382,Z4156,Z1382,Z1382⟩,(R u71 Z1994 71),Z2792⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u122 Z3195 122),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z919,Z3923,Z919,Z919⟩,Z1535,(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3433,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1063 6),Z3999,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1661,(R u57 Z2493 57)⟩,⟨⟨Z563,Z3619,Z563,Z563⟩,⟨(R u57 (R u26 Z1223 26) 57),Z4090,(R u57 (R u26 Z1223 26) 57),(R u57 (R u26 Z1223 26) 57)⟩,Z1860,Z2700⟩,⟨⟨(R u71 Z727 71),Z3811,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1408,Z2042,(R u63 Z2815 63)⟩⟩,⟨⟨⟨Z187,Z3307,Z187,Z187⟩,⟨Z950,Z3941,Z950,Z950⟩,Z1555,(R u46 Z2353 46)⟩,⟨⟨(R u26 Z424 26),Z3489,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u70 Z1099 70),Z4018,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1741 u106 106),(R u52 Z2554 52)⟩,⟨⟨(R Z602 u5 5),Z3670,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R u26 Z1291 26) u58 58),Z4109,(R (R u26 Z1291 26) u58 58),(R (R u26 Z1291 26) u58 58)⟩,Z1895,Z2742⟩,⟨⟨Z768,Z3854,Z768,Z768⟩,Z1433,(R u57 Z2078 57),(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3325,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z988,Z3961,Z988,Z988⟩,Z1601,Z2409⟩,⟨⟨Z490,Z3545,Z490,Z490⟩,⟨(R u71 Z1139 71),Z4038,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1775,Z2607⟩,⟨⟨(R u6 Z638 6),Z3733,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1348 u59 59),Z4137,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u70 Z1947 70),Z2768⟩,⟨⟨(R u1 Z802 1),Z3879,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1479 u89 89) u125 125),Z2203,Z2889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u122 (R u121 Z2977 121) 122),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z878,Z3909,Z878,Z878⟩,Z1510,(R Z2272 u106 106)⟩,⟨⟨(R u71 Z309 71),Z3384,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1035,Z3985,Z1035,Z1035⟩,Z1634,Z2470⟩,⟨⟨Z528,Z3593,Z528,Z528⟩,⟨Z1191,Z4075,Z1191,Z1191⟩,Z1827,(R u52 Z2659 52)⟩,⟨⟨(R u7 Z697 7),Z3786,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u26 Z1387 26),Z4162,(R u26 Z1387 26),(R u26 Z1387 26)⟩,(R u71 Z2002 71),Z2797⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u63 Z3231 63),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z925,Z3927,Z925,Z925⟩,Z1539,(R u46 (R u42 Z2334 42) 46)⟩,⟨⟨(R u1 Z370 1),Z3441,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1071 6),Z4003,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1687 u105 105) u113 113),(R u57 Z2502 57)⟩,⟨⟨Z574,Z3632,Z574,Z574⟩,⟨(R u57 Z1231 57),Z4095,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1874 u5 5),Z2710⟩,⟨⟨Z735,Z3824,Z735,Z735⟩,Z1418,Z2049,(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3311 u127 127),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u52 Z955 52),Z3945,(R u52 Z955 52),(R u52 Z955 52)⟩,Z1565,Z2387⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z3500,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,⟨Z1105,Z4023,Z1105,Z1105⟩,Z1746,(R u122 Z2584 122)⟩,⟨⟨Z610,Z3696,Z610,Z610⟩,⟨(R (R u26 Z1295 26) u58 58),Z4124,(R (R u26 Z1295 26) u58 58),(R (R u26 Z1295 26) u58 58)⟩,(R Z1904 u69 69),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z777,Z3861,Z777,Z777⟩,Z1442,(R u46 (R u42 Z2124 42) 46),Z2859⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3333,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1000 u116 116),Z3965,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R Z1612 u64 64),Z2415⟩,⟨⟨Z500,Z3563,Z500,Z500⟩,⟨(R u71 Z1148 71),Z4042,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1783,(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨(R u6 Z647 6),Z3749,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4142,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u7 Z1965 7),Z2779⟩,⟨⟨(R u1 Z809 1),Z3883,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1483,(R (R Z2219 u105 105) u123 123),Z2899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z2907 u116 116),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z830 65),Z3896,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u26 Z1488 26),Z2255⟩,⟨⟨(R u7 Z292 7),Z3351,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1006,Z3970,Z1006,Z1006⟩,Z1620,(R Z2432 u127 127)⟩,⟨⟨Z507,Z3570,Z507,Z507⟩,⟨(R u71 Z1156 71),Z4063,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1795,(R u52 Z2648 52)⟩,⟨⟨(R u70 Z664 70),Z3758,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1375,Z4148,Z1375,Z1375⟩,(R u7 Z1976 7),Z2784⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u122 Z3091 122),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z898,Z3914,Z898,Z898⟩,Z1523,(R u46 Z2283 46)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3408,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1045,Z3990,Z1045,Z1045⟩,Z1639,(R Z2482 u110 110)⟩,⟨⟨(R Z551 u44 44),Z3608,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1202,Z4082,Z1202,Z1202⟩,(R Z1846 u116 116),(R u52 Z2664 52)⟩,⟨⟨(R u7 Z706 7),Z3795,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1392,Z2016,Z2804⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z933,Z3932,Z933,Z933⟩,Z1545,(R u46 (R u42 Z2340 42) 46)⟩,⟨⟨(R u1 Z386 1),Z3470,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1079,Z4008,Z1079,Z1079⟩,(R u42 Z1707 42),Z2541⟩,⟨⟨Z579,Z3644,Z579,Z579⟩,⟨(R u26 Z1274 26),Z4100,(R u26 Z1274 26),(R u26 Z1274 26)⟩,Z1881,(R Z2721 u61 61)⟩,⟨⟨Z751,Z3830,Z751,Z751⟩,(R Z1423 u90 90),Z2061,Z2835⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3318,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u52 Z966 52),Z3952,(R u52 Z966 52),(R u52 Z966 52)⟩,(R Z1583 u127 127),Z2393⟩,⟨⟨Z474,Z3512,Z474,Z474⟩,⟨(R u7 Z1120 7),Z4028,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1760,Z2594⟩,⟨⟨Z619,Z3715,Z619,Z619⟩,⟨Z1334,Z4129,Z1334,Z1334⟩,(R u46 (R u6 Z1920 6) 46),Z2759⟩,⟨⟨Z787,Z3868,Z787,Z787⟩,(R Z1453 u61 61),Z2185,Z2869⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z2911 u116 116),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u26 Z854 26),Z3900,(R u26 Z854 26),(R u26 Z854 26)⟩,(R u26 Z1494 26),Z2259⟩,⟨⟨(R u7 Z296 7),Z3372,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1015,Z3974,Z1015,Z1015⟩,Z1624,(R u46 Z2437 46)⟩,⟨⟨Z516,Z3577,Z516,Z516⟩,⟨Z1172,Z4068,Z1172,Z1172⟩,Z1803,(R u52 Z2652 52)⟩,⟨⟨(R u70 Z676 70),Z3765,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u26 Z1379 26),Z4153,(R u26 Z1379 26),(R u26 Z1379 26)⟩,(R u71 Z1988 71),Z2788⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3158,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z909,Z3920,Z909,Z909⟩,(R Z1532 u90 90),(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3425,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1054 u69 69),Z3996,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1650 1),Z2486⟩,⟨⟨Z559,Z3615,Z559,Z559⟩,⟨Z1212,Z4086,Z1212,Z1212⟩,(R Z1850 u116 116),(R u52 Z2671 52)⟩,⟨⟨(R u71 Z721 71),Z3805,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1400,Z2038,(R u63 Z2808 63)⟩⟩,⟨⟨⟨Z161,Z3304,Z161,Z161⟩,⟨Z942,Z3936,Z942,Z942⟩,(R u63 Z1550 63),(R u46 Z2345 46)⟩,⟨⟨(R u65 Z405 65),Z3483,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1093 70),Z4012,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1722,Z2548⟩,⟨⟨Z596,Z3661,Z596,Z596⟩,⟨(R u26 Z1283 26),Z4106,(R u26 Z1283 26),(R u26 Z1283 26)⟩,Z1889,(R Z2726 u61 61)⟩,⟨⟨Z761,Z3839,Z761,Z761⟩,Z1428,(R u57 (R u42 Z2072 42) 57),Z2844⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3322,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z979,Z3956,Z979,Z979⟩,Z1587,(R u63 Z2399 63)⟩,⟨⟨Z481,Z3522,Z481,Z481⟩,⟨(R u7 Z1127 7),Z4034,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1771,(R u52 Z2600 52)⟩,⟨⟨(R Z628 u69 69),Z3721,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1345 u59 59),Z4134,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1938 70),Z2764⟩,⟨⟨(R u1 Z795 1),Z3876,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2195 u44 44) u59 59),(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z868,Z3904,Z868,Z868⟩,(R u26 Z1500 26),Z2269⟩,⟨⟨(R u71 Z302 71),Z3378,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1025 u5 5),Z3980,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1628,Z2467⟩,⟨⟨Z525,Z3585,Z525,Z525⟩,⟨Z1181,Z4072,Z1181,Z1181⟩,(R u52 Z1818 52),(R u52 Z2656 52)⟩,⟨⟨(R u7 Z691 7),Z3776,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1383,Z4158,Z1383,Z1383⟩,(R u71 Z1997 71),Z2793⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u122 Z3197 122),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z921,Z3924,Z921,Z921⟩,Z1536,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3434,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1065 6),Z4000,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1670 65),(R u57 Z2496 57)⟩,⟨⟨Z567,Z3620,Z567,Z567⟩,⟨(R u57 (R u26 Z1225 26) 57),Z4092,(R u57 (R u26 Z1225 26) 57),(R u57 (R u26 Z1225 26) 57)⟩,Z1864,Z2701⟩,⟨⟨(R u71 Z729 71),Z3816,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1409,Z2043,(R u63 Z2817 63)⟩⟩,⟨⟨⟨Z188,Z3308,Z188,Z188⟩,⟨Z951,Z3942,Z951,Z951⟩,Z1561,Z2382⟩,⟨⟨(R u42 Z425 42),Z3491,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u70 Z1100 70),Z4019,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1743 u106 106),(R u52 Z2557 52)⟩,⟨⟨(R Z604 u5 5),Z3686,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R (R u26 Z1292 26) u58 58),Z4110,(R (R u26 Z1292 26) u58 58),(R (R u26 Z1292 26) u58 58)⟩,(R Z1900 u69 69),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z771,Z3858,Z771,Z771⟩,Z1434,(R u57 Z2080 57),(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3327,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z994,Z3962,Z994,Z994⟩,Z1608,Z2410⟩,⟨⟨Z493,Z3546,Z493,Z493⟩,⟨(R u71 Z1142 71),Z4039,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1777,(R Z2620 u59 59)⟩,⟨⟨(R u6 Z641 6),Z3735,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1353,Z4138,Z1353,Z1353⟩,(R u70 Z1950 70),Z2770⟩,⟨⟨(R u1 Z804 1),Z3880,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1480 u89 89) u125 125),Z2205,Z2893⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u122 (R (R Z2998 u90 90) u106 106) 122),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z884,Z3910,Z884,Z884⟩,Z1511,(R Z2273 u106 106)⟩,⟨⟨(R u71 Z310 71),Z3385,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1037,Z3986,Z1037,Z1037⟩,Z1635,Z2471⟩,⟨⟨Z530,Z3594,Z530,Z530⟩,⟨Z1194,Z4077,Z1194,Z1194⟩,Z1829,(R u52 Z2660 52)⟩,⟨⟨(R u7 Z700 7),Z3787,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u26 Z1388 26),Z4163,(R u26 Z1388 26),(R u26 Z1388 26)⟩,(R u71 Z2003 71),Z2800⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,Z3928,Z926,Z926⟩,Z1540,(R u46 (R u42 Z2335 42) 46)⟩,⟨⟨(R u1 Z373 1),Z3443,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1073 6),Z4004,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1693,(R u57 Z2503 57)⟩,⟨⟨Z575,Z3633,Z575,Z575⟩,⟨(R u57 Z1232 57),Z4096,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1875 u5 5),Z2712⟩,⟨⟨Z739,Z3825,Z739,Z739⟩,Z1419,Z2051,(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3312 u127 127),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z957,Z3946,Z957,Z957⟩,Z1566,(R u63 Z2388 63)⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z3501,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,⟨Z1110,Z4024,Z1110,Z1110⟩,Z1748,(R u122 Z2585 122)⟩,⟨⟨Z612,Z3707,Z612,Z612⟩,⟨Z1322,Z4125,Z1322,Z1322⟩,Z1905,Z2753⟩,⟨⟨Z778,Z3862,Z778,Z778⟩,Z1445,(R u46 (R u42 Z2135 42) 46),(R u52 Z2860 52)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3335,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1001 u116 116),Z3966,(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R Z1613 u64 64),Z2419⟩,⟨⟨Z501,Z3564,Z501,Z501⟩,⟨(R u71 Z1150 71),Z4043,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1784,(R (R Z2643 u113 113) u116 116)⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3750,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4143,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u7 Z1967 7),Z2780⟩,⟨⟨(R u1 Z811 1),Z3884,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1484,(R (R Z2220 u105 105) u123 123),Z2900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z2908 u116 116),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3897,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1490,Z2256⟩,⟨⟨(R u7 Z293 7),Z3352,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1008,Z3971,Z1008,Z1008⟩,Z1621,(R Z2433 u127 127)⟩,⟨⟨Z510,Z3572,Z510,Z510⟩,⟨Z1158,Z4064,Z1158,Z1158⟩,Z1798,(R u52 Z2649 52)⟩,⟨⟨(R u70 Z667 70),Z3760,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u26 Z1376 26),Z4149,(R u26 Z1376 26),(R u26 Z1376 26)⟩,(R u7 Z1977 7),Z2785⟩⟩,⟨⟨⟨Z35,(R u122 Z3094 122),Z35,Z35⟩,⟨Z900,Z3915,Z900,Z900⟩,(R Z1528 u90 90),Z2289⟩,⟨⟨Z315,Z3410,Z315,Z315⟩,⟨Z1048,Z3991,Z1048,Z1048⟩,Z1640,(R Z2483 u110 110)⟩,⟨⟨(R Z552 u44 44),Z3610,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1204,Z4083,Z1204,Z1204⟩,Z1847,(R u52 Z2665 52)⟩,⟨⟨(R u71 Z714 71),Z3800,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1393,Z2028,Z2805⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3301,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,Z3933,Z935,Z935⟩,Z1546,(R u46 (R u42 Z2341 42) 46)⟩,⟨⟨Z391,Z3471,Z391,Z391⟩,⟨(R u70 Z1086 70),Z4009,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u42 Z1710 42),(R u52 Z2544 52)⟩,⟨⟨Z580,Z3645,Z580,Z580⟩,⟨(R u26 Z1275 26),Z4103,(R u26 Z1275 26),(R u26 Z1275 26)⟩,Z1883,(R Z2722 u61 61)⟩,⟨⟨Z755,Z3833,Z755,Z755⟩,(R Z1424 u90 90),Z2062,Z2836⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3319,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u52 Z969 52),Z3953,(R u52 Z969 52),(R u52 Z969 52)⟩,(R Z1584 u127 127),(R u63 Z2394 63)⟩,⟨⟨Z477,Z3517,Z477,Z477⟩,⟨(R u7 Z1122 7),Z4029,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1763,(R u52 Z2595 52)⟩,⟨⟨Z622,Z3716,Z622,Z622⟩,⟨Z1336,Z4130,Z1336,Z1336⟩,(R u46 (R u6 Z1923 6) 46),Z2760⟩,⟨⟨Z789,Z3873,Z789,Z789⟩,(R Z1454 u61 61),(R (R Z2191 u44 44) u59 59),(R u52 Z2871 52)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z2926 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u26 Z856 26),Z3901,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1496,Z2266⟩,⟨⟨(R u7 Z297 7),Z3373,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1017,Z3975,Z1017,Z1017⟩,Z1625,(R u46 Z2439 46)⟩,⟨⟨Z519,Z3578,Z519,Z519⟩,⟨Z1174,Z4069,Z1174,Z1174⟩,(R u52 Z1805 52),(R u52 Z2653 52)⟩,⟨⟨(R Z682 u110 110),Z3769,(R Z682 u110 110),(R Z682 u110 110)⟩,⟨Z1380,Z4154,Z1380,Z1380⟩,(R u71 Z1991 71),Z2790⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u46 Z3178 46),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z913,Z3921,Z913,Z913⟩,(R Z1533 u90 90),(R (R Z2324 u105 105) u110 110)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3427,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1057,Z3997,Z1057,Z1057⟩,(R u1 Z1653 1),(R Z2487 u110 110)⟩,⟨⟨Z560,Z3616,Z560,Z560⟩,⟨Z1213,Z4087,Z1213,Z1213⟩,(R Z1851 u116 116),(R u52 Z2672 52)⟩,⟨⟨(R u71 Z723 71),Z3806,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1406,Z2039,(R u63 Z2811 63)⟩⟩,⟨⟨⟨Z163,Z3305,Z163,Z163⟩,⟨Z945,Z3939,Z945,Z945⟩,(R u63 Z1552 63),(R u46 (R u42 Z2346 42) 46)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3486,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1095 70),Z4015,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1725,Z2551⟩,⟨⟨Z599,Z3663,Z599,Z599⟩,⟨(R u26 Z1286 26),Z4107,(R u26 Z1286 26),(R u26 Z1286 26)⟩,Z1890,Z2729⟩,⟨⟨Z763,Z3840,Z763,Z763⟩,Z1430,(R u57 (R u42 Z2074 42) 57),Z2845⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3323,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z982,Z3959,Z982,Z982⟩,Z1590,(R u63 Z2401 63)⟩,⟨⟨Z484,Z3524,Z484,Z484⟩,⟨(R u7 Z1129 7),Z4035,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1773,(R u52 Z2601 52)⟩,⟨⟨Z633,Z3722,Z633,Z633⟩,⟨(R Z1346 u59 59),Z4135,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1941 70),Z2766⟩,⟨⟨(R u1 Z798 1),Z3877,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1477 u89 89) u125 125),(R Z2196 u59 59),Z2887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u122 (R u121 Z2973 121) 122),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z872,Z3905,Z872,Z872⟩,Z1505,(R Z2270 u106 106)⟩,⟨⟨(R u71 Z303 71),Z3380,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1027 u5 5),Z3981,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1630,Z2468⟩,⟨⟨Z526,Z3589,Z526,Z526⟩,⟨Z1184,Z4073,Z1184,Z1184⟩,(R Z1821 u44 44),(R u52 Z2657 52)⟩,⟨⟨(R u7 Z694 7),Z3778,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1385,Z4159,Z1385,Z1385⟩,(R u71 Z1999 71),Z2794⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u122 Z3202 122),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z922,Z3925,Z922,Z922⟩,Z1537,(R u46 (R u42 Z2330 42) 46)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3437,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1067 6),Z4001,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1673 65),(R u57 Z2497 57)⟩,⟨⟨Z569,Z3623,Z569,Z569⟩,⟨(R u57 (R u26 Z1226 26) 57),Z4093,(R u57 (R u26 Z1226 26) 57),(R u57 (R u26 Z1226 26) 57)⟩,Z1866,Z2704⟩,⟨⟨(R u71 Z730 71),Z3817,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1410,Z2045,Z2818⟩⟩,⟨⟨⟨Z189,Z3309,Z189,Z189⟩,⟨Z952,Z3943,Z952,Z952⟩,Z1562,Z2383⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z3495,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,⟨(R u70 Z1102 70),Z4020,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1744 u106 106),Z2560⟩,⟨⟨Z607,Z3689,Z607,Z607⟩,⟨(R (R u26 Z1293 26) u58 58),Z4111,(R (R u26 Z1293 26) u58 58),(R (R u26 Z1293 26) u58 58)⟩,(R Z1901 u69 69),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z772,Z3859,Z772,Z772⟩,Z1436,(R u57 Z2081 57),(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3328,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z998,Z3963,Z998,Z998⟩,(R Z1609 u64 64),Z2412⟩,⟨⟨Z495,Z3547,Z495,Z495⟩,⟨(R u71 Z1144 71),Z4040,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1778,Z2639⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3739,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,⟨Z1356,Z4140,Z1356,Z1356⟩,(R Z1952 u110 110),Z2771⟩,⟨⟨(R u1 Z806 1),Z3881,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1481,Z2214,Z2894⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3052,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z892 u90 90),Z3911,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1516,(R Z2275 u106 106)⟩,⟨⟨(R u71 Z311 71),Z3386,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1039,Z3987,Z1039,Z1039⟩,Z1636,Z2478⟩,⟨⟨Z533,Z3596,Z533,Z533⟩,⟨Z1196,Z4078,Z1196,Z1196⟩,Z1830,(R u52 Z2661 52)⟩,⟨⟨(R u7 Z701 7),Z3789,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u26 Z1389 26),Z4165,(R u26 Z1389 26),(R u26 Z1389 26)⟩,(R u71 Z2004 71),Z2801⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,Z3929,Z928,Z928⟩,(R u63 Z1541 63),(R u46 (R u42 Z2336 42) 46)⟩,⟨⟨(R u1 Z379 1),Z3445,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1074 6),Z4005,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u42 Z1695 42),(R u57 Z2505 57)⟩,⟨⟨Z576,Z3635,Z576,Z576⟩,⟨(R u57 Z1234 57),Z4097,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1876 u5 5),Z2713⟩,⟨⟨Z745,Z3827,Z745,Z745⟩,Z1420,Z2054,(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3313 u127 127),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u52 Z958 52),Z3949,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1571,Z2389⟩,⟨⟨Z448,Z3503,Z448,Z448⟩,⟨(R u7 Z1113 7),Z4025,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1751,Z2586⟩,⟨⟨Z613,Z3708,Z613,Z613⟩,⟨Z1328,Z4126,Z1328,Z1328⟩,(R u6 Z1912 6),Z2754⟩,⟨⟨Z781,Z3863,Z781,Z781⟩,(R Z1450 u61 61),(R (R (R u42 Z2141 42) u44 44) u58 58),Z2863⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3337,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1002 u116 116),Z3967,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1615,Z2421⟩,⟨⟨Z503,Z3566,Z503,Z503⟩,⟨(R u71 Z1152 71),Z4044,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1786,(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3754,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4144,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u7 Z1968 7),Z2781⟩,⟨⟨Z814,Z3885,Z814,Z814⟩,Z1485,(R Z2221 u123 123),Z2901⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314630 ok2314630)
