import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2456956 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 130307900350637) (lf 155653) (lf 155653)) (node (lf 55528357437477) (lf 3539285) (lf 55528357437477) (lf 55528357437477)) (node (lf 33539064504349) (lf 119860995244116) (lf 33539064504349) (lf 33539064504349)) (lf 52232641470535)) (node (node (lf 1433745) (lf 135255098540210) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034107016) (lf 3359103) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 35738221944865) (lf 68725987057749)) (node (node (lf 2080579607) (lf 8389599297) (lf 2080579607) (lf 2080579607)) (node (lf 35737416605737) (lf 14227767303) (lf 35737416605737) (lf 35737416605737)) (lf 98531217821735768159698950) (lf 7181459491)) (node (node (lf 14832378013) (lf 3375401) (lf 14832378013) (lf 14832378013)) (node (lf 8120639541) (lf 136349643374616) (lf 8120639541) (lf 8120639541)) (lf 5302214727) (lf 66527500755045))) (node (node (node (lf 1089541) (lf 69826438324271) (lf 1089541) (lf 1089541)) (node (lf 8412526037914533249156) (lf 3514795) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 103916399665309) (lf 14630518874) (lf 103916399665309) (lf 103916399665309)) (lf 135804250415255)) (node (node (lf 1450129) (lf 136905708208312) (lf 1450129) (lf 1450129)) (node (lf 837765199746654370) (lf 10200743941) (lf 837765199746654370) (lf 837765199746654370)) (lf 869299194036617376) (lf 1135028616763637916)) (node (node (lf 10330428900450345598996) (lf 3449251) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3557187619) (lf 16912449543) (lf 3557187619) (lf 3557187619)) (lf 12101532526851584983048) (lf 59930430971941)) (node (node (lf 10805829783) (lf 3473717) (lf 10805829783) (lf 10805829783)) (node (lf 94300641436780481642561560) (lf 139649252048936) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (lf 8781650092566125297862) (lf 16712016101))) (node (node (node (lf 1368199) (lf 140203773485263) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 3441003) (lf 127005338427555) (lf 127005338427555)) (node (lf 9298023808193998979228) (lf 138553766936676) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 136354006204568)) (node (node (lf 12013756563) (lf 8389501021) (lf 12013756563) (lf 12013756563)) (node (lf 11611234469) (lf 14630469637) (lf 11611234469) (lf 11611234469)) (lf 14161633475) (lf 69825364418639)) (node (node (lf 32437539397651) (lf 3244303) (lf 32437539397651) (lf 32437539397651)) (node (lf 11363464596172608782356) (lf 14227767313) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129206509461699) (lf 1062977070778040484)) (node (node (lf 87046201075363972919820304) (lf 3277117) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1531963) (lf 116560715481146) (lf 1531963) (lf 1531963)) (lf 6107586627) (lf 109412288167125515646877738))) (node (node (node (lf 1286289) (lf 130857723101360) (lf 1286289) (lf 1286289)) (node (lf 89464347790445215167578120) (lf 3539315) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 140200686117051) (lf 122610245001371)) (node (node (lf 99516071190675) (lf 140204310388927) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243499) (lf 139271) (lf 4228243499) (lf 4228243499)) (lf 125908377247941) (lf 6510338129)) (node (node (lf 981871590655615122) (lf 3195163) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 846777897163456660) (lf 16912449553) (lf 846777897163456660) (lf 846777897163456660)) (lf 7315497029) (lf 13208364209366475784230)) (node (node (lf 11208532131) (lf 3375433) (lf 11208532131) (lf 11208532131)) (node (lf 103916399583387) (lf 126456722931776) (lf 103916399583387) (lf 103916399583387)) (lf 1531274456545771540) (lf 1941613)))) (node (node (node (node (lf 548883) (lf 15906676941) (lf 548883) (lf 548883)) (node (lf 95119098552483) (lf 3473751) (lf 95119098552483) (lf 95119098552483)) (node (lf 35738221977645) (lf 128657088397396) (lf 35738221977645) (lf 35738221977645)) (lf 1540282755446358086)) (node (node (lf 1695879) (lf 17114783975) (lf 1695879) (lf 1695879)) (node (lf 58827831861283) (lf 3473791) (lf 58827831861283) (lf 58827831861283)) (lf 106115691421873) (lf 68725718556749)) (node (node (lf 5838725143) (lf 3162371) (lf 5838725143) (lf 5838725143)) (node (lf 11879702701) (lf 14630469639) (lf 11879702701) (lf 11879702701)) (lf 127008023109831) (lf 15369789635)) (node (node (lf 8117414157133615939732) (lf 3522857) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 3825541145) (lf 102265856147496) (lf 3825541145) (lf 3825541145)) (lf 7449731143) (lf 66527500754985))) (node (node (node (lf 565253) (lf 16040943847) (lf 565253) (lf 565253)) (node (lf 2751782947) (lf 3424613) (lf 2751782947) (lf 2751782947)) (node (lf 106115557138605) (lf 136354072559706) (lf 106115557138605) (lf 106115557138605)) (lf 9076798002144061571222)) (node (node (lf 1812111379) (lf 8523849851) (lf 1812111379) (lf 1812111379)) (node (lf 1053944579064422562) (lf 12080021509) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5033730115) (lf 53332690034767)) (node (node (lf 101715094462613) (lf 3383707) (lf 101715094462613) (lf 101715094462613)) (node (lf 417811) (lf 10200743953) (lf 417811) (lf 417811)) (lf 58829174317131) (lf 13134568226422340206628)) (node (node (lf 12819095707) (lf 3408183) (lf 12819095707) (lf 12819095707)) (node (lf 101716973658265) (lf 116560312827956) (lf 101716973658265) (lf 101716973658265)) (lf 12396576851988690042896) (lf 1117020816129425576))) (node (node (node (lf 79791760533807327459983364) (lf 9372022478413690945710) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1035923583015338118) (lf 3244397) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4362592303) (lf 138553901154406) (lf 4362592303) (lf 4362592303)) (lf 51133398278171)) (node (node (lf 29138736029715) (lf 139104127525053) (lf 29138736029715) (lf 29138736029715)) (node (lf 12685025453) (lf 15301640197) (lf 12685025453) (lf 12685025453)) (lf 46734143692867) (lf 122610245099679)) (node (node (lf 10404224882845128286226) (lf 3522835) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103916265447603) (lf 14630469649) (lf 103916265447603) (lf 103916265447603)) (lf 1053955576194228418) (lf 1892455)) (node (node (lf 725166411895472272) (lf 3350935) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 32439015923739) (lf 125356808634426) (lf 32439015923739) (lf 32439015923739)) (lf 14295916739) (lf 131407546245291))) (node (node (node (lf 1417349) (lf 1007699) (lf 1417349) (lf 1417349)) (node (lf 97318121824421) (lf 3449251) (lf 97318121824421) (lf 97318121824421)) (lf 140200551866527) (lf 990912328639266970)) (node (node (lf 117110136283283) (lf 140204243271870) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702699) (lf 10200743943) (lf 11879702699) (lf 11879702699)) (lf 8412670172895966150788) (lf 53332555735073)) (node (node (lf 1946378261) (lf 3178785) (lf 1946378261) (lf 1946378261)) (node (lf 4228276247) (lf 92369177608216) (lf 4228276247) (lf 4228276247)) (lf 13758980293) (lf 131407277777095)) (node (node (lf 11476983971) (lf 3539273) (lf 11476983971) (lf 11476983971)) (node (lf 102816351084699) (lf 139650862661696) (lf 102816351084699) (lf 102816351084699)) (lf 121510599237843) (lf 68726792478797)))) (node (node (node (node (lf 1597573) (lf 139104127590605) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 3391835) (lf 125905692565667) (lf 125905692565667)) (node (lf 68723570810909) (lf 119861129461846) (lf 68723570810909) (lf 68723570810909)) (lf 1540282755446259734)) (node (node (lf 927837191354318982) (lf 2039929) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361732267) (lf 57349) (lf 129204361732267) (lf 129204361732267)) (lf 106115691323553) (lf 121510733455517)) (node (node (lf 118208171532435) (lf 3227907) (lf 118208171532435) (lf 118208171532435)) (node (lf 106114751766697) (lf 15301640199) (lf 106114751766697) (lf 106114751766697)) (lf 1035945575865442438) (lf 15504007331)) (node (node (lf 4228128799) (lf 3309867) (lf 4228128799) (lf 4228128799)) (node (lf 35737953542169) (lf 117659019165736) (lf 35737953542169) (lf 35737953542169)) (lf 14966989007) (lf 57731139051561))) (node (node (node (lf 1613957) (lf 17114718439) (lf 1613957) (lf 1613957)) (node (lf 6912548903) (lf 3359079) (lf 6912548903) (lf 6912548903)) (node (lf 139101174472861) (lf 15435874400) (lf 139101174472861) (lf 139101174472861)) (lf 136903762043093)) (node (node (lf 82814444134824463330082835) (lf 8523833451) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094009387) (lf 12885426181) (lf 4094009387) (lf 4094009387)) (lf 6644392003) (lf 53332690001951)) (node (node (lf 119309428007061) (lf 3178765) (lf 119309428007061) (lf 119309428007061)) (node (lf 12148170915) (lf 12080021521) (lf 12148170915) (lf 12148170915)) (lf 12175256455500821782594) (lf 130307766132963)) (node (node (lf 14966841503) (lf 3522871) (lf 14966841503) (lf 14966841503)) (node (lf 136902151184553) (lf 125356405981236) (lf 136902151184553) (lf 136902151184553)) (lf 1728595) (lf 61030211084331))) (node (node (node (lf 237585) (lf 16040927409) (lf 237585) (lf 237585)) (node (lf 22542605918217) (lf 3285391) (lf 22542605918217) (lf 22542605918217)) (node (lf 4228341791) (lf 139653681234026) (lf 4228341791) (lf 4228341791)) (lf 104576584825608357357895706)) (node (node (lf 29139004497941) (lf 139104060407996) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906349229) (lf 15704342533) (lf 15906349229) (lf 15906349229)) (lf 46734412161093) (lf 140202699579551)) (node (node (lf 102814874558611) (lf 3211543) (lf 102814874558611) (lf 102814874558611)) (node (lf 99517816152213) (lf 15301640209) (lf 99517816152213) (lf 99517816152213)) (lf 5436448843) (lf 61029808365639)) (node (node (lf 2617548835) (lf 3547567) (lf 2617548835) (lf 2617548835)) (node (lf 94905178124558541550600218) (lf 138550948364346) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 14430134419) (lf 131407411962027))) (node (node (node (lf 1679533) (lf 679987) (lf 1679533) (lf 1679533)) (node (lf 101716705222821) (lf 3187075) (lf 101716705222821) (lf 101716705222821)) (lf 1144019871287591070) (lf 68725987057755)) (node (node (lf 117110136348821) (lf 1148553160883421374) (lf 117110136348821) (lf 117110136348821)) (node (lf 11745452199) (lf 12080021511) (lf 11745452199) (lf 11745452199)) (lf 56629748359235) (lf 6913040483)) (node (node (lf 6241361941) (lf 3457315) (lf 6241361941) (lf 6241361941)) (node (lf 1396149973103820822) (lf 10201137176) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 14832771277) (lf 131407143297191)) (node (node (lf 15235113123) (lf 3178833) (lf 15235113123) (lf 15235113123)) (node (lf 846779546229620890) (lf 786504) (lf 846779546229620890) (lf 846779546229620890)) (lf 119311307415701) (lf 13429720636300764741676)))) (node (node (node (node (lf 1335443) (lf 69826438324327) (lf 1335443) (lf 1335443)) (node (lf 125906229469349) (lf 3318163) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115557187757) (lf 128657222615126) (lf 106115557187757) (lf 106115557187757)) (lf 122610110881991)) (node (node (lf 401425) (lf 136905775325369) (lf 401425) (lf 401425)) (node (lf 102816082649251) (lf 139269) (lf 102816082649251) (lf 102816082649251)) (lf 7121298999747529801888) (lf 139103053717661)) (node (node (lf 963857191810515078) (lf 3293443) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 7084346957107568115856) (lf 15704342535) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 57729259970569) (lf 1876069)) (node (node (lf 4228112407) (lf 3309873) (lf 4228112407) (lf 4228112407)) (node (lf 35737953443865) (lf 126455112319016) (lf 35737953443865) (lf 35737953443865)) (lf 16040714443) (lf 128108608659625))) (node (node (node (lf 319495) (lf 17114718383) (lf 319495) (lf 319495)) (node (lf 88859811084653856798556166) (lf 3506535) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 9298023808194401697964) (lf 17046683744) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 136354006221012)) (node (node (lf 14161191059) (lf 8255266875) (lf 14161191059) (lf 14161191059)) (node (lf 4094009381) (lf 14227767301) (lf 4094009381) (lf 4094009381)) (lf 15235326147) (lf 69825364451415)) (node (node (lf 7969822190145161576584) (lf 3293453) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 837768498751226002) (lf 12885426193) (lf 837768498751226002) (lf 837768498751226002)) (lf 120410282221763) (lf 130307766132933)) (node (node (lf 35736342732825) (lf 3440955) (lf 35736342732825) (lf 35736342732825)) (node (lf 1116998273120764072) (lf 138550545711156) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 5704933395) (lf 61030076801067))) (node (node (node (lf 368645) (lf 15638077617) (lf 368645) (lf 368645)) (node (lf 31338833158153) (lf 3391859) (lf 31338833158153) (lf 31338833158153)) (lf 8523341855) (lf 122610379350219)) (node (node (lf 83417800140907063963435012) (lf 8523735103) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719399) (lf 16912449541) (lf 3288719399) (lf 3288719399)) (lf 97926681079912863791333380) (lf 1144036915530023070)) (node (node (lf 120407194820755) (lf 3473689) (lf 120407194820755) (lf 120407194820755)) (node (lf 846777897163571364) (lf 15704342545) (lf 846777897163571364) (lf 846777897163571364)) (lf 5436448837) (lf 13208364209916567371814)) (node (node (lf 2886000675) (lf 3162439) (lf 2886000675) (lf 2886000675)) (node (lf 105016045559979) (lf 117660629778496) (lf 105016045559979) (lf 105016045559979)) (lf 1744981) (lf 1071986469458690218))) (node (node (node (lf 647185) (lf 2023603) (lf 647185) (lf 647185)) (node (lf 8560118009301034123428) (lf 3416479) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 35738356260897) (lf 51133398294557)) (node (node (lf 7822230220957683957892) (lf 8523817057) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452263) (lf 12885426183) (lf 16040452263) (lf 16040452263)) (lf 56630687883331) (lf 7181492323)) (node (node (lf 12684861595) (lf 3227941) (lf 12684861595) (lf 12684861595)) (node (lf 1515577) (lf 10201333784) (lf 1515577) (lf 1515577)) (lf 15906611405) (lf 9076843046387410583718)) (node (node (lf 55528088969251) (lf 3391829) (lf 55528088969251) (lf 55528088969251)) (node (lf 35738222026797) (lf 16643981384) (lf 35738222026797) (lf 35738222026797)) (lf 972894631594852500) (lf 15906726093))))) (node (node (node (node (node (lf 286725) (lf 139104127639757) (lf 286725) (lf 286725)) (node (lf 55528894308389) (lf 3359063) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723570860085) (lf 14227865684) (lf 68723570860085) (lf 68723570860085)) (lf 52232641470487)) (node (node (lf 1695889) (lf 17114800375) (lf 1695889) (lf 1695889)) (node (lf 1400875) (lf 3383707) (lf 1400875) (lf 1400875)) (lf 4362477601) (lf 53332555767837)) (node (node (lf 47830836387863) (lf 8389402689) (lf 47830836387863) (lf 47830836387863)) (node (lf 11215841098488869093392) (lf 14228185172) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 118211393151171) (lf 106993846205060452603936802)) (node (node (lf 12684861589) (lf 3408169) (lf 12684861589) (lf 12684861589)) (node (lf 4362543145) (lf 138548666662936) (lf 4362543145) (lf 4362543145)) (lf 6375989323) (lf 57731273498697))) (node (node (node (lf 73733) (lf 69826438291535) (lf 73733) (lf 73733)) (node (lf 8412526040113556504708) (lf 3342691) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 139100906021045) (lf 125358956118106) (lf 139100906021045) (lf 139100906021045)) (lf 122609976631447)) (node (node (lf 1712273) (lf 1121531562716496056) (lf 1712273) (lf 1712273)) (node (lf 1053937981860438178) (lf 10201636888) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 869298094524989600) (lf 1135028616360984732)) (node (node (lf 10330428896601853558792) (lf 3482023) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3557187603) (lf 16912539772) (lf 3557187603) (lf 3557187603)) (lf 12101532530700077023240) (lf 57731139018789)) (node (node (lf 12819112095) (lf 3506485) (lf 12819112095) (lf 12819112095)) (node (lf 106115288703145) (lf 102266661453876) (lf 106115288703145) (lf 106115288703145)) (lf 1712209) (lf 15638241449))) (node (node (node (lf 1630343) (lf 140203773485231) (lf 1630343) (lf 1630343)) (node (lf 783718705347707014) (lf 3457387) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1564735) (lf 139653278580836) (lf 1564735) (lf 1564735)) (lf 1794139)) (node (node (lf 14161240211) (lf 8389500989) (lf 14161240211) (lf 14161240211)) (node (lf 12684992683) (lf 14630821978) (lf 12684992683) (lf 12684992683)) (lf 15235375299) (lf 69825364418591)) (node (node (lf 50031738724379) (lf 3260687) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363446580124630417428) (lf 14228267092) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 129207314800843) (lf 1044961022799544484)) (node (node (lf 106113677910173) (lf 3244351) (lf 106113677910173) (lf 106113677910173)) (node (lf 33539064422427) (lf 117660227125306) (lf 33539064422427) (lf 33539064422427)) (lf 6107586579) (lf 109412288176132714901618730))) (node (node (node (lf 1417361) (lf 130857454665904) (lf 1417361) (lf 1417361)) (node (lf 89464347826474012186542088) (lf 3252619) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 140200686117039) (lf 999920078253867210)) (node (node (lf 117108257235091) (lf 140204310257855) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243495) (lf 1187847) (lf 4228243495) (lf 4228243495)) (lf 954875284410613892) (lf 53332689952801)) (node (node (lf 981886983952629915) (lf 3244315) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 3825623063) (lf 16912621692) (lf 3825623063) (lf 3825623063)) (lf 7315628109) (lf 131407277777123)) (node (node (lf 11476967587) (lf 3408201) (lf 11476967587) (lf 11476967587)) (node (lf 105015911276715) (lf 128655746220096) (lf 105015911276715) (lf 105015911276715)) (lf 1531270608053633044) (lf 68726792478821)))) (node (node (node (node (lf 9518817198302440767492) (lf 15906676909) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517145063587) (lf 3490135) (lf 99517145063587) (lf 99517145063587)) (node (lf 35738221977629) (lf 136353669906516) (lf 35738221977629) (lf 35738221977629)) (lf 12617996332616565440534)) (node (node (lf 1433759) (lf 17114783959) (lf 1433759) (lf 1433759)) (node (lf 10994520702001000833058) (lf 3506559) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691421857) (lf 105181121531399715726917660)) (node (node (lf 84023517438318590189256710) (lf 3187075) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106114751783081) (lf 14630838362) (lf 106114751783081) (lf 106114751783081)) (lf 963883583311200390) (lf 15369789603)) (node (node (lf 1302559) (lf 3162411) (lf 1302559) (lf 1302559)) (node (lf 8120639529) (lf 105564391079976) (lf 8120639529) (lf 8120639529)) (lf 7449862223) (lf 57731273269289))) (node (node (node (lf 1122437) (lf 17114718443) (lf 1122437) (lf 1122437)) (node (lf 56627600613411) (lf 3457381) (lf 56627600613411) (lf 56627600613411)) (node (lf 106115557138589) (lf 138553095848026) (lf 106115557138589) (lf 106115557138589)) (lf 9076770979996205891734)) (node (node (lf 3422724115) (lf 8389615723) (lf 3422724115) (lf 3422724115)) (node (lf 1417261) (lf 12080685108) (lf 1417261) (lf 1417261)) (lf 5570601027) (lf 69825498701915)) (node (node (lf 119309428007063) (lf 3178761) (lf 119309428007063) (lf 119309428007063)) (node (lf 3959840803) (lf 10201735192) (lf 3959840803) (lf 3959840803)) (lf 58829979623499) (lf 13134550210374361710628)) (node (node (lf 14966579355) (lf 3424567) (lf 14966579355) (lf 14966579355)) (node (lf 136901614280873) (lf 117659824472116) (lf 136901614280873) (lf 136901614280873)) (lf 12396644407632502292496) (lf 1925227))) (node (node (node (lf 79791760605864921497911300) (lf 16040960233) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1384489) (lf 3342701) (lf 1384489) (lf 1384489)) (node (lf 4362592287) (lf 139653412798566) (lf 4362592287) (lf 4362592287)) (lf 52232909840411)) (node (node (lf 46730922074131) (lf 16980476124) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906250925) (lf 15301910628) (lf 15906250925) (lf 15906250925)) (lf 55530236715075) (lf 140202699612367)) (node (node (lf 10404368998033204142098) (lf 3178773) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 101716973740197) (lf 14630920282) (lf 101716973740197) (lf 101716973740197)) (lf 1053962173398221003) (lf 57731273482311)) (node (node (lf 864779649745649808) (lf 3408193) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 67623924883483) (lf 126456320278586) (lf 67623924883483) (lf 67623924883483)) (lf 14295916691) (lf 130307900334283))) (node (node (node (lf 1679493) (lf 1007667) (lf 1679493) (lf 1679493)) (node (lf 101716168335525) (lf 3473785) (lf 101716168335525) (lf 101716168335525)) (lf 864796144299262110) (lf 999919527894007962)) (node (node (lf 99516339658901) (lf 140204243140798) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702695) (lf 10201653272) (lf 11879702695) (lf 11879702695)) (lf 1026937276964839556) (lf 6510321697)) (node (node (lf 4093878299) (lf 3211553) (lf 4093878299) (lf 4093878299)) (node (lf 3422871575) (lf 98966247473176) (lf 3422871575) (lf 3422871575)) (lf 14832738507) (lf 128108608413863)) (node (node (lf 12013854883) (lf 3244363) (lf 12013854883) (lf 12013854883)) (node (lf 855787295844221098) (lf 14227767368) (lf 855787295844221098) (lf 855787295844221098)) (lf 119311307530437) (lf 68726792478765)))) (node (node (node (node (lf 1204359) (lf 139104127590573) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 3440987) (lf 125906229436579) (lf 125906229436579)) (node (lf 95507501207548606221221916) (lf 14362083414) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 12617996332616565440534)) (node (node (lf 1187857) (lf 206716307046456) (lf 1187857) (lf 1187857)) (node (lf 102815948431523) (lf 1105925) (lf 102815948431523) (lf 102815948431523)) (lf 106115557171377) (lf 139103053766861)) (node (node (lf 711652314142883974) (lf 3252619) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11879686313) (lf 15301927012) (lf 11879686313) (lf 11879686313)) (lf 44535120453701) (lf 15772442819)) (node (node (lf 2080595991) (lf 3178801) (lf 2080595991) (lf 2080595991)) (node (lf 31339638497305) (lf 119858042454056) (lf 31339638497305) (lf 31339638497305)) (lf 16040730831) (lf 66527500509225))) (node (node (node (lf 1105927) (lf 16040911055) (lf 1105927) (lf 1105927)) (node (lf 3154436131) (lf 3408231) (lf 3154436131) (lf 3154436131)) (node (lf 139100905971885) (lf 15704342624) (lf 139100905971885) (lf 139100905971885)) (lf 119311441764505)) (node (node (lf 10134659219) (lf 8523833435) (lf 10134659219) (lf 10134659219)) (node (lf 3288703013) (lf 12885991488) (lf 3288703013) (lf 3288703013)) (lf 13356277955) (lf 69825498701903)) (node (node (lf 6789122479188201341064) (lf 3195149) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12148170899) (lf 12080783412) (lf 12148170899) (lf 12148170899)) (lf 12175328513094859710530) (lf 128108474425541)) (node (node (lf 8191210140627843104918) (lf 3277113) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136902151184537) (lf 126455917625396) (lf 136902151184537) (lf 136902151184537)) (lf 5839167571) (lf 59930565173291))) (node (node (node (lf 368657) (lf 15906709713) (lf 368657) (lf 368657)) (node (lf 57727112241189) (lf 3309935) (lf 57727112241189) (lf 57727112241189)) (node (lf 8523341883) (lf 138555109113976) (lf 8523341883) (lf 8523341883)) (lf 104576584816600607743361050)) (node (node (lf 46731190542357) (lf 139104060407996) (lf 46731190542357) (lf 46731190542357)) (node (lf 8707709976289488486564) (lf 15704563818) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55530505183301) (lf 1144036915530088654)) (node (node (lf 120407060603027) (lf 3293463) (lf 120407060603027) (lf 120407060603027)) (node (lf 103916265447589) (lf 15302008932) (lf 103916265447589) (lf 103916265447589)) (lf 5167996997) (lf 56631493189671)) (node (node (lf 2885984291) (lf 3178821) (lf 2885984291) (lf 2885984291)) (node (lf 94905178115550791936065562) (lf 139650460008506) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 14698569923) (lf 131407411765419))) (node (node (node (lf 918828892453732484) (lf 1666398938913718322) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 97318121808009) (lf 3219847) (lf 97318121808009) (lf 97318121808009)) (lf 1144019321196232862) (lf 53332555816989)) (node (node (lf 6641530511650192507012) (lf 8523849849) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226795) (lf 12080701492) (lf 12819226795) (lf 12819226795)) (lf 47834058006599) (lf 7181475939)) (node (node (lf 6241624093) (lf 3522851) (lf 6241624093) (lf 6241624093)) (node (lf 1396146674166186006) (lf 116558433779736) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 15906513101) (lf 9076870068535266394310)) (node (node (lf 8338730055520019054755) (lf 3211601) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 855786745484361882) (lf 15301640264) (lf 855786745484361882) (lf 855786745484361882)) (lf 121510330671253) (lf 13429788191944845393964)))) (node (node (node (node (lf 1597587) (lf 61030076833871) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 3375457) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557187741) (lf 136353804124246) (lf 106115557187741) (lf 106115557187741)) (lf 135804653084887)) (node (node (lf 663569) (lf 136904835801273) (lf 663569) (lf 663569)) (node (lf 129204361715875) (lf 1187845) (lf 129204361715875) (lf 129204361715875)) (lf 869299194305118384) (lf 1135028616763703500)) (node (node (lf 1253401) (lf 3326211) (lf 1253401) (lf 1253401)) (node (lf 1466419) (lf 15704580202) (lf 1466419) (lf 1466419)) (lf 57729796874249) (lf 59930162520133)) (node (node (lf 6375858207) (lf 3375413) (lf 6375858207) (lf 6375858207)) (node (lf 66524816023593) (lf 128654135607336) (lf 66524816023593) (lf 66524816023593)) (lf 14966972615) (lf 16712016103))) (node (node (node (lf 581639) (lf 140203773485287) (lf 581639) (lf 581639)) (node (lf 96218610196643) (lf 3539303) (lf 96218610196643) (lf 96218610196643)) (node (lf 9298023808194401697948) (lf 126459138850916) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 119311374647448)) (node (node (lf 10403111059) (lf 8255135803) (lf 10403111059) (lf 10403111059)) (node (lf 7315234853) (lf 14228168788) (lf 7315234853) (lf 7315234853)) (lf 13624729795) (lf 52232909938719)) (node (node (lf 7969822190145161560200) (lf 3326221) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1482805) (lf 12886089792) (lf 1482805) (lf 1482805)) (lf 129206375243971) (lf 128108474179749)) (node (node (lf 53328528777241) (lf 3473723) (lf 53328528777241) (lf 53328528777241)) (node (lf 1116998273120764056) (lf 139650057355316) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 6107619411) (lf 58830516477995))) (node (node (node (lf 630789) (lf 130857723298000) (lf 630789) (lf 630789)) (node (lf 57727649128457) (lf 3424627) (lf 57727649128457) (lf 57727649128457)) (lf 96114251527134608856825886) (lf 122610379350171)) (node (node (lf 83418980732527781374738436) (lf 8523604031) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228259887) (lf 16912523388) (lf 4228259887) (lf 4228259887)) (lf 117111747289283) (lf 1144036915261587614)) (node (node (lf 120409073901723) (lf 3490073) (lf 120409073901723) (lf 120409073901723)) (node (lf 846777897163571348) (lf 15704662122) (lf 846777897163571348) (lf 846777897163571348)) (lf 6241787981) (lf 108202919607636519910162470)) (node (node (lf 3422871587) (lf 3211591) (lf 3422871587) (lf 3422871587)) (node (lf 105016045559963) (lf 119859653066816) (lf 105016045559963) (lf 105016045559963)) (lf 46734814781461) (lf 1071986469458493610))) (node (node (node (lf 647199) (lf 1859795) (lf 647199) (lf 647199)) (node (lf 8560081976655523119240) (lf 3441021) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 4362592317) (lf 68725718605901)) (node (node (lf 7822230220957885309060) (lf 8523817025) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040583343) (lf 12886007872) (lf 16040583343) (lf 16040583343)) (lf 56630687948871) (lf 6913024067)) (node (node (lf 14832345243) (lf 3309861) (lf 14832345243) (lf 14832345243)) (node (lf 4362543157) (lf 125354526933016) (lf 4362543157) (lf 4362543157)) (lf 8707854109071898132676) (lf 9076870068535266164902)) (node (node (lf 29140078338083) (lf 3424597) (lf 29140078338083) (lf 29140078338083)) (node (lf 35738222026781) (lf 16912449608) (lf 35738222026781) (lf 35738222026781)) (lf 990909030104334484) (lf 15906726061))))) (node (node (node (node (node (lf 548869) (lf 139104127639725) (lf 548869) (lf 548869)) (node (lf 55528894341157) (lf 3408215) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723570860077) (lf 125358553464916) (lf 68723570860077) (lf 68723570860077)) (lf 47834326425623)) (node (node (lf 1302663) (lf 16712130791) (lf 1302663) (lf 1302663)) (node (lf 58827831877675) (lf 3408255) (lf 58827831877675) (lf 58827831877675)) (lf 96716463925156082222497824) (lf 68725987057741)) (node (node (lf 5838675991) (lf 8120967233) (lf 5838675991) (lf 5838675991)) (node (lf 11215908654132681342992) (lf 14362001415) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 127007486173379) (lf 15504023779)) (node (node (lf 14832345237) (lf 3457321) (lf 14832345237) (lf 14832345237)) (node (lf 4362543129) (lf 139648178307096) (lf 4362543129) (lf 4362543129)) (lf 7449731147) (lf 57731273498665))) (node (node (node (lf 172037) (lf 69826438291503) (lf 172037) (lf 172037)) (node (lf 8412526040113757855876) (lf 3375461) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 139100906021037) (lf 126458467762266) (lf 139100906021037) (lf 139100906021037)) (lf 122609976533143)) (node (node (lf 1204243) (lf 1121531562716496056) (lf 1204243) (lf 1204243)) (node (lf 1053944579064430763) (lf 11274616837) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1597507) (lf 1826911)) (node (node (lf 10330428900450345598984) (lf 3514795) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 483379) (lf 17046683655) (lf 483379) (lf 483379)) (lf 12101532530700077006856) (lf 59930162274341)) (node (node (lf 14966595743) (lf 3522869) (lf 14966595743) (lf 14966595743)) (node (lf 106115288703129) (lf 105565196386356) (lf 106115288703129) (lf 106115288703129)) (lf 53331750412361) (lf 136904835899561))) (node (node (node (lf 40134926082057) (lf 140203773452495) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035920284480454790) (lf 3506539) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4362592315) (lf 128658296356966) (lf 4362592315) (lf 4362592315)) (lf 52233044189267)) (node (node (lf 7748434236364146507923) (lf 68726792364093) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15906218155) (lf 786437) (lf 15906218155) (lf 15906218155)) (lf 8338874188302428700867) (lf 122610245099727)) (node (node (lf 50031738740763) (lf 3293455) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363464594523139899412) (lf 14362001425) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129207314768067) (lf 1062975421309026468)) (node (node (lf 106113677910169) (lf 3277119) (lf 106113677910169) (lf 106113677910169)) (node (lf 34638576050203) (lf 119859250413626) (lf 34638576050203) (lf 34638576050203)) (lf 14430150867) (lf 131407546245347))) (node (node (node (lf 1679505) (lf 129757943038128) (lf 1679505) (lf 1679505)) (node (lf 89464347826477860678582280) (lf 3375481) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 140200686117023) (lf 999920078253867162)) (node (node (lf 99516339626131) (lf 140203773386943) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468967) (lf 1105937) (lf 7449468967) (lf 7449468967)) (lf 1026932878448541828) (lf 6510338081)) (node (node (lf 1286173) (lf 3277083) (lf 1286173) (lf 1286173)) (node (lf 4228325399) (lf 17046683665) (lf 4228325399) (lf 4228325399)) (lf 100344827939109294114947140) (lf 128108608643271)) (node (node (lf 12013838499) (lf 3457353) (lf 12013838499) (lf 12013838499)) (node (lf 105015911276699) (lf 136352327729216) (lf 105015911276699) (lf 105015911276699)) (lf 12544200348022960848916) (lf 59930565189709)))) (node (node (node (node (lf 1204357) (lf 16980484301) (lf 1204357) (lf 1204357)) (node (lf 125905424130211) (lf 3539287) (lf 125905424130211) (lf 125905424130211)) (node (lf 68723839311925) (lf 138552693194836) (lf 68723839311925) (lf 68723839311925)) (lf 1540282755446358038)) (node (node (lf 1695903) (lf 16577781975) (lf 1695903) (lf 1695903)) (node (lf 10994736874783114616866) (lf 3539327) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691389105) (lf 121510733455565)) (node (node (lf 87421443301523) (lf 3195139) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879702697) (lf 786439) (lf 11879702697) (lf 11879702697)) (lf 1035941177349128326) (lf 15772475619)) (node (node (lf 2214846491) (lf 3195179) (lf 2214846491) (lf 2214846491)) (node (lf 8120639513) (lf 11274879016) (lf 8120639513) (lf 8120639513)) (lf 14027448523) (lf 66527500738633))) (node (node (node (lf 1220741) (lf 16040943823) (lf 1220741) (lf 1220741)) (node (lf 3154452519) (lf 3506533) (lf 3154452519) (lf 3154452519)) (node (lf 139101174472885) (lf 139652607492186) (lf 139101174472885) (lf 139101174472885)) (lf 9076798002144061472918)) (node (node (lf 1812127763) (lf 8389615707) (lf 1812127763) (lf 1812127763)) (node (lf 3288703019) (lf 12482723845) (lf 3288703019) (lf 3288703019)) (lf 6644342851) (lf 53332690001999)) (node (node (lf 88520954912905) (lf 3211529) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959840787) (lf 11274616849) (lf 3959840787) (lf 3959840787)) (lf 58829979639883) (lf 13134568224772871192612)) (node (node (lf 12819095703) (lf 3473719) (lf 12819095703) (lf 12819095703)) (node (lf 136901614280857) (lf 119858847760436) (lf 136901614280857) (lf 136901614280857)) (lf 14027448525) (lf 67627415085163))) (node (node (node (lf 684626317392527492) (lf 16040960209) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26940786663461) (lf 3162479) (lf 26940786663461) (lf 26940786663461)) (node (lf 8523358271) (lf 136355146301546) (lf 8523358271) (lf 8523358271)) (lf 104576584825608357357961290)) (node (node (lf 46731190509587) (lf 16980476092) (lf 46731190509587) (lf 46731190509587)) (node (lf 12684992677) (lf 15435874309) (lf 12684992677) (lf 12684992677)) (lf 46734412128323) (lf 140202699612319)) (node (node (lf 102815008792731) (lf 3227925) (lf 102815008792731) (lf 102815008792731)) (node (lf 103915996995749) (lf 786449) (lf 103915996995749) (lf 103915996995749)) (lf 1053962173263995074) (lf 61029942616103)) (node (node (lf 864779649611399312) (lf 3440961) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 94905178124558541550665770) (lf 128655343566906) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 14698602707) (lf 130307900334251))) (node (node (node (lf 1417373) (lf 811091) (lf 1417373) (lf 1417373)) (node (lf 101716705222823) (lf 3506553) (lf 101716705222823) (lf 101716705222823)) (lf 1144019871287689390) (lf 1810525)) (node (node (lf 117108525703317) (lf 140203706269886) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819243183) (lf 11274616839) (lf 12819243183) (lf 12819243183)) (lf 1630279) (lf 12986944728738600452128)) (node (node (lf 2214830101) (lf 3277089) (lf 2214830101) (lf 2214830101)) (node (lf 4228177943) (lf 102264782405656) (lf 4228177943) (lf 4228177943)) (lf 15906480331) (lf 131407143526599)) (node (node (lf 15235080355) (lf 3342667) (lf 15235080355) (lf 15235080355)) (node (lf 855787295844221082) (lf 14362001480) (lf 855787295844221082) (lf 855787295844221082)) (lf 121510599237829) (lf 68726792429645)))) (node (node (node (node (lf 1335431) (lf 9298226494919463764140) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 3490139) (lf 99517413531813) (lf 99517413531813)) (node (lf 95509714830349899919622172) (lf 125358687682646) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 122610110882003)) (node (node (lf 139273) (lf 136905775456473) (lf 139273) (lf 139273)) (node (lf 129204227498147) (lf 1089543) (lf 129204227498147) (lf 129204227498147)) (lf 106115557171361) (lf 139103053766813)) (node (node (lf 963853893275631750) (lf 3260675) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12953460909) (lf 15435874311) (lf 12953460909) (lf 12953460909)) (lf 40136939708425) (lf 15772442787)) (node (node (lf 4228112411) (lf 3211569) (lf 4228112411) (lf 4228112411)) (node (lf 66524279119913) (lf 11275075624) (lf 66524279119913) (lf 66524279119913)) (lf 13893198023) (lf 15638257893))) (node (node (node (lf 73735) (lf 16040911023) (lf 73735) (lf 73735)) (node (lf 6912532515) (lf 3424615) (lf 6912532515) (lf 6912532515)) (node (lf 139100905971869) (lf 16643981408) (lf 139100905971869) (lf 139100905971869)) (lf 136903762043033)) (node (node (lf 10403094675) (lf 8523833403) (lf 10403094675) (lf 10403094675)) (node (lf 4094042157) (lf 589829) (lf 4094042157) (lf 4094042157)) (lf 13624713411) (lf 69825498701855)) (node (node (lf 7969714099905612644488) (lf 3244301) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12550824099) (lf 12482723857) (lf 12550824099) (lf 12550824099)) (lf 120410416455883) (lf 130307497681093)) (node (node (lf 1318945) (lf 3359035) (lf 1318945) (lf 1318945)) (node (lf 136901614182553) (lf 128654940913716) (lf 136901614182553) (lf 136901614182553)) (lf 6107603027) (lf 59930564976683))) (node (node (node (lf 630801) (lf 15906709681) (lf 630801) (lf 630801)) (node (lf 57727649128487) (lf 3482023) (lf 57727649128487) (lf 57727649128487)) (node (lf 69823216705567) (lf 139654620758136) (lf 69823216705567) (lf 69823216705567)) (lf 104576584825607806998102042)) (node (node (lf 46732801155093) (lf 2089087) (lf 46732801155093) (lf 46732801155093)) (node (lf 1433647) (lf 16643981317) (lf 1433647) (lf 1433647)) (lf 55531042054213) (lf 1004422578034032798)) (node (node (lf 120409073885339) (lf 3375385) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916265447573) (lf 15435874321) (lf 103916265447573) (lf 103916265447573)) (lf 6241755211) (lf 61029808136231)) (node (node (lf 3422855203) (lf 3195205) (lf 3422855203) (lf 3422855203)) (node (lf 94905178124557991190806554) (lf 12885491776) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 14698569875) (lf 129207851638955))) (node (node (node (lf 253969) (lf 2023651) (lf 253969) (lf 253969)) (node (lf 128105521160357) (lf 3375485) (lf 128105521160357) (lf 128105521160357)) (lf 1581121) (lf 51133398294605)) (node (node (lf 7822122132367603810436) (lf 8523849825) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452267) (lf 12482723847) (lf 16040452267) (lf 16040452267)) (lf 56630151028807) (lf 6778806339)) (node (node (lf 10805813403) (lf 3178789) (lf 10805813403) (lf 10805813403)) (node (lf 1396149973103722518) (lf 117657945423896) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 14832738501) (lf 9076870068535266394278)) (node (node (lf 1351717) (lf 3342673) (lf 1351717) (lf 1351717)) (node (lf 1548349) (lf 15435874376) (lf 1548349) (lf 1548349)) (lf 990910679573217476) (lf 15906726117)))) (node (node (node (node (lf 1597603) (lf 61030076833839) (lf 1597603) (lf 1597603)) (node (lf 6641602578041397330052) (lf 3408225) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139101174472891) (lf 138552827412566) (lf 139101174472891) (lf 139101174472891)) (lf 122610110881943)) (node (node (lf 1187977) (lf 136905708339416) (lf 1187977) (lf 1187977)) (node (lf 129205167055019) (lf 1089553) (lf 129205167055019) (lf 129205167055019)) (lf 869299194305118368) (lf 995415378645057692)) (node (node (lf 13745439023113) (lf 3350935) (lf 13745439023113) (lf 13745439023113)) (node (lf 434227) (lf 16643981319) (lf 434227) (lf 434227)) (lf 12101532530700077023300) (lf 59930162520101)) (node (node (lf 86441664369572614550798358) (lf 3391797) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 66524816023577) (lf 136350717116456) (lf 66524816023577) (lf 66524816023577)) (lf 16040714439) (lf 15638257833))) (node (node (node (lf 1122439) (lf 131407411994831) (lf 1122439) (lf 1122439)) (node (lf 127004935774371) (lf 3359083) (lf 127004935774371) (lf 127004935774371)) (node (lf 9298023808194401632412) (lf 128658162139236) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1117012018962530456)) (node (node (lf 12013723795) (lf 2072701) (lf 12013723795) (lf 12013723795)) (node (lf 7315365933) (lf 14362001413) (lf 7315365933) (lf 7315365933)) (lf 14161600707) (lf 69825364451407)) (node (node (lf 1269787) (lf 3162383) (lf 1269787) (lf 1269787)) (node (lf 93089501971846011145191444) (lf 589841) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 129207314784459) (lf 130307497435301)) (node (node (lf 53330676293657) (lf 3522875) (lf 53330676293657) (lf 53330676293657)) (node (lf 1116994424494424216) (lf 105565599039546) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 5839151171) (lf 109412288176133265261609034))) (node (node (node (lf 368669) (lf 130857723297968) (lf 368669) (lf 368669)) (node (lf 89462576903014139050622984) (lf 3473779) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115691405487) (lf 121510733373595)) (node (node (lf 83418980840616371454885892) (lf 14093884496544365527102) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7449485359) (lf 17046683653) (lf 7449485359) (lf 7449485359)) (lf 125907840311491) (lf 53332690051153)) (node (node (lf 120409073868947) (lf 3522841) (lf 120409073868947) (lf 120409073868947)) (node (lf 828761849185206420) (lf 16643981329) (lf 828761849185206420) (lf 828761849185206420)) (lf 7315529805) (lf 13208337187768711561254)) (node (node (lf 6644097059) (lf 3227975) (lf 6644097059) (lf 6644097059)) (node (lf 103916399648939) (lf 12885688384) (lf 103916399648939) (lf 103916399648939)) (lf 51132995510293) (lf 1062978719843958954))) (node (node (node (lf 9961593105864873607174) (lf 1859763) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118005452542083208) (lf 3473789) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 35738356162593) (lf 68725718605853)) (node (node (lf 1237015) (lf 8523620417) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 589831) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 98530627489893313900199942) (lf 6913024035)) (node (node (lf 10805813397) (lf 3211559) (lf 10805813397) (lf 10805813397)) (node (lf 3825639465) (lf 126454038577176) (lf 3825639465) (lf 3825639465)) (lf 1695823) (lf 9076870067985174806694)) (node (node (lf 55528894275619) (lf 3473749) (lf 55528894275619) (lf 55528894275619)) (node (lf 68723839311931) (lf 17046683720) (lf 68723839311931) (lf 68723839311931)) (lf 990910679573102740) (lf 139104127639781))))) (node (node (node (node (node (lf 286739) (lf 16980484325) (lf 286739) (lf 286739)) (node (lf 88253503491431971867082756) (lf 3424599) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723570860061) (lf 126458065109076) (lf 68723570860061) (lf 68723570860061)) (lf 52232641372183)) (node (node (lf 1433735) (lf 16712130775) (lf 1433735) (lf 1433735)) (node (lf 58827831894059) (lf 3441023) (lf 58827831894059) (lf 58827831894059)) (lf 106115691421881) (lf 68725987057693)) (node (node (lf 5838659603) (lf 1729451534465302592) (lf 5838659603) (lf 5838659603)) (node (lf 106114751783085) (lf 14362402902) (lf 106114751783085) (lf 106114751783085)) (lf 127008023044291) (lf 15772459235)) (node (node (lf 14832607389) (lf 3506473) (lf 14832607389) (lf 14832607389)) (node (lf 8120705081) (lf 98967321215016) (lf 8120705081) (lf 8120705081)) (lf 6375989319) (lf 66527500755017))) (node (node (node (lf 303109) (lf 13503584176538449985582) (lf 303109) (lf 303109)) (node (lf 1368103) (lf 3391845) (lf 1368103) (lf 1368103)) (node (lf 139100906021021) (lf 128657491050586) (lf 139100906021021) (lf 139100906021021)) (lf 9076798002144061571270)) (node (node (lf 1543675923) (lf 136904768684216) (lf 1543675923) (lf 1543675923)) (node (lf 1053944578930204834) (lf 11275378728) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 4765294659) (lf 53332690034775)) (node (node (lf 10330428900450345582600) (lf 3547567) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 417827) (lf 17046757502) (lf 417827) (lf 417827)) (lf 1663051) (lf 13134568226422340206660)) (node (node (lf 10671579287) (lf 3359031) (lf 10671579287) (lf 10671579287)) (node (lf 136902151184565) (lf 12080185396) (lf 136902151184565) (lf 136902151184565)) (lf 53331750395977) (lf 16712016041))) (node (node (node (lf 79790579942186610048679940) (lf 140203773452463) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1035923583082487942) (lf 3539307) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 69823350956091) (lf 136354877866086) (lf 69823350956091) (lf 69823350956091)) (lf 51133398278219)) (node (node (lf 1220629) (lf 14020088513050138345532) (lf 1220629) (lf 1220629)) (node (lf 11879686309) (lf 1089632) (lf 11879686309) (lf 11879686309)) (lf 1613893) (lf 140202699612375)) (node (node (lf 50031738707987) (lf 3326223) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464596172608667668) (lf 14362484822) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 981897982156300482) (lf 1062977070777794724)) (node (node (lf 106113677893785) (lf 3309887) (lf 106113677893785) (lf 106113677893785)) (node (lf 67624193450011) (lf 12483035194) (lf 67624193450011) (lf 67624193450011)) (lf 14698586323) (lf 131407546245323))) (node (node (node (lf 1286277) (lf 1007715) (lf 1286277) (lf 1286277)) (node (lf 89464347826477860678565896) (lf 3408249) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 140200551866543) (lf 999920078253801626)) (node (node (lf 117108525670547) (lf 140204243271902) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449600047) (lf 1187975) (lf 7449600047) (lf 7449600047)) (lf 1026937276495052932) (lf 6510321745)) (node (node (lf 2214830107) (lf 3440927) (lf 2214830107) (lf 2214830107)) (node (lf 3825524759) (lf 17046839422) (lf 3825524759) (lf 3825524759)) (lf 14027432139) (lf 135805726957799)) (node (node (lf 15235063971) (lf 3490121) (lf 15235063971) (lf 15235063971)) (node (lf 105015911211163) (lf 138551351017536) (lf 105015911211163) (lf 105015911211163)) (lf 1531274456545656852) (lf 59930565189677)))) (node (node (node (node (lf 1335429) (lf 16980484269) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 3359067) (lf 99517413499043) (lf 99517413499043)) (node (lf 68723570810925) (lf 139652204838996) (lf 68723570810925) (lf 68723570810925)) (lf 1540278906820018198)) (node (node (lf 1695919) (lf 1144050661371723990) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 3277185) (lf 102816082665643) (lf 102816082665643)) (lf 106115691389089) (lf 139103053766869)) (node (node (lf 118208171548823) (lf 3219847) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953460911) (lf 1106016) (lf 12953460911) (lf 12953460911)) (lf 1035945575395639430) (lf 15504007363)) (node (node (lf 2214846487) (lf 3260715) (lf 2214846487) (lf 2214846487)) (node (lf 35737953542185) (lf 116559507521576) (lf 35737953542185) (lf 35737953542185)) (lf 14027448519) (lf 66527500738601))) (node (node (node (lf 1351813) (lf 16040943791) (lf 1351813) (lf 1351813)) (node (lf 56628003282983) (lf 3539301) (lf 56628003282983) (lf 56628003282983)) (node (lf 139101174472877) (lf 15301640288) (lf 139101174472877) (lf 139101174472877)) (lf 9076798001593970114710)) (node (node (lf 5570224147) (lf 8389615675) (lf 5570224147) (lf 5570224147)) (node (lf 3020251173) (lf 12483338298) (lf 3020251173) (lf 3020251173)) (lf 5033746499) (lf 69825498701911)) (node (node (lf 119307817394325) (lf 3227913) (lf 119307817394325) (lf 119307817394325)) (node (lf 12550840499) (lf 11275477032) (lf 12550840499) (lf 12550840499)) (lf 58829979607107) (lf 13134568226422339960868)) (node (node (lf 14966579351) (lf 3506487) (lf 14966579351) (lf 14966579351)) (node (lf 106115288604825) (lf 12080382004) (lf 106115288604825) (lf 106115288604825)) (lf 114912791199888) (lf 61030211084363))) (node (node (node (lf 756683911430455428) (lf 16040960177) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 31338833174565) (lf 3244399) (lf 31338833174565) (lf 31338833174565)) (node (lf 4228341807) (lf 138554169589866) (lf 4228341807) (lf 4228341807)) (lf 104576584825608357357961242)) (node (node (lf 46732801122323) (lf 16980345020) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218149) (lf 15436128358) (lf 15906218149) (lf 15906218149)) (lf 55531042021443) (lf 140202699579599)) (node (node (lf 120407194837147) (lf 3277077) (lf 120407194837147) (lf 120407194837147)) (node (lf 103915996995733) (lf 1187936) (lf 103915996995733) (lf 103915996995733)) (lf 1679437) (lf 57731273252903)) (node (node (lf 1335331) (lf 3473729) (lf 1335331) (lf 1335331)) (node (lf 94905178124558541550665754) (lf 136351925076026) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14430134467) (lf 130307900137643))) (node (node (node (lf 1679517) (lf 811059) (lf 1679517) (lf 1679517)) (node (lf 128105521160359) (lf 3539321) (lf 128105521160359) (lf 128105521160359)) (lf 1144019871287689374) (lf 53332555817045)) (node (node (lf 117110136316053) (lf 1148553160883421374) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040468655) (lf 11275395112) (lf 16040468655) (lf 16040468655)) (lf 47833655337027) (lf 1859683)) (node (node (lf 4093878293) (lf 3391779) (lf 4093878293) (lf 4093878293)) (node (lf 1396149973103820838) (lf 105563317338136) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 14027432133) (lf 131407143526567)) (node (node (lf 12013887651) (lf 3457357) (lf 12013887651) (lf 12013887651)) (node (lf 855787295844155546) (lf 14630469704) (lf 855787295844155546) (lf 855787295844155546)) (lf 121510599237781) (lf 68726792429613)))) (node (node (node (node (lf 1597575) (lf 1957999) (lf 1597575) (lf 1597575)) (node (lf 125905692598437) (lf 3342685) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115557187765) (lf 126458199326806) (lf 106115557187765) (lf 106115557187765)) (lf 119311441748167)) (node (node (lf 270353) (lf 136905775456441) (lf 270353) (lf 270353)) (node (lf 129205167038635) (lf 1106053) (lf 129205167038635) (lf 129205167038635)) (lf 106115557105825) (lf 139103053717709)) (node (node (lf 963857191877664902) (lf 3285391) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12953460905) (lf 15436144742) (lf 12953460905) (lf 12953460905)) (lf 44535120437257) (lf 8634112179769926238370)) (node (node (lf 6375596059) (lf 3260721) (lf 6375596059) (lf 6375596059)) (node (lf 66524279119897) (lf 125355600674856) (lf 66524279119897) (lf 66524279119897)) (lf 14966972619) (lf 136904835916005))) (node (node (node (lf 188423) (lf 17114718415) (lf 188423) (lf 188423)) (node (lf 6912598055) (lf 3457383) (lf 6912598055) (lf 6912598055)) (node (lf 7084401006900703232156) (lf 16912449632) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 136903762026649)) (node (node (lf 12013707411) (lf 8255266907) (lf 12013707411) (lf 12013707411)) (node (lf 7315267629) (lf 1089608) (lf 7315267629) (lf 7315267629)) (lf 14161584323) (lf 52232909938767)) (node (node (lf 7969822186296669536392) (lf 3260685) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12550824083) (lf 12483436602) (lf 12550824083) (lf 12550824083)) (lf 129206509478091) (lf 125909316706469)) (node (node (lf 53328528793625) (lf 3391803) (lf 53328528793625) (lf 53328528793625)) (node (lf 864792845361676440) (lf 136351522422836) (lf 864792845361676440) (lf 864792845361676440)) (lf 5704933443) (lf 61030076801099))) (node (node (node (lf 237573) (lf 15906513073) (lf 237573) (lf 237573)) (node (lf 31338833174537) (lf 3359091) (lf 31338833174537) (lf 31338833174537)) (node (lf 8523341871) (lf 139654889193596) (lf 8523341871) (lf 8523341871)) (lf 122610379350227)) (node (node (lf 46732801187861) (lf 8523735135) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719403) (lf 16644087928) (lf 3288719403) (lf 3288719403)) (lf 55531042086981) (lf 1144036915530088606)) (node (node (lf 102815008776339) (lf 3408153) (lf 102815008776339) (lf 102815008776339)) (node (lf 103915996881045) (lf 15436226662) (lf 103915996881045) (lf 103915996881045)) (lf 7315497035) (lf 13208364209916567371846)) (node (node (lf 6644080675) (lf 3342661) (lf 6644080675) (lf 6644080675)) (node (lf 105016045559987) (lf 116561118134336) (lf 105016045559987) (lf 105016045559987)) (lf 8043744303020015894674) (lf 1071986469458690250))) (node (node (node (lf 385041) (lf 2023635) (lf 385041) (lf 385041)) (node (lf 6789194545579406164104) (lf 3391869) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 35738356260913) (lf 68725718605909)) (node (node (lf 7822230218758660702340) (lf 8523849793) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819226791) (lf 12483354682) (lf 12819226791) (lf 12819226791)) (lf 56630687899719) (lf 6778806307)) (node (node (lf 10537361557) (lf 3195173) (lf 10537361557) (lf 10537361557)) (node (lf 1396149972701069334) (lf 119856968712216) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 15906480325) (lf 8781695141208057757862)) (node (node (lf 29139809902627) (lf 3375445) (lf 29139809902627) (lf 29139809902627)) (node (lf 35738222026805) (lf 15704342600) (lf 35738222026805) (lf 35738222026805)) (lf 990910679573217428) (lf 16980484331)))) (node (node (node (node (lf 873787397950718084) (lf 69826438324303) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412490009117514285188) (lf 3440993) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 103916399665325) (lf 139652339056726) (lf 103916399665325) (lf 103916399665325)) (lf 119311441649815)) (node (node (lf 1319057) (lf 136905708339384) (lf 1319057) (lf 1319057)) (node (lf 129205167022243) (lf 1187973) (lf 129205167022243) (lf 129205167022243)) (lf 869299194305052832) (lf 1135028616763703452)) (node (node (lf 31338296188951) (lf 3416479) (lf 31338296188951) (lf 31338296188951)) (node (lf 3959857203) (lf 16644104312) (lf 3959857203) (lf 3959857203)) (lf 12101424440460528091144) (lf 59930430971973)) (node (node (lf 10805829787) (lf 3424565) (lf 10805829787) (lf 10805829787)) (node (lf 66524279021593) (lf 138549740404776) (lf 66524279021593) (lf 66524279021593)) (lf 16040845519) (lf 136904835915945))) (node (node (node (lf 1237127) (lf 131407411994799) (lf 1237127) (lf 1237127)) (node (lf 127005338443943) (lf 3391851) (lf 127005338443943) (lf 127005338443943)) (node (lf 9298010295745849426076) (lf 136354743648356) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 136354006220952)) (node (node (lf 14161207443) (lf 8389615725) (lf 14161207443) (lf 14161207443)) (node (lf 11879686315) (lf 14362386518) (lf 11879686315) (lf 11879686315)) (lf 15235342531) (lf 69825364451359)) (node (node (lf 32437673631771) (lf 3211535) (lf 32437673631771) (lf 32437673631771)) (node (lf 11363464596172608782372) (lf 1187912) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 120410416439491) (lf 1062977070778040516)) (node (node (lf 87045020344130017658339344) (lf 3178813) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1116998273120665752) (lf 12482838586) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 5839151123) (lf 109412288176133265261609002))) (node (node (node (lf 9887797121271134814212) (lf 1071986469257216176) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89464347826477860678582308) (lf 3506547) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115691405471) (lf 122610245066955)) (node (node (lf 86321931657363) (lf 140204310388959) (lf 86321931657363) (lf 86321931657363)) (node (lf 3154468903) (lf 17046741118) (lf 3154468903) (lf 3154468903)) (lf 125908377182403) (lf 6510338141)) (node (node (lf 837756402579759250) (lf 3162395) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 846776247694688404) (lf 16644186232) (lf 846776247694688404) (lf 846776247694688404)) (lf 6241755205) (lf 13208364209916567142438)) (node (node (lf 87650737709102135901454371) (lf 3342663) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 103916399648923) (lf 125357211287616) (lf 103916399648923) (lf 103916399648923)) (lf 1531274456545771588) (lf 1071985919098699946))) (node (node (node (lf 1302673) (lf 1728691) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123400) (lf 3506557) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 4362592289) (lf 53332555767885)) (node (node (lf 1677910035) (lf 8389599329) (lf 1677910035) (lf 1677910035)) (node (lf 1450033) (lf 1105992) (lf 1450033) (lf 1450033)) (lf 98531217785703672605851654) (lf 7181459523)) (node (node (lf 12684894365) (lf 3309863) (lf 12684894365) (lf 12684894365)) (node (lf 3825639449) (lf 128653061865496) (lf 3825639449) (lf 3825639449)) (lf 5436465223) (lf 1908841)) (node (node (lf 29140078370853) (lf 3490133) (lf 29140078370853) (lf 29140078370853)) (node (lf 33539064504365) (lf 117661971955796) (lf 33539064504365) (lf 33539064504365)) (lf 1761367) (lf 130307900350669))))))
set_option maxRecDepth 524288 in
private def p2456956 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x15ac67a4d098b8a18c43144d0785ae0a2a682c7430e8215dc40580729a071d0c3a0857709c533c62ce8cf09a030a7c3ef4cff847a1e7c3bc4cfd90521f7a67dc885110133e637987e30f7933de5418a3c99e30bec0484cef9106239a675c711003d322e6458c33115630dc67588cf19de33c46758c8b186622c461c88ab186e22dc6108b4f161e2b1c213842500e633dc332866710ee14d467688f099ef322c6198cef19e222c461c83db11d933be6458c33116e308467b8155169e33ac4558c37158e33bc2128073101a232a67bcc8b186622ac61b88b118722b1c5a788b7184233ac6788b0f197e119c65e88e91196109c212887700e615b43344cf395062602678cc8b186622c461c8cf1161e2d3c45b8c21107232fa678cceb191630cc4588c39115630dc45b8c21169e2c3c6788ced0b32199c1ed88ce99e333ac6458c33115630dc45b8c21169e2b1c6788cef084e01cc67988770cc633d62b688ca99e7322c61988b111d630e2678cc8b186622ac61b842519df33ac6458c331156233c61b4ced88d2119c0484ceb991630cc4558c37116e30843498b4f158e1a540398ce9884a339e40788cc99cb20dc4734ce3944e338653c8a6699bf04240838cd499bb2de406a8bae99b70dbc3ac8cd9935a335e52a8a3699ab08d411b8c6f98de002a669c0c70bc1330e05e88809927222c23486d111e1322e6698c371916324c3e78297169e2b1c661842700e615ac4654cc39916324c3e78cc319a7324c645829d053e0a5c5a78b0f158e22a44568c39184215142a1853d1922007c048807319a6057419b8469030e0fb2669cc9319160a7414f8b4f161e2b1c45488ad187230842a28cbf003e328e0ae86649927322c14f8b0f158e324c43d8c91184222b461b8ca3198933464918a2a999f080c5ca4ccd820a0dc2665c869199313542ef4cc784620dba660c60d0bc232de6578a0299472b1c5878c8b053e324c6488cc09927322c14e8297169e2c3c5638c93194630e445488b3186e30840ad815d02aa02446428c7900e61f5c349859f0cc5328e6498c8b053a0a5c5a78b0f158e328c61b88ad1842056c0ae8155197e323c64280730cc6329e2bc87d69947328c6538c9319162d3c563817b07ce31e465b4c93992619ac61088ad186e1fdc6518c930cd630844568cc3919a30da660cc21116620ac61c4c939946322c14e829f052e324c61088ad186e33046618cc58fee1f5a661c7c9119933063e688cc997b0fb443c88e899272d3c5878ac70cd232fc61c88a9186e324c34a80729947322c14e829f169e2c3c56383e1194630e465e8c37115a3084648866b197f1b343658090997b328c61c8c8b07b22d3c5638cab196d32ee48f899d068132e6444870d110132de41588e9196b21d43eb4cb3923e27e42f04cb18bbe32be49489f6995b1dfc44e4ca9801608146404ca399160f8414f8297169e2c3c56388a9116630dc610842700e6324e3498669192317542e9801e99172d3c5638c8b192221ec43e83f11926328c61c88a9116630dc6108427084a19a4652c69300e5328e6498c8b192221f41f883f310f62d3c5878ac708d2119c64780910fb632ac61b88ad18421b2c3354c939916324443e83f107e62d3c5878ac7192630e42348467012214dc2a18ca49923322c5a78b0f158e324461c8cad191e1f7c65483f107de0cd419b8ca3003d32a65878b4f192230e46568c8f0fbe1f646458ac7195632a461b88ad1842150c0488467192a0fca656cc911872322c5a78b0f158e11a41f783f310fe0cd419b801f19521f746558c37115a3084366866a9957109c63c4ca9969e2b1c2a2853b194b30844568c371943109c21280729923322c5a78b0f158e22a44598c37184232442a28c9307e2325619a8337003d324e4548c37084e3252648c7dd18f2109c34a83f110fe19a2645cb4f161e2b1c64881791916056c0ae8c85192e323c61c88a9192a30dc63c8c92992f1f643ef82d10ada01ca645cc9102f22d3c5638c21192e22b46454c91969e2b1c648815d02a230844568c37193f31e44664c91969e2c3c5638c85194a056c0aa8c91003e0cd41f58c9f0fb21f7c63c8543186e02444548ca0994b32940b0817b184222b461b8ca78fee2342652cc21115a30dc4598c39158e2c3c6428b4f029a31e464e4c91969e2c3c563815b02aa321c2a28c790fbe30dc4548c9099472d3c58785450a82308404888b31943119c61c4c9f83522d3c5878ac705f6024442085991872324c45488b3186e30840aa8c78992f30844568c3719262d3c5638179084a01cc2b58c96993b20ac3ec4c9b910623aa64cc1f503e5325e61088ad119630da64acb4f158e22a44598c371842109429e807299272d3c5878ac70fba1f6c3898715003e05740ab8c211166324661c8c8f908621040484c8d927e24ce02f890f1265322e63c8c36991324240054c878e2615143ee4c858e261c5400f4c838016320602f890914e224c263fca6518fb2a0c4d34c7b94621d5a63cc805100601ca63bc5430d96198a63ac32f082e0fb2639c4d517e131c61bc838106b22eba637c07d121a29cc49f4c6d927e01f2635c92114f531a652b8a8314c9319e25c84b50fad31962e785d1003d318e11e877898c303bc2fc4c5f81de0d7262ec381070e2e9262dc15f001a01ca62cc02d016a05dc0af807f00e5) (ReplayFast.packedGroup 6 0x2282699c029004a34ca6a9c77f157218c444e4d3f910e36345548d53154a36645668d3f06de21bc4388d2915620e9c6ce877f113d36764438029004e009401182631306247c4fc8a270bc61cac55c8ac90c621e5c4514d3f910e009c01189a71252260469f4d9b910e009c0118d3f84c634a43bf8d3e9b33364c4438029004e009401182631302260c494891f134e28c44fc836f10de21c43ae85e309da2ae46cbc6311b2b17143154d938f162ad26c8c79f1b1f0eac44f4d8d804e009418e834306de362e63e899a9b131e9c6a64d8788c231d26c2c7a71a95360e48f8a3291df2af4001811f032603f44774d7f8f1235fa477c8ef1b032a9469b8d7f804e008c6bcc33d04c523be02b8a99000223bc446888b159a2b746bc83250292257c485896911f623e40e04d7986de269c4948a651af123be0da88ef063a0c945548aad1a522ac41d184171af535f64038d6788462332477c1b506de269c494899b14ca359c6bc8acd1a522ac40108a93047a319411f8027004a0d0c55483a311de2b744798ad9085a35ee18b84a291df2a6c54988ef0d9e1b4404848ef95362a4c31785090ee2024423288ee9acf224c6bc8acd1a52359a6bccd651125000e08280029a7315143354d25924e2692001cd25157a000c552811f06d634e46bc8ad4927f0ec449f4d79910e1dfc6948ab11aef0ec444f4d399a7235d64468d65159935ce36388ea9ae320c44734d6f8da235b641c80909a732a941138d65159a34e46b3cab11ace35ae3bf8029004e009401187050ef21dd42768ab5062e20c469a8add15520d0c4ce891f13c623cc28f8ad90b4635a640388649a732b3469c87051acf2b243c68ab49a732b343bf82271a7135963c38ab49ac710bc0394d61804e00944498a6714f226741a14d25957a000c552811f06d6349456a8d538f4e354a6afc92513fd35762f18d5b945629544fe4d598686355e4ff8d559442268a6a9cd2915620ec46a64d5193c6353e53c89f89a9b221c44f4d4b8756228a6a4ccd11341351e443889c9a4b046c6948d249a77201c4664d398eea23ec4188adc9a4b2af45528227004e00945588d25111a2b344ee8ac9062e1e8c4498a67123e26741a18aa91a6b0e8c10c82789a632a0c5404d2595622a941138a9b1526009c01280211a4a34c4566889314ce247c4ce834315520e8c4ee8ac90432013413e49dd8de22772698c02900462ad44498a6b1246279429084ed0ef21bbc38289dd15913496552802900461e74566889314d6248c4f28ab50a421d4c4ee87a315912a4618b827893bb00a4013872b136b338c44949978d8e18ba49fc31704fd244e378872a80b7279452a8a6a800704140018193157a089c69b8ad5110e1dfc08f805b153200a4013802500462a441b5836d046208b45668ab50f222b2438287790eea13b440b882910622b4456e88b11a762a04494899b13c2147c69c807d127a242c4f885ab037a2ac4487cd41113d000e08280028a030f34240c92913690f2e013802506850cf66928984800b14842c5898680072af4001811f03262a640148023000a2a441b5836d046208b45668d3507962b5455a833d10ce21a4240891f13c634c2240c88d0052009c012899d13f2289c1a185e30e562aa455c8ac90c621e5c69488a3074e2ac219ec05900ae2a640148023000a0004548833d00fa24f449f89411216243c489899312c227740a485010a42278449489b5079a1204182433d85fe06d40138025132e27844f18929123e26d44ce8d47079a0cf45568aa91a522ac420b83a70945351e17f81b5004e00941fa84811562128c6a0c3a71a5f0d0c5544d218f2e22721e5c193023e08b41188d35156a0f2c54c8a911a41263e290858b924a279a1e5c11f1a5d0f263fe88cc800708c400143c389f618242c587568007000c0c982df131e0f2c1e183c9078a35026a2c60911ba281c6a1ca69150d35065668227023e016c54c8029004e00940118a91020a2af44468d350efe34dc56a8ab50f222b2438287750ef2205c41884ed15ba34ec54089291336278419e851f155234e403e893d121627c42d581bd1a7f2ac469ec3a7113d34ee46e86e5158934e62d28ac49a6f1e4c55a4d35953200a40138023000a2a441338987124a279c55a8d31932e148403e85011282298c4ee4d2b8df221ca12ac5bb0d6e13ec304400380ae064c00082df1a56052c12a811f15322a44082823100062b546988d2180fa348449e4d338b6a178a698c255023e2ad4697c99713ca34964918a6b1125347e4948a651125245e418886280072af4566898f07960f0c1e4805915322a4455a800300fa24f448589931a520c12001c0591532009c0128003132e278c48f899d067a2aa448b8d29051a262c48589930609265e01480231a3d245e296888d00ae2a6401480231a522ac41d38d25132e245c4b681c10b4a1aa429289e11252283c37588a10c9a18c42da8ab89a5b10b42514d2b85be257c690c90b1a4134a60de8ac49a4f1e6c44e4d2580b22a641824d23885a2332690c99300b22a6424183049a3f14842bf8524931f016402b800300020524145896514a2263a68ec31f08060cfa68dc31d06fa08c41a1875d1a33266c68bca831461345643c88770bee17e41ad81871a2715d40394d1189aa1caa687c6f10e51343621480729a1722dc2da887299eb)) (q (ReplayFast.packedGroup 6 0x18c455c8ac50a3e2ac40148025195a179c487c9f913fe247c49289a3110e369444f890f074e36d26d2c983004e008c3bf8db91b4936d618e8aa8995b009c012866d0d022b6446783f5085a10745548aad068e0c7c4cf83cf124226e228fc8870052009401181bd024e23f44ab895915ba247c49189f913ca179c33786e71582147c2e686c71b69001655e888701fa00a40138025004637d45588d8915520c746df836d000a2ae41a1899d1346247c492895713c627fc09385e7156a2b143748cad0a4900164438029004e008c2e2862b1142227455a84ed07621dfc552800504c536fe6df8dc89ae7255c48f89f90bce19bc6b98ac09beb03f455e8df51572221c014802500462b140de812712ae256448f892313f2279444e85e70efe1b9c2928ab49beb00940118df31246256469481269be7221c44e877f0b8a18ac2768029004627942908ab49be312cc2864def863a0d0a6dac4ed0c5d34be21188d0931305741f94927901201ca3a6c42d119d0f1e493898880b334c45124001820a1d3455e800115aa2b1448288f915622b7402c8da880031d3455e886b000204f40138025004637b40938d2f12ae110c1e3891f155a26741a18aa918ea0cbc55883ed084636d26f6c88710d2219c0148027004a0de41c4837f070a2a945548ab11b12227c318877f0f4a2ae455a8ac91bd735746884d2f910e21a401480250046049c4ab891f13f2178c55c863110d6255449489a71a5e0dba3a6c1050e99244e0148027122537a64068dca98d731ac4cf498f931e28e26f3cc6b13f5379637887569bc713dc6f0c6f10eb9377e6c08ab89bbb37444c14ddb8b3a218a6ecc6cf1baf21144734d6f91d235bc4754dcd85ee02426d8ccaf15011d3655e8001027a00940118db115621d34221836506d2049c4ab891f133a37346d48adc9b9b110c2298aad004e00941a18c75155135b654d8a931ad926fe4df84149b130e9c4504d3794f226723a6c001004a008c6c4822706ce0dac093895512ae25644ad8929123e248c4928a81133a27e44f28a6d0e9a2b744458dcd1a6e2b526e6c88b1b72243e0138025121d1d363a68ad51ad6223456682311b9a2a926eac787112537361138027004a224c1a1877f0f022aa418b8dcc9ad7089c69bcab5112634dc3c3878d154a2b346b58ac88e9b089c01480250046221c55a8dd50c622b1455c85e70dce1b7c6dc85250a3e23743a684ed102e1dec5664dd5910e350601380251a8222826e6cd3515913626000813d1b9a0de41c4838d154a362456a4dd393c6374653c8a269b9b00a40128023024e25544ab8929123e269c4fc836f10e20c7419285e315522ab455c8dcd15aa373c6c38adc9b9f23e45624dcd8c6237226e5c80f00e537260138023110e228444e83a707621dfc5548aa5063a098c1b78dc798fa26026e2ca2112b5370e4438d089b6336c455e495f94e2257a6dfc887113a36e63cd87a7159a08c45524db1870a000407e80250046049c4aa89571252247c4d389f91b6236fc6e28ad912022b546dc844306de222c54d8a930052009443883251b8537162218475027a00a40128dc515ba23ec1b78ad5063621c418e8325110e178c5548aad1572108c1f88d0905e606c42384dc59116110c54d8a93005200941b78dbb10e20c9456a8dc38bc62ab455c8ced0d9e34226dfc36b027a36fc6d74dc18cda0fd44674dbf92ae247c4fc8029004a222c6dd8ad51a5e18c45628ab90bce19b43378ac11b7b173436386649b7724145624db991ee2b726dbc6cf012136d656c8903158936ce19783ec9b6336a46d7cadd1b5b23f4562496194e62582697c957123e26740138025114222746d58aa5075634ba6d5c2310f362b326d4ca9b1526222c6b6c8e911d61b443678d6c800304140004da584c61e9c5524d9b88460fb26c0c029004a354a6b0c4e100e5354e2d985e29a67178c55c4c8f9342098c4c2c923130923be439825d93362a0c52b411f8d8a150c335405995362a4c445846108c61194556809111721b3c5688c8f11cd015e54d8021119e233434b86990007204c039400191de2af46b08d291562221c2218003023e064c09e80fd00b2015c54c8027004a008c00083691b022b346998add08a6115c556814918ea257c554890b0686264c4ce891f1306364c12e8aa49a67221c0da8027004a008c6d28ac11b522a946cd8aa9068626744d1891f124a260c4ff82631a66354a6cdc8871b360e9c45089830c62247c55c89f91a6536a64438d938f3e35da6c0cab1088604f402c80571532009c01280230002364c56e845308ae2ab40a4895f1216264c6c08aa518ea2aa41a1899d123e260c12ec30504b936066c08ab09b27221c0da8027004a008c6d28ac11b022a946d48aa90686267448f89831b26098a6d4c887004e008c1d388a11b2618c41318ab9131234cc6d1c927140136060da83b11b4135864778abd0006047c6b08acd08fe2b546c08ad51562110c0da8da315ba114c4798aad15b2107418b849e9b4722346bfc83111d1358608f800315aa35fc552847f06d22b546d18aa91aca35826d3c6971195368e55884431b45369654d8a930b9a1b1c332866b0c5e06cc47884bb0ad6165464785489b470e8c0da8da1862e12826cfca7914ed34fe698899a91df2af44778ad50006047c07e8d3e9b3b18c44514d998c62) (ReplayFast.packedGroup 6 0x26b41b94e77863e2cda73ac81711d1245e05180a1122d39ce26a84f7168e1b1c5a58b4f0b6a19bc2ef4e7190622182737c93100bd39b61bc88929cd7028c0508e698efe2192733c6f3014602843f0886510621dfc3ab8b569ccb118424f4e638b66398606a85e09cbf1e3426a87269cbb35743934c899216322272dc44307ea127a72cc4f70c11395e1c688929cab0fd4729c4a31675392e7258a6c9ca31f844324e4f8efe39360508e209c97357c2f04e4981aa0d02723c4d51c8b1c9c721cd5b0bbd047e2e6811e9c830a14144864f0c9a050c0a3852f0a56320a71fcd490e5110ee25a856909d110e621d806d087138f62e386649b4f38ec6b1880d1b4d38ee46788cd1c731a646f44e37817a044a6b1c4311ac538d62b9856f0e7d38ce41a82410ee938c667a85469c5f239c475846519e137ee2848dfa9c5b15d42714e2b911a007428387730ef220d41214e298aea13a2713c83510c538967128837106202445778b170f162bfa712cb2f167e1e2c4188b569c4700fc021862f160d38860318065014620544324e1f913e221c55f8b47183e304447a8e15183938765fe87911885384e70788111026384a70dce190efe385405080a3167e21943c8880716a538663bf802f00622adc3c58791159e2b2c70bc7050e853856707880f101a384e65280731c2310c44674e0f919623342178ca49c1b0e4c02281269c17307c3188c0e9c13381c5fa87911731381e3c187851719329634a8ca49c0b16642c688629c0710b41ad4d958c663652700cce11125372e0c085791b9537fe17c827e86230c441404dfd94aa27926fdc8330ee537e63f0873e9bef089c1b74ded9a9e299a6c6c2cd00e5229637782270ee90d8e0008aa11536008456a8363114a0de46f6887911062b7445a88a9116622c45568ad915822b446c68aa906f62ac420e88cf119a1a5463c4ded913e37b44504dcf93fe1cb44928a2c9b1b2a6c01083ad0846233c466835b030a31e268ac3ad11412a961d6889e86c72b541b188a4931f263c3ab47519a9e179a1b1c3791b9e1dfc6fb8887110a2af4566836706ca0d8c3a88aa906fa2a943d28d8d15911d464418add110a2b344438abd00022a846f68d1515722b142d98029004a1abc2f189f71252280c52b8a810c1221cc3a888dc9bef00045508dcf1bda37ce1bc88a09bdb18dc31a8ab91be62af26e7c37900022a846d58887110a220c4538abd159a2b7431b8dcf15722ad456289f70b6613dc3578ddf9252280c3044dab86f2227a6d2ca8314e9363655a86f109ee244c6d4875c914b229456a4cad925228c43ae48a5995a2aa40008aa1004e00944528abd1b1a36ac4428acd063a0d0c4ce89a11346247c4918925130628ac4ff8dcf114e1dfc4898ac90f4a2ad46d28aa49b5700045508cad1552229455e8d8d113e22846f68dce9b1b009c01283b3076a2ac4552831d068626744d1891f124a260c4ff8dab1b9e22744428883159a2b74118844d1b19373e31b8dde9b7f20ac67748a5995a2aa40008aa1004e009431a88871b9e229418e8dbf0685373e4438001154218d46568aa9004e00941da8aa5063a0d0c4ce891f130622746d5c02700461dfc6d54dbf9b9e26826d6ca8314493696013802304621e2c1314a0794d2281a656cdbf00022a841d68027004636b45588df70efe32b46c488851a2a2b3455c8d8113f227f448f8923130628ac4898ac90f4a2a941188262995b000455083ad1bee18dc55c8ac51b4a32b26fbc89f114e22144418637159a2b7455c8ab5158a13dc2d98cad0d5e37d665b86089b5f2a0c5014dad9b7e000455083ad1b5e36b456e8883114218dc55c8d811b4b27e448f8da49be736046f6c9fd1b9f248c5158d749b5f227c4418dae9b5736ac1314d1590f22a6c01080ef1a2a0d6c166835c9b7f2af44438001154236ee1d68db78c6a22826d4cd17144935d63bf879b0f4235c66b88acc800304140004d7192262b226b6c94314a227126b5c2190f461d026b2c80f08662332694c435086636fa4eec4f70ead015e383888080032af402b800115aa0e5c013802500460c741a1899b133a24a448f89a712ae299c09388931aea000456a8d291562373c56e8da9088635ac1b7495984321e8c38387f50e81015e0008ad5157a015c4458dcf15b9015e0008ad5155236ec558838d1bda2b746f98ad9085a233c3368057159a2af454d8a931ada118c2328db71ae1015e2168029004a359444989dd14ce2b2448f805713f225626f9c8ff158937b60008dcf15a937261d18d7a9b7f20340394db9865e105c1ac4db587460c5c24c494780fa24744a34001820a00026b9c403079d35065188a8313c134ce2dd86a70c9d25662f38ab8921f21f43ec451f9302098a000c0fd157a00046f68ac510d200a401280230a3e18c455c85e313f2247c4ab8127037a243c558451f90d621a444380250046147c09381bd156235044d089a3124624946f989ff195a2ae228fc029004a255c4ac891f124627e46f98d3280032af40008379110e227c3d383891549001644388a080032af4443800101fa00a40128023000a18c45628ab90a3e110c4878ab1037a11340938d7315b9243e4878cad953600a401380250042179c336868115b2233c46583f5085a10c421787e1155201cc1a388110bc62684564886d124628ac396451f956a))) (q (q (ReplayFast.packedGroup 6 0x256c7638c811d313aee04f809d00fe2b9c077835d02660ccc08c4c818cda080c59981f5098e157c75d80c701de32045954ec78b7e0cb44394ebb86ba21fc2fd4c81873e080c59981f904022b8c54d8093085a2cec59f80450996049c00581b919013a8e26a8b3e9d4319a45a5493196b627e45138755165e08040fc8203166624745af878f1cda29645a18ead12622d3a74cc7271d031f8446549318de62d7c5a185b31d1217fc0fa863d12621784063835d074a3aca498c6f30b663a245718a9b01261a043418b6300be24c448589091d323a841ac84cf08463a040054e9982623a641af4e6d8eaa2cbc48e8b5f04062ccc5a38ea31cda3a7e1d28eb09cdb2d1c751891d16be1d545978203144e07d45ad86f31cda2d0c74f8b630fc63aea74fca27123a1d5459781f5040608040fc8b471d4639b45a18b3313f23a7a762ceb5119d3a7e5958b2f16be1e3c5ad8b3f09aa3a7c3368ec5119d39b65a38b2f16be1e3c5998b5b0de6020c03285c5169e39b41df88ff16c610b446785ed0d1e17bc2a58ec69d9719b4764c4c70bf53b1e5978a65125228c4761835f1d8b10b41df4ec395ce2a7c43e83310666007c26284ed0a0e2d5c760c2310eb93a8e48e8b5f1d463afe5b18ebd91fe2d3a75dce5f167d3ade59f8e5f16853a8e3aa8b2f123a2d7c3c78203166607e41008a2713f207d45ad8ae31536024c7518b2b0c662cfc5a18b4f09aa3ab475b80c70bce178c3418eb98b6e16e46414eb7813e0274099836106ba03f4216842306362cec59b838b088a31fe4498c7f06e13a8e3aa8b2f123a2d7c1018b3303ea3a8c5a78eb506c217bc4674eb5885a3ace4828b3a9d47046c1018b3303ea3a8c2168eb19d562cea757c3310666007a756c6f30fca135c3934eab920a2d3a751c061153e0d641b0833301e93a7e37987270bce177c3f28eaa923b1d545978203166607e41008a59144e27e40fa8b5b0de6247474f8ea3168e18d43188b3f16562d0c3c887270fc21f8c3f28b63119619b42f385df1d5716dc72a4ea396b63a845a18b3f0f223a8a754c79b113d3a9e0928ea5934e2a0c4aa4ea396b61bcc39387e10fc62d8c465868f0bde2d2c1ae85bb1d113a8637985b31d12178c063835c9d3f2d6c379889b1ca21c9c74ec791167d3a6e2118e20923b247459f4e81966e0ca445c88729cab2b8c54d80930196034c641491d9d262d1c39284c70eaa2cbc1018b3303f2080453b8a59147e07d45ad86f315c62a6c05180a109aa134c2658b430c6e2d3c59580451caa0de444d83a710c62cec40b8105037a04944aa8929134e280c740886b10e20ca43de860d0016160c353891d12353a061b98371046211345ab891716cd39565a78b470e32020c03f806500c6018474085b10b7639545a588150d1e233c2fd8423069e03a40af86691c7a152436d84c311062202740c71916b61bcc03280631d023a2440a83591d33108c74a8b369d2f1e6c48b4e5595c62a6c04988690b7e16ec0058b4b1212242c498805f1caa2d8c34788ca9cab028404f8687118e240c72a4e81969e2d6c744835d0bde232c5b188ab10e6240c59d8db91d013a5645c832510e53a460de8b3a9d130c6c197887311722cda3aac1f5014202743aa8b571d122d7c3cf828107623a4459d4e938c622cfc26a8b429d23245c5b38e8f91fa2d3a746c78d167d394605180a11ca12436539890c991b323403e4e898eaa3a245ab4e8b820a183a48ec531123a27b206ec94b01b93a263ce89171d0f2d9c742c8f9169d3a0e08283729aa70c741b84c5f8f861efc2ab853092eb0eac14047558e9207d45ad86f30146028404e80830102317c3aa87e10fc61f9c3f2872510c221945b1881710921e9c5af88cd119625d413b82270eb228c44948a6511260e04599842d070e2cea4bac3f516be2cfc4fc8c5f049629644ce86f306f2224c532892914621d643ab81d109ee13c45a38d530d1e18cc5a58b2b116e25d4439831d1666108c740c325166d25d65718a9b012621c42e1800b1212242c498897500be081c739c0d10681354e59f84f7168e222c276866d168639cc2ef85b10c5e04ac3204c5f8f062cfa3adc0d51aa51d563a48a2703ea2d6c37980a1013a1c9c59f84d516861d6c5af875506f2317c13b4e7d91f22d9a62fc37901022b9c1248381071a07ac5998c5f16551d565ad86f303ea2cfc26a8b430eb62d7c26580a1013a224c5328929134e28c43aa8277044e1d643ae88171032207440d84f71d022d9a3aacb5b0de607d459f84d516861d6c5af889314da24944ad8a65125228c450189a709961c6405180a100ca018c73e88171032207440d886116ce20543aa875d09ee3a065a3863311162cac474844315c62a6c049836f06ea0754194810118dd1d5640d81f50eaa110c74083a3075e2ccc595831d1cfe0dc23aac75510322d9c40d881715c62a6c0498e7511da222c3528b4719be1842740c08100fe110c2358e811666108c19788cf0bde0d7a740cae31536024c19d831d07760dc43198cdf168d39f63ab875909ee145427a8b470c662d3c5958e7f024a39f40de8b3307462cea73fcae31536024c07f810119a939f618e8ae31536024c1b881250246064473dc0c919a91d6e05180a1013a18c431b87a7168e2cac431827b050213dc40b822706f20eac3ad8b331cf328dc18e81051246) (ReplayFast.packedGroup 6 0x3aee1268ebb119e3a3603280611d193aee5ad86f301ba046c1268c81018e020c03f806500c22a7c467866d0bde2d0c07a801b017202d42a4866b0db63a1c5af8e930e5a3a866ad85e69d1b17bc34e4e698a9219aa640c24d0fc22d6c3f188cd16c5093608d80c716b61bcc05180a100c22a7c1268b5f1d1a1f843f18b631d420d5c1aa842d19022cec7348a6514ce24a448f8a3113f223ec5b388cb10c219b42f7881710622d0c07a8b570bc202e405987570b6616d42768b471696265e44589969d433a341268b5f07ea031c06e8b33072e0d1c4ce891f14ce224c74dc77f1ca13a361268b5f07ea031c06e8b5b0de63a6c5998397068e26844918a2b1d1a1ca274dcb5b0de60d5c1aa8c810e52289c48f8a671d7e39a62168b3b073a224a640c0a1013a1dfc3c78281165d093608d80c701ba2d6c379808300ca018454f824d168e221c3188e93168603ec07a834f0032006c05c80b50a9232043968a2b124627f42f185e70b6a19b47504c818e32028c05087e110ca1e6c734424d87ea046c38c80a30142018454f824d19021f8443288cb112a1e6c2f780fb01ea0d3c00c801b017239a638b8880990332045a74de78a9219a2640c0dd16b61bcc640877f0e5228944948a31167e379c3cd8b569bcf1dfc27b875d0f4e32be1188b2e99032cfc06e8b5b0de6094c3948a25145624a44918a3113421d5444f888511062d5c5b3895b89ee248640c87568eab0fd4063837906aa0d1c59942538f221e0c5978b57110a364c48b8b3b11fa2d9a126c0c701ba2d6c379871901460284032806316c6205445587e3169e09345a1825314f624845148e690e51094e2f787e31156028c050809f00ca018c463890311ea19c459d8b6716962184432889b094211844728c591c7909362d986811bce178206ecb5b03ea037448f89571352272c3aa8b5f19022cec129895b165e080c599824d065e0d741ac80c707ea108c6578b63168e22ac3f18ebb1d362caa75dc63716862d3c59f85b309aa1a042f18de79bce231a126c6f303ea256c597820316662cec59b824d018e32bc5a38ebb165618dc5a18b3f0b6613542f18ecd93ee3b2e4948a571d293aee59d8b2f166e09340638caf168e3a6e1cc81051d7532be31a8b4f167e2cac0de80450732049a126c1f5013e02741ae836106360fd41c1844506e20dbc07e824d0266121459581bd169d094e6408b3b0eaa2d7c06e891f13c6272c4d4895703ea2d6c1bc889b113232bc59983ab075a2cbc5958e9b166e1114192837106de04141138253049a09441188b4716ae3a4c5a78b3f0a4206f42768485024e1de41fa80c710fa0d7a74dcb5b01ba247c4d4875516be320459d8caf16660cbc1d68b2b07562cbc44d837912ae07d438c80a1169e2cfc0de8045024e031c74d835e995f226444d837903ea1bcc050809d04062cbc1da827b1656089c18e837306de0414221844d168e2d9c3188e93168623ac06a86c7169616d468585e3195e295a640c75516be32041d883a7165e080c5994c818eaa2d7c0fa895b165e080c5998db919021dfc7644c8183ea1d545af895b165e080c5998db919023b26050809f010201fc44f84a1110611ca640c1f50eaa2d7c4ad8b2f04062ccc38c80a1013e019403184a3085a20543cd8c809d3f04145954e89820a39ae192837099032cbc06e891f14662d6c37980a301422d5c4308a77902e2796118875892b7028404e87a705011d5606e891f135228cc53387551d61247627b875c921323ec5b3475583ea1d544848b2f0142027c04e891d06f20e8c4498b330efe1e0418e827b16ae089c48b836f16ce24c62218453093e107459b491d8142027c04e82810efe224c251842d07022cca485c8190eb12426050809f04061e3c599842d11260de4251475583ea2d6c379871900ca018c40a8755165e39ac05180a1013a224c1bc82770502089c3ce886116ae205c3ac47558f1e05b61c5889281bb2d6c3798a2714b229dc3aa8b2f04062ccc48e8b5f0f1e24c464080dd07ea0d540b68b3b085a105c5b18b3711561f8c74a8727118e16c4765416d8eaa2cbc48e8b5f190205b423a83be82db080c74f8b3281bb24745af8e6d0eaa2cbc3c78c8106f2224c535892313ca299449489a71262080c5998a5903ea2d6c37980dd165603bc1d2835f16762cfc18d887f065e3a2459b85bb088a24045a5837106de2d8c30282510d1e3b2429040dd923a2d7c7368755165e1e3c6408379112629b4492895b14ca24a44d389310bb2080c59981f914b207d45ad86f315c62a6c76a835f06363a242de85bf020a0dcc0058ecd04a22424092890b02da037276ac91d16be39b43aa8b2f0f1e32041bc889314da24944ad80c7020a3b32769c4d30e4d3b462de8c889d9b0de475dc123008a2cfa640c931123a2d7c73685ff0eaa2cbc3c78203166607d475d8b2b073e224c5328a6d125224944d3895b19020d641b0831b018e04141b98251024532064988e6d123a2d7c3aa8b2f14ee2d6c1fa8c811d9a2d8c4558ecf8fc6231a766c78f03ea080c59985ff1d762cac1cf889314da24944ad8a651252269c216842316762cdc59f80451d9a0d74063810502453b3618d8ec7820a3a66222837099031d545978203166639b4498891d16be1e3c52c8a2716b61bcc3368ebf085a108c59d8b37073622e44498a6d124a)) (q (ReplayFast.packedGroup 6 0x1bbc5a18b470b6632e43828ceb16b62d4c12680c501fa245c3b188e908c22cdc3068e951dff281453c8a589d6322045a3807f15ce3ac45af8eff19721c146758b53049a0314640889f0256045a640c77f19013bfe3778b43168e16cc5738a9f16ae3bfc384870b003e2cfc31d84f70c12280c5048929124627dc51b8ee1018e0314095889f0efe1e94657875c9dff2d5c5a18b471dfb2d4c77dcb3f196f16cc27b84d50c1232dc2ef42538efe1e1444f8b2f1cce0ed41d58253165603545994ceb95ce2a7c3878cea9de7028c0508893124b1dfc43188651062201c5ab878116a524265a18b47124a2d7c48485b30d4a19b4041807f00ca01845a786db0d46241459d8ef316560e3477c8ebb9d76299277cc0a30142027c449877f10c6219447288c9093d3bce04f809d027204d41d78379018e2cbc7708ef313f1249649288a1010601fc44186da9b47105c239492592122d1c5a186a50cda027c04e83791df22ccc77d8b2b026a0ed41d980c7165e2cec18e8925113a22144418b5716ce08c4226836f1362368c770492596862d1c77e8b5304060d0c4d1892513fe3b8277ec5b30f2e2cfc5ab84f71beb37d47704efb9df23bbc5994ef986f216cc1d683ab074e2cac5978b3b020a18345018a0b125224944fb89af1df22274442888316ae2d9c118844d06e93be659f87a119922d4a777c5b319830354777490981fa2d0c5a385b30d4a19b405180a1013e027477d8b3319822d7c3068ef91406031c06a89291656299409d837911261dfc59f87930f0e2cbc5ab83af10c62cec418890899832d0c33686a51df62ccc07e8b470b663bf459580d519813bf659980fd16862d1c2d9809f013a01fc5738119063a006405980bb017a04ec1bc83b507662cbc59d8efd135e2494505860c9dfb0204031837306e208c4221844d088a2d5c5b38b37110a23a41f9883b05453bee04f809d00fe2b9c77d8efd16be045c1d6813a9dfb03f45a385b3013e027403f8ae70c1a280c4948a65022e04ec1bc83a911262cbc3c98b3e9df703f45a380c71df316cc6604ef780ca018432b869c9deb36bc5324ef3923e299c59f8ef18f26224a777cee91dc13bb62d98e9a9dd7018454f80b901f13ba675d89f68a3314641a04ee79142121c040807f1dcb108c2354e678146028441587f710c139465ad86f301ba32047288729144a24a451883690146028448b886316ae205c3ab8a8189ee2cfa1b4cb4f167e2d6c37980dd19022d9c45886af1ca21ca45158923134228944948a810146028404f80830102218c40b884911ba221422188fd113e2cec1bc8369074e127c4388b331c430fd419f4c8181ba2d6c3798c8116ce3b9459f87291b52256a640c0dd16b61bcc6408b630fc61ca451289291462388459f4c8181ba2d6c3798c810e521f844658b3f1a222d0c73385e91dce16ec5a54c81944a24a43cd8b3f16ae3b8c2d885b30b762d0c7738b4a947b16cc2ef45199b5e266a129cb3f169e14643bf82528a332cfc28c85bb169621a42d88b5b01ba32045a185ff0de6028c050808300fe3ba45b386db1dca1ca45128929146228f44ad8eeb102e218a775cb5b0de61ef42938e210d1e198a774cb3f0a3216ec5a585b116b603746408ee71685016602c87289dcf220c31b8b2b167e093406e871916b601fc032806300c22a7c77388150d1e17ec46784e5096a12e400d866911020f7c0af4ee78de6028c050886510c21e9c3cd8817165e2d5c02284f70eae28c449489e1144a148439484c70fc617ec3478b628a332d6c06e8c8116861464733cb4f0c6e2cac06e8b5b0de6399c5b386af1dca1ca45128ebb92523aea772c0a30142020c04087e11ca21e6c42488609ccf2d3c1b480dd16b6028c0508883113e1e6c5ab84f71dc624a45128d0f0fc21f8c4308b63102e232c733868f146e2d2c49186a714121822771c4f711062d6c3798a03146218243ab86a51d23205c473436981ba2d6c37980a30142226c72888630e52205c5128929140628c452b8a8106d22d9c48b8edc86d322c4357887311ba0da4306451996b603746408b43169e18dc59586f30efe1e0c3c88b57165e245c5b386af1ca23aec4948955144a1cb428c8ee306f20ec474881269dc7221444f4ebb94063a6e082860c99031bcc74d424d81ba2d6c37980c7049a2cac75d8b43190218d45a38b3f1d3716cc26a85e313fa248c515872d1d363442640cb4f16be2d6c06e824d16563aec5a180c719022d8c3798b3f0f1a13546888a271456247c4918a6713fa179c3368ec59c9e3b145994edf885a2cea76dca8313353aee0638c8116c61bcc31b80ef0bde2d7c5998b3f0f1a393c533891f144e3a043944e4f8702224a640c6f30fc632045a186371b9d32066408dcf9d7a2d7a640cedf169e2d1c59f868109aa373c770424d81ba1c641268c811d76393c5af8edb169d3b862d985e09dbf2d3c3188e9316861cb43408ea09c4301940318719102a2d6c37980a301423884430879b102e3b764ee8b569db72d8c050809f12062cec251889b1c41393e5b1871916b61bcc050809f1202393c59d87290946289c1bc8e009daf299c4494ebb8e32046c1268ebb1dae233c2f786409db31e04634c87318d2224a76bc061153e220c46785ef01f603d400c801b01720ccc4408e970e2d3b5647e8b3a92b71dfc3cd895b16ad) (q (ReplayFast.packedGroup 6 0x227a729cb470d4e16ec45d80fd15c6028404f809300fe2b9c54d8117064a18dc095860d16be28145058a79144226dc50889af1cce2d6c7208f4f079a0dc41fa83871ca53d3e050809f088611142508b3a9e9b03f42a580a1013e01fc5738f4d11d621e4441888911162d7c5ab8b47022e04642dd86a7025602ec3068b3f0942366c501878718ba347a7a6c07f15ce118459d8f4f022e18dc7a64f4f88c22cec3188f4d920a2d7a7a5c01b02ba39a27a4c88b0c513d1e04f809d075a18dc79a4f458b763a6a74fc37907663a7c1b84f438142027c2514f419cd62cda31ecb5b105621822a5c54b16c618f46e74f318efe224a761ca0f14ae193c439813d063a0c945998d87166d3696418882b16ae1be45ad463d8a962d8c798863d0cda028c050809f11063b0c450889f0c6e1dfc5958b4f12062cec25084a30f4e1e6c3d088e508c20fd45978b5716a6218459b838904621bc43f088af064a3692761cf311106152c5b1866d0146028404f83791d86226c59f8b4f12062cec1d883a710ca218c5978b330fc22394418882b063a127c5ab8b5b07ea1e2c11888ab0df236964638da51251152e2a5863d010601fc34786d49d8722743bf83791e622d3c4818b3b076236241d9879b0f422cbc5998b2b16ae2cfc5a9831d0462011437882031d86098a679c87304c633cc52b454b8a963cc65b38f311e7f2d8c79ec8f5169d36664438d989e771f844304f398de23b0279bc09f013a0de41c0838d16662cac3198f3581de04ea799c0a3014222743bf879b10c21e845ab87e112462d4a798c63d010601fc34786d89e5f1be43ab4f2d88860dba794c31d067d3b0e67989289cff110c4744e75818e39fa494c9a714620dbc48fc759088639d23aac0e906bd0efe1dc80ef077d152e03080650d8e1a847338b5b0c7a2d3c44585c50a962cec4828b5f0c62228444e877f0f4e1e6c3d08b2f16ae2d4c37c891f102e212c46689291666080c795899b144a1cac3aa8e7f898e17e2494c065153e0d241aa88810bf212e4272491f96b6222c44e879b16ae1be43d08b530f4e2cbc3bf88a106f2028c050808100fe2b9c43088e90fc2110c2358231123e18ac07e8375134e24a451289231666345419781131cdb3c0444049238406343a48fcb5701062b9c276850d0eba12fc51b888112460c6c4d6836e8a97020c03286c700c21a84733854b16b618f45a5888b0b8a17fc05180a1013e3cb4792886111d21dfc3f088c9100e110c23084a316a62cdc1bc86f3064a39fc5ab8f230f3a2d7c597889314ca299c494891f134e28c451383710e521c9c07e8e6d0406131c3158b330eca3b0c4404e7f864a2d4c37983790efe39fc5af87a7074e2cbc599823104060dbc3948dad9b5a269a73fc32516a61bcc1bc877f116e3cbc1d783a316562ccc79488931036299449489a714ae0dbc1b888730b8239fa797c8910e921ea2796c6c71696018403286a11cce2d6c45b80a30142027c40b88e51062128424f8b5706f20fd4464841d085a1be44328b3716661dfc18f8ea116be3ca4597889314ca3cae4948a3113c93ca618f877f06f22b8c54d8093075e2cfc595889314ca24a44d38a3114ae1d643ab887309e213d42e18e7f19aa11441b84ea18efe0de43d387a1165e2d4c1018231067e34643ac463d80ca018431e8ea10d8e1a72750cef70c7a2d0c05180a100ca01845b38b4f0d3a386c3fb8ea10efe23e447e886116be2cec41488870f4e1e845ab88cd167e2cbc5a983f5083a10b43788b3716660c7c78583790726228431a8b2a9e4f1f441f94ea18fee028c05088649c37190c5b385ff0cda028c05088f911fa2d7c59d8f271c3e21941d887e1100e2cbc59f8b531c363a82793c66d0146028404f808301021dfc3d3879b0f422cfc597884916a621843f088c91d42128a792c0a30142218a791c0a301421e6c4314f218fc21c9a78fc0d506853c7637889e49e371e9c5974f199252295c18e88729e2f1d646c1cd8314b13c565438f1394d226aa788c7a116a53c3e5438f0d94d228d2785c203067e35246884ea189aa0e9c1d98b331656080c06a8ea10e5d3c263fb88489ad335a45a94e4b81aa392c4494f058142027c1bc83871a5a2cea77bc06500c21a8a31ec08300fe18f436d490991e62d7a31ec06500c21a8c484863d110618e231ec07f01061b5432c89090d4a18f431c8b430cda027c04e807f15ce018454f8ddf1dee006419880f902323bf6099863a9def227c5a3866d0f422d4c6408ef710763bec5ab4ef790fa020403188e90fbe0f8c1504ddf90fa2d0c5a3808115ce226c31d8aa5076a2cfc7588ef70486377c5a98ef9900e1d026efc5b3196e13545ab85df0ef227dc2768dde9def2cfc43e8b471686020c5738a9f003a07ac2858d030ef22d4c65b8b569d63018c54f81e5043933865058763944226ba31ecef711021bbc03f80830daa196c5a18b47121216cc352866d0142027c5738a9f1d621d8c5ab8efd0e121c2c383801f16b63c145af863d1e0e12842518461085a2cdc5998e95070229646708ef89e0f04c409580c49e0b2d1c5a185b300fe2b9c0308a9f1e0a0ecc1d3811701f60312782c0a1013e1284251889f0886118421687a5166e2ccc597823106fa0c7c74a8f0386de296453c89a89dfb2d5c5a18b470d4a19b477e4f018032006c38b47639102) (ReplayFast.packedGroup 6 0x386c5a749e7968e3c944d88b5f110e2b9c04184bb0ecb1d9428647c593622d7c7928005168e221c2e6854b010201fc54f8ae701060194314862713ce23ac7b088a10f8a11ac7c5888107ca3e2464a4f8b93622d7c4f38005168e221c2a585cd01062b9c7b08627113a1da425f850c93cf279c5b34f89897619aa4f3c54b000a2d1c2e689b116be221c792868f168618a431384ed1f122cec22688a1113a1d947c547638ec6279a7c5c77f06f213b407e807f15ce2d5c7c58113075a0ed45998b2f063a08c41b889ad14aa28dc7bf875e9f172b9c041801b0a193e2603f8ae70106019469688a1113a2ccc1d983b10efe2cac0898e37165e03547c088810dde1c1c3868b5316ae3e1e1018d1a8f8b0ecc24381131c6e23347c087c511013c965a389b116be221c00285cd0a9601fc573808300ca2d8c7928629169e23d44818b6716763d84450882b07663e0a792c9b116be2d1c03080650c621a8a75fc6f910322792759c0e906b526c65a383c51d0d1db64e889b08ecb00142e6854b0102018c54f8ae7010601942838765110232547a0866b0a921fdc41487d903de0a823b2c7650eda3c921e2c0050b9a152c75f892518fe2d3c7b08b571b4a0f147594f85898615221e2cf61102e222c310889314d6299452a8a83146e269c3ab83c509da03f43174f8382263e0600d80bb1cd13dee43e80050102018c54f8ae708863dec5b38453089a2cdc59d841d07da0fac0ae81f1190a0a8a7bdc4431ee7152c4754f4180fe018479bc0c102bd3cce54f8ae71d5e22021e2c8eb0c42110c2308f40800b0184032869d000a2d7c5a7854b078a3b0e73e8c7f9062256a1e2c00516be2d3c63f8b5316962d5c3c086f11d863c9440b83c5168e16ec3538b3f1e1313dc750c6090eae347e66b8a08878b3b0c7928817000a2d7c5ab8c7f16a61bc43c083c50a9617147508f371ee213b4518c7571a3e28c2750cec31d423dea761c00516be2d5c63f8b530de21e047bd8b4f169619b47848ec3168e222c73e4ec391f22d9c7338b5b0c4222dc7618eb29e1300145af8b5718fe2d4c37887811ef62d3c1e28b4b0a962b9c041866d11f22d9c4758e6711ce2d6c42588b7119a241459d842d08c22ccc1c08ec3168e17147b48ee78a1a006c00e84bf1db70ce44404ec38b761a9c68f8ec29dab028c0508817103221843fb8b5a800b3dec63f8b53078a152c0028b67110623ac450889d11ce0de43bf88311b4a1e9c4258b57165e23341fa8ee71666080c18e8231067e3b6c4944005969e001476a4ea18146028404080831e4a3c244324d438efe1e9c7b94005878a3dec5a78d271efe2d2c35588b311aa24c446e8d430009349e4428d26800b28d45148f7b1a5a2ccc63f8b53078a028c0508b570de23ccc466886507ea10743bf8b370eae2cfc18f84f71d4200145a34f339a5a2ccc050809f0102020c46487f7094621241d88f25165e225c7994f7f8146028440b88611e461fdc5ab881916b524c6050809f12613df61da8b2e9ef7018403286a098ff01840328c7f0d413de6118804504c53dde19780569eeb1e5c3ba4eb5818e0de409d4c7f9d6a028c0508c7e9ee732bc3ac4f719116189a75aceb510562d9c7b68f6f9d0a2d7a7b6c8071ed7028c05087a110c93ad640380a301423ad43ca88649d6b2d6c4038817078a152c05180a101020184041806516ae212437c8865169e1a743bf87a10f462d7c59f8b2f1d6a2ccc1ca889314d6295451b8e8d0eae2d1c276888b1ed317143134eb5900e028c05088650f422d7c75a88cc9dcb10b47724f678e0a08643cc87429ecb27fc6aacd5506813d8e26385de9ec3222c4734e019c0227e27afc105070a3a6c2268f5d99c20dc2696c0a1013e0e9c6964f55803200742eb4f5198fa27da7a6c3f511993c16379872886db0db43af4edd86e2337c1b74941928201f2744c38d0142027c7258893166629942168a83093e269c7444e8d902e20c46d28edc9d13110c2308e89166d35a627b860e95171e5439f462187023c1459943c59696152c04f809d00c201945a7869d0d423a3431083c5026618cc31b8379168e2cfc5af85bb0d4e3d345b38f51112629945418a030c1213dc6b48b5712b7222447343c5969e18842a58b2b1eaa2d7c3188b3f168e16ec3538f5d16ce22cc1e28b67014602845ab84f70c1228245058a55144228dc5458f5f1e4a21843d087f716a62d6c378895a9ebf2d9c05180a1013e02040418817109223743fb88fd0886219459d889b09410f1645986a70b76028c050866d1e461e6c40b882910ca2d6c3f0880711922d4c3798e9b140a282c53c8a21142228fc545864f0f7e237409e8283078a110c1f78b369ebb18c45a38b3f1106239c6b4c817014602844188da516ae13dc3048a0914aa28dc3ab877f0f0635a27aacb2b0bd22d3c2a58e8516ce241459d838d124a224c5358a6514aa2a0c51b89a714063d544458b471eb716ec7acc6a71d353d5647388eb102e20c46d2844308c22d5c59b8757064a13b41b8862f020a2d1a492c0a301422492310c62116ce3d547a6c6371e993d56310807f15ce3d5408b4f57902e21827aacb670c623d3647c8b5e9ca738dc4404c7f900e2182310c54b0cda3d3459b8e530c62188459f8b5f1e6e3d4407e88eb064a110c63f4f539a3e269a7a8c77f0f0e245c5ab4f4f8f4e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c1c048818b17da18dc5ba882b18322af45828b45113e0de43f08f3f07ea205c7928e7b1d293bde1018ef712453dee7a08b1f183602442e28f7b0bf53c9664c8f411d123bec4658eaf101a16c42fd80311bd2109c7924f7d963e0242792c03106763c927bdc0850da237c47b9c8eb1eb306b43174f419106222c60d4efb906220ac79f83f5067620e441b881717fe302c6048b0315762d045808ab9180e222c04888cb03161b443f0884b1bd223ac44f889d084e06b41bc863517822dcc5f5831f1cf63a542d88ee79dce18ba771c01b003a3b6a73dc78314ba295c52a8a83145628dc4cd87270eae1d641a084cb09ea39ea64cc83110563a2479f8839106e205c64c8c0916062aec5a08b011572301c04888cb03161f844068de902ca109c0bc8bc1063e22e465f8c010b763bea65fccbf0983199433384c10a913266418882b1e7e20dc64c8ee311953cfe37886f318893b8e757880d0b8e17ec0188ec31bd23b7e0bc86689933205c418882b106e232c7718eaf10723b7c2fd85fd10f621fc2e485cb1932311c5678c45184a18dc6f48b7d1862109c3538bcb1dff3a5477f8e9a996337741314c999e7e326455b8ac719622b0a64cc63705a21f846f48427054a32646138bc517de22e418f84f70f0621cc6c18756993332647a884f70f063a843538c331e822f1a64cca5d14b2295453c8a2b146e28147ac87590eae089c27b8aff003e32646874f598f062dc47ac8bf09e7f1f8458f8ad716ba2c7456a8c4d185202446f488b7031605942138bcf063e3bee4398a5d14b2295453c8a43140a1ef43df82550a560a147b94edf902e20c4415883711963b8c757880d10961f8441c84c7006237a40b284271e7e3b7c77d85f710ee227458f8b5d163a2b546268c29179e024445b831f031621cc52e8a551456290c39687bd0f7e0814296852b1ee70a1c646493d94e224f277dc031067617ac5fc84e511063bea7a8cbf7177e3d0645b831f10e53cfe018833b188e220c44e85eb1e4b139477dc01b003a12e476d4ef79a920cfa771ceaf101a1f842d885bb0bf6131c0188de91d8605e43348bef184a3b7e27b87831d693b0e25a85489d6b1d5c6d487269d5f00b40c18de89d1320e44158831187e2c4c5658c3b187a301444186f91196212c6f4889d084e05e43188bc9182a2fcc61788b9063e13dc7448e8d0b6216ec6118cbf0cc93a364398eff0c113a2635286a71c7a308a694cacb1a522ec2658c4f70f061a9c75049f99196233c4fc8cb10b8a386c6f48e53805a00c42fd4e1b8b8a060c21a85f70c622eda658cabf1a522eaa4fccba9157634a2484c54b16ae27e44ce8b630f8a2422526ca71149926763e28b5f0a962d3c4ce8ec316ad27e663f8b66933b1d94002868f0f8a2d3c5af866d13f22d7c48288f916762d9c5a986f116be1e04310889314ce29e4513899d1cce037439487e1119a0fd4216841d16662cdc540c31f067d280e2ef8d5b0e5527e65a98781168616cc04f809d11f22d9c4828b3b1d122cac4fc8a81196203f430749f9940a280c53c8a8313f229942f08eb5112532c6378809f013a04d409c80c7074a0ebc5998f87165d32561f2815e946b347c30449ab99b20dba3e2c00513561a3c5a187c516ae1d947b68b53192a220c7338a3504a6394264ac00513561a3c5a18f6d16a61d945a787c516ae19b45b386af1df528d600289ab0d1e2d0c7b68b530eca16cc3e28b570cda220c44e877f167e13546588ee293571d943e28b570a9619b45b18ef7169e23d44818b671676220c6778da511d636fc40b844308c22cdc4d5889d192a33646a149ab8c6e2cac59f8b5b1156220c05180a1146a2d4c3d08865113e1f841d389ab166629a42018ddf94f6231a51ac7831ca126ae1bc89ab146a3a343c58b2f07562ccc18e8ccc99d7220c44e4c95910623ac4508d8908862ccc18e8e9e99230fd44634c7b950631ea642ca9f15ce3aba640c8290ee51f163b2854b0f8a00143cd85ff0102018c5738083105232024fdca6913f5320638688850ee6142c00e85d30a8a1f7c33582a114530fa444047c58f361f124d8cd5b0e4d1f163e287cb910a22723e2c8850eca17fc00287c50e0a2d4c3e589b10d1e227c7288e9d1efa18ea4d8c9b10f971f143828b5319021d923e2c7650f8a1f2c4d849e794d228a24d8c0a30142218c4188f3f16cd269e47a8b628f9722143b285ff000a2a7c573866d0d1e2d3c3e28f6d122e2d4c44f8b6706d21abc6ef88810ba632443e58e9d19fe2cba3e5c7650bfe2b9c041850a8f8b1e5c6408b528ecb00142a5807f15ce2d1c2e689b116be221c3e286350eca18bc7298b470a9626c45af80050eca1f1464a854b000a2d1c2e68f2513622d7c44387650c5e279c5ab887d0dde03f43e28b3f0c6a2cac3478b43153e2b9c3368c850e0e02ec0598b530cd63a4c3c18f7b0f96269c68881f519d62ccc18e80d506fe0dc47a885e699d726c45af87c5014602841ae889b10c9269e5128a2b150629544d389fd0bce177c06a887116660dc41bc83851dbe0d6a64ac5cd110e18bc31a807f15ce020c0328f8293cf020c0328ceb0e1a3e023b2cb4713622d7c792888715ce020c4f384bf0ec9279e4d88b5f1e4a00145a388870b9a152c54f8ae71102279c3358f4107ca0fa464a8f731c361fdc6434e1b968e0014792868f1686) (ReplayFast.packedGroup 6 0x3bec4c78b9317362e3c3ab8d831a15263e7a88f79131e27fc5eb4f7997aa27fe1cc89fe931f1354022898e9ea32dbc1c189fe9df7301c6128bf516fa2e642da84d5008a35462ef8d510a41388e40b87e1100e212c44f83790756316c79f8e09193227fc6038bf516fa135402287271ba7374c2904c999c123e2a62dcc3b17e630f45cb86f90f1627fe11889ab0ead26964438a2b1e4a17fc36385cd11d6239c6df8e23107202440d481ad0cca19ac3178693193109766e6888714563c942ff833b04ba1b1c2e688eb11ce388c6768839012206b4773425d867637344438c5b04ba27fc00a8017152e2c4c3d08807113e227446588cd0c62061c71689a5084a1a7465f8571043a09c443249ff910e28ac7928d6f1b9a316c12e888714563c946768f93134a18c431a88cf119a19b44038c3b184630f45e48c0516f616d437c831f01aa27fc2f04dcd910e28ac792883118fe349c3cd88e90da218643bd8d978082373262dc88714563c943fb882b119a23a47bc83d919da1f6c00b8e3084bb221c5158f251e7e0974318889d1f1e3e4c3bf87a707ea107473d831d1b2e3bea12ecf3f110e28ac792825d0fc2232c466866d134a39ec18e8efb15fe2c2c58d8b0309aa16d42ef89ff93fe342c5108a5e84bb221c5158f2504ba316c73dc8391aab119c4744c5b863a3e5c77d425d910e28ac7928f93134a316c31a88cf119a1e9c3368579113e16bc1bc83b11f2a0972515c6cf19c9097618e8f971e7e0cec048818b0da223ac47381ad102e3b9c2d88e7b1456097426a87830bbe2f2c5be8be113fe03541fb8d549cf70c745e08bd718022fac5a08b011572301c5b983f7117639ec4394a2b9e7e0c7451584d504bb2efc5f78bd516e216d41fb80d504ba3d42515c727145629544fe85df0bce16d406a8b769f2f3cfc58b8aff16162c6c58187831f053e56186883910c5316e7c98631134a233440387f70fc2233c3368f25110e316c4188c7f0f3623a430c87730ef61c447bdc04105ee090a62dcf3f1c12316c7cb88eb19ca0c747ca8e0908ca3dea62dc83918b623a27cbc6d10d9e382479f831d1f2b024457f8b0b16363e0c5814f93934a233440387f70fc2233c3368f25110e349c44e877f0f4e212c7b088e90d8e1b3c3688f8f18b6024458b8aff16162bbc58d8b131606080c37c85b51b79316e2218463063a316c7bdcf3f1ef53e3e2e28e3b1f1b00b401885f89ef73e2c7c682030e5228ac52a89fd1ef60fdc5ed8bd71e062f527bdcbc1177e2f14781c5b51991316e5e48bdf07ee0c7c78149a59ef220e441b882b1e4a221c2ff89a518b61b1c2e6869311d6388c04881a9035a19ac3178c998976152262dc9a51192061c64c88871e4a3de441b8839063a20ac41883f518b601c403482cd085e3dec00b8b1716361be47c78b130f4232fc44e85ed1c593e3e7038d969ef7221c04886d111d606b4684869c9b2f221c01f804315f62bfc6cb8aee98b7269446481870cda32647bc8839106e20ac418833b1e4a10dc62d86d10122005454b8b1715fe2c2c5778b1b043a358c6d3878b0df215d458185b5197e2c4c712c2031b7b13545014cbf8f421d1a62dc8871e4a20dc41c831d10620fd4475848708ca228444f80911c4a18c43d08b1715fe2bbc5818b130de20df478549a5910e3c947bc831d11960b44403880d1096227c44e83790c6a269436385cd11d619940d4817918b532664438f251ef220dc18e833b0f4e227c1bc83b1076a21347bd82d11192201c21b81791b7a26964488c99105620c41fa89a5197e30ec6118b7b187a035437c8d0b04bb09741a04cbf90620fd426a8cbf184a30c45be85b50cde03547b285de9ef7232c4328187059210da426c84d1ef53de679288871ec223a436786d11ef23e3c23582ed1f232174431880d0b5d3e3e792888711d23d8436786d11ef21b1c3bf879b0f421e9c4298f8e9b2f0e3c7858d9716053e3e22183f508d60bb443087e111921fdc7578f89063a3c0e7c68c3b187a30145ef8c23172e08c437c8d0b06f63c0a7c6cf3f1f160df477b8c071e162fd27c5cf3f171a2e4c5cd8f83171d3e262e286310bed3e0e26a8d0b0e4e334452e485390a63dee2d7857111953de6231842f086212240488a971bd201cc465857110c13c9644385ff0142028c3b28f6d1cce232c4678b530fc20fd47928b371ef223a4791886316ae1dfc3d38b2f1ef62ccc18f837d1ded3dee040807f1a5a11aa7bcc7e116b61bcc443883110962d5c44f889d06f218d474980dd16562cfc3c1872d144e28ac53c8a55130626845408b3307563de45974f258bfe1d9446783f511961f847b68b531cce2d6c3798887083a108c59d8b331e4a212c44f889d06f218c431a8e9301ba2d0c595872d01aa0c745178d2506813c967b68b5301460284791886316ae1dfc3d38b2f063a0dec77b4efb812233b4744c6d111d532fe465884b113e0de442787e1106220ac79f83f5134a1e0c26a8f0b0e4e28945158a8314aa26841a0833f01aa07d45758aa316d2013413d822712512696465880d07ea20e441b882b156e2fc457f8b711bd203540bc8341197e26945f789d10b6a19bc50085e0993320e441b88311d12326477d88cb10963abc7a08f7b113a18c460b8831106e20e464c8e891df6232c7578f7b10963d0444e8631157e37a42138bc3063e)) (q (ReplayFast.packedGroup 6 0x290e52a8a429bf722346fd4d93910a364a4cfca69133d3f164468880947f29e451f4fc382ea12727e0c6af1f293efe44488e89f7b220c4744fbb8ffe1f5c2b4873e9f2706ac1f64ecb9f26302c7c78eca9f7316ec5ff4dcb919a372c4674fb78ff21fec0394fb5852e0faa7d9c5090b4124f649e807c9d97300c6078f9318162d0c47f8c0d062e107424d849f075e35bc76583ef197a0cd417a882b119a3ec616282a29f5f22244754d0389ee340a7d6c5750e893cbe27b8f2e85cf0b9c172836e9f57034420883409c8f391c3a34fa982e20d0249cc05f143224e27d3c5bb0c113e9643687269f4719c46004f9396862aec1d88f93181a3e6c7d0cc0f1f3f23d46014f9d90ba15cc4314f9b8f4e0ec47ccc883113d3e5e0d284a09f2b0c74082837f06e633843084f93883a2334467849b093a0b2c2bc818100e53e463788c049f1f23e4601490d921a002a765cecb093d243e48783ea9f170b6c16c836e9ef30fd44f9c0c7068127564f98a7313a93d4620e88cc9e4b02d40bb80f89e2f07ac0f483ea9df721f4383870b05460faa773c10516e53b9616083ea9d9b08d437e87589adb01f46b6845a9d9735bc1f64e95853e0faa736c32f07d5391e0fa833e9c8b221c4514e23843236e270dc4170939373636388f09b0717344404d6f833e05d40e44d039a061d5a694c7a5113d342e2a084c49a1316ec6004d0390da183a676c3f307d605e464b4c998c0e0dca493c80b124d030e0618e6c93b329c44ec4c65864a114c1e74c5b8b8e1a3c4678e3d146f198c168817919ea01ca237c1ad03623422236c46f011611b2513c2f5054527e634c869700e526960378071086d263e681885380621d0a28fc5730b5d0d363788e4684bb221c7928dcd04ba26941a68085010e2a5c57984830a3e3b9446788cd1c761f843fb880f1bd206144038a97002a2c4c10f835f06363e5a28fcdcd069a2c5c12e8af3110e120c577823115fe1e2c474881710562c6c37c8759146e29544d6851f10962334216842315f62bdc426c3830c5b0c94222836e8a3f221c47488171b9a0d3458b825d15e62bfc2418aef0f1620ac58d86f904621d645198a7914b2289c7928a2b11d621340438017002a269444f889d074e18c430a8d8316061f844038b130e2e18b418d888089071e9c6c7434d910e28ac7928d6f110e28ac792834d10720bb47c887a7069a0bb441c8f251ec2221c5158f9110a621843fb87e10efe1a9423182d519da110c4d2825d1b9a147c79f8483159e2ecc6128bf51bd210d44678e3b0cda301c26a85138b6a3912241cf25110e28ac6e6825d134a110c676834d05aa20e417684631ec21a947c8851f10a621843fb877f0a262abc5e68ba3171237a42418435063621c44678e3b0cda316c5e045139e4a221c5158dcd04ba26942218ced069a0b5441c82ed08c63d843528f910a3e214c43087f71e7e224419285130462120c5698be3176a309c6f48383117610d41b78e3b1352302453c85b51253296443945138fee1f845538c991bd238ec0c38e1a89070d34231888709060de41c18389114218d45b74483846237341a682ed10723c947b0888714563e4442988610fee3cfc3f0877f0d4a118c0458443134a097444885ff06de24a44d489ad150629e452a8a251436260452c8a370eba18b44fc88c90a262f5c55d84828a2718c47c744838fc237a40c384ed0efe221c4678e3b0cda06145d48beb1806120c39781f506c20d7c44d83ad10fe38dc31544838a261454376848304c918b6685872709aa2fba28fc77f0f42214c5658c2317be2b245888b5118762f245cb88611bd20c941c1823111761fdc694816506de30f44678e3b135226b437c866d180a29e452a85b5136e284451b864f1c8219343ac8145079a161429583f919190d367928887145633b4221825d1b9a02443688465035a239c6df8817109a0d342e7850d0c5a18d44c78e230a3e1dfc3d08bdf187630f45e48b7b172e0e6419282310df2336a28fcdcd04ba388c123887f10f6221c5158f2501221b446df889f06f20edc6c18807101e2b2c61d8bf3187a2f245bd8b97054a31941928231008a1be43c581f3125207d4541851e9c4721ec44387a7113e0eac5558bb118ca201c1068740931f221c5158f25012206b43688dcd069a16c46848dbf19da269412e8f3f131e1e9c44f83ab176a2e9c5d18bad175e2ea426a866f1d9a177a4c7c88714563c9404886d11b7e373479f81ad069a173c286862d0c6a239c40b8d0908ca33b42218e09131e2f045eb8c0716e62e3c1cc832513ff08c466d498f8bfe221c7928dcd04ba269451580910da2239c6df89ff131e38241238f3f10fe16c443d884d102e388c42588cd030e1a74035807118ca0a940f981f5140613545fa8bf7177e2e341188f171d29388e704889f076e316c6c1c8cd10ca10cc18c4c5b9e7e1f84464880d0d3a06141af81f514061ca426a8a2517ee3b2c5df49ff9c123cfc44888cb119e27e43f0884b113e0edc21a8de915a62adc5578ac3064a3e0a4c7c8910cda232c46789f91096227c1db84351bd22b1c3378ac2869b221c36888e7102e06b46848dbf08ca3c945158ced088626946e68ee70c5218bc31a84ed1be2143425f88810636388c466834d069232fc44f877f0f4e27fc465866d131d27fe5ef8b7b172e0e6462d498f9e7e) (ReplayFast.packedGroup 6 0x1a9c5d55049980630043538bfea08f0e2c1c08b8695d70fdc5755045916a22cc5e25043a086411461086b91825411635586af1821410e61c8c1f0d4e30b2820c32506dd40fe14887daa07b17e4259862aa07730d43388c28a0731b3c3688016a06f0a7c676503594be2404534503381e210ac1ad5031820a1842817c38d07162da2816c1ab02c140ae1cf804504cd40a661c86711859409e621878f174140960d281c8a047249c03984e10e89408617a82f903e50906120877ca03f3edc3eb501d811e165c80dc7df15b60a8280cc8af11562f3280bc59b0b2e131280ac06b00ce1a847295013810a022436a5011808600fc315500f835e045a806c8ad1156309a485c6f91215402e6198671184d4026801900798a21f8c62150058356057a801cc511ff6310a800c24d16a53ffe79f8ffd8fc61c9a7fdc6f30e4d214e01788529e73310c5d08f3918953fe604586da9fef00bc016835c8daf1c5419888808da71b5c04686d29feb022404286da9fe722bc4548bd29fe3172438988809fdf21a4435860d1fdb33841b94feb835e04627f4c3311102079c1ac4fe786b60d84198821e809f02740274fe5864a1bcc11481f905120dcc0efc1df13593f8e1c1838516d13f86006800f06713bde6178671184538ae0828b7699ff2c9c35085f4964f17e40c285f496470ccc2e5888095f7152c3468afa963f22b44578bc496370afc3ec4b17942219c45304af780320ccc57b4b1380de057a587c02f005a0d82585c04300821df2583c9290eba1816302837296071d14561c1e315852bfe1018d1c95f719643488adb00e52bde0748af386ba0d6c166821e95df13942fa4aeb863e0e3c573c203067d2b962a284c495b71f5c16287de95870b0410e4a978402343a129c88304a52a4e3c28ef695071c3c7154a798f8a232a00fcabf003d29c655d8a7094d32acc5344a6395b6298a530cac714c1297e56b8a5e94bb2b7c52e4a5b95a6296a52bcab714ad29565558a5494a32a8c5284a23959e288a510cacb144128665538a18942b2abc50a4a1195862842539c88519fd024654f8090941f2a7c5074a0b953a282a01ec02b007900ce54a8032939300844e4404f8056013a026c02b0099012604a8048808f0254023404b812a012a024c0350091011e01a8046809700d40254091952e024200bc0170121005600a80908027004c048401f960e007a538cb03003d29a657d801e94c72c8c00f4a61961e007a52fcb1f003d2976593801e94b72c6c00f4a5795fe007a52acaf3003d2946575801e94472c5c00f4a219626007a50ccaef003d285657b801e94232c2c00f4a0f95ce007a505cae5003d021e043801e810b021400f40438086007a020c041003d00f601e801e806700cc00f49c99526007a044c089003d00fe01f801e80bf272402f400b9392002a03eca1900f9246650c891892a728644a9493794a224da48dca511235245652889149223298c488497994c625e24a6ca63129924be531892e931b29cc4c6497794e625da4c5ca711315259e5348966925329e4494494394f2250a4f7ca79142126de53c89b692932a0c4a449d19506283a49dc9d1127502c64e880b0937b27444de495d93a225724b9ca21142925c65108a0a8acb29542b241df94aa077a439ca6110e525be52f887292cf296c439494994ae21ca4a2ca5d10e51c0e51187028acb27bc2b241df92e2077a4a1c96f03bd24ee4b981de833b259c0ce40b1929202c203ec94500f924de4a1807c80bf24ec02f4935926a017a48dc93700bd002e48d800a923324640054915922a002a488c9110015340638a8d009c8322e47204f838de63e0a785c7911e153ad63788eb4869b1e0c1a64e2b802e38aa66fc03719bd335601c8cd49b97027c6e540c38182030a7c0c5d51f01392e1cb8e4a9e9717547a54e2f808638ba7ddc7071f7535fe4448d7e9aef1e946bb4d9b865e366a491c785124538ce3888e32821700dc085430581320c1267ec70d19f90c0e04c8302837f025c0df41c1812e070206dc02501b5081e0138206847300e411c44fd807613f227fc03b09fd136601484d899ff1c4467f404980460122023c023008d16ae04d85aa8b53026c2d4404b8046012a06cc02501b133e64558cf888df221c2374fdf874e36e2711c3a31c45147e051851e9be3010c6f84e2d806238b2714c0311c5138de01f8e368a17010c285450f8086143a288c0430a211436021850c89cf00c4273404f807a013a2d7c0a30b5d03ce01680f281ef00b407b40f5805a03d207cc02d01f10c660508318839b027c0e6404d807a0132683c2ad1a0d072604f81c899e3010c6784113807e044a08bc03f022d045601f8114848f010412342438082090a08cc03f0231138e01884e281f700b407d4225805e08920e5c09f0395091602082448493010412444e9806213a2272c03109c913ae01884ea844700bc111421f805e087a110c02f04410876017821c9adf027c6b74f25805a3c92761c5691d8510ee018843a9fbb1e944514fdb830e1a8c765c071088134ae5a18abb1d96118460783171f3e30346958fd49f93150c3314d2b87623f2252cca7914b234aa7ecc3b11e9d3f5e3fb88cc9fab10746e584a29fa7071c2514fd18b3e16444314fcf90ba164c4324fcd8a861c3441e87d69f970dfc6664fc99f1e302a7e3cf8f181d))) (q (q (ReplayFast.packedGroup 6 0x32063868c80a3bf1bdc1908928a3ab00ec49991d4a3bb31f44a4837106de1bec07f810119a9476e20186771aaf0d046ab85e0a3b30e946dc51d7834e044a8eac587033631b2171c37105c60dca8e9c5bd09de183a8e8c0c906460d026b0c5f70bf2061c6b04d0da066343280dc87d2035473e00a8017007d47364148774a39707d468e51c98c56166c6f851c7898e17d28e2c4e11515470e04d80950a4a2cf276fc7e10fee3b7a8e0c807119546fe2da864ea37b0c5443051bb83a60abc1464023804a008c1b183cb226e2a828dcc12512ba28328dbca7513a219328dac5e32367357c4b74e49872239228d8c6fb125146be25984e4a35b3cbc55b51ab87ea2a02690c8851a4146a66ab85e2a34f33444a251a5806a00e4588820304c5000e4088002a34743f41018b50a343134428e519f807600dc307519d927a01264958048a33719543268147028619d46414345863e10041a2470380161c0a8ccc0d50bc5465e27b91958eae21b43045193910a1e6c45142e585ba0b94132519184ca098c1598304a31f08c4820518d8dfa08ac3ac518b896a46262b484e4a30f13dc28e518598ce138a8c1c6f11895460631985f6a2ff0b6c132517d8b8e1a3c2fb517b8ad219a28bcc4e30e8945de1c98e48a2eb16f43045173826e04e40be81ca9c8b18d472251718b6618228b7c6f112cd45b6802866892db25b4331516b8fea1cfa8b4c74522c72b0c3ee4ef98f2a1c1477c46738ce6458a8b3cc4d0de630fa8b2c7151101458e0a1864e92db06ac33441bf837e24dc4b6516182ee02d4079515f82ee17ea7d4c31f1f5145763fe88d09f5310047d4515b89da148a739c31f080239ca8acc2830fb1455e2d284f30a4545563f78a96a0ef0c9483b51538ace16ba8a8cb330026005c00a8a549f471a047d1514f8b8a17e22c2c585096231ba8a6c193015a052a0c8c199032204928a5c6f10f0a1caa8a4c37f16d1451e00a8a18a28b005452f40a7814e16fc3065143862a12828a0c819188d44fe0638f88a27b18c431b8b74800300940118001024544ee29e85aea273207c14651379346371409151359502424c899c1f7190544c62df80ad0c1944be4af8e6e8a0314044cd434581ae0d12896c5b9019e1782895ccd7128944a63788f0aa24f1e2c3af44cd927a13346365125910a1df2891c6f3176944860698126a23f233c46688131949447626a8520899b39bc266890ca2371bdc37a890ca2331abc86d51179862445640c8c32a22742fc73090f98b6e16e448646e9934637146af89a11bfa334406a804509aa43e470686e90a4944462638742a21f1c148398507131d44360f482a0a217035c0678e6f126a3224497c92f0456012413150e9a1d231e470751098b66307a883cf651dc1441649489e31466148c128875ca20725245128728a203334439450ff87922b4c7098765119d43f604a809904cd43ee5af8ad71c2943e626a87910bbe21b468850f785ba0b9412f50f5895a24a2266c5b7099a177a879cc191b6e2dfa878d0e11efe3852877c6f3183143b626a85e6a1d718d455150e98d2a3842873cabf1b6e2a8a872cb7b182a36de1d988871b6d438e0c98370a1c3201c56550df8f42227a86ec5b70dfe259a14ac715052a1f6286dc5b30c1943662d98966a1af0c7c20090d581ae0d02869c1a5093d434600b8013008142663a1873f03c24262867c5a7219b011429250cb8e0a1e543a050c984061cba51bc8cf119628dc3324edf9e0a302262dc68f119e232c16885c71ca6316c76f87fd102201cc0bc81830cd217ec863c5971d853b7e34788cf11960b442e38e5318b63b7c0c1807319ea19a405a90049dbf0b442e3868f1ca617ec2bb84e500e612d476f50c589aa2e9a861c9f10b51430637d86fd18dd42fe341867f126542f61ca9093863e424a85dc34310da176c39550b983ee07fc75c50b79a920d0a85acd570bcd356606a8d591cc142ce2db85b9191133262da866f199142c606a8b689497170c48847f38fe6017c52549438512250a6a3c6311a8d42be5aa8b15191942b61018e74a1571e4c5f94e759ba234dc3958e75068542a637f90a78b8224a2852c22f045631ba851c5a310c1428631985f4a13f204c466509d836a127a84dc7430e7e4266167821ca12f201c42d50959c6a16ba849c3ff13b307fc19f49d393b2274a848c7fd212227e4465509190261c1c46682cd05861d143ec87dd09be1664718508f919a33d4844508d9372284c72083cca1171c1c3fe88cb119a1cfc2ba9089830e1a72843c243210b00740f0898ea107035433785e0a1031c1c3fe87411196233416689f8a0ff1be4784507d8f421d0283dc3b3114d41e61be8cc6a0ef114c1b850758b3a142a839c7050f2e22143b950718efe1ca2837c147190541b63fb88caa0bb18dc82e506ba0ae1a6434b8c791ac6233282dc9ef0c9e416c3265069863a24a2833cc2f182a1a9c6114b4b9696005c0098015142141964cd8aea93af136400589d6a0c727ac29950618eda0dba82fc31f125141761d988a0a0b7182430689df032624a40a483211222258a0c7c18f015a059c0a449df8de21bdc4ef5059916a22ec61650579196233c2188c78a0ab24a4542505399ea13142bb8575119541460df891b12d9277e01d858109fe002c4ef504f8cfe135c2ef504d8a6624444f5504b975a) (ReplayFast.packedGroup 6 0x24436a88431bcd487e3408abf10f200b40158011001e003490e8a55067223d456f846111d623a43528feb0b3e3bbc55183b30266126c0e282ef012148761d38b0ea42b485490988cea42b485456f8ac7243723f4559507fa0fe2b4a90cc6f91d41485e2cb8668a42b233c1fa88cb0fc22afc563887f1ca62aec2d9887900ce0044007800d24262acc90b8349065e0f5c52a88eb06f63fac905921914a204140de8e9b242a283290cc31b10fa00b40158011001e003409a813311360ed44298ab714322b2c1018e1909aa0cfc6a4872e8693484c43c80670022003c0068fe1069247fc3b48a50a42f233c909887910fe0044007800d0d4a1a9c67788eb14220f5c17d8665035211aa90ac38506360044007800d12ba1db4090837101aa1114555832f1429484e007800d085a107419c521190fe18c47c647699fc22abc18d8011001e0034587842d156611141c287690d4a483c12e801ea41f2a7c008800f001a04141b889af12e23a6c86d85bb14e2316c50847699fc22c3c2168ab3155e111443c889f063621fc008800f001a33bc47582fb08d602340d691ad003e18bc3b4850ca35b33bc40b83850efe0044007800d020a0dc44d68cd718fe36fc51191ad15a548360d188eaa3ff2284016802b001a47fc31a8feb0266482e0d281caa4130eb47828435085a108c34987c500e60034015802d1fee2acc5638879114218d447e8adf23fe3fac36681cb026547fe67788eb05f611ac0d681a302653c1658788cf0f8a3292400c2051e091ffe40087ff00e547de11886fb06e6041c4885185875a442e077835aa10301bc03688149f77183c7bccd1f0eb9350627b878b008a1d74689cd410a4511f6118810509ee1e2c0228e8b141228344c2895d0eda0994092847d06e9332e27c84fb18dd3286219843500e51b7646688cb086610d46894479910a312c4438c1f112e0de466584c723fe11e45c283b5174208c4650910b18861b745fe4d8d919a232c3a081871b191b7660784c709ee1e2c36e875d0ebe1be440b8c511f761ff48c246dd8b6628cc51c8d4f0b1625c451e851d0c121b7461c4ca198962e8411884c7063a2d9c56f8f79185a16ec8858c43210231445fe86f9116e13dc3c58763925228cc3ae4479a3fe332c4428c4b110e307c44b889910f20de43b18be9020a131c18e8ca12412303c2d980d523ee178c4fb8a0118fa25741b884790241482662186f116ce2b7c7bc8c2d0b7648245e98e3b22fb1094213917ca413111482c920786e248163b68872a2fb27e4039857711953de662d868f119e232c21284270aee01ca650c105098e0c745b38adf240a303c84084e118a22ff437c84f71ef216ec6168c5b1942447a7bccb6715be183c5028d37125222dc616911f1ef245f2902c105063a2d9c56f85b301aa47dc2f183f507ee27dc46688cf17a631f4001817b06e2110c1f650838b6a420a3b1c76317f947fe62b8bfd0ec646728fecc0f147a1a0461c4763910e307c4428c4b09ee332c263831d06f20ecc1d88b8517420414118878b008a0dcc3b18520a3ef16cc06a8f650bc546768ce8be8a3e71ab4818519d920630e2885cc4b0de21c6418e8b65164a2e8411882030f0a452c5128a2f1a2e31f41e38f390eb20dcc13184f709f60b9c08481052339332e18e833b110a312c44b887910ea0de46658c5723fa0ed41d98ba117d208c48fb840d067e26844cd898519ae31f41b78443088a2f4c8858c430de22a4c3c287e104be1d6417f881710b9442e3a1909b04222b0c1f583f302f21102665c31d110a312c4438c1f112e21d41bc91f3174208c46658bd322161f844038c431526248c1fb8a2517d231f41d9837323f304145c2510b974247dc625831d119a1cfc1fa8c43067e1e144d08cd723f23ce2665c875112e47cc5d091f7110a312c118831d0676221c60f837916ce2d945928adf15ba332c46688cb1ea21cfc1fa8425084e19b45f483b718860cfc65289f900e6046c3c289a11346410c607854f130a357c51e8cb704be3b8426783012215332e8f98ba1063a2214625837916ce2b7c3f08ccb07ea109c54980031885332e8f98875112e22144438c1f10f22d9c56f88cf199638ec60751f3910a312c4438c1f113221e443b837907620ed48f98be8999719b43f085b3063a0cec6258b6715be2e848ff8c430de2248c5128a2d1292357c6658bfca3ff1d0c0018ac323f705ec1f851f783ea080c8ff51f3863a0cec5b38adf170a04148f9920517a6481c4ab89a906e2110c8fb8c0f23f6048423c8340a40f2e148f9833b16ce2b7c6a78d3706820fd446688cf0cda481c7318c0ea40f17e44fc9161058a0fc2902c31d088a0fdc901c371197732ec4d451ff8e86310a8fec87711322e148f98887183e041418e833b110a312c1bc8c5723fa266c8fd8c7d181e0dcc1b885f9164e08c4221916117420ec48ff920197d211145e951ff90f20fb41f982c3088147f618e889710ea0de41a1834103ea10343a18be918860ec41018ba0a3f716cc4cd8daf0c1e47e627b8bfca3ef17e42fa916113f247d61f682c307e547ce06380d50bf2303a7d8cdb307e20bcc7d851f184321d028e3c6ef10f6471c39351ef93ce267c39491ed90de0cfa8f5cc8b11762f1a8f4c4d50b6a479e8d38726a3cb22bc8f1cc8b178d47865a7801500262982654c1fd1951)) (q (ReplayFast.packedGroup 6 0x439c06a84d50efe00340078011107a298c18d8dab216e080c553879f14461bc439387e12426233285bc4d51a220d0c43691a89e572adc1a49211157613543bf800d001e004441e8a6306362acc85b825d192a1e6c3d38adf07ea288c50c88cd0de2080c3fb914b15a6289440c8f2aa16f0d2443c8379072243ac4504e539eca179a6d5c31b145a28bc6af8d25068237042f34ae78c6a23161da88a0907b0044007800d14ae0d249088abb24622b2c26a922f107a2b9c3bf85ff10f20c6c008800f001a2284729840d14d2439c1d880d5143236ac10188c5216e1cba729c34924222aec9188acb107a2b9c18d8e52a4631e84573522f907a2b9c1a4921115760c6c008800f001a18d455b8a51158e03543408dab0ed148b647486d10d9e118c0484dab89aa179c5008d250686080c6d5483da45a0de441e522d95ce0d24008800f001a18d45289223872636ae3d38aa695cf21e46d5887d10a62b2c1a4921115762adc26a8ae71346357c91185e70d022b1a912c86d0bc5488e1a49211157621e406a8aa30c6a227290fc6f50dee320a573c87d10a62b2c1a49211157621e418d8011001e003490f80d5154618d445183b3076a2acc50c840d15cd487e43e885315960c6c0158011001e00340178341068610341018a69154e0ec4904c317050144de89b83429e0b227464ac7a11ca62b2a41ec87911411da63d08aca8a3316cc06a85191d350f5e09d81370342072a1a4c83d157e2b1c006800f0022325453183d70cda0d2455d922510f221f444f92091596487455b4349907a0d2456f8abf158e00340078011192a298c91283d70cda21e43478a11156e22cc2dd8769144613dc72c8a05141227bc66b864d0a4e227c43e8011001e00343bf87a115961bc47508921102e331452d483d957e0d2456f8ac7001a003c0088c9514c648941eb8879063621fc43e8f050d1e3e3431b8a111136294445985bb10a6488c5658a551d36281450689290eda1bc43798acf14b6487c276850b107a1dd41138f94a43f226c1bc8879063621f43bc82271d053c165638abb0b6648943368011001e00347828a51243e0ce4911c31b074e3d7c559521f8022003c006832f1dde295290eccb7243d4826008806b005e1c6487091789e0b0ecc90d4349957e2b1c006800f002248941eb866d10f221f4033802d005601ac9118349065e29547f58f0524122aec34e8eef0d961b3455180910766119c90588e9026a211c44d8a2310a62adc90accb7159548267828379157e0f5c006800f002232545319223158e489443c831b10fe21f43478f8d0c6e284444d8ab714a216ec42981051d362b2c506876d06e60dc4113844311d2205c2cf850b0ef2288c27b86f10f063a82782cabf06920f5c006800f0022325453192231fd60cbc52a8ac7244a21e418d889f11421dfc3b48a231e0a1a3c31b8a11156e29442dd84f71cb20dfc0828f95141a08c43b68aa706e234a42218acb11d21bc440b8ea09e0b003c0068011065e2954336887900ce00b4015806b15761a7477786cb0d9a196c55180910266119c0e588e9083a0bd41f7476990f23aa21a4c879242a23a4418800d001e004464a8a63157e0f5c9118ac7244a0c6c43f806700d6288c1a486cd14221a742dd8f8d0c6e2adc5288e59141a1db47f08769020a0de41d58373046228621a4cabf0022003400783d7192a298c9118879242a23a42cf8ac7244a1b54557831b00d20044007800d1fc20d249048f05243a29441bc8ab3088a483a90acabf07ae00340078011192a298c9118ac7244a0c6c03484430362485491686d51fc20d249048f0514a20de4907522d836248ae047846aa44733bc418922b155e33bc563922506360044007800d1446488c50885bb11762adc27b882b15a61be4746522b90f223ac67782fb08d248a641b8090a44b0044007800d0d4a1abc3538adf2446284290ac4611fc20d2490e4c9587ae2b1c55f806700d622f43508c950d4a1abc9118ade9d2311844754c95957e2b1c1eb806700d622f4350887f0d463e34008800d001e18dc5289225156e48545658c95144613dc3c18e90a20b39fc1b84e918de200ac01790311412335c3ae822704622a9c13e83b11d213256882887910fe21f40338011001a20c43b9850b011a1b2c2ca88f1192a19aa912c89b117a489488252278eba040c852522590f201a403392230d961b3404888391cf623a4231843d161e3f82911c87910fe00440358cef1b7e23ac41c88370a920244910c1a90cd5487e3cd8acea42b21f4018802f0f421d0a1ebc00d001e004490a8a63158e0f5c748c9031565394e008800f001a1e6c3d38a23143244a455b4de789ae133c64143d7957e21fc7298abb001a003c008921514c62b1c3408879243e0fd41eb8aab074e227c55b8e9114f6379c882c8f515bd3a4618d85b30d020cbc55788af156e1dfc43c887d00620044007800d005e231c3f0874509061e6c5658a191446135427b86f1196e280c37091049bcf1dfc2d988790022003c00689fb140e3c342ef84d515961e5c3d28a23143213dc72c82310d4a3a443af43d7958e21fc7298abb001a003c008921514c6487c3408abf10f20cec19c83df07ae23d456f88eb1bce1a941d98eef14a1379e43f8e5315762afc43c802d00560044035800d11d623a43528feb0b3e3bbc5518133038a) (q (ReplayFast.packedGroup 6 0x298a209c91b1382104a744c011001e00349148465232e007c4458e88a32f0044007800d2452488c9248a5f011600ac01791970efe20c451182490f122a9c18b827aa4bf0044007800d10ea222492f8a22a4c31b34331525d8d9a23aa8cbd249102e4974008800f001a297c1c0889314ca36bc5358cd7158e2a740108ab7232e13dc356860f0eae1d7c37d8cdea4bf00c4017877f0f021d0c565524988ca0044007800d110623ac35286d1035e069455f925b14a23a6c5048a0d19ae1db40828883102e00ac008800f001a00bc9248a55063a0dfc1b9822724be2a9c6c98d77076209f45118acb0efe490c3ab84f7156d497e118925d90622b3a92dc02d00560ecc099525981aa476a924c349005a00bc9245223a452488c923925788ca23aa911c5b1006200b4008800f001a220c4458a5f157e16cc91152478022003c00686cd0da2491a92ac94914c948ee008800f001a16d42d9923a99b708c49268cdaa4a7118420e83eaa4a30d24016802f249f10b41af524b86920de41c0924aa49b0d241bc837d24973fdc5555249874e0d72923ca110b762afa922c41707d5156e2ac855b147905ce0b9816f1dc1490e008800f001a1bcc3788a5b10762b3a91dc01f0d8e284291cc847012148ce14e87d8a41b16ec2d99015942229c434785fa9fc311341b74349869248e23b4c31b18d10d263b483790022003c006834914be21e418d887f10fa00c4016802f24762b7c9068a710bf63f844188839106e20ac511809115a61be423288eb034a1b443668abf142240542dd88b7246623243a28ed9159548ce24f884f11993f8643c8011001e003447388e90d4a06c42218fe108c60e940488a510d9e48cc55f520da4762b7c3b483790022003c006834914be21e418d887d006200bc9068a1924862b2c3a187450efe1e544258893144623a4532844318fa331a921c011001e00349068a190692297c91d8adf0ed20de443c878f112629ac66b9243074a294492288e711d21a940d8844308c648cc04886cf003d4916008800f001a205c418882b14463cfc4f252438ed20de491d8adf0022003c006834914be483450c878f112629ac66b8a671a6e21e418d8a9d152a008452a8fe1040623a44758343102e20c441c88371056033c5118f3f01221d643ab918d03161b441178ccb157d483691d8adf0ed20de443c831b00ce0044007800d07460ebc18b8a551fc20ce452888e911d639ec41b86a5204a024424f86d107ea483291dc011001e003491d5241942a1fdc7a8471b9a9e24a438d85dea47f16ec3264769801e0044006876915be48ee1a4885394be23e456347698ed2214c7f0923890a700b40068011001e0d2452f876914aa21e418d802b11d223ac4188839106e20ac5638a2301222b4c37c81a50da21b340d78abf142204cc2dd88b714a225241cb890514ca29a442988929fc311847f048538022003c006834914be21f4015802f0efe214c565878f247548f60d881ab07dd48e6008800f001a0d2452f923595662414563520d8a322afa587d20b241a072a3b4c76915be48d43b48adf0022003c006834914be48e4587523ba4122a9a91cc42d11e6298a91ac011001e00341a48a5f11f62aca3b4c8790ed248d436786d1158e024441c88e908c62acc008800f001a0d2491bc90514bd48d63b4801110f221fc47588e7106220e441b8091035a36ae286862e8ed31da4008800f001a0d2452f8b0f07ea0cbc5578879063621fc54e8a95005a00ac010806b157e36ac47588e7106220e441b882b144602445698549031611940d181ad035222e43358ab3026628441c38a510b7604141b889a9135e26dc4b883cd079e183c1448287028e332a6d5cabf0ed22c3c43c8067005a00ac00686a51fd636ac9198aa30266482c24588e9245320e491452338022003c006834914be0c6c43f8031005a04141c68371135e25c474d90db244716ec5388a110bf61a3c531921191fe2b1a6d5c6a5157e0044007800d0692297c18d802d00561b340d28a11026616ec5288e9b020a0e347ae4769865e2abc008800f001a21e4016802b0886114c56f88e911d620c441c883710561a94511809115a61b4436681a5035e1be455f8a11026616ec77f8a50869321e41a4876915560cbc5578dab0886114c56f88e911d620e441b86d1012136ae6d5876915560cbc557834924222aec43c8011001e003444f88a109061dfc3d0879b0c6a2adc50c8acb144629441c492229b570d246d58ab724222aec43e889b10a62b2c26a8011001e00343b48aab075628641d68a51008a2b1c70c832f155e0e9c559844506f221e4034806b24262b3c6fd85af2466218c3ba82eb063148ce41891a8a4631dcc917c779106a090a6d5c76915560cbc55783a715661114008800f001a0eac50c83ad14a20de41a49211157636ac3bf87a10f362adc5658a232447011426a92138de208c482089a9135a37444c28dfd19ae1c9c13285250eb21f84795c2ff0b463d5a6d5c879113920f637a86f719111ba610186e906851da643c8769113e0d249088abb10fa214c565889d06f20044006800f0c6a294406a883d14c62adc26a8dab1e562a9c1d88ab3158e09748d4c8fd15bd3cae55b831b0406386485b47699e561da2875ca9d152a00841a190d721713cae1a485ff1e56439c9118ab70692484455d85ff1e56) (ReplayFast.packedGroup 6 0x15927c6c1231d4a0dca7aec4f71f29396e0da82ff1cb53a263578eee992b080c3c890b6962f207c49e4aa78152052254fc45902020dc2247c30b091d1c8e4b788731252357c6928a670bc60d0c3918892938300c4016868f10a7171c2fd45658c9e110c09e83ec882b105448d89c080bb0c2c02e85648ac7158c39744ef89de31ba247c48f158d159656f800d001e0044429448f91f22b7a02ec00d001e00442f48a63155e0c2c56f925114aa2b1c02e848f06fe159400f8a9f14e218c42e28f8c953f0dfc35588b508a60c9454e8a95004219bc2da8e611ab227dc6988c7d13a2252446e83710c9a075c17381010b0b03fc2c2448f86162b7c006800f002217a45318ac700ba1aac3218aaf116a0c94033806b1546439c1d985290b7618dc55b8abb0d3a19bc744889f192a232a02ec30b15be003400780110bd2298c563925114aa2abc45a8325153e284462d8abb00ba0dfc1be8aa321ce2a9c29486af0b66364c5118ab709ee3a247468d770de22b2a02ec00d001e00442f48a6306162b7c5638a9f1422316c55d925114aa2abc45a8325162e017406a8aa321ce0ecc35785b3156e336c1fa848f1d1300c4008800f001a00bc43a8885112a1d0c5118acb09ee37063788e8c99b71abc0188011001e003401788cf119a19b464a889f10ea22143a1921514453256357921d21c12c5e007800d002217a4531925114aa2a7c62d8abb06162b7c5638aaf064a0d242948a510aca007c44385cd113a220464a8d270f420fd47eb87168acb2abc22983250d5e483a294c02d005600341d98db7027604dc0e2811880bb2b1c007800d0022494452a8a11064a2b7c02e8aa321ce16cc55b85291352353c69b85e11b820d02294c5b315be2b1c35783b3001e0034008925114aa22d42298325005600bc1b8836f01fa089c92d852907ea125c1a08277133628646988daf129208c446e86090dde2b3c40b84ed110a32543b945298b661abc46788cd0cda3b844fb8d311b5e252446e8e590c121bbc8788acf09da4874442877880bb003c006801124a2295450888b508a60c941a4805d06820fd446788cd0cda1f842948e6113ee31f44a483710dde041400f88871b0514a6192834107fe0d0c86b8011001e00342d9801f110e2adc29489a91a9e179c26884d521d62b2c6bb8aa68a5316e42db8325153a2a54010837106de04040e890f92166245448c8e6f12ca264426885a7229a179c4fb89fd090215941ea82df237614a4636405d801e0034008925114aa284445a8453064a0d2454e8a95004226844cd89a3148634c463e84811abe0dc41b78101020a03fc00f88870b9a2adc44086ef129216dc02e83f507fe100446788cd0cda1f842f384d109aa24d456590f1122243fc0ec87be80bb16dc45a8a9d152a00841e783cd03b20b7c87c8915123231b44b289910d66453446e805d2271294e37c8cda926f34dc57f45e986162b7c47a8ac686170d24034802d0022003c006802f1d12465c1858a630bd2110c230846308ca238c1508091126e2aac4e2c35d090e0d7a49bc00d0022003c3658a110d9e2afc2dd8b170b2e166c55788af064a1a949328403126e296c80e87db0dde1f844b38dde926f0c9454e8a9500424234789896706de1bbc37c82270efa2b3a2f4c00d001e00441858a631d123ef49088a5e8baf1db41b9448f992a227a185ce890616492c56b8fbd232e003474489c51fd60c2c9258ad7001e00449288a5506fe2a8c92d924d154e364c1bc802b005e118c124849104ed0c2e7449197138a2afc0068feb0d4a0044007925114aa0c7449b8a5f061616c443b88e90886118c23280910d96175c2478a51020a3d7474d448f805a00ac52988cf0bd204dc247813494a700b4015848b090e04ca49bc00f001a00449288a55063a271455f86a500ce01ac44188e908861184231846501221b2c9078aa320ba496c34e848b119d0c2e007800d0022494452a8e89232e271455f86a5061624dc52849c5911648b249bc31d020a24dc50689710eda29b41b888930886497c4744937820a00c40168011001e003474d90db13890c2e007800d0022494452a91970d4a3a2446a8031005a0c2c22188e91112222c92f8a23157e224c5338a6b14ca335c6d7926d248e024416a920d126d27162dd9014926f36bc18e8475153a2a54010860d0c12042408384fb199624dc03e8ecd0dfa2714529892908b622e44135247801e003400886a5248e49aa936c6a50022003c00686cb142216ec935ce5914ad0c2e007800d0022494452a831d0d4a0d24185888111d21bbc230846308ca2abc04886cf0b361b2c55f8a11117616ec43989291d1a1db4533836f1126089c3bf874f24d31dec567430b8d4a2a7454a802b0022003c010800d005e2224445925f14462afc4498a6518fa36bc1b78371044e08dc11882350212041c6658aa70c120ebc13b92470b7a0c2c048857d19a9465e744802d00560044007800d005e465c52a831d11da110c231846519de239c7b08a5f11122afc08c924b24be288c124889314ca31f41b78371046204145538aa3075e09dc2488132a4b316d492c526790ee239a932c37907020df456b8aa724c7220c7a752499cb2288a911c1090c19465e1a4802d005e0d741af848711d93a2691492231d122aac008800f001a492452f8ac70022003c006925111fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd741d58a19046200c41d68a51020a0dd44e08f13139a26bc6e2835f07ea017455981bd090a0494481825b14c6108c90786a51b7e33bc569881714a52706008800d001e00845558349005a00bc1ae83ad14a20eac50c803100ba2acc438847d14ad188e5638031069200b4017802115560d743118abf0022003400783ad14a21cc41af805d1566240c531842318fe2abc3528325241d1cc62218d7e8c470044006800f00ba2acc294c25d1381019e0108aab00ba2acc008800f001a019c1928a1513820d24016802f0123108c1af406780422aac02e8ab3069200b4008800f001a00bc0338445142a2b1c1af8423232d01ae4558a5880cf01745598011001e00344e08011001a003c1a4802d005e0084555803106ba46ec56b83ad14a20d7c02e8ab308462b1c47e8adf04ba33ac55f91ad0d4a483a018c02115560d241bc8ff6805716d433b85e0804301745598ac72352188c55f873115460174016802b0022003c0068529142a40b44418b0f004226bc4b88067157600c42d9846708d2024408c813502660ed444d8ab7048648a447386a50b3639649344067a05a1cc455186371ec900c6018805d06760034008800f0a5228548168883069201a40338fbd11d647540d58cda806300844d7897100ba0034008800f205a2c3c4418623157e1cc4551802d0056046409a863715762adc7de88eb0b6644cc3529248804301740068011001e14a450a902d161e220c3118abf0e622a8c18e8ab306f60d24016802b202a42dc09a81330c6e226c1da8abb156e286470c911b00d6298c20680211f7a23ac1f683eb0b3e06ac8754021863a2a7454a8031004200bc565406b9106019c035907f119e110c23384690d3a0dbc04886cb0462239c4228acea237017419d800d0022003c2948a15205a2c3c0168731154600ac85b8133026a0ed450c8e19156e18dc55d889b1566188c55f9015063a0dec54e8a9500d2019c0188021005e0fd4220907f1597110c233846906e20dbc0488107046208b42be8acf18da385c565911b1e1541fe55d85b311060044007800d1f7a23ac40b859f0d4a475489980911446210c83f51d5869201a4033800f00d6022c36681ab0d3a0fcc46587c9054542de8168883001a188c85b4b0f9106019c58749d988122762294cac70e622a8c02e8ab30022003c006852914e2475431b9236a3ab0034008800f1eca43568dd8a5e9ecb188c3988aa300ba019c016802b001a220c58790d48a533d948dd8ad71106017455983f70a5146ee02e92349ecb2b1c3118abf00ba0cec0348067078210dc55983f70e622a8c18e837b0022003c006890515ae220c55b91bb1352353c69b840b15020d04067890314c647fc1da88cf143219b451e84d109923d928ddc731154601745598ac7120a2b5c55b888307ee11141e0831d06f6019c0188011001e00340179041044e47fc44d83b5143208c45678e1715963c2c92186ef0ee9465e4818a62a05b01745598ac70022003c00692368c472b1c3988aa300ba2acc008800f001a40b402e87311546188c0878067005a00ac09a920b0346465c4d888eb15bd465e02e8ac71566222c8d4514f8c66453a89cc79d0ee9188e02e8ab30c462b7c47e8ac68c471cc4551805d001a00440078ac71566188c816c635246d188e1a487311546017403381cb2272188c4458881006200b401581350bf203f455d800d0022003c89c86c714222b1c91d86ef0d9e0244033902d06760174559834900d246ec50a846707da465c22051bb863a0dec22288bb240d188e016802b0c2a188c09a5197920a097456b5139911648a44735133908a48e2830c23120c143fe14e87dea1e30bec23850eb85ea0242873c29d08ce0fca870c8f714c5435609a90b782323fac0d688eaa02b0c741bd844b02120dc27b2ca9d152a0084782c1ff226507ee20481fb067d102e20590d489e71b0427986089dd3068408c4e898f3e228a398c731158d336e22083ec8e630044007800d0e62297c02e890515651cc602e8ab3001a003c00887311383298c4818ac68e630044007800d0e62007c4d8825d15bd26c6563805d24351cc602e8ab3158e0c741bd834900d2019c008800f001a17fc082873114e2270450885bb0d4e3d7c3068adf141a220c3b683710886111447588e9142a167c81686d507e6022c41582a28e63041402e8ab3037a0c741bd8a9d004203542d9812112ae25546a78d3718fa36bc731834106e20b8c86d860f0cfe1a0c20491d48bd3228444e87a7076d159606a8f651cc514a618e837b1e09123e3f08f4c861716d473186b91dd1017602e800d001e00442f48a63083a123c56b88cf0cda3d440178fdf14aa0c2c56f8031005a2b1c4d8852914a21cc42fc85c50aca2afa398c37f158e19b43f0831d0692019c008800f00d6003455d869d01aa3a2400f88870b9a228444e888107621dfc39886ef14322b2c1018e3f068526c6563841d119e19b47a8800f001a00440178fdf14aa0c741a4806700d6336c00f90e7110e18c41bf8abb0d3a2adc06a85cd110226c444f83b11432386487086e981aa1ba24d8c6ef0fc21dfc3988acb09aa26c42f34cdb883a233c336800f001a00440178fdf14aa159455183b30c6e2aec66d8ab68acb1abc18e83490022003c006837f020a3a2453889c1142222cc2dd860d140a28343b6837113de) (ReplayFast.packedGroup 6 0x224c5358a6519ae36bc3ab881711ce1a9481847639e7a2d9c3b18e9f96763a4e4818b4e8ec72d5c43a86ef0142027c9348e9f16660e9c6c484830946128444f8b2f082e110c3bf87a1166e2d4c59f88af064a3a4c59586370c6a2d0c5a385b309ee1d8a749c325071201141b79213135a3a4c66b891d168d3a7e5ab88bd0142027c031806106763a7c5a38f851e8644fe2508461087d3e1659f8db7165622f4934833b063a0dfc7c2807f0102020c3638b4b10ea1f1437780a1013e0ec4597878b238e127c47483f5102e1d645198d3722ee0d0489f8b42a38f0dfc18e87c501460284221846111ca0dbc59b886310c226a492c87a111361f846e88b43238e2d4a7c2c8750dde028404f806300c23d844758817088611841b7843f135a128c66b83b10eb21e2c5974e9f96ae49a43e2887b10ea020403f808300ca3a7c2d985bb16862d2c82e8b3f165613dc7ca86a51b7e3e143315269814202741138231165e0ec43d3827e9d3f0c7443a86ef0142027c74f84a111d623a41d9882b16562d6c03586a5140a3a6a74fc31d067622f4050809f00c601842218461166e10fc45784a3125226a474f526589ee0c747464cc39e2e090a05fc0bf1985497e05f8118a4b713b46405251898e1cfa3bdc8750ef5493609c813b01660462925c0ef0bed492611e827aa48f0c5c42e5243886224b291dc791040638fc5754aab91122aaa302c8710c093b064338ec0a313319c8c45239853e1f72914c35d06b2060c9145237865e0d6491ac41f084201ca916c3310e160d741ac87410e86060c2bb922985a201ca913c8f110ea1f62912c87907da0fcc0c382c300e5465668b8daf232a1824308882310da16f42df9226a32b345c6d79194a43b106c0aa8188a42f171490b521b8e161d1290bc6310be948562bc818700e5292e2e08a4aa4231094466520f919e232c2138de8a41b16d46344435925a10d4467520b8f3a481e11f87749da71fb476951ffa3aa12740e18072a3ab0c5424d51cf8da2495a8ddc84708c623a28d6c31710c946a68cb8be711f6315a8cbc8f312022fa28c7c3330e1a21e41988b0b065e406c25d87730efa1e74121472f8052009c397517d81d203c40b051758b8e485c71e51339656005400b801314a1370618e8dc0a23f0c741bd836e81ef02e407b511ba2260dbc1b88231020a2df2889cc17231e2f0a72ec4d51cb943de050809d04f6226c13b50e9894e45d236ec08100fe020c2d885c70c121a9c5a5400d801a1b7286ac00d22f934360068d0c9943003465050d1801a473a001c00d00051ffe00687fe993f003464f506b801a41aa6c6c00d1b1935860068d60946f003451b50a5801a447a848c00d21d1383e0068e0ea0af00348685023801a408a81bc00d20ad407e0069090a023003481b4087801a021a7fac00d1fe93f56006901e95f7003457d4085801a021201fc00d007d02260068088808300340204fb7801a4042021c00d00852c2e0068b0a9b9700346e54e3b801a3f524fcc00d13f1249e006892699db00346764e15801a3eda709c00d1c7537a60068de89b4f00346d34d63801a384a682c00d1ac532ae0068e14994b00346524c97801a3412039c00d00e531e60068c96925b003463c4347801a32aa025c0d5037a2b3c1a38127222624b40255013830e05ec1f74ded90f221f46f64e399c72233c8529013141e4352875c57709c9435643f880d1d5e42de27285faa14b201c8094e39801a404c5078e38a0ff15a42a35013919600345078e3b001a283c5308da714d2404c47e8a5ca027003404486970d1e151c43e8a0f13f20b0c3ee8a5b084a28541fa866d14c2369c534901304ba48da809c00d142222ec5308879063600cc50589c9003e404c2dd86a711d631fc2218a23211a1be44b3502d85820a82673c42d0302233a3b4c42d19ce10b43b488ce9c3305f424f4769801a38641d38a5f074628641bc8a0f1c2a284421689f914e216d446687f71bd2201c52d81851442087c45b86f30f1e1da41af4ff7830207227b2c17b02c13866507842d1c320c5c18a88cd001a37a44038fe7030a233a70cc00d085a372c2514ded90761df26aec70d11121df266dc35b06be0eac10f4ca98b663d7a64ac4d7099e32a215bc6f115ae2b4c56f82b6961f183c2c3860c95a7343c54b8ad2856f4294636825f056e24ca56fc22f21ee1d6256bc20115a707e46414acf83fa0c841a14acb820a0482563c893157f37b42f14abb8b662ade06a840895671e9c4534aaf8e1a20fc9194aab907623a2551c8670e5110263c884d51aba27021a3c409040a0d1a54ec4f7152b16ec353860886030c04100825e8a5301142944a5387ee0c7c54949cd905623a2208c41101a20d1a311c5bb0c4527061018c9510de34424d8c4cb0dea1caa311c6b90c1915fe0de81208a5313c429043498b761a9c306425b8de634420e8c4d500d31a0451e40678b6624a202ec5b30c1d0086331859f0fad00463b8862e801f076c0e8833e801b0044007800d00424352018c3290b7224a2017c57f0b5500b626a92251cbd008601089b115bd00860338349005a00bc0108aab06ba226402e8ab300d20044007800d0062110c2228a151f7a39ec475922910560a8c0d583f280630044006800f00ba2acc0188529003d00c65638011001a003c3118a2300422aac1a4802d005e)) (q (ReplayFast.packedGroup 6 0x1c6405180a110c620ac7264e5591fe2d7a657c88306f2227c6578b3b07323c6a657c08100fe020c216837f22a101f603e8b3e96673e942ef4931863a0dca371c5f5200217ea03ec36916ce3a5c5af883112622d3c03e88890e320f1405180a10102019443188610f3a1f84597839f008a1b8c3be89b5048600740f5889309ca299c5358d4f130a37f4131820112122d0c72f84d5219e3952484c36916ce01fc04189090b8a171c4e3c6d524cd242638c874912120da45b389c70be91b8e2768045073e24c45a7807d0e321d24484836916ce224c5358a6514da26146fe8daf1b8a098c291852104061b8c26384d516662d1c5a185c50a0e17d464289c799720372498c36916ce1e3474b8b5e80fb0da45b38889078a089c03e877f10621dd203ec36916ce24c45a78b3f044e22241e280a3014232bc3be877509da1e743cd8b2f16be08a41168045112629ac5368dfd1b8a148c29085a50b4e132c15681251e7601f2156cae301262a6c08080ff18dd01f65a7889314da37145328c7d14d6261453389b71ba201141b48ae301262a6c0de81b7037631b403e8933121a271c10080ff065240ac394812306e20ad4156886701520f4c22d46e3820a40c437181248dbb2d3c2e286dd168d32be1b4883116cd2bbe4658b6292630e141c4838d16762cbc6c98b5e86d33dbc4988b430f8a3a3c59d871900c20194657888506d22bbc74e8dc78bfa17dc2e484e49b47028404f808100fe368a696c3731b8e098a1b4c931168618c45a38caf167e3a3c59d88d51b262cbc3c88369014602843cd882910c532be59f893116861f147478b3b11aa1c645a783c500ca2d5c37887831a5a2d1c35784f71daa18dc1b48b2b250a32bc00d85cb09ca17ec73bc0b7110132be5ab8d2d168e2d3c3578b3f09ee18dc5959285010201fc041806521ee454465785b110fe171c2e486dd1d4249fc507854712e2205c4b78d011ced43de46a80a1013e020403f83a71b4712846d184a2995f18dc696807f16ae2d1c5a786af167e13dc59580830f8a0204031806100ca454407985fb09ca00741118b57010209247ca90f7195d4a16050809f010201fc0418895113212842518ec92062110c20b8a0d22a21db47e5c31d1f953b5659f87191d1e2cec4988b431a5a2d1c27b8b4f0d5e2354041807f0db61bc43e280a1013e0204030806515de3b5427285c9096a198c5a588b30b7637047468b33064a0e9c59b841709453b562fe85f510ee3a7682e8d8901e52bbe00d85cb15dd34b63e2806100ca221c7c48631242e36dc6c484e51357006c07949a79b6e044a498cb4f134e24c45ab88851d1e2cec040807f010634b46c99151165e1e6c44f8e9d169e0de41d98b2b063a1ba459f49318106020403f8e8f16763cf45b18d2d22a224c476a88d50142027c4d584a10946107423949ab86f20ec45979269063a1e144d592809dab2d3c76a89a6a50718dc8c952818de21d6293fc3c5010201fc04188b31102171c5a5527d912a17d293dc887110149e6050809d0502078413f527789761432743c79f1d0d49d63578ccd19c240c2939c5bb0d723962938c1990c191a2634484d10bbd49be04f809d00c204ec09c80b301f149b674b8b56a4d71e5c44f52538ba62202651c5d5194542de109835e9bf3131c6fc4e5590da1bd437b8e550bc53e0607a835e9eff15143314f6d8fb22d6a7a1c4bf0a19001634780049e4705741f84eb78fc61ca207dc13101f53aae11589109d0f092413b4e718b663c22732c4b909d138fe0ae86688c7b028c05087e10fc618f23b1c4b909c9152e050809f1cc90f163b18b63078a2d7c3e288cb0fee152a3b7c37d1525152e3b18b63078a2d7c3e288cb10f621d47b6854b16ce1dbc425889d2002094c5a189170bf5094e74b8b5704ba2d1c7b68b5304a639423b7c76316c60f145af854b16ce3a5c5ab8f6d04ba2d1c5a987c511961f8443d88750dde028c05088e710c61a943bf8b3f09ee1dbc48b85f5168616cc26a86090e4e31666e88a04922f12e4875476f878a2d7c3b18b630a962d9c12e8b470142028c431877f1eda39445a9454b8ec62d8c1e28b5f1eda2d4c5ad87c511961f8443a86ef00ca23544588f7f0a961c3c3888d271e46400406e876f122e2d0c59f84d50e5a28945168c591a62162c5978e9d06d22d1c31a8b4f165623f48668b3b0dc224c446e4c5980c6120c11190f6922f21ec85b454b8ec62d8c1e28b5f1efe23547b68b530f8a232c3f088cf01460284040808316ae2124431877f0f4e2cbc59f854b168e13dc3b18b63078a2d7c3e288cb0fc221ec1b48eb5098e13542fa8b428a970fd4040807f01062d3c47e8b3b1a5a10746db9151166e2cac18f839315250f1674388910ec62d8c43d809f013a018c04180651cce245c5ab8e3f0e121c2c4038549141e232c1e287650a9600147a5868f1f0219ac59f863918b204d47a18b2a9c7f1d8c5b1899d11961f847338b53124a21ec3778621136a1c9c39484c701ba17d475b49178ec62d8c4928e6710fa1bbc05180a1010201fc03180830e921c14388891710622d4c48482a30f3a21844678b2f0fc20fd47558b3b0c421d349299151166e080c71f8a808ec7028c050806300ca22f479e8b670ec61c3438288151ce11d8e3b18dcea38f0c948954f85925226a46664f43871a21d4377878709ee) (ReplayFast.packedGroup 6 0x4ca050c1d100ca2d4c75e8b5f01460da46318b4f01021e941e280a1013a220c4408d4b04920d3c13f4d4b80ca2d4c050809d041a07ac13d4c63969e01945a987a50b92172c5079279069f0ec41a7497580ca2d4c3d280a1013a25d23e2c3a906b90da6051806516a62d3c631801b09be172472a87c5242e0da2631c1d11112028c0328b530f320f140418c630a1637b2631c0a303a2352c507888918c60f142ff87651b8e373a6f6c8310ee5371e73b8f889a9701945a9879901420274106924898c701945a98799078a020c2e585c5141e142c6314975843225d2642c3a306b10da60328b5301061f141b485fb09be283c2858a7286d301945a9806106d218dc2f88f6701e50da6442806516a61e6403083691a960ed407940a3969e028c72a40dd91122202051cb4f165e028c64280dd16ad350e226911e990b1e2c59f40a3969e028c72a4b3383d6090a302c1eb1101094e3028e9a849b078412140a3965e094c0518b57169e037674b88f516cd028e0328b53167e18c45a384f70e92037459580a30142020403f80830f4209347498b3b113e218c1bc83a7102e08c408291510ebe2bbe18e863d8bae28ea126c06516a61e8405180a10102020c441824c86d31e5c44288a284a701945a987a100ca2d4c05180a10102020c6758d21049b219443187f51091074679e8b6681bb01945a986370f4233ac5b3907b11ee2cea03ec88320b9019631e80dd00fa2cac1b48b67169e020403f8083049a2d8c12991511d2e39343d38b57165e2cfc4918a2d1abe019431b8635168607445a3406581ba09341298b6300fa2cac5a7806524de271e1d9834f92062cea032c63d0106020403f825322a2093472680dd0f4e2cbc1b48b671d2e2d5c4918a2f1a4a080c44187c50e3201946e388a1018e0de46f74253849a2d8c31e836916ce0374441807d16562d3c7a38d15168618d43408b47167e16cc1a6926c849b0da45b380dd110601f45958e67049a3d1c68a82531685093606e836916ce09745a38e9716ae399c1a78883078a220403e8b2b013e027403f824d15de2cbc3c28e5124be04d2126c0dd06d22d9c12e8e670f8a232c1a78883078a220403f8083049a3bac44e85c71096271a577c36916ce0374441807d165629e61da8f4e8c7b03743e287e10c7a2bba1a7c0dd0f8a2ccc6a1834f14f21f84468863d16c529e6599836916ce0374441807d1656345459983310102350c1a88a7904862cbc063807d165603747a38b43190a0cbc1b48b670c6a09345a38b3f0b661e4426a85e313fa334439386f116ae20ec6f684bb2035350e03e8b2b01ba2ccc1d68333013e027403f813302762d6e31a811896670da45b380dd11061f1403e8b2b010201fc04191511666232c46787e107ea2d6c59d905d076610745a1889f166e1dfc59f84d5195e498c5974caf86fa080c8648d4915012d6e59980dd0f8a0da45b388cf07ea232c3f08083010201fc8a8831b0e32018c030847506f610dc19a822314f22cbc549926c96672d8c06e807d16560da45b38e9316760ecc36e4a7981ba01f459580a1013a02041da8e87050126760f1821e932f031c1b04925853e1f6206ecb5f06d22d9c06e877f124a393206ecb5f169e0374484c8ff16c51b8e2e689968dbb028404f806300c244fc25140dd81ba2d7a16ecd4f1ba22cca156c4451cd503761568b5706d22d9c59f80a1014620c443087e11cce2d6c3798719133a0b745338dd10e4e397c39484c7168603742fa887f12110b767628b4e855b2cfc1b48b671cce0ab45328daf14ce37445ad86f30e32267446587e10e4e397c2638b430dc61b742e284f7168d0ab6310889280fb32bc03e877f1c9901f61b48b67169e01f45ab8a79195e2d8c47f8b5f110628bc1e38a2518fa345c3788903167639343d38b2f167e0e249348d43008a1d7440b858904ca098c27882dd03f20ab473f83748c7b0da431e8b66995f29e46688a6b00fa2d5c6578b5f0f02395a657c36916ce1c644ce8a79145e349403e8b57010201fc04188cb119e1f841fa8caf1cce3a048a8831d067e2a4c06e8b2f0f4e33aa740c36916ce3a0459d825d0e3226744678caf110629e45128c7d00fa046c2118483166e2cbc222832522353a061b48b670e32267446588cf195e0fd43f0807d16ae020403f8083085a454418e8a931f362cba53cc07d16ae1bc47408a7916c60da45b3863d20e2393253cce8116c62d3c040807f0106393453c915104062cbc3d38e5494f301f45ab86f11d022d8c1b48b671e662cec31e8e4d0efe1c9c2638e8f14f22d3c79d8e5510560f1403f806101061f14441921719de2c8c36a90050b8e3c6c3344f3b882e152a799ce811d262d8a78dc3c50b8e15147994303932a0c0a76ac82b1d4711844744e8f9d022d8c7478b4f0f8a3952747cb3f1d022d8c5ad87e30e320194031881514f201f45ab86f1169e028c050808100fe020c3c18727098e1b8c2d885c50b8e2d1c5a586a71eae3c22740ca7900fa2d5c378836916ce1c645a7808100fe020c4ce8e6711961f8459f87830e4e131c37185b10b8a171c5a38b4b0daa1a9c93388171e1129e638c8ea3133a2cfc5a18ea300fa2d5c3788a7916be3a0472f4a7986d22d9c7338a7904a61f847478cea9d472d0c03e8b570de20da45b38b630c7a3934747c77f1d461c9a726c36916ce))) (q (q (ReplayFast.packedGroup 6 0xdca89fc2311861443e0029234a21b0b441678360a1ef03ac1d28fe6a1a3001449687d8a19f001400b9146a173173433586e30cc63e4e0bd8e54996302cc08949bf83623e4a2d2ccb1229511de27a85a50a450ad61be82310f0a1bc4101872b144a28bc68b8c7d078e3494940875d06de0dcc56f825f067e0d0c2c48199056a11dc0b7893d137d42d63468668a15f1abc7af50a9a152315c4568c2ca15322a44598c2aa1231f743eb82f5054141c608a81b2a0b7001400a8013002e2852815c7d720561f6a82bc87511c21f5a81ec87511d140b6002882b1faa1f6c474902b8e2a407617982a0886b001421a88caa03706141ad5001a352314a7ffc8f9175d3ff600290909d1322147444fa5910622827d1c2310f161d72559c3b115653e6e68f86109edf165425d85469edb00742a082a2819b22143cf8774816324cc48680cd028202c272ac1a71ca93dae3ca8774954f05541f8497b90322ed248cc207123225ea4c5c98b1cdd065e329864d032e2a9a7abc30910c13d3e3798c689e8f119423191509e7b06b40624f3b8fc2168c42d4f338b1a454a796c453064a0dda794c5b30b6a2eac3638bac9e371f841a64e8f89aa3a3a788c4531de724a4775ca8511b93b2626a85b30de2396474f8a049d8b1bcc7fe4ebd8a8a142a758c4d50b661bc427b87831d3e28145198e5911ae1d5a74fcdd11a9e1c9c46085de9d3313dc3f18eb49d2f1354749c4f71d1f1e0c75a4e878b660d32742c32517453a062b585489cfb0dec74c4e779792080c5c44e6b835a11aa733c66b0cc605ec0af4e5780da1a8a72ac0bb02bd332e00288eb1996239a728c90317493936002801321a137be7d18c030cee30826f6c43b0cd6198c6ecc17b0aea1a8a6e7c4cf1db915fe06a83910afd371e0c184409b4b16cc746887309f613e43b68edc9b470fdc5f34d978d9e21044734d5d908623a2090c37b063a041406a81bd199a3a940904cbb997633326a5c005002a005c0098a62999706b46784c9584063562647c2f9078b00141e24c658fc6318e4158c1896cf240c5f04ad791762b5a374c3930dd12d4e2da8b528a330c7428c4b638f2e443a400c7ab1ffd1dee3f388008eef00140bb80728d3f1dec3bb469b8d3601bc34f4b5f8b76416a56bc5b5233527063c889c08dd31e443744027804e2b5a5adc027192911f61c1847c96af00ec6654b53863e476a5a7c7871e112d1e18f92588a330dfc28c41bf812e06fa5a1c5c920792cfe56690ae94a70e3c52949d9871e276254bc809238919ce45d867293bf1e1454b44b18962277a59dc8b721512cde2cf901c92431be44904b2f8f0a4552595c88b1bb12b8e41a920a84831c441204a9b916a3192507c7152471271e41d8d5c88f3220c23c497585e2443248bc59524ed1cd639a89169213078c81647658176475a36ec005002a004c00b8a228c43001400a8013002e29a22a5c0050026005c00a8b0a881f00146cb43c5802a415a1b4c95d14010b6e20e88ce83a3114c8204005800a2cfa049c40d00cb0dec7944061866a2202002c061000a01947b58b528107222c2e28880800b2d3c5af8dcf16c639f404184c70c42001404940bd91121dca002c66d0eca00147798b4314ce02de6a78a3c8147185c44e40a1808a0e64133409f954a18ea041c08300ca2d4c1e280610e7d020e0328b5301061e845af408380ca2d4c3ca809f168e2d5c27b8b4f0efe01945a987a300c23a145b3808311fe24145b18d231675020e597838b046201840328b53078a224c5358cd70e8a1d740418ac30df23db204fc06516a61e842ff876501262d3c4848b5e8127232c030c06516a61f8440380608107205c6d2875881031db479688e880ff01146478f1e80c32d8c6e78e9f00c201945a983a700c6220c6d140638f4234f2030c08100fe020c8a8806100c60dec59d406386f222f45a788f50dba2d9a030cebd16be018c59b80610106020403f915101422d0c5a788bd1402349448188f516762d9c0e88b2f0a961b7418e83f5076645dc59540619d7a2d7c041808100fe454403080a116862d3c34088bd078a240c59d88f516ce220c44086dd0b620ecc7308b2a80c73af45af8083010201fc8a8806101422d0c5a78681078a22bc20188c714f627ec4cf80630b6216cc93d8b4680c70c7c2018341019e34740fa90d7169e1a040328b53078a2b8c0498a9b0bbe131c3a187a5167e2cbc34484c9226901865a78e55063602845a18b4f0d02020403f808300c2006400d80b7066e02f41998b3722a222bc20188c714f6267c0318b2b013b03541bf834080c701945a983c5013e02740318133026a0ed444d821d131d0186030832f00ca2d4c5a7890316761e841d38ec880c325d45a780a116861a040328b53078a020403f808322a23ac40308b2b01aa271c3a184c7216a0f144ba8eb100ca2d4c5978061165602845a18083010201fc8a889c70e862d3c18d83931206035443c868115c62a6c8bb83691f56100c20781f7166e0cd45078243094a028c4fb89fd140231f44c2895d09662cfc3bc804516ae048c3c5823101fe0dbc132891905b6266418249c780ca3c42051c0d515c6024c54d8e610bce42e42688b3e80c302845a789c700c203e404f809d00fe028a4bac87900ca2d4c7498d7716750da618d834f86fe3c7a0e8c97507621b72051d26f16b6) (ReplayFast.packedGroup 6 0x7d41129185264a4cbc88b8bfb18822e7c5c18c4904620e2402285a4a22f445c98f89e71e1a1cac9a1532597fa2e846288c571886307c6258b8509ee200411881050712451c51251f98b8e198c362879b0d4a283c3d3917507b623441e0808f08861dfc9928875268e3f7c995905d263a47e499a9117950e237447a9116a66b279c7869345268547e660f91f926694d1e047808d08e14d1698f9340a68730f460a8c3b17e613dc49053418e56200499fcbb504062e6a99acbfd18ae307c62584f7201231643084b4f8ed645d41ed88d1169e4cea997c8a91162313a991c48d10c1465e1d2910aa003465c8005141a282313298dcc3d103230ea5a7c01d262214d4272476b803a1dac3d084e68ed7023c046801d267a1c2c3ca84e30ad2283c3b5931b0d4a1b145a78cab08e12d3e19a888f110216c499a932f2666314c5fd8c1d169e313a98dd33d003a138c2b487950f461cec3858335011e4c8c333476b8d9620dc98d876aa67b0074273533ba66a4cde9999336a673023c99053118d964c4299bcc5311f230da99acc3918aa23fc62b532da65a4cce47988f518694cc618c8860a65f30c447c8c46a65b30e447f8c54a65731045908b6118922e7c5dc82b5863a0ad2994cc57183a1abc61b5315a62a3052993c71119f5486640c9218a64b0cd4334932387ce4c8612381f2a63f3cfc61e86f9187547f68fe8c1ea63b22a44558c50a63700742e68663263314d4271531798361abc61a53158d5e30ba989c681185d1dae39d870b066a007427185690ade199c2d083e70a1e1dac0f94dd79112375a988c66323bb171c27350c18ade138a22bd1dd1292115c860530f99aa0dba986c0730a7a3f52553c32f0fb21fe470a910f154d4c2e0d380bb02314c2637991e6a60f312433b8c248a3b13dc2d9851d0b1625ba982c06f00e210fa981c203071e098a7bfc5d31efd4c06227845118d94bfe10c83a306c14bf63df8a3f146537561cb8dd4a5f708bc40e8758a58700549614091865e0242129ca051352094a97cc5c722ea3b0c33452f78d1e171c85288cb0ffa000c0bc818322ea19a476185faa5eb218442d82e9057e1e8c18c5197a32e2f9447b8c54a5e728f42ef85b518214bc603992a125454bbe20388c6a5db0cb44a452eb90fa0d72974c7050ee61df43cc8242a5cf08344c752e5842a0d82971c0ef229d4b8638287990ee941be0a1906ea5bb1b4496e52df9a9e177a96ec6cf07894b6e46588cf0862000a96cc83911d14b5e0268276a5ab17e459380f2a5a744442f15139906244e2968c0d5177a2d4c5f352cf8a0e010a962d12125894b366478778a597141c3be52c985da2182963c5270c994b160d8859f05f64b0e009801714b944862cf81b105f600520dcc1b922414b062e885cf14b94afe431885b05960c624bcc97912694af62a29090a577141c284801300854ae600b8013002a007a95bc9050c414ad65ec890518254ace0c280f4805f14840178524a5631c44387803ea55f163c28552ad84260d72955c04f0c7204da28cceef020a3c7c28c86810d0619fc2bf82050829393e3c08e4ea55316cc74651a18af2468424f849b03020ecc03982c51ade0fba8d0c579059601cc0bd901307da0ba419a87f705452c5e4108b168ab7156c8d052a78f3a46b2952c46511d12d3e40c86f9169d4a8e075835a8ca719dc32952a1885610a4039529f9f12485c0c1929d8aee01ca94cd2990cc94a6e2e38e3d2533198c0aa853d00e54a5e56d8974a52b221c3188f689f6b10947da5293871a0e1c5b75291917222dc5e2528b9c264a2c46688cb0d2e3282943c283250d4a3e1058358a51b233c465928b901a3282944caeb0de223ba83ac77520ea1de214dc29b00294a1e4dc83cca50b000c468527f88361064039527b884e10940395279919e232c2138002a4ef14ac646526fa41e384c21289f8a2fb45f41af4f098d723c22936c4f71d1949a693487130e2a2862934c7d70fba0bd441690cea4c7498c5cb87891875498e3c0878f1731490e61a866f185100160029242a3ff00148ff5215800a4852912c005244948a60029228a46f001491b520f800a483a916c00524590036002800ca1ab001486a4d0d800a3432650c0051941000e00280028fff00143ff4c9f800a327a835c00520d536360028d8c9ac300146b04a37800a28da852c0052149316e0028c5a9c1f00147075023800a408a81bc005206d407e002901ea02300148084fd5800a3f5200ac0050029004e0028012802f001400b5039800a40e271dc0051c7527e600289f8924f00144934ced800a33b270ac0051c293abe0028eae9c2700147094de9800a37a26d3c0051b4d358e0028d629c5f00147174d05800a3412655c005195532960028ca4992f001464b404d800a0132678c00519e101ce002807298f3001463c492d800a24b21a3c005068d3d961f883eb03523d9292fc781040a343c15e833ea4b300141e28013002e0054021869ea4931bc43c08726a4731fdc3ed5235800a1a443468072a41703bc0bf8181221621fc2fb4eb78de63ada8edc00519422334167835ea28b001400b91449efb001436586cd1ef9471600291c50da21b3c00951d78d4a1a9c7a088eaa38b001436886cf002a40e452f51a990f6466e2bb85790bf54556002821923e21d0c2bb9228a28f345c63e8fa310de)) (q (ReplayFast.packedGroup 6 0x171c221918b1f9219a440b859f258a0f9c00b8d4b11521f7452b933b0dde21d438686dd11ba2a1c78689dd27424ae29dac4e926fe030447293b4a77f46246a553b789d2030417d93b5a3163f229bfd3731ccb13a4060876b08764d5c71f8b131cca3f242cf937e9f931f5c3ed887b07ce19a2732c2fb18ce021a589c6630cce21ec1f387dc89d313a4589936501821ccc9ad847316264d9406084e90e664d6c3b58e65166e23943ec938505420afc4304e65a6b638f4732815f00da40743ec882b08e52c4e06084e90e664d6c3b58fc903622cdc00b8b129f93030427487330ed63dfc5894e658baa3f240094b13a77a4edc27144e99cca1dac06084e926ca11cc3b580c109d24d9473285c718ee005c9b988e51625462600b93b49627462458984e49ccb030417d918926f913a621d935726fa13a47218663166e167c7328b1380e240aa274c43b1626005c33484e910f64ede0389090a6fb0bec81f902a8183232c0604b4f8f424cea060cb4f0f421dac060937d26754ece651939f0cc54df6230937ca74f004c2cb8e3f8baa38fa9bed3a708ce4df43658f7d0c4224046a5537d88ce4e9c651939f26fa18846a589012289030646580c08eab4a84199875481832d3c3d080c0a75318bc31386350ec90306060933a9a8331345fc8c47173a306c5c086f91a814d561b091f90cd148ae5e98c51181e2ff45dd8c4b183e0c7c37c851c818348ac5a7876b2766171c27092f90182238447186631d8616349cf8153275103069d391f924562d3c39d87330ed64d5444086cb11ca03049c2833925424c8c1b053b388c64dd49d38733276e4ecc4718663277b15a425a84e2a777444c5c853b9a5420d7a9dbc5d30baa390c53187a1228a4ed647f91e0a7674e9c263935511021b2c47286c70636005c0098d4b0a96478495c8a5b144629c434085b30df24ec68d98a3ca45748ac23653af979e2edc18f83ce80030004550522ba45623949d386cb270a4b2423553ada6262f0c74d8b6ca74f02347619356a7230c7c1fb83cea4571dac91585d30baa4d8c042846aa457199433181a924563b0a9aac8810cca198c060939e969f1dac5a785c726ca4d5497c815d07b60554468939f0cc64e4422e8461274e4eae36d8ff50b3e164426d93a9a37a01ca9d3c6c52586005c6a593a391ea29829c8cb4f26aa1dac97c815d273e0f6c4689365274611c4878808f272135061188d40a74b206446e53a388ce4df400b8d4b0c42240c53053a18c623eda9cfcec3096a02229cece77174525ee4bd8bb2a737313c5dc8c1d18922e0c40c8fcb1e2b3c5446e539987022eea9cbc4f71d694d569aa8b4f26ca11cc9cac08f27270bec9c8c2ed2701333e9a29319144a28bc68b8d25199e4e3e6218bd3170a2e841c98afea71b2f8c40c8be0a71712cc2855389989e20646245381a70a21829aacb4f25f206a49c086cb11ca4e14964801700264d529c3c3a906b54e162b785aea7032d3c9b9c5c72316198a5a7c8cb169d4d8611082d2969f1dac5a79373270a4e041e0843b26ae4d84263877f0f4e1e6c27384eb009e174c00b80710cd2198c362859f043e1a94430831909223f7c991930b1e4a4cac099932526f323d49bc8c02a70b4e0499d538399c620029c0c43b26ae4df49bfc01709cd4cf662e837b17c92d3e3b59373119610ec9ab933d0efe11cc21d937d098e2c4c5a7537d8d96198c721c5d30baa02225a7cb4f0cd2199c00b8013081e352c43d85b110ee239453891e114b628843be86811c862002589c01700262c4c274537b89ee4aa29bcc8f517e230c46178ec918254dde9bb88b511622f329bbcbd3117231428fcc0b523f14dd680c8bd11172313a9b9c2ed05f64d8443053638ba6175404353618ade13aa21ec06f00e210f299ec4b309cd1dae3b5933d26ca00549b193730e161cec9b053738ed64cf49b2801505da0bec00e936ca6e32f7c2068bb0a6df310c5dd8ba118962fa4803831d06fa1034549536d90c215bc27253638ed64cf49b2801526c6138400a936b85f60bb49b353698c32142a9b3c5af10c14d960d881a91c794d8e9b1871526b54d8e045933d003a006497c935582be01bc272533d8ed600749aa933d0e161cec9b0801502b606c43338ec30a7a138a9b0c33505ee4d7e14c81f2a65f119c2348014a63b4c7499753558ed64d529aecff3116a2f429adc2fb05e61f62997d32f18ad4d6617682fb10c14d5600e84e709c61c2c39d806f0ad24d549abc1b10352199a9aac019002a103c0af82f30cd221fc0f951f982ee057a3b5c08d0ed6023c8fc8472a22f01b41524ccf91ea445c6679342923b307c625891d17f94d16804934526a723d46175319975e23d45dd51f9a3f2171c3b5808f011a00643658c770cc645d429a859902be01b415293189ae70c7c6b953518fc6100c6575319803a139439d93188c0b2224302877ca6331c2c3d18795264221e447351f9803a4c648fc534f826e04e40be80f8a69b1be43ac534b98121be46035349a27e2e5299ac5cd1ee147e63b5808f011a47e42395313978616cc5e051f98ed6023400e8019169e057c03784e2a30b4c4c6024b4f8d96199a3b5c08f066a1dac8ba83e7169e1c2c39d87a30f2a4c825a7c76b22ea0f6c46885c7066a007422184c70efe2d3c3d3879b09ca01c42b48a0f2622198c35286c523f2) (q (ReplayFast.packedGroup 6 0xf3c170828ca4c322bc9fd48df91be0a56366808d018223ac43b92610cca15a4761882b0529509e2068bbca72720ac476517b87962aa246fd3930b8e237c63b938510b21ccc415829b0fb2218497a8315061e0a827e1c1791f85237e9c992f90b8e216439980c127b64ffc33186cb270a509446f8861061e45ec7be5425910223a479b885102f205d424f542399ae3e8aa0dc4f71f4550565e18bd9088a4eea9c9c0c1282a175443b941b0d9623a441c9392a84313dc37c941f864a3a32a0ecc0717fe39645f5541b90ee23aa70cc1831c315066609868117fd505e24d849f075e35ba9ffcec327fe1b2c4765415a77a138c331866900de15bc36593dd1072218418793daa8273c4c4dc497992f2081a120c54b04822c2aa08c237281f041c5ab540d816600faa05c44517ad50261d1835ca80f1f5c17a87dca80b210c14887d8a80708541ac5401908e3efa9f8d37325f24fc42fb53ff8b323b0a9fec44d17794fee20183d2a7f318ac0598fb685371c5414d87d8852b053c0ac829500e54fde33193f10cd10a5614a8084a7eb30746248e5917f53a1618e8e84a7e306ac8fc4859a7e22162787cbfb1892307477489dd1e1e237242cc85926753ba62298bd09d8b114c7624af782762bdc77481369d3330fc6268bf918363a646234ec597923b145e64e29a31613942ba866290b3030442c88770b8e23ac71488cb25b24f8a9f9c20317714fc646593ed8d1e38a29f4c839061e21829f1c6cb0d9a4f029eec01302bd4e5695091971ade127a471c71725b2005242cc0c11afe462c27284e70f5201bc2b78575216a4c44930815f002620e418688608b2711145ef44e99ca22eba060d3dd0f4213a49ee93e90ba6030447192350be64f5496284b3096a00743d38593272a11c420c885927be08849d5c3a706b5216606088e3246a13a49ee93e90ba64f5496284b50966164c9ca84710bda4f84348801d00364eac42c459388ce4f8c9f68cef0b26005a9f4d3dd018215d49f253e18b8e4a5444393e10c554f7e19793dea7cb1e8427253dd89d203049f492c927b921662e9866b07ce0f6c169885927c94fbe335817b0d454f5625c84b50ba61f749ad8c6707ce19ac0d893d4a7db119c3658016a7d70e045d853e98182238c34793dd89d24f7499d53e7852e1f729f2c2d326b221442d08016a7c7119c23480170d9620dc2d053e18d8a3932962c1b1258943be8778c14a7bf0cd411053c790fa1c549e353dd88c24f6e9eb8c3718a624145f353d9983a2ee47e58b82a7af4f5c5f2890318694f5e47f890117b94cd6363933491530cbc4545381835a3932964cca5169f109485244e981824b243998b4f26b613a43d093809ebb2f1c5c48bd317462efc5e58bc316da08c43578f5c89d300742748b370362005a9dac5ed1c594e069ec8b4f25921ccc0609381274f196447287d6a70303045a784e9276a48d45a792c90e6620ac3eb87d90a860afc9c044e98ba613a29c9d14522f7478447f8d4a89d3006c2a284e8969f4b243d08b4e9f932e845dd917717092d3e5a792c9274e4cec5a7cfc9169e06c43659393002d3f265a781b10182195c9648733276a17b49eb93db0f2e45ec0d888870d8a22042868fc90c554f6e9eb93d981824f3c9da53d781824ed491a8b4f0d964e1447281b1237a4f629d3cd6308d94dfe60685b318392d3e0608b4f0036174c9d3536598162f3c6268c1b188e2edc2d98a3d0df20c7c8d94e5398162f3c5ce8b81176e03541c9831f1ca545760c2818706bd3506046915c969f350406093b50d1e2d3c9645187978604145b64d4181824b2439993b50b8e4b1434792350bda17cc348873b0886131c3bf87a30f2a1e8402793d7266a4d942d193850b262164047858d11ce11ac335887902be39544e2801905520b4c245848702663504823889314d629946fe8c7d27764dfc47f8bfb230e31229bfcbf1230e30c29b2d2350b8e4f6c231937f26c94f6e2e392c527b34d6423553d78b8e143c48b80831e6e19aa9dace2d01814e867008a3ca593030496493b5036219649be93a118ce4f562cf8016a7a3100c1fe8ba4a78f031404253c58aea4f1427552c9a5924f1c0d893d122f54f4e950835aa7a34f1c36281b1018215d48d788e30b8e17b49e888870c56393417d9385259248d48de846ca7a34b2406088e3279f1a3c99d53cda79230dc9e5c8fd17cd4f2647b88f517b94f1e47192c90b8e4f1c9628472a78b171c8c593c509c94f1e06088e30b8e023c76193a1278b006c27452c9818215d49da81b111ca1b2c9c292c9002e13929e1c135076d4f066a591891ef94ede377877d263d4ed647185c701824e8400d93a7896a13a29d0c0c10aea13929bfc83723794d969628ec3002613a6274866aa58b02340d48ec30cd545ee36d915d811e11ca7e4ce371b6e11b2589cb13119939962d98a029627328476d48e381821dae2ba84ea8cbf0c948f344e982f606a40af40c1818213a43b587331626197c5a785c71cca239447187d907c62202732c5c7253638f414b83e50fb2238402b4b13a2ba109421383d900e615a43ee465f8ed62d3c3b5873309d2030458988e511c63f243ec865f07c6015a589c4e901824ef458948a9a21e0d7a3b5c4e91cca171c3b588d1084a109c1ed917b00e51dae9da8e6509d24dfc9db80c10ed61dfc9b293a70d4a) (ReplayFast.packedGroup 6 0x1dfc3d087a727ca139c038856f044a0a641f584411452023c362932110ea4174992932b206a36a49a2429987820a6400a86c526564d145128d17206a312c5fe8c1f09ee3ce281ac8f518664d244858c309f03030411d8f8110563ef27c0c0c105523e0411d87a1231638fc772ca632746297270dc7331101297e4418e7a9453476443a905d01e63e2436d466194b6298c00f877f0f421e6c5108a5714463ef43f184f7102e3ad221dcfb71fe90f861f487dc852b28a43ee423b81820aa430d823b052a198421d866907c21f6c465882b267510ee2b4843b21aa49fc9ed466181820aa430d823b052a1ccc4658e1b1dca40042b4927e852b3a54469866119464a6452f8a63052e23cc14a8a5c8cc33a543308e3f2735198633083ef0fa632f499d4f81941e19841df4e95866a3a52772c66907c21f7270dc61b0e660084154882b0fb24e1414b930d083650d21dfc335077d0a5641592268477232c99d8ee5052a186c15480c1285e056c70d918b2622005441c829904760c3417e4e1b852a386c3d442959c361ccc39d8ee50f460a54154861b066a22047c090c712da223c19a86c520690a56154861b066a0a547c086cb206b4e148ec4f81866a198c7c08ec305264ce27c0c6630cca15a40aa80729dcb186c15493b3218e38fc52f920f26bd3aae75589349c530cdc4404e1b8f2a0aa427380c11afe4cec86a88d29973166c2cf877c8c37171c30d84e691c72d945928c4317420ad45dd461b8f42186a3e2cc4b17422ff460f8be908fa2e1230dc61b23b91d969f98b9e8c37232c2ea939b11964cec2e384e30ade1cec43f887710f60aa4060829511d61b2c8ec43bf853e0fca06ec2a901820cbc7c080dd0aea17cc91a910f1dca22a206ecf810b8e0aa419780dd077e186c2f8889b112a13941ae888100e2079c3d3821e8c3703743cd8f810b8e17dc074924b055203741df80c12316139471490b50c361d943e28ff48ecb221c362850d0eca18aa3e2c0dd098e0aa47c08d2f0b8e0efc92580c10bee38a48c5861b141e1e9c078902509ca01c44b6877f0db6023c2cf93250f8a079c7ef93cc8f8b1e9c1978881112e4db470d83188c371a942e3896d0bee03a4925832f1106373436588810dde186c52b8a2314a2007c38b84f72062282466b8fa30f4e49a230dc883141e238a1dfc32f0e661cec2708881112e48da06ec2a91a5e3e042e3832f01820efc2f89395231613947148e3f00e215bca318cb901ba021c53182a307d6105c81a40dd8b8e25b419787110c36220406e863f0ece1b6c0478fcd2662082c3e24fcd865e105c8cb4cb992da3f343868cb90c361b6aa31c32f0f52518c105939aa8c71ea4a0493daa8c32f7c3f18be2a72b1cec8c4c4e111510efe7c085c70bee03041548d2f28c20efc074918b12da4e5452f808723114e56197871101ba4cea8c4ca63011246221dfc0f1065e1cec2708799246e443c03983bf07d636cc15f9394a8c33e042e385f701d20aa4697939b05523e042e380c11a5e492c2fb80f101d25194a318569009a1ea44b6946126224ceaa31c32f221e518c0395465865e1ccc39d84e12046443ca31c3eb05264e6aa30c32f0416005414c823b061a0fac1aa82769f0338b47c0461b8b9a186c3314f819f02139aa2fc6811811514662088ff185d476600a91d920420bac430539b94be4d7e53188ff14c13e063d08f80a3b34d7c00a4f81855203049cd8d2f1c7e1cec271806f27b60cbc20b91d91f01512e415930ca7370cbc2b4843b221e1cec1f58db3115205743bb829705264e7a802caf5166a2f245c482b517950aa6154879b0552512c2e3944928a24f948c5806f00e215d4a2e8631112a198c334896d200a1b6c00c80c3011e20b4a2f4ccfa7363d742298cce9ff3023c7fc5455864a5152a2fc2a10fb551762e393f70bed516e43c889728b60b341ad539b9dd24e6aa2dc879112e0d72a2cc9e5170d515e2e393f725f23b0c04691f8a8ab0e2493a545181820aa4a25944928a1514e61d8b9917c22bac5d954518b8e220c9f288eb231601bc85a88e90d9a1b2c41c93dca89f11145f0544d933631f4426544ba892139a0e4c49b093e0ecc0e454498f420aa2a0cd4191839237e1af8359075a03d242cc87f0cd225b479b42a991be0aa43478e2c855321643ca933b11be4ed42ba88590e761ccc060877f1c5a171c34885f3246a37349ed87a3288e205c41c882b106e0aa49ff82c3254251047be88eb0cd621e49ee932102b2297aa20d44511fe312460e8b9f17f6313ca208bb8a88b2fc46098c3118662e54a208bae909b08c442642a9862a127c24d82d3288a0aa41dec1c50779511e8de88ed0b224e12154c839105620dc00a82a8a88b4ee41d28879204a23aa6e6c88b266a37342ce850ca84f4f44a138ba291bf232c46f461b8c362202a21c10520ed50f65e98c5118962e84884832504621be4a1e8944a8831be41ca8a3189ee28c2a1fc59b0a1932169508c84817702ec01f543d99ae2472a1dc87712d950e65e88bc70d022f0298bd31718a950de47a8bc6a21344246075435a5ea1f6246fc8df267500862a18020860f0c1c1695433859210faa18c1791e6d237e46588dea85f199433486cb1d8550b661889dd17e150ae02683bb04ed50a660b8e9b16f94fee60c8e9b16fd1d6e6018c13175e1d6c5bc428d87a6))))) (q (q (q (ReplayFast.packedGroup 6 0x4f3e2d68860a76b329446552c9a5924cea791c3371e454e8e91a85faa737057465191f507da19ac91a81870ad61a8a275cac309d608729cac3a525e145160099144a70716cc6b45233905e48ca9bcc9170c5d36ae00b8e4d1b554dbe2a1882d0fad467622e919ca66b17d42fd80ef0c7d45b68fa9234a17324f44c983049d330b3491a4e5790323a82729cebf14b537660388e569b9b2e5475f8c32851f21d4147862e8ed736cc1f882f305451cee3f58c8c8e6723cc5dc44eb859a0fba147c7090e1600fa09ac3a715e5030606e879b01ba0a3c0608faf026908962e9801702b619aa09ac22526761a3c2ba84eb0f2a037606e81350ed6089232ec8870c5d04d6112857501ba2d0c09a46578586233209acdcd0cae512406082250cda0a3c06e87330d2a12d42e9866b1caa006c0af819f096642e46b186390036131c3bf87a30cba233402788ed001a0fd440b80f9026a394c39d8905288937369648732969f114c9004a319722305c60c823126991cee5eb8bd905324e82399c657289212d42e9828f044a03746ec866a8caf037414782250aea4ef427185d30cd605ec0398b4f01ba08942ba93bd051e138c2e993ee860f08c45c740dd851e030406e8c9b01ba0a3c11285750f424f9400d918b0d1e48d434885c7018219ac183865702be02340459385109246f444b46578cae225a330c8a9065e0b043304657862a49fc24f849b076635ba183c0dd0f42462c2e3828f0cd608942ba876327ca1a3c91a80c118ce321ca03882d10a20b0c00b819f093e225a154c6f113b9037632b82250bda15d406e91af266a1a3c91a86910b8e0a3c06082a9003612d4335830702be067c32e93db263e1ea418984c70efe511c250881706f21ccc6298c1d17f628c462447339d3223fc4498c2f270630ca32ec82b18cd0c1e060828f044a15d406e82a9096a48d43d485c70cd61a3c8b693da855308942ba84e501bb089434784df01ba030432b85ed1b9a0aa439d8733246a1a44147857511d61e8c912815d0cba056c9f3830727b54d5637c875c860f1dfca238307102e20dca209144a2db0c4c93f9416934f0c5493f82d2851f08942ba828f134e2d0e3d084ea934f0a3c11285750bda17cc347879b22da221c36386c9112e4f9400d89a7168545b6112828f0aea03049aa916d27c94d56112868f246a19642ba80c1112e4d547fc83150ec608ec9c286db237a0694424849f26db0b0c3ee535fa4fe0fba99fd33f18793e6e79784f71f354cfe99f8a02a6ab089432d80c109be48d4154935523ea0cdc7fa4f81977e2e345fa884d17a90a3e7c0828f259332ac913428f844a3e04652828f0d961b349c2801710723d5a7c0c28f26761b347c04657a79e0892147c22501820aa414792c927d90a3e2ba84e30aea196c91293b50cae48d49aa91f5066e0a3a9aac33505260fca147c08727c610ea112c2250ba612d41478662a6a32f445fd8c49183a30dc60684f70d5e0c949545345a3fe2ee2667d31f199d4d0e36286c9002d4ce631893e0a64b0cbc44051ff97f630345cf8c41186e1ba45c151d5a8be30ca86ac32f082e0e9c25c4ccf93ce3c34393934295772aec7fd8bb495773fec8648b9a89730fac174849a86132fdc5cd8c19176a302455d8b7e860f49fc1838072851f232c14790d50f42089425a84b90042174c00d80c1199e0c228cec30f093d333e8b68897097212d42e9801d09b6333a8b6c8832339333e3d387a122da333c441942f0d9a5092667c7a70f42131c3bf8ccf17a6314462b8c4317424d445dd516da5420e9c8ea91ff043e4d52667c79b0f4e1e8435284c70efe45b431b863126ea333a8cec6cb0d9a23a441c8016a2db1e849f8430989d601bc8b6428f919643543cd87a70f42089425c84b50ba60304263877f078219a44b68021263e4ce498e828f0612226c44a888106360cbc1ef932b268a289468b8949206a44249b786351ade1272184c22521aa174c25a896d26720c2444bd3cd233a315a184d0d50f420a3c11284b50ba625b499c879b0d4a12cc00d877f112e303c62b8bfd1886312c7648309183d225e86a87a70f42089400e828f09d601c410f8fdf0ba612d44b6879b0966006c263877f06120f04352937926550c2644389a70c550a3e11290d50ba612d44b693390cd2055425c80210f361e9c3d084c70efe136c039828f0c6e18c499286db04760c549e6428f844a12d42e9866902aa136c03984b921aa25b499c80210f361e9c3d084b300360304263877f0bee0a3c44b93cd06114ce63658a5f002d0c2662b932524964dba147c88727c22204184828f07be4f7c169489780e649fc18a8e9d112e126a998cbf3180a30549bd8c3aa1ab089425a85d321aa198a990c17d20494c467418b728b27164c5e45269893e0c3c00b50d591964352913d1dd18aa2f9447e8c34a3bb477447d88f917b9477661c890517d147665d48203171d435611284b50ba625b499d8f818d96005c9ed938527d128a65328daf27e9198688783ea860f0a3c183461b9dda2dba273c5b31cb10a661c3838b171508ee2c8859f10c100862e9896d0042501c00b42258c3608ec11286630ad24f92112c2a90476232c30d80c1098e3e048638e3f12da089436586c70cc2297c00a42258552186c11d84c701ba232c7c090c71c7e3b9419a93270cd205544b683c10182) (ReplayFast.packedGroup 6 0x239c47694d510f24dcc8a2950f0afa19b4346953f140a28cc6f0822729462edc20188c714f6279c4b38727298216f4a84553f9ba2367c68788c703ea100c6428bb6aa7b16cc32fc4d50cbd3e4e3318f930cd554ee082838906e5533e06b94cea407041c0679202aa73118c2329144a1b3436460d5537902608443a2553597322e6c37c8b8f17222e6c5c385b3296554ce5e38bc117462ef42bf8b6caa6316642a4552f988a2f8c4268b9aaa5b01bc2a4552b983233345bf4edb803a1c2476d552997621bc45d95527888a1882a92c54315b5548e17d846520b61b7400b80152572004c4578a7114420c942d986f1129154860d181ad02714f4e1d193d280cf0c940334ca78a7a329aa8fc46308ca352aa72cbd1181a539460e551d811e0234235551b981a30747318bb8aa33329434982c926cd520e41c846311d950d627b936f909a33647d150578baa520a816c70726dd0a6e383882b0fea40b482b87d9053650d48de93e905414886734854924414f760cf817527b90ef61fa9511093e0ef424d5517843648d499a55158ad619aaa89cbc1060e4102988cc07060e4c42a88d1510806416aa23c8af288d543e71e8853035247e2a86c70726b61f64a85c9090e8933a66748ca49a0704bc09884a098ef150ca838d0318ed195e3fb8656aa0752ac60585b32a064f145198c4d2a0322e4a80536585e648e432c906c9b9f4b24221937929561dfc9e294e90cda32946b28bb7267a311c3788c1b181616cc5e78325189a22e44948a33140a26a45ae8b1d15aa4d941e18dcea78b20ac3fb865711cd1dbe19284030edd4dce9e29372aa1316fc3588cd4aa0f38549b75505835244eaa81c77f11da205c4ee8bf8a983306c5ae8ad50efe2fe427b8f2f09963784a608610a96722e4a595501864a24a2a7fc46325b12c1e5328c7d14d6335c533838b04620c9458354fd902e23b2a7dc39515fd528e18b85c707464cd491a8429042a528c6e48361025a0132a7ccb5529362cf2a79c015002e28824efc7e713bd45b6a798bf28cb7196c8b654f780361522107c85315e60d741079234a9eb1d741b58948a3ab475462754f3987630142738c14a9e32f2c5e18bbf262639629dacca5101e4ed2a77c81710721b7400a8013002e4ae452b82a9144153b6046808f106e11ac47654eb803600742618eda9cd34f7400b8e68a9d353a443b8a36a9d3239c42588caa6f31734363888b29ae4f84475883926f236aa72fcbc9179a2efc5e087e31cbd539e5cb8bdf109a2f229bcc6c7035a06a49bc866aa9cb16cc1928948a8e751cc5cb537991164de2a71c5c72592535c70c85f70c7e1ea40e394e1875e1282a6ec69129b9537e2339011010d53762e38665029e536e9b9913b8b8e19948fc85faa0af415c36585aea05b01bc038902ca0af20ac47388ed10ea415c9b7913aa76b3294349831326cd195e32b93b480431c4c2a280208caf01b441588750cae43429d1c06d2745536643c835aa7db118c9f654d78d8e3d82816d44b205a01caa6ac4650d9a23b2572c5d315c9534e234932f002e004c538502d90ea14f481654d187ea10741a0831f17a5533e0678b5aa99b4fdc42954cb8de2343c5ad8726a99321c478f54c782ba022282fc8b520bd443649688d0942f443491a468b80be285c34554c58702354aa61c17d02fe0d6a8a9c86122a61f6aa60c81b19bd52fe655933a9cab234c25181c71bd1216643c88590cca245c72a54bd871a2e129d8cc0f183e44249d852eda1664bb4644548f8ff2523aa5dcdd11cbd5246a4892c314ba0a7479154b9866a0fc2869c1b121a552de18e88b10de2080c1be8ebf217628caa5ac2f307d952ce18f89489f3704147cd54b1859e48a2a57ca3b295b1db41ba54ab8d1e384c83688cb1bd23abc0bc92f910a552a68b08852a94f203c21788d29cab395431751e1802e478281fce15105e40faa52d27f08ba127a85dcdd11a6e42ec49447519baa03543a88a66a9470e8c10a82769c533c0471454a1884a0a5c9f3887d07e1527e5e1831f175552765e3831f175d526e04d8095168a13dc291549989ee40c275cc5e70bbe035c75c42d38ff60b4aa4bc5771029525620f8215065e0d62a48c71526de524400a499783ea265a95ec01d0e264af2a49c4d517ad5246417829aa91f14f4507539b94e21a045304f3d866e4e6c79e8012a91b1c4c2a2936f2466089280dd01b00e5522e0aa866a85a7107c1898297042a0b4aa44d145290f056c8fa93f2a90b17340ae83372736047c1f986c9053a004a808c715066a4042a41c3372735520641184fb0ead4a6e91a929aa8ff4e8c039547d8026433aa3dd10f065e0fb41f5815528ed478e45a91e295cb1c4c5725479845e20949405477852e01caa3ac03b00721d72a39c84d17bd51c6160899ca8df135c3f68726a8db1074469546b84063adaa34c9e5172d519e5368ef0a8cb2f2c40c8bcca8c7290c54451b1a36244d2a2fc0eb06c131862e38c609a0705ec335436d89ee0db4681544587022ea29d1c5c701e24e8a4a3c94713ea5112a24cee9198d511e201831f079947de37e91f6a2ff08bc8bf54458a42148c2ac85aa81bb1ce406e54418fd244d2a12c419058a0faa9f9d2351c7938fe2a48e3ea7df0c745d3941b170d4fb641c830f05f94f863658ce4a7bf2fec27b8c1c8a7f005c1f2853f0cd5)) (q (ReplayFast.packedGroup 6 0x21669a98c428aa33194a9f877f008e1e843d38c6523aa3e842e6931f09aa216426a85ff26ea15445e68b9b21e6402602284530712484a2a8c4d5110e1f8c40c88011d1e2894516803b09da13d42788d1719ee162c313890b19f21efc47a863503b22e545628bc70aa22de242cc5cd008e1e8463293750f4e1dfc5e99007201230e45168cd10d02357c53e85e7118e031c1fa840317760e9c7f3835b00da376442c51d59f424754a9fcbfd11ea2fc28ead31f23aa310c60a9419262a39c28eac4d52a7e551c60c8c3323aa1abc65b55478fc620649cb954391ea304aa9fd1fd1ab64022a8bc8f5181d51961fb8f0a9d8b1f8c4008eb5144a206468b8f388b57019c7624551a19a4bb42a889f10b55471e00d81129d8b2fb460e8c1917fe3054a8b84d52a862002033d31f26ea019ca1e9465238e3ba44ee8a3319ae374476295450b661354a9f8944aa8b114c5e05543944a345c51855418c4e54f648b8f9280cf17fc98f9375287a51948e389dd2a7a28cc5e880671819471e5c68bf717d62efc2d991c71d7d54f64ee8a331476335c3b68a8911ba54f42d98eb1125254fe1928bc8aa7b2f04183832506ee180e3018944a8cb39a4a6d9465103216cc27b91f31735545e60f88191831543e4bd8bbaa9b72fdc40c8bfca8334c6c6214e69981220646074c65808e1e9c3d0877f1106326c9bc93e111ce205c41c884b018231942e3950f0d1a1a447348465035219ac293950329b62f0c60e94191461540e6188b671891536e98f94db29bb2f445fd8b9f286a2f9aa6dd31f29b628cca0c8a3f179a33e45e454dba85a2774a1cc90317a950665198a3b147e1db4a978cf928e53196023888311ce20e464d93e126f21e9c3d0877f2a06205ca1c941918c950e6a6e931f26ea536c4388325179a2f045e88bbf179250e43f1834caa071194a8f94dd2572005400980172736295c5108a5b14e21f8c74354dda63e4dd45e58c452a2e3122632c81717da30745ff8c151462319426a82dd1465536ea6285b329464c4aa62c94510e6335c3b689dd1f01528e5eb8beb286a2e3a023d2c9008e4f14a5140b1864a1bc42d9894510e6479c66b84d7099e1d5c3ac8ecd09f608dc66f80b118d9530643a88e6a947011c96493b59056239c9338c7790ea31dc9b9c8ed27b6520ca6a951f24430054009801714c223fc8a24e019c023b820b8cbc7120a2ef2023d2c9008e05c43d480dd1ac642944038dcf119653b434a8ca50b5e0b2416688610e8a20e443a887b0e1248844754edd8b8e1a3c51b4dcf90221a4c4654171808e4b249bc87a3263e05c45e78c47183630fca818cab1b9d05c60238cab02e230c41dec90517c105c6964804726f232ac95a92c9008e1e8c98f877f29d253b465293b51aca205c62e889314d6335ca1689dd120a2f52023d2c9008e05c49bc93750efe335472f83bd0d15397e60e88ff18250ef61de88ff1cbd0ef65ca83bd1865397e6278b9f077b1be41c58b07112505c60b887a3263e4b249bc80470d1633541de8c4f1a1b23fc6194cd597a2246647f8bc68d1730c447f8c48877b1e8c9ed831729064dd43bf83bd188230745fd832509ee31c448c8945129224a466b8a65140a1a2a638c817106e27746a5951f19ae29ac4498379071a12840e28b82923330742de8bfb09ee2d845908ad90f4631043bf88e711da535443c84432a3e4dcc89d857d0d1a48d448c875d1476335c3b68a6b1dba393c1bc8bb91a1a500a48ccc1d0b7e16f45fd84f716c22b6461b822719be3354a5186b11772184467094c4877b1e8c125877f11fe30bc5628b0d169a304c5f887e3064a0ef42de85bf18e2205c4ee8a3319ae374451f8a6b1a1e1efc727828505122462638cc1317e213dc5a68b0d158a1e8c61794830b8e1dfc47388ed29ba535443c844326e6536c336868d1cd215f472f875d146628ec6e88d9f0eda343c4638edd03ea0fd46384e5f98262d34562822719be528c5d783811ea653120b8c0470f464c7c964937926ea1dfca60817117862f2c5e893131cbe2efc5e48a2509ee345c6d789491bc20dac6b454c18f464c7c9bc877f181231146278c1917ee30f42d984f709aa3a7c5028a3314ce1a2e6b48de106ce224a0b8c7a3263e4b249bc93750efe190ca608c41183a312456c8b61181a53945fd84d50b660c9451289f70a3a1cac2ef85e323ce3ab415d86e702e21a2aa60c0470f464c7c964937926ea1dfc47f8c2f18262fc4a608c02aa2f30ec6038c1717ea53063f1953c877b13dc3f1806b23ce281451984cb1ad20f0c66f8de0808f4dd46238c4d0df2011ca6087a90b8e2e7496493791836314c6238bcf0efe03745fc84f72a7e205c4288839106e212c4ee914514664f6c69b8465064a23ac43a874503ea545c5db83bd06fa0cfaa9fcbcf11ce23b443a84432a1e08c47d192351476202c3b687452082086ca84c37d176d53060238b9d25924de460d8c470df2302c2d992c926f2306c6238bcf17f213dc8f9c325125744ac7d14047a5924de460d8c470df2314c5e78b5d163a2b543bf824b0f462fe461f84f70fc630d49ed9483064a530440b883705524e5c8a28a331472132c0c58dd1147e24a42c589711a1e1efc2df81d3050e244464489411256455c8f98046a9832f3c1929483186a1dfc37c8c1b17f21e8c61f87e32a7a302c27b8b5d15aa) (ReplayFast.packedGroup 6 0x15ac417866b1f264f74792cf250265329e0e38187030a127425181331a820c3c9c043d181f20e9c1e888a6933b10ac0c294d887a303e469e888710f221dc43a83a71bb219b4321804f0c764bc403787f90ad6329ca839091280e1f743358f93102e00649ee8283133a04f446f813307ea031c8ea8c5b1bda0f447048bf31c3f1e2c5cb4ded986e30bc5e391e517e21bc46f643d187a2387c5e18453183d387e2d98ee113ee345c6d7954b11ea54f462143d19c3e16cc77089f7090236bcaa58ff311ea0f445e9554ba6524fd262dcfa1181903e62a88c5b008f011c3d380f8a9d337f429253c397662ea45d88bab1d0e2e9a77ecbdf17b22f5c5c58b6f040616cc1be8d588dcf346403240c38186557a07cd54b0aa2011c3738cef19360bec441825d278a32ac02794e90d261a542358e6b034606a4aaf80f91dfa226c9e14efd9dfa2282aafc01b0baa54c433546e7808e1e843734c65a14a373c65046e7808e1e9c02386e7110e552c7428551122e319465586950c6a55546f488cd07ea557c6038c4b2aba30c2aafd5551d0a1bc4aa7955f2aba55865dd8bfd17421ba45c2555f972a2fc45d78bdd07063c2aaaec8fd17aa2e2c5d286e916dd1b9e02387a70aa21b9c6558c4b2ab730c447e8be0aab346cc2ef5557a93a0c7c47e8ba48dcf1544655954b0efe5554aab9559119e28dc46583f50b621f8463d86e717a648ae5e3897b91fa2ef2373d3772a9e4e5c26a897b24561b9c61c5397971a2e9c5298bd492f71bc426a942d272e479c18f897aaab332acaaa866d0d2a31ec6f48f4caaaf55543fb906d119a19b41fa8c7aaaab310c6decbdf11fa30ba63dc6f12a9e554c63d9313177e4e746de555397762ff45d091091c4931ee63d955197e223f45ea4c7b8de21354a168a3d196e13dc4fb88d718f5553e607954d980623f45eb554b8aa255266b28ca52519551e5188cd92775277689589dcaa83143c2d0553d85522ff2a8dc6b10c2153ce6cf88c6a95f13548f34917910e17343328663122e4ea2a56c2f70491197648b865ca8b7546c5c14d1b8406035468d5455981e307c2b28b84a7630e9c7d2538f98662fc437c8dec9a2708c4a1b47579a261d5a8cac1170189332e6658f70a27f13545fe4f2b858e0b241af4eab802653ca74ecc4b0c0723d461845518c0631242a88047186236fc490c8f51895180e2a880471b7e1e9c02787a10efe180c5d08bfd17a6315c62186f11242171c74e8c1f09ee3aac5dd831f04063cac31b8f3906fa39d2795cc431742080c5e98403063e13dc5c2938f008a0e4c4d08a93130a37f466b87e104ce148c79582a89d57307c5d089371e720c941188b8514760e2408285d69243011c3d085511b7e180c6218bfd181e1bc462b8bd30f4e2e844908bbb063e100c57bc37d1e15248602385511b7e225c02385511b7e180c6078c5718721a045fe87a1188613543788ff317a61e9c49083252761180e2a880471b7e1e9c3d0877f26ba180c5e88ad916422d845fd8c41173e1bc457b85c71d3a30dc9948c1d09ee225c89f8bb90eca0c7c74685bd0b7e3aac5c18637295d3aae27b8045072646545128981133627844918263212639cc291855d1d5544fe5cf8bd128b63ba4a2a8b8295ef011c3d0860318821bc460680470f4231045fd8bd10aa236fc9ae87a70efe225c57b8bb9227e0c7c2d991ff183a18d44438c64a27f2ee43b2831f227d2bde02387a10aa236fc9ae87a712424d42301c551008e36fc3018896926f03bc1d6863715ed180e02387a126a6011c2a886031d3a36fc3d3877f11ea2e545f88bc7182613dca569319269237841be8937146552b65ca877f28b64d245bc8de108a652b2a57c37d1f4639d673a8a329a3f3e8c68f9030a95b04141c494aea8b7171c82e80ef0c6e492ca2d9234a86f3a2c0828389295a2832a16cb9117b22eac1c7831f1e154bbe47b8bd6a57b25c44b751f3874e4a844cb513f929228946884f0f89aa40224cbc4d51bd60c6c4a48a2513ee34444cb85e29bd713541ad8359018e07d46f54ec583c20102301c0470f4215446df87a70c061bc49e488f5172a2fc46018bc71d62304c443892118ca4c64a4e863508063c2c1c98b789bdb2e546098c0309ee16cc8f94c658b9a550431449218b9a221c1d386d71242245c335866302f6376470a821f257a424402180b525d524862e688870dae37b432e93a915ca3e4c332940d0a7a376435181871fcd180e02387a126a5154663291d50aa2319402387a1263e4dd43bf860317a2315c627938912424ca4787492198ae221c3188dc3252a228407e84ed06f2248451d876d20ed180e2a88c65008e1e8498f93750f4e1dfc42c860317fa2f4c628900718723a7460f84f716ca2c9456e8ba11e723b141928a3319ae134c26589451ba2367c2df8ad30d0e4bba74ec5c71b8654f494a46039d6a20643bf80470f421e9c632855110b24c7c2e38e9d26ea50dc47a8b95182650b451d8cd70eda2a2489f8453064a3cb430188dc9d3b370c94a84ed1d3a3ad647a8c329d3b18c444387e310323ad42638b270bf202cc47a8e9d11ee2f722a8cc650aa247566188c4b21e723d4624455198ca225c63280470f424c7c3d3877f0aa22f4462b8c0d17f64e2487993291ce23072879cc0d17f6310426a8b9f18ae40246db8b828aa3011c3d08c650aa2))) (q (q (ReplayFast.packedGroup 6 0x4e6a09ad319286e23d45bc8bf118662e548bb86f910321e2c09a543798722c945b28b8517fa31445d08fc901aa1be4118878b008a268403f8f8d130a37f466b81ff0202099423b92fb2171508e07b88971d9f221c7b08c9b27c220e47674d4d9a9a03da9c7c84d173d48b64268b949e8f323c13f4f2d9782301c5ff8c0f16e655145f58b8f060e041427b8f2d286e26b443694229da316fc768499d842648b207bc0f9016203dc7a383a71f3234f4a6c8875133a249c35185750e7d446e88d8b68997703541bf8cba9e8f3d1c07b80b101f24e3c62b935d219e312462786f926a14e3e4418c9b27c2547a7a3ce8501ee02c407c8f47219e3a7407c80f71d0a3d1c9c7939baa7a2f1a9c7c0f901ee3a147a3938f182623d460f538f81f202c407b8e851e8e3fcc7d085b3273655c41d9889f10ea21dcaba831711ea4e3aabacca70cc619949de8e050e7e425449388631f8655ce17d8848aae323d498c8c3316f2114c035951193523f2a9cdcc391776314434084030df255644a484c713ee29d473088c7170a1f841d9873f10ea227a7a3c8831936520c44f93e108ca0de41d99511002e3d1c95c8015002644cc9cd856514e155be23e8b9ea19f433c8b1556b84320eac916955f850209f41868248aa4707d403251638e0e1fd439f8741277a458aa8bc3b5114d4f46405873ea25717741c28b6a81ef225c05880f7225633bc41c883703e6352a895c89701ee2f9c62480b101f2220c5e88bb907ee36fc6779375189e20e441b8c9b113e1be46a594e506f206a44cd8a811d8e07d443d85d3131d03de07b911796ce30c2888c7070fea1cfc3a093bd0436084c84840f781ee225a867c7070fea1cfc3a093bd042e083484840f781f203dc7c9c883013e33aa07bc0f704232f1c4818bbc81ef02c407b93d1115e3a1444180f91b7e33bc41c88371936227c23583b503523b1c43d85b10baa174c84a8085131e084418c88650fc22024260866d118e29ec78989670df254ba79dc213131d3b6ea0389090fb929fe0fa9110887306040d94247888a2dba07bcc9b110602c407c889f19de20dc41c8dbf08d6068c0d48eb101ee07ce64d888301f2227c6778837107236fc2418247087221ec43f85d50ba602141098c97222e07ca21cc1a9258a1994335856b0a921c24440834b0e8503de9ba843927a20edc763887b0baa174c07b8085041a325c3a0874303121f84263866d118e29fc6af85b10bbd3b1e332866b0ad61524aaf8eda9d63300c4818bd69a330c9428ec5b30de21472689c325070a3b1a55bc393156d29f627b8d128a3b44ac28e45dd86f60dfc5b741359a322792058c135110603e46778c9b27c220e444f83791d9e02c41d383b12a3e11947a395230026005c82d80151336433c57f8a20816304d464d888327c233bc41c80f91d9e36fc98f937501622f446248c0d188230742d98325128a335c28e8bfa816304d464d888327c233bc41c80f91d9e227c1bc8443102e36fc98f93750bba0eac235818b0162300c5e38c3117ba304c5ca85b30eb70c94902884c81632d9c98f93750eb6240c5de8bdf17ae2ac459c8af917c62f645c586810fc61e14463840501611d6e53d8a751e263c34a0a95130b6625241928b8913ca1e145e445dd826a326c44193e119de20e407c8ecf113e0de46df931f26ea29f46178c03178e30c45ee8c33293a304c5d793d10fc616cc5298949172a27dc53a899b076a1d6c46385dd068129f609a8c9b11064f8467788391d9e205c6df931f26ea29f47584ecf910617346d581a9035a19743354eb1a6ea240c5eb868119f129f653d8e8508d629f44b381a90a4e16c43354cf9977a2f7c5f193d11d9d29f653d8a7d12ce290c75885b3182a33e460c4eb1980a33e46044135826a225a6c5c2cd00e504d609a94d91d620de41d883b323aa3cec61b8c2f178e30e45d78b9526922bfc2298d8b20813cee74295169d6335347c98c37185e300c6188c391d62304a28ec5b30de2251466884d50f060aa428e8727102e3cea758ceb117e13e4e6a68f9323a9353607c8d4c9f2704d4a6c8f932ad655ba7c9cf932adf310462b86f126ba4d427c9ce851fe63e4c47a8c43221255b6ab38bfcaad71a047c954d981f234f41d38877110e229c33286630c765364950853d0ada159c29a885b10ca0bbc42440f5816a05dc07a54d9a9b204bc8fc81a9093955a63c28eb699a70c6c4388cd306b5346e6218ba1170a1bc43c28d1a826b04d444b55678de2528e26a955887a32f046028bff0de2528a09ac3d1026a0de41d383b107663a148ea95172acb30bc6018c39175e2e5461995638f0a52da09ac0f9026a0c5c653c5ab2aca1a8a2d5c579194d04d607c889f110e0f4498f9375026a3a148ea85ab1c12310c98a9330826b03e444f887910ee0f444ce86a30af215ac2b8866b10b621941778849011a47e40af801902690f4607c83d1062e0ec4ab19565830e060425155639c2a1a8c653c57110c90f4607c83d11d0a475465388871b6e227c1bc93452a2e30bc6018bc7175e2e545f886f108063c2aa8bd3451f26545ca9ec8f517a5545e47a93812632310c5d0912917f94e0620193189f27545c6064ca787a203e40278ca7076618ec44e8f9325e34c645dc4f939d0a47fc23c8e9d11ea37b2653cdd9114e227c31d887510ee329c3519507261a) (ReplayFast.packedGroup 6 0x32ec60c8c7d0902272c8898869223e0f342428235050a43e4181452389821b343658883063e1a9419d85b30a46188441c92d908864d942ee8cba8a47130418f83f70a461e9c55d90a28a4716cc441831f0676227c1db8883113e0de426085231976110c96c95269e43220c5f38ad916c230745908d4b107223a4221837b1b4a4dd479095878e0e56163fa935aaa332f6460a942d97da0fdca164abb9c12294c33686930d2a329465b85af1bd22e344668aeb059226844308cd729dd294e704833b119641b452987e1144a4e5c26a8aba9e4330746a58c4117f616cc41c84f709aa1e0c27388e91d1a281417682f326ea37447909152a14745b45bd8a051a6e3922529c33b119641b43f08a532a69148e83687f710563294189885c814308445eb8c0d09823014aa788830d961b340508a7917d62e3c7048aeb247626843f08cd711962334a779518814313046028bff17ae0cec5b9863b17d633ac27b87830f4e2e3c8ec8aeb247601144d087e1130a37f466b80a10a4653bc17f90a289831e8426054cba25a532aac0c01b003a0ce2108d5810421560e4818bc6ab0322bc18f86a51d6255e42d98929140a139cabfd43917e155f65bc890316dd55ee2de84f91d1955e6609957792062f62a50c317287b013414053ef9486251273ec0b1188e4fbc73e8cab0de230fc37c8c4d205a4cec4159372a7df02c46058bcf008e39f460d90fb27dd4fc606b86830bc14fbe61a831f0b66314c99d88af08061a04a4189492ab227dc53a899b098e398c4638b810fc24fbc68e81f50e4a1d1c61f53ef86f20df45ce83171f9e4514a9c81c509414f1e06b85e09cfb02c461a8be5120602c419d8c5301622f3c9138be5186a302c9e28e7ca6bb4ddca1e472f8f0a1cba80cc5c727dd33e680c8cf886db1e1c1b64ec98f063b22464c8c91ea143de21590f6900b2014a5042a98f060aa297bc713278d194e2da8652a53f485494f4d979116365a80fd2f7203d4c3e41d94d70e1a2aac595888b11ce1b442a582f30fbe4d6c2b6840f1ede1df2909c3710212041c98742b78f0a0ada025c391009514661bf851895a71e0c909472f8e5e2b4a846c8b721194d469ae9350a7df4fc42fa4b078f122c1a14dd02d05353cf60ae8f3ca34321bc9f7407f872601fa2d2c7850b4942e604c90b88973117425c476b865e1daa302c7110c09232646491a0a3b701c48ed51478462451a87bc06d21ed14a63c585289f630cbc7d850d588ba4352a3cc78528f1269e03889a68cc301c433054578be6515a9d4c88727514f1e43d93c6a5f71be497d4653915a194a845d01f211540fe036903ea9bf210ca6f428f90f60a3aab8c80f2379498618f92609ae722bc6b9529f85a24a7a89cc889227155963c08892a16b171c85a4b4f87822d3a895c475225554de3859536a67b0cec99e53698b364da2956c33125593db60478f6ca37722248dd4a978e0a2a5aa18c3df28614d7646a935ca0ff12d483f521585a24852ab0c0d70d063b82a6cc0d70d06441a0c6c18d029553160b88bce87871be43c0904f24be0f0c737893d046f207411b934c9cfb02c45db8c47189a1be445c831f183616cc4b389b9125226a4a59899b13ee0fdc5ae8b1d15aa4cf42058445202a447c73e8da5020e0f3411b82350d5a1b7c14284cca8ab300c4828bd6a05b1fd4816542381520a329cdceb11819480e5ff8bd71a262dca852c4d51f01030eab08c42816302c407c80c3146f3bf483644c1a14a201ca2488cb0e12329416682c9197e430443240c3816203e40618efd1956232c51b88cf1bd2203443b85d302f2227c33384c1076a54c4047858d257d3bf63498695194a37a44668ee785920f42763d5651861030e0588cab2a9203e406188870b9a227c51b83b70d261a5465283131bd20f464328fcf0b5d030e05895491d0a030c65580f91d8e2d3c1e8944910ea3b9a1e8ccab2a92224477e866d0d2a32946f488cd07ea0b2416683d110ba3f3c42482f904f20de4aa78d4d197651542d990af97b223f46094efd946e21dc773c63b11393b1e5e38bc326262ef45e990af16d90f466a68efd06f60f4422994549a9b2ebc5d288fd17750f46aa78efd06f6515465d88fd0b66304a061c0b1195655249e2825d01f2220c44f837919de326c17d8443102e22f44488e8508d606a4061887b0b6251241e8939b19774c7c7638d4d19762f647738b6e9a9b2eac5b58bb51a9a333265dd31f00460fdca118cbb24062df2a11c3f718322dd4a59899b1c91480e65d920316f22ca45748b7f16f622e4a598da513ee266c36f90d715022d6c51e4ec797fe2ea45b98ec718110f461bc83b507a2508c59a8bcb15ea2f245d18b89056a13545df54499b9e201c6c654239d0a0f44a118be117be2f645f18bd511721472a11d31f1d0a51245d98bab176a22e4a115449a63e3a141fb9437117252cc439899b0eda4eeca119452a86f30f45fb8f0b1735508ea6288731c121db44268b9687a30f44603539b97822f1c5e18bbd174604845b64ee797c63b1e7e58d4d917248124afc95f02952c4e7738bfe81874f849e28a370cd63b1c3498695018615246f4801d09862c4a07bccd90ebd02c66a69423016203dc76783b307620e9c23a837901f204d68ea8e85219e04d462b8b9f189e2fec3c5944919b23afa09ad1d51d0a4c647d081350806)) (q (ReplayFast.packedGroup 6 0x11c3a1873f0432086c4048b9d25424e54118835b17020de474141bf8b660c9449481be9e53311c87d8325187e1bc460585b3186a314c45786812ab213545fc4eb59d6a4f847be953925b13ad647593e12a7139f603380a1176e39f4aa48c529d4b06f41c28d131d4a2b2a73ec06727ad37b6383916a80cf02840588e7d00ce5624ac68e7d01423ca403395890de21be46f68c411e42313a6f6c0a11cfa019c7948ded0df21bc442c87a122223ad27f6c1051fd93c863d091109bdb1be4378944d01613466a8688e880cf02c40338c3117665524624958b1241019e79490052a92019c5e98bc711ea2f42033d0052a923c84aa4900526a2346405890050db6167c2c893a70d4a019c3d080631fa2216c43c831510124e54a1a4067a74e22bc2d990052a9202c435280670f4e37b41928e8d09ee381e47a8bfc80cf4e9c68c80b1200a1b6caa486a51a7a3e5c43a943521ee37b4a8380671c0e566e47a8c42a86b16cca1a4d19a74e4014aa483a7016206c40d2849d094210ac95084292b363c8468c9351a6a2315aacdc7a100c6249c43a873f277a15d4a1d4d19862e02c47fc8d190efe214442a80670a7a4c343ed8715054134664578ded11ea310c68c8bfca86b22bcacd88f52869566e7c98b84a86b3e4c5bc53a7a00a552462d50a394663e8a802c0b10d9a1b2c3528cab200a428c63d8d4b2572294c45785b324db0c949364f29816232ac5dc93190d961b3463d91509cfb0284a1a80a11e5239f405093a72b36567eaa48896ab37225c2609528a74f1be405886a50d961b349d3959b149b1be437791572b3e306452692b8a2af1bc48ab8c40ab3f220c37787a1154a567c5f18a4d0c41567e43686ef2b3e29349b28b7eab3f4d94899559b8dde54a45da8a4d22a139f60508e7d286b2ecc5f08c312a92240c6244e7d814239f4794cba3178e2ef4aa4890317a139f60508f291cf950165bd93659d3633846894f299e52225caa48d4c9f270c9495e8e9a9e5302c435288830d961b347c9954915522cc45788bab174a3ca48a892d91072110c9b28e85176a22e477f8da516d60e0c53c8b869f2702c444186a5280a120cacd888309063e4c3d08bdf182a2e5ca1a8bf2ab3b1f8442e559ba9ba55e4764957ea9bb537460e5405975e2e944818bb89cfb02845d48eb12a9230320dfca0509ce2fe2050c0a1188e39f40df86f10df23134a0285a3187e1b3414d54058142311c0df86f9189a1bc461f86ef1cfa489c7be93db0ffa5014652906c837f028461a8bcf181639f4acd81bf0b47315487d9336837f43ec7be82d508ea0c7c60d85b3188e2c743528c53080622bc34090d912de3a3450f8a7b1abe25c427d88c727e2398c86d87e127d204242d181bf0dd9566e0508c0b186a306c5e78be51cfa311c913890318a63df45f2831f163a2d7456a86a510724cf42228da51172313432b9599a6ca4b62acbcc430ffa3142acac8f717bd564e3d39516ab1f563c44e4ccf999e2a1aac8c10516e1563e23c88a6a19f23dc5ea50af97be39245bd40a19cfa02848678c312b1e56245f093a7215d563e86795032b1b4754ac5c6cb0d9a31ec36e553f8766227a867d53f2b161bc437c8cab067656343d090cf189e3ad675a8c509f2f0ec418b8fd10db606c47cb558d90b23102ac5d53f0de2225c2609554aa7f1be4378944d2a7d56266b18ffd263d561660c8d5d2571513636686cb18f65132a9fc6cd0d964e9c44186f90de2513441c92d905da54fc62094d9185d54fe3d0951990c6147e28f885ca9b31bc44818bdea89b004c00b801514b60a6c51053a791061bbc260931f105641b43fb93a711d1455e5ef8903185d444e31090f3a3c2240c6a54a4d9106561496c40a19cfa02846188a4d2226312c65590f2a2271b2c36686dd18f629366188be1149a42be47e8c4a949b305c36686cb0dba2f2c5f083f7063e30c44818c491106301c96c844302420dec5be84c114f230ec5cc8f0b17e9028673e8a4d014135762318d5c949b32ac3528a4d17a24c4c8518ff329e241a450250a38d961b3463d905a949b32ac352831f214642bc790831f2226315c5268bfaa22716cc18f88af1d1a13dca9f50afa14632ac35286cb0d9a31ec95c8d4b0b6622bc74684f714a5428e6558c0d1f42401636586cd18f60842790cc1f182632ee47a8c1c98f7220ca7f42118026005c1084abba89a2baa529c013002e005452b4a3791723692128c3b51a51084600a8a70814339f410880a117862f445e08bc7177a13041288bc711fa2f4a128cbc911061b2c366905b25b2110c0908b6d14f22efc26a9004814339f4352831f0142094444b89cb146e2f545f48a4d89ee22d49544a378b66130418f8a4d0f4e28dc9bb8e8d09ee2ff447e8bf0949b0fdc19d955514a638243368c7a939742bc60f452396f20c0e47e8b8484a339f4050831f04221a9419d88830d961b3479084c1060629e4a8c86cd0d96220c18f86a50b6609443108bd510724b6427b93651d1a22e45f142518b66130446a831f07ee2aec6178ac916a245b45f98b97140a282427b878b071e353c69b89291bfa335c750855b0eba53644ec833f117239bc1178251149a455c41343039cfa1a94108831f01421b2c3668f210982220c19d8523157a2c146098bd925722dd41fb82d510724b641c881bd1c92110c9b2899b1a6e) (q (ReplayFast.packedGroup 6 0x47e08688870b9a047c816903e823f173408f503f821a40fc29e87f9236652340214295852a043281fc10d0b9a40fc48b548f995613029c7c10d110e3f64260522d821a173444380611bb2415c8b281130cba18bc335804302aa12fc25986a30af21cfa8b2c08d0116056c0428225054615ac9af411fa90a057422f845d023e36aa81fc6a302aa19ac32e8545007d3bf646482da9c6b2f1c9168bdc9b072f449c78be68983567c260465998923104378916489830434a3c80b10d8a221c74288970982196498f8d830d2a3bf46f4877f0f4e2334aaa8ec71c6a0fd431a88a106f2553c6a69437207e2e847858bfca07f23f45f094b71715360e2e688cf119626946f481790cd2152400d801d09860ce46c14659821a51e405886c90d8a41b46528659207e520631091e111fa4b0a71ad54f1a9a52045e98e35187152066a6954f2aaa52045e38c3117ba2de45ca8bf1293a0fdc1cc9128a903557447e9557177901863858060a8f752d41f850ff8e2615149a1882f21fd51e66748896a7ab219442d82ef063112fe26184bf236537366188b950f1637329d3cbd516de2e2c5ef8ba525330c743745253981a2e0c9a28bb918822e7c5fd8871156d48ce6068c4117f6135499551f38fc62ed28d9c5cd275219aa8b2c7831a2140b619a9164a01f088caaf4295910e173438394d30fea4ef491982950cd619a49a18e2ca00b249c39f4f97875a39127bfcbc718062f745bc8baf07ee3922740c3b51c8939f63d2956a9c6b0c7c0614e078cd63a043324d53a6861c5a65dc37b07062e1a653c37b1aa5316e06a8f8c95cf1a546528003042e1d02553c2d1088111664438ae6821b2244023810d274e04346098e7d183e32ac65d4209a3663982086ce7d1122011c0868459065e3f7c20b820908c23cf4a3883ea841339f465591d51cfa32ac62d8e7d195604346538c2f187230dc37882091c6a30ca104c10d185e22440238c8b0b6639f422c8fdf154e082410f8e0917e201c48f94ca78b66116473e83a71122011c1978417021a32ac7bf959b194e381a7bfcc4117f6329e37887831bd5116673e8cab021a22440238459110611849298c7b27c223aca2686dd1a961a9475591e10d0232dc52944599cfa32ac8ea84591cfa32ac0868891008e0f0462d8ca7185e30e46198c371c6b20643f18e9717e1329e2d98e350d02566c47a9007069a2ff222cce7d1956475473e8cab18b6043473e8cab08ea224402385b3200a2ebc6458b0d185e30e461b86f1063a24a44a48983135228cc5128209172a4d24101878506fa51e4597825f06de520422c90b8841332ac18b87a707623e5c653889f19463dfc43b8a6125320a7c10487fb134d40160868e7d1956224402383c11c6a1a04802959b0de2403c3578ba10f0a554a807c681196e381a802ccab062e1e9c1d88f97113e329c7bf887510ee401494c86650ff610640ad88f5292138d62d98c4126521bc45fd954b09aa1e0c502932b1ce2374418b87a7102e56743934c95974232545c24519863a16cc74d8a05141a34dc4ae8518821b39f444880471ac64f547ef8417074e084c10d87a100c63e6443a90d5021a1dacac6815d101238d439f885b09ba0224424410d8436084c81694d30fea403ca3d948f11ea298408691e0a91f29740869490a8f7298c0868d4a9c87150c7218668a7ab39f46b18891008e1e849ea888308c2494c63d94cf1f324f84475944d07661a946a591e122661a0477753d59cfa358c9ea948f18b616cca3d8c31175e30e46198c37172a0c740358a331b9a1e2c5f8547ba8f62484a3d85b3263223d418e8c5117421be4035823114662ff43c5891cab472274abac3b30c75523e73e87a11ac60c5c1d88d771f2e21d443b9574a8f716cc98e8c491772313c18e86f912de25c4aa553d58f421c1c81687f522c61e8418b901ba12a2192807c4dd27aa51ea79ec88309052a9e1978715053e568c553882d002a056c1f8948f221d37d62d98df4821b05742ea832f011a043479e83571e4626fc80d4f3d82ba1754062900f1e790436070810d0189568e417829d154d406e0ae85d5065e4a6482b866b07b214f480d55a180da086c64b558da21e01cc0aa876aa2ab1e941d59154ab171d140608740a74f220c52f93e1289a4ae292ec88314be4f849d3925d0c4156268fa82a2aa1b0edc44f54df917a225aa67c883299d534e3d08deca99f297c9f09151289b1b34a1ac46911d550465c7838f060e0c747f052539106297c9f0925304221b3464d540f9b02356c4894c5998b234429ebc03b006e00e47dd5351a6a20cdc0ae90e6a74f119c2348620a72b1514112535190860a74a6f871324db15143ef525388ce534a73ec891008e39f4674cce9241d39f673e8896a02b0dec7898a07202a447c1b894110c1145ae3899252a223533c19f4e7d9122011c4418a5f27c239f487dc6cd222539f652f8c9b08d239f46a550058a86522ca834f7d97ae3ca647e8c0e9cfb297c64d84690b47188448191e0837f0424a0740a18de249b2033c8af116a315a023c0671cfa168c73e806701422edc60d8bcf1e52311c02386f9037e3132741c9a906e506fe41594d50535011e6058c35179e3ca46b18c530d0222bc2d98325129255644fb84c70bc2031c5e78d6318a622bc60585b3064a24a44d48c471d6a21d443c81bf0d4a) (ReplayFast.packedGroup 6 0x434442879b14be4f84178c83124b108963518bb0823f530c0e540fb821a089408f870f0e221c3407d815b036248ca07dc10d0f36047c43d8225110a0bc47ec8d3d113e22741d983550c761b1430e80fa86ab1c14388870f10f610ec7fa42f199d204343cd811f0e1a1c44387887d10f6089444286c902ba11c404788351ff251ec4c483550d3e103c17843558c4a18640628355114526267658fdb1c7d1b26388870f14ba4384534447188e23c8a178c2f11311047e0869479023e08943649070a467022c04283371e4541c63cd88851a4e3c96aba889e823f043444282250f36415c36d8f250b9a047a792ce330029047ea3c810d0f36221411290571d9e1b6c30c8d21023e141c1208d3d1e4a41c421d522da8e20fc290cc243197146ce8848aaea2cb281430450af889a2f9a838cca31311415e2cd859f0ee53c9636d92bb1d9d3c8eac483f29bb30bbc175877499470bc417a8774991f307c5dd8fcb17092c2e26a8bed1cc62dc2351cc05207e42ba32ec2970ff61f62112c10d19d2089443d87110e1a2c2c0ae8ca30cba19ac6ec808f0a6a1a8a32ec15d191e328a112c10d0f360894442865d0032007419a8e331e4602344198dfb1cd21dcc11e81e103d24abc027847102323f7c4318491091a122445383f11e4a18ea765c06f1d953d2e4818c568cbb04343cd88850cba3c8c4198ec70ee619ac28294c69e4733a4112810d110a1e6c1208f1788be225a351c6a30546061c7914d3985260fc2647d5151e9519762e985d500810906767840f19e21dd2112c10d110a1e6c67490570cba173486a8dfb21fe0904112465d99d2415c086879b110a2c2c32e88331cd21dcc282858f01123c5c44b88630926227a585c70f0e223b9232ecce920ae04343cd88851616090419a8e33002a056c1f6889f07661254838424199d2415c086879b110a090402085d30cba37648b28017061e20d4a8c4b0b821a1e6c4428225003a0cd4719801502b60fcc0f4850b0ef108966749057021a1e6c44282410082174c32e8c8f09760894335883502aa1dd435182eb0af215c442f40418082010c3bc465d8cc619940ad8ecf0976010a120d0570cba09044148e150a962c2c0aa93631a71323e6748dd9021a1e6c44287790ee6010441a8c8f0ba60a8c0ad91b31fb60fba8d9c32f19f5458e04e8b78a1ff0cd4993403f802e005401f50d58e1e1c4401f503f863a2ec2557cc0f17fa2eec5d08b85156e310a50cc8671431090682b865d155e005c00a8043259a09027a3c6f32aa53c869d38bdc9d9f1de464787729d8f16642ca87729cd31dd42ce87789c3f13dc6e04e09a9b62fd26a9c6f90f7d186e30d8bd893130cdc4c44b439c122d0c5f94d1b982a2fcc61d941b172d0c261848c3c9687387c61d4af390f221d414e8cec95cb2f845c58ba5296e2f8a568cbd717c22f645ea8e9717bd2986167822294af11e45dd4a51803a426a108c2112586005c00980152572294c36e947d14b616cc27b878b2431288e0be84a2943321ac4588c09286e2ed2490d3d10e7e245e2b68072813b0c7404e46e9983a31245fd956f1705197629f815b20ae0efc042453f811602349ca4135876a3f72086c10d01621b1c767411f87622acc18b87a70c6a54640268f46816314fc086811f01621b2436284c1110e32ac7ec8db7026a197469e877f1242245c16a8fa10dd22f4c6258c3915ba2c945b28ba11886401c5c28bfd0d0208c40228389069a13542d285b70b720b7456981f913c61144488847712811ba647a8bc718622de45ca8bf11e1e30ba32ec65d24a504d608684c11b6e221c7ec8cab023e11d43d08063113e0de409a453f89823ff4086811f01621b2436288870b9a1ba47ec8db70a7e0e9c36b8d3d1b121dfc30c8921143221f419980870a8a2b94a038577168528668b58a1915e524864908210943320bc187808701ca3854812915305e61282490d05b14a64b0ca3e91330dba3c3c7554917981a312462b8bd1173e31045fd8f0f170514fe74284dd268a20bc18795190efe4c647d0853f16f24d245ca8bf1185e080c03f46e9823e130408688871fb23c843d0916289bb294c8f0821128fa44cc8a886e91d55079e7348c06823f130408f81e7021a221c2e684dd122e0cbc20b83a721aa22047f48d52922f0434260938f291e047c6db84dd078248cc32ecec70a7f4c647d088f5063a030a26ec10d09824e3ca4781e71b6e1b2436288870b9a01843d08063113e227430e80fb1dca4d0c384845d061e426c84a886309ba0bd4a528d6f26bd03ee19b815d00260314a3d818301f512fe5688b1916b2323214acac916222d4464641e78982523c08689171bb2047c9c783c1110e17346db82951c5212fc19a888103ce07c47ef92330cba117c089853f0c5d19761e0923307e64ea429fc4ed1f423b1c4908ec7263223d468d44bf9b6e221c2e6803f097e220432e845f08ba14fa32ec5cd110e00fc8b28ff702261974317866b0a0650c49344295821a36dc48b88870b9a1e8444f922d091a117c22e85ab1b561a8c702948a807f010c01f862e823f523c9c784c1021a173414a811f21fe40fc50c443b910e10ec31a8a609433221c8168db714e2286452b8a21144629445308231071213540228fdf03ea169281fc6c90d8a521422e801294c329c450c8a5714422984528929914a9))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x9bc76e801f27b6520c87985c71cbe1a2c95d80f926ea33547028691246a1a34638831508520f443f08927059e4c7c68187552032205c41b93bf08ca127c24d819f06f20e8c33588930a4e299c5838a3f0f7a2e6a702d0f304de03e476e801f27b6520c2e386631c0a1992638c01f04de3b749ed92bb19aa0c949ba90f301f21a2c3368691246a1a3418a83d10fc2249c98f8c7111fe30bc5d78e4f080653cc5334c719a064f6ca418ad916c22fec5dc8c4118e20e04ab2937311da299c532857d088624a463e85bd24254aee76e801f27b6520c23088ed11d620dc43c9487277d32165c08c8514aa2e7294ec01f1d6a21e4a41846111da20dca4452078f063adc15481fd103a206c6374daba7c211946d5501990c65464a6a858d1ccd0856189821505013b0e026827a9c0b4c2c80c94571d864ffc70285f7091a0c5c248863f2277013c09950198b8e09bc332801f266a5414a5585c70cca23b441b93dd2276214c2fa814f22c204c49034d038f021e1c5f9426fa1e6007c36586cd2956340c34892350d1a16bc9ed93c1062a49a423193e9242a249c162849b0f5209bc9f64d03a9561b34365801f278252ac00f93db1a061b2c36390f3107249a418784631cf2406439c89271c32214a80cc5c70f52538c80c863f075e128424d812f05a24a742fd4d03a9561b34365801f278252ac00f93db08c21b2c36390f324d239ec6818879018250942bb80dd1029340e230801f0b8e0c3c42985f51a0618fa934c839061e546292ecc4518322fdca0d8b9a80b7016c292523b9766100c6245207893a50cc250415982b2381a4adc83b12b5455e387871101091ce639c80c0a1e743cc63f50fb9112211c47350f3a9561b2c366801f2782007ca5590e1a3764f6a2a5c8890d961b342a550718e0a137c0308881066e0102818cc4d187e1f8c6294d558f1a1e3c5c640f3847e4b8200fc0f3003e220c6aa8fe98f3620c4675898911ce23a4366846b05ee3fa41204d5581e6220c9f0879b106251346aa92589feb220c7544fe98d3e1c3c9b44fdb906233ba780c79f113d3a96379923a826b18dc09a4e758de20c747d182031ce938fea93905a98c3038c2fc4a178c6e171c92580ef075a285c31b83ad18c203044514a698c6e0eda39ad18b0aa21f6a079c0f3003e220ca5593e1105636fc36687350f4e546418691128e6b220c0798dbf0d9a4f84a55801f0e6a297c7ed473581e636fc366829b110620ac474937927c252ac00f85c714d20bcc17691530fc21fec70a92350aa24e8c2fa85fb018e18dc7428fe91e023a9439a86f11c7d3fa65f0915719f11cd67808ea50de21cd452e93968e6b2f0c5c48bbf1e6e2db22a8d18b0e6a1f7a079c88327c203ca0f9c637118903ce079801f1106171ca55937903e618dc4628d1519d622843d083790aa2513492e94cf1c521b7400b80151a9651f4755831d081a296c3f18a928aa34de40f9863719d61e8498f8883118a52ac079801f0aa238fc36685a283e752ac079801f110607cca268fdba1e6497279bca5510e211f20f9d4ab01e6007c44185c714d207cc79e8a4d21f623aa526c46b11ca06a433594eb1c0d07ce00f80f314d252ac4418fdb0f42227c1db81f311d61a9436686dd20b6293479b41f388d623940f94fdb803e03cc53488172956220c2e3931f168638fc79b86cd193603e422181a9113e19ac70383790986551ca818881063633e4abf957d120629545ca4f378dba44cc52992b920b63fa4a3e4a69910633bc47486cd08d503ce00f8883295639ec41c92d929ae0bb4a8c87a10f4e4c7c71f80f30c6e345480c868d0b5e4d643f08a6917322f845e58bf5187648ec5d94a69a63e55fc52e8bbd17162f7c3b78ba494bb240c6178b95178e48ec5d740f3803e52ac4418e7b1072535c96c82ed2a321e9c3d0931f1c7e33bc352808b0b8e03cc440831b19f229a473c90811e6e29740638f012afe55e448184f7172a4dbc5e34ea5985e2dec5e48ea518293c065be8c31182e3a945e54e79aa32171c43080c10b5e17ec2b393f694d352ac98f8e3f26ea19b43468a690b5e1f849ac4cf997c22dbc5ec8bd514aa2e2a534d31f1cf103cea5587a70f424c7c71f877f26ea3c0453480f319f219b434685af26b21f8473cd57f2af2445cabe84f71cf229ec4638fdb177a2e2c7f4c32514a93f6e48183fd178d33e62e385f50bf64fdc44d84c3010e152421e8fe881e73c04a55931f1c7e4dd4079866d0d1a16bc9ac87e12afe55e4abe8cf913ce267c7868d1b0e524e74a2984f71cf133e653d84e919f210344634e79940e40c271fd4dd189103ce2e385fb27ee03cc261952c9a3f514c5e54a698e6a030252ec5c7285e214a4c4c6cb1bad20fe475932109390ce652a84f710da3a2a00fc83f00fa220c2e393e118f63f6400a947d002e004c529913300864ce400f82f10dba13dc4c4888106360ce43d08a210de2295627b82310712041431e8fa28673220c69e833914aa08c474886a51f29262663d82f11106262452e42f18f360bc252ec6ef0026005c00a86dd0e2e13dc0318fa314aa08c41c48e7893131bbc63d870d1b7e1b7435284f71a3d20fe366846519351b261998cfa8d8b20fc90346a38a163b3a30dc98f2136087403884e288e32f049898bbf17922f3426a93088877186c5eb4355821a221407d944d01f6) (ReplayFast.packedGroup 6 0x4c2c5338a4d28a234d45ca8c8b87161e244494a4d8a3a2fc21b2c68b19aa31741b28a3711fe16cc6278bb90df20e04a598a6511261e1c5fd43c3838a53821b2cc0318662ebc985838114ce493444941bfa7c64f6c23088eb11da21dc43c8837037e056c9df9144837f4ce479141758242317417b93db003e118c41c830f290623a4352887902ea0f0c023937519aa1a2c0df8a3711fe16cc62786f9283e13dc5fd41bf980630cc9858a05247505d60ba812127b6118c41c88e910f2520c352830f05aa317417b801f11aa0d9402393751d0a33543458c8b146e23fc2d98b6115b2313c5dc8a4d037e1be41c08f9d10ba3bfc449843f17061e241d78b9e9917300c5628b4d18662ebc2d981bf0df20e0477f889316f21dfc3c48f9d10ba2e541d7843e86cb0b5462e93db08ea0d9451b85b3191629346268c4718a62edc5fc88ab0df24992526c7a311fe411c5264c8b861e3e7442e927f294a249ca3d81c71add29363bf8a2911250d961e08c31180630d45628b0d169a322c6198baf0df216cc18e83811d1a25bc439957b09f625c43b6921b242604246b6417582424f6c231883911d221e4a4186a5061e0b5462e82f7003e4c7c0ba83c3008e4dd466a94510d160c943c08593146e23fc2d9940f16c2313ca0f896712de3bfc0df89b912e22e0c44990db0d620e941b2810709362d5c1fa82890799164e6018c371d922fc21e1c41718ea12e424f8155074a40920bac12127b6520c35282d518ba0bdc00f8593008e05d41e18a368b2731742c98a4d146d317672f8c1a949b0f0c6238c53187e3b245fc43c38b664c7ca28868b11fe1e049eb8b6115b2313c5dc831d07020f0a51bcc0b11fe30322c9cc31180630d45628b4d1826322c6178baf1c9e0c740df42f7a7b62224870898918fe3ad436693be824332ac00f8121021a220c6748fe8824332ac0904175975e0e040ba4121803e33a4aa4812118fe011c07c8c5d05ee2934a24883929810bde95a931f02ea24145eb8be317c228dc5ef4121aa92007c67486a50d961b3495b88390242011c17b8dcf100e232c2d78f5719490bde0b88c5d256a4c7c0ba82f7120a502ca27859317c628de2d995652556299217bc17118ba4ad4742931f02ea24145eb8af915622f8c59c8a3717c105d66188c03186630bc5d7926914ca5592090c6cb0d9a4adc41c86a51d0a007c444940105ee3dac0908bd717b22f945f18bbd17be16cc62e86f3255605d2090c01f11121b2c36692b71072500417b8f6b0d4a3a1409086ef271e24146058c4d183630fc5db8bcf117216cc439941f1a4a13b4575869f272b1e745ce538f9d0a300c61a8c13178e30cc6178baf24d20e1c2d9817594ca4b3444984ed0efe1a7a090c8890d961b3495b883928020bdc7b58443003e1df489c850b077253142e981750242241495a8c030b664e3a1e1ce4f14ce29ac5328dd11a9e34dc66b8daf2ac21ac41e152b7a28a4adc8f04e6788c235fa46fd15d11bd381e25d850a82bf004c7038e670026057c2a4537997b22f8c9bc8ccca71f304c6198bdd16f230bc19288b91a264de63799204a6c725c4307534582b6381a405c80b10bd4d0e38287950ee5406611e91389c6b38d461846e38b9a06b40d490190dc500fe009803ea673007470351119a9e34dc88885de83d307a4121533584620992990c1e1049134d618b83a31a6a2674124531384321d1a160c2c105452936a769549289221d443d88eb149a239a356c4fb0d594c2e61886f92615017601d803700ba2c12356c6ad22e14c2e6098bc70b665402934cc13178e30bc2d99268824330d40908c0aa6131c4411e8e688243306c5f28bb702422e02970cbf909aa30fa639cc0318e630ba928ccd71bc13dae3828f6aa4471fd4383925086d70dac3ae46b18d62488a1fcc3f912654b3645c86f31d193b3e3cb87051d9d3af600f810d0e1a210c36586c705ee0bcc4e38ebd0fbd06fe2d98a6714ca24a46d786fd22e206fc86d4a4f9222293a32bc6571086566221fc49b094249fc95082d102fe10fa84ec3f521394aae5de94b317494936618878717e13fae6818bf50f1a30ea31cd42d1755072e7c98b8082eb013c363801f0c721b34365924d039605d40be806f03024aac33494f71fd54aee9b28b68a53b37dc34f52698de652ca032c3f500c948ee6188c0317e2139c609521b9806436c6095019a03219aa903cb3123462cb28cbd33d18ba2eda879c381071a2daa80cc5950976381a0afc06f0a7202140af4f2f8426486a76ed23b179539e60f888809c0b313c5e894b3177131de62786f318812bee3878711010d09be3a0885f05d2242200fcafb04de007c2e38edd105631dc4734de397f630746f18c409b57171ca548664960f304c1548c2e95f709bc00f86cb0d9a2c1c83593c104de007c583882b0d9a1b2c879935108c60a6c934830f1aba21d457d8e7929c63852642c6fb2af531c643883ce960f09bc00f93db0eab1a3c836426fa1e6007c2e3826f1dba1d5444594d711d60bec6d593da8eab007c879826f1dba4f6c3aa8ad5163a2d745fc8c4d186a311c6298c1b1d6a4a7437c887901f22f3c70283250cda1a4491a868d062a0f443f09215124e0b3c61f8b07176e465c6424b078f060c9437c88ab09ee100c4638a7b13ce281c78689671e5e1d742de85bf1036337ca8d92068eab)) (q (ReplayFast.packedGroup 6 0x2884529840910e213729fec10d1696005400b801314e219b433b8a6320da08429f6c5c51f6d4f8e1fb9128a7c3086475553dda382298a9e2c8f923c14f066d38a62a76b16f437f8928a7530eac37153a78bf215d47c45321a6420a028f1cc0f0d02315a713d51923c64afa28fce271bb220d428f425b8dc2096a6ddc8871b7548be4428705245e41ca9cbc42d1a7533ee60f8b8519f62fa29bac52d10361ef29b6d215030e1c4c3a28575096a4db403952838b92137c2fd92150e89338e3c7889319c63ada92dc3a32929194e31b83b31b6e4a0c4538ab3183e2ff4625877f0f422e8427b8e751885160e5a4801f16c9002645680090152194c8df85830a6549663d0907a96c741cc28387050f2e2d8c0f0826b0c35478e2d780710631455e03686a0a19b3d6c5bd43fb850e0f321fcc3fb07f102de05b8a049a272f745bc8d13178d2bee388915715f6022492c5029a052315a4facc13183a19c460846e1910a120c336879b110a34f44fa928d0dc2007c7fa883106f20eb46a390cd23c62f745bc8c21182616ec92d8a0d0eda344c5e38a5f1afe33bc95f84690b221b5292dce9b0d4a3f6a8f1c01f0ce246e64818bdaa19b2e0c5cf8c3717ce30ac5fd8c1d037a3d6c022810523711b8633686e09f2f1c3c25992309c6730b46a8c8fd17b527d633685a70dc34a3471945a78cda007c9468f00895f27d4017425ba6ea38cc3718379069648b4aa4879b1f2e221469e84af04b630e45ca8b79180630bc8f18c2117e22f1c63985b5008a1e4419292752ab227f43798dfd1866496c29044af96de2f7c5c58be917ae2f6c5de8bd5208a16d419284d51aa2556464083038de62f8a12dc3032a9e06f447e8b2516ca2e846218c2d17a638745fe85930b6a416402285df13ee27f450089d119a237f44ae90cd0a42049c0dc86e10b4e13b4065864d190212bc628802704b535462768bd5008a1e4426a8d50a4eb300c63985dea45b0cbc9078423119a37a48ae817b245925ee9c78b4f24ea25ec5e95275a0b24e5c5f48bd908520c9464084ed24e94e5e821936513954e3e5c28b7911fa2dba719c79b110a38ca9bccc130b66300a9bac79b110a2a943cd863b0f95197e60a8b9117da43bc3c8865ea213442400f86c8a6e72dbc9bc8bdea6a3110c1f58b4ea403090c34f46c98d9233a45ff4b4fa4022d3c9fe5339a082461c1ba5007a00e315a985cc2318561f8c61352e59c563042964cbfb09aa310267dd36517a50d2e4428cfb268620c43cd834b0426432c4038e339a7a225a684cd47131d33ee382879b0696084c1989155110a38cc00e8d3d131e351c957850b10664afa364cce91a110d2e36487050f3622146c7889f259212cc25e8e17069633ea970cb4f20811b26382879b110a010419991550d924b24957850b1c4e090c7344e279bb2389a964c705245e4d0a767c885268620cc76746c98f361c1444280410ba21b22955c369024d49a68e48df1011a32c26e3d1f51b8e0fb2932d20b196144fe318913f0165497e5d78bdd089a329a90fc8b11166309a69cc3351a7144fe89f91c8a437500c03951c98c62171444391c91b8544fe31885c5227e482e04681af1be24a5289fccb1022617dc00d869709c943863d38d468167171444385f925aa02cc00d90919b8650fc3154c618c6e172c630502586f21b8a80dc5e301aa29e45c24ffd953a30b27f4cfd917d13f166d78a9c9f5b310c62887070792565c81b8fad1a093f0627884f518dd3e7618e8a25145e31f41e38d251262098c08e83429eaf490c6054f019bde30ac61b866f18193b261c0831d0f1a483275ec70112513aee4428f009d6b2f4c5e18bc717463f045b64ea9835e1b526e7cc0b248633a42f046db90fa21fc26246d58daa007c36d4d6d8af21a7269ac01f2591322e6748c8b0bc133a62da85b31821322e6f7866f18552c6e95092e500e5296e055816f190529361d39032827703c41d68637241604ea3e2cbfd17d22e145d08885110e312c3e28c1f10da3cda51bc31905d20bb41f54989914a023c177909510b522967e7901a908f16d461647ff8406280c20480cf01ae487a23cc3ab177611e444e46e3910a3aa2366c7070ffe1d1410d821321221b2e2b580728d8f1c147e24657844e1a7a2c9cc0f227e310a2a5d2e1181510a65ef8b6f064a4de21b2c7fb1636217217bc79923e10a6e4808be2837f2db404e8ba282eb085c64b41218f0e2f5207cc7e90fd624d2023c0170026005452d403f925222941b7401f803e00fc023810d11062aac41d870d11ce3af42a54047807e03e442194d7008d03e601f80f927c64ed207cc03f278a1b2c3668ffd256d011e00f803f011e022c16a9351108603e462e93db05ee4dcc1878d5d0536118c02386a510ea21e4a288cd50d161e041928593146e23fc2d9940f16c22c840908bb902ea0de41d295651d762e0a0bac03f0942126ca618429289504862d983811c9e299c5328dd11a9e34dc6d7925f2ac2413c35686b1191903e601f8657278900fe07c85cd0d8e222c7b088eb05f61b8c9f0803e81f3007c07c810d1312048417886cd1fb50486a00884705da1e6ca8c40f98242317417b93db003e05d49f181bf01f2011c9ba8cd50d160c941b28a4d146e23fc62786f929ca299467494511a6a322c5cf4ce98a3a2fea526ccd5064a1a2c9ba8c031866) (ReplayFast.packedGroup 6 0x1d64437837306de066437d875f231a36bc4c2836d020a041c5ab8c89009245fa2d1c017002a004c2d186210c824f0403292208c8301948a28015002e004c53893bf003e2d2c2da803d28fa01948a287890b46188400b80150026282c4e480330ed245448f08395063a224c3378a671a9e34dc403912d27e223341fa841d1a0a28542a788bb2361168e0328475256d11f63788ed885e3019495b403d80ca4adc032914523c200f447c92c2807b47840329145002a005c009803d078a007c5a582f10efe0c5c13f827b06f20e8c1d781f522a244cc18e84dd08fa29c226ec66f0b6a3562178c065228a005c00a801305e2224c1c084dc85e30bc436e83170f3a20c4a8c44e3802e0054009831d064a45446c38a1485e30bc452944dda2a21da49df42f194ca36bc5338d371a9e007c5a591e1002a005c00980431c9a2a7495c888b09ba44cc6ca8a710cde16d42ef84d51d560c5c3d182f089bb29946d7801f1696478454e92b91116299c6a78065002e0054009811b09ba29c4320866f210616d47db85e10bbe454443f80c709aa4f84a0444dd80ca451423ecda7277d10266ea80d5157d0d4e03293c522890bc600b8015002600f41e2827f04f60de41d183af03ea4544899831d1e3d084618f928883ab28d43af406580ca294a0afcf3710da11f2032c35300ca08443108017002a004c00f888305e22d2c26e86dd257216ec27b840914c6384c94583f522a20dec18e815f14421e0c37881d5226607cca3e8fa304061b9a0eace8b020a28245068cd70eda53bc882415fa516220c3d0880719d6227c465863713f21a5c1db831307a1019600b8015002627240198a7100ca288426a815f0efe1e6c3d386dd021a51f43788b4b0b6a0d4c27188ad0cee0d3450185df2ace1f8c3f681d513ee0ca40238d1713a236fc7d186a509ea13c4826864c89c70d4c00b801500260194510815f0f361b7437887a728fa29c426a82110c42282c0198a6304ba4ae427b936f142a0ad4916915086a70844a40415f802a005c0098a7100ca288426a835302be2d2c2da84e30dba1bc42d192c31e7a454418e8a11257209746a588ad0cee5562508c8830bfe29e449fc63b2b1d168e00b8015002601945108a7109aa0d4c0af8b4b09c61b743788783007a168c8a884830756221caaf92b903ea316493945a386a6057c5a588b3002e00540098065144229c426a84e30dba1bc42da831d2ab219bc8f044e38b6a005400b801300860f1417888850ef24b0c24186ef1166454444f831d076a252489989f72331057e00a8017002629c4108862100860f1400f810d01f64b0c442869f19021de450a8e3f26ee120c40b887b064a454444f815f07ee0ed4352913311ba34fc7244353802e00540098065144229c41088621008651f41c183531422007c08680fb04b622149188a1522a23a14377946486a7005c00a801300ca2884a3e879114e2135410886210b6a4784713866f102e177c4fb8d1711fa4b0c1788f1d0db9019600a801700260844021803d1d9e1e8403291512ad6444c3d0880706a6138c2b7807127a90d4e39f874710ea227c1a988cc80cb005400b801300863b3c0868b4b14e20194336867727b9019600a8017002629c40218ecf021a2d2c2da86dd0f420844310840914c6201c2d18065116e232c0238e2d29a5019618e88732ab23494263874703ea019446645a3900e005c37786f90e7e011c716906c8813168c108c015002e004c01e83c5051e084400f888305e22d2c36e84091a7a454418e893f2572351c12e8a711a9616d433b88ad14a6559c755861b1b6e1bbc1049132927f294c1088883081234f48a882f10dba0f1400b8015002600f4147947d067254fc8994409878a005c00a8013007a0a3ca3e821105e21b74118801f16961dfc3d08a531442102495c84f71bc228e44b88a9d23c1102610882f10dba005c00a80130f4228843788a530efe007c5a5888304ba13746a58a71115a16d433b84d52ab2280c18e832503ea45447ef8a1484230f1400b8015002600f4147821122a21da4772428f8f4e24fa108c33b2586005400b80130086102467480fb169622cc14792b90d724ffc7558ecf0f420844383861aa7ff4ae45298015002e004c53885b5063a010c26a91e10cde556465b86f30dba011c9a7c8850f363202147ca53002a005c00992c319d229c420480fb169616d4a3e833b007a39341478a21156e44cc1d98635269d0a3e00a80170026010c3d0828f0c350ce6118837d063a041419c93fd99c224c2674d1e11b4e23d46a54409a8fa4b0c00a801700262854229840919d2137482e92b922663f2c08289af12e2188c5088cab1a964fb647a91e099d3005c0098015142a114c1be831d10ea22146d386dd1a9608c41b789a9135a34dc66b8d1d15fe07d475587a114a61d043c587f51d7e011a204d2c3002e004c00a8a15116a114ca3e837d063a27240198a710812221444386dd021a4ae41188b4b19d21ae41b793fd190a26a44d78d4f13de417c4b892f3225a193437886fd24e6154c4eb4409802a005c0098a1528fa0df419d93ed0f36227c1d98408a7db005400b801314e24b0c229947d06fa0c7419d86dd021a08c45a5836f0b6a26a482f86ef0de23aac3d0861a89bb18c49f6428f8db20a3a204d47d22a244cc00a8017002629c406a80431d9e))) (q (q (ReplayFast.packedGroup 6 0x432772c3ed284a05ec03940e781ce0212185c10d180e3094185866d05b64c1a1a7c31d069d3b666258be9174221345e94c8b940e27ec364923b19165072755cb8f180a301c37887850e513a0e14f94b89caf1bec8534e5588ca118c2474b1b8e821cfc10d84e100e52a4690c8012938f0b3c10f49758e1a20ec4ba89c68ee31c342b68f6f0ee11b165f886ab17f918fe6218c2f0d56308a2e9c87906b115de22f80128113022421683a3062e37a46e481811ca9022621683a3011210b41d185770e9a15e458d81811b9115de02092b30e9902261998e0306b20394167808900e513162ea85d301090c460d88f58810f221469e4041808209f42bb857906220e8c043823d04160d5e3ce8a90862303a42e585fa810f021c02083a3010a172475580ef06ae01343ce9208810f01041d1835b06b203a41058311010b021404343118082172413e85770746442c2b6870f0af217d41ad80e906b2082c26292cf07461b8c31f427d874640cc950921a80830e8c43e887906620ccc3ce804104fa369c18884df0aee420458d80ef06a21b12188c79d10fe0e8c18b83110af217ec077835128790c466d3879d04fa3d9c84083a3163601cc0778215809a0852044c5790e99021e0448087002509f672b8351066221e407880ef01d21c341d180410d8a09f418847718f8e1dca362c577062301cc026831084fb21e438686c510fe15b48c784c50ee2013413e4e578e1a1e747418eab10f21b148cd8e569d570e8c1ad93d3242a15dc2fd4e8390ee21fc2e585c92812082c0204e57a7a620a48c745fd8bfa17ec2e2863e9ca7164c8fe4e4d8ace1f5a71fc14f0cd138b6716933a9c7349fc22f849e9c5b3154414879d0fee491c8ee4e0b981e2e845c28bbb155e0e4ca6449c181aa080c1be831d1e3e35244e04da1876639126cac7a70c6e0134990827e816336dc62588870bfe2e140588c0f1c16351c5598d8911421e845fe8ba1177602cc1bc8c43008a08c426382030b4902c61928c4b110e30e42ec80b1185a41642da866f1b2a2eec0318bfd2ace310a6cac66f0b6a0c941bf820909ba2d1c37886f903ea3eb462b45578bb222f461c91e3063e100c4578b2515ba307c88491fd13ee28044fd8daf13a2349453d88c7267636540868c4b2ab230b482186fb0df2095437e864d237e44c4488855720c5365618f84030676352c6c98fc89a971e6c442953e906b20d441980129a7f1c34419888912b63b542cb8cb9252e33f2674c70d239932a645a88bb183e007c608497ba08a1b2446a8b4f063a224482186e71396553c4bd85dd004632a457c8b3917c21bc46d24ca991aa32a4291497b91aa410c364879b110a1b8c1bc897b271e32a45ee4c5996ea2e445f68bff156e30525a5c3a70dcd2b7e1928bc286070c0c5ef4abf8b6a5562538c0fd1d05298e5f4801f17b525d64ba87de80671b44367803294b748d4a664a59806e00e44984a53875e3682527c7a51f3128d62dd89dc9443118477e4a158b6a3c22508c6b91cad282e38387fd1393232c39f88df8aea3632413cbdb17262bac61147699e26259c37894e68dcf30545ef940517911b76a8e88e90b3e23aa310c5770be9058e04681632329168e26a8b70878b0cbc21183f10ed601b403882c50d3a34ba1a9cc4b02db23f461840fb8bea17dc2bb8776808f108c467816d008e007c34780fa82db108c46688cf0af235f4197801902da327c0398fb1016a476a0b6c06d030a336a023c423119a233c2bc8d7d065e3d9416289f900e6237c0c281e319b500f61d383ab17160de401e84231a7648b2021d075097a1de201ec43b141a1db45b78bd9020a2f5c2d98bbd064a41dc666837319f6110c118888311d220c45f04017977e2fb49b28b70802b221c6ae8d9700ca11943688c9a802701948a293bf00661b741a992c3106222244748065256e00cc36e8353258622244188065228a00f4a3e83c5002a005c009804314a61e4c4e39343276e007c5a58047116e05b43b48da708c229c4742920c882b1e3ca35416f86860cfc0b782bd0829138e0228946806701948a2848f0c4200cc47d92c2891f168c00a80170026123c53184e32481168e00b8013002a01948a2803d28fa1e242478a630ed245441ca889314d6335c0198e532585138e0329145007a51f43c48013002e00542478a630ed245441ca889314ca31f401982f12585123e01993ed25850bc61c5823103a100ce01e947d00ca45143c48749002e0054009801f1696168c0b6889314ce00cc2d885bb0b6a4ae4538888b05e24efc71c888120d61c5a0b6c03d28fa01941c59144806701948a2803d28fa1e240198a6b02d900ce00b8015002601948a285a314421bc400f8b4b091e352c45689291ba2235401e947d139200cc4c28cd709c655a48a586f10f120e2c11889e506520c9c56f8de10b12129c527882689c7005c00a801300ca45142d18a210de2007c5a5848f1a9622b44948dd1007a51f45978d9f1a9e1e2450589c9006607d40fc86e714e20bc400b8013002a0c9450a831d22a20c6c00f84e3082e45f2373c8ad0cee00aca3785df099e1c9452d88c6891f34dc6e88017002a004c2d18a2100ca451401e947d0dce45441ca831d0406248c247833e8dcf005c00a80130ed20bc2320c8b714b10db63fe870722d101265328c7d04620e2c5358cd70f12) (ReplayFast.packedGroup 6 0x44ce382909b245e186c282938aa263089c52851138b3e1b5286ac4431f79429e43a88a4a0fb21d443c9154a0e333847ad5001875a4a8a7acc7070fea41f2792c7070ffa0f24465818700e60b349b691789007200c465836d99ea15d41b64ec3953a300a6edc3370109142e28592af1bb539de9b1896e9cd3007438890749b5b41c484d4a519cd21de483a938b14a1358e416882f002524be3c28935125e379a408cc391a76358c20e8bd320b234144088c2d0d4e16d45fe8dad10ea22144658cf5189615d427b941f0e8a1be476d8c509b5b2ff469d841d17a610b45dd831f1ac6416461686a70cde17fc2da85d91aee26d46258a9d140a353c4f786410bbe193462884c70a4e0db24dac7971e4a34823b7cc4318962e84237c37d15250bc63fa87f91c2a1fdc3f08443102e20bc3e4882d1052212c42787c71056004c0d481a308de1dbc6208c4905e22ee44da846d17ce3a0c1bd824914c22a4c5cf900104f126d65dc8c491882068c22184a306f22a4c5cf89b50762314a4dac443188231245dc837915262e7c1d7831d0f0236b41b78227136a1e0468781f51d8536b66248c410f023d4a549c31d124636b466342f18de2315c4ff846d17a237245cf878513ca335c25183a7135a0bc462949ff865e0fc23b7c82b10521fdc70a87f50f8e20bc41680130ff211bc0d181a9109e212c3e488170fc2110c73b8c4318961bc47ac8379152611b45e983250ede37245d0878513fd336666c89e48edf2f4c2368c4b18862eec3b78ba107624cea549c7f70fea20bc3e488291096213c415882d002606a40d18e150ff21f1c2378f5906f2312c62187e108be3a0c1f88be904920c6c1978a61177610345498ba120033a4c8004f59894611b41f88879214d39de41588290fee38543fa87c7105e20b400987f908de068c0d881a9109e212c3e486031cee11b474183f1049221fc43c832f0cd629847ac90a7913e40027acc8792002227474983b70c6e04c434d81889d270ed47614e778346213c3f0844308be128c7498e851cee4d4c1bc8f5907624cda7acc8170fc241843c28f58a0c323d45ca4f598de23d64a2c840315253d668308a3a9cef0de45e48ba311e62f3c1d883b31cee2e245b68785124608c47ce4e93909e068c25183a7266d34c61929205208111be42588170fc248549ab90a903060fd4221933b214e435444b927f090e3a144538f5908de18dc44f904310ee47542fd9105098e34c4463867113ea30bc7498bf09a6329ec53a8f131a6223746474f59a1523c044638fa114f629d44fd91050b6a25242ef8f5911ea31ca882cc2111ea30b286ac421085611b2853d0a918ae30ac61b8c4118921aac46e86f1150a418c4948325063a2f442108bb8a0c716ec2da8c1d1a8e3032826c87b0fb216643ee50038fb21f7c2b685469f6f36dc5bc88871fb22e545f88baf1f6e3f261aa8c03184216d455b4fb79b6e2de44438fd9172a2ebc1c9820317e20114618863101664d2426385a49f6317442e780849f5b239c4748e7b0362004a715c6090c1e1a9c7154f59a306310a794c5750bf13bbe93d8697241d35ee31b83ad01de04da2c2c63720f5145e3378c2c8607300c5e38c31064a559a0fdc96312ca24440fd891a819b35ec1aa869b008e19b406687a703ba1b24181851718422ebc609831d0d7e0ed475d8bf1186248ec65b8a05185e19045058c328a2f0c0c1aa866d0d36011c6bd80cd03ba1e9c28b866d06aa1a6c023851b06aa1a6c023858511fa2eec49fc63b19d5161647e893e8a372f645d28eef16dd145e18183550cda1a6c0238d7b019a077436487a7076a29e475d88830a2e2f645ea8ba517b62fa45f09273063a32dc502864117be282c5f1451791fa30b45dd8bfd183e312c18e8e59196e281462186411416314222ccf1d17650c0e1aa866d0d36011c6bd80cd03ba1b243d38ba917ae300c1818a7911063ca2181cbff063a2dcc7af893e83bb0974aa787a7110e227c1bc825d08b20c0c5868ac5169a30845ee91eb175e2de461c85b5063a11347ac89f71a6231f44e8894911ba497c7f08a9f0c9a077417385848607145c5d28bdb16de2fa418e85b5210622cc4fb8a011292349404e83f5119a1fdc40383028a2f353429188fd01aa06f46168bfd210627f45008d4f19a225746928a1d024e027437685170a360fd446687e10fee201c8014f4d9a9e33047a68ee09ecb1be46194f4d8fc23d348884cc19ba2353ca6546bf975e304c6608b788d7b11a423380128aff2cac64d9401047b1b4400940cd86aa1a6c0668c0318021aac3538c0f04ba2ffa066c6a5019a220c47388eb05f611a46728012819b1a946bd83550d36011c82180cd185a30e45dd85b508b22e148418011940234944ae8c3917d219b45c2804d0afe03f41a7809d03ea0fd44668de9030a05ec3f08bfd110e1e9c403889f18860d3462580ff1bf6115c136823d2a324b04008445784f6213c3ba40ff90f621f406290d4819b0d5434d9043110e35ec023866d1e6e16d435586bf0d7a22cc5868ac5169a2f745d7844d06f60c747ac89f7140231f44a48d25194e447c377822714f21e9c5bc804d069e027407f81f507ea115c13d88cd1862213c0664f598bc2177c06a8c7304a22de279bcd51184135ee1aa869b076210747a885790d3a06046bd4f1d974e139c5d54f098d22)) (q (ReplayFast.packedGroup 6 0x33925a5cb43263e0d4c494887308e226a45028d250cbe3e042738d1e95cb27e4652844325b223a440b8ad1088a07bc1a9847083df05ec80983ed03de0a8a285c11f0fee32fc02c931f054a0c2c44e889f101e27e46f4818102f6329490a866d101a1f845a18b4b076618d436490430a164f0caa7921f063a4cc45aa844d15c92d5698f8ef32662556426a8e0896972d2c1848aae9697227c1db849f16aa3504221889d0c760de45a5863f1f6e1aac5d68c2508de2e4a5aad5732a312d2e24f8443294a38e40098fd1169616c471481130c5e163c67888629697487c98f886706360fc41418b4b11ba0c74a874b4b950a28fc18e8b5490cf2abc90f8b43263e24a45428509283218fc46e4509928a3344394850923b1211e5e58bbf069a2f0225ecbd3063e2eea19bc1b111d104ae64a8bba80b30a94185889f06f2227408f8de9030205ec40789f9194a32fc3fb92150cda1f8409583b7093e110c31d85ff04ba0cdc40b883508be3a141a98059186630845ca8bf1185e12f460140598186211c6008c0518122e3c8ec8beb0d561bcc3c8805911b9211e42385b5175a308c5bb8bef13822e4a423c509176218fc87288dd1b623982284c509176a2e1c5d684bd174d14262848b9b16d21bcc1044509840635645bb8b7f16e212f6379879123d1030e61c80c3181d0cdea8c808f0a1237ec34f8711048504ae44e889f0c6a04ac36484bd10fa21fc18d884721fe0cdc918808509da1414a8c8817106220d482186d30366110c2858867243e3bca433c8671a8a43ba285cba11886303c6288e1d1e8d12f6285801d0e1e220425e92308a17142c5a5887b0e223c1c0424b4b91023d54918484790fa560428590750ee60be4599430b913a227c1bc811f101e27e46528cbf0fee37a43f08d3d008e120c552830b04ba18ea1a9d291179a22ec613430b8cda096c18582f5063645740fa8353064a2f4a1a9cb43263e553c6de87291406289426a8c7d1f010c2e184954f0b6a3cda184c847181d0bd698f9377169e25bc4398d5f0eda49d476c8f8105ea1aac8be8c2485eb4c7c9bb88730eda3b644b38a87169e2374aa794a328310a9608f8de9030a203c4fc8ca5197e485433687e110f2220c442888720861b2401e82a510c6205c08f880f13f232944438cbf0fee220c4428de9030205ec90a880d0fc20d4c44386c9110a4c7c441887916860c2442482fb05ea51ec24f935126ee3a14185935c86a71b248218cbf263e19b406693771d0a259c4b78273150e25c446e845329e10a9608f880f13f2329444386c9197e1fdc4419043110a4c7c43c8de9030a06040bd92150cda20343f085af011e00f418480cd04e64ddc7428d41054a259c24f9351150e16aa184c8870d92221498f888316860c242519347244a4ddc742835326b90c2644288870cda4f0c364888320864c7c52b830907664d1c91293771d0a0d4e5a7830ba0aa16aa184c88314ae0de4443888510f231641db8309093e110c6a083f105060d4c1858b7c86a722c440c88dd28c6354a01ec04720020d6c0b18f2d169600f41a9834d002d2d565da950f0f7d16ae44188872086221446e82ef1032556a177cbe311fa30ca0e6c4532749058e1d5835a823f47544438885110621e490488cb119a061c3368cbf23fa01c42a78cf50b561a4c34b85710d92216c1778b551a46011c9ea83ab114e09cc0b1811f039a023409788491db60d72139cbd31886303c6259059064a55b20b1c8831a46221c442887910ee556c02388cb0d2641148218d23169e205c46e8a870d2e1b2465f816315be45bc60a4163940e27ec1d580471a46232c34b86930d92410c67a88cd030e19b4306860901fa13b48298163018e3b84aa7416385de0d7476d820b04e62124042813302c52d5642d8817110e1b244419043110a0fd43368cbf24323d442498317092e229c775904516a93bae5d08c43181e312c3c286f12aa52d567428887110a486c5d98c07182e30ec5aa8b1517322f2c1be910708a64444775521ba4362ec45cb8bc906fa08c42298f152081486e74288870de225bc4a489291abe25c44cd8a8511ba5514aac85e100ba00a426780c724362eac5c88b4517860df486b912d2269486e443860d01fa44ee89d863aa433061c9ea80cd086d47f646588cd030e47f2906cc170d7230923b4ce85133e1da468f51d5919623340c391d4a413232c466818710ea47568ea91fd9dce01ca8eac89f030e01c42d586970ae2124c9ea80cd090610da65fc7a1100e47548fe8875113e232c46681870592124c03985750ae232fc13893d4a3fb201c3d089c891bf237c46551db97762dac5d28bad17462eac35c9364a3ab201c3d088cb239b16ac1e8498985f20bac42e48a5914a26243a04ea391063a8a8d8c8eb08ca004a8cdd02f208e2e5448288ff17162e7c8ccc42d119a4e5c87b8de8a32b2e6c3f18b96a31f137c3a24ee58af24854772518d8dfa24a40ed875c8b47168c5b951838752517a6b6c8cf1ada23328bfcbab20961abc00f8bba9e4b04141c48e9b19c241da401c8031e4945f66638b929e7700743858f3aa2f306c436a4fe78f4a363a511c42d1bd2203c42a8a231fcd42264659089119945a6385821c93132624163831895171c14545515186620ccc0425145906e004a366cd7d0ffa10d41e4800d030e1b32072c0e50109) (q (ReplayFast.packedGroup 6 0xfc1848cbf12f64ddc7428eaf07ea059444881dd018a0dc41b780fd06c6089c02c88dd02c6205c07f877480b302bc01b83091d0a2a1c542899f136e3dfc02c8a9b1efa19bc33f81930b6e2f6c5d68b4902fd012e53c8cbf113a0044907811f1bd2233c218928d007a1fdc4068179000216c401f897b009a227c1bc8b4f06124ddc7428eaf07ea059440788910d4a186430e81dd009603141b8803706c602bc0b18a87150a267c4db8f7f00b22a6c7be866f0cfe309c5ed8bad1692064c86e817f83f6052a0b1c30911ba0bbc40c954f0b6a3092062ce85135234dc7bf8f7d0cde3542025ca730446012c43e870f015b0314042404b88ae1dcc11388171e2a0dba01fc4c10cd219942cb85490e1e3b8a000c11f1bd200444678431241e00f45a7846d0fee4ddc44e889f06f229e49468e85049605fc0bc83f502ca1f8465f803f0c7617fc00086ef263e37ec57180130096266c63e837106de03f411381b30c321de2025c54d044a1bcc5f18b7f1c923022000ce8510e6349411280010e922d3c742896710e625bc4a289b91a4a1db46af8cd11efe01641b8836f079e0f34056819303b20b7c11c897d12fe25844bb8953229a042c7be816321060abc1034001969e3a14086887312de2574692876d1abe00047bf8f7d06e200dc0df8ba716e22cf40258bd4837f25bc6af84d50bbe479c33787831849058e3968a81218900fe08f8de90022233c218920f007a2d3c23687f726ee227c1bc8a79251a3a140bf81791d5e203465f94ab21c2044482186d310f617242e58085022a06cc0b1931f007e04aa0b1d3090d4500fe4b3887312de34c4543876d12e2089c647952b1cd20734a14403d913e0de453c8011251a483c08f8de9119e3abc21883f5101a1fdc3f08cbf003e097436e835303de00f42858817109e20c4026931f022216c4095803f0886091c22288eb17c62f643528efe82572e8c5e18bc917962f1c5e28bbf0d4e387a088c5fb21d61d8c771403f86a63a1401f40cd97562ebc8258ba526ca2daa01fc96710e610a469889b914822574692876d055a089c01c83cf079a0004a9592e504f607643de828503ea14bc295906f15022cc201ec8d504ba442400f83530dba3a1465f81ef0a16205c418931f10e625bc692876d12e20164901803d0886091c475809d0d4a3a6c5d5403d9d0a0d4c4398d251efe1db401e803f0cde2eb49728ca680b306fc5e0403f88522ef201ece8506a621cc6928f7f12ba00044b789710eda259c5208a1f1426044471583710c0e2b92008c11f101e27e402c884f0022220c12e88e911ce142c44f848d05da1b5418c80cd0db9004602c811f1bd2061440789f9194a32fc3fb9215002200f40668317007e0c2c53c897a807f03345a783530d9219b465f8879110a058c98f8e8512ce2a1c2d58272807b32fc08f87f7101e3294008904313f21b2402c8de9030a06040bd92150cda1f8401f812b061621e401e412b8cda04ac98f90430d92192c5dd8c2d18a222dc30f464ba63e1b2490f89291466187c5d88bb5170e2ecc3c28ebe8c3f24a4502916d128a334430f91d91d55187e4a28cd12ab213545c6892317e90a9660f8bab17fe2e4460a8c172ac63062095c31b1d0a28dca3d83ed07e2123422f82a3114e006408c913a807f32fc08f87f7101e3294008904313f21b2402c884f1bd206140bd866d110a1b8c693825b007e0c6417682eb05d2376434f90130dde21ec43e870f15f613b41a980c51e0e03f4095949f0c1228344ae9533063e3532095ce77022100fe1bc888520861b2424683b31dfa3a141a98111007e310c0958c0e807f3a141528e9b140a28346a789290eda15347319545007d15368918bb0854b2db45bd8b7f08a61bcc9668d3109da195a088cbab17fe2dd487782088023047c02c8857109e37a40c0817b101e27e46528cbf0fee19b440687e1110e227c44e830b06f218d40088fd9061e123477e8e8501860a94541811126d207b634f877303da090a152c3531d0a0a94237cba92a8a11ba152cb43054a2ec45da8bad1f062e9a152cb43263e0a942da82090a122dea152cc2718463094a5b8b9282232a0c2a68fb3002606cc30f811125621dca008c887113a18d4185811f101e27e465287f70cda004432582a503b9192e443889d0c6a0c2ca8642a5a43e19b40668e85169500463368cbf177630e46078c2d170a0c24557908303ba1a940084059823e203c4fc8ca5197e1fdc33682a50616016453c80cd1fb23a141a9864b12f607743528b4b1776303c18485930022406a5a5ccbf0c7e3cdc3558c33180631cc3798abe92f71b2482191db12f633ea325c11f0fee203c65289f9197e01640668353054a0c2c44f8e851fb229e41bc866d0fc2235412e8c95221207bc285881710624c7c4948873128a259c4ab89a9140a287469289bd1486284c0008f7f15ca1a948bf8c9b08860dc49b9952b25ca461c3de864b27212b961a9843b275a4fec15687bf006e4b94720809b012e1bb2285c8e90362239a0f7c0130daa20e46774059854a142c64a825d00b20c2c44e889f023e203c4fc87f7242a37a43f0863b0766546441c801304ba32fc4fc866d27862d0c652831d15ca07bc237cc07180a11bc5c741ef91aa442498f866d03de326c2348353169624a4aac9067135242920f7c6a5036207bc5a54c959fa2) (ReplayFast.packedGroup 6 0xbbe18e844d198e00043d382ee85eb005c12e8d4d197e00043bf87a70f36005c12e80c505ea0abe4d68cd7130a26a46e886f1171608c47d1820306fa0abc13142f584ba00043d3877f05be2e84177c8fd17290b7e4d68cd7130a26a46e886f104623e8c1019303055f14548a540c597e62e9c5c68bd517ea2ff418e820306fa08c42268fe1152626a43f08d371c42233200bc03d00021e6c3d38cbf002e49bc74280c517e62fb45df8bef17ea3e042dd88bb0de24812062c01724de00f4000879b0f4e32fc0628bc9182a308c61d9473135e25c454e8c2e818b005c93780010f361e9c0628bc317562f645c88abb182d031600b926f1d0a00043cd803d0f4e32fc0628bb3179630945f08d1f289e16ec45d83f7133612044e88949079a1bbc98f828320da1fdc3ee866d258d031665f80010f4e00f400b926f018a13dc3788fa317262e245c385bb1176387a062ca331a6e03142dd817f975a209c5e240c5947225c472c401780021e6c01e87a70efe32fc364801717fe30145f58b8f180e507411884f724a2282200bc0c5241e19b400083c1007a1b2400b811b0f361e9c3bf8cbf117a05fc57e8ab517e62e9c5f68b8d167a2f545fa8bf1063a0df411882b50de2135c15789a11336268c668898519ae25246af892306024a043d693f10fe50abe26b820313b2102c1a18f4d019e260c497417f818a483c33680010f361e9c3bf8cbf02fe2b245888b51176240fc5cb8c1517be30ec8b6837d09ee28145048a0d1bea353c69b8dfd19ae1db406b855b13b2346c8fb893482ff0314907866d00020f0401e86c90f361e9c3bf88bd09aa4bcc4fb89fd140236bc6688dfd1a4a0174a7c817f1cb23c7415a8b9082ff00046ba84d5007a1e6c3d3877f17662f845cc831d2192276465d87e10ffe153c84440c5807a1b24000879b0f4e1dfc65f8e85018a091c0bf8bc117862efc1568bca82ff1b240bf82af17de081e45d820682ff300445d817e855f1b241238e85055e1bc4156863917b10abe26a8e85176630945f08b991a3e513c45d8cbb07ee266c7858caf09021bbc98f87e1079a20ac8ac42ad8de213dc65b8e8d0cda41b41a94247979230545f98c3b28e6338472c40c580021e6c3d38cbf048e32fc00087a70f3600f436482a5208a081c36482a5208a08940628e1f2ab50a965dd8c4317a62fa45d08c4b20b20842123cb9717922f7c8b68c3b19c22132112cc1517862eac5ec8b910422305a103cbf3174e2efc5c68bd504222fd20bfcc0517822e3c6038ba904222f5a01ec0010f3652ac086401780021e9c1db879b197e089445088830f8a005c937817f040e272c7ae8b7726ca2f6a00bc6c9007a005c907866d048e2fac5b98b8f180e0ce45d442479e4223f435f4225844a18ea00bc247002e2f52123c6e71d0a00f41238b6b16e62db45b48b6f16fa17749f142479d0a1b9c74d8a051a6e347c3788a5519f24aec5c44225800222543cd87a70efe32fc9378e85044a1b740f7850b102e20ac98f8cf9048e2fbc6088b9316ee057c61242479d0a4c7c67c835303ba091c139cbc30b7604aa123cfe306a61114aa385bb257603349b2821116f908960fd82079eba08945f48b8b040e2f62112c22517fa307c5c28ba102be312a112ce85139616ec7af8522840f16ec792938e83f738cc61041dd982a1b9c2dd8c22837f28147ad417f939616ec79b416384b604440bf8163179105fe12d8111169e05fc5fe8bd3170a164c5d08c4b03270114569417fa456058e2da931f169e34c419293490cde0bd2088cb43185a308c5f78b9316ee2f146008f0f184903fe08f80ff175e15340888ba6823f2e6c5ca8b8d0de6044633794a281ff270410184dd17e101666118bef17262eb45bb89c1180100fe5d685b5175100f662c8baa802302340458848800303fc01e889d113e0de4000811f1bd200444678431251a483c3fb87e1197e00fc1db8635221201645dd8c4318a22f4c5f48bfd1d4a2e8202cce85197e007c36e835303de142c40b8831263e2d0c5688949128a24a4238899b19ae26a42228d1f1462346c7c08e972a2500fe01e889f113a000408f8de90022233c218928d007e18d41db403f807a227c1bc8011119e0fd49468001023e1fdc65f80ff143223546f481790862483c40687e12aaa3a14088803f00b225245d38bbf171a41945ea403f8b6200fc36441118de60bba02cc0592a9a1e44a5740ff80020044946803d113e047c6f488cf086229a444e40c591aa3532057c99f04062a0402591ee80b32e5447e8b8a80972e243c88bbe807b000408f8de90022233c7578431251a483c3fb87e1197e21dc4418885110e4ddc5a7803d295617dc2fd863716861f142638ccf0b5500f67428885263e220c9bb8887021a0a94364887312522514692876d1466334468f8b431f02346c394851d23b1000608f87f70022483c000888326ee4a347428cbf101e233c757803d110a4c7c443810d0d9225bc4b88967150e37a42188b4f208616aca0e923b0a2e09ca01ec88510ee17dc2fd88990c6e0134875801d201d000608f8011119e3abc946920f101a32fc00085b1022200042d8811f1bd200444678431241e00f43fb9377251a3a140bc880d007e0c240258b4b0c8a3cda025c04b0022483c946811f1bd2233c2188a79113e0de401e8b4f00021fdc40681790b62))))) (q (q (q (ReplayFast.packedGroup 6 0x5b40b181fb0449091e01e80010f3632fc377931f20da1fdc415908f0fad089612e803f007a00043cd87a70efe32fc00b8e850d4a33bc6df8817263e0d4c4a482251336277468f41fb82da058c12e88830bb200fc01e80010f361e9c3bf8cbf0b4e1b740f7850b102e20ac98f8353048e13542ef955915be27dc0fd8d1705523092123d067048d07ee2ec84d5060655643538e71064a2f2a0b6c163007e00f4000879b0f4e32fc5f98b8d17aa2fbc5fa86f102da2efc45d875a83271114698416d800209745f6803d17de1e9c65f922d17e21a9c00b416382c655445fe4163807a07ec0b68047169e0ab415784d500021e6c3d3816317d22e846258bd3170a3f8c0c94163855a05b415784d5008e00043cd87a70efe058c5c58be1177a40245b7416382da011c01e90450bb20ab4000879b055e00fc3d38cbf1fc6058c21a866d11fa0c0a156c16d055e011c01f803d00021e6c3bf8dbb057a410c15a8c1f18962f4c19282ac856b23f415a42bd97c22fa45ec8bbd064a1bc482286b926f50ad66188c130de213dc65b8a110cda10d461942af997e5552115cbb317322adc5be416d80021e6c0b680010f4e1dfc65f88bd04562f7c57c8b3917162e9426a823106fa0abc97082b4845732fc000877f0f4e1e6c01e8111002e18fc1158bbb0d562eba115c0010f4e13543bf8cbf117a08ac5d086ab172908ae18e8cbb04620b7c4268fe111c504466118b93184a30b45ed8bad063a08c415e403f807a00043cd87a70efe32fc43883630d920974184846d08de11c424b822b0b6a08c40888db71b762f6c01f82bd87060b7c7f04111845616d4000803d06c61b2412e879b0f4e32fc02c8047022108ae000803d06c632fc23786c904ba1e9c15e8bd704564764277c3a7098310b451188cc857b0c2447e8c0284570d8c00087a70f3600f424b8307157211c465f846f08da1b243bf8db708620e240228263130637441158edf1a4600fa115c03d06c630045808b4100021e9c2368cbf08de080c1c9879b092e11c4438886d0efe22f46e88d3712461cac19f834309a63b7c15e80d11ea22f04438886d0fe624d4525822b1285125e61285b5180d11c65f785b517d511be61185b5180911b65c985b5171d10c65b985b516ed10a6038806d0d3a529a1b1d26f0b6200f400087a7009e1e6c3bf8cbf1b4e0d8c31b840b061624dc2dd801718462fbc5c98bad184a18041be8e74881718dc65f88871b76228400b86a51b863da409485f70bf21a5c8d7436380021e6c65f877f0f4e49bc6d3803d06020c2c945913e86172f6460a8bed1722305c5e1884d05be4a2c5d5430190e221b42dd8bef17262ddc52a8c248257307c2dd8c2c818b005c6d38017063a0314000879b06160c04040803d0f4e1dfc65f812b06c619b481b82ef140a10a4a0e4363997e00043cd803d01020c740628017061604ac18087a70efe10c4423840b0ede416481b83628257115c0958bfd183e0ab4625412ba08a114c0954457aa8a303a218c31d08622e3c83c8c0688630c742148d4f0e364bcc822859288530c744f18a0529f248ec08f805d06fa331c9dd836f06e22b345fa8c4b0d6213cc304822d0452041c277440b997e00043bf87a70f3600f4040831d018a005c185866d08520c044239059081642242b88eeb08de114c218837d171a2e447438b9888633f5c1fa831d00021e9c027879b27760dc42b2910701fa031c88d83b30266125c0e28d6310c110a63f087f7108e0d4c205d35d08a60d8e5aa846e861700f4000879b0f4e32fc16d8f51119219b43f087f710aa110c71d83790766219a180c081002e00043cd87a7135226bc6e88d4f12e20c0416d8f51283a19b43f0811f0bbe248c26a8bf48603020400089a91ba235d44d78971135a37f469b8d4f0f36031418e8017007a1e9c3bf8cbf05de40dc7eb941d247619b41fa94f929e2047c896805d27e2413c2ef8eeb20be0df42569134818b0c7400b803d00021e6c65f888304ba369c51086c9018a26a417787f7105636fc7eb88e90a161b542cb842f20550bbe98f83531251047e5c68b911cb22e62062c25d007a005c6d386c900021e6c3d38a2118f6220c18e80810efe32fc44880c508861194009857d106e33942c885972ae20bd498f835312520bbc502837d283a047c5c942ef8d920c7452c93bb06de0dc49a4836302120bbca898c0685eb1fdc81542ef863a4c7c1a9892910e625144a4812b130628cc6928cd113ee481c92e90d7209e36943bd8b3f045a2e62062c25d007a369c36480010f361e9c5108883197e23ac474859f0daa212c428882b034a232c98f8353094219b44a48379076627dc62c9311161628f2040c017007a00043cd87a70efe32fc5d8903f172e2fcc61d823106fa0314621888304ba369c60a86c9180a13dc27381d5141a205c04040c5997e00043cd8c3b0f4e2e5c1be8231018a0dbc22184531dfa2f22062ccbf00021dfc3cd8c3b0f4e2e5c617803d18462fcc4d489ad135e353c66b89711d7e2a7461e90e520d6420c6024017997e005c12e955500021e6c00b825d018a05b65f08c4b00021e6c0b640c5997e00043d3879b002e097406288bd05ea35341778af916722e2c118837d25c22ef415a926f29250bbe00b825d05ea353400087a706f61e6c00b825d197e22f41778ba11db22134937859311c5) (ReplayFast.packedGroup 6 0x225a279c77504da218a0acc5d5003602340ac44ef811e4802088c33102211306251849b03463fda250cbaf185e2bdc5f844718e1e1c44042446d88da007c000931c88db000415a4459876a3aea22bcc1916fe41c4a9544299936375c87d840b88d2004a15ad00d056a313a1b1c3f128f60a8a17ad27913f2204c908422b8f4233aa02cc22b0002225c000822b25e2221c02c87a1113e0de42e7887b1a1207d42e685c500023c042d882f51706303418e8d5885eb17342e2822b00b2173c43d87a11a1207d4443889f06f20bd430b85d11d8a1de47ec836284bb30e4607825d18590d8e7d0910506c623d412ec25d17090d8e6188b7917e22e549a4878b063a01fa185cb95156e30ba13acbc116da2efc5c48ab7179101662e28001110e3f64929822b263217344438fd90b8a016400092530b6208ac557830b04ea0df4830430b910e3f642e2800124a616c41158aaf11ea2de45f88b951f9230ba17ac8871fb217342e28001045616c444e88a10f420de4557925300b209d447a82f4860739842ef85a316f509d69298275155d0bd6443889d0f42349c7db8c2e84eb4c6447a8fa116f22d1c5e341b9837219e4659895684570004051420796ee2dc48f48b7a814716c47d885cf0b9a171411580a304ea221c15e932f0bd218546df835306061e9c103889f263e0de41568f0127363a1417a8b8304122ee217ad57d1206560c17a8c2086070edc44f87a100b2494c758957d1e42560c7f1890305eb2d1c5d742bd8d9e20dc7b042b5916e30aa13ac2750d9e326a13ac27519350ab65eb8b6f174a4b445ed427584563ec443f887b110e1854368801311d22274450902104ea0eda152c8411086004a051c22b110e028c1db88a10c2a3f6a051cfb1110e1e7c0518a72845708ac36886cf18f6004a12ec31d09b908ae9338c9b08ca118c8a24225906e3952108c6cd1005081e38592e682ff44ac2ee8ba482db1e94740804d1cf9044619992cf246103fe2969276818b2aac4ad808183621b7436a403f8d4a36fa01ec31f12dd005e27b8f791cb1000601f803d00021e9c027879b197e0314112808124de05b449b801717de081c5df4017844a020400087a7197e013c062816d126e005c01e9067044a020400087a7197e013c062816d126e005c352879b24de03fc01f803d0efe0c2c0bf82a9102e33bc15286b9022105fe04080010f4e32fc02780c5044a05b449b926f007a28cc51d8d370eda05fc112808100021e9c65f804f018a05b449b80170f3649bc3538e348103089407f80c5010200f400087a70efe32fc6028beb18022e3c5eb86f104222ffc12e8dbb181e2ea416f9410844b03fc0628081007a00043d38cbf1b6e369c6028beb18022e3c5ff86f1042313dc7d18a3912e23b0a07fc08100021e6c6038da7010200043cd8c0724de2fd465f80c50f4e013c0b6893701fe0894625416d818a171420540ff810200043cd8c07018a00f43d3804f197e24dc9068016818b0204000879b018a03fc9458c0681ff031494580fe82c7114c69840ff818a011c040803f007a00043d38cbf180a2fac6008b8f16e62f0418386f1071222ec1928a551a622ffc12e8456818b020401f803d00021e6c3d3877f197e03fc062926f17d630045c78c0716e62ea48ec83070de20e4c022831d04c634b44c18b131a6e24a412e88b31c150316040803f007a00043cd8cbf02c62ecc5fa8c07227e03149068c4b1b4e08920b1ce8501fe020401f803d00021e9c3bf86f102c62fac6008b8f16e62ea45e091d9060e0e4c02288bb19e5058e000879b197e44fc07f86f11d0a00fc01e87a702c62e4c5c68b9116d22e2427b8105117639da0b1c0010f3632fc89f80ff0de23a1401f803d0462058c5f78bed177e2e9c5b8810511760df4902837282c700043cd8cbf227e03fc3788e8502c62dac52a8baa82c700043cd8cbf227e03fc3788e85007e00f43d3877f04060df40b18b7716da22ec1088da719f1058e118804514aa098c5e18ca9078e21ca07fc08100021e6c3d38cbf17622e5c5f98c3b180a2dec89f83391829020615680ff00021e6c0b185d9007e00f43d38cbf010208ac6db83b3208605b47a888cb1d0a19b47759045018a2ecc123d567174d08ae04082ad02c600fc000879b0f4e32fc11582471d0a0c7416d8f51174e19b478d4247997e00043d3879b007e0ab411580810de203fc2ec8aaf007a016445981631252091c519866d0cde40dc157cdcd17e1020615680ff007a32fc31f8080848f32fc000803f055a03fc3d385d9155e00f402c88b312de55646af8c73048e1aac04042ad8002058c3d38cbf09dd08ae61d822b17e9091e2ec84d50b462fbc8418ba682db203442a8d051b96128a07fc16300021e9c65f816d076613040008163144200f44418c7b01fe004c41b88e90bb210a4672859705ea0d4c123825d0d4a1e6c01f8e8512522814062845882db00043d38163144200f44418c7b01fe004c41b88e90bb210a4672859705ea0d4c12386a50b22097401f877f0c7622846c48379090e4c8c7428081119e1f84336850881ff00043d381631442220c2ec803f007a32fc28584651096214441588eb048e348c46583530d4a0694742866d01021284aac83790766016407f85a282c7058c12e888300021e9c65f816d245a005c35281fb91d6339423481ee82db)) (q (ReplayFast.packedGroup 6 0x162c8a582590a41270e4e18b9f07062f9a4e1d19513860e0c5ef49c3a32a1f8c1c18be2936b36ec60c8aaf186526268f98bb08b7f16fc5cf8389170516fe8ca838908b72dfc3f18b7a84eb0c941c587ca849b399c5e88c41189e20c400f930b056a1f84a8f8325049a09ce418885b0b2231fa126c79d0f362e7c818838b0f9616ec60e86cf1ec1069e44488310f2a432c7b58989049902ee05d81a7003102ee05d81a7003508b63ce92468323165c8bc404b94b60644139879b00962f044428d3d15662e8c4538d2117120ecc5e48b6d13822efa0c8c22d032108fe44289b4845b09cc3cd88852a7e296a0c8c04d00022f44139879b00962f044428bc70c7628dc5de8d3d174623d45e9801f10622f142da819104ea1c1430b8b631ee90646147823f25ba3f6a025c001009628c45de404b800209cc02587050f2e2b8c5b68adb174622147ec86e31a8e29441bc8bc3230e089c5e38931135e25c47ad8bc5003e2a4a025cadb17462f44299847515c62db41398885155a2bd45e4879b1fb2227c6a38bbf00962e249ce83791d0a2f0c0229187178e34b41138229045a33a45e686f30fc651ac3228a25145a16f42df8c7d1b8a244466688f51386064422d4ae38c6e349c1394adb95b60e9c52d4adb8dc609ca55cc6d701092ade31b89aa9507078410e4a7f8bc60da40914947a5f6251a139ca5b179609cc0af810d178a2f040008bd10cee14cc3d085b5178e2a0c5b68a7f0c76221c031889f17463a1455b837909ba1be40fa8f59179929fe1398bc715061e84559889d114e33ac44383a71eb9057e56d8b8904e62f2c3d08a7f19d6351c0af8bbf0c6e2f0c5d1833916d929fe55c8ba302bf09cc3d08bcb15b62e241188d4717862efc0d0878b09ee2db48c38389008a057c8a38bbd1302278469e82630a4221d453f4ab980022f4413987a117962b6c5c48ae31a8e2f0c2c28ab895c72f4c47b8bbc95b72b6c1d88a5a95b709cc5df87a5179634a44538d47110641f431b8bc317a62f1c02684f711fa3ad45de8abb844e0a3a53ec709010909ce55d8a93003e2f1453e80011e7a1e9c2998d4704e52846508892295772f2c5e48b890f0a2a4c00f8bc514fa2aec3188bc717862efc2dd86a715a308c450f494789ee16ec4f18a050c1e0954081894695772a4c4418a7d11420de45c48bc9179608c45e3800117a22efc4818bbd00fa36245b68ba3273a011419c85a51786131c0594ab996da0ce45df4a7d94fa2a4e5498bd2956f2adc5d14a93978e23d45494ab79d0a082253ecbc9021a2f145e0800117a219dc2998bbf09aa220c2da8bcb069a177c3f087e313ee2f346d789d11b7e20ac35288e90c9a53c4293937d14f92abe3538cb6952700045e84a83876600043d08bd11f3254f2451c637114529e65df8a9d178527563d287408ea721bc3a983728b5307f453091de86a729e41a9453397a2019c00f8b1e80f713644ea85a8801316d4456864f0c9a00240a4807b0a6529f636786d120b5158e2b185de94f3007c9bb4a738646033c1a14a6190d221b443890ba94b72ef451bc0011463560c5e84a23808247c21fdc325122224344a0930107f528860748880943f1bc400b4a19a556178232bc0250cad285e3c190088cbf32a432f41b981a606e2508c3891f3923262ff88c8815f092c05742df8f220b7a0e6c8b1039927762e38a5a939700747cb4937a93a3dfa2e7c5cf126d1f1641d87c492ff1be49ba46bf82ae48ca2e5cfb127f1172626293b284b7171c35f4161a752096a074c5c902c10216074808482a30544042415782ae021206fc0df0109038e071808481c30384042415d82ba021205cc0b9010905862e58084816b02d404240a5814a021200dc01b02c1045600d8114803300640b041138032044a08cc019023125ee35d810921b525de6158c370d4e30724bac33500ad254e2f5889c928742bc62b4937a072189a497c883006650d403248e39106357447388eb1082119403248cf986e2f9c0de8b82817f02fc08a46e98dd22f9a464d4290c1a3964ac8487f9fc62dbc1c48b8a90cf2f1c5ee8b7926ca304a428cbe117b22dbc5c58a7d17a9211e5918ff10109204e9838c069007315c5e88c1d173e3c945c147ffa3c630e23f9c6811cc1054e0a9808480cf019c7f98bd0866b0cd46ed47cb8f1e3d3a3e2c70d15b625d23d6c04105ed0dae43784f70b6a2814519836b0c1d1dbe07e89308dcf13dc2dd86cd8df2190485146bf81da1a442fb43338df228420d0c0ef075a18dc027813b1e6a35ec0d086bf1b76046449b833309c2442c6c5835c8d7f35ec1d686371e6a068463092e302311a8e2dd8e1e8d3b0c74378837d0f0a42b233fc1451919195e327864d02d212a4641464b8c9610941a389f91195192e4678699193d191618e8203220518fe230849c8c73221469082510f2e1c1431b8aa50c3f44cc8428a508c3b18dc4504617910a49aa283c01d0a0e48ba120c1b10481144e33784d50f22144a1ebc0ef07ad185661891151871181e3d383b115660c5c6ca808f2a3118061d585c7142e18dc077924b10f24e1c74c835c8bbb13b494a447190fa3acc23845d586fe2de22e8c8350d3d16ae530822300e20f422d3c79f0f9505662e381590cd64e7c96a45a38c6e15961da8e888a47043428ec8851fb2145228bcd930219145600f85098002) (ReplayFast.packedGroup 6 0xd82531c6a70d5e298a06dc0db000e508a585c87d25064542219c9f908662c2a53ec70b14f92c2e34c89f90006086c585835f10fa463c8a84b0b93f2086c34c80030be61d14a9b8a7c95f7222c7b088e908ce08f257bc905174902be0578dde95cb32c48e384e50bf12b8e0c183ee95b70b141f74ac9863a1b9a557cbe718922e7c3788cd9109928de9b28b82946331dc5c1837f1f0909ae3828797106244e4839826b2716385a4dac37d07122daa4d0cb8717262e3c5a38b68932b421c528498997de2e9c5f58b4716e1251e6138c0916fe2ed45cd8393168d24be26a87e325e6356c7fd48ef987a095c74348bf84ae19dc74348ab864a012a3b0c23119321d820c9c231032520fe0008c1c8b7f26344ca440b8816326a22dc0451466251a081c5bb0d76040c306436b8aea1d8a175ca5f057a24ba12bc36b0126095a12cc5850f4e0682126c8870c62362211ec6cf0479024e45e8093146e40c20afc5bb18d103e63c2831d04060cfc4d0899b19ae31f44f288d9198d024e175845b06d6024c45e88f5200e007c9858883117e03e498f824d13120e9c9d886310b7e16ec3538f9302be105c1978461107e0d6a126c8bd11ea401c4418fd9232a096400f930b05d6116c07c831d142a16fc19c88ab04990bae04988bd05d5024e46080f9263e22f4518810d261616d4477809304b21f8c26a8c450f060dac74f8a05136a2a7499f85bf0f4e3682477c45b11de262445e836b11ea401c9d88aad8c7628564418c7b057a473c03248ef81f228c445e810d261616d446188bf263e0c74477809c81f322f407c883115b503e645e80f915b5148e1db86e281f322f429190310f361f8442d836b100603e40254803910a10a42c88fac81f322f429190310f36221407c89891a7a095a3d7c831192516560ad8c748a4722f451b446f8b361654331424f906a103c34f41db8c0e148a07cc8bd01f21e6c1278a31021a076c985424f9206518445e824f08b60bae03e8ada849f22f41278a152615093e08d88bd1006093c18f889101f209640119195008a1e6c98f877f06760bac2df86310166131c8e480fd08de2bfc6a4934088df30f45888b5118761fa41188d2d12623e344d480d101922cec78241db81f21e6c98f8259117a200c127919508060c7c7858b470126116a07cc90328c222f4401824f232a0cec556845b01f2007c0ed930b08de16fc6a387ae955b22f456d8a5b87663e6250ac01f15b522ae3f18c4481f322f407c4803917a03e444189031fb251823d7cb47146111be1b5898904b20bae18f824d0fc62bfc6228fc5133509362dd8c3d18762a743208a0483b7220c1b588bd003e4c2c4c487e10f36076c418885b10ba1dcc3ba82eb09da163c1138013049a16fc199c6a71f29093641892dd155a389a0edc001049e1bbc0ed8c41173e2ee43b2833308de09342dec6371a4d09360ed800117720ccc3878711014a16f47fa8d7f049a0eda2dec001183a2e0c6208c4f0fce1f945dc8b9f15b22d84590824f0782401c9948803020a510c2de8fe51352244469b8e73126911be0008bb9063e31041e08c0d26fe1ebc5c1846f1e3d1ebe00087af1a962f9a3d7c00126fe2ee41e08aeb08df38144cd4333863e00045cf8c410dde093c3cd8bfb04e630348ff8f0b1c8a0ecc6d142738f36351a0edc001049e465413989890b7e0c7c201836b0dde1e6c6938d470c6a28c412c845b0d0245dc78589a303b6357c18142738bfe1c1419987e10e0a1e6c000888515b620c413992a503dd0cce1b58257920651820edc36b117a11bc00f80f991ea401a049c89103b6564c8ca8c3b046222f481881db18762d445648b11187a0ccc69b825706f20ecc1da83ad17be4dc48ca8989207e024c1a0959500d607dc06390070b62007c985846f149603e42fc85f702ca15d43504257866622f481881db187630f4571810d261611bc3208257182a221c50a8d85207d0cce45e9031066622f481881db2b262852199ca33135230ec98f83b3076a0eb45ef8b4328d2262440b941921aa447a12bc25903b630ec98f84f704ae28cc3ae877f2a2e2d0a12bd31f187a22ac12b8a3115c60eb4572425784b230ec27b81db263e30f445588bd0bb20434494930b2b262d0c19990071106345481f41db98764c7c61e87e90fd622ac5a88b11117a18d431b836b230a16fc518810d04b22abc2d984f72616095c52d8df5140a28240558d4f13de335c034864d0cae1ebc0ed8760942b22f48188ae3021a11bc61d931f232a08c450a90071f4a18d483385bf04b22d0c00b4a15987622f48188ae3021a11bc985931f232a28c461e88ab263609645a18a1513ca30545198dbb15cb40fc4944ae38c3a220c45e8adba00e23d41b54aaf8d5e419c00f9006955b11947d74a93864e3af24e1c5710b5d0dae4e18c2e849f093c8ca836b071640c251bd45111fe270e3f18c328b7f30643f18c1486d728dc12789c30b7e0de423686e31b6e096498f8b43034228c4086930b0cee1b8c08686c914b60c940258417132e334c60a8c3b1a9e0daa52dc6c92ab225bc26a897104ad28de127919506fa2622518cc090fc6301212ccbf70fc62fca12bd06722d9093e5cf824f06fa2ee2127cb9f0b7e0de41c5903103421b8c5a18c0d1b7631245fd8c1d09ee310496482591bc6093c12b8dd30cb109665198a391ba2))) (q (q (ReplayFast.packedGroup 6 0x19c459688c704061f845a887a11eb2432c6a384bf167e1b9c5a2455f8abe136626c8b648abf220c03e8fd916520e4c59644ff89ee20643ab44b191fe2d32256cd9f115e100c18f84b1118e13fc5ae88f30b0616d438d8b51095a2d442da892915c201e403b807500aa2a6402880531a9e1e5459f8e570c821bf489687f112222922256c4ff16ba22bc18f8d9f096223cc2c185b512521bbc20188c70fc21cfc26384ac89ff12c46a784ff169216d45a687f3120623d45948b3916ca0ecc59e8f0316a21e847cc44ff8c86160c26cc8f5169912c63408b4c895b353c2ef88f30b6a160a255c01f16110c4e25590f484ff15842af88c6842b12b432691710aa612c42c084d913a613fa001c003003e00040078517112d000e00f800f0a3a007c0018c4318961bc40079235062600043d38bfd21c21e0c3758997042a2eec13f8585112d09fe60f8b85009a0dfc082827f044e2bbc48e42158f4e180410a4997801e0eac52b46eb803e194e00780010bcf3f6444b42179fe202120bac79317f9000e00f86eb042e05d462b868f0d2a000c2f34217803e34d4329800e82eb1bac00f817510ea1c2c4cb800f021a48d43468135042e0c4c026827b0492023c17c85af1015265e45e898682eb007c375932d003e003c0ba810c8dd7007c375899723ba31524cbc01f001e1c143d28ae7112d05d691a869102e9261e00f933a8dd7007ca5f86e59b26003a329c7a51a6918260078ba1072a31522f3c10d18aa007c70791dc8b9313142e490c70cd1161e4b686d50cc513f627e85810b0e19320cbc91b126a259448884a9032d10462628187030638fc2a280ac8523007438a859884bb0b340c18072837720bc3ec82912619019e854835500cd02c6484808f20fd005e19a8880801f2e845fe80b1002e2e140078bbb0a1206ec70e825d041f0e9c37141bb970a2ff41a58ca88257031c263820e801f2e845fe8017170a011461c80b106760e4c0078c0f221246cc06a812b17d206f450c80010ffd04ae8848c0f183e2ff461c881118ae1fcc4fb8daf047e06ea007cba1002e2e141c98bfd008a02c460f800f18a2000462b812b18863874101946b144a28b45178c7d1b8a0f1c692826705fe225c082831d199a049419f8443213904ae007800118ae11b45d08017170a0e4c19d8bfd008a30e40588c1f0f4210443f08927112e563c0958339020a26a44d78c4b1b3e37144b888850e0a294409281231eb642640da80c7185a17b490e804b27021bac46344118f422e8400b8b8506762ff40588ca7189622143828a9714a2432c0f0821d05b30b1c1e8412b9742005c5c28393067602c460f8bfd0672041418e8c4b06e622143829130801f003c3838ba1002e2e1419d80b117fa1fd47ac8ac30fb220a4654400f9742005c5c2839317fa01145b28add164a310c70e82030002315c0958a2d130e268c4d8826704c61044113800f1246312c442879b19d1003e16c87ed0fde24d449c8999060a10348e8800f122104ae4b88bfd0162307c2f38653208604ac304465397fa2e8470e8017170a02c462185c704ba2e841018017170a0e4c5fe804501622214386879b110233a418d822704c6260463e8bbc8bcf13b427b934f189509766498c4a802f2e8400b81a117760df412e455789be25d212ec001112e417443b8652802f02c45fe8c1f1742303c88480010ffe225c12e87a1047e312c086878b046213dc8218017016e1be42638ded18a109760008c57183e2ff461c8e5313ee36bc6a581bb989604347fe418f81de2c2a058c0b101870004061412982524722061cdb7112d02c600085091976303c5d08bfd170a011462b87ff01620cec18e80d501861e840c7804b00ce155c5a584030e0a268c4cf8d5f14f6179c6fc88c6831f303c5c280d507121ffc61c8b6515ba0f041aa8c2d061242a412e9083143207d40ff89f7140206ec3728f5913a225748df864d18a2048c0c7852b225d02c62848cbb181e2e845dd8cd9061242a41d3888717fa018c3718c431c3a312c05886f10096105c4cb4cd982c20432667c1bd0732049265dc5c50c6232ec1398ccf0bf22c9c0598a7d0f424012667ccbb09c2137c318888727ca227265dc5c50c62221c65d8ccf252a18ac0d78cb1274d333e65d8ccf242e1a5c44b8cd38c62349c12680b2999f18c42ba8f891a4e49a265dccbb15cb17143188887252a18ac0d78ae4997713b45d08e1d188617143188cbb1776349c6258f39197f1a745194cbb8002093444b4cb38f42563a654cc4b194f1e2c6494c9f8fc2231a64cc0e30bed324e60f8c9310da32564388a549927307c08284f704623a2c7dd8a0d10de1db45de4c8f85861f6a646c1a90031211e1978847053e31e4741455780962e8462580b1183e155c2c28b8506722ff22abc04b117a0cec0588c1f174212f462587ff021a303c61685571dd6131c5fe94d30dce3142641c37d288e504c66345998fb21f742cc8546816f02dc8b84c7b910a33bc1208fbc87af304c6108baf07ae2de2630c8852b463e6262cc59b19dd2f061d988a2977b54ec60f436b8b8a18c47c4836b0bf12d8e06a8e5c96ab0e9c7cc4b4f93ee36bc31143d78b760dfc18e8f8482770eb431b813b07ad141e3cb85069697100c04e4b2390521f62589c7890c823b5a585c361043635842fc835b09be45421b0c35d1616) (ReplayFast.packedGroup 6 0x1f8412b882b040a149c1e988e923ae48fc7a043d3863e100c45789b71056081400f80a5088654e4a2382bd0a8214dc141851d10ea1662102c7db0fae0a0c43a8e7f0799036e0528d37080630d406d820507970e0454040db9b3e100c45783cb118e19ec33e8ac5161a007c2568a3f063e24d406d900b0de624a43238a4b05121f0206dcac51b3e100c45783cb118e19ec33e84ad126a253449c89911cde19dc0528c35161a26dc69b831f0f560e0468e834103fa036c52591d10ba90f2e45e80a527b634dc61a94fb172a0c5c5628b0d0e3212b44db88af08060c7c3f082570fde1fb4415924710c21e74799838118621f6c68e8e57050607f40c6d06f07a502964db8d9f115e100c052818d0796231c3f082570aa2240c2c0868791062f7c41580150a39160645783cb1b3e1544481818d014a100c46382570fc2220c18489b71056147400a8631261e351c2e28be10f4e1a745c54551831a02946cf8403115e0f2c46382570fc2220c18489b7185e20ac28e8631261e351c2e28c310f4e1a745ca43cb814a000c0c68ef711060c2469b83cb00fa3f641468d1d15fe188c3388b9287970c7c2018d3706120634441866d0dd6160445e818d00060c7c2018d370612220c33686eb13ea154480588c1014a12b451f88af0676205c418931f0d0e1ef43df81f30aaa0a24142817f07963ea44948e6f0b762c2476846eb8c623e2437588a08d0f000c0528d37063e0cec41394530d0b16ec0354581831a220c1e08cef010223a22a8c66d031a220c18480a5136e16046df882b1c2a23a422181b1288e0a0c2a892170daa165c3ef887b0e261c5407385fa8b0319b40c68309014a26dc2c045d5907a24a228ec51d11cd16064418dbf105623a422181b1288e0a0c3ed87350b2e485c0f7418d861206342c0800f0f4e563a184c18d0612175423cc00f0f4e11e445345d5800602944db8d9f115e100c45e88831e02231c3f082571b7e20ac47484430362511c14187d90fb61c4c2cb80650a8e159c9ac4309800602940c68d9f1a9e22bc20188bd07820c244418f01118e1f8412b85d51d6236fc4158015254a23a436a85910b2e46f481545d59a9e063405280030612367c20188af117a3c0446382571a6e175400a8635013a55f22eac403031a02946a78003061222f47808d9f115e231c3f08257110626dc6df882b0a3b23a422181b1288e1b5414185970fb50c266168c0f061219dc2c985de8007063400f800f0a3a02940c6801f00060f0408685c70b0217d48c5945c8b03063469b8637170a30e42c0800e814b063469b8757014a007c00785d5021a18dc61c8b850b030dfc68e890303ea16045f445d5814a007c0c6800f110a30e44818fe8848313841e840a5831a367c45784030fe2220c0528c210482231c48187e117b635dc5c987a1034e3e6461283b3142a2ddc608833917dd09060528ac11612100c457818d0eae1fc46108883095a34dc45e831f1e021a1c34286310c6e2fbc4fa8b7712060dfc8e88bdb1aee2e4c89a8339276a309461387970e0a2aac47181d7a0ae0902052c403115e06343ab87f1110634dc45e831f014a3c0433886310c6e2c345628c1316f22fc42dd837f1252347437781f503ae30c437c833920162e543fa89d483af16ec457831f125234dc1bf8d1d03ae07d4377840323a204143ab86310e3212b44db87490f2e385c26f9075044e24c44d78971161e040c8e983fb0e05029669b8403115e06343f88d9f118e1f8405287a11f321d041bc91ca814b1fcc6cf8403115e231c0c687570fe2220c38c84ad1a6e0c7c19d86ef0e0a1c243858707014a204c14683cb1a3a07d448e8a150baa24a42dd9109227a2c145c88c191ce6510248ec3b721bd204e31b8635221224a23f9cd9f080622bc46387e1031a1d5c3f888831a6e0c7c3d28d291aee09441bc957d1a3a02740fa8eb10e8218c437789290b7655e23f8cd9f117a003c3d29029118e225c3f087e3862e429c7ec4757831a32ca07bccc7046203da38ec3b11fb9175672b8b3b18763d64622428d867626d48a4418d851a23dc69b840311ea2f740c68c2f0c462a041be8b950f4e16142ea462383ea080c2c08b94831b23dc47a8bdd158a2c3414689b71a6e100c3d085851a8e2fc45bc8c131536114c082837f288e3f2c68e8e7323a2074c4d781f51b8a25c42c0862323a62e54488804512c60634092428d9a6e100c146810d27923e7c38e88f5185e185c1d991628e3b34dc146810d279223d444286e31fb20de457f8b94892f2dcc3ab8393171d0a3624b88d51b3e22bc20188bd1e02441446388f51f422c3456285b5051a30bc382871c8eaf100c18f83411a3a0cec57f90b123b1125e46a9105092e3e7c2da88f520be1bbc38ec5b50cee30bc6cf8403115e231c3f08d4f0f423d8c39f44979b3e22bc20188bd0eae2b346038b15184a204c24b88c7051b1f8c3f687ef095a26dc69b88af08060c7c82f91df0dea1c74837828d068a262a3abc8d5115e0c7c3788929220a16d47d046eb86f227ca300c70d164512b625685619672157e4818b4c895b12b45a084b116ba025404b8d371b3e22bc201831f0abe34740fa8581165a080c5a887a11a8e16145a28b290ac2041475394428b032acc3d383b1062e18dca1e456183ea01e403b807500aa01440298b650b06220c5a68fd9167a)) (q (ReplayFast.packedGroup 6 0x159e2b38b5d00020d2c2b0c56116c1159e1c58b3d0f260d640fa833d21f90d66029807900aa01dc028807503d212fc1ac8b310ace2d743298b610d0a19ec5a84685872a080c3c784151bba43f233dc56716ba19ec33fc793167919ee2b38b5d06b22cc41ca865316c21e543828099012a23cc4808b65167222244188e670eea2cd411383cb13060992329c3591662159c5ae8651872a014c03c805500ee014403a8ef9052a080c3c78601a1fa17564c28a6b0a49159e2b3858380022d822b3c3590ac32cc42af8b39012e026c5a688f516ca160c4188e670ce22cd437183cb0766281450e86ed16523d6c3528f6116890d661ac8b5d0aa32214000879b1a7a15845b044ad96ba0eb4371435986b20e6e2588b6086b312b40638095012e0e6c1b28b39085a0d641d28b29024e255c6e28d4f14da14945a8870518ca2d242a88b41112616d43bf92d28aa303c421992848a4b1e3c449439b86f20e6c1ac842d167112b61b28b390962493c5b0447996720d964828b4c83d311e41b284ad03d1145e0828124895b2d842b08087090b12c45ae41e9890a0d945b0852508f21c341258ce9194607a2242c82916620d945b084790e1a01e403b807500aa01440298517052a18042b384850baa089c2a8448587ea026404b8983130a12b44e78b3519da31e4221841b16720e3c242460180a6015403a807700f2014423c8517052a0d945b08879190233a467e84bb044e0cd42ea8b350796260a2b3c05300aa01d403b807900a211e428b829510522cc41b28b610e1a159c11385d5130627bc2568b3507e233f409e85270fb238543008155111222345a490a916ca2d142dd86b90ca9180670a81550ee117561018099012a09842d5c7911679159e23c836516c215466748525910a22245ae88f316c9145e3fa860086cb11e4125870d10521fdc3ec87d710ba216c1b282e90ace0c646828fd688f311e43cd838b16b911e623c879b16b911e623c877f013202547988a6b130a37f413282270efe1c3404a809b10521df48ad8b3c88f31e543bf870d10ee21e44428767111a2d745a28b3d0716014c02a807500ee01e402882950496025404d889314d629b44c28dfd1b8a481c87e852503ea131c26a8b4108f20d7c2fd921522ba1f5c3ec856b058601ca23cc097018e03bc5658b2885f30e8c6dc400f88f230e40078be900023d2a007c6e50a2e18dc026800f0a120ec418b828f0c0e0be46ca4517981e003c28485ab0c6a307c28b881118ae15446bb907d1775145e2d58635183e003c2848bfd181e310c00085170ffe410c65b8d4b189516ae31d88870ca507861d883170f4e0a3c241828103c216aa2a8c8bd0f4a563c18e88970aa21b9418b8fd907621fd4404843f1896221c98e8c510df22ff460f8c4b07620c5c27b85d50c0e0bec6ca45d5983e043488490431d19154645e87a50fc6225a1b7c2271ea60dba27fc0a526650f4e3c586f909fd0f2e45e80db014a4cea14dc6f11829090612b88c6840b2c7456a8c6e83a70a6c626418d8e0e327206dc01f014a26dc69b88af08060c7c06d83d3186a30bc1e58241031a30cc383882b040a1f6414183cd088616049c9418d848234dc201831f014a0f4c61a81d3172a0e541a080c71a3a07dc84988bd01b630bc1e58ac5161a007c28e84ad13de26dc6cf88af1676154446387e9031a41bc49483cf24c216c42da85bb0b86110c3da8c0318ba3c1432880d10d4a432c5bc88ed0c66453c41b8df11ee115465628b0d095a26dc18f867b0cfa24d4865855100d630c2120c3d303a62e5469b80a5186a0e5468e81f72126036c6178ac5161a007c28e88bd095a27bc4db8d9f115e100c18f87e10fea249c463900b02ca19ec59d893520de15441e7926100d624a4221868b0f763ebc352865483a702941e98c3501b630bc5628b0d003e147445e93db095a26dc69b8d9f115e100c18f87a3062e0904221846508c6511c6b991e1028a051c1c0857d1f9e34743f087f503a6231c8058b3b07f5090645e80a527b60c5c06d83d3185e1e8c69b8c350796007c28e84ad147e26dc6cf88af08060c7c19d8381068209043f087f51012231c805843f16760ebc5bc91d10baa23b44318fd10b5d17565628b0d102e20c441b8839186247844bf8d5303160a241fd4241862e1e8c9238fcf048220e48f08c03078633721e5c40303ea0f2a1e9c0a5003e147445e93db01b6367c4578403067623fc3388c3f118e1f841e985d5189a1c1c41587d9158619263d192468bab367c20188af014a007c28e8671118e23fc45e93db063e1fa43f58649014a007c28e831f0afa19fc22185d48cff029456a8b1d095a26dca238d73050e050c33f43d39b3e100c45780a5003e147433888c70fc2036c47f8c3f15aa2c7445e93db095a26dc18f83d3189a1fa4324857d0d0a110ca238d73050e050c0a2873a8d0b20dc47686cf2196306c3428c468c9354e42eacd7f0c92311c2ea88ea8c9335fc6238649107247143428c1a8c9335fc62388e90bab1a147a043d39b3e100c45780a5003e147433888c70fc2036c47f8c3f117a4f6c38383d310564e4c3eb85818b2e41fc3a242418f460c5c1208746831b26dc59d87b3031915463248a4b03a6498206dc01f014a036c28ecc2911fe308206dc719014a27bc4db8d9f115e100c45e831f27b6036c47f8671118e) (q (ReplayFast.packedGroup 6 0x2c4401c8035006e18d46dd8af1063a1594576837d0f22080c696408785020de41308b150f2e22141cd8af1063a29644d78dc5113a0a041bc8261162a1e5c01c8035006e18c431a8b0d16022ba47c6812501aa06f4578808715f10a061308b1504e2098458a8797110a36741408b0906aa2bd47228ae91602035418f8039006a00dc1bf8f8c8503098458a8b0d0f2e391457488851b3a2c0401a8037050228044ae839b15e203541bf8122873709841a58b148503098458a908304e30d2c578426184e20e6c1308b05050209c43bf8d471602221c01c8035006e227c44e8afd06f218d43c58ae915da3f9c57883ab863a316a138c261160a0a04443803900760eac37786f90de22c6458887f5090a1d7c40b87a11eb2217444f8271114a018c22644ad91d23d849ad823c889b351c39f8741277a2b0c3ed43ab875651d42428b1114761db451c858b050209845828035007612b41bc8a58875751d42428b111472162c1308b05050200d401d8af1089a0eac256cafd1b324474580444d95e251d451d8aed04c22c141408dbb15d21db41e38039006a00dc1c4844c890b28ec3b683c704c22c141408887007200d401b848515e23f9c57684ad089b098c0fa837306ea0c940258fdf15f211341758b24895b098458282811b762ba44438fe707122bb2242ca3b0eda09845828281110e29641bc837d1a522bb2215c42b16390a0658e828115f210ae4828b0c850309845828359164a222c140842b08f353fc11e442b84c22c141ac8b25111623aa140c261160a0d64592888b1456395213cc88b082e0cbc74884b9047904b610c83a3062e1e8c4ce828104f20f4c97f94ad009a04b46da43d387461e8c10c8317050226742158c970e124bac070804c873f18f43ae436594ca0cf663e8a5884c30cf458485bb006e00ec1cf83690c2628343b683d3164a220c1b2826108f22bb43c58afc88f3227c1bc8d8f14b22bc21cfcb1d073e0d921e9c365052a2c741cfc78715f90e6e588878315f90da63538b0c86cb2bf419e8b090b76098401a8037007635a49eb8a090df21bc46fe8b191622488c290435991f22c3219ec33d163a007c5928359164223ec6558af886b30cf458e801f11e62c9219ec01f164a0a56586800111ea2c82130c039006e00ec3bf82611622378451c8971052a2c2400f8b25161a1abc308429595fa00ec01c877f04c22c446f08a3912e22a74586426184c21e8458e4261912234d458485bb0efe00e401b803b1f7609843788b110f460e2c576426191263bd48cf4221963e22ec615421da2fe2eba04bc29f052e055c0a6853b00e5025604b80950fee233441487f70e1a1f5c67a8d04812f1fdc6918001187e232c1e48a0b1a0a1e8c1b6409580021fdc5fc88cd000210745e78cab00ee22ec8358c0b0b6a1fdc6918bb7063e135462386f12486556203cd12d020e2d3a03bc001185101d63a184b3131d016e7808c1d12ee303496480b680ab1e7c386883b110a1dcc62c8c7a80a73f645ee405180a22d742c1805116ba025c596855f16720ec43d38b4d11ea3e645b24051812e2cb459e8051043a2d0402d8b51169a241447f8b3916c2025418b88072399014659e8097165a01e403b807500aa014402987a3052a016c5a0821d969a241447f8b391b4e2d82021c87b008507a620e887905b63b9446640eb82a201ca04dccf524f5025647f91c116c1016e0758095013613543c6805b112504463c6889281d703ac1c38b3881d703ac1c08b3081d72d3404b8b2d013223fc5b04099885a372c6e44097812e2d7403a807700a601e4028805501d62cfc3c48099012a0e2c118833d04c9025e2c1855f167201d403b805300f2014402a80eb167e025c0888b31167a1e2c0f491c329f2131c6db8cd316522d0408680d5169238341b4802a83d301d403b805300f2014402a80eb167e04445988b3d0f1627a41e3807500ee014c03c805100aa03ac59f8099012a0df499a411180ea01dc029807900a201540758b3f0abe2ce459e8231022201d403b805300f2014402a80eb167e1e2c04c80950136018c441888716ca2d14a4d83d313d22d641e38f5903ea0982088c07500ee014c03c805100aa03ac59f82950de21e14118855f16722cf4088824d169a2d0408684d91692005412b851282232d14a4d84f7195a2782075c111166203ac029807900aa01dc028807503d212fc125835916ba087414a868516c219440f28220843b0d645ae821d100e0e6a10ec79502220d645ae80eb10fa092c86581e5043a01c42588d8d16c10d6608880010ac1044608884ad08f2044412584b123322d82088c55116ba19fc59481e901d60cbc1a983590636014c03c805500ee014403a84bf049612145b0928b1aca4a345a08ca511262d2453685b51b8a1f2c088879516a1044643c887d012a025c088851716890d661c5902516b903ae029805500ea01dc03c80510ace0a542d58b5d0f1e03ac59883950baa468a075c65316c2014c02a807500ee01e40288567052a16ac5ae878f06b207d43008365167232ac2168379073e380c59480ef01d635b2329c05300aa01d403b807900a2159c14a85ab16ba1e3c1ac81f503d212fc75b8a2f078e0e2c87e45ab83d2014c02a807500ee01e40288567052a0d640fa90250b56014c03c805500ee014403a84bf21fa260c6e88eb70b05) (ReplayFast.packedGroup 6 0x144102419780a2414201ac03500a2065a22dc03500a2116a1fdc03500a20fea07fc051006a03fa32bc03500a2195a1fcc05107f119ee01a80511981198e01a80511f81012601a80510091194e01a80511bcd05be028816e89c700d402884e28ca301444bc463f80a200d4888451980a2146231ec0512425188e01a8ed08c23014480a460b806a275a303c03525d9104e02884128c0300d485c45d580a200d475c45ab80a200d49804587806a01448374583806a014458b456d80a200d46d24567806a292a013c03500a2009a2b0c03500a22d6a15bc051006a0ada2afc051006a1cba2a8c03500a22b5a29ac05116ad14ce01a90f88a2f00d485944d980a242fa266c051006a44d225fc03500a21332005c035001512e601a8914896300d448644ab80a200d48464485806a2442226c03519110d6601a805118d90b6601a805112810b3e028803512790976028891a80bf014402f41db80a224ca0aac0511cdd054e01a8b5e829f00d40288e408073014466f4011910a043443b80110bea17dc97c80390182229c1d383b322c100e6442810d10ee00442fa85f728ae0f0497c84c702a60004441800f0fc203ec55982cf1fbe4cac47a931904ba188c617401182a600044438885021a220c43b889511320554429801122ea38f43348ff90daa06940d88f331092127442d818305a2245a008c887110a04340008153112a220c0aa88530c6e22646b7814f22c2076c008815b082e00e400984a3062a01cc29a85ad0af500464438885021a00040a9889511060554429887727ee47e4799801110b5076e4438885021a18dc0008153112a05544299161113221e40ed80712961076e3f08887110a043431b800102a62254441815510a6458444c8d6f029e076c5a1800f10ee01cc2b689dd0cc636e435281f504ba0b2e6248c1d17f64e246278f9b170509765a1931f10b20d6481a415590ee462c2c3943b0cc616448898fd110b60b2ca4b4153910a0434441887710ea14243d08585089a22640a985fb25f213846b7814f124e325c16c8072829f05e40aa814f1f86128c176847282a7113444c88830f42221c442810d0a12161443a85f10e7e4f443a18809124e054c12e877702fa36ac8ba91790939113644187a1110a0434284858510ee17d42fb88a725f20e9c8b0442b97ba298c5ec4137876604da0a9c885021a48d443b8153085619a497c856d28fd10ae4438885021a48d443b887501f6225444c899d08564e8c4298921016a161c80b8662885721e4270873d2451054e442810d10ea562c109842b0e724be426f8153163510ae43b887524fa1cfa0edc7a71566076c1d883170b0a36540268dfe877b181c55983b1062e20bc6ca43ab8f42249c58d43a589ee37d21cdcd5521562e5a1b4ceb71882303463b92c90e550d96890831990c24d6418c43599b521ca219ecaaf188109c61388c46852b3ef41f982818356444a138cbcf17ca1d6c5ce426198620ef46234221884647ec6b641bd864a2f3a079c0e112062e546178c332ad230c2070cbe117be2e2cab48be281771f7c2cb9002814b08842994037857a00da048c0bb0c55021e00f83a5082e0cbc6c3846100ba3f0c0e2801b003203841ad406998021a9c601405d882e18fa01dcb9f11fe2e5201cc45d1cda0ba424c4037a906004a01ac035164201a458e88ff161900d601b8af91b4e00d201bc069085500d601a8b2500d20d6458e4035960201a458e8261162a00e401a8037003e2c242da803b15da0174578808707162bf43c98ef11af2299c53281f51a9e367c63e85df0bc20dcc26384d5018e21ac18d832516222bd4382874501220d7c3f08c911641017601d8aed00d22c741ca8a5900762bb40348b1d072a1db45378ef115f900ee57e803b00ba2c141308b15111201a458e88310f1a2c44079823d11cd00ee0348b1d00762bc41c08365112500ee5808087003e2c242da8261162a22240348b1d006a00ec57e80a50bbe27f46fe85210efe1e345888705043220c403a9342810f007c584866f1619017600f8b09160201a458e85ff00ba28146a78087070e0e041c58af915e22bb457e80a5147a19b433b874d164102961308b15098e13547b38b10810f17fc02e8a0d0eda098458a8039006e1cc41ba406995fa01a40438b0504c22c5401a8037007600045908b0d052a2c9400f8ff5161216f41bc85bb06d22ba43058a05141a257409281bd15f20e9c7338af1014a2bd2034cb0d160209c458884d5010e2c142d9803700760004590806913ee36bc305911906d20a02138c27115d2021c130863916290a062558b2484e309c41bc82610dc62c52138c087160a2c041308b1505022c4413885b3006a00dc06a812312aa36bc8cf4281810e2c1458085b304c22c5401a803709aa29fc06a8af105024ea45764281960213540438b0504c22c5401a803b0f2214844f18d4f0dc228f2043c035006e00ec0438b1115fa0a04574833d15f20e6c576879107562c0426a852113d225746678b0c875709841398b1487370cf41408ae904c22c544428039006a00dc6c8879f15e2351c0bf83ab16010cf61308b1505020134043888503c20a045748261162a2bf40438b1115da0cf43188b0d16024a641078af0867b098458a88851b122bc40438afd16221e441408ae90726469419e89808503098458a8afd010e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x566270815888332f545d28b8b0f160d2c5f042c7858e2fc2208cbed0f16305a163c78b186109ae38280091fea20c413593430b1e13ca162c06d10160b1c64b42a39f161482105cc370c8630744bb93f5152a20c42769342834b03c49dc415b8e0e3b6c3a2415990121d1a098c20b05f1004600f808b02b6004400e813102b206941978f23036238f43478896834b0564008801d02b6171c0d2868f12da38f42e48539054649ec40788d0834b007c098889682b300442e3853f0a8a1c4c4b69235052e4f9c168923c8263004400e815b003e117c2ca8411026238f49f9868f0d1a10649af82c5057e06940e281590932126a29ecc4d07022ed224cd33b11360f420d2c45f02b604c471e868d26be14f49f941318822117c2ca8011003a056c2e381a50cb625b42e485390bf617d4151927f26be01b415f89ab0262126232dc1a508be056c91a868d26be14f615f8e388823117c008815b0b8e15144b690b5246a0a5c9af401182b6004471e868f27e6007c19a8f1723e9004600883350b8e06c40d7865b082225b2008c33502b602342e3934503620fcc35f81f10a7a0044440453d8b8e0cd404693450362196c00f922705b64cea208c15b07da47d429e83bf082201ca220c6691a690a8e00e808b0b8e48d4151896d0bf648f429c927b030649fc220466982b6022c2e3801100c219a491a93f312da06c437d85fb0e0614e42a280730546060c91e470380c225d435f46fb8b8e137c4ba92f88cd300440ad85c70cd2137c19a8975258a47d2334c5c7002201840ad866923ea21f419793d10f4a13ac3a282d115b519a600f845f0a111316262815d0cd11bae0de89488d9f30d460d93170d4e007c61446afa08e54245ce43bd92be05520f4c46103d10cce5328daf14d6335c0ddd4f50c1d002644180010012225a097d1b9184100264438001001230744419543001d00264418011000242a44439043110a04bc19d831d0d5e00246248c3703760ef45c193df009a030455d8332877b18dc7808c0d27be02dc954805b098e1be4a698c4e8377000400486af025e220c0088887110a2fec62485bb067642a482184f71b82310492c8ab3018100260978883001e002436783bd0dca23d45598b79172a16145f887a109ee06ea372c6370dc323d45bc41bb837630ba1dec12f06fe041436780090d5e16ec18e8883110e0044821800f110a23d43068a05141a01ac3b68c3306e60ef49a4469d8d3a26a2367c883001e22143014009825e1abc4418011000242a4443800f110a180c2dd831d2086003c64288f51f4248ec5f88a05125201ac37e80088d5f220c00882a98002003c1548c208d1323d4007412f802204bc610800111061a1600782a991ea30aa097c685074e16ec4418011000242a44439043001e221443c868911ea31245fd8e591412281c66b8a870d5e0aa446e8c4108863ba43d084171b66229c9d5849d025e35ba357c883110e004482188850002003c34488f518922fec72c8a0919ae205c9c486af055e1e2c11882cb1bc62e0c3d094d30fea096463390c110b51abe44280011892221c9ef801110f221d41de915500b51a260008883110e0044821800f110a21e443a8c3718622fc427b86891412283466b876d0d5e236430a882510461b3c1de91551e023e8465b8c2e8d9f30c427b8ac5055e4d247d1886f0dfa1bec1bb8109020e121416c46af910a30c40008883001e221c43c8875160e45541579349224d1a265f88c31293248ec12c8b788d0b220c00092f0897312e44b2467f975616ec5d64211a1161e9410846519f22301a2ebd2db0d2e27e4682909e85370a6c60b407997562e9c1658b6a8013353c6c089ef0d7219dc1e5802b0d1201e406b800b097227b44b280088a430acc30044c1889a0552165c78b05950eae0008bfa85771354688872705761942060c0c1173d0dd618084f706ea0ce449586f916fd0dd627b8b691736041437c8e76859713dc118810507123a2c7dd8a0d10de175a0ddc6f110ee1a74851412b863a0a340958b7116f62da427b86f1125504ae18e810502561bc443989290eda28141b9949904622e32095cb9706722fca060cc1d17f62e0c19c8bb88023221408680110eaa220c007887710ea14241de82af025618dc1d9858504b6013ca838e150376030400985f5038a54848a19234855f41845cf412b9106003c15788f516f22fc41c48887182604144428c31021a00444418509077a21e443a878b09ee011419c9147175e25544f08a4d074e048c29083ab02550abe4418509110e221408680110eaa21e443a8c49183a4ca45c1823117f61e2ca4c833914122ee466b8a4d0756378a008c887110a0434441800f000214242608ab3002231249949389189e2e7c37c82af18922fec3c582ca855f22146248ab3173e08c443b85850efe1e840d08759188232fc5dc401191062214443850909822acc086800f10ee23d46098c31172a4d241578a3314761db400888db03922de42c287a110b2096434e8bae839304141c4837480230abc66b8a89110a0044441800f11ea30cc30a8c31021a48d428483150d1a3c2423688dd039a110c025922502b610640e442af9106003c47a88850a12130455982ae8983220c4428011021a48d428483150d1a225444c863707a2485426040118002220c0088896840b4e2447b938c80a3) (ReplayFast.packedGroup 6 0xbac02583f7013909e600f80a3065a30342da8f01001225dc13c93f5140a353c79e825128b50cb63d2832d04d6007c051832d183a16ec4bb87a50ee20ec45f3800927ea31245028fe717720c7451b8bd1041a1904627432d8f4a351a13cc7a504d508be04584691e4507de19890b6839343fc00487050f2e36b2079c98d06b1032606780d7098102f600481fa80d310a4821403b917a1a9401d8009017a10ac44b89031b7e007c0fd8c2118264794619804b0b760ff406491170df207243bf87a70f422fc40278b9520ce095c45f8a5d00d204ecabe845b1ba2367c17780f310023b4c463832d099619f401341c992061a9406491170096002444f837903922ebc1e589a91c6a0ed468941c9920622f444b86a51b7e30cc37c801f184216ec8f280091b1e064c5ca40c9917a3f6c44b40bd8076002423a80bd001e23d4029803b017a003c47a8bf1117a0abc82181c9001234f498c822f158a0c741be80c906aa3e8411f804b185e31cc9c08aff0f2232bc25089a311821fb43f786f71abe1752064c8bd007602f400782af0012072469e931906fa0c7482188f5045e304c36186c1158a236c23a85c717822de402281051f9626a44d689af1a6e13fc4c28dc512e23eac02581250246474c00890ff0382032441a8969089a0b3c11481f705aa098c12187911ed64c52117cc13001230c40868bc11fb22de45f88339055d072601d80bd001e23d460986c30d82235c46d88bd208600243bf879b0f4e1e84618810d17e20abc583905d09ee28e451d8b790b161db4271822f039102f601d80090d4a02f47ed8c17044b23ac11288e6817b00ec3528c9b00761a9400481fb00960c9400f80a30d4e02f4618853f11c630cc00f80a300121b9c7ec8b94817b1a9423184651bae004a01dc8bd0d4a1b3c62e93db267623fc00f8c2123ca02f437d8c7f0d4a007c61085bb29061a2c926803b07020e2c5d7919b025a0c5c5f890670e9613dc3788013106e23b42308cd5064a09e431ece7714660d9c6f0403b8d4a4934345801f18421adc35d85bb158a224c5358cd70c7a4e4c3bb803b18660ccc19483270e9f08dc29a463d8886118431e832519a91d2e23283c28c7b299c5328e5718fa18f201dc6a529063ebc47687770d16205c41b8929002626a451981c514a600ec1c58760817b16ec47f91eb117a046c562838d017a0c9418e8cd5175e361c2308e67082e35bc476868b1b92205c01d80498f12012444940bd820a0e34a41874f0dde1ddc2218465199a004c4d7876d106e25c4537860f112613b43bf874b017a30c23bbcfaf27263d94345474f820a0e347c289291cee110c4d48a671f5e0dcc449874f0d151a165f88b071861134e26981548a07140c68545eb8d3237a2140ce1327b509e62dd91eb125104be1d380091b0e3a4413c82811d45028e6108001185646e42f58bad000230ac15480090eee2ddc3bc8c110146309c76a882b009623a406d84432a21028e2f58bad025e2e4c3bb8b770726028c6118203000230ac15486850de651ac5128a2f1a2e349468e804b1cce3a8c53b8c248ef3285415447779b6e028c6118bef055201f460084d500023c040978b930bd62eb41018685182239943788c250f3631822f5c00118560aa40518c230eee30942f58bef0ef22ddc03e8dbb18023c046088e87196e024c35288e28ef32fbc3bb8c25025e2e4c08d877918220c041654779855228542f5c5eb17b51dde0008c2b055230843cd8b55237103e6378837d01f11dd60388315052e0a449b047738f3620a442e4685825e2e4c0518c230f222fba03bc89100ee1a1235fd2170d7e3e22097c00900023f640978c2a8ee300241da88a28bd71dc42f58c2a8ebf002424145eb92063082106c70700121e943fa87410e7e083426f83351441028e61080a317b600044818c2a83ab07544ad419191d206443eb40a3801217ac0518063175917ae1548c7f0f2e1c1400481d70a731e5c5aa8d210e0a00246bb91bb0afe1d7c4ca8243166642642f5932683ab075c55540a38ee22fbc15480091aee2e4c61282310f16028c3fa88e3002a1a94608833909ee2ddc03e8c011e021b2405b81d5098e205c7518d1881471dc415a8c2506760c745f782a9001235dc3b9905d06ea304405186311a8e14e4059477385521e846758a152aea3e623b8c89100ed1d9e00483b321bd1d7e00487050f2e29443bc823d1c5d084680f82108eb71fd43d187d70b1a216a36dc6db06691d5e19792448eab023c04586d48e9b222400f92a50daa166c9748f550c091cf64448dd72a7223aa39dc95b15561184a9c85970b361f1236bcf550dad1ce621a922710561fdc4668d65030e3284211856b205640f47ea41bb90e221ac68b8daf03751cbe1c48cc68e17193c381c9ef140903fe143828501fd0ec61d88a4e8df72ddc3538b788d7f49948e4468f811a022c286801d049119a62ba843da35e2b92089c0090b8a18c457282eb0c5601c421e8113196238dc66d465b99de389c2c892be8b930cbc680910f19b516561188009198e3f8422189cd001d03be31b83ad01dd1516647902a8a7f2fbc3538bf08a73386c8e4920b1c6d148634b8ee713f113ce2e2918089c301c48ab418f810a17da077c0ef031e4ab407443f987f20f3a24cd0cd18450ea608293fd1eb5065e202819686c303bc1d4821906c1)) (q (ReplayFast.packedGroup 6 0xe3c5f8831d225230c43cd824e837305b431a8c312b260bac0258e35061226a20b1c8bd02c6225c0b6863882c71764a6f816d026f18ec11540d181a20d2c0688bdd23ca1764004810d1862028c6f785b50f42537c79e822b154a2e5443f863b05d6012c71a819307fa26a43778d9f193e2292068cbdd0bb222f4068810d1862028c6f7889717e230bc09285b50f0617646398ac51e7a2e546dd8b7924ea01141cc834d13fa06e43f687ef1bfa017c2574125982600ec65b40d18bb203447fa816d1a4e0eb431d40d18bb20582060c03b247501d65b88b7316f610c45bc80678cde559a02dcb7316f61bc410340598b6a2d8a02ac001004f0304013810d01a201546a58896804f009c06880550c6a4ca4060937f183a01646208bfb00ea2e7c3c88067181a0024780805b196e13b462481610f362ee43b28c81063a097a068c05918822fec0608c0d00ea2e7c5c189c11772015466c805918822fec0608c0d00ea2e7c5c189c117724b2402a8c570552225c78083a71e0627f466881611892196450b81f51b722f42013c02701a204942b28b9e824b0344013805500b2030460692c917f6019c620824b0f22013c092831d040604dc0b18be704be00243cd8ce9044e08fa12fcc41189e31dc8d38368847f0164620820306fa0c7402a8c570182019c7f089a9135a37444948985219231dc12f87e105fe1dca0b1c0d1004e0ecc8c9413780b23104101837d063a015462b80c1181a21b42da8a610e5630ac4d48a2f06aa3494025834315d641dc0638be701fa04da092cbb900aa0344060816081a300240688b9f024a36145dc41258182303402a810d055216d402c8c4118922fec033831d1e02559a068c0c1181a015408682a90b6a01646208c490de2009c62b92c900ce092c11880d117724cac1be816281a3002468a402780b2030460692c917f6310402a8b8301a22f9c4a18385047e312408686f10f060aa42da81250652099c02282310b4a09e40dc80270cea177c1a689fd0aba53a213cc52909e2278468b8fa284cf01640608c0d25922e0c11f8267177200246c28b9e824b01640608c0d25922fec1338055021a0aa42da8c4118921e0c378838518ae019c56c81251252559c4a480d3135219d45128fe10e5e08d415d42678182303406a831d024908fe02a80c1047e05845dc423f97062fec0608c0d00b231044e085a7173d03460688bfa824b01540608067181a01646208c49021a1bc415485b5236903460608c0d00b231040048ab31b122e7c4e08bb8818301645fd81250182015406886bf112e07963348cd2824b016462080d118921bc40608b83183a01d45cf8c950595034602c8c4100ea2e7c068879117f5044e2c1815481a31e6c00481131a7a2ee402c8c4104060c740608b8307121e6c56c80091a8e2fec60e8045020a34b489b822704520344674846d189e31dc0928a2f10e61cac3bd862309a504965c18c1d020a0c7419d838912ba0f1c692876d024a099c19f8e5b27b1030606081278f4e1dc2060c00920ba16f40d08be7173e3124118805518ae01646208bb91a860b7c5fd4077863a1a74663405980aa225c02c800900ee31243d08fd91a7a0cb203bc07f173e1c143cb805500ee0aa402c8c1d001230dc69e823f0b0a2ee452889b51706089c1d4407f80123f6203bc07f18921c1403b80090f422f045c18059183a01549948c571fb234f43718bb914a20de408282271fde3e5449884ed1e2641cc7678a87102e110477488dc80ff01dc00487a1178201647ec8d3d018101de02c823f021901663d0807500ee1c141a5807f00b2349c2838631131e186c0f286c680ff015406140778f4230dc02a8c5700ee18d483d93ca80ef2fec03a8b9f18921e2c02a80090f4230dc5c181131a7a351c5dc8231181a019c0868f01063a01fc03b85b503ea08247ac86f9189d044e02a889680eb015400485e680ab2fec0898c1d003e028c2dd89770012049c13c80751e7a310402a8c4927ea4f7c3c186f1113e283475083b50eda205c73f93d880ab09e479e8bb900ea007c0518113183a16ec6bf8055088611b422c831d146109e6093827906623f6c6bf8ff52a3e12347e8433196aa044c0048c49065b227c1d980c084f3049c0898c1d003e028c2dd897717ce093c62493f5140a28246fe8cd70dd234dc6a78113183a002444e8bfb173e1e2c9ef801f014616ec4bb8ad9154a2ee431b8f01181a4684760918d13b2395c1d2855b0191093e4188fdb0eaa196a093cbfb0226307400f80a30b7625dc3bf87a70f421e6c5cf8c4115a23122089ca1502da044c40b88371072004c11e8c9b08d2012c093877f0f4e1e8419e4127809628540b68c49022620ac62786f908da2f9c00f80a30012351c831889f1e0230340938b9f00ea4b244559558824f0de40c94113942a05b46248be717f6007c0048cef057a23a457d86d1047a110c02580a505da54643d387a1173e360c6208383135e0b7c3788dc517724dbc6dd84ed1706233c0898045024e064c60685db15a505b63cd88311a4e35fc67782bd0da21864127407582da01d41a58bb880eb1e9413c8e8117060ec45f3816d070a1c1400f80a3065a30342da8c371e02035418e84dd1aae07d41fb807517a21ebc767416d8f4a09e47408b83065a303400f83b117ce30dc0518c4902da2ee48418a011a4a) (ReplayFast.packedGroup 6 0x7bc2cb80750ff638543fc80e50fbe51c436b8b37025e48dc08ec3ad12062142072c87d0e2a1c4c4e380e5138a1724a8e40759b7e16442cb8009105623a479e87d70fb608ec38a82bf203a04bc18c405b829200bc0118f3d168600d401d801f014622b42da802b0d02002460b8c3b17ea3c0c49789f7188a36bc4e88dbf1056232432688e9075a149c0d881ef00b61f843eb87db04761bbc43e8715057e40741ec8dea80b701d4377911721ee3f5201ac02f00463cf40a4801f014600ac00480d31b76012c01a80151b7e20ac43f823d11d2110cac3813716ce22b42da823129b234c201ac023005e36ec069804b1e7a052400f80a3115a16d401586810bb200d45a1931f04ae0c9403a89671292016c1778a7b13ee26044d48a331206231c2f08405023a058c5c6411d864a08c41c4872f13ca1d741b9844f08a2162408e860104c901d661d8b990a262fd201ac023029200ac004806316ce00bc0118f3d1b760024031887f01a6012c19d801f014616d401580350dde007c05188ad00120c9409b8945032608c466b8419123e34c201ac7a100460024031802f1b76034c0258f3d0292007c05188ad0b6a00ac3408325006a07d43a184c70bbe55644fb86f900e900d643f85b5019604dc01a9438826f240c5c540cb864a260c4c0864100eb31f4a9740358f1608c413180452af9008e017803500462854274402380ea00bc09b83b1006a36dc146802b0bb20054065801f014622b42da868111220c7406980230096100c5a989a11312251c06b80cf0df252cc366955914ea266c278827f099904de03a8035005e007c01585d9117a08ac069863502fe240c15640cb829200ac5b38075006a0524017801f014636dc1d88b7d051a2d1c05bc0d3009501d603a8035029200bc00f80a30b6a00ac34080cb063a02da069c0091cf60af411e840a8197007c05188ad00121bbc98f80151b7e20ac352823d15f612b447482f3284e1f843ef88c70a4e46da05bc02f0292007c05188ad0b6a00ac3408967129226e453d89f71206032c0258403118e1f8412b80b71e061a1a065c2eb142a2f8205bc257002a2f5203ac035029200bc00f80a3115a16d4015868117662ec41758e85048d00d601a8149005e007c05188ad0b6a00ac3408075182a2eac14d831d129227dc7818bec80eb01d401a8149007600bc00f80a3115a16d40158681001202dc06580d3153a32dc502903f17be036c320804b1daa23ba069c8ad0b6a1a0445e8c3b17c20c7478184d513ee27ecaac89d114f61bbc79f864d10563b5429387d71dba327a065cbf5003e028c2da800917e62ad45ea80cb1fb22e32065c37d02cd02de5d98bb1196e2e9a03ac903005500d601a802f005601d43d08a5b2aed01d601a8075029200bc3d08a5b222d01d603a802b006a00ec017801f01461a0400480cb09ee02dc48184c704a21e84a698a5b17c62b245c540cb805600bc3d08a5b287101d601a802b0ece394201ac149007600bc00f80a3115a16d4015868100ea04dc5d98aa91756240c77681050a3628145068d4f13de1db42f085df0c9a032c2548553006a1c641d88b8705960e24118860b064e0dca01ac02f003e028c0158681115a00ec2da8075026e2eac7768a0513de19346a785df0aa6178406980cb1ba2240c28d8aa902922ecc0049529176224a47c98327006a3f645978b86826f01d42ec8149007600bc00f80a3115a16d40158681210627dc6d79429120610ec09b828d168e012c7518eed063a082437c8c62826f00bc00f80a300ea00ac84189f71b5e00ec2ec890308760ec409b81b98932305209bc02f003e028c03a802b210627dc6d7803b0d0222b42da814928521bc418e820880eb0524017801f014622b42ec8b7d16d60c7403a8137005e0ec4abe413796d62a845ba814916fa176401d802f003e028c45685b500561a045b4828d02ce04dc5bd4167863a32143788dc1040624a44a288731292556427d8983140a28cc6688d2513ee135c3588a7327e20ada0a4c79b029217640b3893f005d05a68dd823c82cf05b401741639e062e5a0a4c459005e1e6c67586e30c6a0ecc12741258f223892068cba701aa2dc2054c0a902d20522060c96106b100be344802b818200ac1d9800921be00bc5f88c2f01a217640868c311bde0492068c0c11a9600aa017c02b1b6e0302015c0c100562ebc1d385d916f22fc48f28ac50012018c3718fd9185e31cc5a1810d18622e540518def0de201142da927514060d344fb89fd03ea07e43f68dfd1fbe00bc294804b0c0e27c2015c04d0bb22de40608bf102c6003c01580a306aa012c201830912ae26a419d85d901460d54a4e804b01aa11d41bf809d153e41dc22990411336089c240828f15362e547068167229a07044b0896a8057058c00780c116f203542ec8bf123ca00242da802b01a227dc50087a11aee345c692831d069e25240fa86ef1eb21d0c4c789cb1b99058e06085d9003e028c2da80d1155a08aa068c04d16f22fc400481e10615030645e8bdd01a22ebc0608b7919ba225c1c8840d0bb2007c0518def0b6a0c746ab40c181a22ebc5ee8bf10bb20024a6f801f014616d40dc8c13040e058c128837b186203045ca84f7141a0c74366876d0b2a30ca103c5d901a22ebca6f81b9003e37bc5ee840d17e230bc0928c3108b230bc5d78bdd172a))) (q (q (ReplayFast.packedGroup 6 0x30a445d844315aa314c81d8967095500f661a93db244e007c614809b25160a047778bcf134a00cc46591c120da3abc8b3816b01061b3c01e8c7f03621d5423540838b8a17ec27287632b02020a0b5d28b003e30a46bf91d7007a222c96c823d11d500f65db8c471176306c2dd803d12e216ec062ce5917f100ce9458eef179e269434c85eb13f20b2416180c51afe311c0b58c4d0df200cc0c9c23b29d900ce9458d7f188e2edc18f801f185222ec9b3881710722fe41e8877f146a306c7a0803311d505ae415903d21a103164fc82cd05860b242f5869925163bbc4d283f5003e5474062882b0a8a43442618e30818b313422185eb0cda54749b580131cd606c463f80c5188e1be48cb8bb7179e0c7c00f8c2911762b54698827112ce089c255942b0d9e18cc2e28f48818b007c61485b10b76306c7a0862f0c5218cc2f683bb07a201347a1868f0e8a09dc3d4409ba44e007c9ed8c351eae03140bf86cf013611a42338013032205ac0f0928c82d7007c6148c4d116e302c2da8be5176e465c18e816b18fe16440f791670a9655620c8c46908ce004c41b87f7032633942cb81910fb5064e3fb88750fb206461ec88cc8137489c062817f0d9e007c7ab8c2927b62f9461a8d7f032221d49078193176e465c18e816b189a1fdc41588cd013633120b5cc471836302c2da8ad5116e1be40b5856d21b23a3450e847f0892112c50984f709f61bb4167811d2185064e913801f27b61ce40f04191818a489c6bf817f0d9e0f0400f8f5727b630d447488eb2226062c0d58d9b176e311c474882b189a1be400f8c29116e306c60585b517ca465c18e81f121b23a3423d8449142613ec8838359237e2584054417f91160af473d8013047a50d2062d22727b6081ca8e820d032603140e08c4d02fe064437c8c468383007c3fb882b0a1612b400987131c624df20c8d22703262f945e78bb707ee11140de801f185222ec60585b51eae30d456a8c4d0dd621cc4b389f7137a07020bfc17f1815031660581910189064e605922727b61ce40bf8192818b007c6148bcf1176302c2da81bd12ce1b3c60d8be5088a3d5c56a9197176e0fdc2b68c470956031462641918dde064462686f902fe311a0c8c7f710560644473420d840e54745e78be5088a06f4913801f185222ec60593db15aa222444588e11e82311c0c986cf232e15b437c86f1189a30fc1e487fd031a26942d792f4840f2f3c5f28445037a489c00f8c291176302c2da93db186a2b546bf91d7188e064c8cb8bb707ee07c47a0856d0df21bc437e8c4d187e18443fe9287031907c66bf8c47003e30a48eb8c0b15aa23ac47492d9006620ac60d8c4d0df215b20f7c8310f2a425a0f0c423065e35b4110915d02f6078c1e241938e72313462386f91816489c00f8c290b6a22dc9218c3517ca2b545e781bd0dd61114439896713ee26f40e083f5119a201c0c98c3e838316d445b83cf079a12ac0a18145028e0a1414382890d5212fa0c9cc0b1e062fe20bfcd7f08862224418850b18fe1a9400f92431852313461a8ad5179e06f436e846b081e0bb47b58c3f22ce2fe4a8c93950b6a144c78187e113f623341fa84aa82d7302c2da864082cf11949c94163843252820a4c4750002540a09bc8430479047e18e82e2823b14ac33a864c81b70ebc7e940b79a9e21b49a585df0bc20c4c26880c90e021bf46224077a9be008c5eb80770c622f6401d863717aa2f845ee833b0012007c05188ad0b762a7408f8a0517be036c3d0804b113e0edc18e820d00d62f8a03bcbd500462f5c5f08bdd001204745c594df003e08ac05188a117be22b41bc820300ee03845128a2f1b5e349454e8aff016e2f6203bc00911420de41158bdf17c236fc41586a511d2110c08f85c500ed047e5f0801f01461a8c5ec411d917a1e9c675889681cb0a7c74a8ecb052102f61658c3a813f2ed406a8b7e80eb12144f5405b9d8e381a01ac7050f2e002430f402b80121b7419b81ee804700bc01185d9001200d4015822b0f42027a015c035029200ec01780231e7a007c051802b1686016c03a931f01ca02f402540e584ae22b42da86810cbe0c947468c85129225bc27b8a2513ee25c44b98bf3171a51bc77080a70ce6157a05ec075006a00bc011801f0bb2002419780bd1cf6039414a88e9222606ac7918f551cf1039601a802f017a008c197812f1e7a007c03a825702924c7c02d85d90076028c45685b500561a0400488bd11ca3eb42c880e5039e3d5444081f1023a0d9440a90810a9e32341f883f5118e29ec53a89e713f6281c645896713a2177c8b6811f06522cbc32b411d80da107c6468d3881cb00d401780bd001223947d6859100460cbc1e0807500b600ec79e833b0292007c051802b01ca0aac038811d018e22a479589c710c1047612b931f1686176445685b50d0222f42f08c8b13ee27f45098a7b1a2e334432788c71a36244ca37890302d6104a072c035005e02f400488e51f5a16440d8844300460cbc097807504ae00ec79e8149003e028c456802b0d02176445e83192102047406380e51916220453d8717118e006c1fa8362823b087c011832f005e04bc0a4801f014616d4015811d06b9039600f85d9117a031c05c8c8b003629ec648836280eb00d401780231e7a052400f80a30b6a00ac2ec80091b7e20ac47484430362) (ReplayFast.packedGroup 6 0x1f7c17887dc835b039c15b8541112e11a4233806481cf0adc07480b901d6002419a801701ce1f541f881ad0c960b7c76585470b2e07ea0d6c64b0c620cd400480e9002e039c3ea83f1056e02e407582df1d96119c11e8f6f1ee1039e0d6846908ce004c16d800901d2005c19a82b701722bec473859105c60fc414b87cd01ce0b9c05681170c6e231418c42e78012038c2f785e881cf03a400482a9022e02b407380730af617c42f442e3835a192c23482db066a0adc07480b907b21f6c553921501ce0aa408b80ac835b0b6c00480e9002e0cd415b934705be20144fc82e3002606b497b80e7125a44341ec87da85c70bcca3d83470fb50b7e15b889685b70adc15284690a110ade07480b901d6110c004906b08c2009c00790a905b6005c15b86ef090e18746cc88f507ad0b6e10680091fe21c4c2a083e3105a1f7a15bc46101d6117c10680e900120cd44ba801707e21c3414b87cd0faa1f4415b80ad057e0dac08b42bf8012417215dc0e90572045c31b8f2905510ae631893a6856f0024073940d00e60aac2c8859b056e17bc15642b7801215ec2f882ad8b961b4a155cdc30b5a550205cc009065e3fc4155841727563a0c05c8ab88557011c00482ab10f603a47418421108e0a942348896855700241978ff1205a4c947bb8ab9015a06b415582a5055a0a5c1ec8cda855b27fc3ed91a9221d0a9615290f085571f544ff910f0ad615a42fd40eb8012171c81682ab0b8e083472185430d1a48d4335927f052e03ac1f8887d2a490aae00f864b112d039655380e4855303a431b8c98852b17d455b85fa851f012c5e74285801e315213fc52f0a56130213cc7f50e0e1f643eb8f3325e909de38a892484bf29f439b918884a31c4480c416b911231fc0b58d7e84771c248c7407580ea14c2112c8e919ea32d20c8c82b0fee23340c888e924f6109c43a8cf51fa908863a9860e82b720ac47488ed10c221d411d82210b5d028e0518c291842056c4828bda82b7028c12f815b184a30840518c2911f208946d38c2d0d9222240f481e11afe20c45e284650daa166c1278d3f26862e4c613835304a1093e18b879d1fa107a68dd88891bae46c20adc22504ee30ac0ad81e1014630a41278c2083c3107423081e911d623a488990d3109e3d420adc2771856056c6d38c0082b7028c614815b184607845d68e4f02b6308c5f784d514ca36bc5338d4f1842089460892f30dbe139a0adc1e1175a2f1418f82771856028c6148c21158209e460088f9185a4b6c40380370cda233460886c91a0a33d42ba815b184e0d4c37c896f125255644b88a330d5a2fbc3c384f72706132401c935484f309dc6d38c2a84ef028c28e421f882e0cbc1af835b0746087a0f0c1e1184e028c28e826718550786051851d03c230ac9cb8c2283c3028c61482250f56147461581e1251602645e283530d9209d45c94271896216aa01bc88b08f2222c92b8036844b30840518c2911f209c4616888b047a08920f0c2db1b4e0782138cc21014630a447c8c2d111653fa133c42d1fad091e051824704bf1474615422598fe0894612425184ea308a127c8f91859091e12380a31852241461042479b4e2f6a11fce95077e06ac0bc8018846751dc2cc40eb85f606c42cf8012812f0a7414b8097002614dc7b680ea844315cc726420d88ba15da103c333112507c618b83a30935058e1d18162831f03a40c740218022008419a815d07e645d414e801283df1c145118361252507564448f6a83831c3444481d4820f079435f4083917608c43c5872f071201144d489ad136e261466b83cf079a099497d8145050a1802002c03d0106313439d8c472a7221040028461037a2f3c2318443012a314c08386ef0de230fc3ad87f5173a1f643eb82831212165c2c68c83044a4c8c2e98bb6820f007c01e9539010631346cb873b188e118406ccbcf037a30a460d85bb0d9e22ec062c929140a0312041c005003e30a401e8461179e22ec0de95390afa1194231844308ea30d456a82bd18361b3c2dd81c10106369c629903b020e284c52084ab0ce6053c326864f0806101446180d90f7e14bc295814512522edc2c3815513660b3c4d48a05039e0b9c40e8f5b06f20e84623824b0e7a22242388a90820f007c61485bb08c22f3c45d81bd12cd036645d8407080a25bc12e89730a561932041c01f1852306c2dd803d0d9e11845e788bb037a54e42be8443186a2b546058f57125221cc4b789671d1a556450289730956129c30686b1023a19cc0a781070106252c4a782cf089a097411982b91275020e01e8c1b003e30a42dd86cf08c206f45e788bb125228143068107186a25bc4b986731abe373c2218ad51eae259c2558eff11aa11d404180d9151e100c48341c18f561bbc0e040839eae302c6148c1b0b761b3c45d8c3515aa24a44b789671dfe28146af8973095618346e7811d0ce6041c12e83ff01b1001601e80050dde020c62681c1a2ce1be4623873d111205ae3ca81d68107001401e848908c254e439d8841188e1bc461f87f502d5001601e848907ea007c6148461179e22eca9c8083189a365c4208c1b0b760014629903b02d61f8446386eb14e905ae4308f330a890016682842f000a14dc8154083807a54e415e801f1852306c2dd803d0d9e122423081bd179e54e441b80831a0a20349e7408387ea)) (q (ReplayFast.packedGroup 6 0x2ec2fc85fb0c9602fa05dc4db017601ca05fc00900de01b47f880570bda1a8429d86db0b3a20a428840b5801202e402b801700423fc419789ab0c9620ac004905d01234f34007406f82ba321a010c0090172015c00b8713205a01b4037818501da05f401080bf012101be00480b900ae005c03784b50fa6404c2fd406f80ae20ac004806d0172015c00b871300de18dc05f902d0fba05747f883dd280e003c36980b511a206246b181c3279902d62f681810db606cc2ce806480df002481680b900ae005c38987dd02ba01b42fb818100de024641586d30366358a037c06d00ae0454415800911420ecc284406d80ae02e400485c5205a01b4048806f02a2005a037c5c50c622c9c03780090e26137c25a84b315ca501c315862704b6173c087859f0db1024603680090b8a40b402b80b9012201cc15c80b50186005e19a8f27002d030e00485c500da024403982b900ae3fc438984db0a760cbc28194071356004c0878dc3026e030a05ac0b51fe21c4c29d83e0812301b400485c5205a18c405c8297012217d47c480eb017721f419a84b527cd024600480b90b8a18c40368091084a0a5c03880bb23ea0cd464386a08177002405c85c50c6201b40488425052e01c481683df01ce1a82048c29707d60fbc43e833527ce321c25d809080db1714318805701721f2494f83ef1c2a01b480980fa80af02e4004901101d202ec14b829d00ae21f419a80e30c6203e408b8073164e137c25985cf01862b9208bc5790c4103e63eb8c670a762c9c03940e38176038c02b83e907ba02e465e850881c702ec02b83e907ba0cd4197831b10fa002405c901102ba028c14e829701d241ac7518027001e42a401d86d301c618dc05f80f9018e17c44d5817d0366004c2a087d70db613b428287f51fb22d0c08b8bab182e30545c8829b1f0d03e6004805710fa02e480880e901760a5c0ae833507ba038c31b80bf1d461b4c1f4829d01f217ec09587d70a761504039843900c904ae05c901101d203e42fd800900ae21f405d829702ba0cd41ee832f01c618dc05f8ea30da641ac013803b2152003c1f4831b01460a743f087cf0af21b6c03984ed030206cc00985050fea3f645a181171756305c60a8b75172208c41018a10822f16ec74695290256180a07cc0b9202203a405d82970012057402b887d066a0f7407186371d461b4c83580270076003c1f4831b01460a7426d85ed096a12cc63380731fb2062412181c3224a004c2d0885709360de4aa185bb119207ec506876d06e623d49a440e3a0d6002407c84db18ce038c03985f70302227442a849e81f317d467f85790ad61f5a071c00909b6319c0398e1910aa227202bc0090172404405d815d053a03a47f88a2100ae1c343ea81ad07da038c15480f9031e17d42fb87630ade503435f850f00023b2c751828d0da616840d9806481f3192c3188027001202e480880bb02ba28843868ff1035a0fb41fa86ef01d2015c08b80ad1572371c751800f035e07ec5d58c17182a3f6407c41fb820a1b920d7c6310549045e31880090172404405d815d14421c347f880e3055206b41f683f50dde03a402b80fd022e06bc15540e3817206b41f683f500124044510870d0dde03a402b8ff10176057414b818713f201cc0fd80e3015a0ae407e8ea9055723c428482a5801e009c01d80a30172002463a8fd9263222b418e8291182e305407cc0f917210a462dd92bd0c19038e05d829d03f6019400480b92022057414b89f9035a0fb40c380730aea288438680e91fe22ae4a0680e30bde371c751828d036602cc369428d8012125445041fb801202e480880bb02ba0a5c4fc81ad07da061c0398a210faa1c340748ff1011a07ec55c940d0bde371c75182ab0b360ab20fdc0e9057602b20d6c0bb001202e48088a210e1a1f540748ff102ba0a7414b8151016a055c0398013057207ec2b881ac83f7002405c901114421c340748ff1016a02ec14b815100e60ae414e815700261f540ae85fb0ade06b628785a11f7a1b4a0aec29d052e004494d92350026165c8ba84c507d245aa05dc0b92022002405d80e710fa49b419a40e79fe205741f940bb8172404400480bb01ce03ae7f880b507e5039e07380bb01724044074887d065e0cd43ef84b50bea18dc4d5916115c5039e05d80b9202603ac70a9011121e1f64887927b24fe21f438980b51b8d02ee07380bb01d715e42b587da817702e407390130175039e05c901101d200242fd85570e6902ee039865d017201cc80880e910fa1c1c7da86a10e6a17ea05cc0e701720f9c00483e51fe202ec074815d016a05440d482a51c2a1f6c075854720fe15ac2fd40eba68e165c67740e7801202e41f280bb1fe20574074805702a202d41f383db041a4eac4168fd91c2a1cd43ba87db0d9617ea05dc00901720f947f883e7205a1c542e38c8d00de16641788009205a171405d84610b8e41ac854800f004e02e464683e5149a11d412385b1027a110c6808527208619545098f1311ea4c6482e805316f2304c18e828d199902ee05c83e7001240b42e383e51fe21c540d482a5200602ec6df93468173002407580b901ce40b414f8e83035a0a44826820d00023b2a0d6c0e71d0606b420d8e14835b039c7418347053e1c5400e80eb112e4cbc42080bb1b7d039e000800901ce3fc41f18713035a) (q (ReplayFast.packedGroup 6 0x6442683fd135208ac6cf82408033046c3188bdd0456041a00bc231002e00d408d8389120600643c5801c806b18c412589030456018403b8b6f03422e9200cc6310462007c05180110096046c1c4890300da0074022801917c64ec45da80b3079647244d4876e803b18c4008804b064a2f549d880b3174e47241e58a70803300d435f86310462092c00f80a30022012c00c881b04560b3c16c81e513262ac45ef91911306032c6e8856703f2038200cc8bd003e1afc2708231049600440258325269a28ec1e3876d04ca0dcc66382ff01fa110c6e18019047a007412282a710720bf201ac01100960c9416a881d089e08f42ee80f6802f007c05182310496004402588bb001230645f684110df2005c5d581a116ea0e24481804517b2018c12b806b00da00d4143881d25fa4bea036c325036e0404228814506e63c4c0ce4035859e0b644c9803480d725fc23b858b148900d65ec8abd046200440258325001246440318983182a37440358eb703f2159a00bc6f90462092c008804b064a0f2c1be8983135228cc4988cc70c5a50547d18237033201f427a82cf16ea264c0229190802300244488017002200d403680b9063a02ec05f8001004e008c06180c117fe305c60c8b9120ba08c4208837d17da2dd402288f5050a3a44751881722264d340c58a391476162c1e3876d08ee099415182628183030c05f8001004e02e401180bb063a004400b846d001203045cc8b8f20ba03945c640c1818602fc01a8001004e00ec01180bb0172004400b846d078200241be80e3188a301c82e8bf516fa0114069810501460c043388f5b140a28344f7895d0eda193c32681231f96047c0ca80a90a5a0302071c0b90002009c011831d002e038c1aa80a318121b9c5f540e3818602fc05c8001004e02ec18e8011002e11b4004905d01c62dc4072c0d306e9038e05f800920ba08c405c837d018600d40008027007602ec18e8011002e3e5419c825317ee01ac18080d3803e1a22061c0bf0002009c01180bb01720c7401a8011002e00246098c311866300c5ca86f920ba2fc452a8b78817f02e4036801100ee015205dc055017201b400880091fb201da05cc06d002200d40048001004e008c05c8bd917c22e942848bd70906007c0d08b8b06022f541658b6e817300d400080270076008c0088017001202e40978d3d001e3e843bf88f51f9a304c618861518662de47cd8bf0817300247ec8001004e008c008803526322ecc5d48b87003e01f433f807880df078c160406d80da11d4284801f0146004401a8001004e008c4818eb1222e304c5d785bb1e7a06845f88b9505962de2036c4750a12007c0518011006a005c004831d00020524013802312063ac46098c330b762fc403584f70dce28145ca8e8b03e655f202bc0f3051500d600080270046015c01a8011017201b46038b8f180a1e14037406d8172000401380d3001e23dc01a8d4700da1dfc0378bde81730004013802301a6003c0088017040a01b40f3406f8002009c06980231f42000401380d3001e23dc00b803504ae015c008931f08da0f046cc837900da2f8c5f080771716433c5d28ebf046236ec5198a3b16de374451f83c7008a1ca44ef87bf04ca07e416b83050b7e341a036c035002201866db810680af43840108d2b17ae300c06988fd001d00d601a800101a600be013802f1f41011e00080270087008c7584035801200d400e870909be010c07781350f42426a021c631006a171426f85f9164e1c240049325135500d62e2800900c200d200cc6310b8a006201ac5c5006a503431885f9066a002470d8d46806b18c42e2801100330024848401180221e5c00c8705008e01bc00481c90b8a010c4a990988023011c00c801708da0024000879b004e00d40078509263223d45e080111a8e015c18e8c33185e2de460980a30de6041414840658b7a148a008c019002220d42e390ff0f3601bc03288632a32163c277406580321b8c00885c70f3601bc1878315091a124c6618065246a11bc2e840359cce00d2023c20f008e01b205acb691eb62e42048c03b1e8a304a037cd9300dd023631885c5057210f42fc406f800201b601a889680d3281c2dd8f5b12ce1bcc5bf40578d4a01a200cc0190043008c02a401980aa008400c803580121e6c4188fdb14be3eb440192bf1fea218c2cd826d0d3d006600c8021804200d40008fa1004d00d6230857e80430084097816080432fac1aa86c91a562e3c00b8c0908da2ea401a8c050de61e44322809300a90066977800e802f005c0048001004e008c00c8ed51f410066000802700463ac400bc64b0172005c07483bf0b8e3a540bc8019011a04f411f82470b6201b402b802700de00844718e15141e003c01d88ad102e149c83f865514263c3447a882929a61a12037c0170b8e02e4074823f053e00243ab88eb012100861df8e9502f2039200bc057001240b400b802102ae358a010c017017200247f8871307d200843ee84b500de404c8af406f802e00247f883e90e2600843ee84b50a7640b4037832f052a192c35040219c2a015c00b814d1ac5005e004902d00ae02e400b8ff1065e00843e487c707de0b4490a80b509b6137c039935f0446060c67e882f109e212c2fb8249113e3a4c53440b58bf617d40c18ab68043002405c8057002e3fc48168021016a) (ReplayFast.packedGroup 6 0x40138019002a011c001824d00760e9c371802b0022012c0508016802b006400183a7008e002400a800100c634f424186e3004e36ec3bf810d004600ec3648c0517fe301c1838a1e802b008400080271f42006400480031b1200dc31d4003802a000c00c86e31a4e0ecc31d8a15005e000e00a80190022012c004804520ba00d400f8001001e009c47a86e32632304c5bc8379000626a4a2140358146005400c8d930012417402280350022012c000879b0dc6009c1bc803b00aa070412b8061175619fc5b5854d1dfe2ed2030c0a30022012c1e58a0500c201960488b7880c3004402583cb140a100c051802b0ce202d405781b880ab006400080270012417402280110096003c98c88f507962de4502809080a705a40f4404584e6005201ac015003200243cb8bc11a8e185c1bc80111d0a35dc3828a51044e00d40228053002a006400487971782351c30b8379002235dc3828a51044e012c44881d126720a14221853880a70064008804b13520f2c2eb8026808b2eac10e867f16d63fb474d40358012006400a87971aee351c3828a51044e185c1bc80110096007c000800f004e07444d483cb2631005600c80150002007c01a810d001241747ec8027001e011c74e931911ea0abc609833916f100d60868009003241746698d991a8e03743348034802b2244051802100a601845d48065008a1a9435586a9050a01546028019002a00ac008804b001200040138f010806024c6db8fd9118e31ac24b4055803200549a58c090022012c18f8c07008e11d41d88db7171e2dcc3c58001004e0c1c1e58403010628cc3ac844329f901160108061175201946038019005600440258009008a301400080271e02100c02a801504ae231c53d89e712463f645c74055804e1a2402940458042014c0308ba900ca301c02a8ba90146011c00c84750022012c1e5898313c628cc34480151b6e0ec44a38b73171e1e2c022839308ee0c1c11b806d04ca098c0ff860080cb0044025831f180e028c023802b0d922ffc8248e59140a190449483cb18121944108802680c3000400c889100c20a1403e806500a6028c008804b004e01a45d98c1716fa0f2c0df406980ca014c4488061050a006403e802700123f6405180470022012c00b85bb153a28141e58079170d0186030805280cb014c034806480c3000403040698c62006403e80b30d7e08ac33440538042224402985ff180630c40348017050901a603482bf003101a6008804b08a618c4a4e8baf008e00640048b7901661afc1bf91c90be603f404683710e3a26a44d683cb19ae009c8358dcc80a7028c0348021003200246018baf1862304c619905d16f201fc023801908ea0044025800900a600045ca80270796116a03fc01908ea00241638053172901a601080a3008e0064008804b18062ebc6188c1320d616ec013803b0796281472c4047808e2fac01183aa805f00040174047808e2fb431880691a4e005c5fa4069801e2fc447a83aa808f2fc400c800920ba011c008804b064a2e345b88105071201a40518349140a28343b6837304622fd4000802700320044025800907962e9c3cd8d3c80d3007c032c001001e018647a8026808f01fc00c40438796281201fc017182d00ae008804b112222ec45a80a3003e0a1200ec4f70b763a3200cc001004e008c7588001004e00643cd85091a8e00ec2de81c1007e007c051867100860044a13804b115e0194742826b03ba095c4638a7b00d255da00cc509008e00040138043007e0044025801f0146006431886372afe2d9c00b85bb09ee00ac06640198002009c01f801f014619c402380430022509c02588af001208ac67588a10f4e0de400c801d04ae231c53d8f130ed216eca0a40438002009c02180610276049c02740618ebe018205cc01f0145018605c8061007e00440258001004e00641928903222e2f8c37c8cf8817302e402340bb97c22f54ab38bde81730074284407786a2085a035c7bf01fe1ef2030c061007e01dc0358bd880ef05b42844061808e145403085a303410186030803f020a2dbc035c0011206009a030c0091b22028c01f8349141a1db4008804b112221fc192907706e21cc4142403f807e14240b68018807f00046098509003e028c2dd803f02360044013803b10cd00fe0008b79004e018401f8c31004616f4601406196f2009c0118127180500fe0138749002200fc4d48e34807f2de40118c030022012c1e58baf009e04ea015c01f014616ec008804b0002009c01d83cb22c90066000802700463ac400080270bfe142488b8017802e00ac00c40358c6217142fb921702521afa015c631000208ac675802700c21e9c5c589031729006600b800918262e440008fd92aee009a00bc0170d4a006401586311b864a5407e84ed0462092c008804b064a00241158df3263e2d0c1cf402b807620fa00cc03f002f005c00c801d802200246df882b0056365c13c88e90b8a18c411e82f305da1cd48a98b271c29006600b87ab0462092c008804b003e028c004847520d601f400a802716ea2fb4609841107120114036882b254a23a4ac284430afa4eec4d489ad0796261466b8bab04ca098c03182b3053618041728758802f015412580110096005c609801916f201f40d08e35175e0f2c4d440198c620044025801f014622ec08d86bf0cda))))) (q (q (q (ReplayFast.packedGroup 6 0x411c04840e18cce028a06fc66b014500060009140800b0004002409b8002026a01ec001007900ce000803281bb000414040d9800214f2069c001232d033600086ae8197000436740c580021baa061c0010bf9030600081bc80a3000402840bf8002098205ec00103a502d600091668167000471640b18002152a057c001206102b60009226814b000499e40a180024cea04bc001275d024e0009336812300045ce408d800230d2041c00115a901fe0008be480fb0004626407980020eea036c001077101a60008c5280c700045fc40618002306a02dc001181501560008bb6809b00045c0404b8002223a023c001188d00fe0008c3e806b00043d4402f84f60ebc026401f80024cec00ac001007e005423a93da802f43ac2fd40158002005401f800f1056007c051802f17ca30fc01b802b1836311c2dd86f1008e1f8470a804b006a005c5db8b9d0f0a1912025c00101b2311a023c001002a00fc0178c3f17ca00ac62386f1003e028c01b8c1b0b761b3c0078047037a0312023c001002a00fc0178c3f17ca00ac62386f1003e028c01b8c1b0b761b3c4158c532076003c76a803510ea2edc3eb831d0a4e25bc4b9864c807f20ac0c887f720da2334023842f007e3412023d06d008e1fdc0c8882b003e061c21b82c90586064c86887131c6248e2023c7f7032220ac6b288cd086a328401fc2250ad640aa017c00127b600fc0178015006e00ac01a804711fe2ee2023c01f014601160078e5f0d1651442dd86f11c9e0c7492a403f805e005400f80a3185e2f7401b802b186200d45d7831d007d00d64158ed510ea19742309011002a361c10f803502ee385201fc7811826003c01f402f802a003c00f80a3002200dc015802f1862304c6178bc70f020c9401fc02117e100be0088cd5005600dc00a800f003e028c72f868b11fe51442dd86a70de24f7ca0f402b806e20ac4448c7f1a7e4a9436a40218de216ec0af84f70041009e27b8206804324a431e40198002306c0e58bce802b0064015801510561fd413b87070fae025c00f84610c92361c9c984eb0b010066017802700420064383882b0fea1f5c00a801f014600fc3bf87950f463ccc02289090e8a15a49de802b272646f4991844311ce40bc03988792066224c5328c7d1b5e4eec2dd88c90df63f2c10e40458fea005417982e902b500fe3fa87070e8202c46f6402f8e0e20ac3fa87d7002a3ccc137870710561fd43eb8f33004e006400a87a3009e00ac9c993e902ce46f4991886112120a842488745023204e49de85f1026500ae41587070fea1f5c79992f50029009e00c870710561fd43eb8015003e165c3aa907f2a150086383882b0fea1f5c7998027003200045fc8527003e028c60d86cf0b7600846238e590e06008a013c0150fea20ac04a92f48047000400f80a3183616ec367800f18a640ec326402191124d0c3ca805a80331c1c41587f5111612b200ac7f50319003e00782b5003e4c72007c00f215220ac000800f21520294013802100321c4c3ec829d047a1f5c2cb86d508d214ec00a93db24fe32f200cc00f0042029485480230fae21d400c4023801e42a40528027002a0cd405188ad21ce08f435280231882165c36a84690002028c4568c53014a42a47df8c49005e393c01593da805f028c45688691451005600780a521522bec00780a5002a008401a8875004e06ac854802f0fb6165c36a40358fb2025c3eb402f87ce23a2013c00f21525304013402b9b0e2ee2013c00f215223b400080210fb2003c05280150fae025c14e80a3115a42a40118c4118a6110c234846107c6004c5f385410a6e0e1c119802b10ee222c4448c1d18921e047a9886b06e2333407e8027170500ae00788e72151009e06f80ac80470044011800f2152029423093928047003c05290a900421c1c3ec80150fae025c6c3859720fe192458140218fea000400780a3115a005445d80a5215200649ed8889189221e443b88751c2a118420d9393002e2bcc1f689bf138e123c0a88177202e0d7c263932a8033000476a93da802f118420d8317282e32f200ac00f014a404400790a9014a1184008c00127b5003e0008986801320e4009400380022b545e78c4d028e050c13f40018012000c0008483002e007c007801500220aba00ac017003e00540078001004e006400182590dc1004601182310042011c00b801f000600640048063002a0044126800f0096114c1d386e300560e24165829b1a61008e00b801f001e0004013801900060e9c37186028043005c00f800f0012000c2418001055e005c00f8015001e0004013801900060964370887110da005c00f8015008e003c00c8003049a00040138a552a85005e00c8003002a0004013824d0146005c00780210b76550a010c019002a000c12683a70dc6005c00780090002009c01d825909060044025802116fa2e647928c168043006400a8003049a005c0078001004e550c00b804709ee006400a8003049a003c0048001004e00ec031802b0022012c1928e8d11ea1bc461740178146006400183a70dc6005402382590012120c03180210b76005c5bd80bd172d008600c8015000609341d386e3007d005e00080270022012c00c801500060964126800909060c941d386e30076018c00b942916fa2e6460b8a05141a0e2408282ef0eda0dc44158e7e802f) (ReplayFast.packedGroup 6 0x2a0a089c4b71dc5042e003803f00660a143f080a582021c1444487952196041c41882131ef6090c0ab8dd9212a217a019c007007e00cc38288d50fc202843ca89c8805f0c5c0178356814700fc3cc8705139201a2019c7e100e2028c01980a481bf0274050403380fa011c37c800111aa016c458808d0b6a1aac77980a10066114c14740af80660282052c03d013a024a051c1430125015e17080568137171485040978f4608646b5825f0e8d017e094805e80e300f406087e11ea20c7402a8071010e0282038c871063621ac003803f011a1f8402680c1063a015420b809b012e19b421980a300e2029402840718fc2001c01f80c1063a015404d80970866028c18d915d02721f84003803f01820c7402a809b012e10cc051866d082e0134438886b011a01c42ba8f2f0ed6029609e80af00c2032c05240a3825e04ac039821b134e0a4c454823b0109025e060831d00aa1f846978097063a015406087e11a5e01a4026887110d6023433880a3006e361c03080cb027a02963858f5a8147030418e80550fc234bc050409b80b6023418e805501821f8404d8d2f00d21a0420b804d10e20c6c43580a501460d7c028813d015e0184065870b1dd902be01b80a0814b0c7402a87e11a5e025a051c05501ea361c050409b863a01543f0809b1a4601a204dc8bd026a025e05c80a080bf049c039405193fe51ec03740078e3202bc003828f0fc200ce7a8803c8017107411692a711a620cc4e140078e32056c03e8033050a22c405787e70fca1bcc04680830fc205a400386a501961aac35a86b302c201540858051133e025c04d8359050e259c37985b90b6e002c02f825d13da259462f814b024a291a005c5b70b721bcc2008345079a07f44dd800b148627b462f409b933e13640ed809b068a07f42994097933e22c4379882112ce43742dc816680a30154091807d1162020c4dc8a4100a20f340b684010225014602a81230782023403e8083050e0a241ac853309b2076c0b280d70802025c09e81410146037c0288127094a01cc2a495310b1a55c40528d5682db0f543e1813d0a4e037a0b3c08306b201440ed81fd0689001e03e8719015e00cc0ad8169000e05b209fc6f31de5042e223807f013b233446581271a09026e06b89fb133e17943928344800f1d2414288b10fce1f9437980830fc2114c0b38055000e026c14387b11de623742dc85b30a66145c5438a8512a225f40aa899f1e2626dc20090d7153602741be813f0472042c1bb409b800e015422985d911621bcc041809b02e2237440b881f104208b404880cd040605dc2008501068905de0ed815506b2145c4b3887313721db487183d482e32a1c54290dd136e00c422683cd08020552003c05508a6176445886f30106001c14481fd02e216d40bb8179045a026a0bcc091019a08a40ef904082ef205c41a88dd03162a1c542899f136e0d141de83d482e3114c4398ef3127600f440b8229045a02420b6c7e100fa1c64057803302b605a414280470002058445886f3039a2a1401889b7150e3c344cf84531de62a343f387e5010601540b6851702aa10041a28a9b079a1c8409f82871bca198c031416d8de60a240fe8235127505a61e080c082b71c64057805b0287369c01e4125937a0f52055c0c11e2102960528054807327bc4db8673028631c2019c719015e1f8401c805b1b4e384c01988ca8073023405c866f0e3216d403e88b7015e1f9c3f286f3010602ac40b8839106220dc01c8047002601847a086d1006e05fc475807f051e030422189292ab221cc4b3956714661c7c26789bd1426379476684fd0b0e0fe44ed40ab81561a947b080ca815717640558061006e026a055c08d017219bc2da86f30fc217fc0b38055024a011c65b80628073023405c866f00fa1f9c3f286f30bfe032c41c8837002600e405c85bb00fa22dc0418d4f13de24a40ad8ee10bbe46fc18d828f0156195c09e81cf045d00e638c808d017219bc2ec85bb00fa22dc05787e70de617fc06580390e3e28f4aac89f713a219348df81690276026a0b4c28f0656000a01cc831008e02e42ff80cb140a3e9c27c85bb0c1a095451988170de6020c01c8758824b023405c866f18fe35fc41887550362004c2c8806310b604943ce809082cf1f840b0d28b1a46026a0adc8b713de056c297864c82bb2f8c4828c3282b727bc49491bf0656161a0abc8452686166c7d74151975e054457b805482a32ebc02a80b911aa00545da88b711fe2ee46d3813b006e2ea48848ba31d0a2eac10e866f174e50845d9883118fe46ec3a68bb10a9a528a0a6c387070602420a4c86f0375051e3cc81ee819322dc064413b806e0782087c88d021d04e632186a08037190c00d41358c861a6a099c6431ea9028e33280a2825f1a34051412b8d22028a094c6950145049e34980a28247173405140218f06008208fc8b907f501ae45b806a823b18fc6ab40498716012208dc5d90605023e047851e823322e413a407b8ab201ea064c5b50239009601280c8805300a432941178e26140a08ac7050f59043e38792ca821b22dc4bf410790620752059c0150165040638282f681ff493404640fda8a200fa07dc171051d03e666a828e81ef1a2c02340f39cbe0182077d3eb007d03b6a22805a81d74e6414240e9a56a0182073d027050903968cd809081c7)) (q (ReplayFast.packedGroup 6 0x55644398b8b098e34943d18e4680f32414040807900fe013c05691c10cda34ec1fa8807002a00340a880d30172028c53388930efe1e1c5fb85b5116e1be4aac8873098e3494a9187468147020403c807f015a02e42da80150c8230ca040c0ad001a0c740a8407f80da30c203cc017180501b602780ad0e0a05aa027c03d015a0054027800d015a054405c88d5002e01fc03680ad0172005c46a800d02a2013c03f80bb0b6a034c03c8a67263e24a40bf8e8480ff442405180d300f2299c98f906880f3052c03c404f815a01fc027806d82fe0d4a027c0ad017201fc05d85b5111200340698151002e35fc4188c7f02fe049415e850b1d0a01b4207839b009e224c5338d4f1a6e24a49db86190c4a45cc49b866f023501fe05680b9014601fc04040a3916e057203fc0ad001a034c444807f0dde21bc6bf8c7f08861af40eb8cb90efe0dba03fc017015a2354884800d01a6054405c8d7f106231fc22186bd0b360c7449480e913521dfc94e40359252299c7f58892801b00f40568015015a00d405c80bb0b6a02940ae80bf251a35946be8d3b100e03ec650800d0ae2028c9ea807f0efe224c0a68a66829f30cc6188bc7029b0c9432040a5815a00d440380a48177005ca2a4035815a005401a805102ba02b4946866d0172005c45b80fb28aa16d40a68119064a2e2c09280ba829b02b405c801728aa16d407d88b70de624141c38119064a2e54494812514ce052eab280be80a34a34211832f1ace37a48ae817b00a102a62da8d4f13de178405491be82733ab409c4145840622dc2da86f311261f2c5338321064637446a7877b0e5604d401441438b6a353c69b89ef20be178c54080c907fe00ca09fc8932742299c3368d372356234a09cc77b02a904d62da8679278d04be3f08de90e521c9c0b28560824f1bcc4948a6702222ff2089c807021f1e5438288df1515037e01c8ed681bb16d408c40c3804a0d0a00bc017015f00540564079807a00d65ef8905185d005e94580ad0172054400b82f506a600f40ae80d301f603748e080af024e201c18f8521017e1dfc37c80e8802f00f494580ad02a202e4069815d24de22dc07d831f021e02fc98f8d0301d24a2c06e926f134a0af42d7888b0b8a005c46589f90a420b34164803510c220e411e801311d6037c18886330d1e01e496b40178bd63abc00b84f30226030a074c15f01d1043e0568d7f18fe06c441888892516037493789a501021b7423585af081e4d6408785eb1d5e005a093c807024d02be3828807015d04ae53c8bca824f222c2e291c11a760af44fc8697059a0b242d7823b10c2143441c823d1ee6004a057ca97015d044e3b18112824b31fc41880810f3a2cac11e830d2a3102064448d7f010231fa077cc2f0f1a2fc2076cbfd0f1a310a075cb6d1eb62f0a070c6a70d56307a00bc5c5002d037e6658f4880ff053414c807e81b3066c93840cd96fe027c1cb8ac680d7016c2da88b70f56001c041894512ce3bcc5218a1308aa1efc0358679029d02ae055828e815f1e546c640a38f464c4a042d151251e0212038c1c5062e21941e88a530ae206c40d480e08073049c01c80b901be034a01cc12f0072034c0668071024e028c034809501b202bc45b8055063a04ac09780390196034c0668071024e028c034809501b202bc45b80610b76015418e822d0016205c418828f1e2203aa057c069012a0c5c05a86f90f46011c54581231f9e4e12051c12f01460a3c06980cd00e2049c02a831d007222b404d80ae814704bc01c806101a60334038812700aa0c74456809b01d61ae42dd83cb140a28cc542845311ba205c11692470c92018c023877f01de13dc378875d06ce184a04dc317002a1d2c00487a30f3a02d4095403981a600dc09780d300720254050403981d604bc09380cd01a600e4046809b001623d4034409b81a603340388127007208b409280eb025e0a3c229837901a603340388127007202343ce80d911620c5c02a831d045a21941e88a530946205c41a8f330ade4c142b881b10352026c45e80e101da028c35585b5027d00e60758139026a034c0978069051e033418b812700e20de401c84a3093607140a04039825e0234069806901b2011c0758001000e020c09383f5013a114c37c88b10d56073454289b7147e00e454d814500d505062458d4108e6234c4e19358827304bc06980cd062e0de409c8e3b00d104e60758135917a024a097c38102a23ffc5dd412780e2033406980db024e0e040a887331775049e06980cd00e20de40938055063a04d4097805a826b049c0388139002a02d404680d3019a036c03480b90ce204d402a831d001e2afa09cc0d3019a01c406d80a0826b049c1bc80cd00e2034c0588055063a04ba06dc31701b504be18b812f01b60282097c0b9002a369c00280b5001e10fc24d9305006e399c095c01d008d04a649381c708361272093c0cd01a60c5c4038809024e024c075412786f205441c08005087d002618b92471f9e0022092c1c51069048e18b91ad01b720346f48d0501b5038e19d839501c501c6879805506fe0132019c6ff0e020092003c07d000e011c37c8033050a02e445b8071007a00dc00e410b8cde16d4104401d8196018c00e8060800f001c01f870500660a1444487e102161e54865810710624d0c091858f2129048e162885f04d2) (ReplayFast.packedGroup 6 0x7a46bf88310886119436a859b03da1dfc4498a6714ca24a463e8df7276d0066931931f18d1005e00b802500da003401c800b08ea22f407080591886307c56e8bbb1742039c607804f0a4a0c74101866f0fee299c53293a1023a380400c8dd11a9e34dc6d784d721d213540b980a7078205bc551815280b323e400bc0250072002c6178ac5172a304c8f58baf18061e3c2928203028a0c745338a65217630cc69b85a91b5e1bd48f680150fee25ec1fa8c390032234c35c83c10cda005a012c02500a600e4005805918862e8460785250cde16d4533859325bd016647c8024809f310c6288bbb17420514607402580a6003401c800b185e2e545d78c03009e30cc3fb8f510049013e3c781448003011c00086f900d500c60a88030806b2c4c0878c30806323e45dd402d805e201c014805f0016044c016402f801a002c1e4906d06da3412016c0e311f231445d084bd181e312c2da8b1280533d44006402581c600946218c391742039c5e984bd181e22ec33785b50a4a299c6a78d3723be1c6c16e8135225a42f4014402591f22f1c18f80e311f222d46178b9518061e3c101852514ce37446a78d3714c2477c4948343217a435c53986f50052158c012401980da002c00c8c43183e2b7461c8bbb0c12303c5d080e717a612f435382030cde149409f88bb1c02299c53284d501ae033c4f790bb0e3636bc33d8214803323e45e38baf063e002c07188f9116a30bc5ca8c1326f2300c3c782030a4a04fc533831309ae34dc8ef90bd0185002e006800b100e1e8c8d6831700b1002e005800d005a00bc00c8061183e30545d580b90276369c00a835317fe43bc7648bec8033002c02f80310b76003401680390032013c09d8e8506a600d40f48d7f049e45e201ad31f0069013e00c80390016017c01885bb188631445dd831d116e049a00cc00b00be00c42dd802d001a0a14065807d016a015409d88b7063a006406d809a806300340168da7002a02cc6078c431872312c33780e1196e2ff2005c00b005a00c447c8c128063002c02f80bb116600c42dd80a90de623e446a804f175e0c7401c800b1252299c0778892809f003418b842d074637240f88ce71c76068c6f481408063002c018809f11f230c2018c00d1b4e027c133800b005a017c036804f006234aa027c8b300723a1423e80ba8017003404a803f016a015c0388047005a018402d85b3001a025403e8083011a032c0058817045a036c044804d00aa3bfc28c400b805a032c038804700c2016c2d9800d012a01f445880070156014402780db001501c6016806100b616cc006809500fa22c40038819019602ac7a8805101b6013a02bcda70019013e02a8039116201840268105063a016c06a85b3125221cc7c2804f140a349406c8453161e2b3c1a082b100ad00b60068317005e00b440387a3235a016640383d10ae24702017c099001900b60068da7005e014c006802d01b6016498f807118720a146218bfd181e164c7f5807480cf16d4033407598a22eec56e8285001a00e4449831d14ce37446a7877b1a223ab40fe85d50cda1a0ca36813906a6145c494407180e23e3c006802d01b601c4017800d00620272038c02f00b200b4003807d011a011c02d803f001a036c03180b10f063fec5168d5f1992027202cc02d005e014c00680951fd601640388c3918862ff46078cc91a9e037a038c02f005a0164006809500623e3a02cc00d01b60272018c8b311f230bc5d78c3117e21bc4764402d805e014c006802d050a2eec6218bfd181e164c5c28c4b1fd637542048751072e03543788a670b7219b4038402d805e020402c80751f1e3ffc05d802f1fd600e44498a671ba2353c98f800d013a1f84097802d116200c203ad31f010600fc02a806300b602c4003807d009a011c00087831ff62d8c45880d51d1e289451685b90b6e13d468b8cf71abe242c3df87bd21da07642aa807480b30204017807f263e00fc02a806300b6001c02680470f060162040c00d0fee0274017800d012a01fe7c78feb0072224c5338d4f116616d403f8929207e02945d78cc9174d01fea9480810de201fa038cdd11a6e04bca6888d280a700dc006402f801a369c0068053005e3f1c017800d062e1e7401c809f00a6028c06d8123001608b47998e8506a6205c41a80710786110c0668bbb18862ff462886f31d9103361a980bb0b6a02a437989291de6299c08886c4815323e461940a3801a027c029805f0b6a02a45dd8c4317fa314405188b71d91017e02f800c815302a405dc8f9185d02a62da80a31ffe029645980390b6a0c7476480d10e4500be006879d0072027c029803f00aa0a1402d80b1000e01f405a831d1162029406d8123001608b4799828f106a114c01785b500e102960068053050a027c03e88b1063a023402d804d0216017e04e880f1bd2017c70840a38a9a1bcc5fb878d09aa0332017c79d128a34c466882270e5a07d4017409f801a20a43fb822c8027222405c801322262a442cd81330c0901fe6178c0500fe2dea040cc31180e2df403fc66f1c9500b661e8bf7013e00b203cc7b70f7215441ff83cc80db16d47dc403d8b761f2a006c00d0079013e9f787be802f353c054912d0971003602780ad001a054405c801701a601b400a8d3b2382201c1fa866d00f22f5c5f08be3063a16d445b86f91626))) (q (q (ReplayFast.packedGroup 6 0x2e40158073006a16ec01180290026003c0168055002a018c08c803280e70224009405580121e54083807300aa069c79d821303d6249c40481a4805700ac009407191e605d45d0402b8012008c015879500e23cec006805580e61e54382805480e700243ca810102c608641e99183124d01c6004802300561e540368705022a2a5c950807301e207dc00680559112041c04782428057004c02a800d0056008c007839b04ae224c47f801f14ce300c6198bf10de652ea02ac8ff00460034012839b017200ac12b801f01362b145ca8c3317e21bcc4498ce303f2046453382010b8617046e88d9f089a3b4c0aa80418cfa0152012c00900820092015c02b015d004633b80108057008c015800c80db002438295a080d3224c5338a6500ea31f46d78220807716d419280a48047004c0118051001a00f402787870172224c5328daf153a00dc01a4039817e2404090402380260024011812d0062003400a80b90112224c53388ff182616ec0a7402380263fac01c800d002a4c7c05c80231796301c2da832500ea3b5a011c893001a005401c931f14ca003405c803700da01e456f832500462efa01cc0990072498c449803924c623fc006801504ae00ea02ac407005d00ee5338dd11ae2299463e8a3f002a02e400f8bc718662e54687810d03f24d240a790410b86170413840399fd6224c004800d062e0e8c47f801504ae299c5328c7d013600e40048dd1001a005405c801f029e492468785bb2082131c0fa8095044e4b8c96b40398012003400a8257263e026c5338dd11ae2367c47f80b9088607c41fa802f147e26dc0a78c330b861704323810d08a2047c1448068806300c45fa87931731002601c800880471e1c01140098012004a008c67118050026006815100220224004806100be02e40658055106222247339343051e13b401d40558172005403e831d008e010e37c801c8077010c7d340098112003405c8011001200d402785bb0d4e00ec0288889001e02a401e802d12e2519a01dc00d02a20c7405c8089006a16ec00a80630df2029c0384009801a05440048e67001e020444988ff172a1e4c5f840098022003405c801502a202246868055016a002401d80b0816b026437c803111fe304c5f885bb0045002623087a3062e0ebc3a58129001100ee37c88ff012a00ec5bc831d020a02da044c0370019020653383cb1231015602a889311fe03fa02aca6714ca0f2c6d7812b178d00c63c487871719005e88080888023004402a800d002a0c7405a807d000e0014009808d00be02e4338803700c216ec0448081002e290c4b98a75017600bc09e83f50806026c1f78cbd0506205c01840199116365c57d86bd026e23aa005c00b0031019e0058066803b002c00e40bb801634ca013c00b2841008600580208047002c01340018002008a05bc00b052102ce0058a928163000434540ab80160312054c0010415029e00093de814b002cab340a38016507a050c00118ed027e0058c84813b002caac409b800203e204cc00101ed025600080f281270004049408980162512040c00b12dd01fe005896680f3002c4a44075801624a2038c00b1d1901ae0008ad880d3002c3e040638002313a02fc00100d101660008be680af00045c1405380023032028c0011891013e0008c36808b000462b403d80022fea01ac001183900ce0008c408063002c3df402f8016231a016c001173d00a60008bd0803f000407e4011801a054400f8001002202e401b8044803f000407e8001003e00040068011001e000400680111cce03e40a8802d11fe30cc0148b94805b000400681510022399c07c831f0172313c5cf80370002002c01e80f280532bfc6a48414804b20c41164017801602d478c401380020042007c79d111220c418b951910c61644473400d80020282005c00f0003015c005800d272e0002005c00b001a0254016800b801a0004216800b00be099c00b8353004a235469180531a7637a488490f700262e5c5ca8b9b17122e445b486f30d4e3e4a009c00b0002017c0068267002e0094029842d1a7623548848d231bd243dc8178353005200bc1928019237607a46bf844308ca115c00981190dde30547c28b7a805f2f240758ef50a4900a60148c2e804b00340009397001a000400b826700be002c0128b9511f22e82012c0251886303c62880dd17a5009601288f90053300c61980dd178d005e006826700a1000602b8017001a000404a807c8003000401780b9116e005c02a831d0016014c40381a7008e1be400e4001802e003404a8017050a00bc02d8055063a0234041803900fa22c4014828f08a6201c02f866f0b6a1aac0008ef9151607d426395590bbe050c37f870113ee2a1424089d100f22372000c00100f900a60178807005100be00b800d012a005c016c03f016a001c046805f00b6002c048851300c5005e0068da7006a00c400b802f001a201c01483531d0a017c01c800b005a014c96d8d3b034e01b433683f51a0a10bc2a78575009e01643bf889314ce299469b89292a6a45ec85e8341269602dc0198bf680b31cfc8b48746809f2f345c48b13179500b601a802d002d00d600b802f100e00a4742805f0072002c5ca8c03186616d401a4017801a369c00b40258176310a00bc05f0072002c006802500da005c09d80151d0a0d4c00c88892376) (ReplayFast.packedGroup 5 0x1e1c01e4021804200c400540218042003c03c80390015008e03c80ac80433fac005c013001e003423080b5015200a4005801f00a6005401b802101ea02c40338095144e01bc3aa88ec8043003400a800f08c202d4054800b003e00666b7802900a6127c8ce83151df601bc03380732045002601287a3001205644938073011d002e009800b001e399c006400b8032012c031801f00ae003c0288023001601641ce802b004205fc01a4021803200cc00f805700d616ec082956500d229ac532832702920ca466b8daf02060082015c01900b223ec022400b80460064028804b0142018c019801f00ae01ac0078029009e118401b802b019a00d401685bb020a08c400580490a4a3eec1938329103a299429a8daf0205013e00c8045003223e40274023803202e4011404b80320054011c093008900660068019001e006e733801280330064006800f003e40bc05c817f112629946d788ff003e019200cc019001a004c007801f00a600a401180a901ea015200cc01f00ee006400d80b9120202fc5ec8ab116de00542dd838d017a224c0828a6714d6299403480b319ae36bc1948149046e040c29a401b815a006600780530052008c06180af01020264042804b003202e40548461003602d4045806e8033012c98f800f0186026406380af03ea00a403b8019003e23cc03a8c43170a307c0da8729297a28b46e28aca8097003c02980290046030c04c8085010201dc7f8804b017202a400d819f00b901de007817f0019006612b8015003201dc056401984ae006404b80ac8033006400740998136031203bc257001e026406180af018a012c03b40978b8a003c04c80530052008c06180a5018a021426d8117041a0332004c09700110216042800880ef01dc00440cf92b20022066c1f10011031610f8008818704c400440b58eae0022058c1f70011017602e8008815f0be40044087810e0022054cd870011029e0808008814b09f4004409ba4b6002204cc2d3001102563308008811f22a40044081a066002203cce23001101d66e4800880e703c4004406786be002202ac35b0011014e1978008807710840044029882e0022012c2190011008e1d18008803f007c00940218f021d3a00fc009001e021c006401180120c5c20b8d8708c2505a007c0130046003c1c580e4801f0024010800d0172003c0968011005200cc0298051007a013c19280668023003405c809b0022026447f801f180600ec5f840218012008c0108147025900860068025001a02e401b8055005200cc0288035004200f202ac00d006e02e404c88ff0136007c04a802117e100ae1c6805680430c940104023801a)) (q (ReplayFast.packedGroup 3 0x2e4004804280071d54a4140018016002400680b9011a19c404480cb00c216ec01f8047002a01f437c801101221e1400080870152013409e8e9b0e0602ea000c00b001202e4046867100c216ec00380c100fe005c509820103f202ec001800080230024044800d0172011c00a807d0df20044060801c801f0024041400b80be0026009801b001600240078079005a1e4c01e401b8012002c019878d0079002600980090042002c0078e6700e10026010800b0efe007c007805300361c140368025014e00240678c97101200ec04780f5004609441b14023801e008c00dc021001e006c00588f301d90086005802100a2) (q (ReplayFast.packedGroup 2 0x1f405c8089000600440058053010e00a40548461016a03d4037806680170024005800f00b601842dd80cb011a19c402386f9051e030405580271dfe028c04e807f016e027c53a8a1b09f601ec5098109008200bc37680c9032d0046004800d0112000400a807d008e004406080870152118400c80b48023) (ReplayFast.packedGroup 0 0x9000200340028d7e8003004c00480010e3211d40068015000e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2456956 : (runProg 6 (evenMask 217) (s2456956,get4 s2456956 0) p2456956).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h44 h56 h58 h59 h64 h91 h100 h112 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2456956 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2786,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z858,Z3715,Z858,Z858⟩,⟨Z1487,Z4114,Z1487,Z1487⟩,Z2181⟩,⟨⟨(R u71 Z302 71),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1003,Z3880,Z1003,Z1003⟩,Z1601,Z2341⟩,⟨⟨(R u27 Z480 27),(R u64 Z3277 64),(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1174,Z3957,Z1174,Z1174⟩,Z1772,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z674 70),Z3508,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u27 Z1379 27),Z4029,(R u27 Z1379 27),(R u27 Z1379 27)⟩,(R u7 Z1971 7),Z2649⟩⟩,⟨⟨⟨Z35,Z2821,Z35,Z35⟩,⟨Z895,Z3763,Z895,Z895⟩,⟨Z1513,(R Z4132 u112 112),Z1513,Z1513⟩,Z2206⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3101 u122 122) u128 128),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1051 u69 69),Z3903,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1638 u128 128),(R Z2379 u112 112)⟩,⟨⟨(R Z550 u44 44),Z3333,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u57 Z1225 57),Z3975,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1823 u44 44),Z2554⟩,⟨⟨(R u71 Z717 71),Z3568,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1401,Z4047,Z1401,Z1401⟩,Z2005,(R u120 Z2684 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2846,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z937,Z3805,Z937,Z937⟩,⟨Z1533,Z4151,Z1533,Z1533⟩,(R (R Z2275 u100 100) u112 112)⟩,⟨⟨(R u65 Z411 65),(R u64 Z3172 64),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1089 70),Z3921,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1684 65),Z2399⟩,⟨⟨Z586,Z3385,Z586,Z586⟩,⟨(R Z1292 u58 58),Z3993,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1890,(R Z2589 u122 122)⟩,⟨⟨Z763,Z3602,Z763,Z763⟩,⟨Z1428,Z4079,Z1428,Z1428⟩,(R u57 Z2081 57),Z2725⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R u120 Z2909 120) u128 128),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z974,Z3841,Z974,Z974⟩,Z1564,Z2317⟩,⟨⟨Z450,Z3255,Z450,Z450⟩,⟨(R u7 Z1124 7),Z3939,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1736,(R u64 Z2443 64)⟩,⟨⟨(R Z628 u69 69),Z3443,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1321 u122 122),Z4011,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1924 6),(R Z2620 u59 59)⟩,⟨⟨(R u65 Z821 65),Z3652,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1462,Z4096,Z1462,Z1462⟩,(R (R Z2140 u44 44) u58 58),Z2753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z2791 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z872,Z3721,Z872,Z872⟩,⟨Z1492,Z4118,Z1492,Z1492⟩,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨(R u71 Z310 71),(R u121 Z3036 121),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1022,Z3884,Z1022,Z1022⟩,Z1615,Z2346⟩,⟨⟨(R u27 Z493 27),Z3317,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u120 Z1193 120),Z3961,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1789,(R u121 Z2522 121)⟩,⟨⟨Z682,Z3515,Z682,Z682⟩,⟨(R u27 Z1383 27),Z4034,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u7 Z1977 7),Z2656⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u120 Z2833 120),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u27 Z900 27),Z3778,(R u27 Z900 27),(R u27 Z900 27)⟩,⟨Z1518,Z4137,Z1518,Z1518⟩,Z2219⟩,⟨⟨(R u1 Z373 1),(R u57 Z3106 57),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1056 u69 69),Z3907,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1647 1),Z2384⟩,⟨⟨Z556,Z3341,Z556,Z556⟩,⟨(R u57 (R u27 Z1232 27) 57),Z3979,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1855,(R Z2563 u58 58)⟩,⟨⟨(R u71 Z726 71),Z3574,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1415,Z4052,Z1415,Z1415⟩,(R Z2034 u56 56),(R Z2697 u100 100)⟩⟩,⟨⟨⟨Z163,Z2858,Z163,Z163⟩,⟨(R Z950 u91 91),Z3813,(R Z950 u91 91),(R Z950 u91 91)⟩,⟨(R u27 Z1539 27),Z4156,(R u27 Z1539 27),(R u27 Z1539 27)⟩,Z2283⟩,⟨⟨Z424,Z3204,Z424,Z424⟩,⟨(R u70 Z1097 70),Z3925,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1695,Z2421⟩,⟨⟨(R Z601 u5 5),Z3410,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1296,Z3997,Z1296,Z1296⟩,(R Z1901 u69 69),Z2594⟩,⟨⟨(R Z787 u112 112),Z3613,(R Z787 u112 112),(R Z787 u112 112)⟩,⟨Z1445,Z4083,Z1445,Z1445⟩,(R u121 Z2098 121),Z2730⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u57 Z2924 57),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z978,Z3861,Z978,Z978⟩,Z1576,(R Z2327 u125 125)⟩,⟨⟨Z457,(R (R Z3259 u125 125) u128 128),Z457,Z457⟩,⟨(R u71 Z1139 71),Z3943,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1744,Z2450⟩,⟨⟨(R u6 Z638 6),Z3469,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u27 Z1334 27),Z4015,(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u70 Z1938 70),Z2626⟩,⟨⟨(R u65 Z830 65),Z3660,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1471,Z4101,Z1471,Z1471⟩,Z2144,Z2761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2796,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z878,Z3735,Z878,Z878⟩,⟨Z1500,Z4123,Z1500,Z1500⟩,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3052,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1034,Z3895,Z1034,Z1034⟩,Z1621,Z2362⟩,⟨⟨Z513,Z3321,Z513,Z513⟩,⟨Z1200,Z3965,Z1200,Z1200⟩,(R Z1797 u100 100),(R u121 Z2529 121)⟩,⟨⟨(R u7 Z694 7),Z3524,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1387,Z4038,Z1387,Z1387⟩,(R u71 Z1993 71),Z2663⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u120 Z2837 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u27 Z907 27),Z3784,(R u27 Z907 27),(R u27 Z907 27)⟩,⟨Z1523,(R Z4141 u112 112),Z1523,Z1523⟩,Z2252⟩,⟨⟨Z391,(R u57 Z3116 57),Z391,Z391⟩,⟨(R u6 Z1065 6),Z3913,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1659 1),Z2389⟩,⟨⟨Z569,Z3372,Z569,Z569⟩,⟨(R u121 Z1251 121),Z3983,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1874 u5 5),Z2568⟩,⟨⟨(R u71 Z732 71),Z3579,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1419,Z4056,Z1419,Z1419⟩,Z2064,Z2704⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u120 Z2892 120),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z954,Z3823,Z954,Z954⟩,⟨(R u27 Z1546 27),Z4161,(R u27 Z1546 27),(R u27 Z1546 27)⟩,Z2300⟩,⟨⟨Z433,(R (R Z3209 u122 122) u125 125),Z433,Z433⟩,⟨(R u70 Z1103 70),Z3929,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1704,Z2427⟩,⟨⟨Z612,Z3424,Z612,Z612⟩,⟨Z1303,Z4001,Z1303,Z1303⟩,(R u6 Z1909 6),Z2606⟩,⟨⟨(R u1 Z795 1),Z3620,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1452,Z4088,Z1452,Z1452⟩,(R u121 Z2106 121),Z2739⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z2928 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z988,Z3866,Z988,Z988⟩,(R Z1585 u91 91),Z2332⟩,⟨⟨Z466,(R Z3263 u125 125),Z466,Z466⟩,⟨(R u71 Z1148 71),Z3947,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1749,(R u57 Z2490 57)⟩,⟨⟨(R u6 Z651 6),Z3483,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R u27 Z1345 27) u59 59),(R Z4020 u100 100),(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R u70 Z1946 70),Z2639⟩,⟨⟨(R u65 Z837 65),Z3689,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨(R Z1479 u125 125),(R (R Z4105 u100 100) u112 112),(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2158,(R Z2776 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2817,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z886,Z3756,Z886,Z886⟩,⟨Z1509,Z4127,Z1509,Z1509⟩,Z2201⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3088,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1041,Z3899,Z1041,Z1041⟩,Z1634,Z2374⟩,⟨⟨(R Z526 u91 91),Z3325,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1210,Z3969,Z1210,Z1210⟩,Z1815,Z2541⟩,⟨⟨(R u7 Z703 7),Z3550,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1392,Z4042,Z1392,Z1392⟩,(R u71 Z2000 71),Z2677⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 Z2841 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z921,Z3791,Z921,Z921⟩,⟨Z1529,(R Z4146 u112 112),Z1529,Z1529⟩,(R (R Z2270 u100 100) u112 112)⟩,⟨⟨(R u65 Z403 65),(R u57 Z3123 57),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1074 6),Z3917,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1676 65),Z2394⟩,⟨⟨Z578,Z3378,Z578,Z578⟩,⟨(R Z1263 u91 91),Z3989,(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z1883,Z2579⟩,⟨⟨Z751,Z3593,Z751,Z751⟩,⟨(R Z1423 u91 91),Z4061,(R Z1423 u91 91),(R Z1423 u91 91)⟩,(R u57 Z2074 57),Z2713⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u120 Z2904 120),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z965,Z3835,Z965,Z965⟩,(R u27 Z1553 27),Z2304⟩,⟨⟨Z442,(R u64 Z3220 64),Z442,Z442⟩,⟨(R u7 Z1116 7),Z3935,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1716,(R Z2432 u112 112)⟩,⟨⟨Z619,Z3436,Z619,Z619⟩,⟨(R Z1317 u122 122),Z4005,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1918 6),(R Z2616 u59 59)⟩,⟨⟨(R u1 Z804 1),Z3642,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1456,Z4092,Z1456,Z1456⟩,Z2117,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u121 Z2938 121),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z999,Z3875,Z999,Z999⟩,Z1590,Z2336⟩,⟨⟨Z472,(R u64 Z3270 64),Z472,Z472⟩,⟨(R u71 Z1155 71),Z3953,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1760,(R u57 Z2499 57)⟩,⟨⟨(R u70 Z667 70),Z3491,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1375,(R Z4024 u112 112),Z1375,Z1375⟩,(R u70 Z1951 70),Z2644⟩,⟨⟨Z849,Z3708,Z849,Z849⟩,⟨Z1483,(R Z4110 u100 100),Z1483,Z1483⟩,(R Z2167 u122 122),(R u120 Z2782 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2787,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z860,Z3716,Z860,Z860⟩,⟨Z1488,(R Z4115 u112 112),Z1488,Z1488⟩,Z2183⟩,⟨⟨(R u71 Z303 71),(R u121 Z3026 121),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1004,Z3881,Z1004,Z1004⟩,(R u64 Z1607 64),Z2342⟩,⟨⟨Z481,(R u64 Z3280 64),Z481,Z481⟩,⟨(R Z1186 u56 56),Z3958,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1783,Z2511⟩,⟨⟨(R u70 Z676 70),Z3509,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u27 Z1380 27),Z4030,(R u27 Z1380 27),(R u27 Z1380 27)⟩,(R u7 Z1973 7),Z2650⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2823,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z896,Z3774,Z896,Z896⟩,⟨Z1514,Z4133,Z1514,Z1514⟩,Z2209⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3102 u122 122),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1053 u69 69),Z3904,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1639 u128 128),(R Z2381 u112 112)⟩,⟨⟨(R Z551 u44 44),Z3335,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u57 Z1226 57),Z3976,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1824 u44 44),Z2557⟩,⟨⟨(R u71 Z720 71),Z3569,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1412,Z4049,Z1412,Z1412⟩,Z2011,(R u120 Z2686 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2847,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z945 u91 91),Z3806,(R Z945 u91 91),(R Z945 u91 91)⟩,⟨Z1534,Z4152,Z1534,Z1534⟩,Z2276⟩,⟨⟨(R u65 Z412 65),(R u64 Z3173 64),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1091 70),Z3922,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1685 65),Z2401⟩,⟨⟨Z590,Z3386,Z590,Z590⟩,⟨(R Z1293 u58 58),Z3994,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1892,(R Z2591 u122 122)⟩,⟨⟨Z768,Z3609,Z768,Z768⟩,⟨Z1436,Z4080,Z1436,Z1436⟩,(R u57 Z2083 57),Z2726⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R u120 Z2910 120) u128 128),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z975,Z3854,Z975,Z975⟩,Z1569,(R Z2323 u125 125)⟩,⟨⟨Z451,Z3256,Z451,Z451⟩,⟨(R u7 Z1127 7),Z3940,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1741 u100 100),Z2444⟩,⟨⟨(R Z630 u69 69),Z3445,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u27 Z1325 27),Z4012,(R u27 Z1325 27),(R u27 Z1325 27)⟩,(R u6 Z1925 6),Z2621⟩,⟨⟨(R u65 Z824 65),Z3653,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1465,Z4097,Z1465,Z1465⟩,(R (R Z2141 u44 44) u58 58),Z2758⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z2792 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z873,Z3722,Z873,Z873⟩,⟨Z1493,Z4120,Z1493,Z1493⟩,(R Z2192 u44 44)⟩,⟨⟨(R u71 Z311 71),(R u121 Z3037 121),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1025 u5 5),Z3885,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1616,Z2353⟩,⟨⟨Z496,Z3318,Z496,Z496⟩,⟨Z1194,Z3962,Z1194,Z1194⟩,(R Z1794 u100 100),(R u121 Z2523 121)⟩,⟨⟨Z686,Z3517,Z686,Z686⟩,⟨(R u27 Z1384 27),Z4035,(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u7 Z1978 7),Z2657⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u120 Z2834 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z902,Z3780,Z902,Z902⟩,⟨Z1519,Z4138,Z1519,Z1519⟩,Z2220⟩,⟨⟨(R u1 Z376 1),(R u57 Z3110 57),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1057,Z3908,Z1057,Z1057⟩,(R u1 Z1649 1),Z2385⟩,⟨⟨Z563,Z3351,Z563,Z563⟩,⟨(R u57 Z1234 57),Z3980,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1860,(R Z2565 u58 58)⟩,⟨⟨(R u71 Z727 71),Z3575,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1416,Z4053,Z1416,Z1416⟩,(R Z2035 u56 56),Z2700⟩⟩,⟨⟨⟨Z164,(R u120 Z2886 120),Z164,Z164⟩,⟨Z951,Z3817,Z951,Z951⟩,⟨(R u27 Z1540 27),Z4157,(R u27 Z1540 27),(R u27 Z1540 27)⟩,Z2291⟩,⟨⟨Z425,(R (R (R Z3205 u122 122) u125 125) u128 128),Z425,Z425⟩,⟨(R u70 Z1099 70),Z3926,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1696,Z2422⟩,⟨⟨(R Z602 u5 5),Z3412,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1297,Z3998,Z1297,Z1297⟩,(R Z1902 u69 69),Z2597⟩,⟨⟨(R Z789 u112 112),Z3615,(R Z789 u112 112),(R Z789 u112 112)⟩,⟨Z1448,Z4084,Z1448,Z1448⟩,(R u121 Z2100 121),Z2732⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u57 Z2925 57),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z979,Z3862,Z979,Z979⟩,(R Z1581 u91 91),(R Z2328 u125 125)⟩,⟨⟨Z459,(R (R Z3260 u125 125) u128 128),Z459,Z459⟩,⟨(R u71 Z1142 71),Z3944,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1745 u100 100),(R u64 Z2451 64)⟩,⟨⟨(R u6 Z641 6),Z3470,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u27 Z1336 27),Z4016,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u70 Z1940 70),Z2630⟩,⟨⟨(R u65 Z832 65),Z3665,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨(R Z1476 u125 125),(R Z4102 u100 100),(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2145,Z2762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2797,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z880,Z3737,Z880,Z880⟩,⟨Z1502,(R Z4124 u112 112),Z1502,Z1502⟩,(R Z2196 u59 59)⟩,⟨⟨Z315,(R (R (R Z3076 u44 44) u58 58) u59 59),Z315,Z315⟩,⟨Z1035,Z3896,Z1035,Z1035⟩,Z1624,Z2363⟩,⟨⟨(R Z521 u91 91),Z3322,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u120 Z1202 120),Z3966,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1800,(R u121 Z2531 121)⟩,⟨⟨(R u7 Z697 7),Z3545,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1389,Z4039,Z1389,Z1389⟩,(R u71 Z1994 71),Z2667⟩⟩,⟨⟨⟨Z88,(R u120 Z2838 120),Z88,Z88⟩,⟨(R u27 Z909 27),Z3786,(R u27 Z909 27),(R u27 Z909 27)⟩,⟨Z1525,(R Z4142 u112 112),Z1525,Z1525⟩,Z2253⟩,⟨⟨(R u65 Z396 65),(R u57 Z3117 57),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1069 6),Z3914,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1670 65),Z2390⟩,⟨⟨Z574,Z3373,Z574,Z574⟩,⟨(R u121 Z1252 121),Z3984,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1875 u5 5),Z2570⟩,⟨⟨Z735,Z3585,Z735,Z735⟩,⟨Z1420,Z4057,Z1420,Z1420⟩,(R u57 Z2067 57),Z2707⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u120 Z2897 120),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z955,Z3824,Z955,Z955⟩,⟨(R u27 Z1547 27),Z4165,(R u27 Z1547 27),(R u27 Z1547 27)⟩,Z2301⟩,⟨⟨Z434,(R (R Z3210 u122 122) u128 128),Z434,Z434⟩,⟨Z1105,Z3930,Z1105,Z1105⟩,Z1705,(R Z2429 u112 112)⟩,⟨⟨Z613,Z3428,Z613,Z613⟩,⟨Z1306,Z4002,Z1306,Z1306⟩,(R u6 Z1912 6),Z2610⟩,⟨⟨(R u1 Z798 1),Z3632,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1453,Z4089,Z1453,Z1453⟩,(R u121 Z2107 121),Z2742⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z989,Z3868,Z989,Z989⟩,(R Z1586 u91 91),Z2333⟩,⟨⟨Z468,(R u64 Z3265 64),Z468,Z468⟩,⟨(R u71 Z1150 71),Z3948,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1751,(R u57 Z2493 57)⟩,⟨⟨(R u6 Z653 6),Z3486,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R u27 Z1346 27) u59 59),Z4021,(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,(R u70 Z1947 70),Z2641⟩,⟨⟨Z840,Z3690,Z840,Z840⟩,⟨(R Z1480 u125 125),(R Z4106 u100 100),(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2161,(R Z2777 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2818,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z889,Z3758,Z889,Z889⟩,⟨Z1510,Z4129,Z1510,Z1510⟩,Z2202⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3098,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1043,Z3900,Z1043,Z1043⟩,(R Z1635 u128 128),(R Z2376 u112 112)⟩,⟨⟨Z527,Z3327,Z527,Z527⟩,⟨Z1216,Z3970,Z1216,Z1216⟩,Z1818,Z2547⟩,⟨⟨(R u7 Z706 7),Z3563,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1393,Z4043,Z1393,Z1393⟩,(R u71 Z2002 71),(R u120 Z2678 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2843,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z925,Z3792,Z925,Z925⟩,⟨Z1530,Z4147,Z1530,Z1530⟩,(R (R Z2271 u100 100) u112 112)⟩,⟨⟨(R u65 Z405 65),(R u57 Z3124 57),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1076 6),Z3918,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1679 65),Z2395⟩,⟨⟨Z579,Z3380,Z579,Z579⟩,⟨Z1269,Z3990,Z1269,Z1269⟩,Z1884,Z2583⟩,⟨⟨Z752,Z3594,Z752,Z752⟩,⟨(R Z1424 u91 91),Z4062,(R Z1424 u91 91),(R Z1424 u91 91)⟩,(R u57 Z2076 57),Z2719⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R u120 Z2906 120) u128 128),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z970,Z3837,Z970,Z970⟩,Z1558,Z2306⟩,⟨⟨Z443,(R u64 Z3221 64),Z443,Z443⟩,⟨(R u7 Z1118 7),Z3936,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1724,(R Z2433 u112 112)⟩,⟨⟨Z622,Z3437,Z622,Z622⟩,⟨(R Z1318 u122 122),Z4006,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1920 6),Z2617⟩,⟨⟨(R u1 Z806 1),Z3644,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1457,Z4093,Z1457,Z1457⟩,Z2126,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u121 Z2942 121),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1000,Z3876,Z1000,Z1000⟩,(R u64 Z1591 64),Z2337⟩,⟨⟨Z473,(R u64 Z3271 64),Z473,Z473⟩,⟨(R u71 Z1156 71),Z3954,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1763,(R u57 Z2502 57)⟩,⟨⟨(R u70 Z668 70),Z3495,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u27 Z1376 27),Z4025,(R u27 Z1376 27),(R u27 Z1376 27)⟩,Z1952,Z2645⟩,⟨⟨Z850,Z3710,Z850,Z850⟩,⟨Z1484,(R Z4111 u100 100),Z1484,Z1484⟩,(R Z2168 u122 122),(R u120 Z2783 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2788,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z863,Z3718,Z863,Z863⟩,⟨Z1490,Z4116,Z1490,Z1490⟩,Z2185⟩,⟨⟨(R u71 Z308 71),(R u121 Z3027 121),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1013,Z3882,Z1013,Z1013⟩,Z1608,Z2343⟩,⟨⟨(R u27 Z484 27),(R u64 Z3283 64),(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R Z1187 u56 56),Z3959,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1784,(R u121 Z2516 121)⟩,⟨⟨(R u70 Z677 70),Z3512,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u27 Z1381 27),Z4031,(R u27 Z1381 27),(R u27 Z1381 27)⟩,(R u7 Z1974 7),Z2651⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2824,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z897,Z3775,Z897,Z897⟩,⟨Z1516,Z4134,Z1516,Z1516⟩,Z2214⟩,⟨⟨Z368,(R Z3103 u128 128),Z368,Z368⟩,⟨(R Z1054 u69 69),Z3905,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1640,Z2382⟩,⟨⟨(R Z552 u44 44),Z3337,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z3977,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R Z1825 u44 44),Z2560⟩,⟨⟨(R u71 Z721 71),Z3570,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1413,Z4050,Z1413,Z1413⟩,Z2016,Z2688⟩⟩,⟨⟨⟨Z161,Z2849,Z161,Z161⟩,⟨(R Z948 u91 91),Z3808,(R Z948 u91 91),(R Z948 u91 91)⟩,⟨(R u27 Z1535 27),Z4153,(R u27 Z1535 27),(R u27 Z1535 27)⟩,Z2277⟩,⟨⟨Z417,Z3178,Z417,Z417⟩,⟨(R u70 Z1093 70),(R Z3923 u112 112),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1687,Z2419⟩,⟨⟨Z596,Z3388,Z596,Z596⟩,⟨(R Z1294 u58 58),Z3995,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1895,(R Z2592 u122 122)⟩,⟨⟨Z771,Z3610,Z771,Z771⟩,⟨Z1442,Z4081,Z1442,Z1442⟩,(R u121 Z2093 121),Z2727⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R u120 Z2911 120) u128 128),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z976,Z3858,Z976,Z976⟩,Z1570,(R Z2325 u125 125)⟩,⟨⟨Z453,Z3257,Z453,Z453⟩,⟨(R u7 Z1129 7),Z3941,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1742 u100 100),(R u64 Z2445 64)⟩,⟨⟨Z633,Z3446,Z633,Z633⟩,⟨(R u27 Z1328 27),Z4013,(R u27 Z1328 27),(R u27 Z1328 27)⟩,Z1926,Z2623⟩,⟨⟨(R u65 Z826 65),Z3656,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1466,Z4099,Z1466,Z1466⟩,(R Z2142 u58 58),Z2759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2793 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z875,Z3724,Z875,Z875⟩,⟨Z1494,Z4121,Z1494,Z1494⟩,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨(R u71 Z312 71),(R u121 Z3039 121),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1027 u5 5),Z3886,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1618,Z2360⟩,⟨⟨Z501,Z3319,Z501,Z501⟩,⟨(R u120 Z1196 120),(R Z3963 u112 112),(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R Z1795 u100 100),(R u121 Z2525 121)⟩,⟨⟨(R u7 Z688 7),Z3519,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u27 Z1385 27),(R Z4036 u100 100),(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u71 Z1988 71),Z2661⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u120 Z2835 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u27 Z903 27),Z3782,(R u27 Z903 27),(R u27 Z903 27)⟩,⟨Z1520,Z4139,Z1520,Z1520⟩,Z2221⟩,⟨⟨(R u1 Z379 1),(R u57 Z3111 57),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1060 6),Z3911,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1650 1),Z2387⟩,⟨⟨Z564,Z3352,Z564,Z564⟩,⟨(R u57 Z1235 57),Z3981,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1866,(R Z2566 u58 58)⟩,⟨⟨(R u71 Z729 71),Z3577,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1417,Z4054,Z1417,Z1417⟩,(R u120 Z2040 120),Z2702⟩⟩,⟨⟨⟨(R Z189 u100 100),(R u120 Z2888 120),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z952,Z3818,Z952,Z952⟩,⟨(R u27 Z1541 27),Z4159,(R u27 Z1541 27),(R u27 Z1541 27)⟩,Z2297⟩,⟨⟨Z428,(R (R (R Z3206 u122 122) u125 125) u128 128),Z428,Z428⟩,⟨(R u70 Z1100 70),Z3927,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1698,Z2424⟩,⟨⟨Z609,Z3415,Z609,Z609⟩,⟨Z1300,(R Z3999 u112 112),Z1300,Z1300⟩,(R Z1903 u69 69),Z2601⟩,⟨⟨(R Z791 u112 112),Z3616,(R Z791 u112 112),(R Z791 u112 112)⟩,⟨Z1450,Z4085,Z1450,Z1450⟩,(R u121 Z2102 121),Z2733⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z2926 57),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z982,Z3863,Z982,Z982⟩,(R Z1582 u91 91),Z2329⟩,⟨⟨Z460,(R (R Z3261 u125 125) u128 128),Z460,Z460⟩,⟨(R u71 Z1144 71),Z3945,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1746,(R Z2457 u44 44)⟩,⟨⟨(R u6 Z644 6),Z3472,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u27 Z1339 27),Z4018,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u70 Z1941 70),Z2632⟩,⟨⟨(R u65 Z834 65),Z3670,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨(R Z1477 u125 125),(R Z4103 u100 100),(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2154,Z2770⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2804,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,Z3739,Z882,Z882⟩,⟨Z1505,Z4125,Z1505,Z1505⟩,Z2197⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3086,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1037,Z3897,Z1037,Z1037⟩,Z1625,Z2365⟩,⟨⟨(R Z524 u91 91),Z3323,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u120 Z1204 120),Z3967,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1803,(R u121 Z2532 121)⟩,⟨⟨(R u7 Z700 7),Z3546,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1390,(R Z4040 u112 112),Z1390,Z1390⟩,(R u71 Z1997 71),(R u120 Z2674 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u120 Z2839 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z913 27),Z3787,(R u27 Z913 27),(R u27 Z913 27)⟩,⟨Z1526,(R Z4144 u112 112),Z1526,Z1526⟩,Z2259⟩,⟨⟨(R u65 Z399 65),(R u57 Z3118 57),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1071 6),(R Z3915 u100 100),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1673 65),Z2392⟩,⟨⟨Z575,Z3375,Z575,Z575⟩,⟨(R u121 Z1260 121),Z3987,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1880,Z2573⟩,⟨⟨Z739,Z3589,Z739,Z739⟩,⟨Z1421,Z4058,Z1421,Z1421⟩,(R u57 Z2070 57),Z2710⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u120 Z2898 120),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z958,Z3830,Z958,Z958⟩,⟨Z1550,Z4166,Z1550,Z1550⟩,Z2302⟩,⟨⟨Z437,Z3211,Z437,Z437⟩,⟨Z1110,Z3933,Z1110,Z1110⟩,Z1707,(R Z2430 u112 112)⟩,⟨⟨Z616,Z3432,Z616,Z616⟩,⟨Z1307,Z4003,Z1307,Z1307⟩,(R u6 Z1914 6),Z2613⟩,⟨⟨(R u1 Z800 1),Z3633,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1454,(R Z4090 u100 100),Z1454,Z1454⟩,(R u121 Z2109 121),Z2745⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u121 Z2936 121),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z992,Z3873,Z992,Z992⟩,Z1587,Z2334⟩,⟨⟨Z469,(R u64 Z3267 64),Z469,Z469⟩,⟨(R u71 Z1152 71),Z3951,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1752,(R u57 Z2496 57)⟩,⟨⟨(R u70 Z661 70),Z3488,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R u27 Z1347 27) u59 59),Z4022,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u70 Z1949 70),Z2642⟩,⟨⟨Z845,Z3696,Z845,Z845⟩,⟨Z1481,(R Z4107 u100 100),Z1481,Z1481⟩,(R Z2164 u122 122),(R u120 Z2780 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2819,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z892,Z3759,Z892,Z892⟩,⟨Z1511,Z4130,Z1511,Z1511⟩,Z2203⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3099 u122 122) u128 128),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1045,Z3901,Z1045,Z1045⟩,(R Z1636 u128 128),(R Z2377 u112 112)⟩,⟨⟨Z529,Z3328,Z529,Z529⟩,⟨(R u57 (R u27 Z1220 27) 57),Z3973,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R Z1820 u44 44),Z2548⟩,⟨⟨Z709,Z3564,Z709,Z709⟩,⟨Z1394,Z4045,Z1394,Z1394⟩,(R u71 Z2003 71),(R u120 Z2680 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2844,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z928,Z3801,Z928,Z928⟩,⟨Z1531,Z4148,Z1531,Z1531⟩,(R Z2272 u112 112)⟩,⟨⟨(R u65 Z408 65),Z3158,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1077 6),Z3919,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1681 65),Z2396⟩,⟨⟨Z580,Z3382,Z580,Z580⟩,⟨Z1290,(R Z3991 u100 100),Z1290,Z1290⟩,Z1886,Z2586⟩,⟨⟨Z758,Z3596,Z758,Z758⟩,⟨(R Z1425 u91 91),Z4077,(R Z1425 u91 91),(R Z1425 u91 91)⟩,(R u57 Z2078 57),Z2721⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R u120 Z2907 120) u128 128),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z972,Z3839,Z972,Z972⟩,Z1562,Z2311⟩,⟨⟨Z446,(R Z3237 u59 59),Z446,Z446⟩,⟨(R u7 Z1120 7),Z3937,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1725,Z2437⟩,⟨⟨Z625,Z3439,Z625,Z625⟩,⟨(R Z1319 u122 122),Z4009,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1921 6),(R Z2618 u59 59)⟩,⟨⟨(R u1 Z808 1),Z3645,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1459,(R Z4094 u112 112),Z1459,Z1459⟩,Z2135,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u121 Z2943 121),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1001,Z3877,Z1001,Z1001⟩,Z1595,Z2339⟩,⟨⟨Z474,(R u64 Z3274 64),Z474,Z474⟩,⟨Z1158,(R Z3955 u100 100),Z1158,Z1158⟩,Z1768,(R u57 Z2503 57)⟩,⟨⟨(R u70 Z670 70),Z3500,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u27 Z1377 27),Z4026,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z1958,Z2646⟩,⟨⟨Z854,Z3712,Z854,Z854⟩,⟨Z1485,(R Z4112 u100 100),Z1485,Z1485⟩,(R Z2169 u122 122),Z2784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2790 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z866,Z3719,Z866,Z866⟩,⟨Z1491,Z4117,Z1491,Z1491⟩,Z2188⟩,⟨⟨(R u71 Z309 71),(R u121 Z3028 121),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1019,Z3883,Z1019,Z1019⟩,Z1614,Z2345⟩,⟨⟨(R u27 Z490 27),(R u64 (R Z3286 u56 56) 64),(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1191,Z3960,Z1191,Z1191⟩,Z1786,(R u121 Z2519 121)⟩,⟨⟨(R u70 Z679 70),Z3514,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u27 Z1382 27),Z4032,(R u27 Z1382 27),(R u27 Z1382 27)⟩,(R u7 Z1976 7),Z2655⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z2830 u56 56),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z898,Z3776,Z898,Z898⟩,⟨Z1517,Z4135,Z1517,Z1517⟩,Z2217⟩,⟨⟨(R u1 Z370 1),(R (R Z3104 u122 122) u128 128),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1055 u69 69),Z3906,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1644 1),Z2383⟩,⟨⟨(R Z553 u44 44),Z3339,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u57 (R u27 Z1231 27) 57),Z3978,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1852,(R Z2562 u58 58)⟩,⟨⟨(R u71 Z723 71),Z3572,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1414,(R Z4051 u100 100),Z1414,Z1414⟩,Z2022,(R u120 Z2691 120)⟩⟩,⟨⟨⟨Z162,Z2850,Z162,Z162⟩,⟨(R Z949 u91 91),Z3809,(R Z949 u91 91),(R Z949 u91 91)⟩,⟨Z1538,Z4155,Z1538,Z1538⟩,Z2281⟩,⟨⟨Z421,(R Z3183 u58 58),Z421,Z421⟩,⟨(R u70 Z1095 70),(R Z3924 u112 112),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1693,Z2420⟩,⟨⟨Z599,Z3390,Z599,Z599⟩,⟨(R Z1295 u58 58),Z3996,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1900 u69 69),(R Z2593 u122 122)⟩,⟨⟨Z777,Z3611,Z777,Z777⟩,⟨Z1444,(R Z4082 u112 112),Z1444,Z1444⟩,(R u121 Z2096 121),Z2729⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u57 Z2923 57),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z977,Z3859,Z977,Z977⟩,Z1575,(R Z2326 u125 125)⟩,⟨⟨Z454,(R (R Z3258 u125 125) u128 128),Z454,Z454⟩,⟨(R u7 Z1130 7),Z3942,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1743 u100 100),(R u64 Z2449 64)⟩,⟨⟨(R u6 Z635 6),Z3463,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u27 Z1330 27),Z4014,(R u27 Z1330 27),(R u27 Z1330 27)⟩,(R u70 Z1935 70),Z2625⟩,⟨⟨(R u65 Z828 65),Z3658,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1468,Z4100,Z1468,Z1468⟩,(R (R Z2143 u44 44) u58 58),Z2760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2794 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z876,Z3733,Z876,Z876⟩,⟨Z1499,Z4122,Z1499,Z1499⟩,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨(R u71 Z313 71),(R Z3050 u91 91),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1032,Z3890,Z1032,Z1032⟩,Z1619,Z2361⟩,⟨⟨Z507,Z3320,Z507,Z507⟩,⟨(R u120 Z1198 120),(R Z3964 u112 112),(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R Z1796 u100 100),(R u121 Z2528 121)⟩,⟨⟨(R u7 Z691 7),Z3522,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1386,Z4037,Z1386,Z1386⟩,(R u71 Z1991 71),Z2662⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u120 Z2836 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z905,Z3783,Z905,Z905⟩,⟨Z1522,(R Z4140 u112 112),Z1522,Z1522⟩,Z2222⟩,⟨⟨(R u1 Z383 1),(R u57 Z3112 57),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1063 6),Z3912,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1653 1),Z2388⟩,⟨⟨Z566,Z3353,Z566,Z566⟩,⟨(R u121 Z1249 121),Z3982,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1869,(R Z2567 u58 58)⟩,⟨⟨(R u71 Z730 71),Z3578,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1418,(R Z4055 u112 112),Z1418,Z1418⟩,(R (R Z2059 u100 100) u112 112),Z2703⟩⟩,⟨⟨⟨(R Z190 u100 100),(R u120 Z2889 120),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z953,Z3821,Z953,Z953⟩,⟨(R u27 Z1545 27),Z4160,(R u27 Z1545 27),(R u27 Z1545 27)⟩,Z2299⟩,⟨⟨Z431,(R (R (R Z3207 u122 122) u125 125) u128 128),Z431,Z431⟩,⟨(R u70 Z1102 70),Z3928,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1701,Z2425⟩,⟨⟨Z610,Z3417,Z610,Z610⟩,⟨Z1301,(R Z4000 u112 112),Z1301,Z1301⟩,Z1905,Z2604⟩,⟨⟨Z792,Z3617,Z792,Z792⟩,⟨Z1451,Z4087,Z1451,Z1451⟩,(R u121 Z2104 121),Z2736⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z2927 57),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z986,Z3864,Z986,Z986⟩,(R Z1583 u91 91),Z2330⟩,⟨⟨Z463,(R Z3262 u128 128),Z463,Z463⟩,⟨(R u71 Z1146 71),Z3946,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1748,Z2488⟩,⟨⟨(R u6 Z650 6),Z3479,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R u27 Z1344 27) u59 59),Z4019,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u70 Z1944 70),Z2633⟩,⟨⟨(R u65 Z835 65),Z3675,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨(R Z1478 u125 125),(R Z4104 u100 100),(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2156,Z2771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2806,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z884,Z3749,Z884,Z884⟩,⟨Z1508,Z4126,Z1508,Z1508⟩,Z2198⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3087,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1039,Z3898,Z1039,Z1039⟩,Z1627,Z2372⟩,⟨⟨(R Z525 u91 91),Z3324,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u120 Z1207 120),Z3968,(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1812,Z2537⟩,⟨⟨(R u7 Z701 7),Z3548,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1391,Z4041,Z1391,Z1391⟩,(R u71 Z1999 71),Z2675⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u120 Z2840 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z916 27),Z3789,(R u27 Z916 27),(R u27 Z916 27)⟩,⟨Z1528,(R Z4145 u112 112),Z1528,Z1528⟩,Z2265⟩,⟨⟨(R u65 Z402 65),(R u57 Z3122 57),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1073 6),(R Z3916 u100 100),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1675 65),Z2393⟩,⟨⟨Z577,Z3376,Z577,Z577⟩,⟨(R u121 Z1261 121),Z3988,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1881,Z2577⟩,⟨⟨Z746,Z3591,Z746,Z746⟩,⟨(R Z1422 u91 91),Z4060,(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R u57 Z2072 57),Z2712⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u120 Z2901 120),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z959,Z3833,Z959,Z959⟩,⟨(R u27 Z1552 27),Z4167,(R u27 Z1552 27),(R u27 Z1552 27)⟩,Z2303⟩,⟨⟨Z440,(R u64 Z3219 64),Z440,Z440⟩,⟨(R u7 Z1113 7),Z3934,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1710,(R Z2431 u112 112)⟩,⟨⟨Z618,Z3433,Z618,Z618⟩,⟨Z1312,Z4004,Z1312,Z1312⟩,(R u6 Z1915 6),(R Z2615 u59 59)⟩,⟨⟨(R u1 Z802 1),Z3641,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1455,Z4091,Z1455,Z1455⟩,Z2112,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u121 Z2937 121),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z998,Z3874,Z998,Z998⟩,Z1589,Z2335⟩,⟨⟨Z471,(R u64 Z3268 64),Z471,Z471⟩,⟨(R u71 Z1153 71),Z3952,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1754,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z664 70),Z3489,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R u27 Z1348 27) u59 59),Z4023,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u70 Z1950 70),Z2643⟩,⟨⟨Z847,Z3707,Z847,Z847⟩,⟨Z1482,(R Z4108 u100 100),Z1482,Z1482⟩,(R Z2166 u122 122),(R u120 Z2781 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2820,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z894,Z3760,Z894,Z894⟩,⟨Z1512,Z4131,Z1512,Z1512⟩,Z2205⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3100 u122 122) u128 128),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1048,Z3902,Z1048,Z1048⟩,(R Z1637 u128 128),(R Z2378 u112 112)⟩,⟨⟨Z533,Z3331,Z533,Z533⟩,⟨(R u57 Z1223 57),Z3974,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1821 u44 44),Z2553⟩,⟨⟨(R u71 Z714 71),Z3566,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1395,Z4046,Z1395,Z1395⟩,(R u71 Z2004 71),Z2682⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2845,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z931,Z3803,Z931,Z931⟩,⟨Z1532,Z4150,Z1532,Z1532⟩,(R (R Z2274 u100 100) u112 112)⟩,⟨⟨(R u65 Z409 65),(R u64 Z3160 64),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1086 70),Z3920,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1682 65),Z2398⟩,⟨⟨Z583,Z3384,Z583,Z583⟩,⟨(R Z1291 u58 58),(R Z3992 u100 100),(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1889,(R Z2588 u122 122)⟩,⟨⟨Z760,Z3598,Z760,Z760⟩,⟨(R Z1426 u91 91),(R Z4078 u100 100),(R Z1426 u91 91),(R Z1426 u91 91)⟩,(R u57 Z2080 57),Z2722⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u120 Z2908 120),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z973,Z3840,Z973,Z973⟩,Z1563,Z2313⟩,⟨⟨Z448,Z3254,Z448,Z448⟩,⟨(R u7 Z1122 7),Z3938,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1727,(R u64 Z2438 64)⟩,⟨⟨(R Z627 u69 69),Z3441,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1320 u122 122),Z4010,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u6 Z1923 6),(R Z2619 u59 59)⟩,⟨⟨Z814,Z3651,Z814,Z814⟩,⟨Z1460,Z4095,Z1460,Z1460⟩,(R (R Z2138 u44 44) u58 58),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u121 Z2944 121),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1002,Z3878,Z1002,Z1002⟩,(R u64 Z1597 64),Z2340⟩,⟨⟨(R u27 Z477 27),(R u64 Z3276 64),(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1163,(R Z3956 u100 100),Z1163,Z1163⟩,Z1769,(R u57 Z2505 57)⟩,⟨⟨(R u70 Z673 70),Z3505,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u27 Z1378 27),Z4027,(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u7 Z1965 7),Z2647⟩,⟨⟨Z856,Z3713,Z856,Z856⟩,⟨Z1486,Z4113,Z1486,Z1486⟩,Z2170,Z2785⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2456956 ok2456956)
