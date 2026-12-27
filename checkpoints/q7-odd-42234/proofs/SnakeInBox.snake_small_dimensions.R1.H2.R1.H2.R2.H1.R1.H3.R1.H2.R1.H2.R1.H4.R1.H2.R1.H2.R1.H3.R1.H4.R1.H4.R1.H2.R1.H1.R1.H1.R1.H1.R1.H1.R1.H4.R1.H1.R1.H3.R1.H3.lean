import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2470574 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 138550948364346) (lf 286739) (lf 286739)) (lf 3154468903) (lf 8120967241) (lf 1711436586065690684)) (node (lf 10403111059) (lf 434217) (lf 6510338141) (lf 3227943)) (node (lf 14832378013) (lf 105015911309487) (lf 57731273269289) (lf 11274616837)) (node (lf 8412526040113757855876) (lf 13893214411) (lf 139104396091597) (lf 15302008932))) (node (node (node (lf 1613957) (lf 139652607492186) (lf 1613957) (lf 1613957)) (lf 132503030849709) (lf 122060489179290) (lf 141304358887647)) (node (lf 100615582834835) (lf 105016045559979) (lf 6778806307) (lf 3211591)) (node (lf 14966579351) (lf 13356277955) (lf 132506789388457) (lf 16644087928)) (node (lf 127005875364007) (lf 14027432133) (lf 16175194287) (lf 119856968712216))) (node (node (node (lf 1417361) (lf 136355548954736) (lf 1417361) (lf 1417361)) (lf 12282388627) (lf 139103053766813) (lf 141303956250849)) (node (lf 84122707067016) (lf 8389107771) (lf 130307766132963) (lf 3408231)) (node (lf 6644129827) (lf 15369576645) (lf 16040960171) (lf 13422878792)) (node (lf 1044931881915957384) (lf 13893198023) (lf 13577312605488242360368) (lf 131952670539816))) (node (node (lf 1695879) (lf 105015642841239) (lf 123710025195727) (lf 3178765)) (node (lf 120409073901723) (lf 851282596235411612) (lf 128108608643271) (lf 3219847)) (node (lf 88253503491431971867082756) (lf 5436416071) (lf 68727060930605) (lf 10200743953)) (node (lf 7315234859) (lf 8855446076609906933904) (lf 679987) (lf 109963377180726)))) (node (node (node (node (lf 1335431) (lf 125357748158536) (lf 1335431) (lf 1335431)) (lf 12819243183) (lf 1794139) (lf 141304224653501)) (node (lf 1220629) (lf 8120606761) (lf 141302345490653) (lf 3309867)) (node (lf 8117414157133615939732) (lf 140200551866527) (lf 62129453998121) (lf 12214902838)) (node (lf 56628540137507) (lf 13893198019) (lf 9298240007367613317292) (lf 16107315312))) (node (node (node (lf 1237127) (lf 136354475212896) (lf 1237127) (lf 1237127)) (lf 1080961229026328720) (lf 68725718605853) (lf 140754603065566)) (node (lf 12282175639) (lf 103916399583387) (lf 15369789635) (lf 3342673)) (node (lf 6509830175) (lf 15235342531) (lf 136905372803273) (lf 1187975)) (node (lf 8486322024707362447494) (lf 15906480325) (lf 140203907735727) (lf 131951596797976))) (node (node (node (lf 1679533) (lf 139654620758136) (lf 1679533) (lf 1679533)) (lf 1482805) (lf 139103322218701) (lf 1157564758855909600)) (node (lf 32437673631771) (lf 8389107765) (lf 130307766132901) (lf 3285391)) (node (lf 15235063971) (lf 56630151028807) (lf 16040681643) (lf 15301640199)) (node (lf 102816082665643) (lf 16040714439) (lf 132507192074449) (lf 100067638165556))) (node (node (lf 927837191354318982) (lf 104465887019158) (lf 17114603743) (lf 3293453)) (node (lf 981886983952629915) (lf 1135011022027194524) (lf 1071984270166999206) (lf 3441021)) (node (lf 125905424130211) (lf 110514274869385) (lf 16175177957) (lf 12080021521)) (node (lf 11611234469) (lf 14832672917) (lf 2039929) (lf 126456051843126)))) (node (node (node (node (lf 1597603) (lf 138551887888456) (lf 1597603) (lf 1597603)) (lf 16040452267) (lf 104576584825608357357895706) (lf 140754468700348)) (node (lf 10268876947) (lf 991257) (lf 1153045214564942032) (lf 3424567)) (node (lf 10805829787) (lf 1144019321196298414) (lf 136905372803303) (lf 15033171973)) (node (lf 100616656707747) (lf 5436448837) (lf 62129856897071) (lf 16912621692))) (node (node (node (lf 6198790635083801870468) (lf 131956697071716) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3959857203) (lf 15101305051) (lf 141304359002361)) (node (lf 12282224791) (lf 102816351084699) (lf 15504007331) (lf 3318163)) (node (lf 725166411895472272) (lf 55530236715075) (lf 9150666052579048063176) (lf 11275395112)) (node (lf 2751782949) (lf 6376005711) (lf 17114718415) (lf 98967321215016))) (node (node (lf 647185) (lf 103915996881045) (lf 9298167940976811278492) (lf 3219847)) (node (lf 10404368998033204142098) (lf 68723570810909) (lf 1044961022799544484) (lf 3457393)) (node (lf 12013887651) (lf 127007486189767) (lf 130857723052202) (lf 16107044871)) (node (lf 12550774955) (lf 62128917192781) (lf 141303419314385) (lf 123157382692916))) (node (node (lf 1319057) (lf 450613) (lf 17114587355) (lf 3244303)) (node (lf 6241361941) (lf 8523341883) (lf 1908841) (lf 3383707)) (node (lf 99517413531813) (lf 128106595131529) (lf 16980484325) (lf 12482723857)) (node (lf 12685025453) (lf 14765555860) (lf 8523849851) (lf 139650191573046)))) (node (node (node (node (lf 565253) (lf 126458467762266) (lf 565253) (lf 565253)) (lf 8781505959783715651750) (lf 122610245001371) (lf 1720444884832075870)) (node (lf 12147957909) (lf 94905178124558541550665754) (lf 1153045214564843680) (lf 3350935)) (node (lf 10671579287) (lf 9371806279240076607646) (lf 136904835915945) (lf 15435874309)) (node (lf 127005875314855) (lf 14027432139) (lf 69826438291503) (lf 98966247473176))) (node (node (node (lf 368657) (lf 131956831289446) (lf 368657) (lf 368657)) (lf 12148170915) (lf 14832853197) (lf 141304358969569)) (node (lf 88520954929301) (lf 846779546229620890) (lf 59930162520101) (lf 3391845)) (node (lf 2617548835) (lf 13758931139) (lf 9150666052579047833768) (lf 12214919222)) (node (lf 128104447385737) (lf 14027448523) (lf 9372026984762097385646) (lf 119858042454056))) (node (node (lf 1433745) (lf 846776247694688404) (lf 69825498701855) (lf 3449251)) (node (lf 120407060603027) (lf 139100906021037) (lf 13208364209916567371846) (lf 3424627)) (node (lf 55528894275619) (lf 15503843527) (lf 68727060930661) (lf 16912449543)) (node (lf 12550758563) (lf 123709085556937) (lf 8892402629997261095088) (lf 136351522422836))) (node (node (lf 5570256915) (lf 450585) (lf 17114587343) (lf 3277077)) (node (lf 12684861595) (lf 69823216705591) (lf 57731273498665) (lf 3506559)) (node (lf 6641602578041397330052) (lf 1044949476249747592) (lf 16980484269) (lf 14630469649)) (node (lf 15906349229) (lf 1818774) (lf 8523833403) (lf 125356808634426))))) (node (node (node (node (node (lf 548899) (lf 139650460008506) (lf 548899) (lf 548899)) (lf 4228243499) (lf 6510157849) (lf 1711436586065559612)) (node (lf 12013723795) (lf 434201) (lf 53332690051153) (lf 3309863)) (node (lf 12684861589) (lf 105015911309471) (lf 66528037642341) (lf 11275378728)) (node (lf 1368103) (lf 13758980291) (lf 139104396091565) (lf 15435874321))) (node (node (node (lf 319495) (lf 125359358771296) (lf 319495) (lf 319495)) (lf 132503030849705) (lf 1810525) (lf 141304358887615)) (node (lf 10268893331) (lf 105016045559963) (lf 6913024035) (lf 3342663)) (node (lf 14966841503) (lf 13624713411) (lf 136904835899593) (lf 16912523388)) (node (lf 6715398561535624495238) (lf 14832771277) (lf 140203907735783) (lf 123155503644696))) (node (node (node (lf 1679505) (lf 138554572243056) (lf 1679505) (lf 1679505)) (lf 12550824099) (lf 15101305037) (lf 1157564759124410608)) (node (lf 87971199107208) (lf 68723570860085) (lf 128108474425541) (lf 3424615)) (node (lf 11208532131) (lf 15369609413) (lf 15906463915) (lf 14630469639)) (node (lf 1044931881915941000) (lf 14966972619) (lf 13577312604388730732592) (lf 136350717116456))) (node (node (lf 1433759) (lf 100617327796375) (lf 140202833862875) (lf 3195149)) (node (lf 120409073868947) (lf 1135011022429913260) (lf 131407277777095) (lf 3375485)) (node (lf 88255274378863047984037892) (lf 5436416069) (lf 68726792429645) (lf 10201735192)) (node (lf 4094009381) (lf 6107586627) (lf 1666398938913718322) (lf 119858981978166)))) (node (node (node (node (lf 1597575) (lf 126457259802696) (lf 1597575) (lf 1597575)) (lf 16040468655) (lf 52233044189211) (lf 141304224522429)) (node (lf 10182728842672787832836) (lf 8120606745) (lf 141302345490641) (lf 3391797)) (node (lf 4228112411) (lf 140200551833775) (lf 132506789404901) (lf 12483338298)) (node (lf 88858040197222780681601030) (lf 14698537163) (lf 1957999) (lf 16643981329))) (node (node (node (lf 1368199) (lf 138553498501216) (lf 1368199) (lf 1368199)) (lf 1080961229026295952) (lf 68725987057741) (lf 140754603065534)) (node (lf 100615985488019) (lf 105015911276715) (lf 15369789603) (lf 3277139)) (node (lf 6509830173) (lf 15235375299) (lf 136905372803241) (lf 10200743943)) (node (lf 8486322024707295297670) (lf 15906611405) (lf 17114718439) (lf 136349643374616))) (node (node (node (lf 918828892453732484) (lf 139654889193596) (lf 918828892453732484) (lf 918828892453732484)) (lf 11363464594523139899412) (lf 139103322218653) (lf 1157563659344281824)) (node (lf 50031738724379) (lf 8389107757) (lf 128108474179749) (lf 3375473)) (node (lf 11476983971) (lf 12027628456416746422278) (lf 15235375275) (lf 15301927012)) (node (lf 11745468587) (lf 16040845519) (lf 132507192074417) (lf 102266661453876))) (node (node (lf 401425) (lf 100617260679318) (lf 15101321375) (lf 3326221)) (node (lf 981886983818403986) (lf 1564735) (lf 8781695141208057757862) (lf 3473789)) (node (lf 99517413499043) (lf 128107132035271) (lf 16980517101) (lf 12080783412)) (node (lf 12684992683) (lf 1802436) (lf 17181909224) (lf 131953610063926)))) (node (node (node (node (lf 873787397950718084) (lf 139651399532616) (lf 873787397950718084) (lf 873787397950718084)) (lf 12819226791) (lf 122610379350219) (lf 139104060407996)) (node (lf 10537312403) (lf 8120508441) (lf 1013431976714698912) (lf 3359035)) (node (lf 10805829783) (lf 1144019321196298398) (lf 132506789404873) (lf 15033475168)) (node (lf 127004935774371) (lf 6241787981) (lf 69826572574799) (lf 17046683665))) (node (node (node (lf 7379382255801213173892) (lf 136354743648356) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3959873587) (lf 123709890977997) (lf 141304359002353)) (node (lf 6715326495144419672198) (lf 855787295844221098) (lf 1859779) (lf 3490145)) (node (lf 1008894837821505680) (lf 55530505183301) (lf 9150666052579048063144) (lf 12080021511)) (node (lf 3288670247) (lf 7449747535) (lf 17114718383) (lf 100066832859176))) (node (node (lf 385055) (lf 103366241173668) (lf 1826911) (lf 3227907)) (node (lf 102815008792731) (lf 103916399665325) (lf 1062975421309026468) (lf 3482023)) (node (lf 8338730055520019054755) (lf 15503794375) (lf 129757540335786) (lf 16107233392)) (node (lf 102816082649251) (lf 62128917192777) (lf 141303419314353) (lf 125356405981236))) (node (node (lf 1450129) (lf 3691421737) (lf 14967070879) (lf 3260687)) (node (lf 6241624093) (lf 8523341879) (lf 62129454243941) (lf 3408255)) (node (lf 125905692598437) (lf 1044949476249747652) (lf 15906676941) (lf 12483436602)) (node (lf 15906250925) (lf 14765555860) (lf 8389615707) (lf 109963645616186)))) (node (node (node (node (lf 1122437) (lf 131956025983066) (lf 1122437) (lf 1122437)) (lf 7583703087) (lf 122060556427466) (lf 1720444884832075838)) (node (lf 12147990677) (lf 94905178124558541550600218) (lf 1153045214430625952) (lf 3522881)) (node (lf 12819095707) (lf 1441185969645944864) (lf 128108608430249) (lf 15436128358)) (node (lf 100617059360931) (lf 13758980293) (lf 16175194343) (lf 100065759117336))) (node (node (node (lf 630801) (lf 136354877866086) (lf 630801) (lf 630801)) (lf 12148170899) (lf 16980353243) (lf 141304358904033)) (node (lf 84122774184073) (lf 855786745484361882) (lf 13134568226422340206660) (lf 3424613)) (node (lf 2885984291) (lf 125907840311491) (lf 9150666052578913616040) (lf 12482723847)) (node (lf 792726454291169416) (lf 14027448519) (lf 1974385) (lf 123156577386536))) (node (node (lf 1695889) (lf 103366241058964) (lf 69825364451407) (lf 3482023)) (node (lf 120409073885339) (lf 139100906021021) (lf 13208364209916567371814) (lf 3252619)) (node (lf 55528357437477) (lf 8486430125394151096454) (lf 62129722662989) (lf 16912539772)) (node (lf 837765199746654370) (lf 8265082710607389065360) (lf 9445818464107209818288) (lf 138550545711156))) (node (node (lf 10134659219) (lf 991287) (lf 17114587295) (lf 3277083)) (node (lf 14832345243) (lf 69823216705583) (lf 66528037642343) (lf 3539327)) (node (lf 8412490009117514285188) (lf 1044949476249731208) (lf 139104396091621) (lf 15033171985)) (node (lf 8707709976289488486564) (lf 1622166) (lf 8255135803) (lf 126456320278586))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 119860189937736) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4228243495) (lf 8120967193) (lf 1711436585126035516)) (node (lf 12013756563) (lf 991285) (lf 12986944728738600452128) (lf 3162411)) (node (lf 14832345237) (lf 140200551866551) (lf 62129454227497) (lf 12080021509)) (node (lf 56628003282983) (lf 14698520779) (lf 139104127590605) (lf 15436226662))) (node (node (node (lf 581639) (lf 126458870415456) (lf 581639) (lf 581639)) (lf 132503030833321) (lf 68725987057755) (lf 141304358756543)) (node (lf 100615985504407) (lf 103916399648939) (lf 15504023779) (lf 3178833)) (node (lf 8191210140627843104918) (lf 15235326147) (lf 136904835899561) (lf 17046683653)) (node (lf 8486285992611741450374) (lf 15906513101) (lf 132507192058063) (lf 125354526933016))) (node (node (node (lf 1417373) (lf 139654083887216) (lf 1417373) (lf 1417373)) (lf 12550824083) (lf 16980386013) (lf 1157564759124410592)) (node (lf 87971199090824) (lf 68723570860077) (lf 130307497681093) (lf 3457383)) (node (lf 11476967587) (lf 8412634141899923931268) (lf 16040878283) (lf 15033171975)) (node (lf 1400875) (lf 16040714443) (lf 132507192107241) (lf 138549740404776))) (node (node (lf 1695903) (lf 105015642742935) (lf 123710025195679) (lf 3244301)) (node (lf 837756402579759250) (lf 1135011022429913244) (lf 131407143297191) (lf 3391869)) (node (lf 95119098552483) (lf 114912455614661) (lf 68726792429613) (lf 11274616849)) (node (lf 7315234853) (lf 6107586579) (lf 1859763) (lf 123157516910646)))) (node (node (node (node (lf 1335443) (lf 131954818023496) (lf 1335443) (lf 1335443)) (lf 11745452199) (lf 51133398278171) (lf 140754468831452)) (node (lf 86321931657363) (lf 335897) (lf 141302345490593) (lf 3424565)) (node (lf 6375596059) (lf 140200551833759) (lf 136904835916005) (lf 13422362629)) (node (lf 88859811084653856798556166) (lf 14698504387) (lf 69826572574823) (lf 16644186232))) (node (node (node (lf 1630343) (lf 139653010145376) (lf 1630343) (lf 1630343)) (lf 1080961228892078224) (lf 68725987057693) (lf 140754602934462)) (node (lf 10671546515) (lf 105015911276699) (lf 1892579) (lf 3359067)) (node (lf 123705863954585) (lf 1017924579749298371) (lf 132506789159081) (lf 10201653272)) (node (lf 1384489) (lf 8707854109071898132676) (lf 16040911055) (lf 138548666662936))) (node (node (lf 253969) (lf 103915996995733) (lf 16980353229) (lf 3162371)) (node (lf 50031738740763) (lf 8389107741) (lf 1062977070778040516) (lf 3408241)) (node (lf 12013854883) (lf 13490512067) (lf 130857723248842) (lf 15435874311)) (node (lf 102815948431523) (lf 8781650092566125297862) (lf 141303419347177) (lf 109963242962996))) (node (node (lf 663569) (lf 104465886920854) (lf 140202833862815) (lf 3162383)) (node (lf 1946378261) (lf 4228341815) (lf 1044962122311188646) (lf 3539325)) (node (lf 125905692565667) (lf 128106595147913) (lf 16175177933) (lf 12214255633)) (node (lf 15906218155) (lf 1802388) (lf 2097401) (lf 136351656640566)))) (node (node (node (node (lf 172037) (lf 123159932829786) (lf 172037) (lf 172037)) (lf 16040452263) (lf 122610379350171) (lf 1153060608667254972)) (node (lf 12147925139) (lf 1531963) (lf 1153045214564941984) (lf 3391803)) (node (lf 12819112095) (lf 1144019321196232862) (lf 132506789404841) (lf 15301640197)) (node (lf 100617059377319) (lf 6241755205) (lf 69826572574767) (lf 17046839422))) (node (node (node (lf 7379454313395251101828) (lf 138553766936676) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12282405043) (lf 139103322218715) (lf 141304359002337)) (node (lf 1253401) (lf 855787295844221082) (lf 1859747) (lf 3514795)) (node (lf 1008894837821472912) (lf 11953832472922519257092) (lf 8855486620552901755048) (lf 12080701492)) (node (lf 3288670245) (lf 6375989319) (lf 140203773452495) (lf 102265856147496))) (node (node (lf 9961593105864873607174) (lf 103366241173652) (lf 69825498701915) (lf 3293443)) (node (lf 120407194837147) (lf 103916399665309) (lf 1062977070777794724) (lf 3359091)) (node (lf 1351717) (lf 13893165251) (lf 130857051963562) (lf 16643981319)) (node (lf 11745452195) (lf 101553310987325458780586000) (lf 9445818464107210014928) (lf 126455917625396))) (node (node (lf 1712273) (lf 8120623157) (lf 140202699612367) (lf 3293455)) (node (lf 10805813403) (lf 8523341871) (lf 66527500755045) (lf 3441023)) (node (lf 125906229469349) (lf 936859236700815496) (lf 15906676909) (lf 13422362641)) (node (lf 12684992677) (lf 14966907031) (lf 8389615675) (lf 119859250413626)))) (node (node (node (node (lf 1220741) (lf 136354072559706) (lf 1220741) (lf 1220741)) (lf 7583703081) (lf 122060556427418) (lf 1720444884831944766)) (node (lf 6641530511650192507012) (lf 94905178115550791936065562) (lf 6913040483) (lf 3547567)) (node (lf 14966579355) (lf 4765294659) (lf 136905372803301) (lf 16107217008)) (node (lf 127005338427555) (lf 14832738507) (lf 17114734831) (lf 102264782405656))) (node (node (node (lf 9887797121271134814212) (lf 138553901154406) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12550856883) (lf 14832853149) (lf 141304224751857)) (node (lf 720660063086346376) (lf 1548349) (lf 13134568226422340206628) (lf 3457381)) (node (lf 6644080675) (lf 15369543875) (lf 16040960227) (lf 12483354682)) (node (lf 1044931881915957412) (lf 14966989007) (lf 13577312605488510992464) (lf 125355600674856))) (node (node (lf 1302663) (lf 1499191) (lf 69825364451359) (lf 3547567)) (node (lf 102815008776339) (lf 139100905971885) (lf 13208337187768711561254) (lf 3449251)) (node (lf 55528894308389) (lf 1646665) (lf 62129722662957) (lf 17046683655)) (node (lf 1417261) (lf 8855378520966094717072) (lf 9445818464106941382832) (lf 139650057355316))) (node (node (lf 10403094675) (lf 8120623145) (lf 9371954918371161129118) (lf 3227941)) (node (lf 10805813397) (lf 69823216705567) (lf 62129454243913) (lf 1187973)) (node (lf 8412526037914533249156) (lf 1663051) (lf 132507057823949) (lf 15033573472)) (node (lf 1433647) (lf 14899789974) (lf 2072701) (lf 131953878499386))))) (node (node (node (node (node (lf 1204359) (lf 123158724870216) (lf 1204359) (lf 1204359)) (lf 11879702699) (lf 8120770585) (lf 141304224653533)) (node (lf 801725406134829203) (lf 3557105689) (lf 123710025212113) (lf 3244331)) (node (lf 14832607389) (lf 140200551866543) (lf 57731139051561) (lf 12080685108)) (node (lf 56628540153895) (lf 120410416439491) (lf 139104127590573) (lf 16107044881))) (node (node (node (lf 1122439) (lf 131956428636256) (lf 1122439) (lf 1122439)) (lf 797232803100295312) (lf 68725718605901) (lf 140203773386943)) (node (lf 10671562903) (lf 103916399648923) (lf 1876195) (lf 3211601)) (node (lf 1318945) (lf 13624729795) (lf 128108474212521) (lf 17046741118)) (node (lf 8486322021408760414342) (lf 14832738501) (lf 140203907735759) (lf 126454038577176))) (node (node (node (lf 1679517) (lf 138555109113976) (lf 1679517) (lf 1679517)) (lf 6863008549520194945170) (lf 15101304989) (lf 1157564759124345056)) (node (lf 1269787) (lf 68723570860061) (lf 130307766132933) (lf 3309933)) (node (lf 12013838499) (lf 1630279) (lf 16040878251) (lf 15033491552)) (node (lf 1342097980676988962) (lf 14966972615) (lf 141303419363561) (lf 139649252048936))) (node (node (lf 1695919) (lf 104465887019174) (lf 15101321423) (lf 3260685)) (node (lf 981871590655615122) (lf 1135011022429847708) (lf 1071984270166999238) (lf 3416479)) (node (lf 99517145063587) (lf 128106595147973) (lf 13429734148748914294828) (lf 11275477032)) (node (lf 11879686315) (lf 1522266157645053970) (lf 1851570) (lf 125356540198966)))) (node (node (node (node (lf 1597587) (lf 136352864600136) (lf 1597587) (lf 1597587)) (lf 12819226795) (lf 52232909905947) (lf 140754468831420)) (node (lf 99516071190675) (lf 991273) (lf 141302345474209) (lf 3408183)) (node (lf 6375858207) (lf 860289795624386718) (lf 128108608659625) (lf 13422862408)) (node (lf 96218610196643) (lf 981897982156300482) (lf 62129856897103) (lf 16912449553))) (node (node (node (lf 110512261243017) (lf 126459138850916) (lf 110512261243017) (lf 110512261243017)) (lf 1466419) (lf 12839366271999406604316) (lf 140203706269886)) (node (lf 12282159251) (lf 105015911211163) (lf 15504007363) (lf 3277149)) (node (lf 123705863938201) (lf 1613893) (lf 136904835670185) (lf 11274616839)) (node (lf 26940786663461) (lf 5436465223) (lf 16040911023) (lf 139648178307096))) (node (node (lf 385041) (lf 99517816152213) (lf 16980353181) (lf 3195139)) (node (lf 50031738707987) (lf 68723570810925) (lf 1062977070778040484) (lf 3441009)) (node (lf 15235080355) (lf 13893181639) (lf 130857723248810) (lf 15436144742)) (node (lf 11611234467) (lf 1712209) (lf 141303419347153) (lf 119858847760436))) (node (node (lf 1187977) (lf 855784546461073558) (lf 14967070927) (lf 3211535)) (node (lf 6241361947) (lf 4228341791) (lf 1071983720075411622) (lf 3359103)) (node (lf 125906229436579) (lf 128107132035269) (lf 16175177901) (lf 12215001142)) (node (lf 11879686309) (lf 1605780) (lf 2040040) (lf 138550679928886)))) (node (node (node (node (lf 303109) (lf 125358956118106) (lf 303109) (lf 303109)) (lf 16040583343) (lf 121510733373595) (lf 2089087)) (node (lf 10537345173) (lf 94905178124558541550665770) (lf 9445746397716005126304) (lf 3522875)) (node (lf 14966595743) (lf 1144019320927797406) (lf 136904835915977) (lf 15301910628)) (node (lf 127005338443943) (lf 7315628109) (lf 69826438291535) (lf 92369177608216))) (node (node (node (lf 237585) (lf 139653278580836) (lf 237585) (lf 237585)) (lf 12550840499) (lf 123709890977949) (lf 141304358969585)) (node (lf 204821) (lf 855787295844155546) (lf 1876069) (lf 3375461)) (node (lf 1335331) (lf 13490495683) (lf 9150634525732254580904) (lf 12214255623)) (node (lf 128104447402121) (lf 7449862223) (lf 140203773452463) (lf 109962437656616))) (node (node (lf 1302673) (lf 99517749035156) (lf 69825498701903) (lf 3350935)) (node (lf 102814874558611) (lf 139100906021045) (lf 1892455) (lf 3391859)) (node (lf 55528088969251) (lf 15503777987) (lf 1941613) (lf 16644104312)) (node (lf 12550791339) (lf 132505178595529) (lf 9445818464107210014896) (lf 131953475846196))) (node (node (lf 1812111379) (lf 450601) (lf 140202699612319) (lf 3326223)) (node (lf 10537361557) (lf 8523341855) (lf 57731273498697) (lf 3473791)) (node (lf 125906229502117) (lf 1044945627757707400) (lf 16980484301) (lf 13422960712)) (node (lf 15906218149) (lf 1818822) (lf 8523833435) (lf 123157785346106)))) (node (node (node (node (lf 1351813) (lf 138553095848026) (lf 1351813) (lf 1351813)) (lf 97318524526761) (lf 120960977551514) (lf 1720444884026638398)) (node (lf 1237015) (lf 105016045559987) (lf 6778806339) (lf 3195205)) (node (lf 12819095703) (lf 5570617411) (lf 132506789388489) (lf 16643981317)) (node (lf 127005875298467) (lf 15906480331) (lf 16175194319) (lf 109961363914776))) (node (node (node (lf 1286289) (lf 139653412798566) (lf 1286289) (lf 1286289)) (lf 12282388643) (lf 139103053766861) (lf 141304224751841)) (node (lf 87971199107220) (lf 4094124085) (lf 13134550210374361710628) (lf 3359079)) (node (lf 2886000675) (lf 13758963909) (lf 16040960203) (lf 13422362631)) (node (lf 1044928033423917192) (lf 16040730831) (lf 13577312605488510992432) (lf 126455112319016))) (node (node (lf 1433735) (lf 11437260579116744491030) (lf 15101321435) (lf 3383707)) (node (lf 120407194820755) (lf 139100905971869) (lf 13208364209916567142438) (lf 3187075)) (node (lf 55528894341157) (lf 44535120453701) (lf 68727060930637) (lf 17046757502)) (node (lf 3020251173) (lf 8855446076609906966672) (lf 1007715) (lf 102266795671606))) (node (node (lf 12013707411) (lf 8120623129) (lf 1843297) (lf 3309861)) (node (lf 12684894365) (lf 69823216672799) (lf 62129454243881) (lf 10201636888)) (node (lf 8412526040113556504708) (lf 113813212455107) (lf 132507057823917) (lf 15301640209)) (node (lf 4228259887) (lf 14899789974) (lf 1711436586065690716) (lf 136351925076026))))))
set_option maxRecDepth 524288 in
private def p2470574 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc4c0318310911f12c44a5444b889e223a224c4490896012a4e1c04700920b824e0c0a91382030c1b683fa938303f4099811707f126fe0918314937b0e941ed46d78dae178a4ddc169099d240e0158902937316a4183862a936f007401083ee936b0c3423d862c93671d5c034466d8dbe19b2492c4d9124a12ea4d8c01d00420fc24d7c64b0c51269e318862889bb060c26e499f843a170a4c2c4f309751aee36e832f0d7612ea4b9c2b10bcd230e36e86ba909f269c37b403f807e1dbc4c2803f12f6213a439c2bb0bce152c210403f8cbe00fc37e872907f20fdc4b980af133e02741f78321118621ca4d6c51d0bdd26ae46185e6935317c42ac891312de17fa4cfc6fd0e52267a4d3c6c509b126962a582ba91871bf439488c2934708d42f349a1847a179a4cfc23510e721cc2f3499d92e61d8a4cdc767051a0a043b1897b0ed5266611e88fe932f14342f746d38dee1704368c6d30da1265611d85e69327147c2c14991894a05d428784d0931f0bc430d46718ce2015235ac57b128d1ace35a86b2931b015c3948099012a02ca4c5c4a7131308dc2f3498784f61e324c2c2710ed5260e0ec82ba93031674317497f8b3a192a4bdc07100de25e24b5c5f50586180a474c5f511d1197e32f896b0bda1e324b5c96b12f61dba4bec61912e3257c26f496f91661b8a32fc96b12de25c4229842300b6015c244847d082a197a377c6ef11eb1bc4365465f8cbe1e423b9c5b90a99197e3b787950be2016402b8317124e1bbc32f86e30c060af416482c10ed623d43b9497b80e201bc13a827f0ed61d8c4bcc099018925ae4b5897792b21e324bac92b0c0525ae4b7897112e61d8c2f785ed09121df4323852912d525ce038806f12ad25c602d80570876111423e496f807e010c234847108a21df44b6878d08021ddc4b7807500e201bc06180c507ea0fa41ba496f880a1d8a453c4b5114d25b631885ec917f027c45f494f868e253a4b5c4030eed25a604a825892b301c4037827b052225643b7496782ba12f22a3c547057506be0d785be92cb155c25d496386a6145c1bc4961830e136a348c6dd0d21257e37a86c38dba1b0a4aec4ad0a99256e2b5860e92b31d8c4abc0a90185255611a8953894a179a4a8c21d0b7d253e2c584d8838301cc03781c0929b0af4309494b833e13b24a4c4350c21251e319860e8d3718cc306465d8cba1a6a32cc6590d75251611a825292870f4c2de494187a6170a431c3330975193e370864e8cdf19bc02a46618cc200f2331c8630cc50b96164860285c70b9402282e2927f17c430186e30cbe1bbc436493d810602ca0e0c199038124ee1d283a1099924e644f838e8b4b0d642d24937926e202c28387be926f13dc27c87b691071104441435186a2139a49ac59b09cd24ce28984e8926317dc493492f832209aa496c467069e0ff22d2c5a509cd123624680c29257232c37149298b3a2282493c2f30c39249645986b6924715ac30648ff894e179a33bc1750a42129c2b484ce87630ec447f465780aa195c33b492185860a6248fc5e50a9d2476071842092370c841ad491985ae184a2bec57d0095245e2cb8618922b048c1098314918b006400b88c48b070d0426645818b02160a489c58d1223127426c490f893a1372486c49d0b1a13cc26d490b833213a2484c23d060a0ad2483c4790b6a18a2482c35309cd240e109806892030d1c26c48ff87661862345c6e70d1523f622f83f88d731b9c35c45838b06012a47dc35307f923e619f83ea91ef14bc2f743b78c3a0edc30d48f5846e0ad2479c55909e612f2478c2d7056923be2d8862891db0d0c02548eb846a09a2474c2c10c05239e237838b0841239622f841c91c70ce41f548e18b0e012a46fc35707fd1b9637386e491bb11ac1fc48db88a6187246cc6370bd5235e23483f891ab167431448d3871a1082468c4310839233e32f86ef0c35233631f85ec91971bc437748c988e20ffa463c4250c05231624e84be9187090411f80128d031b6c34048c18b3613a2349c65f0d2522fe1a383fa917b14342f548bb86a613b245cc23504d522de32085ea916b0d4c1fd48b38de21afa25ec49d097922c60838451073a0eac2a948af8c7217b2456c55f0ac200f2455c09507d9227e1ce889e9153134426783a90afe012a451c3c91145229e0ec8554914b166c2aa48a3842e01a2450c6370c51227e1cf860c913b0a9c20e489b8956179a44cc5a70c6618a2362c6d30d89225e184847b0c5d225608382b491270ad4091841c8d7b038c20e465b8cb61af2448c3ab0a99223e226804a911b0aac2f3488b895a179a444c59d0c55221e29785ea910b134c266852502f1220e21f804a91030b6c438487f8a9e15540fc839f009521f63f282750fa121ee109815290f30e140254877873a0e6c1f8466f8cde194601e86510cc521d6259838d0aa521ce25984b500251936002803d0c9a1b7c33048718af215dc025486f871611d420d486d85f2186a435c55910d30b24300486786a60fda432c00500aa193c370866e90c71944430c66f00a9196632c86e890bf0c94191854c90bb02a41fd485b812a0fba42cc33d07dd215e0b3825690ab02641f748538132095a428c28f0f65213e3b1884d84f21dba418c27b050a1f2227dc4fb106620ec279884089f7213441784fb1061213627a85031071) (q (ReplayFast.packedGroup 6 0x1aba52ec0090d39296e00486d894b31fb452987aa83bf04ec0ef81c694af02241254a55815209a41fd826d047e09041f583210055294e2298a3294a302a40604a4f86820faa327c33d07d51286308860f0b0e220a24fc4a1093e193a525c4a7149529360a581da949715c42674a4985da1fc2523c23f04821b5a4cec99d0edd291629185ea9487129c2694a418ae2183251fc4b5039e153a51ec00b000e00aa4dec4a50ad226f24e2c4a70aea134a4dec50b099d26c608183ec929718444a5860c913f10ec308860d03f226c44e28a3b0206012c44f841f00fa26f251dc43b07d928de1fd83f906ae0d5423e80630349194e51b87b10bda0a3c3ec43e587ca194a51bc281146d28e620187ac946f17b451087c28f071e0c3a6866e946b100c3d74a3381520fe249dc93b07b528c614087c2945f02a41344a2d8ae228b4225860c90cb0f941f180cd10c928b62c384a70c1e07d40f584d30a9e154c19e83c5127128ae2868523101528a62b884cc85fb0bf417d866e944f1794134464d819e1932512c5170bd5288e11f81a494430a3c14287b0943f287c13e82890f91287e3d882750f6528762fc85f70fe9286e0e5855094330fbc19083fa942f20a4212881c942b11e423d800a94270ef41e38378942327f419483fa941f07642bf427f84fe1ecc149879a84ff09fc13e8796941b04740734a0b905a1094410457d8afa012c1a184d29413084410a8152940f06742774a0583b227a42a74a0393d21532500c067078627fe2aa81ed03b527f6016802907f5249e49389c185e218724dec11d01c9249e49387de927b1fdc3f984030f39138e1e5847d00c604842dc84e307f5244e25a879f8472179a3afc5f50be2200a3adc4b30bcd1d5e3ab875b0802101c3d1475b900e10143cf475790521eac201880e8ea70cdc1ba474f895e139a3a5c2390bce0524129403580de00d23a3c7470f6609e43cb4747851a09dc3cd4741904610143d2473d802205441c785548e7312cc25a80128e6b1cc422883ea8e630fbc08283ea8e5b02bc13447298be617d43fa472783ce153a391c32306721c6a390c247005200ac136471d805a00ac277471b8a9a07b42c4471789a61bc60a286f08e27129c2a784cf02a21bc2387c3a907560fca385c25704aa07d40bd47098a2e17ba37fc5ef015227041fd80c106d20fba37ec38d065907b62a681ed0aa91bc60f4817882b7056c25e46e789e6244a009c71d00251b7e38486e68dbb1c8c36f46db8e261b7236cc7210db51b5e39386d88dab1c3c36b46c98e0e1b52358c6ff0d911ab638d86b08d571c5c356469d8e061aaa34cc70b0d39009e37e86988037006c013401f803e26f2034c207127900d600d80348063006c0184033803600ca005c00b00d100260048068800f001c03440138ea6004a373c73900251b7e3ad80128dbb1d1c00946db8eae004a36cc75f00251b5e3a080128dab1cd400946c98e5a004a358c74f00251ab63a580128d571cc4009469d8e7a004a34cc7290025017e02f801280bb0174009402d805a004a015c02b0025009e013801280c3018400940298052004a01ec699007901563588054800b1ac400246678d92199a32ac6c90ca9194e36d86528cfb1b6c33e46858dbe1a122f1c6dd0bc51a5e37386d68d2b1b9c34a466b8de219aa33ac6f10d5919ce34e86968bc71b642f1466b8daa178a1f3c6ab07cd015633a80548ccf19cc02a403d8cd600f2332c66500791956333803c800b195400246538ca600124d4c4f31351249624e892493d7129c4f549c7847e271a478c23711e1259e27c8966914b12b4452408b802a022a436c5f910d9058600b816082c7005c0b1418d804606320c5c02303150d2e012834a866b006419a43d580da0f52434c5f110d1278629185ee937b07a44f0493d80e627f248dc0751379228e016891a838314640e043e1805224f21efc07507c10d6e016835a806b009c01a43db80ea0f6a1eec07507bd027603a83dc803b007404e422780e6089a115c073045508b6039822c826301c4098413580e204d2018c027006100ce0138032868b00b445140b3805202ca0d4c02b0351068e01581a2845301cc1144181803e0602099c0710265069e01581a6835700ac0d541a580560692010c021068905fe00f817e82f7007c0bd417d803e05f20bcc01f02f127f60f3822893f7012417449f98716106a4fbc38b0aa527d6237841a93e70d64277435f86be16f24f8c38b095a16b42a649ef8a3217ba1e6c38b079927b62a1841e8d1b1b7434649eb8ae615341cd84cc93d315b42b7804a915b21c4307466383a20aca17fc5f10b26165445682ff0cc627a2336c66d00a922b62f882ff115a0b4621682d10c0527a630085ff05a20b3c215803c85ff0bfc22c861c915b198c4564669807a1ac433449e78a4a17ba4f2c5f10c01193e3278004923f247c15946e183ae0aca34fc6e10d3d278e2d5862a93c305140bf49df829a052c15949dd8be610942ff49db83d20aca251c5ab0c5d06260c484a309b527660ec82b293af0d341fb49d588e218ba47ac55913a11afe47a86be93a70e2419649d18b7e18044e7c6e50d9915fe15d82b301f221fa2bec57f0af927360cc8266939714144a849c984660be414c49c7833e09ba4e2c43b0c22252e20e841b03f203e444f804a8627047c09183f88623) (ReplayFast.packedGroup 6 0x45c0984139860a0aca087c1750aea15cc12982570206012a079c77d0012001c36d403d895a24d200cc5f10ab21274279858d0272186408784d9124a26a436086c300320e5435c86e50d9e12f430085070b7a03cc0f1803d0762120c354836307a9043e2c685f102721864279849d0ab20ccc1da810f0d9e1b3446186e5097617fc18e86a1072a1a7c19a410f8be2163409c8619076a0ccc012861b03fe043c279849d0ab2141c2de866d0cae1a9435181610976196c37585ff0726120c1ea4161876a0c741a541398b1a13cc24e85f10ab21bd437986f711861b0c37286d1097a12ec462890d035e17fc300850703c604e41ca80f30cd219fc434816086671634279849d0be2156419986190dea1bdc46186d106be12ea199c58d0be2199c2c684f30ab20ccc1b085bc866700942c684f3093a17c42ac86cf0d9a1b2c46186e5119612f425d88c50bfe180430d81e3066603cc0ff865108b5199e279849d0ab2141c36786cd11861b9425d85ff065e081621183ea83ff16342798559040a07fc48686bf0b7d157e08c80b288b70ed4087886088170fb41f7810711d90ede2f289fe85f7002400580288283116c48b410d87f60f1c45140ed80f6007202ac09f0df20a043e082f10e5e1c043b282c30bf208c423f8a210f86050420586f305f6186c1db858b0b1a1efc2af86e90dc61a3434982970532043433380550cf21a240ef824b00ee03b4141808a8abf12b416185f90c02155c2ac87bd0a1a1c4a0a0c7010eca0b0c2fc82310c3a1bd4379868d0dca1a544b586010ac20a5c14c80ef0abe156421786550cd2103433c867f0bc605040b1824b016e1bfa339c45f146504f609e8162884f233c371440b858617e411886e50d2a25ac300856108160a642af80ef085d102e22e845b058617e4118896b0ac2102c21384290532194433988610df60bea381c6730dd91bfe06780cb01151be604f8a31050223343e246d387da0fbc22186b386ce1a3e19080208cbf10c41f646538d4a0f522c2c46b08ce28f2283c06d00d6170217dc5f905f6165430d44998b0a2382216c42d00e201d432f849a885b01c403a849885ff111430841b187aa00f435441278862293a04fc09f0fba1ec409382ff085a06c4229828d0f3228cc0dac2770f9106c617882c10bf21f443d8861d0dea1bcc46186c30dca23a43008423084a155c3e781b50f9a0a343cc83eb07da0cbc04880970ca6141c2cb87d50bde14740d887d28a0f1dac38384f10a0e14043e987d5094a133c19e83430d9205b402546538f32108c1f6809701220fac3b587070b16217c36484b50a9e15340e788788b2f14442f741b58de61b94474842b084617e41608601058e1bec32e86f50d86230c3b48705149e1f4c1f58565065e19440da87090faa13e40d8c49d14c206c426d41b585e21da439987090faa165c2cc8a6110c204a40da831a885b049c2fe86470ca50b1e21682c70c051a0611f8a768ac30b14242c5610c0106be4868559035e12f2093c09f0fba17e43e887b10ca60a543ed82ff0c7a1f5c178821d024e114c22a87cf090a1f3428483d30d021b4c30d46818c7a1f5c3ee858b0b1a1f542568a890bce0e2c1c684030f3228cc18883f90106029c3648a6b02a2053410c854f03e608b2242c3f7068e0d4c3ea858d0c361bd436186e713c21f4a093c7b1043a0bc42fc87d10c3a1bdc37c86fb0da21acc32e828d0f3209dc3e4868106ba14241e980351282155c09384850636108c4a6468184ee1f2414687990f9a1dac37f46718646174e1cd802085ff027c53642d188021f3204fc09f14c9063621d83ea826f1004409409f8d5e0a0451b85fd146217e4329829505e2299c04f87c105c604dc30e82830f2e294c13887b2826f1ee43818767058617e411886f50de61a343728695050625ac3008299052e1e5c2118557018e07141f683eb0bde022404b85d3049605540fd804b0736107a04fc5f914ce1cbc380876504620b4430e83b70c36114c22c85950b1a0fdc1fc86710f7e0d5c04f8681095a179c041869d026e08fc0c687b304be0bfc372868e85a31c043b282c304621bd4379868d0dca1a544b582d10c020a6414b81e1084610ac2ac86650caa19a433e867b0d12295c068800100ee058c1254a5780a6071c1f6813b14ad213e29485ee8693165c1a4884f122d2a36212896a951702245314a858182030c07e8132946f0a043e28295146e114c22a87b908760fe420e83ed0232020453a809701c928de14087c505e21c0c2fc82950c3a0a0c3cb8a8b04e21ecc5198a3701520fec1898a8495170a0c3cb82310bf20afc17886f30d2a0a64063843b083e0fb41f58271064602443d98a7d0d391a86350834a95131534303841a824f049c4ab4a7f94fe106a543c569099928c65108a3094530d045144a85878e11f2541ca7507d9226e11f889a938317e44e04a8194ea107a53fc11d083d29f611f8a7b896a179a53cc1a109dd29de0cd826694eb03dc03e801c94e70afc14c4a718ae2184a0f0c2c50c02078414b415b8aca056a537c4050f3129b63ec828f0f610e661cc83da94d71dac003800b00121b22389c7130bcd28de054826d04d208fc1208a370e4129a61a083ee94cf109422a896b12561872532c2810f8d298e21183ec94c3127427c84be94bf080c0e346af85021eea217c42f0caa))) (q (ReplayFast.packedGroup 6 0x2be61e28af78842232420d8af581f6281a579c3f915e301ec0594aef804e110c223804a904310e420f461f85e6187a2fbc5f7109617cc41045f78be217dc40f4aed908617c44224aeb804e001c005898e95d3154c2a6821103b52b9601382df15ca0b742254ae78a9a154425a820f03b52b9601382df089e22b2571c027087e110419a88ac85bf009c16f860c95c3009c1a08a4f099a134439883ab03ee012a56fc3c1064e0e3a56ec027070a012c21b80d508392b6e28c84e89177146c45d4ad9815e09ba56bc24504861b22503c119140d02e605c80fd02612b5610b820f0a9d2b4e06d82b895a3119c567c34f07ed2b362d386289597060c0394ac9815a0172563c11f010d0ee61dc839884bf0be4119825e958b00643eb4ac383ce089a560c66712562aca43dc027071a0e1406d80e3009621ec02f4abf95662af649589c095770ec42ff4ab98f6a09cc3ef4aa98ff205743da4aa184e22a7614087b2949b108420d80fb01c928f63fe85590ff1281e04080e49403009c316897b0c5127f6013800705f5272624e89c8930b12744c249c989b213e427987c093570f242a6499d832a099a4cdc133026a03f401780c0931b040c174439386160e4a477c47911dd261e01380090016001c36e497b823e0d124bbc2150f11256605883f88f13009c3c44783804e11ec50a8009000e2a24015802904dd015630b8054867712cc19d472d84821cb21bfc02701ee012a02ac24900a907862fa81e086770dfc19d4723864a1c8a39ec5e50e791c6638c8782858f17d416345618bea15824a6c3cb14011dae2fa876a82b713e40ad41418bee0502499c4b1140d24c62fc89c8920712d454e49018b56253209cc23d027121361068a4c80b30f0402c44c5898a2a820a2c14513f9157e040855e8f2b009c004800700161ab21a8c3510f23009c003800b00121c723c6c02712051e260048a3c8f0308d43bec0a904d51dde006801c8edf1bc42a7402792b21e344cd802713ce1e023b5c2c30c011d9e1448a6a82f705140bd476392020dd226ec1d90a9d10b60c88266838308d444540578b4624ca020c6c309b900fe007801c804f010401f825d00ae1df4013899d08061ddc1f58337135501ce24e84da80e308d4133406f828605ea020c76f008209dc3b3405b88aa24c202cc32706b5010e29585ee80831dbc4c384b711ee00fc039806f00b2010402183eb07da0084008832107f626342f7817f0a3206ac0dd405780e210b44bb879100b2015c02d89590f1a19043c4876b0ec625ec53585ef04e20a040e0876e8ed71dac42641c18ece07042928aa880e301c43ca4723867a1c8a55bc1db144716e42a7407584d2288c136407180ea01c401f846909251e1645c83168ed701cc037828d05061d9c3b581c10f0a00643c081750a4a070a554c78115521e1255ac5f10c312ace2fa82c10c0125de216863f12ed2ac61c6841a955f0ca41ad4aad81c60ae2552c559154a12ea013c03f07d60c941f6805900ae016c25a8027012202543b1828314d52aae23e83f8955318fc31c879100321e52553c0e3083d257e4af861a954b196c37585fe95470c940104aa1864a294a54fc09907d90cee2b9833b0a9a0f241964a6d8a1e29b22e9c85f0ba51c16135870504d12a760ec85529533095c129810315312a6e16982d500952a660fc804a90f712d429f81f710f615fa54bc307152b16cc31745678972159a549c47301be10721f2c3ab020e012a1f1c3e307c92a4611b834a951f184430682db0b010b7e43882df0c21218e0cb84e88ac7158c4314a898ede0024003800b0dbd29de11c823b131d29b628a8588872b0e5420e4a678ec6002400580070d6126de0da87b0866726dc1994335936e0cd22c2c9b70b090bee4db82fa893326dc24c435f936e0d7a456c9b71159043e4db810e881726dc205494b936e252a250c9b7094129564db8a54947b26dc51e457d936e15f2516c9b7145928164db8a04941f26dc507405f936e017a501c9b7140501764db805c805326dc0144721936e1c82030c9b700c100ae4db802a805b26dc016471d936e1c72508c9b71421112e4db844a889326dc224457f936e15fa4f4c9b713d116064db8580910726dc44148a9936e22a2442c9b71109012e4db804a90ff26dc43f4871936e21c2440c9b71101295e08380fb056d294e1d48020946f0e6c1c74a3181f203924ffc1eb0aa527f60f481da935303ec073498f936e27f24a6c4ad09dd18161648604926b02c413449258a5622da48bc4ad0b5e1a7a476c6330c5523861ad83fe919f02c413740138032004a462c3050c55227e20d887987961532389c26507fd1c1e31785c70c591c1610981a48dff087416489d089d712b427546fb843a0f4c2e046f9817a0d841fc46bf8a2a13a2354c67d02c51a8e10b83168d43075c18382ba890b075c15d42cf859e121234fc1d70a9d1a3610785548ccf17e44c746578be20b9224dc123023a0ada241c06506b5116e27384ed0b5e068a1dac0c50182044c09943b18cd61b8a1cac3c3083d0e4e2d9862a86c3045c09942cb8aca0b2c302435f8aea15cc025434b8132095219ac2dd05be012a199c89f0876184430682d905b60ea4025431d81b6107a166c2b503d60aea0ffc1110925078e0ba84ce83631ae436641af8c0217fc16682cb072606c20b0c4910936) (q (ReplayFast.packedGroup 6 0x11bc5e989fd07f52fbe2e983a717db1acc1fb4b51842e2d425f5c06706312fa63f782770f892f5e11f824100c12e4e21080fb023603922e9cb930ba62f5c2618ad5067a2e8c1a08beb17d22f4403086d517b2147428685b90a9e0aac47f4beb97d2189c446854e97d3107415688fe97cb00b44644bdb953609625ebcba30ba62f945eb8b9317b60cdc5e8898e97b72e8c5e8867117b60f2c005898e97af2e8c2e98b93042e0c045eb8bdb0ce20d9c1f283ed17cf2bc41fd4be58ba62e4c5f1cab117c31af45efc029005a0ff25eec5290a2e16e25edc551055e107a5ebc21710be017a2e9c5d31746130c56a8bd706292f6600380f297af2e8c2388bce93f327e400345d397462f3c2e98b9317462eea5eacaa315d12f3e5de841c8ba72e4c10b8bd310be174c02f8367179d2ea64198849108e2ea441d4bd3842e286c57340f380c21b64200845f01e52f4600383c3154d2f3e1f6807b07f525a611d8968979b287c5e5cb950f852f263fd858d0ff92f1e3e28bc585021f6a5e1c7ff0fb208c414c4a73846229ca187c067061d2f0632285db0a612efe11a825695532aa43e54bbd97560fb25ddc46f15d52ee61fc83f713fa02bc1aa802c976f0d9c19b83fb015e017a5dac7bd051a1e925d9c36f07420f6a5d8c285175f09c43f64bad81f2281a5d5c07d17192ea600c8840974f011c02482e6974b230c25d4ba182d607ea5c9cb9317462e840044ba38246046c20e4ba1896a2b525cfc6470bd92e7620287ae83a7074c0a94b9b860e0c240044b99851e1f1a5cbc75f0bf220025cac2810fb1248634a8920972712d41c5854d1696106a5c8cb8f013e20025c7c09f10061fe43fd80190ff92e3607b80e490f30f0c43c4b8b846224825c4c4ef029a179a5c3c7d5170b0a0c3d34b8386ce0fda5c0c4b10bcd2dfe324860c96fb036c08182b88027004c3554b7b80960e145014b79846e153c2b689e915a72a6c5694b77823e046415d4b75887a0fb25b9c0c513ce00d25b8c46b08ce2d3e0048b4e948310ec5204b6f8b3e16844fe4b6d8bb6175410381e70a42089a5b5c0e108392da62f2825696af12940c98b5696cf129427384ef0a1e068a5b2c51b095a16ac4824b49847608e45ac4b3790aa02641f683a708960cd4584c17104b52b661fb83f906b2284605389fc8c9b129428784e88197032c32648cf81f203a2311c47b0c451e2605180868c4711e43c445b5848208fc4c744e5861a11b431742fb89ca11ec23c82fb0c4a18842da87830bca1e422dac47b08f216d40d086230bca08fc5ac84ee8c47068413788cf07ea24ca2dac241000e068456c42fb89ca11e423d82fb015e0904003830b16110bee272847908f616ac315830b0b6a0bec508879089cb13943118b6489cb00345a484e506160c344f944e59692090431784e515b1188e311862f166e271c5ac83fe8c470c2c18686230b6a27cc5b38061095e1afc13284ee96cf0bec2754b658c5a18a41868b37068a0ff25b1c2c30ed61c0e381829891db16a44764b6187de1cc400e4b5f942a2d760ca826c967f12241f54b3595de0fb459f801c8d7f002c1aa8b348b47168c35f4b5b871a15325acc35700592cde0588b36919f233c1378ad9166e2cf45aa8028919f0c344674b578a1e13b25aac35709dd2d4e0578b3c96a308242ed4b4f800e002c36b4b4d824219f25a5c3cb0246085c0044b49815e0ffa33ec5af0b5a27f2332c67d0cc92d1e11a89cc93a308744e849f386ae0d64003802c8b6b067c25880090b6a27ca5a2c235165d13ae275879109c20ffa5a1c23513392d06025834307d52cfe02380fd013a124a59ec4b1095e00a259dcaef07d92ce60b78256966f16d42db89fc966b28541ff4b33860a18ba56ec46515b92cc62d082230bb12cbe0cc826a965b0fb41f581030752012a595c41d0836036c1c2804a96530b643314b27846a2a62096c29104f61e6a092c52911b10296096830d014a0492592c1d500112c8e16d82d90095256e3198a8f12b62c8616c844a951f18cc5474b1f83b2054a58ec0e70096046c16c81cd05652c6e43886129633167c2d08006962f2c5c25984b50d392c5e2a685530422167c52e48c788121ca446343e581220fb2013c02707c92a660138a98951f009c5474333804e0cca19ac02706691616013858485f7009c17d4499804e12621afc02706bd22b601388ac821f009c087440b804e102a4a5c0271295128601384a08afb009c2be4a2d804e28b2502c0271409283e0138a0e9407009c5014009804e0022003c027000d002e013800a942b009c50a444b804e112a224c027089115fe013857e93d3009c4f44581804e1602441c027110522a601388a88063009c0184033804e00ca1a2c0270689012e013804a90ff009c43f4871804e21c2440c027110126a615c82b3023626a2275c0270f12001c0058009005a13aa27ac49d09ea12ea58ac56b0aa12c4e013843d0872012a588c099161f04041f64b0581322c12586c1f704b1296e013800b14b526ce013847508ee26ca585c027161611ec23c80069617009c23d84790012285436c4b098c5625dc13744d1804e05d40f184d107522a62583c2f310892a6e0138a9a960b0d2c12b8b0383ea2c0608382e695ff07e40fb825a95fb009c438854e94bb009c0058a5c92f7009c13584ed12f613a257dc9cf0b79) (ReplayFast.packedGroup 6 0x31340254c5794b6313e13d8a889893312405e864b08e218b2624c59d017a27525f3c04501b2076e02f81da92671f0c3b3c2770fd919f611987ec83ff1e44499871c815719f421d80ab0ece29fc338836f0c1a313c324846503fe10723b3c67d087602ac05e8be70c262f3c230865f1856040c1c2867100960cd41b881f103ea07ac3b385331892300c57e8c1d0bca09a462b8bb10fb1315e5db83e5025931264bb81ba930f12d460e47678cfa10ec3098be7179e197c6158385066a118462489870ecd30c622f841a97cf19f421d80ab0c1a2f3c2388648976f0a143644ab784220e14601854f039630c2108c54d0422154a4c3c4ad0b5e300c2a781cb18620fb23cac431179d19f662b8473015619f4624853118ae313c5d48c4908de004c1b3833f06e21e541f68b13082610540e58c330aa6017c5db85e5010e028c096479588de004c5f38ab7043e072c2a78215183e05940dd4013800e261c3ca800900262d3a62dc1cb18b6017a55bcbe70096025c0498ab697cf12d460f4ab7956e017c62f823f17cd317e616812c956f002455b4c5d8b66286a62dc18f02a53166601805e98af02ac33e8c49170614c262ac16502a5314e03185b91849309e20d838b07da2f3c6138c5180c616e2627c0ab0cfa312460c8530989b16cc0e5854e9897037c02e4bf18ffe20cc423883b17e22102624c51b13e212b433880210632153441080470b5e047414f467d815614ec2998367095a27c41fb88b508e627f433e854f09de072c4264c478cb21daa622c17104a5310e22f83f698831f9c00c87ea985307ac12c40ab815610ec6148483187f0e6c6158a3a985330a41b380ab0876248c30985c7067e28ec19a810305c228fc60f4c3d85e61f7a61dc0ad010d30d6161829c983f0fec60ec07b131d300e25a8b250a9d02ae6018c1d074e0fa458984310042120c1b78c1f015630d42a28c05187130d6619805d01be10840908c390476021a619c4b5039e154a055cc1f0c8a309451f85db00ba079c0f781f10a9e17945f982590156027c50f87fe983f191460f85db03ce07bc11081f10a9e15442f2838b04b21d9a60ecc1d09060e6c617cc2b07d9309606a80df184a012a60ecc2906ce30741f68473083a03dc50383fc983b307460fc5a11632167c61a4c1d9852144c60e80bd067e0fb4615838b185e30cc25a854b183e1d9c0d3804b0442086260ecc2906ce30746164c39813e28843ff4c378b422c6461aca5d051e296a619c54f185e2c9461881cb0ecd30c602581db0126017a617c09b012a012c51f869d051e1b62616c3fb0bce02bc25a80289857106c5d9841e985319c429b859b12b91d9e0038a5d0ece296a613c41d179e0dfc03e8c25947e0172611c6d904f61b7a610cbab04b1307e1f680970e8d307611a823f0482306e364869d05121b62601cc0318330d9c5f54c0388e20c625fcc26904ce00a40cd89fc976704745d54a6788de11cc1fd872d13fa1a044c745d384f62ec43e444918fe610043fb43cd86de124218cc67100420e9c20d429f800e039205ec31917f20a7c18c85d3074e305c05e84c3099614342928b1318062f5a05ec5d3074e0a7c60b83190d660084218843d07d22c4c1b8836f0a5e145c0e880bd17ae12d45d98551042e2f741e5891d00c102f61838309079a04cc00389fd14ba02f41468a6698070c1c6014c0d846e303260bc51d0a52008214fc31917f20a7a60ac20f041207ea5fcc3250646154c56a885f055e10840918bf898131f8420087e497ef07442a9429f8632174c1d38b1317ee0a7c2418c090986143c5eb4c098ba62fdc1d383190d662c4c604821714362ece20983f6890714842968020853f120c2e98b1306322ecc26583410a72245c115829f11fd304e2f38c11848a090c4c74bb386322fdc2418bb30a6612b448b83170bce0914121805c976708f45d98c0f8986179a5d9c23d111614ca241c5d308760c64607850b0682130c2188bf70c8a2ecc4d08c0909060c5a5d9c06717662d42607c5d3074e00841b786b317ee10ec21883190c8a2d446044c0d848605f25f9c5e5096a2fca604cc09062e302e08f812307f9302618183f708de2eee0048bba97ef174c21d843106320c246048bf70a42192c2388beb068a18a25fbcc090996130c18c83070ba62c4c60185d3063230242618bf7162530262e983a70d662faa1e6c4750b620f32601c22b053e179a5fbc1d117df16742a74beb88e20fda5edc23717b52f5e56a81d10a9e154c1c585b893ef0abc210494d823e27f214fc2ab053e07ea18cc5d317de130c56a8c03129a2fac1f48b1313ee0c4c18c49f78a4a147456a8bf71346179c4fb8a4717ae090434c805514d525360088b93129a048c0054beb8ba62fbc2618ad508622c4c5f5812313ee2eea5f5cc0317de130c56a85d306820fa45898c0917d60c6408f81151816143c4704c0b806a02f43ab4c0995aa2fdc4fb8bb898072fbc26185d31806104c313854c980f1ffc4b587d8980b179c489823b00b9300e5f784c315aa174c2f38b9316260fe408f808313ee00a25c9c00f071a2e4a600c09f10052ffe21b804a97fb0414083825897d701945f54bfb82a6017a5fcc3cb00152fde53e8bf493ef073c00484b513ed2fd608f811b00ba09040434bf3810e01725f8c5f5093a2a925f7c5d3074e1acc5f781230826)))) (q (q (ReplayFast.packedGroup 6 0x914152805f14451b5636a847113bf2ae420c82b5048a2b5a079c4cb09862fec0558663017a324463e851f01e61b5612181d913be054a079cb1708320ad415b824503ae017407986d4962f2a9c53f8b170db20a243644c9189862fec0558663017a299c1cd841913063244649c245047a287c36c4c9194ce106415d81d11362012a533ca67083d31f62618bfb13e2198c05580bd113e11c455c841918fa260e1218982983704840434c0d88ee091407186a117a12fee4f880ab0cc602f435e841b083a2cac647839b0716074464886b3181a120c5fd82b304862b5e56b8c6b0db12fee0e880e10d7a22740fa8beb17f612d40094c0d9922198c0558b2b03a21074070841b071627c405e853318360acc48f8c0d0b9607ea60dc6bd113a07d460d84b5141e28240044c9181562cac0e886bd017a3244159824317bd3246055889d11fd063e0c7821898d700a4015827504da1b7a4f8c0ab017a27c448b8c6b0486076400480e1057531ae25680ab18d6263a647c0ab1656323616c861298fb306c635c2450bcd310e144869c987f29ac1388a88981f0f1c1e584ee960f12c40e9819d0011276e0e681528db72c1c3f546b185e61fa2331c0ab017a08dc33183a707d22c4c54d89db17b5198e1f68c3f0156303c05e86630ce20fb404a8a9f12061b5436d84030d61303e11b8c0e987f02f405583ed187e310c3388c3098870fb4331c09b046e0cfc3314c3f813608dc1a186639536198c0254c278052232400941d383a6002260cc59d16f52ae62a682110b71299e1548552815702f40558c19188631ac21d860d0c2618f431f8c3f13861acc010852f0a2e309c53389b7936e027c55c4c3f98d610ec3098c3f066931ae0558c4318d614a460b867118f9004e02f806100ba004a635cc1918d62e7c0554c8b84ee1fba641c0190ff131ae0558c430862197c63585171905321e0d0826698d702ac32f8c43086231ac2948c8298d7197c621843118d6320e3388c2a98d7306462180ab0a5e321c644833f0cbe10c405e8c6918ce004c6358c83190131ae63586810bca30743824c898f8e0a043ee4c878cbe02546218431067e30646348c671226017c0094c438156130c2928c430876184c1a185e7066a0fb403f898f047e321655089b6988702ac28e8c19188610c45cf4c438156148c286851d0986306444f835b18862e7a641c055136d1dce108889f0ee531fe3e38c4984ee1fc260cc0ab1832143428b8c7e9833312460c8c7e99032ae43e54c7f8ce2008463ec3a7185d31b63df82810fa9314e11a8bbf0bce05243854c49815602f42918c4883b70bb43f440ab83b610ec05584c318a6143c61b80ab18a6130c6364c7b8db6100436a4c6d8a1e288462bca770bcd314e62981db084602ac2658c6d0a3e14841f48c570ffe1f0c4248847157a09dc1468a58957b2af44744c57886210f462b4c758ebe180a636cc5303b631b441d88491082163442387ff084631d263cc05907ed31de3ff8c7591d224ac3334c6d83b602ac2658341087a0fa42188c5798ae31b2638c58d0ccd31b63ab85d3015228cc1b080be98af29dc12b4c53817a02ac1a08c4885cb180c16082e50f9531265f589d507920d6a2bec2c105921f2a0edc0ab098615f428781db186f1f0c5f3876683b715f4055850f03b6184c1a1833514412f9e2da85e68afb02ac62481db0c1a184c61b84c30afa148444f835b17cd15f63068613186e132c26185390b8e153c0f5857d020628ea61bc3670a3e2f9e5d68648979b0bc43f94ab787f229261e3835a93eb31cc4244955810200a214fca491005076e4aa80ab0986076c290851f09960a7a4aac0ab0986076c285851f113e0d6c636811907f50a7e44f8c370a9e300c14f841d07da2adc2e4c007092f2f6436a429f97ce15f40e5829e879b119420e8c250222171c2e4849683b702ac26184cb03b625541e6850f13e2314c5e648ab94422f2a1e6cc4912aa076c05584cb09860f3429c8343113e31bc1ad89f51156315c04183fa98af091c62b8151029a300c10581fb14be012c61cc09707d927d64fa800707da08440498ab70096152410581fa93eb3014638489f8716227a1e6c3cd071627d21e6cc490156255429383cd03b6132c2618c3918a722ac1294c05964a2fea1e6cc490c860f324aacc05189202ac261850f12aa31aa602cc05189202ac05e834307da30ac1c5805918a6299c20e4c5b850a1f72629cc53175530161a080aa975b117c5d641db98b602ac26182e303b627c42f388ab847208ec6028c7083b70b8c62d8c490156132c26181db047208ec602806118e1076e1718ba718de22ac0ed4c7384f61fc20edca31072a076a638c05f18ad2eb620e8bad07f931be0328c5318db11cc20e43cd88be0f32635c6990bcd31a6633846518a61072523c36718851a66523823f04821a6402a86c898cf0e2c230841a83b72fec59281eb03b52fee2a7897717f616e262dc0ab05c625541718235189202ac26584c318ce14e45df8c2b020602541c582e703d6316c5114c6785c608d41b38c2c989311c46244c65852e042c0684c4990de312430980bd083a128c07c8a071706318252fc03303750a7614e8a5f0531318e06a804a986b17d461a4c49989211dc20e80bd015604642518065068231861ad88c898933124231841d1756197a62fc00701b2) (q (ReplayFast.packedGroup 6 0xa4c420858d06ce199c3ff41fd830e129c13f829306ce1ffc02a89a30fb1062616089d0830f09fc41d8293108216341b387ff108e2e5c26084f10fda0be443686f50de61b0c37286950312061c0fe8175094e134c2ab8ab283fb1ffc42388410f161c7c3ec8c070ac2129c3b58b8b13be0e5c2ab80ef038a153c2a9866907161a242dc81fd038d061e13f87ed10760a4c420858d09e20d9c3ff886d0dea1b0c34887c3030e097c45f84de821f05d4253810f09a51a66050802884ff09fc34c8a89894e268a13fc69909822a24293885504fd2a2634c8293098214e40ba84a7138a134c4f8835e8d330d9c14984a71512149c50f8b7b0d32027a5bdc5270f6a0a243e54b0788be281a544ca8905262bb626084a70bce08fc120898f156a1cc41af4ad781f61082544c4c115112ab61bf83f0940f0fdc51983f900b21d5c20d8421086e281a544ca6b08020fac218887c94d71f3413a87e08d33117c1fb85e7069a1a62149c4c1052615a425384d302ee0d9c0b78ae914cf0e1402589f1813629aa149c3670a420a4c3ff89f1013d297625384d30bce1bc40a3824110ea1b624f8c7d90f8627c433982870f5527c63e182730fd90a4e1b3851f0a420a4a4efc2c304620a5a203c7c505121f6a149ca1f080e027c33982930f620a2c3cb429385120a4c3cc44078fe6124433984070f3913262188a9e8983131c3554367842a1304264857306be277c4d0836693bf036c11b8a9b17fa1b6e4f682b886cf08544ef8366884f1f7413887f086cf155c2e9883b1082212442387d90b1a21242f88367084e21a2358c7db04ea1fba30fc6b115da17c441e87ef0b1a187a358c61d0c321b6c2c686b093bf15a410a436786ce212243ccb13083909f61848305060e001c18383091512296c13e8a5c8edf11d456645c9894e14842e3876e892f0c0c1808008883309145564215802617242538215092e27c443c8ab9070a10641c686d9048a290c4ef8a9b0569290e56a812314c1085625382431206076410a83850716153c0b6804b0b72036c56a898293e32ad44f886d8892f262c25385c9148621e455c8413071a277c56a812317a200245338527092d277e43c8ab9071a1064209838513062b5c4ef4a438b92129c0098ab513e2290c5ef81691342287a4f8c24501c61ab435e842117ae2b541c2838b009627c40034ab5871a0cb42a683c91571085648181d902a60e2c2a782150b7129ae58983f0934b0d341964717983a0fba356c0e30d5a1af22e4c4a70d3e22744d285c908e629822e4c9a5094e147c29080130e2e134c0b78473094e1a7c44e800b0b911c5e253869f113a1c5c43a85530832299c091898319260aea533c009000e310c53549f1823e27c2530c00714b526962538013134a134c0bb8a2396262caa4f8c105010d2696253851f0a42004c38b889d10ea0d6c1fb469f8b421a7a4b9cad50dc110ce2198bfe91c3002c4fe88e0913b0e2c2cf854c90a310c41f540bd8b3219b2055c00b01c21082009c013074e02ac35980bd07ed02ae261833d182602aa36fc2f1053d1b7663b884889072f6c11b81e909051b262ce885e8d57004c05e83a717da004c58980bd09860d0419e80ab18f22fda192c7c10fae0a1c3d440bd817a0c94009841304221aaa05ec013017a02ac4d28511082a1ab615d81d116251aae237847300151a765188c208027004c192832301e5198e17687f889072a6c159436785e61fb216dc19504310aa613d8850854b0ef41e585da81e729fc44f82110015004e07980ab017a120c15286bd083610745958c8f113a038415481f5002618bc2a285e680270e6c60b838b0156004c25a8b071809004e1cd8c170716017c310854f0986004a152c483015602f44d282a505b60b64025839b06672a9c4c742a5817a02ac4d28333090611c405e80ab134a0d9c1528aa714ce004e2568012854b0d9c05e80ab134a03cc1e186d50ce2145c15285e686cf02f405589a501e6130c286889f054a23fa199c48301e602ac28e85290ce2107c15485510b8e0ccc1b34483815602f44ec861309062f82310c5b917ba1434338448388e2120a30ac2b10aa5120e24180bd0156276407986150c422a9c20f8013095a25cc2a94621883219c415a8517048a004a30ac483017a02ac4ec80f3098614343b98419056a1446122898e890702f405589d90c260d9e079851d015614a43388aa70d5614ac34e85110d5a0cbc33186c902ba298435b88cb0dba018402f802900560c642298a7f182e012402380bd156a17941378c3e81e727c40558663017a2fec07989a5090614c41b386150dbe299c1cd8b23134a2b5c6068c268c2b27c407984830a620d9c05e80ab17f6269430a86d50c262a9c613461593e203cc241853106ce02f40558bfb134a227c5118aa7157215343108615184d288e4f880f3090614c41b380bd01562fec4d284190c260ad41228c26890702f40558bfb134a198c24149a5920610644c146df8bca1b5455386d90d9200ac014826f04ea1b7a36ac5e508322692241c6d509060e6c5538a22956b30645bd8b4f0b162ad24ecc24313b12c5e071898e8dab27c4079853706ce307c1f640f397f627c433180ab017a130c265889f01e6148436a8a67073611c456bca670832260c44f82a5057607440eb804b0206288c60d8bd094471b6463586c8854b) (ReplayFast.packedGroup 6 0xb1416386690caa1a2400187d907e207f404d8c2b129e0e1402589e90db2073c25a823915950f360fe83cd0b3e16845d18a5a800719ec1188b8b13be178c03c80d107ce014c00181c6879b0fc40fe809b185627a44a783850716136436c84b514850be611f842c81ef1ae4372856301ed07763ff81d388462af20c7c4f103aa20ec0878833093a077437a86c311860a4c22b818f172a1b6422c82f8831f1c8408781d5108e17c40ee86f30dca13c441d8833093a1bd436188c30526115c1e6818f0b3e1684530812316d5063e390810f03aa211c2f881dd0de61b94278883b1066127437a86c311860a4c22b83cd040a14b440781d30db2038c35e8a93154e239c5ec838507b6088c0c78bc10fb2155c43443cd88462c4c301856f044a0af44fa41dd83aa211c2f880bd0e4214b408786190c3a162c17582f901c6091416681dc85f3283c5ad86d90ade27a41c68b13063908160ea80bd1076043c419849d079a1ffc4e086f511860be20eac10f0e4214b40ea88090db6297a0eac7210a5a075421584910dea1bcc46186e5080217144158825093a0a4c17e820512d5171608786da8923171421580bd0e4214b44e084908b8b10ac5cb80bd0b8a1c8236dc431186219c442845c58a5a2c1c493442b83aa0f34215840109030a143e84459930617140708a0683a712d40ec88a7048628142a7838b008a155c51184bd08e605543c681d288af0e344a780db087a107a215c7210a5a043c22c81dd962607721e6c10f0e4214b421881dd87d61aac338831d13d1063e22c818e83ab02f4390852d102207540ee852d0be2202c24e82fd0dea2f3430e42fd91860a4c2b241d58e4214b40ea81dc85f30a4c42841dd850a1f320eac4591626063c2b68964831f2c4c3488ad300960abc4f886db0d5503de16282fc817b03dc42385f108a61c844b387d910e61ffc11880bd162621e4558841b018e0e141c5804b01aa036453086d90b42088c0ea818f140e0bac2ab8b62817b1ffc3ec810f106620ec24e87210a5a114c27881dd008a15bc1e68013105202f437486c3129e1204371869310520b0c2f8880f08061d5c52c82f9127e24c44ef858b018e071451f854f0db217940488788817b115c3ec87ff046217c43c587550e3e114c60384230856107417e80bd018e248437948738fb2114c511856f10e62ec24b3c4530e4214b4087896716262ac420d831914cd259e390845312ce14b42b783cd00262eda4b3ca2308b315bc4b340bd8be2115c22c82c705fa198405e861a93eb074420c8b6f0db11ab64fa84208acb21445db42c58aca0b144f240f78d5a27a42b78453021e1c842968b1310f2106c07b867107e11ab6356801308a629ae589887908360e145564a07896a227400485a11805253e259838d065a253c50146ad88a61ab41e687210a5a2f7443e496b8fee25ac3e8487d940e29ac200887c97bb0f34009852d176f21543ab43cd809210c44688ab1079a2ef25b7c165039e07ea5a8c4b3071a07b258cc08f04ad1ab622986ad158f15bc5114a5f8802208a481c385120527de1c2810500951ab6390852d13ee114c511896703a21ab425a824316de3152356c453144608940e8804917a231ec07182450d5a106421081f5071619141ed85db16a22c645638303012206ac52f49f788a62f4421888d118ce1af459580e112ce27dc5db4bd7803a0fb2563c2450d5a2b1c0034bd189660e3444e869f01552b4e11b8ad300952b2e51f8c550b162b2a5b7c1910ba527de25a869f0011259e169822503a205c40fd472193ee15ac390884713ee155c3e1810f106620ec2b789e9117e1f645b789668db708dc54d86da96f7004c0c64b6f8cb221a24fbc72116f62f2a439c23d13ee2e345ad859f0b422984070887296b7283c36c84b316b527de181830114c20e2c2cf89f70aa10dae1fc80b116de0daa5cac0e3048a1ab447382bb08e6075c0034a0f896a090c5074b8d848a1ab25bdc72100261f0c42a8b27851a1eaa576c91317bd27d648180e30db12696259838d1349274621d856b12cb004c1f547218e4215bc4f48a21117f2c4c436c09b07d91c863b980130e411dce00988508e430a3c3dd8405144221543cb44d9883a2ac40fe83f1184a2e321d7c3af09b11bf619a861285fb0b1c17e4691953608dc2b0c2b50566036c2b045c989661bf21b5c3f707f20d3c1a680af18062f7a0c2c36b07ed01ce0c2859900e515860e8804a8943220c5954367870a0eb2149c4f1065e2594355417b83d205ea07ac0f5026109fe057834d0059097e5938ba71289085614782910f2d07f604a83f0830f097c149410f821e13040c381fd094e15c4269827f06ce1f0c2b8821504be2e5213fc4c1021e15c425384d3030e07f413f836782d205cc574888314e218343248385009603e444188e484ff13040878571094e134c0c381fd04fd0a4e0bb888314e109fe2b882151442097e0fa8571094e05bc19a838515d1085630984a1086a19220fec10f0ae208520c3c10f098215ec10a8187094e134c0bb816f11062ba453883850669061e08784c10af6129c26985c90c1a12840fa8882821f0a4c57689f50982061c0fe825f046a043a12fc18704fe1f6425383670ffe211c14984c104be1bcc372876b180e155c2118ab50ee6227c1c28c6f14c22b54340872d0e422fe212fc27f1076))) (q (ReplayFast.packedGroup 6 0x189e1c581ec8ba70d7c07b45d182e62712216c5d10c590dbe1b7842d0005174610b836707f20d1457c89fc8b9721fc0f582e68b8b045408f80c28b5317fc30182c11479159620e853382320fe2250ca1107f111961c2889086df02342988465022310c4468879502220dba232c64b011b000c238808d08ca000c28f859d0ad22a5c24884a089b30c245c6805c8943225c4704491894e2272232c00308e2000c383808d0982000c230c59d0ad203da220c5f513bd10fe20e83f102362eaa162c43f083903de2538ad50a9e0514269408d81ee0234001844113660b142e689b8858b075c2d483070d3e0b142a8444180061c1c046800301ee0c1c1848a6108821dba16fc38b05be2b5c437445787161362220c003011a03dc183830914c217341c58bd10d5903de046800301ee115c22088ed1365115e046800301ee18cc22b89b30c4e083c58a84131245115e00184418c66235216fc9e9113903de0018441000611c404680f70b9a0b7a1e6c30b14c10b7e360801300061674046883b1066127427889d506ce281c22b87d905be0f344a78b130db2265411d809516d2117e0b8870a88af0a0c3d58a33175d03de3ff88470dca23a421180f6888311c40b083f90ede1c1c2d4894c885b2fac2388a0107f10d9e238836a84030c1c507805e811b000c2ce8201000616740b0800308e20d9c216808d000618ec43e443f97560fc2216c08d0a5a28821b5c11f07f10d9e00183670a5a11c42ce8a23152e07442a8898107160c244704367811a2882079c4b3071a03ca162c6d50e0d0236162808d13d10b1600982c50a5a159216fc04513e10b16001853700262154096847106d508062e6816188e218a2087c0a3005103d65ef80a307f1000e0018457105a21240b082df10e2110461c8b9c800b30ac1f84003800a043c001853102c220cc07a8741000a043c16282010fa50b7e5bd816084030a1441940f589220b7c046c045117d0016046883b000610b40b0810f0a6606b410080f50fb22104324800510e2110418fc8810c210806046883b000621042168161021e14cc0d682010af21f6422f84a1000b1ffc15f80048403058421a808d1076000c420842d021e14cc0d6853100260d9c30982bd16460012046c42d011a061614282910f3103d608780030a6205842e2808d16fe004c4d2836708be31a420e80f5030a124a0c5ca6f0fa104fe0e88418825f038c030408d885a058408780030a6606b429885d11076210404682bd025e19240028881087d00162c6849d0fb21d5438f87ff0bf20bc411886670dea1bcc36185e30d2a2434373831f17860a5c03c813f040200143418271031510fe591843f0c1904be017846110e204bc08180c488c310d42c6801306ce2c8c3ff86670dea1b0c339408d800617440b0808d0c92118443884410c2111863078160811b000c420883b0b1a043c2988533005e058427884350ba6155c4388579011a1ffc33386f50dee230c36186d10b95023609780db165604242308465011a29840eb82b90486107c1c6805e8ba7058421a86128ba305842e285d30ba226c443845d18006174432485c50c1a0582355c1f503e206ea2e8c1610ee6174443846738dce0d1c5d64643870a2c8a2e9c5c502c2000c2e986490c21174e21686730ba5174604b865e8b9716f41e784f1093a163414987628b8b10ec0b0421f8af201a410f8afd0aa60f142dc43d981b627b456942df886a21c40098613086a0b7c19a860906cf0f641b3442d82c2043c0018531085a19242e2437587ba0dd22e2cae305bd13660f68a2282c30584001810f1752316c0b08457105a000c0878ba9058a2e72264caff16250b1654f809910aa0b1458944598032209a1b7c49306de214222bc003021e14c4216ca4710a10586001810f175214c42998161085a0a4413d82850f4a1f4c22b87e6885b10b4412827b080a0a143f487a708ae1f52216c42d08b210b4415827b080a1fbc22b87ac885b0064413842d0032101413d87a90fd6115e04c802f14a110ae25a815282c3000c321810f175214c40b0842b08ae124614287d288af115c22cc2850fb5115e00c842d850a1f5a0b0c4310992197c1f5809b06de0582215c2850fa90f9e4218c7110010e6607e80ff04a90b1e4eb8a7681ef17344b2400380062124163852d102603dc1a4c40110590bf62ed83990aa103de22f80f6858f000c5cc8848858b2bfc35541fd8ada240a07bc0031092316c0fe843b01ed07f6001884910960b1437481fd057a0b1c3af82e318ea1804211855700260fc404c82910f5d0b1e4248a2305a6316a102c24313b507f616286e90006212c4248205058e200c559855718b6106c1c2841d1562004c26c85cb0a920fc40fe837f17421b5a163c003058a1ba410286bd15621b5c0ec824313b20ae408d80db13d2281a102c84b084623a41028802858b043c0018837107e12744248b990a5a0bf462d4205958e2f441628a07040a1b5c1c5891c858b038443c81d108320ae412186d6840b281c5a786d703ae10620eec2430571075610385da8393083c15a418f83920aca07bc56b00261bf416f85d106cd02f616c81d117ee179415c400393a207540c787ff040a20a427887210a5a203c05e88470be220ec0878833093a0d243c587550e3e10240ee89c10dea1bcc46186c30dca1a5407b82930ac6) (q (ReplayFast.packedGroup 6 0x2c4c5414a47801e0044123875a948702441f744c9953e02642648855002617ba262c6710aa219c4262855490c716bc4314a418b5e15521c3c421083603ec1c34a37947220aa1ccc399026528c60bd82b8945b0f1c1e584e6942312242f54a05908a1f1c4e5883693f707442b7854e93eb011c4fd49f1871616b445341cd839a0ae24f6c6470bd52796276878d068a13a24f1c5790c2513b6276897709cd0d462d68350926f13a41e484ec8f4b1e943d6482f89fe254220cc1c90832090c02f40ff926e202407f882e93bf0af4495c5f10c3a24ac4f249db894e07441af8552929325243c682688f4b1e9c3d480190f49249e3f889270fd1275e4eb80e1171a260c02e49d780c6019405549d180ca080238ac7d50fba1f6c56287d28cdf1c543a4877f0cdd27160548577145d26de3f282770f7526ce54484c08393072415c49b18fb609c43f749a7931e028c1fd499d848629ea1bcc37906ee0e841ee483991721e34475442d885a20e43df8509101526062378473177525d611e8301133925ce13882770f610eb630983ad164525ae0fa81808c3f17f42f889750c3d24be0fc82e8910702a4497478583ea25ca2bbc78d04d500ae014802b04d5136618282f883fb08dc25a81d909b22de42cf800901c20ae40fe8a9a89b316840eb8b7886eb038c0048b9b09b104fe11b82d706ea04fc594802b00be0174014878486eb220c48c857706e9259e0228177115125962698013099d253e28e891a92970c243164949847a09aa10dc21b0b7d080618484d881c7080412280e30d411366070898300c611dc26c80ab871a02aa100c5b303ae0804259893f871a1552498c23d04d1249e62087ee924317d42fc884a9237129c543410981b204222eec5dd1236175a48ec4a70ad22b521d2c3a507b915762ae815f097903ae00680ea817b15e405e490789662fca381c0270e051e465208a2c87b316ac0b084ad13c6241c314847b0f1a13bc3c8820f0aaa2b541cf8ade835f01b40d7437587b2012a00dc01b06e906262fa818881d72c74075476f89e61dba310c3c50c4123f62588b8889d727f427548f593c22dca43dc54310f51e0e23c878285bf11d416f407389f201ca241c049090523b62388af691ab10f461c42018b66080244ec23118691dce5c98ab088db17d45c540a588da0292381c1f916591b7e25a8a048daf0a5436f45878956161a35ec46916e1140611c8b3889230c8c51b402783f2009a22cc569092101de03b829c87630ec4172427f87f209fc1fb443587f2129c2b485e7099e020c0a38bde885b10b428084fd0f8110b640684ff0f6d069e0ba8944822308440884131822604c20c3c82b1046209422c882c822305142a940ff8a021ef2042c085022203fc318842d134d03fe0428703010a04440d381870c7e10d44a4860d03f20b8407f8494830f021436b8187034e26da340c7b504ee1f7a0c3c3f9015e061c1fb832714fa00b20d3c773034d044604287030d7a0214088868106de14bc6424111810a1af42b2836f0a5e04445c8468186de0fe405780b107ee0d3c1a689fd17be0c2c340489190861634425487d80ca3142439c3ab0b111e7e589817713891e26255879e8e9708e43a585e7029e1aaa3b9c6d701090dd6016806106e9069e2b281a68d7b021435e87038a460dba35ec0850d7a1b5e297836e8d7b159429a83f907ee0b1c1a685e7096a151660e870a834f14d41fb834d069e0b1c1fc8b830982244c2f381870dae069c60e85450a960c4410c822d03de07c412c469f95f617fa313c80319061ff22b2c0850a520dbe1b783f88983244c11a8c530bce1c142598c1c879b003c059436f87ee01640c343678876252a0c3c41b15ea1082042c36f0982021425383670ae2134c0c383cd0f8609dc52e87ec879b129c2b884d30ba205a44418ae9070a10da1b3c003010a0f342d885b314c202141b7808d00060d9c316864b17d623f40588119126610842938058879b0214423836f094e1ffc04680030aca2ac4437841d08360f3406383850fda08cc2ab869e8acb0dbc042808d094e000c31486bd0c9610cc2ba8627189a2982272cab1189610721b7c36f010a139400185b30b62298421d85648d3f30943418a6089cb1a7c272467388ca1c6a272c0851066023442088470ab21ffc001867310de107406383cd0fda08ce11985f505822acc1768702879b26bc27283cd0c5d19ce042808d09e2108c5f8832f10a219ca3b7c21b0b2223d22c3c58702da134a3b1c7eb04ee1f023a0c175177d1c8621d82c4861f019418746d9861618ba35ec36713a90e1e032800f070e0394210443794e210740fa80f90095021635e84370db2107420d85450a7e179c30980850aca28c236bc3f90dae1c1e05689fc8db310ec21b46d7934a2f7a35ec69f086d1ab60b889448d3f10ec20e8bcf1562106c06a838510e230922e9c431087d10de00184370b661a7c1b784a7011a1af429c86d70d5910de001869f06de129c35e84c10c5e174c21b8a211562179c20e8085122608d461146d78b620e2c313843308351b562198add08351af6001869f06de13042e8852708662ac4633835b17d51a7e1b7869f0ce6000c2d985b10d5b130425389a507f2179c4fe8119015a00a421081470a7e134a34fc36f0982023429c85d114d51a0e6018c5f00bd19ce001808d135d) (ReplayFast.packedGroup 6 0x48445183f686d32bc405983ed001e0d9e226802086cb14ac31e85ea80f70fbc5b0807b001e0fe452483fa8633183c308857908950b6e3088579089109f63128b5e848b0db401a42238c1e183416c844884430d2c04c860b066a0cfc1f942018dde199a0ffc5e50659023e047898e83df0d3c23c83f68007001c00141bf82ce06440df41af813629a404d8045102606bc3d783ed15de100c41641e3820e0fb20d7c9e7006a031604d8b110189059646b8a0107ed04d60a685e5126e13a42d7853f14fe0022014c3f707f611e423d8083005227f42d9873c825f16c42d5835a824f129c1af84d302ee05bc574839d0095042631a83ea81cb09e43d540e38ade1c9c2eb40df8a1e078a06ac1af133d02ee317897f0c5902b60cc864c8157198c3f3408d8fee0bb43f24085915205cc02540618b661b6202ec4ad0a32218a00dcb5d1441001e0468b130036167421e89e9147e2d44238800700ba02b41fc4007848a02ac00d806108e20214046859d162610f44f480bb147e2d440038bde81770f5c1c58434811b21bc04284710036167406a89f915620592042c471048a02ac00d80610b3a018c042843d162627a45a88221140e17641fb83f906ca1c5a042c471083a038c0318bbc80c3144c046405f84460b6a00dc01b08c6234402f807d0cbd017e00d84630862106c1c282450156049c1b388d1156221bc03083ed026a017c5308bab0d220c1462740618036118c46880ab024e0d9c218886f1562017c030832f04fa01745d184a30036118c1b3843110de08040558245024e0f6c53e883080c3214400d405f80c616cc18c805f096a07ba00dc0ab00360d0419f808508e2039411d8095021202ec09781ff00c2037c61d4061800e27e42d88061162507fe055801b067e0214072847102120e1a097c12f0b110426006843b09ca0422072c0ab0036021419b80e5026b244c02e40e580360214238813501560cdc072816593fa00245f2413581560cdc19f813501ca0d0403180e30b66017c60182390b1207e40fb869d04b20fa420e413588761bf419a8871131e026c11c8254825f07e40fb89688213025421d86fd066a0f9409a810910e102162388085015609140978acf07f202b41b780068177038c05d412f88e2021421d841d00fa28ea042c471010a03960978374810b0914055801b068211c40ff833f066e0cbc07284370402017404284b514fa11641ed83f70bce0da40a68165143d0f6e4208833108e15641ed416582ca06fa22ccc6310f110de07284710156006c19b824517be0dbc00440e588e210ec20e853308e210ec20e801b01560cfc072804511aa2942072c04b086e03920ffc0ab067e0cdc1a08a6b094612b42d5886f1746279435981fe87b721043ec87ff1066211c41d8c471309006e00d885b07b510fe0138b0c87b7006c23880ab134a2bb21dbc96f121d006e23883eb076e02ac00d8acf0e0e0fe205dc12f0402001a00dcb6108e20fac1db8a6b0872006c1ba83dd01750dd6032838b1499006e055812f06ea080400d43b788760e1e122836f8b6626ba05dc08501560fbc1bd80bb07f10c6603180e301c90b165d888310fb107be02380450e3616241c68c5880ff01fc4c7401b8016006a0b0c9c30c2502ae0f7847102c210c455888d101560b1404283190daa037c2ba816d00b90c6623882c50f2a0582162c47102c210c443788d101c6038413ec9fd11ad07be36d816188e202ac12281610b3a023413e831903de0b14253856908b2246c4b389eb099e153c36488790d0605120f7c06501aa10f4589843913d228fc1ed85d903ce07c40f7887512d20172162c31902c209f40558245011a167423882c5087a2c4c4f4836f00c328fc033838b070e01842a883b7012a0514614431982c209f40558245011a1674238831913aa1dcc21f835b06de047c464443f8b3a21bc1c5843d162623b44f483bb08690dbe238859d13aa02ac1b788e081ab2ac420d841d070a03544f48c248633129c2b484591276133c2a785d9028a088c37842c595620c64162436f8ee6082418c843f087a10e44f4871c84fb02ac122808d08e21674511812f009215bc1ed85d9044a09f4317412f8b620e2c453812e82c311c4055836f02c202ac2e985b1040227f40058c608ba709142388a23135e10de21d857919190586055847101c602142d98063048a0584325843b0e422ac418c8343086e292a275c26f0306243a21ac55103ce17620b6c4ab02da133a16fc30b16b902ae23884a301561dcc2e982df0a1610d216fc5d3095a0b7c23884a301561dcc2d5831914de10f44f48ad506d613aa537c43f0945174e05584710ba629bc2188a6a94df128c256886f083a10fc08d863513c9174e23884a301561dcc18c85d3094610fc535c5ab0c52091421d864a8a07210c281883493a3210c4a887c48c6b131c00943678c6a0d9a38ec3db0bb111d60cb864c848b274423883f907ee0d641ab84ad0b56222c2518a77062609843c68adb190902ae44585ab095a26740718245025e1c7423a80aa83d308dc5ed82d303d20ae252ec23f17011e5e3e8879908061f3223bc2810f2d11d623a84770015274652e847107f22744071899d025e27f222bc8c311e504be23a85b10716115c21084b3025d299e09980fd161d297e54e87c894bb11c404285ee94b7129c5704a5190f2))))) (q (q (q (ReplayFast.packedGroup 6 0xd6412288450ec61ce43eb88af046a02a43c081150daa066c38242458db21ff402a87d70c2e17f41ac85ef0b421d8c05482350f0209a44968705033626fc41c83fd048a171236cc84311ee1f0448287d70bda1b64318863f0a0a24ae13b87ea920b23dc39cc2810f810306054823d10ba030412285ee814300340508704863308f439c85e682670c6416c888108961832060c269018603042e2809702651de621d8a3b012e2c6a1acc3590a2e22d428480a381462cf21acc3590bda27bc01a872d953e0e64247897886b309043f582710fad0906519885d06b21cb409182410bca2712396c72d1209090642e83591466048c4e28345047e09043bc490596b20fd44e342f385e60b2449545098a12241222dc5e50472116a3a7c3570e9d25fe08181f504a20b820d4c21303511e963d287ae88ef25fc23b879892ff0a0c14687b092df01543ce496988f22b321e9c5f307a518862d885b30011049e2f7850d0ae218b43c888ff0c6218841f5807b0e62020409346218a1a129c19e810d0106263c11f81510166154c2a780630c41259e19e84cc90cf064c45d445b846a08ec5ac845a8c7b027c3da462d8c7a17b2043c087131d142628b835310ce0f2c316439391de0e4c4da800889a3129c268437986f20fda100c509040105e625581789277089c2ec46fb8a121bea288cb2314e1080610086fa883310640e481510a2124de0cc8515139a2cbc5a9897a922b279c53245a18bde17b429486468b3f167c2d080088a0b08d45178781122a04521d7c4f30b1e0ebc2de43b3896e16ec50287c7076614144cf413f80ca04fa1b9c3731021246e11b82b89233153c1e28552873f153c2aa839f071d23c61d383ee890b0c0424241e3812e078a476c06500ce0c52470c80d1022202400c880a91a30c241838008919316cc37e48c191ee2012456c8a907da193c10f4435886a20f236ec35513a507760ec81dc8b5f0cdc1b942198dba211a0cec009033a2c942d7821890b7008442d898e8c5b0fec31683f691532bbc5a048798136111c1f64375894a254c4ca837490df16bc53c47738012068c60744ed945a13b21bac3750ee5139e256839f15be139a3cac8371046115440b47898e5218023bccb5909de302c3c6477384722d641fd43a987520eac1f544e78a7e139a09bc137105916962d280088e97066428a873d895a2302393c51503451c86573862e8e3b0fbc38bc3a7020e114233ac6750dc51c1e0178a330152255c08b899a8dfb11ec23c8008800b2c4c002469f8a4e160a1e9c3d3084a1a7a36dc62b10910c3618680088c230a043dc42d787520faa040c98b010104fe033831681031bf436d813f0c2218c431f823705ae02544b483690626314c0bd83170572019c0408aaa827f1b6c007800d0c2218c409f46fd8db608dc16b88f100fa0952378c38f0aa11b6e36d891910da21c2373c3eb07da0ea41bf46db846e0b5c21d89a903a2112a308c2d70c2208dc456810504a91b6616b8a9086f3284c1bc469b8ab2277208ac5ef022a1e0405481b7048a0ff216dc455138108a60f982288447088c44082da80130024575457b8af61a6a36bc51f12351b5647b85ed0c4a01d234ec5ed0bde14ac3234683862611cc4eb46638fde09e43d6464d87de0e9c1f6401f803e01a40dd44d1846a1342316c3f5024213b21bac23504720f845ac83748733031404c83b4822b08d44ab8a2f022a0e62307c027020e12cc1d3832313fe012a2e9c33d07e2009c26945778ef2001c3c945338be61fc400387e28a1f26543c48989131e0cf4093864e88930fac1f6810d08922bc423983f689d303142648855153e0e9c22844e5808a1142271c4ad1311128e22a8abc88e3212c22a881e88c7282c425445981f628c214fc29f0dae30f2224c10d11460194578443794662954054885d047e0f1c1898576886b17dc42588910c310f96166898d05690f6e54d833f10a90f5e1f683ef074e00840078321143202cc1bac12107ed0da600e85ee86cb012c10fc093131d05861b78af0805b1ff43fc86e70ff500ae0e48316803b17b431f86310a4a14bc28c801d166e00ac0548a3310ba04341e38731031a0d8423e8957062606dc136402b8056112c1f583ed012e024402583a90672263c4ce8160805718c431f802d07f60fdc05180a7008a21c45bd804510e2283423e83c3017a00aa016c04900b21acc52183eb0c0e00b46198bf70652263a0e6c243039900b602486b307d6181c02c802b948e30cc4c7401d8a3217b4297863f0c620d9400e83eb00f60634225860b0c0e31142f2802b07f20fec27180590a9900ae00e83eb08961464297807b0bda182c62285e502e22514019874b0e6218c41b283e100c606ac10f81ba803b14642f6852f0a4a04341b4801d046a00ac225860b188900ae2f686310a4a14bc28c810d015e02c401683f7046a18fc1f6809b00560cd4622804a805708d41d4833900262464015847d05f2019c4df402d8d660c84451802d089a0ea403382f912320c5200ec52f0a3204342928369015e00741fb86b3008e11345eb401d8a4a14bc33883750a3204341b480b10bda18fc318836509c611f4033801d07da1134303885f00410e1e20187f2803b02bc019801d008e01140108aa3045200440bf81bb04c6179a1baca3b08762a02086c10d07f10da61b4836f80ca) (q (ReplayFast.packedGroup 6 0x19403186ff045a14d41ad8171002206ac0dd85b9045201a42a8422d86ae315a0cec1b7115e1acc190804908860e841f680950262119c23583f50dfe0d6c41c8519045a2624188819c826321e41fc8131092506de0db85ed0bde2a7c42a8099091e122422188f517d908fe11f8762836f23340db42238c7e088a0dbc5a9115e17bc31385190e2a17b41388927023202a442e8a33091a016423381b70dfe002413683450d1906d602a81b48c4f17bc2d48535048232122d7c4ad182516a64f380350bda12340548c84891b12341fc4583842e25322b9c559156506d63d881b50c2e1c5412084768a1312b44d04505895e02ba1dac34d0b5d04662358958818b0e9c55140a387f60fdc05380a309d9003e04c85ed018a19041da400d801e0464006400f92aa0464007445d92f6099a17bc45d05ee187226ac70906b1070e11a8a5d0bce12bc04a402d89aa070c0e0802c83871f2c01689ef0385135601689ef0d0112fe489809487bb145c28443a58a46160a1c3c51d116d0b96057810c82f30d041d283dd0b0613540248178805b0e1c01682e50a0a278425f450585ca00b443c84a70a1d0b961c382e489170d044a7438793ce00b209ac4a9012900b601681350c6e17b209ac48b005a04d43ce85ed0c721fdc47b8386891700b4245883082cb11a40b2448b88fe1ed43fd848b0ebe320425fc3591279122e3fd87b50ebe122a016c02d0c5a12fc1de85050d3a1ed2282c5730a0a168449e457385021f2a25fc02d00861a021dec6410bd90b963e581c385021ed2016c8030ff61fe424e87fd0c4e13cc40081c30fea10ec172836907d61304617832f15520e3425f86d90d6e0d1c459802c85cb0da434041c390061fec3138801119a1fdc20485730dea1b0c016834703860da442e86808387189c400893d06d20fdc1fd8681006202c423e83bd031b1d4c36c413586d2070c3fb818d0fea20043d4842505ca1ba409a42e5831a20043fe87fb1186279c3fc8a3d0e421f2c4c2832f10a904d617281350b5205d42ab84a705c3149426741c38ff6070c4668800838717f44928801115e215a0c6c7fb000e13240c688010d3a249442b418d91aa1de421d818d147630bc438897f05c2004c0f88a4b038600bc338485793ce189a3f9c5b511fd15ce50e84550ae51c8614087b511ee1fec25b8801147a1ff43d4886b0dd2230c4c2832f0dd61b4431384f30fe61c84418c8af0fed1c8623f89430b16100c3ce83eb0e62114402483ab073a09c42a687210fbe179423c847b13891ea64008739000e1ca23b1c781146606542c2475f835a135c14084c10f95122e47b868086f328944b1851706a60de424583f68e5b12bc2588c1c8dff1384557409d813a0eec23383f68c3f185c30f4029800e00a21d7c49d075d1bbe0038ab48db316d4616454594ee151217dc25d05f5006e00d8830847f08fc441455d89e615720c9c2390325121611e84848c4708d451740e78b56257204ac095131d035e06b898e81bb03744c740af815e263a048c091131d020e041898e80fb01f44c7400f801e039a006c00d01cd02ce00680b28bff07ac2a84575846a28bc05487810616188c1fc443588d2192a213c47108690f9e60888fe8127279c049412f88061e8207ec4030f35024e1af8093088e293c2b48571025e109c2638557094e10b44d080fd107a22441f386ef13a103f62b4835f084e024c11d8575048e17fc07e44378f9e01543fa40fd801a111c1f6843707ee2cd407e83bb092517fe21384a70ad2001409789a10ae2131c2fb823b0aae114c2be85730de61b943c445738c3227045e440938ad215c41af812f0125150e00e87a8898f04bc11d86d8884f15c409785570ad2001411d89e1085a17dc4d88427003a11da213c42712e61f243d987e90b1a1bfa224ca1507ed0dfe37e894b001104be4f0800506be15cc25385e70e62043419e8083131e00a40a88adf025e1552123c447115908ee47f82390476263c1af809b10b1064e0b78152826b1ca42ff40938c8e17ac2638730800b00142ba88bf06bd00160c984a7089215d42e2800517ce2c4c1af850d0bce04d4049824683271714003837f0a861fdc0c9809e8a870d7c46a80070b8a15a41bf819318021cb42028bca832715d458984490b8a15cc2b884a714da1d7c09a81690326054c2a18c2e8ebf15d42e2800516260d7c4c7809381260fb20f1c86303c511261af88d50b8a15d41af8b13000a30bc527805916ea112453e8c1e81b303644c7473992421d7c400472d92de1e62002c38d067a00121bfc72d0aea15cc1bf865e8e5b15d421988e48db324543ee45c586be036c2ba8b13083e0e342a18c1105722df4205435191ce00220f1c351001102865ab8b66803b02843eb801d04e21faa050c09907de02841ac85c50132078c11c8a9f0bde263c1d386d90c1e096a36cc17103721b56062804a83c70264429834b10ae05c44c7833903c6012a2e2c00d001e08ec5218b19153e05d41d3885a86b300d418cc72d0bd900762e285ed01420d640548a3310ba0c6439883c706b6007413e8361006a255a00ec5c50e6217b418c8a330bde02841b0864712ae007401a45c581420d641ed43fd81322efa1edc0a902190c6659f8a32848b19c43918a530a99028647b87c1014224aa08ac23707b60d2a050c11506b208f40508318822b) (ReplayFast.packedGroup 6 0x1a540b141df8dca06bc3b585570ab217d4161860308461a2c118881d076620ca0b1c16301de227405c813b0d521a1a0b1c0170dca1dac2ac85f50586180c1cb82cf05c21a5411886550cd20e4433d867f0d121a5c0b180b900f204ec63240f18dca17d416186030ed60e5c16782e10d2a1a2c118824b0516005407882948227077c22040a5850a029205cc5f5058608c414c889d0406077a052c0a505d606bc05282ed0fda1b942fa82c30c06108c1418a550f55029637280b9035e1dac42085591066129c2ab81e10d2a110423681c5018e153c2d885b300120a0c5d880a50f5502e637285f50586180c21181e10c7611a446b8495022602e41f6429b894e2fba149c4011009078600386e50bea0b0c30181af050a285a0d7c1af05361b943b58293115e1a542fa82c30c06108c0f083770ab2208c546881687230794332813c83c318dc092859d0c560bac22081c5098a0faa0d7c2930536078437282c30bfa20dc04e876b035e1564492884485270784003809d13de0a6c0f08007106e0e4435c883f093a0fac14985ee86ef209c546881a85370a6c37285f50586180c211864f0fe50a6e2f7852515410a5633486550d1219e4000408981121b942fa8a630c05078611886e50cae21a434a82f1050211b4077839703c2185c1708249052a0a6c20484630e0210bc23f863c85371b9432b88690aae1a541788441038a0a6c238837708da118c2fa8231049218441ea8c6c86ef12b41bb447185360a0423189ad0f79118e021829b8dca21a432b83970d2a0bc423680ef0462078417082c30bea1a2c2208a8b04960a0414180170276150c334886b05350b8634586e50bea0b0c11882850f1611c4434865708c6155c211878710d61dfc1f684a70112092c140815505c21d92238c7930aee22bc546877a88c70a143c585fd0c2e0a043b2852b116e1a7222bc68705390f5624e840d0d2d0f16364802087670fb4044824b02aa129c4b2413d897204f21c8c007087610c434e809c86c30cdc01f83ee8693010c04e431f82e208d412b83198eb6025217ac5150005045617a83191026212441684050f5e0c7c19b8c5b14ee2a7c08a8b04863f215462d43198692212217ac2f50c922b9217acc5b10910bbe1f683ef0c1e008214dc67f02c5071e18f860c835f17dc2318603109506a604883ee8337004425a83c483132c5c20f8643062101ce039859905ea257a0bbc019103d03260c387950192115423880191031032640d8455104d027604e80c902ee06240c9c4a70a4628a4249418982ee122c064417782ee32220b7c16f0d3505de06487090f8e1304624416f88ae1ba2098c09f0059022e04c808a81ab1cc41b040c9806a032418c8c888193204c04e8a35105901a61fb83fb024201a204ec09d077a211204ecc8902ee16ec06a8837094e03240c4816f0472134c280825302060d0c04c83e9115231fc0e781930336027435e813082ef035441b84a7191206240d788a902ee022c269833d0129062606a8837035e0d7a0abc09107d9054e19e83e681ab16ec06484b7003d032623f87c70f261c943ae835d0e1220fc26188370bda18fc320884b14ca21143ee80c9046e03542fb865f10f22144260833f066e012c348809503a206a425a816b02a503562f68641108a130c41b863f10961564384883f0f8e13e41ae847f0e4a055c32d86b90dd61b341d980d482af1c2441f84c30bda190431f8a650fba1d7439287930f8e11fc1ae88371096211406488f302aa08dc3e3828d04ae02643d740c9843a156427c849d005a1ce41608ab303121dbc37486eb0dc6163c46186d10d2623cc0ad84bb0b86055c1c883d50d4a1a9c342866d0ca2071c17780c90535130e38484c7074b129c1d243c58a9e154c1e2838e89330acc18183010011124e3238a44891f023c043448d812a0952062c3ed018a0fba205c4af096202521d0c07b07d61cc40aa8945174e114209ac13509860fba0e1c1c318a508b6448883c83fb08b40fe82eb11b62f8a1bdc2770fd10dde2cd854e86230c440e4841d083e0f0c004431181c2224a105ca7507c9022e03b817708160fbc12a833d14ed01de12b820b04b50006045800100ed05e61a0852306f60ddc1dd8178845b1a440fe83850ada10e420f80f3162d08a611a8254841717942e98a7682ff112c16e817e826b12ac09a417f889e112c24c817702fe09642f28a77036b0cf4269417f889605dc227849907d2134c2c3813480bb18a431583070df9007e0db80650bda007c2448443088e0fe41fb80ed0d1e0fba00fc065036e0fac1f6801f064200840238777183a043446e89f300ba0fac00f832107da06dc0328021008e1ddc60e810d0bda22bc64483eb064218fc2f784e1182606d4016401f836e01941f683eb0ce217b431f83f707f60674233846b008e01140048af10b120084551801102fe007c2f741a185021efa00fc033034206540dd801f041615420d0c86f0a69067601f8777183d019603285ec80d32bc41e6802107dd019643c81b7006601941fb83fb08ce11ac2448b3f00120fb457882350bde01a429a81a1190e1cb42c184ee80d306545a18209037605c40b3804b067202ba032c5ef036e00cc0ce8b3f07de0fac5778065023201a429a81ab89c208b2034c235188a1aac0ca819117710196428844315be2bbc457803315e6))) (q (ReplayFast.packedGroup 6 0xbfe2ff8ae685c317b4110c0b704410b7e2da826e859f0264225860b16110b0e03385a712750a7602484e485332a8c22683ec847308e45c04295846a0d2a145c607187221c20c7cc15031d0a2604c817500ed0a1e185830c84e70644355424b92fe134a123c12107c1090625a8552844f02a416f8b0a8437164410d41e183b210aa065c1e303c1006e3df80190f79003e00d800f0195081e00d83e28407006c24f41fd8036003c43241e58036003c43041e3801e006c33641e1801e19820efc7d305021ef20d8c37b0f7d06b633e87fe832715541e1839e82d3146c25681e280a301443d44163801a0fea0aec5f10a6502de53b8099016d008e233846b0011006e011801a8147146c0cc88b506a622ec447850480db146c1a980a2804717b4011874d00da09044f7873704ee1cba036c0230e9a12b41ee873f00da1d14201872a80db01b4011874d0c82057439782810bde1ccc28b806482bb008c4f7874c80db008c4cb874c804b18ac3148ad50df9008e00d80230bd9006e3aa801b004901ae2338a32803701ac036873f08021d14519811908ce006a036c06b146621741a6834f0b6a28bc091806c803702a4004806d0c46006a036c78d0f0201b2035c2910e55016e0588bb8804b09ec39b402380b61d64012873300461d54148828f0e562cdc397405b804617f401287330eaa0a44147827b0e561cbc39b823f0c4628cc3128644804b008c1428754804701ac3a4815d0eba008c012875100321d6414083690e5d0096011815d0c5a1904140869d0e5d008e0ae806b0e92008c012873302c61d44320874500b6243c27b84f90e7e23dc397405b8eba135c36286f700b61cec4e082db08a61d0c2b285ee80b708dc31687590be226742f384b302d21d0c22a805b0c3a1cdc17580af11d505a60fe8b17012a10e40f48b1282c705743ae806b0e92008c00c858d121a1d6436280810dee199c39d415d80d61d240118025000e18c445786370e861d643a2875109e60edc34d410990fe07642e540d3878e09f41ad406b81a6279c035873281a7279c3978023004a034c3ac862d0c6202043a8875d0e76163427f89710ccd034e4f3872f01a61d74084828d0e5504264f388af13c200d41cc40d393ce1cbc01180250be2034c3a286410ea2163427f84df0d8a1bdc30d828d04ee0bac39586230e6d034e06987430bde042431a879e81a717c422a85ef00460094278851d0ea216344be406d850a1cca035c2810e5d014639485fb103d013e0ec81d101ba034c1c1804a809b206c316881c80772b7c38d40398dfa2b6201bc05311ee2382007c06d0f16003c3b2806b00a2013c026803b006e00e40ae877b0bde0da447b84f10a4a14ac3c7869d0eea19bc3c386170ab215dc4a089cf13b905760b1806d0f160134027803900a200dc01d815d0e32003c3b288af0c7e19043c9878f0f0e279c00c866e82c701b42f6878a82bb01b43c5800f13de1d92085c0d7009503c60ca85851771035629384d080db003c3b2806d0ef60a4413d87610eda1004383877481a302644298171167501b60078765052209ec14287610eda08fc3b4400f8216003c3c7806d119a1dea036c06d0eea06b406a835901a103563b480d508fe06b4036803501de09cc3b640ef9466255c08b8a6681ab01b43ba80d188061d82036c00f0f1e01b44b6879280db01b4007878f0c5a185c06881930efd0346026804f0072014401b803b01de1c64007878f0c5a1e1c2c684ff0a0e1b2c46586cf0d861274486896103061db4078808100e21dc417585f90c3501b600788cd0f1d003e0078787009a013c01c8051006e00ec077871900da22bc3c980190efe27840db828d0ec101b606a8769001e1e1c026804f0072014401b803b01de1c642fe81ad00da1e4c00c80d080db03543b4800f0f0e0134027803900a200dc01d80ef0e3213fc0d6806c81a31dfc4f080d080db1dec30b85770bfa01ac03680d102ba170c36686e50d36058a0aec5570ab20e943bf40d581de003c139876d02d205740d6803507b628cc0db80d512ad05a6143876082bb003c3c3815d02c727843bf415d809a013c01c8051006e00ec077871909fe01ac036815d0ab223cc0d885c2801f06b41408769051a1d844278035001d04f60a1878082270cdc1f5410b851e1e2a068c775006a0342078c2810ed1038e2a785d701c6081c11340ef895a03bc3b4827713461db2077c273050e1db4120876081a31dec20184e90ec102e631f82fe816f0cdc1f740a5895a0d5c27783f7169a0fea04ec09507d90226218811480a7027447b805280f31334267834302d205cc123804a80a717bc0298349013a149400f4053813a005e1b4869c802b0c441c68c108003029400081af1092092462d40018dca1dac2fa82c30c060e5c00a81e5002e0004170869504620bc4220846d027603bc33486c700f21a5c206805280f307942b34053802a1b943b581e50bea0b0c301839705c2005c33486890caa19ec34a8231053a01e406880530216044a00ac2c30d1608c4044824a80030b8434a868b0dca17d416182310ed6180c167839701e210a405c824b002a195433486790d1202dc00040b981e21a5437282c30bea0b3c301876b072e0b8421480170cd21a2405c840d0cfe08c434b8281027903c60ef828903be03c4372876b0ab217d41618603059e) (q (ReplayFast.packedGroup 6 0x1c5c0e4417b874e114407d889482a70d0c19e8341000e024c25385e702f600a203cc1d913b227d40cd4055877a054c03c88af00a601540168249003e2b444ce8aa1047a046413f875b0012271436c848514ea0fb43698a1082a723dc492801f00f3054c2928093094e01e20a9c387115e014c0a98055133200b20a9c387115e014c02a802d031a054c428418d915e014c1c38055005a0b240c684230886111c577861f08a60fdc56f89da831b014c02a802d0c9e0f9a0c3c3270aa905062a78ac30bb504f60e6855910121bec3de40b3879a1afa039c8cd002500de0c881e08027004c01b83bd105500de009813d0f5a100c4278810802700dc4f78037027a00c41bc8013027a0c743d6404d87ee0fec09080b2806f00dc00982e3009a0d7429a801f13d9013601b87c505c6004c41a883d030e01341168073031a2722039c84b107a17dc0398843043a13cc11686c50d861bdc367842702820bdc4e585c103c6156c329418d85c6212c00988e1027a00dc3e28843043a2fa401881870bee20d441e84f3045a0d1c1fb84530c321bdc36885c1079e063201bc2e300260ddc1ae803686ef004c171801f0d390c76408801f0639061e00982e31096061c4708377074a191c44343a5874a2f1a1dbcb17090a0d421d2c13d1366198a1bbc2e31096004c0c388e111ee214419b865f097e2f1a0c3c01305c60d741bb801f030d0dde51c813d827a17bc29585ed05c6191c09e85ef0a5623dc0db413d827a2f1a100c1230f1904f65f48013026b08d404c83fd027a1c2a009c9ad1086278440882e3109604d441586470bd622f4292822d0f8a080437d88010d96232c21384a707ce001400986ee826b27840db85ef0a1a0ddc0b089b1088e04d428743778bde14344f081b711360dda1b7cc1d07f10b8e2f782e30a5e1f141b78c8a8287050c0d2436f85c6145c297852309820dba1cbc305141d0dbe171852f178d0b8e171859d06dd02ce05983cd0a890dbe1718637115e22844b4862b0dfa0a1c10485dd0a562fa2086c8af000e155c08685b10b66002437e836f07ee0fac03d8059155e0a74489898915d104362ab88af000e04341d28396873f22bc2c58007021a0a74439839f074b0e9c1ce807b07de153448984b301290e7e457858b000e0e5e39a8aa304890d6e003830703ae295c2a8839d08a10c76201882a85c72044171831d06b60dee1bd80c5096612d4048437b86f609141b7862086f722bc003873507d601241ce88730a9a08442d886fd09410d6e45789e707662fa218ec8af13de1f1401a839917890c0e1ce873108a10b8e4578a3685330e9c1cd841a84470dc41f9422181f200320e7cab304661ba420785e2839b25444a187b6802b10ec58d80db002a0c720bdcadf13560d6a0a4c091053206a2097c73113d10426227858081d71134225843b164603ac0e640c1889a112c21d81cf033501be017839880cb01943dc804d00de207c3188ae5072d02e625a810880df01943dc837b05021f3c02685fd115e02e41cc8099006a17bc05b83710696095c38583f302f60524458404d809a205403783bd103501be03780b984421e82037c5bb00de0304026881500a601941bd88170172207c00c843709aa2062037c0650f7204bc060806506f60e7c1718303044601c40fa806e873f0134466881486070304476804d102a01941bd82e3174e08d4111817b12fe07d4385806f002222e41c78583077a0dec2c48550844701943dc8bbf051a02643d040c180ca1ee41cb837b009a205440b80c1103e014c2f68641103600642718818818301341118814809b11fc03280c1005a013404f422180ca0a343dc40c1818201943dc812f84ee1f8a060c04d08fe030411e875b0db229f41a7827f015e11f41818930818308f43ad806508fe14244d084b501820b9403d404d8bd204bc026847f0b420e7a097c47f00a601943dc837b102e16ec110881f003220643238281144a1f3c4028035073204ba1cfc80500ca0d6409741e58b260792110c0650f720a3414087a10f9e05de2f6822106b101961bd88170bda27bc2f788190a56206c0328815115e18fc0bb805280cb17bc295881b13de20641bd881700ca014c00c839e80cb17bc295881b06f6205c4f78819093a13c446085ed00ca108c318881f0ab20e944a186cf0d760faa1d2c5ef0a560dec2f6863100ca27bc47b84230b1604361f583ed021a0914391898682c30fac0b083ec80cb010c032839f86d2207a032c06513de2062032c81b06f6205c2ac80650f9e181437486eb11861b444c2832f1182206c1bd88170032014c457881509e615642fe89430806162c3d083eb0e6a0a74439839d0a9a12d425981a880cb0dec47b880506d2010c03285ef102a100c3d0839910aa026454f81b9074e1144083825a87230c9c1c8437b86f62784402437b873e014c457881506f61f3c045812e86f70e941cf8053115e0ecc3d082490bda18dc40a89e7006205e41bd43b393c2279c01a80ee873f0e7c4d6881a873f0ecc1cf86170bda16ec32389e1036d0ece4f387b9051a1e821d2c2710fc50e7e1cf83a50116049a1d2c17f149d0e7e1b487b9072f0a043e7439186aa2ae21bdc403100907fe0ff8c1082c30584086437793ce0ddc254833d134601ea1bbc5b5015e1c121b7c36f02190d261778b08861b17bc19f83710da9) (ReplayFast.packedGroup 6 0x3fc24e8ba4820f153442f83830e62012a064c3eb0e6a0eac13240c5802a283c00681d1003a1d6c2f384ad018a055c0898160818b005406282b5001a0744083804b074e0fbc006801503a2112c062875b097e0f92062c00d002a283c3ad81d101ae01f402588f1002a283c3ad807d07d901e60eb81d10d06288c589800907860e5419982b10eb5003600a8a0f001a00ac2f2893f182100ae3ad8b170575003600a8a0f0056003401dc75b00fa0aea006c00d0bca30442aa832307d50036015801514ae01e402580c503f221c44f4835f05660adc2f2800d00760fea062ca0f123e153c54d8b230bca12cc03e83e480570fb4015807987560e742a8402b802a0fb452b804b0056304c57e89fb0e460fba015c0150096120c2f284ad094e2ca41f68451115e03aa00ac01d002a0ab4157811b0eb6267458b807d01ae02041f6802b00f221c4226813f0de100ae00a82af133a0ab43ad807d003a046c04083ed01ae2c5c015813f115e11441c0870f0aa100ae00e8015055e0ab43ad899d162e01f406b811b010200ac00985e7095a23fc15180fd11a2014c05e85510aae1c3c02581f704b203ac38a80c905e500ae4f48551005602f61c78491073a0fc2015c13f0786228200ac99d002a0074015875b09660aac18980810aaa0c8c193838907d60fdc468847d00e312242f6402b9822304c05e854b057200ac0998b230c160e6c1f5402b9822304c05e854b057201c400a802b13ea0c1c37e8adf07ed02f660983e7017a0c241838009027218941b781ef018904e605e813900b902f609c8c131822007409f802b017a112c0bd8009023e241c10f887116360a842a8417b841e072444085508057007409f8c13095a0f9c6088071002a03ac0158313031900ae608801d0122055c043829d023e05ec01540eb81d6004a09cc01d06260202038c2370eb600744ce8989097e021c08f8071010204e415082548273246c2a8870f1535020631086a280e3152c48d88771535005600e80070d060c5c00a820f12362a6c1c28820802b267400a80130d06001c00e83170d4601c420f838d07ce304c0ab84ad010203ae02a83bd0e2902064ce8015000e00742d0816080e3001c4ce801508622c4c5a88c13083212b40138a1b08260fdc2d08058803b08f400e86830eb629f41db401d81020074182823d00e209a426c88af0eb6255460e89090e3a0fb2040c079003901c600e807100f318c40994071810201e400e8305115e08f414e8139020e05ec03888eb001a03ac15d4139860a08f409c890901f6003413780eb841a222c0d2408180f2007418288af047a03ac040417b820e0ba2040c9d9096a07644584079803a0c1411e81c701020e5c4ec898303b2188407c8b7711d624bc03c4081803a08f43ad81c7060a22bc0ab888b11fe13040bd401d8a120074009818113320c7411e80810c5a23dc0be82e105b215e40e881fb031e08aa0c0c011030212ac5f34181803a004c1b4832b047a007400980eb010206244b589e30301062625a8188865708f40a785e685cb08f43ad899d015d0076284823d0eb6268425a8341003a0cfc172401d865617f44d084b5047a1d6c284801d0b4206a403d43418bfa007439a85fd047a1d6c4cc801d0b420082195c999003a17f42d089a1047a1d6c25f80c485930a8c043420b93ba180416487d0839b1abc3e8401d8a12266402a801d0fa613041de88f7003d007625b85fd047a0ef41958119003a007c47b8ad1006200241bc8301039a1c540388839041a082a195c119096e17f42dd801f11ee2b444e2803106f207342608714863b26844ce84b3015e2adc36c42ff901a150c2018826838f18c40e342f7805a1ffa171c05310910b862258112854b15a4253854f132615341dc8b6c852712d426e427f833e1c2c46f808e836b12a40da4265873a1532128c139166609260eb86fc81d7113c075422d879621f423e422196920fda0aac28906e9044e0898154813b044c04e420b847a126411082ba8217085c09183cb0011013e0eb81d1009e00241c08389021501961168065041508fe471809c83e309441f6406580ca2074147827b05221ee40f887e28417019440e820b051e1ee2105c81500ca2074149822d00ca205440e806f041508b6032881d050a1f3a105c4050f41059631d816483e308fc3d0418984862c7a0aec26512f505561f583ed067e0d9200ac13308760054608818881ef179c317854f0556153c2a680f702a2016419e808307fd03f607e87b302aa0a343cd40158876005430480f281fb27bc07e87e500e622bc49285fd13ce249a07ec8f70fc203f40aac15503e21f220aac5ef0132132404587e30fce057426a83590fd214a405b82e10fd6095c3f7892702aa22bc0b787e482bb022c3f380990bda17bc278852b13de1fac3f4849d153e0fbc21182cf065e1fbc0ae8aa483e317bc54e85250a5623dc4f787e70fd607343f281f106d21fba0f8c4b70fc217f42dd81f1124e100c1bd879a83e31f8407e89ef06b2297a084c889089607ac0f88109089e082c003822d061e167417f8afd065624e2116c287054a2262105cb21151d078e4b489b906fd07863dc80070f8d073602a8072834306840e687a68343022c3ea89e70341073645788250806202c5158a5a82f7082c1f6817b07dd0636004847d07f22bc42af83ed07de)))) (q (q (ReplayFast.packedGroup 6 0x8141a281830f1a27c41df883d0006243436086c30d721b3c25d85bd065e0d8c1b9402d81c2036c1c684b30b8a276c108804b0676002200fc0070e722c5c5f18001071a211c61883f51056172420083371021007600085f70e7208f417a84b3010e191408289e90ba9006e0eb830100bd005e42a83a70696214c59b8a9b1605004e00087ab05061f62007c9a1047a003c04380dd1291003e11e814f092e09ba000c00f000203f400f801b0026135c01d801706d22e7a009c01d00261f544f78017803a00044b980fc8027000413880fc801f007400080fd11ee25ca000c00f05f6003c000801d0faa06845c2801f0bde014c0188534801f000400f801b001a003c2f783b300a6005c29a400f803a2e1a006c4ad11162f9c1ab80a504c60fea000c01f003a00042a182830fad0006016800d0002135c27e835d0062001c032801f001e0da44f38013021a0e7c1e940318152217451980d30bd900b600b800d803a006c006802d013e00041ae84d7003a0152000c4d7003e0074007801b001a00b401f80130bea15f4018804d11ee1a743e6880d0e1a2024003806504620004435849d0ede05bc2ac842507621b0436686e302b2057c1d782070d2607f422b404d803a00fc26b8031001a004c2be802d0bea007c007801b171e001c0328425118e1ba4361804d03de0a1c0298bb5064a12742798aa5065e1cc41f78361033a03b42da834709d5014e00d85ef01de0db442e404d803e0074029880c8063007c00e801b001a00b44f383b3006205e402a809e807f0da401f800d005a006c00e809e803f165c316801f00f2006c00f801d00d1007e09288d90a56007a021c00700c9007600e88f700861d1c00e89e111ee01c2015ca77058e0d34039401d8086013400e862d06d2049c015401d8bda013400d801d0c8e005c00f401d8c6e013400d801d001a17bc03b853502e2059c03d83ef07da19c41d3887317a901ee127831880ef001c006823b094e132c088830307d50076026800d00ee01ec4a2801c80f7026c003800d174e0934173875b153207ac0cd809480ef01dc04640438036003402183990bde026404585ed0c6201ec01a81b9011b096c5d382ee80f702642f7801b0732003405b83710696095c58183f28087010c03c85ed059e2a7a03cc01b0d39010e00d804d0bda010c0bb864680e7091c1fd404d8bde146428681c30e1217bc28c803500360e642f785190a1a06ac0264043803618b42d0801e801f003c00d8043051a1eea038c1c10981010e02180178036005a021c369000e006c4f38823001e02d4006802d00260b042f788f713de13c42958825021a209c01d849d0f1203f437488c3097623cc19783a0801f010c1b4800e80d300340984043801e006c3d1817700e1003e034801b0f46004c006802d13ce010c4f7869d1046150c41285730ab21ba44618985065e215400d88f7100e279c411855913de2094006802d0ae61ba4461898506620cbc2f784f1093a158c47986e30d26001c03285ed0bea1c443e8855d02b2003c53982eb011a0be40d48a33015209f2034c01b0f4626dc034807180360732034c5ef003600341cc809907fa00d41148b030445015601d80fd003e006c17f8053806a006c07785ed0c621e5c006802d002601ec00f842d003606bc3668153073e04f4357403f8c620e4a00fc9ad003e13042f68637003600fa00fc01b001a00b42f68637013d006e1de801b11ee279c00f401b80a6006c0db847680a7014c544805301161d1a029c01f003701cc2fe88af00a600344f080550e1201a400d8277051a03f43d2823507fa0d2c04c8b0303ea0c341f940698a860a343e0405593c21c2403985fd115e015438a403f801a00b43a38359013d00ee12e801d915e001c006801d00760da401f8161053a279c1eb8873020a0fa4228807b073a244c25f84b315d100fe1b489e706f500ee006803b094e024c0a985e70e620fbc26981470a1e291c03f403b803a00ae29a85ee803b22bc49486370b3a23bc152862b0dfa083c10484c5025e0bf200ac4ad03ae245c2738a40801b003400a801d133a01e4015803b01ae01c201dc731008a011c2598337067a0c8c190806904220fec1fb88d5012e2cec22480a7079611f2015c079133a003400a802b0096193401d803f00e330442a38c12807f267403c802b0096193401d800d0b1600743ad84b306720e0c11b83eb03fe1b744428211104200fc2258aef068e0d341ab800900ca004c05385f307f2114c4648053045a186402186f501fe1b0c0ef8911036100ee03e875b09660e0c30a402b80f2267400a81d100560fac1f6803b0bca30441918bf68057005403c80c505b20744024802b059a17946088bf710ea0c9c228807107ed00ae00a8079018a0b6416981d10092267400682a70eb623fc01585af01ba114431080ea818b074415982b70bca30445fb8875064e058a03cc00d002a007407e853d0752150429f87030bce262460982b700f2012c43889e906be031408981ff07de0d341ab8a7506f609c438a4113866e0c8400f83f7082a0a72062c3eb066e0c8400f83f711922e7a03cc04514ae1b9a006c015003a283c00681d103ae01e403280c50bca08dc60881070aae0ea40258731066e0cf419083fb07ee01a4090809707da112c011832f002617cc122804304161dcc0d886e903be) (q (ReplayFast.packedGroup 6 0x9e414e8b010fda08d44a2807b04a900ee00a859d0076114c5998237009d00ee000859d000a08dc0f1800702ca00c44238a17002a000c01d8b33009f009400f403b800e019437e803b03ae1a8415e8551018e180c1be8675082100560008015009a013c3118215164e1f0a027c00111550136154803d800224ca00ac01500ce0014003830715aa2f4c2598491071e0e741f540158b3a1bf4317803d002a0dac004401580020054002801d0b3a0d3c1e083bb0a6e15442ec81e7058500f637e83f6802b00142ce8007007a0a4c48b88970dfa27cc00a8b330e4e240201ec00501ce1674256854f000e0134426820d0296012456f803d0a2a068c37e87130c5d0136000800501ce12b40b2801d00ae24042d18671064e30dc0008bb714410016003856f009a00141ec85cd09ce1cf442688a4800b000402689e90ade15b42ab803102ca0074001859d000e01940278053000a211c3ff805105821b8c3498011035a1fb43b382ed0f8600fc14b885500de07142624005800e001405483fb15be155442680551466025c23c80bf114604041f94055869e0d3414382de800b000c0038065000a014437486e300aa09ec3ef405580021a4c46182c100aa0b1454f88550bce108c11780b7157613140e28297015612740ed40558582178401f88550bce0cbc05b84c5038a0a5c05584f503b5014e0b2801f0726173c2e6804f00a600043ab8285076a315c0c540539346004a027c59d009a12d42598053009e11e4317830f015e0fe2029cac908f60fe2027c009096612d44f4804f061602bc5134051956627743fb404f896612d410f804f01f60fb2027c4b50966179410f8087021e007a026c9e902ca1674003889703c6173400a804f11a200240268a0f03ae179425980d70575013e0008479159e0fdc1fc875700b20d54453810e809b167444b803102ca001c46880090c5e075c0c985550646032200ac4ad002a169201fc001058900ee37e86250dc100c62b589470c6604244914025802e2a7a00fc001025a03943f6401d82ca129c2ce85690a9a001c0128633006200740338491019100762ce8569003a129c2a6801f000e1bf4317803b0922118201dc59d0c5e15a400e84a70a9a007c1e0885d061d007e44b829303ae002437e801e80631674253801d006218bc446859d006218bc48e8569094e00740a284cf137a147c07b40318ad21674253854d000e11e424886d7005b00043ab401f87120f0408783fe803b15a414d401180020e4c5198625044e188c5e5400b81520fec1a7834d050e16d451740038016000400180650be6211c02882370075002e00180650be617dc00580510c420c2400889350fdd004600080108017000c2fb8051003a007c00584b30492153a005c00b003a000c02885f718221a8437e400b803a000c00f800b00a217dc01684b300fa11e437e81d7017a1542016c54f009e153200ec001000601942f985f700a22ccc00e402793e62d9a00fc001000601442fb8027003e2ccc21a88c4804f15b400180650be601442fb801f04ba08f41828b33004e006c3c140278002211c2038a9b04a1007e000800300ca17cc00ec7ef002309ec423400b8002000c03285f3108e01442fb8397000b09ec3f74003800e1ce400e80e10016304458b81d9096a000c2aa857f052621ec1c58497062d000e0038739003a002c58b81d90006105c0028240800700040038739003a03842cf80030016304458b85f1022a12d406d801118ce0024504821703ee27640f882e88007007400180070e7203840058b171822036c008853f08362d2c4ec81f90dcd004625a8903113e012c00487851411001600280070e720074070859f00162c5c60884090006009c43985f113b207dc1718081006e0a3c0f0400b807e001c00582e30812007420a80f3051e078413d803118b61fc40fc86ac801717c400080070e720074016884701b6000c07989e900222f8c00f838d09660384018804903a22d441e5810b001625dc3488a4104da1c5413a8926807f00040038739003a03840188b510b3e0e3420d80030be20222018c38d0966001c39c801d01c2036c025803108360a641d58465065a167c1ab83908063001c39c801d01b6105402582d701e5007601880070e72304400e8419056a0ae40ee81d106220d44091811f084227dc043401d800e01342f882e318b60004003804d0be20b8c01f873908120b4c54d82d5070a02e4147829104f60ccc0f087af0fe210cc1d184650d32007408a404d800200fc00387391822211c148828504f61eb43ed87ef009a123c0038739007e02bc026c8a713060e2c24b403f800e1ce4608803f0716152415d858302160fe201fc421000e1ce4608810b0576075c4c04031800e1ce41c688d3083e2c4c5a883cb096607445fb81f9056e126c10b800a8007001c39c80db082e00c458b84b3005a000c501867280070004003873900622c5c259841701c2211c001800b042e08441d580270ac21a4401dc23d0d61000e00080070e7200c458b802d108e03842cf85031086162c41a84b3082e036c2ef85ad079220f400185c9065e0e9c0258bf703e607dc2ab84bb0d6e1ae445986cd09b616fc0c181b3037a1f12018c001082e001c39c80e101b6212c2ef88470486076425a88a70482162c2cf85570756009c00288430096158441a850303ee) (ReplayFast.packedGroup 6 0x15c425380270056179c0208015094e01142f3800f00260424013802b0ae2291c0168039089a0304014810f156d00e6009800f008a00540848027005a291c25385e7005615c453883ed13860244081802900b230ca015c4a70ae216ac2a782fb12a60544523802d00fe0fb401c81cb0895009e2538571004e304c19e813901ca00ec1ef802b075a29c41c18b22804f129c0a985ab112e0a4c17d8026808b005400980450ae21e44253899300e5011605e82e3002601e40078053002a15c43c884a700e6011417b8231057e17e4178804705b61bcc34a8297038a154c2a789190b8e04e426683430241011e00780bd008a004c00a879100e6129c2b8810514e2270c0b7833d008e2f9c01e4047894e15c42908085149604f406c8111022a0ee459880f6808b004c00a879100e6129c2b880bd134201c413b807b0a42292c26681730686112c28840418b6a0cf409c8147007500ae25385710086112c22681d1025a174448c833d0241005600a802b0082004c1c98045005a28cc42e814505162324194805903da041a022ca7d026223244ac8620802b010417d800f002a010452384ad0bce011403f8083116a0fbc1b383ec808b222c25685ab0086054447e8afd0aaa011c1e08120802b010400a80dd03de2c8c468899d05c201142bc80c4802b0104099899d002a029c14580550166228c190847901e902ce4d383f71192217a02ac133051626741f581a90e62112c30580e511a2031200ac95b0a12222c2d58c11112e1d3c06f8015032e02cc01c85b7032e037c0658149182501060208013001e02f40298281050601ec0278707007d01060098041026e0b8a020c0ef001e004c09480bd00aa014c00d82f700f200fc140828300f6013c064885d015228cc0188347078e049416d84f7093a048c37a804104d904a6077810507da0fac338812881df029c01589a10a1212cc0a240bd8026003c05d40a7802600b2032c0ef00ca01ae0ab80e10b3d004e0158013088a0fac42e83210b6a01ac05e8a328027003c053801281d30a0c02740a7801e061201ac3f10ce20192015c03f001f003c19a844d02c5003e074802b15ca181c060844f020a003c01a402b81d205fc2258035014e00ac0b540a781d22b9430380c1006a0254259802b0bcd00d6074844b089a05fc2bc803502c205e201ac0e908962b940bf844d089e111403981790132057c01a8855004205dc05386f882f303a4222802c82ef12cc2cf8a0315fa0e240e5800882d709640b5845f04b103a64368b1a801f08d43ad84bf0db202bc1a7800f010e03a41fc416f84960fc20b2c23f0095058e489823e82c32154338802106423174224411f846a059c0c882f904d606ec08f82090629057e16e8b0882bb09ec60441038096112c1f681030c25056e0dd81bd0a5a00ca0acc5e5096a12cc246415781b6055c36f811282af03cc259854c82a7075c2d9854e829f16540f2414b952a00220a3c4d3134205cc225861312fe0fc20a2c85d149228ca084c6330af6042435a413d895626ea09cc4a912cd03de08080f7001104ae11a8623025e1e0405489bf04fd047602780c900f503a608e80e88253046c5d98064819712c4609409f825604a4065408980a60224140809f00f5039e53e80e68263010c0f780dd050e0b8431785790dfa31740e581210966153a02dc6fd00b502b62898235026209ac13380ad094a12bc3a58544826312c40cf845c825f1e0410986228047008c51940fd81fa046a083c4b3020d028623a80a0825b01144ed412788121142092c40908f90486204838e81d310240744065883e019208dc41b00c9045620e806482272c5c03240d981b20192086c43900c9042e21e806481b7036c03240e181c20192082c43b00c90406239806481ff10c403240fd8716019207bc46f00c903ce1c6806481df0e1403240ed884a128a015c0b7005502162908084815b09840ae40a1815a0282075c04903d1039e0118bb8806f090c01b40e589661b7206fc4af16a9037622688f881af12c443340d3894a037a064c0a9017102ee14280ba817b28bc100877c81770a443cc87d1144200fc38382d081730664597826d0bca16d41ab8b5502160ffa055c42100c902960548a3310ba008c0ca8b5d0efa083c10b85e5030e16d204fc5151216179449b4001800206b204ec0010431024e00086da811b000405d408b80021d9a044c001176102060008ba880fb000452c407b80021f0a03cc001105101de000871e80e70004324407180021fb2034c0011081019e000864480bf000442340578002192a02ac001101d014e00087d8809f00043d5403b800214e2018c001107500760008530803700044194015800214ea008c00109f5001e165865902b500160008005006205942ce8007002200743ab8897052607bc04e835b00110046000800700360b12003c001000e00540b28011058a059400a8007002200ea00ec015000a059400e8a9f00de21541d383c4807709ec09687e500de10043f0401180a212042028401050a1e6438387cc800f001c01f80110025006e00a859d1666006c37e40078002001c0b28031108e285c00e80150006167401d87ff11d20b043718693009e01440d687ed05da09e414b87ab038a131442a40519226001c11a875b015e12fc043826904aa046c467404f800201bc48987ab013a))) (q (ReplayFast.packedGroup 6 0x1c040846915a20464143814a800f00140048041001600d410e8081008600c400d80190ab2004403c8057084a1a6c00386eb0dda1b4432e882f0436267c2c5858f07a2024c462809f05d60bdc160831a804b001400580470101008e1858094801f0014005805707260202004c005001601a2002c009000a142c00780b312a5003e0058009000a003c03880cb04f2013a007c4a500b1001600280390016003c02780250016003c0278023006f09e4038402380760022007c005004600dc02880090b36003a011c023009a008c06b8008806f00dc01cc0d1001100de011804d001600d417b806700460b8c05a800904ba01f402a8abe80470194029804a80130014004806100ba0132007c06300da020c577844300b602a44fd81d1013602fc0074009801600240278023004b0a3403d4023801200dc0114009801200e2007c551027e0232004c0090046018c06040098046018c004806d0106024401283a7010a003c22c809880130024011c00b0046011403d800b00bd008e022803f00460132022c03f00ca011400f406580da03040418b3b01620fbc30780c2807f002c01f807b0072017e146804e8073002c03d8039011500fe025803f003d012e005803505ee0b8c03c80ed001600d403a82f705c6020c0488423002e19c404e8abd0bca162c22980968083002c03b40358016017a00ac0630176005406484af022600d2015c0630bce0fb425980d28017002c01582148013018c0328041010a0724057800903a2012a053c55f014d01260028048801700ac0058037803e018c01b89a105ca12cc06c826901a60b22029c063004900ae01580d1001500d605380c5006900ae0058063004a00e402940158056005206dc221002903660ac801481af04ac00a40d598ae005200bc0170029034e25f801481a3138c00a40cb85120052064c2390029030e58480148183034400a40bf852a005205dc989002902de0df80148167116c00a40b194ee0052057c91b002902b60698014815310fc00a40a781d6005204dc483002902665ed8014812b2d0c00a409190aa0052043cb470029021654d801480ff244c00a406f93220052036c099002901ae11a801480c708dc00a405b85a60052029c015001608dc01282a880a3005407f8a9e806f00540b38036801700540058051003d011e00a823503de0a1c17c8b4300b609a2005c00b008e018c154400b802a0a2400a800b026a0aa2005c0150016014c03f815c80a701d402980148017005400583fd052a021406083eb15460162005c00b008d01460288047808e0854154806b002a08d4043406b808e02b41544047802a01b400f804702ea1d0406a81a7012206d404d8033012a09cc0354047802a01b400f804700de2d1c5a280a3011d01be14880b280db005404c8289014e02a40378a9f00da2cec2218348814f0054054804704f60a2405340a9802a08d40124047808e005411a80af00760854043ca2f025e23b44df80a911be021a01dc01500762d1c5a2808f811e23b42c140af815e011e14f804718e501fe068809914ee2a7c59d83ef0c1e2c22023c06f0552007c03f801501a2026454f885514ee2cec19083f7044a2c24229846b0912121c02389de80ff09ec03f406f802a007c154806f02b9008e00a812f0045011600a823501a2046443c804504a601ac112815b032203c2057c03f015b00e410a4025804a005204bc0ab023603ec501408f802a06645a280c901be00cc08f80ae8113055400a4087802a188c3c0819f0f1a023c5fa403b802a06640564021802a11a404c88d710aa2a7c1fb8b3b0642110c53b810f0042034421f803b02d9020e54f801480eb01bc00a40638aea0052030c67700290176253805993460052029c0b701a1011e2ab859f0bb5011600a817102ce2bbc0b24039802a00e41fe403f802a08d43ad85e714fa12fc0ac80af063e021c07c806a802b00540228053008e00fa022c045002900a60368028802b005401f404980ae0172013c49d0ae6020c3714015802a009c23488d7016201840734027802a009c02b8392805f11a408c8bb8804f009c017803f004e1d2c510402f8b360222013c005002b00fc0178015004e014a00ac02f002a00fa017c0bb00a600fc07480a9146621741e380cb024a018c08b8123018602fc52a8a2f04da289c03a802f012e08f40a68059001e01241d48ae8819728cc42e83c704ba0b8c05a807d0152017c08080f705022a1403d802f12ea228c1f581d305ed012e085804a818b042c086804a811b12cc090405d91de017446888c90119003e00781268007000c0e740c1801e2c0a05ec00f048902ce00787a4813b003c04e408d801e0232053c00f124d0296001876e8123003c12f4081801e0202042c00f174d020e001866a80cf003c033407f801e1fba02fc00f00bd015e007805680e7000c14b406b801e0b9a032c10d0ada019202ac557095a166c2a7854d01c6144c1dc81d50281011e14082830239011601f818501922882020c0db13d201aa001c00f000500a625680290a360d4c08084ec807304bc0a18780801303dc004402b8816179a014c0d711f605a42af8ac901e602aa004c0fd022a0384004402785060a0402780a500f500560c280a51441004e101814e801f02f400a800f00a6004c2b884a70d3e0a0403d4013802600540228109001e) (q (ReplayFast.packedGroup 3 0x460038011002a002c171800d006a002c03882f7001e2afc1198453018e045405580f3003e02c400b400d801a001a008c007014600a2007c009006a001c00585570ab202b400d40078016001c01e800b001e032c027800b000e00da007c00b000a02040078063000e0124015875b00fe235c57780d3021e029a007c005001600d400480410102010c00d85590022001c038803105ee00042b982c105da08cc01386e90dd61b8c05288c30d861b4434984bd075e01cc09d81fc800f0174002800b0102001c00c807b001e008402f4019800a002c0408023001e001c00e806b018200cc05b802e800f0014005802500f6) (ReplayFast.packedGroup 2 0x200340264001800e12b400085ab000601bc050832101a9000e0038001095a000c23480db0bcd000e0038005000216ac2568b65017a02440164001800e022400380d100160bdc008801b05c6003c00a8071000200d40048041158208cc55f80cd019e004c0014015800e028c05c808f010d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470574 : (runProg 6 (evenMask 217) (s2470574,get4 s2470574 0) p2470574).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h58 h59 h64 h96 h106 h107 h117 h122 h123 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u42 := (R u106 Z2117 106)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u105 := (R u121 (R u107 (R u106 Z2093 106) 107) 121)
  have good : Claims4 f s2470574 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4088,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1122 7),(R u44 Z2240 44),(R (R Z3180 u58 58) u64 64)⟩,⟨(R u65 Z405 65),(R u32 (R u28 Z1386 28) 32),(R u44 Z2436 44),Z3501⟩,⟨(R u70 Z674 70),Z1571,Z2657,Z3905⟩,⟨Z897,(R u117 Z1881 117),Z2793,Z4002⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4139,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1193,(R (R Z2328 u105 105) u125 125),Z3245⟩,⟨Z503,Z1456,(R u57 Z2497 57),Z3644⟩,⟨(R u71 Z730 71),(R u65 Z1670 65),Z2686,Z3934⟩,⟨Z942,(R u70 Z1944 70),(R u117 Z2836 117),Z4023⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4162,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u121 Z1258 121),Z2365,Z3307⟩,⟨(R (R Z577 u92 92) u108 108),(R u32 Z1485 32),Z2568,Z3786⟩,⟨(R u1 Z811 1),(R u106 Z1733 106),(R u117 Z2730 117),Z3956⟩,⟨(R Z1002 u92 92),(R u71 Z1997 71),(R Z2884 u64 64),Z4044⟩⟩,⟨⟨(R u71 Z310 71),Z1360,Z2410,Z3372⟩,⟨Z622,(R Z1528 u96 96),Z2623,Z3868⟩,⟨Z866,(R u44 Z1804 44),Z2768,Z3979⟩,⟨(R u6 Z1067 6),Z2062,(R u57 Z2928 57),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4106,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1144 71),Z2276,Z3199⟩,⟨Z421,(R u28 Z1390 28),Z2464,Z3524⟩,⟨Z682,Z1576,Z2666,Z3910⟩,⟨Z913,(R u117 Z1890 117),Z2805,Z4008⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4144,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1213 u96 96),Z2339,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u107 Z510 107),Z1462,(R u121 Z2522 121),Z3696⟩,⟨(R u32 Z749 32),(R u65 Z1682 65),Z2690,Z3942⟩,⟨Z949,(R u70 Z1950 70),Z2841,Z4028⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4166,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1269,Z2369,(R Z3315 u96 96)⟩,⟨Z583,(R u32 Z1494 32),Z2580,Z3823⟩,⟨(R u65 Z828 65),Z1752,(R u117 Z2742 117),Z3965⟩,⟨Z1032,(R u71 Z2003 71),Z2891,Z4048⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z1371 u92 92) u123 123),(R u107 Z2414 107),Z3378⟩,⟨(R Z630 u69 69),(R Z1533 u96 96),(R Z2642 u123 123),Z3876⟩,⟨Z875,Z1829,(R u117 Z2780 117),Z3983⟩,⟨(R u70 Z1089 70),(R u106 Z2161 106),Z3052,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4111,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1152 71),Z2300,(R (R Z3207 u122 122) u125 125)⟩,⟨(R u106 Z451 106),(R u32 (R u28 Z1394 28) 32),(R Z2482 u108 108),Z3575⟩,⟨(R u71 Z714 71),(R Z1582 u96 96),Z2678,Z3923⟩,⟨Z926,(R u6 Z1918 6),Z2813,Z4012⟩⟩,⟨⟨⟨Z188,Z4149,Z188,Z188⟩,(R u57 Z1223 57),(R u106 Z2356 106),Z3291⟩,⟨(R u107 Z519 107),Z1471,(R u121 Z2529 121),Z3756⟩,⟨(R Z786 u96 96),Z1696,Z2694,Z3946⟩,⟨(R u28 Z953 28),(R u7 Z1967 7),(R u117 Z2846 117),Z4032⟩⟩,⟨⟨(R u7 Z287 7),Z1312,Z2379,Z3320⟩,⟨(R Z602 u5 5),Z1500,(R Z2591 u122 122),Z3829⟩,⟨(R u65 Z835 65),Z1778,(R (R u117 Z2750 117) u125 125),Z3971⟩,⟨(R u117 Z1039 117),Z2025,Z2902,Z4055⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u32 (R u28 Z1376 28) 32),(R u107 Z2420 107),Z3385⟩,⟨(R u6 Z651 6),(R u32 Z1538 32),Z2647,Z3881⟩,⟨Z882,Z1841,(R u117 Z2784 117),Z3987⟩,⟨(R u70 Z1097 70),(R (R u106 (R Z2168 u105 105) 106) u122 122),(R u57 Z3106 57),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4134,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1158,Z2317,(R (R Z3232 u59 59) u64 64)⟩,⟨(R u106 Z463 106),Z1451,(R Z2486 u108 108),Z3613⟩,⟨(R u71 Z723 71),Z1586,Z2682,Z3927⟩,⟨Z933,(R u70 Z1935 70),Z2824,Z4016⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4154,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u121 Z1251 121),(R u106 Z2360 106),Z3296⟩,⟨Z554,(R Z1479 u125 125),Z2548,Z3776⟩,⟨(R u1 Z795 1),(R u106 Z1724 106),Z2698,Z3950⟩,⟨Z993,(R u71 Z1988 71),Z2857,Z4039⟩⟩,⟨⟨(R u71 Z302 71),(R Z1320 u122 122),Z2392,Z3333⟩,⟨Z613,Z1516,(R Z2615 u59 59),Z3837⟩,⟨Z854,(R u107 Z1789 107),Z2764,Z3975⟩,⟨(R u117 Z1048 117),Z2048,Z2908,Z4060⟩⟩,⟨⟨(R u1 Z386 1),(R u32 (R u28 Z1381 28) 32),(R u107 Z2425 107),Z3417⟩,⟨(R u70 Z667 70),Z1547,Z2651,Z3885⟩,⟨Z892,(R Z1850 u108 108),(R u117 Z2788 117),Z3997⟩,⟨(R u70 Z1103 70),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R u57 Z3118 57),Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4089,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1124 7),(R u44 Z2241 44),(R (R Z3181 u58 58) u64 64)⟩,⟨(R u65 Z408 65),(R u32 (R u28 Z1387 28) 32),Z2437,Z3505⟩,⟨(R u70 Z676 70),Z1572,Z2658,Z3906⟩,⟨Z898,(R u117 Z1884 117),Z2794,Z4003⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4140,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1196,Z2329,Z3246⟩,⟨(R u107 Z504 107),Z1457,(R u57 Z2503 57),Z3651⟩,⟨(R u71 Z732 71),(R u65 Z1673 65),Z2687,Z3936⟩,⟨Z945,(R u70 Z1946 70),Z2837,Z4024⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4163,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u121 Z1260 121),(R u106 Z2366 106),(R Z3312 u96 96)⟩,⟨(R (R Z578 u92 92) u108 108),Z1488,Z2570,Z3787⟩,⟨(R u65 Z821 65),(R u106 Z1736 106),(R u117 Z2736 117),Z3961⟩,⟨(R Z1003 u92 92),(R u71 Z1999 71),(R Z2885 u64 64),Z4045⟩⟩,⟨⟨(R u71 Z311 71),Z1362,Z2411,Z3373⟩,⟨Z625,(R Z1529 u96 96),Z2626,Z3873⟩,⟨Z868,(R u44 Z1810 44),Z2770,Z3980⟩,⟨(R u6 Z1074 6),(R u57 Z2081 57),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4107,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1146 71),Z2280,Z3200⟩,⟨(R Z443 u42 42),(R u28 Z1391 28),Z2469,Z3564⟩,⟨(R u7 Z700 7),Z1578,Z2674,Z3912⟩,⟨Z919,(R u117 Z1892 117),Z2806,Z4009⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4145,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1214 u96 96),Z2343,(R (R Z3259 u123 123) u125 125)⟩,⟨Z512,Z1465,(R u121 Z2523 121),Z3703⟩,⟨(R u32 Z755 32),(R u65 Z1685 65),Z2691,Z3943⟩,⟨Z950,(R u70 Z1951 70),(R u117 Z2843 117),Z4029⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4167,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1294 u58 58),Z2371,(R Z3316 u96 96)⟩,⟨Z590,(R u32 Z1496 32),Z2583,Z3826⟩,⟨(R u65 Z830 65),(R Z1768 u43 43),(R u117 Z2745 117),Z3966⟩,⟨(R u117 Z1034 117),(R u71 Z2004 71),Z2892,Z4049⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z1372 u92 92) u123 123),(R u107 Z2415 107),Z3380⟩,⟨(R Z631 u69 69),Z1534,Z2643,Z3877⟩,⟨Z876,Z1831,(R u117 Z2781 117),Z3984⟩,⟨(R u70 Z1091 70),(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4073⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4112,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1153 71),Z2304,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u106 Z454 106),(R u28 Z1395 28),(R Z2483 u108 108),Z3589⟩,⟨(R u71 Z717 71),(R Z1583 u96 96),Z2679,Z3924⟩,⟨Z928,(R u6 Z1920 6),Z2814,Z4013⟩⟩,⟨⟨⟨Z189,Z4150,Z189,Z189⟩,(R u57 Z1229 57),Z2357,Z3292⟩,⟨Z521,(R Z1476 u125 125),(R u121 (R u117 Z2531 117) 121),Z3762⟩,⟨(R Z789 u96 96),Z1705,Z2695,Z3947⟩,⟨(R u28 Z956 28),(R u7 Z1968 7),(R u117 Z2847 117),Z4033⟩⟩,⟨⟨(R u7 Z295 7),(R (R Z1317 u92 92) u122 122),Z2382,Z3321⟩,⟨Z609,Z1512,(R Z2592 u122 122),Z3830⟩,⟨Z840,(R u107 Z1780 107),(R (R u117 Z2751 117) u125 125),Z3972⟩,⟨Z1041,Z2028,Z2903,Z4056⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u28 Z1377 28),(R u107 Z2421 107),Z3386⟩,⟨(R u6 Z653 6),(R u32 Z1541 32),Z2648,Z3882⟩,⟨Z884,(R Z1846 u108 108),(R u117 Z2785 117),Z3988⟩,⟨(R u70 Z1099 70),(R (R (R u106 Z2169 106) u108 108) u122 122),(R u57 Z3111 57),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4136,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u32 Z1172 32),(R (R Z2323 u105 105) u125 125),(R (R Z3233 u59 59) u64 64)⟩,⟨(R u106 Z466 106),Z1452,(R Z2487 u108 108),Z3619⟩,⟨(R u71 Z726 71),(R (R u32 Z1611 32) u64 64),Z2683,Z3928⟩,⟨Z935,(R u70 Z1938 70),(R u117 Z2833 117),Z4017⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4155,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u121 Z1252 121),(R u106 Z2361 106),Z3298⟩,⟨Z555,(R Z1480 u125 125),(R Z2562 u58 58),Z3778⟩,⟨(R u1 Z798 1),Z1725,Z2699,Z3951⟩,⟨(R Z998 u92 92),(R u71 Z1991 71),Z2859,Z4040⟩⟩,⟨⟨(R u71 Z303 71),(R (R Z1321 u92 92) u122 122),Z2396,Z3335⟩,⟨Z616,Z1517,(R Z2616 u59 59),Z3854⟩,⟨Z858,Z1795,Z2765,Z3976⟩,⟨(R Z1051 u69 69),Z2059,Z2909,Z4061⟩⟩,⟨⟨(R u65 Z396 65),(R u32 (R u28 Z1382 28) 32),(R u107 Z2427 107),Z3446⟩,⟨(R u70 Z668 70),Z1549,Z2652,Z3886⟩,⟨Z894,(R Z1851 u108 108),Z2790,Z3999⟩,⟨Z1105,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R u57 Z3124 57),Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4104,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1127 7),(R u44 Z2242 44),(R (R Z3184 u58 58) u64 64)⟩,⟨(R u65 Z411 65),(R u32 (R u28 Z1388 28) 32),(R Z2459 u64 64),Z3517⟩,⟨(R u70 Z677 70),Z1573,Z2660,Z3907⟩,⟨Z905,(R u117 Z1886 117),Z2796,Z4004⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4141,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1202,Z2332,Z3247⟩,⟨Z506,Z1459,(R u121 Z2516 121),Z3689⟩,⟨Z735,(R u65 Z1676 65),Z2688,Z3937⟩,⟨Z947,(R u70 Z1947 70),Z2838,Z4025⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4164,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u121 Z1261 121),(R u106 Z2367 106),(R Z3313 u96 96)⟩,⟨(R (R Z579 u92 92) u108 108),Z1490,Z2573,Z3789⟩,⟨(R u65 Z824 65),Z1742,(R u117 Z2738 117),Z3963⟩,⟨Z1004,(R u71 Z2000 71),Z2886,Z4046⟩⟩,⟨⟨(R u71 Z312 71),Z1365,Z2412,Z3375⟩,⟨(R Z627 u69 69),(R Z1530 u96 96),Z2639,Z3874⟩,⟨Z872,Z1826,Z2771,Z3981⟩,⟨(R u6 Z1076 6),(R u57 Z2083 57),(R u121 Z2943 121),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4109,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1148 71),Z2283,(R (R Z3205 u122 122) u125 125)⟩,⟨Z448,(R u32 (R u28 Z1392 28) 32),Z2471,Z3566⟩,⟨(R u7 Z701 7),Z1579,Z2675,Z3915⟩,⟨Z921,(R u117 Z1895 117),Z2811,Z4010⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4146,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1215 u96 96),Z2345,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u107 Z513 107),Z1466,(R u121 (R u117 Z2525 117) 121),Z3733⟩,⟨Z772,(R Z1687 u105 105),Z2692,Z3944⟩,⟨Z951,Z1952,(R u117 Z2844 117),Z4030⟩⟩,⟨⟨(R u7 Z285 7),Z1301,(R u106 Z2372 106),Z3317⟩,⟨Z596,(R u32 Z1497 32),(R Z2588 u122 122),Z3827⟩,⟨(R u65 Z832 65),(R u107 Z1774 107),(R (R u117 Z2747 117) u125 125),Z3967⟩,⟨Z1035,Z2005,Z2896,Z4051⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z1373 u92 92) u123 123),Z2418,Z3382⟩,⟨(R u6 Z638 6),(R u32 Z1535 32),(R Z2644 u123 123),Z3879⟩,⟨Z878,Z1835,(R u117 Z2782 117),Z3985⟩,⟨(R u70 Z1093 70),(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4132,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1155 71),Z2306,(R Z3210 u122 122)⟩,⟨(R u106 Z457 106),Z1428,(R Z2484 u108 108),Z3591⟩,⟨(R u71 Z720 71),(R Z1584 u96 96),Z2680,Z3925⟩,⟨Z929,(R u6 Z1923 6),Z2815,Z4014⟩⟩,⟨⟨⟨Z190,Z4151,Z190,Z190⟩,(R u121 Z1246 121),Z2358,Z3293⟩,⟨Z527,(R Z1477 u125 125),(R u121 (R u117 Z2532 117) 121),Z3763⟩,⟨(R Z790 u96 96),(R Z1715 u42 42),Z2696,Z3948⟩,⟨(R u28 Z962 28),(R u7 Z1976 7),Z2849,Z4034⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z1318 u92 92) u122 122),Z2385,Z3325⟩,⟨Z610,Z1513,(R Z2593 u122 122),Z3833⟩,⟨Z845,(R u107 Z1783 107),(R (R u117 Z2752 117) u125 125),Z3973⟩,⟨(R u117 Z1043 117),Z2033,Z2906,Z4057⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u28 Z1379 28),Z2422,Z3388⟩,⟨(R u70 Z661 70),(R u32 Z1543 32),Z2649,Z3883⟩,⟨Z886,(R Z1847 u108 108),(R u117 Z2786 117),Z3991⟩,⟨(R u70 Z1100 70),(R u107 Z2214 107),(R u57 Z3112 57),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4137,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u32 Z1181 32),(R (R Z2325 u105 105) u125 125),(R (R Z3234 u59 59) u64 64)⟩,⟨Z468,Z1453,(R u57 Z2490 57),Z3620⟩,⟨(R u71 Z727 71),(R u1 Z1644 1),Z2684,Z3932⟩,⟨Z937,(R u70 Z1940 70),(R u117 Z2834 117),Z4018⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4156,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u121 Z1255 121),(R u106 Z2362 106),Z3301⟩,⟨(R Z575 u108 108),Z1481,(R Z2563 u58 58),Z3780⟩,⟨(R u1 Z802 1),(R u106 Z1727 106),(R u117 Z2727 117),Z3952⟩,⟨(R Z999 u92 92),(R u71 Z1993 71),(R Z2880 u64 64),Z4041⟩⟩,⟨⟨(R u71 Z308 71),Z1322,Z2398,Z3339⟩,⟨Z618,Z1525,(R Z2618 u59 59),Z3861⟩,⟨Z860,Z1799,Z2766,Z3977⟩,⟨Z1057,Z2060,Z2910,Z4062⟩⟩,⟨⟨(R u65 Z399 65),(R u28 Z1384 28),Z2432,Z3491⟩,⟨(R u70 Z670 70),Z1550,Z2653,Z3902⟩,⟨Z895,Z1852,Z2791,Z4000⟩,⟨Z1110,(R (R (R u107 Z2221 107) u108 108) u123 123),Z3158,Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4105,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1139 71),(R u44 Z2243 44),Z3198⟩,⟨(R Z417 u105 105),(R u28 Z1389 28),Z2463,Z3521⟩,⟨(R u70 Z679 70),Z1575,Z2663,Z3908⟩,⟨Z907,Z1889,Z2797,Z4007⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4143,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1210 u96 96),Z2337,Z3257⟩,⟨(R u107 Z507 107),Z1460,(R u121 (R u117 Z2519 117) 121),Z3690⟩,⟨Z739,(R u65 Z1679 65),Z2689,Z3938⟩,⟨Z948,(R u70 Z1949 70),Z2840,Z4026⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4165,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1263,(R u106 Z2368 106),(R Z3314 u96 96)⟩,⟨Z580,Z1491,Z2579,Z3816⟩,⟨(R u65 Z826 65),Z1746,(R u117 Z2739 117),Z3964⟩,⟨(R (R Z1027 u5 5) u53 53),(R u71 Z2002 71),Z2890,Z4047⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1370 u92 92) u123 123),(R u107 Z2413 107),Z3376⟩,⟨(R Z628 u69 69),(R Z1531 u96 96),(R Z2641 u123 123),Z3875⟩,⟨Z873,Z1828,(R Z2776 u53 53),Z3982⟩,⟨(R u70 Z1086 70),(R (R Z2086 u42 42) u43 43),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4110,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1150 71),Z2289,(R (R Z3206 u122 122) u125 125)⟩,⟨Z450,(R u32 (R u28 Z1393 28) 32),Z2477,Z3574⟩,⟨(R u7 Z706 7),(R Z1581 u96 96),Z2677,Z3916⟩,⟨Z925,(R Z1900 u69 69),Z2812,Z4011⟩⟩,⟨⟨⟨Z187,Z4147,Z187,Z187⟩,Z1216,(R Z2351 u42 42),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u107 Z516 107),Z1468,(R u121 Z2528 121),Z3746⟩,⟨Z778,Z1693,Z2693,Z3945⟩,⟨Z952,(R u7 Z1965 7),(R u117 Z2845 117),Z4031⟩⟩,⟨⟨(R u7 Z286 7),Z1303,(R u106 Z2374 106),Z3319⟩,⟨Z599,Z1499,(R Z2589 u122 122),Z3828⟩,⟨(R u65 Z834 65),(R u107 Z1777 107),(R (R u117 Z2748 117) u125 125),Z3968⟩,⟨(R u117 Z1037 117),Z2011,Z2899,Z4054⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z1374 u123 123),(R u107 Z2419 107),Z3384⟩,⟨(R u6 Z642 6),(R u32 Z1537 32),(R Z2646 u123 123),Z3880⟩,⟨Z880,Z1837,(R u117 Z2783 117),Z3986⟩,⟨(R u70 Z1095 70),(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4133,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1156 71),Z2311,Z3211⟩,⟨(R u106 Z460 106),Z1450,Z2485,Z3596⟩,⟨(R u71 Z721 71),(R Z1585 u96 96),Z2681,Z3926⟩,⟨Z931,(R u6 Z1925 6),Z2823,Z4015⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4152,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u121 Z1249 121),Z2359,Z3295⟩,⟨(R u44 (R u28 Z543 28) 44),(R Z1478 u125 125),Z2541,Z3775⟩,⟨Z792,(R u106 Z1721 106),Z2697,Z3949⟩,⟨Z987,(R u7 Z1978 7),Z2850,Z4036⟩⟩,⟨⟨(R u71 Z301 71),(R (R Z1319 u92 92) u122 122),Z2390,Z3328⟩,⟨Z612,Z1514,Z2594,Z3835⟩,⟨Z849,(R u107 Z1786 107),Z2753,Z3974⟩,⟨(R u117 Z1045 117),Z2043,Z2907,Z4059⟩⟩,⟨⟨(R u1 Z373 1),(R u32 (R u28 Z1380 28) 32),Z2424,Z3390⟩,⟨(R u70 Z664 70),(R u32 Z1544 32),Z2650,Z3884⟩,⟨Z889,(R Z1849 u108 108),(R u117 Z2787 117),Z3992⟩,⟨(R u70 Z1102 70),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R u57 Z3117 57),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4138,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1190,(R (R Z2327 u105 105) u125 125),(R (R Z3236 u59 59) u64 64)⟩,⟨Z474,Z1455,(R u57 Z2496 57),Z3633⟩,⟨(R u71 Z729 71),(R u1 Z1655 1),Z2685,Z3933⟩,⟨Z939,(R u70 Z1941 70),(R u117 Z2835 117),Z4020⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4157,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u121 Z1257 121),Z2363,Z3302⟩,⟨(R (R Z576 u92 92) u108 108),(R u32 Z1482 32),(R Z2565 u58 58),Z3784⟩,⟨(R u1 Z804 1),(R u106 Z1730 106),(R u117 Z2729 117),Z3955⟩,⟨(R Z1001 u92 92),(R u71 Z1994 71),(R Z2881 u64 64),Z4042⟩⟩,⟨⟨(R u71 Z309 71),(R Z1348 u59 59),(R u107 Z2409 107),Z3341⟩,⟨Z619,Z1526,(R Z2619 u59 59),Z3866⟩,⟨Z863,Z1800,Z2767,Z3978⟩,⟨(R u6 Z1063 6),Z2061,(R u57 Z2923 57),Z4063⟩⟩,⟨⟨(R u65 Z402 65),(R u28 Z1385 28),Z2435,Z3495⟩,⟨(R u70 Z673 70),Z1553,Z2654,Z3904⟩,⟨Z896,Z1879,Z2792,Z4001⟩,⟨(R u7 Z1118 7),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R (R Z3179 u58 58) u64 64),Z4087⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470574 ok2470574)
