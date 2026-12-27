import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2477157 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 61030211084363) (lf 155653) (lf 155653)) (node (lf 10625756950164884652048) (lf 3293509) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 16711622825) (lf 117659958689846) (lf 16711622825) (lf 16711622825)) (lf 1712209)) (node (node (lf 385041) (lf 69826438291535) (lf 385041) (lf 385041)) (node (lf 100616656707747) (lf 3457383) (lf 100616656707747) (lf 100616656707747)) (node (lf 11732696719070832476190) (lf 139653278580836) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 136903762043081)) (node (node (lf 7822230220957885309060) (lf 2040033) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3288703019) (lf 14630821978) (lf 3288703019) (lf 3288703019)) (lf 125908377215173) (lf 139103322218701)) (node (node (lf 50031738707987) (lf 3277089) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538930286643) (lf 14228267092) (lf 33538930286643) (lf 33538930286643)) (lf 58829979623499) (lf 15101272225))) (node (node (node (lf 873787397950718084) (lf 130857723322538) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6644097059) (lf 3293515) (lf 6644097059) (lf 6644097059)) (node (lf 11584825526706189451290) (lf 128655343566906) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1008921229187940496)) (node (node (lf 927837191354318982) (lf 7449747505) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 31338833174565) (lf 3391859) (lf 31338833174565) (lf 31338833174565)) (lf 140200551833775) (lf 9150562459341049888920)) (node (node (lf 100615582834835) (lf 3514795) (lf 100615582834835) (lf 100615582834835)) (node (lf 15906250925) (lf 1187847) (lf 15906250925) (lf 15906250925)) (lf 98530627489893313900199942) (lf 53332690001951)) (node (node (lf 2214830107) (lf 3522857) (lf 2214830107) (lf 2214830107)) (node (lf 103366442524836) (lf 16912621692) (lf 103366442524836) (lf 103366442524836)) (lf 129207314768067) (lf 1603340847750594628))) (node (node (node (lf 1237127) (lf 7315693613) (lf 1237127) (lf 1237127)) (node (lf 88253503491431971867082756) (lf 3473751) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723570860061) (lf 123159530176596) (lf 68723570860061) (lf 68723570860061)) (lf 186922681532436)) (node (node (lf 3422773267) (lf 68726792364093) (lf 3422773267) (lf 3422773267)) (node (lf 97318121808009) (lf 3359103) (lf 97318121808009) (lf 97318121808009)) (lf 4765294659) (lf 14967070875)) (node (node (lf 13745439023113) (lf 3293455) (lf 13745439023113) (lf 13745439023113)) (node (lf 91277957943850287122169894) (lf 14228185172) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 44535120453701) (lf 123710025195679)) (node (node (lf 12684894365) (lf 3424565) (lf 12684894365) (lf 12684894365)) (node (lf 11437260579116744491030) (lf 138548666662936) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14832738507) (lf 56631493189671))) (node (node (node (lf 368645) (lf 1135037413527748780) (lf 368645) (lf 368645)) (node (lf 8412526040113556504708) (lf 3490145) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16980091061) (lf 125358956118106) (lf 16980091061) (lf 16980091061)) (lf 188022327394326)) (node (node (lf 46732801155093) (lf 1720444884026638398) (lf 46732801155093) (lf 46732801155093)) (node (lf 58827831861283) (lf 10201636888) (lf 58827831861283) (lf 58827831861283)) (lf 46734412128323) (lf 68725987057741)) (node (node (lf 88520954912905) (lf 3375385) (lf 88520954912905) (lf 88520954912905)) (node (lf 11215841098488869093392) (lf 16912539772) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 119310502125705) (lf 9371954918371161129118)) (node (node (lf 86441664369572614550798358) (lf 3391803) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 101717107974313) (lf 100067638165556) (lf 101717107974313) (lf 101717107974313)) (lf 7449731147) (lf 128108608659657)))) (node (node (node (node (lf 548883) (lf 61030076801099) (lf 548883) (lf 548883)) (node (lf 10805813401) (lf 3227975) (lf 10805813401) (lf 10805813401)) (node (lf 1531963) (lf 126456051843126) (lf 1531963) (lf 1531963)) (lf 53331750395977)) (node (node (lf 647199) (lf 131407411994799) (lf 647199) (lf 647199)) (node (lf 127005875314855) (lf 3441003) (lf 127005875314855) (lf 127005875314855)) (node (lf 12819325087) (lf 139653412798566) (lf 12819325087) (lf 12819325087)) (lf 136904298930389)) (node (node (lf 30238650343447) (lf 3195139) (lf 30238650343447) (lf 30238650343447)) (node (lf 3288703013) (lf 15301910628) (lf 3288703013) (lf 3288703013)) (lf 8412670170696942895236) (lf 9298167940976811344076)) (node (node (lf 102815008792731) (lf 3227941) (lf 102815008792731) (lf 102815008792731)) (node (lf 29140480991253) (lf 14630920282) (lf 29140480991253) (lf 29140480991253)) (lf 12175256455500821782594) (lf 6778806339))) (node (node (node (lf 303109) (lf 1941613) (lf 303109) (lf 303109)) (node (lf 11476967587) (lf 3178833) (lf 11476967587) (lf 11476967587)) (node (lf 103916399583387) (lf 116561655005256) (lf 103916399583387) (lf 103916399583387)) (lf 1745043)) (node (node (lf 401425) (lf 1657385143260282928) (lf 401425) (lf 401425)) (node (lf 26940786647049) (lf 3539315) (lf 26940786647049) (lf 26940786647049)) (lf 1564861) (lf 51133398212635)) (node (node (lf 118209782161559) (lf 3211529) (lf 118209782161559) (lf 118209782161559)) (node (lf 8707709976289488486564) (lf 10201653272) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 118210990497987) (lf 69825364451415)) (node (node (lf 2214830101) (lf 3260715) (lf 2214830101) (lf 2214830101)) (node (lf 846777897163456660) (lf 98966247473176) (lf 846777897163456660) (lf 846777897163456660)) (lf 5436448843) (lf 1603340847750348836))) (node (node (node (lf 40134926082057) (lf 68726792429613) (lf 40134926082057) (lf 40134926082057)) (node (lf 99517145063587) (lf 3391835) (lf 99517145063587) (lf 99517145063587)) (node (lf 11658900734477227884572) (lf 16644735060) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 14564368533)) (node (node (lf 1220755) (lf 1711436585126035516) (lf 1220755) (lf 1220755)) (node (lf 8560118009301034123428) (lf 3473791) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6644359235) (lf 53332555817045)) (node (node (lf 18143619751945) (lf 3424531) (lf 18143619751945) (lf 18143619751945)) (node (lf 11745452199) (lf 14630838362) (lf 11745452199) (lf 11745452199)) (lf 12101424440460528091144) (lf 140202833862863)) (node (node (lf 8117414157133615939732) (lf 3359031) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 104465954168982) (lf 102265856147496) (lf 104465954168982) (lf 104465954168982)) (lf 15906513101) (lf 1612345298024710182))) (node (node (node (lf 9887797121271134814212) (lf 7449960527) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 30239321546787) (lf 3228003) (lf 30239321546787) (lf 30239321546787)) (node (lf 139100905971869) (lf 138553095848026) (lf 139100905971869) (lf 139100905971869)) (lf 14564384919)) (node (node (lf 99516071190675) (lf 17114718399) (lf 99516071190675) (lf 99516071190675)) (node (lf 129204361732267) (lf 12080685108) (lf 129204361732267) (lf 129204361732267)) (lf 55531042054213) (lf 105180088500219139439820828)) (node (node (lf 6789122479188201341064) (lf 3490073) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 797232803100295312) (lf 10201735192) (lf 797232803100295312) (lf 797232803100295312)) (lf 119310502109321) (lf 53332690051153)) (node (node (lf 14966595743) (lf 3178813) (lf 14966595743) (lf 14966595743)) (node (lf 12416639129) (lf 117659824472116) (lf 12416639129) (lf 12416639129)) (lf 100949364644900102929465414) (lf 128108608430249)))) (node (node (node (node (lf 1335429) (lf 13355938164705535279146) (lf 1335429) (lf 1335429)) (node (lf 8264866511433774596240) (lf 3424585) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 33539064487963) (lf 139650191573046) (lf 33539064487963) (lf 33539064487963)) (lf 101553310987325458780586000)) (node (node (lf 1433745) (lf 140203773452463) (lf 1433745) (lf 1433745)) (node (lf 127005875364007) (lf 3375473) (lf 127005875364007) (lf 127005875364007)) (node (lf 17114325175) (lf 16913465468) (lf 17114325175) (lf 17114325175)) (lf 136903762026649)) (node (node (lf 47830836371475) (lf 3260675) (lf 47830836371475) (lf 47830836371475)) (node (lf 7315234853) (lf 15704563818) (lf 7315234853) (lf 7315234853)) (lf 43435608825923) (lf 9298167940976408625308)) (node (node (lf 102815008776339) (lf 3227943) (lf 102815008776339) (lf 102815008776339)) (node (lf 93089501971846011145191444) (lf 15302008932) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 120410416455883) (lf 6913024035))) (node (node (node (lf 1351813) (lf 7315742765) (lf 1351813) (lf 1351813)) (node (lf 29139809902627) (lf 3391829) (lf 29139809902627) (lf 29139809902627)) (node (lf 855787295844155546) (lf 125357748158536) (lf 855787295844155546) (lf 855787295844155546)) (lf 1794243)) (node (node (lf 1450129) (lf 811059) (lf 1450129) (lf 1450129)) (node (lf 10920724719606218145800) (lf 3219847) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1564833) (lf 1558296054712582170)) (node (node (lf 118209782210711) (lf 3244301) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228259887) (lf 12080701492) (lf 4228259887) (lf 4228259887)) (lf 127008023060679) (lf 69825364418639)) (node (node (lf 6241361941) (lf 3522863) (lf 6241361941) (lf 6241361941)) (node (lf 34638307680295) (lf 116558433779736) (lf 34638307680295) (lf 34638307680295)) (lf 6241787981) (lf 130307497435301))) (node (node (node (lf 110512261243017) (lf 130307900350637) (lf 110512261243017) (lf 110512261243017)) (node (lf 125906229436579) (lf 3277149) (lf 125906229436579) (lf 125906229436579)) (node (lf 16980091067) (lf 123159664394326) (lf 16980091067) (lf 16980091067)) (lf 119311307415701)) (node (node (lf 1220629) (lf 16980484285) (lf 1220629) (lf 1220629)) (node (lf 8560118009301034107016) (lf 1105925) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1614019) (lf 51133398294605)) (node (node (lf 10330428896601853558792) (lf 3178773) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16040452263) (lf 15301927012) (lf 16040452263) (lf 16040452263)) (lf 114912455614661) (lf 122610245099679)) (node (node (lf 4228128799) (lf 3506487) (lf 4228128799) (lf 4228128799)) (node (lf 1515577) (lf 119858042454056) (lf 1515577) (lf 1515577)) (lf 8707854109071898132676) (lf 131407143297191))) (node (node (node (lf 1286277) (lf 7449927727) (lf 1286277) (lf 1286277)) (node (lf 56628540153895) (lf 3391845) (lf 56628540153895) (lf 56628540153895)) (node (lf 34638576148511) (lf 128657893703776) (lf 34638576148511) (lf 34638576148511)) (lf 14430036119)) (node (node (lf 99516339658901) (lf 17114833145) (lf 99516339658901) (lf 99516339658901)) (node (lf 102816082649251) (lf 12483338298) (lf 102816082649251) (lf 102816082649251)) (lf 97926681115943859833552900) (lf 123709890977949)) (node (node (lf 7969822190145161576584) (lf 3244315) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3557187603) (lf 12080783412) (lf 3557187603) (lf 3557187603)) (lf 7969930299079227113608) (lf 1585320401457348688)) (node (node (lf 12819095703) (lf 3277119) (lf 12819095703) (lf 12819095703)) (node (lf 136901614297241) (lf 126455917625396) (lf 136901614297241) (lf 136901614297241)) (lf 16040730831) (lf 136904835670185)))) (node (node (node (node (lf 1597575) (lf 131407546245291) (lf 1597575) (lf 1597575)) (node (lf 3422855203) (lf 3162443) (lf 3422855203) (lf 3422855203)) (node (lf 34638576050203) (lf 119859250413626) (lf 34638576050203) (lf 34638576050203)) (lf 123709085556937)) (node (node (lf 1695879) (lf 1144045712696787118) (lf 1695879) (lf 1695879)) (node (lf 8486322024707362447494) (lf 3482023) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 105015911309471) (lf 136903761928345)) (node (node (lf 84023517438318590189256710) (lf 3350935) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11611234469) (lf 16912523388) (lf 11611234469) (lf 11611234469)) (lf 56630151028807) (lf 69825498701915)) (node (node (lf 837756402579759250) (lf 3408169) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464594523139899412) (lf 15704662122) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129207314784459) (lf 1876069))) (node (node (node (lf 188423) (lf 68726792478797) (lf 188423) (lf 188423)) (node (lf 29140078370853) (lf 3539285) (lf 29140078370853) (lf 29140078370853)) (node (lf 33539064504365) (lf 138551887888456) (lf 33539064504365) (lf 33539064504365)) (lf 51132995510293)) (node (node (lf 1812111379) (lf 16711884985) (lf 1812111379) (lf 1812111379)) (node (lf 128104447402149) (lf 3441021) (lf 128104447402149) (lf 128104447402149)) (lf 1515681) (lf 14832853195)) (node (node (lf 7896026205551489900678) (lf 3162383) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 7449468971) (lf 12483354682) (lf 7449468971) (lf 7449468971)) (lf 7896134315035445444742) (lf 105785658223678075989245982)) (node (node (lf 10537361557) (lf 3309873) (lf 10537361557) (lf 10537361557)) (node (lf 11437260579666835947558) (lf 125354526933016) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 7315628109) (lf 129757741613220))) (node (node (node (lf 237585) (lf 139104127590573) (lf 237585) (lf 237585)) (node (lf 125906229502117) (lf 3375457) (lf 125906229502117) (lf 125906229502117)) (node (lf 139100906021037) (lf 16644751446) (lf 139100906021037) (lf 139100906021037)) (lf 52232641372183)) (node (node (lf 46731190509587) (lf 69826438225983) (lf 46731190509587) (lf 46731190509587)) (node (lf 32438613270563) (lf 1187845) (lf 32438613270563) (lf 32438613270563)) (lf 1613893) (lf 68725718605853)) (node (node (lf 84122774184073) (lf 3162391) (lf 84122774184073) (lf 84122774184073)) (node (lf 26941189365801) (lf 15704580202) (lf 26941189365801) (lf 26941189365801)) (lf 119311039013063) (lf 140202699579551)) (node (node (lf 6375596059) (lf 3227961) (lf 6375596059) (lf 6375596059)) (node (lf 31339638497305) (lf 128654135607336) (lf 31339638497305) (lf 31339638497305)) (lf 6376005711) (lf 127558852591782))) (node (node (node (lf 1679517) (lf 61030076833871) (lf 1679517) (lf 1679517)) (node (lf 88858040197222780681601030) (lf 3539301) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823216672815) (lf 126459138850916) (lf 69823216672815) (lf 69823216672815)) (lf 136903762043093)) (node (node (lf 6641530511650192507012) (lf 2089185) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 837765199746654370) (lf 14228168788) (lf 837765199746654370) (lf 837765199746654370)) (lf 125907840311491) (lf 139103053766861)) (node (node (lf 32437539397651) (lf 3490079) (lf 32437539397651) (lf 32437539397651)) (node (lf 3959840803) (lf 12483436602) (lf 3959840803) (lf 3959840803)) (lf 8560262142083443753096) (lf 1585320401457250336)) (node (node (lf 1318945) (lf 3547567) (lf 1318945) (lf 1318945)) (node (lf 101716973658265) (lf 139650057355316) (lf 101716973658265) (lf 101716973658265)) (lf 14966972615) (lf 1117020816129196200))))) (node (node (node (node (node (lf 286725) (lf 61030211084331) (lf 286725) (lf 286725)) (node (lf 123705863954589) (lf 3342661) (lf 123705863954589) (lf 123705863954589)) (node (lf 16711622809) (lf 119858981978166) (lf 16711622809) (lf 16711622809)) (lf 53331750412361)) (node (node (lf 647185) (lf 69826438291503) (lf 647185) (lf 647185)) (node (lf 127004935774371) (lf 3506535) (lf 127004935774371) (lf 127004935774371)) (node (lf 11732696719070564040734) (lf 128658296356966) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 119311441666201)) (node (node (lf 1237015) (lf 139654890193120) (lf 1237015) (lf 1237015)) (node (lf 3020251173) (lf 15033171973) (lf 3020251173) (lf 3020251173)) (lf 125908377247941) (lf 139103322218653)) (node (node (lf 10404224882845128286226) (lf 3293473) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 31339638579237) (lf 14362001425) (lf 31339638579237) (lf 31339638579237)) (lf 50033081278531) (lf 8302034753247350751392))) (node (node (node (lf 1089541) (lf 1071986469458493610) (lf 1089541) (lf 1089541)) (node (lf 3422904355) (lf 3342667) (lf 3422904355) (lf 3422904355)) (node (lf 11584834533905444192282) (lf 16644522042) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1761493)) (node (node (lf 1187857) (lf 7315529777) (lf 1187857) (lf 1187857)) (node (lf 31339370061863) (lf 3424627) (lf 31339370061863) (lf 31339370061863)) (lf 140200551833759) (lf 1794139)) (node (node (lf 118207768879251) (lf 3547567) (lf 118207768879251) (lf 118207768879251)) (node (lf 12684992677) (lf 1105937) (lf 12684992677) (lf 12684992677)) (lf 98531217785703672605851654) (lf 69825498701903)) (node (node (lf 1946378261) (lf 3162411) (lf 1946378261) (lf 1946378261)) (node (lf 103366442524820) (lf 17046683665) (lf 103366442524820) (lf 103366442524820)) (lf 981897982156300482) (lf 1603340847750594596))) (node (node (node (lf 1368199) (lf 8389501005) (lf 1368199) (lf 1368199)) (node (lf 88255274378863047984037892) (lf 3490135) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723570810925) (lf 125358553464916) (lf 68723570810925) (lf 68723570810925)) (lf 1531274456545656852)) (node (node (lf 10109040946669330530323) (lf 208915598770268) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 128104984289445) (lf 3383707) (lf 128104984289445) (lf 128104984289445)) (lf 5033730115) (lf 14698504347)) (node (node (lf 31337759301653) (lf 3326223) (lf 31337759301653) (lf 31337759301653)) (node (lf 11879702699) (lf 14362001415) (lf 11879702699) (lf 11879702699)) (lf 40136939708425) (lf 123710025162959)) (node (node (lf 12684861589) (lf 3473717) (lf 12684861589) (lf 12684861589)) (node (lf 101717107859607) (lf 139648178307096) (lf 101717107859607) (lf 101717107859607)) (lf 15906480331) (lf 61029808136231))) (node (node (node (lf 368669) (lf 1957999) (lf 368669) (lf 368669)) (node (lf 8412526040113757855876) (lf 3514795) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 16980091053) (lf 126458467762266) (lf 16980091053) (lf 16980091053)) (lf 1540282755446259734)) (node (node (lf 46732801187861) (lf 1720444884026638398) (lf 46732801187861) (lf 46732801187861)) (node (lf 10994520702001000833058) (lf 11274616837) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55531042021443) (lf 68725987057693)) (node (node (lf 119307817394325) (lf 3408153) (lf 119307817394325) (lf 119307817394325)) (node (lf 11879702701) (lf 17046683655) (lf 11879702701) (lf 11879702701)) (lf 119311039013061) (lf 9371954918370892693662)) (node (node (lf 10805829787) (lf 3440955) (lf 10805829787) (lf 10805829787)) (node (lf 101717107974297) (lf 102266661453876) (lf 101717107974297) (lf 101717107974297)) (lf 6375989319) (lf 128108608659625)))) (node (node (node (node (lf 548899) (lf 61030076801067) (lf 548899) (lf 548899)) (node (lf 123705863938201) (lf 3342663) (lf 123705863938201) (lf 123705863938201)) (node (lf 34638710399019) (lf 128655075131446) (lf 34638710399019) (lf 34638710399019)) (lf 5436448841)) (node (node (lf 647215) (lf 140203773485263) (lf 647215) (lf 647215)) (node (lf 100617059360931) (lf 3457387) (lf 100617059360931) (lf 100617059360931)) (node (lf 17114325179) (lf 16644915306) (lf 17114325179) (lf 17114325179)) (lf 123709622493337)) (node (node (lf 47830836387863) (lf 3219847) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094042157) (lf 15435874309) (lf 4094042157) (lf 4094042157)) (lf 8412670172895966150788) (lf 8265136760400524181660)) (node (node (lf 120407194837147) (lf 3309861) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538930286629) (lf 15033171985) (lf 33538930286629) (lf 33538930286629)) (lf 12175328513094859710530) (lf 6778806307))) (node (node (node (lf 565253) (lf 7315742821) (lf 565253) (lf 565253)) (node (lf 11476983971) (lf 3211601) (lf 11476983971) (lf 11476983971)) (node (lf 105015911211163) (lf 117661166649416) (lf 105015911211163) (lf 105015911211163)) (lf 1794263)) (node (node (lf 663569) (lf 1657385143260282928) (lf 663569) (lf 663569)) (node (lf 10920724719606218145828) (lf 3252619) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 12819308721) (lf 1558297154291458122)) (node (node (lf 100615985488019) (lf 3227913) (lf 100615985488019) (lf 100615985488019)) (node (lf 1433647) (lf 11274616839) (lf 1433647) (lf 1433647)) (lf 127007083520195) (lf 52232909938719)) (node (node (lf 4093911069) (lf 3309867) (lf 4093911069) (lf 4093911069)) (node (lf 1499191) (lf 100065759117336) (lf 1499191) (lf 1499191)) (lf 5167996997) (lf 130307766132933))) (node (node (node (lf 79790579942186610048679940) (lf 110016824868412175078228012) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 125905424130211) (lf 3440987) (lf 125905424130211) (lf 125905424130211)) (node (lf 12685107381) (lf 138552693194836) (lf 12685107381) (lf 12685107381)) (lf 14832804037)) (node (node (lf 10403111059) (lf 1711436585126035516) (lf 10403111059) (lf 10403111059)) (node (lf 8560081976655523119240) (lf 3506559) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6644392003) (lf 53332555817037)) (node (node (lf 31337759285257) (lf 3473683) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819226795) (lf 15033171975) (lf 12819226795) (lf 12819226795)) (lf 1477220814650114056) (lf 140202833862815)) (node (node (lf 1302559) (lf 3408183) (lf 1302559) (lf 1302559)) (node (lf 101167352037526) (lf 109962437656616) (lf 101167352037526) (lf 101167352037526)) (lf 14832738501) (lf 1612349146650951718))) (node (node (node (lf 1286289) (lf 7449960495) (lf 1286289) (lf 1286289)) (node (lf 56627600613411) (lf 3309923) (lf 56627600613411) (lf 56627600613411)) (node (lf 9298010295745849426076) (lf 139652607492186) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 122610110881943)) (node (node (lf 117108257235091) (lf 17114587327) (lf 117108257235091) (lf 117108257235091)) (node (lf 102815948431523) (lf 12214255621) (lf 102815948431523) (lf 102815948431523)) (lf 55531042086981) (lf 105181121517887267174711324)) (node (node (lf 7969714099905612644488) (lf 3522841) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3691421747) (lf 11274616849) (lf 3691421747) (lf 3691421747)) (lf 128106595131529) (lf 53332690051105)) (node (node (lf 10671579287) (lf 3195197) (lf 10671579287) (lf 10671579287)) (node (lf 16711622839) (lf 119858847760436) (lf 16711622839) (lf 16711622839)) (lf 14027448523) (lf 136904835899593)))) (node (node (node (node (lf 1597573) (lf 13355929156955920744490) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 3457353) (lf 1335331) (lf 1335331)) (node (lf 33539064422427) (lf 109963645616186) (lf 33539064422427) (lf 33539064422427)) (lf 114912858317001)) (node (node (lf 1695889) (lf 1144045712696983758) (lf 1695889) (lf 1695889)) (node (lf 6715398561535624495238) (lf 3408241) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 17114325167) (lf 17047683198) (lf 17114325167) (lf 17114325167)) (lf 136904298930377)) (node (node (lf 47832446984211) (lf 3285391) (lf 47832446984211) (lf 47832446984211)) (node (lf 7315365933) (lf 2031621) (lf 7315365933) (lf 7315365933)) (lf 47833655337027) (lf 1826911)) (node (node (lf 120407194820755) (lf 3260711) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464596172608782372) (lf 15435874321) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 129206509478091) (lf 7181459523))) (node (node (node (lf 1613957) (lf 68726792478821) (lf 1613957) (lf 1613957)) (node (lf 55528088969251) (lf 3424597) (lf 55528088969251) (lf 55528088969251)) (node (lf 103366643761306) (lf 126457259802696) (lf 103366643761306) (lf 103366643761306)) (lf 1794195)) (node (node (lf 1712273) (lf 24831082546) (lf 1712273) (lf 1712273)) (node (lf 10920724719606218129416) (lf 3375485) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1548473) (lf 1558297154224209946)) (node (node (lf 6715326495144419672198) (lf 3260685) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7449485359) (lf 12214255623) (lf 7449485359) (lf 7449485359)) (lf 127007486173379) (lf 69825364418591)) (node (node (lf 6241624093) (lf 3178801) (lf 6241624093) (lf 6241624093)) (node (lf 34638307680279) (lf 117657945423896) (lf 34638307680279) (lf 34638307680279)) (lf 7315529805) (lf 129757943210180))) (node (node (node (lf 6198790635083801870468) (lf 139104127639757) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 99517413531813) (lf 3277151) (lf 99517413531813) (lf 99517413531813)) (node (lf 103916399665325) (lf 125358687682646) (lf 103916399665325) (lf 103916399665325)) (lf 121510330671253)) (node (node (lf 29138736029715) (lf 16980353213) (lf 29138736029715) (lf 29138736029715)) (node (lf 1400875) (lf 1089543) (lf 1400875) (lf 1400875)) (lf 13624729795) (lf 68725718605909)) (node (node (lf 10330428900450345598984) (lf 3195157) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16040583343) (lf 15435874311) (lf 16040583343) (lf 16040583343)) (lf 119310502125765) (lf 140202699612367)) (node (node (lf 6375612447) (lf 3522871) (lf 6375612447) (lf 6375612447)) (node (lf 31339772813353) (lf 123156577386536) (lf 31339772813353) (lf 31339772813353)) (lf 1695823) (lf 130857454854342))) (node (node (node (lf 1417349) (lf 8523735119) (lf 1417349) (lf 1417349)) (node (lf 56628003266595) (lf 3424613) (lf 56628003266595) (lf 56628003266595)) (node (lf 69823216705591) (lf 16644833376) (lf 69823216705591) (lf 69823216705591)) (lf 122609976533143)) (node (node (lf 117108525703317) (lf 2089213) (lf 117108525703317) (lf 117108525703317)) (node (lf 129204361715875) (lf 13422362629) (lf 129204361715875) (lf 129204361715875)) (lf 112713432342723) (lf 121510733455565)) (node (node (lf 7969822190145161560200) (lf 3277083) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3959873587) (lf 12214255633) (lf 3959873587) (lf 3959873587)) (lf 8560226109437932765320) (lf 12986944728738600452128)) (node (node (lf 14966579351) (lf 3309887) (lf 14966579351) (lf 14966579351)) (node (lf 12416622761) (lf 128654940913716) (lf 12416622761) (lf 12416622761)) (lf 13893198023) (lf 1117020816129425608)))) (node (node (node (node (lf 1335443) (lf 130307900137643) (lf 1335443) (lf 1335443)) (node (lf 6644080675) (lf 3195211) (lf 6644080675) (lf 6644080675)) (node (lf 32439015923739) (lf 123157785346106) (lf 32439015923739) (lf 32439015923739)) (lf 941365585509941392)) (node (node (lf 1433759) (lf 1144045712428351662) (lf 1433759) (lf 1433759)) (node (lf 8486322024707295297670) (lf 3506545) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200551866551) (lf 9150593986187843240136)) (node (node (lf 84023517546404981246148614) (lf 3416479) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12684992683) (lf 17046683653) (lf 12684992683) (lf 12684992683)) (lf 56630687899719) (lf 53332690034719)) (node (node (lf 981871590655615122) (lf 3424553) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363464596172608667668) (lf 2031633) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 120410416439491) (lf 59930162520133))) (node (node (node (lf 319495) (lf 68726792478765) (lf 319495) (lf 319495)) (node (lf 55528357437477) (lf 3359063) (lf 55528357437477) (lf 55528357437477)) (node (lf 33539064504349) (lf 139651399532616) (lf 33539064504349) (lf 33539064504349)) (lf 186923151433796)) (node (node (lf 3422724115) (lf 136904835801273) (lf 3422724115) (lf 3422724115)) (node (lf 97318121824393) (lf 3473789) (lf 97318121824393) (lf 97318121824393)) (lf 1450145) (lf 14832853147)) (node (node (lf 7896026205551422750854) (lf 3211535) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228243495) (lf 13422362631) (lf 4228243495) (lf 4228243495)) (lf 8486466154191170060422) (lf 123710025195735)) (node (node (lf 12684861595) (lf 3277107) (lf 12684861595) (lf 12684861595)) (node (lf 11437260579666835947542) (lf 126454038577176) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 100344827939109294114947140) (lf 1062977070777794724))) (node (node (node (lf 368657) (lf 1135037413930598604) (lf 368657) (lf 368657)) (node (lf 6641602578041397330052) (lf 3408225) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139100906021021) (lf 138552827412566) (lf 139100906021021) (lf 139100906021021)) (lf 188022797295686)) (node (node (lf 46732801122323) (lf 210015244632158) (lf 46732801122323) (lf 46732801122323)) (node (lf 58827831877675) (lf 1089553) (lf 58827831877675) (lf 58827831877675)) (lf 42336097181763) (lf 53332555767885)) (node (node (lf 101715094462613) (lf 3211543) (lf 101715094462613) (lf 101715094462613)) (node (lf 3288719405) (lf 2031623) (lf 3288719405) (lf 3288719405)) (lf 128107132035271) (lf 9371954918371161194702)) (node (node (lf 4228112407) (lf 3277113) (lf 4228112407) (lf 4228112407)) (node (lf 1405154423445291032) (lf 16644374568) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 7449747535) (lf 1071984270166769830))) (node (node (node (lf 1679533) (lf 61030076833839) (lf 1679533) (lf 1679533)) (node (lf 88859811084653856798556166) (lf 3359079) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823216672799) (lf 128658162139236) (lf 69823216672799) (lf 69823216672799)) (lf 123709622509769)) (node (node (lf 7822122132367603810436) (lf 16980582625) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1053937981860438178) (lf 14362001413) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125908377182403) (lf 139103053766813)) (node (node (lf 50031738724379) (lf 3178785) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959840787) (lf 13422362641) (lf 3959840787) (lf 3959840787)) (lf 1663051) (lf 1585320401323032608)) (node (node (lf 53328528793625) (lf 3178821) (lf 53328528793625) (lf 53328528793625)) (node (lf 136901614280873) (lf 102266795671606) (lf 136901614280873) (lf 136901614280873)) (lf 16040714439) (lf 1117020815994978472))))) (node (node (node (node (node (lf 548869) (lf 59930565173323) (lf 548869) (lf 548869)) (node (lf 10805829785) (lf 3162439) (lf 10805829785) (lf 10805829785)) (node (lf 136901614182553) (lf 123157516910646) (lf 136901614182553) (lf 136901614182553)) (lf 5436465225)) (node (node (lf 253959) (lf 140203773485287) (lf 253959) (lf 253959)) (node (lf 100617059377319) (lf 3359083) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819325111) (lf 16644882534) (lf 12819325111) (lf 12819325111)) (lf 136903762043033)) (node (node (lf 30238247673875) (lf 3162371) (lf 30238247673875) (lf 30238247673875)) (node (lf 4094009387) (lf 15033475168) (lf 4094009387) (lf 4094009387)) (lf 7822338331541218279556) (lf 139103053717709)) (node (node (lf 10404368998033204142098) (lf 3178789) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33538661834789) (lf 14362484822) (lf 33538661834789) (lf 33538661834789)) (lf 58829979639883) (lf 6913040483))) (node (node (node (lf 73733) (lf 129758144315562) (lf 73733) (lf 73733)) (node (lf 6644129827) (lf 3457357) (lf 6644129827) (lf 6644129827)) (node (lf 105016045559979) (lf 138550948364346) (lf 105016045559979) (lf 105016045559979)) (lf 1794261)) (node (node (lf 139273) (lf 202317522370640) (lf 139273) (lf 139273)) (node (lf 26940786663433) (lf 3473779) (lf 26940786663433) (lf 26940786663433)) (lf 9371806279240076607646) (lf 52233044189259)) (node (node (lf 100615985504407) (lf 3383707) (lf 100615985504407) (lf 100615985504407)) (node (lf 15906218149) (lf 1187975) (lf 15906218149) (lf 15906218149)) (lf 98531217821735768159698950) (lf 69825498701855)) (node (node (lf 4093878299) (lf 3195179) (lf 4093878299) (lf 4093878299)) (node (lf 101167217803412) (lf 17046839422) (lf 101167217803412) (lf 101167217803412)) (lf 1053955576194228418) (lf 1603336999258325028))) (node (node (node (lf 1630343) (lf 8389500973) (lf 1630343) (lf 1630343)) (node (lf 88255274414894044026257412) (lf 3539287) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 68723570810909) (lf 126458065109076) (lf 68723570810909) (lf 68723570810909)) (lf 1531274456545656852)) (node (node (lf 10134659219) (lf 208915598770236) (lf 10134659219) (lf 10134659219)) (node (lf 128104984289417) (lf 3408255) (lf 128104984289417) (lf 128104984289417)) (lf 6644342851) (lf 999920078253801626)) (node (node (lf 18143619768329) (lf 3358995) (lf 18143619768329) (lf 18143619768329)) (node (lf 11879702695) (lf 14362402902) (lf 11879702695) (lf 11879702695)) (lf 1477224663142154308) (lf 140202833862871)) (node (node (lf 14832345237) (lf 3506485) (lf 14832345237) (lf 14832345237)) (node (lf 105015642742935) (lf 98967321215016) (lf 105015642742935) (lf 105015642742935)) (lf 14027432133) (lf 1612349146651181126))) (node (node (node (lf 630813) (lf 7449960551) (lf 630813) (lf 630813)) (node (lf 1368103) (lf 3162467) (lf 1368103) (lf 1368103)) (node (lf 16980091037) (lf 128657491050586) (lf 16980091037) (lf 16980091037)) (lf 1540282755446259734)) (node (node (lf 83418980732527781374738436) (lf 1720444884026638398) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 10994736874783114616866) (lf 11275378728) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 46734412161093) (lf 68725718556749)) (node (node (lf 101715094446217) (lf 3424537) (lf 101715094446217) (lf 101715094446217)) (node (lf 11879702697) (lf 17046757502) (lf 11879702697) (lf 11879702697)) (lf 128107132035269) (lf 9371950412022486253726)) (node (node (lf 10805829783) (lf 3506491) (lf 10805829783) (lf 10805829783)) (node (lf 136901614297269) (lf 109963242962996) (lf 136901614297269) (lf 136901614297269)) (lf 7449731143) (lf 136904835915977)))) (node (node (node (node (lf 9518817198302440767492) (lf 13355938164705535475786) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15100813469) (lf 3375433) (lf 15100813469) (lf 15100813469)) (node (lf 34638710399003) (lf 16644489270) (lf 34638710399003) (lf 34638710399003)) (lf 6510223437)) (node (node (lf 9961593105864873607174) (lf 140203773485231) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 127005338427555) (lf 3309933) (lf 127005338427555) (lf 127005338427555)) (node (lf 12819292335) (lf 138554169589866) (lf 12819292335) (lf 12819292335)) (lf 136903762026697)) (node (node (lf 47832447000599) (lf 3227907) (lf 47832447000599) (lf 47832447000599)) (node (lf 7315267629) (lf 15436128358) (lf 7315267629) (lf 7315267629)) (lf 8412670172896167501956) (lf 9298167940976811344028)) (node (node (lf 102814874558611) (lf 3162407) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538930286613) (lf 15033573472) (lf 33538930286613) (lf 33538930286613)) (lf 12175328519692063694914) (lf 7181492323))) (node (node (node (lf 1122437) (lf 8389501035) (lf 1122437) (lf 1122437)) (node (lf 93469629776035) (lf 3342673) (lf 93469629776035) (lf 93469629776035)) (node (lf 104466222637226) (lf 119860189937736) (lf 104466222637226) (lf 104466222637226)) (lf 1761475)) (node (node (lf 1187977) (lf 202317522141232) (lf 1187977) (lf 1187977)) (node (lf 10920688686960707141640) (lf 3449251) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1564857) (lf 1558297154291458074)) (node (node (lf 118208171532435) (lf 3178765) (lf 118208171532435) (lf 118208171532435)) (node (lf 3288719403) (lf 11275395112) (lf 3288719403) (lf 3288719403)) (lf 118211393167559) (lf 69825364451407)) (node (node (lf 6241394717) (lf 3457325) (lf 6241394717) (lf 6241394717)) (node (lf 34638441930791) (lf 102264782405656) (lf 34638441930791) (lf 34638441930791)) (lf 7315497035) (lf 130307766132901))) (node (node (node (lf 79791760533807327459983364) (lf 139104127639781) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 99517413499043) (lf 3490139) (lf 99517413499043) (lf 99517413499043)) (node (lf 12685107373) (lf 139652204838996) (lf 12685107373) (lf 12685107373)) (lf 14832803989)) (node (node (lf 1237139) (lf 1711436585126035516) (lf 1237139) (lf 1237139)) (node (lf 8560118005452542083208) (lf 3539327) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13356277955) (lf 68725987057755)) (node (node (lf 10330320810210796666888) (lf 3490067) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16040452267) (lf 15033491552) (lf 16040452267) (lf 16040452267)) (lf 1477224663142154248) (lf 122610245099727)) (node (node (lf 2214846491) (lf 3424567) (lf 2214846491) (lf 2214846491)) (node (lf 855785096552431766) (lf 116559507521576) (lf 855785096552431766) (lf 855785096552431766)) (lf 15906480325) (lf 131407277777063))) (node (node (node (lf 1417361) (lf 8523735143) (lf 1417361) (lf 1417361)) (node (lf 30239724216359) (lf 3342691) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564735) (lf 125359358771296) (lf 1564735) (lf 1564735)) (lf 119311441649815)) (node (node (lf 99516339626131) (lf 140203773386943) (lf 99516339626131) (lf 99516339626131)) (node (lf 129204227498147) (lf 12214902838) (lf 129204227498147) (lf 129204227498147)) (lf 97926090784102505085681668) (lf 123709890978005)) (node (node (lf 7969822190145161576596) (lf 3162395) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3959857203) (lf 11275477032) (lf 3959857203) (lf 3959857203)) (lf 128107668971721) (lf 53332689952801)) (node (node (lf 12819095707) (lf 3277117) (lf 12819095707) (lf 12819095707)) (node (lf 101717107875993) (lf 123157382692916) (lf 101717107875993) (lf 101717107875993)) (lf 14027448519) (lf 136904835899561)))) (node (node (node (node (lf 1204359) (lf 13355938164155175485482) (lf 1204359) (lf 1204359)) (node (lf 2617548835) (lf 3490121) (lf 2617548835) (lf 2617548835)) (node (lf 34638576115755) (lf 116560715481146) (lf 34638576115755) (lf 34638576115755)) (lf 123709085573325)) (node (node (lf 1302663) (lf 1144045712696983726) (lf 1302663) (lf 1302663)) (node (lf 8486285992611741450374) (lf 3441009) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17114325151) (lf 139654889193596) (lf 17114325151) (lf 17114325151)) (lf 123709622395033)) (node (node (lf 47832447049751) (lf 3293443) (lf 47832447049751) (lf 47832447049751)) (node (lf 90673421238059478307651620) (lf 2031749) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 56629748359235) (lf 53332690034775)) (node (node (lf 120409073901723) (lf 3309863) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363464596172608782356) (lf 15436226662) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 120410282221763) (lf 7181459491))) (node (node (node (lf 1105927) (lf 59930565189709) (lf 1105927) (lf 1105927)) (node (lf 29140078338083) (lf 3473749) (lf 29140078338083) (lf 29140078338083)) (node (lf 104466155389082) (lf 128656283091016) (lf 104466155389082) (lf 104466155389082)) (lf 981902380739608722)) (node (node (lf 1204243) (lf 16712016089) (lf 1204243) (lf 1204243)) (node (lf 97318121824421) (lf 3391869) (lf 97318121824421) (lf 97318121824421)) (lf 1548465) (lf 14967087323)) (node (node (lf 7895918115861830975622) (lf 3293453) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3154468903) (lf 12214919222) (lf 3154468903) (lf 3154468903)) (lf 127008023044291) (lf 105784551419033653416149022)) (node (node (lf 85837127663781805736280084) (lf 3211569) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 30239992635415) (lf 119856968712216) (lf 30239992635415) (lf 30239992635415)) (lf 6241755205) (lf 129757943210148))) (node (node (node (lf 7379382255801213173892) (lf 139104127639725) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 125905692598437) (lf 3318163) (lf 125905692598437) (lf 125905692598437)) (node (lf 103916399665309) (lf 126458199326806) (lf 103916399665309) (lf 103916399665309)) (lf 990910679573102740)) (node (node (lf 46730922074131) (lf 139104060407996) (lf 46730922074131) (lf 46730922074131)) (node (lf 25841543503907) (lf 1106053) (lf 25841543503907) (lf 25841543503907)) (lf 1630403) (lf 51133398294557)) (node (node (lf 10330428900450345582600) (lf 3227925) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8781505959783715651750) (lf 15436144742) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128106595147973) (lf 140202699612319)) (node (node (lf 2080595991) (lf 3178809) (lf 2080595991) (lf 2080595991)) (node (lf 31339772813337) (lf 125355600674856) (lf 31339772813337) (lf 31339772813337)) (lf 5436465227) (lf 130857454854310))) (node (node (node (lf 1679493) (lf 8523735087) (lf 1679493) (lf 1679493)) (node (lf 56628540137507) (lf 3457381) (lf 56628540137507) (lf 56628540137507)) (node (lf 69823216705583) (lf 138553498501216) (lf 69823216705583) (lf 69823216705583)) (lf 999917878962077846)) (node (node (lf 117110136316053) (lf 17114800353) (lf 117110136316053) (lf 117110136316053)) (node (lf 129205167055019) (lf 13422862408) (lf 129205167055019) (lf 129205167055019)) (lf 117111478853827) (lf 139103053766869)) (node (node (lf 1269787) (lf 3490077) (lf 1269787) (lf 1269787)) (node (lf 3691405347) (lf 12215001142) (lf 3691405347) (lf 3691405347)) (lf 8560262138234951729288) (lf 1585320401457348640)) (node (node (lf 14966841503) (lf 3326271) (lf 14966841503) (lf 14966841503)) (node (lf 12416622745) (lf 16644472884) (lf 12416622745) (lf 12416622745)) (lf 14966972619) (lf 1117020816129425576)))) (node (node (node (node (lf 1597587) (lf 131407411765419) (lf 1597587) (lf 1597587)) (node (lf 2886000675) (lf 3244363) (lf 2886000675) (lf 2886000675)) (node (lf 11584834534455804051498) (lf 125356808634426) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1008921229322190992)) (node (node (lf 1695903) (lf 7449976913) (lf 1695903) (lf 1695903)) (node (lf 1384489) (lf 3539313) (lf 1384489) (lf 1384489)) (lf 140200551866543) (lf 8265118743802991411352)) (node (node (lf 84023517546408279781031942) (lf 3449251) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15906218155) (lf 17046741118) (lf 15906218155) (lf 15906218155)) (lf 56630687883331) (lf 53332690001999)) (node (node (lf 981886983818403986) (lf 3457321) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 101716973625493) (lf 2031761) (lf 101716973625493) (lf 101716973625493)) (lf 129206509461699) (lf 59930162520101))) (node (node (node (lf 581639) (lf 8389501029) (lf 581639) (lf 581639)) (node (lf 55528894308389) (lf 3408215) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723570860085) (lf 117661971955796) (lf 68723570860085) (lf 68723570860085)) (lf 1531274456545656852)) (node (node (lf 1812127763) (lf 136904768684216) (lf 1812127763) (lf 1812127763)) (node (lf 128104984289447) (lf 3506557) (lf 128104984289447) (lf 128104984289447)) (lf 855787295642878112) (lf 121510733373595)) (node (node (lf 1253401) (lf 3244303) (lf 1253401) (lf 1253401)) (node (lf 7449468967) (lf 13422878792) (lf 7449468967) (lf 7449468967)) (lf 8486466157489704943750) (lf 123710025195727)) (node (node (lf 14832345243) (lf 3375413) (lf 14832345243) (lf 14832345243)) (node (lf 11437233557518980268054) (lf 128653061865496) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14027432139) (lf 1892455))) (node (node (node (lf 630801) (lf 1135037413930598572) (lf 630801) (lf 630801)) (node (lf 8412490009117514285188) (lf 3440993) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12685058221) (lf 139652339056726) (lf 12685058221) (lf 12685058221)) (lf 1540282755446259734)) (node (node (lf 29139004497941) (lf 210015244632126) (lf 29139004497941) (lf 29139004497941)) (node (lf 32438747488291) (lf 1187973) (lf 32438747488291) (lf 32438747488291)) (lf 46734143692867) (lf 68725987057749)) (node (node (lf 119307280507029) (lf 3227927) (lf 119307280507029) (lf 119307280507029)) (node (lf 3288719401) (lf 2031751) (lf 3288719401) (lf 3288719401)) (lf 114912455614601) (lf 8265145767599913156766)) (node (node (lf 6375596055) (lf 3309881) (lf 6375596055) (lf 6375596055)) (node (lf 1405154423445192728) (lf 138549740404776) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 5302214727) (lf 130857387475110))) (node (node (node (lf 918828892453732484) (lf 69826438324303) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 88859811120685952352403462) (lf 3408231) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11732412989545260630046) (lf 16644866148) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 136904298930391)) (node (node (lf 7822230218758660702340) (lf 2072825) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1053944579064430763) (lf 14362386518) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 117111747322053) (lf 123709890928845)) (node (node (lf 32437673615379) (lf 3211553) (lf 32437673615379) (lf 32437673615379)) (node (lf 92484965266054652776169490) (lf 13422960712) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 50032947060803) (lf 15101305041)) (node (node (lf 53328528777241) (lf 3195205) (lf 53328528777241) (lf 53328528777241)) (node (lf 136901614280857) (lf 109963377180726) (lf 136901614280857) (lf 136901614280857)) (lf 16040845519) (lf 1925227))))) (node (node (node (node (node (lf 286739) (lf 59930565173291) (lf 286739) (lf 286739)) (node (lf 15100813471) (lf 3211591) (lf 15100813471) (lf 15100813471)) (node (lf 9150418326558640242840) (lf 125356540198966) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 6510223439)) (node (node (lf 385055) (lf 131407411994831) (lf 385055) (lf 385055)) (node (lf 127005338443943) (lf 3391851) (lf 127005338443943) (lf 127005338443943)) (node (lf 12819325103) (lf 138553901154406) (lf 12819325103) (lf 12819325103)) (lf 123709622493385)) (node (node (lf 47830433718291) (lf 3187075) (lf 47830433718291) (lf 47830433718291)) (node (lf 7315234859) (lf 15301640197) (lf 7315234859) (lf 7315234859)) (lf 8412634141899923931268) (lf 139103053717661)) (node (node (lf 10404369013426501156891) (lf 3195173) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 33538661834773) (lf 14630469649) (lf 33538661834773) (lf 33538661834773)) (lf 58829979607107) (lf 7181475939))) (node (node (node (lf 172037) (lf 130857655943338) (lf 172037) (lf 172037)) (node (lf 11208532131) (lf 3457359) (lf 11208532131) (lf 11208532131)) (node (lf 105016045559963) (lf 139650460008506) (lf 105016045559963) (lf 105016045559963)) (lf 1745091)) (node (node (lf 270353) (lf 202317522370608) (lf 270353) (lf 270353)) (node (lf 31339370061861) (lf 3506547) (lf 31339370061861) (lf 31339370061861)) (lf 12819341497) (lf 52233044189211)) (node (node (lf 118208171548823) (lf 3178761) (lf 118208171548823) (lf 118208171548823)) (node (lf 15906349229) (lf 10200743943) (lf 15906349229) (lf 15906349229)) (lf 113812943986883) (lf 52232909938767)) (node (node (lf 6241361947) (lf 3244331) (lf 6241361947) (lf 6241361947)) (node (lf 103366241058964) (lf 92369177608216) (lf 103366241058964) (lf 103366241058964)) (lf 1679437) (lf 13134568224772871192612))) (node (node (node (lf 1122313) (lf 68726792429645) (lf 1122313) (lf 1122313)) (node (lf 95119098552483) (lf 3359067) (lf 95119098552483) (lf 95119098552483)) (node (lf 11658617006051033448476) (lf 128657088397396) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 14564368581)) (node (node (lf 10403094675) (lf 208915598639164) (lf 10403094675) (lf 10403094675)) (node (lf 6789194545579406164104) (lf 3441023) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5033746499) (lf 1810525)) (node (node (lf 31338296188951) (lf 3391763) (lf 31338296188951) (lf 31338296188951)) (node (lf 16040468655) (lf 14630469639) (lf 16040468655) (lf 16040468655)) (lf 12101424440460528091144) (lf 123710025162911)) (node (node (lf 14832607389) (lf 3522869) (lf 14832607389) (lf 14832607389)) (node (lf 104465954168998) (lf 100066832859176) (lf 104465954168998) (lf 104465954168998)) (lf 14832771277) (lf 1612349146651181094))) (node (node (node (lf 630829) (lf 8523735147) (lf 630829) (lf 630829)) (node (lf 25841275035683) (lf 3195235) (lf 25841275035683) (lf 25841275035683)) (node (lf 139100905971885) (lf 16644784218) (lf 139100905971885) (lf 139100905971885)) (lf 14564384967)) (node (node (lf 86321931657363) (lf 17114718431) (lf 86321931657363) (lf 86321931657363)) (node (lf 102816082665643) (lf 12080021509) (lf 102816082665643) (lf 102816082665643)) (lf 55530505183301) (lf 68725718556701)) (node (node (lf 119309428007061) (lf 3473689) (lf 119309428007061) (lf 119309428007061)) (node (lf 11879686313) (lf 10200743953) (lf 11879686313) (lf 11879686313)) (lf 128107668906181) (lf 1843297)) (node (node (lf 12819112095) (lf 3522875) (lf 12819112095) (lf 12819112095)) (node (lf 12416639145) (lf 116560312827956) (lf 12416639145) (lf 12416639145)) (lf 7449862223) (lf 136904835915945)))) (node (node (node (node (lf 1204357) (lf 13355938164705535475754) (lf 1204357) (lf 1204357)) (node (lf 15100813465) (lf 3408201) (lf 15100813465) (lf 15100813465)) (node (lf 33539064487979) (lf 138550679928886) (lf 33539064487979) (lf 33539064487979)) (lf 6510223433)) (node (node (lf 1302673) (lf 140203773452495) (lf 1302673) (lf 1302673)) (node (lf 127005875298467) (lf 3285391) (lf 127005875298467) (lf 127005875298467)) (node (lf 12819292319) (lf 139653681234026) (lf 12819292319) (lf 12819292319)) (lf 119311307448473)) (node (node (lf 30238650327059) (lf 3252619) (lf 30238650327059) (lf 30238650327059)) (node (lf 4094009381) (lf 15704342533) (lf 4094009381) (lf 4094009381)) (lf 1630279) (lf 9298167940976811278492)) (node (node (lf 120409073885339) (lf 3211559) (lf 120409073885339) (lf 120409073885339)) (node (lf 31339638464533) (lf 15301640209) (lf 31339638464533) (lf 31339638464533)) (lf 113813212455107) (lf 6913024067))) (node (node (node (lf 1220741) (lf 7315742797) (lf 1220741) (lf 1220741)) (node (lf 1351717) (lf 3375445) (lf 1351717) (lf 1351717)) (node (lf 104466222637210) (lf 123158724870216) (lf 104466222637210) (lf 104466222637210)) (lf 1761427)) (node (node (lf 1319057) (lf 202317387923504) (lf 1319057) (lf 1319057)) (node (lf 10920724715757726105608) (lf 3187075) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1564849) (lf 12765570287955624935450)) (node (node (lf 118209782145171) (lf 3195149) (lf 118209782145171) (lf 118209782145171)) (node (lf 3288719399) (lf 12080021511) (lf 3288719399) (lf 3288719399)) (lf 127007486189767) (lf 69825364451359)) (node (node (lf 4093878293) (lf 3522861) (lf 4093878293) (lf 4093878293)) (node (lf 34638441930775) (lf 109961363914776) (lf 34638441930775) (lf 34638441930775)) (lf 5436448837) (lf 128108474179749))) (node (node (node (lf 79791760605864921497911300) (lf 130307900350669) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 125905692565667) (lf 3539291) (lf 125905692565667) (lf 125905692565667)) (node (lf 12685107357) (lf 119861129461846) (lf 12685107357) (lf 12685107357)) (lf 14295802005)) (node (node (lf 1269907) (lf 16980484317) (lf 1269907) (lf 1269907)) (node (lf 8560118009301034123400) (lf 57349) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13624713411) (lf 53332555816989)) (node (node (lf 10330428900450345598996) (lf 3522835) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12819226791) (lf 15301640199) (lf 12819226791) (lf 12819226791)) (lf 1477224663142137864) (lf 140202699612375)) (node (node (lf 2214846487) (lf 3473719) (lf 2214846487) (lf 2214846487)) (node (lf 104465886920854) (lf 117659019165736) (lf 104465886920854) (lf 104465886920854)) (lf 15906611405) (lf 128108608413863))) (node (node (node (lf 1679505) (lf 7449927759) (lf 1679505) (lf 1679505)) (node (lf 56628003282983) (lf 3375461) (lf 56628003282983) (lf 56628003282983)) (node (lf 34638576148527) (lf 126458870415456) (lf 34638576148527) (lf 34638576148527)) (lf 14967038103)) (node (node (lf 117110136283283) (lf 140203706269886) (lf 117110136283283) (lf 117110136283283)) (node (lf 129205167038635) (lf 12482723845) (lf 129205167038635) (lf 129205167038635)) (lf 97926681079912863791333380) (lf 123709890977997)) (node (node (lf 7969822186296669536392) (lf 3195163) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3557187619) (lf 12080021521) (lf 3557187619) (lf 3557187619)) (lf 8560262142083443769540) (lf 53332555735073)) (node (node (lf 14966579355) (lf 3162431) (lf 14966579355) (lf 14966579355)) (node (lf 136901614297257) (lf 125356405981236) (lf 136901614297257) (lf 136901614297257)) (lf 14966989007) (lf 128108474212521)))) (node (node (node (node (lf 1335431) (lf 131407546245323) (lf 1335431) (lf 1335431)) (node (lf 2885984291) (lf 3539273) (lf 2885984291) (lf 2885984291)) (node (lf 34638576115739) (lf 117660227125306) (lf 34638576115739) (lf 34638576115739)) (lf 123709085573321)) (node (node (lf 1433735) (lf 1076488969238724782) (lf 1433735) (lf 1433735)) (node (lf 8486322021408760414342) (lf 3457393) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 105015911309487) (lf 136904298930329)) (node (node (lf 84022336846697872777953286) (lf 3326211) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879686315) (lf 16912449541) (lf 11879686315) (lf 11879686315)) (lf 47834058006599) (lf 53332690034767)) (node (node (lf 120409073868947) (lf 3375401) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363446580124630417428) (lf 15704342545) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 129206375243971) (lf 106993846205060452603936802))) (node (node (node (lf 73735) (lf 59930565189677) (lf 73735) (lf 73735)) (node (lf 55528894275619) (lf 3490133) (lf 55528894275619) (lf 55528894275619)) (node (lf 1548349) (lf 16644636744) (lf 1548349) (lf 1548349)) (lf 1744981)) (node (node (lf 1543675923) (lf 16712016057) (lf 1543675923) (lf 1543675923)) (node (lf 92919941079177) (lf 3416479) (lf 92919941079177) (lf 92919941079177)) (lf 1548449) (lf 122610379350219)) (node (node (lf 7896026202252887867526) (lf 3326221) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228243499) (lf 12482723847) (lf 4228243499) (lf 4228243499)) (lf 127008023109831) (lf 105785658228184424395685918)) (node (node (lf 10805813403) (lf 3244337) (lf 10805813403) (lf 10805813403)) (node (lf 34638307581975) (lf 123155503644696) (lf 34638307581975) (lf 34638307581975)) (lf 7315497029) (lf 127558718357668))) (node (node (node (lf 7379454313395251101828) (lf 139104127590605) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 125906229469349) (lf 3342687) (lf 125906229469349) (lf 125906229469349)) (node (lf 139100906021045) (lf 128657222615126) (lf 139100906021045) (lf 139100906021045)) (lf 1761367)) (node (node (lf 29139004465171) (lf 2089087) (lf 29139004465171) (lf 29139004465171)) (node (lf 32438747504683) (lf 139269) (lf 32438747504683) (lf 32438747504683)) (lf 1663171) (lf 68725718605901)) (node (node (lf 88520954929301) (lf 3277077) (lf 88520954929301) (lf 88520954929301)) (node (lf 1450033) (lf 15704342535) (lf 1450033) (lf 1450033)) (lf 110514274869385) (lf 140202699579599)) (node (node (lf 4228112411) (lf 3211577) (lf 4228112411) (lf 4228112411)) (node (lf 31339772715033) (lf 126455112319016) (lf 31339772715033) (lf 31339772715033)) (lf 5436465223) (lf 1071984270166769830))) (node (node (node (lf 1417373) (lf 69826438324327) (lf 1417373) (lf 1417373)) (node (lf 56628540203047) (lf 3506533) (lf 56628540203047) (lf 56628540203047)) (node (lf 69823216705567) (lf 139653010145376) (lf 69823216705567) (lf 69823216705567)) (lf 123709622509781)) (node (node (lf 117110136348821) (lf 2089209) (lf 117110136348821) (lf 117110136348821)) (node (lf 129205167022243) (lf 14227767301) (lf 129205167022243) (lf 129205167022243)) (lf 125907571876035) (lf 121510733455517)) (node (node (lf 50029859676187) (lf 3440927) (lf 50029859676187) (lf 50029859676187)) (node (lf 3691405331) (lf 12482723857) (lf 3691405331) (lf 3691405331)) (lf 8560262142083443769480) (lf 12986944728738600452128)) (node (node (lf 8191210140627843104918) (lf 3350935) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16711622837) (lf 138550545711156) (lf 16711622837) (lf 16711622837)) (lf 16040714443) (lf 1049465172316979368)))) (node (node (node (node (lf 1597603) (lf 130857723322570) (lf 1597603) (lf 1597603)) (node (lf 3422871587) (lf 3260747) (lf 3422871587) (lf 3422871587)) (node (lf 11584834534455804051482) (lf 126456320278586) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1008921229322158224)) (node (node (lf 1695919) (lf 7449976881) (lf 1695919) (lf 1695919)) (node (lf 26940786663461) (lf 3359091) (lf 26940786663461) (lf 26940786663461)) (lf 140200551866527) (lf 9150593986187843240088)) (node (node (lf 87421443301523) (lf 3482023) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879686309) (lf 139271) (lf 11879686309) (lf 11879686309)) (lf 56630687948871) (lf 69825498701911)) (node (node (lf 1286173) (lf 3506473) (lf 1286173) (lf 1286173)) (node (lf 103915996881045) (lf 16912449553) (lf 103915996881045) (lf 103915996881045)) (lf 129207314800843) (lf 55531981545509))) (node (node (node (lf 1122439) (lf 7315693645) (lf 1122439) (lf 1122439)) (node (lf 55528894341157) (lf 3424599) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723570860077) (lf 119860995244116) (lf 68723570860077) (lf 68723570860077)) (lf 186923151433748)) (node (node (lf 3422740499) (lf 2072701) (lf 3422740499) (lf 3422740499)) (node (lf 128105521160359) (lf 3539325) (lf 128105521160359) (lf 128105521160359)) (lf 1597507) (lf 14967070923)) (node (node (lf 18143619768341) (lf 3260687) (lf 18143619768341) (lf 18143619768341)) (node (lf 7449600047) (lf 14227767303) (lf 7449600047) (lf 7449600047)) (lf 1646665) (lf 140202833862875)) (node (node (lf 10805813397) (lf 3391797) (lf 10805813397) (lf 10805813397)) (node (lf 11437260579666835849238) (lf 16644243480) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 13758980293) (lf 61029808365639))) (node (node (node (lf 237573) (lf 1135037413930401964) (lf 237573) (lf 237573)) (node (lf 8412526037914533249156) (lf 3473761) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12685058205) (lf 123159932829786) (lf 12685058205) (lf 12685058205)) (lf 188022797295638)) (node (node (lf 46731190542357) (lf 210015244501054) (lf 46731190542357) (lf 46731190542357)) (node (lf 58827831894059) (lf 10200743941) (lf 58827831894059) (lf 58827831894059)) (lf 55530236715075) (lf 53332555767837)) (node (node (lf 119307817394327) (lf 3277079) (lf 119307817394327) (lf 119307817394327)) (node (lf 3288703017) (lf 16912449543) (lf 3288703017) (lf 3288703017)) (lf 128107668906183) (lf 9371954918371161194654)) (node (node (lf 6375858207) (lf 3359035) (lf 6375858207) (lf 6375858207)) (node (lf 12416639157) (lf 139649252048936) (lf 12416639157) (lf 12416639157)) (lf 6375989323) (lf 136904835916005))) (node (node (node (lf 253969) (lf 69826438324271) (lf 253969) (lf 253969)) (node (lf 96218610196643) (lf 3424615) (lf 96218610196643) (lf 96218610196643)) (node (lf 11732696719070832541742) (lf 138553766936676) (lf 11732696719070832541742) (lf 11732696719070832541742)) (lf 123709622509721)) (node (node (lf 7822230220957683957892) (lf 2072801) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1417261) (lf 14630469637) (lf 1417261) (lf 1417261)) (lf 125907840344261) (lf 123709890928797)) (node (node (lf 50031738740763) (lf 3244321) (lf 50031738740763) (lf 50031738740763)) (node (lf 1482805) (lf 14227767313) (lf 1482805) (lf 1482805)) (lf 58829040083011) (lf 15101304993)) (node (node (lf 10625473221738958618640) (lf 3227973) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12416524441) (lf 116560447045686) (lf 12416524441) (lf 12416524441)) (lf 8781650092566125297862) (lf 61030211084387))))))
set_option maxRecDepth 524288 in
private def p2477157 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xac01383b91ac2272433c892515ee28bc3204d75805600a433e88f516363584458836b15ce35243f68b070f4a21b46b9ca710f8e35c648d8a7c9ac300a401383b9139224944de839715ce35243f68d61160d35be1ef83c89adb12441e44d6b932e0aba002c8630fa9000e0818005000604345758ae304ca2c4c1f783ca9ad3220c0464d3b9246271a4c9cac7122722cc48e8aa28827249456088dc876b118c03e4003800a2b8c132814703aa040c02f800300022b3c1da8aeb023a256c4af890b122625bc4c9818304f20cd469b8ae71626104c69d4d67956e26fc1cb4d3787c20f2a1dacafb000a2b8c1328147076a0edc5898d370fda1f9c5838b0b1ac31e146b04d65924228da6b1c02b00520094307854f141e246c53887a49ac300ac01487a51abf29bc4c8c925132135763208d5b94ea2a6451a4d59872e355e51b8d5594c6271269bc02b004e00942008d4d1616347c5798d3715ce352433e867911fa2c0c57b8d53962e183c36e854f0c8a35465078d4f956e28c26a6c02b004a22f433e868111ee2c0c5798b1b0c1e21b42a788dd1a97351c5064d37805600a40138025072e26fc48d8a0f1a6d35261fd88bc9a8f2b0c5604d4587e6350e2258d3d84ae0e8269bcd2f0a9534d63158afe9a671b344634a9f8f0a1e924c8ca9f1165104e4de892513be3494573836d07d60f342368d3508390e465558990800b104c132814703aa040c02f8ad7005200940008acf000a04345758b1307220acc4cb8999124a246c56089bf1a6e2bbc0c18d3312de0f3c2e9890b08da126c49d8b1b011a0cf446e4d379a4a34ec573439184ca2bac69b832f1a4a2b9c02f8ad700022b3c69e808d1276242c4b7818306da34d41c88d41883a34fe49289de9a6734cc1e74d3d8ba62b6456883eb079a123c24680a09a672b645688499092e0282002c265028e0754081805f005200940008acf000a2bac08e895b12ba242c487896f127a060c5898d2515ce34ec4df891b133234cc1594d3b86da34e60148027072d34ce1328d2515ce0db456b8acf065e023469a8391124a34cc69bc46d07d60f32690c5010af118f650a899e800b2bec13281d5076e09c41368b0b1626347c5798afb00be2b5c0158025000a2b3c690863c9a6b10f447e8b169a43348450689251a672b0447b8b1b1a5b21cc46e4d278a9628564908a149a47147c32d85e70f89346e4728a09947e2ab456349a98a621f6220dc93d08332aac504441383aa0cd468d8413083609940a3810300c2017c56b800300022b3c4d4818508322bac6918afb1a5a0e444928a3b153e349c046893b12162694172878d116534c628087b89a4f1c9c28f865a872300a401389bd0722349c5734d2d95d60cd41328ad70052009c0018acf161609f44c8890f127a02343938b131a4a2b9c1c889bd137e249448d8a3b141e34b43f2865b1a5f143c3ec4d2395d609940818029004e2c4c6928ae7072227144908a371a4534b66908af29a57143c3e24d238056009c691441980be075400083351a36106c20989a9030a0994086827108322c4a694c91b1462348e311864115ed106657d8b0b1a36106402f8ad7005600940028acf1a3e2bcc691863d811a24e449e8907121e25ec50485250a962834507892512362b0451882011a5200ac013876b0c4618f457b4d2380c2017c56b80031a4228344928ac11a460b944d1890712f6080438b8d289a4300ac0128d209a53237c68e4d2380560094302854f141a24945608869195e347647b8b1a93530cd4132810300c22b5c0018acf12da25bc4b989071216244c49d895b131e26a404682e51a3a2b9c6918aeb1a4f2c4c692c3e50795348e4bd8265021a09c457d8b0b1a4a2bcc02f8ad70056009410086070a9e28346918a109a4b347c5894d23924a24745608a9500be2b5c100860710d22294657882d163623cc58b4d1d84ca051c0158029004e00941c889bd137e249448d8a7b141e3474086827115f62c2c5898d1f15e634862a585d70a9d347e29887e50fb134760018001159e047413e851f0f1a21e43e24d1b80c2017c001800103060b8c4b98a8f135134661b6843d0725345e3c788b29a2b2b0c53d4d1389d21e92688c7850f45343e421884500d1343622e807c9a170cb41714d09898616ac2c484ef1a0f286455789fa9a0b1edc3da85cd0a0933de2fd8cf69a0722442fd80a09a030bdc4134cff8f0e20ac4074cfd85061f9c3ec4cfb8f0e20cc4064cf995662a165618a8499ef0d4c0504cf59586265a679c4d90c7533c608a8113195533be5db80e117d92a0654c8a8099db034431f4ceb845e1ee2674c91f14e9339e08683ba99cb13a431d4ce384e20ee2670ccdd1475337e48580db1212003266ec925145d336e3dc87b30fda096a65fc00d047e32fa66cc6330c62008266bc6f900f9335622d8cb299a7208441383270b8601f2668c93b199f01a4666c90b125d332e43287c6999324140064cc78b422092662c0db1987038c660c00d197f01a44828aaf125932f6557890499772b0c4e44cb994322abc5144cb78a1e196a65aca7b0f8932ce42a885300f932c6225842e995f11cc46e4cad89d230ba655c27504ee32a6006808d12122ac449d4ca79216329649d808c9947230c650c91d1571327e267881e993b18b4317802099370a0c3ec4c9985121f6264bc2490749) (ReplayFast.packedGroup 6 0x112c1d0494394ae246604689191285000e69a810d15d6040c00181471b89374e21e841e9b8b0f4401480271ba6375c573890111fa23dc6dc8b03162e2c6c577871f06da10f46e2839915ee26fc346891b15e6296c30787789baf374c6c3846d120223f447b8b03162e2c6c38f89631582249452c87790eea183c36e8af30d1a2bda6e9c3d1117a374c57383d915c6240447b87e70fda2c0c58d8b0b160e1c7c6eac86d1b7e372c46d4dd387a222f4568802b004a361c692846d069e349c48088f709522c0c58d83a112c6089c5608295124a1f945068dcc9a4f00ac0128da30fce2bcc6938b0a93bf29ec5618a0c800734d408680030206277a6e8c7150d59277e4ef8d9f92022c0a4efcaeb1ba222e447e88f71b722c5c58d8aef13be2b9c6b78d2508da09946cf89629ba32bac47e88f707d62c5c58d8db90e3e2bbc4ef8ae71ad622f24efc02906da10f468c89bd124a277c20f846d079135ae47b8b1b07d600a40128d6f1a4a11b4254826511be0e8456082b9124a35ac5714d3595f624840a38d349b6300ac01388fd162e1b743078db10c8928c65188ab714b534d60158027120223f447b8b03162e2c6c3118af70dba1914518891b14b634d43ba4dab941e36aa6e7c88111b5248657d81030056009c48088fd11ee2c0c58b8b1b124219e43408af715e61b7430786451462246c52d87711a6b1c6469a49218056009c012892115e6183c3118af70dba1914518891b141e296c2a387710a1e1c4c33a4921805600a4013862315ee1b743228a33146e24744908ab9138a230c41e8b070fd622f41f583f715d62b9c1b583969b9b36a457949a187ca22f2485c90b1b7d248e49189a093372ab44cd4dcb9a8e29ba6e4cd1d118d371e39188e28007000c5894dbf805600a454f4d858a021eca02fc4911add000e02f810d15d6040c001846d1b09347665089c08007000c68e4d279b7e146c6938a829b8b1b746d68d6292df32845194003800625bc02f4dc390da37063c287c49b7f099414487f10fda2c2c5798b070a3636f63c287c892df25bc1e8802b0052240447e8b03162e1c7c46f8ac1124a296453787790eea183c36e8af315ee1a3445e87eb160e20f43d44dbb8f0a21b43e3496f804e00940aa8961124a2b044b74db9890a0f226d3c2890fa935a624d842e92df240447b8b031636258e38f88de921729c44cc48e18a621f4a02fc05f03aa00045678da7075604744ad890b12de06140c1800302062c4c470846d081a361c573896307b22b8c6b48b0b120223f447b8b03162e2c6c38c86cd10da1dd46dbc8db1b6b351c52c49638052009c01281550736243e6d7896291c32c4c02f81d500022b3c6d383ab023a256c485896f030a2574487893d000623826d9c34f014136c6519877b15af247452e48e195ae2b3c48088fd11ee2c0c58b8b1b0e321b343ba8a59124a2b04470887310ea02326d6ca37118e248455e4cdd99ba2b026d3cafb000607545758da7075e36b22edc5db11b527a64f484489b1700a401287f11b1536b66d68b129b5f2adc4df4dad80be2b5c013802500022b3c48088f716062c6c23c8473030625bc485893b011a1c8c6c08ac1124a25840aa4dab805600946d4c60f0a9d29c655b8a709b4f000c6d38b1b11ee2c4a4b4ca6312d1369e01580271626240447e8b03162e188c57b86dd0c8a28bc5188a33124a246c48e8ac114b62ae446e877b113a230a4b6caaf12d936961388b0a9b471fc46a44d9b811a061449d83b3956225ba001c103028e000c1d9810d1b353686228842e9b372bac6ca8b031b3611b42488b1b0e3e2c4c47e8b1711be367e5608925132e26f453783eb090a2bbc2548029004a34645738d250742362c014828904ae2c2c5838d9d907a34426cdcaeb1b0a2c4a6ccc3c91b2f12cc2174d9592022c4a6c9c65b0bca236a6c8c9251582237a6c7c73d0b3e1b126c6c457085d362e1578ae29b13095c3f787b49b0f0f941e4499d923e26723b5c85900f90ece3b5846d02062c4c1d98aeb1b0b0fac1e443b388da051c0ea817500be2b5c014802700022b3c1d988f7163611cc23c8aef030632c44b6896f15ce241c485839712f624ec4de8201011a24943918ac11b01360e36e86449b0321cc46d4d7f924a2b0446d4cf5956e2ad23b5cafb1626000c0a381d502ea040c02f8001159e1dac575811d12b2256c4ae89071216243c4bd896f127a060c67a81849af719e445e4d6987de35da67ac029004e00946b48ae319ea2c2c6bd8ae706da0e5c6bec9bf123626641574d7b95a2008c692828f193933d657188f719ea2c6a694c4a9074133d601480251a520abc67a8ac09ad30fbc6b48b0b1aef0a241e54d6980be2b5c0148027159e23dc58d82010e3235dc573836d072e26f44928ac111ca22046b44d7795a2008c6928d75850232726b1c02b004e1902694c86d11b91dae3b58d2915c5358633c8d538fbe22f2694c02b0052009c01282af1a5226623b5cd6115ce00ac01380250ed62c2c3f38d490cfa19e43408b0315ee2bcc47e8d529ac300a4013836b072e0ee46a6ccbb13791dae6ba8b03080235dc58d876b11620dac1b98ae715de112c1d08d4d04ae1fc45838d6315e51dae6ba8b030056009c1dc8d611392273433c8925123a2bdc5178ac70c8a1dac46f4d779aee0dac1b98ae715de35e62458cb09aef)) (q (ReplayFast.packedGroup 6 0x2a045204f1d91fa01ac0378f150e1d3c4e4618f1315713c6e14187d49e3311b41e34f178fbe1f5278ac90117393c4e5568a3f0cb534863f58d209e23219c7698e749a4302cc0568d209e1f2b244568f0d95322a5a785c51b1e13183c2a24f078fc23612782c7151e07146c7508edd0cb5355612b87e30f6d28de51b8d5507293c064158e649dff21b428d8efd9bca236a31ac01b003e18d277dc7e30f653be61dd8cf1077124f649e808c9def146c3304ef5811a24fc547898103fd3bce3bd8a6194c62982778c82d11853bbe2b88b7c9ddb33e4407491b92362ad44614eeb815e02b41fe86911d993ba608186629b9337241c94a3b8cb6249651d89251dcf2acc4634ee59dba1dd2771c8f717393b8621e88c69dbf10dc4634edd9ad6296276dc271077932f60068cbd12f53b6674b87ca9daf34545594ed591621f1a769c8a51da32b04767cac315213b3607a81729d97349c4634ec99a4e236a763c48516f13b163ba88c71d8733d452d4ec187d622f275fc0af015a04a475ec3f102e13aee432878d0f893ae60ba86ac9d6f08f46884eb590da236a48eca7f123a3ace56388da9d630a7c4534eaf8fbe226a756c8290f41106e20d808c9d5702cc0568ea98a621f9434085769d4f1a0445e4ea581c20e5a751c2710f8d3a8630787709d3f0fc45b44d7184e222cc3e38d7115413a761dc8e9b958e3a6655689cc9d2f2b1c74acaad14fd3a4e0948e9187d205c2747c0d10c853a360358add025204bc07d4e8b83521dd2744ca4314c62742743ca3d156e2a82742c51b09d23a0e32d8ce10c75377e6ef863e9d03043432f4e7f811e2c9406681349cfb01ac56e80c901fd39ee5178e79821a249451d865e9cef0e546b589bc9ceb219c46d4e7388da237a496c0690b1228644964e71851e1f72737c28f0fb139b643388db1cd72b044928e6994de1e8a733c8fd173939963c387a29cc738542748d5c9cc334945ba4e5f90ee1f1272ec8671cad396e48e8a730f4539665d28e578e3e236a72ac6dd0c7e394e4b788ca994332845394e5191ee2e92727c3e50741393630788a49c97183c4574e498a361f22723c8770f8d391627387a09c871b744614e4190521b1c46a4e3f88c20e9a71ec623170938ee41988c49c7309c43e44e3781a2190241ac787106a13ac3d04e3581a20e92719cb2115b2028c06a80df198138c61b988b29c5f10dc1d04e2d90c61f4a715c7871c5320ac3d0490995622422668ccd10119389e2878e25821a19824efc9df0a8932d628d860f114a2a445618cb49c470fec1684e2181ba0e5270fc0e10c81387613287c69c371fa43e94e19925a01a270bc0e10c7d385627487a0994f329c4974cc99aba1e82483c9071991384e28d865a9c232af46b2863e9c1f03841ca4d5b89d21e846ad863a9c1b0b6c17086ad0d5605ec0c085870b02330265cccb90b1128665578a189c17133c2df850a8787089c1e183a49c13231c5598925158232ba703c3e71c0b0a2416743b588ca0ed2701c5c90b8a1eca700c28d0fb137fe1f383c69bfb172c2824dfb98da19f46294df99bee30bc33e8c2a9bef1a043498c509beb172c2854df387b201240aa4df198ba19e46264def8e32319a66bc6fb19ad37b61ff820f02e137ae23083a29bbb14bc3e94dab9b5626fa6ecc27f0599375614083ca94272a645094dcd8e8636c629686749b4b20a43d94d9f84ca1f726b9c28f07952b8e38a877494eb140432a495988e6258a48fc2650fa9242e4928a3b0cb5046e4858b1302360f44081802b0052009c0128959120223f447b8b03162e2c6c5718aeb1b722bbc1b6843d073226fc4e1891b123e283c53a8d9f1b992b8e1e98d7315c525661e8800315be240447e88f716062c5c58d895915f61c7c6d288bc92b30f444ac4d679186349e6a38ab292b3000c56f83db8d0a22f208dcae712160f44589800315be040c56c8ad10046359c45a811b120223dc6d88b0316362bac38f8d871a4a375469384b100ae05c208dcb1312160f445738d67000600045678db102360f6c4ac8aaf13a936c647b8b1b12022c0c45a83d100062b7c0818ad915a2008c1d78d731b621f946cf8ddd1615367e3f587e51bb1359e0018adf117a1a5c3428b0315f623f447b8b1716361c7c6d24921905222aa485cb131242367c6f5890b15ce000c56f810311fa23dc58b8b1b0e3e369438f802b0052009445e8dd515e6359c3078aeb0a9e36e45078aef123626fc68c4dd58fd61f945838dd5161536ae55b8998924324845894d678052009c1b58d671b5537ae001840315bd37a628d8de78e3e258c6f2ca090cb5378e5568a3e9bbf338432d4d6b958628ea485c92100062b7c1fe810315b22b44011890111fa23dc5818b1716361c7c6d288bd1ad62bac6ef8ae3121636c6579805702e205bc0fc80f51b622bda6f0ccdd11b53696348869915ee2bcc6b186dd15af183c5198ad70ee1242e3f28da51215377e3f687e71b462c1c5858af31b7e29c46d54d738fda1f9c6ef8b0716160edc3c2886d1ae636fa6c5cd1514dd242e3f587e51216362a6eccdd91615377e3f687e7160e2c2c6df8ddd90da29d446e891f1591376e0fc817092172c2c4858b068007000c5894dd99b7e2c1a6ebc08d08fa27c649f8a8f13e127ae55889ea9b8b1e346c1c51b0f89176e2ec85da9a6b00ac0138d8294af) (ReplayFast.packedGroup 6 0x2abc4578927152a012c7dbcaad142215327cec021019e10ba7c9c44b074613547c94f739f3a229264ecfb7080204e46148d7517fe23dc47e8901189a312c620860f1f922f9c1b58fd70d0a22d47b98c9d18893f5e7eb88bd0fce31127e0ce751f77349c7784c9d96822e0457c813900aa3eec25a8c9d059d3eee5c08139185231043078fbb06ae3f044564f7397ce2ffc1b58c290c1e2d045c08af91fae1a1445a80551f8222b44528357107a0b447b98c429f832a445618ac111b61c647e04fd79fae310c7ecc7ed11793f5e41e8785114a244c54a4fc991fa312c4808c4108022d0457c8d4314ae0924621883d114a2a4c55b8ab511863e863668fa09f6f218c5a08af911ee31344368c450fce1f5464ec283193928062608a00921324240064a01914e22941b085af137213b452a8a00827304e42008c489f671b347784fb1831210ba666c36100d233344da49ff955627fa68bc331065e0ee24fec2f50859273e55889fc939320ac62347db845209822b4c05102d104e609c8d7517fe3ecc3ed89cf188615a4624476f845610b22b4cd4317ce1fbc25d83570a7e23dc47e8901138e22f46268c4b18822ec43b789c9058215a43db476f856a1dbc551c8290f6927263f78b7f15ee2cfc166822f154631143ea87d910c6154c6d289c895470f54086871f06d621b472b8ac7155a27044e68a3f15460e5c1de83bb0cc6345c069847b0a3e32aa4e7c7db027235d45ff8fb31f92273c6244f939f6e00826a6c86313a7143c3e949cf89760d5c29f829d11ee23f44808c4d189631047d8883d188a271c5d8876f000a272672b89619da2229a3b7c10d06ae0a745bf8af7167e099415a8a5717ce0dac1ea83bd1396273c4b08ab715322ad454b88c30ede22ba4e3c0510d3205c24dfc6cd11851f6e6ba8bff1f662e0457c8fd91a862f9c7eb843708a2113c2268c4b00fa13fc624836b0fde23dc48088bd189a310434c8bb1021a0f544e485610fb6099415b83bd0f76272c4148fd08fb71c7c1b582c9045e0e4c4e389bf13f22adc5228acd1396198c72b83bd0f86218c3ed49c986d60b44167822f04ca0e4c6a683bc8fb71f6c6224961821a1c7c4e489d3158627e452c8961159a1de40a98e571f06181c02788751f253f667d98fc91fae10dc225845117ce312c7ec8c489fb704345d84fd99aea2ffc1b58c431f9e2ec441e810d07aa231455c8aad138227341c983bd045e09941644fd798923f245c089011f9e3eea7eaca091d013f4e0288578827335d409c87ef1f6631245a08657117a1a6406681369f6b349c4624139827212d45a08fb30cae35d47928fb5027504e67e48fb30cae04e46244fd1956e2ad446241399886040c6ba8bff16822be447e8c4b107a3f3c5d881370272006c06581e5196212f45f38437089a0dac1ea88c504c22ae41648aad04ca27341de4fcf8d3222f27e6c31908593ec64368b7f15ee23f44808c4b188220f472b8ac7158a2b247d88aad156e2a644ff8a7314fe2ad454b8aab1a2236ec46288a7136e09dc18783609f9722144774fc98fe231227e3c2750f221f1a4f8c6190f0512064378871011a27c42404fc58e323f0e43b88da9f8318ac61f4fbf85de10c27dec2f708593eee2178faf09793ee63f888bc9f6f031c2174fb583d610ba7d9cc491f4e30f27c7c50f1f1d3ec64368785158e2b245568a9914e629fc54b87a11b8622942d784c109d93ebe0f181b704213e3e30085709aeb35d461e83e71b72312447b8c4d02060f9c4808f8f18823eb65638fab8e3e3ea65568a3f0cbd3b3e4528a7b9d9e29ea7d3c7f11d4d3e964808c409aeb0f9c1e38b4115f235d27d1c7ef0f653e8666c8c3e9f3f229c7cec8c51f3733d45494f9989fe1eca7cbc435085a06ec6694f95889612f27c9c08d1ece249a42ec84d1041216e42d807b10b928165578a049f231e8c3d4878909d93e3e48088f71882313472b896310da11b46228f8d85120f1a7c5caad14fe1f1a7c4c37308e6107a7c3c28f079d3e1629787d89e672ae452e86e31e66231a7c1c47b0e66237a7c0ced3195d1c0e383870500f91c06380870300f93dfe38e87791efb175c32d4f7b896612a41e34f798c1e219441688a49eef0e941d081c301f53dd624781250791341668280330f6d3dce018824b1939356e3c28d5a95432a844594f7184961ed27b7cd510a9536ce0218db29edb0db41b58bfa9ed722cc3d08ce915493da65ae80a08b4b1b1426b85a49d0f1e143c38c829c6338c47438e809ecf2abc49c4f65899e16927b1cc670d1a30b26c5c7c51b161e827b0c8b31d0e196a7afc08d022e24fc547895e9ebb0db41c94f5b89360f3a7accf1f0cb53d5e27485451eab354431d4f1d91fa3c727a9c36b19cd3d466b38e569e9f20cc4614f4d9052230a7a5c7a11947328c5394f399e721f12777c0b3015a143c28d8eee9e930e743db4f3f90da394278ec9011e3a01ac0378f3e9a431a346904f47907a3d1a519caad14653d1e2748f458c763d0e6518a329e832ae44614f3f8c4a1c4248dc8a512362a4a79ecaad14e5259655689649e5b3cb45644f3b907a370c79cced711853cde55c8f35955a2842799c1ab0ee93cc63c688771d453cbe4fc89d29e5b2a043e24f2b8f0a20f470a4f29907a230a793c3ff09793c96065842e9e3b3c745ce4f238a363c8632d87c51e3f))) (q (q (ReplayFast.packedGroup 6 0x26224aecaab12b92556555895492572aac495479795621e5a50dcab11435269655889a4930f2ac44c349539562254a4bbcaaf12ed27be55789ee93472abc4d1498d955e26324a4caad1291289655b8aa081872adc06149f9956e29224f0cab713c124fe561893e93cf2b0c523434193f20d0218ac9f9062925164fc8944937727e44f3496b93f225aa0f0ca6303c106d653181b49283298c4a049b194c629324d7ca63148517a654c85e88b772a642dd494b9532252a459caa9116526b655388b292f32a94459479794ce1e5a4bbca650f2d25d65368796929f29a43cb494d94d61e5a2f4ca270bd116ee51285ba86fb26ec1be434193620d0218ac9af0629252e4d6831483c325e40f0494792ee07820dac9750369030e4a380c2929325240614945929e030a4a0c94d018524fe4a280c2926f252c061408d92820232499c93f011901a649b8068926324c40344917926601a2006c9170019245648a800c92232444006490d921a0032240c86d0901362e3c28d8a99e300e46784cab807632aa482c029120940164328dc49b33126c6cc4f858fc23e124e3c405138d400e1f48f749a0701146814119807204620ffc0a703fd0806053820081cb009c072436181520d82122c029048909060148240848700a4121411d8072047208bc039022d09ee01d827a84f300ec13c427d807609f2290c03d0a41149601e85248a4700f429144ef805613ba684c02b1a1113b601584ec89e300ac278461181561842026c0250099012e012804a809f00940274faf8fd63a9a3edc3190fb53e861fb8a569d7f1a1475f4dfd806637f26fac0331be9187e059861e8a7b011429e4539808a14e229dc0450a751426019850880af00fc02b46218166188230ec0b30c39186e059861a81f300bc07c40fd805e03f207dc02f01f503fe01780fe86d302c41b44053807e014a02ac03f00a9342e1808d0a842302bc1084cf7808a33da099c041026504d60208134826f010409b429980860a62149c043052504ee020813a8a0b00cc2824101805e0402131c03104c50a5e02182968537010c14d429580860a52285c0330a15141e01985068a1b00cc28642618062098212ec03104b9097e018825e84b700c412d4f65815e3eba705c5bf1ec9350e0198e0a920b1e143c78791001a090c4828aaf130934be42787b499b301440b84ca78c2615c255ac5370fb92a5e2a088a4827304e46244a7f877228fe74d88dc939b167c443881e8273273409c84ad090a2ffc2458c4d16822e042438489014211b45bf8af7167e23f44808c4b188229fc6a18be7194e2ab451f8a9711ba2b1455b8ab520061f9c5a08af90fa633f44438c471f423bc254bc139090a2ffc5a08b81090e1224050848b189a27343f388fd1202310453f84ad117a350c5f38a97096212a457c886310ce38b43ea8c470be614dc2998283104e3fc434e802119b210ac177807d0e12039c0e44ca795722b1c65388dc952f14bc7168d2e94ff240462081390916313425688fd189612145ff89cd0fce2d045c08487091202842368c43107a29fc614860f152e2ab451f90051da62372802ce2d2007143c29b8c3d0e3e196a54bca95158e22944b18e2d0a6e30f253fc7e708da3a9c61e871f12c62b1c5568a3f117a1a64539ce81176127364e68c489423167c2ff4a0185de20924e6cc45027212b4257848517fe122c626848708da0a745a08b7f15ee23f44808c4b188221b446e8ac7158a2b245568ab7153229cc4e68a1114fe2ad454b8a0118861fb46a188bd17ce400c614860f114a20a43d987b509b2092c2a7829b008e0b3a801c36b1d4e1a6461e8bb107aa339a500c86d1b761e1441e8d111b8609dc45287a1118a0c3c3078a00a00336d43bc4a8b95322a2a7ffc7130f053ff623c88dc9ff701440b94d2f86d61a0434c8c3d17621c7c72b810d07aa2b1c55689cd147e0ef433182651a5d3fe612a82d09fef20643da4ff589fe1eda4e0caad13813fce3948c3e9fcb09543da4a87956e2a1a49dc71f1f9124be7f4887d011a24ec558892f1fca20ec41c80689fe3213c40f85bf0f653fbe0f7842e9a1f0bbc2164ca790e621d46878fe1194e3f927b3cf670119343e7f08fe91a1d3fb618e82fa827304e46244feb8a9a153c26084f09fd31b8c7f3c445118d3f9646288c3088a110c37080689fc70cfc19e83b89fc311ec7efc72511bd343e6538d0e9fbb1c7c74040dd81ba11141ca4fd788f233427c9c1b1072935d6114842c926b01a452a8934993b1ca432d4ac1838a1e0a51dc82d118924e63668c3e9183183c7698e5682972a5c54c8a5e827335d45ff8c9d187a100409c8c29053a2dfc57b8b3f11ee23f44808c4d18963104307871f1272395c5638ac915822ab454c8ac31382284454b8a59114a1dc4414883d0dc623046218d0f1a861fb43da87b3125e2f9c11784d915620dac1cc854f12520e4c0a5804a927323dc6268c9d187a2404620871f027230a46ba8bff08020a745a08af910c621d4436887310ce311462387e70fa61f542878265050e0a0c7c98be71f922ec451d89389f930dac08683d5077a3a243314a3b91ee31344808c410e3e23f4625843716822be466c8c3f0d9a28ea7ceccf5147924e64808c410c1e2d045bf8af7167e2e0457c8f9d027a143c29984d30142207c0e582051052023425e893906ae) (ReplayFast.packedGroup 6 0x203c2d68814a1ff367c15750fd87662694172842121f702e40c250f990a21ee287bc0490a9d43d641f860d114943ce0ff8776a1e308f43d44d9b8672366a876d0ed083d43be4338caea1db26ec56650eb8fbe43a64368c6ea0c708f483150e78d920db41ac8e17046208e45178d4f13ce264452d86ad0d561dc40bd8181099616a466050e58dbe1b6c66750bd86da42f2871c86d195d43865098966a1bf355c3224d598d920db41ec80e11c2e28bc51c89e71a761ab42068394900b0f641acc0e11ab2385a18ac4cb158a27e45668e0d0f2a16042c288051212241c70c8ca5087208e41ac8314a1bb132c3c3878b121200344be8a2303fe1ddc2d485d50b15436e36d8608997b32f40ff50d9825205b286bc32f1ecd4356024893d0a9a153c20c90d389821492788c82b0c1e3c42868c60f10ce2292867cb9316a63342866c1ff0ef5432e3c68a24a19309bc1358ca8a18f18043b850c58d9618263048770a18708bc3da50c18f6e1ecc192825aa17f04a41e450bd887208e41c950bb85660ac410a827ca17328144fd50b787d62ff285ac60f186942ce48986ab0d5a426c3c785a90baa05ec2c58a191c3142c630790a0a1032b1c5658a331bc6420448950af946218ea856ca610ee142ae4368db71d4142a63208397214f136411787b6a14b3b7475050a39412236a791c78d1e4542863ef87eb1865427e1e98ce2a13b11cc1dd509b8f1a21dc84cca25212f2b1446d50958bf614e2844c7df0fa525460068907141625442918ea10d9e1b2c84482391c31424e1ae88aca12311dc23a8cd0a11f0dcc4c9508d83023302845c90912b6045a844c36d0d9e1b2c70c843907323d7405b83d901c9421e307854ca10b00f423a88db0bca106c29150838156029c3bc4b899712006400a8017148d4206530865b20e61dc283fc4ef20fb003450150738992175c31f863b01b615042d79072a0f70db4512507993ce2a14706880ea0ab41540c15077839e02f40d08182a0eb1e143c59066a0e713bc4fd8a05120e1e44291507188ea3d7a837c95d127941b64c99014a0cb1e2c3c48785007a18ec31f84e901b64192835c1ff20d3245c4c04a1f83fe162c50f8980a0cf00f42ee90658a460034505506386da353c6d78a25072e3d743c4878b01c6036c21c89071c32418636d905f89d618ea82ecbeb0e2a2fa282dc6c90c7d41664bd81fea0af1b243b887750bb624cc4c081ff034206a4356863f1466292a82ac3b31949414e50d858aa0a31034356504fa09e414462f872918a1414638c871f189d413e63b8c5d0e2a31aa826c3730771412e63986cd18cd41263ab87590031411e2f785f90aed3e5e17b8f96a08b2c4c6398b5b17362efc3ba877103fa07ec821c60d0c0e3342820cc5718aa2194407503f81ee40f622f83a2a077405462e5039821a198a81bcc0b1066301a81acc770d9a31aa819c5030f7140c61a68351045940be14687dca05b30346119015192540ae04f85f5104e2b0c17c502997763de45d75027975a40545d550258bf214f2723c78d1c8d408e63886cd18c9407680e8c8f10663202810d0151cea302a80fc8651019407664790171901406e74388330f4140665358a55202f1e1c3d0501588e6237a809c60f00921532808c5fd1136403e04d87628ebf00c401783a48eb71d7c04e875aa01b026404a8762a01707cc09a500989fa15c2803c1f302753686056805696cb20b441e8c7a96c32c545ce807c96bb2f6c6118bf5164a31f25a8cb4516a220f45accc6d0d9a31825a6cc4f0d9a3142557caaf169a230a5aac12f07912d465a28b4d918a10f45f686cd17d50c861b48321062e20825a4ca470d9a2a625a2cee1118620f45f74b25887a20f45928b419a3a231259ec07903312ce602280430fb92cd63c28a249663207c5618860965b3034547822b078d2ca63dc8ab784522ada592c23d1a312c8e6f18e1296230e941d1832304b92abe55788c296031a3456ec7e511792b563468ad18fd622f2561c81f063a209a55bc31904b52ac664f85030b46207a557cc1b0d9a3062556c23b1a212aae3bb814b115d008657e8020954f2be45534aa595da2a92550cb1915412a665828a98951f2c545474a6d963a29b2535cb1114d529a657a8a6894cf2ba45334a6595c22992531cb0d14c529565848a54949b2b945264a4995e22922523cb01148d2aa62428da081432b740504a4395ba290a513cadb144d00fe016803e806b2b4c01a49f7804627da3edc0310fb5015e016805680a700b40294055805a0152026c0a50099012e052804a809f0294027404d806e0132025c0370095013e01b804e81432b5405040198032028200bc0170141005600a80a080432d140104aa796820082552cb3500412a865b0802095332d340104a8f96ba0082536cb65004129ae5ac802094d32cf40104a6796620082532cb290041298e5aa802094ab2d440104a4d965a0082524cb390041291e5a4802094872c940104a279646008204bc0970041025604a8020808b011401040438086008201fc03f004100d601a802093ef2b44010409981320082020c041004101a64fb8068801b27dc00649f593ee27d2046ca550119245652a891494432954510498394aa260a499ca8f1265245e547891692232a3c4884a1f951e287a4a7caab129d2436555890c93b32aac4ec49899556)) (q (ReplayFast.packedGroup 6 0x8e41af90bd138626f48e6899d1ad6197c0a282b2a3d70db40fe91cd1c4147a662c813d11be2d6c5cd88db10e646b44368b1308ea11dc8218ccf0d96411452e8a5b1e6a378c48989f90cb61aac26490850b5643da8f3c0490a9543ce82190f2a3cb0a443ee51e38992196a8f0c1b9018e03e28efc62518cd47763128bd0a10f00f401b90871675476e8eb827ca3b3188c62d4f9386da3e4a8ebc62523ab188c827427d84fa31ca88fd11f000e1e5a8e9c7e111c1474639890578c56314213ec27d1bde2f6c82b8c4911be356463350579892415c8dfc6c918cd415e46f847508ee236c1b68c6716b62e6c73a8873235a201650d905714ba296c519891313f218ec35584c50b56162a13ec80522722f6c8df827d1891446e42688d484fb0f6446f847508ee236c80a86a306da1b7c6488b1316b62e6c73a887310da322c652893d076643941c8843904720d7c85e89c3137a267469f911b08420614003827ca237218c1698821109a446c63e51bfa37e31227c9c43b1f25473e0ff90430ef146fe46d886311be11d423b90150d460db436f8c9116262d6c5cd8e7510e6322c6528933076643944c0862b087208e40ff8c59239a0e6406d818520e2197c51e89e1144a108489782d3237d473646d886d11be11dc4de89c51ad62644530865b0ef213243079084a397439465251c9934a0b928e3c50f0a9947163158b82a05b18ac5a148058812201489c902ca36b0b942114805a36a44e45ed8c4907b2237c23a88db06da03848de8b5b10e646b48e282391009471658983d901c246f409e904514ba28cc89451c384620e5a8e0c84d0f7138861b6843b1c4146fe410884d18f946f605580a7014a1dec0aa896514b946ee5198e16a3730a943e551b7a0e2197a8dad13918922e6c46d886311be11d423b83ab19222c545ce8b5b1cea21cc6458f6712f646d45198de3228241c48b1c62b22c546d61b689e314ba1dd40ff819f0876068465991b388420b4c41050cda08643328d8c43f118a0c1c20e51af90ea424a8d6c47708ea329284ec373213946ae46f847508ee231c4618771222e10fc2d98cd0a3532dc400a8019002e299a8d3c1cf03fd46968268be0a34704fc3ba51a18afa1aaa8cfc5fb1135287e26587750ee207fc2ea897b143e1e54483519d99ea3b8250fc63b0eea1dc42d78a1e92731b7449c519b93c246228ccd083222e1dd482ccf67035241628cbc719222e1dc46528ccf0b521aaa8cac3e9217d464e36687191dc2349c46f4b1f8b16288c0348b1f001946460ea80bd0309463e30185170a9946360ef871d1949462e0eb9152a31302e42108a25066e201a6a0c36d087a3b8446285b91a821ba40d381b1083e0e544e089e2a30f0db421e8ee1118a16e46d586e9035a06c406e890f02a91ba6374891714a136ae11c90bd061a36ac1595185802e29328c1c08705c946061cc80b901c945fe00b8a8ea2fb45540c281d50cbd45ee7f48d1d01b9366e391872506da10f48bd8ab91566270469f8d47072a107c20e88dd01a6366a8bdc7230e4a0db421e8ee1118a1b846a08ccf194a21d446e8ac7158a27044f09153083d35061b68d408c131b843045179994223128bbc0b70cbd45d611c8398a2e725f465281ff22e3180c3bc516f96662cec5a783eb15a915fe23a847706da10f439188d9127a32944868ccf21fa15fc41c8793101945b639191170bb61b848358778900f201c172516b804e00940018150925f18ac61e480395723b84370843d118a3fa456389e308ea11dc1b68d391eba42f449791530462386459f84211346188c1728b431006395a8b4c12902dd459e38f91658c4631628b1c65f18b145863128b7ea2bf153c5bd515d938a25a40a8515b8c4a3122497cac713c63b843708fe908ea11dc1b6843d1eba42f48a98231199e24d42108ca513561c8c172892f11b545667ae90bd22af08c46605155817a197a13ec27d0555454e1b690bd072a245c05c89730309120e24181df130707443ba44838c7e038c31d84c522820db42418337084206144b8896d12ba24344bd81170f1607fc33090730ef5120e24189f3130602347bfc1ff1efd45462728c3aa29f0db455c8ab31382244c69f841f083a089440582e500c608e40c2914d81b60e628a3c36d087a452c6968ac7158a270467a89e1220a42f4770841f0dca451c4b68e18a2970db421e89331ece25cc8a58ee1118a1b943738e191a8342f41838d411379452e1b68ab91566270469f9147083d45260718398a28f0db48828395228b036c0c2514381c618fa8a0c0db0c7d44fe54089789b271cc46c9513d8bca196a6f2c7311bca373a89dc2e5084144e638f91378c56316288bc723222d44d68218770a26721b45f8513190ce2fca897c78b0f122422896c71f0cbd44ae4338c70a253439470b5127a11214d4682512584560be2838c47720e1448e51b863e9cd3264473451218c562f3a88fc919127a282c4ae811701b6148c2748640a23b029405482b2a23726443c5878504fa0d7c155506f8776303219ec333067a0aaa270c4e10c753f8e1dd8fe320de046288cc63b09b21ee288bc5db0ee1445652d8ea0a2272dd45b48ebf1709444627487a8a21f219c63d510d88060fac5d5510ba10641ac3ba5109914e22941ae9042a20f1e4c489510586da10ec0718394a207006400a8042a203) (ReplayFast.packedGroup 6 0x11dc23a8c0f143e218c439886d194a24cc6438981163230e46d5862b18b6459452e8a331bc6244c32f865b20e2132488f4b1997422c643f287d30faa14ac297828f05222a846acd10302560f22402c36d11be236c73a847708ea356443988051949470e1e983baa34f281c290517582521a140b84add8d322b7275ec1290d0a3af28b3c4c90a4545963078779035a07fa873c60f1159376e87b854d09ba14926d5c60f00920f6446d8873235a36ac4e08f351c42139487b4dab8c1e297454a8ea121ca0d7c6d588ae92a318948b28c690e3205144a88bc10d22100c8738ac71596378c53091671b4230e430791d90cbe1de40818ddaa2cf439c56381450c4a459463489511782100c1b69166a1cf0514312916518d225445e084030e322c5c5cf8b5f0c6e236c4368623190e316c5808c39239a293c0d689e714b1254638c8b17173e2d7c31b90e7158e2b2c4e08f351bc629848ba8c390092183c87b854d0c4618a431384c118b62a8428d918f0cbe084c0838950a2eb3a641ec836d22ea11cc1dd810d23b145d650f916796022b54643916718fd439e1ec8719162e2e7c5af8637202a237c46d8a1f08ee11d4431887310da24648d68c8714062c0461c80490c1e45d471089c3133a284c2a690e71fd538861ec8e21217a333a8bac049218a297479a90f70a9a139c287908918fd459e3c28912a2cb23f40a251638ef2431489cc1fb19a143fe2f6861ca1cf143c11e90fe966b2cd463f4cbd8e3e32f2859ca9f18fd37be1b6843922e932f63158c5a943f0fac18ac8fd181d099e8cc863e828b051445f8902828b31cc0a2826717b6324465e83d107b20c5438f91371bdd0c56624831516b62c4c5658a61158a27e45638a3306da42cc63386c9144a293c35586ad228205fc50f50b3990a2d6c5ce8b1516262b1c6f18ac50c56316432d8a252136146c3c28c8b186e31f4840884d0d8e446c1da84ff0b323a2e3dc8ab710490c566248b9b16b62c4c5ed8acb14c22b144fc836d1d16319c3648a25149e1aac3568ea10af606040bf8c37062a43746458c7d109a20943f09063956e1ed2745c7bd0d4618ac6248ac714663a2c7bfc6df22853a2e5df8c4917362d6c5898bdb1596298456289e1158e378c4e0836d18b2196c32f8a250992040c7bf8e8b076646448318439047210841cc82d919bd418e87290449eff14fc3078da10d36376c3bc4cbd84ce05146248b9b16b62c4c6488bdb1596298456289f9158e2704519836d220a32f46f78c670d92439c51286ab0d5a15ec0c0817f062a43746458c7d109a209455b9118997b05141338c9122722f6c62486a3197a32143158c5906da2b1c4e091051efe42f45cd8b5b16262b2c5308ac513c2378c32d865f20c6426c28f904518fa322c36386db21ca446c70c91ad086e25b48c8841e9eff2b1c4e08a3301c20e541cb8437047a31f470b909b0d8e446c6454cbd97b631241b68cbd18922f6c56389c1220a42f45cd8b13159629846f18f7f186e3a8430790e50ef225f40ff81cf22c53dfe3de8ac71382441485e8b9b16b62c4c562836d0a7e18ac62c9063158e378c562865b2102289487284c91d1725f45038f7f0a4532f65648f0d158e270451980e1072e08bc11e8c7d0c8213643db87b90fc220a44268c3721a2322a133d16704cd1b2e30790f684cf05145648f0d158e27041b6862517b6324458a8b9d18ce099c5df8e8b190a1b2c43682ff087208e41af8703073222b445380d10c1e210461b8c7d0d1e29d2365cb9b16b62c4c6488ac91e1a2b144fc89e110da426c5128a4f197a322c3c287910f1e1b1c3658c7d1c3224d488d8907151a212c21b8181221211dc20f4cbd9596298456289f9158e289452786ad21661e443c7818102fe32f43bb4e8b84ce2f6c8b28e8b18cd293e3678a4e8b07333c70c8ca5120e21cc2c185e8a0d3322c3c38c7c9d172b141b68a250f7a2e6c5898ac71bc6197c32d810309923a2c1e883d3181a18a431391eb07953a2e5638de30cb6197c5658a61138242f474590450d96333c4be8a071efe148c30791a70ef13dfe5658a61158e378c0448f7ea08b1dd43b881cf03fe1834834426798ce2f6c1338c8506da2b1c4e083d91c4242f4436862317362d6c5898ac91e1a2b1c6f18ac518b2197c512810702161e443c79045120e0d7470c860d1159099e5ed8c670c6e1ef43118ac713820f6485e8e2117362d6c5898acb14c2378c4cd8ac506da316432f8a250cb6041c08584c9208a022c1ae89510462099c155504587b204f45cd8b5b16262b2c5308ac71382411482186cb0ef2386409f91c3120d06b63078ea1035a1de2745cacb14c22b1c4e0836d08763e4c7458394828b051463950d38c1620bc452411d809237cc0a980d30239293e0bd86ac84fb153486990f6828b09f431b91db11b6218c5ed8c9116262c545ce8b5b173639d464581450c4a319c3118c59149e47328f5c28f151d47a61b68daf13f20e6407280090302162c35951cd91be11dc23a88db10e624cc4c081ff235a286c4a98e75202a0db48f491cd00ce10e411c839901ca00240c091770b1628f44fc86b2949f0db40cf86cf087605ec65986ad1042293c16989bb084147a623b8475126626048d691cf199e297452d86cb1bc627e4356865f030241c20a2cbdb0c4a319c31183d917360db462c91eb23d2)))) (q (q (q (ReplayFast.packedGroup 6 0x2f3c65b87d290070b64402880323264772497ccf51395200e16c8145100a475c2398bc707d6200c7708ab3157a351c53088db1d4221b45e58b0117ad200e36691dc85b320140a2880305b2464c21e8a1f215a1c94391871f125e1b747708ab31a8e237481690cd221b0db45598d3f083a0ce40468933135625cc8a7492f943e42b438f9193125d42b621e836d11be2b1c5628acb138233d44f08a6116a23b847f488c5083e10748d891650dc21b7449c882905a624c44aa882d107a311c6218cc7104a1664707822f2301383e3da87b90fd6141250fd193087a0db470788df143e1b742bf8d9b9a3a3b8250fc3d9143e0db48bd919315ee2cfc6cd4e0f87b2287c1b6917b087a2b1c56289c119ea27845a88d19217a3b84462841f083a08c4370882d126a454c4d591828aff0f6470742d9a15a1c6438f857f221a24bc86682d9205b40b45a350cda38a2e1a16cc71906da10f47708ab913822d445598d3f14661c8c23a8477235a24f41d9863f01b6038c0c28421219a0b644868913098a18ea866c36d1dc210f423b80e30e4611d44998981157227045a88abd14c24332497c92f187d443636e892f127115fe21e836d07b2287c2bf8b3f0dba038477090f39a3a0e5250fcb7f0dba03848de457f86da0f648bd8719087a287c7708ab915762acc4e08a8b1a7e2d4468c8395217a15fa50fc36d07b245ec46c87230dc21b743b48af7143d42b6239918b221a473c5598d4711b62af453091ed239e2af453091651566351c46d8ab91bc6270423a8477215a018c6f791990dba24e443991ad12a618ac0729177187942b68e78abd14c245945598d4711b60db421e8ab913822d4469f8a331e7a47ac856914306da10f44e08b5108ea11dc8b68ef50ee942b646d836d16a211d423b8bb11cea21cc8d68933134a273c4c090f31d4201948568c290eee1a6444e8ad1188608f47c851eb8dc647aa8f6cb3f164e1b744368ea116a62b7459d516596fe1b748b251eb8dc221cc84851cf88ea11dc21e8ee11fd2231437086dd15ee2dfc59f88452122245c439898111b62b2c53091cea32f14643e5518b88ea11dc21e836d07b245ec8c58ab915662af44e08d3f13ce351c5308b511a320e5485e88db046203845bf8b3f1cea21cc8d6909121fa1b5c8cb518b86da0f648bd8475087a3b8446286e10dba1b3457b8b7f167e20b44229091126a21cc4d588db158e2b144e089e1197b34648c58cbca3c718948274f2d910214647968dce9007475c40151db854e22b28b7c35f108a229a5a8c02700520e625a6c0a91159287e8d690911c420d7c42289c31e1a22aa2bfc0d3046215fa401c805087a05141b684090c4a200c8b78a1f158e2b145658de319ea27845308ee11fd22abc5a886e10d9a211457f8b87176a38644b691db083e464434886cd15aa22f461687df0c46318c5a6851b0cc5476e37086cd170e2bfc667897d168e11dc23a91ce943f20143128a1f007a00e45a386230d9a2d0c7708ab9239b378c3324a1f91b621b443988df08ea11dc73a8145100a1894401916f087a473455c8ab3157a270469f8a61143e45948d689a50eea42b477a51658156029c3bb508591be11dc80a908520e2199250fd1cd157a298423a84770d9a2e1c50f8933185a26048b251cd88123b847f48aaf0dc21b344228aff170e42428b7d10d080611cc8c98bb4900710f41b683d922f6200c5638ac51382378c67a83951a723b8406986e10d9a188c5a38b87169a45648f1891290070f64592863711be405446d8e7510e6200c5a3916f0d9a25467508ec31dc1200e23a847706da0f648bd880312ca27048b590bd2086254436691c39dc23b0c3b84951970e2542401cab9100643763668ee0a08702ac82150db9ad62832856c06306da06a40d08399197b108411882e4966b420c77a8778943f11d423b8637087a0db429f868d16022c2c5c991ad1ece2b444e78c79047a20f450f8ab915663cf44e08d3f1f221e8c1cc806700ca1e2c87e4b1992262ae250fc43d1dc23fa446286e1109238624a8c3d91a3208c485e843d06da0e5423a847722f646b48218e2121fa1b8485689e4900711d423b836d07b245ec21e8a5d1572420c77088c51ece200c3708845138a38644b4916a900b051440288fd17b920160a2895111fa312c58b8b5f06da287c63487190d9220145638ac51596473448989f914c22f0452786ab0d5a3a84201818102fe30e486e8c7f21023ebc62d48058d921c645cf8b5f1009287e50f8cbd159629845648f0d158a27845638de31d322c5c5cf8b5f06da47345e0840316322cd46d08c390c1e3a8486d88ad0ef21b7c1ae835f03f2333c8b98477039e197c62d868502e204a48e18c0e966b100c1b6869923b2321c5688b34a3b3100c56e4b1997822c5c5cf8b5f06da218c439887510ce21b46468c87163247646d08c390c1e3a8486d87790dbe07e477a81cf039a197c20f842318b610e41698685126a209c0b889ab0b42048c1728213154147663f28dab0fa632dc62d4b1990da321c43a887310c62e7c5af846d08ee11cc7b38c0f12f62c648b28c38a39b2b247868ac7138228cc1b683d901c20e5c117823d0c8231fc26c87b90f6e20a43f587df1872321c88fc60f10da229250fccbd143d376e0248dda9b571f944704a1f962e2e7c5af836d11be405446d8e7508da) (ReplayFast.packedGroup 6 0x3a5467a8f0d1ab245bc8e28be106e6347c5f8915104e23ac43e587c716e241341e08bef09920f5c7d78be9022a044c28f89151212262c4948ca5048a01341ae82ac9a3f0dcc8d283d108062dc41dd8ba904ca043468f8be8a38b2ba446f8ac71bc635645658a6115923c345628cf51d2a28cc79e83eb234a2fc47588bef15aa3ba45f38ba90dba1dd48de8faf17d146f66f18a330cbe04fc31f4eb19b7620f47588d10a34b1f945808be70dba230c5a29135905233cc3d94d5990c621b45f887e51b561f4c65b8be896e30f441f591a495d32dbc5978ae708da11dc239847517c20fac57488db158a2b245658cf51e1a29848b78b710dc61b748848be7107a2b545f74b71918e110489a4ae996e22ba4431886d17e21f943ea87d3051e0a44295852f1ab2010a8dbc8db23632b1c56591a39466378c530863f2346197a8cccec31185247e36e86cd123e2f9a8c0c48317ee23f48904f0f9e1e237213ecf3504f945ee08b865ea2eb09c482651658e322fac38f862b17d145463c8826b0f8d418e42687e120c62082890c48317e9247e3128bea89070db408e8b1b16c62e8c5ef9165087a324c8a883d107b2120c640823d107a231455c8abb157a3cf44cd89c11e1a298475b90f10f460e6464487890f1645d462684e909d6448407180db187624a448687e5009a24c48b7835f10c6247c156517598ee2c048bd8c3b23ae3a82241cbdf192645441e983d917860f447748da11876120c8c08c4c890731dc3078c111786324c21e8ba316c62c6c1b686dd1dc2470c55c8abb15662af45198de31e1a34fc530877b03f2074c8ba904f18ba1a8c38e863f1226038c2418ef5221a424a8c1cec30eed46061e883d917863ba461d8c770c1e45ec8eb91c2a2a32f7c8a88b25190145468a88d3b157e3b8463b86dd230145466498c772306313436e8ee1157210f45ef8d19045e28cc1b6839501b644145d18b63163618ec48984d9098a1edc8ac87eb22a1460e8eb9182a31729843bb5183992634641179183187631dc307917b2385460e3f585010f6d4606626917b8c4a40d28b2c11d192a23f48b2516d8a36151286dd0db0a89459608e8c92a29f1dc40e9877aa29b18342db88a4a05b18ac6354cc78f2624324b4c5130cb525763118c5c8b070cc415841458c4a31aa08ec2d9028a23f463a843d17a62e2c5818b4b06da04742c18c4112ba237c69688dd10ea25a45db8403198e2ae455989c11a7e107c0ec8ca5221a1a8c82789130d0a448463690eb1179331e4338c7110c610f44628829107a31b441090eb20c525a621e836d07b215fc4de8d3b1a7e2afc20f8ee103b21b4c8a5495d988210f45c58b0306da2b1c56289c119ea278477088c5083e10748d886d30dca1b9c414882d107a0b4c62f8917126a31c463689731356331c41285991c1e08bc1cc80db030a244c0438807844a201a2c1d1d70c6e10f45c58b0316960db446f8ac7158a270467a89e11dc223148d8841f083a20a4421882d107a069c3748931126a01a46368e19030225544d58a2312260894172890701161e3c63787df0f6a08bc68c83d923d104760a282d911fa31d45e98473180a0fac2c18c41205a236408e8bb712ba2ae455d8f0d12d227045a58b031716310486691ad146610f41b68913224231b4774916f18822e2c5a58b03185e44ee31f863b01c6139484850cd8dca1b9c8b79090a0af184445549698e5a1cc482b8c5e92bb10f45c58b0316963b8446286d30dca1b9c4228c5f23a2424208ec47308ee10f45c58b0316960db41ec857f164a271469d8c6d12d22afc77088c50dca1b9c4228931122e42444ae89810e6208046288faf023a30ba816c2d9188205142398c0508da23f463a843d17a62e2c5818b4b06da287c2bf8bb7205a2ae45598d4711b6218c439886d235a31bc86690bf18a143366f18c4116062d2c48990cd18da448611e914d225d433665b9088a15b0db421e857f08e61b9437390911bde036c8db502d86da10f45e98c4116962c0c5c58a1f0afe2edc2398c0508ea3b8446286d30dca1b9c422882d107a4244636887311b62b1c5628ac91bc627847868cbd1dd2368461786051e5a22b462882a702521a141cc80d102dd3cb628b865a9dd31a645684cbd926a26ac21e836d1979287e21e89bd1a76351c55f88db1dc2231443986e50dce21148484583a3ae160a354c843114917a623a8477235a424486990fc8b07051431b82d911fa11cc60283eb08ea31d421e8bd317162c0c5a5836d143e2b1c5628ac9138233d44f08ee1118a210c422882d107a31b456a8c2f0a222edc34888bd21d61f7c637862518be188c36c8c512122386428b86051e5a268c2f487910d5244ea288c47508ee10f41b683d91c42037468c8395235a1ba4498823101a6181448685110b05287e2398c0508da10f45e98b8b16960db446d8e7510e621b48d68c6f14362c046178a1f176e1a4445e90eb18da08f441e88c515722acc79e89c113ce43c41cc84d909be139c06886550b161b1c31286ab18bd287e5e988db10da31bc5808c2f10c60f640248b2518da43ac84487d5117a143c14786792182314426c854b141a35ac402cee90791200e652886723910b660a2880505b2200c5e686dd1dc22ae45598abd1bc6351c5308a1f0e321c7c8908bd0943f236c750886310da2f2c5eb8dab0fca)) (q (ReplayFast.packedGroup 6 0x8bc6988c4892bf069c1b6843d16a234641ca82311736333c70c89171456268c4ab82e5010e022c1ae8f0f066a454c30882b10da601242a444c988da11cc26483d107b2316460690bf177d132623a843d06da144469c90bd12be2b1467a89e11dc223145cd8c591f26210c4168cbd0da613224afc51111b621b4431836d087a0e54239840916ba31646068c8523a636847498bbf01c213263118c4881bb01348b2843d06da03741ec83d316262d6c5cd8bbf041e257c46f8ac7158a378c67a89e11dc223145b8841d083e20a4421883d105a0b4c0d38ccf1c32322c4ad896d134642148c888210cca20942fb8913099208944bb82e50f7a0cac44d50859bc605fc0c08913022e089433284c9120d257e5cd8b5b1626257c4de8d3b143e351c55f88db1dc22dc4439863d22b6319a4afc47508ee03741ec8bbf17362d6c5ce8b1307a60f4421e836d231231248428ac7158a2b246f18cf513c23c3477088c516e237bc37386e5105a21cc48b893512e6257c4d5917b0da646841cc517b81b645ea8d0c36d04620a9c17288ad0842175c8c88664a10b0db446d8e7510da21cc3cb80d101b605cc83880570a7e37bc55c8de31226199426490849bdf3b845b8919a8f2f46b421e836d1bde0e64118823d23363b8455c8a331226190c2628796a3371b9c3729090a31303741ec8bbf17362d6c58983d1087a0db431b862518ce466c5628ac919ea27847868ee1118a2dc436b86d9105220f431e8e19122e31f443989a312ae46841cc80e5000e46228d0c22f054e1ee445685010c0a30da8cdc8db1cea21b4439919b01a205b4081865f147a33d47708b710c79466e8d6843d06da37bc1cc8231047a18f47708ab91566244c4f3879709961aaa31ec6d70db2424206ec43d06da144469c90bd01ba15f446f8ac7158a378c67a89e11dc2107c5cd8c490dce1b943698e190cbe25b48c8457d96b618f45cd857d158a33d477091598da631222bec8db10e6346411890bd06da10f41ca8d39235a312488280db0da642444848ee10afa42b655989e70d5518f623a90bd06da34e421e863d158a33d44f08ee1118a2e6c62486e70dca20b465e463d96b62e6c46d88731cea11d423b8d19046242f41b6843d072a34e48d6863d147a312488290ad21fa3b8485dc9bb157d18f61b6843d072a33d44f08ee11f2643f2288c43d06da26f469d8d3f1a8e2afc46f88db1cea3b844628b7110c621cc645882910862c4c5ad8b9b2122069c8d940dd887a0db43b384091a720e54068862501ba237c5638ac519ea278477088c5083a107c5ad8b9b16ba319c3638f930dae20a441682d30302195464591591226189c281878f104a208464288870b4503761b6843d072a034468c8231217a34e431b840901ba2b145648cf51dc223145ad8b9b16ba319c3638f930dae195470c89170a02268c4ab8c372336144407240dd88ea346411890bd06da10f41ca8637164a236c73a886d10e60374633863d17362d6c8d6463d92a6269417285490842278c4f2891313621e5c26586b28a9306040bd80e481bb236c4398e7508ea11dc68c8231217a0db421e83951a72195c06e80d318ce152455989e716b62e6c49e9091121a1b5c8d0454986da0374439886d10c611d423b843d072a034485e8d39164a3b8446286c70dae20a444f889d0caa433c314862700662ce42a48b4f171e42422a4c4d9217a11d423b836d1a72433c09e847308da3c1c8fd8e212122263c01e8037167642ec31e8548a3f72e5c5b98ab11f0e027409a50d987d243628fccd65135947de3c78a24a1c332948d68f0e928703841ec91051c42080430584e51be6438487b473592861cd28fac4d30be614e28b2d16523e724040264f01847a3c026abcd570c8147c646d8e7510da320a715ce2b1b9639d28f7c4d91c6d47b620588dc969b02ac5a651eb88ea47a643a88dc8ed7215c3b551dda23a08f45c751d187b20f4c5df8e931819473e0a8897d039e0802749c20f0cfe3a4a8e4c03d007219828a4c61100d228b221dc36d087645228e2c4eb107e43c28b2d16500994696456843706ae12f28b2c8ff192101362418bf917da45940264f0f90ea0d747875181916a1eca890cb71123e386437088431185247e371827d8882231a026d181090644845fc8bed178a013413e88df1596298448f4b458c1e3a8430487790dc644e248fc91f1d4109f62418bf9178a2fb48c09121009a183c5b78b2f15ce11b42398be107d609f446d8ac7158a2b245658f3519ea3c345308b71114a210c41e8b4517d2469485f8ba8a34b183c02490f71d42153426086e30dba347e27889ff12612d1623a8477035a4244667918f009245ca13ec48317f211cc5f0847508ee11b45e28bed23024484026860f16de2cbc43688731232282c5a28be9234a2ea40248d1f04fa2ae28d2c3eb217d347e5b88475165e2dbc23b88731ece2b9c8d28f351a3d2d16439860f16de2cbc5738b4515762af47868a61035a182484888451ab30d7c4574b4588ea11dc5978b6f10e63d9c4368bf110c62b9c5b88d1f1bc6196c2879089168a1b846ac51a596e221b45f8887310c6183c5b78b2f15ce012487b854d0a1e42245f78b4509ce356637190909a3f297479986091c312dc621f8ae9908a2312026cb6f165e2b9c5f28ae911be2b1c5628ac91e7a28cc4cd8e991bc6) (ReplayFast.packedGroup 6 0x36fc6dd88c3118a09942da81b3061e38844898b9b07620e145b98b6f1d630f941e34e21807a3c3a54bc86d1b2a236c2f18a97007a23746f781df0f0a20f45a688a51ece24645148a0b1c421e846748abb118616c43b486109c43178c26085af0a421c7c3084d9590da1e1441e8ac7158a2b2479e8e9519ea3c3468887a11b7e36ec75888c3118a2d34453830f0b6a0cbc0d98ccc952f21b43c2883d1b2a236c5638ac91e7a3c3454b87a09b2b146c4368efd10da20f479588a51c42183c6ca8b029e5700f44368785107a2a545498a911e7a33d46a38d110f4236fc46188c511ba0c3c27381b31bde3c3e6678d0c9dfb2d345c18a951e7a3cac3118b7e9c4300f44368785107a2294453860b0a821e845378ce91a8e2aec46e88c3118a37bc68681b30616333a6f7c86d107a0cec1988dbb14f6229a6a5c43d0da6448a6a0c3f514ad34e63ab888f11dd34c60f581329a1b178c66fc1df1949332e1dd833b077932f6289866096c30a241f782cc96bb034c1b88394943f40fc686495f8fde01442ba494f8f1a332a4a1c7ad0f5e1742487c01700320102401c20f02e51e5e3968dce8cef00bc01986548c7b02ac052915e8bd31ca46294511809a015c288457f842e0c0c172451192022f6a26dc8730a2e3bf2264c399228a1082209c21b0485015e026890100ad0b760138025023634e48ae8ade844b054c06ec96b148901963c7891280af459421e804d01ba2c4c5ad8b9b00ae0194264822507b22efc34a867f0d1630dc62c8c490e661cc416e8ab3221a104a16ec43d06da3b844628b710dce1b9441e882d122e24c46678973194a47ac5638ac51bc6244c4f0841d083e0b740c291910012198428d894e899301945cd8b5b162610f41b687290c7a316455c867f0cee27045df857f189108960328b9b16b62c4c21e836d09922ae455989c11a7e351c1128d19072a107c8f58d2d189208c40ec84db194913260328b9b16b62c4c21e836d0ece3b846a086e70dca08944de857f09922efc399867f18b101965cd8b5b16262364288806507b22efc34a867f0d1630dc62c8c490e6237bc55c8abb14663c348b790cd2275144623a847717362d6c58987670e5a1ca48d68f6718b225ec33d867f0cee30dc5df8c49128634746f7406591b22e6c5ad8b13087a0db40328ab915762acc4e08f0d1a7e34641ca90bd04621444624857f220a2efc34a867f186e316439885e88a2319dc5ae873118b1019623b8b9b16b62c4c21e836d0ece3b844628b71108601946f786e70e62245c62c89810cf619fc1008c37177e03842bf890f1be501965cd8b130ece3124343868b186e2efc024918680af2e7438980650a220f441ec83d3177e30343cb872918b2474485f812900ae123c246862f0c5a19d4547852d002d1e5e5cd8b5b0e2610f4633862b18b21ccc39887971566351c46e910d22b51e5e63383d9177e083c5cd8b5b162610f477088c516e21b1c42187830c02456c3738ccf21c114460328b9b16b62c4c21e836d0a221cb4397863d15722acc4e08d3f1a8e346485e841d23d6237411888028c7b1cbc396843d06da3b845b886a70dae1b6420f8ccf1376329456691ea8a232e6c5ad8b1318ce1444559822522b514465cd8b5b162610f41b687671dc223146a088430dce08944de83950afe03445df820f0992076439981dd083e31644f190d91d3241ba264c43d06da451c8a990ed23d5089621e836d1a7e351c20f91eb1a5a07648a5406588da11cc60684c907a20f645df8511157242fc4e08c590e520f645df8511156634fc55d8f0d1572083c46c8b9b16b62c4c389843d06da319c3158c590e6218f48ad899100ca229442188452122476c21d406596b62e6c8d68c67146611d423b8b1306da18043c186f10dde2d8417f82250b5e019432191070f2a337a112d143212101961d9836d00ca16bc32180db21fa061411284208c7b2e6c5ad8b13219a456a2bec83d114914465cd8b5b16261442264cb9b16b62c4c2648d3b157e14467708b710a22319c396863c8a232e6c5ad8b1322b6466c3989136899311cc606843d06da34641ca823101a21444559857d0e5231643118c490afe13222becd3f06da0e5406890bd08e6303423a847717362d6c5898c670c4a31242bf910501b62efc10790d918b21cc48d6899121fa1e4c4844511a17a2e6c5ad8b13087a3b844628f93108642443968731226e319a06ed165087a0db4026876701ba2c4c5ad8b9b0a22237c5638ac5133627046f18cf513c23b844628b71083a107c421882d034e333c70c895b12da257c1ec83d3177e19fc62c908522f914465cd8b5b162614441ec8bbf0d2a19fc3458c3718b231242be8ac7158a378c67a865b0a2e37ba2beca1f08e6236c73a886d10e61e5c6f780db157241c47d44511887a0db42888d19072a08c42be86870cee1a2c61b8c59177e01245ae88730c0a145c46d8d4b0a992d7623a847717362d6c8d684db89b624f22bec43d06da31242be857f18b219fc5df44db97362d6c589843d0d0e1a2c61b8bbf01a6388448688430c16136c4628f3721ed2d467d48ac689932efc10790d881bb459421e836d009a1d9c06e84c911be2b1c562899b138233d44f08ee1118a2dc420e841f1052210c41e882d12be0f641e98b9d18b231f45df8c0d23a2083c02b90d90c56034463383990da6))) (q (q (ReplayFast.packedGroup 6 0x298c6c78b1c80e30f440198b090046004c008800f162a1d7c533807114fa2b1490f8b1d15e229941ec8ae50062298c6c7c86d1b292bc690f8b1d00e22b1451e8b1507a2008c0098011001e02842368803160a258c010868522d12b869228b0481430f4401183c9020604a457e912d249d01c658a917b15c20044007801307a22c543af8a6700662c240118071090a12342478af10332028447e8aa1087a3b8471d86c70dba1b4c5358b051b1e291a570c011001e004c1e88b150ebe299c9408a4d07b22b849148803160a353c0198b09249a1b746728af4a503008c58a83d100662c240098011001e3e3453183b1245149fe3498574a4fb0e3c3204031804600b40188b618fce2d82922c02300260044007846d09222c7446f89630e32491293dc5fd103d49e6445875311dd49de100927583a2074c46f526987d204a46dc522787d204d203ac09b026900ce58a88fd006501ce1a78294806700440078013162a489c533802300e600cc03a8031243e2c7493487ed0fbe293402b8a4907d612141e38295013e0d441a487b910be209c21a86c30b4549ce1a88294a4e3198457e526f87d2083c25e526d84ca0f3a935c2070f0549a601980310f6d499e43288a6a4cb0f841d2526386ee2892930c4dd1981497e22b83a6a4bb1b4c463525b8da618fa92cc0db1289495e36e8ee0a4ab0d244105253872209ea924c2f5093a10d28abc23922ad3cb63988f2ca48f219c46e52438fce22f273dc8df1a5a1cd2576c7151d01008e0098011001e2c54011922895b7385c3948e7a80470044007801315b62c54576921f163a22fc0118aa712022c148be86790d222bf4532810d0e3e189432f8a47169228f46f18cf513f22b1c4638437246945f603880750cee189438742678fca4742011cb15248e0044007801300622b6c58a8fa114ce008c53280e115da4924584921f163a1d9c36e82670042490c8be8a690fd61a048d05243a43e2c740098011001e1c64921517d8dba2b4e750924b14b9099e38f914a804749245848011001e004c0188adb162a3e84533921f163a2bb41b58ad3004604f44018b050dba494c34c868515ea2bf438f90811fc2258c23c917d145e2964133517d806600c46b58e1322fa2c32929cb1510062c142018aed0022003c009803115b63e84533836b005e00b40b78173020607e4102813b117a3ebc7ec87df15ea2934531860f07a609c43bd83bd19762962928c6dd0c75492658a921f163a4924570924d15ea3d1c36e924f960a200e34b8802a49b1a6440191a123f70ec48fd52498022003c009803115b62c547d0924914cd355e11e8d56a493038441e92491c233844461524b946618fa924c6dd248f240458252458042490e3158a46a483219c67f487d90fa3d9a91fc5db0c2148f623d83bb03ba237a91dc84721e216d446152398172060a574c44315d148de23d8109077548be0098011001e2c149178b48a46b1c6446f86ad08da48ce0ba842e93db112448b89ec95b72b6c0098011001e2a3a56dc00f0022004c56d922991fa2a82401c40310052b6e9148adaa4631b944615229802600440078901151d200e017802d1005476e34b880295b7487c58e8af115da11cc1b98adb15a6004c008800f160a48a45339193087a120c523922f1dc2382455c8ab313823a646a38d3f1fc2258c696841f083a008419c8ca507662c54200923107aa2b8434288bd1fb2476a918c3950776068c8c8522f8026004400786dd0c4a2a9a253c3a5094e0e9a916c4c30b11260e3908982a457045432f4447922e27b42235229805e00c41d284b3074d489e01780312441489625a82c6a4471144216522187ee0e9290fc8f716294876225842ca43721943c68d70a4330d1c1b452178e2623ba7efc4771fbd371e4398dc6a42b345c45652138b5e16c431d5211835218fa907c1b3035e18fa26dc73109b5483638a8ea0a4170a1424683cca4130bd4410520799ea481c46146398c720e5a903cd4f144a1e6c31d5205847a2b6c5698023238a47fc68952038f121e2c4834d5789d2355c1cb4a37946e1912900c86d1f3d45a6017802d22d147fe3c4878b1981037606e815096832d041ca51fd957223128aed15d072d47ee3f28b0ca3b71f9c58491d18762298a73bc0e11cee3a028d9cdb51d414686019802d00ea466e2ba90ff0af146665188774a31323c455051878fca14e28bec7df0f6d45ee47b8b1ca2cb4664750515f91ee01328a9c4eb09c633028a5ce8119c2385a732c23f1cc9451e428884f00f945161fe913b81ea0e8a886c6611e3e1f2287ec4d50bda14f2876c51d0a3e32a2870c46708d201f286ccf2f11654336266853ca17b10bc18d8434a10b0dac3c28eb704e229bc68a8cbb0f8e0ef4838c3b903b61202837c335043a0b8a7c9c2570f693cee5388a929abf1e1c6af8f009e6f3cf44e087a31e5722c41c94f19893610b2787c5ab09d93bf612b8851109e0e841d281c300f937be5c68017002a2a626dfc78b06de244a65fc237197d36566dd88dd04ca3c626c5c443109321244624a978f160dbc51243b1907a1e144368d9511ba236c0ef8def07621f146c58f3b14fa3a5401585b514e233d454a8d11118a2d3445281b3061e38642ed87691ece2d2c4808b5a876321b46ca88dd1bde11b446d8785107a2a5c54a8a931e7a3a5467a8d110f42) (ReplayFast.packedGroup 6 0x4c8c5ca88fd174220f436e88c315722acc55e8a331a8e29846728b7d1d562e1438f89631cae18fc3ba911713060cfc8de9058a64b0f64889532387624c8647e8ba0a63f3b2c46e4f138e3e1b74789531d9f3a230a8b8c72322e14c6e3c287c6a6331c6446d531790661e1c71d87a3086e08bc1d05315844e0972989c8411c314c46319863114854c3e05880ad05a2089c167530d85a20b3c1138260a6171c7c6738e8920712c8e5918ac6a6131a2c76653078c4a2e22982cb210146375a981c01b03314c0646f81db0cbd4bfe5748cd0a5fb1b9c46352fb8dca139431d52f9815e02b4035817302e2031407f52f78d56230c2bd8829103d4bd60818d86a5e721d47fe52f182161ccc32f52ef908a231418588a6a27b0f9c7c645e78bce44f26c9cd6b1a8e364a976c251074d4bae5638ac5146633d4974cda50c754b9e4b7925aa5cb08bc15745d98bb2179c45252e3845e3442027c04f02a932663f18c98a56f218c41082f7256d4b861d280c51eed4b7e0fd8774a5bb1b245c442bf879e0afc1e452db832e10ca96cc8330f454b5e42388c2a5ab1b5c4614f4b907a3d2a969c6dd1e8b20b47a252d18da6230a967c6dd1de14b367bc86dd152633d477852cb8c1e13a44528f3b0f414b2636e84e91e954b1e5308ea0a58b29c451e4ec786d60db47638b74a587264c3bf52c18ede0a4a95bc627256d4afe23c887511c50d0623c887506ba09b41a0437d92220df295ec5390fa54aee13287d8a57305cc0b880c50275369626c8da511854ade3148a42a56b1f2c19d88dca56724340ed893ca56315dc86685789f2b02c40578f94a55f121495681b919614ab61ef83a2a5571f8c43052a988ca32ca953c45708594a96415880ca5472fec6138f31184101ce1e5807307914a8600e80faa53f0bdc4125299874a0e840e19298a53b0e84229c45308aa01f294dc3a507421ed43db81c30b9a4a66193807ca52f2234477529585ea10b41a98820a3d30cc48f452938fce3522948c8c3118e210c2208e18a51f0fec1fe8052a51b113c0c781c8a51726c45654e1590563852944c6330c622a92943c5cf038e01f2942c9f90d561ab446f85e103ae02e40d1833f126624f46528973121a44bc0c183791449415635986ab03ae069c82a5283850e1f524f7c43d088611f44f78e18835718243b887750c0606ac668528196ea005c00a8019154949c601580290f5149b63ea87d30a560a3c0225255a4c60dd44864d9f88e632bc1dc88631b3d402e066900a94cb2da400b8019002a2992927c60d0db6366a87ec57921fa15d207ec0c901f949362b38dfca48b0e940648f76943f130432d400f801e287a870c00f21c1243e007890e8ed7003c3b55147801e451a77ec00f1df9440e00791029f2f003c7cb4097801e025a806c00f2019025600780948083003c0204099801e0262021c00f0085011600780449673003c59c4703801e1c0a380c00f0e013dde0078f76876b003c1da4cd7801e335a66dc00f19b501f6007807c99a7003c6694cb3801e32ca66ac00f19a948be1b58990a45327ec277521f838e06f4218508587a64212791c8651e45482639488daa40b16fc2d151fb837606628e8c31905f1468600791a099bf176466f51a190c621b459c8a62a2fb0e8c1d383fb04b945ee2568d8ca2d3087413d4d9b8e3e1dc265fc4eb09c632fa58ac6610bc6197a556cd11155a2c5219ec26f067a1f1a58ec23b162b08cc6604b098c8208f458484e3072e0e6c4588371241e1e8c486831312612c361f384851f192c2611b836f072d2c161f383cc8cdb03843364afd9b36346257cc88924112bd60f581348ebf1ca473a466d89d23574336402d8a361c5432d402382161cac32f4013a4da1f1a008c6d9118d003e01680230026004400783eb151d00ce39788de806304c41e7402f8e62373a016c02d243e2c72016caf500260044007802d151e00cc58480130022003c01891d0805b2bd40198b09005e00b401180130022003c526883d07622c3458a875f23f62c045338af9164a29246dc810312022c148d086dd0d02230c57e8fab15710286050829495eb004c008800f154219de47e8a8e805f004c008800f005e2a3a050c35124a900be0178af5005a004c008800f120219dc55388b5014136561e383cb1aaf123c09a4677960a00cc5848011001e004c3af8a6709d219dc5268d5714ee359431d86dd2451355e0198b0909d219b487880e301b62104902466d847a355c4588d12805f2bd458a800f0022004c47e8aa100461d7c5338033161219dc526802d164a29246dc802f161a24046ca8103107a22f491788c315721f4c6f1850f0cda49c26cac86300662c24008800f00261d7c5338677149a08f447b8b1d11fa24045508b05107a183c46088a500422a543118f3d22222be233bc0130022003c33b4d8f90ee2372578c4df0f121e92572c26505992b86394865e9007218c410477f8e52237a038c7150cbd00b60098011001e01c45538a8f07a2004c008800f0ebe299c0168a6507b22b9433bc03114c600be0198b090026004400788fd11ee2a841d88b1c805b00bc016869102e619dc3bf80a191fa45f2038c07115722acc6f18d47162a2bc4050880315c10286050917a95e30044007801307a201c455c8b150ebe299c0118ab31a8e3a540198b0914ca0f64572803111ee)) (q (ReplayFast.packedGroup 6 0x2e545c0823114ba2a54563899f23524c9416c8b9504e2024c048808f23520dac1d5848312cf20a471e93208907024c048808f23522e042838b9100da336c3dc801b045e120c5b48403261d120e0248d7d1d490b6632b8b6d0126024404791a91e2a2e343079113090601244b38a130a9a146447b8ba510da0b6446d88dd115a077c1989304933f188c5ca8b6d0a0e2e44048899f16ea0f94746499f9e2a2e343118b810a0e2e443078b2101462b641388e3316d20f5c02488fd174238f442188450dba20a4750877b0f72074c0fe822f199e0abc4cf8a150a9a14646528871212539f643891ca9c670ff447b8ba510da23746578e7c84633c545c68b9d0c462e042838b910fbe1fb45b680af015a28cc1188e3307a23afc1eb8b6911fa1a145d081730dba33b275fc3d10a0e2e440488b751d1b3afc9a88251052a01cc7468f959ef60e8a719cb9d0a0e2e443f687df0cae188c1188f351d32266c4b28f15171a2e045ca8b6d0c1e3e545ba911307ca3afc02490f709ca13749a8822f04a20acc157807306be09ac0818e3302a14d467bb92e1003601ca7cac50717221f7c5ca87ed16da09c47ca8b6900920abc11788fd0f722e844148e3c9f2b141c5c887ed16da1f7c5ca8271015e02b41fe868502e2040c1de83bf06e639f62368f9516f108c674c896517022e545b68657015e02b4048808f012646a4992848306d609c411883bd16d2040c3428e7d02d5120e5b680930122023c8d493251e2a2dd488980e10092054408188f707d636e42418b78a64b0f4c99253339c7a2e827a0c6830af13b1e11387b69c7b38f45ce4e51a5d6395a71ece3d1ca22df271ecec7170a3d041fb8e3d17023c545c686dd0a0e2e447748b6911ee2e94461871f23472ae48d18abc9ca33c545c68e3d17023b1c5c286dd0c1e4ccc52e8d9b1ca14cce78a8b8d0c1e3d047118b6d1d8e2e141fb8e3d17021b7459080a315b228cc6f1863f25f603441d18437119a2aec55e8f0d14c2392c4528ea10ef60d7c19985e70e4206a46684ec79c7a2e0478a8b8d173a3d041fb86dd1d8e2ae4519850717224ccc31f82511c694d3e6dc81032259381e2838b91016202b43f18e069e833d0471e8b811e2a2e3497cc6dd1e853d0671e8b811e2a2e3436e8f41173a024c048808f235238f45c08f15171a1b746f192f91c2e18fc5b480d1170a3c545c680af015a100c0b48103225a394297cc0930122023c8d48e3d17023c545c686dd1c2e2e7471e8b690d0a100c97c534d887a2d029a3c0e107aa0e52987c06b01fe02bc056808f25f24d1c0b44e3d973a38f42838b910fda189c3148a4308024c3a79fc7ed1e7d388e2838b910fda02c40568e22a6971c8c6e7532381ea0fe41d24e2384ae388a983c43d11893ede12b83f307413cfe3488eef880a22f276dc30f06160aaa71ece3d17393b1e98388c29c7b2db471e8eef172a3b1c287850717221f7c3e9886311ee3b6c5d2400584ca0012763cb6d1c7a3bbc5ca850717221f7c33c8b851e2a2e346908b7d1d8e2da40248091011e024c307854d141a3cd46a38a95114a218c84487d50a72007400f84fb026a0a4c8608d8711ee11b44b18ba49ddf19e45c28f15171a141c5c88d2116fa3b1c5b480490a36183c7db8f3e9c7b141c5c88b6d2646354c5ca8f15171a141c5c88d2116fa3b1c5b480490c1e3cfc79a90f70a9a13647778e3c9e7f3c545c6860f152a3cfc4525323916e4d2a118c27106d63c545c6860f0092266c74c8f3505620abc1de90f70a9a0d7411884c10a324c8a9a5c8f701220fdc1f58f15174a01345bc84b3095a3b6c431886d172a4b043ea4edb9e2a2e342838b911a422df44608e3c9d8f024c048808f1dd646a4348813d0a0e2e446908b7d1e2a2e3405780ad0c1e23dc2018ba502e2040c45e87df172a21b445288c1152a2e148898e991d8e0f4c76d52c98f0a4b229a4c6dd1e8d4d1e342813aa68b040c0385343845209729a0c45711a934ae6958570a67f0bdc410533d9a9e18ea99dc281078d4ce600d80fea66f0fe434780f51ff5485e90b87748a0f141c7718ba4a60f3c545c68091011e024c36e86cd260e2e0299ac01b044e3dda999c62f0c5a290a998c36b07794cbe4fc86aaa65b13a4995c6dd1e954b7696e8b80a653124489e53239642028c56c8109020a32a295bc27b131a26cc1b051958f1608543d1505988a22352763cec706d646545ba4849887e2122283c50717393c7606480fa9d570fd489d45079d562df482c8b811e3a1e6478a8b8d00da01ac0379323265218a428388fd26562e8443080f9107a38f495b88c08a0f19543138506a56f219c5cc80930122023c8d488d71e2a100c45e87e709064adc5bc532b9d562df447e8ba1107a41645c086291dd638f45b483f711fa2e8478a8b8d164202c405780a3011e2b6432b871f118204d44398875265612f42368963158a2b245658cf51e1a29844628e4b06162d12995c8fd174210dc254844b118a361c5bc8ab316ea351c80a5329a0b22e0433c8b851e2a2e3438f8eab16fa0244047809311fa2e8441e91650d9a4c1a755ceab26474c8c5ca53279d2e238a755d05917021a3478a8b8d016602b4048808f01263aac58087e5170a0fdc1f58401080615e42bb88fd0e3e46a45ba8b6d16d213642878ba1107a40e496290f0a0b33c545c68b210146) (q (ReplayFast.packedGroup 6 0x76491c412d825a0252952ca330c7549562028ffaa4172b1465751d188e60dcc1e051cb823e02528dccec9118545ce1428dfea26b46f43ba512783462c7a7b7c0491edd4496169880ea2270a0c166510385221f5267dc47311cb289456288e48edb3b247a741b58dba3d3c55d8a8b19fe33ec55989e71e1a2ae479e8abd10661e1c7a588350f46229445384e3042e0c0c303832d208632944d28a1b1212342c2c4818101b2293c220876d036943b64808beca1bf1ccc86dc8df03b61992867c73d235143361f583c6a1932f8c1b98be0a10b1c543b850758dba20f4833cb191185412660e823d1791411603b8710a05720f460e501b81960662784c4e91e11243e0358015121d3d4e3c287a0927324e462086d318bd157609180ff02e5155e2ab855d0ba13c563c284e91e9516f62f585bd0c393aee89f8eba9e1f0a141e34ef58a3613a430790db1c253bae0358017003200545504ee38a7a3b3e2ba85770b8a142a75fc829103e2d9274fc1f119ed39fe26c85749cef01441684e6786a2024e03580929ccb01ac3ac9049002e0054940804300820f3a730c9391185367e1b98d9e9cbf20f48424057853a015a288c8d70a2104761bf811c9b670dac6d94d218fbe348272cc7fd203539461ea8f52912b20dc732489380d606e403e470d9126027c44a47098e1201e43864e3da106411270ac8b124a927be22289ee80af235c02b4b1d80522c7265fc029197d381e01e90ec9a970db46a5451186fe144208ec8d70239377601d90c89b670f5473b4d31814e3bd2690d1d3224d343658590ce99bf1e1c9524ba5898e419a5d0c4cb20e92e762fe902a972b1e3472f4b918f0e38525c6c0ab19bd2e1601e8d0c970322143ee4b7d87ce482a5bcc4c31e1d201e183880696eb0d248924b6d845247425b4c0cb1a612bd62ba85ed0af12a0e0358017002a0064531496b9bba053a283c0cb15e9053e03580150032005c59c40af97b60a2464240ad80d636ca049c0172205024664a912d18b5023e0a7896b147101b61f88ee880d72e749908b9d0126024404780af235201b40568b6907aa2dd447b8ba50a0e2e440358b7d07a23ebc5c28d2117021fac78a8b8d0dba2a0c5178a331ad62ae4770934f16f102b603683d10a0e2e440358b7d1dd22e72036c0930122023c05791a90a0e2e440358b7d173a34845c087eb1e2a2e3403683eb08062dd45b4836b01c2399c5d08e3d0dba20a43da87b3045e136486f8ea480db02b45ce8b6d2642024c048808f015e46a45ba836b0a0e2e440358b7d1a422e043f5806d1c7a2a0c4148a390f6a34ec117825b1d4a006c9878b6896db2e742838b9100d62df47d78b6d0126024404780af235223dc5d280571dd22de473f8db8815b141c5c8806b16fa2e746908b810fd63c545c684011f5e2e147718ba5015a381c47e8b951742388e43680b18dba3942056c507172201ac5be8b9d1a422e0420080b10fd602b4168822f0126024404780af23523c545c68b7506d623f47748ba116d21b741ac40b39a8e395a057c507172201ac5be8f15171a2e7447e87eb07ee2e847d78b85150628bc6a38d6b015e196c059850f0fa6218c47b8e588167141c5c8806b16fa2e741fb8faf170a23f45d087eb150628bc6b580af0cbe040c71e88290f6a09443d98e23016602b40488093219a0a542bb869916d23a0473040af8a0e2e440358b7d173a1fac47e8ba11c7a20a43da825107ee3ebc0578b849d1b0dcc1de4e3387be12441e34b9988e64132590c43701a20e8a541ce3d105201ac5be850717221ecc541850117012a0e2838b911e2a2e3471e86dd2269290e00d82511eed242e36e92ea81471344311850480df1c7c28d854512162832035c06d00de2e740518b9d00d62e64990882d1c7901ae0358ee3164201bc29f850501260244521889b15052ac65308ad89507141c5c880931561290e035806f0a7e2c84282850717222e743ef87b50c52141c5c887df1486188c5414db59b6a366a590c4d100d52ac63128ab095b31c64366877080d72e74036806f0a0e2e4403580a30f652a0e049801f044e14e43ec4967844e1f62118c60f10ca3b3c802406b8a0e2e441188b85173a1fb43ef8b6d172a146c03589670f720944057865b015e146c78a8b8d0c1e024404780931482378c5098a5d0a9a3a840248b691dd64c4496e40af9e2a2e34048808f01261c549888b88814738cc47e885e80d72e741188b850a0e2e443f68b6d0fbe2e547468ba500da01bc03587b91c6623c442f406b8a0e2e443f68b6d0fbe2e5428d8f15171a2c84051806d15b21eb455b825b044e01ac68a8d6b200a196c3308b990e3a1c84081882110c61f143e5878f04e243245ba81071d3e0f2a035cf15171a141c5c887df172a146c3f68b6d0126024404787ad00da096c00d8ab70c1e02bc056806b141a15340248b691d7e2a0c4d7865b0cc21c540818b890c4a03fc0b488bb02d53afe78a8b8d0a36183c506854d152240145cc882110c646e44564e8d8a363c545c6860f1642028c56c871f10da242c52c8a91141a06b43bc88ad114a15342a2835d06be16dc02482a5199e1f2c8b98a8103a22b244714e338a0e2e44414884d266535f624d83c6933f1c7c33184839412258a16cc12907c60f2a07cc01b01f108c632b8507172202440478093173a1fb43ef862316da) (ReplayFast.packedGroup 6 0x51be31d86dd18e551b664a8c8d1c5631faa35cc43189a38ac6235469945e28d46a38ce911be4072a33cf45191551966288c3d25a6315a213c4270b224e72213c6c5084e2352a31cbfd181630247bc8c04a8c30dac90d545f8f5e007c28285bf0b8a1b142ff842b0a7651763e7822ca8b7272c6068bbf1ca23162a2cc6250a1614242e285550bfd515e3a081e70f05158e2b185c50a0916c62d886e8a8ab0ec452a54538b9e207aa28c4532621513e0f881eb086951360f580cb0275512e64386d318c511ae03c807b08d551260b98fd91b41511e23784711949511612b83f30751510e0fd877503ba054a43dc26f10f61f1aa03c017280d3aee3c68ebaa88328f474053cd80fa4f249e6543f8492444aa1ec6cd1805504e1419412a8771f4c3ee87e3052550e60708be0a86f1f8ca1ac24b1a0950ce26c8d54a863094c1d4542f8fc61f52846c17b211950b61a78292a857350c2b954299782404c63a5417a82e1d5c47588e71cca00c614883cf006219cc81754178c5e50a447794171f0e18b402183cea853128425188e927ee053c3168098a84f10f498390bb083d50960ba8d68a8471b2470b542187d20f32a0fc43d1475507602a82c6a8370d94163538d911e4e32a0cc5350089505e09893da806300c41e7935527b6503c0204031894600c2a0ace670fb1504e3f187d8a82301247f5540f8a6a1f726bbc3e71aed5036242842ea8173a7c89e54098af61aaaa03c015003229b2a02c28f1cde1f742fe94051f0e07cc487903104a21feaa02c5fd03ea0d4c00b5403891e02b41ef848d121e0f2aa00c889110e243a4c4c98912614ffe09884a31f0e18b43178094a7fb16849b353fb87c23e329fcc5350a6e005402253f7851e005c4478ab4a7eb006400a801700414fce1f08d76a7e312fc2c553ef911623ba9f6c3e11e1d4fae03c81bf27d3186c3c153e79eee03ec9f2c07704b94f8e67a89bea7c31f54148896aa7bf0c7c1b453dd84a20e929edc88f1122243a9ecc25925321ee23c0cda102de05a43c0869aa7af32245ef8bf91aaa32029eac49b11dd4f4e1ff820f02d94f466db877693db452c7528db30dba1b7c36d823f13d921fe1a2836890fb21fc43e53cf87d236e29e6c0f10745373634a82d9025242fc8018dcd01594f2e36986b0a793117c22e807ca78f166403e4ef99d32244c3c78ef8a78b209c5618b74a78718c43198a62a7830fc41f78052a77f116468753bd8fe21a341f788bca77736541408042a15f1b2427490af21094ee62509332a763092c3db50518c46189462c86290c4e008446b93b108da11cc600890107d60f1c827826504560a3c1458c5520a2247462b8821104a17dc44d491d90ee247472350518c4618a43138021276211cc600846d18b20fac1e3828f18aa189446b8901209e313c9da882918a21b3443688db158a33d44fc905111914ede12483a0a763188c62c93b1120231429d8c6230c4a313c62c86290c4e008438c88df158a33d49db8c5b0d9a464c5f483f727620e841288f2918a54ede31188fd18b142563ea90950fb14ed647e8c5aa76720a472653b1886e188c3128d33189d4ebe12887b8881f2b1c5628a871226103c40753ad85e6005a9d5c22b05fa027c81893a98fba1f543f08538a7470a3c14087f8a72f4e8c2338469272d4e8e1d393a30c9a1dac46a53a7886607b40cd53a5890e005a9d1c0f7074d4e86227844d00f94e7e3f0896aa73b23549cdc45b08b201f29ccc58119a14e5e03e876b20654e5644788ef0bf21f729c9c485078d4e460cd807d03da1164954c2eb085946fe8df8c7280d701ac954528780d64a1a947c06b251d4a660359298a53b01ac94e529b80d64a6a007c06b001d438603590e08ed701ac3b5514780d6451a77ec06b1df93e5e0358f96802f01ac00b401580d6005200cc06b00311c0e03587028e0301ac38043b580d60ed266bc06b19ad340e0358d0280a701ac029405580d6015267bc06b19ed01f6035807c99a701ac6694cb380d632ca66ac06b19a94e3e1898446a71b14bc3eb538b80d6024c00a8019002e01143eb53898c4e18a49c3c3a5049201029bdc3e326f54b663c392d8a70b0c8c13053838376066a8bfc06b003245fa7b4c06b0ea61d547b4538180d61c0c42f537f80d6095c7c987b70b9a4a629becc0504e231ba099c62f0265114e0358452a6f701ac007913aa6f30c9c19283a8a6ef03c41fa83a2a6eb1b747a7537380d61f942b9856f0d32014a9b8c06b196620828c2c06b0032461274fc06b07961f6474f87d49fdf20b47788f9b114927a60fa8fee867b0f4c1388785047a1e945378a791a2a32ec4918d3b26361f241dc83bd067a0aac1c983970bca076c18581af1ece27a29b7c35105254db603586fd0dfe01f29b5ce9726354da64369327a64e36ea9b3c825103e0d3417c536580d6005c00a801914914d8e1a582f8a6c30c4c667535f8802490c5f888f717f23f6447e9304a6bb2a04564886d1cad4d6e38f8efea6b33c7c33153578be6134c2d14945803e167417d4179999e242406c8179128926a63f489a8a6ab04bc1e75353849640c29a7c01d02694cce44888eea03707ac80d5325905a2fca990c7e10fa94c460c78432a61f11b44b1530597de0ec45fb50cf83ea433a96ec60b09ce151270ace1507720eec51280b70442241a91cc6b10d56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x305c60d871f1c5553361ef8b10a983155480cc4cd0a712cf61fc83a284cf2cf482c94c1167a046c80c82672991532e56288de84cf18cc3188509154229b41338a54a99318cca61c631151d40666a194a309b2126ca63928100320054775850914d62954419901914de34548bf87e50fe2461454194a784e2253a59ecd432946046ca6094c31a86528ca638b3d294d530e25286310c66010402194c2a98f18c43198098967b006400a8b3d0a15520e63f8c8d0f0e520aa62cc81189a323c61d8c9518ee1e1c99654c3895a0f2a714cc9311be2b1c79e8c7d1c52322aa60c11b297552660639498a97f26ec45954bd86e6486aa5dc6310c66025aa5cce8729060ec480354b396ca2312a58d01d192914362b285c50a1952ae2aa84cd0a11046e312811aa8af2d94a588c7e8237046c00f945729561ebca5994b7002e06540fa86c51c16166417b850510421f8444d54b7869e52d6178822ca967127424f8016a957515c08d8d43295607d49d254b190563232a57c3d1074152ae3628195274952965ea8c7918f6301ca50cd8f1d2e3cc2a43cbdf192a32246478c11203a09c45378d15129d515e08d94a50aca15542b384d9290e1ebc3f087ef09fe1faca508e0b2952005ca2b81f52952005c0f681e703e211b433a94ab11362084176807d192652b45638a3328f24f240e480d10c823122a56c8df11ba21b480354aba952125400b54a986a60d2c4105487823652942aa801f09b2142c6a194a300f2006c00b819906a61b1440f94a90c5640bc3b1890111fe11b4a4353758f4a29bc6748d47157647c464a8c4d191e4dd463b54a980360664a53c8eb0d89529600f85090a0a1ebc2df94a1a942528e0fa81ed0d89528600b80ad069608b2a4fd493293b0134613949b983a0ec460f549983720662212c7ed009a304c6138c17183e30842128c1aa8d32fc45f48bed17f24d74a345493809a3092a3cc04d1845392662e8c891c9230ea08dc6250235374e1b68dd294f7401453d8f78a8d32fc45f48bf3200a2f9208dc01f09b251a43d7811b0b22167c2f585f51c1e14142b3949728f152460b78171037e03faa46c78d0f8d519e6778640a6fb311c3c68c449e471b74a3342fda6fa2f4a08dd4690f5e046c04f809d003e006c26c948d094a5244a498e0f07d601e403d81990d8a1c4c3a6873d0bfa207c17e822d04ca23f43f587ed29320e840268c13182e307c7918c20a9334284236846b27ba0344a4288df158e28cc3208c47123a3112a42d48518b9524e08d9469013a027ca4684a50f5e1364a49873d0bfa207c9d184ff28fa525e1da88d4a92b4f24a47c3df07414e8e00f85052746523aa49c09d003e006c362819900f206ec0db85050ace15943c188d5120552463d7809f003e27343f0828f0a0a523e116807b05f95236a3487af0236027c04e801f00361d4ca44819900f201dc28285550aca1f843f785ff11160bf41168491053151a608d809d003e006c23684d90a16350c284807903325224a4687e50d8a1c4c3a6873d0bfa207c74388fd29062d94a34947f11be2b1c5628f3d19ea1e844619477a8ee310aa46c11b013a350c00d801f0a1601e40cc84d90d8a1cf42fe881f28fa522e25488d4a9131d4c36254879926322c63e8c851922363c6e58e58a8df237c5638a3328de3122a3dc3a71a8203ea08dc6250235518e1fd93b6a8bf31fc5af8b9f190e2f746078bf7067b0dac19e5459992a316c38f8c74a05351ec629500798de1c7c62a442797462d8c5ef8c8119122fe472f8c108237109c245801f09b251643f587af0a0a517c03c85bf0e9a1cf494f88fd023522ee28d8c5682371c4c3f587ed1b421f7c00d9029200e22ec08d90a19872325462d8c8d18ea321c212d35d2009046e3f587ed1b421f7c2e9801b08da5194850822d084a0e8407f948511be2b1c5648acb1e6a378c74a8f0d14c218f432f865b0206046c1e5816928c607e408a8113290e146c28e8cab1c8e30d2a43c7df18de42c43bc50a18fbe1fac2368265290a237c5638acb1bc6298432d90a10a36247461a50a18fbe31bc62290a10dba3a82a42cc771876313464486dd1e0540a68148c3918b632347918c86a05311b4a32948511be2b1c5648de31e1a197c2429463021a2edc8148bbca90b30ec6478f2319115166213848b003e13642858d430a12171494f85550fca1fc4a39874d0e7a3a1ca2c88fd2907325462d8c8d18fe31d441587a12903372c72e54599d0e1c4ca2c4e879d0e31ec3c68c78a00f12148038fa1080603fc0b7545996ca11b4a34848528fe237c5638f3d1d2a1e8463d8c7917aa3cc460344278c4a136421385f50e7a4a7c82c947c884f516424584d9084e517c2b385550aca1f84a39859f28f351e4a3ed47d192151fe63b9251189951f66458c4925a631caa39d29f0e1a17faa2fc62b0f5e122c00f850528be16fc94f86c50e1a10ac3e6822ca8e3316438f8c72a8db0d9c19454598c4a5162a35c8671181516624584d91a864a7ca2c87130e7a4164a36946b08da51c2a2cc4d90916350c00f85090a16159c315929f0b8a109c36294590856218c38687cd045a08bca39947989621e0aa39cc9108da5194a398a6f28f2351c6268e57188151ce5b29473203a1ea4a3dc71f18d951e653b8d6528dd51de36e8c6ca8eb0e841d383f901f551cea359471a8d2) (ReplayFast.packedGroup 6 0xe92a37c62b0c4a22143f494f528de552caa686c4a8df324c6118c9128e23034239946eaae706649d685fd0d8955c640f834d104955be60e8caf180d55b6436956b983e40546045455802a3bac541801728aa501aab4c27f0459559e6258bf71c3e2f02a81cc9118e6312436e9502aacb026c44d42e9911a0ba4410419383260252ab1c83d260d55667e589cd0eaa239c5c088210692053a6e5c11b09b2515c31286331bea142c284850d1a8652ac03c807b0ace372c3f48e8728fa5584389873f2ab15586362878303c606626e5c6330c5618943fa95610e2651f439f87410e7a53fca5d902f051a324c81882632a96372aab0c6c50332078c3c1947caabf094c1d0555d8762301aaadd30717d95566649953911b62b1c79e87a118f9555e2fb8e0aaaab0134a675553887a1082aa8d3ad1041553e1768824aa9b07ac0c983cf0456025251bcc7318921b7451b50c9a9320e9a7b6cf6d2191552e1e783c707c6402aaa4c3c9078e0104145890eaa8f11cc5ff4dcb984631f46458c91181a20cc80a8dcb202d551614883ceaa8711cc6065541984a11cc607553f984a321c6468c0f10ee32ba81bcc07181640dc80b553d847a2fdaa9dc6f51be9046e318811aaa7321b44338c82aa530fdc1d144598e7a17fa08dc11b0b961164a9c87af2a5154e608d85cb0c4a142a22cc63108b154de6248c8b1e8a3242476cc7d19161e1c476553590ce20b44604eaf9dae4012508cc5b17ee303c7288bc088b3189422c474d8ea6222c508445982361d342e58df51bfa15542b287e10fde3abc22c86f100fa54c4a5482ef2a672084412859f113554c623684852941116626c86330d761ae435a845929524a7c40f809911351166386947d0bfe335c22c8433069612248bf552f83e2243aa50cc9319162f6c64294a1181954964168c0a9d5f122c3a64e9185de1ae4412474d8236172c3a687af0c6254a4a928e910e9a52a43d7811b0b96189435c8dfd103e1f843f7889b2a563abaa74d4e918b91ade35b881f0bfa226aa96c03f058d54aea4a94f4aa531894707552798463b845fa55259d22046c35c88e9103d3a4608d86b51d21548e6148ea1188154868d988deaa3f1bc403e551d9856314462b92cd18a9538ea8d94e311853a463188e90aa373b84a8ccef117e528de6118bf5087a28daa8bc3a707420f8c07d44a7894e4f2407d83f5074128de6248c2317b62efc5fa80e107b20db451b55159566351c46e8c92aa2707140e383a69d2318947484eaf813a3abaa85cc8b192231cc61b8c85230a3e6c7bc54bd982e04345d65365a7925112926d50b19213a463a687af0236172c6fe924d1c1e15ac2aa85650fc21fbca5e8e91076a12b41d094f49d23172c74884ad26ca54469e483a0a6cb486c6494e918b964d940e28711292a03fc08080c5041e3a42a87c22d012d4d96386848d091e1ae49b2550d982a31342888be6a6cb129c2ff936523521444a0354bd8b96383c2488c2319162f6c64294bd1819542e4639175157154161f183a4aa0731f4642878511d9516e67a945b17e9528e3c28f4aa2eb3a646118bdb190a45d4606474d8c4a1d32757c09f094923b663e8f4b19211d3608d82678c6237d208dc62511da046c31982670fd613dc54742678e9a07d413388ed2952528c08d94f9103e17f400c8eaf2a051d3613388ed29521ebc3a6811b0c6218cca8294fb01321664707917eaa0f114c1d348ed8c4a23b2a51c48b0e9923b63a682670236350ca5186332a0a541c40f88ed0bfa00642848099151e54263f2889aaa0f0d4c64f8096aa0b1b142158824aa070054547474d8c4a099c3a6811b0c62522c3f594dca9f718cc04a548ba9f2522c282474d8236099c312874ca9b731f46498c91076232123a6cd4329461d34a638d430032142ca45c07b26cd1d361a9881e84cf046c133874d08da53ec3ef87ed0c66122c2428631154a29b45358a4d2942298aa0fce971b1d1d36a4586250e9946166118c8b1922507c5fa400f87be003c1d0474da30a536c08d874d29761292a80cc8d181e321c7988bdca9e7231c36e8a3b188d539e6478c95189a30ec64492cd18ed486ea738f6d0a2230845fd8c1f24362f22a73cbe317c22fcc5e294bd17e1509e1b69426a9af309ca798c94a547312464594e71921433e60f92a317911d36246918529b6099c3d794fb0fbe1fb43f594f92a021d3469490cf084934a61f58d288e9b123439d874d1dd6500ca6b55018fbe0fac3f587af0d8a52641d2862b12021092867c73d219e501c2889364a9ff22640a754fd802a45faa7dc11b299144c68988bf8a9f316fc2678504a9ef52541ef85bf074a526436254f59846324c2888bf4a9e7323ca0f8bf8a30b099c08d84930922536c8c254f198de31c460294a717a553be9e483a6a30b18c431994c7251229ac524837322fe1f7c3f68a8324364612a76cc2317ea0db420f54eb984a32542888bf6a9d3305c2888be8a9cf30dc63992cd190953966498c8b186e31646428d8f0a363a5c5ca516ba2d62b7aa71c82d184153864168c8ea9bf305c7408baca9bb18cc54754db813a382ca5154d98f1a264c6c754d7a9aa535c2888c151842304c60f92cd1835535e5f88be517da2fcc9668be6a9ab013461342678c4a099aa69ce0b099e0262824d04917c553466188c7b21a231b2a67cc21183a)) (q (ReplayFast.packedGroup 6 0x36843ef87af07ee52bc1d2862b0c6603ec72488b524370fdc25b92b9274605c2724c4d91b0e400c08194f712021c4ca7390a128ca2d448f844258fbe1c343f587ed0c5618cc212853b08b2392445a95612a06519a724d21b1c91519eaa4946707e2402aa57c633002551e661a94a717954a9647b800ea2eb01bc6224f0b9c52316a037d575190d004e1d383a107fa03ea007c0130f5e003c03786f51bfa1f843f78f0b29ea324c642886d0dea312461185cb0d8e1364a4a8c0d195e4a945634f0b91e601be007806f00261f843128dfc80df01bc00785cb00263c2c6428c9310da308c3d787ef29ea4f24a4a8c0d08e632bc56394af22e93c2e6fe86ed120501be007801311f21894037481d990e316c63a8f0b187101be2e586c70f5e13643888c91189218ec5198ab92a26549a007c013103a003c46a806f0fc65404a3c406f903a004c00788d529ba23fc6398c9309b2321461b860f00de44daa80c8ff001d51e62309478a9bb13fc1da54a1aa023a5ca9f541d821a4272724cc27191e32245ef8c1106e609c43c68e4912f1279685f935082b70f1c0ad83ce83331b14319819888bb024c48783cc801f117440e8013001e18ac4f24e15905a229a4f2c62513ca38543f194dc9c2b279428285a70f5e13645898b5b1736308c6458c9119263124a9b8c0d29ea0dcc23988670dce54546578a3b16e22b1c56284371c3224c45198e99220e19040688e1507a20ea2a02d0211cea30824f2c7e10fde324c3c0cc232a865282007c62b103a1e0422e80130f5e046c4f2800f0fc6189429d870d09b253e428285c5280a1164a3e5405a83a489a007c9e5103a1e0422e80130f5e046ca028503001e53d2065c0cb0081551650a8a9aa80b1fe4aa294f507be35bca7b83a50ec617e4a0294ceaa8b14142e2807929f21fe4aa2901b0d8a1cf4a6094ff052254ec3ee554580f655146b794ff06d211ac39e926f07921a8425c8782ab23013460d5587a00e55aa724ca811c91543e6128c1b0dba30523c0c45d103a004c3128780a74707cc9d1526ba8e2324a3c0c78124d61f8c3f7950eaa9f395c60d550f8c565376649948b9846550ca7253a383d61b12935c7810f5e4e8c28285c5120649ac31586a11846322c6488c9329ea303443383f508e60e84a8a843714754e8e2b3856524d6240a6e5d56d11b51e0604d87af0f021fbc6e5478181361ebc3c08dcba74653ea3c0c7af0f01117640e801302361174a6e87e10fc6273431294f90a0a522c6e5881f2a9e171490c89030c5649ac10386a1097a0fd4a7a54dd903a564440e94dd12050d8e1b18328a9bb15942b3926b0026140440e87af0c665374a87859f0e7a561c362550fa75a543aac7c04100862c1293dc59f24f554ae1f083a093cb207400987af0fde1e0627f952a88bb2074009845d2b1e1f843f18903139a189421b84d929f214146e5882500f217143a0926b05a61b1431586a102ea406c259878101a2308c6248c0d06e610843208d6513c9563e40e958f2b231894ab9d4f90a0a522c40f88252ae201e400d9573013a226aac7c81d2b22004a22ec013023611743f0958f27920f7c2df83c70f9a207a22ec81d0026046c22e95918fde13fc9e494f488bb1fe422e958f88d61894282541d87ce00541428b7d06ca0484a0e445da79211742df958d904a4d9c1158dfeaa1f2084733950f1135489eaa4922728cd49ae3a0926a9177320c61a90b51176151240ec8f31039561662a8e811775555e62b8e811779519e1e780932b06010a6a8c8ef2aae1b12186c8ad061a229244bd46718812076009811b2b0a1d5444b8fcb0c4a18ac31988ef012a23e440e4a378842107c19b82e4903b026c00987af09b235443f784ff103a08b414c9495200628dc648481d903a0bb4362818b00f9354626c8c91186e31cc6428c591892183c28d92511aa21512ac5cc171c523b824efc9df0f954eae5f3925117d9225e3aa809b013a1ebc312862b0c6623bc04a88970fc21f34282822d00f64eaaac2c6252b0945b65fe8c051802183c8b6558997fa384c604516d97fa45b4604558591f25612ac3c19900f206dc28285670aca1e0aac2c11b0c66561493c917f111a5544a5d558589b251f2ac1c28b079d56061b98f60aaff311461e8e13185155f6638894f18dd54ee81894baa8df420c5c54e2998a21b7461e4dcba9f2522cab880168027372ca9d86250c66235428585090a1a350c03c85671c52027404d95030026207cabe889b08c21fa4a3c413793120902009cdcb2a7618cc312850d1a86142c03c85090ace38a4a81856b0c56046c26c88f311aa118425984b701fe05cca3787e92776324c09b9471002538a6312850b00f601e46a186331b9654ec714881f104a55cc9b34e299b9623fc6e586251a8654ec319850b00f2066436287130a12159c46a862b09b255f423084b3096e51bc07f8ffb27761fa47438e28aafb23cc6e5557b86e63032abcc14f205e2ce2abbc1131c0d55566088e811785537ea6f8bfaa99f03140204e29992638a4aaa8473183a38ac61040139d0e324c714953911b6533c56384731d2a55540098c84aaab301c7158c0aa8df235464984612aa9372e08d84d91b9618943198df50a1614242868d4300f201ec2b3881f104a4d9c115957328de540e3a09560a8df1894a379502aaeb1b74637554d87e6) (ReplayFast.packedGroup 6 0x396463e450d832a10d219ece7510ce2582047c5f90bfa1f72007c00f0812279408d84d90c4a18cc04784590ac614246a187f10a1a4a7cab88a670086010452a8035144e026404a93c3149a0f3c9408e5f0679143604788fd0a1915ae1b58f01178d143626c862b0c4a023c2b185091176277ca41863308b2486ca2b89e50a1601ec3f8826300f203fc2b585672956350c286800f023622dc5318195274610bc36283c9086e1c4ca4388c51faf54e47644a638c563a1c31986251fae10dc25b88c502e62ae409a8f3d1466244c1e4903706d64eaa4efc901011d22ee47b808e8ac7189404784590c6618ac007811b09b21fb43f594f90ac64a7c40f94a5008629a402093c30042293443188f5079e146c54c92890c1e09c44ef4563811e23f404786250f5e383c2e2862b08b21fac29d94f90fda003c4f2811b09b2158c47b862b0c4a2404a7390a128ba54e4a80937d14c622ec0ca842f086a10dc954537d986a4d6c63848bb9fae10dc312862b21425404a73953914c622ec360843525530b4c77648bbaa0622ec55c8a3a9faf10bc3b786c128e652d2776c82d1dda28ea531d37d0f1a53dc64345638c6618ac533804314d201049e1802114d60f3c28d928906d63aea22cc7df0fca1422047c00f20b2023a1aad53d17b9023e2b18625011e52ac6a1850d0c66003c08d84d90fea3f5c90d94a50e1a51f4a69845928aa298c178827f05860d527ebc6251a8618cca8a84d90c4a3c8e47c947c8ac7003c82c808f0c4a142c03d89e50a121fa413185672956350c2868633001e046c26c85632a2a18cc312892d2a865374a3e873d0f064e5425c842d17b631f45fa8c8b165a35461b58d5e925b025c04c809529fd158e04789e50c4a142c03d85090fd2098ca558d430c66003c08d84d92ab223e46a88a99154e3c8c550408f8c662a3c954939d0fc6003c312808f0ace53e4315869b29a614142d3807b0d42158c3d7863313ca046c26c86a3253e3544a60809f0ba61cf41b49395085a0b4c9378b1316b62e6c5ed8c4919223164649953717ea322c60686e710ce24b455d8ac915d23e0c7eb88dc925b20b47868a8b22de203c4968810a8cb1e4c5118588998f331c49e52a98c662a3c00787af011e159c312856329f218ac34d94d30c4a53e4aca800e811f18cc54789e525524e7431287e10a0a1714a7c87e30f5e18cc315800f0236136494f8d511206534ca60873d0f064e540fc820f097210b45ed8c4918b22fd45df8b2d07a6387c070810d011d24b63c9892ca8bb519462d5395a72a1b142ff842928b94e563e685fd045a10a43624d519aa252243b7939529695226a448435045a1b043e688eea5531ebc31992a92aea2a3c31294f9001e534c28285c52b2b18ac29d87f914c61cf447c9472ab272a1c40755758c662a3c312939d255253e4007929f254555ce5318a8ea73b416400752a98c4a003c27f939d001e046c27f92a90c662a3c26c9573253e51f2a81c6c528e60654a8155738d8652c621784350636113c03e52a98c662a3c27f800f02364aa439e874129614aa62b2800f02361e0c25b820d25515586175807caa7f1b0ca4dc2f708693f362298fcd2a0d279631289e4a6eb112c75552a9a55201f24f2c00f023627942e58df51bfa114c3d787eb085a10bc1d3819726e9059e1d381670741298e00b827f29692796007811b13ca18cc9a084d92936142c284850d295601e4a9f87e52ac2298c225842d0452004a995c6dd188d35460ca87551aa1298e5538a6314aa2a849958a98aac318cc9a088f529a6486c94f870d08b25154178921caa87027404d8195113210d411587dcaa7f526c285807b00f2003c08d86332a7e112c2169543012e0beaaa1c44b085a18cc114947aaa7f003c08d89e50c66545694f8a8e9cb339646508e3aaa07005c14594b4a9a706543a086c4a937003c3d78fa12935522621482f11aa25224a695501988a320ca7bc06f1e8952e676b8a3aa9371ebc007863329361f84a5c54c18c561ebca6094dca96b52d400b54ddaaf254eca7f54d38eaa005aa5cc50500f251eaa58c01705e252be3608434a8f7112ca3d549b801e046c319949b1a8a1fe2a52d29f0132528640f95711135526e3d784ff08a6541c216842f26eb224c1758a8e93cb16fc6a184530f5e10b42179507032e224c17782eb29a5003e00788fd13c94a969d18134a01f027c8074e4986e6392290dc09701320254a2a516d876230724f2c62513c9433e14883c693cb1094952800f0a121fc43f289e522da527a4f2c00f084a14243f287f10ad6159c2858df5254a046c8b684d900f6350c4f283f7295e433c1d0822f04ba08a431588252906526c743921b29724dd290dcc0708e65292867c4372436515ca509539118a2ae45598f3d1d2a351c81b8caf219d486e1fb9571104a18ac3198b6d24363ddaa57cc81192a32246268c7726571e1499549e587ee350c26c8d871d624e8c98a94f713ca0e843899011086e207ca4194b315722acc79e8d4723e252c28b6c901001d109621288fd001d22ee79a8e9529e222ec5ca8e471d2a3cd48b6947904e2146c5e744258c4a1092a33cf6d184a321c5ee8bf7181e5504138886d195e0f4c74e530b88e63a746574e4987ae4c2a212c00f0fd61f7c3d792a50236383c6fe95730b8a01e43f594f91bfa10943f594f90fda))) (q (q (ReplayFast.packedGroup 6 0x3c3435a8e4721a622b418685150a320cbc1b089b3131a286413c858905c220529e3c8ff23e248fe315926aa07b069c3c0903d08b653d281ec3df08c20e843d6825919ae23523c0c45b18461e0460684730fde52925c2c46111a9116e0d38b850ed6116c0c7884d2a7220a46428c8b0f1a10cc21782d308da203c6c789db95162b220d3c1a719250c7637386e51c31069e3d5948b247e40f40d383e12a6d069e81e87ef186e522c642886d063a0f9c3158c590a36276c5638ac51bc63a5467a89e11b061f2c3c88265034e11b41e681031ded276e81e87ef186e32143d58c91063a308c436948b247e2fd43158c590a360a741d58b9b16b62c4c46e91eb005e11dc8d68933011a276c4dc93c7087a0db4462920115720d844e08de3061234641cc866102860f729e3c829108a210c3dc8ccf049609540cf93c726cd40f6a45831d184614445fa83df063a308c2888bf5247e1eaca9886310f7209641289367151e166403e80ed207948fea458c8519220c743518c8b247e1fbc61b950b04ae0f841d084372972401489b550b986e322c642886d18462e6c5ad91852a162ae455987671d2a351c35a900523e223748f5851908ee1cd291fcc91063a308c5ed87f9191620b4642878d10da18ac91f840f958a33d42078a3aa47f316429f8c8b105a32143c6886d17362d6c58991f111ba47ac72e802f0e66189448c8c49145a102c53e8a9322a21ad44528e07247e0dec3729066881733d4543840b1475522e642886d063a308c3d58c0d08e632bc5638ac51d2a33d44f08fc72a7a1fbc0d38ceb0c56522a0d3cc2319222e6c589918517ea549c5b887fd260e374c88085b91052069c1698821104a24d42cf89ab11360cac172553d981a3214436831d184632bc5638e951f8e2b247868ac519ea3a646488b9b16b62c4c3fc8bdb0a7e09c48b791d10f8e1f2c3c7862b18b2147c08a81131c0e2424483835d1456448494888a7115a16e4308553784ae3bf43dc553382420102a98c7ad109e4a62a8fc78f0f8951ee2ec85e3152a3a545ca4ceb84ae1ee41f98efc85170284a3d828b2a65278e4148cea9007278c563841d11ba0b4c40154e581a63772a3dc22b0141440621e836d0839160e1378582881710fc220840b220242423d5c7ab02354b6e21e8e088e774e84a06431d970a0c748a3884f031e4e84319863108660bdc54744a78d8a206c219431d8e762e143d6831d10be01e4319862528f50c76225807b00ee0c74a7292db0c4a129aa8ad53911b91cee3868b8510521cec3f795150c561214a72885f0b4e170c2e785c90c4a2c4c5ad8b9b190a324c6488c8b17b62fd46248c592a3e1c4c8f8833d123a426c5638ac506be09ac1b88e9519ea1ad4778851d0dce3302a8fc633090a1b140ca8631254a489c54782650ede17fc48e855f290e51c2952c3cf078e0fa49525515990a322c5ed8bf528c23032a72c44d063a10b239dd4e50e26324c645873b1ce953963fc870d170a1eb4a72885f0b86173c2e486330d8a0654318862b0a7617fcab954e5a9ca2e12a81cf0d1ef154063c69066a9cb0c74193862b085a11b4a7254fb987253de61486dd185d537635d8434a9a730e428d8c5aa9932adc410548d890a10b25c2c00f0f7252345c2800f0f72532455b905919ae0c8c12792db2985534624c8497002d53269a0825919ad2e165c294c9253e0bdca6085990b3e2084127807d1136063ca54949aa9834a7c17b822d0b3e20841a8889a970b2e1464954b58c6218cc53651fb9ace23725c2cb85001e47eaa52c62b29c91cee5638ac91d2a3c346428c371922322c8028f7918b21cec6394b85970a003c3dc948d849653225c2d5312912523412d8213156e54e4204842d086e2e6c6428bdb1922322c51d882d0f1a2ae45598f9f1dda3a546a3835f06ba0b8c35a91f111ba26945c2548d956e0c8ca98842ca913003c3dc5487896e1e0a35ccab70d72096aa41c3f5279951ce31894fa8e23487c38854558dde547aa10c48528414e7622188c6a3f718cc791504580f641128bfc42f08660d2c17d4f238f7218c41288a8e8d730c8c21846b5990a2e54645450b87ee2c42133cab915763cf47868e5929a1003e312800f0c4a046c3f09454801f099c007411b801e172c312811b0c62142a2b2cc41084b1c7c61e411b823618c421241c7979e315462b8c0104e2523208dc7af0c4a003c2e585650236003c0e38cd70d7642f2173cc410c1e30a20e3c2e70c4a003c2e5811b09b23c8c35a81c70e211ad6378939d00f90b9e3d78625001e172c17385658c62383a009c45300250b9e00785cb02360b9c03e81c7831e071c21742e78d6a003c08d94730aaa15949ce870d05ce1ae42ff42e78236003ca3984f700ee1ebc2e5863305ce45fc0ca91fb012951ce3129455801e172c3188504a7872f341388bfea7571e146c1539d94021af485e5395808a010433a5359a74210c26e2cdc50a364d62995cc1318363c0c60f52a9916e12f2944c60f186d1ad635a800ea3f70bac21a400f8c62003a864c3f125492796a2b89e4a06f301436e8bfe93cb323461c8c4b18fe279463a4e5fa65631c272cce59202e2fca72cd01721e22f62173d3a105ce01f2533d1fb2191298e41589e58f0e219c965436397ce08f45e642e785ce0d8a4efca5d0ee922ee563878d1d2a360a2b1cc8b1922) (ReplayFast.packedGroup 6 0xca229dd47111e6046c3d59471192218c4312862b0c663124547853b0ff22f6c310886311162234a7e88f918e64a9436e8cc305323c8c12888190459188629d8bdb0c5631643128c491922046c3d58c8528e223bc47c84ad092252a463995310dba330c438918c8a7718c43198a8f0c563164648811b0f563214a3887ef049630dc3dc851b0a76218c445888d103253f411695fd04ca2ae474a87ca8a77046c3d586310fde51c429d86209987308c6428b9b16b62c4c5fa952706da2ae455d8a331d2a244c786863b228218fc8a8878f22de4534661518d984630341b98bdb192232145cd8b5b16262fd4a93843d07a62ae4891924d1bc6244c06d8471231914ee47c853a8237308c64294710d461fd414e960d2c1e32443128c4902361b74b0c411b9922322c7788f9b02355836b0e8c8518fa1e143fa8c2328e2222c44694fd092a23cc648883d0c4a23e46248c732c2e0dcc1b68c0d2c1a2fd2476ce9919cd046e645886518fa20ac45388a5192223b477885af15722aec79e8a8b1b3a407c67f83090235069e07181a6ac3b51c44798c8518fa1e146119471192220f431288ef189223e42488c73181a0dccb0b561b89261254a7e561991f231cab0bc6dd20cd585642c824f0f71499612b92648237175416f811b06c1584e25088eeac2306ec03e560f91e651c2b06c62b07c20afc9dd560b97fe2f8470b8baaac132fbc3c28bf0ac0f094ca955603a28e205c3789602ac0b210c660560383161b12b00c78f09dd4a9625186310c66400c29e80950d3e014c2b885bd0c3a213c2e387b9044e4a92affd58b17d157f64149147102e230c0c586c70d8957ee12a90f8a31b1e3c3c889091c0e463432d552d9de2320a3a6d4fb1e1645d480295e08c4323bc24a8493095e12b4a5480ad002e00543d6952c8a77027c2cf95f9104e207c17c884f003e18843a6862b0a75407e3c6901eabf3167c56155f7892223ba15fc45d024a0afaafac1e703e205c2af9c015002e20f452a55f198f245d479455ef87e60e8aa29c59928a557b61b384bcabd740ac46155e980f2173c0cc55e79896385c5fb54a9a95257964108b6d0f71578e00b801914a9577eaef8c30abc3397c64655df98f2384c62955d9893a3e5c04b55d182460102a38c0c31925453e5408f0d10e24c6c19788a69d2338f432f4cbf90e222748a78ca4834f036c65f40c3834e030c63e411ba45a28844dc40c38186322c08d8bbf2bb22fd464295d1034e1fd414e88ff22b631cc4158b9b162648fc48e8fc3067a2b1c1978f3d146622541b091291369129e8dd8ac68187321408d8bbf2bb22fd4ae895df18e63a4465986fb00d6456c414886d0f0a030c611836d1a5641ec4c88a93145e22943b48e16818703840cf88290f0a2e6c5ad8b130d46063c253940d0e2630343158c5919923a040618a3c9d23577c642886d0f0a57645fa95d11d224164a384e91abbe321443687852bb22fd4ae88e9128e3308c31594711a55577e47f95d0abbb16f430e85f1103d046eae881a70fe61fd402883ff11fe321408d8c8b247e4a3641591f1123a0cf4563826506ae3cf497182c6a12f0d24115829a8237321443687852bb22fd45cd8b5b1626069c3f995d111fe31cc351862b28e2316484b882910a632cc0cf86fb0412046c3478c491e4234ac28e851f1846063c946873b01a2303466480c3147a29f432f8cf11b75030e275836b0f0a34ac5388d11047e32fc48b8113018625cc89681871bc6075c56388e282375744aec8bf5190a1e1431590971052069c3fa87f311fe51c443680510236236a84bd5d111fe51c4642886d1a56308c82c8e919d22335a695d07b212d046e5638ac91e7a3a5478688a50c021e14436811b1a55576e65988d4abb357440d387f52baf0fcc23083a1049218c43198676abab18ac9dd55d391aa2cf40788cb2aba3069ca6d55cf87121e92a0dc6c715921e0c7868601114909fe13f941aa77718c431993baab9b1f6c16355cb85ee08b2ae4c1bf03820e8aae3c3b1189557161d88c5aab870d2c21755c1950a29ba6f7c0191bdd56fe00d80faab7b0fcc12982c696ab0f9c99d8b552b1d56ee60d836d17d956e6615871f185d56de05580a70ef556d605580a5170656ce28d854cab6322546508d8aab5f094ca3a55ad91864c1ca8753fd803e4ff2ad5cc1b1dc22fb2176c24705da0ca2ad4c04b0a9d569e2cc929eab4b2a9c36e8a98a8a3514403e553faa7e4a7aad1c8810a3e1f12ad0c3df078d567e13283c6ab3b4e84aac559b88da55622ebc5d70f89566687088d4ab2f1efc32d427d8dce09f2acac4532ab310bc216818f2ab155261ef852d0a52500c5aa9548aaeb09bc441931aaae74f2424292af085a5566177807ca5fb00f401d87c8a5af111497e4ead8dc24b5a08dc4d91d5a046a9a1c3192685550e0818674aa7b1b9c90788c6aa1713ac42387a0a973177c916531794e233d498b54a5940613b21c2ce3b070a2892a45c23d25b1205629480448f03351c8f846b5a8060f220d3c1a71925116e3c08814834f069c3d5845b0d6a21343dc948b184623fc81e804ca917092c12a936719ae4f1e2cc9496a07b118440ac25919ae446a3c0c323109a0944870859926cd1ad622d81a70d4654e43c083ab190a308c645878d11fe31cc81e829d0fde30dc30793c7158e2b145648e95150e)) (q (ReplayFast.packedGroup 6 0x311c71c8e57087a597e6938a3aacbb5964a9c965b158a33d486595e12a35596e72b8caf1809596663b94e1191e595e3c69616acab2fc46448c090e3e42044ac56539836305c6138c210e3e426a43bcf0b18022fa462e887725b559461fd937eac9f2ba49838e192c6725b44d19632ac9b03a41d1508b8a3627046f189130732384c330878f0f22036c0ee908aac97248c54e56499466378c74a89130c7e19843c78791016e33c448487cb10e23292b23c2511a0959163d99643a9f255c6ab88b6d104959061f28d94ac7f0ff4774563da4a2225ab1dcee91b2958de2028ee8a253240489456339d320dcc7c48913083a4644403827723a115be28786010add19b61ec866c95cb08bc572512991ee44a2af8cc4317ce2c945e65587990e1a1434c881ca253561c89495e398ea31b463783b118ed561e1fb8401293d44a6af18c87188a31e48ba883d2be22ae45198de31566351c55e8a610236561c5f88c1f06da588c21e89c119122e4c5a98b0b1fbe47acb1b8bbb01c2445c1cc8ca5047e44a2b11cc891616315480396170cb6445c8325587ab0e22f43408f471865561e64496232b0d578eaf1963318fe58ac5fb8785184a18acb1ccc9528b234aab19d5e3023618acb19563782360f6ab19d16d2c6631346408bf9107a1e141b69616ac6752a47e796372b8d578e3159633184a31fc64a94592c561e1446d8ac71bc63a5448980911b760dccaf15633a2da38d4ae396332c6f0ec4b1ac6dd2c52314c5dc9029236d58ce8b68e352952046c7e755c7ab8e310a7bbc32300f9365631986311b2a4a8c7bb40fb818e06e407d563199da0e8ab17c1c50c5e03ea6e2c78509d237129d5cc4b182a31347048bfe9eaf146c3078f56825f04bc0394fa9809a307a73ed4811e0137168fc863a9b6b2b1c0818fa88237046c47e86251cfa37146228db517e237146448c1f02364eac63c87ed0a214eae6e28c87183e2e4c5a98b0b023620f49838ab91e7a28cc28887f1186613a488887a1047e3d1c97d86410dce47fe06d91fe9b6b046c6e28c891b6a320c4808c87105a31146378e431566351c72e862b18a936d608d89011b6942c61248f769b6b371460f8c8927563024239811b18de45d4b1790b10c5631546da94acac5f371460f8c89275630242398c872be22acc6a3862b29594eae6e2811b051618ac9d59625990e57c455c8ab31bc6351cb11cc6f19123154a56912d25eb11b497a52c987a60f645d54dc5823623dc6e2445d8792049422e4dc58c5618946e2811b25921fac3f689012c195516aa2854cac3b44fc6c1560da9aa0134a7494fb9836543c38f932aa593189473e92c929f531ee63d94e713ca0ec4a3b5503957228cc32254fb82362404b0e52c982361fc431589012c465894a7d94a928ee31349648c7698f7515ca7389e51186583455d8c3118da540c63d562d869e0a6ab15c86d192958a64368c80aacb0274ab255e7abce2f02b13c5cf10c1588eb11962598fe20746255623a9523134b0fcc811e8e30eab0ed49f1b8b18946e2537984b24de43dc51edaa722194647518d852a3ac253dcc4714f630a26e2cdc51cfb23dc08d4a7b988229ec61e4dc58c56587408d8e7d0fd6371448090a09b8b587408d8e7d0fda1fac8f689010a77539ca9c961f0f1a20b4a7b918d0a7637149668c3ca3db24043a64dc58f1a401453e8a8119ea2a1c5648a3b23da203a3a6d4e72a72587c4168dc502061d34a7b56219a4e390a3a6c78d2a721d348c64dc59a4a361c132846d283e253a3a6c82d2a721d34778891b1572183c6f18ef718a11d36416878d2a723c2c3a688c11b8a29f45408b0316962e2c398840b1592363ab0fd37d18ad587673e811b0f565874b0c54f7ab7253dc8dc561d87ee54c2b0cc7b904b209449b3859f2976226caf2524d9bc631049268c3c85171fb43d583e52a6218cc31887b9051609440208d249cfb18ac73e560fa99e2c42b06c3b129cd551e2748c3aa757240408d4e7d8236240473e516da2da309a73ec11b2a8e31fc625881d0fe2583240ecc7518b61e145cf8b5f162e30e4274851b0c1e3bd440e8f570e3a1c845078a0d14e2345468987a127560c4473e560d97ba23dc3c28c75192a516443688db158e378c74a80911b763a8caf1c10304ca3494607559f802a578a964c83d259138d671a8c80aa8f551c08d959f2bfb23dc613559faa8e046cacf88f71901567e08d954711ee38d2aa7c19f00f938d63c28c4d18ee20f436e961711860dcc55c8c111e7a28cc1f28d9d0c7e08bc71a5547823652a43f8921b22d952a61d88c3118da51dc8148f0318a54a9663d8c6d28ee314c7ddcfbb1cb9486e90d83b1160e31b4a3b902918a6301c4369015237238245638acb108a11046f18a611d023a4290dc3f711ae18cc318921b254a4d441138d94a54b04f41d88b0718da51dc8148c5310da395c5638ac51596378c67a8a61225a2dc448f8e3ca547089c021453b97a63144602851b0a75493638f8e12a31b305c6c18a811592553a791d547182921de62e887718ad38e662388771899330e1e98bf48a770dcc89f8e38823751c408d853b2c1e330c3f7862511f24a8a661c53b2c1e51c43128bdb191632444168c8510ca1e3447c8c49190a308c63986dd2c2e230c66183731572303474a849107be567c3e34621821a0f5c1de432984aa) (ReplayFast.packedGroup 6 0x31246428c91087a26444598913156626f44dd84c911f2324c4628829060d5a061b382551ced13261bf9184860f2b1c611843d06da2d6c5cd8b1306fe1a8c462952725ae00bc40186e5212246b423b8311060e0ecc264567f89fe01f2b34c0211892308c6428c5902360dfc35196690f0a1e3463e8c8b0c0622fc479884d2ce64abc02687b309fe095466b94968c071e34645878518fa1e443c78c7316b62e6c5898c91087a1b74463860315722af48a38a3314c2067c9289141120e25ec4fd96770b5e183c27746038dba10f43c8878f0f0a0db4463925515722acc55e8a331bc634fc53092511efe450426c8907121a24243dd897b13f625c411796770b5e41cc27786612116180c8c894471ba559a601096559892308c6398c852cf232444798c9324d64fb64368d2aa28741849bb8ccf21ca450a9bbc841047e3442957cc912cd231f2207c82d081d4a4646b949ea50b2dc494842bfa7da0afa0cec01b033936563158d94825f006c0974031894200c292cc45f26ed46ae1b8925888ab11549575083a10646aa938c02725092c266b18b0893db0f544f641aba10606aa556d271155944265a69108a0e700f48394f91a4e23e429c8c3df2ca90afe1fc82be833b4e440ce4de58a3e3792018c89100614fae0e293eaa8933ba4a244e658eae399202bc37f00ad09ce3c88272abe70064af956038e82580ab3ec48f1bfd3f3603d8fcca86f007ca1b487b8f1a21ea6e6c3e31b9942163649084a69b0db49a655d9911a5762adec3672b7947b63de91ecaaa70db4aa953818b9e4e02a5cc5ab297148b61ef8dea928b027c4a252058b5648b2805c66f2015133e2679204a50f0c9c943567b999e38646528273120d59e61b686dd16323b8273bc3ff1ced59de70b87710ef61c840ff5675a29a13bab39c84d0f6909ce43882730f8d59c64378ca4acdf1c7c7e1566d817228da010c8fd004159ae77f8c30acd321343d99643ac861ed2b33c84d08b61ed2b32c6311a093f765f68ba91fba2f82b31c71f1faa3972ac2d585181159865638a332c61597612c87b49eaf31346408c5d191231dc7ab8c3aa59720ac9654fdb9fb630f2010c62b0041596e74d909cacab095ca959653896a0b42a5ad4fb04ae44a616882cd06ca0a6a010c901004121de2e187b28043046c894887707ee53ec47b8021190e31d462d8c9528b258ac46d8eff158e30e46f18091020652d460796531b0d52d674082fd9dd22f02010c11b225221dc1fb94fb05fa18cc318802085fb046c89488771bc20fdca7d94b505fa590403693cd016218cc9ecc63115314f3643195391fe218c49e6850527b13b7e76f963085fb52d408d912910ee378417e93ab18350bf6a5a811b225221dc6f082fd275631ba17ec11b225221dc1fb8de1296a46dc09e886d2cb62b1c5628acb1466378c74a8cf514c2524c774811b185e4dfc28d82fd0f9552d608d912910ee0fdc47b94fb296937861fb88f71bc23132b29c073095258ce12b952aac1b29cc61e4de1988a21b461e8c410e3e236c563924d185258ec6f054fb84a24a6aa49cb710dba1c7c69a891f1d2146de8db8c1f18362fec5d6871f10da3f5446d51b7a36e31bc60490072b0a28244ac51b790da596c5638acb14c246dc1b98bab180a40dc9ddc71f226946de5638de31d32244c97593ab206e2edc239810d0cc21f041e04de1982a31146208bff12b21c7c5638de314e649347748c2892a31b746a78cf5144a18fc890878f0f2203544834877a25221dc1f588f7120225446438c5b29263254a2c8eff187201b49dd4951a25221dc47b89010756254461e8f0b182e2e0c5a18c5117d2562c62e8ab915662af402b8a331382351c5308fdf23d6445c7b389d51bc204f403683dd185644143078d310ef5378661e8e1717652546894887711ee24046f0806d12a22fc45f68bf926b62f924a8c11b225221dc48088f71bc201b4b0691b72c6653ecb29917518de401c4a88c32aca746dc08d863310da593c3188d0504965692b27c36d1dc24bac55c94ad1cae00bc519891316062d2c5c591ad22821e3c3c88908ac67309c1b68e38a36f31146208c4d26b630a26f0c8f7120237845f38bed17f22ea489986dd0e3e46da6f0c8f7120258cc60f8c151836543c6138bad0e3e385c4368de0ac6721dc47b890107d64eec02655b3a2ea2eec92acee11ca325bc70b4e39991238e4b2c4877920221da51fcc45189a2f9c5ff8f23176221b451f8e5090ef21dc6128c8718ea316c5fb8c0f11ee3254a2c949312b2550477f8401158e30e474c8de31ca202445e081030d320144319949090ef44a408d88f710ee305460d8c172756309a43bc8f710ee31547858c0117d2317443692da90ef44a447b811b10ee311463793ab191121de894879911ee21dc7b6811b0d4638e492a93ab16062e2c6028bed2adb21b423988dd158a278467a8ac7087a382437386e52c9d4eae36e871f25d655b472b52558d462bdc5bf8c4117ce2ffc791843d12b221b49d58ac7158a1b8c67a89e1260e58cc8904e39809a0a7463b8b1b16c631345fc86dd1dc22ae45198f35122651fc70b863f22821e3c3c884d91786034448387b3124e451c02582091c7230ec30795b29c731a6492a48779eda21dcb298c1e90ef38e443b8c549c7338e45858b53188a45d4b2a8c6e9c7359746208c4d17ce)))) (q (q (q (ReplayFast.packedGroup 6 0x1984389851b023657dc61b94fb06a20a5412b939100a24b820f4cc4918e6308c05888f319221b746428b5b17362c4c1b98a25132228f452d8a7d145e2acc31f80d12c2e231c5b8891f108610dc667944517b6348c65f8ea2816331246428c7d0f0a07a4606849100be0f7c1e3810304ca4434479878518e62e6c5898c910dba20f405888c306f60de455c8abb1bc6453c32f87211c0d07a664288f306e631f43c28c490163324483a8c7280df213422d96670f561ee2010c02f00421c4c05888b111fa0a2c0f48c6f188a31540378c8711ee32241908d4f19ea481c9288e4318f2136441496192a590c8651e8ac5225a55ac97a88de83d300bc14583f7016223f401087130f0a1e3447b900f0a76316c63a8c9518fe3234808962b2aa2236c3f58ac729f63fc46f18b9d279202443b1810303ea07a46c384bd181e0c8474088b3178114ee01780b1051623dc3c288fd00421c4c29d874d182e543c60e8edf265514ee47b878d0f0a14ec60b8c151836249460e453b91ee008480888fd201e1e34389853b195631747858c5710da46e4414927b2942579464f88210b322db47074cab9bc20084389892518ee301480a8ac71bc6384c61787eb1c6128fe12c9482924b0084808900f0e262494a42886d1dfe4df49d594f70f5620a4af24925a022403c1fb87eb29f64eac647937f06422e747f88763279207d40f484bc8a771e1401087132bc638d4621921b147e22ccb1a428b816223f4010871317e22fa45f38bed2c122fdc36e8f0317ca1fac97588f717f244cc72b40b180421c4c29d8c6f188a315460f8bf111fa321c47b8c89124a5894058828b190647c4a9c840e924b307c604908f2ad514ee0108713124a23f447b853b182e493460a453b91fa23dc01087130a761d3463a8c952c56236c5638de31d2a02440818e1d1a491d36010901111fa403c1fb871319561d3462e8c511e1621b446d8ac519ea390c4638ef1105210dc62b93ed07411d3665588fd07ee00843898db51c723b7c9da874d01633b7c1fb9641279a02c276fd63f2c8138e6b1d94849b6b23f40108e35295236d4459921a9b6b0fdc6ca4cab91fa31346f095c68a7723f447b80210e2614ec62d8c75162e2e7c64a962b181e236c6f28ac71bc63a54048865b022a044c28e8cab0f8d14ee47b80210e2614ec62e8c0119e70dcc836453b91ee008480888fd201e1c4c6da8de119e61fac3f687ab290a14ecaf2886d1dfe20a4a7b4cf399e652144368eff11b6423c5fe4cf399e638c6b1f91b699e758fc6794db5abc638d41d88c0706e6264c4ac4cf3982238c45e14b7d9d2a071a492c0210e262f8c5f48bed11ee2fe443688db158e2b145658cf514c223f46f18a3317ce2fdca4986dd22691d36145874d21411cfe740895114791ade6a78cf51dbd180e7618ea0805f1a8c0178713124a312462c8b131736321461186030e821cf439f94fd192623fc648886d2ada144446d8c0d1b6a2df2301c9251846321462c8c49005e1a8c67987850f1a31f46458e391926403c0618603109a49eca5086b7278d38e66398c2316261c4c1bf88f319221b74a9391c321162ae2679c9252ca928fe3c2966b18a52496480802f1ec223f44928c55188a31bc60f871306fe01bc64388f71f5256cc8e18ee111662ae46198a331bc649442a0865a924b22c4389878511ee23f44928b37182e2bbc60a8c1b184e543c8408eb4924b23dc389892518ba316c4368ec92b15249647b878506fe013451f87910f1e22c4389907d116624943f695511c7233cc9da5551992a3bfc61c507d86fe013420095510fda41f463b8c752baa46da83ec37f009a55443f68cf3162e2d7c64a962b17823bfc46d8ac7210228cc6f186db2ace44b4277810720f933ce1bf8e390dba21b4b274a3f8e2630f46208c4d10da236c5638ac51bc633d4abf8cf3147d249663f94772bbe10f4492555198fe51dc92a8bb8a7db2db441053b59dfe30ba845ca331bc641cc32d4f61805e1c4c7b08b5318de31145858c1f06da23dc644907b122626b452d8ac5157235947bf88fd00de420c6434f61805e1c4c1bf88f71ec2317443688db158a33d4aff93b49ec323dc3898f61211623f4926cc1b184e21b4612950f22da395c99587eb25d5422e7b088f70e2623f4845967927da31da845d62b2c713d8647b871306fe30546208c4d10da236c5638ac5249a33d461488fd19e6543451fc763116628fa679cc4b087a4c1ca79882924f528fe0fa81f306fe543451f83ef079129a670b8bc2938f349c80a454b802a00642a548b38d3201443f890470ec607cc0f489c69007005400c801714d1152e00b8aa68993172430e43078a3a3d82017c02102363214b34830718461a8c3c28c7d0f1a23fc648843d19161e443c7836d18b231245ad8b9b16260dfc47c8c9329ea21b402b956d181a132409e854b10524c1c55c8ab31382351c01791eb11ba11dc8d6893d1212276406d83dd0729152e21e88b3027a1a8c5cd8b132ada30341f3886d06da2d6c6798c3709b6152c55c8803118a4b5c57488432121152e28d8f351d2a422c3e5822f04ca1eec16684d9008e152a679c631041e0f9c34a80510f063fec6f68617024a533c48793532aa122ce36386f128aa231c8a3825515721eec5198cf289930dfca7a83e72ba90c1eb3488ff004259a4611836d18b2) (ReplayFast.packedGroup 6 0x169c4f68bf91912320458d8b6317461e1441e910d0a3a147c4f78bdf1d6e29bc53b8ce91a2a35ac6b28abb0cbe3dfc8a088cd0e42110cb3d49ef9b72121499d958f02423c945e184371ca6385a4f6c6dd0e3e44b451e8de31a9e33d452e8ac71e66358c72188c728de1dd472b8963271e49d419f89ee91470e1c06195e3004210246438bf718fe2c5c64a9459173e2d7cb158ef5187229ec19089ed1782100c4518a9917b927b61b58e81147a36bc4f64a998fe2030c80988bc94f7325424283eb1b720f1c081826501223c7c6dd438791ee0e1c1fb802108960e8c7d0825904a2351447e8a9922fe03ec5508c451882311c53d8c4d00da1c7c9e1891c954323f401083871f42094412c83f708960e8c54c917f032e03ec55080d127b2388e36e863f145e28cc6a38ab9118653846f4c71f23e12a866438b17192a51645cf8c8d15423bfc6f28b51097e38d4678891c953303442258e9d2ab211b42448487298e3baca038def0a961b7438f88df19ba18fa1c3c8f71bd223f40108a99070e04e46208c47189a1c7c48e8265278612148664a9998de32246418c8722ea3eea1c3c8fd1bd20e1c5f68b0316962e2c63b8c7118ea388c54c8c049c4720b43c6836b29b2426c489906708f611e43988ab90dca1b9c97f4a9991fa31d46388021090a0fac1e382650c6618c454c876f086e28ec76b957c96a32d447e14387870e2fe46478c9529c24b34b2c86dd06d6230c7188ab923762f0a1c3c7992a721c7c46d8ac7158a28cc6f18cf51ac647248968e130cb6147471186dd29e6546431f83872101388e6b1871f0f322fdc646909b06de0dac6da8e35178137a647b802120fa37a46228af716fe04e46208be7179a31345ff93c310da0f4c1b58e571c7a2b1c23d84791d323a5499891512aee1f2a6f4c0211d3a4e8447e907d0f3237a45858b5318de2fc46448c0922ea401c1b590812b3652b26f4c0211d3a4e84aac8e23211e008483e846d0912121c6f48bf918ee2c6c5b18ba318222f7ca0386dd06d60f4c13885d307723be44e58ab91a9e289446192d715d245043c787912c0937a60108487091211b4711907d1bd252b45f68b0316962e2c6028bd31bde2b1c1b583d30ba63be274ed0bd228538f674e94ac9bd3423c0108de908da38f4a9f91b7293538f68478de908da00848a1959c9bd31c7c36e94ad1bd22b1c5628acb25d628cc6f18cf514c21fac6b1863f225a390c5f280e301c2211471e51b7831e451a711c0212142450c9d095590912121c71194c7280d388e01090a1211e388c8db50a185ee092c85e90a1298146de0109143274255642448487298e37ba8a1c84f0b32531ca504e238fda388a85ec84f2b4d42868a393a12621423e47e802120fa3254a2c962b181e3bfc46d8c39158e378c7408bc12117100c774507d890a0fac31886331b720f1c020876f2a7e41d622791469dab315413894ad10da2b1c74c8e951daa0ee2836c3771219030e0618c44a027561c63f501180f24042009c7b50f6e1734009901180ee217a53dcc4514f6312a807c2512b953eae1fe8f5a9ec31fb4b284f5b88a64a741d1825901e201f2777c7b9001e1ed276fc6bd08613ace1b7907e9c83024c4878f5b250138e685e82fa9c6b303c0368c389b6b385c70f81071b6938c661d806d1821387628e951e9c1f146c8094de1920e27ec83f96750c1a3bcc54d4db58db641fa451cdb51d650cc619888a3194a07443bc4db58e3e1e14790851d0a3e3cf45198de31d2a4ddc8e291431efe44b4aba915112623294088890c9b4b1b7c691c1fd0ee934265388d4f228532ae24f8c9e924b24940cb9248993f06545ced49b28e5254634c87f11ddd249644682f52bb2168441348b38b3e222c68094c68f7f342480f47aba08a589a39fcfab14b9196646f88db08da218c7cb453bab8a314a190d55d181d030eae38c4c81631fb47c9406f8d262b42010c02f0042312462c8c8517ea31cc0588c93018649ac19087850f1a31f4645806f19221b743a692eb147a565c46d4321804202c46498c59190a308c0178bf51bca49ac0618c73064214ec2309667191647c477f8ac7186e3a646f18e95225a040c32c83df074253ec12b80728cb3321432d851d17362c4c606837308e63a04a538cf107722efc5ed83d100a252d229dcc49190a324467986dd181a0f7c35b8ac51d690c866248c8518fa33cc60683df07623244230922d07420344436822f11b62b1c79e8a3303d33444720863e816300840178bf5190a31640f4878d191602c4606849107be18cc93c8631244e400c6ca40b1984602c44798c8503d21e443c788b1192231246398b5b17362c4c19087130e42046c22d8bdb04e214ec5df86590e9a272c51e83c10cc21cfc1fa94fa8e9b1b746a78cf51b4a494239fcc2317362c4c2378e07016a530a32cc7210e3a1b7432c81132c92241c55c91208a7709c41eb810d12a2272c1de445b87e64dfa190c8b10dba1e645ad8b9b16263c0c61b873f177e0c841fa828b17b50c86458873f0f221e3c36e8271064228f45228de319ea3cbc52e8f3316e2230c3b88e3d1086181c1e08179288d0c8636e8f030f221e3c32f865b02261efc48389fb22422ae455d8a331e1a59d4928428b8fde4dfa0f4cc4918e6308c05888f319221b7464281e9181a124402f83df078e040c35b8a3d0cbe)) (q (ReplayFast.packedGroup 6 0x4bd40568cf70fa92ce61a988988aaf219c4158787084f20344ed88dc80eb010c02287d8802718ac92688fd0c66004c03a8557084e531c59c92790fce1f9438886bb085d2ce600f8df511fa1dbc14193a10b8e1c443e8c52f26e51c463e894c48aaf027c82287df24f2155c75287b50f66089c2e582fb0e21155e4438f97211214cc59c40758026493447e90450c66327c75280750aae007c68d87e70fca531429c87d119ae10b41a688989a3749342868899069a53722abcc9f249a098e3198631125901d63ef87b50f66423c26685cb008a4e846ba4013a49a18cc47e8013013a027c9c58631125a01d442d82630d8a063c6d987e50a5e25ac93c8557219233f443192a30ede13647d0843725a6515c72a8f51254a346c55c8f3d1cb13d4663f8c0f17ba35445fb4e5598e2315c64695e11ea136ce47e885b298a14242ab87e70fa21dbc21682eb00fa21de2e885f10bda1f723e8c9e5254a515c21b844b1a362acc1338d470b4a13a461e8c411cba311a2d2cc2b185e397461a4557a4f21dbc9d085d10be217b43e94263813e17dc94085910be639c43f393a125821f7203ac6310c6649343ef927925461dbc93d87b709fe4e82009c8fd0c6649343188c9f125a004c42d80750fca423c28687d111320d1ca9d834d217a10b4361844b274211342ab8263049f1004167407591fa327c009885b0c6218cc30f85391eed004e92686310c66327c49688fd0fbe21dc00985a5211e14348458075031e143c43188992a760d34127842d00fa10dc27f87b3105236cc6268c7717f232545e180e11ca936ce9958db3187a3104625965f1cad36ce6d98a3b15722acc51989c11bc6351c73a93471fba3c2c5d993b59c2e2fa27eec71f1fba3f5c5db5347a06e582a6d9d45918b6303c5e08db317ed4cae9da8c46993f23f4319924d193e4d1c993c631249a52ec0228b39264e4caa9dacc7118ae3c4c6465327aa121f7c99352d3989a31dc64792d31929109e4e684270f554eae5f68be717ca44c496550c9851e39c47c383c70bee43229c5c633110e18c47cb8098a6fb006400b80452655423e3ec87d306a222627bbd24d125a142466b8899217a423ca9d818f0d8610b42e88f76a68f3e5c4448016a6575054abc53278a7255e4444854b100637bc77593492b3d4c464338c46a25744ac63b450d8faa0a34115850d271501d63f2926d051e01d266bc7dd2af208ac28640759f0e0f1c44c83f100e9109e37c939b19ae1bec65982ef084d4c1645e8561059d4bfe1f78f8ca5f3314c64090290cb54bd63ec8e670fa549d63f3853919fa49d2009c7df0026094449648778a7221dc68252818bee17cc3e9527b8c6618c49519664a4f31f542fd87d890ef4a8c3ec45a58d8a16942df8876a4eb14e402187d8a49b24041c3522f9f9e2f02728ce511185489e3c6880ea43709c453f51c986d6264a8dbc8dd1052359a8bac86d14fd450e7da88dea1e70f3c2838434a19b0c9413050bda11e10d2850c01f2181423e31982f10c62025a83ec82d0679410617791471049404e7dd87b30b8601f229dc53b18a93f5e1b593469f9f2eec1d88bb89f771edc19287b2864330441908c089eaf2fc49828bf89e4b03841cc4f0f80f201dc4304ef99fae230a76fcb0f16ae2e5c6684ed5960e2d3c5c78cd09d4b173c42f4e9d97ee303c1b58bf7181e2f0471ec3d51d4938d624382f5086138c614d82ce9c470a141674de9ab8610ca6eac131121d346e46388c52bc220cca3b4cc98aee15d42e2861c98f70ff41ed4b95880a0f6a5bec7ed07f652d2550cc6d185e2e446384a9987de3ee253dc4971e1d27cea0f8b9493db0c8c13148a3825237521c3c62b070d109e76f8a00870f23dc1c3842718a6317462a88fd2b89109e1c38021084e35141fb844b07463e8412c825118ba23f462d8c3d1e16315443688a318ae54748bf8ef101f62ae40368b7c914735145e78c5d20fa3a7460095951f5611b45d983d71da9109e1c388fd1e1600842138be8903b43cc463447da3f2385a213cc5118ba23f462d8c5516862e0c204842718ae1e344168ef115762acc5458d47208239d4a5683370e4a1c8c04689f3245e11f2213cc5d20fa3a74600959d084e11b45e783d31da9109e74e959d2142122424394c727e90e1e47b842707ee008422583a301a20e1c47e8fa114f6207424288a32c8210b463d89ed268529ee06195e318f2321c8ba883d25f218fa40ec387084e23f406195e307ee008422583a301a23e84117881d0dba18fc5178a351a8e33a46ce88cd990258a472b481d884e23f41c380c307ee008422583a31f4231fc64a9459181e58ac40e88cd13da4d0c5ee842d04e227be2369326919b03ec5e08cb11d0211b468d48a387ee112c1d184851b0e18c47de94ce884f23dc1c384271d0e23f4a2b95e30186228cb0b8e230dba230c55c8ab31e7a351c6f48bf919020e243d1442791ee0e1c47e95e30186228c36e8021081223344f78bf9191232042138b1b16c62e8c7ab8c1106d61e1441e840113da2f0c07083d52296385c66491230e3a1c8451a84eb088a110c8a78cd093df1b744f78bf118f230241b5883d240e390c51e8a5b158a2ae4519962293df557438f86dd10da0ec472b8b07169e2fbc1b5908093db1fc47e748cd91fa578c36e8409075612141f58db9078e18c4ace810304ca) (ReplayFast.packedGroup 6 0x32aa045c625093a0ba44798c731892324436e808b0042308ca3e84d90f7e57dc44794fd274a2fd492a9003177d1efe64886dd18b2322c9678ab9146618fc55e8a61156634fc55d8f0d1bc620b45cd8b5b16261a8c60683730ea6585c3c38c7d14d62fd46aa8bdb1bc21f843df8c3710d621a430792fb1c9632943bd835f0352333a6f0d4a90f6d29ae5198f7f295d1efe3f092891235022e47986250d46122c6f08c851922322c62c8c4918e651f4535882d259e022c55d8a8b229e1efa6f0c8f305d2122c6488c8b18b218946248c730dba2d6c589849d11de51f4431888f105a4b3ca7e8e4115722af40e58195181a28cc5308cb117ea0dac70b8f7f2282585c88387950f0e241c4bd81ff2cee183c6f054c39cee089c14d54c198160dcc61053a5892218949d254af94664504adb91070f2a10e4483860d12f659da720c3ab295e3902809c7e3202552be2488195295e225c1478f7aa97724c470c890d22b6044c6654439920e243470c897105b610e4210c18508414e961ef93a51b291efe966882d0f7d52be0ca849f085d52a61288d1aa92750cc7a2548586320beaa15c2772635424e4359092a7fb197c0e78778a78f0a24a1753a5824a4f1a965c03d007219845a1522b90620d7c453515b9ece241c0898b14a26f3c6c68d4f69850649e2656c4e519a1320e61b84e918f924b66208cad18d9127631582e90c4a12749269333069e189492688910136027ca5d87d50fca24b224ec49d226d24962878f088e9f305460d8c1d1e12304a24ec32b0c4a1a8c32b88f30e9e32140108925093a29ae6488c8b189231cc5cd8b5b0cae524ca3e92cf105a1c743908abb12322a2c5119205203d1d566378c87259e320a3a9c72124551d3e17493a48a9716f4a1542e98c4a1c4c3a9875505d2152c9658093002a37bc00b803f008a3da49268b8114d6431cacf88f31dd656947788f471e8a2af440184d914c21f943a750c78fbe4bd27b4c2e91ed11d3e863857285d323dc174465d80723d7a29cc7e7206d0ba68ad89250e9e1894010862522b623cc249874f111a2494195871316b62e6c6398c591892324436e82e907560a448f2850f0a722ae455e8a331bc6298431f865d0ee21dd405b81cf027e181c7af4539aa96549a174c62518921b743a78c5916b60cac3898c0d05d228f452d865f1d021dc43ba81150c0e34c479981a924950ba64928c23181a0dcc3a78625189222343a98cf5240e230c63e8829290a2084174834927fa14e45c05489909a5224b39515b91ee124c3a787130c4a456c64288f32927322c6488c4918b231cc9678cf52925456e3a78c590c4a23cc3aa87530e26456c6458c7328fa324441686dd11862ae455e8f3d1466378c530863f1d424fb43b887750c0e06a4a548cb725e92c762718b1d25b152a661b8b9b16b62c4c3de87e90fc22f6c63e92d909c608ec58e8e19016e2814291865ca5071f8c941549390ca1e34790851d0a3e2e6c5898a3d14fa197c4a7810304ca33c41e78c0ca90b4c8414694baa8ef31bc6178e1318a12a865508c40a8e718fc620538d85124e32a2ec4a12b053ce641e87851e71514663f8dc1190d4ec63f793b0a83f1f847dd4cd987fe3362a0ac1fb2085502e5bc8d0724094fb62da85af0ee14f9e3fa80530ae54f6625984b7257132ae65594fca1f3096487c53cd9ece4482183c78f060d4f1e1f183c8a757261c6524ff986ce3fe2809c3f926fd053e24a814e9c174a0470587b32022404a9d2c49326654a0e4489282a717556c60d534789ce3342793c2051e4d4cae143942ea64f134c3e952d39d422f92965c7530eaa006293dcf3d1b39472676e9038a30f21443da50c999ea510285ec68d1b453cee3078f011e76229281bc889250540be29c92f4a01b3414860825b00f614127eec28907de502a7bbc8671e8e30d2765d3e7162138e641487b328ad2e76444882695a7127c0fa4a6991ee004a496c01f002e14e4448902e8ea30ff456e450d8f0e4b2a212c88f0a661f4a0fac09b112d004e0098425032a07d45ce850c8e2330e45698c748d833b2c46d45a5907a4592286c013084a07d40ca87510136493444b809b013a226400f85a5230e1432212c013249a1b0431886330c56240480684250ec51b0647e8013249a38e43f387df0fca18c4319862b0d8224b4534808f0e7a08ac38884329c73004c9268cd729fe327c3d394ae9aeb196c6004cd78bf217f43e94a69802e0bc421a8c9f06a61f9429c902e912f38e421a47a786920d343ea40139202004a1c4cf3d0f4e0e24489487794d231322d2c01f0036026c244889919ad11664338c3484cf443c64042638aa21e0a009c263002611b49268d75003e23f4242862b084a16943f387df0fca116442d871104ce3e841268227045210cca2886c30d7621da2d2d24d084a18ac04f809d24f20a0c1138fa1112e099c297896b10c617c49b984d923b21692133d4c504ce2794af09037254a1e1c43388dd23924eaa44bc62b249a59943db939f2116136443185a5a5a6517446e8ac71466378cab39347112e58f438f960c884b167c7bb4267a8ae53144f292a511862acc1338d470b4a237446f84e9084a44aa7bbc8871a0139662fb85f31ce136ce17584329aeb531c131c01304c612249d24263a49a098c47e86310c6618ac04a93269a3718c43198074993f))) (q (q (ReplayFast.packedGroup 6 0xffc0b780f5070e047c1678e77044e531a380c2bf00a21fa429785770c2601f4338c25306ce39da2b1c09f0236336410283ff00a2158c3f88a9927b212eca318e308ac7048408d8cd903f201441ff816f01ea03446f6855b98e631246338c59237e388c38a919889a7048408d805107fe05bc07a8ded09a6411c2fc85ef0fde1fa43f8811f0ae213646428c49192231f48df94a289a7046c66c820500a20ffc0b780e91bda057413f881500a20ffc08d8cd9040a09fc6f6815d09a6156a13fc24904fe005a2adc05107fe046c0b780e901ea010c4d482d90ab61fc4547455ba96a3b3a269c62d02bb1d7404587628243048408d805107fe05bc07480f5057e0f1426a8676824301441ff811b02de03a407a82bf078a19dc2308ded024256bc03e412189e615c430984c90b8e235208dc15d0236188c09182bf02420f1431680408243048408d812307fe18b425493b700810afe1ff80f102af08247fd41218236049c091815d07fe0144090862d02ad0a16642894f1915055e020824904fe243c29685710c265442090c11b024e04a409195a707fe0144090815704120a14487957909e60104124827e850b027c9c3801f09e60a6cade807c8243046c31182850fde52ac26c87f12b4e049c0ae83ff00a23fec0788b3d09e6533c124827f121e048448187430ce104863ab93ef074210dc2b1411b80a20ffc0ae8285023604842ad84d301e2055c38082bf0fe21fbcad391288e0311841e29517299e094c161807d097a13cca018527194d0afe269815701e2046c2ad81212b4e0a143f8811f0fde057408183ff00a2536c6fa84910c024cecac782bf167a13cc293857089a7156cad382850fe2047c0ae810307fe134c7fd455b87fe156a08dc3ff0236156e07a93888237569c14287f1023e057408183ff00a2046c95c84d383f2083c6248c7318ce31648df87151dca01c208fc08b28e1046e14287f10fde5134ad3815d07fe014404e811f03e208140f98ffb01a203c459e807b1bb2143c2aa855b0a7a134c00f8ee30b9e046c380912991f2536a08dc01f1892046c3188d8d0e11046e363811b0e1218fc51788f31a8e413c9b3940519253b8e0f88b3d00f607cc04d944d0f064e8c2e888291dc631cc42d8cb105f2209c43191291c463122894ca2f1466345455c8e6128a13b8e23084bd058651d26ecc1f1167a1fc40818dd9299e13cc2b886010c323b8a6ecc1f1167a07cc3f887ef0206007c3388dd90ae21804771c5bd0b8e4e8c6facdf518e5388eac5863e9beb31246338c5900e23b748424dd9878a007c0818d431bea4e8c6ec84372b35376612494748ce318642b88df50f050f16124846128e90a16ad3815d07fe0144142809d024e049410294b5266e0f1400f8ee2878b05741ff8285040a3fec07880d1266e049cad3812500a252d404e92b103d607c408194cf078a44a42ba822f04a60e7c28784d300fa18642e385c9274610bcab888d51d0e19c447b904f0642030cabb8ddf2b02543a338d2c519210a16ad3815d07fe01446ec8ffb2b060a14487852d0a4e55ac00d8121053612ec167428582ba560cad383ff00a20d9473b82cf04920a14338955a9bb3569c0ae83ff00a203d407480f102ae3764a6783c50aea149c294890f02760d947114dd9803e0924a7d8dd9002e55ac2968ece878b533c27993c900fa0d9c1e255a782ba0ffc02887e9050e569c487852f2b0615dc07485f11b4e238409d55a78fd20ffc028943f02ba047c0f88205012a3fec29580f10aee15d42e28b3da79257b403e415d87fe2cf40ae86950d3237ac4814287850e0d9416755a5856a1f62acec6130ae54d969b284ff1aa92cf634c86830d1e1a5459e843708c2022c081959b9922565c55c8de318ce31640388c72967b057459e52c598ce321463e8c5918e636749628070ab2f24e4463559587fe37aa066c0cd0081562e49c86c918d10f16ac382cf097a0f1414d5587813e026c1b282cf015a12f2ac1c3ff00a23fec2bb857504121714abcd3c9286201f2aadc29b013e026caad55778a763172ab5c0410276092414082ccaab714f400e813aaab3047caa3c2050ad13e367c682891d3d0e1653892d919ea1e1c1c2553f8fc21eca536c6270c5229b2a9dcedd0cbd54b61fb903eaa3f1d9c62e904f1e05506609194190fb94ade3f89650842b08541978309256d54763ef927927515466611934d17e9542647388e903ed53fe311924ca9ef3a0462c54f38ea63172a6ec1d1039e0eeaa57cc4d2a8e3202a54cc83189139b63c38e6d1925516e1bb89069fa7185c7e9542b911a584aa0bc7e31f2533e667c9226a02f0b4c9134b1d905a20d458e9016a74b2a4c457408b91f2022a944d4fb1a354a161ae8f669efb17647be88a4a463210c918515b84a23bba4d7d5f11829022e47b808a8f7f312c173891a8d371f9403a449d935e1982045c62b01150ba626c8644829f0eaca0b408b85d2189404587bf18e631240108fcb110a11b40a7809d0b3e2734afc8827105257a45ba93630faa1f7400d852f0d3623cc648886109224aac36e84ad096204ec6d088c32a6205c4a2d414f81161efc1748625004212740a74e4181a215a218ecb71063a4a126f0c3731f8e38748ad890704ee11bc08983c0995721c4a15414f9f9622140a74a6b84560a4a459c27105611efe045849d1166) (ReplayFast.packedGroup 6 0x6b43b8875d2be6245c5708a510dd51d8600b8015003201148638a550c1e082c9fa8a2713ee00d427490af148e022ca03871f2342136c46d8ac715922b2c5198f351bc63c34530906121ee1d74896420b841622d4105867d1bde1a044018017003200543118aa70ec249345c486c911fa3bac7a3959f25d623dca0391a126311d8600a937c841723dc00c8015002e18ac022890f0cea24043b0416b81e6082c0b550098c324022a88c51b26ba370aa63c50f2071530e33d85310ce927c637e89f0a957313436e8c94a9473e6431d547590623562a38c3f71d6235bc1478ecaa4e349c446d5403886e49729ecc3fb0fce22f47d3867d0cf230b447e9395987e31a42c78f46a6df14c47548dab0be2423a9aad08926a74dbc3ec4075993214d414487e324f24f1c9aa80751f0e4d4c6ea53898b960e9ca8986530e154e1e06880f5266f18fc62648798b0a21e44065327970e022c5d15313801202e49e586ad0bbe162a962c71f0e2a30440458c02967b2cf470752bd9186328487851fd9e6e47f2946c4370d814a0664a871918d147fe9939281257940d681a8c94a37f314462d86cd189d46663188d1b051e4252765cb11018a3b2a8bfc5f5092544a6318863300ea0a0c84a50e5803e4252838cf3521ed404e620892d0c750efe82694bd077d3f7692d86411f3330e42748c7e9193237c5638ac51bc633d432d88c918b53d7e60b8c151e263092771d2eb11b93b3e2e5807c9cff3254b1588da8a3309c428c886f0f9538c646188c70b5a37d60d2938e9bdb301438c8c029bb3318c38c8c6e9b63557c03e4d3798363a846094d138d9a180c4df44d389a6324a662c83f2625134e29f94af189a32045198f3d17462d8c58d84d318ee23ec64a92fb107a1e843d4878b0f1208fc662864089a73cf46268f3514662e8c5b18b1b0c1e134c2a78c891a6e4444689883f10823dfc8ff86409a6f011c5198f3d17462d8c58d822f047a08fc5ef8b61182234dc3d08f7f0c8241848ff4d37938228cc5d18b1b105220f464a863b0d8e439446a8929086e3f5c02544d3989a28cc3de924d09a631aa691c1292921344675e84b1217d329e6448c1104e20f4c1b58ba316c6230c48d8ab91d3241c46088c8904e24cc259eca0d1ad600b2571c25900f92a3e113909492fb0a244d4496f8a021a3432a80d10f6e08bc1cd494f847a20f479b493b8a1e422240ac5150a3232a23b1c8fd19291b3e3678d228ebb183c0d68779039e34c40ff897d199e21041ad88ae8e03130429046779a22229c8ca8309053e04da338cc6f1d6a31da2c7c93918d231d43648c4a8adb1e5451245638a1e39fa2afc6a30c6914a68a280f511a6438427e865489e71f9c7ee44d38d9218ea252cc27182e2fec60d8be312762eb2249c1f302b90e7e48c8a0b0cbe196c7af80090a450afeb40967e84c30b3c166836704c1058e6d38c99091e33da090c05107fe0a1c08d84af09620b3c73b80932bea07c424a86990d2a1a3c0b4890302c60984129812125460a6e29584f70ae5094e03e876b1f31058e03b816282cf31248df863e82c7032407f412187fe039caac411b82360ffc09080e90ad212dc1ff964d0243134c129807d02ce0ffc02887e9287e048434c829b02c614ac547429b89e62a3a0b1c4d304a601f40b383ff00a21fa4a1f828702421a6408d8a8f0a4e551c090816301a2134c129807d00a2059c3f485730b92180434786951aaa152c14d83ff050e1a6429386310fa61f6443182bf073e0ad425e849512050afe09086990d1e0a6c34a8c7304a6059c1ff80510fd250fc73b8a5707420d5c9b3843728ae22ac54a8a93146633d4711959718950a6e269825300fa059c1ff80510fd250fc294959501d219dc29584f30ae5094e0b387e90ce1059e26981210d061a3c34a869902360ffc02882bf08c20a6c3f7856d0abe059cabc807d01d2058c12995bd078a2cf4a95962c82cf0ffc6f5811f08c20ffc0b1816706ca12f41a9834b0926413c9b884a482cf03a41e28677023e11841ff856302ce047c479904f013a226c2528cb30b2e207a252cc8b190a31f49468c9282cf03a41e2867702c601ec23083ff0032066c2c78167058612f423680e90cee0064068846111e61d6c82784a50bfe04e48bf88632ba61b1c31f8a2f1a8e238c6494563aa2e0ae469b429b857e134c090868f00a20a6c1b3807d2b2a03a41e286770a5213cc26a857285370afc1ff8deb09a639dc129807d04920ffc02882cf057e118409080e902c64a8cac3829b0a4d14a623085c70b92235215fc3ff057e034429483a28ab7312c62d8c690d922b8a293c4f30032149cace4529857e034408d83ff096e15a215fc3ff0516048434c94db02421a3c34a8699011632446398c4918ce31f441e8e2312de26fa14dc2b5057e0a6a269c11b07fe03c41048568857f123c793427f87fe0144a6182ce8243046c1ff805102de37b466c80d101ea03a40fc82050242134c15f827f0a52158c380855b070e047c66447018ac60afc08d8cd9040a01441ff816f01ea1fa4809828700323b3a2adc55b1991158e08d805107fe05bc0748cd9040a0afc13f84d50089156e3f8855a8a5319d42949394857f134c08d8db10e02048402883ff023605bc07a82bf1bda158c0458387023e1d741b3807d0c2615e427f94da8ebb1c0408d80511bda)) (q (ReplayFast.packedGroup 6 0x163c6208e2f045e0ab42a1863a9c5f350460d8e2f1c110aae1388e9913360ac467182ab009211cc1178bb71a82306a8bed25b0c764bec06f80d524c142c617b8432a0771b3485689be9e3b301480a8c1a9dfb18a431380950a024ec2736c7b50f660964281807c9b632f0c4338bbc811f082c149808e9aeb0c9412e474f910a3d645c043c58b864d5c96e404380860f14912874f109e01ec03c94631e3a45f24e3c719138d1d3e1e280c507e60e8477e832510c1120e4618c94878b1f9c02180c5244a0fcc414845f228e0f1431990b11a350f163f384a927f6112c21b83f3117a240447b858f078a195c3408055280e08bc24187bf27b223243a78df1154b1c6462048c9985e1c6461d47bf990231b438c8c608e9f13a431d8a3519d24442241c48318d6313461d8c77149a3202241c58f09061d3c4628ab9157a28cc5308d37202a301c5fe90130ee23394173474f987231fc6348c4b149a31d2241cac7158a28cc67a88c52946312a1e2c58f209e0f145e08c9518b631d4607954109063a021e2c8c515722acc6f18d4729be0f1428787d310c64edc3609554878b196c81d8d7480870314912882902360f148a38043086e112c73687e7172a240447b84a927f64d8c827858f0f7e218c3e9850f1b622324aa088c515722acc79a8de31a8e1d3c80a8d748f7f163c82787bf276e4a3c61c8c7f18d22a9463a528fa09e23143608ab914664a3a9dbcc5d0d82316a9b1c7e7225139b60218437244a046c06283c5228e20a46248e6d1922231455c8a3329521902736c0d1192220a462488c515723cf463e8c37222208bcaa64e53a4b61b4c729404387e657bc0748043276e0252388cc6105734e54616404389aa0fcc021888705720e82021d5ef01d2489408d80c5078a451c38887d30fba1f9c14180430c6231249b18c908e2357bc91280c51052218c442888904160fcc38883a09c230a0c1164711840a03a4068811b07e6092404a86310c5a0b0c25e846d1cda2404827858f0f7e38443884e6d9cda3242161c2c32b49545e244842caa27221c444820a85731f4c15c87dca6c731f48c48f47186d0d2e9b1834b288b12241054e6d992646248fd43c580f201dc22f80f1288a2182062c0c5078a214c42a9482878b0fcc23083a3244a031407880e9078a0254316922508c223f406283f311e623fc078876b01d20f1404a88290c620e84827822f191639b463e54fd9926316401f8c66a7e71f5493c8898818b03146abc62f08c20fcc1d0824902cf18b404a40c582ce4fcc9fd922d018a355a0b3c8fd244a23fc23083f32bae0e8c0688166a71b18cc670c6310129059e6398bbf181a31640b38c6719c22bb2912c3f30c524894230938d0741489604c85cd0c5235541f993f5012e0a0c1249323045a216c40c87d50fd20154912540787e61f9cb2953f587e64e9e1d183a101de4e3612480978c4e025604a8096a6fb2b1c4ac4db1a09e30ec63b8c95206a459204cc3f3207e4f246d840978132025c1054fd59faa405298cc8c30e52271a96ec8170fa54a3ea57947ea4eb083c34a8cd8a35320f43b151a198ba21dc6709554a31331243698c66a2e31ca4634513999221b046495119862e0da2863c01f00f617349b350bf87c642fa857c7191fc23a2c0d550a3844e0a4a504c77f14122b82251c4a109464e341054f5996ea209a7a4c9e7156533de9e380750512326467b81f107953bae01c803b26622cca745c8db067e237a6f7c7e70a2137760c08a369b9f1fbc6c24db58c1e1b3448d4cf198224824600477d8fd62b54280928f0af21df47a486549713128c1054b4989d22eba553c3e50745299622b8a64954b183c8574a839d6a3152532d3a7254d29568238cc894a3351c4f39234949b1b24524cea1146328c46724a47a12a13543ec4a27907a26fa4e4c9c9188527de2568a56921f4fb431d48819b9e22042f187ca900722c41b78371121a377449e88830f8d1d864268e8a8ebb353c88c46eba22e1a6e698877486631b241ac420b806a53f2049c941138901167ac87ca807f2b8439490a2806b00544808dee80331ca477f401591ee0cc44018017002a0064a03869b150621b400a801700320cc4401869b1506082c9fa94070e3e236c5638e9504164fd470e871f0662005c00a8019144e27dc487809311b637945638ac51466378c32f80350f8e33c45528d25235241ec5248485079d00d6401876704164fd400b8019002a011401f89f7006a243c04987850f22567c3f58cc90d321a345328aa71d0236d45528d2523510cc610593f506622a0c375935b280d1bae00b801500320cc4541860f04161d9c9fa808b17121c540168de314ba1dc45a491888663005c00a80190a7e082c198927514990cc619888f7280d0cc63758049002e005400c8045218e2954307820b27ea289c4fb80350e3e46843ae833121ee139c72b8ac915963c34530830d115a06b43bc835d22710cc638f860f141a284c79a8d4714be2a5447181ad061a43d445688a5199e0cc23aecd93141a463a375c0170032005402290c714aa183c10593f5144e27dc47b94070e3e468437580891b26145c52c8a91141a4b740d69171061a41aa375c20b27ea1c7c00b8019002a1d8402290c72342236c00b801500322954307820b27ea289c4fb8035158e2b245658de31e1a298418690f5114a) (q (ReplayFast.packedGroup 6 0x331486b88ac86b3183c70b8d4f14b61dec0fe87710e461c9451a8a131e1a28bc68a8b87168e2bfc1ec866d0092153487b8c61098213642728b491416376c4368803114a278c1ac4b4980d2246443a830c95af059c316862b0c4623dc526890116921c6436482132c7a2b5c5938b6715be2e9c750860f14ba296c52f8a3313f23c347bf863b22821aac26e84e5001a241c51194751c312b5e38c86c915ae508ab1ec6c90e322ebca118a2f1a9e351c52d804d1cea34dcb1dc65918692d2636486230c5a059c2009639169228bc6a38ae70e321b2475a8a4895cf059c67e8667248529361098b6f165e2b9c5d48beb17ce2f945fc860f0d921c647508a4d14ba296c52f8bef146627e4786863b0c7e1aac26e84e501be0354006890714463864a3a8bc52c731fb4a1a5475a8ea0c34439858aac6b31dc6268c6b178657fc608562d9e921ab25a4ce170c762d245dc562585e2121c9c1c435270610b2917d22f1785588e2888bacac333b0c92e4bbd977a31c2b09c82d1b6958366028bd328c231c2b04c167275a547ab02c88b111a082aaffc36b06612ef65de8c46a6ef4ddc62655f98d9256ca8fcca4302cd2fce8fc9422977b2ef4632942317e557ce5dd8c6318de508c5f855f1850626a286acc19182a2eb4a118be29b8f2b14507860f1b8e43529ccc5852731054e4b28152a1b311cc86c4f759eea082a552caa5187d356e7918c4c8257318c6168d5b187d010609580408bd317a463054b991f6306a510c45724be10cc06381b914c9177e2ef82e313562884046872f2971396e72d8a94abdf13ec3dc4317897a522418b842ca9130da41a1842c843f1e44512821f0f912d265a48bb0a71321348e09489271157a64338f80a6a74d4c3e955e587ae486aa0ac775282a1dc2aefc053026541765f4905d0e3e022c5fc55d9821a0f5c7408e8921393eb67d68e5cabaf3a5c75155a58a1e5692aeac10d007d574e480869cab8f56f40b355c59f2e059a52ac58f250242aa056c68507fa1fb43ef812905b242fca988073045657d4a9580ac826729546648675013a04ca754c6810fd63aa429891d30be23322ae1d28b0d5956f600f9646a8f33a54a3c55b38e3242aaad7c7b32b4f13e403e55a590c64222acfc0f107c60e8a9c4d38911a9567607680948e972164b2e47498e921d2aacdc0fb07453de6081803e8f03311462388fd11ee312c6268f790e321e0454854e587b2054c0a881fb29c9565e7688e748c3b2b8c1d0429b853614ac30e85f1211156563f38b94ab1f3b4446d558b803e135c9b355838fd6094a3a5c74b041541c638485d10c3e027c2f88b6d104526b68388a5c8bf317e40f9820a893b12744d6558187c23a7c9fd557f992a31dc63590352afb26fc761920c94db413c750485d94da2174abcc24b0f6e191caafc40111792176613862506da0dfc5ef885d192a10f4abc88292abe1edc117957d157227041c983d107b222f43488bc2aafb231464a555f8c8e22f4480955eaaf31ecc3da9571156e133c2fb882090bb2134b3987b32ae22adc26785f710b9501e3128a6d2ad6213c41482f717be102445f83eb2742501c7de95170d121a343238487041631dc81a8c3b0f6e428c93c8ca78c1e329aab5c2f70f6654ac267929eaabf0dfc20094d5280e29b2850d2790fb2425480c90a0aab7007c00d92a30f9a1ed2936c26504e230441f88129079546868d08bf88bf7006c737926d0bf62262856d0ad1185175e43785d7114955663c2878b04f555360868a08aa8f1c240e450d986e64364826552b904217dc4124ab5910e2ad2a8fc62d0c56537e41088270b86168a0b3c62f02cd518e25683f70966100c8f0842ea80f22f425684b31f794f661f38db8a79b1a441fe80f502dd4ede348840311794eae926951f26ef1b2463552fd8f0a138c275802b1d2a36ec4368dc312264bf446d821f158a2b244fc8a871e1a1ab43558b4d0182177448689a7143a162c415833d19fe38346854677a6ee210433b4fdda15630c2590ca5d14b628cc67a8fdd164249729caca690812100447e8fa7272a1fb46a283db15ce2dbc5f58bf717ca2ea438c8ea114ba296c5198cf50c7e4bec461925d01be4e3a9cac8fd080229a42048df5185a30e45f28c310896289c1d18ab901a228cc7ee4df585724d447508a5d14b628cc67a89f9294633946b192fb118649743568b8f1be90ae646b871905721efa9b1cc3918620ec46195351a72a318296eca2f0c7d29266198a4918f14a3e4369208a4c31d64105518d82961dc2875c719237138f61b58e3ca0671c949e64e7f9cfe321a717cde3146651dc711957e916b31346208c3f05ce2b622a1c3e529f6095c1228073134219a409a42aba5ce4b42122c3e500e6026c0f8918c824722d4091421191ee31da097d5c90421048e3ef853f053a368474a88f718ee43ac1fb8123180a3444097826507963dec1d083a304a218b4a67412f8fbe0fdc097957d2a6209141288166848b4d448199494824731bc63b8e9522a20dfc3cc853f053a368474c899b17162d2c13885191d4622c4155835d06be048c5db804907ae0abc91b93ab0489048e47e8c771d3228cc311924d0b1e310467683f7289205bc10482050962040c091819b23a232c460d42ab98de31dc74a82710f963a8c45883f711fa31d44cd8a3305560f5c5db8623249a) (ReplayFast.packedGroup 6 0xdcc23991751925005e9c68a670b3e205c101862b002d1546b118ba8802f005c14694748407299c40b859f0c4a4e3400f826310a2515483a808b228e213c10187410c564ea414182270c3634143db87d30aa2154c3c1461b8fc2186c3c186a1290653d2533d38d0036022c131885128aa41d43158ce12876209c5b68b7528ea027439e86c514ce50bca7a5475803e4ea2a1dd38d110e580c00b4ce185e62e72319cc1517ce31346ad86328d7f2fa462e8c01182e11cc319c43d2285098e3198ce104c641d48a3818b0c4a49343ef86c328ea221c9e2927884c72144a2a91470c4a18ac92687df0d7e1b142cf881723fe3c5c844943b0d26089c00b87b70406098a35fc7410e7a1afca3ac035275a2e72a1dc01f051a5472a09c62514d141d68a3818f271a41d485853cd87ea3d6a9afc20f0d2a1e0a982c20b110e25aa532c1c50e061bd4077831914c91d3e561874ea58b504ca1d52bd862641aa951c7e3018a3e4a8e6c40307b546a6128816696471ca4591877e827736849e683fd0d223b340f286290c4604ea8bcc0f52a0943ae8e68ac6a1af1a4445e4fdd8d9a43aa660c6ad0d56068c2618cc09eef11a41d1469b8e3e28bc6a78a331a8e364c52d8f331f063a2c34d4f6986d608f47344edd86d63722737c01f0a6a4d52702c3f1025235cc0b34df588be12f26edc5311cde059a6e2c4011f4d36de4fd8a0313463d9c0348d0b0e36293a691c625249933f6a2b82312a7223049b145178a2e2d12118c231191d32b633c955e963f45e43d444af9c0a12bc9fd4261a1ca09824e4cc05258a3002009c625002526be348824f880a490a009c24f249a5654926824f23b22404926808b11fa004c4e494c513ca4a94a2b89af0f0e57846238f771ca927263f382890c6242524d7cb1f139226bcb0b912b183631c41a3c40f195d093e3198631249a1f9c04580951ed20a0c67e87d511320d1c12784012609093e045924d0fce3da414187d511320d1c02a824e992f2ae45639405195e51649888e4322552b5e3ef874a94c730ac6298c5114c6315a4e4cad7181526be4e489af18292c7ea608ad706e6305460d8c1d14c6304a56bcc0717fe30145318bfc93c70fbc92149af989a0b9c5ff93111f011e061fd8c968eab14d43e94231987608c464447118ef23b74740434f869e0a6215cc3590ece199c09586850c4618ac317816711fa100c47b858f07b61e0456b8da12922049c3aa87df05722d2462642b98ece0ae461f8aa517ce2f346258bff18860f4c1b58a271abe26bc5598c471a8e196215cc7670e221d9c15c8213009a278c5f28bcb186230e45fe8c13144e0dac5598d5f1a8e58ea4f1c7670572163c6fa8ea114ba296c52c8a3319ea27e46a38d630c763dfc8a094a3259e48c457486ab11b613744398b1e8eab1d9c2c78c63188a30cc64487f70e323ea4750962514b60a641058cf513c61d5256bc3590ece18ac311858f025618b40b396392b2a030c6318c890e3229223c0c62b025623f447b83590ece188c2c786670d0a18b40b387bd0f0258e419080c316924d7c1b58ad69693587c64a4ad78f7a1d9c2c79363057237147ee4781825623dc33387bd08060f6c31588fd06b21d9c311858f0d0a18bc0b38da10fee52440938a4d2c4a0a6410589e329ce2b5c6148781187d2b5e56b871925022b9e61692cd18c92b5e3de91f121562b1ca3c8bfc93c70bdc4f14a4d8ece0134a6a8c132b6630621acc66702561a14311862b0c5e18b40b383590f7a23f420188f712020f6caf18bed2c723684026960d2922306c093962505ee082c14c89e3845a1eb4a95466d8416049c33a46678256059c1f88667114636821acc12b06b256544808c6e8ccf1a14311862f07e2348a1acc12b0c4618ac47e84031202163c63a83db17da31bc5e987df125a31b441e92bc8257188c315862f0c5a059c480812b176e310462f8c2f17da03841ac8c6f10062f4c1ec866d18da1f7c68292a304521f6433388bd11fa12cc2568c75085a352c60d480388022b9a1acc623120204ac47b862d02ce1ef41ac963911fa578a1acc901025623dc63b886d0c4631045f68bb701c218ac0b3804d183623f42c78c750c7e28bc5198d47157223744638ef108da10dc7de8c70825723dc311812b189a059c316862b149a31ac5e194231a9e296c61d860f26ee1dc43bd87170e360d640fe8c4d284628d45098f0d1876183c5d18b631636439c452830d10062f7cb1c91a91901200e1ae8cad21ed0d6647b812b178618ac3119377189a059c3168a4d18d6508c6a78a5b1876183c3bd81fd0ee21c6c38b8a3315722e8c5b18b1b06b232244388ca511fa58ac9188ae9199d0d6647b8623025631340b3862d0c5629346358bc3284628cc55c937706b2323c778876286b3188c47b812b189a059c316862b149a31ac5e194231a9e296c9bb8c3b0c1e1dc45198ab911fa4a042418f471dc220a46408c270fbe55aa095c1670c5a18ac31188f7149a2404095880310c64c444368c4506b230fc552952314b627e4355857b1a024f1460a8def0fa9200e55283591b6e548a095c1670c5a18ac31188f7149a240456b8bb502560d6647e858e825718ac616860f170e2d1c57f86230c5a059c32b8e17145e28d46a78d151e1a296c3b8877b0e4a1c8c0fe835917a21004b1c8ae70f7e318c095886d1b76))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x20a4845861b12023ebc0b3804d09663ef42a8c5511835186e84580fd0fd618d486084f7012a033c25c86930b1e413c8d094b10c36326225ccad1097212cc4809546955f2abc2a1c7eb0d1a140484586230a852abe47b884d002a03b48a3819f1052240483a94d528ce2abc55d8ab31e1a351c6e58ded03be23646ad847322de2bbc59b9109183541d68a3890111ee03b400a819f109a20a483a8c95190e31a4b158c39222a31d283ac409194e41d45f5913317ca2fb488ac7192b1e393283ad11517a641d45e55115a22a317c5a58b03171631bc6028c2f10da11e423d91490dae45d46678ca50f2e3a5c28c517586be110c900514988f2230c48d91b91576182c5c68f0d22de333a88ad075186630b44368fdca0eb41d43668c6326b6429e3118c4ea0eb183c461891b157a23649634ca797f22f7c61d9035194e31da76cd2090a363b6281bc36b07a6486a051c0a30f6d3eae80684d121813d666438c6918ea316c7828c389037126c7cb454380a643f2229d5852b12197c709810d175d0d2e128900f1f2e52dc14c422d84a208b2076c8f701d9025e314809681db150c4278fab08a6213400a8851228e20a4a9683f72ae6290c1d180ed1126240404a8433085e206c40c846d0696163c52184d502ce1d6c82785ff0c023d6460884831786432462e4f59a09e163c00b94ad190e312c63a8c5b17822b1cb1591bd27a1150e8a3952d0a85359e5eb8bd3179642ac6adcbd30e322f4268dcbb70e322ed20a0ce9913360f5c15781410779150e426801510a2451c42788291ec20fdca9892992792520c48083a30b1e034407685431932230c55c8a33266e163c4618ab31a8e2ae45198dcb0c7e2a9264ccc95184a321c5ee8bc12a82303c1b9962b2bc92d8664a8c5b190e31a400c8c38942332546128c0f18b62f74aec8bc08c37163c82780171b964bac6ad4017a95a163c6b34015802e284430d8a11002a2cd63ef83f72511284600b808b109a240a38ed4ab18ed0056312884d002e41d438e80151922308c6398bf518922efc36e9254802b022c4269075002a53ac414884d20ea005c38e8a112a1e30545f18e51175928460458017002a01324ecc6dd1c2d1546a7586330aa201345fd4633984e31345e18bdf17f20f64070934c8aa30134a8685512a1e2f8c72180e11572008651989c10c8a429c71e4015802e008438e86bf002a14e6315869c802b2134045801700421afc42890750fbe2cd4414871d13b214e400a8b610d02326431983bf84ca0efa35fc401248518ce64a94592a82237c74d8a10877f0efc61394ab189a2f0c92a8bf8877f0efc36e8f0b0e3e18ca1dfc8c315723a6435f905d0e3e272460b8bb308e60f541df46bf91862af45308ab31a8e2ae431986bf226a409a64cc0210fbe1f642a993b11a352d86144967c93b3306c5f68c752b762edc6209307087a038455c934d13820f441ec83d51e4a354c5e98c05045e33dc64c8b610ac21a7238ec0210116005c83a871d19c22764ac84ce1a3b2022ca7a49d98e3a022c83a94f50e3a0084426801720ea1f7c4ec4b358b3e221c7ac927893b3022c31594d529d653a438f804d2a1a543c609874d22291c76010884d002e214442788292556338438e914919211c764278851109a4aac14e813d0116005c83a86a3228e067c41495ad15722af451989c114c22cd45b18c93184e31dca558c4d0c56254462e947f1876450426c860f1d421edcb3b877b0e421c74117897b12fe34c468c896d13b20f740c2846f284d2cd64268017109e21449558b35229231ca59ac829109a41d400b95ad157a29845598d47027a451c0cf90371892305459f862b12a230f41738fdf23d61c7c6c98b34a06f20a44269075002e56b455e8a61156634fc6a38abb1e1a213c42892ab053a04f43de9147033e45d45ad8c23287630dc91f9015181a02bc81b967d260948fe045923ea8ab40dc982543b8dba183c750877b0e4a1c8c698887508ea22ac1969100a2eb21344278851255645263158951225133865fb8bf517da2f9c31589511c861b7482e860317c922064438cc88c3718941c340218c4a005c83a862b0041098ea2c955118b5080e6138c1318364d6c60b40178c4a005a017c10319b1005e10183d10c56098c0458017023e21343b39075228e067c427882919222d6c6498b131736308c6248c8518b200bc4368bf527924dfc5ed861b14ce220446d8ac5159233d47868b71114a379497586e52291299e8f5835d12c1186e62c808b192621b45ad851b1dfe22048f5826f1db1080e315826318923164414884d228e067c045907504c6005c31582030076047c3b3884f1922324c5898b9b18463214017886d17ea4f2430d888111b62b1c5628ac91bc633d47868e1324622dc46678a2b114a3794308488197362c4c0458c930e661cc43188f67063a2acc6a38caf181a0f7c533461b84de09dc5ed8c0d04ae5252101c01704c632141318c4904c641d4611808b04c6324c414884d011641d41318c9104062144427886d0c3623745628cf5260e2fd41ef94831b29186e131808b002e213435190750ece324443691470406047c427847708ea2d6c5cd861b15722acc74a8d4711b618c444087350cae00bc5fa83df2792299ea7d8817ab3a0e8a30dcb9b16262d6c0cf923116e242443158de518b1080e6118c93181a) (ReplayFast.packedGroup 6 0x80e1018c15249a3064a158480983f385c66e928e8903240499b8bad22da501c3f58203249a307c5bb8b37183650d41e883eb07ee10045fd8f6d21aa2f240298a2f04e2345465d83bd2762338c08486810266120428787caa86b080c60a9337175a306c8b69407249a306460f88f71f5e309c60b904f23624a3a99bd33722d950ae36986c9297230922dbc6c91d42297452d8a3319ea27e42db5407982645d460f8203182a493460c95f92bf94b7e3f58d848a8713246c24203840645b42a189011836307c47b92dea66f4cdc8ba4203880245b43f68d7b182e45d48b68ad511ee195c1018c1ea76b1b3477253b184e252f41de4ee58e2a3b94016539782ee24629cac7190d924a3c5638a3325fa18ea8b6c8f722da307a9c1c7150da6468c5135337983e4cdc60a924d2bfa3064436871911b62b1c5628a3319ea27e447e85b718494cde2018c1f11ee2b5496fc62304054b2eab88eee84071d9c101516da2da4b1e47e8c248f8322c43e083bca5531bd4a4b5289905214fc92688fd184a40ac41687df18425914777521b908208ec88851a18b2e4d9a2dbcaef0d9218fc46381af0c76230c2db8b770626386450c896d0d56130c77891998d5a1aac98981830112162a8bac901183545269cb912984a2025a88fc28f0081445638f8623182d43b639292dea1771f8c0b1913ca13f0dc406d8396a0eb451c7364e1184963842832c1d903be53b281bd30721764402663c5cd10bd204e408881310d621a46634faba44a3e4a7d4d2eb24113dd641688671b691a9680f86a511853d662a0863a9e870a3c04b4e7f8c1e31d2660c027198119de03386768817219c2054e238ece4e526ecc6371c4536566b1906488a7195c22945d78f0a175a3a7c8850e9d35b600f943490f31e3443c4d678c5646626a5c62b225107d60c881f4832f18946ca40ef910a207a04ac0ef012906360c680948323064404a40e781ce0252075c0eb012903a6074809481ff065c04a40cf819e0252064c0c90129031e0638094816b02d404a401d803a03fa0cdc01d0335006e00d819a826b006c09a462f8c5e35b2596c52d0d0619d2557d1472a5519a67d786668c5f19a40b386230252290c55781310c5a18bc5df8c4917ea2cb461180e10116319c479849119224cec6a583d917b52cb604583ab09362cb49c14aaf95a2199a3acc6750eb21d5cb044a839da2393253ad3a11ab524be1f48f748dff027c04d815d28550bf607986ff14e903b600a884d105203b400b8629125e240417e467197d2313c5418bb285fb100447b858f0ce22abc17e8f58955f2abc4618ee915662eec5da8bb31786351c9474671a09e163c09e8d6711862acc6a38671189a3ad46224d67abce337473f4671a09e2ae43388a33237a4ed2497c629002e1fb40768015109a2e54480892f1acd217642e8bc29acf2fdc6348c4b18ea2f04a118a2f1a8e23dc653d2811cfd24be00b8829109a00540768629120223dc2c787ed172a230c55c8abb157a28cc7868a6108023ebc45a892f17f231ac5e1942318ed24be42e892f24b603848998fdd17d92abe8278aaf149a1b344df8ab3157a351c53087710c1e30cc75a8c3a955f317c6378c2f18a2006463b4a4d98d6318c616935b189d18a600b87ed0c52189cabc8094930710047ec41c197d6144460c41b7838206dc8584017909e451c47b8017067e03b442889010a86260c311804d04063ea219fc017109a23dc0768851228e213c19f94eb13070fac242873b274206dca4484bc867f154400a80ed10520cfc5f5913317ce4b445598d4711b61c64876433f8aa2005c47b80ed002a20a419f806d1306293463192d1157228cc48095f2949b0054426886d07d62932541c0e1055529363f58faf00de413c2c792eb11b5260e00b833f00da23dc076884f2a1a0fac39d8db91f5e141a19fc551002a20a419f8c45187e30a44368db51f490cfe414884d228e005447b80170aa23684480858f11862ae455d8a331e1a0cfc070925b125d0cfe2c788c3157a298455d8f0d10ba0cfc497cc63155e317a42ecbaf176e346c750433f957228cc2c7819f07e20cfc104817301a2496a19fcabd14c22acc6a38ab91bc61a14a56904f28ee4b2c46d833f150619c488b89831a61154600b88f701da2fe42a88c3b0cce3174414884d002a2404abf461b8c6e1a24abf8df08aa30054635884d192a20a43f5855115aa501c42e4551992a3134369806d1e8621da00bc84d002a23dc07688290c3629346538543125e20a400a80ed109a23dc30d8a4d194e24043f58017009a3ebc84584ad0aa212cc6adcfbd02cd29364808a4c925f32245fc8c6b17be304462686d306d60f4c461892f19c5293630d88f7109a03b45268ca7992a2fdc6438c0f17ba58ac81b4a4d91ee213430d801501da20a40268ca7149a475c46f8ac7158a2b2474c8cf51e1a356c5f68c6f180a2f4c1b5909e9ab726fc6318aafa23e30b2526c58f1ace47ec461913315722acc74c8d4711be37b41b583d319c6376230dc8f7109a0054076884f08da2abc30d8d5b120229349d08fbd1f5519c65598abd1a8e29843ba8670994f329c64a4d5b8c362abc23688f701da00544289147109e21346ad93a129124aa40db842e9ab72404526c58f009a3ea45268c1a99331b4c56d461b8fd62abc23688f701da00548a3884f109a)) (q (ReplayFast.packedGroup 6 0x14d6246848f0415145e8d487b88587112c22a83df090a36e41e380cb08620d24115948514ad032e06581eb0035032e06581eb0335080e70c8cc5047e1ea20a0ce9f078d02ce3cf86388147240447b8c27016623f46128517058640ac4618abd14c22ae410180a317f605042348bad182a306c0ed86812776305a234c3f115b90b0e47e95fd184a05040518bfb00da2eb410187e50166305428b8b77166e240460d81db0d02305c3a6871f25d628f452d89631d164bc488b8dd683b71f947604141920202cc60a8c1303b6307460d8141265a4b1a14dc3ef19ed076e10187df1836028c5fd88fd184a0a6c47b8c27182602cc60a87190b6d0506afe917503b6050460e82030fbe028c5fd82c30e320a6a161c141183a076c60980b3182a080c3ef88fd184a028c5fd85b70537359c60c41db8406050460e87df01462fec0598c150a2e2ddc59b806d175a240460d82c305362f8c70b81db182e3aa434093c111790a6e03687df15ae0f949bf958329f6014c03c84690536205a161c0b3182a050460e80a317f601b45d689011836080c3ef851716ee2cdc61292eb05862f8c1f28faf182e1c7c4b1874d1cae3a2c51e85e725e2375a161c0b3182a050460e80a317f601b45d689011836145c1018b77166e385c0ed864d182d05068ba80a317f6080c0a084f3179105063b3878718421e243c580a317f602cc60a851704062bbc5bb8b37053a050460982c3182e1c7c0ed863f0a6a297452c8de31a8e364c896917712c63a2c95945358166305428b87670406028c5fd878718420a740a08c1305862cdc5bb8c170a6a1e6c26c8d9b0c024dcc28788fd1ebd076e38f8a2f1a8e35ac6c981da8a6b1c7c31d8a2f1a9e351c6b58a5b222e076e896896303b64cda161c7e51c0a1a042988dab00a622020a0c0a317f602cc60a8517040613a4307863b146a353c5098a5b21ee366c5d68e05182d028e05180b3182a080c3f28c130fbe0b0c60e40a38282028ca5e8c170166305428b88fd11ee24046128c27183644b451e8cf50e9a57aa051c1410756080c05181338d0214c448081330d7e014a051c0a3183a304c0598c150587145c47e8f471849028e96382030282240432680b32b8e080c29a87d904ca1f4c431864f080223dc61381411202193460d8c130c1e2eb41d580b3182a145c5f18f6d01c20f5453f881d08da10dc16187b70f6a173405142c3845e0b0c71e84bd138a07e477945358406193c0a089010c9a22fc6098c1b175a0eac0598c150a6a3414117825717c63db41ea8e3d0662270460c8ab9251256b2327c9011836080c0a0864d1826183c0598c15175a0eac28b8aef16ee2f2473780490c9e0dfcade93550a1e15345078a1319ea297c91888c711861dec0fe938e8c9f080c0598d05045e05045d68c131792012460a8be3201a38f411389c30fb2284c8e3464d9f5e3aa42008052894b1d3452d4141a58e050460e80b3182a145c10191d91e8e304a0a0c0b3182a145c101890123b2100c60d8c1311ee0f6c3078c27182e1d3452d8d9a816723f469b864d0a2e080c61281410fbe240460d864f080223dc5808d7b184e304c60b84a50c1e366c9e38a5910c602ca327c20302821f7c4808c1b1a6e2eb432685171792014c8248c130c9e012430783eb11ee35ec6138c172142366c1478a5d21823cd426c854ea0931f7c34685010aea15e429785428c9f050461295fd182634dc10187df0c9a188c2524141984a34dc3268203028210043f3924311ee2c043448679184e304c02a8261051212920a0cc1d0c9a2f24824864f17f63db469b8bad0c9a2f8c1ec8c25107a145c1018aef16ee2cdc4618dc91572110c2228f3d13821ea43d1839701a6050490182651c3216bc273891b1826218c3f287d48c9f34dc5d6864d17c62f241ec820307d6240458088f70c9d34de28b82030d2234dc1f88b011aa6304c47b890111fa309c60d8c25222a180caf54d37840647646098203135e2f243268be317f60f4c7b686910a2e2bbc5bb8b3711ee100c4808c2711fa354c60d8c25183a4124815860f123657ac6e4887310ea2ae45598443088a3cf474c8d4721e248f49a3464d8406193469b8f95935e371e3a8813a9a9b4db432a4d3787ee080c5808c131202306c3078bad0c9a2fec28b8d3717921f9c9498679182e23dc6138d9b0e3e297452c8de31a8e40e46a68e569a6f24045d688f70c9a2fec1eb829d04062c046098c1b0c1e145c61388fd0c9e1f7c6bd94fb26a6305c2878d9b0e3e4722327cc271826012460d860f0a2e080c3de8b77166e309481595eb12362ae455e8cf510ea259453094431a6e366c46c8dc68c9b1934327820307ca2c0476680550c9a0e8c1d28f950cf243548a287e7095d4516191825d0a064f227cac3e5074a0e8c19192931aa6097431190d49d9b0f9458089af0d2245146d084b71d9919361f282031f2a1a4407a864d0ca94ec686a8096a66f3a2c6eb50d587ca0a3c86a4f95a2da080a326c64d1e863e528b6c3e50c46025c7a190d5878e349466ec1f10269145e48092c71836337460a86cd0c4a3062252cbfb297a305c60d871f175a2bbc5bb8b3717c63db41ea84a51cae2b1c5628acb1d32378c67a8a611996198c5748516894b235c10188630fa61f54287826509493606113825a99bb18dc8ba876711fa543a240c7311b01) (ReplayFast.packedGroup 6 0x235c29286990d2e116489595e10c1e3d1c6cd84a5221d12be4338e5f10ce23f46468767095e14e452e8a5b14663cd467a86b70a8a227c461454590ce23f4646953910c620a45b2889d1192422478384d90a1e151422c46b7991a57845de8a6929c514e643388fd191a235c6d887672a7214e498895e1228a315c40195390a4a218c43388fd191a235c6d88539262212bc89887672bc2451462b875501c22f641ec86b716ca19346908f17044e403235bc2ab269a2abc632453991ae12bc8988db10ece219c47e8c8d161e2d5c43a853917b2014c1ec86b728ae099c11e91fd088a110c3118c570e3e505444fc62520451ade46b913110ce2f641ec88fd191a1d9c5cb8b0f16ae21cc43a953910c64224824850f1e2e116485a8265009215345078a1719ea248c7f48ae905622d1444f872511861b8476f453991ae12bc8988db10ece219c47e8c8d172e2c3c5ab887310ea54e443184010c462c0462b8459216a1c7c6cd8b4520462ba400984f3157242246058de3298d12be46b8db110ce23f464695390a4a218c35b90b50a722f642578ad918ca004c6aa908904ae13347d58d04895f219c46b8db12a72149435b805507ee14e45ec84af1816297452c8de31a8e388c3118c570e3e2bb4a028c651a8a004a711c867172e21d45ab887311fa323446b8db12a72149435b805507ee14e45ec84af181629646a38fe11ece296c67a88bd06fe1d9c58793112bc21a748908e2301451ade29283f7117a1d9c43388fd191a1a043468c57262257848a286b714b5451638f8d9b0eea22748de8ab91c8514e629288d71b620fdc45e886711fa32345cb8b0f16ae21cc43a8459216a01248a28a131e6a2a548f68a5f168a2b6438f8c6518ae35ec29c51ed86be211472545398ece14e28a2c867216a1164292953910c6274c2a64225844a2b82558ce8919cd149647e91810fbe14948a288671561471e068850a95632ac472fc90118e12ac6292808b23021f7c1338c8d238e30d43b38ab10c4a397a8b1cabb157a3c345308e4b06be2d12558cf470c4a311a292d1810fbe515c8e38525191a23dc6328c8f120244ac81190b511862ac455e46038d9a230c38c860292bb1c540d691628a4b23dc4ae441b8092183c3668ef115722af479a8a610a9a43dc843920d1d4256dc260841b0a492576433895c88371c6c20d5181aa72460447b91eca38f1f94a9c91c7239323dc64751c78fca54e4432918191ee32224aec901191e47b464487df0fca30ec64a882d298a4514abf895ca28b022c8f68c890fca189404588fd1202531285bd62b190d39be3ef8e6e9bf710f47eb4d1f980a31dc8958cae978b028c46384372a52546a4d6c08b249a0a6c31586ca91931f7c3d946cba46637ec8be86790cfa1a1434088c90d962f0c68d8bb11d42297452d8a3319ea496c46380d1086e2a9c33346cb8cf21a04342867d22fa37ec46486cb09b226b4a578bc51572230c4149180978b19e462686851466508c8e38bf8935b183c38c8ad914ba296c5198f3519ea27e446388c31de2289c1898843086e00ac35686ab034a130c4d68b7f1a3d26b6307942324b603445538b6f178a01a40248a230a9a17742c548c9917e1c244648c3b18522ebc4d690b714ba296c5198cf52846496c4638be521db03448a250b7875642dc87649ad98523d144d650ed8ee2181c306860115e62cec26c90ed1466508c92d8be501a2035455383a5086e4f24117925d1566351c4f386ab0af617444148e75098643b479e91c90b161e8c511878b001943b65258ab91de2289c8e449ad8d962cec4648af316f630ec6148baf0c7628bc6a78a331a8e279c52d8ab91e661ab4355877121da231c46192310baa22741898e1911c625b450c90910b1600240c146cb8d962ec41738bcd135a22d2365c63b146a353c5098a5b10ba49843658bdea4c31c6475052338cfa1a0461688bf0cf24d4433383eb0cf21a148fc51c98e321aac56c8ea127da130c2ea84ef1a0f341c2c551a98c1e2b626fdc6810cce19e48d48657107a37ec34291c787ca47e28d4c67d17a619e432b8df922fa1a1434091a9225618ac62f88c3157228cc62082ab0c76404c0688cef09b22a9c09187b308be451a8d4c67d0cf245f44618abb1e1a195c6fc8bd322de2ae45198b4b16062e2c3428bb7188218ac62f8c170426059a8bec67d0cf245d63158938a28b10dc553511790ce337a199c8a5115e0c241998ccc8e570394003966c8e4f1c9c395893ca22b4a3c74b8dbaa06314043f5868d0af215d42f68542a057162c3554fe7a826028a7b6c10d0a1e194e95d91d088cf1c0c233870304b20e9c38182590e0e1dac32987b89ebf1b349ce4ef3809a2abe53480a291371b4c7a3434b82ce094417b834b20622abc44d4ec1992a320464494af18d61e1474fc6d31e95359e43896708ad73cf4489856b06d6302a69bc437087a10b40514c9b86a654ba610cb11248a03249f292a0983b4b245d483d717c130661328f16982f1b4c8be4c13974a19925fdc0a311ae47ca5f1ced124112f26366903b1012419a5d6c9a513692cde1f1913a95df03ac0b748a387ce228c0b34ad78eae498252bc6d91fcd270e21b9232910304c47c38166906739c40b348179d3625623cdc04d014515b61ba856c8c9f326c0b34639907620cc76a45e78e664c022dbc62518d1))) (q (q (ReplayFast.packedGroup 6 0x31348fc8b48a03b213c8a393c9201b5674a944ec786fe04aa741c43d1039397e0688aa69c4f0f9486a8c209c4707b400d4db1812e0bdc66990b08bef208441285f70b45341636987290d812f8e5f188ac99c358a463c4499885a125e24c84970415323e04f809b0ec92f264168fdc955f2fdc9928fdc877f1a649268a690ea21afc67042a9ac1a31ba153c8fd120201be6478c95105a0efc55d8f0d03a601bc5578c3a80df01bc5fc83bf1566323c1538bdf05524ef41188c1119020dac3c3899085530a9c5ef8c7700de2fe41df8ab91466313438e82a9002631aca11895117850aa6b1b8876854f01bc5fc8c8f077e2ae45198f3d1e023204118871d211621da118d08b0fad01be1df8abd14c22acc4f38abb15163c3455c89651e7a2e8c58d8b63191e074c1188bdf00de32044158cff19be23f464a92d9203a0fdc1178233047616ac7d080a305be240463b8aaf1c2a229461d82a9054e181c5e48637281636dc5bc4bc998ee32543c3882b17462c6c5b18c4d0e3a06d45e488bd0fca4934635871b20f12f2634c9443178501be1df8abb1e1a323c0e9806f187623f464a882d12022abe7268c7680df58fc037868d0efa1f5a037d63f17861fac1188bdf077e2af45308ab91d2a323c626806f19124934a538c1113421a043498c5d18ee23f438e904f226901be118963f00a61fac1df8abd14c22ae46f18a3300de4dbc62e88fd1202325481a8c77209e186ea3f955509b22012037c3f72c7e2f0c3158c5d179223f411880530fd60efc55c8de3146601bca3f84d911923eec42f85c90fa215cc7138c108463186c95b83fb0c362c743f694fb1a0a23f464783bf157236c40b38c5d179220b463b8a33155e08c4a19947e9a0b186c58e8db111fa34126d8c6890d261a5c33e95d29a0b31ac1fd861b0fda53ec1df8abd14c231dc81a816718ba483495b8c3a8c370fec1df8ab91e7a323c640861b1f4e30ec5c88bd98c46313230dc01318d6074c64783bf15762a2c6408cff1566279c55c8e951bc63cf45ec8763252620ac45f8d0518762e4430d8c4c9a0b4a4c62e8c6b17462c6c5b190bd12a21a4c38e904f1c1a555458680a297b3317464490051876368c85e88fd12a21a4c6268c9517864e0c63b43bf92020efa58ec3fb1fb12c3e89487b6955f323c64a882d18ee1fb43118c5d1f5608c21dfc3bf189a23f46478c95105a230c31290348faf2b54200805320611c86085810719510efe647890111fa0efa319c63b0a8b1364464452589b2143c74143bf98ee4b3c64a41d392020efc0e9826711ee31721dfc8f704ce218c29291810a8a2c7445f86330e423044a708b1b191e2abc29f81d30f7a1004580871d0906313455c8b0f146631ac31f8a6900260344990936521160efa390c289227a1f5c29785348c672c743908633155f23dc895472184ce23dca7046338a4a099c8c081d30a8a2c745ec8d05239222fc431886b10d236c447b8b6317461c742418c4d15722acc55e8f451e7a28cc6f189e714c2136431f80d1155e29a44028721126626043e886010ef606a40ff813d0c6643544d0850b0ab242223e8c3eb26e61f442958535219e0f1c1e4911f041520161f587710c024dcc3e8850f0a6a2012557cf4517462d8c434886b0a7e3484827903b27da1ab43ba85870172068c0e68aae9b630fac5804d05963a22fc2a281d32302099c682808b191e3044312808b16362d8c35193270e3a29a42418c4d0146535455c8abb06e61d445198de31516244c5e1863f29e61e54404880b01aa204a682cb1d0a8a46041338d211b5634148e44dab91ee3042690c8f718d5341647b853f0f7a2c6c5874bd991ee2f7a5d2cba52641128e25193fa9793022c3b14b1d91fa2c725d2c5011d8e025a58ec26711ee3252587c715137e2f2481d8ab906ee0dd46f18ba50cb52abe7b38b1d2451227e1f890d68a8b074c8c082670a4a218c44f854511ee323c5b1912b189a2f7c62e886b10d22abc61d860f11fa4224a558c950e9a143c7788a0f14b62ae42a68ea10ef628cc0248721242234c2557c267113e23dc47e94c48a8b227c13388fd0a8a2abc8c08525080223f40e9889f04ce218c9e388f71aa630446478b63187644ac38e8c4d192a44c434e886b10d2183c778874d027a2ae451e8a5b146653cc3bd8f7f1a612abe8c088fd113e099c47b8c8f298a1c7462694931929227e13388f7187623f41338c9529c2074c62e87398c4a55fa35bc7b7044e43020e9d1810f7a099c29281d307d6100c2008133120223dc47e8c8f187644ac64a8bc317be21ac434841b2059074e8c0852510c6238448085251af623f40e982670a8b23dca6241d38a4a47344318525230223f4844850f1202474c3de826703a635ec47b83f70802323c61d912b192a2f0c5ef886b10d2183c024841b0a9a31ac5078cf52826535a0e9c863230223f448091d30f32195c3de826711ee323c5b18b1b174630ec8958c950e3a2f0c626886b10d2183c7788ab915762af45198f0d14c23a843bd81d303fa3d9c4998a530e72508c7a292fb09b238648f693d68a73060c35844af945e35ac5704459a5d61dfa133c525095e099c9db931084cf219c292826718ae14e445e8403095d099e4338637095e23f4646953911ae218c3428dab08b2240420195e11aa63d1c13345398c6e12bc43388fd191a) (ReplayFast.packedGroup 6 0x12e484580530fd602b41548b25167a24042c78aae977b3f046234aaf84ce413c5de88da855323f425c908b00a61fac05682a9167a321c7d783eb1d510aa647e89010b1e12e484580ad04ce3acc7d783d107d62f241548beb155e2fb25e4cc47187e2f2462042a984ce2ef446d88dd1a3637b40ef847906d60aa4070881d088a110c38c82dd168e31948218fee9d67413c8f88bbd958e2b145198cf51de22ef2754cbdd17ee3234a308c0e8973005c25c855994d234a225cc4b9002f1fac1fb94fb0ab2005c3da87b304b213fc27b93c9201a01f22acc7eb07ee53ec6a9855926aa14ac2a9901d2a7d15663f583f7253609644808d531b5a54fc3e885590992221c8444dad8fd60fdca7d84ff09ee4f2403e959d154d12e63f58dad23b212e41f58ddb12021e6c6dc85450a0e213c39d44b9a3b223f43f5813323e6028c2a28635228e43049aa84f70aa606346a99463097136b63f580170a8934a68f980a297bf349c9684b3d98d2316c646875f158e28cc6f195e72ace32742c784d90a1e49fa592c7eb26dd2ab600a915b2719186e30c84ff0af115be7f98c3c8aa3063421745458f6a1ecc55b84ff09ee17da1dfc63b09b21dc42b7865a828b2b2c5308ac71bc628cc31d8d63249e287c8a08eb32101037eb39884d2ae21ecc26784ff09ee027c5b685f6815b23f406f80ad0fd60a9c0a287b5045e1ecc27b84ff120208c45ef8c950e3a15145fc8ab7077e2f0c1ec8afd014629a42fb43bf854e08c43f587b309ee13fc1df85f68a8b240405680df046231343f581450f6613dc27f87b504b201f4128959d192a1c7426c863b14662ae446384372a51051648080ad01be0a9c1188c7710521544426801523b2325438e80531cc23aa455c8abd18ba413c5198de314c2186a06fc76301be2fe4556854519122f7c640823d120231dc23f8144955b2f7c64080df17f21514480876318ee49346358c89047a11fe23f8a268a8b02b43f289010a8a14c434091d903b6577a2a2c0ad0fca2f7c64080df17f208f44808c7716362d8c2a288fd276e0a9c64a8c4d0e3a1ff441e88c315722acc79e8a3313ce47143d18f7f228218fc02694d51b7e1e24534890d18d6413c4b88a1d2331151662e8bc311fa0a9c5ef80df17f20f6464080ad120231dc64a8b250146151458084ad096627d67de80968a8b313453481e1a70631aa06fcc81015a24045ef8ba316362d8c0f087e50ea22f0c47e83f7192a2c0441e8c4d0e3a230c55c8abb14663c3431f947f01a2037c06a850b04264cd48a987d510c645ba0f0c1e11202320455688fd191218ac64a883d0f0a40d483341e197be240463b80ad19022ab447e85451786325441e8c890a7e27d40f08a7d19ea188c461924d26ed27d647e8c95191232044808c7717be09941388c111a463dec6358e4f144e08bc23fd27b1571078632b8c810f0a2f7c3e4931b0bca21c43158c950f0a31dc5d18b1b16c631ac81a8a271e962ae455e84c11e7a14846ce8a07141608cc48489f512320dec06080bf06ee11fc0fd871b03c1151647e8c95107a195c64487850a7e2c6c5b1926d0c46348c2a28c4d26ee398468a89911e962ae43e4931b09c63cf42f28d9d0a4208bc1198a071f4224241bd80a2955b3204644890118ee2f7c62e88fd192a15146b58aad04ca09c46088d231a4a4d146354aad920231dc6408c890f0a0a9c47e8c95107a15144c889e71a2a1ff462e8bdf17462d8c3e4931b0a3e14744388d2318d6413c81a8a2720761ab47a58ab90b56030479e858b155a4e5c5114545907a2acc4df8dac891f4cd4765416f87ee123c2a2934f02dd15161fb83cb00e6089c694416f826a583a056c54517f22f7c48080ad02de2cf45ec8e0f9876320462e88fd067e325259ec3f7178630ec63b8b3d0fbe354c15387390d392cf662e8c89167a36b66918c6a8e7354b483a4545920202b45ec82a70ec61ce45ef816f17860f641bf8c3b009202b462e890118ee36b44148545141a285c6b589231c1e322401681449c1f1f7c85087b504ca4b922a2c16f1786240463b8c3b015a31745ef860f1c1e151487b4dad917e1ce45ef8c3b02de2f0c48080ad18ba36b450a8c770c1e55fc70790f7002a15162a28c889b5b22fc39c837f015a317461d890118ee2a6cabf8e4d002a218ca648eee8e7323f439c8c94938b20f411e83d914ee2af454d89c515e21e8c87891ed1fd222c43c584e712620e5c069890c8e73240461d80ad190222fc19f8c5c82df24046d680ad18ba30ec47e8c950e7236b447e8901015a100c61d869118ee31746a9816e9b5b02b44808bd9989a30ec63b82a711fa325438e8b4917b21f7c3a68a5b1d42413c53480152c8623225eccc4d2756322239ccc81067f20f439c416f991218948eb90351e0502b65ec89011d8e23f48248c950c6e1a1461d8da118ee2f7c5d18b1b16c6100c1ed8d53191249341538c6b067e0ae40568c110696028c0b78373145e42d44c8416f8c6e325438e84030d0a354c9268dad054e18ec9c384d9289205bc9bc87b90412574403e859720e142d63c8878f259a28bc51a8a331a2a279c7868ab90a3247b418e9231211a28642c593ca9b5b09449ee83a1270e10dc6d6434b8d0a100c6a993cd00f20d2a824c637120223f438e8b489d8f23f4763502d9d06028a763cec70c462fe41fb89010e3a)) (q (ReplayFast.packedGroup 6 0x395667a843d00de45644634e498b72328c1b68989144932b63119188836323e40d84ca996b62c4c65441b1811633d421e88c7209601be65688f5036201bc67a9307107a31b486e8c6093130c444c484128dc337b40d8c06f0362022c3704cad80de06c4370c6e1190101be0d888bf195a39240458e55249a1a24037808b249a02b4754c7ed01da191c3d94e559c92022c0d88cad233a02b43f68daf19ea22fc1bf84091caa1a445e18ea918220f5468c822f29ae00543da4ea9811613cc0564e5592021c72724ccad036233d421e88bf11ee31ac402925d0d123132656c1b1130623dc05641b1920206c25d3c37f183a2f1c1ea8ba68c630f54b2d9014836333d4ab181b084eb021c0c241b199ea10f446393070b7220a43188637194636bc1b68e4904ea31bc5818c6d04622ba408e8c2f0fda32b43da8c51045e0e640d880190dd109d67248cf5087a235c3188d3304ea08c408e87ed195a1894526427599ea10f445f88d7118e1b8c69986311946278463c8b072c5228ec5749121023a25b44d18275277a4d8c311935b2aed09d621e8409180e55bc7c48473158e46448808e9923a209d413b82e49c9333d421e86311c9234cc72a862518c13956318843d1b5e33d498388290fbe1ed41178f5d07a2354c32388c89c9333d498388291b5e10f463687df0f6a4edc1178bb71eba0f641ea8bd31c5313cc60246319b5e33d421e836d06fe10246f6924d120218c4370925718da28ec9838c7110522324777822f2ae20e64a7c908b19dd1b8667a95628c6324046f688d719ea3104ab18cf5087a231c98388291fd21b8457b924d194636bc1b6837f0812310c3ef87b5045e3d741cc8ae90c62543448b824b12ae13cc05a80e507aa2ffa6f6ccf5087a22fc4638dad9202163a651cca316fe2e6c67a843d12022e2c6998625170d328e67a8ee10dba2e2c3cec9011735104e3ce84128a47022c5a344c5898a1aac32d85ab1742177427790b90a45325e3468fb8984313cc9264bc9811632544818a6920590406080801d2a660f225e2c6c70c752e4e30387170ee12cf69768166832f0f7c0cb4b258fd23e32557c7b31f76217a276d0b909d9178e29085dd0bc61aaa476c78b06f22642423c917126225cc48684c32471201681a88c719291176867845c8f7f0c8c0e1807c8edb1a641df45e984ce515c952876d1ca915662f48bb9180e3a046294553908e328ca85448f876231a20b7c90102dd0aa61d8883d2896230a0b7c073015a05bc3f2924d11fa030caf1858f048a0aa43fe848f249a0dfc2a98b8f18c231e45ea8b4f160e21b436088db086e2b1c5628ac92a5228cc74a8cf513f23c34068915124621ab4355916f0c8638c4261908c8aa749341d8883d18c62c2c5c98b53118642b455989e70a171ab441e88c31566351c55c8a3311b6237c745887303ae329450d850b0b56138c2c5450b9e96190c05c912e891f2c5c5ee8c7f18d2321c85b8ca70f0a2b1c5628ac91e7a28cc74a891325fa27e478690b328a2454432186ad0d5643d411d84c70bba02ec89342a9815a01cc0b787e5249a23f4122858f2bc6030ca2b8ef918fe32346348c87194e38ac97e8ac6848b578c3df871925020ec4631416f80e623f41fb8ea7048a22f434c82a9249a030c917850b02de3ac42478d868a17413cabb95e3015a0c847408a3d1bc6353c5638dd91b9619648e342a987ee22f434c8ea7048a01cc47e80ad05522b1c5628a331d32378c67a850b10c6221c2ac85532052516482789c9107a29a446180a31e161c7c5e98bb70fa30f5ca0e4553958e378c1fb80ad0aa629a49c680a3266a1f64508850f25f2196c41e87d08ab314d4a3845538b1e02b42a580d12a5210dc22586c11421152e2c78ac519ea2b1c519863f28e6312c61f8a271885142e1fb88bd0d323a9c47e87d30faa143c99a850b271a0344827858f0cb618fc61e42a987ee22f434c8ea70552218c3ea933518410aa62a980ad209e29a40518e27195e2722122c0ad04ce01cc47e83f7048a476402982a914d2028c402871328b215645628caf13924354a3894cd1d9614d425480fb1a4a14bc1d093150a9641143624805815a515c1338553158e2b145648acb1bc63c345308559162e2d7c5ee8c4b191a316c63a8bc125e2369491591088ab333d4a2b83f7254a230c98b95e08aa7236c05642c388da51c2154c0ad00e609148ec945704ce413c2c791b90b1e31fc6468c6918b631d45e0875f1f5a38ac5638acb021a13646f18a61100a303a122d24d209e515c06195e32aee163c77c8c7f18d24e546434073815a1fac47e84b921160aa41fb8faf29f623b42a989010b1e413c8f88ac7158a378c67a8559048a0b0c039934f0206533c32f8bc518b51566827858f0ab247c45638ac51bc633d47789557181515665ee8c8d178231a462d8c87181e1ca47408f1f294d154e15483f71f5e23b43f594fb11fa12e405682671202354c2ac858f209e4d5446d850f0aa62b1c5628e391bc633d432d88c318b523b63f582a907ee53ec7d788fd0972422c0568267249a29a44808d53014615649aa850f0aa638e472a88ed181e2f0462d966318e923b63e888ed1e262f345d88f231c922ffa476cc0517a62edc1b98473192e0f5c47647d1980238a423991fa8ab31fac1fb929b04b236b4a9f87d10b92217a154c55911fa) (ReplayFast.packedGroup 6 0x343405480ab047a20f401a8d9c883f01fc040805b0106016402e80171a1a02a405283d311650ab611782ac873b393c7588227052a027c1a4849886372e2c45f80a70156097c346877b0116163a0a6c8f7174500d653893a4802f2e6c02d808300ba020402c807f002e3b7c0a68ed50f0e00d411780a90156074c4158e5b1151053601a822f002e02a405280ab029a2dec5cd87df03a60c6c15682650fb2143caa28b4c829b053401a822f0fc202a405287d90fa6099443182ad0637592c5a6414d802e0a74298814d17362dfc5c180a9014e02ac03981d311ae23d49938b8b0d921c543b98a5d14be28cc786863b09b22484a9f414d8a622e0c3f08035002e02a405585011e0e3eec41493811736074c5808ba50d1a0f4432a8625012e22ac1ce8b8704522a545488b6f1382351c4b79209174623c44748d37173d00d65cd85b9002e00d45b7805b01060174040805900fe3b7c0a689011716005c02d808300ba020402c807f1dbe02a405581d311562a4c67a8ca31f662ddca098b86829b020c040807f00ba016441486390fbe1ed201acb9b24422e6c00b803503a62d3201ac03516ce034405280a7152a25940aa814d07a20f5c08183a116e612a46b74035802e2e6c02d808300ba020402c807f1dbe02a405583fd15ba03d45bd8b7f03a622b454a8f3d17222e3c3ef929a802f18a45cf829d083e00d45cd80a901560fdc47b8901117a097c52e8a5f1e6a3c344578829107a2e3c00b88c909b218f212fcb8b174651bcadb871f22fa2e0a01ac629173e02a4041808100fe017402c80ab00b600d476a883d115e2dbc02d805d00fe02040418059006a3b5411e841f0152029454a899b23ba0ab41e883d304ca05045b94035806a107c12f8b9b099e1ed425c831b228e1f542278b7484bf097c5cd84cf806a18a45cf841f015202ac26787b510c620a400a8b8711562a4c67a89bf0cd324045c544cf806a107c3da8015078a209a12fc41f0972097c3ea44b9806a107c7fb425f883e1e9c01a829d04560a4c12f82ef281a12e444388191cce1eec0c881892b4d12e63e984b9228e06340c48533041512e63dd881f099a16fc07f935684bf08ac8c382f8806b2dbc14e8083010201fc02e805900b62adc25c8ed504be27b41138629173e107c05480ab107a2e6c3ea927910c622244548035152601bca8b8b7689732dbc14e8ab7097218a45cf841f015202ac5cd88c90d6e20a43ea927910c6222401a88ab152633d403788c516ee10dca8b44b98f622e6c14e84cf0116209431284b929f1133e4108825110e133a06fd673207a1d2c42687b32ae2037c2df94f90e065662314c8fd1735107e5cd88fd00b6017403f80810106016420f8ed501522e7c3ce8b8b17361f945bd883d1c962a4c67a8a27170e390c8b045b991fa2e7a269c1312801120e17c8593104510863ee94010795107e3ef8b9a866747a41b042a798d2327462d4275914e3df494241e18da63c52056c901015a078435f8275054e02b41998c810fda18a43da824b012d0cce47e8c890f0a0ccc62e82750c6e31dc0568b1b16c6325441e841f18d640d4abf904f08fe42b48338f4b1876130c5bc8219277a27eca2d8c10883f189413a43338c4609d215ac30906660d844d98a191ece162c0bb871b0d5d09d613a81e12abe02b213ac27518ee02b43f687f10fce320461d924d09a631ac55c8a270ec509d662681e1015a2fe49498da3163a493447e8ec083c302b413a87e703c21a3433c82b517f23eac70742b5883e0d5c13a80ad08021f9c47e8c9503c21a3461d869100aa2f0c31b8df10cf231dc1bf82b51902098441e8e4b04ca0a2454a8c111d3204341b583d507790ad620f827503c20a9c05687e711fa1a3461d86371be219e421088c90f6a13ec15a9094884320a400a957e883f09d40f080ad08021f9c346869100aa0b441678227012d0cfe3f6937e84eb078415380ad04ea3aa4640427583c223f464a868d187618dc19f8df083c3107c47e871d192a1a645e18681189a31dc13a8c8103c22fe44ec8a3315723ca20f0c0ad11fa1c7464a8bc318ba313463b883d11862ae45198de30c7e03443c081e109e655549c6904e83c33174626924d03c109d6056841f11fa325413a92b717f1107e20f868517b1107e47e8055015a10046268c950e3a2d243f6827517f20a9c9c894b500863e4a13ac275083e2f64608836b117e1c7462687ed172a2f0c07083d5179231acb1a925b045e28cc3da8ab91052120a20fc27506fe0fbc3348bd884eb22fc34686810d32313438e8c5d1786495443b8c27145e28cc5348d6b13ce2ae4635904f0d5a2014aaa8175086e50320d8cd471fbd06160b4816d0d2a36820a1c1b100de328c4f08daf19ea10f41b69307118e28ec57488290b7220f40c2863704ea1a8c36c841f1eba0e640138ccf122e24d44ab89ab0e56050c1ec8b5b192631f45ed8dcf195a30dc62c84db235a282220fc27519ea10f403781b115d2231c98385b919461b64014893513160db41bf8409144a104c14e94f484eb01bc8ef818599ea328c0378b130362312418e89a312da4b5c6498e55087a4c1c4f08daf06da015c13a839901b606145128421083d09d60148cf5260e10f472488c6830b33d496b930713c20db406d8a25030a075c13a442188ea11dc403842084eb44046e98275100d)))) (q (q (q (ReplayFast.packedGroup 6 0x76e01b8b430e3e00f432d8de3158e296447e8b5f0dba3c4c72b889d1b3500ee01b8b4316962d8c38f856316a618a459d87e5007600f434693b703b62c9c7e48b32807300e401e866300e21c7c291462991ee2d8c01b8b430c7a1c7c314463d8c5200f401b8b430072198c5208a130a7e421a291c52316c518e652d8770806f23f44808b4b006e2d3c31c86790d022cec5af9349167d18e62b18b5307b62d7c01b8b4f107a24045a59087141e33d47218623167d0f6e3f291d903b604ca01bc03707d618f43158b47006e0f442b18b5307b62cbc47b8b631dd627445308901080619345a591a916750f6e1fb8037806e18ac5a340378ac62d4c3ef8d7b167e354c33e8b4b0d920f6c5938faf007600dc31c8b330cd2283c50b8d4f1246508c31d8b2f09b235543db8b2b045e0f5c1574669a10e2d2a31cc56316a6354c33e8b4b1f5e421c2b18b5305361f7c6bd8b3f1aa619f45a586c90d460f6c5938a0f1a9e508c31f8b2f01a223dc6f586cb16bd158e5ad86390ac62d0c3de803b007a24045a5886d0f962a0456488db0e3253fc5a3463d91fa2d7a31cc8f716c518a64808b4a8ac7158c5a387bd007600e401e8b5b0c522d7c31c8665147a29044fc8a811b7a1f243e58b4f0f1a218c5ab80ed0c7a21b45b1463d91ea2d2c40f86cd281118e63948715015a23d45a5462996b6158c5a38657007200f447d88f116c6413c2d2d0eb251d158e5ad87bd1a4515663f085310fb21edc1138166899f0dd483644af802e196c6ef8a3d0da229c46a78daf1611097e144958082a741745f6414d85ee0bbc0c881890b2e01f20a5d141022612ba055c20523963362054ca270ab1029e8b88c5a814b32bc4e488da8107288c2c54081896a0b3c1688283270901fe3ed90cd104101be38a85a480bb289c618405b802e327451e8d4f19ea49749689231241e4d8202cc6e520bd009600b8025006e334200bc017170e2e6c0378d22802f02a43148b9f014a2e0c03f808100b6020c02c805d00de34345cd801716d6029c05586a30f3a2e2c26787110d9a1ddc5b98a5d14b63b945198cf516f64ef45bf88c72846376421b8e5f16dd02a65cd8669014a2e0c5cd806f16ce02a49268b870c722e8c3948b7f0c522e7c369807f0102016c041805900ba343400b8b6b014e02ac8428ee514ba2dec5198de30fe21a6402892510ac6196a054c629173e02945c1807f0102016c041805900ba01bc6868b9b002e2dac053814b01522e8c47a895117164ed45bd414ba64e02a65cd801716d610143148b9f014a2e0c03f808100b6020c02c805d00de34344808b8b07624d6c5c78ad516f502965cd814d173624043148b9f002e2dac5cd84011716235c5cd807f0102016c041805900ba01bc686801716d602a41d8886d171e3ebc7ec8b7b04be052c873406f8c7a235c00b8b6b17361f9c3148b9f0e3a2e0c0378b6f1a920fec0528b8b04be133c35f8a5908da351c9fd8e7511b62dcc5cb886308e62ddc3e9844b1f2e135406483a2814b2e6c00b8b6b00de2dbc3f38d490e3a1a5c34986892ba501be5cd89011736005c5b5806f16e61c745c1863d17161afc23692fe80df1c745c18629173e18f446b801716d62e6c05280a7080201bc4d7890124862d9c12f810d07aa054c52e406f8e3a2e0c3148b9f0c7a2e6c5bf872b170e29a45bb806f158a2564334472b8e3a2e0c3148b9f0c7a005c5b58b9b0fce029c05586d30e5224045c5908527a229744318de313a6327238ec01716d6200c5cd46bf814e02ac267900112c518f65d1863991ee2e6a2dcc18d00f9151610783e70d2a1fbc93a80511ff65a04092861b00fa070c0e295870416185c823935e899f1c5438f932689734b84124816689330f84145441f84ae00d2156d3230492025a00bc017173500d6230948e802f16e403f808100b6020c02c805d002e343414e803516de0ab45c1841f093223d43498ba302de0ec43be8b8e893301fc040805b0106016402e8d0d171612645c39327249a0ec41188b8e893302a405380ab0d9a1c545558777105220f452d8b8f0fd64b7c3a68b7e883f0ab45c1807f0102016c041805900ba005c68680a716f6107c5c5935b276a4c9a20fc07f0102016c041805900ba343405480ab11ea2e8c4368be31a462e1a156c90100fe020402d808300b2017400b8d0d01562e2c1568ba310da2d3454d8a6115b253fc5c342ad971602a405588d7264e1b34adb8a5f1e1a22b446b93271716107c79a899b00fe020402d808300b2017400b8d0d01520294055849914b6297c67a8f0d144e22bc5c7882909722dec31e854d09b21f0c15687b88973107c4cd8faf0fd60f4425c822f223912665c588d7264e1b34adb441f80fe020402d808300b2017400b8d0d015202ac20f403580fe020402d808300b2017400b8d0d015202ac01a841f952a22b4436814c806b01fc040805b0106016402e80171a1a00d479a8b7b2b6a266c20f8b73006a0dfc333431b81c237ca01ac8bf002e00d434686990d260c6c5bf924d16ce163c8dd8a5c806b00d45c787eb093208bc25c8a951336107c5b983eb15a112e605480ab154622ba24cc035171e1fac1bf807f0102016c041805900ba005c686829d015202ac24c899b152a22bc456882903a621b45d1808b0a89126688e83d1117900d603f808100b6020c02c805d002e) (ReplayFast.packedGroup 6 0x1f7c3118a4c9173397c45c8e7b29f6025a73dc90118be23dc1188e5f0cf229345be890118be23dc1188e5f0cf2293485086470d6d397e4808c5f11fa23dc1188c2d18d202b44c188bd07ee12b425981c113ea396e6329535214d39567dd87b30af23954701885e9cab1ecc2bc8575109e43fa724cf97012d38ee44e8b1a9c631fac34686231bad38864158f3a82bb027c04d815c9c3307147bb427992420e4413c4e0f813e22449d44a8f951e1ed2675cceb0a060262671c3d719c538365ba88230f9a49ca703c6ad1be727e451e4df187ae507474d90ee9bc30ed4a3644f1898616ac68384f09ac30fdc6b04ddf88e6028a6ecc0691405375e28090fc9b7b23dc0564db785ee025a6b3c3fd1a112a36662858a909722cc546884a8a531a342944cbf8a022b543f590fd0caa3bf465f4d4983ae1ab269bca831f890fe607a870311a60fe2698c01525950fe61fc94309a1303d46844d0d81ea0f8c684d3dd012d33de443882699bb027c04d902e99a3183c8c68e4c999f2ccc3564ccd8caa1c0cb0a8096998b286c4984cc3812e188c1478a46998303d41fc825707492df665680968ca33cfc2008ad500aa19449c88b7c997f05940294cad85064392328c25725260fec6aa865107492b8e5719494971312845c44ca9a75e025a652d5710f71328e07981c899131a3c32a44f18b5613c2640c78d10da51ec46d8ac7158a3a5454387c50bba407a63bc863104230ee0e98c3a98d712b496046e983661ba262ecb6511853136af18cfd2aed30ee4338c8a982f324471d8c7c93df0f2c1e4826513dd30563b989909077230c48f8839907620e443b4bf998e6316493587150116319a5ecc39112412f565ed8cc318192b7e1288d4092ab29841df46639bc62b1c65340e58c6e1a343488baf176e2b7c36680e5147a378c67a8a5d158e231c7af8b6a81cb0dac3668bc912d23cb4038875301ca2b145658cf514c23fa47af90c522150396089836b12c63a2c33183af124227044aa890d04363cac1cb844501c9198e52e8662979f052c6f2836b060e2f2434d8d350f221e1440c890d1f063a2c4904bc9a5862894489847b147a296c5628aed0cc5020e4fc8cf50b1e3bc446188c70d5a1aac4228843034a131c2ee806901052f0e1188072974b142c63c4ba384e201241eb8a3313363a5415782b11f8e0c245ad4b4f94962ae456386ad0d5640545a74b9f920e21da06ec0dd15c12e6e5e78bd117ae00645e544cf98aa318caea8bba895f09c446d8ac71d32378c74a87c71f8e1f2c458845315f630ac5d983d714fe48dc3e08479020a205201bc037099d09d601b84ae802f00dc00b8274856b00dc00b82b4972f005c6544989802e26225c7c01720d5211e01b8017108d1c9e01b80170e4d051601b81448b63005c2d84721806e005c3904203802e080a5c6c037002e39ea5c5c037002e458a4aec037002e25725c3c037002e359a4e2c037002e27125c1c037002e36da409c017006e204a5bfc017006e4e625bdc037002e375a5bbc037002e330234dc0370d35177e01b80170bbd19de00b867696e7005ca724b6f802e33125b5c037215d2d9e01b941496c700dc00b903296bf005c01b9156902b00dc00b881496b700dc00b8c1696af00dc00b9270873f00dc00b839e96a700dc00b9152969f005c7184439802e00dc21c4137802e04da5a6c0171a112d2e01b80171bc12d2601b801729750c7600b831c8cbb005c32e4b47806e41fa5a2c01719992d0e00b956c834f005c01b81a6967f00dc00b8cbe888f005c2234735802e00dc39a440b802e00dc2054b3b802e00dca234b33806e005c8464b2f806e480a43ec037002e21f20dac017006e06d20bcc037002e05e2595c017271d2c9e01b801720a92c7601b801720f106ae01b81aa963700dc5c64b09802e4482567c0171c0d2aae00b8e20954700dc00b8b4493f700dc89749ed806e44224e8c037002e46b24b7c017006e4242374c0170dd1255e01b8d30927b00dc8214935806e420a499c037002e3f8a48ac0371229003601b800c922300dc4884909806e2422486c0371219241e01b8906926300dc00b8ca4924300dc00b893c9233005c01b8f66922f00dc00b8918920b00dc00b8932811b00dc00b808c91d3005c48b48b3802e24d2034c01700d122a600b8930913b005c6674877802e386240cc0372101201e01b8904900b00dc00b8e0c8fb70f5c3e4cbd707622f523e1c86325191e76225951686fb00dc1be477d879633741e347778e5257623b9d57b18451d8e6498c23190a31f4606878519e51d1e41385f529bd1d163f494548e572ffc60a8aa5202905b6102812702d91c7607495d102d91c4607483a286870d0c88c46eb802e231c91884468d7f112c1d1466988c24964aed4663806e3a2c79986ea8c7b107421181a5232118a60688dea8a17005c01b86d3107a42b44618ab31a8e279c73a850a8ac71d0c3a3820a8a472b841d7877e83b7218c6574037806e2d6a042c3e719ed00f629891d30fc2223c9ff92f480771d14a6193b902ce04c49fb40398fd214c4327403792022d2c01d8d6b006e00e45a1403b920223dc5a5856316a618a459d8b6300762cbc1fb8b0103b62cfa01dcb4b007623f400b8b3f145e00dc5a18f7f16c61c7c52c8ab3010a2b3c01e8b5f0dba494478989d91b36231c3ba85af2579)) (q (ReplayFast.packedGroup 6 0x159420783f7262e27249238a9308da15f4758828f1622034457a816f05ce398cadc4af591ae478a2b2ca2103a61e1c1a344e9811602b481483b1200e0fdc57a87e52a520e84adc80d1045e15942748d5d22212bd61c3808b07ee0e849c68249044e05bc5234aef9f36231a573c9a512611a964168a8915721a92533c1bb0195299606d80e3173d28866388c5710a71c7c38a80ad0116073a04cc6250132416438182ef277e28842568a651bd502664268cb310a640fc07b8099095a497c9a192a687db182c5a2411f91e623f4649862311fa299c5738c3711fa316463e801907da047c6334ae791fa3212533c8fd190a23f461b88ff11fa31cc47e951118b11e9647988fd1925055e0798156818b118406288d48c270f9c7c643ed909a59cc3d9850309f60ed495485f722360c6438143cb91620dbc1b887a5001a52920cec7050e061bd49cd819d1b65055e1ff815686970fb4a9983ca863f0034501426190ca407c91390f5114e2e0c5bc41fd80a20fb40fe807d15ea13d413082812a662bba130c2cd063e0b3a0fec4fd0c2615e20e7c8f70361070643a8a6683630d2c0568261036207040d88beb015a07f463088fd18d20ec46318261080a30fc5e881cf0d1a2c041ed84ad0966313c4fa8c6514db5204a4541cf880a30fc6168097015a101461f88fd18d2396c30781b117d607f4630883d04c21d9c5e88aff0c46475c62788c109b6196443a8ac7158a2b2c79e8de319ea298432f8d8b24763fa43bc8aa3039e2e3a0d8c0ad03fa318447e8c690762318c2028c3f07ee2c046168e5b036236dc2258097243a10cca968e22836330b43078261015a07f463088fd18d20ec4631883d080a30fc3b38bd115fe028c3118c4f209e23046f68873124a29345da8b8b15462c2452c81b112312936766813a93a72a4c5488cf51a8e2c247ef8918924b47b47cd88488bcb21cc498458d924a367a202c8fd015a101460181fd18c218dc3b3826117a231a42c789d3189e413c2c6883d17d63c4c7b491b92296179434d8d948b1b31a431b87670b1e09840fe8c6102de16324e9c0ad18d218dc3b3858f03fa31841d88f47185a318c247c68107b510163b38637080a23f41f5848e92ab43b4463448f98d202b413081fd18c21b2c9a883b1117a30b43f28c62880b101461688fd03fa18dc3b3935088d328cc6f18954880b02b40fe8c61080a318c47e848e880b0fac2348637080a040c13088fb815a36e43c0c16f17f510165da80ad189e1d9c827863703fa318457f912d147a378c6a78cf514ba2b1c8308da511fa31a42c78e4313b224d459588c684c323f41308dad057109860fe8c6104c22ed44d78c63080a317c47a88fb091e02b2202c261176a26bc631840515ce07f463088f7015a5444853469380965512252c781012d0986853826117d612941a590bd11ee195c52644a5827a09845f590bd00aa0fec3f3943f012d09860fe813d06fe129463184f318061f9c3118c4f06961d9c630840111ee23f45738b01015a413c6348055107a0984460826510c6274c7e444a58c46313c690834b03fa3184a88840115cd0ae625282b90697240462f42b9869630fc3498c630fce0ae455e8a610ece100447b8ae71af629b2349c1fd0d263182573cc2d1ec63ee2349c3b11a4116367a38c2c86970d2c5da858d12a230b22c6c90111fa18dc0fe93508697129447b834b17d616346168da30d02313c3498c5f03fa318482788b9907a468c46145bba6d623722c6c1fd1e8e31821a5c34b094b23f4634434b9c2e28cc55c82b983fa3ca463041fd8f3223dc47e8901015a31a462f88b9187e163c0fe834b080235145f582b90a7e422c7d38bb5189e413c70b814511b6353c1ceca5b22890ae60fe834b1a8a0ae21a5c1fd11fa240445c858f18be31a447b8073185a1294307839d0b1a16ec1a58c6503a63fba2ddc8f7117201cc15cc2b90949163645c88f700e612941fb82b886970d2c8fc439d91ee22e403984a503fa23f463483eb090a1b2c6a982b908960e720fecae71a3607f4021c3f71f5e23f43f68257172a01549c882d1296a0d9c6aa8f930086331a0fec90118be23dc0568d2f0e4a1c8c45c8c3f15ce0fdc68d8faf185a183c05188fd0b1e31a457f8bd11b4237b45b1891912622ae455d8ab3157a286c5198f0d1a7e29843bd858d23da07e443b844103fa06845da8f891d7a300a2c6cf0d0c1e210c27084e50b7643442c64deda35e3b448f54d2f9172240462f8ae707ee346c7d78c2d014623f42c78c6911ee02b47508a5b14b233d46a388c7202a10dc6018e4f04ae1b2c6a990ab18c5346e47e89011172163c63488f7015a413c252816f0fd63edc12b843727921b0469781d2894b23dc480904f11fa22e42c78c3f18be31a46168a4d1d421f7c2524ae7814623f448088b90b1e30fc62f8c6911ee02b45f58ee11bda2ae45598a3d158a28cc5738c4f209e385c89689591d16364c2f391410cb92b9e72f8beb014622e461f890118be23f46348e7b130637ec3408c631a362b9a73dc8f7038202b26fdc8fd18d2240445c858f1dc22ae44e08c3f172a0a6c5da8dfb1805346e72f88fd18d2028c48088b90b1e2fac7708ab9138223dc0568ded158a0db421e8c3f18c603b443687b50a22236c1178b951e4a346a72fc8f7015a1fb40e048b99202317c47b82311172) (ReplayFast.packedGroup 6 0x240413188f7004a30847798901004a0f94131924d11ee024464a8c7513ca13cc315938d18b6389c14783c71a4a11b40928de70a1e1082012c09104c6312c7cc8c3911ee31fc64a8c0f049e0fc45ee867d0d2e1a1462d899f14d2028c26d8024933f093c33e869711ee098c0488c7f12ba30e233ec90104c6093c34e862b012231fc61c826318960fc45ee8bc11f32163c6728a35142639fc87b43f19872098c0488c7f11ee24044ae83f107fb1f9c6a543f1849e02441318c3918fe23dc64a8c87249a1e141f8867d18b6534c053962b1e410fc61318a54849f0fc41fe899f049e2f724aec95d18952886051837f23e5267e607899f18d2098c53480a311ee32540488c4b1f3230e463f862b18b6136c480802598b6325463a8e7f28b225646f68ac715963cf45198f351bc6298490d90610a9e1d4c0d68024933f23dc1318c391896024463f86a3120225762c78a3114410ff661c83fd12ba2f721fec263189623dc0488c7f190e1e141f88c95181e3e6414e827107fa2fdca2f83d321b10ff604883fd0fee22f21f8cc0f07e22f02136c87504da29fa1f8cc3907e2257620082632486240452a43f1987202441318c4b1f3223dc64a8bdd0092240463a8e7f0a9e28345098d4714be2884534862b0146256462d42638c4624041f8826317ba1f9c200893b992e2df2329cc0f0fce23dc64a80a32a8225644cf8ac70a1e3a6432942638c4a098a40bc8172139098e1f888f7192a316c49d8c3b10e621d44318263178231d40488c7f162e06c45268c0f07d62c0461c8e7f10820a9c2878e71012d21065208de31e1a29744ae88411ab1293662d88f703620a741318bc128b232541d5810d142228242368e489277098c5e088f7192a24ec607810d0c4a00fc0d8493b84c62f0463a88f7192a0fc458b83eb160230e473f8625036248245f184db15960d7c1ae8a6112b90fc61318bc1012231fc47b8c95162e321c85b87850c4a06c41f88bdd0c46316c9479115158e09bc1358e952b463874390803e8b6f18440348a2c87e323dc3128401192e188c5b0426387e226bc643895111ee2404311826287e324ec1f8889f11ee32542db87e5149a2fec4f7cf43272516de49d890118ea0fc40488c7f11ee325464390b70b6e527c31280f522764a045888f7b078627ba2dbcc8707e2024463f88f7192a4e4c934826518b644542db493b97ba024463f88f7192a303c49d8c8704e2240463a8dbb15022b243128ca692774edc6e3809111ee325460786251ea2323431180a718b6025c3f28c3917ba04f448091f318ea39fc61284db0cb22b1c5648acb1bc63c345308753235e06b41e6c9570ef10246556809111ee0f34643890104c50f364808aad18b6024461c8c7515ea2f741e68c0f0fbe23dc57281b1192a197451093b717822bb40868a41007e284c431893b28512bd61e68c0f0fbe23dc57281b1192a2ab462d80911872240463a865d14424edc3288bc117ee2bb41ea810d148a00fc797886318324cc232eca5d14b2378c6a38c9d2b4a48221e6c7df11ee2b940d88aad18b632541f589010cba058c6d3828910c63de41e6465d98ea23dc3ef88bd012230e45568c5b0362325426d8e7f07562f7457a813d0d22312c2c78a2114ba297c52c8a331bc63c346a3863f00e2179c8d780b70cb92bd604887df117a2ab4661869c95cb189492687df01222b945fb95bd27192b96048924d11ee29a405187df192a352c2884aad812230e4311890114aa2ab414d88f7192a2bd4534954101461f7c5ca8055286e312c02184011ff20a1c17c8ae5158e237461d801518ed2b965e08c0f17ee0f544e08e991d3a2b948264af5812230e4311890114aa1f7c5568b95178223dc63a8c4b080a288452e80431466508c5fb4a5598ea23dc64a8c87249a2952556c7df239a024461c8bdd120231d473f8bc100922ab47868a132852153c28784d92112232443193b2955b297c47b80911872188c480862b144331d42c792811d41156e7b78640812323dc048868114d5024647b8a210ab6303c62d8c9500e658dc5e0810d120231d40488a3d1bc6353c56389632a823514534858f2bcd288647b868d14d5156e47b855b0cc70fac85d8b0100e5156e47b8c9518b6198c0368bc107d6240456a90b718ea51649268c4b11b628845638acb237a29842ad4663a116303c62d88f7178204344808c7514d61a349268663012129ae480898317852886363858f0d1a32fa4e6ca7d152637047e385d71212469a3d5c08b110a1f543e9852f0a56537c2b2c34914d5089e113829489d31374532445f9922322c642878d10ca3bb20a9c4e908be23dc827856502a62cd41c3456589d223dc8278a6901460e1c0cc80ad1442050c56290ef139213cc47b80ad09d2413c53485110145117e6de819908bd13a631288f7209d117e2b29028833323dc827862511ee02b48278a690332054c1c38bfb09e6272447b904f070e1f9c0568a690146050c5628caf10c644da0ccc71311ee413c53480a3015a0fdc5569029107a13a421b845f279223142cc8ab31a7e1eac0cc86c5013a4e8c0ba86b51f1227223d5c8f7209e22fc55680ad205220f427493c90b3210dc1c3938d07ee29a405186c70f56514c4e69571104a218c92293ad1c12400c4e4456591ae413c7f383b1200e235c827801314421e1c0e9883d009a))) (q (q (ReplayFast.packedGroup 6 0x1fac0918bed11ee01ccb1b8bb719de0444602836b07aa29ac15c864d1bee054c73c8090822302c402d863711ee01ccb1b8110824723dc058805b0fd618dc0b7825707f634f47fa93c8822342ec15c40b1917e02c447b95e2816331b441e805b0c6e02c449c81110d322edc0918e5117d9048e636883d0c6e02c449c805b02221a046fb8699024630141f290d511862ae4519947301a22a9c58884a927f5048e5db8153263a3a02088c0b1039e31b4581811102a623dc28580ac82230f6c02d40b180b6123c04580ad0c6e29a4636883d00b631440a982751e3a30145638ac51bc633d4740938b0ea22eda02dc05b0246073a02dc62b18a218dc53480a3011602b402d8c6d107a30bc4968b030cae3d1c0a984db0dce1b9405888df1e3a25bc610843f17a608ec58f40b1907a2b1c5628f3d1466378c67a87a10c82093c18e405b816230bc31b88f7032e02b4628815300b63bfc0e78c6f002b29a400a8d3129f22322058c0b118a206bc47b80ad0c6e054c6388c2f1606074c416805b1cea073c5638ac5159229a45198de319ea3c34051938b25f654f432f8969063a2dc42078f6111521e545e9890d0222005a0d7c0b102a618dc63888bf125a2a845378a771a8e359431d858f011639d405640b1842218dc0cb8aa114de351c05888bf11ae016caf181cf1c0a29a468f80a2832f02c434284030c6e354c47b924d015a016c0e740b18c6e048c0e78a690146022c056924d01622fb45db8197180a18ac62881530d3a57649498bd28247016c10840b191ee0dfc5db8637015a016c15381cf14d2028cadd86e113962b140918c0501621442091c3d5283a11cc91b91eb171902c6401869d13c5016e3698c2f0c6e06bc1fb80b1157228cc4cd8f3500b62edc15390131aa61f7c92d863b14861a7406884d90536010c3db8c0526aa2f4c11783d70a1e0124a9482b30a9a10dc22588a11c12028a02dc1af01622ae4617821f00b61fb43ef8bd318de048c1aa421f8da6087c61741af8da630bc0d7821f9e8e31b20d7c1af00b61f7c637835906a9016e3698c2f16064734628815306aa136c63792eb24121dfc74588632112143c64e805b147a24c44fc8d48835f2fb43698c2f0c6e2edc1538cef1e8e18fc1558c6d147228cc414882d0fbe34ec55c88c918e21ed4ad594f9045e4a7c5008e3d1c52096a058c6d3118620f46368829118e10dc46b86a3185e18dc05883f717a606bc5db82b914861f7c6a988c90d3a1b2c26c93552a52143c068855a835f0fdc36988c3107a31b441488c7086e18dc0d7868506aa31bc3ef88c92b7a597438884f9290506be61788bd1aa606bc1aa8c6e835f18dc92681cf18de24e48748b03043e1cb41318a3515762b2492d92fb0c76230c46388dd108a06bc12284e9088e0dbc3c8897884c718dc92681cf127211a4131863e88d331bc3f68bd321d22a048a88f0d22de18dc92681cf1272087c3968b0308d22b1446e84e90c76098e519826289d31fb45e98b0309ba13945328bed02462ae446381af048a1baa234cd4f19ea27e497d863b118e3bc426e81af115221dc4868a192625087e3f68bd3039e2c0c31b88bf11b62b1c5628ac914663a5409180831e1a496c97d863b043e2fb48b784e886ab30bc00c8c50857308445db8c6f0c6e49340e786d311ae43a4153807314d61fac15c8df702a6307c3608bed086e3eda153cc2f0c6e493415381ce8573195c31b924d039e2e5447b8983015a0a9c6fc429b985e18dc2348bd306aa0a6c0569175249a0a9c15c44698c6e0a74234854b87d623dc6a989ad0d9511a631b924d18be30bc153821086ab23dc63942a78da63d1c6368c6f176e2c0c35188d721d200646288263146618fc67783f700862f4c5d18123180a1b2c45e426398de006462890e90da62c0c55c8ac725a2497477892310f2e2374422843718e211b41228d5b01450916220896e83631b4c0d886370d4622fc38c8245177630cc5eb860f1d42012452e8a5b1e6a020c2a642458e321b4c43690ab11b62ebc5e58ac7158a2b245198e9519ea27e4786863b0c7e4544918916f01aa2dda0d8cb03161656cc57940a78b0e160416d8b9e812328bc4de90a8804b00941318c4b012231fc47b8c95014e1a044808c7507b6321c9268ca7048a0a9c0d8858f158e05bc1aa8f3d25fa2a7a153c025014e1a046d18bf7054e303c1b588f7120231d4131809118fe321c9268ca70f0a264a153c025014e1a0454c40a79202098c0538a69249a23dc64a8c5b004a31d4a2c8275181e47645e08a11021a194a13aca6918421e02053c8f7192a316c13180251896024463f81b1014e09d43f8890118ea163c9ca8c8709e6303c1db82a71d02143c5e08e2d0d32108446d43b7947a378c6a78ac70c7618fc2718b5684eb23dc64a80a7004a098c625809102de2fdc1db8bc101c209d485b846884eb098c01288f702de2fdc62583b7178203845ee809118fe06c462d8c95014e0f6413a850f0fca38b413188f7192a029c04884699202152c46d4421958e11a456543b7876e23dc0488c950362316c63f8421222a321a210d1d900490ede2018263004a23dc0b781b1192a316c625809118fe099448094eb18ea4e4c9ca8c0f190e1f943ec87d50a1e218c6f383b7007d0fc60c8842e849f45dc59740259872098c47b8025012231fc480895c804b) (ReplayFast.packedGroup 6 0x231c21b8ced154d093e0c98637117e05bc0d7802107ca054c02d80ad049e237c46d846d10c6099c6c38eb108ba0a3c9c69533039e1d6c2ce85330bfe42243008b2115b1093e1f288df21aa1a742368d531d96361a0d7c0210326054c02d80ad0c6e1b740d7816f049e18dc92681530042016c45f86dd158e2b147178cf512a9093ea5688db08da21b46c38c3318aa040c39f8ea0835f00841f2833f0c6e49340e780ad0326054c02d86dd117e55dc02e8951245e46c402d88bf2aee18dc92681cf02a6008405686dd295a395c2368d87020644b41db8ce080bb1b7445f936300ba292474288cc8327008402d80ad117e18dc36e819307ca06bc92681cf0e3206c47d3804326c642ac52441b1a49a0f940b786cb1b4226843fb8d1123f106be010819300b602b431b84f31c0a123c0d7862b039e152c02e8e7328e106be02d824f0159064e010805b0dba18dc0c981af15722af45198a61036238142478ef3016302c405641b1835e2acc6a38ab91466064c010805b015a18dc92681cf0e32096c75a95f2835f064c01081b1035e096e934879a836300842478666835f016c05686dd117e18dc4638437004249340e78719035e01cc7ab922f2522508c517940d13ce3ae20d7c637249a073c02d81b10159064e01083ef1f4e199a058c1cf10ba1c64a1192d2804318dc01080b100b606bc202801514d2028c92687df015a1b7445f81d30326232471c8f4d23f62aec2398f0d17fa4344605419384b6054c31b80210162016c0d78405002a074c92687df14d2028c05686dd09b2064c026951b172a2ae45598a331a8e191465794391755064e02d80ad04b61c8c0a987130c6e008405881af080a00540e9924d0fbe22fc7058a6901463d84ade8e6f26aa14146fe85370b4e1b140c9820b06560a6c6578aeb17fa302ca9289d321a10a6e392872312321b745638ac5146633d469a88c3118e247c41d83131dbd096e31b80210162016c0d78405002a49343ef8a690146096c0564015802a493212dc6dd25d640820d7c05b0dba02b40d78ac519ea230c38c89f90d5616b446383130d5a06945658a6101621e6412d802b098601a45018ea109dd096e0d78ac71466494402d41af80b602b438c80b10dba06bc12d925b0c76034426c80ad11b6218c8f88dcb01da1ecc3dc88210fda2adc1fb86be84b7016c01080b1035e1b7412d88290c65096e05687191d16236c46f86dd137e40ec5598abd0bc2279c53086ad03ae24c41d9825b202a18fc131c0b90346060a12dc0ad0e323a845fe41af815a1c6436e8a2f1466279c55c88c3118e0c4c35681a510521aac2d6857b11be236c74581d710c620042f0881f1dbd02c602d80b1039e00840d780ad0e32017446d8e8b04b61b7446388c3062621cc5139231180e2fbc7f08fe91da9096e05687190dba2af45308ea115e6142c61841af815a1c6436e83f700ba237c23681af15662af44f38a610d5a3a840ba8bfd1962377a0d7ca27015a1b7445f88c711860c4c6188b07180e2c845b5405d8dba2b145658cf514c23a8402e411183a63b2462e40b18c5618dc08880b114d2028c010805b015a1b740a99015035d08461fe924c835f3d1c5fe4111816206bc02d40b18042016c36e8c3102222b2c53080b11d4104460568c070c6e29a40519015016318ac0a940a98b0e00da010c05b004202a40568637249a073c38c88bf0dba01cc0b783211eae0dac058813d0f920f4c08883b110da09c48dc8b070d82236c53f884510861114565847908f62e3c49e918a82232c2c5d240b1917e0c841b587190dba48bc5d380e11c2e0b7419882ab103a28bc6a78311088a351c52d80b08153123c08887e50042016c05686370dba054c12d816f17f629a40cb852f0a5602a446d865910c61f54a6f82f5052502a631b805b015a0444010816f17f629a40e781530fca1b7456280a919ea1a64513842118a5065e9a987d30fb208ac43188871cce4a34a8b4111804218dc03940218422371402d80ad0c6e065c53481cf0e3204441bf80210fe2100412d874512a222f424480a911b6196443187d30a5615840c88081085d096e02d86dd0c6e22fc2f442119b8a016c0568637032e29a40e78719022200843f888bf0dba0c8429d836b15b62f3c34d8fcf18f21a641db920714b60efa0cbc11100b602b431b80a30dc22b140cb8211049f1c64315840484231a0405683db1b95065e02d8111015a495c55c8a330c6e1b845628a5b147a0dfc3f886dd02a64054b05876d180104460108637015a016c4a8811114d2028c31581530dba08440cb8bab204e2ee41b9821fa40e2b12108cc0118a640540d7c83d2c41065e36e8fd51172301a088c95100421fc402d80ad0c6e073c38c84011d4e02a446f846d032e04445d48be927062fba0cbc0ad0e32028c8139015180e4e0c60041119962112c07d952881532b1c5628de319ea02a2010d6370fe214fc02d80ad0dba29ac200868102a6065c01092eb022235146e54021804202b20cbc53f0246008408841239a7a355427f93c882232ea45f48be10e9a5102010c7990dba00845d58c01028a1d341ce8e5680431e6436e802101c2038c5d981450e9a395c7f08e8b14b621cc4ab877480431b740108bb30d3618fa010c36b0dba452c1ea802115f6207452e8ac71e66110c058ce8b16cd016e31b805b0162)) (q (ReplayFast.packedGroup 6 0x1f843db839d1b024c8490c86490c46189c31280971b0a079c1ed8161109e451c3df80f3037e101c25e41618c923bf4280941f0fc21edc1ce8d8126423e143118625012e361444c9011155e323c07c861b02c227c21edc0d10fc214043db941f1b0208bc6c287ab1c1e404455780f91c0615e40b081ed0e9227c20f6cbd5192230346338c7319162fd47d9836b1a3a0e5a0f3c6491dfa1404a0f87e10f6e0e746c093211f0a361464f835303ce15e402980f3228e125444c41e783ce07b464d8ab71c061efc219950929e90efe3f08f4302810e762808b0e86b3092c3f1911283b71f5456281da86431f541418096862b3034159cdab062a0c84159955d18110c861ce832105660d6447b83e517fa0efc6008c11181200641ed43e580a638c2159c3bf120223dc18a8c1113923014190802117fe0acc603883d07ca2ff458083f7096612b45fd89f50c4a50f408843e580420f945ff42b380422ffc6088c0518020e743ef87d717fa54d46058739064230046028c1100422ffc1ce87d717fa54d460587df0566026c02690a101461adc14984890a064e847de42b386b20e741908053178e0acc48087e502662c046028c0107ee12cc25688fd11ee2f848188c0f182234a460389f514da302a159c63706422f1c1ce8bab15d62ff402483ef17c2307418a83fb180e20f411e83fd0c4630048fe8443088a0acc2738877012e084c20184df120d100e1b8810701a64572159c321178e08f441e8c0511ea47f42228443073a2eac0248aeb21e229bc53b8a7919d2351c50a8923157643dc15988c30b62228467843fd97fa0fbc18a8321178e0e745f083fb180e2eac5758767138a298431189c91d421b341ed43fb8c462ff41f78901180a183c1ce8bab0fbe0c541908bc7183a2f840248aeb1392428413286b709b213ec2a7902f141e285c50985d319ea248c52f8ae905620d7455143ef862a188c600890113923014307839d17560fdc1908bc700922bac1f787df29f623dc9a98c110a1e15345068a131e6a351c6c98a5f152a3a2c8f68aa287df24046028c07107a23dc60883e58c060f6e31281ce86430c541df83210fce00845ff8b7d00422ffc2008c96877f188c1ac432186422404602432186b230241ed84010642325c6008bfd062a1b349ad83bf039d0f6e3b38359073a10041908c97139230045fe90a508a50efe0458c10864310041ac8d7b0fda23dc47e8320873b0d64348839d116e23f447b83bf0fda490c19043bf877e2f8447b83db07ca28821edc39d07b61f7c60383bf17c247645fe8bc71202301460581d31c410f961ce835911fa303c1ed87df180e20f48ec8bfd1202301447b8c110c46272460088c110c6189404b8d01180615ec81d43db86b2240460288f718220e7445b88fd18120c8456a8bfd26b6188c60043bf873a22dc1ac80f50c4a359c6018c07077e371c09d8c090a520e946078321045e23d423f8c04877f0d6407a84a4873b4edc1accbff00420c521aac87904c10d4652e8ab9158e3ccc3b888c3118e24d42d98b2a869f33d44fc92f683270ecc1314001801200040c94331841e0f8c2258485062d0c4e1b58cca85bb02344dc42b98ed603cc66642a98b021b4435542a7921a2872010c90100410a6e5ef877e816f02dc1dd401d803a574214cc7290a150a5e14b8299069e0d447cb42759d2a1a92133c0fb216100363c2800c84b717542f0891a801b1b745138f47107a11fc55c8abb19ea419c7a582191d2a3c348a7837709c613ac00689090bae2734511893110ca1c6c2c5903a835f196c8a08ba100d9064e6ec84ee82bf2ae47998ae91d2100c60188ad681631b74b0c8ea080db196c6b19073210901763ac88e70ce9008647b802080b7351c4f388df11b63a2c35586ad03ae17845bd40218042016c31b86dd0326054c0d780b1249a073c12d805d00da2b140af8cf513f2231c4e186ac80db016c010819302a606bc058825b00ba02b436e91f111b603b4899806d118e495c21b80a3085a3ef41f58db905de03342688cda80db18dc9268ab9157a28cc5308ea110da30cc03695f280bb18dc92681cf015a0eac45f86dd1eae55dc02e81110a7e099c745827515722acc5198de31b26508c2f3928f073d09d636e88c724ae10dc051842d1f7a0fac6dc939305ea10bc14a89510a0d099e31b924d015a22fc36e8ac519ea0aa40a2425b815a064c0588637249a06bc0a9805b117e1b7423694ad158a2b2c67a8a6105523a8412d8f57028a55da12dc0ad032602c423694ad004212140af424f959629847508c2b028a2f920afc1af00b61b74051804d0fda4baa058c0b1015a00840d784f3090a2fea058c637015a00840c981af09e6057c3ef87e517f629a40e783eb1b72040c05881d3007e298a058c15f004222fc0c9863700b61b7405681af09e61f7c5fd83eb27261f3c3e6828f1b7229a43ad81cf0fca033426b8ebf1662207c4df85c915722af42ff8a3314c21174058415f804218dc0568193035e13cc1f583c7051e0a440af807323b209d447d81cf0206093c020852b0fa6218c01f8671107a314a127c96b260a218c5b2803f0ce1057e010863700b602b40c981af0dba054c27983eb078e0a3c45e869d009a028c9e7845d2a66057c29983170f861f4a0d7c021035e093c3f3825e849f008402d86dd049e2b1c5628a3319ea) (q (ReplayFast.packedGroup 6 0x3bc2072c05b01ca0aca0d5c62301db03b40ccc02107dd03b602d80ed11ee02b40998901032f30a46208083188e29a40b48f7507dd04e647e8901004a36d462041338fca473409940ed80b60acc09c80ed032e2f9c1b58c3d14d22f340418c4702d2357c621908b00e624045d888f118822bb40128f9d1f65065e47b816e81db30f40418c47185223f447b8025015a54d47d240839202065c47b80ad10da23f4012802101da04e402d819727862bdc5348169154a236c5638ac51d2a020c3e5419791fa009401080ed02723104534858f02d2016c62288f7015a2a940cc87df032e06ac43188871fba1b042018073105210dc7de88c902ce40620d5c7df1e2e3fc42b29357104d06660768a6911fa009401088f7015a2a946208169188617c40cc933f0cb220a49f18ac4833323dc07688fd004a00846228c4300b604e41e2809b0526059c61e819914d22f3415985eb17ce0f4c1b58363188205a42c78409015a3724221844503561f948ec87d510c606822f8c863107a3f721e2c16711fa009401080ed078a30a409c8c4114d205a42c7805b033217c417a8af9173a20a42bd90ac8be3082c14988870fba17cc75f9164878b03b453487e5260a0bd457c83c5173906ae61e8c4115ee30a45e4878b0f1217c423c847b0356296c67a8a268be3237c5048ac7158a045474c8de319ea3ab45a445eb91fa009401080ed027229a42258fa12a524d0c219842d0f3a03ec0dc819b1c4603a22d4c4cb121904ae2b2942d086103b647e890101da025ca4d86251f7a05d421b81690c4604ac012819911ee02b42f585a9253d17ae4148fb50cb116a6056819910c615ec359928b11b510ae4698fbf0e0506de2fe85f10f050396072803e825703b472440e58d1204340728ba881db025c2d486270856189471180790bee23f4201812b110e03b4787412b8c46122c31280ad0b52388c20181bd036e05a4313842b02ea34043a3857b0bd604ac82786b313f22b1432c45a9812e12a4858456f9fba578a26bc9012bc504ae344878280b7016c312812a83431c649048acb13621aac3568a61158e259401f916b0eea1dc40d090770b5225b443b43ef91fa0092095c3eb1b724e4c242805b012e0406115876f086a513c227801a814303cc661405b94d21b2c095863511ee23f401280210d520fac9c9805b014203b4061405b94d21b2c095863511fa0fac6dc805b2a66135426b9003090a0fbc47b86a915ba101ca008da12112207c5988f0f0b9204042ff91db0eb5016e47e802500420fac6dc8a69025623dc056856f02d20eac2048507281a10dc480858f00b63b9a095c8f711fa29a424292690dc20fbc09546cb91ee23f401286cb015a29a40b489010da21b861f5802500421a647d780c28da300846208c471eea30a2365ca6911fa24040128021015a15bc2c78bbc8d7f13543e780cd079d1aa647e8025004204e234cc7e51bb51a5e3b388f30d021c640b4923f23ae29a2342c0a318451a060568c928cfb161c2c08b9e8177481440840b7817602da1f1c3e321c2567c30e4671a17e2e24094875716590a9e15385888ccf2354329c42d05de1c0a326c371121919262458fca8c673fb43d945e988da44f22dcd1690c7916b61448ab50b2714d489e4561890a356a290c7c70f961e3c290455b920a294a2a6c33b16f5152e2218b8e8a8721bc59f453d8c1a1aa229dc4031ab514a622583a707460fcc12e412f87be42fc6b784bd026204ba274c2f72a550676383819c895706ec00d44a5919e589a247c1ef15a511a6302886f1149114e0258909125109e63e5879104f110865338434880f0fa422e4405a53e025a0a6c2f505de05341058593128a16e2201c48728890ff606881848403537410043fb87e6048a1f7cd6f08aa032c65841e587be14d425e812f03ca1ad21f2cda11d250f6e8f583bf92320c720fec68f02ae01440fe86270c463324309853c873b1e8c165c38b11890ae60898ace83db465413d41e794ce10b20e7c911130106fe3c8890c82d3073c633416589c61e7c01b899081cf0ffc073816882c30a0c125835909560b2a0add1e10f7e10ca079c501283e1f843db8d851dfa0e743128d81156e4c8443180f302b6333432a936d2702173c387888502c1056e0ad8efd0a02507c3f087b7073a360499088630fb22adc3118625045e1a343478165181a31645df88f3021a53f20b2c68d17aa1a1c3128903062a340c0b284371922412c5fa8afd2a2e308a0b2c6251922412c76e8bf482c320a4363936d250e06f48eb804d0866309c8dc8c2482b70efc1e880f30fc23bf4280941f0f6e0e746c08f85156e188c3128097045e36140ad805302c21a343438535079e04d4a27809b02ca213447985fa82cb32448258bf515fa308a0b0c501283e1f84666865526da39520adc0f31dfa1404a0f87e10f6e0e746c093211b0a227c3478ccd0caa4db49c08885120503ce77e8501283e1f843db839d1b024c847c28d8502c20594079815b228e2e2459c41658fc2361477e8501283e1edc1ce8d81264219247c28ab7012e014c07c91e10af2070c219854311fe4044442890129e905863248efd0a021f846c281610572215c02988ff2335058632480d11dfa1f8428087b7073a18941178d8502c2395402981651dd203cc8a381ec82c319240b088f514d50586280941f1dfa) (ReplayFast.packedGroup 6 0x3a548a881c6802b23f40128021120223dc056804d0a7e0b9c6208c3d26b631140918169002a54d46234109833236f41f7890111ae013429f82e71762310457b8073001e028c0848169116a180c52e8a5b107a21144218f3519ea310c48f88a91ec227fca088bcc82132404026853f05ce2ec46208af700e6003c051924d02122b1c5628ac915963cd467a8f0d14c22c243158153187a1a743bc929303f62f34024918f235e2462084d24d0c56240403983f7009a14fc00780a302a61a7480a88df2526354c16182b280e7240447e88f7015a0424039804d0a7e003c051802500422f9c0a18a5b116a54346f78d4a82770f145db4133853e0852084c62300e604ec4d787e711ee13cc47e8901015a0acc08480248247197456c410982a601cc00780a3202a2b1c5628e991bc6050c5f48ba91eda40e2039cd23033201cc08483ef17ce23dc00780a30286296c3b3804d0a7e22d2084cdbd11fa188c012807302d21b3438c804d001e028c084860f26b6470c5f4410982d201cc366804d001e028c5f88c550286296c9064073833201cc4808c411b7a19e400780a311ae23f4af1898323e501ce0b4800f014623f448088f7004a2fb46378c51015a050c562928e809b042402681991851013647b8109015a013409982b300e6003c05184731202422c20088fd1f5e00940108153187a2ec47ed8a090c6205a45f38123070d04ce3f580ad001e028c1f5866311fa3ebc9268073004a05a40108c3d188a4a3c562937f02862f9a026c10903a608c43f2804d04be05ba026c8fd004a00844808c41026630f4056800f01462f9c026814305122b149878dfe83a7042409982b3046223f401289010212008461e80ad001e028c0a98c4112b22b1c6f191d914e504ce0e98133046323f406141d391fa1a64061c0250042030a084c10903a6188c47b80ad001e08c4580840107ee2fea118c8f70d1a23f4535957683a704243118c2a838f1b344fc8cf5001e028c5b88d330d5a10448fb8b3282231c8c5b14109821204444808c2e8223003c0888b0111ee10041fb8d2882231a34088840107ee04ee00780a31202457a088cad111ee23f426b410982120fac0888c970d1a2b4458088fd11ee0094056862502d21f240128853001e028c366813b10da21cc5858c79107a289c9f18ab3158a279c4b181978d5a27440c0841713f6419a09dce571fba2b1c562883d108a210c74a89f9160e31e470e91510275044647e8109022223dc05684f30222065c0848657001e028c28893b117c9065e00780a311ee016c8f9411191ee00940888bcb18662bcc056886d1cae2b1c5628ac91d2a27e47868e1d22a214f48b785eb0277214c00780a30d9a333a088cc33004a04241f5800f0146044447b833f015a2f944368143158a395a088d3631b790426429800f01460acc08488f711fa02b4012847311be2b1467a814302222f9402d813b19824d8a088d3b711fa009447b8767001e47643f8908b293a3aac31284371a6605a2084c2b30222042447e805305661d9c32b819707a623dc012800f014602b4917810d0fb6205a0cbc00f01462c0447b83f70099042608482b28223100464b8109975e04342f5800f014601c46f18ac711ee256405640ed811605a2041cde306a1016e7668f9480270dcc0fd810908e205fc1de8e99128d003e149890111fa00940a9800f01da016c04188f7015a47c45638e9529e2240447e802511ee020c14980ed015a054c8f88ac519ea071c00980e58d9a17aa009c90111fa0094041829301da23dc056815323e22b1467a81c7159629840888ea11f8208c461a400f8d522404007837f0526004c34888fd11ee02b431280e480270fbc480829301da020c45f8401130623dc64b8c4c801f240447e88f7010615bc7d0800f04ae0d8c0098168801f0094041829301da054c47b80ad23e22b1467a81c707ee065c00788bc838f00840418a69188e0a3461f400f80b603b4149802502a6020c47b81d3015a47c45638e95038e065c1fb8ac91e1a378c159937500a612bc56a8b6506c6216c91788a502d2003c7c79038895f020c0e9829301da016c1598d23095d065e012802111ee0a4c0768083032e030caf195770d1a33f20cbc025004223dc05684cf0be618940cb45f381060a4c076802502a602b48f88acb14c200840e9805b056622d409d84ae899f1a3403944af973612bc26745f1845252122b7c02500420a4c07680831eae2f9c11894688ad72b9c17143d38d1a1fac6eb43638106074c0128b6501da15bc05642938c461aa40cc89010c4629a40b480ed0106016c1598c47188a2f34a538a7d19ea0fbc146cfb3188106ae7d98ed7294d03b61b183d3035620a414680ed0fbe016c07988c909f6188c54790a119ba0a4a146c1ab01062d941f741ab83561f7c07680f307a60d8c02d80970c46291c14686b70a06191c45e93a118d506ae47e80ed0c4a06ac480802502a60f4c04181d306c6016c0b488f7015a044446d8fdd20462d645638bed0f0e15aa2f5c62502d10f4e48088fd004a016c1b180ed1b8e020c159952d11ee0fdc05681d3282605a41e98fdd18e22edc2f591d511b517ae0128ac7158a378c98b83c51ac231b21e9c82916ca1f7c73643c582a63a0462843638fce03b42008d7b12750396041802502a6074c46d8ac519ea05a40728c57237e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13443a488e70dc2168c02f80cd0926402c21281350bde250c51f44d1ab420a3c477888f0f9a399c71c84d10082017a35fc82d03dd12864148199110a208437591030942479417986be8dd720a447c888501de1b86afb805f15ae45fa368c7e10a62259c0b346cb940e282c4848273122d0d3e369834e8d8b1ecc3dc87ef156d1b0e3ca87931a9e27e431f863b05521ab405c856e8d7b122c6ad46bba2ee131235bcb1924b91ad60f781532a721e344724141851e05022d9c8a70b6622b2357cdc31d2e4a3a014c029115d01b638a806c876f1ca41db406180c60182354c01f02cd02ce45880b2862f121418b4043a67e010a2fbd32b0bed1a8e03b90408d431a8c3b2469f8d461c2a00dc6a30035066e351819a8b471a8c38441698d46168a07fc0ff02d1166e2cd81688d3b1bcc0b446998dee05a2348c6fb02d11a3635e81688317062c0b4418f831e05a20cac19502d11a2636181688cf31aec0b446778dea05a22cac59502d119be37c81688cc71d040b4465d8e7a05a232cc6f102d1194637781688c8f1bb40b4459f8b3e05a22c8c59102d116862d081688b3316640b4462b8c5605a215ac767117e2194b0980ed03d500a601482b480db1b240364027804e211a31ac6d3233110e61b6843880c3018433b462590ca34da136c47904d902062598080862f0fa418b46138da64c4a090c7e902410ae608a82b88c1301ec6f04603804e29922fec0f31bad000e00187208bef4f1c96245f380522d7a15fc7ef057d00ae0158b52826f00a409b458f8d2a3f4a2b7c02b168d13ce2469172880f14d420341578d1e055a278c62316f9128e3f484a289af1fa430944cf80522622257c3df0d690bf634782fc895716fc863449b8d0e27c2247c7ef2d01117e343900882d71a2c0b544138d9233920b1c7e302c5053617b814c86230c44209443590a25972210c4f712bd105e362816888034e340b443f7aa72054c0f781391f86276c67f43ef8422439c0f343eba02a050c562400f801e2f521e9c00f17f10f160078c14877b003c22f4387801e1dca1b1c00f172d0d3600787628693003c834433f801e4192178c00f22710a16007828485cf003ca8c42c3801e52a2159c00f19050a7e00793e68527003c957428d801e586a12fc00f28f9091600794da8463003c8c2422b801e549a114c00f29e902be00780ae842b003c5ed4211801e31ca0fdc00f162507be0078c8a83d7003c48141e7801e30da0e9c00f18b1071e00786a08363003c6244199801e2fd20b7c00f177d057600787f882a7003c642413b801e1fca09cc00f18f9048e00787fa8213003c3fa4101849255a2065c1311ae5022e045816915ae032c17a9249086e208c0ba88c70af63d2435740cb95ae23ac4fe40c3a67e059a056c00f011605a45fc8c9120961aaa037c7e90f4d013624d808b009a026c06183cf28ba0d2421680ad08690136045849b009a048c0808d7d1b2e022c24d804d024604240378229019601e40dc95070272022c0b488f90145048e44b812303cd01369ec804c8147003c6488c8b18fa2f6c6398bf51f663284a45404d801e126c1e782650272022c02682951d0e08ac3b780a3086a10dc0f793d510c6322c6428c171f162ae2026c49b07923e1c44b8167012e033c268813b05f6013209dc00f09363e1c1e78139011601ec03b819b091e4f543e688f9279e1a7c029947d233652a209cc49b01860f3c09c876f1e3235a41a48fed0be21ee426880ce815b06ec05641398186126c25983c88187126c04580c3084210b2061c08b0936030c091834d27aa23e4337815c826b13443dc4123912e0bec03b80ca8187126c045810905e2030a084d44f0145030e16988f90116126c0808d7d00b6030c9ea88630212003c645904b190a3bc44168cf882134f6c0f58d968187022c24d81011afa07cc56b8072815b066c06740a3885a12ac21a407387d204d2037c08b093604041f38d7c80b7003c648404d896610b2021c821029a207a012c48b07564f5447c8d991cca45fa010c68f1bad0056a7b800f9b7a02b4159801511fa0094039800f0086016c06180211202028c23988df158e378c09d80ad056623f4010800f014611cc46f8acb14c200940378169009a1b3475040ad80e60054021805b22d901be3128014808700542f583ef008602b463c80c318aa2404637804d0d9a01ba056c043018631540398015120231bc026860f004218dc3cc8d67015a23f45dd8bd7004a0124366920d14ba296c79a89f927c643dc8c786ab105a13c2010c0150c4624040104043802a003c051804320a236f2061c623002902b63f68650808723dc056804d0cae240477f802182a60fba00ac8fd002a2404026802500423104621883d008630f40618681011605a42c7957c818700940108043187a24040a9804d0a7e0054621883d05ce310457b800f0146235c460887510e6030c1088bcd124a04244628b091d5a091448c8963158e2b2c6f18a6127f90426026800f01462acc55e8d4714c2237c0d6860912dd030e480804d0a7e009400a8021188620f46208e611d8622d2021c109004a00540108c43107a2404620800f11ee02b40618e050c563984693872a802b04244808073009a003c47e802500422bdc62088f7015a005463d80430fbe2f349268c45036205a4552886d0e5604e45638ac51086) (ReplayFast.packedGroup 6 0x3a540a88e1d0005056e77e8ab700f2056c11446478d8e07bc02d868103a61bd47e087290c8d1bd60f7805b07a63f02010c7ef01e6014401046c3845e10dc6e446999dfa17ac0f38547917648221e4d0cf1baa0f22266cf7102cd10960fd89f9084a1ab434284bf82ea10ca113c2270f711276328865900f9115e1448b04856f065421741bd8e52074a0d1cb5b02dd03361ea816e8097012c35f88ff00b502963c6851b0939020e35586ad0b0e13bc0d18dd88097012c34086bf11e6016a025c0cd027207bc41480a50362012c0cc81bd0d0a0adc04193af04a2136435f805b006a0c548778ac71c7e28cc7474083819a020c0f780a503621a640258199056e04e425f82111052115c26684d914b254fc23344578c76133451742b7842220a436386dd170a016a0dec04b033220a40668139014a020c0f786bf00b6115c9a086c7037a0adc0b38b3d15be1bea15bc2110e3206c40e98e5d099a2b1c5628a5912263a8436141bda6820844315866f0d22074c571807d1f5a0c5412c810d1a8205ba025c04b0d3202940d881ef11ae033409c8829056e1a1435f8c3b00b620c482c81bd0c56045a0dec6c706fe08540d8821103f61c640de87e103ce183c7508a5d14b6297c52c8a3313f23c346a38f7f0d5a1aac84988e303ae2dfa0dec7b50f662adc2e588d30d3e06f421944cd9a8e26443ff88da856f0474025c0cd02721a643f188290d7e1ecc26c805b014a06c40f784cd248e2b1c519804b0d0a2f1482c404b83de20a406680a50d321afc02d84cd248e2b1c4e08a3302721f8c3da822f0f6613643778f71105e20c4a0b81990362020c0fd843b115224ac15b8e1f013e07ec454892b158e3cd446b87e3053a08440b7804b07fe0a1c02881e70c1e151c287908e856f07bc46b9247158e270411781b102721f8c14e82110be20c5471e804b036208bc0f79247158e270446b81390fc617c418a8e3d02de3a6426c93f304ca0adc1e081030df21bd40f346f989ee094c073c20901cd1bd65638f351b5117c614493f2899b04e437787e30f6a1ecc7b8846d0aa2133404f85f10dea1a142398315051249e237ad059243e3b3a266c46d02721f8c3d986f5099a40646fe807520b20c5437bc4730d091bd646b81390fc6423a2a8c46d0fc6135c27b8253062a119423985510d091bae1e9909a8d3307bc04181530f1a08444898ac71f8a1a647e140a5814a1bd2310c2710c4115ae169921c833b0cdc2b540a59052029422888d5033a025a233cea103cd02960f78083019a20a434284670dd6054c61d882f0bd6084409c80f303ce183c31b81fb11aa118423183b50a061ecc3dc87e3042a36043118f7b03a6029418a800f007e136c5f181151bda2b1c2398a7f122e0a9479a8a031fd51bae2f582110e3207bc041909a88cf1a14066813903de020c3818467033220a437581530a221bbe3f18fe48dd7084433b871921351a764c98e748c97079c268c0f302a512fe0b383d289431a4437543e388ae0e8c1d080fb0bdd0bae1b58685009a0c5208bc37f07a6074c108868120b239d4363869c8107033409c808305d60f8c37a83870d0a0db40cc83e906f20dcc1bd81b1027a08440fd8461245a00d406882510e2212fc48486a912b6074c1e984010d9218fc5178d6b13ce197c35681d5022d0f8e04180cd027220a41f1831506d606646a0844b07ea2b7c7ad871100f21bd446a84d1094217ba1f1c2eb0362020c066821103de20a493483d30c961bd4076868124d2074c09c845111aa1b1c33783e31cea066434ec24f0a7e0512325c2eb0362084436486f5155223cc0ba868118761bb2175c82905d6192c46a86f48c97033409c80830c96114437a464b8d0a0e1c1b683e91a120662175c083019a04e4414864b0d3a1bbc9ba819905d60dac18a46ef8d0a0e1c9bd836d0331192e066813910521bbc342836d0c960662377c08326ea06641b583150dde2aa437a46ef81064dd40cc836b062a49a41e981d30d8e07bc0ba86ad13f22b1437a88f30ebe1a02041c0cd02721bbc18a836b0332020c37b84670de91bde377831506d606641c3882926821bd20d0c62303a5020e377831506d606641c3882903424d0406681390362084402d86dd02de020c0d8821100b61b741b58199089605bc37b8b3d074e074c1e985ef1d0205d470346f78362084402d86dd033207ec06880fb0c7e35e451986810e320d420d0c16f0dde0c540668139070e0dac0cc8d45042a0f5c2258373042207bc36386f711e61a0461d88310df206840e9962f16791bee0e295be8df31a4420095bf25d91bde363805b0b46020e076862b0d020dac10881fb03a60f4c0418e808ddf1bbc37ac6bf00b5192e3258ca88de717ac0d846998c560f4a175c4850d3a1a649d0873b00fa10b418c82eb2bde03fa377c0cd027220a4377868506da0664479868107be118410888d518761b1c2338e1903622b8cb18866f0de328bc38c8d7e8ddf08442288aa911aa05d436388f30d0230ec376845111aa19e455446ed8e32570c46d46eb8cde01f2370c19b003603a22f7c4331bd217c2268c09b0be2545a250c19b0cdd124e1ec816e819b1e64066442593f210942c386aa884b27e451286ad06f22cca066c1ef105604e2018c8f3092203340188d3926664ffc10540cd83321284ad0828f052220a40769457012e)) (q (ReplayFast.packedGroup 6 0x1b1c0c482b719464b440d84159833e072c0fd886d10ea21cc0a9893102b22b1467a814315d2230c342889d0dae0ada0acc1d302b211cc7d8868482b3237c3bf87130cb2062c0e481f7080205641ac446b83960dac414846d08061a140a1843d260e509c81b8ac522862ae492388dd1a5a47ac87189c103de218c482893102a6451c4b989a50e0e067c2bf81d307321ca487d416191fe21340fa827f08d611b4340831503320f540b7876b041230ec23288290422132446e8ac91e1a058472681e682c311b418a819907aa05bc1b5800f07a201443f79587041610a41e986b502c20482235c1f50d0221340f7831503320f540b7876b041230ec232882907a223fc25e821106ae258415d4429824e0a3215dd0ef11b61a5c342428d8d0633620fac8f300b609fc076831503320f540b78829001e23e410884c90d9a26fc55e8a61057607d43898ad706ca3a840f387ef1cee1ec429641f590520f44007827f062a06641ea816f051a23e410882bb00b603b44df8abb1e1a13240fa835706ce0d9425d820b024e07dc21485cd0a5a392c0f34429912615a4477886307dd07d6414800f04fe0c540cc83d502de0a3447c82110576016c0fa842904164a0c0a9929703de217c15a848f03cd10a61028f27024e0c9cb0881f683eb20a4007827f062a06641ea816f051a23e410882bb0992016c42785cd03de14b40f382b502a64a0c354820b040a3c9c093846b03ee07d42148e108a5b01443f78f408577016c07689bf157a298455c8de314661b3418a819907aa05bc1b58799001e074c90681e720ce008403681b084ff20a415d88f311f20c540cc805b07aa07ec07685d3042226fc55e8a6104fe1b340f3920d03a60b541adc62303610b5630786cd137e2af45308ab914662aec7508f7f24b618ec8a092fb0ef61c6c1c7838d09ba255c0ff8b8f12f60d6c48382d5129509fe18a819907aa05bc1b580ed013e02743cc800f00a21fbc13581b104fe223c9cf427f8d9201444df8abd14c22aec7868ab91bc628cc04f827f20ce0d5c03688af03a6180429686830aed0aee3cc8829062a003c1e8868105761d9c0cc836b07aa05bc2ff81e700a21fbc13581b10bda21343b581ef1876082430a81d307a639747d68145158e2b142b6810302261b6c51991070ad215bc71b461580a2027c01c852d0d06054c13f857706ae180445590cb152517fe15d87670bfe21340f545ff85760c540cc83d50ece1a041e881ef187607ac307816f10521dac10485ff150623721e6c1d30ea60f322ffc857105211cc2fb868506ae22ac34b95968bdb1d9c0f5458f80a21fbc30b86951ff6411c56042bb8d020c5400783d1033208441b583d502de083c15d876b228e016c0f7858f0e1a054c34c81b10bda1c4403e86150b8617fc2878eba8e2301ec1b385f729b11a660a991471876188c34c81d28b1f1a048a38c3b0ed6016c18a819907aa05bc1078829001e0f443f1858f00f6123c1b385f723f613c400787e303621b4c385458f801e1f8c8a381ef0ed6016c18a819907aa05bc107868100fa3a9430a85cd0b1e0b140d885ed0f0619fc387c7e303a60fb4385cd6d08011c2657488768c9f0dac73a8fc1158e2b143738de3220e33d42b6865f15d2044c5cf43ed8e520fb22f6c7130cba0fb63698fc0858b1f8c27842bb84220c540cc83d502de083c340809d1052003c1e8807900ee0fb41ab88ff10be016c32781d305764ae434586950362079c16081530fc6221c2f68359075e10043948ae1069e28f2160c1fb00322d0c32c865d0b3e1c2a15dc357058a0b0415d927902a621b490088a7087a2a443428d472b964a3c20045a58e52146c2d2464f801e084447f805b062a06641ea816f041e1a0433f87430c9e054c436870908da11cc53a86848e1323748fd8ac90d8e3c343c186011155193e3f185370c9d0fb647f83d1062a01e40cc83d502de083c34085f700ee067c1b581fb1052003c14e885f00b60fb43f792ab03ce054c43688dd158e2b145648e991d2a33d47868ae9114e22943058b4504ee1f2c1e0850f0a36040c0e9867f0e8619d21f6c3d1062a01e40cc83d502de083c34085f7033e07ec04f800f053a1c3c0e985ed04fe054c0f3886d0a3623745638ac515923a5467a8f0d0f962ba445388a504ee0fb22f6ccd703a60c540cc83d502de003c2f6868b0d2a06c414d87088bdb074c18a819907aa05bc107809d001e0f4495c80510bda2b143bf87088bdb221c18a819907aa05bc107800f19ea230c36385ed0f051c3e33f87430e1e221c383470f841e054c43688dd283647ea385c417031e1a122fbc46d08e612f49d086848bdb17b42fb4709995a1002383d42f0df70a0c0b346f9a742140c04b86f584961ee22a4c5490731191e2cc85fda53e100215fc7250e462364456830d23d20b7419942a588ca094a135c68f0c4617f20adc623003b4ce400e402f8d1e00ba0a8c59f103d039e02884f701ce0afa07cc37f01e63bf428081fb03de012c0a9816f03a60854340886507b203e40a888ff04220f4c640966f123a0cf4563826b04de0a944b28e951c3a000c5b941518d02012c02d86470caa17ac3438fdd042103e677e821501e6054c02581ef0a0203440a888ff012e03e4808815b0f710546432868103a605bc10883d3190259bc48e833d158e09ac13782a512ca) (ReplayFast.packedGroup 6 0x207c2cf85a10b32100c10593a107e1179643a85e48bff4bcc7f085e511b517b67f486e32305177e9798fe111b621cc4ab4151910e05422e4c05100721a54afa92b8814b083c34a80a489374ae40f981f1093601f404095ec8af307644988b8d030227ec48942cb8cde416213fc58f003904de3d087a90f160c3c09b406b80d6033618a80cd0331026e538809a82672b1c5628f3d013733d416587a880d704cc13f809b00d604e42ef81eb00d6079c0078315013604e413f86810266177c108860f027a20a414e85c90af2283c5498ac51c9a3f8443989190c46249c16195a88af304cc04d806b03ce066409c88290c4606c416185788bbf23fc1ad81e700b63d1c369862a8af329c46a784c9a4fa4442235c11502260d8a099c27f0d02003c14e8315013604e40cc806b03a611ac0f3836b03f620a42e485cd0af211ec3998f83022a2b1c5648f3d13823a646f18f0d078246542ef886d04f6263c4c684c9136622bc1b0813306161e8c1cc917713f5177e0078315013604e4035827f0d020a740cc846b1052132445245cd8c0a21cc76984808b9320a443a92f315923c3472684b08af309fc340800f053a0c5404d8139033201ac0e9846b06d620a448c89b3099215dc4bc891319d23c3456387a3115e08fc1994577827a24c40e981fb069227ec6598113033e255c47f852d83a608441e9953b0ef1132603581e70c1e12c647f821088d7079c1b581fb1052016c42d83b1084211ac6a38cbb1ad63e0c24092f31232248449889b3072212c41c58237047e231413d833315723e7c48989fb02260f0446c865e8963120448c89b31262016c0f381fb105212c458f87a9088611145388333113a2a4c30588ae896317ac16140d783f624641b180d710ed11ae5378ab31522362c46188c5071611143d4911109ce1ba444e88c11c9626d443a83608843016c1b581fb07aa1b5c36c842114de2acc6c588c510ee0e2c23587a302262cba235c89d007e21d4439893108f62822210cd471ad6148a1eac7290ffa016c46191b920ce42b4559886310ea21cc3c4857b1a8e2cc47c185a7151909fe035882901da09fc1cec8f311f20d6602d81e704220f4c689432b8d9a0c9e9f1863884ff026c03581e70272188c0d888f300b623e49a4821083eb23e4108415ba3562422035c06b02b6026c479885a82db1b2432f863f020639020adc06b11e60f44007809b00d623e410880ed0a7e0c540cc836b03f604e4414805b1e1e289c3668ab915662af45198de313ce29840b6815b0d1e1a0c0d881d3015a0f4c0d7961682db016c07682110d9a289c55e8a6103f208142589605242d056e0288ffb19b2056c95c849503e626447e5878502a501ae007809b07a201ac47f816d048901ae3408199013604e4414831500d607bc61d834900ff0dac512899112f23dac5498ac514de2a2c4538e75195e1e8c44a880f222e47a411b85de80d7003c18a809b02721a0403f819910520f44659806b10aa055c0d8827f042214fc1b581fb0e321b2416881530072074c0fa814b267a0edc4fc84c514490b463c2886d213109fe02881610c561a1410881fb03a60f4c4ac834d19e62b1c56487e91bc63c34986912d0ea60d5c08988af114e27ec3038875126107d651e8ac512c60ebc896407f842209143f4803903a60f4c02d83b10a7e06640fd882900fe07d45388cf51b1623147218ead1fd201a41c58a031f2107d651e8ac509023f844b192bf12420ebc20c91670cc901fe42d805b00a206641b5882907a2585c0d8868f03762a4c56288db12b2258c431868508da3e5c03f82d106ae0d9c45788610c0217342bc41bb94e233d41ce416d80720144107869524ea4ae4afa81f302da4a1caf6962682db1fa43c180810c3257b44304161831e42c420040a580a23fec66c8359299e14ac210401d8d060144146842902e6082c00e81c32b0d026e0fa816103d6058402d81f50d020c540cc83d502de09fc414800f07a2083c04d820b06ca0564562816d097a11b4052416d87a220a40cc816103ea016c18a83d502de083c13f809b0416003c1b28159158a1a040b6868508e602920b6c1f502c21a04414805b086e231455e8ab315724a1c1e88199062a0f540b7820f04fe026c105800f06ca0564562832b06d6113c9d091470b92170c0f792471cea0ebc23d87130f061a2c33f81b103a6364c489910707da1e5420b836302ea036c4a0415999ea050c4628685086e121c25e40a591ba218c436932b02a5026e18a819907aa05bc107816100b607d4340836b04fe20a4007829d039611ac04d8437118a2ae45598e991a8e02944279147274206ec3428473206e237c8f590e31a5a1c4c49081f70722040c8b483c0814b07d40b086811052016c04d8437118a2acc6a38327250e0c540cc83d502de083c1b5800f03de217c9238e750b920ebc389935f0f06079c345867f0362074c052870f02a5026e007831504fe06641ea816f03ea1a040b0805b08d6083c41483d12bda026c8a3807d03de3a942e48159158a33d411882b725a206c477e82c50d3105668778e750d0a1c4c15b87830ebe19fc0e9409b87a20c540cc83d502de083c007827f03ea1a040b0805b08d6026c414818b158a056433f856308524fac0b6415983a60564657920909770adc342418b862a06641ea816f041e33d40a188c30d0a))) (q (q (ReplayFast.packedGroup 6 0x4cc0588845001e1f8c0cc86850286296c07681e703f6033409e82110d9a13c40d881b797260b52099c05b03321a1421e81b701d902c6099800f0fc607d407681e7019a04f400784f103621b343078ab31a7e2ae44e08a3303321a140a18a5b087a07ec21d92fb01621dec19f8b8e8267003c3f1806b218503ae02d81990d0a050c53e806301da079c18a81fb00d6054c075804b108621144168133057a218c41082d30496554a15ec685028629f421e836b1f8e092caa98dd3146e0cdc1d68471134a465c498424b8d0a10f407689bb157e06de69981f482f73f1c0ac878f121905667e387c70f8a09dc40a413382fe05ec0c0889d11522e1c7e3890d0f1e14543e240eb83ce054c02d81990d0a050c549843d00c603b418a836b03f6033409e930708d22ae40759037284e04cc19c832d1f3d04ce0c0817f138210f4498892112a601943c882170d6e1522075c1990d0a016c9838ab31a7e2ae40a18a9303ce054c2348a7d087a018c076831506d607ec035800f053a0eb42378471050a246449089b301d6554c0c080650f220f12032c065121903ae169882110c63e7c1808360813736d40fa408980c60664342805b107a4c1c55c8a3303ce03b447c821106b2104c1ad406380b60c540cc836b03f601ac066800f0d0207ac3b3820f00c6218c61d886d10ea21cc0a98087027220f4044809b0cae030c3428473028610f4ab19427158a450c2bc8ab88137016c41e881f07a2074c8fa84210fba18e42cc82bd10421a142fb82d3206d022640f91ff0df61f52043c7e3103e1ecc27894f880c7018c36380cd03d6083c340805b03ce0c540cc836b03f601ac00783d10112021c2218ae9108a3e7c55c8ab31ee60c244e08de31a8e1804164839911b623746578713075e1a143c1868b0cfe06c448981d30da6036c65e85fd12121e540f74087819a083c340805b062a06641b581fb00d6003c14e83d101362b1c5628ac91d32050c7868685010e0b7445288ad0096210c1ab8b450bfa11e419786d3078206c4081868b0c4e1be49e984bd01d613a4201408780b60664340809b158a050c3428ac91e1a2a1c5638e990d8e0334107806b062a003c1e886010c0a182c099824b0da606c434586270f06021c02586f9252a27a42b186a1012e06dc99f40878e261a2c0fd88e912e622a40a189f9041e0dac14e88a706ae2d140ac808708f20cbc2b183c103a6040c08992c327a6060c07586b3042616a2125c1fb00d2288c02d831503320dac03580cd001e0a741e885fd03de012c8838e150b122d14196881082670a7422286d90266092a04dc6c7019a083c02d819903f601ac18a800f07a24bcc46d88dd195e1c4c34282ff013618041648783113a1a2c37381b081370bfc0fd813d053a0b7404d42ff8dca1b5c37942dd888a1b647b981338bfa012a04dcb451556227445689290d25022603180cd03d6083c3b3868100b6079c18a819906d607ec035800f053a04e4122883d01123dcc452838d0716110c2228a9515262a447868f3d013606ec6a3911115e2139c3c588db11ba1ba445486a7075e24dc486408980b620f4363876703ce07ec30086050c1602241258445087a227434282c9158e2b140998de303760b0c159854106921a2c2d88af90f0632742b181d285934bcc46d8b1b11b9092e4628f9f1566351c97988dd066611ec16e408980b620f42218ae9047e2acc58f8d470586236c3458ffe80c707ac340805b03ce0c540cc836b03f60334007829d059218143058089027220f446191fb15722aec23c847b1e7a2704786808d1232229c4dc836100c60bfc221830904060e6426c82c301a21a2c6a640898d021aa4305860500b60c540cc836b03f601ac066800f07a2092c46d8fc105e22b140f78443088a27e4044806923ee288c815424b8d021aa430586050c020c540cc805b25b61a14066820f03f601ac00783d10e261ca439781d30cfe1e0c125832926da06c404486750a7229f45408cf515922ba452b92f31c76237233ac3ad04ee47ec98f8931108a111444e45398e26182c1b587cb0a1e3d6433a8a2f1466040c6a38cbb15720f049798ae914ae2aaa044c7990111092e02d8315001e0f440f7804b1de247ec55c8abb075a3a547868285114e1f8c29c835704951aa630283150332016c96d8685019a1d9c035800f07a217f40f7804b1de23f048fd8ab9157611e423d8e951e1a1cd480281530fc638541ab824b08010b2618a819900b61a0406681eb00d6003c1e882728497092c14182c88113054c02d92db0d0a0dac0fd87fd0bfa1a6429c88db05e246e45638ac50886111442189f911d201a44b980888d33092c14195ca8113288c29c86ab0d5a244c265858b12ea022434bc007030514e6394816703a509ce96d8685041e07ec14e891b009620f409c85fd065209cc29c8ac5159233d478691a5118d14e697988db0e5e1cb434b42739236012c96d8685105a2114421836b03f611b420188dd263e174c5638ac51592111474c8e9513f23c3447488a900d222b44b98a23168a0cbc04383c12a560bdc29c881f110e054c13991f7121a162c05e86b08a7315ec4a280b50a710ca61b3844d05de0ca22fec20f0d32100c2fe844d2bd917f62fe85992742058403e46998b3e17f234bc91b108a210c0468931137222741b0844515de22b231ccaf9267e) (ReplayFast.packedGroup 6 0x1a140e281eb0fde36142478051041e1a5430d85fd00fa4a3c2c7801d03a507161b58ac7158a33d457492d72462231c454838d024327fc0e240b18112016c46b80630a7e0c540cc836b03f601ac066800f07a202c401c824502a61e6477e886d0362236c5638ac5146633d40a18ae925ae48c443b88a912da28644ff812104221b74178838d038b28cc48996010c85048634289f90ffa17f436991f70c6a18fa058c08900b6235c066800f00c6014418a83d10162083c34a9275257207c40f981210d8e1e0c30c81590272091441e87e9010257b403e8157031606c456286d3202a0584342415980c60334044805b033207ec0358315001e0f440528efd02a606c43698b430bfa1a12090c063019a02c434a800f00a20f4410792b9013a022402d819900d60c54090883d02721fbc0528153256221b43008272824302c40e9808900b6018c18a819906d601ac066800f07a2230c8dc8ab310c621b46a38153202a0294342813907aa18e2058c1d30112016c46b80cd001e018c18a819906d601ac10880b1004204e4122883d01ca230c1ea91b91566218c6a38639202a1a12058c21103a6022402d8199019a04f418a81b10dba1a6c31f8f7f071a3b144638d270bbd02260358089076a235405880cd001e018c02883d102421c0c1b3815906320bfc3f48e7682b3003c06680630242055c058813901120f440e2820502b21e141a493712a26054a0acc8ff0422048447986810cee1c6436380b1062a06641b5862303a64b0c489815919e611b452586851d7210aa0e2c7030d1e0ed402895ed19b207c431192b8824323cc34081b1016204e4044800f019a01ac03188ff00a20c540cc836b07a20714348807d06ce048401c82ff0c12091c0b34121801e0224348807d06ce235c05883b5019a01ac03188ff00a20f441e9815905da04841a682ff04d754ac16e412180a21fa414381512bba082c0908f26838b1b1c10887190d3e0b4410481c502a615a401c810303a60edc03840b181120ed400780cd00d6018c47f821100a214fc0cc813d062a0f443cc848f0fde09ac479807d03621a040cf820911aa1b1c34881c50e323fec2b486830206074c03881451bc6177c4ef408980f601e4031800f01121fa40584159862a06641b581ef06921a72044c08900f2003c066806b00c623fc1e8815906660f4a0acc089001e018c03581590fde23cc82c834c8667188c14684b711a90bfe84b95cc851b1a0c028855d0519056603d807900c602c6129808900f6003c066806b00c601441e8930d096a2352044c8f30d02003c035806311fe084418a819906d61b1c382866f0b8e172c38c808902a60b447d181388113084438c81b1019a003c028806b0fd200e4a9f857303a604e428783b70cb5018e03184b1016206c42f580890d02018c03580b10362056482c8685062a033416ac719202a2b2c5308ac513c22b1c6f1847303ce183c0cc836b03f604f431188d503a610dc0d687531e5a1de4862841d079a0b5c5c7415980c602c40d881e70c1e022434083150d8e19dc31181d31b36297452c8de31a8e148a058c0890d0202c403181e700d60c5400781cd02b21a44337807d05aa07bc61d850d0dde04e216ec2ef1402100c346935885ab0c540f381cd001e19bc1da869100fa01ac125c36705da10020e6c7190d923a8452e8a5b14b228cc4fc8d470c761aac73a88db0bfe139426e85e120a50566058806300d6003c0ac863701121a0405881e7001e07bc61d850d02721f8c38541598c6e1d9c82c81510c3e23541da84630b3217449b384ab286e1422058c0890d02018c0f3806b02a623fc10880b10d0a11440e681b120b2183c43688bf033207ec066813d062a003c14e86c702b2092c0dd8a5d158e3a8415fc2bf11b906ee436860f04960c3487382d514663cd474a924b22823f1c07181bb229a1384229854e8497183c4368a95153628cc74a924b14c245040718ea10ef61c9412542d58c1e21b47268cd1152a2a6c3928a331d2a492c530914101c61dec125c17b12fe07fa0acc86d03f61ff43c6804b215639343928a9515263a549318158839b079c0a9806b023e23540f7804b0c4a19da058c1e70c1e054c43688bf062a06641b581fb001e0a7423990e31f022b1c5628ac9009628cc74a89e11e1a1ff408f8fc721ce0c3405881b1084610740d2838d03761b6c8a6864483772d14655884a81633e04456830d00960cb41b087fd175a0b92044c8f300c7018c02d806b0112122c0588139107a06ec47c808b81da016c0f3821106b21b346da886311de1c4c04541bb80b602c409c883d00c6022424580ed03ce06640fd800f053a07bc1a495b103762a4c47c82110c1e1b345138db51c963d2c559886310d621a41b084e713ce23bc4d98b450e2624642f681cd0d5902c6031808900b6079c03580cd001e02c40a9824b03de0af615a81f4849723e4075832902a6122c076805b03ce08443668f0503a62b5c47793ef2c0a187c10281272a12062403e824b057a165c37a8190857b03b42e886230b45092e2df84f9253e06420dbc2110d9a3c12075c2f5111a2082058c0630112122c035800f25061f8c058804b110a03bc7e58ad723fd02c603180ed00b623e410886cd001e1f8c0f3819903f6033409e89bf09e22af40d88a61036d022603188f900b6018c044813901d6)) (q (ReplayFast.packedGroup 6 0xdcc23985b88a471fa4470451792424654929426b84d6145622881612bb509ae348866f196601f4177826a8443501438c82208a2327ec3d0450988c24fd2110cd1f183502961ff80a48407080c320405780ae08845cc42038406036c59744fd87561ca42f3877f1d1611b45bd913d0a2113c60898ae089d32ac474044e780e2074a041c6c90c7e1d9c0fd81d307a6483425d80828233242408c44e58e3653743ba411992b624c408c831289c3012c93381ee837f47dc0df8a2489a71f4c3ea85370aca547a141c7170505131e44280ef282e20842b28b81264253e428b91f4897f15ec99744bb8db6243a131cd4f04c5088e1288400817f08440fd81d307a61bac5a8966f1bca02fc5638ac51466378c54390610cb6489c406851d04460a9a1d2c0e9074912ce3c388370965098e4fc863f04c61ab20a0c141080112ce11d87a28957138c015890d16661b5439386ac89371f846ed4471a42616da215c61909fe10aa234c72d0bba1aaa0efc1df0a9910ee13d843b1112158a229c5310fb910ee13d84d3298509ee29888328443088413d44138826074a20ec5b3083910ae2cc85d08853063c03e44218cc6082a0c6c7fd196633542178175031a4fc4359441d8b6e22b21a9c2f707e101d63f193c700ea0d4c2f843658ed623441b24413a5e205ba19fce75248e219c2ec81df067d0bfe3118885104203bc17f91f50fc62e047a18564879f513c1e743e1a67e025a1e2c36f0c9902be1e981d30f7a02bc65b8b80875f24544a643ad8ab61cda1ccc83f1c890e4646f846d0ccd0e36363870311a61ab417784be871700242638b2686cb063c217434b83ce04e40f7821107a63c4219fc19d19fd0ce60b488268667396467b428187c20a0218cc75f0bd50b5607a82d485ff03bc44291fe85ab13f464442818c46025c15682810ef9070e1d5800f08c2070c46a42cf851e1df2143cefb0dde140c381949685071c6c49840a78ffa012c0fd880d014e203a13bc3150d0a0e1c67d41f991fe08440fc871904ed07e610881530ffa54e40fc81b1009607ec46d8ac513f22a1c91382d304ee1b2440286ad0d0a05d4228843284ef03b4108868102a61ff4025878d03f6169c13b8ac7158a378c543901f0c56100451281d307a6084c7d68de50cb602fc28e82a684ef03b4108868102a659bc06441f98bd6054c47f821110ca1c143fe804b0f1a23cc3408089158a2a1c91382d30c4a079c27e868f03f2195407a819883f341ec512868506d6488c2428314811308447e28680805f17ac123870500f207e40f795db196623cc31184a9096612dc228868103a608a4342827701120c5440b802f05a909de14e87bd00f602bc99d91a10695091e2308eaa83f31ff447f819903f2079c31180f303a60f4c09c834911e608c63fe8681187639746958ac70d0a3cf44898f0106d60854586831483f3188c47f83d303f207cc09c41f98e0a23cc42b85031df6416411441f39e221e920f8c6c70cee1c64a9041db88960e9c1d183f3268610ca039c485051e0f1c03983ce819b05bc18a80cd2bfe06620e2c5991049070e1e89225227608541eb816e82db1b4c8334159808632c2061c15115f2100c15b820a8163218c61d886d0c72054a035c479110609dc2dd40638286482a007c31503320dac0fd806b019a003c1e8806300a2022402d80b10d0203b40ac81b10da623e4108816d0cae00e40a9800d02721fbc0c581c32cf2419c342804b2c0a030a0e1c1530f1a07bcb0288210186425c16682cf06ca2db20c5c205085105b604483d1001e033403180b10d02056447c821101da016c0d886d3033207ec09e81d307a6057c92d838d118e3b1467a81f9147a05b20afca2f1a9e28cc6b58a5b02bd0566058868100c6003c77e88f901621a04076808900b6084418a819906d601ac09c883d144e2acc4f3862301da016c10886cd20ce02b41a487850af603bc0a940b18112018c18a819906d6033400783d111ae02c461d8159048a0d2401c81d3031606c40e182111326395a0e1c68f02ae00e43f48051041e126c93a418b819a003c031808911ae0564122803903a61fa40588349009607bc02d8051062a06641b583d107da585c48982111572083c34a85c904624ae404082b682b302c461d804b03de022402d80cd001e018c028831503320dac1e8848f0fde3bf40d881c31f8239d436e8ac5042233d410786950c36056411892b900fa4e84244818a83871fbc2478051033207ec0e281d307a60fb410786950c3602947fd92b900fa054cafa81c3168612ea0e2c19906d600e40a9965704220566107801d8c2a0072058c08900b6003c031806b038a02c43f78d8503621b740ac8210819318ac0e940b1838a1b1c05887130112016c46b80cd001e018c028806b062a0f4409c8245107a1fa401c81d307a61ca410786950b921e0c7fd92b901021864af682b72b16032403e86850506062c0ed41c58162022402d88d700c606640fd80cd062a003c14e83d1038a04e4122883d0072230c0e983d315661ca43988733041e1a5493a8d471ff6040c97980d1126224841c886f30766230c55c8e99138228cc559836b20ce190c4fd95590f3e24fc8e88399034a061a0e2c0b10112018c03580cd062a003c1e887ef1b0a06c40e28039014a0f4a0e2c79900b6235c29f819903f60f440a9886d25b6) (q (ReplayFast.packedGroup 6 0x44b4740865b022605bc08d8199001e0dac0dd826b0d0a25642398cf3158e2b143c5878913f63a644f0890d131e2e644b88057066a18f20ddc1fb0d9206ec4898cf314962b1c3428451246906ee5d089fb0d564a2c2ff419f803a06c41e9821103a628f46f18ac712b21a14131826a818b007447f83d3042204e40f380c503e607ba062c31511fe08444798681018a04f40cf802f07f20ed400785eb027a067c1fc819906d608440f3860f003a0f4c0e984db03e206ec5128a3d14b606b41e641bb803a074c10881e70c1e04f40cf83f903320dac0f884db02721e2c3c481bb0d0a11ac504852d08da07442bb866683e311e443a8be3065e29fa0ddc959102e2b1c564846b1d323c3443a9214833f08440f3860f003a0f4c09c81d303f60a740d882c303760734089826b0d0a25646798ac7165e3cd449395a8818b23fc479868103ce0c54108801d03a605bc08681bb033e031404c86f703e1067e18a81e70d0200740e9816f021a06ec1e982110272066400785eb0c6201c45048685147a11b42288653033d06ee108801d03a606c40e6912d04d6378c9be8684826b04e41618f6a803b355c00e407f950e445a03ac62b10da1c64364966111b5007647f88f300fe011c0cc801d037606c445181ef00ea054c3c6821102de04d4342836d05b906ee03f804700ea054c34081ef0096084477e81e70c4a17aa00ec07f0d02011c61d81ef009608440cc800f062a0dac15982bf0376079c3f782e907fe07e4247807d04120072174c21102a61e340d8831506d605bc16ecbf30c5506ee61d81ef009606ea15fc31506d61a0461d87e3057e57c44d482650da229fc3db87b510b2154215fd43702cd0ace18a807f0d02011c61d81ef0096084477e81e7037739345488d47057501fe09c8681008e30ec0f782110c4606c428681e7053a066403f897d1146054c0b781350d0a0db415f413587ce11442428aa914f64cec9118f652bda0bea03fc1390d02011c61d81ef0692012c0cc807f0629011e09a804707c608a2023c047026a085432b8681042206640fd800f062a0dac31181b104520b1c38c81cd0d92079c0b4815310da09c446d8d7114fe2b1c562878f08f63a6474a89f926621f2c35685e308d202f43654047826a084402381bb056606c2065c167019609ea159c681033208a422892690ad215340b78a2f284506ee02381350aba08a2023c199026a085409c8681062a0dac023815304e21e1489f8dba808f1a0409a82290c4606c42288315001e066410a8139047a08442db8719039a1b2406681e70d06011c443853a808f14c422982650aca209c2bd85bd1a861aac2b88a4b008e266c15741358d0208440cc8623037616b40a9886d0566228c0d8868102de04d4378942285671a040dd85ad02a6188c0d88211033204e4159862a857f1e1443682d1122611f43b48a95158e0afa159c78510da1c643648d2b0dda1a140ba8aa88377188c0d8829d0ffa1a041088199001e0c54159815310da118c3cc884d08ca0b1c34290e3158e2b2451989c11e1a4414174813d05ba06ec0f342dd85ba123c25041bb90da07ec45f860f0376393418686db10950ba60d882e902dd119638c81cd11b6079c56387ef14661ecc7b8942309ee05bcae880e688c71a040a9836b042204e43c2846304d61a144c990e288c71c6416842b3801e188c0cc84cd062a0dac0d88681042207ec09c803903ce0acc0e6826b0d0a11244e58a0f158a1632224ca711a9e28948308f7f0405067e34082110e320dac0fd8daf13f228940cf86850c62293c0828b2f13f62dbc232419f86d61a0410881fb117e102422890592bb620a40cf846513d627ec2318b5d00ce1122232c5ff158e2b2474c8f0d246e1794726446393f62274069823f072d05ce1fa820901e205ca0f2c3df0b1e0792217c4510ed6233c104818f03910b761ff88d508ca12dc14642cb87ea3d6c42b82ca8497213416e84a111a6092a16ec84d058e446c1da846309521664ac642c7909a1454250866f05b90a9633b828722360ed428185990ec105a642687e120c654fcb39888709fe13dc55b816910490956230884d22364d9c70c85c10d3d0716554818f0ed619e482c41358ad20f9c09a87ef2ce6095425082a4826b213402a81c52236128433795fb04aa04d428241c5876a118c25a81c50b322dd4ab882c687c711442b043c98a6a0f22174c0e11fae38f421b82e886cb11841f184ad085e0d9407d90591f9a12822dcc4a104b24e2216ec2dd0b3e1a8a174d11b045e1b1c17491c08b6f1454348855a8b673bf416242a5854a446a143c84d1b9e0a1c08f44cd909a1f8c26641fd8fd207f21a2c34527bd16a6147840084bb1c0caed40e9a68603a412e807b104a1a7c2d0458f8b1e117629a845c8b47118407b86772bb507961ef858f0a6a079486793de8b1f4d0ca9583331ae9032e06595128ae71214911456b8512237c46d846d10c6115c3ee81030a1e197c7848c2a8ad311442428fbd08011576242845113e90fe608f83f90189156e659905902a219bc16e807c8a9f11440b042638d923f842ff83b304c515363648a508a93491c433846d0ad633fa19fc233067d14a62288fbd0a5110ce22885150d2219bc03e82ef277e10cc256959a8a5332c49df80fb0a51150633b85148a7308f487893ed1f210dce8718b99213a) (ReplayFast.packedGroup 6 0x9b403f80b110521e243c583d303a608440fd80910a7e02aa058c54108a223541c886c70e062b1425f8a0081571e243c580ab0bfe273c4fd84f1147a378c5388a5d0a7102ae5638acb1e7a378c53084f1063e14e2048c1d307a608440fd81e70c1e136c2358ae1141214b46f1884108f6255c52e81ac80ff11441b58f69122620a4563839080d7066400e8215027208f434080450422012c0f783491cd639740d0404591e601143cc81b1033200bc18a836b042207ec00e868100fe011c0e983d300d61b240e6881903ce4a3c0b4815280ff07bc0258681008a0664017831506d60844007807f03a61baca35815303ce1f84048407f805e0c541088199036201143cc868103de18ac1b586c90e32073473a8ac7158a28cc88389f90ada450431d82a90add0116479813903620664108801d042a00bc18a81fb0d0201fc02381d307a608a4055854f1966156c058815304e24da46dd804508f211ec53e851f169a24c2055c36b0d9207341db814b0376196a03fc199005e0c5400e81ef042a354409c40758f1a454433e880c806b1e2c3d1402f842201d4479868100fe07bc01a87191cea2b1c519802f245a03448a480898422416c0d8403580ea00bc111803480ff01d44798681005e00d412c8251245a03441ef84610422446c8a486c7094206c412a854d25b901d6479802f0422007434080751876012c0f7807f03a618ac38c8e75158a2b245438f0d21a208a40f3849b0ae6405c0a9407f8d0201d40f7804b187600bc108801d28d639740f38ac513f22a1c1148aa9038a05d42b98dd105a61b2491384d1036101d6017801d00d608a4340802f109a08442288aa911aa010c0ba86c710c61bb2035c01d058e08a2017c8f3027200741088681005e118401a822f00d630ec02581ef069239ac72e88dd03a611b409783452b4101ae340802f003a00d411783df245a118409c821103ca054c436806b03a6188c03a81b080d71e1406884610422007410a871f11b62b1c79e8a331bc63a54aba91511c3a568c0358eab0b4605bc0018ae080d707a40d8402f8d0204e400e8215033208a42b982d3005e074c0238c3b03de3c04ae08cfe805f066434081390422007410a802f1cfa07ba017c139003a08a42b48681155205d42288199042200bc0a9855d03621b242a683b71ba229644fc8b9300c32b1427e402f8ad24e542ae81b0803b1e94017801d00c201ac0f78c3b00fe0c54044815325461f8c0cc800f11fe02461b581d30362235c3cc81fb04220f4c72e8fad158e2b146a38819022a044c086910713c215b404886c90db61b7c0b780d108721a1421781168113007447f878d062a0f4c13b909b1a8a0dac0cc407f80d607bc017801d03a601fc0a9816308ae23fc0818fad042101fe017841f033201ac61d81ef009601840d88799003a074c3c6807f11fe1ca43c688d70422022465a86c9028901fe017841f033201ac61d801d11fe0f4c0e28d2b0d0901ae03081b1005e1e6400e81d3117e23fc426821107a601ac0a987e321763bec7b88315033e44b4740810302de039c0f38293039a09aa035c02f11fe00741e98211109a01840e9806b062a067c8968e811c26040c0b781e70fde3dc407387b280d700bc47f801d00c20f4c10881b10f32074c20f819904961b24947801902890186017801d03a60a1c0f78efd03ce0184162815280c340149ae84b0805f1e9403581ef0096018431b8139005e054c00e81d300fe23fc39481ef0096054c46b813903f608440449511123a0fdc7158c81067a2b14564821d066a0c044fc8a871e1a098203fc63703a623fc10883d32a2239747158c81158a502c03f406b80c217ac00e806111fe084409c802f015614fc0a9886d00d61e140e9928f222a1abc5638ac51592099428f851d1e7a27e478690f5144a007447f83d307ce02fc0cc84612c0e40fc12e40bf8c6e07ec1b683cb078a1a141178a1d08a21214ae5838d031a2352030c02f02a621b409c8785003a074c0d88061009602fc0f74061803a074c0d8802f02a621b409c878503f602ac47f821107a64e54790826b0a3a1a1469588db05a206645638ac915960dec1bc811b1e7a28cc74a8f0d14c224340b79061263601846d288a880d71e940178153018a07bc432804b062a04e400e81d303f60a7447f821107a63974035833d07ee2b1c1808e9506c238744db8037213502fe47f8211272a02fa062c7a5003a04e401780ab062a054c43680c511fe0f4c08f811b03320dac168411f803a23fc1e9831503a605bc086803f0a82142434286310331031646b802f02a604e400e81d3036223fc10883d3272a09ac1a640ab82a6074c0f3811f036223fc10883d31de900be01788f30d0200740e980ab227a17ac2368d7702062822055c8ff003a00bc1f38b2511e61a04586868507a6084409c81fb03620b0c0558d4f0c820344916819906da1122055ca0f147a2b142b5402f827223fc062802f03de0d2418a801d07a6074c3d2821111ae3eb4118810d0332046c0b7402f818a1fa418a88ff042223cc34081d10386046c028802f0d1e055c040919b196601f427a836705da02ac3a241c3842200740e9816f021a07c433b85410386205c34241f1803a074c01f8a0910c611b42398e490d09074647f88f30d02031429f8315003a0f4c10887bd0272074c0fd81b1033e))))) (q (q (q (ReplayFast.packedGroup 6 0x279c55d8a8b1e1a3cf40fd8637229e36747a98237005207bc15a83548053016c10880ed144e2ae479e8d9d046e3a5455d8f0d107a175c75b8f53229e1e1455989e70d9a07ec31b87fd0052188c0e980ad1ba22de4261891301820c7a014c60f0732137c014418d9b163ab47f4889c82d3016c21e83eb228617a418a4163936a058c4538d1706c1058e43a85e503da11ec1dc415790fa3ff448c414ba7b213cc6ea412ba81a04ac3ee8ab5281e4fe420183f0803b00741ea4149803a0d62045c01d011504ce00e8132815b0074056404d803a0132097c01d1e1d04b600e83bc823f007417840e9803a097a071c01d0489037e00e8b3080b7007402d40cb9f862474562906f2b2502c6311802a81470b2445640358e523a02017c12d03ed00ae00e81390056091400e805b036203b436981530f0a20f40cc8f4b11862ae479e8a331b3a069c00e805b01da496c0d8402b803a04e402d883d036206640fd87bd01c6084436e93491186079c55c8ab31e7a28cc6f189e700560f44007802f01da4ca410a80a3047a43c406587a307a6074c8a084c4805f02c4015c01d01c608440d8813900b620f436e88c3157228cc0cc802f01da508c01a801d00b60c541b58045107a084436e88c3157a298455c8de32692079c0fd80e70056085401c83d31d22074a01ac01d00b604e40cc883d01c606c410886dd11862ae4073934903ce037c01584d7042900ae4e08f3d047a00d401540e381c623e4058c01d0d02003c09c805b107a06c40cc80b115723cf451980e9023e06c409c84d703ce0b0c264411f801e0f4411481178b524e4a074c01d027206640d8800f0d0202c455c8a331e7a016c41e86d301d2135c0f382c322220e3c32140e9803a1a0400783d10332016c0fd82150452142c1ec8db90e5205bc09481d28163007402d883d25a202c2071c8f9005d02ce1a48091132100be09c81b1005e272c5498ac50165037e00e805b107a066422280e3129e0b9c5868214805708f4878909f005502ce00e868100b620f40cc81fb01660c541b5923d25e6011406280df157228cc07380591139039e221823f1e6d037e6c592311139031649885e50bb615f2059c01d00b6066441e80b303f602c455c8a331382031434282e71a32037c0d3863a818b007479e805b161a031410a8437129d037e37386e5138228cc79e883d1a324d340d38203071102c600e805b107a558c4628685086e121406280b1085a29bc0f782d3150a4902059c6d325a20aac55c8f3d1466016431d84e3034e3cdc3d184430f16180a017c01d0272016c0d8819903f633d4918883d11864b5c5388daf1a9e00bc0598202818b007402d8b0d01620854a4581ee817f439c29040bd803a07aa058c4011f7a0bdc19994d081571794453409986da0dac34292690629024600e836d05d501fe3728552808f110c11f91fc808b111437380e3224500be5388d4f19ea2a5c5128d8b25ae0dc401595cf0c81007647f8045008e23cc123816f23ae011402388f300fe1a0404c8685005e0c5480a8ac71d3200742398215070e0f5c673905080ff011c47985eb03de08440178315008e011423086810e3239d47558ac702de378c57681a0808f0114230804700fe446c2dc804508c2011c03f911b0d8e23cc34081b10422007410a802f062a07ec38c81cd03ce02441c380df0d0a1f842398cf3202a054c3c8878f158e2b145658acd04e221b474c8de31d2a27e45308ce323a21f2c52786ad017a075423483630d9614841a082d71d2102460d8802f062a0844022804711e61a0403f81cd03ce1c64230911b0d8e21345289389145e29644cb822f003a085431d863f0eea1364068953f1bd6054c1e883f504e205bc0a482ae80ff011402388f30d02084400e8215005e0c5402581ef00fe1a1404890ef158e2b2474a8f0d294e43440a981e70fc21d2c129862b00f2074c1e994832bb205ba048c1b104221b2403f868503de007410a802f062a07ec3408719044202446798ac5159a06040bf87930f2a27e435588050b0a0d041b1407f83de011c0d88211008a23cc340807f02ea0244165836481231b2438c86ad251639d203fc4611b1a17bc4fb40478362084400e8215005e0c540fd813911e61a0403f8685012218ac1e9802f008a06c402388f300fe1a140fd8315003a085410881390d02024480a8ac7146602ac33483f50d8e18a431f40ab842a0c540b7862b2bb2074a048c6c90e3233cc80a8ac5159227e47868a4f0d5a06040bf89fb165e17945b788a706be27b203fc047008a007403f85150866233c250869107ea350412680e91bd501fe022804708c223cc34081b104221b242a68a2f19da23cc340871903621b240ed8deb02ea0fd4356852913f211b4a65404791e60d240f7804b0272084400e8215005e0c540fd80450d0230ec023807f070e1a1423995e921de155c303860d158e2b14735910724c608cc153407f88c201ac1178d4107420e9c07d917a80d739ac3d195c10a91011e0d88211003a085402284610d921c6473a833d1c562b141af84eb150e4494212404591e60114108801d0d02011c035884d054a1c64058822880d7011c34080450422007410a802f062a012c0f78c3b05762b1c5648e951e1a529c868864a808f1a040228637033200bc18a836b003a0854007813900d6011c11483d30a82) (ReplayFast.packedGroup 6 0x1f2a0fbd3a1032a0bbca4641c98ca207da0c7c153042a066434080f9036204840bd868503a621b40718799017a07ec02d8ac7158a28cc4e08e9519ea454470e8ae925ae48c430188a913fe0f1427783951c3e10dc0b7820f062d03f60ec8231093a07dc9d0807d041a063c07e81c883ef213c215417b83a6054c0fd805b06da050c21e8ac503aa47ac24083db1572270448983950f1e1e4406d8362824303e40d8868102a621b40cc819f02f6085409081e70c5607dc02d868110da07ec1b5827104da01146b88a7f0f1e1e4423d82370e5a24c41b181df01b64b9a11bc05b0da61a0443681fb11b6047c0838ac70886210c74a88770a3224620fbc1e7081206c4340805b062a49a40e8816f0e5a1cbc070804924b628bc51a8d47133a23742c18b7a8243054c0bd8215033e102432b80f903621a0443680e30f32066402d853f0c561b4c0908315046e1afc0f7810723f63204352872f16f63a5443d41218d0221b40fd805b06d609c413680451ae229fc3c7879108f6048439689171262282c0fb81de8243016c369868110da07ec46d811f020e2b1c22188430c0604844544237890a059c7cb8fbd29365594227801a83a3016c369868111b6047c562843713f23ae4a06417b833e03e40d881530332016c0bd816f01c2074435f82ab0c5507460d8816f01c21a04436805b0c561b4c31f8a2f1466351c55c88dd24ba11b421b8d5a837f023449889b903be0d8455d8f0d083905ee14e865701f206c40a980e3017a066409e88a303a2026418a81e70c56016c022868110da07ec36981bf0e5a1cbc0bd8ac7158a270474c8e95122633d48fb8fc724624b4408c84cf213d05ee43692f3124224c40ef8ab914663a548a0817a837f016c36980450d0221b40fd88db023e041c5638ac50886210c4e089131152133c84f81be833f1a040a9886d0332016c11486850286018c562819f062903e6340815301c602f40cc862303a608dc11f821500ea091407c823c848b1a040a9823d02de08dc0a98681033217ac9478729158e2b1474c8cf5048a034c18a424581c61404343868102a621b424281f90d8e195404b91e1293501d60a9821503a621b40cc81fb00b617ac9478729158e2b1474a8cf513f22a1c5748a57048e079c12286bf00ea07ba123d28f158e3a54436851b0b4a1f2c081826504e2508418a424585fa14048a386c5104a54ac3dc857b08061acc0ba949b0d7108fe0e980e30d02054c77e823d83ce00642f542378d02054c43680e30332016c1148685053a3bf40a1806303ce29f4562851b1b0607548f5848104f108c64288328828b074c02d86dd0d0206640a2853f049d04ae71a812a84431b744638ab91466276210ec44f2742334c8a385031651080e2428e4883f3016c08f88c3086e20a4362948c83ef2ae474a8520828b1b740a241f386da3a0a019c4770065039e22180e683e30fa44f7411787d2045a051d2f325de028a0f6c08509360f920f5c9bf11861b4c62041e98fc2059c8e985310d0638044478ad70cd9067e46e846d033d0796498835d083901d603a83712195077e574923125ae22720edd33b02cd013e4828921130224ac100804e83b30ffc2fe8161a28e113c0b041d187fe083c0e841d58e6611dc46f41d18fde09fc146414b87ce29ec026849102962b5c9f741c5883214820e1c49107d201349348d7d0dfe400c14a96051f2d028e44e8b45014506ee2218242835b1b4cb1688c2834f12440cfc62d16a90656214873a831b124c0cc416393aa275c48c818d15722acc6f18d4721b503fe21688972742065429380fe80231104008411d827a084402d83ab24d21a1408e919302860a7423a8477158a0f749a5891913a905367ce8ae0820f2f7c46d40e784720e6a06bc4ff09ee4e8439d948d031e558407f40d386d61882059c78d1a9e2a1c8658e1f1c2e20341b783710b6a130c2b740af90724b5443b40939b1e3f0c0ef8e46808f1a040cc813900b600ac05881d3008e07bc1c28ac50631011e05881d30d0200a40cc813900b607ec015863701c620f402380af0bd6039c10a823d23fa1114049831506d609b47b4801d0f161e2436b889d10ee01a40598b2f14062b1c0898f3d13823a647c883970776173423d80d68127016c09c883d01ce085411e91fd086e10240fd8485281a10b40ba82ef06860534937816f0126169c06f807d0312544a049c83d23fa1114023889d10ee22a40b18e69165e041c0698093072d058e394883d11620f143d18a6f14e2351c6b589e7152612043bf8e8b018a0e2c86f40e780b604e441e8047076207ec14e8b0d062a0dac00e86d70db222744c780b3158e2b2479e8e991e1a058a059d2091f061792057c05b0272066434080b1107a011c3fe81d303f600ac342836d2ac6050c21e8ab915662b148fe8d3f090208dc2f5877f122627444fd89a51bb9020636685d904b640ea037c1d90d5501462d584c31a0e2de2014c05b0272066410880bd01da289c55980b3005604e40cc80bd0052054c02d883d042203b45138ab901ce2af45308ab313ce378c79e86cd03f618dc442862307a602b40a48ea10af62b0c41380df0b4e014411e894f1f2211146ec405183a622140768211042a02bc70d87e90e8a01bc18a852b1e36125417c8aed07e205bc02880808053016c41e821101da289c55c80e71566)) (q (ReplayFast.packedGroup 6 0xc541b5811508f60eea011c1d3004605ba004c05b0332074c9048ac519ea295c57489f9158e378c07981e70e5210243de87fd00c60c541b58913001246e435588290af61012004c79903f6016c36b809710ee084c4b689770012144c26586650d6604540c14063890a080c05095130f9a025c17b83ce802b00bc023809301e636840f380170d02015c0e98729042a001405e87670332016c4318c3b10ea21cc101821d062a0dac031816f0092043400a84e9044a28f4522847b19ea3cbc48c8a5712f60802031c097267e42c48a3944d02d5015e0178215000a102400b8047012602f4340819903f6016c02781e700c6188c0d886d3010e015c35f81ef020e4b4448d91fb0e5a1cbc55d8f0d22de38541ae8b1b16f622741b5804480af016c340804f03ce0854369808708121e640fd8057062a0dac136804500e61cb4397893103be227455d8f0d22dd021e421860b123501ce3fe86d30f7a041c46d8843108a2b1c56288b311d2244c4fc834f12e61ab435595130996072c34b894c80af121402b88812a25018e34080bd0126011c00b8005009e079c32b802f042a10243cc87bd0ece06640fd805b10c630ec433887510e6188c0d88057062a0dac022800711b21cbc2f28919011a077c4bd8ab91566259474c89131a8e0ee4134894d24ee002418d8932800f0dac02286d310e621d44338863069e272c562923d0bca02341d981df15722acc48989e70d5a1aac0c184cb000e253202bc05b0c4606c436981ed090a05bc7cb80e1055618fc4148a3300862ae4a01812a809f016c07987e10a6223840d885590fb2218c36984ff02ce556c9d0876f105211b48fd402f800a005c0238799012602f43408199161a0c5401781d30e52013c02b9209158e378c00a816f00c60b140d8406387fe0dac9048ac71226378c519872903f6016c36981070cb620a4839827280af074c394840900b6218c61d808710520b140d881ad05360aac0eb81930bc9013e02d80f3014a06c464c816e805f06640498005161a0c541b5829d002e011c3cc80bd0d02016c017804f0d7e07bc02b872d0e5e188c0d886d325a205b48fd8ab90f261e5423c89c106c624c406d909f130e06ec40e4057805e016c083835a809f1a640b3402f8fc6218c3aa87d31e364cac29b93f90ac6100c1038191005d001600b804701261a040cc805b04521a140a18ac5000a074c394920907d6218c9e38314800b016c0a189cb0fc6021418a8063000a2e6200bc04701261a040cc81fb00b6015c0f78c3b0186102431581d3009e08542f581b100e6079c26d801706d609b408f80450e66048200bc68100e6079c31581d30bd606c426d804f042a02f4049804700ae30ec061840903de016c35f8767033207ec18a811702de038402480f90e66035c5638ac5159228cc4e08de319ea3c3497d80e7002e4b5c43b40d7a48e2dec8f4833b114e592c15840738bd606c402782150c56074c04980470d02015c61d80c3081207bc0cc805b00e61ccc39880d7062a0dac13680450241035e3f08485022e014c06b82910f4e43ca06bc0d7090a1f842fd863301fd01ce31581d30bd606c40278093008e1a0402b8c3b018607bc0cc81fb00b639d45628cf5147610dc039811f062901ce3f0848501ae523415b8ab70f4e01cc7f687ba809f18ac0e980bd0126011c34080571876030c20481ef00b61afc0cc81fb161a0c541b585eb0362011402781e709b6047c399812125e611e45638ac523f63a646f1910719ea15b43728ae9169104861b581fb00b624c41d981df030e2ae455f910712261e54235815a809f016c1b581b1008a0a740e9876703f614fc052816f01c204345a08443023e1ccc3988121158e259474c8313009d04860fd805b25e606fa08fcfc10dca193a07cce751f8241f456386e70dca0d7c4b2889d239e0552061c6810332016c114868500c642ec18a4057808e024c02b818f2742058406140578c56074c02380930f7a1a040cc805b04521a1414e836d0286272c56281d523d612040468905132a25cc85d831500ae52fc1b940938d0206640fd805b02a621b407c81b10242074c0bd868501264a3c1f687290da62b140f78107023e27e44148843108a111435581d110ee15ec18a8a1929420dac2e991f70b15024e0cc868101f206c4090817b0d0a074c0a9886d01c602f402d809303ce146c26d8eff0e66071c35f81ef200a04b44f98a7d16f62a1c19b9226838f074c0f381b11dfe1ccc26d851b10da07ec02d8195042a063c0fb831506d609c413687cb126229f467a81de832b079c0d881d31dfe1c4c02d81d90462071c24e818f032a01f418a820d05824fa20c7c84f0c8d024e0cc868101f206c4090817b03a6054c43680e3017a016c29f81e50d7e07bc09683150166063c10a848111b62374049873316f63a541ae8a9509c104b60a9878d03a607ec02d836b008a432c489906721362b1455c86e50e661cc40ab8708816707bc02d86bf0a7e06c40e9815310da1e643b3819903f60c542a2816f0166379451e8a93158a104c46e8b7b23d20cdc455812d244e11142218a89146611c20f2c53f03321a0407c81b1024205ec34281d302a621b407180bd0ece07ec02d80fd042a07240fb831506d609c413680451ae229fc3c8847b046e2a5455c8ac722de077c24081e4846f3a6474a93310572) (ReplayFast.packedGroup 6 0x3bfc55c8ab30e663a546a392b50119008e002800f1146008a012c007041e054c340886d00160014007805b0d2a151410a822924d20c5c0e98075086e4e840d88d05000e18640a9868110da002c002805b0ca207243c186bf03de1c4c7cf82a31239002e00388f901c5001e002800f0332001c01480bd005a009485d800b004100961e9821100b603b436681e70292183c41486bf238603bc44286ff0d0a010c012400b833200a43cc80bd01da001c016813d0a7e03cc1e981d30422016c36681fb02be002a014c00704220014007805b027200a407686cd144e2ae45598abd1e7a279c530802d03a602b4906932900b604e441e802b0c6e066410a8f0121e2096c028402d800a053c007402980b604e441e8005001e001c0cc868101620f4c014818d042a2c340b48684805302c41e981d30d02016c09c883d000a003c003821107a2066409e802903ce0d2c2e688c110c621d4016812304521f4c2428db9080e3e5c2999532805b0eac0fd805b053a0a241ee87dd0a1e058a014c02b000a003c00383d103fa009e4f78228804749a41144021831a0852003c211000a06640fd805b02a6001c07686cd00461e6401381d307a63c14010800b145e353c0af8d6b14b601c40a38774801706c40e9821100b6002c0a19679147a296c03640218046001c0a9821100b603b4366802703a600b478281e7000a003c1e88021031a3bf410a40218dfe1244010892f0386222c9f785f5278a0f1a013c023000a003c00383d10c5d008e108805b000e03b40a98005033204e43c28a2708fe2acc1c18990800f054c108805b0d02038c43683b1000e06c401181d307a6051472b4023800e06c4340886d000a003c0cc862b0422016c36e811d0e3205bc25388da800f1a0443682110c46074c1e9935b03ce016c0cc868103a6395c56281430d0a33d42808005001e016c07281f8800b001447c8007000a03b40cc81fb00b6084401486cd0f32008c35f81ef012226fc55c8ab3157a28cc4e089e714c2011c0d88e171e8a45040b7802703ce07a41e980ad01060aa42c384430ade08d46e440278d9a450470b80450c1e3a8497d80270ef61c6c2a58392808f00a400380f3000a03b402d80230d7e00be3118148804f1b343078ea125f61dec31d871b171e07fc26e8235039d008e0028007110a00a4076805b04221b3401181b1004e1924389834f147a296c75081e70fc2474c3e98cb703a5009e00280ed004606c4003888500521e6402d82110d9a06640fd868502660db40a1843d2cf22bf40f98ab9139628f452d82210436036c519806d03a6474c0a781e7062a2e4c272863b09ba0462011c005000e03b402d82110d9a00a407981e70c1e008c32482ff0e2620a41934023842200a400380f303ce0014076805b0d9a0664342814314b648340d04017889a343a003c00511f2001c3cc8153000a03b40cc81fb00b608443668017036200bc204802d0046074c1e98f05001628bc0af89e7229608846e88315086e5092005c3d303a606c402d82110d9a07ec92880891efe450400593e3215a28f452d85ab035e130cb0b836f0add002e421884500d2280c277800b143e37cc013402d833200b402d4023800a195c017848b01da005c0d8805b04221b340a9819903f6011c10a802302de385c5178a351a9e28cc68a8f0d14b62ae45c989bf03be20a4503854301d62b5c4779605039624c41ae826f017d008e002848b01da016c10886cd0332026493482970046059a023c02f000a03b400b81b100b6084436680070f32054c0cc829d02960c541b5804702de03345f982211c2e1e442218a2f1a9e201c1218cbb14b604144c284e517260c4c48c404780b6005c0d88199005e00140a5831506d6011414e848b01da0844366800707fe011c0f380570d7a022c21b88431b92133c35b40579052213c8a389bf2742082455d84bd1e1a0d5c72540478916062cb0295c4805f001407680170362016c10886cd000e1e640a9819903f61a14115836d028610f457e81f32cf22ae45598045147a296c54980db0f1e1e343c88a331a7e01b4032890903a6269c0178215047217cc51b853d02fe2e1a017c1fb02a61e443c789151316242402d819902862a4c108829d034e0c44403831506120c0c45791010c0e2cea00bc00501da016c10886cd02a6066400b802d8d7e07bc0489500802f001c00280ed00b608443668153002e188c0e98f0503ce140424581991dfa0854016816f005e0c5437f809710360bdc7de9605089e0f3c8a38226805f2bb474480d2805b0014108862301da016c366815303a63c140f38efd091606640e18315052e0dac04b80239f7a1b0cae54017800e0014076805b04221b340a9819903f61a14115836d02862bf455c8ab3147a2a4c11789e70c46074c1e980ad005a3744527857b1226079c0bf81810f1e1e343c8850100ca24240f78ca50f6e2e1c41487ef114e14f410a835f115100260818e8c800f001447c8028800b1a040cc81fb00b6024c3de80470f32005c002840900ae074c394800903620fb40f78015062a0dac003804500e50056340805b07da07bc394819903a2218c439834f147a0182004c0170d02015c0e98729005e08540028047012606640fd805b01e6079c00a9209158e2b1474c8de319ea2ba452b80090d7e07bc2e6833d015e0d7448c802303e2))) (q (q (ReplayFast.packedGroup 6 0x21b410480e50d0a103c073404582a6038c05e862b03a617ac0d88681039205840f88215008a0452036c05b02a6038c05e862b03a617ac0d8868110521afc0e4806d042a07dc08ac31504e208dc02d81fb062a21b4342838721c611cc5638ac51d32378c74a8cf507820c7408a8b4a83ef058409581f303fa03940b181f702be55c42d081ae834b07ec43686ad034a061c2068b3308221e3c472424d862a1a141c3930a849722c43d0421f80b61b7418a8685070e087c4ac4247aa9a074a065c05b03f61b9c12488b31356091c065424980b607ec37286e71139091e399873112610916aeb88da8487016c0fd813904fa212443b42418da64ba211fca2920ad05ce283812c82d7025c0828173109e05ac8a341e3819a0464095848502a207cc0e881471b72433c08293df299e0bec25e843103c6066a11ec15f08010636200828f031908e608c89f4846f10040c68141052d051e03d8117028d05ae07b816a846b03b40b98885012e04bc7cb8db1093e006a118c11908020bdc8588fbd0d1233dc20141f983f24d0c08e41cf8232073c2448352845b0464a46934303a108ae24382f503f1089608c80ff044908a6397847b11bd05ce44283e0800705cc001406b80d6000a09bc549000500160028136844f0b540014225a74e000a111d3af000505660ac8002844358cc001421d8972000a018c0050061086ead08002842700141a8420d87f6000a104c3310005080e0028b4e84032b7c00141ffa1f2000a0fecae3000507e690e800283e74ab400141f19f6e000a0f6c4a3000507a624c800283cb38cc00141df9eb6000a0edcb3d00050766002837c83af1c7400141d1a91e000a0e7c79d0005072e21a8002838f2cdc00141c3895e000a0dfcd79000506ee83a8002835f567400141a79bea000a0cfd179000506669228002832b56f40014193a82e000a0c8d2650005063e1458002831b403c001418bab92000a0c3c005088d0616a98800283075524001417faa6e000a0bdd375000505c6aa5800282d7541c0014169a7ba000a0b1d495000505869e4800282bf290c001415b85b2000a0aad2e10005054622a800282974a640014147a53a000a0a2d4fb0005050e81f80028283351400141339aaa000a02fc05f000504b66b7800282570f7c00140f781ee000a090ccb10005047e0028240823b0e9c001411b8746000a08cc44b0005045e12c8002820b0944001410184ae000a07fc3f3000503f61fa800281e3000c1fa844b01da35e4245921d26860d0c1d484bd01e20814370406580ca000a07cc003041e10d4a7d867f02e61c748a395ae81eb194432e8591082d03aea4c901b0309039e30c80230ca247c4389935e81cb000c5718077290500a6045859f01ca04bc252802908010396443859f1585038604f88870905036e001820f2611004642488c300221b5c44e402b800619fc12b820f0056213c3dc85c50b9613e43c183a50ac60bcc08040d78cba1082069d4830005033600187e308b5030e2638002817f32a400140b381de221441086230aca47d45c040478db2011a058c281000502be92c8002814b000c07687e1110a10d47f893210fa62dd4297852b0671028600187e108020a3c12893211fee08b204ec7e9110a0c8204cc7e1012b000c1ef814081270b3c20040918006100412492448117000c0a885350b525682042c62300eb0b3c04b407380064db416a807c80db362400140698006140407a868f0caa025c654928725d90196719805f000603d41e194cc80c70ab400140618236000a02bc6710005004e38d801280a3343400140478882232a022c0030392088ca4a402d80060f7c81f802d15c500ae01580028087000c10783f50cfe05c2016c0030a06213c65440238ca201e4011402ba7923eda011c0230b3200a48a394a08053027432e9303082d002e001850309f61ebc00540278006373445183e4804b165420b402380f6451c2cc93668043000c9e4861c802b0e84001400f99d6000a005c09529dd001e00183f51a1100161bf8003800e23e40058005001e000c00a818d2176085200ac0030042074c0058005001e42ec11481f1022e00540d840038042074c340800b000a003c0cc805b005604e441e802302de063410a8b0d09ae1a140f381432ac6173451e8ac5157247ac2f5872915c225a46df8002804700ac002800f00160f4409e802700b604e441e802103a61a040058005001e0eac0cc829d161a135c1ee868503ce27540a185cd158a47ac0ea89188043002c0038005001e02c40f680850041002e00388f90016054c00380050332016c340802302de063410a802503a608fc01481e70032146c0168685032a1afc0f790051d7629f41c08fd0805b3794436836d0286587451e8ac50f1e1e4477b91eb000500a6011816f0332001c002818d042a009411f81b103a6054c340886d00161e6400783ab0a7e00a434280b301fa1ca40e8402982a6074c6f2886d03f6016c1b6814324aa28f456286e50bce23741ed89d11572273c51989132c02387a012c0050046063410a800f07a2067c24281da80471a040058153000e0014007805b041e00940f3802303a600a410a8229048e0c5c21b93a1031e1afc0f78eaf118900a60a9802503ce008c0e9851b027a1a044368005001e0eac0cc81fb00b60a7411f83dd0362275c4ee81df1bca) (ReplayFast.packedGroup 6 0x5b49f181ad15721e4451e8a5b22aa28cc25d856f0c7501560fd805b060e06c43698845108601543c88b331ba2292c4fc89b11466378c52d8abd2a7a3a4202ec05b03f6074c036806904220f4c0b786cd1d020f5c0868a3d148a378c86493e31e5e297442288431d1a1b3c0c388c68013008c0a9800f042a006400b8623001205740ca81668013004c47c80cb001205ba009c1190d79002602d831507ae03b40d8821104e21a141c38013001207ac0b68ab915761e443c78a331d323c3492d8ce30102035423783628013016c1eb80ed0d9a09c44148167020a088c3da875d0ace15544e5800900b9032e06580e3909e214406940cb81fa059c0828223002a13fc0b0405580b607ec421884510521b346b886b71226218c43884411496207c44e857b05061aaa011c01702a6006400781390f0a008c47c804580b6074c09c883d062a03b410886cd0056419c0b780f1070d003e00b8153008a032c0f3800f02821a1408080ff01da23e402a813d0331015602d81b10422183c369805503d636d455c8abd10de21c45198a6124b61dc4060c77b03521c6c4ab405583f6016c3698829108a210c3ae87b914b613643b8877b0c761c6c5198b8f1572247a022c05b02a604e43c2883d01fe006418a801701da008c0e9804503ce04ec0f0851b0362018c0b78055021a38948868a3d04ca29c497182cc808b074c18a80ed00c205bc0fa802b80b6289c7ce8aec804707ec02d831501da195c47c8211001a0d6a00cc05b002e03b40a9812b11f2079410886cd0032011431781d30dfe3c1414a81e7028a157c0c28501017d006602d81fb002e03b447c82110d9a124402f83ab02a604e423f883d144e1e145598abd1e96279c53084d900320854084823b0466008c0e980ad1ba216ac2619067166603040ec402380b603b436681290262014cb0288ef0e2619cc3358ea10aea079a00cc05b0272005c07688f90422289c55c8de300be040c248812b2676059c273401780b6054c34080e310da008c00c8315002e07bc3c6802b028203da015c3150d0a0e1c23994d8802f006418a802302a6005c0f3868110da038c015821504e203ec76c81d281f7016c071801702a6079c01180190056057418a821504e23684340886d0c4606c408886d3039a046410880fb024211b477140f981fa03e207dc115023603e407d411580b606c40f383d101fa05bc07d8049023a08bc15789991a9e33d4120402b80b607ec18a868110da050407f800f0d0a06c487184730da607345638b231c1208445198e9503a610fc7e3802b03450066011801703ce054c340886d003207bc08a854703a50456071812b002e054c011801902fe016c35f81e70d0205040c882210d0a034421b811503a6188c72981b0803304ac011801703ce038c3408153008a05fc00c81d282ff05740a2816682b304ac0a181ba808b016c095800f032208840bf81b101a210dc26c86d32a064972011c05b03f6054c00b81e70d0221b401186bf03de1e3415a8159042a011418a82451e6229f45408e9519ea2b2454a951525e645bc86988a51de228ec58d82490dd101160718017008a05660a9801703ce008c34080e302821a14064811580b607ec35f81ef19021e3428d900513e6102c53e4023802e038c011815d0bd60654200411180b607ec0a9831504e2005c0f3868110da038c342824d21c60f441eb8ac515922b2c0b78cf51e1a298407c83ef04220d7436e81111d4101160ae812b005b0514200402380b607ec0a9801703ce1a0443680e30282003c34281b100460c541c390e3158e2b146f18e9519ea3f1c918827d16e222a4512878f121a18ac0e981131ded008e07181010282005c0f3868102a618ac0b181d300464d6c108401780b6054c340886d01c601140168315002e07bc3c680e701ef085479882750489039e02d86bf02823bf41c3816d0361005e02d802d062a011405e81530d0221b4071806d03621b4c0658215002e074c3949209020e09143608ac5108a210c3c889f90349005e02d8153005a0c5407180cb042a09c402280bd00da06c4369853f0d0221b432b801725a2041c8fd8ab90e5a1cbc23c8e95038a248200bc05b017a19ec32b815301c6032c10a804500da06c4369802d062a14fc340886d1052211442180e70456158c07b816f00a60f5c08a8ac711ba005c23684ff0c3205648cf8570822b08541388e991d2a3a8c3e5850f2a861f0200bc1fb10da4bcc3cb88dd045211b449880172a9e227207bc20102cd039e02d81fb1086211418a827110da1a141c390e31c1235c45638ac508821e3c74a89f9113a1f2c50385e2819703fc0c7406d8a021a1c05f81ff228e4db407b8654805b016c02280bd02a61a0443680e3005a1afc03681b10da64b448fd8ab908da3a5410d8265050901b60958efd00d21a1c0a1805303fa186422f86fd0c46025c26a8105204a521c0e8402d80b6011405e81530d0221b4071802d03d206c410a86d300da074c3949209020e1b045638ac5108a210c74a89f922a20692036c02d0256009e013815f02cd011602d81530d0221b407185eb036218ac0e9806d008a07bc3c680e7062a04543428141042a3cc453e8a811d2a33d45648a952462230c979916f0195045602d878d10da103c87140e781c617ac095823d00b6038c05e81e902a601140f7878d0d02)) (q (ReplayFast.packedGroup 6 0xa40d88011003a0844006868102720464017850b0e261ca40e994c302ce007c85881cf16d202bc00d402f80120464002843b090a08240b9940c8053016c00486810022003431181d30e5200741088687027220f4002821502f608b40b78053062a0f5c11c846d08061dfc6c8852f0c2e2b1c53785711d3213641258ce6803b016c0068139144e2acc02d86810d9a04645284011801208c4006c1fb00b61a0409c883d000a08543fe8685002206c400e81e7058600a436992d1001a2ae455988b10f121e2c28581c11e7a28cc69f872d0e5e486c8888643123202341b180b901b221dc4d580870afe236421140298022007400281230d0218ac0e9802900b61a140028139107a08540e081e70b9a06c418a838708e6015409a8f3d1d321e243c5911108d6474415083ba80530254004401d83f6016c00881b10d0204e400e80290532074a014c1fb00b600243408011036204e441e801d25a22acc4f38d4715721a1400282150cae00a418a838708e6016480a8caf038234b42bc88632796114c2bd93c4805300240fd805b036204e421d82110e32142a00ec05b03f614fc00881b10d0a1a0409c883d000a08543fe862b03a6070400e8315070e11cc0148767005e2b1c5628ac91d32244c67a89e11e1a1e243c59231048609f442489a3120e22741728113084647441dd817d054602aa017c05b03f611cc0028139107a08540e08f83090224641ed805514522aec5598f3d1d32244c78688ed0f1211ac8e883bb05460a8445787a909d61842014c1d30362087c108401d80b600243428005027220f410a81c1075604ac00e802908ba024a00ec05b03f6005c0d881d3027220f410883d30dba390c1098ab3157a28cc6f18d471b26298431f912d0bce1dd409f839e8023016c2f58005003a36840f386850d0204e441e82150c46074c39485cd0382004418a901519e62b1c3c4878b1bc611ac32f401180b607ec09c883d0292074c34286810256036c0b7802f0efe2824562810b19ea0044498402f80b607ec3428681027220f423689d1025a0044081814c803b016c0fd85eb0d0a1a0409c883d000a08543fe802f062a0e1c23981c10c46074c394801d0efe4b0c8a186d90dae2b143c4878b087e21dc4f08b33134646d2017c0090d02188c09581d3028600bc1088075033e071c1918072805f016c0fd8729027220f451386cd1fba4f8c5598873158a279c0cb877e800b0024066805b02720014076802f03621b4c02f800900b60014442852303a603b447c806104224e0c0b7402f800a23e40048005013a03b4023802e800b002406681fb00b61a04023829d0ffa04e4002805d00ae0c5403181b10da64b4455c8abb15663cf45198f0d1a8e279c9798229006a079c1619111001a0314321878b130e286c288811f00ce184a01ac681000a018c0d8805d00b6002402392d11572378c02b831500c205bc01c803503a5018e112805c80af002402d8047227a0a24058805708da06c455a829b03a501760fd805b000a04e434080470ffa1a1402e81b10da64b4455c8ab31a8e34fc0318315070e11cc02c931925e632bc80a88ed045234b42f28579134a3e24211843f05c9018e02d80090362135c02fcf4703cd017634280050d0202c418a847300c6188c123816e80b3016c4e38a26800b0014118800880af002424b913c800b015c340868500b20c541c385eb03620b0c02e805b08e604e4023829d23f632bc37286e7158e2b1479e8cf5000a231202ec0c9002e21cc43a81b10272011c14e813500aa1e243c58f3d1d32378c235865f23a21ccc28b405980b6015c0f381390bd606c49a48211001200a42c940578d0200241188009002e016c26b83150c56074c030816f021a14fc09c829d0d0a17ac1c381b100ae32bc5638ac51466378c4898cf5162a19848b38a0500b2090a02bc1d3036205bc086813910ea21cc02a8e991bc6244c8e8841317b2556202ac05b03f62ae45638f8307b5011e02d8009105220f40c98138802f1ef4004400f80b61b4c03793ca801b016c09c81b105863a7a004c153002e00240f7800d001e0154023805a80ab03b447c805b062a07bc3c6821101ce06ac10a4047857a079a006c05b02a600240f7878d0d7e005c006800f008b23e4011c31503a604e4076821102920114015806102dd003e02d801701da054c00481ef10ca1e3435f804d03ca1a14132828514fa33d454390cb008e0dec1bc80a6801b016c0a9800903de219435f801701da006402d86570272054c00481ef10ca1e3435f801701da14fc006800f002e017c02b8131030623e402d813902a600240f788650f1a1afc00b80ed04221b3448d8f4b0c02136414f400f80b6005c0a9800903de219435f80ed001e006604d81e6801f016c32b813902a600240f788650f1a1afc00b80ed0a7e003c006c31511f207ec02d82110d9a003448d8f391e96181c3068701098213b2007c06101fe017c058821c8013005c07681530032003c011800903a601540f388f9036e016a02ac8f900b607ec0768315042a09c402e81b10a7e074c10883d300aa05bc1eb810d15da43245208a451bc64974918899d1e5e3ccc76d8e8d030d01563cc821501da04f407e8055023206fc245822b0402077c0a3811b018e0da403c84bd040a066a02ac05b042206c436983150d0a0e1c183805503d6) (q (ReplayFast.packedGroup 6 0x5455d8ab31516351c09b40158016000c02d81fb02723d3ca5986e7030d004e001800b00b607ec340800d18760d242f581b102720c5414e801303ce2e447a3807f14de33a453886e71a8e2aec54980a2802703fc03080908023000c02d800b0692003418a868118760d1a006c0030012004c00881e30019004e004800d08020a3c0959392802300340048b0d04590036095800500b6002c0048011001a1a0400981b125a22acc6a3875f03a6059c147815b02bd004e004805101090046001800b03f60024002805b0d0a0034008834902721a0461d812b0792188c2e981b10da64b4455c8abb15663cf45458b1d1722203c66f872f0e320b7c16d858116fe245c2208a2d0c223dca008c00300b6002c1a486811876074c207875e801b000c004800500161a1400885eb036242ec10a8681187604ac31581d3001a1e4c3ca801303ce23042e681c104220054010815f248e007c00e402183f6016c0d88681158e2b146f18cf508260efa00fc0090ca204ac2368477025a433c1b1850701ae009405a401d801204ac85d81fd02c219640c581f3035e06e400e848d0a6a035c2cd8416803b01dc095821b10fe069a00ac009025642ec072900308ba083c03c80eb01e9004e04c80088023000c34283490bd606c4315800d8006016c0fd800b000a1a0461d81d3081e12040ea924707b62ae455d891315161054407400b800607ba002c04b00070024006800b000605ac00880c3228e03b4002822b002606fc324855f0312023a005c68103f6016c00181190016074c0088315002a1ca400e81b10da6080c5198de31d0205bc07e8ced0235007600a8011062a002c0e9800302f605bc0868a0908da08e200ac0090462000a008c0090016000c08c800d031a04ac0a88485281a36e47de80cf03360494283400b8006046400681670c46076c100826680070024005800d0006029407688f900220522005c009001a000c0528005105200c400540118012003400180a503ce23e4108860f000a2214076814f09a60044414884f0f5a00543898fcb095a052a00ac32b00b50046004800d00060294002800b8166030a001c05b0d021a14005831508e60e1c0028011003a008c0d8802703ce007c5198de31226008410780fd0006074c570925b02060ff2001c6850d02002c18a801d0022008c0d88473004e079c1c3801f122600840028da1001a19fc00191470029008602d801703f611cc00f8e9914661b4c0068799000a08543fe816f07ae496c31d8b99016e137413483ae803f016c0fd8ab9158e34b401983da802b00240058011003a1a143408315004611cc0138029000a3684006867f041e03f40218003024e544c010802b003e041411180151bfa53e42e2948710460bcc2b1402b801201ec0939513000a075ca0c85971c1900a602d8009000a08540f38da103621b4c00681950f664d4c26c850f01f205bc7aa91e6804f016c00481b10da600343f0802708b2074a013c00900b600343f091d30da2218c8db87b4804700340028215000e05bc3bb81a0803b004400583150d021a140068005042a18ac0e9801d03ce17ac0d884db00aa28cc74c87d102de038c07e81b1001a100411191ef02d10076004800d000a08543f080f30392072c0d880d302de0f5caec941d0e623a6402a401180b6002c18a86810d0a084400886cd0e3240545638ac5159628cc67a8a6108ce002402d800d0fc203cc12081b08023016c108800b062a1a04342801103ce17ac0d886dd0c56074c1e991b312b10046004805b001a1f84079862b0362074c48589588017002400280bd003a36840f386810016008c0e984db004e00444318887007e040c0e1401180b6002401181d3004e1ca40d886d302561a140068029030a004411185251ce10046004812b001a061400280110a6a11740e1821b219e0554105811727be081c0208e0d097a165c0b04011801a027c00881fd02c605845b681f3104616740d740298012016c0fd86d3001a4bac3e980330a1e0f6c7ce8c9c804f0024095800d0116061404a40238256009c006400b801204ac00680db02b2188c1678185001602fa00ec05b00121a0400687e101e6028421d81b10da6074c09581450036218c7d4401b80121f4c9f0852f0a5601040e14011801201ec070400d801a23e4004805b027220f400680ed002208d40d886d311862acc4f3801b001200440068005023208ac245864913d23ef4047401b80120844076814f03a637440ba81be8023003400888f900b6079c00680ed027220f4108814926920d6a008c00d11f2016c0fd80170a7e00340768139107a084451386cd15722acc5198de313ce00440d8801b003a074c1e9802301121aec928401d80b600240068139107a03b41088005144e2acc4f3801b110a14c4229874f0aca15ec410903b025e170c389807d19a63f2c19284ad0029006e0048885029e57dc37f80ad11d615ec09685f90e9d004602d8009001a03b409c8211144e2acc4f3888500220c5431181d3015a00ac2bd816f01de037c2e7822680230024442814f2bee025c475828f02e1003602d81390036079c0088029001a188c0e9801d062a004400d81e70d02001410a811902f605bc024810d07ae037450480d108da07e200ec05b0022001400d812303ce04e400e8029913606c200eccc30011006e0fd805b0012) (ReplayFast.packedGroup 6 0xc0028013001a00041ce400380260034002805b0002079c04d800b10d221ac003800d0006004400e821511f2002c00b805b002606c47788abd14c22ae4519800103ce08443078ea10836030492d400780120034005801300b6005c43588690002079c00885b3042a23e40038211083605ba001c05b00261b4c1ad4001800200340048013000a016c00a801101e606c40df88f902ea0f4c0d64001800a002c004805b002607ec00880f30d0a00641c381b1002a05b43ca86d31de22ae48838315001e246c0e98abb1e1a2acc29f8799041a08548b780030b5e15bc59980010226036449f4003801a002400180f311f203a200cc05b0006003400480130016003c00a801101e606c43698ef1157a298455989e715763c3455c8a330f3207a410a916f11f2084404180e8802b004c006800b00b6002400880f303621b4c3f0803d23a614c444887d91e8a136409990a30f6d003e004801101e606c443180210012016c00281fb0016004c00880f303621b4c7788ab313ce2aec5458685002a0e1c83387951012202c00793cb0302204a00ac00900221f844319321051e006a008c00d000a004c00a801107390056009805b0016000c00681fb002a0d2409c801903621b4c62e8f4b15722aec5598f3d1e1a2a2c96c8e1519fe085c00f8409009a342c18a8165134d007e001800b000a016c0098015027200640d886d318ba2aec5458ab91e7a4b647868e1519fe0cb455989e706923d2c48d85af0022074c011816c8033000c002800d00220d24022800d001200440f6812b00ca01d2008c00500b6004c00680150032001402d800b000600340fd8013002a0d2409c862303621b4c62e891b1e962ae455d85af09c63cf47868a8b25b2385467f8cdf065a0c2400882170b0a102402682e3062a26ac4d38037011a22cc48a810f02ee03644a440118006016c009800500160044006800903f604e431181b10da6317455c8f3d25b2005455d8f0d1c2a0c245458cff065a0d247a584e3123616bc55f8ab30a7e195c3428b1d0bb20b8400f82110c220eb451581dd00760e1c0bc401f8016016c0fd80130e3606d200ac00b000a016c001800d002607ec00b8139002a06c41a486d31e96138c62e8ab91e7a4b6441a8b9103ce2acc4f38de310d621a40b68219003e074c011804d062a05941bb846b12421c9c609800e8047003400481fb00260864342838706f607b4255823b0429007e009805b0016000c002801503621b4c62e8ab91e7a04e41a4816d1722079c431801f00430034009800500b606fc245817511de1c4c0d6401f801209ec1c34015802a2ae43118003000a00346f18349008a003400981d3092204b447c810300e2084200ac05b0026003409c8a2703e9004e076800c8023235c006c0030012002c0fd800500b61a0461d800d062a004c00881b10da64b4408383ed23f62aec559872d0e5e074c23c84731e1a351c0ab89310d0a0054027814103ce08548b790d310ee007c3c9879512120364155401f8006016c005800500221a0400683151876004c0d886d323f611cc3428015028208549688abb1e1a45bc54581070e5e1cb40b6880f06ea067200ac003000a016c00581fb0d02004c0068c3b002206c4083872d062a1b4c8fd84790e5e24849688abb151604e41a48cdf015205b2008c015158a33d4008401580161a04009875f034100460fd800b00b600443408013000e00542048a3b1de206cc36b81870616188c0de907c802b002c004816f002216cc10a800d0d020c543428df10341004602d80050016004434281390d02089410a801515722aec5598f3d1e1a2a2c6a384b3067e4b6200ac00300b607ec002800b00221a04009834902723d3ca5986d90dae188c0c381d3061e39ac3af4013800607ec02d800b000a004c00683150d0230ec00a8141023218ac10a81d30bd606c401085cd003e2ae455d8ab314663c345458d4725f648ac4528f8311ba055c43b82c908da1b9c50d842d0c760b4c05d4021800600140058017002a18ac0e98119001a0c543408c3b00422ae455d8ab31bc62a2c6a392f309023e0c46e891708da282c21682d3101e1e4c3ca916708d61982010c00300b607ec00580050bd606c400a862b03a610243408c3b14763bc496792310366061c182830b00422044407879300462b2478688ab0baa32e43084023801a0c5434092f309023e0c66285888043000c0058005001a0c543408c3b15162a1c5648a9309023e0c0ab823e803f000c0fd805b000a002c2f581b10026005431581d302820854204800d062a1a0461d8a3b1de248c40d98187060a0c2c8b7907d15262a743988733150e0d04408880f122e519200ac00300b6001400581fb0026003418a868118761a141c390ef08e62b1c5628ac923f63a6467a8f0d16e228ec22080150362092488386e5063a22a450c801d042a007c0f38f810382385430285891262109c3ca890d021e4744151909c803f002c0048013001a1a0418a8685003a08543f0862b03a637c40b780fd005900760668008802b000c02d8009001607ec00286811876003418a847321de2b1467a8a3b08822dc45648f0d23f6004c31b80f303ce43442d88f808027000c02d800500160044342834902721a042f581b10026085403f806b0476))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477157 : (runProg 6 (evenMask 217) (s2477157,get4 s2477157 0) p2477157).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z541 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1556 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  intro h32 h44 h52 h56 h58 h59 h61 h96 h105 h122 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s2477157 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2703,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z763 u32 32),Z3639,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨(R u96 Z1419 96),Z4067,(R u96 Z1419 96),(R u96 Z1419 96)⟩,Z2011⟩,⟨⟨(R u7 Z286 7),Z2823,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z926,Z3789,Z926,Z926⟩,⟨(R Z1558 u32 32),Z4152,(R Z1558 u32 32),(R Z1558 u32 32)⟩,Z2257⟩,⟨⟨Z473,(R u128 (R u96 Z3309 96) 128),Z473,Z473⟩,⟨(R u6 Z1060 6),Z3922,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1733,Z2369⟩,⟨⟨Z599,Z3472,Z599,Z599⟩,⟨Z1270,Z3994,Z1270,Z1270⟩,Z1860,(R u128 Z2480 128)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z2748 u113 113) u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z808 1),Z3668,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨(R Z1453 u61 61),Z4085,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R Z2063 u120 120)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u56 Z2869 56),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z953,Z3835,Z953,Z953⟩,Z1578,Z2273⟩,⟨⟨Z503,Z3337,Z503,Z503⟩,⟨(R u70 Z1099 70),Z3940,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1768,Z2389⟩,⟨⟨(R u6 Z635 6),Z3515,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4012,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1895,(R (R Z2562 u52 52) u58 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u56 Z2766 56),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z866,Z3721,Z866,Z866⟩,⟨Z1491,Z4115,Z1491,Z1491⟩,(R (R (R Z2141 u41 41) u44 44) u58 58)⟩,⟨⟨(R u1 Z385 1),Z3178,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z989,Z3880,Z989,Z989⟩,(R u1 Z1644 1),(R u105 Z2315 105)⟩,⟨⟨Z529,Z3388,Z529,Z529⟩,⟨Z1132,Z3958,Z1132,Z1132⟩,Z1800,Z2412⟩,⟨⟨(R u70 Z673 70),Z3566,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1348 u59 59),Z4030,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u70 Z1940 70),Z2610⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z2805 u120 120),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z896,Z3762,Z896,Z896⟩,⟨(R u96 Z1520 96),Z4133,(R u96 Z1520 96),(R u96 Z1520 96)⟩,(R (R (R Z2194 u41 41) u44 44) u59 59)⟩,⟨⟨Z437,(R (R Z3235 u61 61) u64 64),Z437,Z437⟩,⟨Z1022,Z3904,Z1022,Z1022⟩,Z1698,Z2343⟩,⟨⟨Z564,Z3432,Z564,Z564⟩,⟨(R Z1184 u32 32),Z3976,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1834,Z2432⟩,⟨⟨Z709,Z3591,Z709,Z709⟩,⟨Z1403,Z4048,Z1403,Z1403⟩,(R u7 Z1974 7),Z2676⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2712,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u96 Z777 96),Z3645,(R u96 Z777 96),(R u96 Z777 96)⟩,⟨Z1428,Z4071,Z1428,Z1428⟩,Z2022⟩,⟨⟨(R u7 Z296 7),Z2845,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z933,Z3805,Z933,Z933⟩,⟨(R u96 Z1563 96),Z4157,(R u96 Z1563 96),(R u96 Z1563 96)⟩,Z2261⟩,⟨⟨Z480,Z3319,Z480,Z480⟩,⟨(R u6 Z1069 6),Z3926,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1743,Z2376⟩,⟨⟨Z609,Z3491,Z609,Z609⟩,⟨Z1277,Z3998,Z1277,Z1277⟩,(R Z1874 u5 5),(R u57 Z2496 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2753,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u65 Z824 65),Z3689,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1462,Z4102,Z1462,Z1462⟩,(R u121 (R u105 Z2100 105) 121)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u56 (R Z2882 u52 52) 56),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z963,Z3841,Z963,Z963⟩,(R u128 (R u96 Z1617 96) 128),Z2285⟩,⟨⟨Z510,Z3352,Z510,Z510⟩,⟨Z1105,Z3944,Z1105,Z1105⟩,Z1774,Z2394⟩,⟨⟨(R u6 Z644 6),Z3522,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1321 u122 122),Z4016,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1909 6),(R (R Z2567 u52 52) u58 58)⟩⟩,⟨⟨⟨Z161,Z2771,Z161,Z161⟩,⟨Z873,Z3735,Z873,Z873⟩,⟨(R Z1505 u32 32),(R Z4120 u60 60),(R Z1505 u32 32),(R Z1505 u32 32)⟩,(R u105 Z2147 105)⟩,⟨⟨(R u105 (R u65 Z403 65) 105),(R (R Z3182 u61 61) u64 64),(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨Z999,Z3884,Z999,Z999⟩,(R u1 Z1656 1),Z2330⟩,⟨⟨Z538,Z3405,Z538,Z538⟩,⟨(R u71 Z1148 71),Z3962,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1822 u52 52),Z2416⟩,⟨⟨Z682,Z3572,Z682,Z682⟩,⟨(R (R Z1371 u89 89) u123 123),Z4034,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u70 Z1947 70),(R (R Z2618 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u56 Z2809 56),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z900,Z3769,Z900,Z900⟩,⟨Z1526,Z4138,Z1526,Z1526⟩,(R u105 Z2200 105)⟩,⟨⟨Z450,(R u128 Z3246 128),Z450,Z450⟩,⟨Z1034,Z3908,Z1034,Z1034⟩,Z1707,Z2351⟩,⟨⟨Z574,Z3437,Z574,Z574⟩,⟨(R Z1212 u120 120),Z3980,(R Z1212 u120 120),(R Z1212 u120 120)⟩,Z1840,Z2437⟩,⟨⟨(R u71 Z721 71),Z3598,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u96 Z1407 96),Z4053,(R u96 Z1407 96),(R u96 Z1407 96)⟩,Z1979,Z2683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2724 u61 61),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z787,Z3654,Z787,Z787⟩,⟨Z1434,Z4076,Z1434,Z1434⟩,Z2033⟩,⟨⟨(R u71 Z302 71),Z2850,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z942,Z3826,Z942,Z942⟩,⟨(R u96 Z1567 96),(R Z4165 u60 60),(R u96 Z1567 96),(R u96 Z1567 96)⟩,Z2265⟩,⟨⟨Z487,Z3323,Z487,Z487⟩,⟨(R u6 Z1076 6),Z3930,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1747,Z2381⟩,⟨⟨Z618,Z3501,Z618,Z618⟩,⟨Z1290,Z4002,Z1290,Z1290⟩,Z1880,(R u57 Z2503 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u56 Z2757 56),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z847,Z3708,Z847,Z847⟩,⟨(R Z1478 u125 125),Z4106,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u121 (R u105 Z2107 105) 121)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u57 Z2927 57),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z976 u52 52),Z3868,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u128 (R u96 Z1623 96) 128),(R (R Z2301 u41 41) u61 61)⟩,⟨⟨Z519,Z3375,Z519,Z519⟩,⟨(R u7 Z1118 7),Z3948,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1780,Z2399⟩,⟨⟨(R u6 Z651 6),Z3543,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1333,Z4021,Z1333,Z1333⟩,(R u6 Z1920 6),Z2586⟩⟩,⟨⟨⟨Z187,Z2786,Z187,Z187⟩,⟨Z880,Z3746,Z880,Z880⟩,⟨(R u96 Z1511 96),Z4124,(R u96 Z1511 96),(R u96 Z1511 96)⟩,Z2158⟩,⟨⟨Z421,(R u128 Z3199 128),Z421,Z421⟩,⟨Z1003,Z3896,Z1003,Z1003⟩,(R u105 (R u65 Z1675 65) 105),Z2334⟩,⟨⟨(R Z551 u44 44),Z3412,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u71 Z1155 71),Z3966,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1826,Z2421⟩,⟨⟨(R u7 Z694 7),Z3578,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1375,Z4039,Z1375,Z1375⟩,Z1952,Z2639⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u56 Z2813 56),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z907,Z3776,Z907,Z907⟩,⟨Z1546,Z4142,Z1546,Z1546⟩,(R u105 Z2211 105)⟩,⟨⟨Z459,(R u128 Z3291 128),Z459,Z459⟩,⟨Z1041,Z3912,Z1041,Z1041⟩,Z1718,Z2359⟩,⟨⟨Z578,Z3445,Z578,Z578⟩,⟨(R u57 Z1226 57),Z3984,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1847,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u71 Z729 71),Z3610,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1411,Z4057,Z1411,Z1411⟩,(R u71 Z1994 71),Z2693⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2730,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z800 1),Z3661,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1442,Z4081,Z1442,Z1442⟩,Z2048⟩,⟨⟨(R u71 Z310 71),(R Z2856 u120 120),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z949,Z3830,Z949,Z949⟩,Z1572,Z2269⟩,⟨⟨Z496,Z3328,Z496,Z496⟩,⟨(R u70 Z1089 70),Z3936,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1752,Z2385⟩,⟨⟨(R Z627 u69 69),Z3509,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1294 u58 58),Z4006,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1886,Z2541⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2761,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z856,Z3715,Z856,Z856⟩,⟨Z1486,Z4111,Z1486,Z1486⟩,Z2135⟩,⟨⟨(R u1 Z373 1),(R u128 Z3097 128),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z981,Z3876,Z981,Z981⟩,(R u128 (R u96 Z1632 96) 128),(R u105 Z2307 105)⟩,⟨⟨Z525,Z3382,Z525,Z525⟩,⟨(R u7 Z1126 7),Z3952,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1794,Z2408⟩,⟨⟨(R u70 Z664 70),Z3550,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1344 u59 59),Z4025,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u6 Z1925 6),(R (R Z2592 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2797,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z889,Z3758,Z889,Z889⟩,⟨Z1516,(R Z4129 u60 60),Z1516,Z1516⟩,Z2188⟩,⟨⟨Z428,Z3231,Z428,Z428⟩,⟨Z1009,Z3900,Z1009,Z1009⟩,Z1693,Z2339⟩,⟨⟨Z555,Z3422,Z555,Z555⟩,⟨Z1164,Z3970,Z1164,Z1164⟩,Z1830,Z2427⟩,⟨⟨(R u7 Z701 7),Z3583,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1389,Z4043,Z1389,Z1389⟩,(R u7 Z1967 7),(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2818,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z919,Z3783,Z919,Z919⟩,⟨Z1552,Z4147,Z1552,Z1552⟩,Z2252⟩,⟨⟨Z468,(R u128 (R u96 Z3300 96) 128),Z468,Z468⟩,⟨(R Z1051 u69 69),Z3918,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1725,Z2363⟩,⟨⟨Z586,Z3465,Z586,Z586⟩,⟨(R u57 Z1234 57),Z3988,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1851,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z739,Z3620,Z739,Z739⟩,⟨Z1415,Z4062,Z1415,Z1415⟩,(R u71 Z2002 71),(R Z2698 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2704,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z769,Z3641,Z769,Z769⟩,⟨(R u96 Z1420 96),Z4068,(R u96 Z1420 96),(R u96 Z1420 96)⟩,Z2016⟩,⟨⟨(R u7 Z287 7),Z2824,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z928,Z3791,Z928,Z928⟩,⟨(R Z1559 u32 32),Z4153,(R Z1559 u32 32),(R Z1559 u32 32)⟩,Z2258⟩,⟨⟨Z474,(R u128 (R Z3311 u120 120) 128),Z474,Z474⟩,⟨(R u6 Z1063 6),Z3923,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1736,Z2371⟩,⟨⟨(R Z601 u5 5),Z3473,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1271,Z3995,Z1271,Z1271⟩,Z1863,Z2483⟩⟩,⟨⟨⟨Z35,(R Z2750 u125 125),Z35,Z35⟩,⟨(R u1 Z809 1),Z3670,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨(R Z1454 u61 61),(R Z4087 u60 60),(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u121 (R u105 Z2093 105) 121)⟩,⟨⟨Z315,(R u56 Z2875 56),Z315,Z315⟩,⟨Z956,Z3837,Z956,Z956⟩,Z1579,Z2276⟩,⟨⟨Z504,Z3339,Z504,Z504⟩,⟨(R u70 Z1100 70),Z3941,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1769,Z2390⟩,⟨⟨(R u6 Z638 6),Z3517,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4013,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R Z1900 u69 69),(R (R Z2563 u52 52) u58 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u56 Z2767 56),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z868,Z3722,Z868,Z868⟩,⟨Z1499,Z4116,Z1499,Z1499⟩,(R (R Z2142 u41 41) u58 58)⟩,⟨⟨(R Z391 u41 41),(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z391 u41 41),(R Z391 u41 41)⟩,⟨Z990,Z3881,Z990,Z990⟩,(R u1 Z1647 1),(R u105 Z2320 105)⟩,⟨⟨Z530,Z3390,Z530,Z530⟩,⟨(R u71 Z1139 71),Z3959,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1803,Z2413⟩,⟨⟨(R u70 Z676 70),Z3568,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1356,Z4031,Z1356,Z1356⟩,(R u70 Z1941 70),Z2613⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2806,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z897,Z3763,Z897,Z897⟩,⟨(R u96 Z1522 96),Z4134,(R u96 Z1522 96),(R u96 Z1522 96)⟩,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨Z440,(R (R Z3236 u59 59) u64 64),Z440,Z440⟩,⟨(R Z1025 u5 5),Z3905,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1701,Z2345⟩,⟨⟨Z566,Z3433,Z566,Z566⟩,⟨(R u96 Z1191 96),Z3977,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1836,Z2433⟩,⟨⟨(R u71 Z714 71),Z3593,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1404,Z4049,Z1404,Z1404⟩,(R u7 Z1976 7),Z2677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2713,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z778,Z3651,Z778,Z778⟩,⟨Z1430,Z4072,Z1430,Z1430⟩,(R u56 Z2023 56)⟩,⟨⟨(R u7 Z297 7),Z2846,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z935,Z3806,Z935,Z935⟩,⟨(R u96 Z1564 96),(R Z4159 u60 60),(R u96 Z1564 96),(R u96 Z1564 96)⟩,Z2262⟩,⟨⟨Z481,Z3320,Z481,Z481⟩,⟨(R u6 Z1071 6),Z3927,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1744,Z2377⟩,⟨⟨Z610,Z3495,Z610,Z610⟩,⟨Z1280,Z3999,Z1280,Z1280⟩,(R Z1875 u5 5),(R u57 Z2497 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u56 Z2754 56),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u65 Z830 65),Z3690,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1468,Z4103,Z1468,Z1468⟩,(R u121 (R u105 Z2102 105) 121)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R u56 Z2883 56) u64 64),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z973 u52 52),Z3854,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u96 Z1618 96),(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z512,Z3353,Z512,Z512⟩,⟨Z1110,Z3945,Z1110,Z1110⟩,Z1775,Z2395⟩,⟨⟨(R u6 Z647 6),Z3524,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1322,Z4017,Z1322,Z1322⟩,(R u6 Z1912 6),Z2579⟩⟩,⟨⟨⟨Z162,Z2778,Z162,Z162⟩,⟨Z875,Z3737,Z875,Z875⟩,⟨(R u96 Z1508 96),Z4121,(R u96 Z1508 96),(R u96 Z1508 96)⟩,(R u105 Z2148 105)⟩,⟨⟨(R u65 Z405 65),(R (R Z3183 u58 58) u61 61),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1000,Z3885,Z1000,Z1000⟩,(R u1 Z1659 1),Z2331⟩,⟨⟨Z541,Z3407,Z541,Z541⟩,⟨(R u71 Z1150 71),Z3963,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1823 u44 44) u52 52),Z2418⟩,⟨⟨Z686,Z3574,Z686,Z686⟩,⟨(R (R Z1372 u89 89) u123 123),Z4036,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u70 Z1949 70),(R (R Z2619 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u56 Z2810 56),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z902,Z3773,Z902,Z902⟩,⟨Z1532,Z4139,Z1532,Z1532⟩,Z2203⟩,⟨⟨Z451,(R u128 Z3247 128),Z451,Z451⟩,⟨Z1035,Z3909,Z1035,Z1035⟩,Z1710,Z2354⟩,⟨⟨Z575,Z3439,Z575,Z575⟩,⟨(R u57 Z1220 57),Z3981,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1841,Z2439⟩,⟨⟨(R u71 Z723 71),Z3599,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u96 Z1408 96),Z4054,(R u96 Z1408 96),(R u96 Z1408 96)⟩,(R u71 Z1988 71),Z2687⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2725 u61 61),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z792,Z3656,Z792,Z792⟩,⟨Z1436,Z4078,Z1436,Z1436⟩,Z2038⟩,⟨⟨(R u71 Z303 71),(R Z2853 u120 120),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z945,Z3827,Z945,Z945⟩,⟨(R u96 Z1569 96),(R Z4166 u60 60),(R u96 Z1569 96),(R u96 Z1569 96)⟩,Z2266⟩,⟨⟨Z490,Z3324,Z490,Z490⟩,⟨(R u6 Z1077 6),(R Z3933 u60 60),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1748,Z2382⟩,⟨⟨Z619,Z3503,Z619,Z619⟩,⟨(R Z1291 u58 58),Z4003,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1881,(R u57 Z2505 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2758,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z849,Z3710,Z849,Z849⟩,⟨(R (R Z1479 u89 89) u125 125),Z4107,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R u121 (R u105 Z2109 105) 121)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z977 u52 52),Z3873,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u128 (R u96 Z1626 96) 128),(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z521,Z3376,Z521,Z521⟩,⟨(R u7 Z1120 7),Z3949,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1784,Z2401⟩,⟨⟨(R u6 Z653 6),Z3545,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1334,Z4022,Z1334,Z1334⟩,(R u6 Z1921 6),(R (R Z2588 u113 113) u122 122)⟩⟩,⟨⟨⟨Z188,Z2787,Z188,Z188⟩,⟨Z882,Z3754,Z882,Z882⟩,⟨Z1512,Z4125,Z1512,Z1512⟩,Z2161⟩,⟨⟨Z424,(R u128 Z3200 128),Z424,Z424⟩,⟨Z1004,Z3897,Z1004,Z1004⟩,(R u65 Z1679 65),Z2335⟩,⟨⟨(R Z552 u44 44),Z3413,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u71 Z1156 71),Z3967,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1827,Z2422⟩,⟨⟨(R u7 Z695 7),Z3579,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1377,Z4040,Z1377,Z1377⟩,Z1958,(R (R Z2641 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u56 Z2814 56),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z911,Z3778,Z911,Z911⟩,⟨Z1547,(R Z4144 u60 60),Z1547,Z1547⟩,Z2214⟩,⟨⟨Z460,(R u128 (R u96 Z3294 96) 128),Z460,Z460⟩,⟨Z1043,Z3915,Z1043,Z1043⟩,Z1720,Z2360⟩,⟨⟨Z579,Z3446,Z579,Z579⟩,⟨(R u57 Z1229 57),Z3985,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1848,(R Z2457 u44 44)⟩,⟨⟨(R u71 Z730 71),Z3611,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u96 Z1412 96),Z4058,(R u96 Z1412 96),(R u96 Z1412 96)⟩,(R u71 Z1997 71),(R Z2694 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2736,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z802 1),Z3663,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1445,Z4082,Z1445,Z1445⟩,(R Z2060 u120 120)⟩,⟨⟨(R u71 Z311 71),(R Z2857 u120 120),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z950,Z3831,Z950,Z950⟩,Z1573,Z2270⟩,⟨⟨Z498,Z3331,Z498,Z498⟩,⟨(R u70 Z1091 70),Z3937,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1754,Z2386⟩,⟨⟨(R Z628 u69 69),Z3510,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1295 u58 58),(R Z4009 u60 60),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1889,Z2547⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2762,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z858,Z3716,Z858,Z858⟩,⟨Z1487,Z4112,Z1487,Z1487⟩,(R (R (R Z2138 u41 41) u44 44) u58 58)⟩,⟨⟨(R u1 Z376 1),Z3098,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z983,Z3877,Z983,Z983⟩,(R u128 (R u96 Z1633 96) 128),(R u105 Z2309 105)⟩,⟨⟨Z526,Z3384,Z526,Z526⟩,⟨(R u7 Z1127 7),Z3955,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1796,Z2409⟩,⟨⟨(R u70 Z667 70),Z3559,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1345 u59 59),Z4026,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1926,(R Z2593 u122 122)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z2800 u120 120),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z892,Z3759,Z892,Z892⟩,⟨Z1517,Z4130,Z1517,Z1517⟩,(R (R (R Z2191 u41 41) u44 44) u59 59)⟩,⟨⟨Z431,(R (R (R Z3232 u59 59) u61 61) u64 64),Z431,Z431⟩,⟨Z1013,Z3901,Z1013,Z1013⟩,Z1694,Z2340⟩,⟨⟨Z556,Z3424,Z556,Z556⟩,⟨(R u56 Z1167 56),(R Z3973 u60 60),(R u56 Z1167 56),(R u56 Z1167 56)⟩,Z1831,Z2429⟩,⟨⟨(R u7 Z703 7),Z3585,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R (R Z1398 u32 32) u60 60),(R Z4045 u60 60),(R (R Z1398 u32 32) u60 60),(R (R Z1398 u32 32) u60 60)⟩,(R u7 Z1968 7),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2819,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z921,Z3784,Z921,Z921⟩,⟨Z1553,Z4148,Z1553,Z1553⟩,Z2254⟩,⟨⟨Z469,(R u128 Z3302 128),Z469,Z469⟩,⟨(R Z1053 u69 69),Z3919,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1727,Z2365⟩,⟨⟨Z590,Z3469,Z590,Z590⟩,⟨(R u57 Z1235 57),Z3991,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1852,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z746,Z3632,Z746,Z746⟩,⟨Z1416,Z4063,Z1416,Z1416⟩,(R u71 Z2003 71),(R Z2699 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2706,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 Z771 96),Z3642,(R u96 Z771 96),(R u96 Z771 96)⟩,⟨Z1421,Z4069,Z1421,Z1421⟩,(R u56 Z2017 56)⟩,⟨⟨(R u7 Z292 7),Z2843,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z929,Z3801,Z929,Z929⟩,⟨(R u96 Z1561 96),(R Z4155 u60 60),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2259⟩,⟨⟨Z477,Z3317,Z477,Z477⟩,⟨(R u6 Z1065 6),Z3924,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1741,Z2372⟩,⟨⟨(R Z602 u5 5),Z3488,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1274,Z3996,Z1274,Z1274⟩,Z1866,(R u57 Z2490 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z2751 u113 113) u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u1 Z811 1),Z3675,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1456,Z4088,Z1456,Z1456⟩,(R u121 (R u105 Z2096 105) 121)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z957,Z3839,Z957,Z957⟩,Z1586,Z2278⟩,⟨⟨Z506,Z3341,Z506,Z506⟩,⟨(R u70 Z1102 70),Z3942,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1772,Z2392⟩,⟨⟨(R u6 Z641 6),Z3519,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4014,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R Z1901 u69 69),(R (R Z2565 u52 52) u58 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u56 Z2768 56),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z870,Z3724,Z870,Z870⟩,⟨Z1500,Z4117,Z1500,Z1500⟩,(R (R Z2143 u44 44) u58 58)⟩,⟨⟨(R u65 Z396 65),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z996,Z3882,Z996,Z996⟩,(R u1 Z1650 1),(R Z2326 u125 125)⟩,⟨⟨Z532,Z3401,Z532,Z532⟩,⟨(R u71 Z1142 71),Z3960,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1820 u44 44) u52 52),Z2414⟩,⟨⟨(R u70 Z677 70),Z3569,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1365,Z4032,Z1365,Z1365⟩,(R u70 Z1944 70),(R (R Z2615 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u56 Z2807 56),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z898,Z3765,Z898,Z898⟩,⟨(R u96 Z1523 96),Z4135,(R u96 Z1523 96),(R u96 Z1523 96)⟩,(R (R Z2196 u41 41) u59 59)⟩,⟨⟨Z443,(R (R Z3237 u59 59) u61 61),Z443,Z443⟩,⟨(R Z1027 u5 5),Z3906,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1704,Z2346⟩,⟨⟨Z567,Z3434,Z567,Z567⟩,⟨(R u96 Z1194 96),Z3978,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1837,Z2434⟩,⟨⟨(R u71 Z717 71),Z3595,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1405,Z4051,Z1405,Z1405⟩,(R u7 Z1977 7),Z2681⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2721 u61 61),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u96 Z781 96),Z3652,(R u96 Z781 96),(R u96 Z781 96)⟩,⟨Z1431,(R Z4074 u60 60),Z1431,Z1431⟩,(R u56 Z2025 56)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2847,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z937,Z3816,Z937,Z937⟩,⟨(R u96 Z1565 96),Z4160,(R u96 Z1565 96),(R u96 Z1565 96)⟩,Z2263⟩,⟨⟨Z484,Z3321,Z484,Z484⟩,⟨(R u6 Z1073 6),Z3928,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1745,Z2378⟩,⟨⟨Z612,Z3498,Z612,Z612⟩,⟨Z1281,Z4000,Z1281,Z1281⟩,(R Z1878 u5 5),(R u57 Z2499 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u56 Z2755 56),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z840 u89 89) u113 113),Z3696,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4104,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R u121 (R u105 Z2104 105) 121)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R u56 (R Z2884 u52 52) 56) u64 64),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z974 u52 52),Z3861,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u128 (R u96 Z1620 96) 128),(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z513,Z3372,Z513,Z513⟩,⟨(R u7 Z1113 7),Z3946,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1777,Z2396⟩,⟨⟨(R u6 Z648 6),Z3531,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1327,Z4018,Z1327,Z1327⟩,(R u6 Z1915 6),Z2580⟩⟩,⟨⟨⟨Z163,Z2784,Z163,Z163⟩,⟨Z876,Z3739,Z876,Z876⟩,⟨(R u96 Z1509 96),Z4122,(R u96 Z1509 96),(R u96 Z1509 96)⟩,(R u105 Z2150 105)⟩,⟨⟨(R u105 (R u65 Z409 65) 105),(R (R Z3184 u58 58) u64 64),(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨Z1001,Z3886,Z1001,Z1001⟩,(R u65 Z1670 65),Z2332⟩,⟨⟨(R Z549 u44 44),Z3408,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u71 Z1152 71),Z3964,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1824 u44 44) u52 52),Z2419⟩,⟨⟨(R u7 Z688 7),Z3575,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1373 u123 123),Z4037,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1950 70),Z2627⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u56 Z2811 56),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z903,Z3774,Z903,Z903⟩,⟨Z1534,Z4140,Z1534,Z1534⟩,Z2205⟩,⟨⟨Z453,Z3257,Z453,Z453⟩,⟨Z1037,Z3910,Z1037,Z1037⟩,Z1715,Z2356⟩,⟨⟨Z576,Z3441,Z576,Z576⟩,⟨(R u57 Z1223 57),Z3982,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1842,Z2444⟩,⟨⟨(R u71 Z726 71),Z3602,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1409,Z4055,Z1409,Z1409⟩,(R u71 Z1991 71),Z2688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2726 u61 61),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z795 1),Z3658,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1439,Z4079,Z1439,Z1439⟩,Z2039⟩,⟨⟨(R u71 Z308 71),(R Z2854 u120 120),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z947,Z3828,Z947,Z947⟩,⟨(R u96 Z1570 96),Z4167,(R u96 Z1570 96),(R u96 Z1570 96)⟩,Z2267⟩,⟨⟨Z493,Z3325,Z493,Z493⟩,⟨Z1079,(R Z3934 u60 60),Z1079,Z1079⟩,Z1749,Z2383⟩,⟨⟨Z622,Z3505,Z622,Z622⟩,⟨(R Z1292 u58 58),Z4004,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1883,(R u57 Z2506 57)⟩⟩,⟨⟨⟨Z88,Z2759,Z88,Z88⟩,⟨Z850,Z3712,Z850,Z850⟩,⟨(R (R Z1480 u89 89) u125 125),Z4108,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R u105 Z2112 105)⟩,⟨⟨Z368,(R u128 Z3095 128),Z368,Z368⟩,⟨Z978,Z3874,Z978,Z978⟩,(R u128 (R u96 Z1628 96) 128),(R u105 Z2303 105)⟩,⟨⟨Z522,Z3378,Z522,Z522⟩,⟨(R u7 Z1122 7),Z3950,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1786,Z2404⟩,⟨⟨Z656,Z3546,Z656,Z656⟩,⟨Z1336,Z4023,Z1336,Z1336⟩,(R u6 Z1923 6),(R (R Z2589 u113 113) u122 122)⟩⟩,⟨⟨⟨Z189,Z2788,Z189,Z189⟩,⟨Z884,Z3756,Z884,Z884⟩,⟨Z1513,Z4126,Z1513,Z1513⟩,(R Z2169 u122 122)⟩,⟨⟨Z425,(R (R Z3209 u122 122) u125 125),Z425,Z425⟩,⟨Z1005,Z3898,Z1005,Z1005⟩,(R u105 (R u65 Z1681 65) 105),Z2336⟩,⟨⟨(R Z553 u44 44),Z3415,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1158,Z3968,Z1158,Z1158⟩,Z1828,Z2424⟩,⟨⟨(R u7 Z697 7),Z3581,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1378,Z4041,Z1378,Z1378⟩,(R u7 Z1962 7),(R (R Z2642 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u56 Z2815 56),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z913,Z3780,Z913,Z913⟩,⟨Z1549,Z4145,Z1549,Z1549⟩,(R Z2221 u123 123)⟩,⟨⟨Z463,(R u128 Z3296 128),Z463,Z463⟩,⟨Z1045,Z3916,Z1045,Z1045⟩,Z1721,Z2361⟩,⟨⟨Z580,Z3456,Z580,Z580⟩,⟨(R u57 Z1231 57),Z3986,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1849,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u71 Z732 71),Z3612,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u96 Z1413 96),(R Z4060 u60 60),(R u96 Z1413 96),(R u96 Z1413 96)⟩,(R u71 Z1999 71),(R Z2695 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2742,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z804 1),Z3665,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R Z1450 u61 61),Z4083,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R Z2061 u120 120)⟩,⟨⟨(R u71 Z312 71),(R u56 Z2862 56),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z951,Z3832,Z951,Z951⟩,Z1575,Z2271⟩,⟨⟨Z500,Z3333,Z500,Z500⟩,⟨(R u70 Z1093 70),Z3938,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1760,Z2387⟩,⟨⟨(R Z631 u69 69),Z3512,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1309,(R Z4010 u60 60),Z1309,Z1309⟩,Z1890,Z2548⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u56 Z2764 56),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z860,Z3718,Z860,Z860⟩,⟨Z1488,Z4113,Z1488,Z1488⟩,(R (R Z2139 u41 41) u44 44)⟩,⟨⟨(R u1 Z379 1),(R (R Z3102 u122 122) u123 123),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z984,Z3878,Z984,Z984⟩,(R u96 Z1634 96),Z2311⟩,⟨⟨Z527,Z3385,Z527,Z527⟩,⟨(R u7 Z1129 7),Z3956,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1798,Z2410⟩,⟨⟨(R u70 Z668 70),Z3563,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1346 u59 59),Z4027,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1935 70),Z2594⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z2801 u120 120),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z894,Z3760,Z894,Z894⟩,⟨(R u96 Z1518 96),Z4131,(R u96 Z1518 96),(R u96 Z1518 96)⟩,(R (R Z2192 u41 41) u44 44)⟩,⟨⟨Z433,(R (R (R Z3233 u59 59) u61 61) u64 64),Z433,Z433⟩,⟨Z1015,Z3902,Z1015,Z1015⟩,Z1695,Z2341⟩,⟨⟨Z557,Z3425,Z557,Z557⟩,⟨(R u56 Z1170 56),(R Z3974 u60 60),(R u56 Z1170 56),(R u56 Z1170 56)⟩,Z1832,Z2430⟩,⟨⟨(R u7 Z704 7),Z3586,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R (R Z1400 u32 32) u60 60),Z4046,(R (R Z1400 u32 32) u60 60),(R (R Z1400 u32 32) u60 60)⟩,(R u7 Z1971 7),(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2820,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z924,Z3786,Z924,Z924⟩,⟨(R Z1555 u32 32),(R Z4150 u60 60),(R Z1555 u32 32),(R Z1555 u32 32)⟩,Z2255⟩,⟨⟨Z471,(R u128 (R u96 Z3303 96) 128),Z471,Z471⟩,⟨(R Z1054 u69 69),Z3920,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1730,Z2366⟩,⟨⟨Z592,Z3470,Z592,Z592⟩,⟨Z1237,Z3992,Z1237,Z1237⟩,Z1857,(R u128 Z2475 128)⟩,⟨⟨Z752,Z3633,Z752,Z752⟩,⟨Z1417,Z4065,Z1417,Z1417⟩,(R u71 Z2004 71),Z2700⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2707,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u96 Z775 96),Z3644,(R u96 Z775 96),(R u96 Z775 96)⟩,⟨Z1425,Z4070,Z1425,Z1425⟩,(R u56 Z2019 56)⟩,⟨⟨(R u7 Z295 7),Z2844,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z931,Z3803,Z931,Z931⟩,⟨(R u96 Z1562 96),Z4156,(R u96 Z1562 96),(R u96 Z1562 96)⟩,Z2260⟩,⟨⟨Z478,Z3318,Z478,Z478⟩,⟨(R u6 Z1067 6),Z3925,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1742,Z2374⟩,⟨⟨(R Z604 u5 5),Z3489,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1275,Z3997,Z1275,Z1275⟩,Z1869,(R u57 Z2493 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z2752 u113 113) u125 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u65 Z821 65),Z3684,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1457,Z4089,Z1457,Z1457⟩,(R u121 (R u105 Z2098 105) 121)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z962,Z3840,Z962,Z962⟩,(R u96 Z1614 96),Z2280⟩,⟨⟨Z507,Z3351,Z507,Z507⟩,⟨(R u70 Z1103 70),Z3943,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1773,Z2393⟩,⟨⟨(R u6 Z642 6),Z3521,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4015,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1905,(R Z2566 u58 58)⟩⟩,⟨⟨⟨Z141,Z2770,Z141,Z141⟩,⟨Z872,Z3733,Z872,Z872⟩,⟨(R Z1502 u32 32),Z4118,(R Z1502 u32 32),(R Z1502 u32 32)⟩,(R u105 Z2145 105)⟩,⟨⟨(R u65 Z399 65),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z998,Z3883,Z998,Z998⟩,(R u1 Z1653 1),Z2329⟩,⟨⟨Z533,Z3403,Z533,Z533⟩,⟨(R u71 Z1146 71),Z3961,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1821 u44 44),Z2415⟩,⟨⟨(R u70 Z679 70),Z3570,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4033,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1946 70),(R (R Z2616 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u56 Z2808 56),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z899,Z3767,Z899,Z899⟩,⟨Z1525,(R Z4137 u60 60),Z1525,Z1525⟩,(R u105 Z2198 105)⟩,⟨⟨Z448,(R u128 Z3245 128),Z448,Z448⟩,⟨Z1032,Z3907,Z1032,Z1032⟩,Z1705,Z2348⟩,⟨⟨Z569,Z3436,Z569,Z569⟩,⟨(R u96 Z1200 96),Z3979,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1839,Z2435⟩,⟨⟨(R u71 Z720 71),Z3596,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u96 Z1406 96),Z4052,(R u96 Z1406 96),(R u96 Z1406 96)⟩,(R u7 Z1978 7),Z2682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2722 u61 61),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z784 96),Z3653,(R u96 Z784 96),(R u96 Z784 96)⟩,⟨Z1433,Z4075,Z1433,Z1433⟩,(R u56 Z2028 56)⟩,⟨⟨(R u71 Z301 71),Z2849,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z939,Z3823,Z939,Z939⟩,⟨(R u96 Z1566 96),Z4161,(R u96 Z1566 96),(R u96 Z1566 96)⟩,Z2264⟩,⟨⟨Z486,Z3322,Z486,Z486⟩,⟨(R u6 Z1074 6),Z3929,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1746,Z2379⟩,⟨⟨Z616,Z3500,Z616,Z616⟩,⟨Z1283,Z4001,Z1283,Z1283⟩,Z1879,(R u57 Z2502 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u56 Z2756 56),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z845,Z3707,Z845,Z845⟩,⟨(R (R Z1477 u89 89) u125 125),Z4105,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R u121 (R u105 Z2106 105) 121)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R u56 (R Z2885 u52 52) 56) u64 64),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z975 u52 52),Z3866,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u128 (R u96 Z1622 96) 128),(R Z2300 u61 61)⟩,⟨⟨Z516,Z3373,Z516,Z516⟩,⟨(R u7 Z1116 7),Z3947,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1778,Z2398⟩,⟨⟨(R u6 Z650 6),Z3534,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1328,Z4020,Z1328,Z1328⟩,(R u6 Z1918 6),Z2583⟩⟩,⟨⟨⟨Z164,Z2785,Z164,Z164⟩,⟨Z878,Z3741,Z878,Z878⟩,⟨(R u96 Z1510 96),Z4123,(R u96 Z1510 96),(R u96 Z1510 96)⟩,(R u105 Z2152 105)⟩,⟨⟨(R u105 (R u65 Z412 65) 105),(R u128 Z3198 128),(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨Z1002,Z3895,Z1002,Z1002⟩,(R u65 Z1673 65),Z2333⟩,⟨⟨(R Z550 u44 44),Z3410,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u71 Z1153 71),Z3965,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1825 u44 44) u52 52),Z2420⟩,⟨⟨(R u7 Z691 7),Z3577,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4038,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u70 Z1951 70),Z2630⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u56 Z2812 56),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z905,Z3775,Z905,Z905⟩,⟨Z1545,Z4141,Z1545,Z1545⟩,(R u105 Z2209 105)⟩,⟨⟨Z457,(R (R Z3263 u123 123) u125 125),Z457,Z457⟩,⟨Z1039,Z3911,Z1039,Z1039⟩,Z1716,Z2357⟩,⟨⟨Z577,Z3443,Z577,Z577⟩,⟨(R u57 Z1225 57),Z3983,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1846,Z2450⟩,⟨⟨(R u71 Z727 71),Z3606,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1410,Z4056,Z1410,Z1410⟩,(R u71 Z1993 71),Z2689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2729,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z798 1),Z3660,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1440,Z4080,Z1440,Z1440⟩,Z2042⟩,⟨⟨(R u71 Z309 71),(R Z2855 u120 120),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z948,Z3829,Z948,Z948⟩,Z1571,Z2268⟩,⟨⟨Z495,Z3327,Z495,Z495⟩,⟨(R u70 Z1086 70),Z3935,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1751,Z2384⟩,⟨⟨Z625,Z3508,Z625,Z625⟩,⟨(R Z1293 u58 58),Z4005,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1884,Z2511⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2760,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z854,Z3713,Z854,Z854⟩,⟨Z1481,(R Z4110 u60 60),Z1481,Z1481⟩,Z2117⟩,⟨⟨(R u1 Z370 1),(R u128 Z3096 128),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z980,Z3875,Z980,Z980⟩,(R u128 (R u96 Z1629 96) 128),Z2304⟩,⟨⟨Z524,Z3380,Z524,Z524⟩,⟨(R u7 Z1124 7),Z3951,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1789,Z2407⟩,⟨⟨(R u70 Z661 70),Z3547,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1339,Z4024,Z1339,Z1339⟩,(R u6 Z1924 6),(R (R Z2591 u113 113) u122 122)⟩⟩,⟨⟨⟨Z190,Z2796,Z190,Z190⟩,⟨Z886,Z3757,Z886,Z886⟩,⟨Z1514,Z4127,Z1514,Z1514⟩,Z2170⟩,⟨⟨Z427,Z3211,Z427,Z427⟩,⟨Z1006,Z3899,Z1006,Z1006⟩,(R u105 (R u65 Z1684 65) 105),Z2337⟩,⟨⟨Z554,Z3417,Z554,Z554⟩,⟨Z1163,Z3969,Z1163,Z1163⟩,Z1829,Z2425⟩,⟨⟨(R u7 Z700 7),Z3582,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1383,Z4042,Z1383,Z1383⟩,(R u7 Z1965 7),(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2817,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z916,Z3782,Z916,Z916⟩,⟨Z1550,Z4146,Z1550,Z1550⟩,Z2250⟩,⟨⟨Z466,(R u128 (R u96 Z3297 96) 128),Z466,Z466⟩,⟨Z1048,Z3917,Z1048,Z1048⟩,Z1722,Z2362⟩,⟨⟨Z584,Z3463,Z584,Z584⟩,⟨(R u57 Z1232 57),Z3987,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1850,(R Z2459 u64 64)⟩,⟨⟨Z735,Z3613,Z735,Z735⟩,⟨(R u96 Z1414 96),Z4061,(R u96 Z1414 96),(R u96 Z1414 96)⟩,(R u71 Z2000 71),(R Z2696 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z2747 u113 113) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z806 1),Z3666,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R Z1451 u61 61),Z4084,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R Z2062 u120 120)⟩,⟨⟨(R u71 Z313 71),(R u56 Z2863 56),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z952,Z3833,Z952,Z952⟩,Z1576,Z2272⟩,⟨⟨Z501,Z3335,Z501,Z501⟩,⟨(R u70 Z1095 70),Z3939,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1763,Z2388⟩,⟨⟨Z633,Z3514,Z633,Z633⟩,⟨Z1312,Z4011,Z1312,Z1312⟩,Z1892,Z2551⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u56 Z2765 56),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z863,Z3719,Z863,Z863⟩,⟨Z1490,Z4114,Z1490,Z1490⟩,(R (R (R Z2140 u41 41) u44 44) u58 58)⟩,⟨⟨(R u1 Z382 1),Z3158,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z986,Z3879,Z986,Z986⟩,Z1640,(R u105 Z2313 105)⟩,⟨⟨Z528,Z3386,Z528,Z528⟩,⟨(R u7 Z1130 7),Z3957,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1799,Z2411⟩,⟨⟨(R u70 Z670 70),Z3564,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1347 u59 59),(R Z4029 u60 60),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1938 70),Z2606⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z2803 u120 120),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z895,Z3761,Z895,Z895⟩,⟨(R u96 Z1519 96),Z4132,(R u96 Z1519 96),(R u96 Z1519 96)⟩,(R (R (R Z2193 u41 41) u44 44) u59 59)⟩,⟨⟨Z434,(R (R (R Z3234 u59 59) u61 61) u64 64),Z434,Z434⟩,⟨Z1019,Z3903,Z1019,Z1019⟩,Z1696,Z2342⟩,⟨⟨Z560,Z3427,Z560,Z560⟩,⟨(R u56 Z1176 56),Z3975,(R u56 Z1176 56),(R u56 Z1176 56)⟩,Z1833,Z2431⟩,⟨⟨(R u7 Z706 7),Z3589,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u96 Z1402 96),Z4047,(R u96 Z1402 96),(R u96 Z1402 96)⟩,(R u7 Z1973 7),Z2675⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2821,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z925,Z3787,Z925,Z925⟩,⟨(R Z1556 u32 32),Z4151,(R Z1556 u32 32),(R Z1556 u32 32)⟩,Z2256⟩,⟨⟨Z472,(R u128 (R u96 Z3306 96) 128),Z472,Z472⟩,⟨Z1057,Z3921,Z1057,Z1057⟩,Z1731,Z2368⟩,⟨⟨Z596,Z3471,Z596,Z596⟩,⟨Z1269,Z3993,Z1269,Z1269⟩,Z1858,(R u128 Z2477 128)⟩,⟨⟨(R Z760 u32 32),Z3635,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨(R u96 Z1418 96),Z4066,(R u96 Z1418 96),(R u96 Z1418 96)⟩,Z2005,Z2701⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477157 ok2477157)
