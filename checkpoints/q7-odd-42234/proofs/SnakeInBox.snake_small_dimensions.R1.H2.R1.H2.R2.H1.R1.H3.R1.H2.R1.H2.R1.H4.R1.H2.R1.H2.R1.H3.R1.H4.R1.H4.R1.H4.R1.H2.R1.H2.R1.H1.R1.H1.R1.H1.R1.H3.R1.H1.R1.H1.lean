import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2437641 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 130307900334283) (lf 286739) (lf 286739)) (node (lf 127005338427555) (lf 3342663) (lf 127005338427555) (lf 127005338427555)) (lf 855787295844221098) (lf 7449731147)) (node (node (lf 117108525670547) (lf 61030076833871) (lf 117108525670547) (lf 117108525670547)) (node (lf 7315234859) (lf 128654940913716) (lf 7315234859) (lf 7315234859)) (lf 96114251527134608856825886) (lf 122060287819926)) (node (node (lf 102815008776339) (lf 6577340466) (lf 102815008776339) (lf 102815008776339)) (node (lf 1080969475564880044) (lf 128658162139236) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 1613893) (lf 1576329145188204574)) (node (node (lf 1335331) (lf 3326211) (lf 1335331) (lf 1335331)) (lf 105015642742935) (lf 128106595147913) (lf 135805726957799))) (node (node (node (lf 368669) (lf 68726792478821) (lf 368669) (lf 368669)) (node (lf 97318121824421) (lf 3318163) (lf 97318121824421) (lf 97318121824421)) (lf 35738221977629) (lf 62127843434569)) (node (node (lf 1252030385236402194) (lf 140203907735759) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 15906349229) (lf 105565599039546) (lf 15906349229) (lf 15906349229)) (lf 140200551833759) (lf 52233044189259)) (node (node (lf 4093878293) (lf 68726725247036) (lf 4093878293) (lf 4093878293)) (lf 12148170915) (lf 125907571876035) (lf 6913024035)) (node (node (lf 15235080355) (lf 3178773) (lf 15235080355) (lf 15235080355)) (lf 31339772715033) (lf 50033081294923) (lf 9076870067985174806694))) (node (node (node (lf 1204243) (lf 139104396091627) (lf 1204243) (lf 1204243)) (node (lf 6789194545579406164104) (lf 105563317338136) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 139100906021021) (lf 12470404363979179180050)) (node (node (lf 3246879172297385738248) (lf 62129856946257) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 16040468655) (lf 128655746220096) (lf 16040468655) (lf 16040468655)) (lf 141300197744829) (lf 999920078253801626)) (node (node (lf 2214846487) (lf 8523595838) (lf 2214846487) (lf 2214846487)) (lf 270246767524872212) (lf 56630151012419) (lf 59930162520101)) (node (node (lf 99517145063587) (lf 3309861) (lf 99517145063587) (lf 99517145063587)) (lf 106115288719529) (lf 981897982156300482) (lf 57731139051561))) (node (node (node (lf 801725406134829203) (lf 9298240007368016167084) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 102815948431523) (lf 119858042454056) (lf 102815948431523) (lf 102815948431523)) (lf 35738356244527) (lf 120960776315076)) (node (node (lf 7969822190145161576596) (lf 141303419347153) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11215908654132681343016) (lf 131955623329876) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 1597507) (lf 121510733455565)) (node (node (lf 12819095703) (lf 1148553160883421374) (lf 12819095703) (lf 12819095703)) (lf 34638307680295) (lf 44535120453701) (lf 130307497435301)) (node (node (lf 56627600613411) (lf 3178813) (lf 56627600613411) (lf 56627600613411)) (lf 2287666513556575436826) (lf 14832738507) (lf 1080992019110461608)))) (node (node (node (node (lf 1335443) (lf 131407411765419) (lf 1335443) (lf 1335443)) (node (lf 1035923583082487970) (lf 3342667) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 855786745484361882) (lf 14027448523)) (node (node (lf 117110136316053) (lf 69826438291535) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094009381) (lf 102266795671606) (lf 4094009381) (lf 4094009381)) (lf 140200686117051) (lf 135254830006422)) (node (node (lf 837756402579759250) (lf 16510632114) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3691421747) (lf 128658296356966) (lf 3691421747) (lf 3691421747)) (lf 46734412128323) (lf 140202699612367)) (node (node (lf 6644080675) (lf 3178765) (lf 6644080675) (lf 6644080675)) (lf 9076653869361651925142) (lf 128107668906181) (lf 128108608413863))) (node (node (node (lf 1417373) (lf 68726792478765) (lf 1417373) (lf 1417373)) (node (lf 101716705222823) (lf 3309933) (lf 101716705222823) (lf 101716705222823)) (lf 68723570810925) (lf 114912858317001)) (node (node (lf 100615985504407) (lf 131407411994799) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228259887) (lf 1523770) (lf 4228259887) (lf 4228259887)) (lf 9371810785588751483038) (lf 52232909905995)) (node (node (lf 10805813403) (lf 141304224522429) (lf 10805813403) (lf 10805813403)) (lf 12282388627) (lf 117111747322053) (lf 15504023779)) (node (node (lf 1351717) (lf 3227927) (lf 1351717) (lf 1351717)) (lf 35737953542169) (lf 12175256455500821782594) (lf 57731273498697))) (node (node (node (lf 5570207763) (lf 130307900350669) (lf 5570207763) (lf 5570207763)) (node (lf 8560118009301034123400) (lf 125354526933016) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 139101174472877) (lf 46734814781461)) (node (node (lf 84122774184073) (lf 4169459615997977296944) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819226791) (lf 116561655005256) (lf 12819226791) (lf 12819226791)) (lf 141300197728441) (lf 122060489179290)) (node (node (lf 4228112411) (lf 141304358953151) (lf 4228112411) (lf 4228112411)) (lf 103915996995733) (lf 113812943986883) (lf 486445941139456036)) (node (node (lf 125906229436579) (lf 3309863) (lf 125906229436579) (lf 125906229436579)) (lf 106115288703129) (lf 1679437) (lf 7047028777))) (node (node (node (lf 46732801122323) (lf 9298240007367613317292) (lf 46732801122323) (lf 46732801122323)) (node (lf 129204361715875) (lf 128654135607336) (lf 129204361715875) (lf 129204361715875)) (lf 35738356211743) (lf 120960574849172)) (node (node (lf 1269787) (lf 141303419314353) (lf 1269787) (lf 1269787)) (node (lf 97318524526761) (lf 125358956118106) (lf 97318524526761) (lf 97318524526761)) (lf 6644342851) (lf 139103053766813)) (node (node (lf 1318945) (lf 141304224686273) (lf 1318945) (lf 1318945)) (lf 252231819058266134) (lf 3837319124235667931144) (lf 1062975421309026468)) (node (node (lf 56628540137507) (lf 3277119) (lf 56628540137507) (lf 56628540137507)) (lf 270248416591036442) (lf 15906513101) (lf 1925227)))) (node (node (node (node (lf 1122313) (lf 1071986469458493610) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 3342673) (lf 1384489) (lf 1384489)) (lf 35738222026781) (lf 13893198023)) (node (node (lf 954862087519248530) (lf 110621361574202983892762670) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11611234469) (lf 119858981978166) (lf 11611234469) (lf 11611234469)) (lf 140200686117039) (lf 5973385241)) (node (node (lf 981886983952621714) (lf 2023655) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 3959873587) (lf 131957099724906) (lf 3959873587) (lf 3959873587)) (lf 55530505183301) (lf 1144036915530023070)) (node (node (lf 6644129827) (lf 3293453) (lf 6644129827) (lf 6644129827)) (lf 1515577) (lf 128107668906121) (lf 135805726941351))) (node (node (node (lf 385055) (lf 68727060930637) (lf 385055) (lf 385055)) (node (lf 97318121808009) (lf 3309935) (lf 97318121808009) (lf 97318121808009)) (lf 106115557187765) (lf 114912791199944)) (node (node (lf 10671546515) (lf 140203773452463) (lf 10671546515) (lf 10671546515)) (node (lf 7449468971) (lf 131953878499386) (lf 7449468971) (lf 7449468971)) (lf 35738356260913) (lf 423388948615217178)) (node (node (lf 10805813397) (lf 140754468700348) (lf 10805813397) (lf 10805813397)) (lf 1482805) (lf 954875284611965122) (lf 15772475619)) (node (node (lf 55528894275619) (lf 3244315) (lf 55528894275619) (lf 55528894275619)) (lf 3825639449) (lf 129206509478091) (lf 62129454243881))) (node (node (node (lf 5570256915) (lf 139104396091621) (lf 5570256915) (lf 5570256915)) (node (lf 58827831894059) (lf 138548666662936) (lf 58827831894059) (lf 58827831894059)) (lf 7084401006900703232156) (lf 414379549934632980)) (node (node (lf 119307280507017) (lf 141303419363565) (lf 119307280507017) (lf 119307280507017)) (node (lf 1450033) (lf 128656283091016) (lf 1450033) (lf 1450033)) (lf 141300197695649) (lf 51133398294557)) (node (node (lf 6375858207) (lf 140204310388959) (lf 6375858207) (lf 6375858207)) (lf 101716973625493) (lf 127007486189767) (lf 128108474425541)) (node (node (lf 125906229502117) (lf 3309867) (lf 125906229502117) (lf 125906229502117)) (lf 864792845495992472) (lf 5436448837) (lf 132506789404873))) (node (node (node (lf 46732801187861) (lf 62129856929871) (lf 46732801187861) (lf 46732801187861)) (node (lf 1053937981860438178) (lf 100067638165556) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 34638576148527) (lf 16577667271)) (node (node (lf 10404224882845128286226) (lf 9445818464107210014896) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 132503030849705) (lf 139652607492186) (lf 132503030849705) (lf 132503030849705)) (lf 3615931174303144902723) (lf 995415378645057692)) (node (node (lf 1297071879269629980) (lf 141304157569216) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 101717107957911) (lf 119310502125765) (lf 56631493189671)) (node (node (lf 10847144912193109418018) (lf 3195205) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 105016045559963) (lf 8707854109071898132676) (lf 59930565173291)))) (node (node (node (node (lf 110512261243017) (lf 62129722712165) (lf 110512261243017) (lf 110512261243017)) (node (lf 3837174995301750325284) (lf 3195229) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 68723570860085) (lf 16040714439)) (node (node (lf 30238650343447) (lf 132507192090799) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685025453) (lf 128655075131446) (lf 12685025453) (lf 12685025453)) (lf 140200551866551) (lf 14564270233)) (node (node (lf 6241361947) (lf 68726792364093) (lf 6241361947) (lf 6241361947)) (node (lf 3959840787) (lf 139654083887216) (lf 3959840787) (lf 3959840787)) (lf 11953940561512800755778) (lf 6778806339)) (node (node (lf 12013838499) (lf 3244303) (lf 12013838499) (lf 12013838499)) (lf 3825655861) (lf 8560262138234951729288) (lf 9076870068535266394278))) (node (node (node (lf 1433759) (lf 110016382146554406048989228) (lf 1433759) (lf 1433759)) (node (lf 128104447385737) (lf 92369177608216) (lf 128104447385737) (lf 128104447385737)) (lf 103916399665325) (lf 5704933443)) (node (node (lf 1253401) (lf 9372026984762365821102) (lf 1253401) (lf 1253401)) (node (lf 4058562945784431853606) (lf 116561118134336) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 292768064398032928) (lf 122610379350171)) (node (node (lf 14832345237) (lf 2089087) (lf 14832345237) (lf 14832345237)) (lf 270246767524986916) (lf 1026937276964864197) (lf 15772442787)) (node (node (lf 55528894341157) (lf 3277089) (lf 55528894341157) (lf 55528894341157)) (lf 3825541145) (lf 120410416439491) (lf 7584161893))) (node (node (node (lf 12013707411) (lf 139104396091565) (lf 12013707411) (lf 12013707411)) (node (lf 10994736881380318609451) (lf 102265856147496) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 9298010295745849426076) (lf 121510599237829)) (node (node (lf 119307280490633) (lf 141303419363537) (lf 119307280490633) (lf 119307280490633)) (node (lf 35737416605737) (lf 1736788) (lf 35737416605737) (lf 35737416605737)) (lf 9445602264933595545760) (lf 68725718556701)) (node (node (lf 14966595743) (lf 1153061708850118878) (lf 14966595743) (lf 14966595743)) (lf 828761849185206420) (lf 15503777987) (lf 125909316706469)) (node (node (lf 1026919682631049378) (lf 3244337) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1531963) (lf 7315497029) (lf 132506789388457))) (node (node (node (lf 86321931657363) (lf 62129856897071) (lf 86321931657363) (lf 86321931657363)) (node (lf 1417261) (lf 116560312827956) (lf 1417261) (lf 1417261)) (lf 69823216705567) (lf 14966907031)) (node (node (lf 120407194837147) (lf 9445818463007429755056) (lf 120407194837147) (lf 120407194837147)) (node (lf 132504104607917) (lf 1966192) (lf 132504104607917) (lf 132504104607917)) (lf 13624729795) (lf 1826911)) (node (node (lf 88521290514584) (lf 3219847) (lf 88521290514584) (lf 88521290514584)) (lf 101717107859607) (lf 128107132035271) (lf 495453140528185382)) (node (node (lf 100617059377319) (lf 3162439) (lf 100617059377319) (lf 100617059377319)) (lf 105015911276715) (lf 6376005711) (lf 495455339819909162))))) (node (node (node (node (node (lf 548883) (lf 130307900334251) (lf 548883) (lf 548883)) (node (lf 127005875298467) (lf 3162443) (lf 127005875298467) (lf 127005875298467)) (lf 855787295844221082) (lf 6375989319)) (node (node (lf 117110136283283) (lf 61030076833839) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288703013) (lf 131953475846196) (lf 3288703013) (lf 3288703013)) (lf 106115691405495) (lf 135254830153878)) (node (node (lf 120407194820755) (lf 2023651) (lf 120407194820755) (lf 120407194820755)) (node (lf 1080969475564880040) (lf 131956697071716) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 42336097181763) (lf 14967070927)) (node (node (lf 2617548835) (lf 3350935) (lf 2617548835) (lf 2617548835)) (lf 135802505322663) (lf 119311039013061) (lf 131407277777095))) (node (node (node (lf 630813) (lf 59930565189709) (lf 630813) (lf 630813)) (node (lf 101716168335525) (lf 3342691) (lf 101716168335525) (lf 101716168335525)) (lf 68723839311925) (lf 62127843418185)) (node (node (lf 87421443301523) (lf 140203907735727) (lf 87421443301523) (lf 87421443301523)) (node (lf 8707709976289488486564) (lf 109963645616186) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7084410014100092207262) (lf 52233044189211)) (node (node (lf 6241361941) (lf 68726725247036) (lf 6241361941) (lf 6241361941)) (lf 12148170899) (lf 117111747289283) (lf 7181459523)) (node (node (lf 12013887651) (lf 3227925) (lf 12013887651) (lf 12013887651)) (lf 3825655849) (lf 58829979623499) (lf 1908841))) (node (node (node (lf 1543675923) (lf 132507057873101) (lf 1543675923) (lf 1543675923)) (node (lf 8560118009301034123428) (lf 109961363914776) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115557138605) (lf 1744981)) (node (node (lf 3246879176145877778440) (lf 62129856946225) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 11745452199) (lf 131954281152576) (lf 11745452199) (lf 11745452199)) (lf 141300197744825) (lf 122060556427418)) (node (node (lf 4228128799) (lf 69826371108926) (lf 4228128799) (lf 4228128799)) (lf 101716973740197) (lf 1468216364308684866) (lf 55531981545509)) (node (node (lf 125905424130211) (lf 3162407) (lf 125905424130211) (lf 125905424130211)) (lf 106115288719513) (lf 1053955576194228418) (lf 7584161865))) (node (node (node (lf 1220629) (lf 8855504637150434525356) (lf 1220629) (lf 1220629)) (node (lf 129204227498147) (lf 1376296) (lf 129204227498147) (lf 129204227498147)) (lf 35738356244511) (lf 990910679573102740)) (node (node (lf 7969822186296669536392) (lf 141303419347121) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11216124826914795126824) (lf 138552693194836) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 4765294659) (lf 139103053766869)) (node (node (lf 14966579351) (lf 141304359002353) (lf 14966579351) (lf 14966579351)) (lf 30239992635415) (lf 44535120453641) (lf 1062977070778040516)) (node (node (lf 56628003282983) (lf 3195197) (lf 56628003282983) (lf 56628003282983)) (lf 279256166205636650) (lf 15906480331) (lf 1049465172316979368)))) (node (node (node (node (lf 1597587) (lf 129207851638955) (lf 1597587) (lf 1597587)) (node (lf 1035927981128999074) (lf 3178833) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 1548349) (lf 14027448519)) (node (node (lf 117110136348821) (lf 69826438291503) (lf 117110136348821) (lf 117110136348821)) (node (lf 7315234853) (lf 105565330604086) (lf 7315234853) (lf 7315234853)) (lf 106115691372719) (lf 1777753)) (node (node (lf 981871590655615122) (lf 17114783975) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3959857203) (lf 131956831289446) (lf 3959857203) (lf 3959857203)) (lf 55530505150531) (lf 140202699612319)) (node (node (lf 2886000675) (lf 3195149) (lf 2886000675) (lf 2886000675)) (lf 9076626847213796245654) (lf 128106595131529) (lf 131407143526599))) (node (node (node (lf 1679517) (lf 68727060930661) (lf 1679517) (lf 1679517)) (node (lf 128104984289447) (lf 3342701) (lf 128104984289447) (lf 128104984289447)) (lf 68723570810909) (lf 132505178595533)) (node (node (lf 10671562903) (lf 140203773485263) (lf 10671562903) (lf 10671562903)) (node (lf 7449485359) (lf 125356808634426) (lf 7449485359) (lf 7449485359)) (lf 9371810785588483047582) (lf 52232909905947)) (node (node (lf 10537361557) (lf 139104127525053) (lf 10537361557) (lf 10537361557)) (lf 12550824099) (lf 125907840344261) (lf 15772459235)) (node (node (lf 24741763391523) (lf 3277079) (lf 24741763391523) (lf 24741763391523)) (lf 4362543157) (lf 12175328513094859710530) (lf 57731273498665))) (node (node (node (lf 1812127763) (lf 130307900350637) (lf 1812127763) (lf 1812127763)) (node (lf 8560118009301034107016) (lf 126454038577176) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 139101174472861) (lf 48933972254741)) (node (node (lf 101715094462613) (lf 508967238012370992) (lf 101715094462613) (lf 101715094462613)) (node (lf 16040452263) (lf 1638472) (lf 16040452263) (lf 16040452263)) (lf 141300197728433) (lf 1810525)) (node (node (lf 6375596059) (lf 141304358887647) (lf 6375596059) (lf 6375596059)) (lf 99517816152213) (lf 13490512067) (lf 468429893160960036)) (node (node (lf 99517413531813) (lf 3162411) (lf 99517413531813) (lf 99517413531813)) (lf 101716973658265) (lf 5167996997) (lf 132506789404901))) (node (node (node (lf 29139004497941) (lf 1957999) (lf 29139004497941) (lf 29139004497941)) (node (lf 129205167055019) (lf 131952670539816) (lf 129205167055019) (lf 129205167055019)) (lf 69823350956087) (lf 14967054535)) (node (node (lf 50031738724379) (lf 132506789224625) (lf 50031738724379) (lf 50031738724379)) (node (lf 106114751783085) (lf 126458467762266) (lf 106114751783085) (lf 106114751783085)) (lf 5033746499) (lf 139103053717709)) (node (node (lf 35736342749209) (lf 141304291885296) (lf 35736342749209) (lf 35736342749209)) (lf 279253966913847318) (lf 3837319128084159971336) (lf 1062977070777794724)) (node (node (lf 56628540203047) (lf 3309887) (lf 56628540203047) (lf 56628540203047)) (lf 279255615845777434) (lf 14832738501) (lf 61030211084363)))) (node (node (node (node (lf 40134926082057) (lf 1062978719843958954) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663461) (lf 3162451) (lf 26940786663461) (lf 26940786663461)) (lf 68723839311931) (lf 14966972619)) (node (node (lf 954862087519273109) (lf 132507192090855) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12684992683) (lf 1490998) (lf 12684992683) (lf 12684992683)) (lf 140200686117023) (lf 5973286937)) (node (node (lf 1286173) (lf 16577781943) (lf 1286173) (lf 1286173)) (node (lf 3691405347) (lf 138554169589866) (lf 3691405347) (lf 3691405347)) (lf 55531042054213) (lf 1859683)) (node (node (lf 3615787041520735256611) (lf 3326221) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 35737953558581) (lf 8560262142083443769540) (lf 131407143297191))) (node (node (node (lf 647199) (lf 68727060930605) (lf 647199) (lf 647199)) (node (lf 128104984289445) (lf 3252619) (lf 128104984289445) (lf 128104984289445)) (lf 106115557187757) (lf 131955422773452)) (node (node (lf 12282159251) (lf 9372026984762366017742) (lf 12282159251) (lf 12282159251)) (node (lf 4228243495) (lf 138550948364346) (lf 4228243495) (lf 4228243495)) (lf 35738221944865) (lf 414381199000682522)) (node (node (lf 12684894365) (lf 1153060608667254972) (lf 12684894365) (lf 12684894365)) (lf 33538661834789) (lf 1026932878649893058) (lf 15504007363)) (node (node (lf 29140078370853) (lf 3277083) (lf 29140078370853) (lf 29140078370853)) (lf 35737953443865) (lf 120410282221763) (lf 7047274569))) (node (node (node (lf 3025491222364862709779) (lf 132507057823949) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 58827831861283) (lf 139648178307096) (lf 58827831861283) (lf 58827831861283)) (lf 9298023808194401697964) (lf 396363501956268052)) (node (node (lf 119309428007063) (lf 141303419363561) (lf 119309428007063) (lf 119309428007063)) (node (lf 35737416622121) (lf 131954818023496) (lf 35737416622121) (lf 35737416622121)) (lf 141300197630113) (lf 68725718605901)) (node (node (lf 10805829787) (lf 140204310388927) (lf 10805829787) (lf 10805829787)) (lf 103915996881045) (lf 15503794375) (lf 128108474425509)) (node (node (lf 810742502202319010) (lf 3326251) (lf 810742502202319010) (lf 810742502202319010)) (lf 833265998702641304) (lf 6241787981) (lf 132506789404841))) (node (node (node (lf 10182836931263069331474) (lf 62129856929839) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1053944579064430763) (lf 102266661453876) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 34638576148511) (lf 14564253847)) (node (node (lf 10404368998033204142098) (lf 8892402629997261095088) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 132504104607919) (lf 1867876) (lf 132504104607919) (lf 132504104607919)) (lf 13356277955) (lf 1135028616763703452)) (node (node (lf 106113677910173) (lf 3162371) (lf 106113677910173) (lf 106113677910173)) (lf 105015777091751) (lf 128106595147973) (lf 495453140528414790)) (node (node (lf 96218610196643) (lf 3227973) (lf 96218610196643) (lf 96218610196643)) (lf 103916399648939) (lf 1695823) (lf 61030076801067)))) (node (node (node (node (lf 11275534473) (lf 68727060930667) (lf 11275534473) (lf 11275534473)) (node (lf 3837174991453258285064) (lf 3277149) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 68723570860077) (lf 16040845519)) (node (node (lf 30238650327059) (lf 140203907735783) (lf 30238650327059) (lf 30238650327059)) (node (lf 15906250925) (lf 131953610063926) (lf 15906250925) (lf 15906250925)) (lf 140200551866543) (lf 119311307448473)) (node (node (lf 2214830101) (lf 8389492828) (lf 2214830101) (lf 2214830101)) (node (lf 92484965266054652776169490) (lf 139654889193596) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 11953940565911115702338) (lf 6778806307)) (node (node (lf 15235063971) (lf 3260687) (lf 15235063971) (lf 15235063971)) (lf 35737953558569) (lf 8560262142083443769480) (lf 8781695141208057757862))) (node (node (node (lf 1695903) (lf 110016824881924623630434348) (lf 1695903) (lf 1695903)) (node (lf 128105521225897) (lf 98966247473176) (lf 128105521225897) (lf 128105521225897)) (lf 103916399665309) (lf 5704933395)) (node (node (lf 18143619768341) (lf 9372026984762097385646) (lf 18143619768341) (lf 18143619768341)) (node (lf 11879702699) (lf 1572928) (lf 11879702699) (lf 11879702699)) (lf 292766964886405152) (lf 121510733373595)) (node (node (lf 14832607389) (lf 69826438225983) (lf 14832607389) (lf 14832607389)) (lf 270246767524986900) (lf 1630279) (lf 8634112179769926238370)) (node (node (lf 10773132750418941878306) (lf 3178789) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 106115288719541) (lf 129206509461699) (lf 62129454227497))) (node (node (node (lf 10403111059) (lf 139104127590605) (lf 10403111059) (lf 10403111059)) (node (lf 96218878664867) (lf 105564391079976) (lf 96218878664867) (lf 96218878664867)) (lf 9298023808193998979228) (lf 121510599237781)) (node (node (lf 119309428007061) (lf 141303419363505) (lf 119309428007061) (lf 119309428007061)) (node (lf 62125695672361) (lf 125358553464916) (lf 62125695672361) (lf 62125695672361)) (lf 9445602264933595480224) (lf 12839352759550854397980)) (node (node (lf 10671579287) (lf 1153061708850118846) (lf 10671579287) (lf 10671579287)) (lf 846776247694688404) (lf 15503843527) (lf 130307766132933)) (node (node (lf 1026919682631073957) (lf 3309873) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 34638710399019) (lf 7315628109) (lf 128108474212521))) (node (node (node (lf 99516071190675) (lf 69826572574799) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288703019) (lf 1474612) (lf 3288703019) (lf 3288703019)) (lf 69823216672815) (lf 16577716375)) (node (node (lf 102814874558611) (lf 811091) (lf 102814874558611) (lf 102814874558611)) (node (lf 132504104607913) (lf 2064508) (lf 132504104607913) (lf 132504104607913)) (lf 15235342531) (lf 69825364451407)) (node (node (lf 105563922088092) (lf 3227907) (lf 105563922088092) (lf 105563922088092)) (lf 135802102669479) (lf 114912455614601) (lf 495452590436827174)) (node (node (lf 127005338443943) (lf 3211591) (lf 127005338443943) (lf 127005338443943)) (lf 105015911276699) (lf 7449747535) (lf 486447590205374506))))) (node (node (node (node (node (lf 548899) (lf 130307900137643) (lf 548899) (lf 548899)) (node (lf 127005875364007) (lf 3195211) (lf 127005875364007) (lf 127005875364007)) (lf 855787295844155546) (lf 7449731143)) (node (node (lf 99516339658901) (lf 69826438324303) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094042157) (lf 138550545711156) (lf 4094042157) (lf 4094042157)) (lf 106115691405487) (lf 135254427353238)) (node (node (lf 120409073901723) (lf 2023603) (lf 120409073901723) (lf 120409073901723)) (node (lf 1080969475564863656) (lf 138553766936676) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 46734143692867) (lf 17114587355)) (node (node (lf 2885984291) (lf 3178761) (lf 2885984291) (lf 2885984291)) (lf 7010591510958326464662) (lf 128107132035269) (lf 131407277777063))) (node (node (node (lf 630829) (lf 59930565189677) (lf 630829) (lf 630829)) (node (lf 92919941079177) (lf 3178861) (lf 92919941079177) (lf 92919941079177)) (lf 68723839311917) (lf 1513254010252525640)) (node (node (lf 100615582834835) (lf 140203773485287) (lf 100615582834835) (lf 100615582834835)) (node (lf 1433647) (lf 116560715481146) (lf 1433647) (lf 1433647)) (lf 9371810785588751548590) (lf 51133398278219)) (node (node (lf 6241624093) (lf 141304224653533) (lf 6241624093) (lf 6241624093)) (lf 12550856883) (lf 125907840311491) (lf 7181459491)) (node (node (lf 15235113123) (lf 3277077) (lf 15235113123) (lf 15235113123)) (lf 3825655833) (lf 58829979639883) (lf 62129454243941))) (node (node (node (lf 1812111379) (lf 132507057873069) (lf 1812111379) (lf 1812111379)) (node (lf 8560081976655523119240) (lf 116558433779736) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115557138589) (lf 51132995625029)) (node (node (lf 3246879176145877762056) (lf 508967238281003088) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 12819226795) (lf 138551351017536) (lf 12819226795) (lf 12819226795)) (lf 141300197744817) (lf 999920078253801626)) (node (node (lf 6375612447) (lf 141304358953199) (lf 6375612447) (lf 6375612447)) (lf 101716973740181) (lf 1468229558850879559) (lf 59930162274341)) (node (node (lf 99517413499043) (lf 3211559) (lf 99517413499043) (lf 99517413499043)) (lf 101717107875993) (lf 1053962173398221003) (lf 7584161833))) (node (node (node (lf 29138736029715) (lf 9298240007368015970476) (lf 29138736029715) (lf 29138736029715)) (node (lf 129205167038635) (lf 125355600674856) (lf 129205167038635) (lf 129205167038635)) (lf 69823350956091) (lf 120960776315028)) (node (node (lf 7969822190145161576584) (lf 132507057660081) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11216124835161333678124) (lf 139652204838996) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 5033730115) (lf 121510733455517)) (node (node (lf 14966841503) (lf 141304359002305) (lf 14966841503) (lf 14966841503)) (lf 279253966913945638) (lf 44535120437257) (lf 1062977070778040484)) (node (node (lf 56628540153895) (lf 3277117) (lf 56628540153895) (lf 56628540153895)) (lf 279256166205636634) (lf 14027432133) (lf 1080992019110232232)))) (node (node (node (node (lf 1597603) (lf 1071986469458690250) (lf 1597603) (lf 1597603)) (node (lf 1035927981531660455) (lf 3211601) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 35738222026805) (lf 14966989007)) (node (node (lf 810733705035423890) (lf 110620845065368920025317422) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 7315365933) (lf 109963377180726) (lf 7315365933) (lf 7315365933)) (lf 106115691372703) (lf 5973385289)) (node (node (lf 981886983952629915) (lf 2089207) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 3557187619) (lf 138553901154406) (lf 3557187619) (lf 3557187619)) (lf 55531042021443) (lf 17114587343)) (node (node (lf 3422871587) (lf 3244301) (lf 3422871587) (lf 3422871587)) (lf 9076653869361651826838) (lf 128107668971721) (lf 131407143526567))) (node (node (node (lf 1679533) (lf 62129722662989) (lf 1679533) (lf 1679533)) (node (lf 128105521160359) (lf 3162479) (lf 128105521160359) (lf 128105521160359)) (lf 95507501207548606221221916) (lf 132505178595529)) (node (node (lf 12282175639) (lf 140203773485231) (lf 12282175639) (lf 12282175639)) (node (lf 3154468903) (lf 126456320278586) (lf 3154468903) (lf 3154468903)) (lf 9371806279240076607646) (lf 423388948615282762)) (node (node (lf 12684861595) (lf 140754468831452) (lf 12684861595) (lf 12684861595)) (lf 12550824083) (lf 125908377215173) (lf 15369789635)) (node (node (lf 29139809902627) (lf 3162395) (lf 29139809902627) (lf 29139809902627)) (lf 31339638497305) (lf 113813212455107) (lf 7584161895))) (node (node (node (lf 3422740499) (lf 139104127639757) (lf 3422740499) (lf 3422740499)) (node (lf 1400875) (lf 128653061865496) (lf 1400875) (lf 1400875)) (lf 139100905971885) (lf 51132995510293)) (node (node (lf 119307280507029) (lf 508966138500743216) (lf 119307280507029) (lf 119307280507029)) (node (lf 16040583343) (lf 125357748158536) (lf 16040583343) (lf 16040583343)) (lf 141300197728417) (lf 51133398294605)) (node (node (lf 4228112407) (lf 141304358887615) (lf 4228112407) (lf 4228112407)) (lf 103916265447589) (lf 127007083520195) (lf 486445941139210276)) (node (node (lf 125905692598437) (lf 3195179) (lf 125905692598437) (lf 125905692598437)) (lf 106115288604825) (lf 6241755211) (lf 128108608659657))) (node (node (node (lf 46731190542357) (lf 62129856929895) (lf 46731190542357) (lf 46731190542357)) (node (lf 129205167022243) (lf 138549740404776) (lf 129205167022243) (lf 129205167022243)) (lf 69823350956079) (lf 16577716441)) (node (node (lf 50031738740763) (lf 141303419117745) (lf 50031738740763) (lf 50031738740763)) (node (lf 132503030849709) (lf 128657491050586) (lf 132503030849709) (lf 132503030849709)) (lf 5570617411) (lf 139103053717661)) (node (node (lf 35736342732825) (lf 141304291885248) (lf 35736342732825) (lf 35736342732825)) (lf 279253416822489110) (lf 3837319128084159954952) (lf 1892455)) (node (node (lf 10846928735012546469922) (lf 3350935) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 105016045559987) (lf 15906480325) (lf 61030211084331)))) (node (node (node (node (lf 145138219417609) (lf 1071985919098699946) (lf 145138219417609) (lf 145138219417609)) (node (lf 22542605918217) (lf 3227987) (lf 22542605918217) (lf 22542605918217)) (lf 33539064504365) (lf 16040714443)) (node (node (lf 1237015) (lf 140203907735787) (lf 1237015) (lf 1237015)) (node (lf 15906218155) (lf 125356540198966) (lf 15906218155) (lf 15906218155)) (lf 105015911309487) (lf 14564368585)) (node (node (lf 1946378261) (lf 2023607) (lf 1946378261) (lf 1946378261)) (node (lf 3691405331) (lf 139653681234026) (lf 3691405331) (lf 3691405331)) (lf 55531042086981) (lf 6913040483)) (node (node (lf 11208532131) (lf 3162383) (lf 11208532131) (lf 11208532131)) (lf 31339772813353) (lf 7969930299079227113608) (lf 135805189808295))) (node (node (node (lf 647215) (lf 68726792429645) (lf 647215) (lf 647215)) (node (lf 101716168319113) (lf 3187075) (lf 101716168319113) (lf 101716168319113)) (lf 106115557187741) (lf 131955422757064)) (node (node (lf 12282224791) (lf 9372026984762366017710) (lf 12282224791) (lf 12282224791)) (node (lf 7449468967) (lf 139650460008506) (lf 7449468967) (lf 7449468967)) (lf 292768064666533936) (lf 423388398255423514)) (node (node (lf 14832378013) (lf 139104060407996) (lf 14832378013) (lf 14832378013)) (lf 33538661834773) (lf 1026937276696404162) (lf 15504007331)) (node (node (lf 55528357437477) (lf 3211553) (lf 55528357437477) (lf 55528357437477)) (lf 4362543145) (lf 129206375243971) (lf 7047274537))) (node (node (node (lf 10134659219) (lf 132507057823917) (lf 10134659219) (lf 10134659219)) (node (lf 10994520702001000833058) (lf 98967321215016) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9298023808194401697948) (lf 414377900465750036)) (node (node (lf 88520954912905) (lf 132507192074449) (lf 88520954912905) (lf 88520954912905)) (node (lf 62125695688745) (lf 138551887888456) (lf 62125695688745) (lf 62125695688745)) (lf 7121298999747529801888) (lf 68725718605853)) (node (node (lf 10805829783) (lf 140204310257855) (lf 10805829783) (lf 10805829783)) (lf 846777897163571364) (lf 13893165251) (lf 130307497681093)) (node (node (lf 1026915284316102818) (lf 3178801) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 864792845495894168) (lf 7315529805) (lf 128108608430249))) (node (node (node (lf 10182981046451145187346) (lf 69826572574823) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1053944578930204834) (lf 105565196386356) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 69823216705591) (lf 16577667223)) (node (node (lf 87421711769747) (lf 9445818464107209818288) (lf 87421711769747) (lf 87421711769747)) (node (lf 106114751766697) (lf 1884262) (lf 106114751766697) (lf 106114751766697)) (lf 13624713411) (lf 1135028616763637916)) (node (node (lf 106113677910169) (lf 3187075) (lf 106113677910169) (lf 106113677910169)) (lf 105015777091735) (lf 110514274869385) (lf 495453140528414758)) (node (node (lf 100616656707747) (lf 3293509) (lf 100616656707747) (lf 100616656707747)) (lf 103916399648923) (lf 5436465227) (lf 495455339820105802)))) (node (node (node (node (lf 13423018121) (lf 62129722712141) (lf 13423018121) (lf 13423018121)) (node (lf 3837174995301750325256) (lf 3342685) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 68723570860061) (lf 8781650092566125297862)) (node (node (lf 1252017190694215698) (lf 132507192058063) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 12684992677) (lf 138550679928886) (lf 12684992677) (lf 12684992677)) (lf 140200551866527) (lf 119311240331416)) (node (node (lf 4093911069) (lf 8389492796) (lf 4093911069) (lf 4093911069)) (lf 12282405043) (lf 112713432342723) (lf 7181492323)) (node (node (lf 11476983971) (lf 3293455) (lf 11476983971) (lf 11476983971)) (lf 35737953558553) (lf 8560262142083443753096) (lf 9076843046387410583718))) (node (node (node (lf 1695919) (lf 110016824868412175078228012) (lf 1695919) (lf 1695919)) (node (lf 128104984289417) (lf 100065759117336) (lf 128104984289417) (lf 128104984289417)) (lf 139100906021045) (lf 6107586627)) (node (node (lf 13745439023113) (lf 9372022478413690945710) (lf 13745439023113) (lf 13745439023113)) (node (lf 11879702695) (lf 125357211287616) (lf 11879702695) (lf 11879702695)) (lf 106115691421881) (lf 122610245001371)) (node (node (lf 8117414157133615939732) (lf 8523726942) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 252230719546621972) (lf 56629748359235) (lf 1876069)) (node (node (lf 10773348923201055662114) (lf 3195173) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 101717107974313) (lf 129207314800843) (lf 7047258185))) (node (node (node (lf 12013723795) (lf 139104127590573) (lf 12013723795) (lf 12013723795)) (node (lf 102816082665643) (lf 109962437656616) (lf 102816082665643) (lf 102816082665643)) (lf 1564735) (lf 119311307415701)) (node (node (lf 6789122479188201341064) (lf 141303419347177) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 62126769446957) (lf 126458065109076) (lf 62126769446957) (lf 62126769446957)) (lf 9445602264933327044768) (lf 12839492372788972978204)) (node (node (lf 12819095707) (lf 1153061708849987774) (lf 12819095707) (lf 12819095707)) (lf 846777897163456660) (lf 1035941177416278210) (lf 130307766132901)) (node (node (lf 1368103) (lf 3195187) (lf 1368103) (lf 1368103)) (lf 34638710399003) (lf 14027432139) (lf 132506789159081))) (node (node (node (lf 117108257235091) (lf 69826572574767) (lf 117108257235091) (lf 117108257235091)) (node (lf 3020251173) (lf 125356405981236) (lf 3020251173) (lf 3020251173)) (lf 69823216672799) (lf 16577519767)) (node (node (lf 120407060603027) (lf 811059) (lf 120407060603027) (lf 120407060603027)) (node (lf 864788446912544936) (lf 2080894) (lf 864788446912544936) (lf 864788446912544936)) (lf 15235375299) (lf 69825364451359)) (node (node (lf 105563922088088) (lf 3260675) (lf 105563922088088) (lf 105563922088088)) (lf 105015642841239) (lf 128107668906183) (lf 128108608643271)) (node (node (lf 127005875314855) (lf 3227975) (lf 127005875314855) (lf 127005875314855)) (lf 105015911211163) (lf 5302214727) (lf 495454789460115498))))) (node (node (node (node (node (lf 141841429446674) (lf 131407411962059) (lf 141841429446674) (lf 141841429446674)) (node (lf 819750800968704162) (lf 3293515) (lf 819750800968704162) (lf 819750800968704162)) (lf 846779546229620890) (lf 7449862223)) (node (node (lf 117108525703317) (lf 69826438324271) (lf 117108525703317) (lf 117108525703317)) (node (lf 7315267629) (lf 139650057355316) (lf 7315267629) (lf 7315267629)) (lf 106115691405471) (lf 1108007568620961942)) (node (node (lf 120409073868947) (lf 1859763) (lf 120409073868947) (lf 120409073868947)) (node (lf 1466419) (lf 139653278580836) (lf 1466419) (lf 1466419)) (lf 55530236715075) (lf 14967070879)) (node (node (lf 3422855203) (lf 3211529) (lf 3422855203) (lf 3422855203)) (lf 9076653869361651925158) (lf 114912455598217) (lf 135805324288167))) (node (node (node (lf 147339658756124) (lf 68726792478797) (lf 147339658756124) (lf 147339658756124)) (node (lf 128104447402149) (lf 3244397) (lf 128104447402149) (lf 128104447402149)) (lf 68723839311901) (lf 1513271052884099148)) (node (node (lf 10268893331) (lf 131407411994831) (lf 10268893331) (lf 10268893331)) (node (lf 3288719399) (lf 119859250413626) (lf 3288719399) (lf 3288719399)) (lf 9371810785588751548574) (lf 51133398278171)) (node (node (lf 3394471143134332141588) (lf 141304224653501) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 12282388643) (lf 125908377182403) (lf 106993846205060452603936802)) (node (node (lf 8338730055520019054755) (lf 3211543) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35737953542185) (lf 58829979607107) (lf 7047274597))) (node (node (node (lf 3422724115) (lf 139104127639781) (lf 3422724115) (lf 3422724115)) (node (lf 8560118005452542083208) (lf 1245208) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 139101174472885) (lf 51132995624981)) (node (node (lf 88520954929301) (lf 508967238281003056) (lf 88520954929301) (lf 88520954929301)) (node (lf 16040452267) (lf 139650862661696) (lf 16040452267) (lf 16040452267)) (lf 141300197744801) (lf 120960977551514)) (node (node (lf 2080595991) (lf 141304358953183) (lf 2080595991) (lf 2080595991)) (lf 103915996995749) (lf 1468229558850871362) (lf 486445941139456068)) (node (node (lf 125905692565667) (lf 3227943) (lf 125905692565667) (lf 125905692565667)) (lf 106115288703145) (lf 1053962173398212802) (lf 62129453998121))) (node (node (node (lf 46730922074131) (lf 9298226494919463764140) (lf 46730922074131) (lf 46730922074131)) (node (lf 102816082649251) (lf 126455112319016) (lf 102816082649251) (lf 102816082649251)) (lf 35738356211759) (lf 118761551593620)) (node (node (lf 7969822190145161560200) (lf 141303419314385) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11216124835161333661736) (lf 1785946) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 5570601027) (lf 139103053766861)) (node (node (lf 8191210140627843104918) (lf 141304358904001) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 279253966913945622) (lf 3837319128084159971396) (lf 1044961022799544484)) (node (node (lf 56628003266595) (lf 3162431) (lf 56628003266595) (lf 56628003266595)) (lf 279256166205571098) (lf 14832771277) (lf 1080992018976014504)))) (node (node (node (node (lf 13020446866) (lf 1071986469458690218) (lf 13020446866) (lf 13020446866)) (node (lf 1035927981531652258) (lf 3244369) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 35738222026797) (lf 16040730831)) (node (node (lf 954848893111279762) (lf 110621361578709332567638062) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11879686315) (lf 116560447045686) (lf 11879686315) (lf 11879686315)) (lf 140200686117047) (lf 48933972287513)) (node (node (lf 981886983818403986) (lf 17114783927) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 3557187603) (lf 139653412798566) (lf 3557187603) (lf 3557187603)) (lf 46734412161093) (lf 17114587295)) (node (node (lf 6644097059) (lf 3260685) (lf 6644097059) (lf 6644097059)) (lf 9076653868811560468630) (lf 119311039013001) (lf 127008828350631))) (node (node (node (lf 13691617436) (lf 62129722662957) (lf 13691617436) (lf 13691617436)) (node (lf 101716705222821) (lf 3285391) (lf 101716705222821) (lf 101716705222821)) (lf 95509714830349899919622172) (lf 132505178579145)) (node (node (lf 100615985488019) (lf 140203773452495) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228243499) (lf 128655343566906) (lf 4228243499) (lf 4228243499)) (lf 1581121) (lf 423388948615282714)) (node (node (lf 14832345243) (lf 140754468831420) (lf 14832345243) (lf 14832345243)) (lf 6863008549520194945170) (lf 125908377247941) (lf 15369789603)) (node (node (lf 55528088969251) (lf 3195163) (lf 55528088969251) (lf 55528088969251)) (lf 3825639465) (lf 120410416455883) (lf 62129454243913))) (node (node (node (lf 5570224147) (lf 139104127639725) (lf 5570224147) (lf 5570224147)) (node (lf 58827831877675) (lf 131951596797976) (lf 58827831877675) (lf 58827831877675)) (lf 139100905971869) (lf 414379549934633028)) (node (node (lf 88520954929289) (lf 132507192107241) (lf 88520954929289) (lf 88520954929289)) (node (lf 8781505959783715651750) (lf 126457259802696) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 141300197695665) (lf 68725718605909)) (node (node (lf 6375596055) (lf 141304358756543) (lf 6375596055) (lf 6375596055)) (lf 103916265447573) (lf 13893181639) (lf 130307766132963)) (node (node (lf 125906229469349) (lf 3244331) (lf 125906229469349) (lf 125906229469349)) (lf 864792845495992488) (lf 7315497035) (lf 128108608659625))) (node (node (node (lf 46732801155093) (lf 69826572574827) (lf 46732801155093) (lf 46732801155093)) (node (lf 837765199746654370) (lf 139649252048936) (lf 837765199746654370) (lf 837765199746654370)) (lf 69823350956063) (lf 14967054487)) (node (node (lf 50031738707987) (lf 9445818464107210014928) (lf 50031738707987) (lf 50031738707987)) (node (lf 106114751783081) (lf 138553095848026) (lf 106114751783081) (lf 106114751783081)) (lf 6644359235) (lf 1135028616763703500)) (node (node (lf 1297054836638056472) (lf 141304291786944) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 101717107957927) (lf 114912455614661) (lf 61029808365607)) (node (node (lf 10847144907794660253730) (lf 3178821) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 105016045559979) (lf 15906611405) (lf 59930565173323)))) (node (node (node (node (lf 145140366901257) (lf 1941613) (lf 145140366901257) (lf 145140366901257)) (node (lf 26940786647049) (lf 3277139) (lf 26940786647049) (lf 26940786647049)) (lf 33539064504349) (lf 14966972615)) (node (node (lf 30238247673875) (lf 132507192090831) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879686309) (lf 126456051843126) (lf 11879686309) (lf 11879686309)) (lf 105015911309471) (lf 14564368537)) (node (node (lf 4093878299) (lf 2072701) (lf 4093878299) (lf 4093878299)) (node (lf 3959840803) (lf 138554572243056) (lf 3959840803) (lf 3959840803)) (lf 11953868503918762827842) (lf 7181475939)) (node (node (lf 11476967587) (lf 3211535) (lf 11476967587) (lf 11476967587)) (lf 31339772813337) (lf 8560226109437932765320) (lf 9076870068535266394310))) (node (node (node (lf 148439304618014) (lf 68726792429613) (lf 148439304618014) (lf 148439304618014)) (node (lf 128105521160357) (lf 3219847) (lf 128105521160357) (lf 128105521160357)) (lf 139101174472891) (lf 6107603027)) (node (node (lf 819742003801809042) (lf 8855513644349823500462) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 7449600047) (lf 109964048269376) (lf 7449600047) (lf 7449600047)) (lf 292768064666533920) (lf 122610379350219)) (node (node (lf 12684861589) (lf 1153060608667254972) (lf 12684861589) (lf 12684861589)) (lf 29140480991253) (lf 1026937276964839618) (lf 15772442819)) (node (node (lf 55528894308389) (lf 3244321) (lf 55528894308389) (lf 55528894308389)) (lf 4362543129) (lf 129207314784459) (lf 57731273269289))) (node (node (node (lf 10403094675) (lf 139104396091597) (lf 10403094675) (lf 10403094675)) (node (lf 10994736874783114616866) (lf 100066832859176) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9298023808194401632412) (lf 414379549934518292)) (node (node (lf 119307817394325) (lf 132507192074417) (lf 119307817394325) (lf 119307817394325)) (node (lf 62126769446959) (lf 139651399532616) (lf 62126769446959) (lf 62126769446959)) (lf 9445602264933595545776) (lf 68725718556749)) (node (node (lf 12819112095) (lf 140203773386943) (lf 12819112095) (lf 12819112095)) (lf 846777897163571348) (lf 127007486173379) (lf 130307497681061)) (node (node (lf 1026919682362613922) (lf 3211569) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 864792845361676440) (lf 6241755205) (lf 132506789388489))) (node (node (node (lf 10182981059645553156114) (lf 62129856897103) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1053944579064422562) (lf 109963242962996) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 69823216705583) (lf 16577716423)) (node (node (lf 102815008792731) (lf 9445818464106941382832) (lf 102815008792731) (lf 102815008792731)) (node (lf 132503030833321) (lf 1917034) (lf 132503030833321) (lf 132503030833321)) (lf 15235326147) (lf 1135028616360984732)) (node (node (lf 106113677893785) (lf 3195139) (lf 106113677893785) (lf 106113677893785)) (lf 135802505339063) (lf 119311039013063) (lf 468430992672604198)) (node (node (lf 127004935774371) (lf 3342661) (lf 127004935774371) (lf 127004935774371)) (lf 103916399583387) (lf 5436465223) (lf 495455339820105770)))) (node (node (node (node (lf 13423149193) (lf 62129722712109) (lf 13423149193) (lf 13423149193)) (node (lf 3837174995301750308872) (lf 3277151) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 35738221977645) (lf 1712209)) (node (node (lf 1252030385236410391) (lf 132507192058031) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 15906218149) (lf 139650191573046) (lf 15906218149) (lf 15906218149)) (lf 140200551833775) (lf 1794139)) (node (node (lf 6241394717) (lf 8389361724) (lf 6241394717) (lf 6241394717)) (lf 12550840499) (lf 117111478853827) (lf 6913024067)) (node (node (lf 12013854883) (lf 3326223) (lf 12013854883) (lf 12013854883)) (lf 4362543159) (lf 1663051) (lf 9076870068535266164902))) (node (node (node (lf 13825851550) (lf 132507057873125) (lf 13825851550) (lf 13825851550)) (node (lf 128105521160329) (lf 102264782405656) (lf 128105521160329) (lf 128105521160329)) (lf 139100906021037) (lf 6107586579)) (node (node (lf 3246879176145877778452) (lf 1974385) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 12819243183) (lf 126456722931776) (lf 12819243183) (lf 12819243183)) (lf 106115691421873) (lf 122060556427466)) (node (node (lf 1302559) (lf 8523726910) (lf 1302559) (lf 1302559)) (lf 270245118056103956) (lf 56630151028807) (lf 59930162520133)) (node (node (lf 95119098552483) (lf 3227941) (lf 95119098552483) (lf 95119098552483)) (lf 101717107974297) (lf 129207314768067) (lf 7047258153))) (node (node (node (lf 12013756563) (lf 9298240007368016167116) (lf 12013756563) (lf 12013756563)) (node (lf 129204361732267) (lf 116559507521576) (lf 129204361732267) (lf 129204361732267)) (lf 35738356244535) (lf 121510330671253)) (node (node (lf 7969714099905612644488) (lf 132507057856689) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 62126769446953) (lf 128657088397396) (lf 62126769446953) (lf 62126769446953)) (lf 9445602263833815416992) (lf 12839492372788570325020)) (node (node (lf 14966579355) (lf 1153061708313116862) (lf 14966579355) (lf 14966579355)) (lf 1499191) (lf 1646665) (lf 128108474179749)) (node (node (lf 30239321546787) (lf 3227955) (lf 30239321546787) (lf 30239321546787)) (lf 34638576115755) (lf 13758980293) (lf 1080992019110461640))) (node (node (node (lf 99516339626131) (lf 69826438324327) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094009387) (lf 126455917625396) (lf 4094009387) (lf 4094009387)) (lf 96111964126363120197550110) (lf 135254830153926)) (node (node (lf 120409073885339) (lf 679987) (lf 120409073885339) (lf 120409073885339)) (node (lf 1080961229026328744) (lf 126459138850916) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 1017924579749298371) (lf 1576312102422429726)) (node (node (lf 105563922071704) (lf 3293443) (lf 105563922071704) (lf 105563922071704)) (lf 100617327796375) (lf 119310502125705) (lf 128108608643239)) (node (node (lf 100617059360931) (lf 3293511) (lf 100617059360931) (lf 100617059360931)) (lf 102816351084699) (lf 6375989323) (lf 131407546245323))))))
set_option maxRecDepth 524288 in
private def p2437641 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dd2109c365042612d26a4c5110e8d351e37c86be9a8b0c644804d43902e24d26a0c821123934fe0f287769a7b18e431d8b5e9a77117c1b34d398e2e208c28a87469a6f1c5c40c87b90e8d2db60b6806b017d25de51b897693a72db401b498393a616a44c18a089a6b0a2414184ba9a670c241b34d318ffa1fdc2e785a89a5f20845a34d2d90fe328a695c06b067534a620684b69a4f011419d4d25922a1a22691c3ab0616103419c4d219032345a68fc6f90d8534764c480269a37102c48f4d198832247a68bc7bd1a112d9e187897592ea2d9a68ac8211235344e03786509a23205c48d4d0f8846247a686c06f0675342e40d891a9a13144c3a34d07806e22344ce8a211461280e51a8a0288ab13d42ef853688a711540148452981f25a46828bfd10ae303a682c931125e340e3768c669a03102c26f4cff80ba02da67ec3c119f707f41244bfd88962ff267cc5e90bca1d8a67bc89f04021e6267ac3c1070d33ce5d985c099e325644ae8493179132be2ad8cae99df17ac2984ced9222156467487970d12227c44e8ceb816a00fa674c00d0ab2339e3cb879d113e081a672c5eb0a6d338e44f88f699bb336442d885d19b93386394876699bf336442c885719bb2dfc0178cdb889624c266cc92d125e11245bf4cd7875a335600980c499a71b2435f868900b61ba40844cd18d0615dc3444ccf82aa058426d4b7f8dd22dfa666c55509fd332e450862d11ed3326247895c998f111c1ab4cc58aa21e5a661c6970d092f0644f8bc09983154c3424c4b826a17bc6254cbf85f6135a65ec5210ecd32ee17a824a997307cc1234cb7832a0d5265ac1f5071532ce2ab87a1196321ac49f4caf913a1e5a656c8170ec532ae435893c995307743d04ca783ba0d92652c29d005d328e235893e99431c4c0ee8798993f07741c54c9d88d6250264dc03708fe27a64cd8a2f13d132660ee8778992f073c3ec876493c728dc4f14c9588ca2502649c40b068132463958908991f15542928c36991b073c3ec872b107e1d92626c5f91899322e1e38c2c98030f1c6004c89863e2e12643c2ef09a9321618f843106a9320e1e382fb09a9267e01b8983133d320620c83e498ff241c4074c7d820e1b2263dc8ff0ca531e6279855c98ef041c2044c75886e24c2639c853005d31c6444893c98df111c1aa4c6d8ed2205c48e4c6b8a5a1d8a634c85711f1319e42b8c4a98cb243c2478c0498c721d4630c7150ee5317e38a87769853120c6144c5d83fa1e6262dc3250932100a62cc70d18af22bc4ac4c558aa61e5a629c88b127d3146164803e989f14ec3b94c4d8bf624f2625c859005d1dee43f877a989314a43304c4786220d924d6ca35135931163418c438df22502620c31f080530fe0b284aa987b2504303893e98771c143614c398e1a00fa4cbc03701e6265c4d7ca37135d30d61928c34986f16b427f4c35886e100a619c45d128130c62238930985f21ec49e4c2d85f61372615c43d080530a61928388984f0d4c3b44c258f5a308e38e8774984314bc0174c1f8826247a60ec703183716f43644c198a46198260bc85d005d305637c893c9827226c4ad4c118ab21a22607c6eb12593036184833c981712245a74c09863a2422603c6f90d05301618e83bb0711300e383868898030bec26f4bff881a0f8a5fec449005d2fee2f786f497f30f1c0e7824297ef21d449f4bf58e0a1a225f9c53f0ee5271e51989c697e325944964bef8aa62f8a5f6c847125d2fae2a9879c97d326644feca3313f92f9e38e890097cb21fc49f4be38d2a1a125f0c965088e24ba5efc30b08320ce25eec5eb005d2f6e289874a97b31c543a44bd78a5e19745eac35b17a711145e8c443005d2f3e31b8900976717845d94bcd8ece1d942f68855005d2f2e3b387650bda14c25e4c61917712f1e4588619007d2f16136881497871c5c40c87f69783227401f4bbf912620525dec1a906b52eee38b88210fe92ee6166803e976f1c5c3fe4bb590da2bd25d9c5e312592ec61fa86c2975f09742024bad893a2eae24d803e97531cbc4844ba79142258c4ac4ba590321d1a5d1ca4700de29ea5d0c819173f21b44624b9d80c619425cdc1a906712e6619c8b9783521da25cac90d093a1c3c4b04b93880605943614b91820e1b0a5c7c48708052e360f28364971717bc4064b89925e25144844b8792162e1639889089707240c4064b8180d219425aec00703722d725bfc6e7005d2df62208b5496f70cac5bcc32d001d2dde407881505422dd62f1802e96e71a643424b71915a2dbe455803e96db265c4c5c02712f325e44c54b6b83f60b3a5b4c86d0ee92d9e4b9800696cb1cdc2df881296c71ce40074b6180e22d7e0038b5d804e25cc51a898896b71ee43a44b59932a28d45054b578eee2bd25aac84f109a00ba5a9c5bd16a31c2435f4b4f863e10c42014b4d920e24145974b4b88ea24fa5a4c82b168f108c48e4b458aa619fa5a1c51315952d062a48b3f8b7213fa59ec1e903d62cee003803712ee28dc4cb4b39932e00da59bc4f709ea203259ac59b0b3217943194b338a761dda598c0ad0d092cbe0fe879c8f1f1e3c1c74b2d8a4e199a595c0890ccd2ca61d58a8a964f2a2c1da8a56964b2b743d68ae096472c8454583ab14e12c861cc839f14e92c7e58f8aff0f5a2c0a58fc7a70f722c2a58ec12b005d) (ReplayFast.packedGroup 6 0x25ee4bd80069a131c5c5e749e990ea27a23d4c7a91a1136ce3998db29b23017c6c84cdf92d2337a724c7151c913b9e3958ee696db0ea45b6477b8e3a1dea733c7a51ccd304e4858c129cb70c9c72d4f2992263ca2732c9131cc939161e18e4498570c7c6154e01922638026c7c7ab1b1d33de39a8cf6977f1cc45df4ea585223a92740c3c71d0137164878dc497df24445f74e2b8bbe38aa4b9c7150e3e1c8400381bd12e628d44dd4f2b851e0c02794c3251cc93c9e39588490ec93c9609d86f71e4700b422d4f218032039278fc86f127d3c762de86be9e3716f44094f198c52165278bc7030d7d3c56053869c9e27156c3d04f11908224ba787c5bd10193c360bb84de9e1723c430788f89e131ef45644f078b7a1cc4453880c9e0b16f430e4f0399f218c2780c5530d113bfe0ad86889dfb11ec49f4efb8032039a77cc61b0c321a2277bc1cd005d32be4888cae98ab244462a4ef5900a1b1a779cb7b1cdf39bc0074ef192222422777c12909b13bb6485895a9dd7148427f4ee98a561daa773c849101a177c3b14ee582be100a625c92f189624c2771c843108a00ba770c28505060ce276fcb55125d3b761328400932b265401b4edb852a09c276cc56b0ada138c28d4ed78856247a76ac2b7056a0d92769c06b08560cea768c30907323b3e215891f1d9b048c19d4ecb807e3b265bd8ec5080526460138a2113213b1e47d87469d8b04040074ec3902e1da2760c81b12393afe34e86829d7b23c42f488f69d7738341b44eb98e2a2b6a4bbc977000d27d651089f49d6f1be434449d785c225e6013897913ad3ad638a877312023ace276854298ff31fc20049f3946627ca758c2a9054e0d92757c26b08013ab62058063067527c651b89f09d5710dc4974ea990322b7a753c05702560242752c19703b13a8e00c80dc9d4317ec4664e9f833e06742004e9d8522100274dc8a512c13a660ac81789d2f05540bc4e958d123a4e4358c149d2307a4390877493d321dc43c803713d21202747c5e310c92d665ac80369d1b09942024e8b84da1002744c40b17353a1e4838b7b1d0b14843b14e8384d600fa740c1cf190939fe37c867e9cfb152c33f4e7b8e0a258273cc153025205e273bc40b123939d6415891c9ce7324456f4e718b7613fa737c0fb080539b629587629cd71024200812d16ed31ce40b880e90c32154639485f90be00b443049f9946a27e2734c7490e9a1c6428b4e678e2a21d43ba4e6583fa0e1a731c7bb1ad53986188847507c9397e5a5893f1cbb11945454e5b84060e3a72cc02b0052218a253c6c30d7e0a8409684a5976600ba1c6c4a7007212921c2c38d120a0e1262ec91318b9356e39a89131ab5395e5318af915fa2aa416f8465096939560608a6300262b2a729c2c704e1394637686eb005d08d611b82350b39393e26484c1070d3936015802d08a1392e0b284a89c931e9c3bb4e4786b20d5409b808e9c8b123405483889c872abc2098ac09c8317a43184d098e2a342271fc3111c7b117c1b24e3b83861d9271cc8a30936256a71bc29908a138d61858309151138c601f8bad1c6138ce2508e318e1e2572717c1610d1138b638a87171611265651a89949c5713d42e14e29826e319a713c96112b238962448970945b28d45164e2386160ce2710c2df1199387e3d287469c3b202c3644e1b8e2a1eac6c64e198d2a2d1270bc71d10fe360270ac08306ad384e184839906cd38461bf89089c1f14ec706c0950d11382e005805b1aad382604a8d329c0f202c2044e0580be0422701c5130acd38063948c089bff24440058559016e1a226fec325121137ee435880e9bf30f3426a4df788ba24fa6facb7b12112d164888b449be706dc19e4dcf92c6226c6e74df1865e24226dbcdb70d0537be0fb8798970b24445c24ded8026086a6f5c4c106a937a6346864e9bcf0c8c4844de58fae31aa6f1c90d0cfd378639481cf0f9e1d9a6efc465127d377648689589bb711745fb4d999b321da26ecc30b0675375e38b87489bab1f3c3b14999933200da6e9c7cb0ec5374639289009b9f242c4ac4dcd90a235526e5c87f1279372623a89409b8f11741b34dc592ca33226e1c90d12b9370618f89089b7f002c0838d569b7b205c6ddc6cb123536e61ab835b039e0f526dbc09506cd36d62df8b6507fe1b226d9c7630f0613fa6d8c82b0e8d36be48686829b5b102c6d5c6cb123d36a60d4874892a325444064da783ca0da26d2c8bb1019368e415891a9b4321b438e8772978b1ce45e24d9f86120ce26cec3250801359e29d8d669b27018c6c94d9b81060d6a6ccc1cf0fc9365e0568cc29b2b0f3c04483d49b2714043334d919ae224226c7c1b717b136360db874a9b1732ac47a4d899866100a6c3c8170e8d2fa62a18be9006d361643a893c9b0701bc19e4d8183ca1dd26bfc1b7067135f605683c301c9344e3488d129af71cc44064d79815a03926bbc71503d21dd26bac40d07c935ce18489009ae30024005873a9adf13ec27b85969adb06dc1a04d218e2e34826b5c2df118d35a6289864e9acf21ac3b94d6590de24f26b1c71710321d226b0c7bd17b5262601385a9140626226afc90d1211357610187a09ab7080c3ce4d598d9619426abc5c30d9135564b1892e97eb24345fa4d5392c624b26a8c73b1211353e43f87729a9b0c441b34d4b90fe)) (q (ReplayFast.packedGroup 6 0x1a2c4a08dc908ba11945498abb122a0f0c814c0ad070a0e2419383291f96003a7e3c6370c9e1abc3568941127a03b42e586011f8d4086531901d075e2bf41ec86cb0d9a1b444c590290df61bf48108b3915ee40b623b902b910e24fa814cafd07b2250449e902108f211dc57b88851671409e1d78637061606dc3df8901203a0cf438987190e361c5438b807100d22bd457b89751222347436685150c9e1d34346882d15962be42a987d1204b224c3cb502390de2d2a810cfaf126224b455d840b1082395a80fcaf510ea2be280ec3af1fd30c2c7f4501b867a192647d86490e95406643a8b4aa00f06b40d98d3c9f971a1434185590aaa1c4401c8208882b18e431d8974842f085c57e8afb14c62b9c5798a7b036e0c2c1d787bf18c6388c55d8417082a3edc57b87171f96364c3a486fb0dfa1a5c34a8823148e2b2c4c68d1d1f02401c1538994a02f325453a50158c7e25ea809c74b167217644c550119076009c515500f89c6151a803c71706162404802863f12f606c41298192966324545984fcb836e1c5c1d787491f96388a7fbc1b71b253fc63e48acc9b271d2c6c9833c842f3fdc37c8afd15f6298c5738a7b1fc61bec37e8af7042e38648038af4842f0c2c39e8acb0f9240148008af50e52085c57c88510f963fc44f7c7651ff22aea10bcaf512222b2c3e4864310de24fc5a58477152626544cf89ef1402151c8068a471ea6004c10b85690c46146a806c697201702b43415009922a19fa803c7b52001401639190038c7a240210bc7c906160ebc46588c505b60b5440e899513de347476c8417042e0ce2800c30b0e3a240431f863d1ffe1dd4441899912f6094c0d681929fff078c0f08b3a9fef3fdc57e4ffd881a0cea7fdc6970cc13fe60d48d229fef2bec7f18af71fee372c57a4ff79fbe1ca44a0893d1aca11944358af9157631547f84ff590ba24ba7f9ce1917de315430d81630e213fc63948851195e1d8c781852f11f22ff449bc2f91ca224da7f7c7670ec60a7c0e94fed85be12d27f5c0ad07113fa620a8fe783660ce27f1c8471fc639444964fe585be2afa7f1c85d0e5624bc14e82930ed2203c40985270c2a33ca7f0c40b126d3f7e3e58d6515f13f6e3958847101a24b44978bb31fb53f763958847125a24bc3b185eb1fb704ec3784fd988ea2e327ebc2df074e12d27eac9a313613f4e23a83669fa3149c27f4fcf8c1618c27e6c7491672208c4c54fcb928224f44428823104a105c7e4c4791f8f11dc4e94fc5920e0e227e1caf71f831c5c4804fbf81de2d7a7decd6514d53eee4d1898c9f73012c35a4fb79f5e1bb43758fb596aa2ff44974fb3861624027d8c94115693e8e7d180f09f5f24b44988fad88962d527d5c9a913313ea619382089f4f14543274fa58e2a24027d1c9af16713e867d083b5075629527d0ca5b075e29d27cfcf9f07460ebc5384f9f94aa0e6452b4c63881a318a7cec25f10213e6e33384f30d093e663868f978e1e00fa7cac60d0c2e166a7c9c00f09f61a127c8c45f082612d27c7ca5b0f762b0a735c26d1cd53e3622f83e49f17160c2c488f29f13022c22283569f0f3e1c52b83b914793e1e1d283a314713e1627a86c69f072a644108a949f030ee4009821e9eff2184017852f0ed13df616382cb034d3dee10087a09ef309b4771880e9eef3b8c4064f75807a184c7b9c815146a09ba7b8c7d10f2d3d7630b861309fd352e38e8d4a9cbb39747ae4f6f88ca11d45454e5d9282372472e4f639ec63db658a8821160d3dae6e48a9b1aca2a627b4cb1516322c3c7b3c86d0fe93d960af81089ec72c547a48b069ec338b47afc8210e8d3d765508c9d15113d2638b87469e8b3d245888821160535fe3958d7f1e8934fe5838a6f161e2a7c38a8d3e9eb71ce47acc32112113d5e46988dd10193d5639b89089ea72b2c3498a469ea3147c2ca4f4f8e661e5a5dacbb515ed3d36190890903360d527a5c35706ba0c840ea4f49903620ac5804f4782121b1a7a2c72b0a4e16fc334880d146a1b1c4248b1c9e872a547958a709e7b3cf45544a238e5620343098a229e83199c09c86609aff1b846bf4f3f81660e2279ec91d083229ea79dc2ff05363ce6147880e9e6f13d42918f2e99db00241918cec9e6b346448d882b14f93cce3cc87a10afa1f9a798c02b02113cbe4068a3510d1288e3958a23101e3cb63b48a33832e28ca795c1b717bd396e33386650bd635fe35b86e5146a00ba676c08319d30d641ab829d03a9318e18583a71afd30d622f839b096928de2df84fe946b203414a881494670a440e94a2f8622117c1cd8b8c94472cdc395852f0b822032510c1b517b128663998cec942f1ccc6744a158f4a318a509c9131cb5281e2418c3493db0aec795402793da009a003c9ed000d00de510803692ff28844bf4a059442281a4ffca2113fd263e517898e930328bc4c0497d945e25f24cdca331335264e519899292f728cc4bd49bf946626fa4d4ca331351268e51989a2863728dc18d49e7946e28624efca371409273651b89cc937b28dc4de499d946a26724eeca3513cd272e51a89ca938728d44e1472794461c9a320ca170c812676509864093372854320431b93ba0c6a4c9c9df063500de4ce8036931f266c01b40279326009a4c6c98d004d26064c78026800f2604003497f92fe001a4bec97d000d) (ReplayFast.packedGroup 6 0x1a8c4c5909b1672414c49f405394c6409c5798637148e0ebc185868b0d1a2b2c480871307ba24fc435902d15ea222c390876f0e3e2ce44cc836512ee26a40778069013e014a816c7cd18a90f7623a900b15250ac631b8a63075e0c2c5c089010c9e1c4c816850115ee211c3b481a91466388c409880f0b3e21ac35983dd127d084e52386f914c60ebc56c830b0d3e084c855901d05621b2c85b893f187a265c205840d157625a457c87c510de2bdc85e8af3036e0cf403486470c9a24043a6871b0e32176c5af499786160cec1f283e300d2052c4cb50b78d961be423a846515262aec35f86c31d4e42da5a2d09b2176174c4c542138d161a34565900b15262d2c1098abb12d22be443a8b4515e9084e23a8a63075e0c2c20682131a450ac634f8a470df2298c1d78ad906160ac455d896915f21f14861893f187a2fdc435886f10fa2bd457b8731217e052c0a783eb06ce09345498815101e42dc4928ea70d85430e34f8a4708ba11d449d8a930786430c30180ad215e0e1464ccc9915e9430e23b90c188f242fe4c78a1f0dfd0ac65c0901d21560c2c232840d1a4624fc61e83e307ca06b4158814b0a1142f642389349d9b105c76650bb9276426c46290b98bb6262a85bc915015a1a0c344869909f2184400f855d015a0f0c06e84c7215d42d60d6833ca167211c3b450b18616105c69550af922602b41c4838514260ca4102800f20be156460150ad849a203a855c3af208142a620d891d05020f8a84dc47908ee2ce2843c83714413f4e1888fd2842f085c53d507987c60f9c18c80f2a0531774318421795fa298c1d782169fd32454814421794c641e410b8c2f985e2b9c20c830b1a320f943518940985f106471181ad06160cec7f48fdd15ce11dc23c83d91e7a34642ed86d51316264459c89d114521bec84d9087200a30bc41c50a7826a039a852c3c3214702b448a8388a1432b7443a8ae0a13f051c02580f2a13b1c543d5874aa137011402483e912020abc8475079a0f21a7c10b8a63075e287284cc6230ad5425e76990958db6286e4c08a1a943b10641858d19123a3b342ed86db143a3fa40134fbb9f7601d2848c6972121424e37c900ca1232454056838919860c9c194866109e6003a847c7f104ad42362db8630a11714b43b5500d922a4032844c52d0cc1421e7118fe9210b06b45af50838a4e1982840c9b301e5190600080050c8141e657e821720f241f283fc9ad1a3941f6531830b08320ebc7ee8af3123a0f8c49f88170fda0934435906d101e2bda83dc7f304ad41e610b8a6308ee11e434f9077875e0c2c20c8d19123a407471190410676176c0d680690c8e34744c6897b120226b44e5872301e6095c1f44509932a142459c4217842e29ea83aca8310ea29fa839c06d018941c6498892f10ba2dfa284cd1d0a1225da7c7c7d118a9395e38d871912ed085e10b8afd15f6298c72b8ad90dc6129c37c83af1f1d41b6394872b20a32bd4824c87f15ed395e57e8a6320da2aec23289410df224fc435840d074e3f7457983d92092129c4978b7f053241443468acb1cae1f5c47850518c0e10348288145096d41b666e8af3036e0c2c1d78fdd08160cf40378a4720da24fc66f8e8920df2be44378af6a0db1efc22e847515260f0c26b82d1043207740568384a0d718e431d8976a0d31cac3b25067833a09ba603c095180d4196563845f153d418e1938329001d418648980ad1981417e48a905b0d124176381803e99831a64660505b8ab600fa82cc5130ca5415e07486c28f83144c3e0864f11f62f6a82ac2ab056a0862828c69f20a113a62748900a0a70ac41f55051a0820c2c497892d08161b2c1f283e3132e2e0631d8b808a1318e4284864e9f570d9c76a8fab0139402e48a900aa09f193c38985010ed14136289874ca093412442e8b7f094d412625386e918ce4122825c875157d41265aa9047960621bc580504583ba352a821c73904c6203a820c30b082e40fe038833aa07b056426d503b8026087281cc7f70b9e1ff281bc1dd04314086394883f204140d6395884b0ed140ce009856ca0631ca4810c7cb0ec9404e2ac87a09fbf1c5c41187f69f9b06dc38a8d8f1116404a7dec717110e3f327c7cfbd0dc624c420583d9128211947c78fdd19ba3edc66f8b011aca2c0a7eec1b71c453e3e3718931125a0a8440b8451094e04b409b86c70cd2184c2808e2b108e210455e8f8f1fb706dc3a64fbd8dc6129c37c894108ca296c7db8cdf1f7a29a27dacb1710ea2c324cbc2b1132d129e49884a712593a267d786e70dd23ed2343c6131c55085e53d821715f62b645318ae7204e2bcc1d7863715fa0c2c8108fdf0df21bec37e8e89067a0cec0d4840b17da2bdc328868b0d221a345238acb0d0e400432a8af50a021f346704e8995ce1bf437d8ad914c6409c57983af0c6e0c2c0348e890d1a2b2c480902d15ee3f6c7ee886b0f9a24fc57a8477205f1c7c3908b3aa05b1bf437d900520591a1e53187a30f6a1f1457a8af912221ca42a98c5510a2227c3ce86870eca065405682069d130c2c480864f0e261404274902d15ee211c5f68e890ed140b63928977205a2ce27efcad915ce298c8138af320420ebc31b8afd061640bc19e833b0352102c5f68af717ce2bd47ef8ce10a021952817cad915ce298c810901d15fa01c40378a471f8e))) (q (q (ReplayFast.packedGroup 6 0xac0148866a3071edc3bb5181889a113c0174bdd925e24b4226844f17b93296497892d0eca04ec652517f887e1104728802f0bda24b28bec0ff0d8d45ee0978406a2f30a54203517788060a4c2045175855a062c12a51739882101c1628edaa2e3073c3b2516f85be1f1446551318e2644c43a350d78c4a435c506516d884e05b425d516b923a246c21384250ba643ea8b4c74922cf23f419c5165893210028b1c5cb0a2d45860e7884b10920d541ac915f826e00ba5aec1b116b940963989024a2bb10a48adc8371239455e38d830d1201455638a87a510ea1dcc43a893d0c06455c49f915502a21e9438a882b133e28043a3860309c6150a8acc98b2289455e43a87a50e2a20ac46285610e8d45561598e66a2a724041b383650e3e025c8a8c0991679453e1e48c84a29b243438688af12c1452e0ad80b6a2931ccc8a3c735001d4516301914382a22ce28a0c36705660da289fc065061e0cea89ec6650cce04ec6104bd19f122f4289dc0190b3144e658a8b0f16d31c745b44f73920e3dca89bc529219144d637d8c70a267224c3cc4fdd875e3f72898c5010cc144be2978dd2a25b2144496512b8df624f2894c1b70f7e375a893c6370d5d449602a808ca2471a4c819512185f223d288fc3e3223b061413e8256a2371ee45325119831206f288bc29905fd445641588c4a2270f8c3f6893ea2231b4c36a8fc8a21f0b5c25a510d8ae613cc299510b836e358a884c93d1aca21d458451078a02018c329510588ee440e43e893e982f216c60b5101828205c26a7c71d1a9d43fe488867ea1fb087c10d82a705c943ee3128027142140b6394902c8dff263c59c8a1f0dfe18dc4c590f98a1e43de366864ea1eb01bc6f950f380de194a878c41d123d3b361938ecca1df106c876c833123943ae10e821b05060b92874c8291239439e3988c54a1a3434453d50e58df2438e34c900aa1c31c840f087749c2324542a987290f9a1e74708868894471cc442387cd1446203a86fc66121bb13d486dc5df0a65436653f901914e1435e4f8898b036a39a286ac6c321a72d1433450d180a62bf2827d04f1201433e31b864ea19b0cec865c0630cd1432634a8660a18f1ca43f250c58e2a2c3a861c6970cc942ee154821ca16f1b8c33250af8d2a1992847c695211106460c8908ea15714b4333509985b620cc463507d9322274283bc0e301ca04c40bd505383ba399a813c327001d403e4069007924a1afa7ebc40d1fad40063898c4e9fd3182c3194fcd9eca1b1a6dbcfe90d7d365e29687d7185f20fc3b14a1d8526203a029c05314c60ebc617869f143a2b6483e847908ee41da50ec643075e1a7c50e4d438ed228cc4094a2394661d922a3c32912110f764e58256842f24546cb409f8f961ca4428876480a70c2c10b805315f6298c1d78a230df2027c523900d0d2e2a4c1ee8547122236da281c623103a231204fc6f9075e350c57386fb0dfa027c54984751696140c2a3c2b115e9140e05c83af0616244470c8acb1ea61f24009901d21623b541b383651672025404b81df13161a244bb853b0a0615a204fc6f91a862b9c37e86fb0172245404f8af50f6a400457b85470d163d4c33f86830a9602cc0078eb5864e27be39c89088a8f0ebc3da90b1203a0c2c2a3893f17ee21ac7e68af915e625a4428906d1576203c206824d07c5151e858891506be02e437c830b08ee119449d8999131e26a44fe89b902e2151c5658eb50d2a2bcc34190890a5a02cc376808d0ccd151e0098cd701860194050409f81720ebc185876d1c322b2c7a987c900264074858900715ee40142a3893f013e21bc5798af90e5225a442887cb13dd151e23b84652136266455d898b13fa25a42a3909915f1401e48a873112120ca4193800f0ab21a2405a837f0f423f2e4538f33915200fa6a1c0b9075e0c2c37186bf0d862d1433286690d16140427a8d4315e614b456587c9002615a429d8e5b152611d41b38365012a0794344891115e9396e48a86890166003c6bfc3271751350e1d78fdd0f7e3f6c2058d429447085c6e48941127a2a4c22e847908ee11944358abb12d22be46b2887b10ea2bdc84d899915ea27f45118a47078642bc7e54a2394c6407457a896915f21f141d783d9017242c4511898b1c322b2c7a980130c4615ac80790329447244c39889691afe242419483271446003a6bfc9130e621b8c4848329064e003c2df8d7f102a28d4363826f168a08147998e5a813f221404f4fe982be1b1a511cf750ab21c443cb87a10072058c0ac836f1e762f8c26a87e7124e288a7e5c6971fd13f1e10287a09d9b07fc1c34b458256015c04642b183ca311a109c30b1d99027e0db87bf1f79014e185821715f6298c56c83af00a637244a0893d08ba119455d896915f2359443d887515ee426c80e9041131617245fe821300de1a4419e81b7013e2bcc36590bc8427298c80e83af2082262c5498af51226291c1e180ad215e0e241c28a1315ce0ca400786cd1f8e1a2c7e5405394c60ebc56c830b042e014c03786912156407419d833d081610340db8abb15e625a457c87c5013e1b2c85e893515ee205c437893f118a17e45a2409f8f8a06dc57986510cae401c2ec85d10a1e2314565886b20da21d48168af480a71be456c8a630616085c1098ae70df61bf48138af300a642ac80e82b10d9a) (ReplayFast.packedGroup 6 0x1f146b54d0d86b201547234c7b876234340378c7aa6bf13ec2ae535d80b61b0a9adc96918614d6614384b4a6af0e3c1168388a6ab05ac25b535381660e3a9a8c107080d4d3e0319234a69b1b4c48d534b81661a229a4c8210e914d1e483890307820e223f5c6ad0fd624f29a2c6cf12354d0e27b8536a683041c363533f89ee14ca99ec4f725914cee1848be6a6733a7c10350b5861a42d23cfc9030f3d03061dc8013018137ce1d78df2a66f244c484533581121992999c74b11fa0cf2998c4f910194cbe4248525101a186427f532d89064cac0958b4ea6570eec1ab532985f623c2970c7cf25c14c9e21e9325863e1002921c90b24854c8e40c87f49ad31a346b450db966e436a990ca89156a385c557531f8716495c1c4531d827233bc98dc00b011d4c661368812a6230d641aa813726214c5e18f8355262b10e421d802ea6270c84397835906aa1d943b381370bda4c46150802ea61f126c13588ad261b2584481880ea2070aa4881530b9236247c418841d1a394c264828403081204ec149802ea60f0b34256803b11714c163978768a6071c1c08186c2a60317bc09d802ea02b18f480a52ff862e240297ec43f125d3e8e35a86ad029204647d152fb926224b42208c66a5f32d542278930a5ef19a43b0835aa5eb1f4c979c1fb0f314bc641a8d4893bb1064214847f13ba3472977c49312b94bb64b288b125d712444ad52e98e5a1cbc00752e792d20bec47c52e5927e30f493182ab167138f65628ab31c7a2a72971c3230e622414190800f063a0c7c7b985e309ea13e43cb87a1040e3784970c7d310d148f6346923ca5bf02241ab52dd804e28ac41c52db8e82459a654c47516960d944358ca8a5b30c241c98364a5af04dc04652d590da2a02969ca5514fe29c453a8a2f14e54b462c48ceea59f0b744e952cd8e62229462a52cb827604bc20252c98bda14ca963c69b01194b1634d80dea587177c2e051c78526471a960c29906014afe0968108a57b09dc15152bb90562f6295cc1390de2197c32d8594a56f21ac5a552b5852209ba959c447026a24c2958c859125d4abe09a8178a55b0e646cf51438bf2450a955c73112261e82954c73112161e82953c731254b24443d0529f831607ba5aec5150a1a2d72756c9351d5a19a2906c2b32419288638a92a114424a8c9524a2197b2288494f52a59ffe2ce410c828713154a8e0f190550ee94a860da929f835e2d7a94ec3c109063ca294dc1b1061a0cf294cc3c107094a5e39888a9236d490e452895aa067004c9219032a52b20dc949c42512394a463e98c5ca3571cc48d5528f883e06e41a0528d8e0e1574344528b85b206d410c5289a0161a2434c855ca4eb004c93a412781d605b40368126a50f109c942c6d5123d4a0e37e8940a50302d41c7521fa43e082293fc0b50711487e165921ea4fb18dc93dc6cf0c9d49e626c84d511d225aa93bc5070e321d2a64fc095193d49d629e8568a4e711bc4e9527192c62572664c90f199149be44b880ca4db1c7c935c72112f549a635f92678c362032932c8ab0e122582931c143028a2502930c3810d11497e15f8300a4bb2584469895ca4b70f0c0568c28a4b312644b052578592082292ac1dd071d494e1878900a4a30e1c1c780ad07ad49364b3924ca49f1c4c3b94ec38e263b0a926c48f12b549261599248a49706340c18338a4930a9c25a50b38e5642ca923c3150c762402922c56d248715a42fb8626a483060c1b2523f8a0a2d7a91ec5131a2e23ec329523b887a0d6a91cc50d0c9d48de367891ea46b18dc36786509fcf107c7f3523389361002918c41f067248be14184b4a45b22544b8522b8d2e199a914c7d30f31489e1c98d3aa44b09ac2045223937e06f2910c6030ee5487e161880ea43b09ac40a521b88d632c290cc2cd0955485e135849b081148563678d0ea427108c25a50858366421281fc421207d34a61c9845f1a5148463658d0ea41f250461e90bea41b25dc8a2520b88d62fda904c4231a19481e8358b38a40b21bc5e15203840e1e82900c885132947fe6268624a3fb24f430086b4a3f725a449751f988fa0d9c0a78940a3ef20d47ed91f58bae246a8f9c04501e147c61618270a1db10a487651ef88fa02641b351ed8d2a198a8f5c72b0ed12796217898113c932fe4b48cbea3d31b5c48d51e786b212f41ad51e58c02478e27285a89ceb106473a51e19302279421651df8d121a542ae510b8e161afa3ddc7bb2215477621b8400a3b710c420051d98d2e02da8ebc2c105fd47561d88d0c99e3259467851d38972047425a51d18d321a0a8e7c0710ca1473631b8d12a39706c483551c9879a3a628e3c3f304dd471616b8ed5118d470e0fd91c185de0b3a8dfc4191239462e8c586c2a37b07e42458384a37706e420f8338a37311ec76a893ea36f09ac40751b58dc619a28d9c6f91cb946c62358364a35346a448d51af920246b63a18652a357224c7c751a992021cfc32751a79bf624fa8d2c7bf036e1d228d1c16502be10128d0c16101b9467e20a89bb0375467638c871b12e9466e16f8218a333079410c51978076157261ac2df1869465607380e302aa05ea8c9c84110193fa62cc8fe90b3946460ae86c8a31f14542868b5ea31b229c7b9518b8c261b1a8c4c15902f5248e41b84251245375e0dc8dd6a30f212c424802ea30b)) (q (ReplayFast.packedGroup 6 0x54467288864aa1f17b42f78668aa1b073c8b887670bda4c42a85cb1908d62b0aa84ca9303ca2bd2a83c72f0e52082aa82c90329990f761cf83dcaa074b7c1ac8bd12a030a7409d8456a9ff0a8414f835ca9fb02141e48f4aa9f71cb400754a192b6256462c8165294153e622f83dca9ef2d5440754f58cfe1a2434c80b6a9e700bc5bf85b30d7d53c68c088511cd95116489838b0f3a51143cc54ef8c2a53b63648bf50d7e53ae0979468a9d31a0ca73c055016d539624d8401058e2582772c1651dc9538e48289070f3a3d3ca70c2cb040d537e37086c6a9bb204c40682c704dd535e40694d71021536e48189531019536644a8f771022256ca6bc73929ab0b1413754d38dce1ba4a68d1811dbd4be697c892ca99f21447368ca4a99b14b484487630ece3d042f794cb853e00ba8c1c1e52305532630884f90b81531e00685bb04e12fae3ea8beaa98b070c7be54c38656003aa60c8b112c151a60ad9468a97f06a415154bd90362a02a5dc165295152e63e587989c071a343de8e02a96f1f343cc54b588ba310aa59c0ff080d52c65fb8a82a95f153c33f54ad90fe2a02a20c7dd288152ae1d28a70a953057436154a7882648daa52c9c31375528e25094a1893e00faa4fc1e503d206eaa4ec71d0fe9526e21282dd096941f683e917487bb104c1888c1f26e243bc62383e507c6176c08c881b1a3a49240c583dca3e71acc356814b23e552664508958a92f0934151549585da23d2a49c1dd2761524638b8d16a91f02c4007548d82c20182a45c6092051522623a831106d9521e051800ea90b22a4456889914fe2a1c8aa8a82a9070a3c17e4cf583f233d2a40c1f7048d51fe058810300c151f61028798a8f70a742005479928224f435682b70c02341a7afc7171ebd51de539831114e151d62f085c2a65f2ac45558a59265e2ab2a39caab036e29627a1cf4314ad51c60b084a2a8df1b2435f812f021151b601486f6a8d72ac44158aaaa8d3016c084546792ba51144ac546594fa343c55e4e1f8e2a387a96aca8325aa29faa31cad90d9e2b9aa30c5750af617c2a2fc63903622d82a2ed45b0d921afc09785e70ded516e30485dd0c65516622a86c90d7e04bca2bc5eb0ded51560558682a8a707e41c3545182f605f4098801901c5513e24f944aa89b1c344558958a89722b44ad5449859a22daa23c5990b36179429b544582c22f22a21c0190495510600c8248a87f0b2c01f543b816a1a0a654c3111951277621189dca65f20ac6c752bb866250f287ac21128753e4e1d690f480a70cc40294f618e6e4cba79fc7e91ec1375e3d292ba916b20946eb48b392063e4a3cfc3291e7d1e6e3cf879a8de722cc01e88b48ddf1bbc01586f293bb10ac4ee543d8422434263dc69118f550ee49c90d0a8731ed46c040539272014a997c5ad265d3cde27b8f36a6471c5c9915209875248227f3c3a71fcd44be429912e9eeb186c7ba4f818f923e0250bc911142d421e3d5908698b3243462c52f5913e4bd2660c91119813dee39a8f7a9e7f245479f53198e724c62954c8a5255146f61e091bca2c713948b15165864a45920c8c28103213f463968fd0a0cf0b0c833539f8c224e7a99ec7552679471e0d191c6a56b065c95a514b80b6452a662ccc5007d50de03e8060a86b074c3b45433921e2422a18d0cb067950be1dd848f070d50b61888be6a85711d46235107a20e1da2a14c0090392391aa13c4231b3f0e4c6cf542588d6508e0f292d8a84325bc496541f86562422a0ec7050d7d506e22391fa80cb019419e54199c561afaa0bc31d122a02b41df838aa82b245405683c31f51504e004808ca8230c747238d0d00124c7aa07c00b021150361858be6a8170224a04c3cb06b1501e34b808ca80b073ca01c3c706a950064858908a7ff11ac96c53fd833e081a9fdc4f91ee54fe60cb81d4a7ef10f449a53f5930a005c10e4c4f989e16529f9c0ad18c94fc6136880ea7df02241ad53ed812a2fd29f5c69b0cc94fa60fa8386a7cf002404853e58d32039a9f1c45f1a994f861e5869b01123bea9efc31f1abd4f7625b84bb05520b8a9edc89512ce12244ad53d9904236ea9ebc7a717b14f4600493d0a7ab259461853d393f2150a9e8c1951c8d3b1e763864ea79f003429b53cd86120da29e5c96509454f2618f8b86a7371c6c9cd53c7903223129e2c48f19e94f0e20583569ac71ee46b153c1911624fc15993b0a77f0c749dec9151211456e20d915aa777002c04653b9850a0b8a9dbc46f12814ed60fe87e6a76707541aa53b18e2a1dd29d7c8210e2e35049d6c74908164eae0d48354a75306540ea53a7905e34729d2c7150f5636029d1c96d11e94e861258249032a07629cfc4f90ab94e76420892ca737060c3a453998d2e1a0a9cbc11f096d4e5635087f4a727108c184833a9bfb24546fe53918daa1b4c4c54f378a4e3cda9c7c00902114e36213938b8db2247a9c4c6d70a1e193a9c3c39f06d54b3e16b92cea70b20cc16e88c69f530e247d48384a7071d8c3b482370fc94e068d485189dfb21f477e537fa5ca12da9bec833123a0a14463537b878239929bcc1c906b54dde2368c52a6eb14043b15373831a24029b8c41312394dbe047835aa6db109425a536b8bf2181c46253698b7e1afa597c7cf165d4d9e3d08797045a1f9a9b2c59f0d7d4d8e4378ca2a6c3) (q (ReplayFast.packedGroup 6 0x3fca0087e5034e00bc11582a2ad1f38943af872f0e121264195803d2d1e315cb4887db041a069c1fe86c2ad23003429885df0d7d5a3e397832b2d1b2524484568b86122e32712ce2507e2462a712c7091c4a315c3f087df28b21c24195918b0a520ff407f86bf005e18540df89590546240c11581a6ad135a0cb428f452d0f2d1c55d4c579216315ab42cb17162634dc582568395062a0469b8a7cad031104017567f8bca14c2b3ec9110d0959ee1429094acf3174c84a5153982a1afa817d153120211ec817567781fe1b0cb3ac707007d59ce01785b71eed59c618f880f10863b8cb37d315296559b60b0815b081159ae16484aaacd300ac0168458accf1e9c9d8566588e211cc59c5663839e0f1c1ae56618f5a1dcab2fc4191569597639486850d06185c9af565b83c659664418774acaf0bbc24584dcacab0bec3e98248a8bf144c69c8bdb1702195ca2f864ea5631134958523b863e48eab29c30706220d6c21e8ab4aca3462c71586c6ac9f56441ad564d8dc641c44968847182e04b409b964ba3161b1c7158668ac9323d447782bb051e1f6417e56478a3a165c2ee84feab1700bc5e9958aa9030704a4056458bd62f4ab21c7d92a195906ac88908ac7f0c8c007563d920e0d62af5c72903ee57aab1dc7290f2e1e843e78206ac7302c434456378e521f3c0e18bcaac6b0c8c19095fcac671a5c99a56318d2e588c04486650bd639448c0962f83960d72b16cde30d06156c055803eac571e843cd87290fcd58a60538688ac4f20ac9b856258e521f3c3cc4fbf81d63efa7f6c3b51fd9588e044922aab3f154cacf5621825a0432b0fc2c9040d57e67cc8e18aacf258cab355578e52555aafbc0a507ad57160af832508123b941498270ab33298c3e28af8a94357147cbc70d2942253c4a58f970e1e1c34acc82052bf2241c19395f6abf308141c795f90cf23deaaccc329007e08149a954a1a9425714386870f2b315716b1095c52c3d58869a59621093e128482d5621a6960ca44b0879326a55716ae289612bf6284cafe8688ab8b127c250894d2b8a416c00787332c0a0e043d0561f98b2528c4ae561d820a00fab0bd6170811586e5f889310896305ab0cc0ad07860e12b0bc2c3071d52be34a94aeac2b276c9ee561383f20e3ab08c4a1007d583e3338f41011958360fc8384ac171f542a68b4cac130bbc1204c39a6961c3c61c5607864e07d49405605807e1554aca560390362d1ab00c4a1015e0e3aa95c8af2a5548a644d9228abff206c8df55fd8ab2003aafdc0b52b3530e661c934aabf34a049a9959b229257de809800eabeb1a443468a42a503128494055f3884612daaf8c55b2bdf125424b803eabdb50fc3ce4b2f8e522cbaaf5c7cf0f3957a605a848d071d579e246848b20b557961e09586abc7120c20155e183fa0f043e995d8abbf2ff449955dd97de576e0599148abb351149bd55d7857e23d25dcc61b02ca2ee2aeac9750a0a01da839c16d20e5574e246848b007d57468a487a0ab9f26fc4c655cd8e1e02d43c98688ab97226c4b3895eab9316fca6e55c7863a0ef473255c584061cd401f88af1e25570e18e83bd2b0d570640d88c6ab7f0814aded05b0d1156ee2228178ab731f1453355b7983e0f94adac6cb20ad56ce03180beab6304e404755af9146558aad6c249048e0a5c18055ab91562582ad4c31d077a514aad3d463123d5696723808f005207526f6c3b91bd9568e3cc82051989568614b82feab3f1f543cd559d83920d62acdc8af2b3322c401f559792e22562988c1d126221da2acacf990d11564e2a78680a427226417888f2855b060c156827d24255646191958f8642003aac6c2bd05fd48064439200ab131f4c973492b92565622ac5c08506ad56261ab808518cd561e0fe89130715561636786b2ab0723a446e82a2ab031b0c35f80ff294b16dc017521383de52940de50b98846484c25b8b471a1e0a1c972811f217155fe21f8edcaafb0ef418e9310aaf755ec520839f147955ee1db83a5151555e652683b71581559e68295672aef24bc49686eb230109ce1498272aaeb1f144625573888e24141aa892f2ae330c414f85ef10c555be0e18766aadb102cab5c1c106a955a6498892d2acf215c8c05391a6b2262c9725111a20a4e44888956590f644aa888c47921de44444ca930aa72344148778941187a1bf44ca8b3927224c2aab1c8a1007d0f7622f83dcaac3104c760426984d200faaafc20303ea1f92aaecc171269556e203815d0215556621a8433005d555e3e68cc4aaab24d4aa9c4412aa310fc017554f926224b42208c16a5f74bec682954d887e394297dc96325f5552e1aa8d9506b555262418386aa8f24fc61e8d06a6b30a349ac522f851248ba1cdc39b0626077c8d85545821600bc0ae843f04c21002aa1c3fd29a9550644b953f913200faa9ec897007d54ee03e93eaaa7354e453287b515fd54e63d387bf14cd54de58287bf14d954d614691e0aa6718e431d8b3caa630ce419e874b024217644c6552f8f4e06e45ec828d067154b63e8889d2a5715443cd55298e2a1e9c3a34d79878a35e2a93c8411021549637286e1005d548e1ac95218382003aa8fc089026a1992a8ec0892a054d2638b9348aa370a740ec5519878a3faaa8bc3a9227d545614f835a9fcf25dc4c5830d1fcd544e4ad943f071d) (ReplayFast.packedGroup 6 0x5bce2c285e50c615a3e25e951baca20574b8f86bf0bbe13d4b7944bd897a1154a8d968f2e563d1c82e573583ae0a8a6c6cb07162a1c5c6c657338d8e5cc6083800eaa375caca8d572f83ca2da2b95c4bd08aa117424d86c70d7e0fc449a972aae5b250457e4b2996422ca2b95c5012e331be4b6d568995720e7c54744bd88aa3d1cb688501097a546cb4484a9007e1afc37c861b2e325c0ab94c31d198d5c664b49721097e24cab44c4551e8e3cc2a8dc4551e8e117428087a32a3652d435f551b88aa3cc65a8803e897b5b443608455070600e416682c9057e1b1c79885890b165a24b8c97212e3a1f84b938c311266546c25e8240ae4f130449a572192d223d2b8cc03908aa1b1cb4486bf2e320e3479885890d825c82b92c12d28d15c8648a868528d204b449a5719929e24b2b44c45507061b1c35f97192d121be4b90572383520902b90c5012e071174b81571f80ae5b7ab8ed67d1222016cae8568985920b3424889550a021e8cb448e2d174a3d14b8dc74715e55a2601c8f310d8214043d087d5120e1ccc9a1800f005a3f3402b81d506b65a22b8cc2bf059a5b4428088f50f4611744a794b4974b2c145898ba5162d5c5e7a2891cae2b2acc5428ac52e1f318c5364f318a6a14e40058f30ada316142f28538928706a44a196d0ae1b179447a4fcd805600b422b46c18ae613cc29a4383870652ec01f86c12e165c3c7e6570b8e5e1d7cb8556f7957a108c53e56ed838a0a8a7e6c6c12ca20fc449a83831c561afc37c94bb007e126c22e85012db51b061c18fcd297600fc16282cd2e1a1cbc3af880f2dda38acb2886bf0d8203a4096893518a200fc162872f034e2414166866b1ef60c9c190830708ba1c1437c96f70fb25c4cb5fcb1b2d7e2c32b89c941156a320454356ed80125bb4b2857059e8a5c145825711923a2aac20c8a7cae1b5c34b87c7392df55c3601c8fcd001a0024b2881092dbe00acb79d6d90a653f361c1800d1f9a5bcc397875f175a5c2c01f810502ca1b1471585b704da14c440787cd0fae22eab85c32b05925c2613381a6ae0f127401f56f39f9a0e0c28084552de61afab82cb1310322c5ab79c165007e126cb8296f2928738b43a596ab12855c1649a83f10d8d5c0e4a096f9960e2c5469b8b18ade71e8c22e931929695b46583969316293f3600680092da21d4429b845500563f3435f56d187065b442b985892de61d7c3e687db2df238acb7d803f02ca5c06b7d803f2dff058434056fd954a475451f56fb859a0b1440756f988ba1afc37c8165007e314416281a7060e0c8419387052def2504b7aca6f150e0ebc5378b0f171a2a7ab79c00d0a6e115401586c0ade338b4b77c74b2d5a2c1ab68c00d0a6200ac2ef86c18d823d1e0b2815d0d891b060048f4687070e0c36096d10b1200ec004918b2ddb5b7c33256eb80a62acc52c8aab2d722abab74c3272d86022cb73c1c5005d5b7e0958108ada30e0cb6896df007600f4256872f2dcb0c9c9de56e3a1a22acab70c327266d5b7e01d8383001a0024299802b0212462ab6ec1c1034d5b6e3d18e24ada31b041c1803b00121c2435f918b0b5e1844084812b2da25b662c48664adaf0c2c64056d1801a14cc39796d10cc95b5648587a1033e2422b69c909034e243c10656d197ea357c34b832719fd1b061c1803d0076003436085af0c22184c29885891bc6402425656cf95be1c7456e56cd962e2c4c5368a9d161a5b2e43696c98e3a50e2b63d50914c5565e487848f2b2d1b061c1803b007a2d4425687030d815b165fe8934ad872f4cb60c3bb06a91b0601d86c0ad7f2fdc58b46c1801a002448a86c1021200ac29896bd8b1215cc33f56bb8e121b12a5ac6f91c4b2504b594383807a0cac712918b07fa52d4397875f0fb21f2c0d3890907060832b51ce2d2d371d2c79f8a81036e29a2a5ad18b07e224d4b4d861326321e8c28096a3296a5acab58c3c925bd5a6e712969b23160fc4b5183fd001a1e8c35f85af0c2216f429985890fa21f74b5856b990424692b58c00d0a6624d419585012d615ade5f28b0cad6b24fcb558f3f158242e454056b39ec62c6ab58ce2d007a00ec004845d295e1a043328903122a02dc1068089034e5a940d496acad5f5aac49f56ad9c5a24fc3a596ab960221fc57f56a3801a1c245a885af0c2214cc2c48de2ad371c0cb51969a9b1b363454356a5ad4a2c6ab54c74b160936365378d8d160d5a9e17e93a2ad4b29bc5838f6d234a2a1a70dcb05161a29b470d8a84ad3f2c64b35cb0b1a962c42716ce2d16021c7457f4e259c4a0cac01d969f0e5e1d7cb52918b0a5a14bc1fe83f101fe24240d3802f0f0e557cb3582a305ea1f92b52c7032d3e5a8e3af872f065600f40068dfd12121afc36189110b5e0ff429881a70fb60832b4fce252d36462c1fe83f12d3e184435e800d0b5e14cc07f802f0b125a8a894cb1114d62c0c8948a82ad4700f401d867f1c3224543f084ab037e0bd4151569fa3160fc449a8e250a024c6435f969f2d095a868848f62ad3f1be422e87a312823d8ab4ec735038a24243c381a6ad37115478b5699926a24b421b896ead235a4457c5697962e2c4c6b18b04ad2b0d541ad83cb011d5a4e38b874aad232bcc69b8af69c4b1c24712968f0b5e5552b47c6c507e224d2712c32b1c4a1cbc3af968f231614b429783fd07e2))))) (q (q (q (ReplayFast.packedGroup 6 0x19fc804868112060584be0d6fb09595ed62f5853921ba1b9432c97aea96b2f4c1ab4f45ae0a246cb4249438f46140422e8f450706250c37194b52f695efe88687d117824cfc95257bd895225b4aebc2cd2bad5eee86e979d0a655ee665888f5052e0a6417b835b2f6f43445578aab156651cc9a457b58706250c2f5910d0dca19647a297b3af5e40243408e2b02c25ec601e84acaf5f1a04bd6d4690d913d163828f44af531c4c3d08e2c9e8b0e0c7a2800b09ea5e6a7a2c9432f3e0e0ca9286e30bd6140429985730b0a3d14bd186cb0f465ea424797ab1e8e1c4c71688af0faa242cb6a9202af57259c4509120af531b2c251890f2f065ea4acb88af0c2a35c4bcd57a98fa2228439d8959034a066c47482a32f4f102cbd2c91f15f55e8e01f979f8076057471586c8af07243cb81d06312113d161c189430b0a549437186e50a0200f401c82cd058a0afc2488e2b0d9204247a289591b221f444b84f458f46252448588f51c5a1f847a281cb0546102cb82891d1749250e1c185eb0a02115436096d119ca4d0c29c800b0b1212f4bc186c90e0a059437c8b7f128600fc254861b2e060be4b90494396fe1e8c37c82cd05924a9415f82c508ba5e7c1c68bfd12860a8abd0c37d12115e7e48a93bd06fa1a12bc1c3830bd64d0c67296d10d82115422e85010f465e0ca5a979eadb71be422e96daaf3f0e0c67284552f3b002cbcdc4bd0d915e3eb82891aaf07002c25e86cb0f461b240b2894f12ae25543848c51007e1e8415f8e2d11ea3d1eb82891b174912f6097815d02110e0e1c184bd1e8e5e0c3a896fb2f1e149ca5d9799af265c9c00757918f0222eabc7c4bd2f061d44b7d8f4707065e440b297272f1e5e5e290800eaf1f5e440b28f47097a5e0c3a896fb2ef65e5abc4d31506b55e0ebc794bb1e8e5e44bc19727097a0e0cbc494bb21ba5e5ebc697958c3600fabc1d78f29763d1c25e8383059a1254b7d97832f1a240c86e85890ae654ec33294e717c55e4e5c8800eaf230e0c25e8f4717224da4007578f9e8e12f422a86bf17725e3640883fd0d8d5e0e1668b37001d3d1e25e8f470ea25bec1c197832f173dd4bc3c165007d5e0e25e8f470ea25becb8cd4a91e3b3c7401f50dbaef65c642984f47af060e0c25e8f4729765e14bc3800b007e462c30d971f2db2436abc3c383097a3d1ca5d97872f13147c0075787a1ba1b1c084802b00524cfca6e577d96a600fa86dd0db2efa14cabc2c6bf0d864374b8f96d8af070e0c25e8f47059a5bec7d88b3721b6240c00785890ae6199402a8be2af032a541d28a48aeff1d2c5558a951b922c1a7a3c4551e8e3ec401f86bf1eea186c9a1977d805a535ab8cc02d29b93ec61668f9d29ad12f61c184bd1f621d4422e97192e265dce37c972cae4f00fc3099340ae272e44a8d86be9f635c4c7d8972712595dbeb2f90d1155e2acc558886f2ee95d7e5e98d9b8646366a5e8c31d07762f441aa511397ca2ab41858419222646faba0cb13153a2c3470b8a6c9f635dbcbaf9741095a00f47159713097a1d7c22e977d120a1afc36386f92e3e479c7d857719282597e55a977316353ec6bb8965f0df21f3c8688fb0aee31be43ec87cb12825dc2bbec383097a5dbcbb587511e614c86556932114b15dc655a8a9f06225bd2ba0c9152e265d7cbbf977cacbf5dc4ba0977525aa2504b2f577f89164172bbec4bd0ea20e0c798577b8bbe13d429857458d065d148045779955a21d45585777a8d21b12bbac93f156a5dce58a8b192bfe2a1abb7c4bd07061d44b8cc90d2e315cbe57c8af515ee2a4cb978a62ae331c147985713aebe12f43a89719071a12a401e8e2b2e2624d4363812d02120ca49de5713aebe5c64254803d1c560e0c15f82c5071a12f43af87512e26149c297800f2ee6151c1bb86c72e9e03f4bb7577381060204bb7c4532edb0a8c0175713ae320e3448a9712ae8324744a09760ae275db4b8c97410df20e0cbaf84a9057e0b3401e838d097a5bcc4b688f52ede5c4cbb8cb131636359458b576f8b1215cc29097430d095c4e37c975f095200f471582bf05920e343af845d2ede5dc4056838b060e1b1c0749712aee3007412090d114f62a841d59770aedf0e3422e839106ea5dbc1e29771aeba434453d90b915415dbe1eb869d0f9e31e4342576dae3212f43a88c0907195dae37c9766aed30c74686838aaecf1174b965741aebe5c64ba084a8ad6f2c4cb5b8b1aaecb5d645635763955e206c5585761962a206c58c57198e0a5c62bafc03b1c563d1a6bac30b1ae95d768688ab4aeb710348ea575995822f9455f5719ae321b0c35f815d1c565d5e01e84a2ae3312f43a88383121e3cc648486c30d7e017ca8d44bd897a0e0cb2881072a361afc1f88935297611742808f312e315d564b688f50fbd3cc624d8f30aea7126437c845d0a023892a8dc4f5001d12f625e94bb08ba546cb28892d2e3e42dc2c490dd0d7e1be44a7972caea357f4b3e574f863a0d62a39d47314e55d368689736a95b52b453f574b87320ceaba4ca9f07322a1ab47c3bb19d1546eb4784bd08ba1404b8c951aae8f2454341867f007e5d160598555001d5d0e059800eae8300f4a0c573f878e0d5c2059716ae7b2c4cb9dc87f16195ce6b7993a2ad1f1c14b474f45ad065cdcb428f45237d5cde5578aab1a6e2ac2b95c3cb06ad) (ReplayFast.packedGroup 6 0xe0c5bf85eb0a721f442c496d11c1213cc27a850119be10fc78d87a32fea117416282bf2a7a0a8a8cbd19728b154f60d496f0a86f560c15195d711ae4b4630e803ea32f0ddc70484f509e65b4478d84f70a020594b6d96fb2a7a2cda78dc49b093a00fc38488a10c3938261bb83830bd61b2c22e895725a2197c37195252fe63c6cc00896b30221d443af852d0f9e5c04b7f8dfd2e16465c243843305ea0a8c1f683fd04c22424c02820f286e3824b5f543789be090495780cf286e003a704c3912e5a1be4bd98a931c121a02b85c75f0ea20ddc1c185eb007a0afcb85800f07da041c0308dbf0cf62422c08c38325a25fcc2f58f1b3002255c1bb85010f46443429987d53022549421986e30d963d1c13297010e72241c9a8800eb0231b8ca9286cb1e8a5c044819810b0272c1c58c8db116356046a9297f5059a3e7435b867eb0031f643ee85329e373c6c968837730021d44296980f0fc95e7e0b2979eb01f24446fa580187060ddc96895250d961b8c78d85010fc23d141328731101e1e046fa4f1b87064b44bf995250cbe0ddc2f5845d1e361d7c3e596ff3002120c21982f905460994b7a980d9f3e602e49f94ad30122f9457a5809961229a4b458a98b00f209c44389d2adeb2a7c54383092de960169cf86770d9160061c192d10dc60ddc78d87cb0a5a1d44bf9895712da5a8c8cbcdfd2fea465c25556a3807a5bccaeb4f1b87064b4437197f32a4a197c4ab83770bd6117428087a3221a14cc3e89801090a121c241843305f2601470d96a304ca3c6cb9a56a39c5a5a94b5196aeb00b5494219831f2dfe5ac414884070d72600e8a58680b0030e0c2f585330b0a4434bf992d10dc6255c1bb896d2bae5fd2bffc32b03ad5ff648387392f8d5fee01f95410b7a2042bfcc5bd007d5fd6bfa84ab02c2059434057f5892e417480457f387064b44371895706ee122424e97f32fea1f644b897f78e0a5e245e48ddcafeb0ddc24c838312ae4b4424e97f30ea214b400f84890dca05ec32f85eb0ebe5bfc1e780e7121a1c146af8cff0d055fce1c189570bd65fc68869788afd31c244558f049e8f38b47a3578b912a203abc4c7051bc55bfe18f9788a5a30e0c4ab83770f46339467787510ae61f343ed87d72dfe4b42b80d6fb04ca203c40985bd11754b46bc596fb25a25c042de881307fa1b22bf2c161007d5e2e6fe972eaedf2a6440d8a9aae8f2dfc21f9070adff250c1c14d6b90da35aa1f6c3f907da0a8a4a1c7052fc90dde1c189430ea25dbcb7d8377001a5e2cbcd4377aede250c3a896fb06ee059482e52d18d6e20348f3c61b1175255e32c92d086ef255cbb789430ea25bec3af838308ba14043d196ff0a5a197c32c86e32a4a0ddc1c697b1095a05840ab91e72e8e1f3cbc8c55d0d015d1e00f90d101be2a2452c8a7315463d4c7c38a3f06122e340098569155a14ecb3e51e7ac7e24148f34377adf60ddcbf487d92f223c6cba357e988ba43445598a59156a29cc1d790b9127e2a84435848d20865d1ab7fccef25a215cc80496ff0959255ebb789430ea20e0cbf486b712ae2032bf7c35506ba0c8c04757ed87462e32b1fc9091eb658fabf5c90f18115fa6bb789430ea25bec1c1890d12125e6cbf286592a4a1a0c0b0805d1e36003abcdc00b0b7e5e6abf2ccef25a215cc6f1576faede5f94bb557e782ca24443818c51007e0b343d057e58e0a5dbabf0d7bd2ec6246abefc6f72b225e0abedcaa515ca014c53c57a395be5e8c57257bd9a325ece5418d0b15015e761ad8355077e023abb7d76f09ea5e741c157a397ca2b72bc1c13902760d6abb7c94307065f7cbc197a30dc6196432f86e50a5a1d7c365845d2ede1f94bde97b10aba5ecabd8c03b2f615ef6bed97ab877a5d3abb7c6e30cbe1d7c2f5845d0f9e5eac1c6976f2ebe563c8f357ab8f9e1b8c32f875f0ea211741bb976eaf475e0c1c197df0cbe250c3af85eb08ba1f643e597ab2f460e34baf91e7097a0c84be957a388ba5eac2f58bd12f455eae8688aaf155a2f9455a57a38dc614b432c86e52f465eca1bbd74f06ee3022bd1c55d0076182cbde578387065f7c32c86e5128614b43a8979f2f065eacbd197e11bc55f8e5e99662af475e7c1c195250dc6250c3af875112162424bf184912f46315c26284c10546068c13b57e392e2128c1668958af570e0c4a187512fbe5e0cbcf86e32a4a197c372875f0d9611743ec87cb2f565bcc30788eb11ce00f4304895909461b24482810923ce002413b82a308163e7c48f82b0af57549437186e52fc61244bd597a2afc75e7c251803d059a0b1415f8e2b11ea0a8c364894908a6379c08457e1a73e357c70286c8afbf0e0c67792d10ae6378cbef86e92f655f7e80485eb0dee04bc34081610d9212b401e8e2aad870c74b6157dd834e003abedd6bf2eea4b5448d8d192ef25d82becc96519b95f5e16282bf1a360a8abeac3bf2e9d5f4ea8d86c8afa30c8c8f35791807600e4be683270e72410cbc889089e37098c01f87391e355f3e18e968eaf9b05840ae800f06520182be5cafb15525e94be4c419082629d2be3c061001d5f0e5568b8d14b10ac65598a9d161a0ac453657bb9556307c55e57b58bd65eea4a1c3830bd644344a1890d0e0a19fc2c497b49287250c1c197c302ca1adc38197c59f6200fabe1c943070617ac88697b50b12)) (q (ReplayFast.packedGroup 6 0x2a1cc38c41907d161be7c695411f1a613c2b98589308614a433298510b7a6194c2e880f30db240cc35c68530d30154007585d8cca61442de985d30cb1ce4134880eb08714dc22a802b0d7e1b1c4068f6500b65ce648186849e5750747c685012e7217ac672865f2a4a14ccc0085850fa2610c01c8f2b10d6619435d880710123d0cb1f9867120a003c0308ce9015e028c1ea5867864207140d3835906f60832c32d85f001e040c36486f902c661841918060b0bf1ce413188129e57610c4b69845208623d4007828f052e0a6440789072ffa0d6c04a80af1e560ac2c21c96d2a8223d414782ed2ff22042b9cd41d1f1a610cc0087dd005600b42ef981b0d8e36dc7b280092a822044137803d05e25ce2c22c0f902066152afbc38f070e57dc00758439f1a613c2b98589308636dc22a86650e0e1b0c09594690d01610e7c695411f1a613c3e8941d30ca16241bb87a3308614a433298510b7a617c39c880b308a00fc105802f05da0b3ac21c5010a6e115401586bf0d8e20347b286f90e26010472e9842b0cb3e34c2785730b12618e8319852b0c3434449e8ab49e8743447a1585f901e09a4c2ed85930b7097c01f5859b08200bac2bc08b01066156c24802eb0a72454c1a890901662d8ac28c6bf307e1b1ac27d0dd0fc6224c6bd584da0ce0e3a795ce351f3e3cac7a1caab14b251cc84e8aac9e573d0c1b3845f157a296c7958a74b0971b0c58e80573093410c0075847ae3e0d6ac22c02b0a6e1994c20c081001d60e6a34838ea8ef117c54e4e359c6a51dab54c387001e07fc01f550388ea2a3a7c6d503300a60747c68589308214dc01684550d8e00ac7b2800904ea1f443ee857306ee60e4105815f0e0600fc49688d32d51610e5838ab5161e29bc54f8ae5062207941d189010e9618e469f93b106ca06bc4bb86052cc960e6c0298393083594485b983f82be5c7ac1cd80530713e36a819805303a1be4a0e837721ba14cc29a86c7005624d460780e91eca51a42058e4d00ae017cc1e8e5d156a2a7c56383111f1960f6c1d87e3077a5eac1138384b077244c484877f071d60c6c188e24b05f3cfcb9dd73b127960b63d1982aadd732ac1675503aa061be4a0e83770a021e8cc1687d10fba60cc37c850130763b3471696eb305d3b363818707122a1e7c01f8ecd001d60be712893d2d5652b41dd982f302960ee28096b2b07314dc22a86c7005651a4c1a57b787765edac1ac9150d0960b637c85010f46437429985352d6600aca6f8f6528d2057c02f98350fa61c0c01f982d306f2454b0958358f4660ac3f187a312260e3c3bf8de72f6d60cec1696b2b06324f4c0a97b9305f21fc79f8b0cb05b609cbca8940b0575accc14ce252f2a6086559847515395e56c0f84753041540ea0e979530361f443ee981b28b260a4ba987a30a025acc32f85290ae61624b5e8681120a0254c1583911f0e540c7cf582ba6425d047e9981eb053606ca2c85290f46418cbdb8bd307765d4c32f8356b04f2acc5868b13153a609643f8b4ab0436084555581fb03e2a52c11c31108ea39845a591f9215230f420e8ed513a560867af8aaeb03f2a647c18f48b03b1afcba98454af732aac2328abcaf2b5164c0d87d10fba5ee4bca82b0af73606ca2c8585283a25b428087a32d66418cba986cb2f71606e86e85330bd61afabdcc65f2a4a5ee4704981995661194562581790fe377ac0acaaf08ca2b02c08c1b7150960163718ce4afff0bcc47a57f58e125fce385803eafcf39e426d5795aea61b2c70442b1956629b454e8ac50746117c15857538d7e5e14b85c03b1c555aa647482cea83b5074a1bc5890ae65e22a0ed0dd0a6617aca0e4f1b88be2af2704d7bb123e345472148eb91d621d44378b0891d72c2c43f8b1087db0fb41c1c31f2ffd0dde1bb83830bd6117470484f509e65aa4bcf8f1b0ebe1484a1b8b7f087e41c4b78803f11d618d48cb896f098a0a8c1fe97730d91465e8cb894d0c3923ae70483772d525e7c78d875f070650dc5bf843f2de200fc27984f50e0623aaa1bce091e36149c1bb96a92f3e13d41c185eb286d5bc616282bf05455bbe56096db90362b0aa1bc45d0dee03fc36486f9232e5cb2475c6c907fa0fc415188eb286d5a8e364812f0ded3c6e1bb8e092d520e0c36585011e365a8c3718f44ad5313dc27a88132df62cdc1fe86c902ca5e52b51c3830bd614e42c496d11e36382427b84f309ea0ddcbcf96a32d525e2437996db090a00fc381861cadb72dfc21f896f125d5aa6bf390fead470ddc704979f070617ac29c85891e3613cc36585010f465a8c87f8f46ad475b6c8cbc49b0e1200fa78dce0909ee13d41bb8383232e5494b5f8e09232e147c1c195250dc613cc27a83770d9614043d1979f1e365aa43f182f72d465494219848508ba38b482e86c907fa0a8c0d496eead5b2a541cc8a7cad470e0c8cb95251c12147cb5487e305ee1404365837709ea13cc371979f1e3611743d196a32ea65acc36496ad07fa0fc4a5f56a98706465c37185010d960ddc70484f509e6549428f979f1e3613dc00685eb0fa654f4b518485040e5efab51c96d2d4612aaa9ec325266d3c6e3d1849b09123c6c01f88eb11ce183462b86c90fc638b41fe83f1054606a40e596a90e9651928cbce0909ee13d41bb8383232e2dfca9e96bf84ca204aa9ed19706ee) (q (ReplayFast.packedGroup 6 0x6316bee8269001d5f76407943f2fb9630e7028d5eb1831b0c36387091c5562fe1f1814901e562f600e83d1048162ee5548af514f6503457b584395522aecc218a92b1530fa41f282af04ad60ee07c802ea83362a438586c306ee36c4a0c815b1d3600ecc1d852d317315745fa54198e1600eca0c510b8e1600ec88586c30bbe38ac44a9844b16f00fc07e98b5b10600bac59c423154162c644a895eb1532434c5483770e0a62c2840d0ef123a247c1f483e30bb611cc4c09080b1632d4c4b088ad007d3bbe0968eeeb15f08ac26a58a986ee1c14c5458ad879e0372c55d58f079d62a64868f8cb14f2bdc5b48af4b14b01fc5ea58a381fa003ac50caf915522aeca7c8a9292a3254435f587baef661dec3e803eb097135c26d83cd1cf160f671598750e12257ac1dc705121a1afcb5e977aadfb5bf4539581dab9e06eac02cac308be2a6ab4ed83b151d3dee32981230c9d3cae01f8f7b001d36c66d898051e565a7401d8db71c5616dc49a8bfd125a25bc6d898052d3a36dc22a90dd0b1242dc031892d007638ac2db89350816162c8c0870b0d86612c0a9815b168a201c4a28a7b01ca24241c8830706755ce648493570e7261a2b4ed69d1b626014795981d0fbe16242b997390a5224b4bc296c50e0a25bab9cd80508aa5ce435f583b88be2ae2c0ed69d1e5660ecc3d87e6ae9b0f54674569d9b626014c0e86f91e561404ba687052d395d366d89805303a1be479583770a026284ba6893530ee5944496812d0b1225bc70287e726f660f4b7c574db14236c4c028f2b0a0214d43ea892d126a25bc223974cb14336c4c0287053039627e1e38358b1170424134861b0d89621ec3e85b730ca203c12f9858b0fb20341638812b0270e641d88a3c9f3b2aac5a58a949b63621c3838f2b1b6261f4c1d87df310e622c4b58f9ca90b431443a8a9b1b922ac2862caad1b922a5a7ced83b0e0600fc2c485732e7214a437c83770a021e8c86286652a4a1adc12f8f9d102621ac389893d30254316381803f290a627c37c825f101e21ac49e8b07218a604aa42d89f005e021c0458137010204c4a42589f92061ce4c35548580c600fc0079485120a0c9ca738684a90b614c71a800f30ca0b047be84db035255ec19e8a85290a29f2b9ccce50a6e1154015802d0d8e51a47b280092e725372c4dc8ad1f39624e0f981a6b11f2a54ba58a7cb10f3cac6d8987d3076622c3ef94590a5215cc2c4988f0d96197ca92867f2012240c482989b310e624ac4ec1bf034d626e0e5835b17aa102c149880f10d6247cc4ccab31cbe2c6ac4bd2c501c60f340bd5895807222ecc225893962e2c3458d9891b0422fdac47c6bf0b7a1994bc2984b311b00e445d588b9e5636c4c3e983b311350dc3ef5887b10a3cd46d18aaab10b2ac468c8a82b10722b412f880eb103040c007587f960a599c586583b8faa3c1c398983b21ba14ccc0d880d29be22a40af803e9d37242c74d587d9b623cac3f387e130f716242b987311e0e244487f8707007e3f2c40787a104be419ac1dc7311e0e339429b8455005a204c6db826929b95d4e3828f8cae235c14b4287472e215cfe45881fb0f415a8636394690d094706b82891d2d093e364b098750d7d36c679583770a021e8c6d891c11f1a14043d196a12ea65944c3b86f902be162432e85330fbe00aca348e0530765cfcb59587983960d52bcaca9522aa2a6abb8d15515855cfeb4287a32e7e5e54bb8573fae7e3f34c2bc357046e0d6ab50cf8d0a021e8c29a84550faa1afc37c96852d422be2b8dc6f92d3b5be4a0ec8eb12793e3628087a31f1a470636585eb0a661f547a34f8da83a5d4c7c685890cd65fd429987df116207ec016890b12b63dec4b8827523815076b8285010f4614d43ea8e2d2e3536c679583770a021e8c3f385890ae65074c2b98770cbe5494b4e90d12dc62aac5578ab10e2e36c2b4ec7a32d661f84b4e90ff2cfa003c37c80b330515a76190969d038a61b2c3bd7532ca260fc33258758c2a38aac36c29306b5615e3f085010f46339429b845500561afc3638db70df251a4702983b305560f67b59736a83b3caca1b87e69f1b5d4cb2886650e165c7a795c3771f1a3cacc028d53283a60043ee802b0bbe14d4c0d86c730a236dc49a8c0f0df203a47b2805b1c0a102c7269541307a20441268e5d156a2b1c54f98438622117c1f0541d9f1a613c2b985891e5660149ce8cdf126a234ca0e8529216e460409b845120860a4cc3694f6aeff2a842358a88a83b6014c214f2b9f1a0ddc280941d1e565dfc2f5895719ca197ca92910d0a66600417c87d11e862f4cc2b987511a6136c66781590d0161d67a198452086003c19180b100c1615e2f58bd319ca549417c8f8d06ee615c469986f89b6135c1e492aeb0af17ac2998ce52a4a197c82198570b7a1adcc2d880f12065af2c2bcf9d10223dcc95a8bd4aeff3caca0e8f8d0a025dfc6db85b708aa4374c0085890fa2615c46b88091e861994b76c08b01062f4c01796ed001d615e7c6977f1b6e43743e885890b6e600422a941d0a021994c2b8f42aeff3caca0e8f8d06ee14043d1986f30021f7417d802b005a177c29a981b0d8e614437c80e91eca016c33280092a8253744088713268e09348338697003a5dfc0d48241078e38d4c39894130422aa46e483e9083229c2c39cab51636) (ReplayFast.packedGroup 6 0x23acc74c93f1526632e23a8aa8acf725acb3d852f17a663a4c6498cb2ca163a6b3d875f0ea21f944888afd0a5e5d7cb1980b711ae1be47988bd70d0559ee3af87512cf61f3cc7498d6acf7190c3d1869f0fca2444c6b967b2c660f5472e86f91e620d6432e94e8b1d75b8457e8f6b31d563b67608a9ab1d75dec35f58e991d6639e72f977f127d639672e86f90d8a3cc4c23540397a6500ab3dd6e3310e59ecc664f31920a0c847984f6b8df2235e7b588d7155d635e55a8b1931ae2c6ab70c7a30f9a1f6ca9f88eb182a5b84c70d0d12641637ea3486c2adc315cc2c4875f2d7a24143619725308d54fe58c8b15161e29bcb658a9ea04f37ec04094191b621d441bb953f2dc21f9448a98df0166409ac6fd06326ad634e57e985d91d6454ab70c75106ee617405996e1001d6176c2e905eb1a3418c1c7553f922a1d7c3e687db0a565af437c953f2d865074bae58cf949e206c52658cd9562014c541567b90363b04685886f118e231409285d32cf5621e5578053150161ce02d800ea97b52f4541585d9426244c102800f06520e3aa9fc6f9283a3b32832d0651569436e5578d4b15593cce5568465157d37ee0408dfa9d9b2ad458d8ac72ec24dc26fdc03b1c5636da46bcd6515610206a0c8db10ebe1d4404087d91bf614bc84088d72a7e203cc328f330d864204a9f880f30ba19b44849591318d349e4cd899891af63346d887511bf64204297941901021f2c3ec87d70ebe0ddcb798ecd11ae6114c6748d7807208346db90810aba235c4698809319e040c0ad81531a4e003c26e8bd3034e0f4c4828cc29d9b1f643e58039041a36dc4b68ecd11ae2024c6781031a4e003c2298321034d3cee4b68ecc9e67628cc2d8f7e9e2f03f43614ecdac92203a6fdcdb101021f5c3a8977b21b6203440988971b6e09a2040d4191b621d7c3a88dfb1d9a02043e68f0730e614bc79d8ef10f9e3c1c3e68f17120a3ccc4079865007e0b0cc6898872c561b0c3358664b1a3628c01798dd007d3cee6d887510ebe50646fd8ecd01021f3c78383770f9a61cc2978f1712d63cec3c0963f318d3cee01c98451e7549a602992689e2f631cac8954a9a4f611407c88092ed90206a0c8ecd1bf636c43af875106ee3c5c3f2988b0a5e42042ae808131a225acc6498df1212638c36186f931c20c8c02e803f19860bbc0bc84d702260e4434f98d310d6203ca42824d156a2c6c54384191a4d638637c9591065e6384c3258e382523812c6fd8cb0d8619b43328131005e3a6417a83cd09ad632eb8f90c31cf1632693c823b09b5631620c9269969629c2040d8d10aba49a404089052b22631402c805d007e632c661817cb18b0cbc01f81a3033e619416082a3317a00bc34b9861810e1992040c909318a19b401f866530fa0204c43802f10120b0415152698aba6344361971f0cca1a5c8a58689120a631401f80fd31913c5e6d887511e2e42062de92689e2f0ddc6d887510ebe50646fd8ecd0fb63c5c4b5852b30c215cc2c490810df2637c482868519fe029c007832130ca32acbae58df921219ecc62803f30fa1af403098dd005e629403c813107a649e2c6ec25f312b0bac1514fd986220e8c7ec5861807600e4c4a88bb1e773cec26d81590d856156a42893ca10336c4a0c90809e2f61542de8f16b0ab50646d8852b1d9a1f6cc688dfb0ebe1d4484086f930aa5de6bae90d12ef26182c2ad59106aa0d6c1ea808500f600bc01f825f2fb9420629598d10ae616243af87510d865af4340890500b66312766cdfb283236c43a88377210261543f2988b1d9a0f04297896b24f2135c17782f5005e3bbc0b9918ba31600fac2acdb10ea25c0a766d0811bf650646d8875f0ea20ddc3f2988b0a5e3b3432e98dd30aa637c933c5bd24cd637e01f869702fa632ac2ac03b0072418c0ac816302be22ec030813d30a9637635f939f122a4d2c813d02712113b3633298510b7a4e7cc6e86c3306a3b341b89852a097412c56158ddb12a5c7ac6dc3ab2171632ec3e86bd027a6326017825f05d20a8ac3dc31d077a0d52840d4191b6216242b987db318e0c74c294dfba83236c43a88dfb21021f343e78f0730e614bcc645873aef636dcc3d50819bf66334a0c8db10ebe1d44c6587e5311614bcc6d86f917a6102c34f98e3101e0934149802f02266374a4297491a4f38d455a8b1916362a1c54f98731a4e4202c6ed8df1c6a24f4c6e8ab516322c6c54f9873008a4202c71c6f931c321acc6958df927a5d22c6ec93d06762a1ac6dcbd308161afc36185bd01d26254096971f007e116433282ef0526203c34b943f003a09041c88e3531b62acc58d982107c9636e48e891f0bb62bf4c11caa930462a4ac6cc2132129622ebbd853121b62034409987d00560024c45803b1175632e6fd9419319636c2c6ac12d1c0937ee6d8875108a637ecc50d5911de137ee2298fcd319a50646d8875f0ea237ec298959108a63f3448498d131aa020c1ac8665072219b4361812d08ae0a4c407886b31426262c6bcac707ba2a7ac6ad2bf231663126fdc4531f9a50646d8875f0ea216242b998d12e4a564438186f91212631433d803f30fa1af4030813708ae634c1498dfab1a724f457e57258d865c9434058d180766254c67c7070d855c0e4899702b19b36c43a890632779632e3ed852b31932f4cc63d0d11551)))) (q (q (ReplayFast.packedGroup 6 0x3d2458159258c2e186c3d059238656594407f85010fce14a401791c184c21004205843f23815d4e4859752b243635404083050a6e14d422a802d0faa4d046db86bf03b6003cc8fc70306561cd4b848201007d635604087510ebe6354b28852f020e03fc01794c312121e1c007991d84c2069ac6ac7cd01021d44bbd934129863bc2c4fc227059d6046c088a6cad5f5abc58c9603158d5abe437893b21722b0aa85d50b15353a7655f846b152d26267608d0b1036049446387f70ff20a143918988995709b4204430581020ddc18f8305195617ac32f9525262a3a74b7f4ce5952a2af423596ae995702049fb83050a0233942c4865d31aa4374299981b26821794655800f063e1cd4c855755863e10c4b584cab863e1f8cc8795210fc61be43d18359313e08ec382975519565acac89ce25321a2c14b498b12b21b607c48e98d788d62af44108ac0b1ab1d7cc59c52f2dfd339604083050cca020c6729147301d339618286650106003c040830506ee4cd4332808b010662ccc6a85df0d7e14a400e87e31b6e635c3818ce4b1ab0c7cc6a58b3b1ae0c7c3a8875f0a5e3dfc98a98b2b1af0c7cc6b87df0a526352c6bc31f0a5e635698a802f316763542004ce5863e070401f826703e60bc4200834f04810c160408377060a17ac6728cef262a310408398d6860b0ddc04098b3063e0c142c485350ea2642ec8686beb1a70d6c06d8354860b634c29b802d00561b0429a808106ee62cc9a093f7063e64743e887d5322625ac0078db7060a10c4200826705fe135c26d83c902f10c1618290ff0e060c7c39a803f0402099cc8582ceb23b634c04093f706ee62cc9a085010f46003c98c99130d7e60be37c96b3323660bc57b591bad5624f27bec03f2e123df4c8cc2bd11e9645e01f81ff2e11644ec6986c12f11644658d8b0f163229bc5638b152ec235aac69c08131a61d44c075709ae1200fac69c75f0ea202041bb98b326824fdc18f98d30fae1f64298802b005a17949b79913322a1afc3819911117a3df4007591192da5924b5388f53222003ac8ad341321d644e3eb83772eb94dbe18f8431229e4dbac88c2bd034d638644a9672b1a702041bb98b326826384c69990fa632003ac83c80d30fa22eac70c08106ee62cc9a0975d31af1d7c18f852b262a5bfc2008c41163a6356130800eb1670c7c2ef8455262a1d7c2008c412dfe041c58e82612a356266b558f9cafbf08141c357a7b0d24c7abc8c4752d5d436602990d915055ddec2896511c564cbe01d971e9b4b61f48408da4a4d311d45494db1aeee1a0a6d3d32f14e5255e35b896130ea22b440483030545250e3638db71c0902066d887510ebe02044ab8da70dc633bc2b987db0fae250cc6386e916fe1b8c2f58bdd089a25bcb6195912f220d541e4808f00aa1a0438187070d6e00fcc3e86f911ae2bf24a1c0811b4e1b8c4a14da7a4d236c46d380810f9a33bc32f87cf0bd61d7c3a897a70f9e1b2cc5098d4a4d30ddc04089571b4e242cbc487831cf5369ec5980810bd636c43af8da70fae1f64677865f24d25e9ec639791ab222f52934c6cb31aa1b2cac897a706b5369ec59808112ae1b2c6d8875f0ea20ddc6d38cef0fca1b9432f952512d649a417a97a73192135c1e681791d3200ec6679790a4d349a4a0c8ab316362c3458b8ac52ef321d46ef5269af56635cac8835b052663bc4078d1b10d662626d3c9570d961d7c2b9852d0fb65f7cb718da70df25de26d3c6812012025471a8f9f310a49a452c8aad1b4e2a22934cd19150e29fc43a9268b1ab5064b7157df8bd65f7ac59c3770102255c6d889430a5a5d72c55c32331555d7648697891cf6594e30c855ca833247c8a9d7c9316629ca813c0a9007d3cc648f891b1c86206c692cab1183e2b0a040cdb1283202044968935204e34943e587cf12de5b1422385df2eba6334c43886f22a53496a0c90271b62020449689350f463cc4297965123022ff4096946912de1f64bae98e121a22abc556887f127a353c37c853b1a493cc6798875f0ea25dec298802b321e1f6466f8e4d2ca61b1c35f8db70df263549de9906aca72c3c5378ac72b220ed49de9851153e4194b298b8cb21f25bc22384c9099a61742058ab515ca2a1c18591d50d8e614435f8db714a651a4c6a80e1321b19b44845027a04e36c43e59419010224b449a875112de5b1422485df29ba203440981a332171e04484588bb19a642cc458a58b217014c53a8a5508ca3fb2c84ce5f14b22ac4c45caa1151211ac7f650279b625064040892d126a3cc43a890270fb2622c2978dfb925a37ec49a51a7849a469ac80cc95209624f2813c92d126a3cc43a887e51eae177c8c098c69e6314ac3eb8dfb97fa25ba040d4191b621d7c3a887a3010237ec81387cb0fb26404c8498e115ea2bf4c82887f0a5e58cc49e86f91e624c846a78e5f17ae2f5429d94e70d016426c808db1204e1f643e587d70102506457e977b1a8e641e8628dcb320b2abc5348fd915316406a0c8db1204e1f64c6399011b61640e56283b514d9640648a8751181163fe57a8aa9302e2aeac7ec87f1a9e352c49e98fb856663e630198f782a242fac7ac38701960e3ac79caa308ca2adac75c6f92dc324f44a0967bb02a21fc79950279bf60204a0c8db106ee409cb7098eb2cf6631c3e798ef2cbd63c630b855cb1df) (ReplayFast.packedGroup 6 0x1f2c46980ff09ee13cc00683770f465ffc18f84011b1a00b413898c185864a92c3bcabd193a2a52bffc50115e6648c57b4d8b81fe362cc3b97feb13f07e416758778a4a55644b6582f8d1a2b2a6c6cd8d005d362e6c597ff8a021e8cc1757dda95a21fc5868423157d4c3637c90509c4b0974c4f82a29b1b097482e4d8b8ebe1494381802f007e0974ac1467b96c613d427b90810d8e03fc6db86f909e60ddc28087a30cf6362c3e9930d063e36342059315087210c42f29677113e23d415e87a112263894b594b27964e5d4e1cf83a314b53896712990d158a327454e5677807e0bf4b994d8d89ee10046c682bb2ced36360068d8d04e14c366c587d316c613d43638db709ee420433d80ff06ee4c34381803f113e5d4c01685e52ffe116aba9cd8b16c613d46db87a30d8e03fc27b90810cf61f4c1bb930d0e0600fc44f83f708161be4280802f2ab20a6416782051c4a5accc86991330222c12986c00d03ae13dc279930d005e1794a9e9753113e23d415d82bd080224143d05753801a00fc138820708022414c92530d89ee363417696770545363601f9733051e1004482832527fa64926c5cb6309ea1b1c6db84f7210219ec07f83771b160c7c6c6851d005e4c54200825d051e5ccc01f4d8d863e1be41bb85010f461f8c381803f05e259dc2009315261a62226c5cb6309ea1b1c6db84f7210219ec28087a31b161f746c686f92f25362e5b184f50d8e36dc27b90810cf61be428087a30fc65acc381803f2de60bc46c557338c1a186c47a570db112389449e8e9d10fe5bae5608c9d153159de12e82c72e1a00ba986c5e51b1519ee07f86f900161d7c29085270fb2149400f802f0e0600fc12e82ed0546102c98a83f50866024478396f3231223d448a866d0cf6037c435893d325942066db908130ed3c1e3a8890896c73c1c040837716c65cccb3b96eb26195cce98c86bd19555baeb998e07920e1af470356779e0e02041bb96771d170cac745567796c602041bb96eaa21759dc35e8cab16f21024132826b005e04dc007910b2e4d5a96b529906add75cccb52c6bd16f2100a986d6770bbe1af46558b792cee1af4840930cacef1b1c1fb8812a74761940074cab865632aa986c40904ca09acb3b802ea217058c0304bb18e160cb408392172e4d2d8e783808106ee2e4435f86c32b0216f4132910b04ca04145c88bb1053a2d8cbee517f912a4c32885d4c308013df617e88f49e0f442cba98f7d01020ddc9d186870d8e36dcb528f070fba14d449a917f07ee234c474905d238307cc1674f07a7461be478391c11efa0c1428087a31b1a38b449e991b295a1d2c0db8a6710fe29a2b52c08127461a1c6db975306560ddcb52840104ce4172b52d10b2d4a60040168f7d23820c1404093a30d0e1b1c07f8db70df23c1cba983770a021e8c1fb845b05f66224381803f03e65baac44cb07162a3cfc58d56a5a3823df418293a31e0e1e8c71696a50df21404bc953a3a2164704040975306563df41bb981b0d7e5a7c2c2987504c2100421f829908664e8abc9ce2d32365a6cc08874a9c37339470d8f3f3241442e7838f7d23820204ba983770a025c6c88551c1aea63df40408377318204148e097930fba43745a8803f1146099c0f982f1059d5e4e7be8f07286e1f8ab57c8a312ce5ffa8e0cf7d1e0e6222885c32b0a024704b4f4f7d9e0e020418285010f461d443af975300120cacb5787d90fae007c8858f7d19be24d4205843f08823dfcb4f91892ef602443638db707ee069c0ee87030df20cacc8b83cf3216039cc9689411d3a352c5408adf18f629327becf070ea21d7cba996af0fb2442c3eb80810656242418283772f261a1c3638db7325e0984200843306561c0cb79896d1ef964be07f86871efe00bc2f2832b0e065c2474f80ff003e116c6fe840b0df20cacc85867b0e063df426684c901ca64b4828d051127964b65438a9f15ca294cc27c30923a95e4e19586bf2d3e38acc8e803d309d442e040832b1212442cbc98709128e6356b798f7caf270cac35f969f1c56098401e96d2ad5f0204ba98f07060a0ddcbc996990ea20cac3af98d50fb644e4b4f86871b6e5abc3819708ad5f07cc82e569f8d7e1b0c2ef80ff005d44e619587a304c2647420081dd2abe10ccb57969f221244e2b57cb232d5e23ac49f8e9d1846644654c846b15815abe5878a87162a2c6cb578c22b1ab1d44195875f0f461f9429598d50df21a1c36380ff005e09842008433283a6442c6ac32b0d7e1b0c71580ff007a00bcc8e984f9bfa0832bc9c0810ea25d4c1958d5eaea70204b8986872e653c1e04083772ea63c1c94b98d5309e5e4c195826d325700fc0828408b09f1f443e9984eb25310fc49a5793b1aa0204bc987d521ba5ccabc9d75331aa020439883770fce1624bc99927120a1e04b99880f0bbe115435e8265005e199409b8402b24f003cc8fc32d12116356ba9873101020ddcc6a832b1cd61e0464858d5aea6020494b8f0706ee6354b9985df0d7a647c482840308120a4c0178137007e058cbe3591f96f23242c6ad79301015d4ec6a80812ea61f44c0d90dd1b6e0c143e99341001e14cc01681db323d648eb498f4910426042c90cb01150229a454c81b725595d4ec6a808106ee14043d199212ca2041cba9800f32461f54c0d86f92d325c14b598af71aca)) (q (ReplayFast.packedGroup 6 0x3fc09d840306560cb4be958958b7e003ac44c61d0d765c6ac23c36f060a17aca36583196362c5c5628b0d24162a72b6dc91f12365eccc0084232db560b63af830506f60dbc2f587d72ef614c427986c9025e0414017982d087e41c447388d325a2560ac16c30506de17ac3eb977b06f65a8ac0fca5f03ca2a3ac00ca811a1e2b02bf8c1cb06b13d1eb7f831f0522648a182c30506de19642f58f472fe151dea3b8ab2a273225459b4f47860a0dbc32c83770a5a149cbae4e1b8e3a1dda182c36f0dc61b2c1bb85010f46386c18287df0a3e02047a395252d6a241c39c973122ed0c1670d836f0dc654941bd83770ea21d7c296852701020c14b5a91392e625c6ab5ad6bf0d76611a70dc36f0dc6549432f86e50cb20dec2f586cb06ee14043d1982d221a19fc8048903120a386c27a851f0d925ebcb5f87e3020a6004b5a81cb2dfd5ad6b598b232d6a2b145868b131a5a2a72b5ad81f1236635cb5a56ebb2365baac00c2f72ab2612c20088e711a64b4612e92d09c370dec1b786590bd660b4886867f120a240c80486e32a4a0ddc28087a301020c14c009309020e1aec00796bf04c25acc200840b2ab2386ac16c36f0dc6549432c837b0bd60ddc3a8875f0a5a1f6429380811bfa60b43648107020a6324482800f04c2069ca4a820d12da00f4c6a582d8d764e7c984867eaf27104c55a571b8d9260cc8bb832d2a355bceaac82651d16075ca4ac2f92ab20a8a8e4ca6903ca2a621d6ca6b162e2c0c5588a83149e06dc1d68bde9f8f55642024baf95f619ee5548c1f15750deec72870506ee0dbc35c867b16fe6224b3a8baf06f613dc27986f90bd614048e4971b12225c6c37c96f911ae24f44358fc6a39313dc279875f30561f3c7b298c717ba4604c4a896e9ecb0b1cc60437f85ea2ff426d91c909ad0deec72949506ee0dbc35c867b16fe59d45d7837f0bd63d9429c87d119be1be41bd4baf887e2ebaa4ac36f0cf62dfc384870b12c65bcc01f88a3292919ee1bf98e531120dbc35c86f90bd61b2c1bb85010dee04ec33d87052cea3d1427b84f315fa5e4cc1587cf325e6334b718d0b310d60aea0e8afcaf27101416182c7254a507233dc36f0bd60dfc37b813b026a639435c86f906ee14043d187051eca14e4b5987d10fba5e4c33d9830af273104bc94f65b1ca1f2c3828d8a86ff6394c44836f0d96140429386e31e8a3d941b786e32a4a1b9432c98890a3e149cc7284f709e61be42f586cb06ee1404bc487072cea0bb41bf93bf30595efe5318f4387462a4a1bfc6f90a021e8cc158915306a02b4484837106fe007474c97bf1e860904b86829d24f1644e68a8a80ae1b382457d4f6586de1b8cc44852731ca1b2c2808f4506ee0dbc35c952522ee0c942f593090dc61964c44852731ca13cc37c85010f465e24b3a825d080a5564b86896d1ec96396c4484f706de1adcc3e9674b1130dbc1bb80810bd61ae498498890a6e63265bd8f06b1131ae4a929847b0662de48bb58338656098420456758e0659d2c14c61b11715ffe20082bb09ad5ede3af85252cef5564bff802e96c70bcc26d436f96c613d41b786bea08b41141c3527985f60f0426a4f5fa57e611a1fad7b91ebe60621b7cb6309ea002c1fa836f0d8e36dc95f89349ecb13dc27987030e0e5bccc89803e86df1c141b74f1b9e362aaa1b7cb6309ea1b1c1fa84f7210261446db86f906ee14043d1836f24f23d94b4297052d6624744a08e431e925ee27b2c00b1eca04a401492bf0df20034280967703aa5be4c9688d707760d72b3bc96b319149e6280837716c60fd427a8db709ee4204363800b257e3d94094836f0cf600a427992790fa625b4b3b803d113e5bccc8c92a4a4f31be428087a33062622233dc6f90f4649e433d87d10fba3d0c1dd98328cf749e43d1867b0fa65accbdb98288cf71e8c3f182fb09aa0f04c15436f801a002c27a86c71eca00a413a81291b6e4afc37c84f709e61d7c290836f0cf61f3cc988ecd1b6e64b470098e4b2631b1c0948029122225ac26d91d72b1a1e82c97ce0111ad64b6c66973f9aca621a33dc6f90de61f94381803f06f60bbc26a822d059d0dbe006800b09ea1b1c7b2802904ea04a46db92bf0df21f2c381803f06de0deeb708afc86df1f643e582f309b6135446982cf04160dec1b78f0687eb1c145b184f50d8e19ec27b973f126a0fd47785913913e23d415e87a0aaa324d42919550ae7f2d8c27a86c701fe19ecc8993f709ee42041bb85012e7e147429187e3325a102c1fa84370df264bc48a951920a22b945438c7b14a564be37c8afd32362b0454c846b2e5964b649a867ab23724f44a0887f1d395cfe5b184f50d8e03fcb9f867ab2271494b9fd551126919ee382867a9b1b242cb9f43838706560a33dcb6309ea13dc84086c701fe36dc37c85010f4619ec6c6991332365a147b1953d3219648e98a8400b23703fcc898703007e13dc1bb991b07ea0fdcaac851d0fce24240fd82ef0f020b3ac8dc0ff32261c0c01f8377323600bc28e87e705de645ac8dd91b04ba5ffc1c1c3830801646e17a991792d6612ac89c4f70ebe1494a9e802f15fa1be4c86905d08665ffac86c9412dd63594a8557ff84ba62526c6cb6309ea13dc8408d8b8df2414457e467b96c613d427b90811b6e1b1c33d8d8b1b1a13d436383f509ee3bc26c6cd8b0fa6) (q (ReplayFast.packedGroup 6 0x21ac44c8df714665874712580d8fb20204395980d0ed160be34480ab0d3960369378a33101e204c43588990b6e24fc22e803f020a1b0c2028fc71e4951eea3d81d2a61b4e7c344526f8b7a49ba1b7c36f15f92d8e2428b62a1d310a48744d2794da0ee4528436fa61a1f5c3ec80810f460dbcc068b0f14de2c5438e965b15ae190c34f8635153e07948c1853f0a7a349cb11982d14a64ba45cb8dec9a4f2c3c5378a9f03ca0e8c54396f506124f345f3814d009e349ac16c31f0012041c5c880832f3a1b840e896feb01b1f5c3ec87a315ea52cc31acdfd0e5a1cbc31a9807922a4d2c97457dda2ee5492bdbc99513aa0b92712c6c3080a0a74a92436f86de1f643d18e252fba5edc57e57dd922a0eec6048753190938967128afc835b06b418681e1032538961b787d70fb202043d18e250d7e4e7cbee891520121a24056869cafbb1e8c3ec97b6a82b16e40074e538b7200fa712c6cb1ca651b4bdb832509062bec48f840b0806389495ec10725d1389624183252fa6100c20081070d764af41338e9f282a0e3c34e80951c4a19fa95ec2710586003c1c7961909fe0254712c53b1c4a353c95e546d805a51b2be9d82f15b15ede57a94b394c62bdc70b8a929ca7240c48289150ed228ccba0891f0816100422e980c8ce3394cb24436f8fae1f6404087a306de2e4435f86c3273e03fc33894b325d21da2a59c1d1039231f601787818b66003a338c7810d1219fc34e80ad15fa0ddeaf98e9d0ce264421b7c7d70fb202043d1836f06ee0c7c484872d0e5e1d4cbc186f7005a5cc4bce43778d9631f41bb8b1a98fb0dbc4b68c7d29661174af9cfa1284552ce1928f250806100409786f7005a179cb2482c704e23a7c9284c7d8d963e84ba0942330023a74338d6c71a950dbe00f8903120a0dbc48a8769035252cc0e4979d0ce231f4af9579d8d92178498a867d9882101c16282708ce3240c083812f0d7604140bd867d0ce25ade27f800e8cfb240c00784ff0cfa037c1a880e498fb1b2c1ea9741123e102c1ab8139005e023c2f08c7ca967240c3b489051e4a1e0451994b2ad4763f45f252bda57a29fa712cad114d22b7c7128a80abe72c3c5378ad7153e294c0f28deca24344840175423aeb224fca56942317ca42e45865423a1722c4a9a1d2e9121138967128a4ca57b299c5678add1496389603780c08f03240c48289150ed228cc22d840108ba5bd44ab8781164624fcbac94ad26b22d1a4abcb0d14da2b1454e942315091e06b7a8b23127e5e8cbac8c3d295a4e34af99809168e1bfe931980688b70a7422d4635a73e161663e800e86f70a74202436f8d96240c482876903a228cc14e840108ba5adc22e891f30020dbc1bbca871a1e2b1a1b7d7dd127d0206182837b06de17ac040890b0b0a1b8c1bb96bd0a710dde040837b06ee0c14485895d0b0a25941b789290dc62dfc74d896130ea22bc92e94c10ebe1f343e78cef0606003495e8383807e0414364408186de16141828635010213cc374837b09ea1b24a34800b070518d61b785850dc60c141bd85eb0c6a44344ab463586de16145bf843f04f21b8c374830506f617ac36585010ea21d7c3e587cd0f9e41c4a9e86352ef614c44b786c9001613ccbdb936f020a00fc2f9861d10d61e04783830721fe1a24345809515fa3e7c49e893f02a22b6432b8acb152629ec8a080710dfd16161b785eb0b0a4434182837b1c4a196487f52d1b0022c4a712c58506de17ac886830506f6255e29c858921fd161618287510b0a149cc0780808b0b0c143e696a2870704244888c02860b0c142c2836f0bd614e42c4910d2f120c142c2845506de17ac1bd89570dd214e42c4910d2f5e0c142c2845506de17ac1bd89570d922dfcb689343221a0ddc21f96bf020a0e0c3f086f30c3a00fc1748e2487070c142c2845506de17ac1bd89570d9204145bf843f0a725b4488683770fba24bc46992d10705255e182858506f651622c2c585010213cc27a837b29da255a99cd1812f39255e1b785eb0ea21d7c2c28081001a13d4290895716fe002c374837b0d92042401d8039305a054ca3480e909e60c1434497af120a245434e933901225f4ac16ccdf17fa1f94c8382f525795f4e71a94370fb2641c4b7892f0816515c1f2971b9ede4192a2bcaaf156a2ab45508d2d151150de00f98aca6734604c6949578b0a020427a837b0d920dbc097830528ad1616be9982d0ebe1d441b78377286e2dfcbec843f308e1f6c2c2957f2d7e24144ab458586ee0dbca1b8b7f06f65c6c35d97d3308e1484a1b837b0d92041ca6185850ae60dbc5bf843f0ea20dec2f583771712100430e825d2671611ea1b836f16fe5f4cbec982d0ebe1d4439e830506f617ac36583770f4614c43f284e109e65dec364810504f210fc48b85010d3e5e244868dfd12121a2c4b0831f07fe21ac15182d105d200fc2f983d915f22bd459188c71196175456c864f0cae23ec3ba984700e2048408d84bb14e9611e4c8802713a228a45049175107a16a43fe5437afa650dc18296a386f60dbc2f5977b2d455f4ec16875f0ea20c141bd836f0bd60ddcbe98b7f0dd210fc838896f2cee611c2b985850a425ad43799889267336fc3ed85210ebe1d44b5e8dfd001e241499c991cb08f5dec29886352d7e13cc37986c90c3a5872be9c37b06de17ac1bb9847005e) (ReplayFast.packedGroup 6 0x5c0409d8f25005e12242f384092d5e1ae4082956312bd5c061958407080203fc24d8489175a00bc17e88a12d6b18ac47a56a58fb228cc1b78297053a071ca36935123e2126c24e800f007e22842dc88f50c163f428f8ca3306f61ae41ffc401120a49721b7c08106de0ffc395876924ce41748f88f692d4a2dfc85e8441005e16dcc8a56a58e560a74b8096b5217947c639587d911a647ae519880ea0bb5d1c49643ff87fe2bf279dc59f0ff90ffe79d83ff11d60dbcb4c8b7f087e37dc48392bd08053cee1b780810ed20ffc79d81cd20b93cee1b780810ed20ffc3f28f3b038e41765bf96989e771da493386f303a60a74838896f1466074c14e935116823cec35ec4870c6b121401f43ff86de1e8c3ec87d719be0ffc3898903120e1cb439787530d7a003c31a93f724761b8cc34807b0d3a597231acad7001e041c31a91eb08ba0594b7a849520b947ae5438a6f162a2c3cb2d800f00822b1c2049177049a47c40d68a9f2dea07948c184691846181429e8b3a8c6b041c5c886c90dce2dfc2e1843f22ee5bc401d863509551af61ff8753120e0dbc66f87d70fb21af49fb843d24760d548f586f90d7230cc61551eb8e5e1cb4481800f020e01ec36483d5273e4d2a35ec3ff0ea61cbc396890712060dbc66f87d70fb202048f586f90e065a94496893511ce110421f802f0be21af488595ef23e310248f895f6a2173e84c8d991122155a965bf86b9087e45dc77294adade200fa8f5c72f0e5a241c48191eb295a2e4497454ad8dce36fc97451eb807600f4007810717221b245bf939f22ee4d2c25543ff86de1f6404087690352499c51991eb150e0ffc0e3819516fe24b449a88e711a623a42058441255a00bc54f85f10b5e57bca5643ff86de1f64040876924ce28cc0e9829d20e24d4447388d3001e5a947ae83fead4b3cec22e95ef2de947ae3ec808106de1da49338a3323d6071c0ca8b7f125a24d447388d311d2110401785f10b5e52b422e83f118861b0aa56c32b08120b3cb0e51eb8fb20dbc040876924ce337c7d08a3303a60a7449a935123d6003c37c91a30d723d7401f837b092a1174c8d910aa6a30cb49a85267a7ee07445bf51eb81020dbc3b48cdf0fae1f640e9829d126a41c437188e711a6003cbe986cb03a60a7451981a907fe3cec22e97a323d61aec2038307064a3e8449f8c3d295a60245c08d8310fe2a5c8fc8faaa3d711747d08383092a602a885d80915013cee0e9829d052e28cc200837b064a0414c6943ff8b72155430e436f87fe1cac1b78f3b24ce442cb7d9786a217499cc8385bf0d7a1adc2db8cab22165a9279dc08106de0ffc8f5872b1ed23cecc87993d0b6e16f413681c7101e560401788bb2df64b2a79dc32d020e64645c886c92e025bec2db85bd005e3cec01f593d8102003c7b4c5bf09fe203430c990687ff0dbc1ff8b1b327a1cb4397800f161e2c5438e97611632342c7b486cb0b3e4d02c9ec3d931aa2a1c04087a30ed2073c5378b15161e2c64436871d2ec2342c7608f690fee42643ba993b824a173483e58d5962a2c3c58c886d0e3a5d843d18d0b1d8243b47b487f7024a17344c889d122ea2da2666cb0f162a1c74bb08b191a1664b47b443ff86de0ffcc6a98fd063e3332c6ac36f31fa0ffc040876906de23ac6fb98d4b2675494334579d863e041cbce8b90b1ab073c0e4831f32320744c6a8c7d8d861afc07f8c7cb1ab0c7cc8c979d0d761f94712800e87ff0dbc1ff98fd31a9648ec348666b1ab241c666c8eb25d237dcc8c43ff86de23acc7e8df731aa1f6c1b7808132664e0c3b481cd0466089c19283ff0d861b242f0896b005e4b2c09d824d09ae648cc1843ff865a0cac37980ff020a0ffc01782cf001e16cc666803eb26f1b0c35f80ff0b6600bac99d8d506de1bcc04087a3326662b40e18233044e64dc20482cf020e0414c98593792126464c9b86c30d92178498459398a763682c9bc0ff005e09c41fb800f057616cc35f84ff0d9614ecc8b96db161a64d65898da1162d64cec6a8081039a1da2c98c03f001e16e4666592f9036342c3fc992d8d964d92c91c8eb127e542cc888e9d0e3a206c3fb58d586de635cc6a890725d263f4c8cc107172245dc20186c92a4a04ec2f086f6b1fb1be4a0e58e5849a1002c6ac36f31ae0204c6a81050ed228cc1bd832b0811635e4758df6b1ab62b4040836f0fca63540e9832b1466100420598d6a58f19a49638660b1af635c6fe96ccb1af2be47608af6b1ab28cc47586f3052e0a740e398c8b1a7082c167803eb19337dc200832d064a082c16798c1807e2d065a0800eb15b02043b44e258a9613fa1b7c0810fb20dbc395926f308e389401f87070e5649bcc23803f020a62b418f876903a207243618c910d9216dc2df802f26123cec00758ad8e5649bcc23803f020a62b4655837b0ed162b622e84972de90dee519837b03a53896712836f0e0e1cacc23926f007d62261e4958a9e770584c444e2586de1cac3eb87d901021e8c7128769035207440e4831f0e56611c93786352b023cec5868a6d15aa00fc54e810503ca1b246f685b70b7e2944017800f0156622609c80609c4b38941b75847913246da79dd5810d960c7c395926f123e102cc06803f020a1b2462084070b6e121c40486311e756036b7d8eae9c4b1f64040980d0e5649bc3b48a33101e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd9ac18d4dd0b7e16dcc1883911f0e0e8c1da800f15160c8cac55831a9ba16dc01785bf035260c4508585d811664cac18d4dd0b6e00bc2df98a3001e0c8c03f8061248b02547e98a9294232a8c5568a59001e2a2486d832301fa01fc0f28061014e086c0098a3e88e3267c5088470a34f469c1f150c186ee42ee3ec98c68e9f106418583e28dff0ebc1dc8a3a8c4f078c85d456b9696295c95d8a7088e72e5c19e44718ad215ac2e8862683571d3c1bb87d70fb222fc3d186ff156a2c6c58a81ab063a2c3c38e87d715ae1f645378ab5117e1cf43d189152f4e30241c883bb077e1cb43978ac714a6003c209869300260104059891d123e596c2ed882908e2220423984b702d6146e0b689d288e7245422e846326a62ce44cf81dd13e2262c5088777271a491429e851a88e31c74611877303ba14fc29e838f1ffe11749aa41ab961e2c5438e8ad714de2a7c18883a303ca2e34239847108be2f9c611918306d2220429e804f2cca00dc4cc897713b626a4129819303560274172903a8dff1d3c1bb87d90f461bfc5868b132e825e9c1dd981917c91bfe3a783770fae1f643d186ff21814e4620d841d07b640e47e446ff8f4660943ec939116121bfcbd3580b963a1b0abd3c31d122a3024396872f0ea65e9cb1e46ff87220eec1df8abf1e66292c6ef841326e212dc0b69359187a1bfa9c8d80b063a2454604872d0e5e003c059931f07220eec1df8e4315826054526891d123e12d425b816d0bb64e42c12caad155e602e43f8d4f127a14ec37c96db922a601c60450db94b20e8c54450c18d3e4c8486d90c1152e0c441d1847506ca542486d50c1b20a385c43f871d1a9e2f94546893d2cb614fc86051138eb60c1286dca6714d2609452b474f8f460ddc3ec87d70d3e1d3c5878ab516362c545378a87061610641d7833b17ce34648df901d0c8e084c666c5db21291d3e34f874f161a5a8c589474f8d3e1d3c54096a314fd1d3e31a869f199a1d3c95d96a314d133365518aad14b22abc86d887f2226353c49e853b0c0614f437c815120123ffc48a868b061e1a245f38095015a01240608a3e8c6b4c8431a8a8114fe29c470b8a548c6b18d43a7d2bb14cd18d6c82887f16964aec52b437786de1d3c3ae8ccd1092461c31a8dfd06ed5a2eaac95e28c6b03fc18f93152f063bd4203437786de33348c3884b10920ddc31a553faab21b1c40285bf2847101c9a894c28c6b03fc40b94232ab25e8cac086c7100a16f47e391a30c69508e40b968b102e5e8c9b786f92b014dbe4a0893d2a1621d474e4d8b92362bea666c36f0e9e37f46c5837706de1d743ad874f199a1f6ca9f831f2db6219401585e30bde4d04a11936eadb710c418f82952dea4d442438485041a6474c60553fb01621942f185ef2db654fac05c31f08720a54200845d293a54fa666cd8b06ee0dbc3ae875b0e9e1f947408ccd10ca178c2f78afd2db71afc37c990ca847642c3304ccd863e00b4014931108720a54b7f83cb26a21004203808f08ba242466686b90cda1982666d49d199a2c6a6c5c36f0eb65b6ca11874f06ee1f6c6fe8d8aadeb10cc14a84009b171bcca9f98d711d6362c43285e30bde61726c5c02d08660a6c14a84011b163f1ab6dc36f0e9e37f41bb96f50df25b6ca0e8b1aadb70f64c7e96daadeb0ddc1b796f510ca178cba3c5ef0d7d5bd6a11843306de0a549a8829b00520ddc3f2875b102e5bd4ba397a39b762beaba3c6690cc202341e680d72e4f25ac26f56f586ee0dbc40b87a315b25bd45868b1b16262a1454e8b1711d60c24462893d17ee2f9c2fc81512a662da2b7ac36f0536508c1bb881707b25b6c3f284331b7623ac3618df7322d508e1b7874f1bfa0dbc1bb881707b2508c37c990d16365b6ec6a8a86a93b23ac49f5423b0625b6c36586bf0b3e2c8c66688eb28466444a4e8e9c9b17041419598c886ef0dbc3ae874f102e1e8c41f87d910a6218446e88df06ee362cb7a55e3864a578ab7ad55901fe5c9c07f86c31bfa5d1c22e86cb2dea246cba0574789ae136c0bb83d286ef0ddcba396ff262e02146fe83d4ae8f1be440b8dfd2e8d5e1e48e8b1aae8f442cb45437781fe0ddcb93c31f2f061b0ab46d5250d850dde40b8dfd0f460ddcb45cb1b158e2d1c54355638e5e1cb43eb87d912a6117424c8489175a1c24007810717221b243658957273e2fd404a8fa12d1629fc52a8a7103ca0daa4a9c9030e0a4972338d72717210ffe1ff93df06dd0ffe04087690ce21f641b78a3307fe074c195956312a6259c22d80ff2d1a10224a9c1d31466254c24d848907e22eb417e96bb1142182447a4953832a0cac20480ff020a116cb80803f0e12254ab80c8a305e60b3aab1c32b2ac65c021ffc7d914660dbc14e81c726a25a945d683fead4b50545a843ff94661c141ff568b9a1e2afc52d968b151552663849498a3e3100c35c925c8ce30dbc04087690ce24f7c4b387d9146647c40e9952506563c94ab1d68d080147c63ec8a33053a071c8f893511292253c24d849d001e242401f83fb0b721b224a9c8a112bd19c604087690fb20dbcb5281d10392254c98a84310bce19c4ba3849b093a0bf4ab188f4ae8f0c7c20486b92d5f243492e4953863e19f407f86b9005e24242f396af093612244a98f7cad5f10044af88a304e15a963ec836f14665a940e995250656) (ReplayFast.packedGroup 6 0x249435f90db8b3e2bdc3fa871d15e93dae3ed91131ed624d4225844929e6436c113955f0ed24d7400750dbb1be4a627b5ccdd0dce2dfc49481cd05ea1da4151872f268e4ba413b803d1c15347e5ac836f16565274c0a8f330e3a1f6cc7996e111d61e8c34f81510ee61dd429f8c6f856642fa5acc36f318d15ae1888d75244e051c0258b3c899f2cac1b781ab222615ac2678b59182e216c3748d1f2fc604ac7b586c296b3073c3b489071a3e0f1c63749dd92de41c2267c56b16560dbc0d59113099e205c60b86e911d6277447588d716961be454b8a990e3a2d6435f4d1f91d642ea267c8eb099e24d420584473211133e3738b7f23020744838876912de241c396872f17aa0d5400784cf00ae0a8c13b803d0b863dac364456b965623ac1b781ab22261e8c2b587db1a3e205c60b885b10ba1ba485d8bfd11d642ec47588d7293a1be422e90c121b619a4095968ca1b723ac36186bf02524e7c46382d109aa0f3434e9802a1832ac45a58a9a9a3f06ac595836f0ad61f6c47591131a3e24b449a90bb099a112c2648f6b126a1b0c8899469218219843348697168943063ed91131d4e1afc9cf97250d121a7448180dd04721da285dce5f28ad347e3738b7f3056073437c876912061cb4397949d1a3e2ff417a82a304ee00f401c935f0b86334a68fcf6f28ad15ae475856b13b92d662cf87f486df06ac1b78c170dd203fc595884711d6347c49e4b2b8356444c428836f16562d64395876903a207245bf94dd217a16dc8c05099876a2b025acc1ab10a20dbc5958cdf0fae1f643d18b592dc21be418e89152f4e4efcb6d8ba9077e4e7c9af86bf2e8a1b8c34e4b59a6422bd47b78be532092cae0d5885106de42ea0d5c1ab15f91bce36c86d71a3918d6364812f230d0dde34d8b2a835718d4379831d0356444c1bb83bd16b23da60e7872b22c21da25acd49d08ba63049df437786ee18d437981ab16b21f925f4c0a5001d2d665f487a311d65274a0e86f916b240045864b59a83a1be423c847711d6377c2af87a31ed22d6440d900116112d6648d88c526d6174c5ac91fea0034efc80098069ed32b0c1dd97a686ef1bcc31a837703561e8c860982497d31cac9df46f38c6a0ddc0d591130f461bcc2af87db1ed22fa27dac08506b93da67da8f69161a2c5c80c8a9c9ed34264a42860712763da454d8875152d3da6435831121523da440b91871096246c089985d21b621d443e8a6715ba0e8c36b91f913a5436e53597ed16153da6188872b1ed21da4407880d234e07440e4824d0b6e102c1f5800f005e03a4191807f00c20d5c04a83911fa542665a5893f127a295c54d8a9708ee426487090db123a246c462936b083a174c7e450db952e2a6c395881710623da43b481d10392537400785b7008200bc089898d22b225ec38f877297d32ab45588a591512436c43a943911fa2fa27dac8eb2e823ed44ee5383aede0e8c535881b14d13ed6475941d293a2d2c54c8a9b152e5dbc38e8ec126d64e424eecaad14b22abcb648a888de718d41bb81ab22261e8c34f87e5039e63bc3958769102e1bcc4ee8b0d31222c5a4eec1cf206a1cac3b48849102e246c9b886cb1f6a52144ee904a9f6b24f472f89dd8df2602cbf146f395462ab45588a8910ea231449f89dd127918d61bb81ab0c6a1bcc3ed96e321a21e8c3ed98cd22262ab443a893d0df23ed286cc6890afa1a0a7dac55f21b21cac7da50d9b19a38d47cf90d917d32ab452c8a8910ea50e40f28efd23f224f438f87790c062fa2379c377035618d43f286f32182444c39589151212418c2df8f6909fe461c9c186bf025e1b229c1c6790df259d48de9900972f46fc5ef8817172d4306395911315662ac45568875127a1be47dac91512120c9c194800f26d236f47b446f383561f9431a837722261bcc71a872b1f6a608423a8a9b152e29c443a91bf1a3224f440b86cb0df23da43b486bf0d86070c0e685b7001e03f40174fb5927e41d47da8a11883246fc40b91a68de70ddc71a86f31511262658e86688de70ddc55681ab156221d43d18a73073224fc2358aa108ba47e477e893d0c6a1a7c3798817304d1bce0d587e50e56444c9c18769035208cc956840b12d6135a31ac37703561bcc31a87a30fb628448608988a6bb4d749a350c191d61e8c49f845d3182430440b9774b183245448392e901664d5ac43d68d2a4a434abbac93f08f211dc49e86f90d3e5dd458b9827a6d642fabbad1bf123a2a0c54083db325d430648a890906520c9c3ed91130ed24e0c0e68227046609d41c282cf016a64c24c4c8eb0d3e2acc5518ab1155e206c49e88c52eea188c310815113120abc85f4a118d3e28444759827318a2d2cc768a98942323ac5598aa315622abc544881b118a24f4bba89dd8c4211f423d90be8c6b1e8cb71863506be4344c4398cd103623ac5568a5914e61c74462893d2eea05447608d0b2cb6174c4ee41ab86ee444c3ec81ab0e5620fc5088ab514de43043b481d1039253742db85bf005e564400780fd00fe01849df8095161e2a7c18881e507460da2860cb1b0fb220fc8898a6f150e2ad420c830b0e561da41d78b9a9423444c86081ab107e1cac3b481d106ee07243eb87d9277e1e8c50858319bce003a508c1a929ba16fc2db802f142260c452b800f062211d419180fd00fe018404a80a71f0e)) (q (ReplayFast.packedGroup 6 0x4d72b4dd69b14f547b642088bf23da5ae666f8abaa3db1e8c38a89170fd2288453d969b187a47b2b4dc45d08ca2aa418f93f72afe2dfa8f6c7a303c61a7c49f91ed10d62a4c18e86f90d3e24549de90bf1eb61cdc09f800f274615f49a54a37946e2bd282ad055127e0aa41598218946f298c9b9871503560c6c3f18305146e0e8c1dc86f91526438c5234a37ad3628dc57d4eb3812a02fa51bcad90f46078c37c855f0d3e2aec9c5893f187a3acc43590bf1526078409f8a7b2d5240242c68a36ad530eec18e89150a9e152cae9879f2d5128de1dd831d122a3c149a595d32d521cdc51b53a3922a4024341854f0a9602cc9d1569b895e25b457d87a303c61be434f8ad927165a6c61e85790b1a3acc8048a92ad37421c8fa81e30df21a7c9c6898b271624fc61e886b1672051425c84b705a2104c47a8aa9102e2114af9c91b0d9656020f1c1e311164ec2abec45d30320c7c98a84011d16100c13281d5163a0d6aa42c5db0e8d515e132802ea72f205c3a45253884e4e5c48f51f5906a47d4a9441e18e2a3f7c84381b725761d2c4c58d1d131a14344fd81e1082a494c4bd53918a7640229c5c7152782260a6c3cd870ee54dce0d58af2a6db057401f535d96fe5602988c5b70be10b6616c936ca57710ac9c54d878c0642fa182c7a30a02361c18252a385224fe2939d38d24e50c6e18d8af6a3db0ed4759436b83ca1ddc1b5853b012a1a027ffc45d2145078600281e10a861dda7efc515106a1d1a759c1e506d6053c85f4983927647b218dc31b15e911fe04090c887eb17fc8f1431b87ea06ac71687e30abe1e8c43f8983063624f423f8cdf14b6324e43f96671a9e2f94696860308da054401b8999139227f40f68b6726e511fe53683dfa6923cfc68a8d411a9e4f045f282890bae04948ac431b9c5a157c43f83310d3e599c49e8d4f17ca054430181e103ca078c43f914513320f7c4e689fd1bbe2d9c18d890087bf054430181e503c600dc4cc89eb13fa11fc5b383df12010c6e18d802504aa3f7a5b3c6031d650f7e18c83df1ffe13ac5db431b93be273418d4983835629943d1869f10fe38b449e8d4f2cb663e45f243f5835638b445f87a307ea245c4c18b0116122a0453491a5036e0ebc40b80810e96324c2ec8adf0a1a2884560896916ce09e480e8b7f155e339621b893296cf0ebc41d8a251452264403890b516ce0cf2510c1b7075e1d2c28691a50bb24a8c6728889144211bc95d4a21875e2654512883b004254bc1878a20a5774d6441d8a25145226544c89263084212da672c1b7075e1d2c28692a321c21dcc3ba893d127e180c0a891451ffe41ac929498393062bd2649c6e30cd224d40318c9293070fd466f898294ab24f46a786031a9622d469c8be502a20acc8ac80371672410403889eb253611fc8358d72930721fc1fa81ab0fc61e8c49e86f913061b8c25386c311ba020433086690d362d124c1cd4b17ca0acc43f893d1a9e180c7d08e2d0d3e33944c18a5514ea29e48a28e1721c2119469c89cd13be41ac480831b8636000c2d487f50ffa20948ba49838566054430188b51306296c52f8995006e11ac69c8d1d139201c494d81ec930722d41598603257646940db89829edf45d43fe4ce597ca11746a7853b1a96077443f893d0df23394bdc891520120c941c3869907ad0fd60d587a307ea12bc7b78b0d160a2c4c536973d150a24f4b3381e303ca4c446a74f6f87ea06ac3d18f6ea68f24f43b9893f228a138c4f88516a4a324f49288772a6232f9430181512576326a7b7cf6f15ed47b649e877331f224fa7b7ce2d1ede299c53f96b915fd3dbe7b78e2d10fe434457993491a822084a39840b0fee0c9424198e49edf3dbc5338a7f15fe06dc9a44f6f9c5a21fc49e86f9221629946c08a9487eb06ac71687a30d3e57cc1fa8b0d160a2c4cc0c8ac514da5cecb9e8a851a96353cc0883d908da22d48d28603130745143a58823139a277c27191750b522eda1fac7a303563e8471687e307ea260c5808ac1150229a4c00969b084606dc36585010682018c8f6498387ea1a7c3d181ab13061f8c7b7887f1a9e24f4928c53b0df247fe34a9008a2173454c968bba87eb1e8c0d58fa122163dbc43f83f51bbe5f2455e8a5b1fba29d21fac1ab0f463e848858f6f0d3e260caf991ff060e0c945f38e0907ea191455251ff8f4606ac7d0910b1ede352c0ee869f130657cc22e891524a1442e7168b0115822a045348adf30025a6c21181b70c9a0d027b7ca7f157e34bc57f4983abe638b4672910b1ede644474e97412d364f049a4893b1042352c6a78d151a82138c2eb828903062eec3fb8603130609528d3c54b001d4586afa8a450d262b22800d5d307113376016931096b32a8c3468aa4965755f47e6987a93bb0ed41db8a38899f020c33441ab83562bf21b7cb5919b906ae88981ab099e211c395876916560dbc4ee81c3039a53745bf85b71bf5277688981ab099e211c395876916560dbc4ee98c7088e33760e88b7f2179277639589dd08160a745ac81d32dca622a5acc29d108e1cac0e491810b6e5372267c4cf03562d6466e831d0776111c1aa875d1ed707445bf893499bb0dbc595949d2dc22d6426788eb19b9347e5528ddf1571337679987a30df240025acc4cf16560dbc0d58b591a3e3374475949d283a117437c8f6b102e) (q (ReplayFast.packedGroup 6 0x21ac63095f2b0ef161437c81e10fba51b49b480293122003c36186bf28d2040c9cf954130ee3c72c48c73904c6410c4358aa916962a4c83181f53139622e68d9815001d61de12f880f12061a22c0ac1bf04c60a8aa9fc1dd127e4ec47994a27961a2b545718a850e2a1a342898d610c9e06c431d863912f610547638a27130a195c41d806f2a7d5bce00a856cadb31cdc2df8a34abe72ab460f8abea92b0c8cc0a45858df206ac0f087dd0b0a205c422831b291a524ea188b04a91b205caf95431961a2b543d48ae28b0b06ac2c28af2a84716dc98c45858df260ac0f087dd0b0a0c6c132934728462c3453f94310d962e4436186bf001e04142de96d8a86300b4687891f157e102ca189494a8471be418d82652de61be418d934705ee0994016982b001e041c196991926a21b24219829d0b7a25b431888f52bae5504a46849700fa083cc5e45858f46078437c94932b021be4c15942304da09acc3b86f70b6e1612c3bc13901fe1b242de800f291b0cb4c8c948d007d508e37c982b28461bdc2db8811112e22641c1542381fe04eca115849acde16dc409582b8e6e16fc937984707056096017931502720d72b91d7231ac159be18f966f005d524ea36936917222bd4132800f0e720cac821989d10d6524ac11ce9d127d5bce39c81bf0656410c0d3886b2dc70774b3356d98e72611c01f553f802a17542b65431a6a24e8e0df800ea68f10e417b826503960a8a939c10522ee5a328ffc107065a646460e84090e0e3a0a735c739065639aa712c32d323111fe85c83ed88da49ca0f0c1ab03c22bca18dd5252b01078e39b85bf1c4907860d587e3063607840f186e3108211fa0f1c1ab0fc60c6c0f0836b03c60fb440b88451dc654945e890d123fe2c3453f8aad168e4d1c55f51ff83561f8c5e890d12a4a205c38a93a3268e47fa9d1ca73234a29629a3c0ff2a7d2f46a92985d01165b621f6caf514c606ac3f1831b03c20dac0f1808117a20fb292dca7324a3245492d43eda1a20dac8ff893d128221ac22e8a7b155206dc1d795592e820fb4183943097a347fc57d894118e247d4843845d2afa2aa46e48fc91526044c1dd8bd1005e33b414881c516ca003a8ffca6323fe3e8449e888911162aec4a0846f16722bec8fa90871316109c53d891f036e048c1a051ff92821174bba8db59576288664a8aa893071b2ca92891f04ca102c63f41e383561f8c18d81e106d6078c57a436b908616dc31785290dc217c20f1c31b03c21be40f188452a4a5a3458e8715060a19a20f1c1e314c50d861b0890083c7020438a81ab0fc60c6c0f087a30d3e078c9288a211306631c49f886b03c61c5437c83772dbe1b2ca928279208636d41bb86f914a21a541dc836b0cce47fc04191a69b6b24fc4358c3d23ea247c52383b90df22aa420e898b167204fc0a598230d2a4e8a510c6f92ab22884435893f08ba5d046da8b7a9443556437c8a3707da560417c826520865cd21f6d5592a4a2884b7982f907d9494655d80810e2a06ac3f1831b03c21e8c9a396e312761194235925115115b8e1da893f10d6609486896e3217229cac12c6f92dbe1b2cc0056df8d864da42678669308a5b7ac00cafb2dcb307c55453478f46078c38a81ab0fc60c6c0f086430abe5b9422e893b02a211ac3b9853b0c0626644fe8b6712020c1cba0931523fe47d49a3909d036e29ea8ffc6f923fe2a72b72c08103561f8c18d81e10df224fc4358a372dca4da45c898492b015b960d587e30df225b4365952504ca203c4838a2108160a6448f88f512ae15e48ff4a37a62a0c7c8648a21aa4a0994c12881083c32bd451b81ab06361f8c0f0884101025a6c51096e4af73554c4208934adcb250466f845d30ee6004bdc4a2194c6210404087a314415ae62fb877294435a6c51096b92dc9609635d8406ad7332545528941193a1174c008a8e94432884b5c569b908216dc31786e70be1577e4b495de9443250438a8841122e1fa445f8a212d35602e2db862f0be160061929681ae8255fcb4051eda30224d20f0c1ab15e6298c0f08ad89fd731c47e4894083c347b438a8a3703560c6c3f1893d10d622241828abb03c23fac015802d0b92210c2db862f2ce617c448386cb0d722bec4a0845d210e247c20584032d532aa4b47c41d1f913fae4a0845d0e2a0c142af87a330021c0c383803f1fd62a14b718d8f2ab209ac40b8c7e9fd71c1c381803f05e611745e9957d30420eec48a831d2d523fac60284d7003619bc473859483c31e8c0d587e30abe28dc8f68abb1282117438a8305127a21ac18d980b005600b442185b70c5e59cc2f889070e721cdc36586c903aa0784007991900ae5b8cb47982083c324f444481e1123e102c53d800f302b015c1ad580b8f4606ac3f1855f146e47b455d893d11120c6c57d9801928211748fa908703c229ecabe973b95525a9e7e490f18db243c28f6ca3703560c6c3f187a315b212bc4b688bf127a47b4435802d108616dc31796a711ea0aec40851219dc64482abecbd3063e5cec5a751ed895e1c543f4894123da421cabe5775a62a0c7cba0c4032e77100407f9456a3db12bc0f187150fd231c44a091ed2afb55f45108a84a3db47d49394a3783560c6c3f19373146e47b457a572599be2afa8f6ca6323da2b62b72ccdf15715b6e22e846508d62a9454783252afe) (ReplayFast.packedGroup 6 0x1e8c0d581e11c5a08449a388d50d3e21fc13e8dca91ab0f7c57b43f3930e5bca1efca2907be07840d58feb07e647fc42080811ace5ee4015802d0b6e4c449a0931911aa003c39b96729acf2dfc35b86b927d10fce9c58d6707e6472a6b3c7a32716210404087152136303c49a892d0cd2239c46981371ace4c44017843f0526203c48189071282397422e9738a1371f74a5287a327162104040948d1082426c5528c952bbe2ae284dc84123da426aa52d38b07e72104040893d128221ac22e83f32d0252362db85f111ce24b21f9c907101e0fcc49a5431aaa624ca9c5c84116fe1adc35c938b27d310fc13296bf120e101a7f5ca2907be3fac0f051ff955632548ff51cb955a3254b92509b928231c438a8aa921362b2c53d8cbf0a26472a7f5cfeb2717337c6da51cb9202472c3a54a2983560f7c0f08a2915e5487648a83c1240f260c3cf800ea3ff337c55e5017881a0eac25a4a29908202043ee87a3145132fe554830b14f528a637c884114521b8c36186bf0cc219a42db869723da2d12514caf50e2a28a434f8cbf202e24fc3b998fb2761405e37c86bf0b6e16f4318884123da1b0c07493691fd621ac49d9845155229ec01f8d7505e25c8455d4cbf95961be438a8feb0d961b9c80b893f0ee64ec40a882b30c0632fc2898d610c9e060c9034cbf88ba2a94b6d8b4b157232fc547501796fe0bdc365871510821a7c49d860711162aa456c90bf0a2635840a5864f035223fc1f283eb0816525a65fcbfd078232fa7f5c84130564d7421f82f7175f0994c0a8a2da6a2003a514c68b2fa6289e37186609077047c9ee43df90760f7c8284a11906e1d24144891c93070c9c9f4483b83562bcc4c183df1076078445f8a11144e2bd445f8a111282117449e886b0fd21c541828a2915f631c45548a2d14f528a6b1986690116614477185b72dbe2f4c74c8c82944f1e8ca92884501022bd4a928845127a21ac82186e51282117438a8c711ace289cc10800f07821e7a513d52504f21b2c8fa96a9123d28464a0845d0c861fa4108869f1e66606472e8715122a0c145138a11063a19a47aa9738944f1b2c5d74a11a3ea31c449e8941056e2844516915d2c2a2a82508d01714e5260e41d83df0f46260c5868715060a284449e894110d61174735938a942316fc6b380ff0dca1b1a4c1c83b07be24f4435894108ba260c73591ff001e1cdc2df9369243a59d24c1d525108a260a446cf55001d20ee3f483df035607843ee8211117e1e8ca52888d10762bcc3f4888d0e2a289c56a8ae328622acc5428d6105162842513c7e9144e31c45148aa514f228b6185841923ea34648ad894121363f244e6812302320cfc0d898a894531c54638868d0a2635848fa8d17128220dcb7696a714e5289e5518ac914ee47d48ad92bb1fd522365678aff15ba2c3453f868d22ba4aec49e8941056e289468e8a2d111a17ee30285fb1c05289697888fb271120ee41d8b05127a2504435845d1cd647fc00787370b7e28d4406881504d659d4a46483b8fd21f7410888bf0f461c54b9d8ad515c650c4542868d0a2635840dc81b1144e176c41d8a2514521054c3b573b8fba5f4c5658ad923ea1c542898d611a2e0a2cb768a7aac2b108c1d58d0f08de425401b811f2c295bb695d81b11a3a105448083370ca5529657d81ab15e62bd4a5283df268e31c456c894123ea1c5468b88372e7552960f0858507be24f44a0886b08ba39acbba802b2ce61cdc9c5d1ff001d4d1e0f087dd15951616422934687bf06ac0f087dd04221e8c34f85851c5a0f7c57f96ab159a2c045828d4b1a9e2f941598603228a14f40a88999139a277c4e38d31031607b423a9175105209fc48e43df8b0a06ac71681e10fba08443d1869f07be2c345898ad52e7a09f66a58d4f17ca0acc30191450a7a05444cc89cd13be271c698818b03da11d48ba882504fa1d221efc58507bd4dce21c81cb063e0d521efc7a307bd1ea655b868d15710f7e57a83df15ed16160d58af30b0a3b8c42288170df206ac0f087dd0f525494b4686bf02564b5e86e86688f532b2c57a87a915b116169b992d701021be44c4858515f5284618581b1144e240420a85db144a20ea4c4d5252d1a1afc2db89888b0b161496b95c90df207843ee82110f465bb4c2586cb1552529400787390d3e2bd4c45830b27162842b76d2d70b0a1be40f096ed3122529636186bf01fa5292c48c7a30fba0cc4ae48211311554fe39c926f2a7d622ebe98af515962b64007871523ea144c0c08d1717b620dc0dd919f138261de7bd8990addb07842c292d72b921be436596ed123e0c8c20598770b6e00bc11bc139046e5e0ac3bc3230d92015cc2b4237846e0d5aae4c00d0e6e5722b76c5850d96247c0f087dd12362aa420e8835051a5f4c5658ad9001e144c68e8181082a193aaf9c00f2a7f00fc44c9864a5af06ac57992d715f5359e39b85bf09fe359c7bb52d78df21614c3b808103c21f743d195f30d8654fc96b80570cd14b5e361936905ee00a401680810212003cc22815d02a66054469845309ba0f3496b8668aa7f1afc9b482f7005a5b7c0e5886b101219a4b1182a3069e0074b76953f048157ce37c858530ee078436595f330972aa468c8a7aabe71b2c0e58d1b1b361b2c17b802901021e8c68d988b0e6e16fcbcd84ff1eae1b247bb853b3096)))) (q (q (ReplayFast.packedGroup 6 0x2b7a5b3c3b100de344c94d906b221227ec5b354218d222b629bfca4130922932049caf50126020418296a9035607843ef81e326fe5b142db93111b4a1b1c2bc858d1206241c342985322954dfe0f096a9012650825d7c6c321b2016c95f4371a8b618cc307880c81275aa45bf86e70d9602044a181ab03c21f7c3f087a303c60dc45fe82f501261a2c2c88af910ea2ebc49e8e6703ba29ec9bf81a904820f0443a98e8adc72d2c549537f942a180c43a8e670e2a157c5ec874b105a138c2a189fb140227c428b8b8112ee079c49f8151133d2ebe17a8bae81275aa4373837117fa06ac0f087e116fe0bd4c0a87df0102078c3718943060a1ba4049937f0e061ae435b87070c66641c483800f00c200fc33c98dd047216529bfd6a90dce0dc45fe81ab03c21f845bf82f5302a1f7c04081e30dd2003c57c8da93046160411c86812f5e637405897f8a17729cc1d88a3e9b5309949a84371ad521b8c1828943035607843ef87a312de5a849bf88751b5216442be8e6703ba3054b5481e112de06ac3ef808103c62dfc3f0892f31da0f4448a934b21b20dc4804c9ef001d36a63d181e112865aa4371896f2d424dfc43a8c150f4607844a196a90dc625bcb50937f10ea0c140d587df1b521604804892f1c6a102c72f96fc9b5306ac0f087e10fbe0c1404081e30f46250cb5486e312de5a849bf88752dc636a43748b7f0dce42ec149829904820f44c118739064e6272b50c6e72aa624ba6a3c2c3033a083a182c30515e9313e9918d650b3e351a182c30520a606ac0f087e10fbe006434c8af710326302182c1ab03c21f7c34c81ab03c21f7cb548305189e10dc5fe844b1f5a1b9c2db80810be215e4314990712065a82627d053035607843f087df0032313c40b98c0989f313c49a96a8989f414c0d581e10fc21f7cb548305079a00644a186e716fe213c17a8e67189e0774a2d86330482183c7528810b0472854627853b28b618cc30686c92e625eba829c1e115f10c1657a81e10f4606ac3f082110fbe157c1828e2d19260064c11881720a5608e0f0896f30461e8c0d587e104221f7c2af83051c5a324cb5498df15822064c6258df8422006447587a30abe324c6ef892d0dce414caa98819155d635634d8660b047078418288eb03561f7cc6a893d0df21a648059822b1ab07840d587e10fbe5aa41828e2d12de24bc40b87a30422157c64998c58d326312829c69931810c164a196a9035607843ef869f20a66354205830531e6205c5aa8b7d026e4facc6f81ab03c21f7c3f0801931821634c7258f383c225bc829892d2d5163b614e82990481639600c8699189d637e55f8a7f15ba3ccc55683ab06160cec0388ddf128230f44cb4305b1aa414c4a196a903c21e8c5858715060a25bc4968b5516fa04dc334937eb1ab414cb5481e131a725bc49858c988d6384ac62c1ab03c263143ef537f95862a0c9bf840d156163163f08019318321d43d188c50c3e313e3d1871510ea0c14627589190ea639a9f2cb551269414e4a196a9035607843ef87e10f461b8c5bf8da927ca102c21f829920a60f14c4898e6a0a70064120937f3122414c55f8ddf155962469bf887515e94dfe5858ac315062b845588715075611941858a29120206c4835937f202d4f960f096a912de42ee3748ede9deb185445d4da983c25aa44b78b7f0dd20a7476f4943ad5206ac0f087df0fc21e8c85d84471dea4f94bf789351cb20f1c6d48c8506aa0d7419189430642023ca8d90c89b53205c71687a31b514f967168447078e00649f289351cb2622c8a7987b06aa0d74191894306420224007945b08aa178c27c88630b2a0bd446a80d7041e0b2426a53e5878e111c3738b7f03960bd446a96c306aa0c8410782c90586135c49282a29deb5aa485d81ab03c21f843ef87a3088e4f94bf78935102e0f1cc6081a90382624477a8713198e2414c1881e30a021d32c60c44706aa0d741908ef4b123111cbf789353117205c6d44ef5888e24d44268b55109e3bd403f989530a13bd607f8ef52cdd5fbe1e384470dc62dfc37481cb2fdd4f961e384470032622c49a8b55010a05dc9f2588ba9a6111c3738b7f124a072c17a88d531ba5b0cc0a820ea6cb4d949915877926a5cac0428b54a1775aa40f0896f03561f84a6988eb2176305425350bba9a623ac3738b7f2302072c497987b052a527485d845d264d324e4758b0b15862c44649893ca9a7534c97c58499926372abdcc1cb005d5aa6b548afcae7728d418d5739923a4e3448084252e4b26340c389bf03755aa60d596a915e55bce19b874aad530784b545645ac46591428f9590ac8b588ca5296452d615bb656d8691149158260f99608adb709b40d356a995ea5a8c57d56a78e72069ab51d15515f15a0658b8ac52ef22acab39c13102660d5a73ec9051cfa5642b25c6e3219158560248074abbf25a449984df02ee319aa52c69b2669523604186950ccd351620a8d4512e94fa629d8c5ea71707540cd819730914d1e03197d4a68309840e2958283c3078457e51ff8656101a8e5c2bb11e940f60b2903ca1370b14201501b84ba1002714c6e31a0a4e744968c671c5204b4b254feba8d21a226b3c1a9068128a680d8900930f002404748d5878e072c12043df9ae2647a13ec9cb22e907861ef81ab0f4607845808aff0d3e5a8a0f0caf507be) (ReplayFast.packedGroup 6 0xb4481895124de203cc4185bf12aa163401f4947812651b42218453112a410c0eb802d2b06097c4a397f5143b5c6492e4947912a240c4a3926f26d21b0cc22803e8887024c11bc89504ca203c40885bd175a240c703925c8357024c44a938b012608dc44a8081143a35340d5896720a6110ca92920d2241110e1e38d4d0396110c600835d011205e26a6c02930b906ae3ee80810126353401685b70dc248340d54d4d912a00bc2c28d4d0e0a5b7a6a6c2f70396161444a90431e961b2c9e9840b05262d945bb8811001e241c35b86bb010601848bf94092f56025422e957b123e2a746a68ab2a7a7072c821987b0546097c10793d3292a0d6c19198951ee552560448083003a003c12083451ea94f4e4818905101a0d6c2df8a378106003a50ec237012622543f1836b146e28745e8c9670af128de5e8802e943b024c11b87e301020dac44a8a37143a4324a4a8959293252a250ec903143a4f4aa4ac8e7012622548218081292a499492e94a98e161adcc4d803ea92b1f8c1bb8093129e495cbcd800f19da020c1ea86670646580424f857d2fd200fa9e9c903120a243c40782912a9508de0498895046e4e2e46e85789efb24141ab4da989225c02338c905010a5caa11cc3cb01ce08e41ae45798e0a377211bc093112a08dc338896720a654fc2bc87dd05f623d46d4802b16a618c26d4c89512ce414c6d4912108863df40bc8c00a24363849c5802ea0a7124c2c6c70b12bd15e60498671010208dc3f1980b0af236a401495c9112a07542c6880f29aa52540078905314916364b389030e0a25622bcc671010208dc3f1980b0126259c44a91210af21634bc44da989124f6cabe89030b6e2542338cda90052024c44a86712b9200ac11b90532a7e1c2cc2286c2a0a7003c61dc0fd187536a633882370102024c6d498e1005e240c2db931111ce53626d4c0931b5208dc82993d316a61f749af869d2f11414e44a904320a54f4e0498895208608dc48189070e6e2d4ca4a93d3001e00fc24f83d519d2015c61d54959cf6024a9e9c70b295136a6338823701263d2c6d48f7d31c200bc22b89070b6e6144b954f7d912a410c0e593d324de203c406988305263df29e9c3cb0e6e5bf4b1e4da98126225404082370fc6602c01790431b52414e937880f101a620c14982911efb16fc0079495007e1c2c361495592aa243c82986c29b53024c3f189032d5119c611b8093112a0c7c6d4802b005203fcbba966f242e1274bc6826d0ce262526d4c31f046e024c90682650b0a10e46d491651efa023c1ea8356a41b020444a98e1005e240c2db93112f1a239c4ad4f7d846e02043f1980b005e024c3f1889520860994b388b651206483211bc0931e96225411b946d12ce3df49e9813b026a3004bfc880f101a1adc4af94d5092654fa9e9d46d31c24e2c37b4f7d8912257c35c8b4e9e97258ca694237a8da024c7a587e31efa1a749e995c92fe608dc937855d2f1108de09d8907046d5fcea36889531c21bdc48185b729ae39ea9e9c31f27a604ec11b53d3a8da2254c7086f712061ce42db881104d64f4c24e937f293200fa9e9d8e10e6e5d727bed46d07963df4ae493d3027204ec09a835d038208e406e93f9814e003a9e9d46d2b92638422b89070e725bf4b954f7d863e3df409c813b2e553df618f83cb28da2254c7086f712061ce42db85e710223df41aa83ef1cf53df611993d311e93d2ea368093112a1f747a58f7d2fe604e409d97f924de203c40693f90d6e0d741ea890f29464972bf9d46d0126638437b97f32717240c2db94d89efb1f74a36809327163df4bf9802b025e04ecc128c5b07a95fcea368093112a638437b89030e7216dc40893d3a6fe39ea7a5c7dd01264f4ca3695c9112a5fcc09c813b1e960efcbfc880f27f262ac1ad57f9920e1ce40ea9782afe751b4ae498e108ae241c39c81d506b65bf603d800ea7a7024c3ee946d27164f4c7be56a98e6e48327bec31f2f0651b444a98e10dee240c3178e391ef94f4e3ee946d27160c7c04988952f06638437b89030e7216dc408826b26fe4994bf9925ca6ff253caa186c8a41b1c1400780a721b1414ec2283fd0945024e0498afc9927021c9f54c4f90f24ec415388c696fb20b468e929b067a2d9e20a87450ca529560348b5c8357614433440938356024c5794a05940a276a4a1cb550dd20c165be89308127024c57a41e18d2a3f82049c7a3035607843f087df0abe5aa44a1830501262d9c40b8211192623acc118a5511d6313a52ac7a311d6608c38a855f14aa4834b2885891fc32d143324c4f989e008ca9488c5142a17dc31284e327a6282a649c7a3035607843ef855f2d52250c049881716aa044c53d9053189f21d45ec9529118a28540dc85d10bee43ea5b3c6cb0dc62dfc4278e2d15ea084453d8b6714a9024e18289432d5206ac0f087e104221f7c3d18081012638b447597f919262c2c6278b08992723ac2af9823241a324c3348b450d861be48844c93992623ac57b8819264623142cf861f0be25b12649c96f1fc2324a906c55f21922952649ca55142a399c9bf83b1249644fcb7e8c7b0a1a4424906949c94ab23ac6498ae1095e2952c11ca83189e2a02bfcc1e1012606ac18289432d521f7c2af86cb0dc62bd457c8a7b16cf2b6450a8b67148d29565278b1107622952b7ecab93092)) (q (ReplayFast.packedGroup 6 0x5e0c48d89569c3b49bc04988dd07fe1cb439795631c3a003a987c895107e4c3c8c894229877127461d5423972a00fa937c093286249bc82ec96320b949be049943124de508c1ff543190aa218407f968ca847024c937872d0e5e558cc16800ea4df1cac44a883f101e099418d51918e5649ba82bc0930e0a06ac3eb91130126415c428896308a65f646a98d55241a2dfc3738299053a18c43b488f512061cb4451925d007e170c8c850578126415cb57512182a600fa82bc09320ae44829edc5e10d914e8e44a883f26fd415e57d809303561f644b3845d20ae127c5548a932ea60c44b638364a0af11749d1809303561f644b387d720ae25240498e83094600fcbf597a70e5e0efc34e9744a0af4f6c3658aa914f6415cb6b53a395f606ac88993d32a4a1b2c46e93a327b60744beb53db8126259ca0c53a3812606ac88993d311ba234c9bf896727454f4e361866902ba5c7a9d1c8dd0d965494a0c891f03a2102c3b4958327171cbc13b537f8e565bec40792b50ed14d062de973aa62310e49a0445392c62254420845312b14c364868e7aa15b104c9b883e3102e42b20d5c0930356259c890524d921e49320d5c093035644828f2c5d7051204948f090950c8a5ce27a5c4991e9506ae049870503553cfe68a8f3f1a8220849a485d70816049414484011a3a093450187f723ca1fea968c6b92fb938765c8946d2f3918ee3348ce906b20714a9241ab8c76024c70e88d30356248c5ca890d1cf62eb492cc54f07be53d2920cac1084664821b1c77706c6240231dc63b0fc6024c70e88d311d22e444918b95121a39ec36186bf09360fec9cf8bb1007e242433f80b72d4a034c068819b03420902491c90f24b118ee3f182110126258c4698e1d035638b43d186cb261a5f4ca3692d1066218ec4868e7b24b211744918aff159a2c1456d8abd152a247c9c6839f248e246c14688271a3a26344d1924111fe10540f48364a4832404328864f06265752491cd15158a2b8c56a9493153a2f6c2898825073e193c47f9241233d18ee18f83312fa62c045898ac115be2b444918fdf271a144c48f8d1d131a193c32b840b082a268c5ca890d0c760604039925929ca5e7433e800f0172452cb0252d19c5a4c449688d1515c62b54a498a85104a517a986c8dd010223a4469809312c638740d5930ca6235194582530d8dc2549436587e301262e544868e7b24b2117424d930d2c46072cb7f865b29d14c363f18b2315ee4c3468a9464a61b024c4868ac5153a2a14184836725b202540ee8bb10d0658143648697020e4e8cc5e520d974e243c9064e1d81263874890520d807600f445091f18946257a8bfce530b854486382890d0af2526492e88a3211b3a0c01f5081893e256a7eecabd26e22aaa7a5c90f24b93a0e382816102ba2ec43644e1d8356024c4b18afb1c0f2aa45798af71042306e9b88aba97a3299455e8a2f15292ec648690d926192876365970c92ab0f3426e458d893639ac00741ab8356024c44a938a8887243ca2741ab812622545e881aa846f10647ee41d788861b0a0d5c093112a15e40498705046e239c0eb8081012622540d593690d864c442c641ab8126258c57d81ab046e1b2ca0c494794e64ab4544458db08a110eb8f8668846f075c04984432a4a56045d8895116a61c2caf941d7812622540eb87dd046e16344b382fb11ea25544a387090c612556015802d2241251e44a895912be240ca6d926f2119114e22989468b1b024c44a85790126163438296ae92a31cdc2df90808b1b06ac0eb87dd012608dc4b188e91292253c2c6936912a254fc01d816131712546049894f0356075c3ee823712c623a44a4858d26d22874007803d0aba1b0c07e946917e9163644a946d18365e6c00781d929ae53542db85bd0d76203c0178907027201840b097fb18a2127c05398bc846f075c3ee8093112a08dc4b382fb09124f6c47a895f12061c24846880c846f024c11b89630b1908de0d580930b1a225411b89551c0e483407f895104d65fd4ac04e07912a3c9463f826b2fea2254735982b187738940074955893612744a4894f2a7e60acbcc8f25001e0cb448481071c3a4d420ebc09303ae259c2c6c8950af1075e0d5809303ae16344a3cb7f1aa5163604981ab0fc616344a381d70102602c017890d2b92225461d800f2a7e1ce4385880f24ba093422e84a1056238d455497c907c5251e0d5858d012622543658955128e306e39c880f034624224a3c0930356163436581d712aa225460d812f027239ec36595c9001e2254a6a880f120e01840b097fb093e251a60dc6cb0356075c2c695c90126255444a98e1005e241c2db94d71022419cafb894692ab243c4a3d419056116360d581d70fc60204049858d12c65a6c5bf94308b1b06ac0eb8093112a163490680ff121a251c38489550126251c3858709112a253c7418951901e241c204458d81262254792858d12a252644aacbad12b52546049858d112a254401585b728466384408890726fe47c24a8c0930b1a00bc07f8947129e1adcba089071ead251e049925d18362eb22c6c89512062414937880d175a1784ba041d78126225422181d712c6114ca4c895912b61c2cbe286b71aa5114e0148895120653dc1498d5483af024c22188952086075c229946d128e1634a4c895912b61c2ca56458d912a) (q (ReplayFast.packedGroup 6 0x53be0f1800ea9b3241c40397ad26ad4026137809320123a264b28e88a90b175ca42547194fa1c5453f5009812609bc0d587df201251c4a69890f29b225845a994a2a013024c0d587df20122c8c71a94eea013024c0d587df121e40244b054978616348c206901703520f8c1689496ab075bc42515471a9a62434b5e81e321b239ec7ad9471001e0c8c02d89090d861b244008b7f1252072cb7854ef921a436473d809508ba0d9c54954d996fe24a48ecc1cb30f5436e561840d15054026b5e81e321b202cc1be900899030c2cbf095b519013c5630c86152d6d3c3e01d8039116d2626364985f3101162e4558f0e84df06ac137898929de22dc01c8f150fca162c8898093121a4364abe92e915f6436ca6c91d91236003c40b854b0ed253d49df81d2aafb016c70586c92ac7178436151d99236205c3b481c92fc13c564c4826f0b16444c0d580930fb653bca2491d91e2a2bec86d95629e2b243439692e926be5d7478a8688a3b309bc0d5898929de22dc16082cb007251242c580932226075c37095250dca1f6c486895d12e255f4ac089091c0a1b249cf85c317625e2400591d8ab031cb49af85c329d955f680683c1003a05e4c7684d4a9df09bc04991f18c3253ba4c4c093121a162c4c4826f012622b4455911323e1536ea3686c28c6b51b431a51f18e56078c86c8909007e056c058800f0d9206643ff87689313024c2c5911303561f944c4826f115a22ac4a991f0a61f205c8c387ff123603e436586c4a3e3024c486803f1d0618d42ae982f2eb918d62df93690c6a57224c4c98912a7073481a426f95f606ac13789529e0b153cbc4426f812606ac9c591f10b1609bc3ed8f05261d1d4e483875306a94c3e01d890d1bba39ec86c854f0982130c22e978929ea1a6402e805b00aa3e1c36183570d965eccc428d0b30113c160d5930f04de254c2a7945d1e0909be0d58953012606ac9c591f1007a09bc4868ddd1cf6131426084c30356436c3f2858b2226536cab150db8d962be457a8af70d7e206c43690daaac7246c40b8769039e5f82a6dc1ab0fca162c04989070e5e1d4c974820f06aa090400e80a717621afc365984aa3e300f401d897123e109be2c581ab012609bc4a954adb0ca62dc007546b878e3da24a9c0931bba254c4b8426f8e5600f42de94d5102a09bca2fc1a31abd4c3e04981ab0b16444c987897112be25649e989030d964e0c798530fa61e517a7b3c71d1ecd4e0e3729525230e40d4148880e92a724344a98e7aa61f162c04981ab2716444c01d803d03ae1b2c3729525295a257c4ac845d09465194481930f0fb6246c40b93832ede51ac3b454ad8126162c889803b03ae549437286cb007a06ac9c58971261e1f6c01e94ad12c2240ca6a94d99236205c3b481d12fc153562de8a34a95b117426284c128ca246c40b93832ede478ca35c1d12f7a38d4be15465a30e4dfa9c5c90f2b2e2582987c7e5039a0bd448f891b0816205c8f1d0350ed24e2c1515057921a415c4ae458b812624342c54f2f8b7a3cba2c5c58b012625744ac9057859a3a0c5e494ef007d2dde5bb829308ad2eae5818aab157a0f7454a4a0582ae058407245f5af76246c48f946b1056104c561458b975606ac3f082110f461a7c4b884af261e38b4b82858b162e2c345828ab316262b8c4368c4f2d0a34e43fa87f7118a231c2fa91e3049e2814170458b83564c3c2c58093121a415c435970512361b2c9b2caf915e64d9457b530f95f606ac3ef858b1756024c98788ad128a25c43f08af528ca00fca54c6c302b64362a4ac4e30ee55196365891f081622b443587a321b25af40f1803f0162056c00786c90e7216dc40486f702722aa468c891b28ca29f4a49c3c703820d72a32c82b276262140ee83212db9517e0498f4b2619513e1e394b4a61f06ac2c58093121a415a5c5c5b71715415e82b8092a4df22dc4b04bab95f606ac5d5858b261e22dc01c926e9aaf4364bc494690a96355a987c1ab12e22eac42f80812e0a1f7c3f08093261e124c4b089052e2e246c20586cb0d8619a433081530d362d141e384d504660d52987c1ab175649beb828dbb20b9415e82b89609757162c0d587df0fc2024c5d58970a11b0bd426a505daf0a075a82bc9711e97124470ec493007d2eae486869521b25af4bc481e30b02254c73d886b115a00fc058815b001e1b0c364968d04c606fc36587ff05ea0a8c20584c931da077448f987e92a71244846459195624dc4561458b835625c42c59705007a00ec3ef87e10126243486c854f29da19fc30a86990b2225842629597098653d48a580090d86083c3658241123606a4b4b48cf921a52ba2c5c1ab012616f42c588cf2e8e21a4a368b52919f06ac2de8093115600f43ef880d1022240c39c826f0d9200a4a3490d88b1716f404988ab007a00ec3ef87e116a61b2437295251c0a5c7c0848971146a002417a890312c2565c26184c1041e0d5c467829f048216442c58666919f020440886671d4a164412043ff914612444af41ab8356024c82b88cf0e0a0ffa467c85120b90ffe0d5905701264c3c70e895317560ffc4678bad12bd2eae4a9809312061cb43978e39187600fa4a9c09311ba0ffc396872f12a630ec5d54e1d812606ac3ec90571e964c3c4508e1d2932257c481890508ba12241ff88170eba218407f86c30d96) (ReplayFast.packedGroup 6 0xcc487a41e78e42079a9c1c72b270548364b1920c9e8f00b47a357778cbe5ddab84c32b2e1157363c895ccac6f0034b1b565b8e3a596aa71c00d29c553b638294eca0bf081482f4c938dca324a2c6c8ad0b19235617a88d4ad371db4b4d57df92265f7a0d6c721035960be1859870af375e6c9b44c39921a30e2c15c90d2b2958164869604a453242c914565d920659726aec7351ab952de39494b6ac0f243cb035281921a4a02b2bc3c12cad4f1648793c4abd32454af455118bde5442a62c72f2989546648a9518a983242ca605353922a4d4a5f5c91117d542d61d790b4a65b0c7499652b3898e4acab8dc20520b53de639c8f788b970f64b8d43ff92ce0ffa2bec72f0af90fd62e583f496530cc4594572987765ca29a5c91526952cbe4898b2eab3b0c84ace54c7807a531a98ec65f26394bb648592eca25f1ca4897582582a6638a961c4f525854c061509300b047262c68e8b3903ce25d2a21c3cd288541a6423906883cf21e40f38774b01721e49248774b01321dc59c4883910607ac6115191907e4642bfdc04531515eb639588470ec65eb43b257f98e56211c1b78764afeb38b448057f3924e3ba48c057f18bc6218abf4cb1911d64302beec8f91e1618c2bebc6830e5620fc484876500ba06640074e8f8ec63a3c27f57c9af921edc3d78a6aaf932b4c3d88a5caf8b4c4c0e7824b048e0bbc10757c3839e61ea989c1c926255ef62f58762af6707245e557adaef65e9ec3e92b510255e669138960af1b06643b24df18d861b242f085c32e8237c2b51cafb15e62bd4b518afcaf0b015c095808eaeeb29bc7e98a56aebb0c1c47f8b9d06ad5d5e2f785e711f15d4e22281391ef95d3e53e8819150136466c8974180163a0c364573b8dce2dfc8c0829f125d5ce68688a728ad7117c2b55719b19a2c62b80c2c9041d5b7e58b887516355b765818875160d5af601d988cad6f17bc43456af8e5e3d62b54c4cf0646020cbf895249f3b3e74583569b91d621b458a5429864250a2b42d86919d159c62898ad6acdf0a5c14c835aab0706a4031974eab03065400754eba9d61a0aa81d503154953ae33f939f19b14d96b558b06a0af2b7c43f8ae4a0130c447d24fe58dc6129a6abc90d1bba355c4ae4e7b90b61b9c4964d57a3e2512266cc6bf29d61b225d8c1cd05452ebe9b498810d8529560388a548afb21740e3876884df07443b4423b8356402411d80930afa09bc66c8bb10fca5f6435f859f094e2514787886b0f462ebc49a881715ee2be453188c71ece3f922bec1ab17621f94049826f20123364889823b1e1e5804bec8b7f0dce1ba442e8f0f222624348f890d91aae415c056857d300e4efc48487691f420c1c0d48aa91cf6478e6918a7a9cf72ae453a8d8314812ec613781ab20123364889823b1e1e580473d86bf0c2a22dca1f82c10fb6024c35f939f0d862ec4bc494690d3a034c068812d04821d7449a4e7b812609bc8048cd90fb6444c11d8b7f0dce21740e68e7b0ed13a0e30a85c29cf747c4ac0423b84de06ac804823b19b1309e61389349c17073cbd54df1801a1cb46f8423b81265f644868e7b1d0608ec36186bf2e3e2ec48f1946900b6489c8a5802b025a4ba49b285c3126a24249cf800d0eba5e2419780d306b908ee0498e83121a39ecbec86e70dd208ec3f290d928d21b248f192271c15478e4868e7b2b6a02cc1be8e531752003a11dcddd125224943738b7f121a39ecbec91130fb607343b495832de2241c3979581300e478cba2823b045619cc1c556018dc6075aaead44912b94d9648695d4a0af47c47054cd98356402466c886b20ae4d92af9d32315e5415e66c81ab201209bc0498b7f20ae47c44928929116e0b1c16082a303522bdc57c8d6315e5575686c946900b600aca7a854b0b8555ce5618d63157933660d587e120121f7c137809319b255ccaf995d4aae725941e3957312b157ce66c81ab0fc209bc5bf844d039661ec049958396fe24346ee8e7b1d062494ac14cd9835640243ef826f01263364aeac6c3121a43647419469175e396449a4cd984de024c66c89250af1489e01d975699b309bc049922712ca3362913c26f0dd21b9c0d590090fbe024c913803d007256d4705c90d21b2355c34c8e0b016d56d6487849f12c1489e0499227007e3a0e4868e831cf5489e13786e9012600eca77922709464c32a77c03b001616e408486c8a44f06ac804826f1552024c4878959125200ec3748b7f20c624246b8873b021206940cd86c90546167c168896108ba2bdc57a922715862af44369322a44f405c53d500984de06ac80487e1108e1cac889876906de28cc40985b7244e534e85e86c3053a52a6096802ea44f09bc0d590090fc2024c39588470b16444c3b4836f1466203c45687e516fe0a740e39071128a53ba804c26f0126402488988470e56254cbec876916fe073c85e8451025a1b0a804c26f01264024913896520ad41fe83f909ea44f024c80481ab0fbe09bc91384a70d861afc4a288070ffe242449a805f29524afa913c093201222b445581ab0fbe09bc5bf884f0102489ca6989451eb653be86c94ef29b302c401f52278126402482b8093201206ac3ef894529b238d45918aa921b2025455d92271a7629c2913d227152553661378929012625144a68b7f109e020437481ab0fbe53645c483270652))))) (q (q (q (ReplayFast.packedGroup 6 0x248c24c8325115e49cc01f59f3921667ca5bcc729283e1d8ccbd89092a2264dc5bc59f3b32e1cd4b524df982ea37e2cf8c63111e5623e58296f7311d67be3de87bf14b967b60fd9624b3d733642e19475005651a2cf4c1fb0f35679e18f96ff08720a4420359e592c20574a3a86c909f23d3acf1c8af2f314b4651386612c1e4b44712573584ee5cd2cefd9df28dd67863dd8a62b3bf394ccd7800ea7b3606c32c9368a2634f6489847098e1222ac2de93410d921cdcb9859dd8e5653327f0d68d2a4a3f82bc6c72b01f2040c8c3978d065d676e005800d065e3d52c98c03f287e64c2cecd8510cc9675e86e881133ab437499e8814b3a71c2462b52f391524bcace8d99709f26662ad2d5a519d1673e2df946eb36722a440a59518d921afc09794ee8e17041424e870b007263f418f86c3336651b4ca842018e6a0cac01f8bad11620802ce6c49b2981672e45785570f2d67265bf8f24b38f12acc7e59c58072003c19698fc99ef33dc01f59c38bd614e2ce0cac508d62a72cdfc6170c361e5ac7ed8fd081166f616082bd0f3166ee5728b19162a2c1c6908ad6b3730b0c1638798b25764ac57059b784ca21144075047a08e2c1a6dfc1071b7e2e42cdac79311e566ce79286c29e4700ac79159b195762a4c96c8a7ab35f18543088d5ca7b709842034dbfa7b636facd6d99918a22f243cc59ab859a22e2cd4c86f2645669e0bf8166b34b1afc3618105333213e400759a38aae2cfacd0c03d0076394c35f599f94fa0c2454a599d8f3a1e5c16588b8abdb57b4795599b8a9a538ac95c86f15bd41be8378afc84031e64100819d325566663ce943f0f2d665e30a86110f2d66563cc86190f39664e364810707f64d0acc8c6110b2565fecbf8a50b31f0a549a8598d8e3a1fda63bc32d18ed662ead6820f03863a7c960824ab313093416759878532101acc2c2fd051e0a642004c7d9722099c12e8c7ca2ab2aac5568ab51562455455959838e5609948c38812b30300741254b75b2f62dd43b1597f9496293c8aa8a48aee35dc455f597da4c612dacbdc767053e1d8abcaca9f2f2a2a5ac79d8f3020a3894655800eb1e700e401d98f2b237646c5815979af0a0d6a61dc03b172a127461d8f0eb2ef324493283fb183965d679a9884b2e72c644158b06b2e301bc19f592f85e6122cc97596f805600a4434596d8596205282bd05715b965ae2f78864b2d32a1454e8309150a2a745288397872e360acb3c03b007204141c182710bc23f1acb2c2f103f20922517caa915762a4c5178a62b2c72b0468a8abca83f1cbca0f509ba136101acb0c6830cfe029c2a592e9283e003aa59c8f911de0b0417e47b795ea298c3db94b2b2bf1ba46334f9386123e4acaec8211501656e48e995995ee2084579594f85e209224f7c32b13dd64fe33f8683327e153cca759578cfe1a0c9cf993cb2ab21843b1575b95522b6455d8a472eb629eaca9caf315f22b2c6908af6af935f245858a670f8e2b3aca8c2710809653e8a594758d9251d4361594d88ba2f92ca5c1a1071d65262cc84f7288d514e192849528a55d3eba78a829a670e4c69959478dd22dfc6778c17039a1daaca2c6110d91650e3748b7f182e65060e68764b27f19fc34184f9327b452c36459338cfe4e7c35f59318582092265ac0ad19695a862f685389287250cb50592f89ba135cc96c13302f1647e2928762b23b03fc37b591b95fe2af45328b011ad71ec46b55919972231f2c8bc31512f564564298e6cb21f00ac0148864b21b1cac18f81c92db5642e01481d11799642698a802f01fe19f2c82c31f262a4c5c1ab81d1010a00ba933c72b108e499cc80c76901021d92c7ed17704e1005e4c28d1d002e06cc10f458b902e206c57b872b0b1a162cc7dd8f9007d41c6385849d12b939ee8388e7b2aa535c66b88546ad435a8449658f9893a30ea2c6c58d065a041c90b4c3b820a32ac01c870b187663ce2df83828b1b22b4135858d0e6e16fc40a58e58e1249942de88ab16a21b24a3696b707fa2042c71c941127a11744358e6ab1c311ac1c990b8af2b5e5454e5771aee22af2bfcc1cf2626637a889c84706de5fe48898768b1bf092c12382bd041d30be3958c2eb18b0c4454958c19202346cbae58b9839e3432b06c3c52c1962de07e813cb15723dc720ce4111e1512e248944ab14b21b456f58978e5620fcb7d58958bd218cac46c2f5039a510ac3fcd1d131a25d44df806906760cfc1d381bcb0e3118c6ba4c698c5e31a2c2ec82f03722f62985d0ef2615465e2dc9196affb0064c3854a19222528299cc31d26715d16081985caa8b0024aa2569b922a5d12060c693018137b63e48decab8b0594ae254cf8fae533aa78c7d729e153f622294fcac9b1cdcbfe5631879658c2ac2c6372b09513645f969a9abb244c6ae5353921a5132194c32926a54cb621d932c9fc759347f15243914a15e4398924318b224344ac870f007e0b1440a96fb0bc63144a6487a096fb20bc5be49978c0e265a7dec8851f793a3e3968e8ea32f12748cb58718d36625ac33c90330cd26265b28988b0bb162cc5b5545aa8a043ac29d4a514f5544e4879512989f1e9462757ff890a5ffa33ec31f0cf95b5639a96d4ab7f2454adf562d922258b2ae8c9112ba1571601c95c4a9fb00a4a7e58498f4e4f0293ac7b724e945ce18f9172a1eb) (ReplayFast.packedGroup 6 0x1b8c48686e12a4a1b2c38282012baa06ac46d8ba9133750c4a0f9423001e1cb4293997a91b71c14513952504021b8caea92d9161a2b545898ac5150a1ecc1d58a9d11b6266c0d48b051b3e07344ab8a6d0962466296cc499280d266e5628a8507562b541008b0d0f661c7413c86430d3e2a7418488db03520cf493b87492a622404024899a91b72a741008b0d15aa1ecc5428ac50356243446d845d12ae4b6470982f703ba02549cc98bc91b72a741008b0d0e3a2434986895d10d6236c3b98c231b0214ec0ee8a6d0d1219fcc5e80d30485575648689711c4e30ec4ae849928922f24bfb86150d121a5cc9e55af85ee072c1254e09aa4a1b2c704891f32160744397872d0816565e6cd800ea98712240d5896705f2257c4ae88a1120a18c4b7a88f8a847041c6df97410d921824479828f05324d425d4cba932c5501e192892322ee228c450961c9753247c48d8d0f32ba5bda513c70504021afc361939f144e2ea448699330d121a5c02d815b007e452cad796a51246075c6bf90dca747644c54252418e5e071c3b24e538f4e1ecc5664ba9944e080438286bf273e1b0c48699330d121a5c02d815b007e452cb528e530c2a418c9c5892317524374b005203982e00bc49a829d0ec9289e10087050d7e4e7c361803d007238ac5138491121a64cc3448697261a25748a5943f058e075c727c3251c9e45928dac9651fc9289e10087050d7e4e7c3618a2711462434c9986890d2e4c3424f914a944f00f43828201144e25c448695d51bb9289e01e87050d7e38ac01c86c3236a289c0eb812b00ae126c63e9327280d41c6044835ca0bb243c6bf4df1865600fc1338bad0801362e1e5950c9a672afc1ee8b0c8403242c38282011d3634ccbcd8d8b20ba37c43e593a30cb25f5a82ec2012486362c4b387310e0a114c74d8d332f362294485981b20ba1b2c37295251dc6410c0078de72f9541769e98e9a9b17080469987051b1668446f8ce9b0e62242c5a986c327a60574d0599ac9b1708043828e9b1a665e6cc0d9a129a6722943988705339a4d04a1142018e0a242c10087291a66226c3e5930d195e5a5ccd64d3384021ca4382890b1a6622bc458905d20e254943718d8b341e65ec66c86590d05362e1008d33115e22c482e890b0e0a41c437195250d961ca4d05878329da1a2435d95fb1be207443b488171b1541c639489090d7e1b0cc3a9a0d00be075cafe8efea0bb242c39489090e0a507c196831f2bfa003c3448527070616cc01f80ab16f2621c3e794c30dc667ea699c90b04021ca44848705261a15e4699905d0dca1b8cacb9a0712e21f3c249905b0f2d4176986890b0e52242438286bf0d8668249e9815d00be00fcd0599f29a671c144858e270dc6530a100c7050402226c9868d3300725a5c3e992029a671c14699820111364c3482e97b50dc25494365857912ce38a4939803f18a218c48389241093e0afc399914911e651d402b829f054248ac6cd98bd2e2949ce382890b007a156ccf1934b33bd490637090710e661df42e194eca0e34c3462886e50e0a242c3d08559318651d282ec2011a66226c98687050d7e43749e94d338402226c2bc8967261a11747148705121667349398b95007e156c344867f012a1a5c6ff914b29ce02dc361968d00121b2c370998f33ce1f4ccfe9241158a2a146998a9c84ef040ca3a4201b40609dc100870512161afc36190dd03ae4c0c0ad914918061a0c2ac800f0d2e3a0c01689090642621a13bc20120ba1c14986969720e2672cc0d93d32c021b2c13b9524a0e31c14b4b803f340e1b8cd044201a0ba1c1448599cd24e667dccfa88af1b7e452410086cb2a4a1b8437195ed20e21274082897122ee60ccaac8fc7060e57f414786890f3a02540aa81dd09aa0e441b48a9b153a342c54c55ed915e242ccd18bc72bd9080648586c3334a041410059f58e0a67344858b951c4e00fc37199f4b42b5c146c5505da0ba680e37197a3ae0a5e8a82ec70512161afc36190dd2986680c3c18eff20b9680e3829a02a9871c1436186bf339a2e440828e532985684e74d93d33423229448589591d361cc4a9286e329aa681c70e8970b41f1ca4ccb8e2b0ec6643c5ba59e5afc22beab9ac7c315995a5e485803b33c909de485896112b2217cd0389710926130426184c5334600fc13b969728de003c39a9996ad2f0024676973484ef217cb4b9997120e1cd4c3c8276ad2f217ca3780092d5209de13b82a303525f84b4b5945962e1ee4582562b85ea135411182a29f433e8419d5597b40e242c4b0959724064ff401f8e05328a58aad06c00d03323a0c2f18768b4171d6c0405a098d7e00f401c8e2b03ad480e485803b02ba1284a3a86c9001a1ccc27c9202b40f242c45894c11fbb2564248897097775c14d0297171c862eec7ee5a05962e2c4c9918b04b407242c9e98960b4032bdc3fa871715e55c567049715160938a64b18e28b3ff2a4c71f8abab2272acc6ba8ac4a4835bdc9209912b3fb247c54e8b05150a604495659a38e66668c01f59fb92120c7ca0f8527007e41c424e810512e20dec7e382950ed1530ea619147a28e5002cfcc81b2ae9649e3948527283e649acfbd9cd30364374ce58382b3eb1afc5c899f2a4833454920598f801e041c36486090c221e6c10382f711e60a84cc759cb92161cccce55273b39a)) (q (ReplayFast.packedGroup 6 0x592e30884f928e945fe1818a2d0dc61b2ccf250d5801a170c74186112da93c86b82891b340928b606c870514592de6787815d12c12d061e68f20945b635486a43038e0a28b4181982d16f245fc18f952508725c44a7d8b41007d45fe3828303145a03642968b79305a0c7c35f86c30cd20414b25802d087253ec5a0917eac972c742f19919260b07249824303945a1c1406c964b0a3e14a4ba0885f0606549432f9233b3ce5bfc08381c5001d0c0e06c8529262a147c18f86bf2e265a7c63e85c30c2a09840e28e2708020a8c98b8903091248cc181574181b2592c294851f0e0a1b8c35f88cf0b85592e516831f297a549421c94fb2e221c1406c961d919e00faa7dc49b203548ce114989c98fb31f491954bda1920362963d64b01b128b638280d92c3a14b496386e329f61c14b0e8b7901b214b496395252ebe199c5168b41020e01f4364945b0c22164c2ca87db003528b606c961d0a5a5d7c33380630e0a4b1c5168dbf2e82205cbb794bd07320c249748472af6b06a419e575f8d2a03625a0c03d01b214b49748b4132f6071c130832b0fb65b4aba0c0d90e0a587429692c71b7628b65bc86e32a4a03642968b13162e2c3438e886d145a29b4a1c8a9d29f7243c192849920ba242471294fa945b07343ed997b0ed61cbc3969301052a28b25bcc0d90a5a242c3e68b78a58f1b0c5c880ff258d5c4624e810522ed5876d01961cacef2a149568a9cac3b1c1435f80d917221b0c07f92c72c03233c71555ed8e525002a98c90b0f9a683aa61d2d50ff952b68f68e5910c63814a0354658d963d12a03d1ed230254529eccb130e2e2c12100c20116194e0e2a684fea51b4a34b8852d38e265004716528dae0a651494691bf2e6d4a3654187b914f940d672689349fcb38b458f97109ceb1f845d0c01b0b2d236e58b8b0d17422c12100cb0b14fe2ab473a8afe81b31c1446d820101b222540d59035251a3f94395883f232230bcc858ee7227252b4b46528d80764da437295250dc23b8c821863111e60a3c14c829716ca565a7f2d03501b23f9446d88950e0a4a3437295251dc64b4c9a0d043007a16f4ca8800f10223dcc04192b530d94b4e96980d8a06b03647f282010356236c44a870526824c34bcd93830aba40d40b08bf4a70722545a985bd0dca5494a768ee30c16508a9b4d3690d7e1b0c2db80f91dc661129a0c72b107e46447818765101e23cc95a82f114654b4e7f28201035640d646d8705251a1b94a928ee3007e236c44a8705206a25844819882a51b4da4c0d81d6a06b5e6c15f981b27a61b943708ee333e13f9646d8da78e0a0c6e44a831b075a66dc4818bad12c12dbe0e8903481b31c1446d82012a6203649a0823b121a53ac7ad86971b4e4a349698fe5007634cc5b786cb2a4a1964107930f10d61c24513801d1552307c9c18b0315362b0c38a88d51b0229aa9c1cda315e54c3e9868ddd092625c2969c8db0e0a080411d890d1eb6369c57d528d91b61c14100823b121a3d6c6d394eb16162c347f2803b1a662dbc36595250dc219640cf8da3280e2bfa7f2c8db0e0a080411d890d1eb6369ca75803f26a62d4c60e88ab0b7a6544932800f12e21b9437086590cb638149c184c3289e33b26d3c6e3175e530a5b7c70511b6243c9c5831d1d6a3d54b1f8807801e201c08186c88e131caccbd43ad915616f45e2870881b354c446d934101b20eb4455803f16de2bea699d3690d8615740ad8bf496df236c4558201121a1c14a75869704762aa4699872b261e2dba699d3d921aa1b2ccba4b6f921a1d8c3b28d5f18f2149c0cc9639001d15e69af8c790ec50eb61009341121a1c14a758697003a15e406c823b2a62236c9c5930d1bba124c26284c3007e2d4c60e86cb0dca196425e94650012083c12483ad15f63cd46d34579a682036438288db040225c42bc88ab16de24344ae979b02c24a325b7d53111b62dbc2bcd34101b225c42bc419f96162ab46998a9681b30804382823b11b61b8c7f286c3236a4da435f94c30b6e03e45d78103005e2d5439c8935308a49042058299053a251486e89091d6a19a43308307033e2c8c04680d9219a09149695341aa621c1446d831b2baa4d04244843331e63a2c384803ea683236c382831b2baa54c49a088ab31f54d0646d8705063657544b88e2712be240c9a08bacabab1b8c4279928aa63080438288db0b1a08ec45680390af24c34248897129871b8cb009369303614bca699068a93325947db4d11a1ba14cc40885e51a2150c692a8776a847204414788f29a230aec4794c3b877e0e22513c7ad0f662b4a4cdc4691679236e3828201144e1b2ca9286e10dc6243446d899b29d608ec32c8c3b280e3444d0a540783a25abccbd872d23335d7c0074c3b84021c144cd8a270476236c3718ba91c122bea5d4c9711aad266e46d890d144e1b8c37095250e0a080418f931529ca266c24494c32eaa4c347a38401187622dc32d82612d3653a24cdc8db063e357c51386e1262a243437195250e0a0804aea81ab25b2266c99f962332ae196cb7f835703960f5246dc90d144e1b8c365870511b62ea457d97e11a230ffc4b3895d293238725d4c8db144e1b8c48686e12a4a1b94365870504021224a61930d1c4a30ec57d978f283e003c39685271e2a65ec01f87e5039a3444b3b48db944e1b8c36597cb144e) (q (ReplayFast.packedGroup 6 0xfc2498dc283af02044b380d920a6075ca9282f9199600fa516c19f0e0a03640408fe1145a1b94a9292d910c24904cbd876b0e5a0a5c0078277114218b4479427784ee00fa984c8a1007e1a54a1d52d9840228b436580811c525c32968c1fd2a5546d6382845a9927592c36442018e0a020464982012a4a44ee96c845a840303640408fe10e0a067c34a82009927067c38280d901023f8434d82010dc2324c082849d0b1e1b24984895d2c9623642c94c938e0a03640cf961c8b1f041424e930912c1080635f86c3020a00fc0f0c62d3321067e040870501b200f401c88a307fe28b4372819f2b6a0784005957d28ea5c7c100845b81b2243434a993e840305ec34d8c9283c3067c51686e10dca00e401e870501b202047f0946f0b8613f45ba80d901023f844518a2d00721c140cf946f0dca0424b2595b50d960ffc714971503c202dc5fa41e18d3644ea0cfc081145a549417686e50d961c141ff88a301b23f84714869f339a126c491825d12c20b3c481890503ba65eca7d840b2602116c479819f07a24b442c7824b33f9067e34d866700c6080400c859903c214ec0cf50b7803209127f0c7d103553cfe0e8876a9e57226c3e8879a9e3b126cc1941ff921e127c0ff8327071d36461e2801932c9324ebfe83cf01c1067e7248b09161a20840cf4201aa7238b4c9081e11e7e6044b3b41e1b33e623a0cfc91d16190236178989e8103020406c8d910a5a14a40468705033e0c8c04181e11fc20804649947f007e3c7445593412a49324e06c8d910a5a14a4046819f01021c140f08201115a42dc4818fdc84033cac43441e180121b8c5d78c92833f03646c8852d0e0a080404685290a3e02040f091b526da515443594ad31f2003c9f58739064252ac13181c5034e5b4c0ee9403033e2eac58254ad9b220234382936d0102078401f54559b220234382936d0102036428f8529236a0784987803ea6db020406c851f0a5246d40f0852d00721634456800f30ca0c8443482a1053e3d7c1ad865f0d8546d606c86e3236a47b48c094a516aa003c045832129560d6c1ab81c107a93cae150829f1b35324e04180d90dc652648f691812a7605f4c5b8b54811b1c14046808101b23cac48688cf0d2a1a0c0588c92a16f5d14c41968c9fc316349b6420181b214a429680811216684474d8731114a2d4ca5d82009e571c1404680d90dc61b0c02b90b6875b1efc535420198a266b488687a0811b0204382808d03c30eb4a32408d81b2364429687051e562c7c294808103c23f84c7c93eb0052515404686951bc64c3c332853b10d61b2c100545581b23f84382869b28a94faec1d968c9fc307843828081121a324e01f88ad1fb9078606c8d910e0a147c04086e30d8646d4649810501f2003c5aa94ab126a38d420581e10dc64facc29806316520cea649c7050dc61b0c6c880d90a520204a56802919261a547f054ad805e57540844f2b81b214a428f852d0102242cd088e9b0e6222945a994bb335a4434795548d902e54a26c8c0d91b225234a5654d9a6025452a56cd910102036448681e31eb6003a8bfcb0518c22c327f2c1a92dfd364638294bd22fe03646c8890d119e1a54a6c86828a8f243c2a34d9181b236447f254ab921e3ad29e9cb1f040308043b9871516062aac79a8b049b231c14a5e917f0102684437186e127a651943198d90a8ab2434a2a5465807616f4a3753d381024db61d698faa2ff020437188ad21ab24347eecfdd12c13f9634a960e9f1b0f441214d918476036434d86670b3a03246d7419facce067a6a6c7db2add28ee24f96128f03604ca558a3a860703542ca408181b21e04296870506063f9404085291a9a1404a328b1f1c5a5c1435f859f0e8e2c045818f6715fd020606c852d0a5235344858081063a3644484408181b214b42948d4d340e242c42f80812eee147c7c686e50cb245fca2d86bb30ea38ac86a964b12c2678ca95951b0b365f44963c225040d45fe48586c9258e040c8a4917ea58f1b2448580d928de00fc702800933c654aca2782069f1b242c35f8f8d30ea38acbcf84a312b267cc5e984c3251b0c8c1ab4d4daeee1b8c36186bf2e1652b23c0cfe506061c149638d4d0f02243c9c5831d12123644a5e8d711e1e1b84a3784fd1d0536469c5890f340e22bc399878d28ea67ac9b6838e9a9b353406c8d9104764a344818b7532f6549435f528d84765abc946952503a265ec3b5872d2602565a946c6c316f2075a6c8c90b2a621ca4b57938330611e064868781297a1b8436592c706063f946a68705251a21ac7878d9127a651ba946c95912c225c426184c10922124c7a6803f29de003c39d8de699db2c4c58b8f6716191e069638fe501b21c144859a070f021b2c676886b115e00fc94693d38b3e3c82946c6c9020645249c1917fab1e2422676da07121625644b089710926130c26099a31e9a003cb548cec8f03242c963970506063f9406c83770e0a1afc36184cf27a619a42cf8e79229225744b0890912e221ac190834506921e0400784d5163a153416882f529c61e8cd0288c71622442c5814fe581b245fc29685012e825194181974101b245fc29685011fca1c1435f917f1c56184406c974130ea14b442f80810a020c0c48587970e264a32ba0c0d922fe0c0cbbb90b78d2a42dab89c1cd04855c463e6872932f5) (ReplayFast.packedGroup 6 0x36fe34c857f049209141e881cb16fe47b2400c801200d369e456896112b20b146d396fa9a4300e4ce7800e97a31c14253899b115a3a242c6890b29821cc44ac845d058a5e6ca7b8dc3001e1ba47ad86c301d22aa44ffcabb1aea29ea253cdcf094d266e57c8af7007a00e4382858d1336127cada943f065251bc715945b0b3e21ac1af8d211aae259411d890d054a01845e8871d0f5a1dd43b9853b17ea19fccf580ad09c21a742af859700360844ad48aa926463d9c3fe881f04a607b44e289c9138626f44ff89d5037a150c2fb88cb23c60b825e8caad157e4c8c57f92e9277e1d9c7fc8a7e93372be457b858d1a42266c3d68af493371c1401e823b121a00e44cd8af51b4214ec6698bf50b3e38ac5e84cad8016366a5e8d57d25d232b47b3499b8e0a355c4b2803d1b7e08ec486803913363cfc98682c9057e2bd44368da10a76334c5fa867f0b3e55f405b932301a2034c1248bd09e7f1c146ab8965007a36fc4cd823b121a00e44358af51b4214ec6698bf50cfe167cabe80b726460344069993117a1266e4868039007a2ab44cd8da10a762fd4abe94f49e2f2aa4549845f157536fe0308add154a2ae4b4e8b25151e0c441cf8dbe9c9f2434030868b2fa65e24341854b33d536fe6d083670a764fb2690c90d0b1a00e401e870500c2530445892ed093e0b2470499eb28ea2fd4341971f0aa61a7404087292c4a2424b209825286d31de3dc973493372a8c6908aaa8b1b126c2c688a3261916364cd849b007200f4382890d261a2574a1f82c712e2393c8da849b0e0a266c03099cd0b1a0a9456c8afb15f2403c5498af7176a243438e895d287225c453184af18ee3a0453d8d0b257643b4ae08c7d8dae275a63bcafb22162bca4cdc49b0e0a67342c684a71336243c491832512ba21ac1638c7d18ee24a4220843f29e6003c57c8af70d7e507c2cf95f2933746d482987051e2e67342538f3f16461c14ce6858d007200f457c900f15262aec57b8bb514f62434184871d1b7e24049238639314e1dcc29d8bf529ea025456583670a7e266a8dac705339a2bd289dcb7f326d42062a594f4a0a7018456c500f95ea1eb457c4ef79dee2f322c7cae3154a2ae454784130622163c39890ac9e7f126c4b2843712ba241463e44a7914606ac2534f17863e10f463e44a792c63c5c15f88f132be129a4afc95f12c2240c8074c7d98fa53ec5bf4f179146258c4af43e1881e12d413d83e09c53103c4c54e0980161ccc6cd87a09b871cc44078da7a9ee249478b4d9b89f251ba697c847315a41a222cc4d709ba55645e982a10266116268cc90f2101332e21289d296ef2bd43d98aca945b394c56787bb8f7a2bfa31dccbf1201163e56f8adb1a822b8a2c3cadf15722b6c53c8d2f15c512f63dd8abc88b767fc554437785a266221b5c40b1b3d0c6e3ea99e88403143495041e195ee2bcccf08a7a833f289c56787c31615036627b85348103654c56c40618102067c44a80d91fc20ddc37295251dc601844b3820080c30ddca928081033e22543728ee320865b640f0870501b20dac714831b097a116c00798450646020c030816112c2240c5bb880f256a366a22dc0d90102067c44a8fe106ee54943728ee308b6078401f44bd8102369c0cf431b86ee02040cf86cb0e0a38a418d97ca88b718b42de942286370c6c0404377833e1c14040889526d25df40f0c70501b202047f0819f06d6225401c83770dca549477181e12db20bb4a9f890311e61a546f186830ade648a1c1ce3506ce2a745388d1915110dde0cf858d00721c14361971f215e036213bc039007a242c74d87313359080617c88f083c33b8cc5a41d791c60aec407419f810238a406c8fe10e0a067c0eb83ff12ce0784296851f0a5208045e983830d7e1b24a9282f9199609dc89084bd09b509ce95784da83af067c38280d901023f840eb95250dc20784296851f0cbe48cc139890f063a5faca6c966f06ee226cc3a88a10e763364a51994a86ef243c04080d92b6a2584479979f06e718b401f42738e0a116c382819f03ae549437080d903c2147c32f9233010238a47f08273113661d445188a10d9244849f08e09056109ce382819f03ae549437080d903c2147c32f923301023f84139862d244e258448294d92cde23ca139c705033e075ca9286e101b2078428f865f246602047f0947506e600e4bcf96970206054c007896127c20c840e2986704e60d6a1b9c51f33d651d432f95250dca05ec702803f258a5364176858711e507860eb95250dca067c06c80811fc207844308f3e83c3163c06c819f03ae1c140408fe1145a243c0f088a32611078618e890f01020364ada8961094200fc0f08d71010654ac96883730c75078637294ef0c5a0ddca92946f0212003cb2581e1038a165c32d97ab003528b606c819f06ee46d22c7c0d9033e0ddc0eb95250e0a44ec04041d781b21c1435f96012979067e38280d901023f84714819f0a5a14a40eb83ff12ce0e0c35f952505f2332c01f979f1b850e0e4b398751c5618b466588ef05f2219a100c08112ce0ffc244895f307a0e0a0ebc20101b2067c29680811c5228740eb4201833e1c14040820130ea228c1c1c8a10705080606c819f0a521c140eb858f01b24c3424d961c83af1c1406c819f2c021afa0cfc70501b202047f0819f040228b44b381d71142)))) (q (q (ReplayFast.packedGroup 6 0x854081913b121a00fc74d873124861174bcd849329762dfc49489252c7e0f865548abb292e29ea081c705042a243401f870b19264c344ae8cad047622dc46883e1016a2fd43418d3b0af2152c2b8947520c61dac0819581071d34ee3828215007e0f8405a8bf50a76324c9868cad10d638b469d854b28ea040c00796072a721dcc57a4d3b9c5a2bd43c5ce530ee50f863828215121a00fc649930d12ba32b445b88d911a2259c385823b0f16018434f83e11a7653b4601867f30ea02ac0ad99eb0d3a1b0c27e85970d96006cb86876b22e206a4a0c99689a7701843828215121a00fc649895d261a32b445b89670e16234411d886b0a7634ec6d3854b33d651d434181030d32003cb578f219c6a5d6a6d3c53b0af234ee57a8e2d0ee61e9c5794cada9421c140308215121a00fc649878b20fe572ca2e930d0e1632b43948d3b29da300c33f98750156056ccf5869d0d8600343e6946d32d61e742cb92c70ed534ee65687290e161c1410a890d007e324c3c5907f2b961564b2090d515f532b63858705042a243401f8c930f16018483f95cb261a21ac040855329da300c2cf815b0d861b2c7904c9382c205746498bf48f171c1410a890d007e4c3493888b70f1657ecae68bf514260ca4afe478b842a4c34382890d24e222dc4ae89650e1600fc03090531a7667aca3a8bf50d0603a4890810301f2154c3c595fd0d3a3d6404894371b4e2aec5548cad1aea117c5494d3b842a4c34382890d24e222dc4ae896510d61c2c01f80610ab21ccca768c030cfe167cc3a80950156056c361869d2af62dfcb888909060e2aa48da83671a763484c029323158146d654c8a9526462a6a8cfca931e2e0d9a89dd35d109e099421f935116ca5c1c745800e8e17243410a870500c25c1c986895d2276467c45b8967007e0414385800d28e9467e38282152e0e018483f803f020a51d4361800d28da659a89dc215261a1c144869271116e21ac0308af7007e2be408294750d92592c89d859f30ea300c33f932301562bccb88869ca28f16f4455806128ca2d4c364946d01fa3b8ca6b46f3a1de1bcc98550ad92c248b44ae4e0990f238227afc9673161257e57d8a93062242b2400c19d040d151e4558e890b7a257c913890f12b25e6c831803b0a8e20045a986c9102224a4b8f92b506b5151e2de88ab0076535440a854716fe4ad47af96ba9717584474d4b51921e126493298f3007d25265c586f69287250c4558b5112b1250e482894326ba2524abf4b518b7a2d449ae892504ca2042612cb13184a2c5a88dce2d163e1dd457a510ba886065410750d595522bdc53d95ff15f1420607983e8a0ff242c4b0895d113625c281ac07b1c1540a655491e315753fe639a8ce89fbb073c3b543e1954a5a741f0420184022bda7ebc283104a1d22100c3d915f62a4c579938d104234546a093490e2e34e47a48b4723ca491c1004f3f92124af43644f1b852209c2747c1cf07960d52727c2dd103e231a704c1eb276130ee18e8c3a9b8707f4b124c3b815230ea6dfc81f05b6231a6d3c7290f9e650c36180f9182e40d490142ad9fae0ab41f14d9b86223f02690cf1b152932b653b96830a2629f263ec7c30f8a297263bc825245e1d225e8c2550ff5163e195858f001d2ea62898d610ca606a4031923a96871cd40fb99949337451c2c7c0613342670ccd143ad8b1a0eb4581458d8f8a446a2bbcc7716061ef456944a795b22d0c57942778016420210ac2150b1e22b498698970e0a16342538215115a163c1ff930d1bba09dc57a823b057e243401c803d155215dc60d88172a7e3ec44798d212052334402d86c30d9619ea2bbc8ad261a377413b823b2f360afc164845d121a0ffcada803d153a2c1456282b106221c543d3839f06ce02545fa86830aba15fc2bb82453116484a13bc73104ee2374b7d458f8e0a085445684a721a90856382899b114656d4549899b0b1a1c1410a88a3094e4c3415f83ff2b6a117455482c90b1e2ea41888abb082656da5d4c23b121a00e401e8a9d158a0ac4188839f06ce02545fa8683195a15742bf8699049209140e783d08b1f0184382803d0b1e38b434f83e115ea243401c8e0716262a745828ac506220e7c3d389011c7a0d9c04a8bf50d0614ec656855d0d321dcc5288881013254ca2c7ce0715650f865718aa515be2ae4547841306220e7c929891d104e20a41f2907f06cd085603087050b1a129c4cd88a3261a0b2422e95b507fe00f4727890d00723824cf5947517ea03a429d855313fe163c10a8e0715961ef458242159552381c5658a9d160a2b14c8993d90a260c441cf83e11ac224042b48e3d030608548cf49ff8e5252e24cdc705007a1634253890d0072681c7ee823b175221aca24943f0582266cb0c832928de167c7158bd113fe5c14d004bd1807a67ac0ff800e93ff0184a2e890d1b3619fc34e859700360f04b898e8e93372be4030858d094e1c14d038aa9175212bc4868fdd10d60a9456c8af50f5a2bec5498af721de3b0468595c12d96107463e44a79b861c1401e858d094e266c74488ad2b6a2f44986845d05920afcbcd8ddd121a27fc6908da710023ec42db870515ea243411d8a93157628bc188839f06ce02545fa86831b7e15724ffc705115a4c3422e8ddd121a3a2401c803d30ca24943618f5b01d227fa6e1c58d1551) (ReplayFast.packedGroup 6 0x3fc08383fd001e3b8c5b241ab820602c401d890d0e0a01840d5820109124c3471288a129ea0202100c705121a06ac2a380b1007601841ef94f50402228404042018e0a24340d5867f17ea02c401d854707be02dc06680d329ea040c030869f261a389c6ee83fb065624240cd835904010fee030800f2d4a16e48cb86c90c5664720d5c54700c2040c058890d042a1c1434f854f0c3218442aa860b261a389c35f86c9091206aca3680ff020e0fec1f881c70dee17bc47982fd1212066cb4a82018b0e2bd455d8e530401151e03081030e0a5164058803b042a45342ad88af33461224b6a81c7842a1c14030800f172251b4138979d33924d42081c7050162040c0e3832f20ba00ec48682150a8e334c61c94148a8f1c140588103038e0cbcbec83e1047647c46ee905d2d362434030854f0c221554339878b0d7e418cca3892519de4c7c3b583bf035240a21f0c03b24e50cbe4868923064a185479f41c782065f64058890d0e0a078ccbb81c683c747c4913930c838f040c058890d0e0a2e9c01d82151cf6507c0e3832f17ea19fc04a81e304ee1a64a7a9869229633fc5c886c9121263f45bf86e71252167c389845d33ce4d441268af71526384ca6141e38e0a24340588103065e19fc5fa8215283e071cbec8ba703c6034406980a725d2003c2dc8b3f3326682ccc597c92e5d0cbe48686190c22664c98641c7921a156c457963a820702c44868705042a040c9a98b5324ca250c7448b7f1252249422e854707c1040e058890d0e0a2e9c01d8103038e0cbc2c7859f15f22bdc57a886d2be5163e6b8946e865f1c140e381031c5a02c44868ba7163e01842f9869f0932248c4ae886b0c2a186435f8bf50cfe2dfc49480ad0d3a45946fe855f049a098439d84e115ee2bd43b9854313f6277c69841c7820602c44868705174e00ec10a81c723e2355c9e5930c838f040c058803b121a1c140e3925903c72434030869d32ad071e05881c70d323c120e3c0b100c224343828ba70101040e0588215229a156c4578bf5020630e41c095d082071c1448680b10ab62fd404a99d312ca453422e8ba700760854cf18103016e452c67f94e717221b245bf86e71252167ccf3840725a62bdc1268a931c265d3c3fd4103921a156c33f8bf50076029c34c858f133502c648682150e0a00fc08180b131f20cbc11d81c7094202d44ae90ad18ca2fd434181e30c6a1e2c2a5857120c60e241c783c109a208240b3819501f2461c3b541e3816a2fd429d84a1261a225443593d329561b2c5d741c78e0a040c10a890d007e02c4c7c81e3038e58e4a768c030b7e056c00786c32d5e257a4c4ca5132d22a140d4806f0ed61c2e2808656838f1c1410a890d007e040c05898f9065e078c3858493261a18d43c5872b0476152cb2081c712bf1b2cc258afa838f152c98186c31b6e003c0ad80f90b6e1ffc341802f0ae2071c3b54635b1f2243403080ab195a2fd469986350ab91c2e08181e30e561c1410a890d007e02c4c7c90ad2f36057436196410d965f2a229d421148d078e081806101621c14a2c8215121a00fcc7c832f08a6124c7af870b0f16078c986886b163e51744af853b2c7253b46018e75001e16dc0ad86c30d961bdc09d813929262aa44c48f3515f52626c428b1692bf2bd43b988078e2a2bca3c5c90d00c21a74a75470bb1f2243403080ab195a2fd4699855d28da5adcae44453865e040c3828215121a00fc05898f9215a05845fa853b15ea114c4358895163e1dcc8bf87151755114e0588215007e040cc7c8aa9121a1c1410a803f020602c4856816100c2057436186c90b6e1bdc09c964d08ba114a197c1030e0a0854486803f016263e40308e9b114a1cc45c5845d2f36124c0b0815702ba4c3c7c786830d921b0c34e85b70dee04e4b1f832e8e1307dc914445392be2aea197d9b1286e077491440b182061c1410a890d007e44ec385823b01625e6c0b094bb17ea1a0c5bf855d0ae21c24382890d042a00fc081913b01625e6c385816117ea157465684a109260184403890d0e0a085401f80b102c2040c89d979b0e162fd42ae8cad0942124c0308453163e14ec790963f0e261e2c3b9832e8f171c1410a890d007e02c4250870b020652ec5bf884f2086414c249913b2f3605845fa855d195a1a0c34586cb02ba018409f84530a763c84b1f964d00c6194431c8713001e010458f832f0eee2a4c57c887716790cbe3858af481631c1410a810322761c2c11d890d007e0184986895d1d122624197872b20d2444cbd68763121232b4290852b0332418ca69800f2f1a1ba405899a6865f4c34435870502061c2c2298215121a00fc58f832f016a2fd429d878b0a96418c64c838e8f171c1410a810322761c2c986886b08a62c7c486803f065e02d45fa853b0d061a2c0308c9312ba2624744855d1a661a74ae486cb187609e457a8a7b20522bcc3c58b81036e25ca197c1030e0a0184986890d1d12085489d803f065e53b460185bf0156201a197c1030e0a01849868e89042a44ec486803f065e152c65688079e4258fc7ad8806995b02ac8e8432f8e160cbc08149898ffe401a197c0610e0a3a24486895d042a44ec11d803f29d64d7c9cf855d1a661a74005800d16fe2494107898912124ad4147832f195a28be5178af4995b0f2c1214c9395ba318456d470b8e0a)) (q (ReplayFast.packedGroup 6 0x1a6469d810b015a0f3400c8d151a7a0bbc164824111aa0704017800f0a3a16d42a586c109fd34f601f84ad0a9e10c418f840704ca09b4017800f0a3a3c6268ac491007e153c6ab4ba58c3e1a6460180a30fb6591405580a719721f743d183cd0032217c69e8d150a0238b47a294631749355e3868de29a7b1a6469d80ad2c8a028c6018cb90fb60064006854b0d82236c2ca851d17a600bc0e588d52de2083a69dc3cd010a34ce0bb8efa91b75b4427f85dd0c121712360c54b015602b40518c0319721a6400c890309ee09dc2ca860d007e1244388461f9806028c3ed96450156029c65c87dd0f461a641e680190d8234542a585950c3e34cc31485dd007e13fc17787372e0a34ec26a840b2b4e236c5894d3b920e1c4c3d180c72c7a0d5c0d4840b0e92569c5824d338d320f346988efb02ee2fe2698c3cd010a031c6504d15ab22003c0e09609007e153c2ca862917a60d52360c0ab015a029c05183cd00321b0406381771a2a00fc5fc851d001e0704b044d15807a3454006851d041e23540174d15ab22548a66cc6f930a91b06b228c030fb61b0405180ad0156029c3ee8699079a006477d808519421474c3481c12c1200fcb51890d0e1a53d265cc061012530e60e08321088e5a52601c0ab0d3230e46018cb919a7153c01f4cb98d32300c17794430382029c8d34c3981461a641e68019011202140638cb930d230e42a58598997300340e09313197200fc2a79446987361a428e8bd3005e0bd461c40a38d320f3400c87d529023264051803f0aa2300c2cd8599011261a4307852132923152051c7d5079a0064a408699014605840ba800f1df61534042859b0b321794650cbd3211a00ba64cc1fb05de0922649c2210f3932062a886290b2d30e660e824909aa0e041074c1d807a00e4177824918a21352601c3cd00323bec2cd859902ee17945fccbd32c5e00ba5fac1c103ea091a5d7d8cb12812e9e05181751d4501961d8830f00c92e469a481b1116a1c5c68a8d41290a0ccc2158901131a405484a4b8b8e521f343b14b5383525e9c389874a8b072d443b1803d0582160c4774b518ec63c2c47c85838b063c0a59fc63715e1289e18f8357262e022ca654a1d929625340b3499b915622942ae49898e56461c3b481d1039253742f0802e92bf1ca4778495592aa29bc587871d289a50e24aac8eb16962ab4b648a58929303243404141828605041b349438df2250a382caf90df21c144a1cd6515ed1e2e8238f9c8e0b018457e463591ae2c522c7cae52ce22c1a2c5c8451e7223c22c3c1d10ec9151e16e828b118d0fee3e7917087c328fcc278a7287bf209c414898c8707243c24c895c865f296c1dc8a40847720c48f44215922e5e3a100d16b1c41078e4808ca106c9071e3949640821305d44aa410791463462081c7d70c6103467ea8072816357349404061921a1c140588103020e47c498680d1271604240308bf5300e5e8207ec85511e5018638291f1261a123c1f0823b0076243410a80610a9e18442aa860b28de1afc3648cd920c651b467780fd10c223cc3b582fd045e08841c54109820e1c1405891f1261a034424781032716451c1f0823b08ba018401d821528b2071c5fa94ed187202b41ba86090f16165c0848a1d0d85042600d80e92e3e4afc084918511e608c41ae8e072745071e8f8930d091e4e2c8a383e100762434308858e81a31c14058810723e2040c03081c701a230745a9872b28ca03f44a440d1838e1c14058810723e237740f18967261a13042618061020600ec486832f17ea19fc34583830476034434c914b29ce33fc36186cb28da65ac10083572fc22622068c1030e0a02c408391f11bba078c4b38383155208ec19794ed0b72243433f8bf5038e4c3426284c308ba1e2c06880a7019a003cace8a7b07be070c12543df99025b321c1c705121a0cbc5fa8095020e040c0e380b123e237740f18967261a117410a963b2d5e2aa453d8c811c262a72197c1070206071c38280b123e237740f18967261a131426384c308ba00ec10a853b0a9e18442ad823b15521e2ca3786c919b20024b8f820f01ba007c5fc8a7b19022bd45139934838f1c14058810723e237740f18967261a040c03081c70b7a2d4ca3696b729ad071e38280b1020e47c46ee81e312ce040cb8281c729da167c1978af515ee3d9c57c432f8162041c38291f11bba078c4b381c729da16e4486867f17ea025498684c109861174081803b065e1a648a594e719fe1b0c36583570706604cbf08a84865f243433f8bf500c21a7405391492ba2003c3cb81f70fcd071e08180b10e0a1844bd186be820f018408180b1121a0854382810716a21264491895d229a228430a86190c1e25c435f86c917ea19fc07f80ad0dee1a742f5832f124621ac1928e75223607749e24107820602c44868705020e071c45591911c4d071e0838061020602c44868705038e12249868e25229a228430a92e90d7e1b246e086cb01fe29ec37b85c90bd63c540c0820115ea0f7c58b8b1115361c7448f830912024aec2148d3c87bf041c05887050206071c244930d0c2a1afc3658afb0b16246a100cae315be342c57041c78e0a243408381030162071c986895d114225c20e3c90d0e0a664ca0f85b9038d06ae39487cb0f2d041e08180b1121a01840d588ab0b7a307493298e5178a) (q (ReplayFast.packedGroup 6 0xf1c1ab944f2602508aa1dc3c729fe5f8ca27886911264b8aa1bc129078e53fc398884716aa3eb44268e51198e0d747be9493144e0c8c00792b50cd2147c27999d50f3a229c110943f02e64ace09e815d09a904a61e394ff256604a4a21949916aa3eb44268e512e520d7409e8a27046613540ae84aca5671f3c3e983c729fe22a40fd943b29fe1cc47d6884d1ca23df43d0910d0cd104a63e987cf286e0f1c01f88a728862d547d692b3198e04a4a498c410646003c2dd8f72a8871f3c3e983c729fe50eeb5b942310d150de1e394ff02e62d545fc96b7284717b43344b9b88160c245cd467180564604338541991261cc442188f30bba2032a0acaf1268a2b92a01ccaf007d4fb63678ae4a7d7156427f53e1aab2121c26d4b7d824a2df29edc91303fa1f4c89953d983ca39227b8c5511ee144ce3989132a7a71f4c10353cb8e1a1c3c2a993c5863600fa85bcadb0f722b827c6d0b71f194e9e14782fea74713dc006802d0bda53729c0d4d712c14dce1df90a2a6db226c7c74c07980e3f4a9b4c195040d3eee0d8800125360ce40908fbaa6bb0ef49b98e5127ed4b4624f84a125a200fa9a8d0671029362e1e580190fb6073c6c593132ff2338419197969af3006480580ad1af20564a284bc99222370c19481fd165e2f240b0838b0ab2418a15bc93d056e2502616c3cd185931ae3ed8c6aa6831cac423892d0ec64ce62f58ca4a61f230c25d530db14a2b82985c17d02794c262f68660a60700f425552f781162d5296cc6610cca17b458e52c7863e10f4aad9326966b3e5459a52c5863e10f4497893117da305c42e812f2f06072433e52bf982e1d747da52bd889a24ba939cacd10322b42754cea915b5499636b88271235496611d898a93cb0cf419c8121051a2792921c01308e148ce63888890c061de2916c8ff11f61ed46c0893b2fd9486660290d0a42700b40e94d43908e1cac6a151fb921a32428f8c1b1202a24028f4c29b0601479631b8be6a3c71b4c35985cf123547468fc90bea36b0a3c1224b418d322d028d3c8511aa5465e014826529ed3c464b48f10a32314ec340517f863a543271ece3d15660c4454e516b8156029c67b800e9c8324443cb96292291338e67199bd113e39028a3c9110cf2058cccc513bb37e66640b1967ca24301b4328511b881648da79cc31d064233fcafe8f38a22753843ce510b99823e3c0558bc086532cbc2ac81fd0f9e244439499951b860ca400783271426531467550d5920a240c1e3950ca0ff241404592f6a0cb111c42891faa0a717ac1ad97830cbe1bc2640c5a511021fd2601c5270cd24c043b448398f7e4d223f7c3c726e50cd631b92371236193c14681210bb234744c08027134a27dc51587ef107201cc19a8c031902240241cc003008e4e023f7c6370c9e176428985051072300c0398047008a24043f795849807193c2ec8b81180625d2823c003008a561489390438bfe16aa714c4111c5140a6a96803e9cab2aec5318a470766395202acce900aa5692673c73319cd401ebc98ac699cf13cc6734fd595b2129cafa864e9f07101c200815d2431172e83285cb2efd3db67c18a9c95df3db458d4aed95d22bbc4108aec9ebf48d43298ad50a262c127accac50d9e2ae27a2c5cb188d338ecde8ce29e7f00f417e417b83f24f12099c13302a605ea79cc1630cfd39ee342867f02c639ea79ad5531e432dec2014f1995622aac50a8aac9e0b29ec55d98c915253bee19593da9d1361e40174e7ba9ce02dc332800b1ceb1bac2994e6d905a4e9a713c1e5279938960e8802e9b6f07f45f54da790a2379229fc53d0a7e2cea6b8caf915ea361457e4d3da8c62bea69dc309179d3456480915706820c3c4ba84211a3932068ce87231071300e8ab830d1ba220e25d3d3012aed2816ac186528a37665c2e142d3896a12dc169851a9167419ccb646c18e523174597848d179107660178c171cd9042600c83cd19320becb2a9443007e05d4084829f05220a74b1586991409042600c809305f60f34b2a944303ee1b040ba802f03b222ccac0854d0a42165c5d3810909be058409b80dc974f23845c548b3879a01e45d346c1805600b431781d90a562184cda85968c5318bc640889d0bda23ca30fc90709fd024e34c809281470f3400c910b0491024e05183cd0032038c5a0807b02ea024c30f86c1234e1a0230fc0930146564a049c61f0032024c7ca87db0fba1f5438696a28127028c5a0817500320f34071807b0d82469c00c83cd01462d040ba86c101c601ec69d80930c511b060e09609007d18a600c83cd01465bf40714093801a00fc45991bd2cfa1a1448687110126637cb2397b88c3f028c5a0817500320f34071807b011234ec2238c39001e18a42a5861f005e072c17a944326721f5469e8cb91a2a1c42314c6c10c51236e0e598de8d83028c00c83cd01c601ec0448d3b1872469a314c0a30d01187e28e85990b2a1f7431498950bce24d2051c3cd00321a640518c030fb632e4b2280a7015a02ac69d861f088e30e4007854b1ae239f4a7a8cc706aa240c06381cb046600bc26a851d0d82236c2ca4d718d32028c6018cb92c8a34ec30f80a71872003c2a58d15015602b400c87111a7b00f4306820f0b2a235428e802e9a2b111c4b293d5174b24bc2f786f08c3f187c5d286c18156029c0518c031972) (ReplayFast.packedGroup 6 0x2312a5ec7150e3607ba92cd49b271a4962981c03b2605142e4bb850b131552ee18f8406a973203c30a88129e27229c78954ad878230a2a55c5eb0ccd489624a9224a92f021c09d8664a8ff00ec01e84a8969b2d34ac35475880e10040ae84aaa8df3964497546588065bd4097802ea8ab5564201439786120e5aa28d58d09b94e26b398178a47f18dc34792350c9e4e240368067247d47fe13691fe9117222c23b893ea8932ebc54950038e3e400a6a6c52d1a9946d60df91b53139510e0aa813ca86f147c2c95423acfa451c87f4c218eca1d8c0e88c20a6a3293c3488ae0a51b05844b051a18e521f34860510d853e0752860d9bf3331133e3e784ce98731cc44529351255121a68608b18820357f42ad803f0862121c0808c4084571cc42f194c9284501ee1e38c3900f608ac00783212ad508ae2ac8c3900f604a4049808f0ce2461cb508731078e08ac45388691d361e840fb800f0b76324e30f8354845730e403d81290126023c33891872d421cc41e38c9310d23a6c3cb87a103f608aca24803f02ea124cb934e9b920a0d52434c29f038221a400785e309fd324e61c807b0252024c0478671230e5a8439883c70ffe324c48284ff2a420d52649c731078e324c1aa861f2c7d324e398834b121108ce1198c929a63121c2004c39878e023c3388bf90bc6461c09480932d420f1c9468c3899431e5c11387a098730f1ca49944306ad19c60158029088a0214b318868811f0f1c223808f25ee328461c884d16aa213c0bb8671010a62241ae94932e520c7c191800f1a622594492813d1d361354aa1815d095a04442df99b29d370bbc11982311d36056c06e4d3189be136417782330462468474d4ca1888e0f1c17d896918ce300409a95de98730f1c0478093088e04a461c94ff2cc60d5ca4997f12d420c8cac895fd0c3d30e6094808f0126021460b96a100f630e4007910d12ca0f1c97b8447286e2444afe84ff0bc6328469880d70d0951260fd822b1bf200faa1bc07b286e0f1ca248c8506aa4c1cbd889052bfa4a947178c50a8930d2c7785437815a570a886c3c7011e4bdc2238129286e443418e81fd2b86571cb94987b018e511411984dea86f111c03093d50bde1bc409c96631cb144360478447078e44343e78e59286e0c7c61885ef17f200bc17a84df09ae03540ba97b118a22352a1bd10d0f9e0f1c223957106a94bde48387330e6a5bf4663510d811e443414f81cf25ee218a886c447078e0d740428c310bde00bc17a824b01aa137a79cc799332a22e2047c129078e3ce418e81fd2b86571cb9495e7197602cc5e49149011e4a9445395e11cb13ce60949437221a1f5434e8f38a21b2444886844702520f1c61885ef2b620d741ab949317f2241cafe81350f3a088426f5437a21a111c1e38323198e0d5403f829f005e4bde2f78c30a5c3294c1d28a9ea21b04a41e3910d0faa1a7448892e11e7200240058323198e24243be986a9e73111c1e38f3925ee0d540e09750a5ef244419095fd0d093ce64888447078e02dc0b0815509aa08cc79c8354a5c3244418e95c301664524484510d92224432959ca9b074a293a886c96912ca111c1e3910d1e9a4acc483831d06465644afe999d007666fc6ff52b3888e0f1c7a6896912ca04a440b8cc706aa24244af978503521c4c399917330d257948c686f90f16235c5ad8b18a31b1a2434185530d394436398890916aa2494886813100fe1cc4979884712d2259422383c7102e0c8418f831d001e57f474d879710d638bc26a82d11f3a4acc8c690c0a5672c648c6c7b9118d38be0b28e2ea21b1cc49798b55088e0f1c1ae835729260c7c191800f2bfa3a6c3ce817304424aca74dc731007e67448c644cf8e525432094c1290f2617b42f784cf1d361cd4778457f8afe1e6a7f5c7d305f6090a74dc1290f2617b42f1800f0e663faa65dd5d32b8d1e4e1e38f8917a63a22094c3c706420c8c094800f0f263a6c88685270bda46145fc8089069632ea886ce9b02521e4c1918321120e003c1e38de110be0bec88685e30bde4e0c334808906966602886ce9b02521e4c6f0885f05f6461448283230642241c00783c717a62fe401780892b5e00742a693830f2e674446894369d3704a43c9890506460c84483800f078e303c74d8de11cb251244318bf9053e022443182f50496090c00e81fb0a9a4e0c3cb9997117201842e24e9b878e149c2f68e5910c62fe414f8089197504a618e8905078e1f4c3ea87cf1d3617b488692e1025239645fc80890cba39ea094d2f702514b863ea87cf0bda14cc3e9885f25c23cdc09487850112007446a4e9b9d3651262f183230642510e483800f1fd757f427f4e9b8f9e1f543e98323063a0c7c1908905078e2f4c74d885f1cb2218c0078bf905ea022400e88d50f121e1430f943b2886171438297ef1fd61b0aa21c03b2f6205e426a543b920a241c03089650b8a3d744ac4e9b97a61f543e9832306420f1c094808b01122d54017801d05ea23540fd8789001e187c2dd803f286e25ac2498e9b1d321352a1bc4df02ae11623c9c12906960c84482808b16aa02240418731078e003c65d8793005e0bd4125801d0a9a4e0ca11c7ff0f2d32ee2f6851f005e007465d4793920a1cc4979802d0bc64b8c27f93830f26007412341298e6204a4a11890525e650dca87943aa847))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f4431688ee9ddb259c44d84891dd95d7ebaf815b1c8d5d7ec39815b02153f164818fc4aeb707141ad57519a3a39b40dc874ca44317ac299488998e22224910450ba88a0e1a1f9c0250bb6174c2858fdb07e55d3e9318170ae9729cc5448e352e955d161cc9741861247e29dbc6fd276d0cce38a89011bae0ccc48e573b9eb628da3e3c7c71c411ec63d88b8d11fa3602b9ac1a9072d5c9e8bf8e0b26265c863968a36974f3b7c5d392f8ae2b23f43b88368ae2306c4b4691569bf71b8c6fd570d8c0e0aac4ca570b8c6e37a2b83c5b529b956ee31b86af0d5a411c07880330b55322e17d8967091e3194b6c8c8b02aa56eab6cc48f0782135ab69c7bd1e915b4638b8b5aad9b1b6489056bb80c65f1ab5cd38d24ca34741f69201127d5ade8fa984913a55aa6417841f0372459c5ad56a590fa5a76236893ead371ef49a446c18f9e1b049bd4335866a48d2b4bc3af0f7e3f6c3a5969320220a3496d4d79878a1a646bc5695861e01a419e568d91f623fc5145685939207ba285ce570e921d1c0d8850aad072a543dc8a9aacff1ccc39a9868acef461c61054cd8d2a5332b05c5190ca957de0949170a9db058c7e5409181225f1a1d9c665210601f2169c3b305a5265e820899692ab22fc4aa405b80c2016a9b7c93926dd530e83195f6a78f1c54a614fa186623e82688c8991a2136960308da49e8b0d7c7a24ce7801a339a5bcc15f16f14dce65f975aa6971ee49e352e9ab225a1287cc68d21f130e64528c38996b1ed470b4c818e3a32020ebc2c103ad0c9e1938cb4a44b3b14ce247a58f4a61726f3c3211bcd3c5618e94ec9c131e947044ebf864a48926bdc31d26e503ee4528d7a81eb582c831400f81f6003a048c0f5001d01e603c800e80fb01f4007405f80be003a02cc059001d017602e800e80af015c00740418082003a005c00b0121043e005810e8217002c085411180160442004c009021d391e004810a8f3f002408840b7801202da059c91501661c3c3868c510f3d02ce48a80b31c8e1e7e3cf92e89c8f128462840b3a06a50a418e8915007600f4059854f300e4d2c78a8e47039e0822059c9151d7e02cc974d2e918113afe81a89151d7d40d618e891526e602b4a0b84a1093e58147cc95bf2d5e082481a800eace3153c34c8680a1e71a44879566f8386090412187db003959364868684ac9725c44ad50f98c6e43e2b1ccb7b192158aece08b1a950f2a1c538562980864f32b12cf990cfd379e0e481a6911b379c44655ff89be57fc26c4c1b98362aa2b0ecb1b2dbe24fab09c1dd254933169798cc4a40f24549035611a62601fc1ab551187926412963c40b1acd331601f88a71989020e09c8e510dc6020c14892c69863111c618892f02725cec14f8b550bde5444378464591f6246c3228746ac1f17bc26c84d7026a582614d802e98731cc451a8c38abd757acb1d5607a7aa17bc49756019206241c1c581a1263d57fe15f95a0abfb02249ea83c92aee53fc72855fb8e521f3c0479170abeb04a41fd55f3812a4f327fbc0870dca199279bc0892fa91eae86e8f37259220321cac3090e2a0e543d58ff6abc306541054edf92621bb476f514989121362053c0a72291577e2ac9422abab66b4cca99bf2ba9576eaf3848d0f3a4304aeac3812b7d57460b299aca32b02248ca504995ea412457e4e15920e38548a455cd97821e6a543ca7508d62a1a191c90706420c8aae4c4df09ae055c95755b78d06462406f55b5805639648f655b18ab23d3aad2c137053a0d4c2285597880e426c13852fdaa9e394442e92fc80b70c9424c838312b6186c78788b72a260b1c8b284090882016c085559385920832ac7c0ab0d01560ebb88ac4ab0365fc529557d8e1a22846ee533b95264cec57b481995e62bdc40c8af8aae307dc5f5556f9f3260a2191c31d064657f48894fa985e65c82054c03f015212347d4555b94c218dc52f4e7b8cfe1a1473d816329ce199aa81d50315c9555e01d803911790f8654483e11549550e4ad816512b154ee09792cb0806068c13840af815e003a59fcb3f15c94ce629b859296a34ce4496458396a2160c3b2412b863e10f491d840700ae04ac9634e1d9c3a257278ac00f007e555c2908f14a0bf244418e9417015a391482f5531807264baa95c7d73229549683294fd18cd548e24190a2aa4329a44108a64a8cb17bc9809464aa371a6459855158e4224040c68776a9eb1cc499b4d2f908e1cac8598d2f20a5444e8898796a9a71d943b5872d19de24d2a37c32129a53ed61e58fb4974b2e944984e33889e51ba221d353088638cc01f50a7810a429a0e3c559038d53ce006872f2f654d0e2928768814b02949a145838b060a5c17e4dd38e52374aa77c2fd11e553b604283bf06ad414e829893493134b1442392f917da2f7409d898880ff01fc00754eb90ba161a67cccf92965538e2b7967ea9c35e141ab54d59c4a0d52a69c31f0646546ca6e42ff89b2137c15f82fea9972ecc2f58d429a2b07f43e98e652b0e576ca22432d8eb219a2061c72b13de32447f7832d0a4e003a03bc0c3018a010c03b4785801a0024ac087850ec90e9e1d381b70f561c546c7874b251e0cf42ec850d11fe34525bec69100de0ec441794cb0ca631ec47f8b7ca99701bc1d8929b0e8a01941a08125231d53160ab8155071d530e3d288772d72) (ReplayFast.packedGroup 6 0x1064277891f237e176c8768ec1061648dc36a8ae5130226444c689a513a243d42b48e23067e62b61d897d08ad3106448f86d5237e176c1858569315962d688e874eb163106418583e5305e0abc88e58adab9e2402c52cae110562b6abc5c72b2f1549363ec9328a3e31f6417d876b1e1623e4297852d0c612f7e3ec82fb0782092a277c06109de2b9a5cbc90f088513be0308419123e47c457989171a7a1b2cc528419123e1b5432191bf0bb60c2c5ef833b051626444c689d1134615a448087132b9e06245cb85010a5a2b2c92697d131521a4c00984ef1f7d493680287f1249915a63539015030a60ba277c4ef0ad162961c8839907560ec45498abb148e123c84851f180c247c4573524d9f7e0fa28f8d8a50e7a106418591bf123e4574cac85db0daa22544c691f1249a2aea8f8c41906160eac8f88d22a49b49345498399255a47c696d91f0b14b46fcc4fc82b15f1573e14595cf0e81627629797dcaba366fcae85895806203cac47d1390a6544663e993288e831d0488c45698f9215a2274c4e709d1495e18e941724ae428ac45c51f2776199ac43c1cb063a0d64c42cf55146d620e48f81cf081661eac36c69114a5619e94b803eb0bb51b4cd04b8f820a2e3ac29c7d31971613e34e867eb09724545f15845a26e2ff2c1ed60127794636488918cb0771a642ca859d0aa632e2c19ce1917de058c05b5831863a5b02bfec6952c4643243338f41003628dc017854b2ff960b69fc97c6aa9b56749fc532392221e5a76fc5430bfa180c35648738e364bfa15cc2d724921184439825105710c16182954d1dbd2e6648383071731409e38b8991131a27444bd84e526461fec4398254860b0c14496411d92265f7c8138388818b047409080c4b05301f43335825801a1ce4bfb581b8dc624d284cc8272131457e14e915e9edb24541e091bd071259d4ae98f6d0d1138ce7198ba48aeb15d406f4091a91e0242c04c72b20d2211cbd38763258614ac290803d256a5fdac02c31d33365642bfec5e70b2955463328661010e2d54aa857fb8a0242ca89ec089227922eec0688baaff30a4c40857f7901e204c30a85c0afdf57bc200533ba6762bd2968d2d12b8d5f9651b8356afc3241c39a8733146e3fe2becc7330e6a28da502ca050e955f5e728930105365722a26d44d161d5f565868b1710da2c4ab6fd6df16195ece69f8b4b1e31582619280ad21464c7cb00826d2bde59c45dc86131029462e5498afd20de2d2a895c893101d40ae03f97c697272e4c84d918a972704145c94f8d8faa33ea713c46d20552cce9db8b21932a48048954a758e522afc54597b314ea2c841848b330f461ecc3d68ab7158614b43338f4100c62184bda876a96672a2cbd98a7506122c843948abf0e5e1cb448187131c4e19843338f4100c601f4c34965d166607740f28a5b2f6a1f6c7c6876b0bde5822713ca8b2f662c8453a8729157e1cbc396852d0eb21d44b2e809527f20f4400e98df1c4e296abd9c907184e5c8433386650eb25ecc1ad4b3396665e4a89ecc0303a244f433383570a4e5642601c35918060d72be8c07500025feabe4c7d518b95ee65bd95ecaf6736b45624c03920e300cac84c27984e15f6728844d0af9309e6138c170116113c33487610a4e593a613d7b92f665c846134c9f8182327c6f657218e5e5c82bdcc6692f6714bc8f6457d8dda394460b81d10afa0d6cbd1c9072b22414e29387688afb39440e886ed182e197c2be432da5fa0c7c1968e510dc624940e8905306b615f63b4857d2e410cb618f93f7182e216c045907f2dfe0cb44845435805a216ca1a51a19222330434c80ab234243fabd0cc430d115e7e39a8908af3b0c1c648579b921a37744ad849b1f315e5e5bd8d5e90ab1d9c3b5872f0e5a218442a8435001e565a8dac1f723695e4e9dd941330d55e3e398980eaf1b1b544c6487990f26022bc4c10b16f55dfe16697e4aee30c44684523f8d9e48faa90c7332e85519e3678334a8c724347cc88cf195a00fa8cac3cb232950de2a59436856b1ddc15a8772a4f711bccbe516ba8ce19fa6c8c3bf25bd35f634c80191b2235f40ba900b1f2a00fa84cc8291b962f948ac8d4e9daf1b5476b505f8c6e144c93d4f6d8c2e184435f4d5d9aba244cba183810e661e822bdc1fd2a5a03d43e88e652b0e058401f8bc1057e659418d857b11e51eee72987ba9bd723c478588bc9ba30c4c6e84d2783823faa053c9112cfa19fc05580a721812bb62f3863094fb15642ad891122d512fe6938afb2a4229f41d18f6d1af65c146f58d2715f654841d18f6d213229f418e89131c8a2f041c888172ba65e34bb8977f097e4b7cbc4868d20be2bb4a3196b58c6e129c32744bf97a612fcb5a578d95f6349c53e83912a420e8c7b6831d2132130496f9789098a131c6f589132ba65c147228bc1102e505c056905f2bce080c57686372cfa3304adf868b003e183406e88f300c65bf4329877f0a023d726f5ca7d15f654841d18f6d063a426469383912e0a205c6bd941724ae06546f594171af6495c0ca977d015a0c74bc684bf06a95e3678597332ce21f8a53ecafb2a420ebc53e578995be208456d577f95a220845665001863a4002bbed5d31af54266c81952121320ed455e5099aa42208484c4a7db2ba29f2693cd272a420ee4526882114915dde17c802eaee3)) (q (ReplayFast.packedGroup 6 0x556cc5a8a67316e2f9c53458b78e5a21242da97a6b16b1cb43e6854d1216444ac58c09314c558461ff803eaa435644b084937926e5f726adc7290f9a53325a6c5530faa0f046db8b4d1ab65482c56c3c1179162564898e451782568ac29c7d50aa61a64053582f92b63774b7d8f9899933324083c1071f310c9e48a83c5064d60260e783c705f61f64989824b04865f44b31987b197a5c0400e80d519055f461e387d9039e0bec125931317a611144298bcd0ed61cb4b1e852b2dfa0072bc6c8531dd15db63968c08ae931a5485556d7922a32425eec1cf17ba1daab60d08b039a3942b56c72f0e5a60a2a11c7cd0e52154c62a85930c1e508ab2fc313322d27c627289f113be146441085aa97130c740fe95c7077a570ca22967f06ad03de24e8401080603dc7458ec50e6e59445aa8b891019594613682651d8a03dc2da802eac5b00e401d97ef28e9533e39594cea6531f7499455498ece13cc5e554ed902e03eaa75cf992c5951964158af29f4f1b5c7d34101922204043445441886e3c428d0c55323412e7e3d68b9ea87b1a542968f40a85f15f4334852f0a4e4604b2753fbae4219a299bc2fb266d32f63ed81cf06aa241c65e9590a66f0f34a20532b886e241463a926da8ca24ba933c7db2a0947c6007802ea37f185cae9512b877a1f6cb935097839e3332840d3fb20c51b0607a86c09edb1f6c8bf4d4196a6418a66bc3252a91333618e84472d8131ee487831d285d1a3e037868f19ad2f7e322890096a7147c3304323920a0c8a594c6cb15e3656448d497d8e6220fc895436fa0d20dbca7588470ec65e9cc0485df2ef639448f6436fa4ce0dba4a8c31d266d1fc65fe8f108e9f0c74a7a47458a3e199a3a0c7310ab21e8433f94ed0d09161e88182e08ad319a42808b5288331cac2c343e9863a4caa109d5910f2505261e38c8481e703cc36a86d3132103ce48f891b084e20d44c840758b7e2dea028c4ef15fa014c10880752576014203ac41901e6247c365830b0422014408c821307ca0e441d88b29075611745209091157101468df8419123e176c03a828b06162604ae789b300a103ce3a084190616247c36580f32576046410983e507221174578909115b103ce8df8419123e176c03a828b061626044d980530422573c028c9010ad20144000818507c60fa423c80f280a301d48df828b0832247c2ed899113a226344df898113660c2c0de8d41315201440798031029262d23a0c0750e8210641858745149e43d48df891f0ad20ec48ea8ed3051633323a2c05304221d142b48ae68e8b014c17d8419123e1b2c8df881700ea06a4c2987450ed614044be8ad90e9e47c484585270a5e1d94818801d0e5e09141258bdf2ca2132410798a305865db23a2c69f083246fc03a895115e61d143f8897d98f6291a3f8c7f1148925468df99590fd21a7c20c891f0bb601d4145830b0c862544c09833b042626044c889a513a21fc4be84951a37e205c20c891f0d9665644a8805330a60bec03a81a90782418c12181f52e863db23f8d1bf0832247c2ed807505160c2c1d890968e9f20fcb6b456980ea46fc1458419123e176c2b4978c867f61cc34440758616106419f8e230e8246fc48f85db02461d3c39e897d00ea260496e89b3134a0ec448087f107c60fa40a4804524da03ca03ac30b0832247c8df90a900ea65c441488171c460ebc5318af1148e190c22e86cb122e34f457b895120c65462578c399152501d61858419067e46fc14083e9008a03a4854814912fa1d3c48f8123102e2bc40318e23122e0ebc1cc83b11202298c03a8713134226b4079869f152634f43ec87650ec6070c29390632f8e2fa4523497d8616106419f891f024646fc7118647009225f414090a907d2052435380f31362268c840497d8092191c09185db13022694840474f8616106419f891f0246388c3a78647009225f4840c3b100e925f620c891f237e176c277830b134226944d6898122ba0a048548b0707d211e435380f28e9f106471183b1061624048df99590fd2106419f891f0246176c5788e230e8213bc198874f160e4b741d796ad050242a453193db07d22bfc02287210e3e25f44bf89b3134a2744840926da46e01d23a7c419123e048c8df85db061645748ab8981132226cc4d289d12fa262a4367874e95e32be43a0c419061646fc48f8ec121da176cb2f864315e21b543a08e23067e26044c889a513a262b23a0caf1083213bc76090ed123e46fc2ed86d513222744c5886a713820c2c1988901287a1d02578d65f0c86106448f91bf0bb643b457883af31b12bc657891bf1056106448f90ed1d8249b2b6bc72b3201597ec5b84ef237e20ac87684191d82247c578965f15ca43d4936d26d023260bcc5881852446273a936d1bf1056106448f85db21da3b0418589811322573c4d989c113a224040de98b100a249b2b2fcaf1237e20ac20c891f0bb643b4760830b25761bcc4c889ad13962704c58874f06760ebc0de800124db0614c5f474fa576106448f91bf0616191c034890101e605243a74af1883213bc48b88bf123e1b2c8df85db102e43b4760830b06620f64711833f07220ebc1d8812314c626044c8898d136626944e897d10c8e01a4480874f08ba4204b2f8af12e9225448318e6524da2c3a840c47708f20644840474f8e9e5b5cc4a8190b16f) (ReplayFast.packedGroup 6 0x1352307cafd12d630ca266c699099a285c5e98baf0c1e32e47f0895521fd183e34c85e9099a285c5e98baf1e5e2a4c7a183c90c1e3af4470803f171e0c1c4828e7d0d0a255404a82f31b8e13525c7c3c9099a285c5e986990bd22ebc797860f1d7a238401f98b72c8a2e3c37c895505e6135422e80612e592e3e7978bd307920d5cc44971f29b5238634c96450e0639f4c2e98888c1f1a642f48061099a285c5e98baf1e5e59145498f4301260f2405c800d03020c849898cb70a6e164c5c78d3f0e72183c4704f2f81561c1c340460f8c5a183c79748e18c6600fca9f82f311c2137a69fd5392642166c57e4b8f971e62dcb3a803f0c5a51725d7c0610d322a4c7a18093079202e429d85530a9632e4ac88ebd26261c145c78bae942f13342f480610d322a4c7a18093079202e40168a1712d6255417f84311a7e14ec2a9854b0e0a3af465c93129d7b5bf46d8d3f901c134fe01586812f5e51a4ab14a17805a1a641e48fe10c5e285c218831f171e62dc5d796750b2617acb4f4a1781263f8469f86992216154c50b967d0e6a4fe269fc62f1fc2018434c8a931e86024c1e480b91a7e03846d885930a76152caa687049b6300aca3485df0bd61b1a69fc62f1fc2018434c80b91a7e1c1429d85930bbe17acc284d3f805a00ac430952b0a5663243b54705aa7234fc382831119bf2d2c6e484750b3647e43038b7f80023eaa382caad15564f6452c459b86222d2c6e484751fa646e48fc86071f5600dc027804b13a2240473083eb04fe41ea266c5e900c22a4c04983c902ee05d43828fe119be166c29d85530a96153cac8803f05e6133406a96fd262654e469f8b7f0c5e60ec2f6953f11e64adc9904b7f97a600bc0e28354899b152cac883c9296a05d42a7803f05e6152cac88fe119be05dc34c8093079218bc5bf84cd0df21a0c067983b0bbe17ac6d844cd86ae018420584cd11f23af440b886b127a5e1a5bfc54f007e0bcc2a5959112063df433b952b19d213349c797570d85166e7f08cdf02ea1a641e48b7f05e63dac317859b0b26033c06a85ed0d0a23e42668f7c9ed705dc34c964507922f4c37b802f1ed60d747be81c50d0a033ca3493f91f0a16627b5c69901aa031c2cc86851206642c22a98509e331a6473e8681018e0d5a66fc175175e337c5bfd675007e18b45bf4cdf863e10c41e4848521364c9412e826b04ce64241ab97310c5e03546b79646975f0c7c218854b0a9e00fc242909b264a099cb9847058bd259144aa945d0e0a2dfe34c90ff0d0232e4067859a8e0b0f242f4806115261c144aa86991cfa05dc2a9854b19725a8cace835727f22f4c341852b12062dd4ba3876292ab59d437c80610bd225ac54983c912aa10c418f97fe92ab01845d78afc8e0b01844b58afd2c8a1a641e480d5018e330465c87050df259d459a853b0a965644b7e93131b923c6421897fe8e0b330465c86990d0251742a5983b2dfa4c4ca2c45e98d322a4c04983c9088e17a40308cdf16fe05dc0ba870501aa031c6608cb9254a39f4b38868106aa00fc29d8c311ed6578426384d3254654e49928954a54b1a6459a854b0cee3d34b7e470599be111c1ae8f7d198e3dac7a695911cfa4a8c8868b650e092dfe66f869901260f245bf8cc71cfa1c1495286e929f92dfe66f84470d32024c1e48085254a39f41aa8f6b16fe24d4a7e86bf053e5fc25bfc44707921a6473e8355012602147b592a319be4af40308b7f124a0a5c0e284d52dfa11742a58b6521fe1a0465c80c90b321404a4e96f8a54b337c22383c90e0a59d4a7e8b55316e2dfc35b82eb1f6213522f4c4472c8a024cc5f80932c8a54945498f430c6a17a4223869901260f24663835501aa031ca11803d0a9e59c49b48f950c1a186c2ca875f0fc24bdc95254238bd20f2466380c7088e0d540ba817701265914a92869915261c4401f8681174a14ec2a9854b098e134caf096fd0392065ca9c932712ab0b3c43597b28bd3508c1e48093257a5914a9284470d322494a7e85e9120e241418f95911cfa152c34280ab0e223d74bd885ed0a42135414d88628bd3024c1e492bd124a53f440b96452a4a111c6638355010a0a7c60b988931924ea42f685e912aa63542a997e9254963560d49539319738b4b64c74915e5508e04996452a4a111c5498f43079224d431a8cc706aa0214378802d0bce17ac2f0895528466324c838a6315ea2bdc83796c8b193066cb7e872d03a9508e223869901260f2497b94230aa624449d492a30f42204cbf4d1d7335613524aac699007a153c9b485930b2a0324b38861b12aa07543f0819b254925560e487531eba5bf231ac699120e0c1c482831f0642564473e854b0df21a1404a80ab06d21c440ee8f75324a18d44aa97e8a57b111c17f98b52579549622383c92a4945264b38061079210c418f8c0b0912452477781750216391cc61d6fd06ad4e9e15d93a6a29310c48a454fd888e4f9485e94fcb17f25a483294fd174962f600694dca13f0f8c1f58117213d62de242932505761352a92c965174a24bc0bb9525316962c60e296fc9ed7305c7b54f439e8662c2619cc3309b11d16ac8869b0e8962d626f829b05fd1d160448744996f1cd44888553196e1e72aadc5532225408e396952b14d6148452b955b14de2d2c811887514d2299c4248b8aaab7295c18883d900c2))) (q (q (ReplayFast.packedGroup 6 0x41ee04a836ca04719ccbe34cdd8a5e337211ac52d0bde179c11a908a86f3418c1bc97c69feb244c3cc4ff18fb23f861de97269c4b3894b614fab83ea63b27d2c769218e1daa137c08b2e4209bc0174f9dab4a1da27caccaf178251f401f4f858fae422a5f8cbf1125e1bac5fe4f6b8a5a1cac6358d429e87058c67f46638d36198a797c73910253c66bf5890f1f8a25841c783bd0f1a082275ccdc91529173629387612b222f5a153c7ad054e21d49b5893c854f35943d682a717ee054459c88751ece663448e891b024a09fc2e6898a854f21d446382a71a9538ce43a9103118d371e396872f2df9370e43588eb1b53244c6e14c87807a0f04ae98c8699270c94649803e9a7f073c1de978d262d3376429876a836706cc21492ac998b07040a44cb7824a4252649c49731f9312ea0f9639244930ce13696a69803523cbe34bdb9052209c68e4baf8392453a5c7cc4b18012e364b2848926552cfe131802e966b241499a9755011252aca8e4aa786a60d3c1254a17971a25ca474ceb915b90a0e3758e5117fa3fd210dc21b043a0a0cbdb48e1841e56b2434c51317b61d1c145981c8ea70b44aac84d68e0b10c46984635b3de3fc4532460f887a45ec5d245e9a18a2c3a2ccc7dd0b251606c2a8b0f1632387c583453780c2111c4b28e328a3b1f543988cc489bf1ccc39a948e899b4c6cc3444ad878e32f2181c91b10d220ac7ce40d596962a9a008d6450bd2133406a801085d71ed458540d5881634f4bd240cf8c6e3e92008c3c90022033c2a582ea819f0f240088e9b06ba033c34c868501920354175d59106a9035628e85950bba324a008c0cf005a17a4b22869915263d0c04983c9002207548d0852b05d6152c39684ff2a5617742ca80d51efa0d5c3428dc1060e0254554836915ea079481140d581aa0324aff8685121a25aa175d591318500460d480cf0bd23d0c04983c9064207240cb819503360bac2568ef1002219dc4844011aa721be434c801109be14dc3f088e90c5e0c0a29bc5990b260354317860e89bf14042f685df102638b4b59874b26ca24f2008c90d1f3212446d48010895b0c841e4835680231a64a9c87e1142e2cd426a801105a22bd410f8a6b14da375c53243ff82ea02ac07042eb86420f241ab819b032e07241908d5f0642060400680cf00561334b228a931e86024c1e480b91e9a0bac4888e47080e0ffc382853b1e3111564b3957d2c210ffe34c80b91a7e1c1429d86810192511c3f088e110865f02175c699017202ac69886810a76154c38240cf899a1a641e484df05d60ffc22a84ad02ea1c447ca80cf01aa3df434244ad88aa0ffc26684df05d61a641e4853701c21a1404289051d3600bc14b8291038a135475e8165021612b4388453788aa0ffc26684df05d617a4b2286ef0d32024c1e480ab0e223e54306861b0192164c1ae8537005e160409e93130a4261ca29bc3c906ba13345498f43012600a414b94ff05225d7c26a88f30c6a12b620397b088ab0ffc2f484cd09be0bacb22869901260f2473e8f1921fe1a04055835706aa622404280c903520a4414f81d1052e5d7c2cc953909aa101c2808455095a3ec471696b30e9662621ffc4cd09be0bac2f4869915263d0c04983c90a76154c2a5854f07fe14dc0bb802f0ea61a0c7be98b11d351d4e06393f9038a0d7229bc3c901723af498987050a6e02ac01f848509b21354179896a8a6f038434180852dce3a6a1ffc3c90e2219e40ba816501c2136426a80852eee25aa175c6992c8a0f2448683ff0e1a3e6438784910ea605dc01782eb09ae259c3198a170a9619e4ac894fb021a2cfc06a96fd0b3a4c4c29b4b3fab220d740e297c6942f1a6434280cf16691d4e7cc84910e1a1a64b2280930792136426a896705d618cc017808501c20d7433c85930b024c4c2908ebc8b034f3c0ea43ff921a1a64b2280930792378c65682770d06153c9fc803f26260ffc24885370c66167406784d505d6475c4b044df899a1a645498f4301260f2426f817702ea00bc2c087531bc62cfc2a796108ea724340bb802f01260f243868f9905d6124426b8967129618cc50b85530a9615cc3f095910ea5285e17583c902ee1a6450b868505220a7c0e881c5012a033cbaf82cf27f216545a781dd0a022cdc1b483112e6d16060ba84cd0bd21a6404983c90b022bf44b58b3f0df21c444a0854f08ba285c14b84d6967f1a6473e8f190aa615cc3f087538ea633722c0c175099a2a4c7a18093079202e43e887d705f2160426b8b3f0e2200fc78c84850a761c1259fc6990a9e3c6450b829f2e65160617c87d70fa23d0cb2287a3099a05d434c8a9301260f2405c88dd098e234c2c08f190df21c443098a17052220447168b3f264a4c8259fc3111b922cfc4804a1786ba3a6c063868492ab5d7c342458191a61f5c3e8853b0a9e1c1401f931104ba082c16744df8bd21a641e489550a96153c2c08ebd01ca039c0558085007e00bc17581c509aa137cb78849111ba25aa4aac7a3099a17a4b22869915263d0c04983c912aa39f46f190ff0d0219fc04a835706aa6224481808505220a7c0e882972ebe1f8426a84df080e11744698367101e0c4499049558dde0f2437c88e9121a3e64387849109b21354470894b05d656340178085027a5c743f095112d5e044475e48e98c1e5d9c470c4d911d2) (ReplayFast.packedGroup 6 0x200265cc19504112e4e030849b04d64b2c40885e10de92d8688b84d8929300342ab890b2c75251e39693de91771cb427a876286430c849bc458190a65ef2269c9cd16711346096975e898f25d44dd422780d22d820e1c97f2d0904ae561839f153503866078fb7293203842238075025624944238b55109a213c0459729038658c4a7e41c381161f7c40b801d038619a499e853309e613d4006910d078e1e4c7be822709a60924459820e844f04f460e914b1ee6479c34441c381162f541ae8669120a5644268850109e604f42c0914b1d6d04ae0708075088e526460789351ca204ac1488ccd06e22bf20bcc3c920e104ae0708447126a3944a4c8c0f0256241cac8880f10265af427a8615007e5becc6e82c106960d0c33384d50d2e4aba095c0e1088e24d43758e510dda526403a981b2cee303cb588793025605e45ea97290352070cbfb8713044e407c151cad7161e294c5378a9f03ca37b2113d8e9161e29bca1c8a9e838703846079499088e24d4b3b86ed1ca25ac409581792e521bac3c9857d00ea1cdc407886b31d22c3c5838a6f274a2a7a0bcca370e6e203c40996bd0c2a05e401f98dd05820d4426a412b888e24d4b3b94991f6e303c2618cc7146e1cdc40788132df63bd203ac44729323edc607831f00ea070cb4c8e5104ca55fc09584c30106331a0e1c31f1f6e211c5aa884d1f12022c3c984c324764a8c99340e181c210dc03a89491f6e526460781c30dda3944375892504ca407c49f845d18fe55fc7e396bd2f11070e60780e1086e01d4a4c9699217a205c57382a315f101d637193e501fe45f403a8b9281c329ec6078af9181e526445d8aa921a2089c39588470386394437584c712a635c429386f901c2396a113cfb729322524607822711762b9c55490d1003a1f7c15188171c6624d472884c705ea0f0412481dd203e2bccb338af491772524113801d1176303c25786e3128e42f49f289350226205c5548a7b19722be26c7c3b1148d32e688290f5203e2b2c5798af5118a231c3d2862313ad251e7db89291f5a2ff4264844b081652646078cb90b6e537c6fd8e331b4a51a486894732c02251a151cc0f1f6e252445d8a7b0fbe089c00e8a47076234cc7198d8f022601ac8588b5527ca394417a8aa904ca0a8c0d4833d060e0c242008483152538ce22484cb09924e826c7d56515ea21d47198d85118a1bf45798acb0c4626543d28d1c9a672bd45798d8f14c5089e60780c683873edc607872b108e37ec85e87e50816112c26084c917fa14bc85981a92f4e070c11385b50cd2018c03e9125070a1e041a04949a9322bf245dcc0f0f4637ec2bb44c7a9322bf46078371a03e63a2070d4c90aba186440640c79f6e526434b92f701c24ae47fb8e510dd61b8c4948371018e631a1b8c2652d7e465cbfb94c90b76468c33f90ff120a22ea070cfb70d2e4bdca4c8d332d3210dc72886eb0dc659dc132837116f601f49fc8401098e130c07043718d2e147c2a587371ce248ac1b891a312921652699c6971a662aa27fbcfb725ee526449a86652d32102c26084c900c6031c84890d12e95031e1e692b91f6e031c49a86610cca132c5fe85230a5e177c03e88132f4e06740d18243121224443ef40c7879a4ae47fb94991f6e1bb472886eb2cee24a417a93690cbe01f473896c1007e1c44b7d987d211a53240638680ad8302ac6fc848d02ca676c340891129b539c62aa8e70a6d30bd41e6922b07fe04349b4852709e613d459888132f4e676c48887df1a8e090a9b4d3f92fee5f1c12f8905007e3dd434152b98e561cdc39c807d26d260a2699c3d91fee5b041e680191a662d54b73967725721cdc03e93f901c55b9ec2293e4a5731bacb3b8371257248ac071851f27f14ae603e854b25715b06a4c90d09a67021c6994ff78dc63fdccec93e50b6e2ff2b59ce191222154c38390c0ad4f111c0478934abb30f0407a81fd2bb137eea4c872b108e41a43b1852f0a4e2ff46fd97f7217a0a4472855458dda60a477dc6eb1ca21b8caa995451df55a7e29696ad1bc959de3758e510dc6098cc1256759a6e2be2b17c7dd0c5e1672699c3cd1a6558461078d471132203aaffc05115515786a948af4aac70774c5351958e2a35ca853c0190796429c8ca4297848e0a5c124554d90f62ce2a9fceb113ad536e27c94daaa4b077443589fea7b31cbc39493d8a8f728cca3d4fe79fce2ce2a8ec2bf315554464ba8bdaa9b71554c8354b5907e1f64406860911dd52ce30f8b7aa3b70c7c8ed4b8d80c22e347e3840116f25e22a35c139089e0d5a6d3c999138e07b249bc7291b4e24da8a3d46b0a5e1e4a7c7cf8f1c322fbc3e8889d228d24de4288969225e1f2c5fe8936a957185ca745487804e27daa3ed0632e864c7aa2ed7f929ad468e8d18710a8b31f6c847943d182e5b02a23c69509f650dc11f8f50a847022472889292641233e38688cea7b31cb45f49600a79f00f445094eea7071cacb3b5369a67e1bac332536586425e7a995c1c12f55364618e8d90a6430f2cb17477d92221df49905325946e1992988c73126214c86b1a8908a623229c40a52f7924a61845aa42a3926a0a8c72852b7a90e5f1a952cfbf07c9406eb78901aa3af149c5bd517b8e664e0a885cc671266394417c95c8a18f15647e850c581120f2c0e78c029e7f52ccbee8f3f0c61)) (q (ReplayFast.packedGroup 6 0x168c5af55458e665d0c1c74b539ca22d4a7c8cf910cc954bec068813101e51d430a97eea3770eac8dd54d596f65512a17c1b7234a37cc19c81211cd94f4618e838b27a24c7a9f8c669285e14bc3b091eca0f320fc395880f1bca2034a459648a08b1ce49f84e898bb24042630c7a70e2a0eaca97922f03720c3c49d874b12ee138c6304b6d84221ed41eb9044814310845b6951701410de648983251bfa53d439a8733244a5d0cadf838e81b702b4192891120161a242ac95f121460e3c50980db06f23b14b8d4043808e010a259c31d23023c54744427b88ca4b9425989af131609ec83c4b7f877e0c748c08f1529a9166e61e831116fe166a3acd7210eb262ca855c69b21554fee2be852f27f535c639787291206371c5f483bf1ae14d0e4839591068e4d0ac8bcd7b294602b43869670b22b0e3c4a398728f8b1f1410f51ad91f646b2307c9630c1d644e18f890f077e126478a8c5b2ebe0e22c84c0892e551c2639a87089c63242c6e78e31316d414e396905291870eac4ba897f137634744e481bd0842230a97dc96325f52ece1828925176531fe49a8bb398fe09947284b8392b62ecc5c1590392c624aac57c30f12f54bb60db9054845b156448887a12b6208b4c57529fa5da3e6226cc4d909aa25a49d35299a53e427a706ce0d1c25315e4b292ed1216315c70e4f1392221cc40fe8f132ba64dec94c9063016a3f2c8094ca792221cc422e86bd194e3c4ac80c7750ef21c7c2a14b8d981e10dca4c8965091231d44978e510dd61bb414a8b8c943f263c50f428392ca0a0cb0dc9652c3563ee1598c9ab1f32034977d48b11e54bae13b93f898a711ec62948a388620c7c1ad8357078e075219fc7390e6e202c3098611067e52ea22ac90d12ce11547cc88a325d511564b3890d25de11525c7c969088e2e3ac79c6bd080963b618f895eb1d31b2c3308d3cb1cb0c741dd89151af6301426a80b5271163662ad95cc9e23111c78858d587760c741c34443922a259422152cb873e02649f14bfbaf36253c7cc826b17264b2c5fd58c3a2ca248c1358f989df71bb477d58bf825a391ac5bc963182562c6058803eb1332dec4af586192223222c2ec62110ee2312c2cc16b013202fac28d6350cfd61164808999063225eac1dc415304b2404b79c30f231e5bcc329581b816a1a22bfcd3150a5e1da41a98668afef1ca4a9e57e98e5637f266ac69319a95f1619294f4a82b0514155920ea4ab4954b334b5396a65052be0d8692f824c7a9b4c7db26d15f0603e8a3707ad5ef65a99324af67492c6d3437788be0ddabd7c3bf18565546bc2923a9f23554403e43778622104c71f8f9107c607741bb44d1864a5fbc2688408af4b515cbfb56519fa647bc04b8b3ca98f0c248dc4e178f6a596c38e88891c2e2f946e58151193547c613582652ca200fc2d894c723e15e7e8fc920eaf1b0bec1e384d6af135e14af14cbd878e32f2bc3c1dd24655dde1dd831d2ba613549c48155007240041c2891319715d9e48a898298333064992574b86a61992ba3d105132a1bcab99d257122a02b4bbe8d7b2bce3d74344572d8d9658cab93ce7924f15c7638a88892d6d5be604990a78d36429ca5256f18566369a6c5c7db039e51cc8bf8d8aadcf02644ca56db88d22ce2b60d39b06260d92b4fd39b03dd5a1609091e0ac031f6ccee527189a21002906c90f24e24834a5155f78a1a1d0cb2f890095d72c3c0308aea95d32ba40308b06ab27194c7bd807281bb0f3403c80dcaa1b0cacb6d515f968a457c20354dfb37209c2a43c381288903561e380d49a9b1cbc6a65483912623caa0ac6610cca14a4c2c53858e5257dc862957a849f240418c824ea6ff357c4868961101e0fe4407880d26fe068c9cf852700ba1a22911d5911119475e8eb8b98856b1c5462f82b51b4d27fe48589fea407420c332866100fa021c297872f240538e634d969e9c631f2cae84ba5ae664832495c90d2afa38e4718460faad20184962843d063e35545d2892b0c1e5e0c1e592a293bb154c795432f93ba0cba530ca6100c229ba28cc0030a31459e0f5846706c905062348141096d230e3d692ad0672459c186980b03da1dd225dc8c310f2050e25a8143097545c69c28775131a060c9115101a202030286ac9a9013940ee0f2938695230ee481d40d59d02073c86a917122fe54343b388170bda5644bf185210a4e4c6c27a84f32f0a007498e97c504961b1cb538f4f05f6643c43588a515220354a81893f15c92a4654e8ab316962c6a06ad415268a035454854739b8e58f29d2c8ad1f3145061849140a74300dc4ed4f0d879a3c329bcc8fb2d9e193c32884e90a1e089c392872116114dd6a1581df0b35238e26a88e309b148be3d39359245e2f629b4c1cd211529d653a94cca57309ec68e4b2d965a58e28f3c4231a1e24748d186d517b5468e9db913513293fe62358a8e95032a040378a4c91eb1cd439996fd1ff1010e0218366841b203ca4188f48017002c9fc420b84160834ac982cb1cd51466a438518a2fb4dd43275117808a0454078507199225baa65eccbd1bc214ac5e94ff7826205fa127c9010fea1fdc18b85a70b46093c5af4fad92f6273a325d09d0c960e9a77ad3b7056e2ce2619c1f518653ade98d8d509c6738cc0b74e5ba33a1d2a719c98f1371369628b874a9ae3382c98f48018586) (q (ReplayFast.packedGroup 6 0xfe48228b9512462eb43448ea3120e1cdcc39986927f205f4ba68a7b12ae4094408861d07de0994315802f242204f2812cea3120e2e9450984af112a182440588f3330e4f3a751cba5142612bc44a880d336e3a8a1fcc90d112a3e644b08a13095e0fe4486889512c208ac344837506fa357c39c991c9d4718249e74237912a3e646ee822b174a114450981d711ce08dc39c945f101d0fe671784a2846f1f8c4868f9912c21174257806121b2378c71780950d321a540be803f1a7a1bbc30e85bb2e8661ccc3484a3046e2c34536903b153908de2dd85b11a1e247c53d840b067e0fe2115cba5112a01844858237208a4a5c5ca8f9920b608ac49193d325512a16b7e8ea2846f2e9407d88950e62203c4858061046e419c161819d005a532481287d3150a081a277caa909de29ea542cf9924c2258211bcba501f61cc42288a1303ae4aa491484f9150a40245798aa914c608dc53d4a8595662c145368c63150a4026ac88d5e9fcb24342a7854b29466342796c697010e3e6a5d2cba5102e11445098eaf15f53c1e33286690d2a4b22757d37115512e964218ee3102e284c22881d7112a01844868b9512562374679822b1749355634597d30a9e09dc99c422b8e6208aa679c45115f52e96257891b324634f4579808b15ea1c543d38fe50e9108ae115940297073e644a78eae88a32254c81896310824e746aa845108922e0c5fe445192c64e74783884132062254030813b08a20a641498ba529ee1cdc67995269e0f21044b19903112a4ac449792f923022e0e5c185e129ad3be6a0596329427115455d466f961a2a748048b0489a321cc35989010e323efa264c9cb12ea447493b43f9827a5e92163c90d172a4114135803f1f3213220ebc8950e56243416381d712c213441fc8d5e89a3243444a81d712c2625c41f872b101a0b1c95a87650ed240843eb937f2ef5075e41f88950e562434c178455101a0b1c0308f990e1a09ac0eb82c3258627fc26887d7185d1346a4588f30fb213441988f2c89a329ec9df8a2e899316ec30883f7a7f21a22163c83f2f1502c60588499064a243c03083f700720b1c1c781ff0586081420084091aa204b408542c787ee00f4058849900c21344163826712465d0c6fe866f09ee63a45788afa87ef0c94030849907ee1324487966d034a2422264d8fd2ebe49c21fbc3f71f32243ca56832509320e241de838f03fa02c449184c90eff6564c9144c9960a495458643f7864a1264487838f016201841fb885f09920674c5f840902be248c46883828993243c05883f710be0c9424c838f0412226c7cc892287ef243c1928499071e02c448481a131fa08243bf87330f1a489402b8923007e18341fb97052c965f3c0f0912887ef3bb4cc288f281631264192890f327a0e3c0588e9f22ca0b0c1fb95ed04110fdec9e83250932243c1c780b11d3e45941618edb04e200b4014828f07ee132462d43f7864a1264487838f32924d5c77b872d189600fc45089230c1a23ca058c3250932243cc9e838f0162067416183f731f902c6509832509321024487993d071e02c451d84c983fa52b45bc964b1df200fa058ca13327a0c9424c8409121e0e3c03080b1317e132401e914d041102c6192890f16f202c45ca44c9921e0c9424c83892a2613244b84a13864a1264204812d121e64f41c7806110c2651478399491f3200345098195317e49743b5803b0d121a0c2b8855c9e0f24ac22a8afb327a65140968861121e102c192849907120e3c030803d007207fc16582bd040a042c2e3995132a61f5c4738f070aba569c98a8dab0be1569e03083d7042e569aca9c8f30ed61794ca586310ade60d2ca8c34d28f5652e2f28f8b0c6165264878209113606ac49186172b8a00faca2c12d10c2243c192849907120e3c51d81fd26ae088cca2876ab28f0184ad35945921e3e6434189230d1215c44508c78b27b64f4ba1872d1bf95d7ec7e827100525d7ab36d66d317d650e62d9785064164fe0308ae715c634f489358bf880262fc204593d8e5e0c946af525590d6243c92a5937901e47c4406407980f25f1ab1dd05b2c7564ce1db8a52811b09ac24a808cb2631a44327865100da463a0cdc66706ae0d6c27b819b03964fe4ba183d4b10b10e412e94baa817588c2f59909281658c498a9500abdf2b1c825893ea86307f448980f50e52142a94fc7b32861477e6fe8915064a4a7cbe397311d8a00fc24a838f040a1c448ef8682a53f0c940d095ef071d0cb621e832c88e7018c0438c17126a197cb568472a2d3102c0d4983096c315f449844dd96c2137262bd29f18ad44fe8b488b5227e42c40d88b5e9a33256468c8f98a4e749cc5694f4380c22b9a5f1d5911cfa152c7a18be286970d2cc424a1d943a2dc28e9d0ff1e8659f247ac90711e938ce8e984b9187a4edc7194f1ba69206bc80a4197832e3c6a06bc0d72711134e26982549d1b4fe4b2e44bd94b612f4560422b8e6209ac94b822b3365200e483880296cb0c144948e8d1ca125561328401080a241c5bd96bf16ca13e44aa53098bde4c22c97c5ef0bc22042c94c5c125861784334550d8e725432c92c3251eaa27bcba14a27a62a289a1f8c3f12f8d648e48e8a7b08462aeac90c03b0072324a401c7371006003c203591d8e6e51f277ad1351de964662358abab1675c849f845a38b4e) (ReplayFast.packedGroup 6 0x1b9c57347078e0e2b9a2dec5bd15cd1c0e3818ae68b5f16bc57345bf8b7e2b9a2dbc5b715cd4ce63998911001a156488943f38bae0fca992c6cf2b754c8e1df9732a5e72454b0452d18d326582961c399298d08b6399822c94eb1a5453a4a1791fa285a938c73729b52156617885489eb13d4a1d50478d9e411a671c03d19c539567a98e54a26320848985261ab325cba5f1c74517c5497e7f09384a4bb106cb474235846a42227f9d6b31fe5495e39594b4a4ab2494beb52298fa262521d5c3ab2d5102a61e180a8a44b244caea52219226576a90cc6912d99485e09d953aa423528ca8941c79222071a77bc7d91ded48362be93f080c30184c894a918f922a423d7c7af30b90df61be948699ab0ee466a439d873a61624a4c03d12912cd61e48b34a3e32454a3e4f9592263e5269fc7d71a7d27c62ec89f0a2471f24891517f877e495a698cd312c5935f63ee8d7c9ae336a4af547858e6a1e12314c7d10c5104263ea810899eb00b4cf3448b891633d21f7c70d07dd34664868d1889670efc2594c33ab2235c2195c32b186539c639b8e70a2731ca4afa51298faa4b4286cc7d52bb10dbe395836e9edb0ef47b650138e66404a664c96719910e4e1c993928e0b0c7c3825029864a5fba812c695286d40061dd9000a0471ca4bf04bf5877a2fd27cbc4472c0d3e36980960e9ee32434b124efb859655ba744c9652bf9394e483946e9bcf22747b84d8b877a45fa6abc5df274534f63ed988c97f30f1c5fc4a3b921e28ea68ac73125e50f1639899b2870b0f141c243839b8a0e0a688c3cb1b1533ce13691f093ff226c4ff4cd18dd644da425c32b1df5106642584188f77157c3dd4bfb8e5e379a5dcc7352ae12e9648895b09727036457e43fb8e520fea5b9c90b1f2d29de27994e2870b02b41c24a1394f60eac55d46bf8d7e2b9a362c6c515cd0a5e3ea829732ca40a21c2c91503fa561c1c2890720c615648098bb90d111b263648ae68707258c1c1920c852f07f407a8f8d052e497c7324957920e345245ece390a5a1a6c7a08860912b1864a1f88bd059a0e3a447c6890c1633442ae4205920e245439a82052a891ac6396872f2e851816056960c85e723cc47782f312d917969fc8b728a6b022c7834079a7f201e2228c73126450dde1c383bb0782434211bcaad1c922aaa117c1c1312508ae398935e83af46f4245921881e728dc67940d9845603640798af481b3181444a8ba512ae24ac22881d701b21cdc89c8e7083af018469e831f172a24345d6803f12c2485c37c80e906ee64fa06cc895174a255c822890d0e1a0364316860b1bc61a249fc869c81b322545d289570c0a08dc03084510dde1c34822890d03ae03646ab86830a9e1844c3485350be208ba06cc70d00c21144377823712ae18142c28895174a411448681d71bea0364017807f045f4c5418f96ff06ae615c11788f281b316c42f8861d0ae20362079c9570c0a0c7c44a8ba5208a2e54486845103ae3d54b9d8a7719e603cc334853321ba675c2f2826b1f3200fc447896081e7255c35881d7112a2e948228605063e24347aa973b08a229dc6798a931ca6284c2578d112af6223438982370b0a2e540308ae712721fa43658bfb1726258401f845d0be603cc2f085e7325e223e30e83fd204503ce020831f117e00bcb7f8113001e06a4be38095270e07a40f58af30e9603cc9178e8917b103ce48f891b084a20d4079898d146225ec447949499e74c94910866694ef2e548228695119e5ef45c9803e8c0b22544ab86b1125608dc108822b08a2284c0eb88bf15f612bc5918a9315ea12bc0308ae7324624e43f48a77123e1b543698af314f620dc96d830901e62634518860494ef2434257806115ce24e43f4840b08465bdc213842528e220d43d380f3131a28c430283070626597c5c1981d12c21d2c93b8bad0a1a29dc4678a788c0b1e9c4809167202a07a47488e490c0a223a4abc8bf03ae1144509822b046e255c10884af00c22b9c5798af519e63abc41b8aa91e2e2a4c079841306220e7c4ed84b522ce0b8a688c237174a075cb1996f92c4617acc47495780c2255c2ee8d1115f53a8e2298d792fa5344669e96e492af13bc57d46b1846e2254491808d1f3117764868f5b00c20ef418e8f552e865cecbe3838906ae0574b1043ef8a9e1a646f143779a362e0a11bc90d174a114444a806115ce08dc01e803930ca0fbc4b086f906ee09ac4078811120e1cdc2cf921701d2015cc948d3d0d610dde509845106ee60021fccab32e1e2c121bbc89508a2284c115823707de0ddc1fc8afb09372aa40288a7a87f311440308d3d0d9608dc01e8ba5112a00e4c32890d0456075c18e8f55264a5cec34a86690fc634421bbc4af05622c9c554837715250fbe11b803d174a225401c9865121a08ac50984af08a2075c030849b2df6127c15f8fb1120e1cdc96185c11f9a17842ee95d711e6253c3f190d921924fe4c348d3d07aa0d5cbe54237921a08ac0eb88951f32258411b83ef007e05841fc90d90fc50fe648688951f32258411b83ef007e05845d28a13095e01841fc94c9005a1774a7743f9921a22544b08bad04562e94406881129ae4d7c1478cd111e50fbe1158ba5142612bc0eb88950a9e184430587e3102223cc14793ce846f243444a8f9912c211741158ba508a2284c25781d7046e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a5cb1193350bd61a7cbc1812f039201e25b9c21731e240324ffc3bf262645fa2b7cb7328bd02be394890b0f9e38ec6d481fd165e1d8c45784f3178e528c83180af071d081e97e890b1e861bb437589292f7225248298527175a171451984051b66042c0af896083570fec394890b0f9640c44ff889b0ec60724b0f820703564f3ccde88f30ade3c0a673c7290f96339c3b14e839222444cccc80b5200133de18f843d27ee55c42c0812f0de1187e5bd8fa50c3e16e435d86bd06f5074e3b2876314662d442f589290de200a409781d30332101a28dc6c90d86178428d4a7796f600fc67b99b92bf9286699c8a190e0e3e5206ec52103b205dc06e489f922607f479c46b98f9e1ca444f81fb05e21e6c4798a770ec5182635c937f126a1cb4c8f95528b871f6436186c90dd21b9c45d85c31d0600bc30482f701f9324e19289151bfa507cad8909b192653bcc0386c90a9e4e7ab10d54f125e1b9caa953cd8e5a3baa1cbd3cd072e0272a90c52b0a422f4ca908e249cdf2dec3e587291dee38ec73756138d7a51ea71dc72f1c75134e15784d2ac1f1cb42938762abeb1ca43e79940a0731724afa903887db0fb45f2560d839e325c3ac876aab371ba4acd5609a6fe5f1ab03c32d087a0d5c1aa97852ae1462634a852d21924c147a0857d2ffa00b434f45e58112357c3ac922a84cf36bc4a3890d1e86253c7cc870d0b8e17941338bfa8bcb1794b7e8f472f8e003c01794612b6d3af698999051d7a4bac0159188a5d7402c3418cad25d557f69bf8408abeb0934aa98400aa0f2434a838dc0903b207c40e8d1cabd7414c51b55db930e0c82aecce01122a5db48f855d587763e24712852f0cd25736b9093beab972d14334852726fe1cbc6fe55bb8b3e1afaad8d37f0e5a2422ad3c6f92319566e373802eab13042c57396fcaae352ec84d8196aadf1a2c80555458072065c6984c2b887a4c9c615978506ae0d6c1de92a2aa7725a4a6d551392d23aaa5b3c91127ee0c7c9b289090dd21b9c399802f26fe33d4c4296fd2cfe53bc8c643a980de0ea481f8d8325362d9c68e4ce592d23392576c969086e535cac48933113a2bb2a77c7070e0600faa71c0b52319536e497892d0dce2ff2a6bc9692231532638b8253036207a40c954c78e6651c4ba1918ca983057c08654b58d7e60fc363532f8d0e38ac99786c29f171a1c2ef90dd30ea1b0c8f68f8b025a38daa4ac7350e6601f2624c69b189151f639a980ea8bb37f41bc8735040a1ccc381937f19252cc680a898c89ef37f4c1a974309ee3d442cc801a8f1f244c1928b31015a1e3ca9e4f1987c60fac71480ed16713adea37947d102e29ec75b8f19102220629c0c067231d2046487849f2b5200e401e831d1e8622b4c3289090e6e5d0c8f8838f05864c9c40885c1005617840868935069e5f1a78cc90f093e56a401c803d102e5c144568b9730ca25c463d83bb243e1cdc8f84eb7a8fa51bc53d8eb72e0a3e645cb89712716319405a8b709d6f205c004881891570ef418e893530f60d5ca3581c10396394475b42098d9624a4bae40099f32243c18e8f43172e00247aa8eb52e765d0cbe38f190d120574a518499129a18440868029270100265cb8f991b8a243c18e8f4328ba22ac5b8894d250230ec05a8389077a32e410497af001a1ce40ce88130b8200ac0bf8009143951767cc890f12c2528c491831d1d6a242439b97430d1236bc2a786110d3a51749c0917f2dfa4c82a3ec0d932b2041c57d53cf915e4f3c0d54c7d98fa29ac3e48ad2a79f185c30595cb279d2dcea5188af121e2dcca3e54879d522b82a37ca7b063a51bca2f8c59294551bea43946ea79f0fec3e5990b279d521e4a6894f2946243ca3ec55b1aba1a22a38c7350e660c741df8be92b0e23d2a37ca7b063a517e4878b73229a2584a6098b0a877025405583692b36584a1c1c90d070527ee4868cd10d2a554c33f93a518fd079e2a189fb140225dc0f3899e8707233c668869513de2eb4aa98b53109e31fa083c963020e0e0aa1bc5a30d6950c638e92492cb1502e38e888117e5501e91b8f42a7e310944c5526d860e38d421b926ca5d3155401f50bb86620ec485d805114a123d639488f48af71f4418e940312260e2c1c3952d06fa058439487332cfe00fc9748357092a15ec9f888571f99500e48987350406142a2eac8c70baa232a9f8c3bd27b650c42bd94ff005e219c2278b88a7a707ecae645878fa607f4c6c42c9a82e0b246bd42e78b0e0b9a991c00d26454e8e1de98869f770c347dd52718ab249c202dc90f00b53d7e31b8f5e97c71a545f1525f8f9e497a11ac7db0469495e44b9256a42f00a490b5393805a501a809d045326d0df61ba837c854f206c1534949915e25223a0c9110e8135c6cf68d7097e325945f84c338e5a30ca7cbc9112025391e4b28f968deb00a4cc1469f8d3e1bd2388c69f0e211bc634f86f0821f1a7c08740098d3e0022573c69f1c8d1e7e34f879e82171a7c08541118d3e0442377c69f0ddd171634f85c48b831a7c2e045c78d3e171a086c69f02191b1e3638ae68d871b0c5735385b1022b9a9bfd73115cd4d5ec518ae68d6f1adc57345b98b722b9a370c6e115cd1b963728ae68dd31ba457346bb8d762b9a07cc0f915cd1ae635c8ae681ff03fc5734105820a2b9a371c6e315cd16ce2d98ae68dcf) (ReplayFast.packedGroup 6 0x24c449a8f1d81163766633896e9b2b551408542bf83ea0afc4c14d67922a0c7432e85231832481c0fa82bf871609040b082bf0951354eabd9631164d2fce2269320929f1c5443b8bf2897b3754afa852f1ca25b12233cd670ed10e5623396da85d32bcc58f8e2d10321d1a150c1cb2c6200744868e7b04b64d7c2ae8d5f001a0d14c6f425b807652aa11fc90d0d2a33445f181f32302072c1ad81bf837e03220f9c863244906fe4678cd10c66259434a890d037e1f846ca902503e6354411f82a11252354a11fc39914f6018c38788cf0d2a37c425e8aab14b22ab41ca8a8883e728dc8c08f4c837f334434a890d03e6096c8c081cb17c640942a58f51047e0d52064ccd1119e258c3198695121a3864341867f0a9661a406481f3037e5be48c0987b29d23c3c94640c99c32258c3f08695121a1a0c33f854b30d214ec7168b1f19a2233c319896501920cc473e8089230207147a6801b2a960dd42ce8eb712c2140443587470ee62bfa064ce190fc21a5448686830cfe152cc34802900c63d0c53d8a13224a12f405580c928c62b9c2ce8f1d0a025cda0f9c029121a253c12d8683224a61a400c9463019606fc0f982e90481253e2a5988b00323d4225ec30b0676103425e90da84b7252c7cc890d05d24f2c4a7825b1aa1354e668922517e2233c7a1908f0cc2354c332893523da140428f80630816554c53d85c1237e284c6ec9736a37f2434c2f91bf30d21a0a4a7c90d1f32253c4a591c12796354602c8d50a44b00bc7288665026e24d28dfc70f1f32233c34a989b274a61945a95091a01a42448df8216a2f7147c8bd4f078dc624d49f2884d01fe513430985bf0d7a3cd263ac6e308ba24e463a89410df21afc361815d2e3e19a42ef90dd17fa42f449a949d1c564cf43ad92252f6131d637196990d7a121463a84c30dc653bc35f86c30b5e16e407f8a2727d6305ca098f069fbb1f647ee555b801a00f47b0827096eb1ca43e6955a8fff1cb45ba88bb00561ffc2e2513b922244ec33f53b38e561ce49d945a98ff61fdc44285a88487090412187dd003955aeac8956b146d5ed648387390e6e5f92bd2d7a7296a0d72bd1c5b71025451e0e797a3228d5e2e1aa89072b221da4a5a85212ef55db636386bf02be3812bafd0050da618fc353898d12f6094c1f55489a0262d3a616c431266e4a5c35e803f020a310247cc0ff2eba3de49bf416582ea0bec47c97dd185a179c0b2815d0d89435659e899921aa5222baec5bf0e6e203203ec7d900f937be39a8deeadcb156cb72400b8fba34f445e802f02ee002ab2cc1752cb15806b008234ae6716dcc83560b8c6e400cb055731ae6252e4b5f5731920e1cdc9bf840684d34cdc2db94dd0d8e1afc0af8268ad7f0994b5f86bd0d763f1a6eac7291ba922b613588ad101d5cbe748970f0e3e25eab87ce910eea1dcc0f5853eae0b3a4429f8778adef3bf449e9143127d2ec617a843304ca2ec2453d2972a9a229c35e803f02ea02ac0828166aa9b4a5c3989045101a16f42df85b70d7a00fcaac8ec89b6321f4aa6407dac1e38ec03e8db0adcb183472053378e62229c99b439995260e6453d56b3ad662032b66c80d336e5ace2db802ead53583c71d93eaad1f04249944c1d8dce5a62225c7470e9a1c6c144981c814f24440538a7d0d050f1617d8c6712d2112a134c03f04d20f125a0c87d05c1238e40285bb31e51a664308177086a238a005c69900322d04b2c80e7007e002c09b8c1cacdb1af426b566181f21b0ab2cc0ab168152a60ba8df901560a84a548166ac9722c4cf6507b9222156ccca99bf03ba41ec3444f0d8b7a1afa225c44b1e1958b63948caeac4b03fc361561fa9de58362db86bea7cf112c0ec400ba7ce002a99bc5bd1019042699b87dd05f60b2c051889d021157f64b482fb25ce215c6338bfd1e19513607f86c6a5ab1a5486496230aa6386400d85950bce18343194b9b9616206c58643af875e298a11acd5b046928ee54e80b1156508d63ed94cd2e925c846a6872d0d2a499cc3486830df228eca0e8b9b25aa4b1c34a92671a9a5d243ed94cd0e5a61a43418f9930d6153c29696ad120e3d2c11a983730254b1ea268b18846b1a549338d4d2e921f6ca66872d30d21a0cc35854f28b214b4b5690c900c650f47a18f4b1f321a7c74c82ef0bde08d43b592c709a92e6ea2c87db299a1c4cba497210d2a14b4b568d4d24ce1cb4c35853b2192241c2a798690d061be451d941d287a57f45418a4f16320ec47a18f4b1f321a7cc1b8e9905de17bc11a8a9b0ed62e6c26a55fdacc22bd2791c6bd080528ee34a92671a9a5d243ed94cd0e5a61a434186f9283a516434a92671a9a5d243ed94cd0e5a61a434180570a5a5ab4b9089072192018ca1e87db15fa3d0c53d8f990d3e28ec01685ef1e4655ecacb876b1c6a5ed2ad8c9152fbe33ac1c453eba6fe1b0a97fc3bf3209351697f8d449f2b1ccc9f547258e521f2c7ca43a18216015a10ec01307420872391c7230e490bb614782ed28e9565637c86c28e4b1c94113558b8fb25832a2fd0632f8141762968f430d2a462482e8f4128be0f5cc4591f0a8bf1a5410b854b30514f3e831974314765652818c9651b8a123c68c8efb2c3107fe4868699015a4bacb3881ff116e528c4b04f39aa56642cac54db39bca1f6417d989d0ec52f1eb1185272b22)) (q (ReplayFast.packedGroup 6 0xa3e39b95411eee53dc2dd985a827b04442be813d2ace0a3cb1185012d210a3e088857d027a559c2bb8331051e0a8418e8eb725a60d6c169c1a92d910a861478111027a559c2be86eb1ca21b8c0be95912d22206447085011add0a3e088857d027a559c198828f063a3adc1a8428f827a044432d931d0afa559c3758e510dc60a3c3ef82a124c10a3ebec8d6f20110916ab3857d0dda3944371831f109653ec0418a370942552c3ef820f048a0a3ca5d9327093a042a09ec1110afa1bac3768e510dc6091c09e80b9011236445f996230a660b4c57e8a9314c636569ba8aa885a70c7cb7f8d9519e904f6088857d1ca204f48ec831d04f21bb43718e0f06b606a40e282d31bfa33d4aa28f4725210b4e31a8af715fa2aec5238af314c62aa472a8717276e1d242328ddf0bb230f416984111f793d1e48a831d06b607146fe8cf51e8e5514399987308ba125482d8f1daee61a22707c111027a018c70797d906eb0dd457e8abb2092477c49f4375922a196c18e86ed0dc6212c0418a3706aa13ec33f86852b8a0dd40858c409c1f04f4088857d1ca2476431a86e31bfa37c448a8afd1c1e2aea6f8d26f15f92e7ebec8908827b04442be86eb1ca204f432c865f0a6605f427989051cf504f6088857d0dd639443718247027a0ba42e5817d2b2235bc5cf417d86b607140be4d6f9f2a171401d86131bfd0ba62be86eb1ca2212c174413d848e0444371857d093e394432d813d0b96289c5cfd1bf2ec9289e00e89112fb239ec2ac9591146e0714aa587d3236904f6088849f003a04f43c84795967a39223c8cafd0cbb2aec8248ca31525127e57e906f1526646449f417d82fa0d6a176cafd23822aea174c31f2dfe05f60e5974c827b0c7cbec89091a06394442582ed010628dcaa587d3048a1e543c892ef09fd044617490bd1e3a58cc6b781110e6e5faa088cf4327ca022c85e8d6f144e19a439b84f31abe3544c15803902fa044409e4353926a2e9c420896e85d33c74ab3832d126a205c174831d06a315bc47042e99e3a24d440b9567065a15dcada8931048e0d44b19890d06a61404964973709e639ec549865d05d2127c4a58af70d1202549f18f4915790d4e40b866906a623865cf969086a724347a19365146e3e542f185c5244e45321a8cf1d065a559cada8935063e58cc6af890d003a0d4c99e87df0cd237c41a883d52a963d348864351a3d20d440e088e09be33d0c01e8039213637c4948c10b0e7547a68f482450342083a5cfc57715ee2b2c57c8af51b4215845cf528d836a1d2272acaf72d262bca707ca21276e22fc7a986f915961bec57b8a471552377c4359049110e4a445318e551c1e490a937cabb241b2aa48378ddea3bf119455451c18b962bcc57b8aa915261c5c1888dc91946240437e86fb0d56221c1f5899904a640528dfd16b153e2c1c5298ad7156a2c545878e3f0f7a0c449658883281607a45f39015133145ae82498e69e3b0c04498893512de205c78e885711ba23442808533174a2d86af08af286032d84180896e9e3b3c7433446638112198a86dc31d170e0022408c815335e1702004c81100113e7618e89150d2a3d54b9d98632e86153c8ef97c729821a0a6b7c93527ca4b240458668859f36448ec801b063a1a54467856f0c661f847f48d6f0cbe5d6c39d4295a30210f442d852f27f63e7433440c9863a33444678d5f0d2a218ca5186652f7a0a5414d80c90342252c1678f989eff16dca5a4dafac461a5c86e853309e6626c7b84d678fbe351c1224d539eaa5cec1ad4535921a14d45f18f549aa3452ca218cfe944f10f418f93f727ca2134513808b07aa5bfc0e088031abd30de4209677174e24a4728831f0b0a552c041974c97eb45ac6d7419b8d2a066c5f744fd919e53ec5d68f992bf249ba250c31f24765f64a00449f8cd20d4c2f692c909e600bc9b394fe86a74cf4bec8668847f24c448686952f7a08fc1ea8f4c847f2434ab386952f7a4d9411f419bafb2066a196c57d241a62cc196808b182e47b449a852f1f390c06428857d23da4834c598935005600b41a98f7e848f4a3437583911aa64b041978247063a50ccc598713121e559c01683311d6e33442b78577093e481cad48f55060255e48e081a92ae61d241db8a48893f4b041978d53251a334400e82472ace1bac1c8831d286662cc2b787df17ea243c7a184990942127c2ee84fd2b5a35441c09604857f0c740e082be954f245418e83892b5202d401f89831487306451b865d0ce630da476ca47076e2aea473ca43076e2ada27ec02b063a239a123d2c1251a4d74668801d1aa624541c8832f0dd600ac18e90db121262cc8df824710ae55a427e88e7a65619a42919743240e5f1cbe6810c8be35504a9344fd922a0c741a982bf1ace28dc27e85f111ce23b45534247a51a1bac1c88d5325820cbc48a831d121262cc86d8cd112de24b4a8783532fb2091a9aed2c1065e4a34375802b1aa610f49ae8dd99bb224c2990c31d1cca561cbec87d506f94b0694686eb2c65198e2948662848f00743ef91c1048e07e4960528d9aa60c741c891811b220d5c1aa808b005e072c19751c1803a1f7c12551bf8dc6354c48a831d072258c400e90db087a46048df86692656437429197430d7e0e2c0fc94eea37f0c74ad294b5057e16cc51b50db9aa60c741c883571ea3) (q (ReplayFast.packedGroup 6 0x1276a4a90ff09e6603a227c86b31cd113686f86be887f1984901852f0eb655521a9d55316f607cc8bc893486a31994176cb4505da04dc21f941316a50bb69f291ff00522d4a14acb45068905b61a286688107134c5e1404b810646043759633009503a65798aa91526366c57b404b8106460437582950662012c18e80e91e86559c6688eb702da0d42074c083230233440748aba848f209494640e98106012c074816d048e460437582950b9210f420583ef021d05b648a831d089e10f475a8f552e762424ba18a272f8d043e25a84b715ee2bf49db8941127e291c5798acb2e1a05b43de87171fae3472074c04b122a03a418e808323021bac14a844f089a10f41a9849d157a2adc5638ac10f7a043c22e82ed2cf63cccb708c230df20774c1c86c2821f2504bac86f9021e4b5c35f449d810610f4123840b06920fbe8ef8afc85db10f48c0844d063a0d4c48a890905da215c3758295021e081433494ef1f161afa1a9c9151212215c37585b70e723d5435f97430e0e53bc2f88fb130990d2625a84b715fa2504a0a893e85db1bac0888f7f0cc903a6041843d15fa25bc5d3926e8097020c8c08cd101064604074804b2ace1bac14a843d0816091c78b85770b922a4c57c8abb02fb1fa425a84b705ae0b745658a4715e62aa422d816d27c60c4468e809707c6062c26440e98096559c04191810dd60a5421e824719a23d0c2e4840b1e2e2aec2bb84b515f20b745658af315262aa4b4888190a0e5b0418892a4809705f45d3896f117e1fa4041843d0816091c0748afd0b96397461e845b15762a4c55486fd24923f4c1888e612a8e012c150d003167903a60be8ba712de020c8c0843d0dd6102c2db86bf0d8e057c07485f1049a610a0c0c24d1e3105f6041843d23021bac14a82ed010610f48c086eb052a127c42b838d089e113408887911222054c13a810f0cd23e2c1a285232eda1afc9c2974d29de2f041788b6a82a724449b2411182221992087c349173d020e0878083174e05f4044869b02a63d0c0c08e510dd62494333851f07de518c2e0989a82a705f40878745010602241ad869b1b222e9c0c086e31ca21bb4375896f038a199c250851f27f25f1ca60810d0d02054c2ba417d81062e9c0c0892502fa436c0c0808302fa2e9c49296770dda1b8c7ce810e82fb06042be8e51021e05f40418181174e2494b3b810f146e1cdc150890d17c6357a196c31f01ee2dc48cb42a1810606045d389252cee28dc270857d021e091c4b7888d186e0a820cdc7a715e90606041893527ca42f440b884d011606040cd831d121e0d6c1ab8f5503520ef4951910d065a2bd49eb8af2865b1ce47a188a510210b3e2e088148337060404193e5126a42f429a810e83030d4c04140c9b35e4c42041c10f0106559c19680c901121a6c3a293ef030239440e286670a3e357c0cd873a83031d140448663126a4e4c43140c981060cb4ab3810f03020c740648e510dd60b3ca1941bf8e92646a0c0c18101060cb4ab3810f037e39440bec17d060324145f1423f86023d0a0dfc9350cd214a428f88632b2205f20c0c083065a559c7a1810f0abe0cc432180c90d963944375865f0cb609e424e823f1c5a2c7c467890d037e18cc5f1890917ea55dc37c8817053e552c1aa8211288e28dc0c08af30e921d1c0dd89c113ea458c356863f0c7a25fa24ed567063a4764a19801b2fb2127211fcf4312165f649b29401146e0c7c180917a8193020c1969567021e24c449a80c9047d0dd657b8abb15ea298c6b58af88603171430986152f31020e08780830112364434d874527de0c0472881c50cce147c9fc8bef0f210c06b198083821e020c18083750dc6394434a86670a3e56441ad817d038a2454ba1984b0d065f1c2a7815f0e210dd604190af021d0d1636386870d85020e087830101163344017808323b23d4432f801b068a223448a831d06ea24221a2c695068a12763f08fe88107043c7a8865f093a020c57e82e9111b5f647c740839a06197c371808b19a200bc34a831f1096020c80d954b146e1f742a590250c5a171401f84ff1dca240c33f449d821e1e441a2c6950aa64b54bec87d522750ba6c7f8af6851f634c6338934848b34b457a413d9bb24fda088d4b5265e1982087c1111ca21bac2be813d109e0a3c6d7810e82ff23fc359410f851e04f40888e51109e436c1228247022215f414795670dda05fc00e813d1ca22e9c37182e902fa241c1839591021e116c8cf81dd012a2874a7b8f9713da0a446b38a2e848b04442be828f2ace007409e8e51109e59dc32d8a370e6e5fac122890d1abe0d2c73d83450ab21f7cc6f8a2e851f0444728813d109e2e9c2be86eb0dda1b8c4b7849d011236445f9801f0942588c34b933f21ba14ccbd3828f27de02ac48295b689430c7cabf826519ea34c4981810b0b8217c224ec13d174e04444b78e51109e59dc37686e3093a128418e891506b622347aa82912e865f1c19f8a27a9820434344803b04550cfe48a831d1a6240a419f85f08943044409e849d0dda05fc5d3896f0afa3944371824705d205f41839591051e043c1c68afd15262aa46e486f902ce02548cf449d827a0444728884f2cee28dc39b93bf022204f4728884f2cee28dc270865b174e25bc2be8247186e289c150c5cb15fa291c5498aa908b62bd461e83112ca1) (ReplayFast.packedGroup 6 0xf8c7d981e9223a40544e7405d834e012c71a80591426015c53d8f430c8638b45548af715263c5c206833b255a06c448090051aea18fc4ba919f1a5203ac4d080bb2c2901665798057294207e402581a700ae242cced828f170e068c02e805911f603645098a7b15762aa45498f1715f210345f787b905722b2c050817c851f07e402581a700ae242cced8e350eda284c53d81a300820a3a15cd22b1cea430a147cabb1552116c8ab8901081a318c92487190385068e5c38731114a3d0c0d196d529ee205401586110b8107e602581a700ae528414781f915e50a3e0d3804b00ae528471a890b142629ec4b18c131136341462c95430946102c7268c5113ba3e5c2998631219a340caeb41f99e8629ec3b68a1301d218fc31e8abb15522bdc22d8af918c6103415c924b0385069e02b890d034e334434a88cf2aa62eb40fc8305070627bc4a58b711bc6152c76441f999a2554c4678695121a4bec7a181f30b8a13f45bd851f0a9652ca0d3caf31576069c02b92fb03f20a5434b890d060a27bc97b8f911ca21bb4375892904ca25542508bad1ce260a20fcc05725f6012c0d3828f052a12646fe8325121a27bcc928f551f8a0e3c1eb81f9279e3e644cd8922852b2064470428f80ae4bec0258a13034e29ec56585771e862be41d58a93148e2bd41848e090e2a253c80180a112020a3c23480991c250a3e31f87151332608c80a806b253508de11b8469029e384a11bca1f0e01069e5798057046e069c55d4237864a15ba0d3c05725f6069c5c388a516f62e542ac8ba51f2e1f9c0fd8f991ee21a5c6ff41a78096015c53d8a1325f6069c34b94eb11622be434b969103c214040fd8ffb1f2e53520d3cacb034e1c5c57b41a79e8615dc1ec815b15f202848dd8af72d22206452389011ac618fc0d89027084234aa0adc309152503e63dc83092006240431f81e70f2902864168d4880af2bf455d804b01420a5402b8a210df2386465f8abb15e62aa453d83ef15ea1c5448086ab1ae9015e02b80a1052a53bc37c86e32192147c34a86650222250472e845d122a618c6a084d31d6a19e4c1b945e80af028437190c90a3e1a543328295022233440258e190d865c7c5a28057163a03e40ad900b195a1ce4131828f0d022414a7b95a50a7621ac0d381dd1cbe08da269d4f520c616fc8bd4295852a2bf2238c941127a11744358c7e852b0a5405084710df23344aa98695128224f4309845d064a37f42008ee5034a1c445a9854f0c1a099410b84f720dd11c60508cd12aa61a5414a8e1908e20c144b78841244a0994269954111a62364698902516f5134e1328cd1232e549c4818737295e1702238caf315ea1e9c57b87912722353a150c00309d63e8a14ac0a100961b8c15084710d2a432414a866488e31a6c62486652aa6021c14742a18dc60c144b78841126a14d4aa940a195fa0a84050804b08e236d224eceb521022422238ca13197e2aec5798aa914f60fbc20683e5202e12dc07786ab25ca395c7d942a180960284371844d0df236d2115d0dd296902860508afc817b37f439a8470814302f4182896f108217c40258a1301421a5c11582a087fb2bcc3de8aca85430c1449e886b208a25047c8845d12522eca115c6970df22b2c37d86fd2016127c5798a7b0f762a4c57a83090e2a314c6c98901133206c480a40a1809602f4182896f108217c41158941127a638c22e886b18fe554c2e4857516f601047a9894108ba0adc55d8af3159629ec5238613193a4edcbe28915324a2bd41c78c711dea07744cc8e49135214fc050830d2376262a115c04b14263d4c05e830512de22fc3f485f10df22b2c37d86fd15762bcc53d8a470f7a043c1af83251bfa5f1448a99250e261cdc39c8af50d124ddc29d822b273e490c72488972a4e369c94f83fd2d764a6a087ca7b15763c145498097061211ac96193ff0542551a05ec0bd093a043a24fc91121fe1a0c2ac947d27f1127634b893d20922504309845d0f1d043e05e804b128224f422e810e840b00f4388410f8c2641248378205064a37f448a83790e6a63f4399815f30e600fc1c4858707ad02f602585f10df2043c72886ed109612743c88f05017a244404a9398893b0c946fe891508e2412439d893f09f611743449177016a042a238c9151bfa0de43998495092e5d0cade40bd948e3d4c5798acb0f7a29ec37e86fb0df2127c3c88f051526197c45f8911012a4b0c05e86890a7611c2087c6f9021e1a5c8618ffb201612743c8410f8be22bcc56587bd009629ec57b8a13116a1c5c55d86fd0df61be41ec8a470d0e19a42808f490e96205c41181b1126a102ca8b810f127611b42698b39176e169c4bb4687948e284c57b8a7b15e62aec031929b0cbe0d7c19289150d0e412457a893f1a964ddc22e8b6d1b4d1a1e48a8dfd06f259fcaf886888cbf284c53d8af325362bdc55d87911e0a2a4c3b6830925864ffc04b90051be6070a2f8cafd00961b8c226870729de197c371830504d625bc2f888410b6e555232fc04b0dc6113437c94ef127a250422e8205a09208143094633afe25a62102c2052a79113622686c30d7e1a5c5a292d687df0fbc55d461395763274549457d968a4eec79a45758e6e16d440645358b6e1b1c1a9c8f9020a5502176c6610a3e14a41768b4506a5132633490dd0d8d128686e933f1025)))) (q (q (ReplayFast.packedGroup 6 0x1ee44a6c5f115ed0ab657090b70559252e21e892e9293553cb1086e9182d04f621e813c856b0c2c206911f1a450a864cc8b3922ae1e9c8dd8c61056a0a840d349458c6e004c839850f2246193c93a85d30a15143e28785050a1523e60568b6c91c3230c25188d9916a3472461c6370da2473a446c81718ce1d243a3811316b90a1e31b93b7094621cc61e893f0e2e221c900890113322ce418c897b1c52143425a8f7b1e920a1c68e4877a76e21768dc954690af639ca928364909b18dc8ca483d8fa60832417c7cb0e522d446e948118d9a089a3fbc40d132d1eee1cf8a9e8f2b2a343de8a948f1f2b8454191d5149d1d166fe86b10d051cd63ed8e0b039e5f0c09b97f3182e2f72393c43d2f851c069b081ee8dbb4edc89a96a51b4d1aae0a898fa8d0f154c95343d787ae56c2325c1b70c951a0625c93b9096d142e6a28d1c81eb1cc448987d503fa03d428544d38baa134a32fcb39132a262c73685151c3d18f6b4a81c28c4764ac68f4611919a388416e81ba875320b4417869116fa0ea447f8d128be35c440414295863e0a52156c2ad15bd15f621e831f24760d541e5818288cf282c2334575b256328c547456d9baa50d22b5c91130a114f6ac8895e89fb1f3cbd64397873e38fa0c7c73d0fd2140428290b30e4e06a4000818f072d13de0db903689a743ec46544679cda119a251c6370a2a43da233c625259e2332230c5131ad215b47bd86230db911065aa96b287070d9448081e3297a08443f3432984da3b22182c7290f9e36a419482cd113d0bc639489110f9e41ecaa4999c85c71b4489042b981fe55720d1c53b03450ab67548adb14f21c5c5ad81b9053b06c404142959af630aa147d625182d06262bb87491ac249ca041cd651e3e21bc9b581510105060e4c3978522e503ae55e8b01160e2c0c9b18a9481871cac456890b114a2e5482294a12c75015ec938dd480972aec0258a7b00ae030c0c1852d01d642cc0d4818881d7015c0758183051e356c061804b14f6284c11a82952e92423c0318e5110ba417471a8ffd155a2abc52c96cb15110a5611a8ab1061610347d080632e910a3e8d38dcd10a2394414e8f8483f348c450b418380ae060c395884701d60364061804b14f63d0c5098cbf15522b2c57c840d0f860cec19c80bb0352414c0fc8af52006357c8318f1708b62a4c918856b008621dc50b970e83f3015c0d4884720a603ac06c8af90096030c65f872b14f6284c39e876d2e0607e20c1c0c3009603ac1478a7b1e86284c65f8aa915962bd45bb8af7081a1c7448090030c7e348c05d940b28622ce44bb818308b6629c0838af8851f015c39480eb052a0a3c57c8963225e1f2c652428f81862aa40258cbf00ae1db40758a7b14261cf41474295809603ac53d80c3155232fc02b876d14261cf44288af9051f348ca5081f99552103478b82ad08b5030e02580eb1426015c06181f9108e1cac53d92fd021e25144a68f6b1bea13e44fd420795f2298cb63919a83f307e402b80eb25f6030c11a92fd0096284c1038e510dda1bac49492fb14f62434ba48695119e13f45d6830708e615f2103c0571ab614b402580eb14f6284c49a8ead211219a422083090d362a4ca0993bb121e517a0fcc05701864bf4492908e821f1cac8cb8e51040d03b629387552f2d030e075804b1426015c076810f0e564bf497d8a7b040e39440fc91970fca251406142078e56211c49a840b2aa614bc334806308cd07e639588471e86394437582650dea254ca5c85270b81043e0258057142603ac0768af514f62b2c97d8af90f860f645da8af7314e393c281871d1b420774486853b0a7a507c08781f90fca4984b078499298507e6486941f25f62be439e821103f239440e6905300824f3c46181e9152507e639e89350816554c925852f11860c3c756410f902e305c3fb811320f903b639480ed2f72043c2939053114a05f66ea91ea821f1ca44858a7b12125fdcbdc83070a4e3ab46ea820681db211c42d8f432fee5ee429389490b8a3e52075cabb021e03b4075817d15fa012c02b8a13197e2aa420680530fb20ce417481a920d1043e02b80eb10a2012c0878de51c723e14483974919a25164519915e834f0c34c57410f834e03b407588bf02fa012c509805715fa2bd489a93b726ee00dc4ed81f90fd21cac6fe8a93021e0c2423597ed1c6648c417141f996ee2bd457e8af71b96353c69686f90a76068c54941a781da015c075885102fa012c50986e3126a102caa9852f1d5a19a4183830900c60d0423381a912061cb43978cdd27d61f6437c945f20e22a7a0d1d8071bf905f602b80eb013e06a4076817d0313348c554417d80ae1f2c428960f313103b60258a7a81d7015c57e896f1fc64bf490640bb81da61c2050c461221d01764b18dcf11361f4c62c8f992796016617898aa80af015c5794007831225cc003897705be28ac43c88c70baa20f202bcabb00ba0d7c02c804b1426069c02b8a7b1e8602843f480d9163e32fc5548af515f246ec2068c631a461c54801980b1f6606c431f901512ee273c4e298a903da03b443c96668143190c7168a7b1e8632fc5548af715ea400c4808d230c7e06c40838007052a2be4b48881913ee157c8b18f6680bb2aec0d3804b1c6a0164509805714f63d0c02e87e915522a4c57a8f1708b6103469191670e2a) (ReplayFast.packedGroup 6 0x23fc91c965e848b2a4c5548af5073e0c44629979e81b721041a9843d27ee52ec37486e728ad027e038805f1082224c398933723265d7440785b72b2246048f686e90d6e1aec22096cd04c60a4412f838d06b600fcb7e98691fee059a02fc0db0096091402f868b08a65f4c57e8af71d4602b48d08a6320922bd43da893d0df246446a7405f95fa0a045548af71576017c02580db048a2b6431b807110a20ba46ef93b7013e1f2c3948dd310d648040d4850118ba3fd48168ba51342348c327865314c607741018acb00821b446f6807285030a0457e42958c6e0a52140c34d07e6091402f80db15ee412457a871d157618dc1928be5276e44d49bb845d13322ce41b58a7b17ce230c81c81a71316169c3fa82810ff90dae31b83d906be01c442883310e4e4fdc6bd8a630d96291c5f387b50ca2019c8708992869b0914192895f01b5091606d804b048a114cbe98afd23421972122c07101b6091457e85cb22d62aec5498aa9073e0c444888856848b2bdc57e805f00962b64122863700e2036c428804b013e1f2c3948dd3035233dc280864f0d962aec49a8a9306d629ea02fcaf715fa017c06d807106f60d341d496e10df2631c03880db10a21f6424a890720c61d8c29288bb1dee1ba435f449580e2036c42885c30fb20dec1d489151afe242439686b1300e223c9ab9385112a23cc17b8e37005e1b9c49a43a9922a35fc1928dfd0e5a1ac49bf83a927d653bc24a9616875325244948c92869b01c406d837b00960ea4c75891518121ac46198d7f10a21a24341869d0fae1cd42b895d90ed60d340e8959b12690ea621e8c9286f724544af872520c61c1c05a8c1080bf2bf402f824595760914549405f80e2036c428809f0f961ca46e983a912be2444b1681991c56017c37c870729de574472e8bc133da18241bd405f813e066439488510d7e1b2437486e700be3bdc67343a980e221443e583fb0646257a06dc0db15f90cde1d488b50e2e5c4419b456d894a0e0e16494ee866f1054480830f231e194c19b9692848f1c5c12342958ca2445c89340db95762bcc1c180db15ee372c57a83f3127a0adc5998c9d12821174435804b15260fbc2cd82950be2238453d43f380962b621c1c0db20a2036c309894108ba51741f740db80960e0c37d86fd15762bdc56c8af30c6e036c57a90490f4e1e44651891517ce0c1c6118be505d24ddc0ee818d08ba369c1c7829511f1036e1c1804b15ee2aec37c807101b6328c5498ddf07e5036e56c863715e61c5c55d86fd0df61be445f886b1276221c900899f133226845058a0101b62a4c6b9856c81b72bcc56c8abb0b3617c406d83b511da0e1453145f188a64184be9459b95e61efc1fe8a63050f07f4acf40db894618dc38b828718ee2aa468e80db0da24484523456d8eda2b641cf86370e2e24046e892472cbe14342d384f10a8a1a343de90f91ac2564c7bd8c77206660721b0d53306c113ae6968a94894b2454a0b80ad03ba4fa434443f3817a2aa21d4cd3911b10e9e7e9859b012a02e48c6438395762bdc579838315ea1e9c5f2846f08da42fc3018d4e8707012c56c8af7157601c41c18a1314f60e9c55483ef0fee377a1d3ca1315761be41d3893f08d602f454943a78df2221444390bf028a053c56c8f0501b6291c2298ba3017d0e0e57b86f907062aa41d38a931bbe0e7c4428887217e053c9f143a782a6244418e94c712110e0e0a98b67087a319c07f9172830755a4958959a827b1b9cb064071957604f4038872b03060e0c57e4293908e24b45f6813b0e56203c406829309490e0e80f8ddf127e2aa42358dfd152501c655d818315fa012c1c18a13163e2b6457c8af5203e2bcc53d96a52e221c54b338bf7111224f43d2846f08d642fc32f86dd00e20e9a1c1c18315fa012c80f8ddf127e2aa422e846b052a2a4a1bcc847101e2034519977b21650ab697c86e90dce53420c1c13d12de2bf40c1884713122fb49a0892d14f61f3c0298aa92996554a0c1cafd15f2012c56c8abb027a25bc5798183127e24f41f7846b0df22a4cc308a7b055a0ea406d8a46855b1cc49b082ad14c636dc565418390d62be457987b900962b6455d813d12de060c1bc84a72fa62b2c15688c10ace14ec95593b508a10de63dc87310d0e5f240ee8a63076a0b7c10c81b70e9e29ea156c7b90d1a144c76386cb1a2e48f497c88fb11fa1c6c38c812314f646ec879822700d20fca0c1caf915fa21f44358af300962b6455d813d0e622a4c235839f12220ab40ee87a10d0e14ec5658e031182060a156c45b30c266c20c1c55f247a345c02188fb11fa395c4e28382827b2aec57e813d11d6377c0c1896f00962bdc56c8af915ea403cc53920d1946393c49f8d652d4a368438e92c5152611742378603228a284c53d83251332273481c917522b21ff481f84eb034d060e55d8afd027a2be44758ddf163e2bdc5798819314e393c9cd8082827b37c44b78911027a553c39492c5030624bcaa985eb283e15b20c1c13d102e2aec57e8af915ee41bc78f936108d6298c1828a92827b25bc025813d12962064156413d9222012c40b8e59055a10f418f813d0bde00bca6c81531212060c39996fc855b0f6457e82ad07b22bf42f88b03160203ac6b28f1f0df211741bc45f194262bf453d894f15822b0cab987b9037217c24a7caf90756)) (q (ReplayFast.packedGroup 6 0x2d5403f8bbc80e32bcc038805f004203647a1804b01422b6431b8d69017e2b0c5458aa1156e1ee4188864f1202145438a8743157e229496685530d0e1f5461c81dd164e296c2cf821905b6134205fc05f01b23d0c31b8af915262aa478b839f0622193c32889010a2a143438a871b072e010c04f919d0822103c68e40a180e2017c01080d90fd23d0c02586cb15762b6431b86d10d9a2be45498aa91e2e1ee41cf831112021c5438d8719072e027c205840f126a3efc68e881707d6272c8e2825680e32bcc55d83f300be008406c8f430c6e01c421e831f01ee2dc4486979b17064f244b08b1f08ba193c3288063247606a40318357072218dc5498af5040e1c54917972b1202291c189806d270101c61f9802100be10f418f80f716e203647a186cb15761b4497c93f715f22a4c40b87b9073e24345c193c912c22bd45b0845d0e2a48bcb609247231d008602f804b017e052c0838af315ee3d0c198831d15b23adc38b807115862a84010886d0ade2afa038caa91e8618dc43983311d6e1c5c68b84a315f234dc050850d10e201c20a5c31d00be012c21e849900c230aa05fc05f1e86012c05f896301de052c6908aab157a2b6c54a8637073e0c444808e2d072e242c44d81dd03c61df4bd4414b80be02fc4b180ef2ad21b2c7a1804b02962b7c54c8aaf0c6e35a41888ad112021c4c9b68e2c82970fcc02f8aa91e8618dc38b98c5120103beab4843d063e252c6339783025e55c205fcaf315ee017c7a183f30c6e03a4025805f1e862be41f986371a6e14346b181a90e2e128c91d80630ca22a4c36586d1248e56d49fb92a10afa298a010c637049e240443980210da25b4418c99310ca206a49a38a4081431ee44638f43094618dc198936105ba028453480bf03526074bd586d1173902fe3dc8b5b209a38b48948ad08143358c7e08d3703760c6428684c6813f0c440508c3507ca03bc0e140718f7221cc38b8d631a8a26ec50586250c21017e0a580bf00e2017c025809f2fa63a8c8d590d115525fa47518abb017b2b6453d8af314c6192c57a409f95fa017c48b804b00e2210404f80bf029602f43958abb15b229ec9db8637118606e45c0864f0a021d8c6e987d70fb22bd45658a63226a4ddc87c85051fcd06e602f80bf03722504bf483ee8373052c53d8abb013e02fc02f86a32fd22aa41f78d74817b2aec56c8a7b15e64edc31b9157118606e45c086510c9e463c52a850d2376348c4bd8cbf136202f414a41b994f62aec0dc84651aea1a8c64a41b995b2284c2518a7b118618dc55d93b706be22fc55480bd056e25040ec8af5226a3bd44c582a103724a3c326969683b324f415b87e9117e1db468385fb23562b2a05ecad9094629ec461863722ae2aec9db86f90df602f457a937723462ce46308d1c82972bf455d80bf0096052c1da81d91d46298a0ecc14b076a017c0388a63191a027c025807100be02fc0a583b515b218dc1db839114c62bcc52393db15ea1e9c38a8a051af2129a0a5c0bf063a012c0a584532fa63a8c1df80ad20c260f20a5c05f017e0c74b6b804b013e01c402f884115b218dc9db8af30946052c55483ef1282377c4398c3d03b2193c253850d23562bd438a93773089076636586d10d4624d420584b507ce5c3495c414b813e18dc05f831d00e2017c420843d27ee1b2c328806306ae48ec1de92a3067e54ba05fcafd157602fc02f809f00e21fa445f804b15b218dc1cc8a9314f611ac18493ff127e24043b78876817f2bf405f814b157502fe038805f017e32341ec836f0f9628ba0a5c05f017e1cac03888410096052c22997d315521f5ca788e8727ee54bc20c876303b209b4290812f00f1052e549804b013e01c402f80bf191a2c9c56c8637276e21042358c3d1552298cc3093f72a120e6c57a86cb06ca4e1c3da93770c9e23f418a83631672138c4bb40bf813e01c402f804b041202fc57e814b048b2aec1cf8a9282971fa445f8ad90c6e2aec5798a930622052a104cafd07321fa445f8abb15b22bcc5498a7b0c6e0c240a5c46b12021c5443b40bf95522bf43098afd00e2017c42093f70d960cc404f804b0df61bf455d8ad915e62a4c31b839f08d6618457a87a70e2a314c59c8999248e24044de89a92cbe097c28694212a521d2c04e9359293e4e1a04fc07100be02fc04f96d7048a1cac42090632eba16fc44c88132f4e471c83488d317d905164be86b9256902fe55d8afd00e2017c04f824507de0fcc038805f013e09140258af3155202fc2298ea321a20e0cab740bf80e2017c1228aa904c62bd442089411bbe02fc50987f714f502fe6ef886b2eba418c4a086f9055a0a0437486e7125200bc05f8391076a0d540e58a62817f1b9c374802f12524ddc3d389410e2a48bc1048901241e15b40a58145029e291c1f584b9017e093416894bf0c91082618c831704110a0609e91ec841323fc365820932620efc5234263a7b61d3c868424590820d4c12286e70a69091675f83252aa6100c203849704ca00fc01785bd0dd2513206dc40b2135027e57e8abb01b6027c5498af514f611ac9bb9745241d036e04f807100be21044498731101e093406d85cb157638d45548bff14f5036e02f80711082224c398880d0b6e5d741a99297208a5b345bd9553080630fc37493ea813f2aec038809f00be036c2e5824484bf) (q (ReplayFast.packedGroup 6 0x17c53d8ad91e86230c0be8af7121e5e720bec05f1e86012c56c8637001229ec38e8be7281a21b47278b69060e32fc187830d093240e42d18d1d04fa1ff207dc0310012017c53d8a1300ba3d0c0258ad915ea403c57c8a930c6e0c244808be70e262bdc4619167108e051c07d813f08d202ec5b88367155220344078099058e291a0a3c05f1e8618dc02e800914f65a5403481a92ff6194a07dc05f1e86002453d8309200618dc5098be700ba1cf448b815b136e266405791d5255a02f60b78d35000d02be4d8805d00be002453d8f430816103420f90bd01e2263436585a10d6500c602e805f0e5238c402f94a1006100ce02e800900be012c42388a5006602bc07d8a232ef500c60188aba8137269c59c809d228100ce02e87290012017c42388a502fa42ca018ca930062049c57b403180be002453d83091e86284c1f988c30c6e24e46e880bd006200cc234823706ce48c40a3809b286d02f657c805f07e6002453d8a1300ba1ca448580bd2b321f0cb258acb1f322fac78081dd2be502f602f8f430c6e002453d8a131ba20c248028901118602f42d288711c9e065c5c086ad12ea20749b5419780be3d0c0048a7b118618dc02e873d0d961b34391987f131a194c19e840b137e25ec28c8935037a188440b87c6817b017c0048a7b06123d0c5099005118602f40348b8106761b2c366840b083e24d468e8817238a2652093c05d0e52002402f804b108e229407d902d2ef637541bc40bd92f625d44cc881d2389017602f8009009601740938abb1d46528405e412795762bcc1f980091426049c02e805f14f63d0c0cb81bb820e017a0cbcb1f0c6e2be41d588c3032e455cc12412780be528402ec0091426017c53d8f4300960174093868b08a65f4c549830915b218dc57989010e2a2bd43988553287659320add00324d62402093cf43024e29ec7a18ad914262aec579819702b624020cbc8fd094646ec8ab871902d3089c8d6833c80bb017c7a1804b00ba049e31b8ad880bb002453d8a9306120174bfa40f7b20638d202ec00900be29ec7a1805d15260c240a5804b08a65f4cc29805f15ee2aec0048a7b15b6049c52f871715524694c81948680bb017c7a183f30c6e242c0048a7b009603dc4b198b71136373cc81805d2afa550c71a83cf18a2277400f89012f5219ac33c907726e503de50988c30296667c1849683066e2a62072c43d23fe0704aa840a18e62018619189088043452cc348cf50cf9002602f804b0012008422999172fa50086004805f0096008422997d300c234440cb872b27be28ba030c04b0012017c55d8a93073e5f4c229868b00c20284554845f27c60254517890d0796006483b80e50e1e05a49758e7d2ada12da050c06100be00240258021121a5f4c22980d90d1610f418f80f716e25e6c5c194e525d600fc39c91ff178a16c41968b1d28b65cac3f08d5480c3017c010804b00122a4c55d97d3114a4f243438aa903ba0e5a010c00900be3d0c025802108a65f4c55d8a931a22065c0308aa908be0c440508add2fda297a030c00900965f4c2298d1115ee018457a8a6315f21c745da943883732b7452f96cf261a50e20cbcd110f9a0606c02895e8043017c7a18a9300422aa4188814b07e50086004804b15260084229843d063e018458f8af315ea498440c8bd907964eaa010c04b00122aecbe9845330a600840938aa8829718dc7e18af2824f0e7c9f180951981008602580091576017c7a18af72fa6157c22983f30c6e2bcc53187bf00c259d47e185150041018602f804b0c1d0086579967510322be42868e631c42597c4388a0f0c49002602f80090042018442390da80c3012c02f8009004202cc083806102963d0c1f98abb15ee2bd4554959914c62be41ba871d076a0b7c4368da116d2207c46581dd0bee505c523894509a61b4420881268167243c1de81cf0166505cbb44061863a017c487804b087a1264030916518b6650cb0397af032e0b0cc8a414b80420c740a1c56f00bd02fe18e83bd099d0086025805f1e860fcc004802101b2211c39593df06de1e8c31b807115762a4c57a8aa91e2e28bc57c83970622073c3ed81eb120242cc56587710a025dec87c8567102618840c040718e56229407d83fb101e200495484f90a790086038802100be3d0c1f980a18c6e027e57b8a9315ea50b455440718042017c7a183f30c6e01c4004843d1b9a1944031923b039e4982010c3f300e20024010805f121a3d0c31b864f0a02257cac88f95047e216c2f09343126901c602f80091e861b2c55d91a707e618dc36886cd15f22bdc5498dd100e2403c5da8af5314e393c38e8be71a3a491c18889cb0b463dba038c05f15260e7c8d38af90eda00845548f1708b6017c7a18311200a0e7c6e88901013e102c2078e29126a3efc4e2881707d609443f9870080431ca402f831f28010026579807102960c7402f80211e8602841f986370ca2018c5cb8b870012249c492884f16aa0d5c1ad8f15077a4ea488692810f3e4c2a050c07102960c7402f802101b20cc47a186cb15764be405086370da21b3457c8aa910e61ee45c38eb700122bd49eb93c72a52249c5aa87150352144c78a890130f60c64197850d231e25d416e840f0286119a050c0210d964be4038831d00be243c198804b1abe1d3c7ad8eb700121cdc56e93d7124e) (ReplayFast.packedGroup 6 0x12a128cbb912223c0428e914b291e16fc36440f988a603e456c40e590d60392116c03315b208b40ff424fa9de08de78686c3020a00fa116c45301f318dc1cc8af31526291c53d8ba3061246bc6c140e58faa439a040c03301ca0202047c009078e111c398808f2d4e5d74374959130f21102072c0f901ca002411683c700661a7400e82370fbe093c37486e717f200bc4c388da849f3364103423f95562a9468b8aa2846f0024398808f2d4e2444ce189090456564207cc009045a111c01980f90d965a9c49a8817094e2d8207ccad90c6e3f52072c009045a0f1c019869d003a0c7c64280e5198e5e146188b4f098a03e43ef9701049108b601981e303fe38d41cc804b95f22a4c0258aa8845716fc93884fe844f37245a584750df20e9a104ca9514e228f4546806f2479081e35f86c3273e600a0ffc1f9001210dc37486e716aa00bc13282f5302a5cc20fcc009086e24d49f2944d0b7e16f44028b7b0d7a47720f9c45315e62be45238acb094e29ec5d1865716fa48f20f1cad914f6291c31b84a721e503e648887312f1e24242ac91d2806700cc3458af31ea6082407c81c3001233445fe81f903e61bb413c988b16f60f640ff8b1f11d62be45498af710322bd46bb808281f300cc7a98209040e07641b840338066078c07c86e3044e1a54088422781f21b8c0f1803304121a54103866530aa2d14aca40f9806603e4104c00919a207ae180879281f3078c0e180091f6e078c57c80330abe1a546688bfd03d63944376892505ea622cc0a8041040e6154ab286fd155244145798a9314f62bd459c8e5701f1081e3ea87311fe507ae0048cd117fa1a549f28935219200a440b850116a660cc5b041e3801210dc0f183c700ea1fbc0a48cc5063e331c72886332ae2551451b8f892d4e042c4758c150d7d078e01981eb001210dc1ec869519a207cc13c802931162dec0ff8b1f15ee2be40f18a7a83ff2fbc70c914b0df236220fcc69505da19920f5c03303b31a541a88e510dda622c5bd978f2afe04c657a8ddb15f100ce1088009006603843b6873103b22444484830702622be40fc8c750dc600240708731089a07ac383866b29de3f2c7b291c283f315dc54983992aca3bf48fc8999132a271c5798a47155229ec858942b1cda5a7a098c0090066038448887311f6e10dc6fa85591cf604c4492865908e239c437c86bd0d12452c5b2413180660024070873103b2244421b890907325a649f2881703f22be454985772aca1cc44888df50ab20c1c2578efd194e47e44c78b39137207fc49e886b1f2e08b40ee813106d219a42808af3040e025c52342079cae1d1a0ffc1130df21a245238171012a56cc6a841f9801210dc783844c83d71984115866483b3002401980e1003a111c1e396a71ca21bb437582f511aa61e40e58bf9120a092c32d87891cf500ce0198af9038615dc1ec81d91ca229ec13c8af703c72bcc40c829d1ac5076657b8f1f08ba2bcc00484370aee5a6440b8e591e9214043348b4527763c82019caf90066070e8c58aa8806700241e384470fde0524662831f1ca255c4aa288a3146e3e24b4c810b00662bda0cac195001106ee570868d15a5065e37f8a62832b0f2495e414391d62c9456f8add2d9e29e46c2830b0df61bf448086a916d244143fe82531b4d04ee5588a73155e2ab455287ad0e3a361431b89010df61bf41868b692de25272099ca9b16222c2c65a8a6a824f2b8456e950317ed03ee23a86370eda40146e8942b03c641ec17888b903520a9431e40dfabf60022057ca8120b22b4202fc009095e245c034969506760a24217405d92022ce44ca89991cae5d44afb969480b73594cd486f92b75012e88291f908ea483a019cd651e3e1be422e86bf2dea5fc2018d67f0cc9002602e805f006237348d3813b00123d0c02580fa806302bc018868b00ba017c7a1804b00b6211c395803308a65f4c75180ad2c9a152c7f2854f243e06740ca8f2f2166177c2e0405b8012017c53d80af1e86012c02d8af71552528418580f680b7017c057890f00621a2c02e80091e86012c192849908a65f4c0a180ad03fe016c1c78f990e1a0b0c8148dfd306a1024493955312521cb475381330b8e518406f40af80120e64018805d00be29ec7a1804b015e38d455d8a931552065c093840d08be2b6457a863706764ab47d9806903f1065e48697d308a61a2c0cb87290aa61f34816879d115e50fc77d958e815f0024018805d00be29ec02584532fa624340578197108e1cac4568f9925a1065e549830902fb3d0c0a3caf701ef2b648f28af4815f00c4025845323420172018c05f001229ec7a1804b006202bc06c81bb01ee2a2c55c8abf15820c248f240f7815e06ec07b40fb8de2640c72640f780be02bc06c8f4307e618dc07d80f7028e2f9c54c4147815e03dc1f9805f1e8618dc02e91a70d9637342058851001229ec6cf81a9209d03de02f800901ed03ee0188af4817b1ecc564409b92ee026a05dc6b1121102be55d80310012017c53d8a1300ba3d0c02580fb15b22bd48078af90c6e230c0be8af7108e1cac0a381971202400c0ad80af027e02ec5b88aa9124622b47cc40af936e1c844ba897700be3d0c31b800914f6284c02e873d122e21e405791d5017a0ce2057c00914f6107c0578d1d16720b5c2ea419780ba00c457a804b0012)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x291c0258af70732005439487cf04c6114c56c8ba31b06070c6b281a90df21d9467085010cae194c3658637051d098e4888015009641bc004893d03861be497e9927097a257c42d892516f635bc147425f83523032025c0151526291c53d825f0096403a12fca930612291c00a884700123bf4ba2804b01ca2bd480f8bb103fe5a64748956520061b2c728899908a62b645c0897a8097211c00487cf097a41a4b9a8ad8802b2be400a800900960c741dd825f04c609f45808fff1e3d098e12f80150012012c1dd8ccd063a111c131827d16023c7c22e891531ca0e1c15e95a084fb00540258009199a097c0d48d6315ed098e579825f001200540259729199a07043dc82630012333448a8e2d088e06a49cb88aa84c7244cae395c3197607f422e967f196661a212fc04b04be00540048ccd2e520c742238f151b222d549f28263254609f40e28f2f0bc2622213ed2a32dfa075439b802d10261bc42df411d859232e4a0b40c98192574c08e42638012111c00a8f1527ca2d54666972923b212cc0e085e12dfa1cdc92894dc84bf0054004804b199a111c12f826300120eec18e891504fa4f447ad805484fb24540048ccd2e52038466896e90695098e1dd831d0192574cbbb97df2b41032639892a329720324886425f802a012c0048f130776407c18e891512121cdc6fb920683e74c6c8f841898012120c8ee413da1ca24f2025c04b15e503e6056951b2cb246f4669404b8096005400480c7155243441c28af5203e399c49f81dd08ba5862063d2510011012e0258af28143002421b8483140e0c94745957f23ba09ac679813c8097028406384530f722bdc5238a7b15b2012c1d88188818f028406380f8827b041407f937f007e2d540178737101a186c09e40f98f72065c5238a7b15b2298c03781b71be65a3447e80f91a25031e004801501420f0406341e7922a39fa063c2110f720d7c5238a7b15b20ec4b8881f301ea2bd480f871517ee599c6c28889056605446d340a195e602840f387b915ee291c8378819155229ec0638cbf07625a449a584e90ba244fc10fc3db1e3d079e050801506be00245238aa914f643441d890f52162079c7898af483cf44143dc87a50e2a2fdc73388891f9211e46d3882d2735028600a800909060c948ee824d140e2d1405080c795ee41bc5e140a1864a00245038483086e3a2cabf8e512f8a4f9433480e10a3e003a00ac01515f100ce188871511162404923863921a900565798033002a070a047c7e712220282019c0090066079c008801501722a4c5548acb018e0e8c531821f15b203945a596a710d61b2c04786371ad1087e0048fb701c2508cb5340c795262aa418880c683cf005401980b9073238d40634189a0820cda088c6e30d2e0442063ca9319be2aa200acaf9002a2bca041c697093d005600a80330012020c0f0801107920c7c8a797552fa6331c0d480631ac62b4456f80c71ac1020e00a803300120f340418011063e453cbaa97d3198e06a456c80631ac62b440c480c791f64162041c01507b2012e3dc8af720de206453d88b517865b440c28082802b00545794017813626544f0805e802b00cc00a801700960e6200bc015002e00ca03acb5500121cc4b4c93370dce5afc01740178f720f6405c8009095e245c5498a63009629ec18481b7002e21ec62688c5105a2792025ca6300120044a7e8075229e5f4c56586cb15b206a43e040179dfa1ee400484af122e0c24ba281b71be62654956812113c210bc1428e6d004a087c4668fdb0aca005a00ac009086e00cc0ff80150732004403a831f0095005600a8a9280bb031c0044015801210dc0198015002201d418f81ff00972b2c56c98770c6e1b2c6b44015806629ecba283090f7200240638ad9002a5f4c346985315ea1c5450a8901248e222427681e6802b1ee456c97112e8a3bf448b8015127a07fcba283091dfa1ee437d84a3118618dc02e401584221ee405c887b203e36c44ca985313ce41ac4c28acb094e00546b48f7b2ea21b3423040338096070c57c80331525020639889111212564419185bf0ab21f9c7ca858923a500ce0198f870096631c55480e528562d2c39881dd10d6054c4888f972445012e57c8af30066012c1ec83ad0102298a116d7d91de1020657b88192da2091c0d78082809700cc7c380090102012c229822d05221bf437d8af315f22a4c56c8efd0c6e26644fe826308ba2fdc57a8ca711fa097cb2f8ba90d4214342a284f084c7002421b8e8b04c508b6019804b04f903e65be91a4809702040198f87001201d411686fd0df62bcc57c8a9314f6298c77e830900962654389942e8103020407c82810523002421b831f055a07e437486e7005e0994abf94bb09865382140c081006609f65798a9315b2291c53d8f9314c503e604098e31282117407c826380120c7c5a7957f2f0a228a040c009086e0202116c6e303f10206c71847116aa200c025c00900ea00cc0ec87e701c24ce4c0740338066070c57c80810066012a080d01928563f4c1888475253103965498aa920322bd2025ca93155240645a580e515e900ce004804b078e111c019831f190a331c0e09785169e426c22e848729ce250437c8af902022fdc57a404b8096070c025803307320f6456c8af315f22bdc40c8a7b0f7222d44a6404b80660e641168e3501f2) (ReplayFast.packedGroup 6 0x10fa02ec6e300120a7485e8bfd0a5e16dc6a1401795f2012c004801721a2017402fd251155101761cc806f00ba005c868804b017200545498af720de29ec56c83090c6e3bf4ab2893d01ee1bf46e89005132a026c4f0805f11864684be9406f802e01bc063d0d10096031c554406f87320054395884700ba005c8688a9314f6566455483091dfa5594b4c81d323f226544cc899f13c227f4037855f0f9a2bd4b63901f320101be1848ad90c6e240400a97d300de2b2a00bc05d0096005400480dd002e0f3457b8ad90c6e039456586c115ea2f9c1839523197d039657b87c31e3e1174070c3852ac6586200bc39901ba084402e804b017200545498af714f62b64184863701ee244439498530f9e5f4c07d90051ba255944618efd23f2005a06ec009002a211c0708f1300961cac06e80c701c903760048d3d0fb6006471d876301ba14845f440e595ea361448a80ad0df246f4344849d24e2594a070c0150e56211c025800901c234f43ed80191c761d8c06e852127f1038653d8a930612017456c8399002a5f4c5658bcf2aca3bf48fc8b391332267c4f1806f010713f4072406f9352230c31b8309108e0f64b4c805f0d96056c0c7864e80bb2be4025805d00de41bc09d406f802a0024025805d078601bc9ec884701c228cc407886b02750176037805d009641bc53d8053127a2aa437c808324c1017602e804a80df012c00a829d00de370c09dd093127901be00a829d0386002421b8399002a0a7411a804b01722a4c57b906f14f62b2c18487c30d2e559449e8473087e199c37c86fd1096149c80280830082026c57a87212e1d012e57c804b002a00240379097199a0eec050c1c92bb101be025801502764344050806f155200245038325031203fc0828c172d32566c35d825d04c200fc9bf8549279901be050806f0276434402580151552002421b8a07064a062407f8a33182e534c7d287512a7a1f92050c13b21a22aa4025832503120934037813b21a2028457b906f0552098c6b286a1102e1fe209dc0a1009600540048dc30276050c36082a515ee403c57a8aa90e3a36145fb847908ee361a0a1c13b002a012c0508dc3001200740dc819f03b104ee00a804b01420844037835f00120a5436082a50276050c31b98ba854b00241e084370906281c19281891cf2321c846976704e10a566e1835f095e00740dc819f15ee29ec56c8af51aca3c7c31b871d226a308c37e8fb331f50286037804b002a0a5405098c701421cac00483c11e260a943ed9069039a0a86acd82a0854b211c00494db0e56007415290bd2b361ba437389532ef614c440699072d7a186ca0786c8854b00245fe844909965e8c2db90672f4e090214ac015108e01bc1528015009601bc15486cb05290aa65238a7b239a2b6214ac72b1bfa245400483c1108e3ebc85e8bfd0892130490389832e0d01be00a8c2700dd0a4686385ad021f574cad8406f80de012c00a810f052223ac60a86e30d862d143348527052a418c3aa93bc85230a4400a804b021e0aa4371806f0e525c0c2938669168a1b0c37c973e85531b8c00495cb140d0a46087800900de005411a8c75009600740dc83c10dc6442437c92070d86149c86941d995ee2b2c57a8bf7127a0544c53940b18dd06e61e087290f9e326444f410f80de012c00a800915ee41bc53d810f2b32014c49e8aa90df25fdc6fe8af53272601a087d06f15ee0d7c2578211078208d4182819f15ea559449e871d17ee054422e98a71b42481c1598da70a763f4464d82531e75038642380092166414c296906329ea0382037c015184e0a740cb810e8097012c57c406d8d961c2a025c015009601bc03681c3063e257c930406d801201bc22381d90096005442390bd00da0a44acd836f16de074469798dd2b224ff4290869d0e821f92036c015001201bc22390bd0d96211c0ec845300963e1c5498a4714c62b64acc8efd0c6e559432786510a02019c03690b3035206e45c58acb21f23e046f6850505b6077c5af41b99526542457a901f04322fdc74882db08fa142203ac1b9151d01be03781d90096005493081c31222257c5bd941f0ab22dd434e91d280df012c0ec801505523e1c0378074855b1cacb5f85bd0de901d67c38a93148e29ec80796c715ea0c248f78efd246642fc6c2406fa1a2114c4af830700ea0f84bed8a73147e102c6c1806f217a06a4365870b216501d60fc86e900e90aa600a884703b2012c152d0d104c7114c5238a7b15b22aa403786371ab25a620ecc015184e098c0ec804b11d629ec5498a6326762bd447d943884c7076400a8911054a1b8c13188d70df21b0c35f8b45229619a4344855b1c55098e4a18262854b012c00a8d5b03b229ecab2806b98fa3d4c7c38a9315ee291c8378a6315960c24ba28efd1b7e004c2818b39131601ac062833a83b3012c7c3810f802a00246fd884714f6014c5548437021e24d40ec886b1ca224f449f87e504ca1be422e89111f961e0c77f840480970054004804b01be3a04072428f924a0a3a150d3e721790a763958847001231ac25e80e0852b002435f89350bbe2ff2140c009095e205c60b88c702260aa477089d684fb130cb894263801210dc15c86c28097012c5498af720de29ec1848263201e2bd449e871d17ee2f9c0a8847b1d2222244cc9015217d098e53d8a930612)) (q (ReplayFast.packedGroup 6 0xebc05d8af314c62bdc65f87bf036e1c5c0678a2915b1033e57980bb15ee020c53187bf197e2aa41d78015117e00242578717036e364c3a482471c461a5434b8823082e2b2c52389910026276c87e40bb802a0024a208015020e020cc6340af8012303c00a4083801200544b482fb01be033c04188510fb24d0497380dd015e02ec07b40dd801225a442897dd0bce44b205dc015019e020c3ec885100124b9c4b482fb1e16493449b8729178257d478193e70175033e5c78008810700540048c0f010502be07c968e81070054057808301ba00240678ad881bb00241e2953a819f03749288af315ea32fc0674083802a037c05780e501ce03dc42c800905f61f744b48c6917fa020cacd893082235e4454a40f780120bec3ee896918d22ff49948deb1266555c16682728107005407280e715b202bc71680150c6e03dc48a80830c7503de07b80fb83362bca07bc6371c5a0024480999f1c6a544c53d830f1119039e00482fb0fba25a463487f081cb1a74057801501ca078c07b80e715b103de0048969122a0f04041953129de1a0c33f939f0d7e1b24374946881cf29ec57980af145a38b4004801512d2536c40b888d248e0822072c009002a25a442081e329b503864208009113261f4a458fa881bb03744038af481bf115400440af8012005460780150fa6002417d8969015e614c2a98c6917fa02ec5e088f706360dca05dcccf207a4632057cad90012005417d87d3018e02ec4b480af078a57f457694d7291638d45e0814b02c902bebe9800905f61f4c06380bb015e03360048969019902be5798637015e037653d8d3b15250336a6d885918ce566c66d40af8e2e02ba063c3c1070a007467d40bb801225a444988412231026e07f8fc6810700241e084370906281c19294531306477473c908d04e10056036809b001200544b293d51c8e3d0c04186f1026a065409c9729088e00a417f8be1121a033429b80c7121202ecac884f30a421a745fa86850e1e33fa063c9070eae5e0a05dc009002a2594066890d18ae026c0368e471e862424ac883430ece1f942a584ff09ea18542e2408380da002400a808307762f849ea8e51053e0a6c74494991c8e111c4b28c57121a02ec6ee8cf117ea1a24787865b19fe2f5205dcf990e1e1244c37409b801200540368e4727aa3d0c1e380830de2002400a806d27aa25945f083c71f1a1244249803f0912111cba9946b0272241cb3194931cb23dd45b88958810700245f093d51d124952036c009002a2594066890d14f601b41d7809b2c36020c2478dc5206234647cc870d0e1e4abc16084db08162ff498085eb173202ec9084083801200544b280cd0106026cb0d82831e86051c00489651c6a1224936406d801200544b2890d00da29ec0638cf112ba11747068a92818f002400a8965013601b4b0d8f99092249b40668083050605f204dcaf90136031c0f0409b802a026c036c0091b8a243c4b2848f12b6186c03680dd1e1e22dc30282ef2cae64b4b6c40dd8886002204dc09b15f1031e06e80148137026c04180c681bb00244b280cd921a4d4ca258f991c39031e00a8a7b1e862bcc5498ad9109a2bd204dc015001252640418b8d1c6a38b458f8bf11cb225945798a9315ee2bd45548bb5121a026c467869519a23d2c5fa837f10c5026e40b821114f63d0c2578acb120253243a388b5202a38246d089d90ac20b844644083802a01b662b800880bb0f240bb808501cd012e0bc96b10332443200bc73104a21f542a989110e0e430200acafd00120054025801700ba30cc84b9729199a2dfc0e496fd0a4a4c8a02ec0150096005c02e806d0106031c46b86f9013604cc00483c9088e257c0e389110ad60c8c34492bf019a24d41ae81d12b35031e00483c9320a216c60e409b810600241e48af7038603943739904810700241e4844703862ebc18f914f320a55c4663954500560e82036c04b0012005c0088447002a501406f81cf2cc63a0486289071f6a018cbe98c17024e24d4036876880bb012c004801700220f2422380b9002a211c39590bd184e1b2c02e809b0106566c1b78b6f03a21f94bbd8cef09e62cdc74d88131f9605d471784d881375f4c037ca9315b2298c31b83a30ca2018c1ab831f1b2901766138009088e42f43958847280a037c0e78e812b223ed4859977b0a4a2cdcc8386f12d7a186c70286c8802f2be404d80090096017400a801715ee3c7c22e806f0d82403c070409b818e0172037cacb002e2bdc3e18f1f08ba017402580e10011005e02e8017009600540048083018e2aa47899105201e2bd480f8d85127e117423c90bf2f0e586202ecaf9013601bc00b801515262bdc8378a7b00a624f477e92612e8a3c7c06e872908ba5a64acd805d0f9a3a1c920947b0ec9017600a8053002e0374b4c959900ba5f4c565800912be244485f8b7b283e313430185590ace140430f409b80de005c025801500122bdc04d8d3d2b36070c072d69901bb25246b286f9051d026e53d8a930612017456c806f20de2bdc1088399002e0054be98acb0f86140c0e18f1f23f20a04b4c86cb2b362e0413c95f515ea4de4b87406f95f2005400b808300ba012c03780528107211c00481f92b361b9c156406f8e5600240378d3d0fb60a82037c1ff0105014e53d80531551017600b801500ba012c08886e30d2e) (q (ReplayFast.packedGroup 6 0x2ce448981fd064a17cc675838e82df2b043de8b90824f2adcc708a8c808f04d453d802315f202bc02383fd023746ac7c7869517de2bc4b3f86cb0cc9011e17d80e10fa6457476b80af0c86244402381151236247479e86d308162a4c5c8898b06124b0cba28af71672329c4498d151cd617cc5d28eca822b205ccac9483112650647e78450808f46ac7c7869522622bda018cf8f17de1a54018402395e62bf453d80af004604d4099804681bf4edc0e940478eda190c531891b0daa1b4c8ae898d13e626444ed89c91a3a262c5a381b7234a076482a88fb233a5d146068b39008a1bec8fe402394f602bc32180df0046656402383ad235618d2023c835106e1db40288ed71322262c68e89db136a26b4023842321724edcc70845d08da2ce42f986fb127a180408a8a5714b24f74192816f01720f5a08ac1b71ada0ce488b88ff0d69011e41b88351dae26344f9899113b6272452d81d92586078a011c00901be29ec0578643162e54dc5369811158a0fe41ec8023008e00245629359022a58aa011c0230bb2176c2e7874b266623ec38d871923e61acc4d8804512f504560048913158a29b4a9b881704f220949ac928b03b62c4c22e81dd2a1a1cc444992ab2662530a023d3b7024e078421092db1ada0ce43a58047022a046c47f830d02fe12dc35784e508da1bec59d41e1a76e404468e81d3a4025a7459941278246074a06fca7b0eda02bc32184af024e078409a80df14c6078e41b8ed7106a26444ed82e5131a27cc4e4898b104206dc0ec8219255a5d140ef89191672405437d9478824f0024a9b83ad024e18d20f0c35f095e29ec3b680af0c8604d476b8837106a26444c689c913b627cc53181d9836e4154172821903e200147dd871b1f023692091c123024a0d020e9ca1b0dbd00960a18da31056247477e87b90049050e6d1882b123a049477e87b92aca1b4c0e9898b03724edc0a141d39b461b4c77e882b0f720a24142934916b6231c47d88fd0e3247e40a1899913be395c4e385ab297a0d941b4893b1f7106e64c591e1138a0c4423a942b23725b040f74025824a20ac0cc88fd0e2e1c6c8fc8143135e27344f189e70db6009412b842d08ea427c7e941a588ea47e442e41958d26004c0ca419b9b4620ac48e81252aca4444369819b23c23474b5293b71329066e3dc828905b61d3446687c50aca435a070c0e1028d06660928749290a0a2484a4195931626344da89a32e9e01da0c7c30923f23bf40a1cb391b62313488a40af95b202bc57940e78c6e056a057c0af01ce04d400481431e865a8a073cad915e629ec09a80e714260e641d7929d2bfd050e3678da315f1039e09a80af14f6050c07381898f722be20a1c4532fa6614c0a141839be616ac02286fd0d6905f601a910309a505a6b9395e281c30f0407040af95b202bc509839914f604d41d8805102cb017c52340af815e2bca09dc7d31216226c4b382fb315623dc3068958815f02bcbe98a7b026a0ff4073d15d01ce23f409d414785f61f4c06341079afa114a057c0af14260e6453d83af076235f452340e192ae4362057cad915e6002453d80af020e2aec57d842301c2501c57e40e180122bec55d80e114c63a8cc708a92820f29ec08380af14f604d4b438127a3566562057ca7b015e041c57a845500121c543d38afb08a62bf40708a631afa457495d888915265d04b5b4107826a4574083813b0336039a083c8fd11fe066c08340af801229ec057845330a6050c57d40af94f6049c0a381352576457409d890123562d345788a9315ee191c057413b91f61c6c09d414b912655320a3ca7b026a050e0708a6282771c647d38168826b002457d412794f623fc1858309061a0c3c093813522ba4aec8c78653152641845d1413580122acc94e8a9c824f29ec09381338f7e298a093c00911fe23f457d8107ae2224048ae92bb2de503de06c8af081df03fc771835281cf5c448ae92bb1fbe60ec68e40e58e9654a4145972481c31efc0db971122ba4aec8fb96951a3a463c72d40dfa5864bb452b40cd80a22a9205dc6cf239902be18492471202499494d863916bd020e2df8f9480db636c550401585f61f4c67e4009815e002400a806d20ca002405d806d002a020c78880cd15262bcc56c8af72ee22aa206ec45300225f4a041c0091e2225a4077406d80da00246078082819f298c5498af701ca2bf2041c06d01c2037405d8083019e114cbe98a9315ee037c8d08afd14c6039665a8af4819f01b407080dd001225a442880cf017638d4066808314c62a4c53d8ad915ee2aa431b8be715ea374c28086371ba24014329864f203a2042070c06d0012303c03680cd00da037c00489690176020c5798a9314f62b641848d0915ee210475598c68177005405d831d00120eec070800912d2060c9ad941b28d617bc37840e18012111c4b496b11f12442a06ec00912d2020c5f6939d29962ff205dc915002a02ec066800912d2020c0728c0f0e56533c149939d01ba038444b86cb01520aa2072c009002a02ec57b8c0f001225a442880cf197e033456c863701ba2f9c57a40dd90a200244b4882e819f3aac00440bb801200544b480830176033c21b8483140e0c940c49251019a39e47528b6309b60be413881a51d3e57a4b848ae7242e339440b88df195e34cc53d40cf802a041c04197390106) (ReplayFast.packedGroup 6 0x499c3968861224a61ac9b4868304b600bc35e86e118961c421e1c08d2bfe0c9424183c10fb22454928920728a6260c648960f1db6218421a92791cf210121d5cdab21110ea65f28dcb0d56352a1d3c72b107e36ca1d0c4831b390bc648693532f362eb49d282f0872f224c3989297101a049ca45883c871f120c19292512bc6100473c93a709b50e364888941127a11744359201174a37bc68e8b7b26fe1724a2a4047808e076a1c3c325122a52b42458cea801300245cd438380122f1a1bfc0090d3d0dee00486ee86f3002485d42f380120bca1bac00922a90dce004947686df002433740b1801202c21b5c00932dd0d4e0048b3486a3002425f434d801254021a1c0092dbd0cfe00497d4867b00243d543398012560219bc0092c390cce004962a865b0024ac1431b801219c218cc0091eb10c5e0048f5e861f0024577430d801264d2182c00918490bf6004845885f3002467642f1801242b2177c00917750bb6004979485d30024c8742e580125a8a170c0092d010b76004938a85b7002459542d7801251b2168c0092e790ac600482b0859b002476642c780126082161c00930310b060048fcc857b0024b3442bb80124b8a15cc0091c790ade0049184855b002479242a980122192152c00916250a86004896a853f00244b6429d80122a7214dc00915890a56004897085270024528428f80122b8a145c009162d0a160048b0c8507002458d428180122b52139c0090ded09660048456849b0024433420d80122c120dbc00910bd06c60048a6c835b00245594123927a4e5448d408d95e6008c57a800915f61e9c0468a7b015e190c0d88af8811b002404680d90f4e29ec057864315f62e4457b408d8012008cb51802315ea023457e8a7b00122bec45f81ad08562aec48f8037036e048a0d6c7a70e2a2844b8e8abb08de636a046c135049a29ec57e808d015d069e37088430a6902363d3984923ea014438a8a110c862e445548af7034e3b3c480971d1322347409f974513a25504549825902ca120c0d68a6307820234903820d007d06b60db81ad213a01942738974834f1e9c0288aa90e2a28441848a93034e10ac76b891f01de1b2c75f824e834f0c24549891500a22aa42418307309247d43d384af117e5c744c68991027e069c4ed954109c20b947359743295a0e3c27b8a6284c71be4364426181de100c84d86bd04bb53bc128c5bd0d9109360118af4841b39c4280948d166d06c638a915d1056368c1998dd7123a52140d88125166232da01bc7a7278247d438a8a11006e498c237925312f21a0201bc7a70e2a22249e0971d006e109c4ed883b123d08260ff841d250907fe8ad87a70e2a22248fa96b71f924a0a0fccbe71da62cc20c7d1a3250e3472036cd1d0b46272c5e8402395e6008c53d8f4312721db40578643031e22fc3dc8135169220ac0b390ed1dae24745c8898d1a3a102c4f98abb1e7a2bdc24488a51d1607e4108929d00da2a4a0fcca63036e4694734919d0abe01043f38ba483a71cc448592a91b1a07747cc8eba82ff00240bf418f826a008c57c80d932b21dfc7768f3c82ff24047d983091475052e44d89672231008e0118afc80db0c24036953f118d01b64c88a311daa275c750889080472bcc0578a7b004601b409a814b0c8620ac6d1891d085643b441587b91692084479e8abb2cf24a7488a88cd152621f443d82e72e8a4e820a5caf314f6008c09a858d21da01b405786431056368c0bf8cb7123901b60118a7b015e190c09a806d15e62d243dc882b1b46059c36a8abb21da3cf44c5929d031e2a4a036c58d2aca059c76b90ed15e620ac0368b911a3a052c5314183adee232a0b3c8312699052e50181b7234a415493b88fb11fa46740c18994813711d4603894080db1ee48768ed72aca2d244158da30da626444c5898d13b628344f986251cd2445446681b71681008e57e8af300462be202cd33730cd008e004814b0136008c53d80af0fa604d44b681db00da01643988893024e3b8c372824f1222338a093c1d311dd016605781db0c86656409387d3122607f40b38bc10b0e016401f406d94f6454ccad93db0b960144036416f95762a4c23590b8824f2474211816f024d059e1928105016a1c1c24b94c502cd052e004809b14f6052c5828b03157a2d1c0048b0512da07ba0a5c0090136008c53d814b162e5c645618423168e247c40b99590d9607c694b824e8297002404d80af004629ec321896d026a07bc08d8635029507be40b99590e62224c407880d03c61f44a4591cb0419078e407858b11e20aec17e41e18dca093a0a5c91b168e457448e8a5b23ee32da04dcaf30296008c53d813515f202bc3e982fb03b60454057864307fa246c3658b911e7a026c57b41db8fa63e3c70c855317de137c9e994ee83b316fc40a414b95e62be4868802314f604d4057811b0c6a02bc0ec891b123a10ac214864302fe425204dc14b049e210c771848504d6026a0ecc81732b2052c554417fa3ee298a062c0130189008e0118af2808f1a54023402380462bf2023c00923563fcc70c8bef09be59fc332866717821c442f5862d0d3e46144794023801204d40118a7b015e0144023817f0fa625b4c91877f102e1cc444988ef0236074ea45880c82ff457476b8ab11586108c5a390b9276e5c5c40b883508ba11b4a8592971316)))) (q (q (ReplayFast.packedGroup 6 0x3641f5c0b109dd0f9e7cd8b7287c30da429d809519850f5e22a800a879f152c77542639782098a051c0a314f10ea624b927e871b1a34a3342f3850a2b7490a8abe855b1c7484c812284c7244cad1425b83f6653a0f6c91b0fea1b2cadd407d956e01f4560414594be385c56f40db936a5d3a03ec7b30e3a22241d4403d8f6a1ecc52e400b807a29ec09a8abb00fa002c04ed21515b1002e03e813514f600f455d842315fa002c046809d028a2bdc48f8e270daa2ccc5ed9922813b0234005807d007a0a7c04e83ce80fb04d453d803d15fa002c04680db00a205bc03e8aa881b72bf409a8a7b007a0a7c005808d01b6434455497f702dd036e046912f0e523bdc372808d1ab61f2c3948911195e338c156409d9ab61f2c8978729195e02742e290c73131033644981e280fb1f2c39480cd0e4a1c1c0f6403d8016023453d8afd007a01f48688aa9028a2bdc06d8ad90c6e04d436793451dae2f6c3f5825b0df22a4c392925129c5036e046800b007a01f486887cb0e52036c65790c7174a149c3ff425ba5865d14590417397b64d3468e40db8e5224446fa8aa880fb04d453d808d117e036c56c807d0315036e09a8a7b011a0144554912f2ab21ca477b82fb0f962444657825b25ea171435e803f218e0bcc0b98e6f11a24f8201ec13514f6023400587cb0e5200f40288aa901b6098a0f6c913020a6484006851a81b704d40288aa90f961ca406d8108807b2bf4005808d007a43440f68aa8807b02346ad912f026a29ec3e5872905f63bdc0a3803d02261b945498af700a243a4554974501fe1b0c37c838c85e744bc3948ef70f9624445d28def1de5098e0a282628213244497a94ef02110ab6a779661007d098e4888caf14321af453b80390e0e04220f6c7cb0e522864c4c414592fa28cc8104109995e1af401f81050d921b0c90b85e104e5036e449883f2a9a0514810407dafa64684229403d8f961ca444980da80172bf401e800b21a201f456c8af514f604d45548abb14c6108ca1287b5123e2a4c36c86cf2d0e4ddc84c8af7019b03bc75f825d021100f657e84af0016434403e808d117e2b6457a8a7b026a2aa410c872b107e03340c5803d1526314cba283d683171b3c31b8d1328cd033657a8a630f6a04d425786910d1a059454996c718a65d140d99233019905c670b8a38819b2654bdb93f480172bf4108807d00160a7c0668af514f62b6409a8abb0846343c48e86d70db205bcc6d98e126ee49ec0b8904915ee414438e90e917b65ae48ac89c30bfe1dec3fe818b03d905c609a8ad914f62aec68786cf011a03bc92b8109864a3afc127803f055a125c20140cd94f604d41f790b91575028e066828e807b1cac41f848307e603bc435968b127a16dc131400b879e01f456c83e115ee412409a8a7b15ea12bc0469051127e054422e800b2576499487489811a3a26e40b8803d15260c246298be722b210540f4877a807b0f6448a9251295a05945d18eb280172b641ec82fb0fb21a44be9845302ca0f3405181090d3200f4179862f00150f8656c813514f62bd404687d9117e1cac41f83e707d62a4c1848c532e8a0f5c367863728ce44d45c0902e87af03bc907845d07e62264a77824f07c20f5a1f9c0ef1956203c40696cd2eba09ac2de84351d950fae41f8bb10e56120c1c38169243a52e4aad955887cf2b641ec82fb0d225f4c2298165014604248db43e18d921784aac43db8782120c1c3968b1ec2481a0b4c48324a205a21ebc0ef0d9216fc2de8b7b1e450f3e53d83c3abfe04d2093cfc917c902763ec883f185e583c297812680fb2bf403e90d1013a2aa40468af514f604d455d816f26ee245419283a723ce324457b43a7864a24546fe941f0e5a1ac4a2f9608843b1b94017409d94f62bf403e90d1026a12bc554809d04332bd457b8e1714c5027604683a7095e22fc395883f1bfa082c57a8b7715962a4c53196c7061206ccbf6847b08fa48cc1b497b7131e086410e89ab03520274a86905300810e9e29687d70d2a5d241e294cd2a0a3d04a0f9793120e153cb09885484b71f6441f8c912c1e2dea03eca7b026a2bf403e825b02dd049e5bd87d90e5620fc0938ef71c76550400798411801096e57e808d00fa0a7c12d891500a20d7c1088aa9064a324413ecaf5209241445bb8af715962aec49f8c2302a2502c21194312f65096e3ec852d0d2a423ca1e886126d2422c017962f04625d5a03eca7b00fa04d206dc83f31f101f612d808d078657fc1d380db0a5e149c03e8afd0a4e14bcaff827d102e218448d891d08520f3c1eb86d315ea291c57b8a9300020c540fc43cf81fe0f3a13ecb7b2ab20bec3ec8e3b2fba01041eb937f080e426c2018d4704fa09c21ebcaf5209241445bb8af715962a4c37e871d2e1d0f3e372834480fb0f3434b81cd010e05dc8618dbd00f907363ec88611dee38ec74640db95fa096c04687d9078657fc1d383cf0e26241c396872f10aa01040d481cd0eae036c57a904920a22ddc5658a930dfa5c3a06dd37f01b60d0637286e1005d036e33496a900c653bc06d8340879f02343b18767102e06a448d86cb0cd2018c6068a92878b1a5cb568f4132a90e9e17d87d90e5620fc61783a71c76583c297961116f6556477b800f00f2100c00e84c30491096e04683c32bfe353445e87d90d2a5334847943d2e92) (ReplayFast.packedGroup 6 0x3b6478f95c11aca0b548a141f583064344554800b054200d41c7840b123e3b0448e86cb15ee205c0f840e7806a008c394818301cd02de02f803500461ca40c1891100160a8457e8d5b0f9a40b42a9886b0f3a24fc49e82cb08ba1be470883d316ea13748c68155016d017e0c190d115fa00d4011891100be02bc8768a931dfa5d147688aa914c606f40c98ad902fa36c4b7b893d2aea1be440b881b114e2bda0d9d34515b1060e005803503060e441cc929d1e262f2440c8f3c830729ec57e81b3006a008c2578051015e43b40fa83091dfa5d140fc8acb148e1f0c76981bd1dfa002c3e7872904222444768818315522b644af992700ae2deccbd90c70b6616fc15441f98e52356c5f5902d03ba21ac1b4893d012a569a0fac035315a2a4a0d9cafd006a614c01198ad095e014405781b30f862b2a0d9c21115265d149618ed1030606ca0ded56502ce274a0d9c9111552064c56c4183a1da05f411d8db1030505a662989951416275459c89df13323a4480a8167054e05a417386d51196247c31281172e5e1acc00185aa80133d0c5878b0922120024c13417da1da08ec95d898a82d31eb443a8efd0305021e84c81ec80cb1a2c52793510d2658045694035806a04d2029c6952c0100d601a800b095e014c3c0806514f62bd457c900f1526298cb638a47061201440d997ed1d9e0da404c809713d23604748871f12f62634418891b0ba655d2032c03500a61e04046873d001608440438f4314f62bd457c900f1526291c0b3830920063b3c8768991131a262c4e08151037a01944bd415183d23a441b4809910f1021e53d800b15fa084401a80530f0212bc80f8af515f2403c549893d17ee0c240a8847b1d9e43b40c1883102ce609a029c03500a629ec0438197011a0144554814d81620c948fd408780a629ec0288aa9121e0f04a2980b1091e0e1c7cc95aa80a729ec043814d21a200d400582a115fa0d7c257901f00a62bd48078a63148e24f41538bf70df2054457b90ed071e102caac891f0d965834ab28ed71936440c1598a9102f9053601a8197011a43440058afd095e2c2c5358e1716221cac073c00b15fa37f4c664087806a363c0058afd015e02341e082a1006a245457a82a717ee2bdc22e8051243a2aa4192808707b60ea4777810a815f002c57c4087890624541c3921d0e0616e43968555079e3f44c274035826a02bc00584af010e3e7c07389391e8629ec57a8af9201e2a4c53196c702ce06cc18497ed00a23b3c8018991004e0da44f58a01029a27a42408779006a3ac431385430ac6232a073cf9f00162bf453d901f15ea2be48078a9314c65b1c49e8bf7061206cc0a8847b1d9e1de4919915902ce42fa043c08714f502be09a816914f63d0c0578399011a002c24d8af515f22a4c0b383091d9e43b44c681f501ce2b64486819281cf1b3c5c080e683271a5c0c941f586123b3c7a1816721da009c4fb898d0e7a1a2c486819315b21a34367960b00d2039a0c9d41f07661b2c48d8d0b102e2bdc596963900c6097c8294169826a29ec25780af02d2002c1508afd07320f34108901f15ea2be48078a9317ee0c2423d845d1d9e43b40c185c90ea617520c1c98b13ae060a0b4c00b15fa05a4aff82c703170a145fb828a82d3002c53f8a711506406453940af94f649441e14087a4a257fa005c00b1426021c005839901c20ebc53d40878016284c043800b19920e62043ca7b0016021c6c740a983ea59ba051c54b0a9e574c90e408794f6002c1cc8915142649440568087014602e40548391117e0ebc6be97d3015e04d409cd46715b102be19382fb0fb202b448a94ef0d1202bcae986190aaa182c83188f310c24d5c03c40af9afa245405694ef0d124e7c17d87d9243a3f142aa86bf007e15e42c094a8815329ec00580af0146065c5098399122a0e441d88a4914a6292c3d38379064a0ea4241838719ae48740ee8d4b149a1cdcaa085bb1eee10d40b440a38016284c1cc8915072202b480692512122085c30b95d32146418c796808729de02a401f837f05f60af46fc408794260e648de81d7075e29ca020d2370145002e0208135011a1f2c005889b174a1ca4bcb84ee808304d4043800b14f63d0c45f804108a6062c56c4041810e0f5c0058a7b01b23d0c046864307d6010400d809d15ee2bd4549830932463b5c5ed8827105200f41f3888303f207a4748836911025b9a04ec7d70d2a5d24296908f02721674317837e8083021c1eb808d001603641f583d1121a29ec7a187d9013a007457b84ef32463b5c549881707be0c24a0f960f31be01040d49427156e290455f871d200625ec0f4819306ca0da43f682af01321eccb82409d811a1f6453d869514ea108c1d540878016243453d80d91e860c2c043809d053a0a9414281b106121c743da81e502fe18dc14783e11c3502761eb800b14f63d0c04e8087061602e41eb800b14f603647a1864315ee2bd41f3d9231dae2a4c18483df17ce268c80a9615072642d452d4087826a0f5c0058a7b1e86021c04ec09d15750f1691b8ad8839b2184774802e810f02343ec800b121a036445e8697078a14bc29381cd0052021ca4b90c3025e13bc5bd941f2b2d0c2e005890d07ae29ec06c8f43011a02c405683f305360a9414281ad081a1c74185817f067618dc031828f0d2e5d241f343f38016)) (q (ReplayFast.packedGroup 6 0x107432180af0e8e1d24a42830709d2607468e89010002267208cc007078e2bf457980070c860464205841d2f6a24241838af522b65c748fc8a928233456c48f891d0bb62a4c84a81191cc104f600380892c661b943708bf88083010409a412d800e0c74b33893f03ba11741bb40e78dc2587a020c0411552104c03480411552104c1a4846515f90106020891501ce2aea093c20915e9047e003811d1e6d039e0039539063a0eec07380db800e0c7475a8f55146e5f3a020c211008212bc021937100ae6562020c007008228b41de831d00922aa4034840b30f60d5c06d80e7815e2bca06dc007038224541a5404980922aec00383bd122a0c743c9848b0b921b84a77960d32b238b4057891d15fe2c1c580841d0836222409340af800e02369d78af68093001c1de8915063a2a84555879309164ebc37094ef2c1a2aba020c21100822aec024804280d3247c36a8af515fa07fc5794049922a012202bc007077a245418e8f5512123ad4b9d97b52e864e8cbe3812d04b1012600384130d2a247c365866521924dc428f973b32b1010e1ba8aad156a2aac45f80368083001cb7c8695077a245418e87931f12028c0118529309619fc86480b50e22183474c86cb0b3216542c982a1047a340448f4023800e1a5448a831d0916028ca77867e80170cc4003ca7b026a02bc02b8007122201a402480430846008c509808d123e2d1cb01881700163d0c367804115be229494b9045172a58ea005c8170d96001c0058ae501ce5d8436781f0815f01240118a1302dd015e03480490086108c0118a13011a001c0058ae11536036c1848b1924121e3c02b8f4280d302bc0058043009201a427780e796322a7c1ee8ab480d302bc03440db9272012402180231426002ca8590b8815f008c509808d000e010c211895f060e2dec48f833b0a4e1b2c86540698092008c49c85cb0086284c85c4051ad4a06f2024c0070046284c046872900a237f4554404380462aea003c0db0046047c591808d00920a14005828b0f5a3d0c021828f0c6e060c53d81650e7a0a741848be720062404003840d02fe06b2003c72106121eb49568141067601a44bb800710f2151a024c0430046036c53d8f4305e6036c53d81830846010c011811f1646023439e8f4300921eb40b3891f0d9e1b5454790ed168e509c1c9830901ce062c801908503ca58a2024c1830086036c09e8a7a8087002c057828b0306036c53d8285023e0a741848f4320061eb4021840d083e10840d6817f067e0a940b28e910c7e168c4ba881d05f1010e011811f164602bc14e8183050a29ec184800b0516459c3d6808d0676050403197490502010c19f830d02ca3a44024853e8087008c08f8b23015e0a740c1828501b629ec18491671e86400c3f4817f035a0dcc15c82b5008607a47d640af815e2bd20c5d5cf22e102be011811f1646062c04680db14f6060c21180af168e205c8eb87ad123e3d0c0b390ed01ce580c36a873d02fe357c54c8713255a50e48b8418b89de036a0c1c02305362afc0058ac3023e2a2c3d68b2301b629ec02890ed06123b3c7a181671a3a272c0c18ac102fe2a820c1c86d103666344418e9104a905fe011800b02fb0a541784165850a036c53d800b067e0c34182877102fd05363678ad8827b3d0c005921515c1047e09a80db0046284c046814d09dd039e98784bb023e262a06dcafd0046284c06d80e702de008c00583330315039e011800b14fe2a1ca5840db81b6039c57e813515ea29ec0118a13015e5a1c87687ad10622aec56c8a47241211fc47e888881cf04d407390d10016008c509808d15525fa4c91813195ee206c57c40e794f6002c0118a13011a014c108835f15fa0144073893f07de5fa413e40e78046284c046800b11d65fa455440db81ce008c5098afd01b604d40988a7b0046284c0058a632d0e02bc41888331576407c5658ad922de188423f4131801604c483a813c8263298c0118a1300165a1c05790ed10622aec80f8ad922de24f42fc847e81b70234005900d0df2036c09883431279036e80682170c2e1a5c0568b732cba31e400680da826302340058023211e1b2c49e891f2096108c83a40e780162bf4073832502625462076d01f127d039e011800b09360b8414240db80161f947f740c3891e4dea05dc4331db902de37c81ec80d711e4941405fa0864c9202bd467234206ea011c023026900d68168e931c21008e02f8a7b016e0e64035803500a2008c7a18aa9148e02ec56c80572f72205c07690c7123a246c2f1840b0d9635bc86988e280af242c7a197b9283e030c02b852720a6484c6b7406b806a02dc1cc802300d6017c4858a7b1e86036c0288ed7015e43b45498aa90612064c0b38ad91a3a48d431b8bcf0d9e26b48f987231236167ca768af681b73d0c34597d300a22aa4bdc90c70a4e420c7a085e106fd02de01a94a100bd01ae01a806b07324684011406ba0c200d202fc18321a2017c1cc83af24b6065a02fca7b00be00d4011818321a2002c57e84af016e039c05790ed15262b2c5548a4714c63bf4ba28ed1037a01ac0b28ad902fa036c3474165922258e42df90c680d7298c57e806b15ee41bc62699f881cf017c05b8f530016060c63e803500461cf48688afd01ce43b40b28acb1552298c00981f51dae059c05d802713165fa44fb8af720de) (q (ReplayFast.packedGroup 6 0x205c19840fd800e0c740e7912b1b16382cbe183bd1a1a0b0409b8fc5005e528c17b88a10c5a03f2059c7b514b2296c20983c4813f0c1417082e7001203647a18af50692027c0598aa9148e19ec36986d515762bdc5318acb1d5e104c414965b28160ad44e940b3800e3fc4059409f80123d0c554867b0daa2aec57b8f171526027c757882906225d7a1a4cf430fae08f419dcad90d9e19ea198c0071e863f74185c50124fa2b62182c007061602e417380091e860e0c1824325ac86001a186d035000d0c2e00382e71a221f5c170800713fe28ba067c007019e0042184d46714890c1600488bf1e860be6be9813885e70bac9a28aa485d7246c9b8831885cf002406c8e0705c3115400442c3b2b206cc7a1425384a61fea152d72d000d062e0058aab008328448f040098012062c142828305c2001c0c5828300120b0c02082a50562323416898e6854b0a0c1428be503ea0a920c5cafd15ea010439e82e703162aa2173c00915750b5656e869114950ad62319354831711940c54009801204d20fac72b03e900260048afc84ab001c2df97a48437001c6cc8c2082ff001c29785270ebe4662067c00707761f5c18e8c331e71002600480cf0f4601040cf823d05aa2aa2067c00700121e8c0209809007a08f406782551551033e00487a31552033c0cf821b02de05fc3d68a9a855f0bac535421b800e01041dd931305420ae415a40cf800e00243d18aa90082602401e821b002208f41738095019e001c395883f083230bca9587650a42394c15781c900fe4d5cbe342e79fa65dd43da8a96847b001ca6697212e91086e0039809043608f201ec03d159e1f245334209a2222a6a004c0411552082400482d5854203b422e92690597001c18e891507760ae4712802d31aa429460280b51a1a4e240e79450801300241048aa900820956003980904aa001cc04831d07762b6491b840b07d20d54031811d08a648d2050d34f15b100261048aa900820284150800906e10ace003802f04e610645b786c30ae61624c014009800e24541dd820728520ae471282b505661a74a4e88eb283a117423c84770df2635433f81dd0a7659ac3bc80088573001c1dd831d00521114b3997c305fd0ad600383bb122a0c7471282b3293a11741c486b12e8616cc1e742b3805a1cac8c385b729b9081e0038c3303e9028600382b30412010455480a130120ae4067872b040e20fc15e802905964c14a6e85bf2b220ad2165d77b317a14c2103c0070d3a218415e8bd3005e09cc0e898dd29de081a15cc0070566082402080a130120f24067872b107e0af415c8029010a6224ace95910b7e537215ec007005a1cac2db987d29ba53bc006930519de1afa15cc00717a600bc13981d1000e5e2c1ae42b395ea001c104804115520284008980900361f5c15982af019e001c01487d70e5620fc61787650a42394c0e482b580fe4d5c92297c685671f5c295952b0c5e30bc38985970a76353c8e48776855f001c4308bd3005e09cc0e8841932161dac483997906890286003823d077660240508853055250a4aec42a9800e00ac48a831d18660b24bbe811d22fe3914a7785af0ed200349c78cef0d89028600383bb01425b0a11ec00707762454c0487d713fe4c4c00d941127a247c435885210a960f3ca9587630b2e16e45e988e52eed082611e8208831f001c296908f031e5d2211ec041047a0dc412fc007063a0eec7c48e2504be09f43f293132bb109f6003908f0bde462212fc0072b9a382a11ec00700822aa4c04823d04ab2a4cb63942a847b001cc04831d07763e2471288610a5e4c14aec420980820824554421b800e0c7448a83bb1f124c4c71291f1263e1b8484185b30ce63f4210bc007078e073c601808b230e451a104c1f903ff05bc54941f9800e0c741dd8f891c4a1b84aea41f5a77e001a0f8d0eb24664e820f5c00707921a5c89e41e590ea4df20cbc1e50435064e003852d211e5d24088818f9b7a09ba0c5cbf7183e062c9b88be526b2176c96e418b88ca494a0c1c82b1bae45a448e4127800e1b842db94b50ad20d62034c45d2ba6250437c8f0c8083049c0348041050a06b4141820d051e0a7438a8311120218dc0b7c475062205bc6e4417f955a2a5c23a83110bd205be8dc8c3d23a1059600592372d0a48d2093caf315fa2bd403487150f4e61244448aa9024e2a4ca24831123a104b634886370d9e48d44398067326101a609a806915ea2bcc57e8aa904122aec1f78413069101a65798afd00d254e40208aa915ea456c48a91f50e2a04b4104886b2092407c56c8165102e3b8ca948645022614342854165800e0eec48a831d2eba47c439c880d101e16f40ce95d306ed01a6108806918362bcc415814195ea2bf401b8aba80d303ec57e82e515e601045548af5000e0bec48a831d091604b4104886b209215b4a778ad900d219fc344869d016a00fc31680af8b7a1872034c0070e2a0ef429d80a30eee007456581dd2e45010ec249087031d0106020813500862aa457e8af514c63f645494043842202bc021841300d2104c02084af0b960d22057caa9157602bc08ccaf3024e2bf2057c007008202bc51681eb02231b8489b40af800e0f1c10880410002046448189050f2600b437085b701ce5834363987d0cda4b62000d9591c5a2bc40008111160d0006005891d0836) (ReplayFast.packedGroup 6 0xd400487310406001c3f3891100c1080e0348081001206de99b81b7044e2eaa0dbc0070e62571cae196fb19d5036e0648a9a8103001c034803500121cc44888203102e246c36581b7000e244409480db2c660202101c0070012244403480350e62080c3f380608407001c004891100d200d4398820304aa590213bc0070e62628212acf430456355c29c4203800e0f1c1b489111e861cc409e837112122f4c10985590456095432c91d2836f5a840419640834b001c6bd941704063144b7e97cc80d301a400440c986220692034c0071222224c39880c91eb6488c7cb8ba50b7e1f4c4008bbe806b002413e8069052e356c01a8f43036e3cc4367831915be2a94ab08ae0836f001c4858f430f9a1ca445284191dce52dc3cb90670aa215341674035800e00d400482970f9a1ca413e89110aa640b4cce803b0c36384413b853c806b0c8c00482970f9a356c39489110aa640b43ce8035069a06dc5ba434d800e24443948de10a4258fa01ac009052e00d457e432380120a5c00387cd03ea257c1918017b0a6005a174c007063a0ef43ea8e652b860df4b3f93c312390a5e13e80690695089ec4f8c1a81eb001c18e83bd0faa4c8473297ab2b8607f407a8b8928fe66ac0b08297069a15fcba540c98e9e001a034c0c9001201a4a508007197a1f346ad872912163d0c2a9902d16ea1e740dbc1b70f0903260048069294203247a18553044e08247a18731114a4aa40d9880118e5089e7a187d5259a0826cac81b28193001c004806929420044003890b0d2a2f8cc1997bd170e2ca2034c0090192356c0348227036f205c0d940c980d2089c40b827d0192246c3678304819303241048068819309f411381b700d2205c48d86cf06ce0c12034c007044e205c13e800906ca01a40db82e9197a0324008891d08160e1caed8006819303240db41818aa641845d04069800e00240c0806881933804003406980d20dcc004406984fa089c1b580090e62205c86c891b0d96247420580c9000e1cc486c83bb12262bf41508069316a3a5c60240c9800e0eec18e80c906a90d96003822704fa00246ad8129036e1d3c0088080860b2b941b28aa4844f0de4182836f044d0e1e4888b7486df002413e836f06f22bf4150821f0e521f3491082ca843f5c5c5548af315f22bdc10f920486f30dbc0048d5b32b20ddc00389110d2a2f8c1168dbb0cc90dde003831d12265774484437595fa2aa48888af8841309f40048afd1552244434a809b041106063e68cbd03010dbe004836f06e71cc40048afd155224442a98ca915250dc6398802d0dc209a21b7c00700120eec1b3836906de1f34a908b8a86df09f419e4369800e0eec18e9337021d0d9e004873121b2244c6ad80da860b001c182801086cb444457043498e06438a182d06100110b9e003872932150b8600381fd077a15ea13ec00700120b847a180d905ce09f40d9881703566562173c00b001251bc170c2e105ce00243e889110aa646ac7038729205a1e7443581dd1526639c7a28ab485cf0b8414f80090fa2154c8d58e0718361ca459788170b0644ea170c00704fa002402a8011044f002457e8aa915263f4c5238099044d015600387d1063a0eeca0182171226154c8d58b4d05c265640d980551e021c0c80042e1800e1ca4b168e8284fb00246ad811a842f001c18e9471245106eeaee8f8e82b7002c91b86cf12360a3431b8aa116b24e343288981004e2694504904700e502ce0dd8364814b2b843678d24813f1b3c4904009826a027c052829500122be455d8aa9082653e45498ec1172e2bda052c0a5013e00247a1815b01662bd457c8aa9148e2b2c56c90ef0d9e18dc90c8de90a1e1c8491f40b3814a056c04f819f05c200247a18af515f22aa45238acb21de059c1738a930622400c486818f12361ebc36a898b2cca0d9c04b80b2831f001c57c881710362bdc10b8c910fca583cac8415b800e029404f80091e86063c22981b315ea2be45548a4715b243bc3798831103618dc90c9237246a280c4c6840b00c6411c1f498c502b5063e170809f00123d0c029c05304fa063a173c007063a243c63d81dd1922629a170c0a5013e00247a18b1f1552060c57a8af915e6291c549816721de1c546d183110daa24044c5898d02a240520c1c00715ea2be40c18af2814b029409a42b1835a3d0c158828f0c6e0b9a158c0072df20b8415842e785c20dba052c0a5060a0b9c004830d145d0c2e00380892155029618282e7013e00247a1830b0fca0d24be981b3102e02949308ad90e561b3c31b917c86cb519c57040a5800e0c7448780a518c90d260f583048617001c1828009061a0042182c09f00123d0c19e80070012027c1a5830b07920c12185c00705c20042173c007013e00247a183cb05ce0d241a581cf218a51ccbe98c1b102e0c2c3b4434b95522be455d962715e50d2600382e7079600247a18349039e4314a3981b3102e1da428080091e862b2c56c86cf2e150d26003809f05ce0f2c0048f43060a0cf60d98331a8ca2be2182c00701121a5cb19962307fe1b2c2f58af1267e2dc419e42e7800e027c0048f4301265be4688814d0be9027e04f813485c3645c00342b5800e5be414786371af20dba059c311188e45441b3409f813e2ddc00482e1060a027c3d182e71e8608f415a80b315e90ad611e84531836))))) (q (q (q (ReplayFast.packedGroup 6 0x2aa45658af908361f0c882814b15ee461c15c8a931b922d2ca158fd308ea0c449b5814f133236c44e389af139a040406d909e8297359478f8ad926d611e4ba340a780c2029c1ba8afd03fe2aa2053c007006a018400a800907f631f41ba82a115fa0ae41b48e250b92029c48e8af715522be46b28f1f26d64972053c3690261026e0038035002a002489c84af0136029c40b891b123a1b2c36a86d314c62aa4565841b130226e40e186690b9a1992053c007013600d400a8009227212bc053814b1236247436586d50da6298c5548acb0816106c4c089b903860c840bf86688387001c0318089148e440466a414b800e052c0308015001244e40408130831720c44138b1081032294040414b813601841ba40a78136018400a960f06ea005400480070e525644a00409b800e018400a80091e86026c48d891d0d96102c053814b0eb61d7433498310116461c0e1414b800e029c03080150012026c48d891d08161b2c7a1814b03920c84c18808b2706070a0a5c007029617b429387612331052e0039139031619a499c8a36814f001c03080150012026c48d891d08161b2c7a180a70296071c0e498310385071e0bf81c70cd1026e0038f4315fa205c053814b03a600340e493052b2214bc5ea8bd72dd25dbc488809b2ec5074e00388170e5205fc3b481d1038e0d0433441c7800e28dc13785b3218d062e0038f4305420c741dd82b91c4a1b843348291146d052e0038f43054244e439487652c1e30840e49591146e4d5c15c86e52f8e199433a86732225029e003837117a6029c074817f2d5e0c843c3808b167e2fea074c00716de09bc10e8668814f001c39487630832394c4af406180c2002401a8015000e1f2c39494f300d232bc0e38e8280d7002c48f96850cad01a600387cb0e520fec06a81cf2fa23ed44304061800e002400a912f17a61f2c173802f01161ca4030881712361b2c334907f0a4e5902030c0070f96013eb07853c802b013c03480151e8601841044069814e00d403480151e860184cac80092e2e246c20581250da62be45548a6315ee2bcc03590ef2da226340d7901501d1029e005821100d200547a1806132b20024b8b891b0816049436586d303162be45548af715e643bc6b1871701d26074352825280d300d40048015014e18d42578f4300c2656448d86d50da601a448e841b0816263403586351e862a4c5798a6315ee3c6c6cd40a7800e04a40a5401580c2656401a80150aee5c5c48d8125014e0b34721816f0b2221bc6b2864305de4df446286a12cf1029e00a8061014e00d410f99ba8373001c1dd831d12220e2c6028689091a5c6a064c951000d029e0648061002a00d42bb84af00d2656448d86cb2e2e102c00480a70316070a064c061002a00d4b8b840b0012032403581c2819300540309959006a15dc48d86cb0c865c5c205800915ee062c064878a8317001c1e38e15063a579465d983107d21e4c0e08a4282df656448e8e4302de104c55b8abd29222ae20b7caab0e2e08fa063c0df084a05ca00ac015009f0184703401580c200d4027801515e218d4cac81b332b224745798acb15ee1c5c68b8198809f0bec00487d3006a031c1fe8009042212bc0309959006a1db4034891d083a106c0059959123a2bdc5498afd15e62b2c7a485110371005601a80150c6a013c257806132b2246c03480a7800e1b2c3219633006a089c57940158012013c01a8015011f001c48887d3078e588cb198697011217ac05383ff267e66fc388406b800e244c6c8806a809f001c00489110c8612bc45f806132b200d4578891d0d96102c0929633002a18d4034806b011e2c1c56b8a61162a294c54f8f6326921c5c18885010bae141c48086692542018c02780c0811f0184cac80090eda023c064816f1529032638b8198811f032454c406b800e18d418e83bb30620fa40d4806300d64d245668a65193e2922035c007063a2b445268c9f14d101a6cac8af1123a04945578aab0e2e52140c54015800e00d400e806100120f1c3e982fb002a595412581dd035201a45838ad72d362c52034c061006a01a4035942b0f2901ae55187bd155501a6034942b15324d2454a4069955e4d24555406180d20d2c03480d900c200d404781d300d62b1ca538ae480d701840348035011e074c17588bf0fd200243b6806b2f76307c8ad8ab7157204b41c6406b80d61b3c18c89191a3e119464a84b50c0e0aac68341d396b22a8c552905f1555023e034808e81b7077c12b408f801200d404788931836205c040408f800e244406c88930e621f4c65791331bde2e9414f98ab2b2228dc114822106b101a6003800901b601a401a808e81b7001c0048f1312221cc406d8d5f02a6488c183855903a62a4a06dc06900123c4c03087e900121db457e8aa92222036a048c007108a3b8c48888930e621f4c97a8caf1bde2e9415d803f00fe0242034c069117e018401a97d303662aa40a6891f051a2b64a33812d15e501a60038455117e1fa403488431dc62f4c04583e904aa2bf2034c009112600d4034808084ab00243b68a9301922aa2113c00b0daa1b4c5318a4715fa2b2c8ad81948103001c488873102a61d3c407922310023e5a034c7310fa60bec6579483283218c2030c00900d202042fa806104070dac365800712221cc40a98909244616fcbb6406180d2) (ReplayFast.packedGroup 6 0x46ac02380e1120e3154657999910d638bc60a819d231903860038009004646ac2a9815d00d20e4448880e102fe04f40b0819d82aa320c0c8c40b32b505fe00382fb0076379ca9694e72c7a513c112862881c303848c6415d853a0e9414940e1a356154ccac80e1027a4d14383413d97824f12070d1ab32b24d14381408f800e00040348093011e03845c98b07061e2c5456b858f2da5038600387d300120e44086815b1222038409e959082b724440558a7d27f2053e5e08f4e81c300241c8810d01c204d2086c00703ee349a070c00700d20bec04987d3022a03844888009072204345e0803f174a62ac68a81fb2dfa3fac1ab81cb098209d48e1410d9222043409ec5591d2a2e92086c0072dfa5f1c0d9938481c3001c3e98911007622742ad8caf2dca2d0c5d284511c82241c47993f92dfa5f1c38182b70219023e003809300d2023c09e400d800e003418e800100120e44070832f028f428c164947f1c9602b44898c110349038600382e12b8e570c01ac06128fe5dfa006c001117e002400680e10be2051c1418ab514de035457283b9015a519c01a410f800e0c74087414780020384004839101f20056003831d1226428c7229417015a11744a086f92b7d0036003839103760052000c001001a051a0a5c29b073e0a720a3c245001104b600380092af62c9c07286972c462414ac884f3236619fa093c7bb158d047e003831d18660c9208ecab90d222902083ca49076e2af2081d933158d040652583b7157d015e14d83b5036100360008057001902be406880f03c616dc2de81032c9100360038009065e45fc1648d7b001a51fc72580ad122a4a2202bc00700ae0024000829b076e0a4c142831d072224546bc82c9282e35ec193828103ba51fc72584a90f6602bc717853b09f6317c192820c80af0404000805706750406000800911da001c48a80011af20b246bd80ad29de12a4344815d273e1b2202bc001000e0c74004805701ca2aecabc83b71496294cc0b8a3e81cb3be40034001800204d206aca6f0772294a011ca8f074a2912000c00900460004bdf40af8aba0fda000c0070046035445f8009301200cc05c80110002519c56c800700120e440248697266a0224b1189070d960ffc86e8af11236550451a88171ca500ce54983a5148d0006003800b000260241088023155202e40088a2d15ea2b6457984a715fa2b2c54994490e2a22248fa90f1006603944348475029e07a41b64001800e60241088023155200241c8813d25c202bc516801d000204044828f5b020e21acb714107800e56442df890705f63dcc0ec880d146a22cc162884305fa23741244101800e3e243c98ee30dc2583409386f91d7102be34a81008047035445f80090046041c05741198fae3a12083c0f90172047c09c40af8046002405780f994c60ee452340af800e008c48a811f0592505c056977d023a45fc1a494ef03ba06840ce803d0d1214ec9cf8619102a02bcb6188530551008e0038aa9301204640114049800e1a5c3c993350bd6588a011c007301200245548023145a0c7448a848b016a0bec257839129de0124051869d0cfe1a0c2aa92072e860e040e082428147001c18e8915091653bc05a9417015a0c9c0ee86890a76155430c96fd2f8e4d5c5fc802d20ce028c057ce2d16ad028ec97960c8047001c18e9809014603e401180af148e2b64579915b025902d6003891519d64002057c0070d2a1e4c31785290b31008e00380f901461f74c04831d122a122c01194ef0d1202d401f85f30c5a02bc083886b15ea2bcc57e9051309263dc49f4107800e02bc17d88f30c3a0adc2f185b917f2261cc3440af912e02ba06ac00901aa5efc00380dd0d1600241c881011ea60d4c09e93350112588c1ff85eb17a6084c1bf84f32a3e19fc64197b10e21040600383910fba04043c9862f0a52409486486670d96346cab541018602001a06ac10101aa00240a38107148d051e1dc8a62820f001c0808d7b015a5df4bb596708203001c48a8f532fa602b4bbe900d0c2e330a06ac007063a1a2c3ee80a3020e1e4c31785290b25029e00383c7099d020600387cf01a901860038913077a07f4ae183851f2e007415f9742809f244c2a98707303500260048134802b051c00a40359226075ca7781b8802b408c06440098296002c003804f001200d47a18061002a205ca3783fb01025dbc0c597632dde117c1888413183e494c85483e307ca311c3539249120234744e58190809f002400a80350296002c003881728de06aa01ac061009e04040bf8305246e401c0038009006a0054027810102fe0c14367891b00c2205c1fd8d2510623cc43f49237051a4444053815a82ff052c027810100c205fc79882cd03165d8c48c862321e25bbc23284b524f609ec25b417f800e0054004881700c22bf40fa98e710d65d7429e41018202052e0308c1a8203001c00a803500121f2c17380610e52205c1fd80db853e33e479f404f80c2013c60d40a780c244445508a592d4a0b7c8b6809ba76e06f2027c007009e0054004881707f60184531809b123219ea04dcaf907de3fb455d404f80c2306c0038009002a1f2c40b804e80e3001c8c384450e521f3c03d80d480c3002c04d8061001200540538f430366205ca37813100e2001a053c061006a026c00a8afd05420dd40538817123a)) (q (ReplayFast.packedGroup 6 0x4ac5d5882b0012003460d814a80470024006801f0296000406c8e06803f003400f834b0269007e00f800d00020364011816f0269008e003800d063a039200fc007001a0004894801f06960ac200fc007000244a40068f43003e0ad40d6401f800e000406c96f900750036004801f01f2002400f800d2f7d007e00380011e8600241c8801f0066011c0ae80230c6e1b3c02481cf00964584327850131823b0c48d404b800e3d0c88d84ac80930024023801f2f0200047a1815d0066008c3678da301ee4aca023c135000e00047a18033029a024cbe98047123e102c0509662808f04d4023803300020cf47a14047800e024c019800101b204ecc04813500770b0c00040338076002400f80328077001c044800100120e4434b96332c4601242f5959117a62fe4279817902ee01747b882310922135201ac007275a247200fc007000200241c8831d18ca003400f98b9000e000418e80c3001a322c58f8c7b03ba243c247817b1f3202d4ad58035041a0a1419f93b0806b001c000831d02f6243c24780b51f3256ac0068c8b003e3d0c0a68214803f001c000800d191600241c8848f063a030c7c48793003e382c89580472e42196c553401f800e000418e80c3001a322c58f8c7b03ba05ec2ee8f991c5a0b7443581830eea0a12006c00727e600060048391001a00041978b27003e001c18e81468003001c006800100120e4401d957b02060c7401a804b039e382cbe180bf058204dc080825926360a64030801d033e14c41208f6903ba352cabc4061800e0024006803b2af6012c01a8391039e0c74686810300023db43958fc51b8637da025c0070012003401d957b0002012cae395c328fe5dfc03080070012003401d957b0002012cae395c328fe5dfc1434035800e0024006803b2af60e4401a81cf1c1644acbe182db20a6022c00e8a371f56096201ac0070012003401d957b0002012cae395c301ea00d2025c103065a0edc19c403b800e003400483910076049c025806900e2073c68884cf0e521f3caa48905089e35c2038c009001a00ec0a580010256012cc298bab105601a40b785f505e6080c0db40698012003401d812d024d012e004800d0076049c2e58001025657bc1cf9891152d00ee1c2801f801a000457e8aa915f22aecbbc8af4802f1eb4adc401594be0ee4522400d8012000400680151f0e035401d801707220a8400f8729021e0b2c2ad845d24421f344a0869d03cd007e0038009072200040068017007600547c394290542001c15c8e25059647c4ae9872d191d005600680152f7e002200ac0090722007c00a8afc803f00ec006800100120e4457e8007063a428ca0b80ad2efa45fc4ff845d003e557a01dc00d001203e400680092f7e001c000803b001a1f9c57e83ad00120e4418e8915214611744a0893f0df221ac02588f52bce1e5a025c00700022bf40048391063a428c22e893f15ea1294b6e403b800e2bf4004839100220c7485180ad2efa117400fcc432ce1005e004800d01f207ac0038001001a00241c88017003e022434b96332c46038c36590dd0bd602b45e9933f00d2012c0bc97a70429005eb228006801b001c000800907220a84006803b002e1ca465e80a724be1f3c1fd8de1039e2f2c040890500e20c6c2f684f3005e2f4c6b882f5260e135a00bc03b001200cc09a80070002005c0048391001a024401d8afd06ea087c04180a3102e39dc03d40a38b6e00b43988269101a1b2c4358302810714e404182768123001c48880890d2e58ccb11804907fe17ac48395910ad62f4c5fc8559218205dc11c4017800e00ec006800115fa0024008815d06ea005c10f403b800e003457e831d2b8e579422e893f10d6579c6ae400d8012003401d8032808f001c70597210a5e4c2410d403b800e011cbe18bd31c16073c006809100020c741508afd00120e4448a848b016a00ecb8f80a30d3a0b2c686845d1889028e05a800104be1b842d794ef0d890246003831d001a000457e80090722011cbe1912b0fb6073c6c58bd31a1a3c9cc6b8fc4801b001c006800115fa011cc7780910636461a048c0070002024c0068047218a2bf4051837531de615437c81cf00120e44a3987692ef6024415e96bd0d925c7cbf140a3850a0b1c19b409180022bf440698ee808f0004172400d800e0c740008093033e2bf40048391122a5df485180ad064e11744a086f90d1224fc2aa83432dfa0dd470580a2800300240068047024e172c000829f000e03cc0048b270fa655ec1c889110122133c6f093132b2213cc0ad97a0812332c400389110fa62e946f795912dfa0244160972a81231f4c08a88f711de0bdc048824c822b5b9431840f380122c9cc29957a811f40ac00340478012003402397be80d306c41d1829c808f001c004800d011e057400080690722043417d87d3008e007408a965504b6092c079869d0046055401f81592cfa58d409e4159a91e137caef41558ab643fc9a294ee827b1a747a9918d2cfa53bc2ac905b062e057cb5d40f3800e04f4079834719fe05840aa8c82827b001c3e9891101e6241cac88347195e156401f86891c5e056464140f3800e04a417d80690fa624443c980f30f1a2422079c00701c22e944798a3701e6179cca5866881c3227431588f2808f001c004800d011e0574000806925c20bec3e989110aa6) (q (ReplayFast.packedGroup 6 0x364467492a30816247c48e86cb102e656433490dd1e5d01a600c80290c6a004414f8afd00de0244593806903de656c57b8af30107024c549406f800e0064014863500de2bf2014cafd00220a7c00c8083011a00a405087d10366205ccac8731019902860a680112a72246c48f828d0c262bcc37e8abb15ea027e213971c8053000400380892186588c365852915e24c541bf96ff005204bc8ff81d4811b001c000809f01421f444899471011902860a68007077e00049798af0813f001c0008d9108164c546d586628107004414f801901062c9c04881ef0fa224740208af315262bdc099809380161c5c48d812500020f647a494851422009c4c891e1141227442358c9d19460fd4b60888717a1024603487908107001c00083bf01061e8ca9c88f51226023613184971875020e003806f877e000418f802b00dd017600380890d36529433386e50dc2147c01796ff038a4dfc67a4019803204d2025c0df02e500660258019117e02e402e82f881030cd456c405d800e0004008831f01c9012e0258afd117e00441088abb048a2bccc29805c8033006409a40719e122b6a00cc211002200640388afd00f701a41fe800b32b200041ec891d00922bc4213842515e62a4c57b839f08d65b0438b9349290a6072034c001003e018600380ef00d1007e003800101de0c7c00f94bb2136310422e8c3f095624fc364816110d60182038c00700320f2c03d8afd005601c203dc0070796000418f87a3145a3ca40fe9471288901c60038001063e01be0468af280af001c0e0832a805700040778ebf003e00aa00ccafd000e012c3ee83cb003256bc008829f00020c7c02b804101f6096ca408271032251d2020c007000203bc0348007000203bc18f80412976426c6208c3f09561b240b0880900c3202c2df8805011e5b3202bc00b0096004410888bf00ae0184cac8af115e61b6436b8a9315ee2aec94a839f08d65b04c0e934880c3001c00080ef00c201a613691ff0e724c5442197a280c3001c00080ef0022012c1e5831f003e426c6208c3f0956055c36481610b7e2a1202ec03715e9015e0038011214e084455c8adb151e0e7c01b985315b9012e0088d788083001c00093150c5e000407788430b6e23bc74986c88057001c00080ef1882117424b8941007e1be4128401f800e00042059315123e656c42186cb0a6900460038001063e10c41e48011320a2ebc747835700565bf400f8f432292302c244810b23b605d49d384d4803f04d4003801f00820004218831f00223a3cbaa83c901722bf4150814d00ae03740374041800e0f24000831f086200441ab8baf2dfa64142d98e8f005a0d54c64852509fe0a8417f97ff02ea4ba200fc00700220004baa80b9117e033c0208139000e00440008431063e3a3c0678041079264141ab8baf2dfa14944298dd3005a0d54c6497550b66242427f853b24a219dc35f86cb000e0004004831f08620d5c03184af003e194447d803300962bac54f918314dd012e00083d9043100ce00083d915ae29745678e1715a1007e257800107b2297c5728add1c2e002456f40118002007c019804b002204d2025c007079210c47a18c0b0912476c95193a706ba135404281752b110046003801f00660eb40009755095e02e41ec82a100ae004406e804915b22b2c579804b000e002c1d684af00020f6451282e5185a205c48e891b209a04948f081b514c5015e00383c90862120c26b93a7074100ce09a800700025d5456c8093003e12bc05c80331e86012e00083d92fa606cc059883110660592019c007003e024c2bb80012eaa12bc1ec804900960cf4019404b803e0b92019c007086201ec616401f826a001c000801f2eaa02e40198635008222fc257800107b2012409c800c8093002c578995b15e62b2c0928af70e2e284497891e08083001c00097552fa500ce0038001003e0f2421884af063e0044241932d042e54e401180bb1d163b8c0ea93b306ae3a6c90f98f48047002c00083d932b22bc4716891d15e652140928040803f001c00097550172024c09a8ad904220ff4be988bf003e519c006401f8016656ccac8af115e61b6436b84a7089500360008009800e10c418f82608003001c004839100023d0c006801f065e55ec18e890f0066008c0e78e0b2f860b6c09b840b04b20a640548c912af2011c0248ec1014901260038e0b2f8604dc98d82c1039e0b6c3ec8fdd01fa14c2023d5eb000d008e006803300460d2a019c01f001a002414d83b70525008e003800101b26564004800d003e041cabc87172af60c741c8802311ce1ef401a4023800e002400f800d00020364abc87172af60c741978391225204043d38034803f0004004800d0046007c1868b268047001c00f800d00023d0c0048391039e431468894730046052c14782811c160b6c31b868d220d008e003801f1a2243140e780330046011c00380011e861b3c0048391123e102c9a7835c808f008c00680090d1a1ea41cf8a8c8067001c019801f1a22431405c80011e860c7448797c30816247448f80b310361b3c739403bb106001a019c007003e43140048391039e51cc00680011e86047c3ec8c9702962f3440b8fb50816027c011c00d2d12002200fc01f004600240068057001a0d2a011c009003e000406c8351001a306c02b401f803e0024006814b0046) (ReplayFast.packedGroup 6 0x5bc0d380ef027600bc84d81e080330a5400c4011802204d2040c00b14bd01e656e8ae5054e2b7a039c1870341017604f8000802f005c1574051a76e014202cc98b03420e54b60401180b2017400881b28033244462c979b175a22c47cc895c8023004400c805d00b2053448f828d23422b6405397d30c6e08ec40d80728033017402c81b300320cc202cc0010022036c4af805912362bcc00c8af90d963d0c57e80010022244402d820315ed016600c8f430002017400880db102e206402c8731252e0414127870701563304ce186c9045616dc09d827323fe01e202ec08504860224008800100ba1ca40518669010214bc3b0815c81471b84372815d019a00ba040c08901b6199433482270a4e04bc0ee80d32c11017600c80a30102000402e80110fce02b2057c18306821322056c089218648ac99c86e10a65020600880190002036c04081ff066202ba051c0a30021016640b80591031028e48980a30002036c0a390a3015a0ea4b8d845d09323c72039c0b90ca20484013898d1412268c82380728023004400c82950002066c0de80ed15fa0bc400c8131036503b6076815f0286006400080db01460c34851825315fa11743f292f3293906f60a1815f040e004459380191e862bf45498a6315762be480f8af508d61ec20dbcae115ba02945fb40ed8022006455d8a9308d603b20afc19b0286006400080db010208e4061821f03a2102c114815f123a205c57c876910365dec2928af7263206f20cdc143003200040f780890616090c861922b0fca1b94365823f1236205c0db41438022006414a8001010a050c0cd82f10411066e00c82e4828700647a182e4810b006419880848033006409a400b8016066a010c00b0285001e0108006804b002c012419580160652116c22d000d09a6521800684cf55c40034263ab16001a130cfdd000d097e616800684b73e7400342599aa6001a12bd489000d0956bda800684a727fc0034251af86001a126d5d9000d054e0a98006849755ac00342459b72001a121c383000d08be117800681af035c0034241991a001a11fc759000d08e67478006845351cc0034227aff2001a112cc19000d0886bc68006843f3444003421baf7a001a10bd73b000d0856451800684276354003420daeee001a101cc89000d07fe267800683fb251c00341f7998a001a0f7d0c5000d07aebec800683d34d9400341e79c4a001a0f1d1db000d077e1f4800683bb0c8400341d99a7e001a0ebcff1000d074ebfe800683a3641400341498292001a0e7d831000d072e382800683935c8400341c79816001a0e2cfe1000d070e9c1800680ff01fc00341c1946e001a0ded6fd000d06ee70a80068373362c0034077801601da0dbcc21000d06d6a5d8006825304a400341ad87f6001a0d5c793000d06963f780068343002cc0e419d9c16001a0c8cdc1000d060e67a800682ff6304003417bb21a001a0bcc00b23c105de7be800682eb4ebc003416f8b0a001a0b0c67d000d057ea04800682bb5bfc003415baa96001a0acd64f000d055eae1800682ab571c003414ba852001a0a3d417000d04f6005953482774c5400341399a1a001a09bd32d000d04be96f8006825b4c5c003412b8016264a093cf89000d047e74080068233310400341159bc2001a087cc85000d041e641800681fb301400340f98776001a045c08b000d0226044800681ef2d3c00340f586aa001a079c34f000d03961ad800681c70d7400340dd86ae001a06dc31f000d01ce005807281ab10e400340d18876001a067c431000d03360e880068197072400340c3839e001a05fc1c1000d02d61e3800681670ef400340a3877e001a040c3cb000d006600380191e860004059831f0bca053445f80b91236247c40b840b0102001c000831f0166028c00c80d90162541c7a185e506f6251c495890d00221a2cbe987d71d7a099c065832127f102ce09a801901b23d0ccac81b3000e006406c995900020c7c057891d08164fbc0d48af314c620e457b40af800e000418f8e773211006609a801915f902a6003829f063e1cac0779847015e54bca7788090d91027ec768006810b0a9448d4019800e021404f8019117e0e0c053c0b905f10216003809f00020c7c00c80a30022029c39487cb3216036c003883f10c210ec07f8085064245ca03ec00107b201f455f40a7800e0044000831f0032028c103829f014e24fc4359049107e1cac05740a7957611ac54940a59ff22ae2051c0070796073ca398324808b002c367863700020f649a29237271a4edc1468c3d2d724b748f185d90b9e19548f9804501a1027e04f8afc8143298c3da8af4813f001c00c830b00020044050814d053e344404f87d7123e246c146881715b22aec5498613276e11ac37d96b9127e2bdc435906d03c50286003829f1a220c7c050883f0e5601840778119015e5bf495b95408143001c18f80a10e5a1cbc6e3937f3059028600387d72a56642c98a802f01fe0214190867c813f001c619952b25fd006600c8134811b2b749db809e80df27c459c40698d9e0c643698a5f15b6010c56e402991120fb200cc8bf017200a403482f90052004414f800100320a9448d8af1102e0e5a00cc007003200a43f1801100de0a7c000831f054a247c20593ef25461004a3a8f8326065472037c0070112000418f83bf1e6e)))) (q (q (ReplayFast.packedGroup 6 0x262c4c682010aca2ce44d1869302d601da021c011314a009c9a8882b00bd00ae000801101b6033c0e384892f0a02ec7458214805300a4042800280530074000800301b6033c2448e8b017607544868258803f000c7a180d932b2246c0a6800301b2656400e8001016224742058e2d01b61154169815a801f29bc5878b191ad62c52001c00f32b200740148003003e12bc02c891a803f010c01440038052003c7169959003a004400080db07b2190c03980a70056246c48e87490da61b542058425035234744c680e50e8e27cc031801f14de2c3c5298b15035e596c80a806d2fea000c02680c10a2d007e00f80df161101ce01484af0087003c716995900020f6448e8af10da61b540764029801e65640218091123638b4039948515fa656448e802b084a38b457b8ad900522bd2048c01d001e010c2578107011b00041ec8ae5028a2b72034c01100d1010e0078e2d32b2246c02180739c5a656457f8b0716025aac05b8dca80872474321819880572af4716995900020f6448d891d142252140928178801f0b9400787e9003a010c01580591236247c1468073004e2ae4572808d15b501ce00e801100b2247c48d828d023a109c02f8061003e01a6c368ae480c3004416a405f80225bb202cc06927d900ae0218afd00560242021c0010fd2003c004801108a6009c56c401fa76e5c72007c00100ae007c00e800f00b21b4c55d8af515e6298c0218afc80b3007400883d50002036c48d891f102e102c12a980d28ea4a8c0ad400f853e000402b80db122a3ad4c928f5528be5f1c0078ec51dc6096caa087e311de223c306871080af036c0d380ef0276426c0da824f04ca087201bc0cf0396121c194401f803a000401a84af07b2002402b80591236247c40b8af3106a04f4089805f0d2a00dc00f405f80223e1c531800107b2246c5798835027a291c0628aca80b300040048011006a3e1c25786430d961b4c36a801f0d2a2b2c5798a6315fa291c57a90870329015e0008009003a12bc1ec868b003e1b2c48d891f102e2bcc02b8835022604f202bc01100023d4c01bc37f005a17842f5931903a500d606783a12546073a00fc0010cc219940458ee3003e3de413681cb2a81007e112821b005e0994250401d803a007c161801d003e3d0c3f480d9006a1b3c01b80278c6e1b3c00083d90112247c3278427084a48d448d85d9004e260450489b323e6139402f403780224d443488da3149100d600e801f006a03647a182110022000455c8a4515c2629456d88e915ba0edc0b38da316b61b54627891d14224f1c2058d1d131606844ca8187027e05445b898c3151d00d6000801101b6033c05a81c72f0a037200fc01d0422016400f99591c5a00dc45f8079006a0184b8b891b16b6109c21286d70342061c5ef4037817e007c716995900b2007410880112af6246c48e8057006e02b409286451f4e28443a48073120102fe00f995900b2007410880110002036c05989150752514c01f891d08162bc405686cb0d9e53bc35f86c30b725e149bf80bf01c501861968ac6803f0b943f48059003a084400888bf003e0184abd80ad0d9e18dc91b891b051a00dca338089246a433c9c680670bb24b74c98898d1ad246a439f850d031a27f41898edf0eee2a5a01bc0ad002204743488a53149200dc52540ad802202b45224061803e22fc02c801d0422004400080db0166018418480ad246a48dc031840b01b902b655c8ae515b602b456e40618022114a00fc00100b203bc030810b003e2bf2085c0db016624541d48ebf04ba00fa044c6cf0112246a02cc4af003a2b6402c81079c5a656400083d912361b6436b891d01db05e4508827f15fe2c1c58096ab3319016600e8ad900b24d1400080d31b76093a069c48504d6078a02cc01d15b212bc008805908a6022631b86cf00020f6448f864f051a17640b2405980020024198405795fe03b4583401d81120844000801d00ae02140088001016255ec06d8d5f0e263d0c48d86d30daa2a4c48e8abb15ea2bcc57b84250e92320402c408581a6000202bc90d01b6357c7a180cf016a07dc22a8127038e095439d8b79021500d65818aff160e0a9c580401d85ca022400e80571c5a02140538791016600d2053ce2d160e2c04b558122806b000406d8034810b38b400e80890c860844042891b014e2bfc57480ed957a13ac58040a7923a04943a48a11290a06844c08641030e2402042c0011c5a022406d80b3122a514ca77803515d22c04b5581ec80af007445f8089042200440008057010a55ec48d86d30daa24740a08aff160e2af489a93b726ee332a00ec089000205240d498cb0002036c0d5884300390226053882b15fe20cc45f9959102e0844000805701da0bb4cb996dd17ee11ac23e8abd011255940b440a7b2b2029c076c00101b6357c48687370e72085c05c80d381b205f205cc1a50429029e0538af8815b0edc01b40a7b2b2205c05380110002007402b957a815739e408340a7b2b2205c00e8af504222aec57e803715e5027e37e847d1281015e06d80b300ae37f448a99250e6e09541c4821707e10076000816f0022036c06780b505f607dc0d5821504aa092c6fe98470a4616d427f820f1ce2152c35e801d04423d5c124408981b6033c05a81f70356069410a82550dc2092cb99980d046e148c7ae408581b6) (ReplayFast.packedGroup 6 0x37b476f401b8c8622fc00180110002036c00d802d2dd61be4019938d006a1a440218e27008a3a7401f8a96808b1c7443f80868087004401a800101b62c24c888a9926ee00fe907927b073a00e62058063048900d60088a4b149a34b451e4033957e2b04bac8a8b0e3a352c444847d06c1006e001873d0d9e48dc9a2828d00664e3400d8691219e176402792dc80370044525801b149900ce3218011023a0082016c91501b637f4a0f872d0d624dfcbe3807f10c200ac12680f3192500ae0ec826119de0d12014c643117e1cf4008800101b607d40149237081609140319785246a100c348811d08ba01140344029907e1cacc23824101de02a412794ef0d92178409d401f8322507c39693ea803721fc00f40138026002400d8790804f00b4066812c804b030c3ec826319ba2184045815c8037004c001800100362b7457290572d9e24f43b986f90345006e1af8009000600040eb83a70022006c0048003013a2bf4011c07d250e2bdc8248af5003f4ddc156401380061cac41f82410012004400080db07b2004c00f8add15ca291452f937703ea0f54547981f014a052c1cd8c9d236248cc49f925305b240ec37c922d11fa0c54435809501320d8c809898f13322ce429f89b32cbe262c56480f109c217248f1808f0565007e001800900025fa457e829f20f2486c549401380061cac41f8241001222fc0088001158e2afc52d8a411572379402b97e9156e44d45458013013e314c0cb40198002033c008978903bd002600480030002047c25783d904322bf2004c01f000212bc45f800300320024010c00107b21b3c31b923728ce246c86792190bb204f200fc4af0006000408f8021011a004400d801f004a027401140258006000408f84af0326008e01987b715f9007e2578001023e007c008801b019e036c0fc81cf01f2077c48a8a63013a06a40318c9f006500860108ad9000620fc3958de50022000408f80cf095e22fc00497e914c6082c0bd802315262b2ca848af518a6027c00981f080470a8c0d49053008e0562010c011148d007e008800107b2294c52581711499006600884530e5620fc0088de51ea5005631b869105c5002e06780db0fa602d4084810d0e66043c9bf8266800704d40058f430006007c104400380160004001801500320004005800301b6033c24481e300424a8c11680e48043033c06d80b50376500200ac00b0006004400080db01b2226c7769959016224745798af7081605d49a483d503521c243e980e5174a0702005c0110046002c010801f15e200943678014804b007c57880230d962bf457b8af900b62bca00ac01515ca2b6c0408ae0804308440058023007e00940108af1004e0c64367857515c9009e578802300925c5a010c03f00220094abd82110046000c00584530eda1fa4014802715ca2b6c5708021151d00a600187310002036c198891d1236102c365824f115207ec135822f21363e5c9bf40258422008c008800b08a612bc56c8089004a5c5c0248af0804b000400580110006114c2578ad90112034c12f8dbd049d002e01280290c86008c0088001005600d47c38afd14c62bcc0058af880570094014801f32b2008c00083d912365c5c36a86d3005610940218afc804b084400f80230006000401f803915fa008c014801f32b2246c36a97170c86000c3b68025084a010e0288af88073244406d80cf016a07dc0d58149037603740e085230ab213fc1198ca10b5a178435e88b9044a135401c80d6807f000c488800101b602cc0ab815528a60ea422e803f0ab635746588afc8053007c001800780020044488802902a606441bb8bef02221ccc09d8006804b0044abd8abd1516009456140238046007ccac8043123a2bc4092804d0da60c64367842515ca2b7c027c0df1a3901360118011009a0cbc00f99590006010c48e8af715fa2bcc7a480931526140400084a70fa2013c2a9818117821e6ca2e862d18a1013600f9959123a2bc41088049824a656457b8afd15e64d2438b8289290a34740d08a03000a06142d4402b94b62af40158ac08087007ccac80230086246c024891d024a2bcc5318af715762bf4123804a8093007ccac80230022010c48e840b12361b2c001800101b601241ea822d01b9012648980c903d207ac399937f02d9010e021801f32b2008c48e8af10daa2bdc55d80c715f9010e00180010052076c001401d803a0002011c01100020f64257802308a6010ccac8af1123a0494026804901121b4c56d8adf0056297a024c02300860134008800332b22474257800107b2012457b8afd15e601547c38082809b0044001845332b2247457881250002033c25783d90fa602d456c810d01121b5c0bc827902c25e14082937f02ee2f043998f4f29be1e642ab8c5103c5010e3f480110046114c0008ad9004e0022011c003003e008ccac84af00020f6448e8af10236049401486d314c62bcc57b802b848e05e2014c91101b6064411681530e664dfc05740238002033c00880db0fa606ac17d812901c21af40558402803f0004001801d81b62e12001c0031e86007400080db003e00a4cac8e2d01625c5c48d840b0d9e01d4011815b035206fa011c029095e008a014c01f00063d0c00e80110fd200a4015832f0086246c48e86d30daa1b3c18c8ae1148a2b6c56e8a5f084a4f1c70f8e21189e)) (q (ReplayFast.packedGroup 6 0x2474365840b000a0b8400187a3000224445dc8553001204140a7937e802b002c108800500061e8c5c993db00f60a7c020400b80160ff4001400b801e2b6400586cf15e246ac002400b801e002a006c001019e004406d810f01ba5e14133400b800a0004006800a801f003c5788013803a0012007c00307fa1b2c01880048013036c84d8119187e1b0a002c135001e00247a180050006000406d80c3002e004c59280150c6e1b3c91b840b0031004e001819f000a000408f80130469005e0048f43002e1b3c31b80050002047c00880d90162009422980db004500665ce80e4802f000400480d9000a009400880c300061e8c06d801f00360394bc28119175a228431680171236205c71d88f305ee565a00bc14d1e85002600280030002002414282830f5a1ed43d9828b03620a0408f824103b20b44199893e802b000c00b8005002201843d680648013000c8078009001f02840014009801e002400280110002036c00c801522c2007c31b86cf0042008e328806322360912010c0190012005400f86cf0c6e000c3d18005002245840dc80b30e2605fa00fc003017a2b7200ac0050002076400a4019800a002400c80148037000c3d1800101aa03440e6401980061e8c00880010372067439697850035005600282410f22003e00280030002047c0504009800a000c00780130012067c11a80168013001400187a3000200940044013800a000c3d180110002036c39581c301a2022c12281c5002e365c01e400f800a000c3d18001023e002611e803c800b03ec001c0050006000406d95ed026a00240088001000a004c058957b002a3d0c00180db08a6006412280632f0a48d408c8add148a2ae45478adf175a220c943802d0be626540074019802a102cca38004802b00040028013016200240088001000a000c06d8d5f047e07243348dad0489004e002800101b647ec0014009802a000c000800500260064004811f095e3d0c00883d90366053403a98cf0316247c31b92190279005600980051e86000c3958001091206cc40b825716e207f401b40138006000400280091e86036c6af890d047e072402986690d96063c48d400988aa001609a80030022000406d80050722004c00a81ff1f0e00241974015802600140018011002a040c080957b0042007c0fa80028043000c1c8800101b6004419780c3027255ec19282411f8a6534abc401faaf2009c15383b7149d006e12880d110c2090401540158022000408f80191f0d004e002800300260e44001801100020cbcabd80c3033a094409681c9081614bc636401380020e4400880db019e047c06e8f87039237f2007c17317b64a4a004c001019e004448980f9026e077c0a584cd18510016001805d0012003c002800107b22c3cbb08b1516324b1c48d891d16d266347b3937d3275002600180050012003ca4e801508ba004a00ace9d32220a9ca85401380020044067811f03c603dc9d382a12fcd003e57e800f000a0024009936f0df61bf457c816715764a1cb52801503ca026a00ace9d2936274a009c00f00120014001801100020f64257811f0026006c3678637246e4d14146801f0476559409e81650242005408b868d00c2195451e958517ee3bf423e806e803f00449a8802080372b8456e8a8f214255945fb8efd08fa007c4cc40138006000408f84af001e0014008864300a61f940e18a63203e2be45238acb02264df40b38194801f002400280030022000400d864300264dbc37c8023005200bc007845d2bde2fdc92c8c3d2d4a292c54b802d167100be39585b710925ccc98c86c91ec24dfa014c64300221a4408e8061241628f2011c0111616293c56193511536542c9bb802d241d004e00280090036190c001872b00020f64257811f01a6082c12794ef002605ec36582d71236247c40b828d15f208ec09e806b02261404115802f26fe16dc364401b804606dc001872b0022000406d801b04d600a409d8245301a022c8c340298e562124bd140238002034c00d8ad8803f297c5478011148a607ca1c8e910ef21c7c4bd80972e29006e000824f0d96246c40b80030022064c07380a3263a03a2009c0030022114c0c98f52801f04ec06d8119080203fca2b4009800a000c0fa801b0c86007c0048ac72ec2003c009891c8013000c321801f03ea5274a0e88eb004e008c004846d271a000c0fa8001162208ec9be9159249e37f200fc0110002033c08f80f9026e077c0a581f280372bf4002800303ea00a4a4e801f08ba006a014c07915c1007e002800303ea507437c801f0051008e5848b0b1d8212c4ae0401f800a000c0fa941d0df224541af80010d2a008c1d3801f0d9600ea014c003122a1d140004027957e2b041538ac2803707d448a80110002036c25780cf023e03e409b81df01fa084c07a808d004e079c0e4958d0196083413482a12b91004e20582508013389c9c6871d17ca22242378032800b004c321800900060044014801b161e294c0348b15158e1c749c68005153e220c923802d006622043b98e910bfa1504a8887f48067265459c8bdb1236247436b93f0805b004400080db02d611a41ce8039096d00160098009000600a400d8ac70022294c9c68b15161e1c74321806900020f641af802d0d9e18dc91a891b02fe2f9c0338bdb07be02cc09589f914de00140c39515031a) (q (ReplayFast.packedGroup 3 0xc2bb83770009001e00380048017000c2bb80050f46000406d80cf03ee02d40a481ab017206ec0e082a10a9a45ecb2385ad046259b2004c009000a1ca400187a301862f3400081ad10a6057401280112f0a034412082e7001658dc0b0400b8002002400281ad0186214c0ae872900061e8c5e681150a422ee403f4009800600247a180d932b206cc1fe8001000a002406c995912161c2406d890903d62bc448e86cb0816086c33480dd01ca15c41118f2a8013003c0058009002a6564578891d0d9e0c6436a842515ca012c56f401580120044002800f08a6000c8d580710d9e5ad2004c00307fa0054cac800b15e2) (ReplayFast.packedGroup 2 0x1350002017400240018002000c0998af28003001400080db000e57b4004800303122bca003c00500ba002400280030aee004ccac800705d206240754007800e004c05a800c800f004c00480030aee002c003800f000a004400080db30662fbc70c914b02c60814ce3400f8012))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2437641 : (runProg 6 (evenMask 217) (s2437641,get4 s2437641 0) p2437641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h48 h58 h59 h60 h61 h64 h105 h107 h112 h122 h125 h188
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2437641 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2732,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z937,Z3651,Z937,Z937⟩,(R Z1476 u125 125),(R u7 Z1974 7)⟩,⟨⟨Z454,Z2818,Z454,Z454⟩,⟨(R u6 Z1067 6),Z4058,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1558,(R u107 (R Z2218 u105 105) 107)⟩,⟨⟨Z618,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z618,Z618⟩,⟨(R Z1213 u72 72),Z4148,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1693,(R (R Z2407 u43 43) u48 48)⟩,⟨⟨Z792,Z3327,Z792,Z792⟩,Z1365,Z1835,Z2625⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2758,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z978,Z3756,Z978,Z978⟩,Z1493,Z2017⟩,⟨⟨(R (R Z500 u3 3) u43 43),Z2840,(R (R Z500 u3 3) u43 43),(R (R Z500 u3 3) u43 43)⟩,⟨(R u70 Z1103 70),Z4077,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1579,Z2278⟩,⟨⟨(R u6 Z650 6),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u6 Z650 6),(R u6 Z650 6)⟩,(R u121 Z1251 121),Z1722,(R u57 Z2503 57)⟩,⟨⟨(R u65 Z834 65),Z3412,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1383,Z1854,Z2646⟩⟩,⟨⟨⟨Z368,Z2781,Z368,Z368⟩,⟨Z998,Z4019,Z998,Z998⟩,Z1517,(R Z2086 u43 43)⟩,⟨⟨(R Z551 u140 140),Z2862,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨(R u71 Z1146 71),Z4097,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1617,(R Z2324 u105 105)⟩,⟨⟨(R u7 Z691 7),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1295 u58 58) u154 154),Z1758,Z2548⟩,⟨⟨Z873,Z3495,Z873,Z873⟩,Z1406,(R Z1900 u69 69),Z2663⟩⟩,⟨⟨⟨(R Z417 u105 105),Z2801,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1035,Z4039,Z1035,Z1035⟩,Z1536,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨Z576,Z2899,Z576,Z576⟩,⟨(R Z1184 u8 8),Z4119,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1640,Z2360⟩,⟨⟨(R u71 Z729 71),(R Z3263 u125 125),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1333,Z1800,Z2586⟩,⟨⟨Z902,Z3598,Z902,Z902⟩,(R Z1449 u157 157),(R u70 Z1940 70),(R Z2695 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2742,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z947 u67 67),Z3670,(R Z947 u67 67),(R Z947 u67 67)⟩,(R Z1480 u125 125),(R u71 Z1988 71)⟩,⟨⟨Z463,Z2823,Z463,Z463⟩,⟨(R u6 Z1074 6),Z4063,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1564,(R u107 (R Z2222 u105 105) 107)⟩,⟨⟨(R Z627 u69 69),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u57 Z1220 57),Z4153,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1698,Z2422⟩,⟨⟨(R u1 Z802 1),Z3372,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1371,Z1839,Z2630⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2762,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z982,Z3816,Z982,Z982⟩,Z1499,Z2038⟩,⟨⟨Z506,Z2845,Z506,Z506⟩,⟨(R u7 Z1118 7),(R (R Z4082 u48 48) u112 112),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1584,Z2287⟩,⟨⟨(R u70 Z661 70),Z3200,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u121 Z1258 121),Z1730,(R u121 Z2516 121)⟩,⟨⟨Z845,Z3425,Z845,Z845⟩,Z1387,(R Z1874 u5 5),Z2650⟩⟩,⟨⟨⟨(R u1 Z377 1),Z2785,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1002,Z4025,Z1002,Z1002⟩,Z1522,Z2126⟩,⟨⟨Z555,(R Z2882 u184 184),Z555,Z555⟩,⟨(R u71 Z1153 71),Z4102,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1626,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u7 Z700 7),Z3244,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1301,Z1773,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z880,Z3505,Z880,Z880⟩,Z1413,Z1905,(R u60 Z2667 60)⟩⟩,⟨⟨⟨Z431,Z2805,Z431,Z431⟩,⟨Z1043,Z4043,Z1043,Z1043⟩,Z1540,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨Z580,Z2903,Z580,Z580⟩,⟨Z1190,Z4133,Z1190,Z1190⟩,(R u1 Z1650 1),Z2365⟩,⟨⟨Z739,Z3305,Z739,Z739⟩,(R (R Z1346 u59 59) u155 155),(R Z1823 u164 164),(R Z2592 u122 122)⟩,⟨⟨Z913,Z3610,Z913,Z913⟩,(R (R Z1453 u61 61) u157 157),(R u70 Z1947 70),Z2700⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z2750 u125 125),Z141,Z141⟩,⟨Z951,Z3696,Z951,Z951⟩,Z1484,(R u71 Z1997 71)⟩,⟨⟨(R Z472 u66 66),Z2832,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u70 Z1089 70),Z4068,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1569,(R u60 Z2239 60)⟩,⟨⟨(R Z632 u69 69),(R u121 (R u107 Z3039 107) 121),(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R u57 Z1229 57),Z4158,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1705,(R Z2432 u112 112)⟩,⟨⟨(R u1 Z811 1),Z3378,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1375,Z1845,Z2638⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2767,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z989,Z3824,Z989,Z989⟩,Z1508,(R (R Z2059 u72 72) u112 112)⟩,⟨⟨(R u107 Z513 107),Z2850,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u7 Z1126 7),Z4086,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1589,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u70 Z670 70),(R (R Z3207 u122 122) u125 125),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1269,(R Z1741 u66 66),(R u121 Z2525 121)⟩,⟨⟨Z854,Z3445,Z854,Z854⟩,(R u60 Z1391 60),Z1881,Z2654⟩⟩,⟨⟨⟨(R u1 Z386 1),Z2790,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1019,Z4030,Z1019,Z1019⟩,Z1528,(R (R Z2140 u58 58) u170 170)⟩,⟨⟨Z562,Z2887,Z562,Z562⟩,⟨Z1163,Z4108,Z1163,Z1163⟩,Z1632,Z2336⟩,⟨⟨(R u7 Z706 7),Z3254,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1309,Z1778,Z2570⟩,⟨⟨Z889,Z3524,Z889,Z889⟩,(R Z1424 u124 124),(R u6 Z1918 6),Z2679⟩⟩,⟨⟨⟨Z440,Z2809,Z440,Z440⟩,⟨(R Z1053 u69 69),Z4048,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1545,(R u107 Z2204 107)⟩,⟨⟨(R Z601 u5 5),Z2907,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1196,Z4139,Z1196,Z1196⟩,(R Z1661 u161 161),(R Z2377 u112 112)⟩,⟨⟨(R (R Z763 u8 8) u48 48),(R (R Z3316 u112 112) u124 124),(R (R Z763 u8 8) u48 48),(R (R Z763 u8 8) u48 48)⟩,Z1351,Z1827,Z2610⟩,⟨⟨(R Z924 u3 3),Z3633,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1457,Z1952,Z2707⟩⟩⟩,⟨⟨⟨⟨Z187,Z2754,Z187,Z187⟩,⟨(R Z973 u148 148),Z3743,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1488,(R u71 Z2003 71)⟩,⟨⟨Z480,Z2836,Z480,Z480⟩,⟨(R u70 Z1097 70),Z4072,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1573,(R u107 Z2258 107)⟩,⟨⟨(R u6 Z642 6),Z3178,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u57 Z1235 57),Z4164,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1716 u2 2),(R u57 Z2496 57)⟩,⟨⟨(R u65 Z826 65),Z3385,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u60 Z1379 60),Z1849,Z2642⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2776,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z993,Z4015,Z993,Z993⟩,Z1512,(R u57 Z2072 57)⟩,⟨⟨Z527,Z2856,Z527,Z527⟩,⟨(R Z1132 u151 151),Z4091,(R Z1132 u151 151),(R Z1132 u151 151)⟩,(R (R Z1612 u64 64) u160 160),Z2306⟩,⟨⟨(R u70 Z677 70),Z3211,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1291 u58 58) u154 154),(R Z1745 u66 66),(R u121 Z2532 121)⟩,⟨⟨Z863,Z3472,Z863,Z863⟩,(R u60 Z1395 60),Z1889,(R u60 Z2658 60)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z2794,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1028 u5 5),Z4034,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1532,Z2154⟩,⟨⟨Z568,Z2893,Z568,Z568⟩,⟨Z1174,(R (R Z4115 u48 48) u112 112),Z1174,Z1174⟩,Z1636,Z2348⟩,⟨⟨(R u71 Z721 71),(R Z3258 u125 125),(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1319 u122 122),(R u107 Z1786 107),Z2577⟩,⟨⟨(R Z896 u66 66),Z3547,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1428,(R u6 Z1924 6),Z2686⟩⟩,⟨⟨⟨Z448,Z2813,Z448,Z448⟩,⟨Z1057,Z4052,Z1057,Z1057⟩,Z1550,(R u107 Z2214 107)⟩,⟨⟨Z610,Z2911,Z610,Z610⟩,⟨Z1204,(R (R Z4143 u48 48) u112 112),Z1204,Z1204⟩,(R u65 Z1679 65),Z2382⟩,⟨⟨(R (R Z787 u72 72) u112 112),Z3320,(R (R Z787 u72 72) u112 112),(R (R Z787 u72 72) u112 112)⟩,Z1356,Z1831,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z929,Z3642,Z929,Z929⟩,Z1465,(R u7 Z1967 7),(R (R Z2724 u61 61) u181 181)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2733,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z939,Z3661,Z939,Z939⟩,(R Z1477 u125 125),(R u7 Z1976 7)⟩,⟨⟨Z457,Z2819,Z457,Z457⟩,⟨(R u6 Z1069 6),Z4059,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1561,(R u107 (R Z2219 u105 105) 107)⟩,⟨⟨Z619,(R u121 Z2936 121),Z619,Z619⟩,⟨(R Z1214 u72 72),Z4149,(R Z1214 u72 72),(R Z1214 u72 72)⟩,Z1694,(R u107 Z2419 107)⟩,⟨⟨(R u1 Z795 1),Z3328,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1366,Z1836,Z2626⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2759,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z979,Z3774,Z979,Z979⟩,Z1494,Z2023⟩,⟨⟨Z501,Z2841,Z501,Z501⟩,⟨Z1105,Z4078,Z1105,Z1105⟩,Z1581,Z2280⟩,⟨⟨(R u6 Z651 6),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u6 Z651 6),(R u6 Z651 6)⟩,(R u121 Z1252 121),Z1724,(R u57 Z2505 57)⟩,⟨⟨(R u65 Z835 65),Z3415,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u60 Z1384 60),Z1860,Z2647⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2782,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z999,Z4020,Z999,Z999⟩,Z1518,Z2117⟩,⟨⟨(R Z552 u140 140),Z2863,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨(R u71 Z1148 71),Z4098,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1620,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u7 Z694 7),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1297,(R (R Z1768 u3 3) u43 43),Z2551⟩,⟨⟨Z875,Z3498,Z875,Z875⟩,Z1407,(R Z1901 u69 69),(R u60 Z2664 60)⟩⟩,⟨⟨⟨Z421,Z2802,Z421,Z421⟩,⟨Z1037,(R (R Z4040 u48 48) u112 112),Z1037,Z1037⟩,Z1537,(R Z2165 u105 105)⟩,⟨⟨Z577,Z2900,Z577,Z577⟩,⟨(R Z1186 u8 8),Z4121,(R Z1186 u8 8),(R Z1186 u8 8)⟩,(R u1 Z1644 1),Z2361⟩,⟨⟨(R u71 Z730 71),Z3292,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1336,Z1806,(R Z2588 u122 122)⟩,⟨⟨Z905,Z3599,Z905,Z905⟩,(R (R Z1450 u61 61) u157 157),(R u70 Z1941 70),(R Z2697 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2745,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z948 u67 67),Z3689,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1481,(R u71 Z1991 71)⟩,⟨⟨Z466,Z2824,Z466,Z466⟩,⟨(R u6 Z1076 6),Z4064,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1565,Z2223⟩,⟨⟨(R Z628 u69 69),(R u121 Z3036 121),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u57 Z1223 57),Z4154,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1699,Z2424⟩,⟨⟨(R u1 Z804 1),Z3373,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1372,Z1841,Z2632⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2764,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z984,Z3817,Z984,Z984⟩,Z1500,Z2040⟩,⟨⟨(R u107 Z507 107),Z2846,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u7 Z1120 7),Z4083,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1585,Z2289⟩,⟨⟨(R u70 Z664 70),Z3204,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u121 Z1260 121),Z1731,(R u121 Z2519 121)⟩,⟨⟨Z846,Z3427,Z846,Z846⟩,(R u60 Z1388 60),(R Z1875 u5 5),Z2651⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2786,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1003,Z4026,Z1003,Z1003⟩,Z1523,Z2132⟩,⟨⟨Z556,(R (R Z2884 u64 64) u184 184),Z556,Z556⟩,⟨(R u71 Z1155 71),(R (R Z4105 u48 48) u112 112),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1628,Z2329⟩,⟨⟨(R u7 Z701 7),Z3245,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1303,(R u107 Z1774 107),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z882,Z3517,Z882,Z882⟩,Z1415,(R u6 Z1912 6),Z2674⟩⟩,⟨⟨⟨Z433,Z2806,Z433,Z433⟩,⟨Z1045,Z4044,Z1045,Z1045⟩,Z1541,(R u107 Z2201 107)⟩,⟨⟨Z590,Z2904,Z590,Z590⟩,⟨Z1191,Z4134,Z1191,Z1191⟩,(R u1 Z1653 1),Z2372⟩,⟨⟨Z745,(R (R Z3311 u112 112) u124 124),Z745,Z745⟩,(R (R Z1347 u59 59) u155 155),(R Z1824 u164 164),(R Z2593 u122 122)⟩,⟨⟨Z916,Z3611,Z916,Z916⟩,(R (R Z1454 u61 61) u157 157),(R u70 Z1949 70),Z2703⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z2751 u125 125),Z161,Z161⟩,⟨Z952,Z3697,Z952,Z952⟩,Z1485,(R u71 Z1999 71)⟩,⟨⟨(R Z473 u66 66),Z2833,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u70 Z1091 70),(R (R Z4069 u48 48) u112 112),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1570,(R u60 Z2243 60)⟩,⟨⟨Z633,(R u121 Z3040 121),Z633,Z633⟩,⟨(R u57 Z1231 57),Z4160,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1707,Z2488⟩,⟨⟨(R Z814 u145 145),Z3380,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1376,Z1846,Z2639⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2768,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z990,Z3854,Z990,Z990⟩,Z1509,(R (R Z2061 u72 72) u112 112)⟩,⟨⟨(R u107 Z516 107),Z2853,(R u107 Z516 107),(R u107 Z516 107)⟩,⟨(R u7 Z1127 7),Z4088,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1601,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u70 Z673 70),(R Z3208 u125 125),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1274,(R Z1742 u66 66),(R u121 Z2528 121)⟩,⟨⟨Z856,Z3446,Z856,Z856⟩,Z1392,Z1883,(R u60 Z2655 60)⟩⟩,⟨⟨⟨(R Z391 u137 137),Z2791,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1022,Z4031,Z1022,Z1022⟩,Z1529,(R (R Z2141 u58 58) u170 170)⟩,⟨⟨Z563,Z2890,Z563,Z563⟩,⟨Z1168,Z4109,Z1168,Z1168⟩,Z1633,Z2337⟩,⟨⟨(R u71 Z714 71),Z3255,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1312,(R u107 Z1780 107),Z2571⟩,⟨⟨(R Z892 u66 66),Z3525,(R Z892 u66 66),(R Z892 u66 66)⟩,(R Z1425 u124 124),(R u6 Z1920 6),Z2680⟩⟩,⟨⟨⟨(R Z442 u2 2),Z2810,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R Z1054 u69 69),Z4049,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1546,(R u107 Z2205 107)⟩,⟨⟨(R Z602 u5 5),Z2908,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1198,(R (R Z4140 u48 48) u112 112),Z1198,Z1198⟩,(R u65 Z1670 65),(R Z2378 u112 112)⟩,⟨⟨Z768,Z3317,Z768,Z768⟩,Z1353,Z1828,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z925,Z3635,Z925,Z925⟩,Z1459,Z1958,Z2713⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2755,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R Z975 u148 148),Z3746,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1490,(R u71 Z2004 71)⟩,⟨⟨Z486,Z2837,Z486,Z486⟩,⟨(R u70 Z1099 70),Z4073,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1575,Z2264⟩,⟨⟨(R u6 Z644 6),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1237,Z4167,Z1237,Z1237⟩,(R Z1718 u2 2),(R u57 Z2497 57)⟩,⟨⟨(R u65 Z828 65),Z3386,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1380,Z1850,Z2643⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2777,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z995,Z4016,Z995,Z995⟩,Z1513,(R u57 Z2074 57)⟩,⟨⟨Z528,Z2857,Z528,Z528⟩,⟨(R u71 Z1139 71),(R (R Z4094 u48 48) u112 112),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R Z1613 u64 64) u160 160),Z2311⟩,⟨⟨(R u70 Z679 70),Z3231,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1292 u58 58) u154 154),Z1746,Z2537⟩,⟨⟨(R Z866 u2 2),Z3488,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1402,Z1890,Z2660⟩⟩,⟨⟨⟨(R u65 Z405 65),Z2796,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1031,Z4035,Z1031,Z1031⟩,Z1533,Z2156⟩,⟨⟨Z569,Z2894,Z569,Z569⟩,⟨Z1176,Z4116,Z1176,Z1176⟩,Z1637,(R Z2351 u48 48)⟩,⟨⟨(R u71 Z723 71),(R Z3259 u125 125),(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1320 u122 122),(R u107 Z1789 107),Z2579⟩,⟨⟨(R Z897 u66 66),Z3550,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1430,(R u6 Z1925 6),Z2689⟩⟩,⟨⟨⟨Z450,Z2814,Z450,Z450⟩,⟨(R u6 Z1060 6),(R (R Z4055 u48 48) u112 112),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1552,(R u107 Z2215 107)⟩,⟨⟨Z612,(R u57 Z2926 57),Z612,Z612⟩,⟨Z1207,(R (R Z4145 u48 48) u112 112),Z1207,Z1207⟩,(R u65 Z1682 65),Z2396⟩,⟨⟨(R (R Z789 u72 72) u112 112),Z3321,(R (R Z789 u72 72) u112 112),(R (R Z789 u72 72) u112 112)⟩,Z1357,Z1832,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z931,Z3644,Z931,Z931⟩,Z1466,(R u7 Z1968 7),(R (R Z2725 u61 61) u181 181)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2736,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z942,Z3663,Z942,Z942⟩,(R Z1478 u125 125),(R u7 Z1977 7)⟩,⟨⟨Z459,Z2820,Z459,Z459⟩,⟨(R u6 Z1071 6),Z4061,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1562,(R u107 (R Z2220 u105 105) 107)⟩,⟨⟨Z622,(R u121 Z2938 121),Z622,Z622⟩,⟨(R Z1215 u72 72),Z4151,(R Z1215 u72 72),(R Z1215 u72 72)⟩,Z1695,(R u107 Z2420 107)⟩,⟨⟨(R u1 Z798 1),Z3351,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1369,Z1837,Z2627⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2760,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z980,Z3810,Z980,Z980⟩,Z1496,(R (R Z2033 u8 8) u48 48)⟩,⟨⟨Z503,Z2843,Z503,Z503⟩,⟨Z1110,Z4079,Z1110,Z1110⟩,Z1582,Z2281⟩,⟨⟨(R u6 Z653 6),Z3198,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u121 Z1255 121),Z1725,(R u57 Z2506 57)⟩,⟨⟨(R u65 Z837 65),Z3417,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u60 Z1385 60),Z1866,Z2648⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2783,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1000,Z4021,Z1000,Z1000⟩,Z1519,Z2122⟩,⟨⟨(R Z553 u140 140),(R (R Z2880 u64 64) u184 184),(R Z553 u140 140),(R Z553 u140 140)⟩,⟨(R u71 Z1150 71),Z4100,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1622,(R Z2326 u125 125)⟩,⟨⟨(R u7 Z695 7),Z3242,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1298,(R (R Z1771 u3 3) u43 43),Z2560⟩,⟨⟨Z876,Z3500,Z876,Z876⟩,Z1409,(R Z1902 u69 69),(R u60 Z2665 60)⟩⟩,⟨⟨⟨Z424,Z2803,Z424,Z424⟩,⟨Z1039,Z4041,Z1039,Z1039⟩,Z1538,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨Z578,Z2901,Z578,Z578⟩,⟨(R Z1187 u8 8),Z4122,(R Z1187 u8 8),(R Z1187 u8 8)⟩,(R u1 Z1647 1),Z2362⟩,⟨⟨(R u71 Z732 71),Z3294,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1344 u59 59) u155 155),Z1812,(R Z2589 u122 122)⟩,⟨⟨Z907,Z3602,Z907,Z907⟩,(R (R Z1451 u61 61) u157 157),(R u70 Z1944 70),(R Z2698 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z2747 u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z949 u67 67),Z3690,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1482,(R u71 Z1993 71)⟩,⟨⟨(R Z468 u66 66),Z2829,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u6 Z1077 6),Z4065,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1566,(R u60 Z2237 60)⟩,⟨⟨(R Z630 u69 69),(R u121 (R u107 Z3037 107) 121),(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u57 Z1225 57),Z4156,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1701,(R u107 Z2425 107)⟩,⟨⟨(R u1 Z806 1),Z3375,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1373,Z1842,Z2633⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2765,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z986,Z3818,Z986,Z986⟩,Z1502,Z2043⟩,⟨⟨(R u107 Z510 107),Z2847,(R u107 Z510 107),(R u107 Z510 107)⟩,⟨(R u7 Z1122 7),Z4084,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1586,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u70 Z667 70),(R (R Z3205 u122 122) u125 125),(R u70 Z667 70),(R u70 Z667 70)⟩,(R u121 Z1261 121),Z1733,(R u121 Z2522 121)⟩,⟨⟨Z847,Z3441,Z847,Z847⟩,Z1389,Z1879,(R u60 Z2652 60)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z2787,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1004,Z4027,Z1004,Z1004⟩,Z1525,Z2135⟩,⟨⟨Z557,(R (R Z2885 u64 64) u184 184),Z557,Z557⟩,⟨(R u71 Z1156 71),Z4106,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1629,Z2334⟩,⟨⟨(R u7 Z703 7),Z3246,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1306,Z1775,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z884,Z3519,Z884,Z884⟩,Z1418,(R u6 Z1914 6),Z2676⟩⟩,⟨⟨⟨Z434,Z2807,Z434,Z434⟩,⟨Z1048,Z4046,Z1048,Z1048⟩,Z1543,(R u107 Z2202 107)⟩,⟨⟨Z596,Z2905,Z596,Z596⟩,⟨Z1193,Z4135,Z1193,Z1193⟩,(R u1 Z1655 1),Z2374⟩,⟨⟨Z751,(R (R Z3313 u112 112) u124 124),Z751,Z751⟩,(R (R Z1348 u59 59) u155 155),(R Z1825 u164 164),Z2594⟩,⟨⟨(R Z919 u3 3),Z3613,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1455,(R u70 Z1950 70),Z2704⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R Z2752 u125 125),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z954,Z3701,Z954,Z954⟩,Z1486,(R u71 Z2000 71)⟩,⟨⟨Z474,Z2834,Z474,Z474⟩,⟨(R u70 Z1093 70),Z4070,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1571,(R u107 Z2251 107)⟩,⟨⟨(R u6 Z638 6),(R u121 (R u107 Z3041 107) 121),(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u57 Z1232 57),Z4161,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1710,(R u57 Z2490 57)⟩,⟨⟨(R u65 Z821 65),Z3382,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1377,Z1847,Z2640⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2770,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z991,Z3866,Z991,Z991⟩,Z1510,(R (R Z2063 u72 72) u112 112)⟩,⟨⟨(R u107 Z519 107),Z2854,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨(R u7 Z1129 7),Z4089,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1609 u64 64) u160 160),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u70 Z674 70),(R (R Z3209 u122 122) u125 125),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1275,(R Z1743 u66 66),(R u121 Z2529 121)⟩,⟨⟨Z858,Z3470,Z858,Z858⟩,(R u60 Z1393 60),Z1884,(R u60 Z2656 60)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z2792,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1025 u5 5),Z4032,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1530,(R (R Z2142 u58 58) u170 170)⟩,⟨⟨Z564,Z2891,Z564,Z564⟩,⟨Z1170,Z4111,Z1170,Z1170⟩,Z1634,Z2339⟩,⟨⟨(R u71 Z717 71),Z3256,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1317 u122 122),(R u107 Z1783 107),Z2573⟩,⟨⟨(R Z894 u66 66),Z3545,(R Z894 u66 66),(R Z894 u66 66)⟩,(R Z1426 u124 124),(R u6 Z1921 6),Z2683⟩⟩,⟨⟨⟨(R Z443 u2 2),Z2811,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R Z1055 u69 69),Z4050,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1547,(R u107 Z2206 107)⟩,⟨⟨Z607,Z2909,Z607,Z607⟩,⟨Z1200,(R (R Z4141 u48 48) u112 112),Z1200,Z1200⟩,(R u65 Z1673 65),(R Z2379 u112 112)⟩,⟨⟨Z771,Z3318,Z771,Z771⟩,Z1354,Z1829,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z926,Z3639,Z926,Z926⟩,Z1460,(R u7 Z1962 7),(R (R Z2721 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z2756,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R Z976 u148 148),Z3749,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1491,Z2005⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z2838,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,⟨(R u70 Z1100 70),Z4075,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1576,(R (R Z2275 u112 112) u124 124)⟩,⟨⟨(R u6 Z647 6),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u6 Z647 6),(R u6 Z647 6)⟩,(R u121 Z1246 121),Z1720,(R u57 Z2499 57)⟩,⟨⟨(R u65 Z830 65),Z3388,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1381,Z1851,Z2644⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2778,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z996,Z4017,Z996,Z996⟩,Z1514,(R u57 Z2081 57)⟩,⟨⟨Z529,Z2858,Z529,Z529⟩,⟨(R u71 Z1142 71),Z4095,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1614,Z2317⟩,⟨⟨Z682,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z682,Z682⟩,(R (R Z1293 u58 58) u154 154),Z1749,Z2541⟩,⟨⟨(R Z868 u2 2),Z3489,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1403,Z1892,(R u60 Z2661 60)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z2797,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1032,Z4036,Z1032,Z1032⟩,Z1534,Z2158⟩,⟨⟨Z574,Z2896,Z574,Z574⟩,⟨Z1178,Z4117,Z1178,Z1178⟩,Z1638,(R Z2353 u48 48)⟩,⟨⟨(R u71 Z726 71),(R Z3260 u125 125),(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1321 u122 122),(R Z1795 u67 67),Z2580⟩,⟨⟨Z898,Z3555,Z898,Z898⟩,Z1431,(R u70 Z1935 70),Z2692⟩⟩,⟨⟨⟨Z451,Z2815,Z451,Z451⟩,⟨(R u6 Z1063 6),Z4056,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1553,(R u107 Z2216 107)⟩,⟨⟨Z613,(R u57 Z2927 57),Z613,Z613⟩,⟨(R Z1210 u72 72),(R (R Z4146 u48 48) u112 112),(R Z1210 u72 72),(R Z1210 u72 72)⟩,(R u65 Z1685 65),Z2398⟩,⟨⟨(R (R Z790 u72 72) u112 112),Z3323,(R (R Z790 u72 72) u112 112),(R (R Z790 u72 72) u112 112)⟩,Z1360,Z1833,Z2623⟩,⟨⟨Z933,Z3645,Z933,Z933⟩,Z1468,(R u7 Z1971 7),(R (R Z2726 u61 61) u181 181)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2738,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z945 u67 67),Z3668,(R Z945 u67 67),(R Z945 u67 67)⟩,(R Z1479 u125 125),(R u7 Z1978 7)⟩,⟨⟨Z460,Z2821,Z460,Z460⟩,⟨(R u6 Z1073 6),Z4062,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1563,(R u107 Z2221 107)⟩,⟨⟨Z625,(R u121 Z2943 121),Z625,Z625⟩,⟨Z1216,Z4152,Z1216,Z1216⟩,Z1696,(R u107 Z2421 107)⟩,⟨⟨(R u1 Z800 1),Z3352,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1370,Z1838,Z2629⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2761,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z981,Z3813,Z981,Z981⟩,Z1497,(R (R Z2035 u8 8) u48 48)⟩,⟨⟨(R u107 Z504 107),Z2844,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u7 Z1116 7),Z4081,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1583,Z2283⟩,⟨⟨(R Z656 u142 142),Z3199,(R Z656 u142 142),(R Z656 u142 142)⟩,(R u121 Z1257 121),Z1727,Z2511⟩,⟨⟨Z840,Z3424,Z840,Z840⟩,Z1386,Z1869,(R u60 Z2649 60)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z2784,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1001,(R (R Z4024 u48 48) u112 112),Z1001,Z1001⟩,Z1520,Z2124⟩,⟨⟨Z554,(R (R Z2881 u64 64) u184 184),Z554,Z554⟩,⟨(R u71 Z1152 71),Z4101,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1623,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u7 Z697 7),Z3243,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1300,(R (R Z1772 u3 3) u43 43),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z878,Z3501,Z878,Z878⟩,Z1412,(R Z1904 u69 69),Z2666⟩⟩,⟨⟨⟨Z425,Z2804,Z425,Z425⟩,⟨Z1041,Z4042,Z1041,Z1041⟩,Z1539,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨Z579,Z2902,Z579,Z579⟩,⟨(R Z1189 u8 8),(R (R Z4132 u48 48) u112 112),(R Z1189 u8 8),(R Z1189 u8 8)⟩,(R u1 Z1649 1),Z2363⟩,⟨⟨Z735,Z3299,Z735,Z735⟩,(R (R Z1345 u59 59) u155 155),(R Z1820 u164 164),(R Z2591 u122 122)⟩,⟨⟨Z911,Z3606,Z911,Z911⟩,(R (R Z1452 u61 61) u157 157),(R u70 Z1946 70),(R Z2699 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z2748 u125 125),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z950 u67 67),Z3691,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1483,(R u71 Z1994 71)⟩,⟨⟨(R Z469 u66 66),Z2830,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u70 Z1086 70),Z4066,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1567,Z2238⟩,⟨⟨(R Z631 u69 69),(R u121 Z3038 121),(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u57 Z1226 57),Z4157,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1704,(R u107 Z2427 107)⟩,⟨⟨(R u1 Z808 1),Z3376,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1374,Z1843,Z2636⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2766,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z988,Z3823,Z988,Z988⟩,Z1505,Z2049⟩,⟨⟨Z512,Z2849,Z512,Z512⟩,⟨(R u7 Z1124 7),Z4085,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1587,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u70 Z668 70),(R (R Z3206 u122 122) u125 125),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1263,Z1736,(R u121 Z2523 121)⟩,⟨⟨Z849,Z3443,Z849,Z849⟩,(R u60 Z1390 60),Z1880,Z2653⟩⟩,⟨⟨⟨(R u1 Z383 1),Z2788,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1013,Z4028,Z1013,Z1013⟩,Z1526,(R (R Z2138 u58 58) u170 170)⟩,⟨⟨Z558,Z2886,Z558,Z558⟩,⟨Z1158,Z4107,Z1158,Z1158⟩,Z1631,Z2335⟩,⟨⟨(R u7 Z704 7),Z3247,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1307,(R u107 Z1777 107),Z2568⟩,⟨⟨Z886,Z3521,Z886,Z886⟩,(R Z1423 u124 124),(R u6 Z1915 6),Z2677⟩⟩,⟨⟨⟨Z437,Z2808,Z437,Z437⟩,⟨(R Z1051 u69 69),Z4047,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1544,(R u107 Z2203 107)⟩,⟨⟨Z599,Z2906,Z599,Z599⟩,⟨Z1194,Z4138,Z1194,Z1194⟩,(R u1 Z1656 1),(R Z2376 u112 112)⟩,⟨⟨(R (R Z761 u8 8) u48 48),(R (R Z3315 u112 112) u124 124),(R (R Z761 u8 8) u48 48),(R (R Z761 u8 8) u48 48)⟩,Z1350,Z1826,Z2607⟩,⟨⟨(R Z921 u3 3),Z3632,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1456,(R u70 Z1951 70),Z2706⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2753,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z963,Z3703,Z963,Z963⟩,Z1487,(R u71 Z2002 71)⟩,⟨⟨Z477,Z2835,Z477,Z477⟩,⟨(R u70 Z1095 70),Z4071,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1572,(R u107 Z2253 107)⟩,⟨⟨(R u6 Z641 6),Z3158,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u57 Z1234 57),Z4163,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1715 u2 2),(R u57 Z2493 57)⟩,⟨⟨(R u65 Z824 65),Z3384,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1378,Z1848,Z2641⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2771,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z992,Z3868,Z992,Z992⟩,Z1511,(R u57 Z2070 57)⟩,⟨⟨(R Z521 u67 67),Z2855,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨(R u7 Z1130 7),Z4090,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R Z1610 u64 64) u160 160),Z2304⟩,⟨⟨(R u70 Z676 70),(R Z3210 u122 122),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1277,(R Z1744 u66 66),(R u121 Z2531 121)⟩,⟨⟨Z860,Z3471,Z860,Z860⟩,(R u60 Z1394 60),Z1886,Z2657⟩⟩,⟨⟨⟨(R u65 Z399 65),Z2793,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1027 u5 5),Z4033,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1531,(R (R Z2143 u58 58) u170 170)⟩,⟨⟨Z566,Z2892,Z566,Z566⟩,⟨Z1172,Z4112,Z1172,Z1172⟩,Z1635,Z2346⟩,⟨⟨(R u71 Z720 71),Z3257,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1318 u122 122),Z1784,Z2574⟩,⟨⟨(R Z895 u66 66),Z3546,(R Z895 u66 66),(R Z895 u66 66)⟩,(R Z1427 u124 124),(R u6 Z1923 6),Z2685⟩⟩,⟨⟨⟨(R Z446 u2 2),Z2812,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R Z1056 u69 69),Z4051,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1549,(R u107 Z2213 107)⟩,⟨⟨Z609,Z2910,Z609,Z609⟩,⟨Z1202,(R (R Z4142 u48 48) u112 112),Z1202,Z1202⟩,(R u65 Z1676 65),(R Z2381 u112 112)⟩,⟨⟨Z777,Z3319,Z777,Z777⟩,Z1355,Z1830,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z928,Z3641,Z928,Z928⟩,Z1462,(R u7 Z1965 7),(R (R Z2722 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2757,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R Z977 u148 148),Z3754,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1492,Z2011⟩,⟨⟨(R (R Z499 u3 3) u43 43),Z2839,(R (R Z499 u3 3) u43 43),(R (R Z499 u3 3) u43 43)⟩,⟨(R u70 Z1102 70),Z4076,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1578,Z2276⟩,⟨⟨(R u6 Z648 6),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u6 Z648 6),(R u6 Z648 6)⟩,(R u121 Z1249 121),Z1721,(R u57 Z2502 57)⟩,⟨⟨(R u65 Z832 65),Z3390,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u60 Z1382 60),Z1852,Z2645⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2780,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z997,Z4018,Z997,Z997⟩,Z1516,(R u57 Z2083 57)⟩,⟨⟨(R Z550 u140 140),Z2859,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨(R u71 Z1144 71),Z4096,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1615,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z686,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z686,Z686⟩,(R (R Z1294 u58 58) u154 154),Z1752,Z2547⟩,⟨⟨Z872,Z3491,Z872,Z872⟩,Z1404,Z1895,(R u60 Z2662 60)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z2800,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1034,Z4037,Z1034,Z1034⟩,Z1535,Z2161⟩,⟨⟨Z575,Z2898,Z575,Z575⟩,⟨Z1181,Z4118,Z1181,Z1181⟩,Z1639,(R Z2355 u48 48)⟩,⟨⟨(R u71 Z727 71),(R Z3261 u125 125),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1322,Z1799,Z2583⟩,⟨⟨Z900,Z3557,Z900,Z900⟩,Z1439,(R u70 Z1938 70),(R Z2694 u124 124)⟩⟩,⟨⟨⟨Z453,Z2817,Z453,Z453⟩,⟨(R u6 Z1065 6),Z4057,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1555,(R u107 (R Z2217 u105 105) 107)⟩,⟨⟨Z616,(R u57 Z2928 57),Z616,Z616⟩,⟨(R Z1212 u72 72),Z4147,(R Z1212 u72 72),(R Z1212 u72 72)⟩,(R Z1687 u105 105),(R (R Z2404 u43 43) u48 48)⟩,⟨⟨(R (R Z791 u72 72) u112 112),Z3325,(R (R Z791 u72 72) u112 112),(R (R Z791 u72 72) u112 112)⟩,Z1362,Z1834,Z2624⟩,⟨⟨Z935,Z3649,Z935,Z935⟩,Z1471,(R u7 Z1973 7),Z2729⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2437641 ok2437641)
