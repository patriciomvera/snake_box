import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2438848 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375433) (lf 155653) (lf 155653)) (node (lf 89464347826477860678582308) (lf 136353669906516) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 128107668906181) (lf 62129454243881)) (node (node (lf 1695879) (lf 3539315) (lf 1695879) (lf 1695879)) (lf 12819226795) (lf 123709085573321) (lf 1153054011731804368)) (node (node (lf 7895918115861830975622) (lf 1105937) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16711622825) (lf 123709622493385) (lf 141304359002337)) (node (node (lf 2214846487) (lf 102264782405656) (lf 2214846487) (lf 2214846487)) (lf 12819325087) (lf 9298154428528259072156) (lf 3522847))) (node (node (node (lf 1220741) (lf 3473749) (lf 1220741) (lf 1220741)) (node (lf 6789194545579406164104) (lf 138553095848026) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 120410416455883) (lf 136905372803241)) (node (node (lf 1812111379) (lf 3539325) (lf 1812111379) (lf 1812111379)) (lf 797232803100295312) (lf 6107619411) (lf 141303956185273)) (node (node (lf 119307280490633) (lf 14630469639) (lf 119307280490633) (lf 119307280490633)) (lf 94905178115550791936065562) (lf 52233044189211) (lf 3219847)) (node (node (lf 14966579355) (lf 117659019165736) (lf 14966579355) (lf 14966579355)) (lf 1441184869865881632) (lf 123710025162959) (lf 3424553))) (node (node (node (lf 6198790635083801870468) (lf 3162463) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288703019) (lf 17046683754) (lf 3288703019) (lf 3288703019)) (lf 14832771277) (lf 1639378441600598060)) (node (node (lf 46732801122323) (lf 10200743941) (lf 46732801122323) (lf 46732801122323)) (lf 11363446580124630417428) (lf 120960776315076) (lf 8255266875)) (node (node (lf 120407060603027) (lf 10200743953) (lf 120407060603027) (lf 120407060603027)) (lf 68723570860085) (lf 120960977551514) (lf 3244301)) (node (node (lf 2886000675) (lf 12080463924) (lf 2886000675) (lf 2886000675)) (lf 1630279) (lf 9371954918370892693662) (lf 3277107))) (node (node (node (lf 1417373) (lf 3178861) (lf 1417373) (lf 1417373)) (lf 3288719403) (lf 14966989007) (lf 69826438291503)) (node (node (lf 7822122132367603810436) (lf 1835013) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1515577) (lf 119311441649815) (lf 1720444884832075838)) (node (node (lf 4093878293) (lf 1835025) (lf 4093878293) (lf 4093878293)) (lf 139100905971869) (lf 121510733455565) (lf 3162391)) (node (node (lf 56628003282983) (lf 116561655005256) (lf 56628003282983) (lf 56628003282983)) (lf 44535120453701) (lf 9445746397716005126304) (lf 3375425)))) (node (node (node (node (lf 548883) (lf 3490121) (lf 548883) (lf 548883)) (node (lf 89464347826477860678565896) (lf 15034138710) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 7969930299079227113608) (lf 66528037642313)) (node (node (lf 927837191354318982) (lf 3424633) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040583343) (lf 132505178579145) (lf 1153054011328954544)) (node (node (lf 18143619751945) (lf 11274616839) (lf 18143619751945) (lf 18143619751945)) (lf 136901614280857) (lf 119311307448473) (lf 141304224751857)) (node (node (lf 4228112411) (lf 119856968712216) (lf 4228112411) (lf 4228112411)) (lf 17114325167) (lf 69825364451415) (lf 3326241))) (node (node (node (lf 73735) (lf 3408215) (lf 73735) (lf 73735)) (node (lf 8560118009301034107016) (lf 16107962480) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1679437) (lf 7449960523)) (node (node (lf 3422740499) (lf 3441023) (lf 3422740499) (lf 3422740499)) (lf 3557187619) (lf 6107586579) (lf 140754200363192)) (node (node (lf 7969822190145161576596) (lf 835591) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 104466222637226) (lf 52232909905947) (lf 3293443)) (node (node (lf 1318945) (lf 11275157544) (lf 1318945) (lf 1318945)) (lf 11880072519325024026691) (lf 140202833862815) (lf 3162411))) (node (node (node (lf 368657) (lf 3342687) (lf 368657) (lf 368657)) (node (lf 401453) (lf 138555109113976) (lf 401453) (lf 401453)) (lf 5436465227) (lf 62129856929839)) (node (node (lf 46732801187861) (lf 12080021509) (lf 46732801187861) (lf 46732801187861)) (lf 103916265447573) (lf 120960574849172) (lf 68727731888189)) (node (node (lf 120409073901723) (lf 12080021521) (lf 120409073901723) (lf 120409073901723)) (lf 4094074909) (lf 68725718605909) (lf 3162383)) (node (node (lf 29139809902627) (lf 139650057355316) (lf 29139809902627) (lf 29139809902627)) (lf 56630151028807) (lf 141302345490653) (lf 3391797))) (node (node (node (lf 253969) (lf 3285391) (lf 253969) (lf 253969)) (lf 3154468903) (lf 16040714443) (lf 140203907735727)) (node (node (lf 47830433718291) (lf 868357) (lf 47830433718291) (lf 47830433718291)) (lf 31339638497305) (lf 999917878962077846) (lf 14093884496544365527102)) (node (node (lf 10805813403) (lf 868369) (lf 10805813403) (lf 10805813403)) (lf 1135011022429847708) (lf 139103053766813) (lf 3408153)) (node (node (lf 11745435815) (lf 13422608456) (lf 11745435815) (lf 11745435815)) (lf 12101424440460528091144) (lf 1908901) (lf 3522881)))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 1204359) (lf 1204359)) (node (lf 128104447402149) (lf 136353804124246) (lf 128104447402149) (lf 128104447402149)) (lf 8560262142083443753096) (lf 13282196226605859799080)) (node (node (lf 401425) (lf 3539321) (lf 401425) (lf 401425)) (lf 7583703087) (lf 8855378520966094717072) (lf 203417839091762)) (node (node (lf 10330428900450345598984) (lf 12482723847) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 33539064487979) (lf 136904298930329) (lf 1157564759124410608)) (node (node (lf 6375858207) (lf 131951596797976) (lf 6375858207) (lf 6375858207)) (lf 4228358193) (lf 69825364418639) (lf 3227941))) (node (node (node (lf 1122439) (lf 3539287) (lf 1122439) (lf 1122439)) (node (lf 58827831861283) (lf 868454) (lf 58827831861283) (lf 58827831861283)) (lf 663629) (lf 7584178253)) (node (node (lf 10134659219) (lf 57349) (lf 10134659219) (lf 10134659219)) (lf 11289668610479358230546) (lf 1531274456545771588) (lf 8523849851)) (node (node (lf 1269787) (lf 16107044871) (lf 1269787) (lf 1269787)) (lf 104466155389082) (lf 104576584825607806998102042) (lf 3449251)) (node (node (lf 10625473221738958618640) (lf 139649252048936) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 46734412161093) (lf 140202699612367) (lf 3440943))) (node (node (node (lf 630829) (lf 3424615) (lf 630829) (lf 630829)) (lf 11879686315) (lf 5302214727) (lf 69826572574799)) (node (node (lf 99516071190675) (lf 13422362629) (lf 99516071190675) (lf 99516071190675)) (lf 101167217803412) (lf 52232641470487) (lf 17181941980)) (node (node (lf 1286173) (lf 13422362641) (lf 1286173) (lf 1286173)) (lf 68723570810925) (lf 68725718556749) (lf 3293455)) (node (node (lf 10773132750418941878276) (lf 119859250413626) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 56630687948871) (lf 141302345490593) (lf 3522869))) (node (node (node (lf 647199) (lf 3441009) (lf 647199) (lf 647199)) (lf 7449468967) (lf 8781650092566125297862) (lf 139654017433774)) (node (node (lf 10256777031044682629126) (lf 16643981317) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 8120639529) (lf 136903762043093) (lf 140203773386943)) (node (node (lf 10805813397) (lf 16643981329) (lf 10805813397) (lf 10805813397)) (lf 4228341791) (lf 139103322218701) (lf 3522841)) (node (node (lf 57727112241189) (lf 138551887888456) (lf 57727112241189) (lf 57727112241189)) (lf 114912455614661) (lf 1612349146718330950) (lf 3490115)))) (node (node (node (node (lf 172037) (lf 3342673) (lf 172037) (lf 172037)) (node (lf 128104447402121) (lf 14630568026) (lf 128104447402121) (lf 128104447402121)) (lf 58829979607107) (lf 16712016073)) (node (node (lf 1450129) (lf 3391869) (lf 1450129) (lf 1450129)) (lf 91882494582086001678942224) (lf 5839167571) (lf 25233924152)) (node (node (lf 119307280507029) (lf 14227767303) (lf 119307280507029) (lf 119307280507029)) (lf 94902964506261946789871642) (lf 9150562459341049888920) (lf 1157563659344281824)) (node (node (lf 12819112095) (lf 98967321215016) (lf 12819112095) (lf 12819112095)) (lf 1441185969646010416) (lf 123710025195735) (lf 3227943))) (node (node (node (lf 40134926082057) (lf 3178845) (lf 40134926082057) (lf 40134926082057)) (node (lf 102816082665643) (lf 17046683750) (lf 102816082665643) (lf 102816082665643)) (lf 14027432139) (lf 8389533773)) (node (node (lf 1220629) (lf 139269) (lf 1220629) (lf 1220629)) (lf 33538661834789) (lf 1531274456545656852) (lf 8523833451)) (node (node (lf 50031738740763) (lf 16912449543) (lf 50031738740763) (lf 50031738740763)) (lf 4094124061) (lf 122610245001371) (lf 3383707)) (node (node (lf 1008894837821472912) (lf 117659824472116) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 13758963909) (lf 9371954918371161194702) (lf 3309873))) (node (node (node (lf 1679505) (lf 3178857) (lf 1679505) (lf 1679505)) (lf 12685025453) (lf 7449731143) (lf 61030076833839)) (node (node (lf 117108525703317) (lf 14362001413) (lf 117108525703317) (lf 117108525703317)) (lf 12752191638) (lf 1540278906820018198) (lf 140754468700348)) (node (node (lf 6241361947) (lf 14362001425) (lf 6241361947) (lf 6241361947)) (lf 139100906021045) (lf 123709890978005) (lf 3178773)) (node (node (lf 12148121765) (lf 131953878499386) (lf 12148121765) (lf 12148121765)) (lf 113263121064070) (lf 141302345474209) (lf 3440955))) (node (node (node (lf 1433745) (lf 3391859) (lf 1433745) (lf 1433745)) (lf 11879702695) (lf 12396716465226540220432) (lf 13577312605488242360368)) (node (node (lf 14429659287) (lf 17046683653) (lf 14429659287) (lf 14429659287)) (lf 12416622761) (lf 123709622509721) (lf 1153061708313116862)) (node (node (lf 14832345237) (lf 17046683665) (lf 14832345237) (lf 14832345237)) (lf 69823216705583) (lf 9298167940976811344076) (lf 3277083)) (node (node (lf 26940786647049) (lf 15034122324) (lf 26940786647049) (lf 26940786647049)) (lf 128107668906183) (lf 1612349146650951718) (lf 3342661))))) (node (node (node (node (node (lf 286725) (lf 3408201) (lf 286725) (lf 286725)) (node (lf 89464347790445215167578120) (lf 138552693194836) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 119310502109321) (lf 66527500755017)) (node (node (lf 1433759) (lf 3252619) (lf 1433759) (lf 1433759)) (lf 16040452267) (lf 132505178595529) (lf 1153054011731804336)) (node (node (lf 1253401) (lf 1187975) (lf 1253401) (lf 1253401)) (lf 16711622809) (lf 136904298930389) (lf 141304358969585)) (node (node (lf 4228128799) (lf 109961363914776) (lf 4228128799) (lf 4228128799)) (lf 17114325179) (lf 9298167940976408625308) (lf 3178785))) (node (node (node (lf 1351813) (lf 3490133) (lf 1351813) (lf 1351813)) (node (lf 8560118009301034123428) (lf 139652607492186) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13826097355) (lf 132506789159081)) (node (node (lf 3422724115) (lf 3359103) (lf 3422724115) (lf 3422724115)) (lf 1080961229026328720) (lf 5839151171) (lf 141303956054201)) (node (node (lf 119309428007061) (lf 14630838362) (lf 119309428007061) (lf 119309428007061)) (lf 105016045559963) (lf 51133398278171) (lf 3227907)) (node (node (lf 12819095703) (lf 119858042454056) (lf 12819095703) (lf 12819095703)) (lf 4765294659) (lf 140202833862871) (lf 3457321))) (node (node (node (lf 7379382255801213173892) (lf 3211615) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3020251173) (lf 136355548954736) (lf 3020251173) (lf 3020251173)) (lf 14832738501) (lf 1957999)) (node (node (lf 29139004497941) (lf 10201636888) (lf 29139004497941) (lf 29139004497941)) (lf 11363464594523139899412) (lf 990910679573102740) (lf 8255135803)) (node (node (lf 120409073885339) (lf 10201735192) (lf 120409073885339) (lf 120409073885339)) (lf 68723570860077) (lf 122060489179290) (lf 3260685)) (node (node (lf 3422871587) (lf 131953475846196) (lf 3422871587) (lf 3422871587)) (lf 47833655337027) (lf 9371950412022486253726) (lf 3309875))) (node (node (node (lf 1679517) (lf 3195245) (lf 1679517) (lf 1679517)) (lf 3288719399) (lf 16040730831) (lf 110620845065368920025317422)) (node (node (lf 7822230220957683957892) (lf 1835141) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3825639465) (lf 122060287959238) (lf 1720444884831944766)) (node (node (lf 6241361941) (lf 1835153) (lf 6241361941) (lf 6241361941)) (lf 851282596235411612) (lf 139103053766869) (lf 3227927)) (node (node (lf 56628003266595) (lf 117661166649416) (lf 56628003266595) (lf 56628003266595)) (lf 57729259987013) (lf 9445746397715736690848) (lf 3408193)))) (node (node (node (node (lf 548899) (lf 3539273) (lf 548899) (lf 548899)) (node (lf 97318121824421) (lf 14362132566) (lf 97318121824421) (lf 97318121824421)) (lf 8560226109437932765320) (lf 66528037642281)) (node (node (lf 1187857) (lf 3449251) (lf 1187857) (lf 1187857)) (lf 8781505959783715651750) (lf 132506252353741) (lf 1007699)) (node (node (lf 84626873552489231146975240) (lf 11275395112) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 136901614182553) (lf 136903762026649) (lf 141304224751841)) (node (node (lf 6375596059) (lf 15033630744) (lf 6375596059) (lf 6375596059)) (lf 17114325151) (lf 52232909938719) (lf 3457315))) (node (node (node (lf 188423) (lf 3424599) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 16644833400) (lf 1400875) (lf 1400875)) (lf 630859) (lf 7449960491)) (node (node (lf 3422773267) (lf 3473791) (lf 3422773267) (lf 3422773267)) (lf 3557187603) (lf 1744981) (lf 140754200232120)) (node (node (lf 7969822186296669536392) (lf 1106022) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 104466222637210) (lf 104576584825608357357961290) (lf 3326211)) (node (node (lf 2214846493) (lf 131952670539816) (lf 2214846493) (lf 2214846493)) (lf 1613893) (lf 122610245099727) (lf 3195179))) (node (node (node (lf 630801) (lf 3514795) (lf 630801) (lf 630801)) (node (lf 4094009381) (lf 139654620758136) (lf 4094009381) (lf 4094009381)) (lf 5436465223) (lf 69826572574823)) (node (node (lf 83417800140907063963435012) (lf 12080685108) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 103915996881045) (lf 990910679573102740) (lf 8389369917)) (node (node (lf 120409073868947) (lf 12080783412) (lf 120409073868947) (lf 120409073868947)) (lf 8389107765) (lf 51133398294557) (lf 3211535)) (node (node (lf 29140078370853) (lf 109963645616186) (lf 29140078370853) (lf 29140078370853)) (lf 56630687899719) (lf 123710025212065) (lf 3424565))) (node (node (node (lf 385041) (lf 3309935) (lf 385041) (lf 385041)) (lf 4228243499) (lf 14966972615) (lf 139654084813006)) (node (node (lf 47830836387863) (lf 1089642) (lf 47830836387863) (lf 47830836387863)) (lf 66524279119913) (lf 122060220711062) (lf 141304358887647)) (node (node (lf 10537361557) (lf 1187946) (lf 10537361557) (lf 10537361557)) (lf 1135011022027194524) (lf 123709890928845) (lf 3424537)) (node (node (lf 95668787273862) (lf 13422641224) (lf 95668787273862) (lf 95668787273862)) (lf 12101532526851584983048) (lf 1613989) (lf 3547567)))) (node (node (node (node (lf 9798992004) (lf 3178833) (lf 9798992004) (lf 9798992004)) (node (lf 101716705222823) (lf 138552827412566) (lf 101716705222823) (lf 101716705222823)) (lf 1663051) (lf 16712081641)) (node (node (lf 663569) (lf 3187075) (lf 663569) (lf 663569)) (lf 3288703017) (lf 8855446076609906966672) (lf 2039929)) (node (node (lf 10330428900450345582600) (lf 12483354682) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 33539064487963) (lf 136903761928345) (lf 1157564759124410592)) (node (node (lf 86441664369572614550798358) (lf 136349643374616) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4228358177) (lf 69825364418591) (lf 3309861))) (node (node (node (lf 1237127) (lf 3359067) (lf 1237127) (lf 1237127)) (node (lf 10994520702001000833058) (lf 16107044966) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6241755205) (lf 7584178221)) (node (node (lf 10403094675) (lf 1105925) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 1531274456545771540) (lf 8389615723)) (node (node (lf 32437673631771) (lf 16107233392) (lf 32437673631771) (lf 32437673631771)) (lf 1548349) (lf 122610379350219) (lf 3482023)) (node (node (lf 123705863954585) (lf 102266661453876) (lf 123705863954585) (lf 123705863954585)) (lf 11953832472922519257092) (lf 140202699612319) (lf 3522863))) (node (node (node (lf 9887797121271134814212) (lf 3457383) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11611234469) (lf 6375989323) (lf 69826572574767)) (node (node (lf 117108257235091) (lf 13422862408) (lf 117108257235091) (lf 117108257235091)) (lf 103366241058964) (lf 52232641372183) (lf 17181941948)) (node (node (lf 2214830107) (lf 13422960712) (lf 2214830107) (lf 2214830107)) (lf 68723570810909) (lf 68725718556701) (lf 3326223)) (node (node (lf 99517413531813) (lf 15033909306) (lf 99517413531813) (lf 99517413531813)) (lf 98530627489893313900199942) (lf 123709890961617) (lf 3178809))) (node (node (node (lf 647215) (lf 3457393) (lf 647215) (lf 647215)) (lf 7449600047) (lf 1712209) (lf 1974385)) (node (node (lf 10268893331) (lf 16644087928) (lf 10268893331) (lf 10268893331)) (lf 8120639513) (lf 119311441764505) (lf 140754603065566)) (node (node (lf 12684894365) (lf 16644186232) (lf 12684894365) (lf 12684894365)) (lf 8523341883) (lf 139103322218653) (lf 3162395)) (node (node (lf 26940786663433) (lf 139651399532616) (lf 26940786663433) (lf 26940786663433)) (lf 119310502125765) (lf 1612349146718330918) (lf 3178821)))) (node (node (node (node (lf 303109) (lf 3375445) (lf 303109) (lf 303109)) (node (lf 101716705222821) (lf 14630600794) (lf 101716705222821) (lf 101716705222821)) (lf 12175256455500821782594) (lf 16712016041)) (node (node (lf 1712273) (lf 3416479) (lf 1712273) (lf 1712273)) (lf 132503030849709) (lf 6107603027) (lf 206716307046456)) (node (node (lf 101715631349911) (lf 14228185172) (lf 101715631349911) (lf 101715631349911)) (lf 94905178124558541550665770) (lf 9150593986187843141784) (lf 3162371)) (node (node (lf 14966595743) (lf 102265856147496) (lf 14966595743) (lf 14966595743)) (lf 1441185969646010400) (lf 123710025195727) (lf 3309863))) (node (node (node (lf 79790579942186610048679940) (lf 3195229) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11678351531) (lf 16107044970) (lf 11678351531) (lf 11678351531)) (lf 13758980293) (lf 8389533741)) (node (node (lf 29138736029715) (lf 1187845) (lf 29138736029715) (lf 29138736029715)) (lf 33538661834773) (lf 121510599237829) (lf 8523833435)) (node (node (lf 50031738707987) (lf 16912539772) (lf 50031738707987) (lf 50031738707987)) (lf 8389107771) (lf 122060556427466) (lf 3178761)) (node (node (lf 2617548835) (lf 119858847760436) (lf 2617548835) (lf 2617548835)) (lf 14295834821) (lf 8265145767599913156766) (lf 3162419))) (node (node (node (lf 1286277) (lf 3228009) (lf 1286277) (lf 1286277)) (lf 12684992677) (lf 7449862223) (lf 69826438324303)) (node (node (lf 117110136316053) (lf 14362386518) (lf 117110136316053) (lf 117110136316053)) (lf 12349390998) (lf 1540282755446259734) (lf 2089087)) (node (node (lf 2214830101) (lf 14362484822) (lf 2214830101) (lf 2214830101)) (lf 139100906021037) (lf 123709890977997) (lf 3195157)) (node (node (lf 810742502202318980) (lf 136351925076026) (lf 810742502202318980) (lf 810742502202318980)) (lf 117661167575174) (lf 9445746397716005191888) (lf 3522875))) (node (node (node (lf 1695889) (lf 3424627) (lf 1695889) (lf 1695889)) (lf 12819243183) (lf 114912858317001) (lf 141303419363561)) (node (node (lf 10671546515) (lf 17046741118) (lf 10671546515) (lf 10671546515)) (lf 12416622745) (lf 136903762043081) (lf 140203706269886)) (node (node (lf 14832607389) (lf 17046839422) (lf 14832607389) (lf 14832607389)) (lf 69823216705567) (lf 8265136760400524181660) (lf 3490077)) (node (node (lf 57727649128485) (lf 14227914836) (lf 57727649128485) (lf 57727649128485)) (lf 119311039013061) (lf 1908841) (lf 3162439))))) (node (node (node (node (node (lf 286727) (lf 3424585) (lf 286727) (lf 286727)) (node (lf 89464347826474012186542088) (lf 139652204838996) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 128106595131529) (lf 66527500754985)) (node (node (lf 1695903) (lf 3375481) (lf 1695903) (lf 1695903)) (lf 12819226791) (lf 132506252353743) (lf 1085498367650955440)) (node (node (lf 18143619768341) (lf 10200743943) (lf 18143619768341) (lf 18143619768341)) (lf 101716973658265) (lf 123709622493337) (lf 141304358969569)) (node (node (lf 6375612447) (lf 116558433779736) (lf 6375612447) (lf 6375612447)) (lf 140200551866543) (lf 1826911) (lf 3211553))) (node (node (node (lf 1613957) (lf 3539285) (lf 1613957) (lf 1613957)) (node (lf 8560118005452542083208) (lf 1835110) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 14631403723) (lf 136904835670185)) (node (node (lf 5570207763) (lf 3383707) (lf 5570207763) (lf 5570207763)) (lf 1080961229026295952) (lf 5839151123) (lf 136904835801273)) (node (node (lf 6789122479188201341064) (lf 1835015) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916399583387) (lf 51133398212635) (lf 3252619)) (node (node (lf 14966579351) (lf 15033761832) (lf 14966579351) (lf 14966579351)) (lf 5033746499) (lf 123710025162911) (lf 3506473))) (node (node (node (lf 7379454313395251101828) (lf 3277151) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 368683) (lf 138554572243056) (lf 368683) (lf 368683)) (lf 990906280989769924) (lf 62129856929895)) (node (node (lf 46731190542357) (lf 11274616837) (lf 46731190542357) (lf 46731190542357)) (lf 11363464596172608667668) (lf 120960776315028) (lf 2072701)) (node (node (lf 102815008776339) (lf 11274616849) (lf 102815008776339) (lf 102815008776339)) (lf 68723570860061) (lf 1810525) (lf 3293453)) (node (node (lf 10699336765825203077155) (lf 136351522422836) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 56629748359235) (lf 123710025212121) (lf 3326259))) (node (node (node (lf 1679533) (lf 3309933) (lf 1679533) (lf 1679533)) (lf 4228259887) (lf 13893198023) (lf 110621361578709332567638062)) (node (node (lf 7822230220957885309060) (lf 835589) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3825639449) (lf 122060287959190) (lf 14093884496544365527102)) (node (node (lf 6241624093) (lf 835601) (lf 6241624093) (lf 6241624093)) (lf 1135011022429913260) (lf 121510733455517) (lf 3277079)) (node (node (lf 10846892702916925472774) (lf 119860189937736) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 40136939708425) (lf 9445746396616225063072) (lf 3440961)))) (node (node (node (node (lf 9518817198302440767492) (lf 3162443) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 101716168335525) (lf 14362165334) (lf 101716168335525) (lf 101716168335525)) (lf 8560262138234951729288) (lf 62129453998121)) (node (node (lf 139273) (lf 3473785) (lf 139273) (lf 139273)) (lf 1450033) (lf 132506252353737) (lf 1007667)) (node (node (lf 10330428900450345598996) (lf 12080021511) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1116994424494424216) (lf 136904298930377) (lf 141304224686305)) (node (node (lf 4228112407) (lf 10201382936) (lf 4228112407) (lf 4228112407)) (lf 1144019321196232862) (lf 69825364451407) (lf 3178789))) (node (node (node (lf 319495) (lf 3473751) (lf 319495) (lf 319495)) (node (lf 58827831877675) (lf 16913268860) (lf 58827831877675) (lf 58827831877675)) (lf 5436448837) (lf 13355992209000575352874)) (node (node (lf 5570256915) (lf 3506559) (lf 5570256915) (lf 5570256915)) (lf 3959840803) (lf 51132995625029) (lf 136904768684216)) (node (node (lf 7969822190145161576584) (lf 868359) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855787295844155546) (lf 104576584825608357357961242) (lf 3350935)) (node (node (lf 2214846489) (lf 136350717116456) (lf 2214846489) (lf 2214846489)) (lf 46734143692867) (lf 140202699612375) (lf 3244331))) (node (node (node (lf 237573) (lf 3359079) (lf 237573) (lf 237573)) (node (lf 368677) (lf 139654889193596) (lf 368677) (lf 368677)) (lf 6376005711) (lf 62129856897103)) (node (node (lf 83418980732527781374738436) (lf 12482723845) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 103366442524836) (lf 1761367) (lf 1711436586065559612)) (node (node (lf 837756402579759250) (lf 12482723857) (lf 837756402579759250) (lf 837756402579759250)) (lf 8389107757) (lf 68725718605901) (lf 3244303)) (node (node (lf 10773096719422698307588) (lf 116560715481146) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 56630151012419) (lf 141302345490649) (lf 3473717))) (node (node (node (lf 647185) (lf 3342703) (lf 647185) (lf 647185)) (lf 7449468971) (lf 16040714439) (lf 139654084812974)) (node (node (lf 10256524826167014998022) (lf 16107044869) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 66524279119897) (lf 123709622509781) (lf 141304358887615)) (node (node (lf 12684861595) (lf 16107044881) (lf 12684861595) (lf 12684861595)) (lf 1564735) (lf 139103322218709) (lf 3473689)) (node (node (lf 1384489) (lf 131954818023496) (lf 1384489) (lf 1384489)) (lf 12101532530700077023240) (lf 15570862244) (lf 3391811)))) (node (node (node (node (lf 1089541) (lf 3211601) (lf 1089541) (lf 1089541)) (node (lf 128104984289447) (lf 139652339056726) (lf 128104984289447) (lf 128104984289447)) (lf 58829979623499) (lf 16175145161)) (node (node (lf 1187977) (lf 3219847) (lf 1187977) (lf 1187977)) (lf 7583703085) (lf 8855446076609906933904) (lf 25233924200)) (node (node (lf 88520954929301) (lf 13422362631) (lf 88520954929301) (lf 88520954929301)) (lf 34638576115755) (lf 8265118743802991411352) (lf 1157564759124345056)) (node (node (lf 10805829787) (lf 138548666662936) (lf 10805829787) (lf 10805829787)) (lf 4228259873) (lf 12913148743045081579550) (lf 3162407))) (node (node (node (lf 1368199) (lf 3391835) (lf 1368199) (lf 1368199)) (node (lf 10994736874783114616866) (lf 16643981414) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 630853) (lf 8389484621)) (node (node (lf 10403111059) (lf 1089543) (lf 10403111059) (lf 10403111059)) (lf 33538930286643) (lf 1531270608053633044) (lf 8389615707)) (node (node (lf 32437539397651) (lf 16643981319) (lf 32437539397651) (lf 32437539397651)) (lf 4094124085) (lf 122610379350171) (lf 3514795)) (node (node (lf 725166411895472272) (lf 109963242962996) (lf 725166411895472272) (lf 725166411895472272)) (lf 11953868503918561476612) (lf 140202699579599) (lf 3178801))) (node (node (node (lf 1286289) (lf 3506535) (lf 1286289) (lf 1286289)) (lf 12684992683) (lf 7449731147) (lf 69826438324327)) (node (node (lf 117110136283283) (lf 14227767301) (lf 117110136283283) (lf 117110136283283)) (lf 12819308695) (lf 1540282755446358086) (lf 140754468700348)) (node (node (lf 1946378261) (lf 14227767313) (lf 1946378261) (lf 1946378261)) (lf 103916399665325) (lf 12839352759550854397980) (lf 3490067)) (node (node (lf 11611218085) (lf 12483084346) (lf 11611218085) (lf 11611218085)) (lf 98531217785703672605851654) (lf 141302345474265) (lf 3359035))) (node (node (node (lf 9961593105864873607174) (lf 3482023) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 91277957943850287122169894) (lf 62127843434569) (lf 7584210993)) (node (node (lf 118207768879251) (lf 16912449541) (lf 118207768879251) (lf 118207768879251)) (lf 66524279021593) (lf 123709622509769) (lf 140754603065534)) (node (node (lf 14832378013) (lf 16912449553) (lf 14832378013) (lf 14832378013)) (lf 8523341871) (lf 139103053717709) (lf 3195163)) (node (node (lf 57727649128487) (lf 117661971955796) (lf 57727649128487) (lf 57727649128487)) (lf 119311039013063) (lf 1612345848116068390) (lf 3195205)))) (node (node (node (node (lf 565253) (lf 3391829) (lf 565253) (lf 565253)) (node (lf 97318121808009) (lf 131956025983066) (lf 97318121808009) (lf 97318121808009)) (lf 12175328513094859710530) (lf 15638012073)) (node (node (lf 1204243) (lf 3441021) (lf 1204243) (lf 1204243)) (lf 132503030849705) (lf 5704933443) (lf 206716307046456)) (node (node (lf 119309428007063) (lf 14362001415) (lf 119309428007063) (lf 119309428007063)) (lf 94905178124558541550665754) (lf 9150593986187708924056) (lf 3187075)) (node (node (lf 10671579287) (lf 109962437656616) (lf 10671579287) (lf 10671579287)) (lf 1441185969645944864) (lf 140202833862875) (lf 3375401))) (node (node (node (lf 79791760605864921497911300) (lf 3277149) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12483674283) (lf 16643981418) (lf 12483674283) (lf 12483674283)) (lf 14832738507) (lf 1639371844128178220)) (node (node (lf 46730922074131) (lf 1089553) (lf 46730922074131) (lf 46730922074131)) (lf 11363464596172608782372) (lf 121510599237781) (lf 8523833403)) (node (node (lf 10404224882845128286226) (lf 17046683655) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 33539064504365) (lf 122060556427418) (lf 3178765)) (node (node (lf 2885984291) (lf 15033860148) (lf 2885984291) (lf 2885984291)) (lf 14295867589) (lf 9371954918371161194654) (lf 3195187))) (node (node (node (lf 1417349) (lf 3391851) (lf 1417349) (lf 1417349)) (lf 846773498580123812) (lf 14027448523) (lf 69826438324271)) (node (node (lf 117110136348821) (lf 14630469637) (lf 117110136348821) (lf 117110136348821)) (lf 104465954029718) (lf 12617996332616565440534) (lf 69826438225983)) (node (node (lf 4093911069) (lf 14630469649) (lf 4093911069) (lf 4093911069)) (lf 139100906021021) (lf 139103322218715) (lf 3227925)) (node (node (lf 1368103) (lf 138550948364346) (lf 1368103) (lf 1368103)) (lf 117661570228358) (lf 8302034753247350751392) (lf 3309887))) (node (node (node (lf 1302663) (lf 3473779) (lf 1302663) (lf 1302663)) (lf 16040468655) (lf 123709085573325) (lf 141303419314385)) (node (node (lf 14429642899) (lf 139271) (lf 14429642899) (lf 14429642899)) (lf 16711622837) (lf 119311441666201) (lf 141304359002361)) (node (node (lf 1302559) (lf 92369177608216) (lf 1302559) (lf 1302559)) (lf 11732696719070832476190) (lf 9298167940976811344028) (lf 3522845)) (node (node (lf 57727649128457) (lf 14227947604) (lf 57727649128457) (lf 57727649128457)) (lf 128107132035269) (lf 66528037642343) (lf 3211591))))) (node (node (node (node (node (lf 286739) (lf 3457353) (lf 286739) (lf 286739)) (node (lf 89464347826477860678582280) (lf 119861129461846) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 8560262142083443769540) (lf 57731273269289)) (node (node (lf 1695919) (lf 3408249) (lf 1695919) (lf 1695919)) (lf 16040452263) (lf 123709085556937) (lf 1153054011731607728)) (node (node (lf 18143619768329) (lf 10201653272) (lf 18143619768329) (lf 18143619768329)) (lf 136901614280873) (lf 136903762026697) (lf 141304358904033)) (node (node (lf 2080595991) (lf 117657945423896) (lf 2080595991) (lf 2080595991)) (lf 140200551866527) (lf 52232909938767) (lf 3277089))) (node (node (node (lf 1105927) (lf 3359063) (lf 1105927) (lf 1105927)) (node (lf 8560118009301034123400) (lf 1835114) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 14631420107) (lf 1117024664621220008)) (node (node (lf 1812127763) (lf 3408255) (lf 1812127763) (lf 1812127763)) (lf 3959857203) (lf 6107586627) (lf 140754200363224)) (node (node (lf 7969714099905612644488) (lf 1835143) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015911211163) (lf 52232909905995) (lf 3260675)) (node (node (lf 14966841503) (lf 11275124776) (lf 14966841503) (lf 14966841503)) (lf 5570617411) (lf 140202833862863) (lf 3522857))) (node (node (node (lf 237585) (lf 3318163) (lf 237585) (lf 237585)) (node (lf 3288703013) (lf 139654083887216) (lf 3288703013) (lf 3288703013)) (lf 1695823) (lf 69826572574827)) (node (node (lf 46732801155093) (lf 11275378728) (lf 46732801155093) (lf 46732801155093)) (lf 103916265447589) (lf 118761551593620) (lf 8389615709)) (node (node (lf 120407194820755) (lf 11275477032) (lf 120407194820755) (lf 120407194820755)) (lf 4094074925) (lf 51133398294605) (lf 3326221)) (node (node (lf 1351717) (lf 138550545711156) (lf 1351717) (lf 1351717)) (lf 47834058006599) (lf 123710025212113) (lf 3375413))) (node (node (node (lf 918828892453732484) (lf 3342701) (lf 918828892453732484) (lf 918828892453732484)) (lf 7449485359) (lf 14966972619) (lf 140203907735759)) (node (node (lf 1237015) (lf 1089638) (lf 1237015) (lf 1237015)) (lf 8120639541) (lf 118761685827734) (lf 1720444884026638398)) (node (node (lf 85837127663781805736280084) (lf 1187942) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1135011022429913244) (lf 139103053766861) (lf 3375385)) (node (node (lf 10847144907794593103878) (lf 15034024008) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 12101532530700077023300) (lf 1908933) (lf 3473729)))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 1204357) (lf 1204357)) (node (lf 92919941079177) (lf 131955757547606) (lf 92919941079177) (lf 92919941079177)) (lf 8560262142083443769480) (lf 66527500509225)) (node (node (lf 270353) (lf 3506553) (lf 270353) (lf 270353)) (lf 3288719401) (lf 8265082710607389065360) (lf 679987)) (node (node (lf 10330428896601853558792) (lf 12080701492) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1531963) (lf 123709622395033) (lf 141303956250849)) (node (node (lf 6375596055) (lf 10201415704) (lf 6375596055) (lf 6375596055)) (lf 4228358201) (lf 69825364451359) (lf 3195173))) (node (node (node (lf 581639) (lf 3490135) (lf 581639) (lf 581639)) (node (lf 58827831894059) (lf 17047486590) (lf 58827831894059) (lf 58827831894059)) (lf 6241787981) (lf 8389533803)) (node (node (lf 82814444134824463330082835) (lf 3539327) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959840787) (lf 51132995624981) (lf 1153058409375531192)) (node (node (lf 7969822190145161560200) (lf 1106026) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103366643761306) (lf 104576584816600607743361050) (lf 3416479)) (node (node (lf 2214830105) (lf 138549740404776) (lf 2214830105) (lf 2214830105)) (lf 46734412128323) (lf 122610245099679) (lf 3309867))) (node (node (node (lf 368669) (lf 3408231) (lf 368669) (lf 368669)) (lf 499757) (lf 7449747535) (lf 62129856897071)) (node (node (lf 83418980840616371454885892) (lf 12483338298) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 103366442524820) (lf 52232641470535) (lf 141304224522429)) (node (node (lf 981871590655615122) (lf 12483436602) (lf 981871590655615122) (lf 981871590655615122)) (lf 8389107741) (lf 68725718605853) (lf 3260687)) (node (node (lf 10773132750418740527108) (lf 117660227125306) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 56630687883331) (lf 141302345490641) (lf 3506485))) (node (node (node (lf 385055) (lf 3375473) (lf 385055) (lf 385055)) (lf 4228243495) (lf 16040845519) (lf 131957436039342)) (node (node (lf 10256777027746147745798) (lf 16107217008) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 3825541145) (lf 119311441764553) (lf 141304358756543)) (node (node (lf 14832345243) (lf 16107315312) (lf 14832345243) (lf 14832345243)) (lf 4228341807) (lf 123709890928797) (lf 3490073)) (node (node (lf 26940786663461) (lf 136352864600136) (lf 26940786663461) (lf 26940786663461)) (lf 12101532530700077006856) (lf 61029808136231) (lf 3457347)))) (node (node (node (node (lf 73733) (lf 3244369) (lf 73733) (lf 73733)) (node (lf 128105521160359) (lf 15034171482) (lf 128105521160359) (lf 128105521160359)) (lf 58829979639883) (lf 16175145129)) (node (node (lf 1319057) (lf 3375485) (lf 1319057) (lf 1319057)) (lf 7583703081) (lf 8855446076609772716176) (lf 206716307046456)) (node (node (lf 101715094462613) (lf 13422878792) (lf 101715094462613) (lf 101715094462613)) (lf 34638576115739) (lf 9150593986187843240088) (lf 1157564758855909600)) (node (node (lf 10805829783) (lf 139648178307096) (lf 10805829783) (lf 10805829783)) (lf 4094042145) (lf 12913288357382577569822) (lf 3211559))) (node (node (node (lf 1630343) (lf 3440987) (lf 1630343) (lf 1630343)) (node (lf 10994736881380318609451) (lf 16912449638) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 761933) (lf 8389484589)) (node (node (lf 84672462880915) (lf 1106053) (lf 84672462880915) (lf 84672462880915)) (lf 31339638579221) (lf 12544200348022960848916) (lf 8389615675)) (node (node (lf 50031738724379) (lf 16644104312) (lf 50031738724379) (lf 50031738724379)) (lf 4094124077) (lf 121510733373595) (lf 3547567)) (node (node (lf 1008894837821505680) (lf 116560312827956) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 117111747322053) (lf 140202699579551) (lf 3211569))) (node (node (node (lf 1417361) (lf 3539303) (lf 1417361) (lf 1417361)) (lf 11879686309) (lf 6375989319) (lf 61030076833871)) (node (node (lf 99516339658901) (lf 14228168788) (lf 99516339658901) (lf 99516339658901)) (lf 12752191654) (lf 1540282755446358038) (lf 16980345020)) (node (node (lf 4093878299) (lf 14228267092) (lf 4093878299) (lf 4093878299)) (lf 103916399665309) (lf 12839492372788972978204) (lf 3522835)) (node (node (lf 12148088997) (lf 12483117114) (lf 12148088997) (lf 12148088997)) (lf 118211393167559) (lf 141302345474257) (lf 3391803))) (node (node (node (lf 1302673) (lf 3359091) (lf 1302673) (lf 1302673)) (lf 11879702699) (lf 12396576851988690042896) (lf 7584161841)) (node (node (lf 10671562903) (lf 16912523388) (lf 10671562903) (lf 10671562903)) (lf 11511308765289616048152) (lf 136904298930391) (lf 140754602934462)) (node (node (lf 12684861589) (lf 16912621692) (lf 12684861589) (lf 12684861589)) (lf 8523341855) (lf 139103053717661) (lf 3244315)) (node (node (lf 57728185999399) (lf 119860995244116) (lf 57728185999399) (lf 57728185999399)) (lf 114912455614601) (lf 13208364209916567142438) (lf 3227973)))) (node (node (node (node (lf 1122437) (lf 3424597) (lf 1122437) (lf 1122437)) (node (lf 128105521225897) (lf 136354072559706) (lf 128105521225897) (lf 128105521225897)) (lf 12175328519692063703115) (lf 136905372803273)) (node (node (lf 1543675923) (lf 3473789) (lf 1543675923) (lf 1543675923)) (lf 132503030833321) (lf 5704933395) (lf 141303956185305)) (node (node (lf 101715094446217) (lf 14362402902) (lf 101715094446217) (lf 101715094446217)) (lf 94905178124558541550600218) (lf 1794139) (lf 3195139)) (node (node (lf 12819095707) (lf 116559507521576) (lf 12819095707) (lf 12819095707)) (lf 1441185969377509408) (lf 123710025195679) (lf 3408169))) (node (node (node (lf 110512261243017) (lf 3342685) (lf 110512261243017) (lf 110512261243017)) (node (lf 1417261) (lf 16912449642) (lf 1417261) (lf 1417261)) (lf 14027432133) (lf 1639378441197944876)) (node (node (lf 46731190509587) (lf 1187973) (lf 46731190509587) (lf 46731190509587)) (lf 11363464596172608782356) (lf 121510330671253) (lf 8255266907)) (node (node (lf 10404368998033204142098) (lf 17046757502) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33539064504349) (lf 999920078253801626) (lf 3195149)) (node (node (lf 3422855203) (lf 12080431156) (lf 3422855203) (lf 3422855203)) (lf 954875284611965060) (lf 9371954918371161129118) (lf 3227955))) (node (node (node (lf 1679493) (lf 3457387) (lf 1679493) (lf 1679493)) (lf 1433647) (lf 14027448519) (lf 69826438291535)) (node (node (lf 6641530511650192507012) (lf 14630821978) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12752044182) (lf 122610110881943) (lf 1720444884832075870)) (node (node (lf 6241394717) (lf 14630920282) (lf 6241394717) (lf 6241394717)) (lf 139100905971885) (lf 123709890977949) (lf 3277077)) (node (node (lf 56627600613411) (lf 139650460008506) (lf 56627600613411) (lf 56627600613411)) (lf 1646665) (lf 9445746397716005191840) (lf 3350935))) (node (node (node (lf 1433735) (lf 3506547) (lf 1433735) (lf 1433735)) (lf 11745452199) (lf 132505178595533) (lf 141303419314353)) (node (node (lf 14429708439) (lf 1187847) (lf 14429708439) (lf 14429708439)) (lf 12416524441) (lf 136903762043033) (lf 141304359002353)) (node (node (lf 2214846491) (lf 98966247473176) (lf 2214846491) (lf 2214846491)) (lf 12819325103) (lf 9298167940976811278492) (lf 3408159)) (node (node (lf 89462576903014139050622984) (lf 131955623329876) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 114912455598217) (lf 62129454243913) (lf 3342663))))))
set_option maxRecDepth 524288 in
private def p2438848 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ea45e9818d06da236407388b9000222c41ba80f116a20b643b182df11920c0439281dd118a1d345e280750e722f1c45188e517b7197c36f4bd391b22e9c5e94bd9878213aa5e9cba911b2039c5e988d511c22e6440d8b818e72228c5c04bd785fa1ab25e9c8d901ce22cc54e84e708d62f4c1ec4bd585fa23225e9c8e10b922f461dd84c0979f0d6436b4bcd82960cc25e5c5fb0d111e9e39b87a69793222c3d04bc78b0a13925e2c01b0032005c3ce87c703fe0e441624bc38d9a297e52f87ca9783186c4624bb985c20bbc5dc4bbf879617d25deca5f103d2eee1748bb9918a2ede30d86a8976b141c5d9c6190d592ec62818b6396ca23525adc01d002e2ad417e81dd0d5217ec5b18b5b11a12ebe30c86a6975b006c00c801702260b145ce876896371bd458d86f697570a140444ba991f21c144704a7994f2228a5d3c4f711c12e9617e86aa97472e743f14b9f8ede1cd45cf4ba1889e1b7a5b1c01b002e17ec3128b62973f223c34c4b9d91361f225bdcb7b0dbd2e6e301869a97332aec5cbc8dd172b16642724b9387820faa5c8c48d0c461a225c7c699171b044c5c5c88f1713212c3b74acf8dc6234456788ac970f295c3258af4970b2ddc34b4b838c3e1a9a5c0cb3311c92dfe32a85f896fb1cc44444b7b95e6295a5bcc7b50ee7224c3b94b779112222c3f24b758dc6116c3704b7380ea04fc3a58b71912a1dd25b7caf30dc52db626a84590dbd2dae32886de96d307fc4624b6786b20caa5b1c20511892d8600d801906960b143e38b610f911f9e38288f90e1e23b400d801716c62d9446a85030d5a17ec30d88c5040a0a5c3d183990e661f9a5b2c01d00322d4a5b1c81b103a2d8639c872f11461f8c370867507312d7e19986d296bb007400c801705fa1aac35485030a1a17ec46a88d1093212d440e872f10062d6e1f583cb11c92d6631788e896af1c343684b55877a019a5a9c49909692d4617e82d8969f0cec3664b4d8e661e8a5a5c56d16931c043684b478b0a1b7a5a2cb3f0d312d0e232842296831a6c59fc6cd167b221c59dc89b11312ce627886ac966f13c43554b358036005c17e86ad0d5617ec599820515432a844514abb803a006455d4b338e1e1b8432588ec965f13dc5974b3189da2cbe2d184e4965b23143028b2b8036005c594cab904092c7e45c88b10d32221439c88a30dc61b8422d8b1e964f0d643694b0f803a006444288870e721cbc451881d096a235427684e50b0a168c5874b25962a0af2591c30105b52c862ac853c963f198403a47d18e6e1f4258ec4f715652c6e2db866901112c4e589881c96331ce445186e0962f23241608b158f922c4e3978b11910e1a62587c6e311f12c3617c82da96171cd44114b098782139a583c823160b212c3e74b0390062c0644d881c95ff0c1c3564afd877617b257dc4ed09ca168c2cc88f90d76237257cc7010da52bde34e8af58dc22bce4428af1914a228a577c1d705992bb634e8aeb8be22ba6555888495cf2224445887095cb16b42754ae3879217c2570c80710ea223256fc7050e1623e435888f495bb228c39c8adb910a1a6256cc8b9000622c403a81e70e9a1e66441879895af0c6c3eac7390fa92b561538ad3803600641604ab995721e8a568c3bb08212b3e1f58acd8e6a2022565c5070d4d2b262b686d0958f0f4426a845b0be12b16415888b11512b0e39c8ac190ee1a4255fc4a10b0e0f4426a4abd878217c255dc49b09692ae6399888d0d352ade39c88850d352a5e54b87c89563007400b8ab0956b0bf416d4ab38e1e1a9a558c3eb08960fba557c3d10cae17c2556c2a706820af2555c8a510992aa62218066954f1c1428886aa953f18e431d8052953b13c42724a5588da0a2404449278e061bca29bca270d6628b429b86d714aa2a7c29b8a270d7228bc3598a2d0d7e285c4b1892711c60d741ad8067153a14fc2108a910df52a765138a55153e1ae451783230df5295651386bf142e2a7451386b3145a1ae451788e30d7e285c29b89270da21bfc51486fd0b5a28245158a55110e1cbc3e488850e72209c2c2868d0d161b5c1998359137a0b9c15f80b909ae039c05b8012954b19145124a9f8a6e289c35c8a2f0d6628b454f86eb0da12a8e4268aa1914a1e7254fca270a6e1afc50b853d144e1afc54e8a1695230e1c1c2808894ff0eac2584537944e1acc51686bf142e159c4b188e30ad2019c1ad89270a6e0cac0a580128a6f14dc51386b3145a1afc50b856712c6238c2b4806706b61ae45178927070a29fc548832f153b052c54dc92711c6004a54cc6670dfe1bca54bc89b110d2a564c580c713792a4e43a885295230c9c2a14537944e1acc51686bf142e159c4b188e30ad2019c1ad86b9145e14dc5464a8f817212ca546c38306552a2e0bd832a9513052c29e4a879316144c4f34a8589ae12cc541ca79104d2a061c186fa94ff16cc2d8808894fb1cbc40e84b294f703042594a798e72206a53bc739104e135253ac56700cd29ce3a58a7180a61c8439f4a6f8c8a17ca38dc71b001929b60648a6b801a014c38d8a6991261cf2533c07508ee29963a488931025298e00680750e3e22543a54a618e9601d252fc7311139297643b88a51109296e17f812c94b303e42734a578bfa1a5a52ac6950bfa2892529c5fd0d2929464df85fd1385293e4fd85fd13fd) (q (ReplayFast.packedGroup 6 0x1ab400188c10f4223c20ffcaf911e103be47881ff01de000c46087a1178d20262fa81dd05b503be0ff88f101de20241718bc090130b84001880911811f4e5788896840713fc35640ef919207fc47880ef05c221dc34f85fb0006230407388bb1166006c00b801516a22ad40ee87d311da186c462829704061e7c397881d0c32011409580db16c51f4e3108b3485ef192c58c40ef91b223c40ff82e1119221dc34f80031182039c45d88b3002a000445880ef0ec21c743e982f703da1864022812d11c217442724b358d3e000c46080e7117622cc00a870f0c3e2cce022812d025605c40cc81b683ff23c40ff800311822cb61818b2b8f421aaa0ffc8f103fe23240738af911c21c2c387870511ea23b447c8bc516c12c5e2f384c0961f184c38a4af980060c0c4604acf958a1352558c88b10552a0e54184d48f472294413473394f21b7a0ffc1ff0006230418480e715621aac28588d516ca208439987a29563000c460830901ce22ec459801510ee1a7c55888f9154e2d441c5861b0c320114096812b02e206da558c8770bf6039c00d801717522384387861b11da231414b820917021e7243bc00311820c24404c6ad0f43144447047318036005c30084d08e4b0b3c12d82d089a30a5c10441ff91b2000c460830909fe1ab40738001116203bc5a88ab50ec20db40ee871d0f0617ec001804d1172006c00b861b118a08143d087310fca184c4768297073e06040d8400383fe23c4179872503fe23c4073801b0032000c3468b170d32202447c8103110e1cbc40e8b6511aa23842688383119a1b0447448098d1a006c00c86bd0d621aec46688f511ba2c5c1ac8699110e1cbc40e8b6515f62352390c1dd0bed000e39281ff11e2039c001872111f11dbe1af86d28e43040c00d8019002e1a64443888f0e5e1cd43e4881d11321dbc5b2811311aa06a4470872109a22324162833306962be447a4721917622cc1c583830712233404485a70e421bcc23185e10a8a15b45a788f48fcf17f43dec3cb0be11c86380870711ea2d64476400383fe23c400d8019002e1a644428887111e1ce4397873511461f243b7811311c2000c162833307260d2c37088f50da61c34476864b11c9000e00188e489a322ec459801505b20b7c17c81dd118a0104595860b0c1e17ec47688d10a02123456840038e4a07fc47886991192221439c88a310ee03ac0738acf0e961c843de800315620db437184d10d21000e001800105620dcc3f3472583fe23c417988d90e4a039c0ff880911e12bee2b186d690131a64345801d0032221c397881d096a235457d88e08e4b039c0ff88f111b21c94176801b0032005c34c8887111e1cbc39a87c90ede0b14160811307261a3c58788e08fcf1b8432a88e88e4b07fc47882f311b2039c00c80170fce1c9447c8b9f022606a440447e783fe23c417988d901ce1c9447c88e10e0e23b447285a3003a005c2fe8a57110e22343978733103a201c3f384f511a22e4c275472583fe23c417988c901ce006400b800111621a6444787350ede044c0c080f10ec61c943a68acf11c92c7e2268ba0959f2c7c1b68ab185be0b640ee82f9165920264708699166223542d1801d0032005c443888d0e5e1ccc40e880710121f9a420c8931081202627a84b911a2151427585e1078211cc1f4475390921cb603a872d0ea51f9e5988b9911a907fe56780eb03fe2e9c55888c90fce0b845dd47e7956223245d3868d0036006416087e70f9e1cd44118b6510112ac65d38b5d11c11e8e3d1880716b507fe0738acf03fe2ac45dc4b2f86820c72558cab105ca2322558cab116a20db447288e10e0a140c47c88d5166629e45b24ad983ae08a2558c2e10d5a186c17788c483ff039c56780eb03fe1f9c00d801911c2140c46a8b5d11922d9441187350f9e0b14199834b0da623d2404c8d50a0623823f3c7e711c206a45d288c9003a006c00c80170d561a9c5d783010bf623444628ab104121e7c3d2872f0e6a1f2440e8809058a0fbc1a5847311ea17942a2856d09722352558c2970c2623b23f3c0170032044c3b68733100e1e8c00e801b0d561a9c5d783010bf623444628ab107d60814104828f07962b620ffc01b002e2384385870f0e0a23d447688f9165e2da44648b51156a0bf459a836d03ba140c46a87e716ca0ccc1cb881d059a1cbc3cf81ff03ae23125b4c01b0032005c1a582c516c21f241b683950e5e1e7c16c82df060207745b44b358e0a23e45a88ab505fa1ab41b681dd0c36231459a88e4965f1c2c47a8019002e044c3b4876b0eda1cbc3988733103a1f943d18bad11922ec45974bad86962eb2597c01b002e2d4455a82fd06da0774356839b0bf60ccc10282cd04222312567c0e711b22cbc5674b978296150a597c8e109ee2cbc47c86bb172d2e9e56f88e0959f23640738ba7159d2f1e17086aa97530db45a84ba7974e22ec45982e505de23244628b51156a07a427384e508d6069c0444acf91b22e9c5674b098d1e12d2567c0e711b22ea456788d5175e234447086a70bf62e6400e8017103a1cbc4018b0907d52b3e00d8019002e2a7427385850d562f1c399876d0f9a044c4708b3111f22b3c1c982c517a92f1e35385fb09ce0f0400e8017100e0fac5d788d0959f0f0435385fb003a005c5d78ace9753039c5e98ba90d462f161b682d89753) (ReplayFast.packedGroup 6 0x1e402b8c7b84760ca263bc2e3057d31a634584d698631a64610c2f31862250c07980db18411cce63b89770e663176633896e969f1adc5a7473398d21cca542c6b7174d1cce62e895b0e662a144b986130d4e140c4b14a858136026454287398c86259c39c8688909b0e0c37a47398bf6300c4428739109a17c41e58c798c2a254a63bcc5d0e6601ec03b85630ada16ea63ac64b0dbd2f7e358809b01322f7c2fd8697110a1ce445186df0c861a1a639cc450bed318e45188a510dd31763998c6312e6315c62e4c718fa61b3262ecc5d18c61a644b94c5d98e225bc62a8c5d12ee318c4bd86b10b0a026c04c88850e72228c36f86430d0e17243894c7198aa3174637cc6712ed31b6304869698d7192c2fe8b2d0dbd318e39984f118c61aac634c5c912c5319e317896a98cb17a41664c6398aa25ec62e89770d6216142a2807b00ee015c02a82fd06d6252c1a586cd112e1ce445186df0dc6190c1b68373129e31244b78a850e1e16fc29a832a98c3025c04a80f918bf0c0c0964c5d8e6601ec03b85630ada16fa62dc6450be1316606a82d298af025c04a82e105e6250c07c84f3025931562d1896298a703e45ac4a8581360264343473380b2015454287330b4616b42bd47c989fe1f22628c09b01321a12627c6130d11313633886848e671ccc4b14c4b94a6259a624c96b183b1ae460e4c3789f61ab2399c97b150a255c2c285450b8a17242cc895f186e25cc35586a712ce2e944a586bb0936184c4b7864b0606250c06387330965311645488519116214261bc97b186e31144a54c47818e2c4e58984b295831aec5604c45950a16644af86bb0b92161404d809905ce2b6c39c88a30dbe190c3438c4392de30f63258966986f2a142cc895f12ae171461b854512f6161424d8097012a30f439c888517fe30fc4a18c4181f204b261fc2f30d3130f635d8833114614b4371813106da30e261dc055117e03e407e80e098731b8c1b98b67129d30de542805900aa160c2cc8580986b0cac4a74a85950a258a613c829113621e2542c95712b612642c28545013602542e28a85184e25cc6188699110a221c39c872f104e207426a84b107820eac2048c3392a60f2c4b34c31812e025417082f3025a250a613c07b00ee016402a8c270b92170437e8582984f309c3554c2b86661b32613c95b12ae16142a289630b9230ac6134c2f893218644a98c2d92ce0f2c541ca83182d30ae5d2894b0932031c60b881b0e72209c35384d512ce0f2c30c895298530a5c1034c278606250a542ca8512c5308e4428b34950b039c4ab895b093216142a28097012a1724611894b150a25cc26b8c27104e02e40638739128622145ff812e950b255c2a285850b92308c4a580e712b612646148943018e2a12614c097012a015445f80f30606038c0974c239852308c5d289729847039c4ad849909ae209c39c881b110a12c41d58c2101e6250c6158c2d12a60b440eb894705ea308a616c09b012a01ec48183dd081130ae04d809505c20be434d89470bf6183c20889529843025c04a8077120630840804c2981ce256c05c8c2789322a12612c7a31109308e307869a83ff07fc4174c2185f604ba60fc4990961307632386de98370ccc36b4c19860e1aa260bc499096529763488a5d0d353056211854298271bfc3694c118dfe1b42607c2f30d35303645787e987361cde39b87e8981719542f84c09928e302c05c807912060bbc60480e703d62ad2605c1c705a130260878039180f254c2868962980b0bf41664c038bf61a52600c6550be52ffe170869897fb07bc1cc4bfb89461c6a5fcc5450dad2fde47f88bb011602f40628a6a97eb1bf43684bf38706253a5f8c5630da12fbe0d780c302192fb600687970e3f225438f4a7394e601d2534c05314d21e525f5c62d0856106a5f4c84d17cf1ce4442869497cb030c15f4b53818e2d4a5f1c2e7054e0cd415e4be18dfe1a1a39ec73d00a52f7e04d80990d112f762d6895a97ab17f4342896e968b0d2c1738b4497a72cf434c4bc18c5e25ba5ddc4991773031c259471d85da1a6238dc71d0e352ec64b38bad879613525d4c695018e223c58584b2974f0d2c3664ba1818e0afa5cfc40b12a52e6627584e509ea0f62406c22d046214b429581370276106420a8a6a8dcb0dcc3724367912620321b2c36700c20d925c9c443077d2e065c089e709ee278a5c0c4fb0a1a28225b4c0970136256c4b184f70bc52d8e019803709d6247a5b0c2e916bb00e40894b5b8a8614ec27580b50ad205321fac4e507ea13aa53ac56914e92d6627984e6966b0b9c34c4b338d1209f434048b3916600540094b2d91522cae5be8694900f21d44034af995ea1a5256fc88d0d292ade2d083d709d123164518609156d22c62e8812c8f4315b41dd84ca8e6b2c044434219904607fe34b8735111d03be00188c111e208641708b2b11e2086407788c905c6231430d81fe81df23c40778adf04320b8400188c101ce22ec45980150f421a7c30c8b510c362cca10cc8f10006230410c8b2c90ef0c0c35547c986121aaa10cc8f101de1a3400d801903fe086446482c110ee1f2210cc8f101de07fc45886a10d3e1a2c00188c101ce22ec459801d0032005430c84b511aa036c095804504322ad2458c81d10ef1cbc3cf861311da186c4728731118907fe0ff87a191e2))) (q (ReplayFast.packedGroup 6 0x30ec4a1897b12ee32744a582fd05a2327e2f486ac993b1ac41a580c705ca2e9c44e888b103e1f2c15f868f096530b64ad872f12e61ccc02a80590b0630b454e4c6f829a3052628c6130d59201644588048e5f256c628872f18de1a4c38987330baa30b42724c6f8e5e31bc4b7809b013201e403d86710d0d31464ad8733193a13ac272890300f6314427e83d898a331bc4b7872f020a15742b1869300f201ec28e83f90ce2314264ec95b185b22fc4818c2c99332a4c2f8472f98de25bc082873300ee01ec02c872f0dfe2f2c37b86f312ce190c34a888d10ea214c2f883c10706108c5ad472f8e5e0414637896f0e66026c04b807b00b21c1c2f186f309ea190c4a989670c061a54446887510a63272397c1050e66015403d80590b06326434a888d10ea214c397864312ce32762f883c109d6226464dc8bf1206004a44cc0b518291cbe399897700aa01642c18c990d2a221c44d88990a8a1bcc5a7872e9933259c301895309de2bda64bc6b90dc131be0828c6f192715744b1472f8e5e253a648c0b5065531fe1e58c5789aa17c4625ca931059310e04d8095120601ec1ee840e987b2bcc36f4b99992a1b8a568c9670caa25aa451cc450dbd0c5e5be869c820b0414399809b012e015402c8545062e25dc2bf85810bc6228c568897b0e0a1c1c397897312de253c5cc8c57186b2d3c610cb3d0d2d2b46082831700aa01642bf858112ee228c3998c2115a130ce44d8899174d2b463998ad095ef17ec3018af695a31b6c04d80970bc6240c03d84e30e220f6430a8ad098630ccc59f4c218136025c2f18ac18e1e3172451c7330136041404b805500b20c5c2bf85e30b0225dc2a288a312f61c14383872f12e625bc4a78b99169e227444588891841228e4af87330136041404b805500b20c5c2bf85e30b0215144518ac09057222c41584d491470ccc4ad858912ee1ad4366889d112e222c452888911461b7c6188953186625cc3878c4912dd30ce63f869498632b4430a8c42973317ec3048af795a2254a560c95b12be1624082805500b20c5c2c089770d6a151456088a9114e222c44d888911322e9c4a58af7186225ca57bc2fd18ca1ab2560c95f12ee1ad403c80570dc60db41b98c7b129d0c5e08287330136025c18b896f1732258a18bcc930d9e32444b9810512be1ccc2a28c3512a630cc4bd86bb12c615b44ab83170936256c61e8ac1189618744b389470c960bc457b4c9595e61a5a625cc3d0136025420883ab19090c5e18b8c4a987b17f44b343178b1212844438889110a226c44588a5106a22a418b4c33820a1ccc04d8097186530d608287330136025c61a8c339866258a61acc9112e6182464986cf020a257c399854512f61aec4b1856d12ae126c34a88871112221444d888b114a20d445483170b12256c61e86e115830db403b805506e6253c195814f016a139218bc6bb158214b4371813106da0c5c61a4c93820a1ccc04d80970bc6258a568c09b012a2b42648c1050e66026c04b8c8b12c5323e14b8678991b22ac33c887390ea21ca645c70b0bc532263858962990f17fc3de4c858d2a30e639a84b098431a7459a8c21129530ce38085e297331c342f14b058782138a082c963020a2e644ad482390462c1415f4c2f86e61b825ccc733117e240c03d8b99185b03f40094c09910e1a6a5f9c64b07961ce656786de820b04144b989630a0614344a985111286255c4af84a10baa151439c897b0b122fcc4a5854505fa1aa461780b90bd20b425f9c0c718591ce64b185d5020a25cc28187330dee14344a985111286255c5f985450e72305c40e88231136212c3b4879f0f9e30244a582e5066a0a9c15f4c0985fa1aa42fd86130c3625bc4a382ef052e00e460482088e7302e4063894b05fa0b442f486a8820b257c4b185d50e6604142c4897b0e721bca5efc1d705a11ce603c807b0cde026c04c87388e9b1d3403a4a9f879613623bac60307960c4e575869482af2cf434a410592c6257c25085d511fe022c45d8545020a25ec35d83130d32221c44488851136222c452881d113220d443c88a9104e14b436f86e309aa135c1398459031a029c03a874b112a1dd439f8c3312ae15b44bb8bdf0d9a25bc0ab8a9e9867305c0aa813d062e1a42189c10512f6258c4af8545062615b44ab82f31286143c4a986bb094230cc4458837115214b4371813106da0b9c61c894a9867207c4158889096213541f186948627258c02a8059186504164af84a112c6015402c8105062630ce2c0850505e6250a189c2e1012e02542a2856d12ae0bcc4a1850f12a631fc34a8887110a226c452881d104e305c26b80b901ce0492082c96312be12842ea87330a8a1a6444388851136229440e882709aa0c4c2b68957182e04142878c32820b2214452882709ae222444587e51286041437b836d16be0e6a189c95f0942221c44d8879106a22642a289770d6a1b34296833302622a344a783130d21320e03a874f10d21d940764bcb813602645e54c818c2e251a63fc60312cd1cbe1c1872e98fb10244a9472f8e5e31f256cc88714ad1cbe367805700aa0dac39787070e662b6437d4bff8296305256cc07b00f219ba397c6cf12ee0ccc39985450df631fc4b987190cf625ac35986cd11321cbc4438bff0132025403c890305ae2b640f54c7f80f601e4381866e98fb) (q (ReplayFast.packedGroup 6 0x20be463882e901f233c40747f191be1fc2044c8bf01111f7e45e87de8063007c0184027916a009a022c01f0089010600f80408087007c021403b811a00ea01ec08d007900ee014803a807b00a401e4089916e0222008c0110111004e499801290f7247c00948759236004a434c93b0025218e49b801290b724fc009484b925e004a423c917002520ee4878012906b241c00948339256004a417c90b0025203e48980128fe3248c00947df9202004a03fc07f002501f603e8012806f00dc0094035806a004a018c0310025009e01380128103020400940338066004a158c7df0561014e3ef8052801b1f7c00647898fbe1e2203ac84700e91ca642387288e8721a43a1472b90d21caa393c8690e4d1dee441877a8e47220c39147ef9106216a3c8c8830f211d8e44187628ebb220c3ae47ed912a218a3f5c89510751f6e44a880e8f5722543d5478f912a1e3a3adc8950eb51df6449877c8f53224c3d4479591261e523b0c8930ec11ece44587b28f17226c3c547d7913620d23e2c89b0fad1f0e452883284eb1fac13a41938fd6064a0b3c7eb02cd02be3f580ae8f831fac3ed47718fd61dc23c0c84b0f011d3e425874e8e8f212c3a347bf909620ba1d4c8750751071643a81c48d23220434847bb90fe1a423d9c87b0d211ec643e869087531fbc1d4478b8fda0ea23c0c7f107510ac63e282b08eff1f04158477d8f760ac23bdc7bf05611d5e3e182b084eb1ecc13a47558f6209d20e2c78b0389064e3c081928ea31dfc0c941678efa059a3a7c77b02cd02be3ab80ae8e8f1d5405740758ea201d23a1c74f00e9014e3a380528e831d04029472b8e86014a006c72b00191ca6394800c8e4f1c9c00647238e460032686c5fd0bf618144d581d70c062bf44f6480d8d822032685c69914552fbe1728bee8dcb1af437247e78c8a1f9a668c30b19a12f2e37f8bca8533024414c41b1811e06c2066c0190199033e00c80ce839f006c0e741d1803607420e6c01b039903c601580f081db00ac07641e5805a07920f3c02d03cd0f4e01783d287ab00bc1ea43b3803a0eca1dac01d076911de04984768077005c01d4479812611e201ec0170079032e00c80ca9a131ac43704d078c3230da5c9c0251725125604d849487bb00dc1ee43db806e0f6a1ecc03707b101160188044892f026c24b448f8136123a249c09b0925124604d849081bf008406f40e180420382071c02101c50a8604c82a0854b026415241b5812e06d20dcc097037101060188040808700c40214a55806e2952080c03302010efe01283be81cb008407242a381320a8a0dbc097036d07ae01a81ea83b7008c0ed4cd38042334a682c43b0845340e0bd85831a0301941b54c6398c61b8243cc89b10f133fe34184630d1133f601f840e90bf21d442f4cfb998a27fa67cc4f509c533de01f812e99eb07541144cf3857a1f2e44587ca99e31284567485d8b1227da3a5c89b10b91cfe03a874b112a1cfc31b863500a533be0d0832a99db12844fa4ceb82c61b323a4c74900e933a62d186f699cf0fb41f783a3076933961a986cc99c7030c1a982be99c3058c15f474580a6211c3a24cdf8b12337625084d499b72cec4144cd98c5e280a38fc71f0019335e1e086df0b0a13aa3fbc8830fed1fd644a87f499ab18943544cd3816605ac0714cd1807e144c0964ccf8c861bea413c8270d29333613f833099970ee42f64cc98caa1b7a532ca6500e9331e2d686fa998b18bc4fe4cc38c361ab2660c625186d32fe31286ac8907120c3424c69894227da444c4890d09209e44288a5104e222444588a918d21b7a3fdc8930ff532f630183cb0d2a309426d4cbb8b261b8a5b4c68d16d21b8265bc9a5145228bc4e9829706e60e6265ac28304752c963468b248aef15dc2ba80668ae715c42b980669963018c0328362995b069c1c64c9d95d217d264cc2d1059a05dc0704b1b8676275a548ca91163600cc01a8ab5121d2d8e3108c18963732dc64c870316362d8c13d86690e06326437985a3196e32c464e868690f321e43484b63993232dc6564a91996e1c0c64c84cd152216b437b86f316c619a4656c38b01112a46159870319622a4445b86130d521a9c3688c1309e213dc0bd8b93195a0d6c2bd8cab0882076c10d8688952332dc64c8703163632dc64c8a9119692eae01a8baa997319a41c286f4996f16d454c4cb58e0632c46568c129967008401284c6996313ec5c14caf833e3052656cc110e0632b402e825b0c2632ac35384bb172532b6608817b05660d8a655c6130bd932a61c586f6994f09641b14ca584f61a0a651c27b0d0d328627884c4993b123c22086d0993313343978c10992724dc044474991261d22613c691184e135263ec7190de52f9e5f3882698c30a9c15e4c4f87060b7a40ec81d19260412560c6fd0de52076082881d0ab2258a481c7030d4d214e04d809507820f2c63e481d92ee1cbc4b387330136025c02a80590a8a255c2c18ac10bc61444286894312a60f2c627896f0bfe20742f886430c961bcc4bd481d893201e4481884f10a6226c43a881d105a12cc26c80c701ce252c55a82fd0d52186c0f54c4f813602646274c3b86da0b7a40fc88b103d30b631789768e5f0414649872e8ed7222c3b54b69993222aa397c95b0e5e25cc08287330a8a30b42ac84f716d2255c2728c610e0a) (ReplayFast.packedGroup 6 0x37d66c787409be71a6449a4ad7854e2b5a6f8c09f094a135a6f7c655146937b6278850b130d37ae00c80170006043a6f4c74510ca18f26f3c7cf1712043a6f2cc61067a378e0e48a6a9bc30a9c19e82bf0e5602843bc813e9b9b2c546bc4d0b945e1fa4187889b06e626946858dcd05c60a9c1a08de10dc622a445387cb15622cec3e282bf150a0c7406384af030e262c26b8d6d1411378615383410316164c18e8a090fb21f2c15f80c71bbb35b44c54dcd934a147c6ee82e312c2238415383411bbe37343704ddf8cba289a6eec9a512c22384492851f05c6375a6edc2a71bb31ecc44e4dd7854e0d046ea8b751b9b22a445387cb16761f146ca833d150a0c742a88dcd0ee61cf26eac2a706821d0c3a487791baa2a142a885530e7a2b5e19e824515ae1f1a6eac2a7113a225c3e587d51b9a0c72685c9a514560bac68588851ba72bc46e8cdab0dc1373e06482c29b9b0a9c6ca82bf018204fa53dc49f14f5372e54987b09b93186428a4b6d8b222db222cc45909a9371e2c88acf17b5371617582a70682221c4428b3b173a2a1415f84af1585370e11a8320875f1d241d78a608fd31fa44de4dc1818a044a6dfc9c30c8e27026dec4fd1ac134b64df865513810ebe39e83af0e3d1fa66968a2d0fd22fc44fc47e9945e1af44d2896111c22494153851f06e60cd417187e902a60afc063898b1ada282424c8dab12561b826d5ca251aa71954513415385c60cd41b986bd054e1f1c3e78b9d0faa2bc458587e3063a0c6c37086e307360e640c5826d08b6054c149874914c21cb43c1873d16e221240d8813f0b2a031c2528c17086612d23f4c9a5145e0b8c19a8373145636f45f187e9115222bc5be87371aa51fa651786bd134a0dcc37186e105c628ac4b0892508b60cd434c8dab112206143f44dbd8fa222446854dbb893a127c38f4db989fe35826dbc7cf1616248c5dc4db58d8229026d9c499142936c64118c169b5f023404882089b5b04c429e4dab8a3e1a644438b9d1b2a1f1415386d30da20ccc2a2831d0636360c6d4c49f01822c4a1d7c49d075e12c26d3cb7d0fb136966cd87229b4713ec5d74da183ba30026cfc4fb0821367630986a89b3712743d94d998932135a6cbc4990f653656153833f1b27032415f4d91827e1ddc6c7c7910399363600880349b1710ac3164d8996e21eac11a8321014204fa6c3c03907dd360e1368b729a9b119c6824d419b0a0c72696c9bd1a8234b4515892f142e27e44d282eb09360a9c6884d2d9a8227e450b849b134a28b46968d831ada262c0638d4d0f9e2c2c49184b29a9b0a9c6a64d858f8222ba6c1c2e105d21aac27f898a9b03184c6bfca250c9628a26bec3ab096935ee1758d109af30bac19ec2a7067935de56187c69aeb03c40874d73893a127c38d4d7189361eca6b7c97d1adb13fc43b4d6b9aba21e46b4c4a90e452e661b982f11731354e6a986969acf21dc4be4d6589e21a9a6a2c965125229ca6a0c92f1a8a3504517892511c225844d28a17145626f4175858d0b1e356e5138d5b1449358e2798d6181f213926afcb050be1356e3028697110e356c4464d5d894e21e26adca93054e21e425484a71aae17cc32c874d0e4608c40e481c49aaf07840ef8a629a8335045174d4d96be0afa61ecc3d0d2d35066a2892f1a8224bc6a68d17115222bc3e5885116fa1cdc6ac89ad06e60cd46ab82e3073207ec6304d59922e1a626abc33506e626b41718a3d073231840f78c009a9b24bc1b986e3115222bc3e58b7d0e6e0cd451a89a71a9a0b9c6aacbe31aa707ec1cc4d51935a34ac5214d4f852e0e626a6ca35134e0bac34b46d98db213126a5c0f905b10cf619e8d4983960af20f3c209040e06ec0f34d459a5a13c435386130bf624bc6a2858509c60f045178a29144a192c2f88a93115630ba6a3c5770da135164de8a2f09e21a9c30986ab125e345c457873705c20c3c19a8cb68db302e436c82be9a8712644954d419332271468b88a916fa34fe178869894ef29dc4424d3d9a1e1a5269dc4a1125534e6561881a901b1f6441b880d063534de0bd857a9a6b1aa418185149a672b1436f4d31944a2fcc4f34d2f8e6e22ba696ca2f137a243c49782a7142e2824250837312561b8a695c29705c60e62694c6130d4d349e3b280ec9a4b195443c88a70dbd348e530863314e134861bd837914e5347e17586988db30ccc36c4d1d8a1621da68dc0e705b1346609d8a6a9a2f0dcc3714d158eba1d024afc95f00221fc2689c4991a231a64687c879110d2a961d9800d0ff124fe289887692770a9c43c4937923e04f2499c3030d5124be35e86c3144524ae43c88a692471514368491f96e2298248dc4a109ad245e17882e71331244e35e86bb13a1243e5178a170b122822485c46108d6103a200c3fb08021a12483c2f500720822480c6b70d66275a47bc0370066139a46fc62f132112562308494918f11ac1ee48bf8d6a1acc50d48b7810617022dec02300420b422dcc5bd010a16e2452c08100fa170244dc6b70d62277a44ac1a50201224e5528a26808b0254022488b898e05e4260488381fa0b62440c6b50d6e274243fc60b0d2d21f612981da802723bc009487b91b621ea43ac8d710e921a647b886890c723cc431485b91f6216a425c8eb1095211e46988469077232c41d4835918620d2419c8e71065)))) (q (q (ReplayFast.packedGroup 6 0x22bc3e588510e6e31841cc8e8583f607bc741ca33180228ea720c6df183a192c5184baf8a1a2eba3d0c6bd0f4226b44d5891706e62b747204e81902611da733c5a50b4236323d0c7a105c61af41538e669c87390c7324e7f8126024433c4e7d812e026c39785e09cf71af41bc86530dc139e61d883e69ce7008401288d70ada132a72fc56d09891e8672682e30f4229147398e5e8f430b8c3d08ce185c633847358a4299c30b8c73582e30d7a0dcc5cc86e3115222bc3e58ce09ceb15743684e6d805e00ac26c4e698a6214ac09d81370a8e29aa733ce691cda39d449a897106e6399a73bc74314c221142ca849b14e20ec42a384b09ceb21fc739c8911ce31cdc737c3731cc939b617186bd054e290c49888ed12da27b41b983350c1e1a5c4438885173a1f145788be3057e0c7418d8b750dc207240c580a102aa09b43a18a610e3e1de46ae813e9cd30b8c7348e6b8d7a0dcc7328d2f0dc539a635e8a4313da183c5cc47a18f420dcc35e8e690dc222a44578b7d0e6e21fc6a84e698f420dcc3238e6910fe28f2734c8910e6e3992733cd51066a390e3f287e30fc21f2c3e28af1067a318418e8e430635399619a8d4e9cc713d46e8c56d17a11e8635e82a7148624c44b682eb06e60cd43d08e630d2e221c4428891173a1f145788737057e0c7418d8b750dc20e6c0ad818b04da3742731ca4306e6398a3d0ca4305d60cd41538e650d2e221c5ce82bf1c7602e44ff85010f4139965218e639a3e290c175888711222e74670c73719c13986280855917a1354619a8d5099c333845214e5f94922914175887e9c9b39344de4e5d88ca0f6272dc26704e2081a390c3c10e4139660ef85f29caf14f472acd7b0991394e2838e389ca30a9c3608ac29c9f0dbc1b88a629c9b1fa45174e4b893612c2724c0f9024d38661e18e369a770eec65bc4ef0981306e132820696e7158c26247e98fd2306c4d28cb7145a2dcc69d89f89ba338640d84d3b8d7a0dcc47089611ba20b8c1a082a71152229c45787cb16761f1439b8d95150a0c741cd85490aa205fc6f04b7385c60dcc1a086bd054e12ac69d858516e6147c48784f109c637fc1e08a85113a22843e588050e6e0afc5568399017207ec0fc84c707560eec1f589e69a7712ac17183730682258447086bd054e1b8c45488a70f962cec15f8e010172147c69d4dff854e15142908ca1063a02e46ff4e478f960afa6efc7450f5e0d041538dde9c8b10dc6fd4cb7934a258449286bd054e0c3c3848a2906e60cd41718cb70fca1f8c3f087cb0f8a2bc419e8c61063a0c6c3718e4396ea1b840e4818b04da385653086471c29390637086471351376e31789a89b9f0a9c44b87d5063609b418e889d0f9638cc3a18a610ef2376c24f8dbb027e07246e74e3f94be2a1271ec61f0d5938ee1748ba09c5f297c15f4ddf955a377c7174e398776131a71bc4a309a938d631c8e209c67006400d82c29c63194c11a87af12d21d12717c321039208d2716c0e71b3138ae1e08e298932135262fc0f909fe317a713c3030d5938961818e238a262eca710c2e917ca0cf45384e1f86e634ae19a8d2a9c3b141c5e84c1b8fd2306c36287129837306c4548b7d134a28ac17586970c0a28926adc0c9182d3556432863e99c30cd46aa4c1b99c228b44d28a2b1a2e16146ad898b1836358c4874c1b934a161451685630a7a04c435e82a71a3e221c3e28c1a9ab7161470e8a170b1e163451582eb12c2238449286bd1ab538760818a2b0ac614f46bd84c509920eac38e888d100e0eec4f3851b0c1e00e41f583c109d603f454d4d178d7a345a70dc03907d538663a187869c1f039c0874d7b82d602cc06f4c1b86e6306a19fc2a7067d306e60d831c99c31af45168a2b1a2e27e46708a170936269435e82a71af533864d282eb13f2258449286bd0a3e383c68f8ce1110e15145ce87c506e61b845ba8c1b1b070a9c15f831d063603040c58d8299c326944fc896111c2249468f88870f8a2e7458082eb1b52373470786bd054e0dcc19a8be30dc22dd418d831d039209b40c583ae867f0cfc6704e17886e29c270ac7ab0469384e19a831c9c2307241604be5854e0cfc5f24e0f85d61a6454b8d949b9b0bac6e647e98fd226f21a1c343048a0c6a706c31b063e0abc09f4ddd8c6e27026e9c94b002220ea6c0c88716762d3a685cd570be51fa651789a505c6342c15387e906820c3c44d8a1706e636043e387d10faa2bc4450831d0dc614845424d8186e6374c6ee89f9054e0d04187889b057e02e469d889715e21b843718d811aca243a69dca17054e0c3c44d8a850a8a32844878a091a761b8a6eeca17054e0d04187889b0a922a1444e88970f962bc415f86e3018e37744874dd3942e0c3c44d8a2b1c1a374c44b4e0d86820a9c5428699110e22143e28af1063a14843714e0b915220ae1e5882a9c131f4c3714e0793f6192c4ff4d0b9a1628ba053c187014e04fa702c18d030604426efc1891bc1342e685851f061e1fa444d89a506e60b8c5b9c96111c2249415383411c02227444b87cb0faa2bc415f831d0dc21b8c5ba81550142377c0c58b729c072dc409f4e01854e0d04542843715ae37ec0ac8163063a37fe15f8dfd8f961f626fdc5550e5620f26fccb15057d37de21b82a70682155441c883f0ee6014c19e82450f8e0c8409f80ad1585) (q (ReplayFast.packedGroup 6 0x894114827905453b0614b82009d7f0f2c01c85fb018e12643e687c70f9e201c3d18b0b17120fb45d684b316c211cc2c285450352178434f85dc9d7b15445354ebb8796316a75cc12f0256065c0db4eb78bea03ac6ab4eb58cd23ace1c486f49d63161437b4eaf88ce1502756c19b036d3aae27684c49d530c24753c0db059d3a9626c8ea3989617d2750c3cf07a2298a1b0c35f06c2019a554c6d30da20d7c1b08aa89d3f0e4c0864d4786b6351a74ec499018e208c25a4e9b891a103a74cc32b04aa0cc274bc269038208ca74ac2970c1619e2749c34f035e0e82748c19b03693a361c183289d0f14dc36189d29ce31adc737c53713a539ae4b180111535390e17e82d69c6b00bc5388e32960f0d042a482bf160e12ca719c4571c6306445304e1589460f0c26c4e0181760aac15f4b55898a131c0bd8b549bff185457e4df78b1a2f6a6f3c5a107b137862738ddf88d60f626ebc6050d2d37563878d289b9f0fac48a4dcd812602341f789509b8b163436f4dc3893614b26d2c0b101bd366e3868ac89b131c3473a4d6b8e1a1b4a0a9c153067a376c4d54d5184860c6a6a0c0c70e3a2a5e54b82be9a3f0b940664243837a090c11a4c638ca21ce61e3873895af182434a47a18932135c6128698867b054c726833d0f422b5c1b982e318c533860ac8dfa98c7318c68f8ce11a8235443f08e6e9aa32a142a986bd0c7615443a287af068218bc2a482a70faa2bc46c4831b1cf6001411a4ce19a82318c6704d41854e3a345694c638d7a2594300864b18c639fa670cce11a3f39c44504ce186821af45428e010b12370c48c8dff12392e8e6508a9d0162358c06f4ad78f4224c4476896d06e62e8c2888503132227fc1748ad6974725b4476893117460b8c56bc3410d7a0a9c56b889d112e1f2c3ea8af1155a0afc18d831d0dc22dd40e480c1031609b46d2874c95af0d0435e8a850aa2154c56b874510ca18f435e82a7178e1f2c6cd82bf018237925e3c6bd0fb222a45e34ba385c627fc1a086bd054e2e8c44e88970f961f5415f831d01723a2c50e85290f652e8e4ff896d11da0d0435e8a851c0216246ff8a0e81df006400b80ef15a6379c4604b1982221dc441847a19cd60d0435e82a7126223b44b683730dc622a44538b3b0f8a2a141a1831d05c6056421b87410f960d041538aad057e072405087231ad6366c6fd433d82a60d0435e8e4d19c22e8c68f88f1126a25c419e83731a821e84174899309f214145088a010b2616446a888971b9e2c626a8c4990d7a0a9c542863b0aa615445388a61125639ea6a0cd1f06e625c449a88f106820a9c2c48dc31422227427c84ed0f96264c71d8a008f43347c1b98971126a23c41a086bd054e350444e88970f961f545788d89063a39ec5ba8a0103161e845304d419a3e0dcc4b8893511e20d0435e82a7150a38042a985511b121f1c71d8d411326164c27c8a10867b0b8c1b98ba31a3e25c449a88f106821af41538d510b1a163c6e1889d112e1f2c3ea8af1155a0cf418d8e7b0dc2072470a4dc38b1e16341a086bd054e2a1431d85210a9a153c18e8a710f8229844578e7a9aa32e8c68f8971126a23c41a082a7143e354444e88970f96362415f8a0101723a2a6a8cba31a3e25c449a88f10d7a38046c487e11aa135061a086bd054e375c6f08d411cf536261a086bd054e1f54578831d1cf62dd40c58dd49adf18bc51e4d1f86821af415382eb0c1621fc443888d110a2cec5ce87c510e62bc4542863b1c660af473d833f0c7218bc0e48d1f063638c43704d1f867e0a9c1a08e330d7a1b7473f873d1bbe1ea42908dc297470d0435e82a7148624c4476896d05d6347c6e68887110a2cec5ce87c515e22a1419f84370e8a219431e8ba3178f0c6c31586e09747221c59d8a850d7a10dc5ce82eb067e1f141bd8d210b1a37146fb47a192e223c42828e3513251b6654283fd8f8222820a9ce4d0f42054c4d7870b07fa1b6427b89a10b1239d44d146d98b0a1c2c35e82a71cea2f1c4d1858913421b644cf849b1aee268419a82a717460afa6b3c29107310ff635e82a706e60cd437188a90f960ff4288850312fa267c5d0c2e517410ff63858bc707f92e8e0638d6e87fb0cd41b986bd054e1b8c457873711521f2c38582bf073602e40d483fd133e031c6b343fd8e1615b426585e50bbe118421f86a707fa124217bc499133d054e3d086bd054e39347438153127225d45228373066a0b8c7214153854e1c2c0a982f70a22140c27b8e751b1227d44c3833505c639bc5d18e3a85ef054c3858e7505c60bdc746cb9d0fc639ba36cc70b0ada397c54e86d9022a177a36cc70b0ada397c54e85df016205c406f42f785ee1af415386d91d1a126c1b98e651d1f1ecc3f24e8d8d7a27ec1b98e650c962c643f046d9854e1c2c36c42f78d7a0dcc73287e105ee28626c4c6bd054e164c2c88589124225741b9833505c639943f287e30fc21f2c3e28af118c20afc19e831d1cf61b840e4815514c2191c6c44153854e24c4476896d066a3a34288850309ee26444ff8a0f1c7616240a94e8d866a0dcc38586bd054e39d450e8589141e3a343e387d5063a14a45614e8d8e160b8c19a82a70db227fc71d8d6d13213a2e2ac84c48ea71d4c2ca4e879d0e39ae1718e6a8db315b436c4e8990a21ef2743c6bd06e60cd417186e31152) (ReplayFast.packedGroup 6 0x4e41b8819291c7162c6cc48db8baa14f245ac0391169235e1b686f682cf06bc062816691a70d4c06182c4919f16445ed48c38942230a465c655192d230e2c484d6917b2c7c23c46c78d161b1c642403b8e7600ea45ac3c507d516f636888688a4f0ddc53942858d76162437141358dfe1bda044c5fb16590176286840c80b7126426c40258306061437140238df619ec37b402181f213e45ca4015836a178a007c0250046005447988ef004a008c2f6801511e6016c1b6805d001e008441d861b105e022417083030d4220d414b88e31ce61b4436980c706663b5c1cc87371049022600a88f300b6186c02f800f00ba0b6c0d188e30e161aac27b85110201017e14281ea80b7009401185ed00ba23ac00788330c8a19cc00a88f3004220ec02f85fb0c36186441788d3052e0b8c04481eb05ae0b7c35283030d4220d401c805b010a06940cb84911916238a02dc00f106a039c02d8101036a32cc46b80c7021e1da43b68b0110e619e423981348113003c010883b05c6234c2fd867300b6017c04380830922022416b82df0d4a0c0c35080e7106a04040da80391966235c063810f0ed22c0409ac8e31dae1792044c083001e008441d82e3052e0774143813501120c0c41a8039040e1e745558c010dea23ea044c08905b104d638588e28113039c00786ab0112236c08083cb1a3a3a9424c88d6811313dc471405d801e21a478c801511e600940118caa8043008401182fd05a1005600a88e6803f2cec3f14015801e04d441785bd1de61a4c0128021003e008c00a8013052e1a5c446889110e62a4c39b85ed0c4e23ac1ef86450c6219e42f885f308e6112c1e081dd03c2102402e833305a620ec46182d705be0474186405d917a22d41d083990306299a00ac8eb001e04d441785bd1de622f445a802500420054011869d110e22344428b3b15262bc446788cb05a60ccc02e88fb0caa149c37086df181630bc1bb837508ae203c3a48f1d10d21b3431b86350a8a1cf4264855311ad0176720805d00b60e0c1c4838b06d2022476388e2919f003c09a882f0b7a3bcc34e88910e6e221c3e28b9d11d622f445a801517fa236c76288fb1c820db41c183890716233c044833517c60a9c360831d088e0c6c5bb8399039221e4056817f04c2128c5314ec5910a2bc44468a93110e23ac0078135105e3bcc45e88b5002a195429386e10dbe302c6008377099e115c1e78d57055621e2720cedb0dea1bdc7628669034a07ac16f4bfd910e003c41785bd17fa190c32a88fb1c821bd476dc70711c53b0e35986cc9c831f141b68383119e0cd415386c10c560c6a5fec2b3111a2a4c007882f0d2617cc0ee88c305ae0b7c07c830c9187224439b888515e2221c5ce836d192e23ec1c188cf066a2ff45f145bd85c20bac2de4527801e1ae44254135801e149c41d82e70269149e010802308370be41684135801e20cc01080230d32221c4468885173a1d2c549813506660b4c41d834b068e0d2419a886911d63b9c0098edb0c8a17cc0ee800f106623ac4078af1117a22d402d80150be23b8c761800b038607040dd82c11186362c3168ac30e7a114477383670e92004c20d817d0a3e149c0a78e41151a23ea461c00f0d721afc4614ec383da3b0c78bc79703c93b8e475805d04be09bc11d8c971d1a23ea761c1dd001e203c0f688bd002a1e3c3d58a71039a3a5c6c5868d0d721afc16088c391f61fc41c18ee305ae235c17f80c7106904d634c88910e6e22345498887173a003c41981ed116a009400a80230bda3b9c2fd861d002623ac4698f170c6218cc32288690be217cc46183c5079204d44078f1d107629a413181e50f2e1e3c38f81cd05560af2131c26f04c529a60e181bb057904d64488737110e1f140f688bd002a3b0c7918f25026a29a40f24f2586de098e13183989e4707743e28b9d055a06ec18d8be306da232c17c82d6826b22f445a801503ca1e5c09a879a9d8722f445a8015046209a40f287970f3629c409ac71f00ea04d415783710639230e00780130d1a1b0435c86bf101e23ec3f883831e3a3b8c41d88d71a82230c17f82d91d8603e430e883311b61f9c4694f21889611e278fc3ad14d53c7601080231e370d641694f1980263c5e007862f10953c5635988789e27152435a86cc9a2b34540654f11893615242594d49868e3522787c347057a091e1238398815f03040574f0d89e6131a785c4570be130ce61987e29c131ac42a485891c123b22784c70b1ce93c1e1a583989e0b08ec1974de38396378a6c9c3491b252dde34c8b7707353c0e2c883c709a93c063238c969dff1b8c5ba87529dfb0d2c6a04efb85060cc2411c0c710462eea477ccab11dd3be62fd85ec9def196c3a44ef5963e11da779c60511cd3bc6050813c9ddf09fc11d4eed8d323bae61284d89dd318742f64ee7804a008c772c6170bd93b8e01280211dc3158c2644cb389e232ca739c00f10ea140c7394edf9b0637ea76ec62f00252c1e24d8b069db717f44734b07818e2c1a76cca93111a295a2dec5bd11953b5e00785450aba1fc476ac49b09653b4e32885910dcd05761cf815d07313b4638086f29d9f10b42178c1e9d9b05941cd815f02b6305a0b2c16502c2305a631c59118c53b2e2ce86f6985f1af46174ec98d622e9a763c5a715313b16334866701113b0e02e801f0046))) (q (q (ReplayFast.packedGroup 6 0x1a541d585fb0c062e7a399cc9b056a1ccc082805900f62ffc4a78545169d202615a8105103a25cc399854500f601644b38c9b17fe253c40489530c06360434a4809856a1cbc266807b07ba25ac04d80950776102c30a8bc08de3052c19742b5856a1bc44a18957098220744b9807b17a2259c1ec8af709c61a544ad888d152620224a1c94301720ad4378881d12e601e403b807b00b2259c64d8423016214ec272895f1e9a3c4439ac7350d29250e40e8973185a250c5fb82e105da0bd44a58bdf128d2fde61689430de20ad4262895700f201dc03d805917ee108c7a44c2d812e0ad404a812701e6326a15ac6f1103a25cc03c807700f601642118c9b0a76257c616895b18aa250c15a895701a6132462e880915d21a6215ac9430942326c04e896b0d6620744b9808b1176152415a8c5d0d322c4c4438b0116763c5460f8f13086a059415d86371a29317604b809505c203cc09242b58a9220744b9807900ee01ec05c80d11e222c4c6e9881b1e820ad45614c55985a326c40e8973013202540818c5505c20bb417a894b128e075c11482d10c3a035428c4c5580ee01e403d86f100b2108c29d895f185a256c250881d12e6326c02b823b12d61b1402a869917ee221c44689571e2a2a4c40484c9016603546e982a7129e0dac1974809903a25cc4b3896b0776254c30183cb0fce17c44b78643101130b603b807900f61bc402c84230a76257c64d8c2d128631545fb895709da258a62acc9b103a25cc04c809500f60b8417682f51296251c07e81d709d608a430e83d897ef126c2a4896b103a25cc4b3809b01321a645898887111a02e40638b0116762a4c4a584b11e2618bc21a8333049e25bc16985e903ae1a144a386430c0a39642f883a317ed30b627e80f511f5301e09180e497bb2e7459d8353058a2c946754bd592b62b4607e84ea8de31bc44bd86b1103a25cc4bd85850136026403c807b15a2259c33886df11522df434a85fb17a9202604d80990bce1a12378cc6712de301c63c88090de21bbc4b3881d12e617ec2c2807900ee01ec34a8887110a2cec3d18b4f129e30b4366868b0d6a2eb45ee895e985b01e402b8bb1866631ea378cc070bf620744b9809b013201e402b86870de225ac3598695110e2cec366833318f62d3c4a7480998f230b4633896f180e17ec2c2881d12e601e403b807b18aa31744ad89570982132434a88850f4620242ce895f09422ec2404c81d12e6256c34a888d15260f7c28d81230232259c1e5880898f3319c4b78c79180d317603c807700f615244b1859d12bd30b62f38c5d180f026c04c86850dd61a2240ecc2d180e258c4b3896b1ea625bc32285ff00b201ec2118c2d103a01e403b850309ee255c4ad84991ea20f2c62b85cd0e0a14ec685897a9ea7184c04d809900f201ec34286890e0619c27a8c81d0136025c27b85e112b616147a5c49918fd007e00f839a9913026c04b85850bba258a616cf4b0136026403c807b185a25bc3818613189930b64b58c8918593d3e0a58540991332247a5c81d0d4e184c4b5896f0da230b2708cc450dc137c62ff8c7e9a1716244af4c8192b6168c73e44a38946259a621c2a91c211dfe3d18af11e06194434586de8e4f1c9c3bf4853864a1b5a251c4cd11fe026c04a808b11763d347a58f4f110e22344428b0115262bc43d184a312a6310c4ab84991b3213541e083cf07a2214c20783ab0c3a185425a894712de37c432586e7031a342a251c7a315e223fc04d8099011622ec1e58bad09b63cdc34584a50946190c325865f0dc617d44b7818d1aae32043424c43899a310c30a83bb12de214c3258f369e9f13347a686949e9713347a686951e9622127a6c09b012a01ec2fd86031e8a254a7a5caab15e2258c03b807900f616244af80970b0a026c2ee855912ae12642ae89770d6215142c8859311fe022c45d8695190a221c1d58b011676214c25986cd02c210d41278a7114c219842fb826f1a113d2629d895e9e8f036c2624f4587ba103a7a1c62106021aa27a0c6cd113a207c5be87b309660adc34c4f3f85b6017c16c4f3d859a3cee1aa835700cd3ce63668639068a1cf275bcaab0f463cdc26a84db0cbe128c2528eb69e6f2aac2f84f358a2a01042054f3389e213026b4c4a71ad13cc636885731e5f0d6c36949378a6214ac0c48159126d3cb624685010bb53cae3708b75004a099c5304f29918225043a246c7973a2cec1738ba706961a343598b250d8e364c12684351bd13abe757853c906b250c008883481bf05dc06f4e378c8a270214ac29514e52aa61d18e36801f003c5544d47801e351a1b0c00f06c1399e0078e6696ab003c5aa4d8d801e363203fc00f00fd229600788a480fb003c03e4033801e00ca040c00f010100d6007803491ef003c47b4037801e00da2bbc00f0aed15ce00785729933003c64c4a75801e29d2033c00f00cd3c9e35d85890dbd3c9628480de9e4709641514e3182da0532226c44d1c613c762c983770dcd3c6626c845709ad3bce07584d7030a0432773c1a90bc13b8e007803500660a9c627880e9db7187c5fe4ed78e6a12d271fce3f15592e66361858917313b1637f86f49ce700e46c38f2107d539060ce81009967162460e4c8b8e162ff628686a691f70f6427548f389b223be0ee88eb81ce0b7a473c545174d238e07588e28327) (ReplayFast.packedGroup 6 0x6a41cd4fd18cfa177a7e7c62f14193f3636b8fcb86ba0d6c0334fc9882a29ca7e3c6ff18223f16369835b0aed3f0e3868f3080b3093c02c42478496091a79ec6f50dee0a0c237801080ab015479e4f3580aa3cd2798c0551e61003e02a800e9a8f01546a3436180aa0d82733c0551ccd2d5602a8b5480230154008457780aa15da2b9c0550ae529d602a8a7480830154020404380aa010a52ac05514a9019e02a806698830bfc6204fc180aa15942b080669f7f05cc7534fbd85ce295a7ddc2a705ce343e6878a5682671d04099874c9f730bfc6a54fb785ca38027dac70719d1324e02a85b10b66324a7d9c71f14e20aa468a4fb18dea3ebe72082de9f5b177c2f1844109213eae56e82849e77015479d4fa984b63e9e0bd83688eb71d6c3c248179026205440b874914e2078c05f87229f4b294c7d1c62f14613e862348f9f8a862b9429d8f9d82de3d6a7cdc38506520a0c37d4cef834e33ba7ccc0550ad615bc0334f978ac215027cacf93149a1ad45114f938d621aec5104f91948a1ac45234f8f80aa00444074f8d80aa159c1b086d29f1705e41674c4b9896136a7c4c5ed082200fc0ed4f8781fa0b7a7adc19d1eb5045608a8f8582e206d27c1c1a71f03067c29e4f7f87ae138a7bec33b1e253dee1c583891ba53de63c881ce9eef18bc4e04ef18a5e14ac0c58ef09eeb169c7b9c6670de53dc614d86869edf12442ed4f6d9c9a26ca7b5c4fb1cb93da627b84e29ecf21e445386e89ecb096c1944f638fa6345a7b0c43d08453d7e2a1853b02de05327aec0610b053d6e05a814c9eb3015400880329c6f270c71b89be9eaf27e42a48a169eab117421c84929ea71afc7a8cdcb18b53d360f482d6837306dc0dc8171007e04aa7a4c17706d53d0618081ea9dfb0a243374ea180aa00444344e7d84f6089a734c3ab081939061438d409b1b03fc2724d4180aa36323f4c6c31c810cf60f6833c8cdb0bb46a041538db6054a335c2b30fd115f633580870cd915e62bc80630af9390624d8e68867b1b6c19e4e33805e3a820a9c2b302a50d0e35b83428fd31b6c3f44d258d7234926abc02d1aad37de3018c7e9be319146f8472f8c061cba583c2a7160d35261798efc9a8b23946a24d1585c63522685c6bf1ab9241e307890699d717fc75d444d8126113264dc6bb1bed32660178e32991313b472f4c81946231e63178a3298cf0154008883298bb02d47204bab80aa2eaa412c771104931560e38c4d875617b2624c3bb099130c617e82ce985b02ec1604bf780720bbc1044bed87060b5a5f4c0f905f60b6a5f0c0791e7d0c1606d830505a12f7e2858bd586161ab25e5c39b0742099414c4bc185e603144a38b9f8d162c4a5b6cbed03c92c26618869495ef31c4370497b8492093c1d0497791522ac46cc49738a022f424b7c15f073525ae28189678602330a4b1cadd0dbd256e25085891759255e3718953831a135a4a7c4991909251e1a789438aa61b3247fc551076212c245dc3ab096d0a561488294903b168c2ee48098e5a1f9e42485968e670e0c16c44d1818e0b12251c0eb0b26135a22cc45b08b10ad63d18af116d9085e306810580720bbc268409b977a3c4204cc34d0731025e3238c2e812b0a5c1d0408b95e6325a03dc783036101e616880b1193101de1768d41018e2c2202cc2490731015e16f821705b1015615a8977101222a4082854500aa02644b784a312b61b4403c896280ab01540828545103a25cc4b38c9b12d617ec45d869512de2234322808b1526251c2f8861d0782254c3f38bd480ab04142a2896b12ce20744b984a312b601542fd88bb12de022c39789470c3a254a02ac07b09460f744ad8585020a151440488a9103a25cc4b380590846326c4b582b512ee026c04b809500ee015c02a8733013225bc624897b0e5e254c205840f07761b5c5a485bb0a2e150405980b50296049417d83628e5f2fa43f344a3899a04142a28809115222ec251896e820b202445482b512ee041404c896f11fe128e4b1872f12b6326c4b582b512ee01ec251870112f630742c28c8909ea03f447d44a39cfa32044a14079903a25cc02c807b084625ac15a897700f201dc380897b183a128c2c285890baa3d2247fc07b099a0f7415a8977020a02644b78733103a25cc4b3896b0136025434a8887111a2c045498ebb12a6102c1d583bb183e255a04cc09b013201e403d86850d121bfc3384105903a25cc4b3896b056a25dc04d80990bf61a544468a93020a25bc30a895311761cbc1e585f11816190c5f0897a91770ad44bb86d10e1a258a082c81d12e6259c2fd8695111a2a4c4438b01193602744b582b512ee23fc45d86450be2253c39781051d760f3c2b1895312ae307c30e84350766251c3f98e590e35253e2fd8967103a25cc34a888d152625ac32285f10782326c15a89770da2022c4a3861d12a60f2c4ad80fd09ce13ac2e68962929706b41cd408b856a25dc36b83330bf6259c40e897310121a544468a9312d619142f981dd0be21f9464d809d11fe022c45d8e5903c20a5c17883a10732060c1b68ea105be03f44ad49438b0a31244bd4809903a25cc5be8c0316fa20744b986950e67259c15a8977103a25cc04d809900f201ec2fe896f1796313215ac81d12e6026c04a807b056a151439784cd12ce20244ab83dd0e66227440f8b7d183e)) (q (ReplayFast.packedGroup 6 0x6948ba5177a1de292a8bac19d0a7d36ce6d98a04a2e70b9c4e4517185f20b328b7c33f1bf545b6190916b8636062409f5169944a459e3de89e6a2cb274c5128a29137a289c8b1c6c11f7545864fc8a09137a2d4c4c5515f812a269a8aec321063a09ac11a515b9342025450751418d6e4502575c3cb15d545667d98a60a2af28dc5098cbd13e145565138a6f1449454e0639086a2a3421c0b18c84952f2a5c34b514f816200ca8a6ca131406271c5a98994a297051c03e5149a25a42ce0f482d705be0bfc85951478df6450c29d51458b32138a8a1c4691a0945061a08320a27f0b8416e513d89ce02c447b503b85be0b5c81d8032a27714ec8988540a273426416951379eb60b7a89ac03305b144ce8208b732263068484c512f8dbe0b5c45482e1062d44b600880331a820b7a895c37313b944a632a8c2ea24f0dcc4eb512580220532890d1210c96191c5185123946627b43de8a0ea24328cc32a8a3aa23f0a0413d825c9e0b0dfc782511d919618d432e8d44a23716b4271511994ea445e1ad87170da544560d18f589e5f3cbc53a50dba1b62852889c9db150a271259fcb3f0d2944464d889c91c76265a887c55f00cd0e36043838ca217442c819510d94061264509510793fa441c502510b950a415a884c89d112e2df457886950dc2292a883c8cb13f544160bc817b05a5440e4eb903113b9440631789d6a1ff422c4e150fd947e27c45098a3719d6291287dc9cd20fa321287cc9cd140a054c4db50f785f60b42651c289194543d679d82d2830f061c53950f3988a232a860ca89218214ea878c01108ce3d3a874c85b10ea21ec425884721d220ca877ca4113e6291c51c872f1429386e4f589a91462283470d898ea1db232c4ea82a706822f1a83fd07f2109434e8698a48a1d7430c52650e989323faa873c43b077d43964ea864b13b1438e522869515d229ba870c9db1496054c4e250df93b62714153831ca1bb27745268153138d436e4e7815313714366507906709b9435e31789fea1ab29044f98a47142a28e41e584990c8a315a869c62f1485386e1e58e1aa1a301e416d50cf949628f44f78a11146a433646583cb188a302a865cdeb1181432676e88689c270a9c709492b9402276c51e8a11146a271415384991256232a863d093218a415c0a99032a18b39344ef50c3948218bc5234ad595aa23326a4ca0513be27244cb8a4b054e3522860c0811a0942fe27690b8a17b16ac85dc01111ed42e627284e301fa00da85bc3010d5542d6682853aa16702d408050b1947e195451b50af8022004a856c2f1105d42ae2d8853aa15338c436b4db59b6a1af435c89d69b6b36d44ef50a79eb605b436b509981664262852c90113ba1b0451f50a39ade2922850c06300ca0da284fc9f1147e28dc509872f148941e636b83230a81418e8319078a13b226c35e89dca13735fc3705079a0f2293284cc16b0299425e30d90959c9a274a849ce4d13b9424657888caa11f285451c8bbf13e542361538b2ea11726fc4dc89c119d626d266cc9fd19b227fa844c62f1491421e76b869481c704ac096817101c542164ff8499141d420e3178a26a1032d4c4c8507f8c5e1264506507d939e12644e6507b8796302a83cc6b10d7228fa6f7cdef147941de38385daa0eb245c34e50738d2a28d2838ca4b149a272448b834b16ed41be83186e0a0db0b3416982fb01c141ae18382cca0d3195462b48df91be263a833ca33079627b2832c6b91fad418e35886b3148135be6b78a42a0c32cb4371505f8e2e1b4282ec3230dad416e4df89b9138a270c4e0872f136941664e390579eee270a82ac3fb087e0efa829c64b1065414617082daa09f28dc2a48a18a09b04bc6618044a0970bb45cd504989ce411e6ef84e4a08b0784821c6590be541067578d050a8137e626480b91bf140fe343868104ee094430b82a08fbb0abc561437d8fba0df268cc1371a3140f61788d4ea07703cc1865039871616a437d4ae78d3a2b9c74a503783420cc46778255047540d64d2860b145140ce4eb90318c5e2762817c01107123ec2816c03505bd40ae05c8eaaa05303e427c84e919d21bcc1c58a54a04f0cc413f82de9d8b19a476250258c5e28da7bfc4ef1efd408e0f482dea04307a416e501f89920464260501d8b9a1724260501b8b4e3b42568cad10b6e2b442da8010a0330eb43f4501787623c7a80ac34b0735049e17f8045024d404e2f285a10921383e70782dea0231714368500f8022216a6e0c1af1b81403659e8f129dbb3b74425500b82e606d2804c01110f5401e30589a6a00b1c6437b50038a8a36b2790c17901c10fbe1f58f2107dd0a8e113822504ae0a8a800c2f91e993ffe03383bd09813ff60318171092217727fdc2f500721a745c5810e96530bd401c8b289ff327ac7fbc62f13d93fd67f88a129fe714147cc84c49fe33f645064fef8d0a1c627f6c29d0d093bde24c8c269d9f197477b4e799d9e39e27f5c6551bed3bae24c8eeb0d293fa665c86f50cce3d6233fc67f04b9385e1a586b10fca22744548f0707362e9c1248f2b02be385a7f3c303060201027f2c4f109c53f8e3808ce89fc3189428383010d593f7e179898e9d23179474885da9fbb1b0435f89d09fb7141c30f89028aeb1b4c368857506c13f663178a0e9faf19544518c009fab01645388f2a9fa7) (ReplayFast.packedGroup 6 0x2a4c40380b91cf225a449688e913d628344d48e1b131e233c1e580391d6e0fb421688bd10260bd4087818f0e9219842f84e79910a2bc44468a93110e1d2c32a8c01119618b40ee836d04560b7416483288fcf2a4c60042b180ca3d7205fc0bf145602fc1588a8915350ac62fd86170c2a02fc1588695110e2cec3f38aeb20c6151436683331cf217a4882906c9cf315140a58543023a10f48f447e7945e483c5158a25232a1b7432a91e0856302fc30a82b10a76397427584e301f21472158c0bf0c2e17ec15885e9220a160c032820102961b1e019803709d50ac62a28673056225e447c8a05149629344e486c70d290ac62a2871320c60ac41b6873f146a292451e89c50caa44245d3473f922e41d44428b7d15e24852158cd0306560ca40b7858300ca110465a903e8403150c21e8f3b023b3c1419540bf817e2a2430a8617061e17ec28f91fd023a0acc4318695110e22344428a930f46080451c8a411362423c4f98a4d142a36cc56381df175a3c5454f80a90562063c3f342018bf6185c30a88630d2a224439b888515e22234403888716762c04831820106da1b848838b750dc61cfc51b89a713d228c4505894705e2197424c859311fe486239fc6e316ea1b84465866112d224b44748a3f13d628344d489470796164c1788e790e7d08062fd86170c2a1a544488737110a2bc44468a93100e2d344438b3b1602418c7e881dd242e1b848838b750dc647c451b89a713d228c4505894705e2197424c859311fe35141238293040147c6600866112d224b44748a3f13d628344d489470796164c1788eeb1cf21d24073873d05b2091c17d91f0a42f485c51b89e9146227ec5058499128e0ddc1ba82b511fe486e31b8d449fa30b5c16f82fb0a3204040cb8fd0a43301646a2411d8bf6483c1b6811ca41f418c8678157122e41d4443888d110a22445be8b0115262bc43d18737242a441c4bc88f9127a28e44d8908f13e6293450a8db320e2251c56381e111fe2eb40c2873f8e92016439e411da0c617ec08e921911e224d44b88a35140227bc5248a3d219e284424c837706ea483c1e5889d1b8e251c39f411d8bf6423c0ee811ca43317ec83a888515e22234549888716762df448b9215023a077490b8a37146227ec50586370c6a251c24c837706ea0ad46a252179802478436e85f2823b0b5c16f830d023a046c7e852158dc234b490a88cb12ca24a44728e17146d48564b4892d11d2385c51f51fd817e18548ce8e5d1512478e01984eaa2eb009488e4e7784b60daa6ddce5d0a86052c01940bf8ab6157c033823f0a8a418c30a86170bf6478c47a893912ea280c51b8a3f135e292452689f10caa45d41788697110e22344428aeb16022a4c57884cd1816411472c88cb078a0f2464c83770e3e36ec73b80bf1625478e2fd86170c2a156c2af80670a8a19cc90991e323d33cec0ec805505a60b8405c914f23d20b7c1b690cf0d2e221c4428b0115e2441c60b8a151416283432a906ea3c7151483191fd241e227445486cd23fe0ccc8f1832904a64852907cb7d241e41d451a83cb13dd48568f4903aa4271854908d20d1cba48428f1c36d23c548462a1814b006d483e4288b7d20ea4824525520d89d6482e07e8032a3c7478c5d389c8a3c7478c64b5209946a302c51e5207869627128f4d1e903d5022e34a86550115481633786faa36746cc525520399d2175488d511794ea157488b52018d9a0d2c82b51ff94823b244e051fd9422245c508895911b227d44dc86970d8f1b1c44351e5a1ea094c8f24c4b8f7a0f2c62551e984fe47a28fdc6691ee147e629a8e991f8147de513862f145147d68b48a08a3e738c489c51f193d626a4594898e9fa33f442ee517ba24e45e46008a93111a41d48bd518d947a463451a51efa1462cb48ea51ed9b662eb28c5d18b0dbd47ae3cc81e4a3bf477c4f551e984f209728f3c33304b9479679d8328a3c734b432a834b146d47864f58be723bf27f45188a0d23bb12645d651db94223a2445451d98e0632e28ebc9a70caa26a28ead1210dbd474e48b8c3ca3a319548e7c6b9187947360198035227d472e1e78a6aa39328345a9898ea38f00d481d51c3a386004a04aca3b012a26a28e2c3bd21e92bae5248a4d146e284c51f89f115d61a528e1c72f109545d652489af146e19548e15135a26a0b7c17d9174a3870bc461e50778b3a41da8bad175020122de04388b6a383453c79f50d5a1aa28128dfc64b0bed46f689d90411a0a46ee0429098a3733afc1a08e3a9d971c1476551b78e6e34aa7b1cf63169d46d644d86cca367276c3e9cb4f0fa630ba8d8c64b185d46be44d86cd0676277c76489b2a32b279c5048a25134a46544de51ad8d9a0cec5d389b2a3570cec1a589b2a35342948d290fca34f03dc7ac4317913a245c18b51a58d9a2c6c3178b4f13b1468e6978c2ea34322148cfcaf12332289a8cec5990a75466e6ab85f4a33328948cbd12913a546561758aed87962bb28c9c2d7022e0b7a575c65515d546461b989ca9e8f14147a3518f82be0e828c6c9ef1402284432a8f4aa1d30044874518b8dc6449c32a917895c31a545708d86a31310bc6c3518785da237a8c2d0cb22dd460e4eb8c0113a946064ec8153138545fe4eb8153138145f605a8032a11f292c34a888d1526423a8bdc37313b545e61b989d4a2eb))))) (q (q (q (ReplayFast.packedGroup 6 0x8c2d685850bf6151479785350a660ccc79d835506623e5c11d827f05be039c8788a49147a28045088ec319b63662878d1e10d2a221c59d8ec322ad43a61c18617004616c48e3814b1d320cac1b5806302f641e62118f4ea0bf43c45444fd78b623dca797c32b0a6a008a5cfc9f10796284a413cf2f0da102fe05f85e70bf62e7c413885b1fae187488b86d120be2a242c28599203a43527ebc82710b6052c5cf80bf222e417c5e786d715120d6c2cd859f22124622413cb9f017e17ec8908827146a290c51e88631fae18744f79079145542b6209862ca0f3157454485850b32476c60e4fd7947a28d4883855d179e1ae42ae8a890b0a166c2cf8fd7002207741bf903a904f2e7c05f9107215a18745cf80bf0bce157436886d706ba0d6c0338827064641e47c1853d084216142cc901d06fe43a2413c61d224217ec887814b15120cc42c28599047607a402b82d701ce0b8461e88270d722832887d1cd225e161483750ad973e02fc2f385fb0c4e42b4883d11920bd42b6890855d179e1b5c1ae835b20ea019c442848715e2111485685850a721b9c1b69188a15b2a2488e4e79947640f44d44cef8dae1b4c2ae8716973f02fc7e18a2f0bd202fc7e186150c2e17ec5cf8863029633bc5e78f1b16ce158c8a780d106da147482490ce99df28f435c8a3519de16147eb81dd20760db41c0837f219e16ac0084cef82962a249088a75219e2ffe1b68e98973f17a405f8fc30bf633bc5e783591e3615142b182cd01720b8434e888515e22ffc2c2853516ce0db48838b9f0dc52ffe5ff808102962d9c1b6907299df17a405f8fc30c2e179c2fd8917221e16148568cef0da21b5c33e835d06b6019c2228539225e46241c08e78a3130cc4777903aa25f212c8e8883299df29d429a835b1d3233bc88f8e6aa15b0214043808121e2052c856510fa21e2ffc54486d7223b14f4019803506460b7a5ffc56717fe2a6a887c08102962a24856ca751d320db48569074a2130dfc80750ad910a41ce5788a251196289a838cbcf03b229d239fc36d00ad02fe39f80bf21d51cfe83180bf0e7e41c485190630b0a02248ea5071a14617a483882e100aa0194100906f0c3a42b2838d1210bf61a5c4428af10dc20db457ccf651c3508060a5820115111cfe05f85fb0e7e187483890a32242418c8378f6506da2be2837c033010220cc425803700fa01fc423801309d641ba838d0630b0a47ba837c72f20113f4651f8c5b14891cfe05f912120c617ec39f8e1b02963d941988e990b0a08ec13f912f21453d960a58a891d320cac2a18fc115d605ec75bc43d0b05386e019902c8e7f418c39f90a29c0b1eac64c473f86da1cfa666c01110c52bb624c8a9e95d7156c88748a39eca076a3acce5d09d50e4e7ac88fa817f0e4c30a89f30c2e26c45258a41147223e44bc80bf0b0a17ec3ac88a3142a423c1e58cbd0d2a22143d18f371c322eb432b84a51aae0604075818d132e41c41788b7705f60ccc75348a38b5616bc807837f10b6052c6668f868eb3292c51c85850bf61a5444287a30eb247b450a47598b3228ba1c9c0bf0b0a418c30a86170bce17ec70d8aeb1146161483187591e0a28dc4d389e9141628942c28695110a2bc4371888f171212ac28f85591e8e13244c680b905ea00e4702839302251d66159858515da166c2cf8f0512ca24a451b89a713d228c44fd8a0b20e6319c24c8887111a2214447825f056a2c0459d8b4d15e21e8c5c488ff0dbe1b8c6cc818d1d9e1d6475b810320de305c3668161013e032a75bc92912ca282c6cc818d0e9a1e644c682f50072079c6e082931a892bae70d80bf0b0a418c30a86170bf62bac451ca3513de28f4508865511461ef2575c5e70bf6418c2c28eb715d63c144d389e9137e282c51285850d2a221457886e305d6223c5c484ab0a3e156426084c90a0a02e44c6803916c238141c94f058d2a22344428a9315e21e8c36f86e317b619544b488e913d628344d48e19079632f47828bac9d6f463434a8887110a2c0459d8af10f463adc36f86e323be28dc4f489fb137e282c139865b0932366447f818d1fa241be2a9921a9fa3305c36680c906a2351275bcaf10f461b7c32a91de9c3717ec83180bf0b0a166470d4e7986fe004270dcaed145529ae31b8a6a95db1a544428af11b561b7a05fd0630c2a179c2fd80bf1c362bb45258a4d0d2a221c59d9211211e077475b89c91cf2216a75bc8e70982132428d8123203e0b6a576ce1b017e185430b85e70bf6484c75b8e791eba20cc425865515da218a7aec4c10992036c28d4aed8ac23f040ec805505c2211c576887a9d6f28ac2fd8a251d6e289a782c18d094a466a75bc655232939e60a58a8901aa08042b081d921e9386e05f84ab0c2a185c33985e70bf6147c2ac8b21151214ec26084c90292104c28284ed017204046bd88631c3625e449e8a39148226c44f98a15132e0f2c17a80390d362234447880715262e241f683eb0be24114087844f085a03ac53284789c37185430b80b920c619cc2fd8aeb0d2a223c5c48e1b134e27a4505898d05ea00e4087811301d60e4e01c82f5146224a44b28695110a2bc44468807169a221c59d81af072639e476788390aaa10cc8c44e79a0de1b7c1ba83950b221d343cc81e687271b3412783930dc22dd488e4e1b911e2e244428af1111a) (q (ReplayFast.packedGroup 6 0x132205fc089074e18744f981ed147229040998a47149624f447c85fb139245cc7de8887111a22445ce8a930e6e316c53783c5017e277c6da8be31f760a9c19a81bb152e098c0528b6c874f022452083a7011204cc5238a390c8a26c405f89df0c4e0f7c525893d12f2061c2fd8cef06660d842148c03111a22444398a930e6e3a548228c5b207a112c23b837114c90e9e0448133148e26c452582f10c4e0f7c51c8a410c8a24f447c8979030e17ec4e48fbd111a22444398a930e6e3a5462d8a6f0862112c31980bf19de277c6da90c506663eec1538e651cc20e9c54b837108ee205c50241338112061c6c48a2e8113022451e80bf13b639145218a35224236d42fd8373185e22a445388af10a21f1439b92091802077409989c514ce2af60eb841b229e2c32533ca43030e189c4d6829719de0ccc1b08399073a159c17082ef03521b4446889930e2e0b2c287812901e6218a099c971126a23c41538e13066a34ac18d89ad04d20704116861d03ca27bc3cc8631079204ca044c0bf030e299c04482f903ae0b448b883610ace44ec8a7842100ae2c347c18baa8113022405f8e451b6a3cbc893918b0c4e299c89081870bce33bc1b085670da21c5c243844508262af256fcc2f13992af68bc85fb0d2a06442c2851f110e22343a58a930c5a2af46058c01048a09ac0e084572122133c43c8315129a38141194a678bf62cac4548adf14cd41b661789b295bf02fc7228db51e5e45e430e9191231644842fd851f15be06444398a930f7a17c42f9802f079209bc3a98e7f12d9299e72280bf0bf6189c1ef91211b6a41d48c091d3111a22144398a9315e239fc7978c2f032245ec8bc826f1222266c2f88e9508ae10c45334e459c8a061c6c48a2a9c8b061c05f8db51b1218542fd8e450d2a2894513865520d93f561e0920c830f3f540c390eaa11f154c2a8873c9fab3f540c390a29fab3f540c385fb211e1a52867c0f3006542464ac891d0ea5423e4428af1224230ba55ecabd2419391672286949fab02fc4ee818720650fe627583f909c93c1617389c6862f1cb440c831687cf063c1f34e1586820a9c18d4c1b86962a5a216c1e118350fbe17a803901d61a6c442888f0f462e2426d83e7830a044218bc3eb07da10b423c4187862e02fc85286150c2e17ec1f3897911f224f451c8a4b13be293452089b113e60fbc8478a1503c21a54443888d110a223c59d87c515261e8c5c487bd0cae385419d91b5086e18dc315831b063e1a3c0ac8187153d385659d8a1503c207744ef893d11f225e41b6833b236a10dc31b8e1501ce063416e8a6105c20bec538899716bb058c0af8b5c9c2b0f2c26c8e15197a129436ec1911aad0fbe51c861513e6185c4d889df127a23e44bc86730bf63b7c17082fb0d2e265c42d8887111a224419d8039013a03f459d880715261cdc8da9045086e18dc36e865707de0e6c0d681af14e50fbe1b683711f0e298439681dd0fea29c440c85f5128e0fbc1e283b48dbb17cc2f881dd07920f1416f8d5706da252a1f3c317017e185c2fd83e7146e292451f86dd1dbd32562ac8f468dbb0b848958c9487cf0c5c05f86150c2e0f9c4f789db146a28f432a89ad12e223c42fd8edf05c20bec4318993013a30bc19d8373115222bc4288737241230041cd83c9078a06b46ab43e78bf61a5485286150c2e17ec446888515262bc41f389a71352267432a8c0b0dbe1ef41e08585241a26821f3c5fb0c2a429472288910e6e221457886170ce60f9c51886dd1dbf17a4468d1c105a11b7617082fb22f22634617833b073606bc02c8b7522e90f9e8528e45110a2bc44468a93100e221c3e28b3b0a3e23444b4892d11d227ac76f8a0d0796233c7828593067646d421b906d0cc21b743968819107e219c45e863d07ce013c1a18555055e0eb48cd4edf91d224b44b488910e6e221457888871676212c07e8f3f05c20bec58d9127131e46d41cc839b035e10dc7ea48d18a3e19546058c011196411436f802f0782115c1bd8585241a3b7c3de84cf079e23444a88f15055e355a76fc37b12b21d4a722c88515e2223454989cb13aa275c32a8c0b0f7a1b7c1e089cf1af3161490643178bf602fc30b86150a3e0c5c4bc88f91496277c5268a4113622724153834105d62a5c34b888716762e7478a8a851af212bc19f8e44862f424418b90a51dbe28d451e89c513b60dcc7268341219e232c2cc88a70a7a1f1409890de9dbf3b7c4d98d2d0d2a41b64428af1185d3b7e34a90a50a3e221c4428b7d16762e743e28af121d22a1421b906d1dbe44a44d44edf86820a9c1b98d7905d6232c68486e316ea2b4c19f8969125a3b7a874c88515e22234549888716fa23344a689cb13aa266c4eb918305d619548768c0b187a1ef41e08457078a16140c889cf1aae0aac2758f1501ce03e40528ffb130141b68368a3098430ba408743178a8a0c5c52589df149a26c44e48a8505d6308218bc317212328dc52489dd147e26bc4e3837305d6325664a88ca862f151418b8a35147a444c4ed889706e6424218bc545062d41b61b990ec862f0c5c8d74f2fa2421b8266dcfc10a7914ce011859d0c2a16b42c290e90bd217ec2998f5d19b63cbc198823b04fe0b7c0738a2b0d2a22143d18a0913ce3e5e65e8d9913f53cbe0a58539006a44d266dc0611d320d540a5906c8a67) (ReplayFast.packedGroup 6 0x1f145498b890e6e0b8417d91a50a8a432c29e9105026247cc199831d063e02741568e790c5618bc117896d1466283c4c885f116ee06b47194caf995e0fe47c0c89900652cbe2fd90330df60db483a888720ae23ee1538b3b0f8a442c8018b2e847b02242f38eb7004608f482d8f810c86187485285fb11f6291447a893912ea28dc4ee89f1147e280c3978ad71426221c44688851f421d2c5498efd0c62316c1e083c509d63e7c90184130a7a18b47ad8633046205448cd506f88d219ba47dc023047a23ec82dc085010619ba47dc0230c3a41bc2f4823d11f6106c17c80b121320b642a184691df923ee04480230c3a08f483788fb243a42942fd8b2b20b622741b691a900ae11a444c48fb9f42226447d423d8c3a3adc01180890bf608f45228a37147e19144f886f30e5e2b5c509888d152617c41e084eb2236175429e80b520dd3e062ac9218847b187404486f30df608f475b802320de44e40cf8f810a86156c2115139a41e022211ec36d010e021475b80890c3a429401185fb0bd241bc11e9215243a416c8b8841b21423c8c84c81770a7a019c2a29138a0b72cac82d833b0fb222743669003211948764ea89d91396273c39789d6a42b021c56890b91cba175429d51e78ab248ca7d0c46d1f413ade75b80230112479c909cefd2009226605a88990a8610f429e51e780463adc2fd8695110e28b459d8469010a42948d4c5e90a8614ec84c85450d9a0ccc169910aa27307542fd8695110e2cec8f386cca24b0f642118f9e9f2f221c4468b3b152646a275bc02318fa022270ac3d7223533e611e825c982b0fe47ad8c14995f0f5c67c41579406284c5dd89c68047055c04480230b3a28aa299c6ff17e1008e0ab80890a6632bc011838b199932be1c480228a6702247eb808902ae1c1c51541578112055c65785b30b6214cc7f480888a67022491185e70dde14ca657d21502ad2efe1c388ef9eca01f20abc615011217ec0ab85b10b6616b42ce88ef0dfe30446098a750ace096424786950d0e22345498e1491df02240ab859d0c2a16b42d985b10b0a185c2f385fb11de1a5444287a3111a2a4c4f38a091f2e039c5df83891cd523be2d685b30b6216146578ea1071223ba657d0a5195d385632186692012004470a8c66995f16742d68695110e2cec2d885b3195e3d7475b85450d9a0ccc62c9208995f1a544438b3b122e46b42a286cb195e0e247bd921d1f1d2efe50489e705be07745df8a2491df28dc4d789f114260f2c178869d111a221454987a30bea23bc26d4caf8d2a221c59d91ad0a8a1324260851b203e048c16c41578c2a02240ab8d890dfe30446098a9914ea159c2b48259091e1a1c3348023195e489a0abc08902ae008a0cac19502d2449275bc1d91f823d720abc08902ae3ada88ac16d06d13ade2fd91150c2a1a544468a9307160e247eb86f32012004463386431c2b1ef4423467f9ba60d047c7415781121c1c5168eb706da055c2fd80890c2e1c1c30a90a50cfe1a54443888d15261f1470a8a2713a60db42fd9139066614f4098831f0c5647d289cc38b220b17a489c853c9d6f0db404490a50cfe0e242fd861501121c1c0ab8695110e2cec33d867d0c2e38541c585450bd20f6c90991051d6e11c270acedf05f6147485c467f81121c1c2fd8695110e19fc2a289d3137a1f146d6908c96131adc70a415781121c1c8528a2d0bce48cc7e085450bf6055c33f81d91612447a33fcc03167a46b20abc5e7246617ec0ab867ea46714f4264819f213119fe2a28fc1235a1b340ec8333047a19fa918c38b07123f5c666522f92ca48b688c89509fd30e0c7f48fb0a447304453a835b182544562d69115244548ae1e78722a4230e247625115a4220fe47eb80230cd24452914c28d22e9489e8928c14a44716b49088fd7004619a49118392a44b190c37952238b5a068c0cf921b0a8548864ee89c7243f0cd4173921d854e37e290dc3f90eb1486629e909909912de609f8b790531484e0089212a42f28dc8ee8a02a42b02241c18022a427482443452118b5a1bca907c389002148265a7880ea3fb1bfc7c651f1802221d207ac0f5006547be5a789d2a3db06040d84c0d981a232a8f4cbbb1315478635e893aa3bf142426051db9f96159c36851d385ce26fa8e8c42107b947362498408a38f35845f48d4b0b5616bc5d54f8d9f1a1b425e0c553178146d652291b113b905ce0b88173059d466e39e87dd9ae61f7438d516d800e0ab40de916ca32b150c0bc8eb685030a04195518d854e208a8c4c2390651460e3d48e9699931ae4664517b9e9e21d28bac33505ce0e628abc9cf054e26e289ac9d3054e26f2897cd17136544762478ca2a233024c046895907960fb288bc1c103c9444e53481e4a21f074c8b851098102108a883cb4f13a943c674c8cdaa1df1ac444e8e170a4f0dd429350ed8cbe0f442f850e983ba0b5a86fc38106fe3332862c2af1c6542460478091073d3cb6008882e9cdf0d8436b4e658d7a39ba722c73700b125be4488737110e2cec1a7896f0d993816017802d0be90266149809892870d4c4a14527928e149a677c55302ca1b32533c19514cb05a40da43a78ab23cb20c3cc81146d04ce17882f312f902fe4ea865513ad02260448133030e0e9c30e80bf149633bc1b085670da21c5c877919d0b323974906481781aa))) (q (ReplayFast.packedGroup 6 0x48f42898bd4a47b27e47c5c98b226a0cec470892512c226f47c58a2ea407480c8fb523b9742262a91cd0030eb31d6429e519b810a416c8cd86faa4370c2c71152038e061bdc49386670cd246c61c58e6aa337067c7b0c53d1ec2150a89cc2fd0d51440619d82a722013e2e1b9910099c30d0c670831c8eb3150c158843d1f4e3e2c2c1439389f60e4c0cf81a30eb2150a892c38b2011440617280c71c8f391c70b50dd8932436e68b91e1114d400e07082cf05a242848014d398d1205ae13e867081c302cc0b580e0962f13fc5ea4a8f8d1e2a3c16742f788821a2210ac21505ee34e45f885630d3e2c5a69cc2f7042a34e45fa855d042a18643098d3923360bdc37e86d306663e3430d86f71582190c2fd85451dfa11a460a8f3f05c20c0c4de8a2513f2274c50482a70932208c4c1898f0d82372a597c9ab13b2270c59782e3054e486a84bc73f0a853e7617e8be09a73085417b8f091a72085275fc0fd1e7d34e630d91f3212931de69c84b0972b1c247c648fb8c36054a17bd139030e08542f382f7241e28b410a85e705ee44e45ca86190c36480c85290332336085482b8ebf1bb60d04153821511f60db437b869f0982131c2a280b9235a22743e58c7691f723ec3f18d2a9d7f0d0415385fb141e26ac4f682e31d7e1a7c26084c70a8a02e471791ac9d7f1bdc379836d0c8623ec42787bc85ef44e410a8619172a466c30d9203212e1c1488f82f713ba291450189f1135e284c4e382a7214a0cd475f42f78e0a1bcc3218ecb06da3e748528f77220217ec66282a721b60bdc4ce8dcb1341436e7e784990bd13afe2fd84991d7e0f2c7a8898ea12f480c89c82150c322e548cd85fb212e27745228a0313e2284c4e382a709320f2c863d0a51ea228fa84bd13923ed2e569019097042a186c30c9139172a431a84bc2150bce480c86d920f212d436e10a861b240644e486e91392406436c10a4f9d9f3a270a86dc6190c3617ec87c923721b64494819861b02a643aa892c499113626cc4e48dbf136a46c41b983cb11522da43d94f9d93b2283c4ff89ab13da44944c84dcb9b961ef268dcb6906da346c7ce5237a302291a91aca450c9629320abc1571329486e50789ff10462642637c07d010231ba8e6c0370102473290ad1210c8a2902907c5590a0613028cdd19b0429480e10a91f38c36479e17e8edea397117421c8490a373039c79f51a98c5e27aa8cdce8f0d3e2caa8cbcb5101ce3e7289cc613042944de1748e9ca24b0a9c8dc4ebf9d7e38ea88fc51110ed0bde17b89a09d1f3a3c272510fa32e289a87dc5590a062c5a862c0e716a2271a7ced0e91d492e5627b8b951d1f138c72e8c149cf3285432a8a0c9c6334b44e44d9793d619544f94cf993fa195450242198432305a595c6f316561bda663d1e70df131961e58f5096573e8477e4215804608545218a3d1656422260ac53b1f3a150a595c21501123e7c51546ed83aa0972313c2a71ea117a61538e8f1a550fe615690c4847b1f6418e421f9b2e284210ac23d0112008c10a905b043e1b4429e853b0dda11a472086d702da44da152d085233628ea10fc23d0ace29d4011821520b6087c0ec835f05a61cfc84c8542846b2f8c4e0421f8bf6087c044823d0046179c10a905b23e6189c2b3856914ea08fc11a907511221cdc4468a93110e2c0444285450c8617a439f8543029a02741fc82a505120a1c81d42a596560a940f58cf920760ccc1b68e79207a46a2595c99f134226a44cc84991ca10fe6466891113aa27644a6899b139a275c4d989cf21f644e462d8e59086a03248e542359f42305210fc089047a008c10a905b043e1b4429e853b0dda11a41fc9148843f0224011823d0c3a085482d8a750ace15a40ea821f0e7e150c84c841b04691cfe2348422846b07b42fd81311eb61cfc11a421f9f42449210acb2b047a087c29e81310112008c10a853b0bce17ec887911b0df647cc1b686d71c6202d40088f3f08420b841b0869d110e221444887c50e6e1b5c1998e7918ca1b048d4831d054e40f44cc4c6593b240f44cd4b2b8112087c11e853d004608542fd861d03da04c488786fb21320db411a831983ae106a11ac6951656221c446921d0fb21f945ce8a9321fe0a9c173833517c6384c8ba824706321b040de8261039a08d43d4878c843f008c11e8089042a087c53a911b0de60a9436785e919f1087e53a85fb0c3a075437986fb0d9e0db488f8cf9051a087c63286951656223490e87e5152645d487f4215842a0fe629e853b214e486a10ac089042a189c90583f8842b1bcc3678a75198e075488f920d19f242e410f821509c20b6a8f9c563243146a6842919b9ca2270a89cc9cd20fa12ca88dc3890df5443e1c586faa20b0bcc4bf500384b605b40334f9f8aba2d22657ca750d9e443a597c335138508f601185fb047a189c1ef8b2f148a23d449c8975146e27744d78a3f0c8a0bc414b8697111a22444398a930e6e3a5462d9045086218cc2258477102620543a48a7106e20572601ca3b1d2a26a2597c023165e300c6574eb785f60402601d05b214a300c4438b3b234a46a42a28469220a42842114caf965e008c11e85fb20b641d44438b3b2216151429d84691dfa390481d4b2f81123adc011823d0c4e42945978caf0df60db481985fb2072300c2f48887111a223c44888d11676) (q (ReplayFast.packedGroup 6 0x276c35b8a011422469c51a82b3014e292c1b9892a814f290c19a86b709320a9c5618897169e10dc2a289470f8e2e844c9887910521ec454986910f8224d44b888f10a3e1b6c8de89ef0796477426c818f01ce471c303884300e6116c2fc81dd014e09341a18c6106da44fa053ca710e56014c3cb877910ce029c31e909d04620792421c59710862124538872d06de0d0a8e3c87910520f2c26c818f0f622a4c5638dcb0bea09c440451bd891a143c83b51b5819212ca8d3c39314553ce631d8f38a34b1c2c56451158ac6445285ec5af21792ca63078b28a06f069c81b40af855602ba8c6c6732429451638691418ede15cc3684d8388b6360a293c6b10a4d203635f880c9e731adc79c4f2b81223caa899c03123990fbe30783ee920324048d2477f8b221dfa6e3c3d11b8d42ce04190b2a22b44cc82a4ffb8c1e3fea81bc083206d3ff60bc8ffca09b388c82648b58c0e22d219ec2b3067912fe03291e4825312fc8de4127824e04a2057c49f015d429e17d91c6a13b0a9c8a0508d89da451283fc6b7211940a62d1902898870bac62150558ac613027c0c6db2139078e538873d14c2078c38d4f35811e02441d041e38c9e078c2f9464d8c9a2982373c3750cc21b9a713ca991ef604d26d6c6ff246204d26c2c0a122b9350e37d82d90cd2199c8d34b958d7a350a1c9cf351c4e085418186ad0a260e4c7b58b2f83ae17a68678f3e87270e4c5ca870b165e17a44de8a2f2242389c6da89d31b5a0dcc6178d851c253dae29d90e70bd93cd671383931e6a14f429d90a71eab13947b584ea9e6b389c1c98b950e162cbc10a8f351f02274a79ac2fd0d5a14f429d80e11eaa0b4416781d70bd60d848e88f349f030e4c5ca870b14122cbc5ca83930e163e042f489f91b6a0dcc84d88a9093236d489a87b29f0317a41c98b950e1628ba73acccb06c1389e1c98b95042a389c73a83090d9e32bc35682cf02323cfa73ace27172a0e4c3678a750ace1c2c597821503b217b483582cd05a60efc02086a301c2150c7aa8d0508ca103a713cb95072629d43858b2f0bd2085473a8e2703aa425274ec4fb217139d66da8a2f2242274c51789bd13f2350e1538c2f1a862822713c5ed1f022e4a5cac5e90726085473a91390d520c0484a4b2f8bd20e4c3848b950da215747a1909496571c2436986d114ea096c12c8cab20aa1a22560c68919fe123a2f4c393042a1bf435482fd07261bf437b8ac10716295410a86a91fce0c0449986a71c4e2cac7cf8efd0a2a118c20583ab0da62fd41998545165e28244e986fd0d520b8437b836d13f226f424c82a71d3a263c4be86c10bd1389e1c98ac10dfa1bdc144821515222e547eb86a905c224cc7bd838b201220d40088f8f1dc621d424c80c710960cd46dccd27057d19fe19a8e510f8e2e821c9c67f072613dc85c43939c4e0bf4713867f20fe28b41c986a31d1d0e4e1c9867f042a1a9c27f8f8a872719fc59583930e0636e21c9c2150cfe1a9c27f8393218f28b47c5cf8b13f10e4e37986f71fae19a41c9507f8cfe3e0627d84e509c60f5c7c04db9945a389c33f8db906023db65178f6d0cd63e2c4e65003a006181c2ff89aaa00727b4300899c9c4f085433f86ad09fe48e433f82150d5a13fc4fc8e27145a3e2e7c589d29c4f28b410a86a91a6b1c0c8fb4bfb83ae45c246dc4a517f51d6632a8f15114e325a33fc2150eb2236c33f8a37140627743ac8215138e0a9c19a8d351aee26545d087cd0f8e2a4c5788e27236a2932713c7050d4e143487e4d358cfe27744e38335054e280c50984990eb208543878f431aee26bc4ca8e3b0f8e42945614b698a22445233fc759042a19fc46dc2fd227235dc356900311b519fe33f903316d208543ac867f1a6935de2888e269a6b0cec67d905720fe0a9c875815322420c0461786ad1152229c28887cb1e2a2e844c74b698eb21c1410a86a90cfe0c043538ecb0a220b848198ff107161bcc19d8efd08c611a467d88df14ca1514597918d1eed29962f08a650a7d19fe3ac82150ce61c3c33f8d3512663d0c35482e11aee2da44ea88e5125225944fd89bf147244044c64d7793ea273c46c8959123a26e450a9101130d2da644d8d77129a244483e89df1396275c4c0899b017e0f2c30380391b8e302c62b8dcb10aa164c5b48acd06ea0c5a6bbd23f09320cec44d90c71aee26d44e489991c620f2c303837316d2372a6bbc2a71aee2e82863c97f132e0a9c1b990c6a47f23544aa8919140a27844db899f06e6385c1e5860710a2302c4fe511586161aba880c3732201431e4bf8997118224144a087b31c2d34d63878bfc8cff1c3c10a8ecb124e240c7eb86690a220e2c7bd867f106a3e3c804801110ea3b8c4258ba10932349e72887c68eb31d645164bd593e20f2c2ff90c68eb328944e9821517aa44543ac82fd0d5a145408189f911c225845048a2f13ce289c24c910f0796195469a88a90fa60abc55886350c6e154c8ee84d90e56164c693519b875a355a88ac75913f2282489a84991a6b28bc8878a271e2a229a3accbd5042a34d491f82fd0d5a14548cd8759213243dc16781d9222948fe10a8bd51a6a40cc10a8bd51a6a27e435b8a09226a279c5148499079617fc901cf51144d34d648187031a692f5610a8bd524062f5417e9238a407144c18486ac97ab274c90182151c9a) (ReplayFast.packedGroup 6 0x227443887e513f226f434981190aae28bc8978a2d210643722abc961124a238434981190a6e3c7437088cf06ea29842ab8a2d1d92251c21b8a710c6e289a2abcf1d0d26046429b88cf124a258437083750e92204c3c18a610fd60db4470851f0d8a2cac5148859134a0b8c30082970cf210c477a83df0796155c68d8347069229c268dc3a11a3647a440d8aab22d1346e24c8103060606c468d80c91b61155e2ab8349231d216618082d9219e0c0416b81e905b23174289c3311d3208ea07dc9bd01f6214455889f90932216430085ff134a144c1e7916690b327e442881f10f7a144e349811913ce24944708537103e1264712898b22c22eec3d9843305520aac55241f1879e17c207dc9bd234e03ec4fc851310b221443e5881f069623844928961145e2694171860713ce38944c580c7177638045d082c50aa2154c15481cb03e2289c3a0922b16fd144e07d89f90d2604642898859a37a28a2289c851156212641808cc310b2144c8cb89e690b30c04661892511c20d2c0f68ab10f96207c349898b22c214541728bbb1c022e841ef85450552184454d885915121c6c2c28aa8a32f0f2c8b3c4d9232e17e207dc9bd234e03ec42889f90d26046429b8a2f1452269459582e3145a0d2c8f28e2522cd47964b0892511c2214455887cb103e12644c58dc7018e2eec25182c50aa2154c0e58a710be6078453051cd8c261c0c49951a78d26046486eca2923b21c0c7eb90dd1cd503ee4de885101f638948b440fb93f2469c4288ab10f96207c24c869302322d945148b2b12c228b4517898b0696128c1728bbb1c022e842a282a90be217cc7198a9b03ba097c82f80fb1645471e1c386f6a34f469c514519781ce0774591512f8dfa209a752c02f005600b475250dd8b663e027a0c2d91e820b7a819c3031c7b144c71e4f8182923d821fcc3930b3a16141fc89cf13aa26cc4e689df20663e0477b89d90c961b7c4548ab123ba272c599c2fd17650fe61fc9033166628dc77b8c80a0671c2c7c64b33a0660e4c2c28ef71a2e22a4558885105fa2ecc59990dd23ba3fd286ec9ed235227c2599c9f513fe2ccc4f05033872616742c28ef7148e0bf45d989f30bfe43525d9c50d17653bde3878cd58c2644e2485c6b70d7a29321fcc3930b3a27242cf859b1ba6097c4dc89bf0b0a26dc24c8949119244bc4548ab123ba26d4712897f0d7a2ac43d984d509460fe208cca2b144a04644e944679676240208cc3930b0a029c4fc81191dee22dc656890b137228545078e4316a2345c32581dd115221442f985fb0bfe180489c89e31342119c38a4977a3e61ab2485cef7072622dc6568585137a2d440738a2f12ee345a233c1a5116e3d642338cd5121632bc62e85409def40cc77b50db87124002819c6fd1f1a26f266ac30719a93bde1c985b30b6204642c28ef71426271c7508a4509320e248008e4316a226bc0ee80e70c02135c4168a9314de28fa77bc11923ed30ae5808b3b10f230ac547411987263bdc45b8cad137a2d440d28f5908c211bc5a88e4305fa282424c903313ce0f2c8cb85fb0d5a145408c81eb03ae43da819c61f0d5a144c03c81eb04161a1277bc3930b6616c477b8b951eb2350455a4ef79ba63dec5434cd183d6075c03c40a7883e029c668859d13b6280450884990b0a436c5254cd1883e28aa5eac2ff204120c656291dc883f029c418859d0b0a107c4fd8a0b13aa437451c441f814e20c42ce859b0b3e16145ea89cf20fa3e3c4ef89cd0a3e3c2420f4b338c96321a20fc25f129a233448889dd1f022ccc4e583cb23ba3bdc6e3882915620aa41558b01115223fc3718cc906ee1cb453088110e3e107c1d6878a96672774599903297ab20c478480a7106216742c282a70a3e2f546688959142a236448e8a130d7a3d8c1b983350aa2154c68b88a9114e1f2c3d987c5093e1274257834306360b0c3a081bd0e4533865d0899699a3126415391cd06821adc3dd8ac310f21efc3e388a723ba334486d8ba11c4a265a599c70f0c3e12345994cd19a2e27ca5eac2a712aa23545028a03066a1af47b183731a2e10dc45387c519c120c64188a24972b0e24543c7030cd21bd2418c9d3238e27e44188a869217144c01f8625121617040d2819b19a12a1e5178a290c962e52418c0a7238e27e454385850b6216cc8f28a0909320a9c1818e2517aa1bf449991d10bf648e491883cb23ba315c41886430e6e1bd41b683891a563cb2918c499242a0e2437a89eb1c8248c291cd067184e1b0451d4bd597aa2912918c2dd0d82039c43c88291b3148560088846a3cb029c54389f9145a1bf4369833314121bf4153898b05ca248e4918822a3a30c2c5db51cd9426437452651c7814e2a1c8decb2b1459469e3818f4296571c243098b2b0d4d44fe30f851312052a1e4e98585150e44fc50486b7054e126443c882923ba38944f34a8799f62a1c4e9513fa27e1264504513f86761adc1538ac30f8e48ea543c585056644fc5048e4d247a0c2c4fc8a87198544fe2c28613120627e45048a8786761adc15384991586309c3e383cb17422a1a536c54515d612cc53d823f14d9029e8d380a70aba0e4c4ed8a111402126451a8d8914862d2452591e10c96229c6174cfd8772019a495c50f091a33f2424d2310ded029e1c98a49014e210e33990a28f830dc470940a78726)))) (q (q (ReplayFast.packedGroup 6 0x31c63588c710dbd2e0e41484d496d3283c84284d49667018c6804b2f9afe28ba1fcc309154d0e4e07d83f90b3a0e4c1c18eca964711a457fc5430296020257cc8df0d4929966cb89e88d4b3d6435248ef8e1e18845b448df86023d321fcc0fb01ca16641c985991d3a16647b484f71b761392072c0fb0d260fe407d80e50a1a237c3878b8291bf237c07d8b3301c9237e07d80e511be29942868cbf008223bc1bf838106da18648318af92186010479788a9103e415c57f848108220eac591862f13fe42045074b23a39227f257fc0111db92be651b8a4d148a28fc75089af0902180420783c121e52996286870b0aba1b541ae8fcb090e3a42477c0fb01ca143430c82dd11be299402086a711de021c7a285d70b9e2bde54490c891df03ec16e88ef1c363d942cd801091df167c4774a6581f603942868cbe91bf389407248a59e4608a2072c0fb0d2603941fc487b98ba0cc242dc6b115ed20ce150825104b20ca2413c70f1e85174614f8cfe883f2a2403f40e581ca184c07d8fc30e1e47a489c86a70d5217442c2859b0b3e171420f837f1c36209c6488afe904f386c0a588271e9d107e8f8841f201d174607d80e50e1e447c3098fc311de1744242868108d229942ad8aeb0d12095c1df8caa8ba303ec0728fc311de1c3c8f48af906da0dfc008884b201e319c90a8f2d0c0e4334804441f8022402490a8c671e5a212c24c83cb0c0e41a2072c0fb0d2603941fcc41f07f1039607d85d115d6216c2e4855f0a6a171443b8ba50d563a6407282d5016e20ca352c30116462eac16c45d1914a437407d885b0b36167c59785d11b6222948318585200643548ea88a910a243f482f88df10f61a944198f4f084610e40318e90914b03ec42d8db10ba2173445282fd193e2f82452c0fb10b62cbc83185851b62400c86a91d51152214487e85d10b3e166c46f905f0d4221ee07d8b2f20c6216c2c28db1200643548ea88a910a243fc40f859b10f6108c7a7883290f701940ed85ed0756439c4528f4f16a621ea82fcf3f18ba3d642a0837f0502209e2118e99104d36c618091e90b9a330a2e8c0fb10b614445cb80450ba12cbe38591db0da91746288887706061744867812c90b7417c1b680fb10b6156c2a282dd20c62cbc6d88f2f21d536c645488a710a22cec87e8ba721fd2cbe17e8db1165d417e07d82dd15f13e2e31791fe90b72a24419ce1b06da212c4238013106621ec42d83cb1edb17fc8794f55804a0e6a603c1d905a52e5e1858cc291df0e04477482780c60daa16ec70b104d03ee07d82dd0b5a0e4c89785ad07063d943634b2b99f227ea57fc14b002202dc1408177180d23de474892d12d229ca01ac0f9060600d46a544df853a07a411342dd85ba2cac07d88f7072616bc2d58aff05fa184c35684df1e7d2bfe3108aff09be46f2595c0fb11ee0b743098b2b172e424c7aa8e251ed93d5647b909301f601147c584ff214d2e5e58b90c685030a0419748f781f62e5c27d82dd0c3e1ab482f82fd09f623dc74e917b21792e5e82f80fb1eaa2e5a832c6890d0209f41504f5585fa383e75f8032972f28bc83589f920be03ec5cb883b22ce052c07e8f550a852e5e07d8a25131626944f38a2705de031c3038039172e16142d585af1992419473588a903ba0dfc3b58e0e972f483472e8b971535459e2d785ab1ba645ec41d506b81f641ac82fc2dd01f62cac1808f4d0066052c07e8883016e0e048b3905f0b5646528f9c40f081a10fc24951e58612080a378c9d313f2262c4de833517410b7616e80fb0de20e4c2d785ab23ca137c84a8e7d9cfa2ad28f2c2dd0de242544bbc2fd12ed429e85380f906063afc07142dd81f60b7427d8cbe85bb0c0407d86f1072616bc2d5896709fe137c021861b05b946f65868e7d97562d4216ed1bd03d239f416e51bd9a820a8a65fc301197d400e8018a33134e18344f446f181f6479427f86f10e2a2a6c0a580fd016e47a479f82fd237a05e407251e986022eda8f2c6f10e2a03ec3538619209203f447b4f9d838e3e727a6c37f1e9943ce8798c0aa2d31b5c2228fca8de345a449380fb09fe13ec54d91bd0ace29d45c98fcb0da61bc434f82530bd946f60a58a891e9e16ac26f8423016e018c07251a794ea2e4c8cbc1d50bd945a649380fb11ee052c8b485ab0b5e00444b3917b829641ac07e837f016e0cac0bb80e4a2d3138c272889908ca150a8b3c0fd06fe0e046a082daa0d703e41818f3e806b2eac16d4033806600d416d4e2f9c5e1b32777c1d720d52d8e3818b62950712645414bbf8c261c0c89c42018b662efa07dc693023203ec10082fd07062fb45a88033229e052c25f8eef0661080607d820122cd2cbe79d8055118f0b3c0ec80e10239229621d844322f50806309869302320bf435688a50a2a2cbc0eb81d90bd6010479f8c5d006604741008f3b118e12242054b2f80aa0ee465548a585fa2cbc6d890f71956034422188a52181459e349811901f6249c38a90dd85fa41c689c8bb71dbd36c618480d79e76015416781d901ae019a493c35905fa41c416640fb941203ec512455795520aa455240fb8d26046407d86430aae36ac5178db11452476438189271fae3bd62d98e6a9b63420c5164d1b9fae3a82627cd411eb2313a42cc645147d155e595912f0aae44845234557a25e463207dc0fb1152) (q (ReplayFast.packedGroup 6 0x45c00884c308452ba608b83bb070a2ba414186f495ef045c1dd84c917a214246bd85410b622bdc54d84229927270490f89d69643270c90f89d895ef2fc43778117077613245e885091af6144c08b8bf10dde0eec574827f09922bdc05882de95ef045c5e885090776132406fc0df0dad2ba65e684c1099214246bd8db0953732c436b440b8082102a261c063076e122e2608f25099109560cf86fa82470bec16c411784aa048c2ac853b1cba423408b41958bfa180c4f6411784aa048c8358439022e28f4524862f14861c1c424411784aa048c2ac853b20d612ac28f8117032a325424587070986121468292330ded122e54d848b146223a44b48a0d13d628ec7ef898f0c06294c31d888d11223e5c31c8a930e6e37ec74986750f79122e54d8ff7214a2a6c63c86030d2a22347cb8807152618bc31a8637245e283c47689911bf61ef41798a8712dd065608b82550246156429d8b2109161c1c26184851a0a331c33481950bbe141472a448b824641ac08b84ab0a3e427c245850515ee2ba47fb4af7a43a427c5188969147627047ef8fbd0c76221c4478f970c722e745c4918495d3487484f8c790c061a54443888d111e3e5c5ce88071712415c31a8637245e0b9c8c2448b8ab23a2c09484c0822f0954091848b022e156429d8ae906aa2a047cd906e95d309540918117192a2c8462e81430292156429d806708422a041c18fae953728dc4f890fd132a180c549888d181d122e2ac853b0986122c242842289871c1c590855920ee17842828a66822f10e412a81230ab22c8429d814915020e0c23491431c820b5c8a482df061a045c28284c290a707642f6441b88363f02091c123087228aa20dc383083514e621c8719033b0e0c37b41238a7209540ce821502463f044298a9b113a2df434c82e103b217b409482d09537158c85285611f8215942a286cd03b20ccc62c8c6e90a7048c2b18a2c9077076462645398246158c0ce8545214a28b48d6889d16fa1a5434c91d30c060b9c4da419d82463f040ce838304aa106e5408e990cd2199c145c149189d067621c81230ac61c641c182550ded048e12a853b0a7a3974145819d024610e429c8129098a146c20d85eb21ed106e21c81230a72095429d8d0508ba10ec8a1841b0a664294011853d0262451c1b6808102821a14033828d053e245c34c888711222cec3e287370e6646b436583988e67417c4e3468ba0be369c59a453988721ccc091c2552182048a20dc28b04aa14ec72e853d0836067627580b5033a02047ac441fa432416c83c441b84aa14ec21c841b083e450c63e441f883e10e4399441f8836095457b441b8872095429e81310a76106c39981292286341421d8b730a361bec1b68081016a39bc20f900305fe0b6c0ee8ae9092b17f485a441f8d2a4874443888d0f8a2a4c87f8e130d16459220dc255051614f429d8a890292214c82e83291f96108429c428b810e095429d8d050106107c90c425584aa10e4011859d0b620a2c2b0848f1f821254334841a892b16742d985b11cd50a2e12a859d0b6616c42d6843900460a2c666849520820ef441d428b84aa10e4011828b0b5a16743999041077a16742d985b11cd616742d8883b891e19a4342829b00ce050403f47339eba1324260851b01a6203c90f883a892b1324260851b01a6218a145c5b30b620a2c6a68f4f1d39106e14d8684851716742d6812388721324260851b203e048c3994255887216b42ce82550a8a3f042b1828b145a125409490a312023e5c44e86950d32214480182e703aa106c87f4495a1463e5c34a85fb232e400a145c5b104aa158c2d990c91dea004212ac59d04aa10e454d9041219216cc2d88719016a40ba12ac4390b3a28ac21c85ad0b3a125488a851b19260ef473784390b5a167424a91150a36324c82085b3215210e42d6859d092a445428d8c9320820ef45f886eb0dde16cc2d881410022019c36b825504b20a2c0ee8dbb15d328cc50789ed20ce270c30185f515d22cd26ddcdbb1526223434a8a53216b18244f44dbb83ba07a4801915499273d74264913b01a61b5c6589108892b125454d8d4d1e9e432254dc4c90b5a10e42ce84c10a36034c6dd8a9b192536ee26485ad087216742608dbb0a352a6e2d985b10b5a14e663390b5201112562ce84950b5a10e45f886ef0a7235347a78a9a8a731324260851b01a645a403f85390a2542d68e19214a14f051c7b0509387162eaa840c917152d41e691986faa0d71c045f8505f9c2627727a6c0d51d953bd61c291f89dbb0a7c3424ecba1ea0d54129832e9d3b01fc6274d9798ba0b7a21cc4390dfa1c146cb8a2c9c370b8c4be4d9788721c1469a4ccf8a162e5a57fc011006106de0db817102ea1312543c36d199d1b662f386ac887310e42d886f308d22bfc21c85b117e23f5c37984690a7615642a181310a8a1bdc1b682152272440c51690570db241fa21cc4391c3646c477a86f68873386c6cb8fdb197219a4543827b1d3a1a0c34385e7091e132421c913a9d3b158488e4e1b8ab2483c2ce90b49b2f365c7594dbb81a601fa6d8c0df0659365e0418643051247a45658bf10dee16b42c290031f62039c6cb8a3713e2312c5094d97a006420c51989ed1896283a565c6191595340e38586a682e705cc0db4d019666340c83c4c9f84fe2f32648c0830a25) (ReplayFast.packedGroup 6 0x2764152883b0c0a145c4d5483b842a045c53a883b2156108473742a593860a946114ae9862a107c2618a991cad130e08b841f0d1629d424c8ae9024647f471381350716130c7c7412382464812574ca81070604d43374a7593fe04d454c838b23e1211e20f811713f628c45198db1093247f47138ae916690c5618a8a088a2f211c7c64315822e3a74512851f083e1a2c10a8517088e0c52188c6c115860abc1568e4f0621211e65781d719263daa188c6c1055e0ab438f800d0f2e20445f5822f0622211a18ac5fd13f2238449289d3144e224c24c86950d82221c446889110f21d2c5498737055e0ab453781f10e3e00343cb881117d608bc1888315108f40f40f245178ce619bc37d838b1f1e47c40088aff006e212c24c872f22c6211c6e991f300660bec28b483b8a8a29d441d894e9d3b19cc72bc68b083e2a043378da78706369a72ac253047536ee3378d01199936c69118a329b4f2c8c37d4d01870e1bea663c0111a822f32091c38b215d03de07b812280b700bc015805b1239329615687dc993f0eac8a84c9581723c6a345c8630d152256041808711291a2e0438083083e1a2c44ac389223639047c3807e8d17282420f868b083e225404392132235320e84c853c961b28942fe8a28912b107c44a866900462c32599c083010e045c4428b33054922562998499112a320a649c1d71cea45c2599d11b07122cca641c4cd022e046420f8a251452294c4468a93144a133408b8119145217f4041808722ca45540ee838911312f3616b8eb705bd2c3637f8ca516192cce720889985be0b5c17d88990201225620f838522360a0c44a4b0d8cd21bfc37c45b1866e29c220fc5b30b62107c73548899ba62c3479648538056320a2d6c2e12042245a20fc117072616b450485ad022e222408c841f10a6008c2c28bcd13f22ccc34c86951926181461f89a51536262a649cc3f05e2263454d89a696674294443888516661e8c5128d9912c2289c1e78b0116ca00bc59d849910f202a4535c9d3145a47bc15689470aa229aa590c8851642289a5e6d21110a52c864de8e5113a52ba64428ae9137d2226429841f00462c84444807e883f16b450481170b0a16b420f811913f212645e6869518df289430189e6979b22143d189e7175a289220fca2b070a045c2d68585083e1a64170889504fe2fb2590c5b110a62c8403f4b33910a1e8c7148a08911319a41c2814b179a0cac13b88891e752c8608b838502963b14680828090a7214c431c1170725214e2d68117166604641c288530b662c844314b338b5a28244298b3318de28cc30290db135531be2fe860b21b6269a599ca290b0a14cc24c8695110a1e8c26b80e7111a2a4c1c482df03ba4552590c14b179a2d9c38c8f3c90a728ac2d681170b0a214c4ff9085141e28ec4e18b35110a1e8c7288d9916422762429c5ad10a62822261c4c31669214e429811713f212648b24ae99ca22752429c1170b0a16b41c28853149e29442fe8a0b166a22143d18d9915d223aa590c0e7070a01fc64f82de90a716b450485330b0a0e144298ae984fe22565e6807e90a71a5444287a311d63662299c11713f1130e7288884887306544f486091465107e44287a3074d106e4fa89ff13c23aec4fd43a7944a27e44f391dd1411095e4fc8c171411045e08b841f04ae167438383a6851704444a04257822e0eec1458fc104ae10e420f802310a50a2e08b83bb04ae14cc29e853b083e205c20d86690cce0a2c0a69108883714cc20d907884af045c1dd8256883714cc5404257883622542998439022e107c01184c30aca3f042b085ed04ae31bc57484838cce120a574d0a7244d14e629c8542883714cc20f8117083614d244ac41f0a661a2e334911a8987130c299c68b15d2107c08b86150a66225440b45338872045c574841f0c2a16c42d980110a662c842a28fc11dea42942f681d5145635644438b3b235a28b2590c41f022e18543348b21099244ec21185ed00ca12247f681da9643107c299814b1e9e0e141958b3308452bde429806695d316cc2d8807f1cd52a6e17f803f09bd1a2e1dd8116898714d408b448b8712408a20fc41f1cc2045a20fc11707761a2c24584c3042a107c44ac8531f811a2e08b83bb0986045c21c85350ac6428c26181170a6a158424584390ac6151463e909702624014852836d0d16442c44e8b7d1f4a1a6417389c28d171a2c4e3422383aa088a29cc4651ec1095682d8254829b018c03e814c8a6b477c72b448b8986122c29a85388ddb0e148c445358ac62f3a245c4c3022e0eec24585630a71122e29e8a890286122a261c4390dda28f452184c30a6a158c8444535887228f444a8a42898710e437684c30a6a158c85145358872045c1dd85b1099244ec2118a9b2145130e21c86ed148628f408b83bb098614d444ac8952111130e57b84c28ddb045c1dd8ae90a8a3f042b186ed03b214d42f685fb0d2a221c59d8901145914d629a85611f82045c7658f4d097a44ca376cb2108722ba42b18fc10b6616c4735807f1cd60d9438c83891e7a1bd4720827d0dda40ea590cae915ef0e0c8fc4ae9822e0eec5748817219222562d6811717a214241dd8817112a2fc4377902c95d3045c1dd8af709864884590862f1925130e08b83bb09922f442848d7b0a82130c57b84390e322ba2261c5b30b62))) (q (q (ReplayFast.packedGroup 6 0x14ce15488788a2f0d2c72344e1878239a21dbcea901b61b3c1b083b7099511fe665806688cf0ee420843118b76008c2e042b7948628d45378a3c8113008c04442b18936126450342a585da0aac616423588c611bc2f1420b8776222a097c0dd0612142c7df812e833f126c51141658e1645020a1c57106c1046e1a5829718660e6208bc2e50696152441141018ada274a079c165057d008e4318022815f3d646a08888804703cc2ce8023015e04044248a428203008c23f8a3c815f008c51e80f30e0e1c0486940a7854e2e82011c0f30b3a040408d80a700463e843794023822e04040538a31023602bc079859d00461bcc51d814314a615140a6c467110d045e08080a7022e02bc0118fd8822f046c079859d0202029c05786c5214a045c3798fd718f2050c2a28aeb1202227440f8b7d0d320b8486b849909661ecc52980b9056e1c944e1414388d203cc2ce853a814f046c08080a701e61674105814c82370404079859d0339008e07980230235048e31a86370e81040609180a70202050c07987070b3a0954152819f0baa4674232920c833f03cc2ce8e151d1d048e0798707022e02bc36280a70b3a1b6c28f8101214a048c4fe88e912d228ec4eb8a0d163628c45298887111a22144488b3b173a1f1443987a30e6e2d3c4a38639040218ec2a2874114e21dcc4208791102a067c0428447056211dc11a89a918062a1c81e423593ae03cc2ce851f03da20ec11a916d0399067e33790390985048e0798707015e3f64057810101e61c1c053859d033e0c4417382f305e2270c0918a7501010c460798707022e27fc4ec908511da24c44b686c5214a1b6c28f8699110e221431a863716761e8c4a3873d10821384223831114663c541e78ca489c303cc2ce8122856347741588aec8203040407980af0d8a16741c18f6501010c465b48eed0563063c2cb419f8c5e02ba080c0f30e0e029c2ce866f1a02313a057c0a701e61674057810119d21bcc0cf82a507063e82080c0a7015e0ac41058d1b0201046e24286670d0102be05380f30e0e1c0451f8a45146e19140578101948a28fc51b86450bfa24e447a8975022e280c28f8a130d2a12641898887111a221444883d1079e1d2c54987370be6040418889dc8203291451f8a370c8a17f408b8695111a2a4c2f981dd110e2c045098a0306260f3c24c909f127223d44ba80f30b3a0e0c5408bed1eca19bc82d82df08c62f3408089c705fe143c08d89af0bba39643188a6c88ff0ac484440a781e61674053841f87121bda158cf9f01e508561d58ef8828703cc2ce853d0a72175427140a781e6029c2ce8894815f03cc2ce8a45146e17f47ea8312814f045c07987010e0e02bc0a18215014e271210ad0a5022e0854158862f13fa275c5068a31138212647dd42b181e616744ec89c316662cd210aca03142628fc4ee8a37148a271c24c9162828703cc2ce911b050e0e240418087113102be079859d22360a1c141864307121c0438380831eca3a345f682df06622f3419982e101ce04c40a190b306d608fc8518117042a3fc408b8cfb04be126434c8eed110e22344428891005e2c0454987a30e6e2d9482c8c811b3202bc1e782b112d228ec04a89a90bfa061472c8e3285632cec359862f1e2a3b0c4a1896d05523af210aca0312ea284c47a8a37148a271c4d786990bfa2234442889106262a4c3d18737015e0f441e781191b321b7481e420b8b6632a2079c86301e505360088f611ebe00440a6842283471efc26c40f381e628aa0a3c7c51c2503ce079841f028e068c23f8fa118fa483420f8fa1042a1a2c08b83d708ca117c29d8c1505622e4c34285ed0542086c10582da88ff051c20f8da68347107c07981471b4e021434581a316b62b4421091088347107c07981471b4e085485c8a99022e0f5c23284e1034614ec8d38b931e7e400c2f682fb0d2a071c4438b9d0a6508d611a89d68347045c28e8e8e828f107c34580f3054a067c07f8f61028e40b20cfc1a3033e14e457242a580221b1a100c63b211e3ce208cca4501ef17f42f940f3854a1a2c20f811701e6046454083830dee1c643338201199903ce5048517083e045c152868b08fe1a6434a82e101ee212c5128c3f0c0a021420f808115d23cfc079897c95d3045c41d81d705623e9c8b84a75932226ac535c0d1063123ce05c831890971a642c1c2e7137903de34c82e10b06211c66380f705ae334416c484787161e2e00880328b071a648e98a5302460b9c7bd82e1187e0b9c6a1897e8a67274c5f189bc88ff14cc24c884b0a2e107c10a82a5214a221c446888516422c0459d8a930f462d94512805b11e6021423f8545144e274c41d8f1512c20abc4d28a6b108e18141e783ab03e218a43c5447f822e2cec58090a50d16107c4808c17183e1b3433380b907560ccc37d8319108e0b3c04082d5056202dc15081410d0a11fc2c148f396022d9459d8499214a1a2c20f8a2713a63c544b08e6b055e0e2c53586fb079e190c47985f890970a945164847810214f429d814108422bda41dcc830631145e152868b083e2a041c186f70e32199c1008c4e862b075c2f642a5854a045c3458119083e2a046d68b231b750a96345841f062a145c1528a0f026a2a648924517947604d454c838b0987004442542a5862a211c08b841f0d16130c54c8ae9042a) (ReplayFast.packedGroup 6 0xf7c02184b310362aac46f83011452186c1518a2503ba192c2ff85f2994b0c2c27f8cc28b770e4c2bc91e90dfa1c240198545194a26f44fc890f1412262c5dd881b15e216ea657cdbf1e4d32961c988990af247a437e87092436243c5048ca5145132a6562895a994b285c7438d31145d320e3258f2698fb316c50d4385870e0e140084c798b6e004263ac70f18d3418c8ea4c6799a6222262cc1ed23cd313e24d8f11096223fc06280bd1e3d310633083790dc130ee3838f74986748744ed4c2da3662922613cf991ffd037606e856f0989308e2a48a06982b244c36f48758c8e290a03fc4a110e901f603e808100fe00425e6ca050a92288a5afca010a92287a5adc5e10bbe123428c4b599cce13aa599c58914412c6e27684e2959f1af43618a150046281a548ca4918e2292a44ac2fb1a95005644a8b310b4615bc07f801492bf1c1c2d186f885770aec2ed48c78a0a397a459c285158a230a43ac589159e0a120dcc03f1ac203e4620819b037121a636f82730dc520d62508dca901f16247a547df8b1241a22ebc4110bae38723c5c675074116f627b8d0285bb0e2c008403380660b74593835901aa316416781d90d4615dc262403386b200cc17e8575918e0b3216ec08100fe01f416e403386b20c24018c2cf01a200ca008cc671eb2350461d82dd199a00c479682f10c0a0044807869d110a2bc43c544c380720c5a0a1c2a905561c8c6ab874d0cc217ca01bc7011692050c3694011989e0042013c6bf10f1004e3808f308023004401b886905ba33340188f2d0c0a1a5444887371cd61c0401382dd199a00c47968f591a8200448a2801305be0db409240278022009c43a82dd199a00c479686050d2a221c011895f101e1b0c24d8574806f004401388750046257c2a48c4f0985009e01b8ea1189e0b746668b5b11221cdc44287a3110e008c4af80311e5a00443ef88b3004e3d646a0880f1cd62cc480484a1157e130c2a6854f05e20cec2de8bcd06da211c1cc839b01320bec147873d106a06b43a445bd8022008c4af86b50aeb2c6c6e944c380220b746668b5b110e2cec904403780620044011895f1eb2313c4078f3f006e1c04735403780623cb416e8ccd0c0a0bc434e8885098615d46e9830d006e3942092cb5f207900c654881250b7a403c0088ee305ba333434c88870046257c01884a1189e203c36188788063004401888750b7a403c7ac9009166239aa092c1ed05ba2ccc66640318b7a403c008802312be00c42a488691cd602be2a28b48806316f4807802312be126c16e8ccd16b207b400880311eb2313c40780af05ce3b8c19a866d16261a6441a80b911220bfc39b8fd302492d661b6912c96373b8c43c4839885614ba2decf591a8230ec2de47f1907210dc39e8555049a134220ec4a10b1224dc26a83a5083916f6008802711661f7c16e8ccd0b7a2df43f88ea1105e2a460f680ae905f0b9c70b47f19eb2350461d80110fe2004c2de888515e23c0426147f19cd600443f8837316351fc62de888515e2319c3c5c8cb09851d461ac8bfa806f004401b8f590942126c8048b5910e91d1e82580c71dad1a962468623081d16f616e8b5b19990b767ac87510d4a1d1c8078e6b05ba1c2c75080110b7a004c7ac8d411e5a0a5c17186b105be414c1b686d58dc234bc78342dd952240243a3900f1cd600442de80131eb235043528f2d0f16414c18188350daa30bc40782df06da0a1437087f10d620b7443446d585c6004c14b88a9115e207c39b82df06da3c1c1cc886906661b548d28545177621d23a3ce6b0022008c4af87470a1a20bc7718c67002248545489009094216f400985ff07963d4c261482f9eb21d4673e8dd28e8f39ac38280110e8e42dc417474795224024011895f094239ac38280110b7a004c7ac8d4118ce18046278ab5101e374c36182a7175e48541e58c271b96161491241478d8604e40d683710b1603ac0a3875081770a9c250813b01d202ec70087470f9d1e76614879d155617d2601c8c30b1234ca5b4c4a10d7616245f94a91a17613dc73545bd8b7a39ac2dfc70f0a0634a22dec5bd0e1e39aa2dec01110ea2a442de90090726004401b8613163a16fc8f145bd802221d45488c03106a3d646a08ab51ba6403c008887518ce0e4c4af85890b7a031c008803700622a0c1e5921516d239aa2dec39312be004443a85450a9216f25b4c50d16d12a467ac8d41156a374c601883505ca004401187031fd23b8c4af880f160e0cd44348a9112464022601c3030f152da630f8e9a96b71a641788b3385ce02ba590c5011ba12c6e7e1880e95ff1aac35686210e292bde0bd858095db2ef45d341738612317c6a5819902e52ba634782ed057d14ce2ed85e3057705d40da416196762c0435a849b1e2612c41278161086a1cf439580530ebe1fe42998ae901960aec43c4ae980120eca299cb01093612c435a83ad0a66032c05188788a672c0453d85330e352b962818e8a95a301842bf45b1867216c2543c6290a5529d6504849913f129b66d980231133226415889f491330ac46344825904a044a44ac5a30bb5222674c8f490655218e278896690973f2c19548498d721aec50d483b89e2378454e47258e16447a36ecb4d17ed1b1e0e382c48d170f141e48a628b7728a45128a171d0e31d451745b39eae28b22cec70b1e61)) (q (ReplayFast.packedGroup 6 0x5847884c91804636d2634c2ff09fa06e2620cd010ded0ff61fe8b08976f141406984c48923124422f85a109c52d8e27c8d60962f0f842584825904a12ca57bc60d162d078e70281e2914b36546c140b5804602d23b4c0c50ed11b063608626820b400c08246f18db631a22dbc2b3210109562fe8d3682370b8c08d41a183420952268d1350de1061e35e8c40828b0b9426840e5828a324206ac02301c901f606a807c828b051403e40d381a601f2068c0d100f9052e0a5807c816702cc03e409d813a01f2082c9a7131a27a40828a32810302042db85b51756220a040c0812126220a07ec2ef1d81020604083d7241902060c380fd01011a7e52289af020a27c20c3ce8b0086021c04281dd05b2139427583830782117c79f81d706320b347c28187176e2d8c34f88a4830f075c1668333063202e4011851d006e428457b83bf0bc217b438385fb1d1e1a544468a930bea061a747ca1f1402292404d8f129d1722545f4838903d629ae535807c9cfb009c3028c08846b1c0411a8ed09cd711cc6e9c1a90bb9354e52b86970c0a26aa660c5a30e31321624d8547076232120b8c56f1d5605c46604a5b807e296a679c6df1a2e4392668c035132131d682789fa95eb2934522923515ea294a485c71d1319220e441807c8e6b235439a8b648283050403e489b9216226c4ee4c3989ca13ac27a83d894ef126453b86989787126415a4aa98aa20d2c4488737110e2e745be90ef0e9225ec3c187f1036121de24c8c390d311b1e36b85ed06661b1a29bc4f5156d118e2c291d482e70b0425a8aa91bc500d601a8511145100d6231803514521c1443b40e381f20c0c0228ebf02e6038a01aca331c4a27b429b89ff072628745238c751062283c66889c3148a2e9438a8bc3146638944f6853713fe0e4c50e8a471062283c44a85491ec627641c080350b423582418c58910620a1263accd11386291c29b89ff0726287424d8e2513da28cc1b68b51174a039c07c8715141e0f2c2c484dd158a31d2668ca470a6e0e4c50e89ff148a152424d8e251d922274558830319a20db416c8d4b01ce283c2c490d899a32914523853713fe0e4c50e85491d92225c5788aa71c121b8c5078bc38b0a35823efc3cb09421f7a553ca450d6a3e440118a1c8a6f14dc2858aa7141e222c68e8bc31ac20c0c3568e251d5a317c30d8044954f2a9c5238e2513da28cc1e585370a160c0c35685fb1a3a28a49078a1d0b1233444548851181628ea668c72518ea291a553c303154e28a25f8c0db21ed14de2858536978740746b04b738a161ab2587cbed07061c1437b86f50b52169c72042bd97860af257dce17069633ca544c0230d5a1aac54480df161d2a2687d8392924f036c75c48178a0e33422e0ca250ac7354c51743639992302c2c283c11fc9037e1c985630dae0d8c82a850b0ac6037c77085c1102e01f22e0c563227635ec6588eaf08450d8e06f8bf10ac604a48208b731942142c34f86a30a0e317402183bd15f60d840b6836304b609641148f3e81bf374c38589270ac639ac278850b15123b8406f85630b812a262b18a889cd7158c49384c116e641046bd853786061b621aec35d0046418c6da8dd30e1614da734c4c115130ef47e648b793821ae44e445c18046052c5448eaf116e17047c1851286bb0d747084e5f870e0042708c8bf1c2228fa1aece5707f6086c37e80b4829f3f1436840b58706067437a846f20b619bc7d882831d1a0cc41ae80b5029d395e4248a410d7e288a727c62f1435391e309890288c7086c3928a2885773d5c04d8ba6846b08d423182ba94fb1f8c70f47699b82152c53e87689c37391c70d897e9c8f0b9417789989b5b3eb46d681b49c4f16d47b94e118d7e2882660d0130bbd1e962598b0b0f492c5e14b82e50dc222a44578bc90f661cdc08282b90731089e11381dd10c6086c1c9861b0b7a13345148a25142e3a1c8f4830112ce1bf45c0807d145e17fc441864b06da38448aa42278c362c5c10d83011982010c11382a304f638567c3807c882f105c7e44de187963a8c5d64d318da632c46984dd397e20e4a6e8c085010619c26d8cec71b623ad416e4dbf93360a9c4cc4dbb86e627426d9c9a9133a41ec4d040b7816e01f26d8cec51a0204d2560c6f5034e1bca384c9df054e27221fdcfdd13ae1b0c50d419f833e281210dc7090c260fec35486d10da605ec12c806708861104655821b20c90fee30987090d121a9c36886d30ba60bdc0bd8ac100ce0fec12d8caa85130a2416f4dad9f5a018c0ba8f6e865b1ad459d87d70d9a14b419981310659369e43c81c30be9350e4d5899b012e26a26a0c9ed13d646447804d378bf618042f681d7135934ce37e893e824304841684c198c363062698c6d11a6e1b4a058cf210162411c89e427583c20a3c13a4d2f8ae62d22680c5a71a012956237831085ab1c1467484f70b460e2c3558ed105aa29542744d298a1a1c1427b89e1140a2da44fa4d1b8e0a1a9a680c5a90021068e0d187ba9567140c5594cd39e861c3c5174cd18d5a1aac30f8714819f0444089809f019d33360cc819705bd331e286871489a30d2c268438d810a0e32652c2ab055e26f401989d28b771c545db4579872615e401989bd0b76329426689e7170232fa652c9f90a8a0e4c2bc91e90e121bf42dd8a17093632944c580c7145e) (ReplayFast.packedGroup 6 0x3c8633991e920053c7e4df8a1913f62c1c4c64c659432319450d4f0b93ca26d44f08b0713053bd650d89fd131e27044d482e9160d084610888011f46068a627c549189d084677188010d8a068c33986db09ee140c53685110e0a008c721913905fa2d440ee85fb01ce01e410881eb050e453c37c82cf0b0a0ccc26b8cd9105220b459d8a9314de3b867898a1a9003068c33981251dc61b6c27b850314da143401188011dc243f451f8a2113e2213c42a802707961efc15390c509b13b863828ee090031c147708a36834704940d18a3314763b8c28689ed12da23b449885111322008c50e850313fe1b6c27b8a6d0e0a200401387bb054e29146cec165138520064f68829109e2eb42c286f923d2190c80187bc8f77152478541a3824a144428187050046086c0d18a3f143627f44c786130d520b8458391391381068e0d187050a0614447718125004628643dd8cd5137d1eee10d82a7146e27ec08b898c8347086c0928ee306ba1b6c27b850314da143428880231b3a3bd417082fd1e3e0a9c72883350f8e200415f8f250346181c3dd89f0834748bc0d18f2113e13c964c480c713ed3c860d187bb93c2045c4c141a38f622a4c82287bb0f7e2b1c736887907962eb416a81a30b16027c4294f1f921a23244a489bb138e26dc4bf89b50a92181c16a8f0b9602009c1568637189d3bd630987050d51367610d8ee30a22140c38280231b3a0bf41808999135e36fc4d1899f022e25f2771c4f70a0614443828023140e27d44c38ee31dea283c30986a905c23be40928b07227226e277cc70523b2310277ac4f71f9e3b8e27b870514263b8680886f687fb0ff45424ed78cce397e72f86f685ab00e442782d48d5f1c3c28186ae9da312842c580eb09ad3b1e01f850f01a2433c0954ec5855207326c6c5a51b1909c62fa82710be13b061bb8f549d4f0bec753401f803e1b3275fc0d3025531e62da8c789d7b18dc66488cb1c6a302a672c54f19c929762508a5c9d771c1c65c8d010de52d860af8b609d731b2c1cd4eb783022dda13dc27b00213ab634c8af31e4d3aa62d785ab00213a8e3418cff0ce13a862a481609c5b393409249578b26255a681c0db0a163474097870f1d712f6e68086f88cbf2f6c32f8f0a967b1a5459e8942992313e452c4b6d8cbe2b8a5b5c58f06ee1b8a57fc34b1e252bb606382ba9103144468147a58b222daa092caff139a0e4c4e881250c321e942a489dd1916274a3d2c9d3024a18642868bd7024a143430c8d1b13be27543d2864b07f622044c08aff072627444e688cd129a26cc1728aed139e341c2de89dd060246ac5d3899b18e2216c44e88a10c020a5c1ba88510e6e3a4c31d86391c6a17c2576cbbb14f2320a440ce2502491e9644089d887f31c3c76d42d5a08a2b22092c9cb15fe0e4c4e889cd13aa22044ec82d50a9227744e981250e160bf401b87a485ab0b544e940e389fe038a16ac88113b2272c57f839313a227344ea82d505fa2bb41fc83331e26277401b870b0f4b277c3558b6909ee273a1fcc2d505fa22044ec89cb15fe27341c989d10936275460282cf1dde071c05c899b1e7e1e944c083f901f2277c5b489ce8f4b1e9410b4aed85fa22044ec89cb15fe22745e48b6d13be1c141fc8c1913022bb45f04b6d912e2bc444e8bc905fa0fec44089d913962bfc1c989d113aa192c64186e1139e0db427b8b51112a259c03c898115db266c0e3821685ab0fec44089d915fe27341c989d1093627544d9812513ba46ac5d3889d112e228440f8af10e6e2ee44c082d5223e266c0228705052e0b8c4ef83a1190606a462f89ce91032bfc1c989d1139a086c30989dd110215244e9870f163a35dc89c89cf130226cc5768bba95ff274c2818dd5234a440a41dd20b1075124e1dd84930bda01940ed4af780fa0c62564c3cb0942200c41484d9157e03ac18b43e186022bfa16ac51112cd04961c989d5024a1bf40578d30824b04948f4870b13a504964ef891313a2274c4cd89b3139a086c4ec88cd129a2444385911f1302275c09289cb03c71864645412585c6180414b864b093600e457b876906ea0ddc09283b1075a078c3e688ab0f62326c155915883c721cc549867907c2316a092c0c7093612d440d882115e22aac5618807193622d40a140af9592275c16a80af139e226c4ec89db1a021c041fd803713aa26cc173802313a21284466894d122219142fe8fbd1a1e221c446889105560aa43a58a930e6e18cc62d8a6f03e21bdc1e8871f0e460db43cb87ad024a079474b806f0522362c0ae81e295931c0420f82d513b6275c05789cf113627642c28ac904be008c4e884a107f62334488803713660b9c4ea86451f7a17f4687888d05520aac5498a6f03e22db2564c2d513b602bc4e7889b13b20bc443f88850f46020c043870107122b247d88e2d13992ebe30a8680815f1c0456487012052260416a89db006e26cc173802313a2273424d80c7015e2c4a44dc7011b610b565a48701006e26cc5d789cb05aa273c10d89d913ae15142b689cd0e4a26045dd881b155633ac4ea43fb99220fea440c9dd1136008c44040f38d1a0324079445b88b6099c3a44e9d97d22d8c0f48e669d37154c747c0c5162536d62a8843510ed36564a386350e7a149c76786e09a6f198469b4cbb86ee32ea6c1c6531a6f0dd437041619602)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12ac523880306ba430c6328a4d1446067c38580bb0bf6167430d8619147226c44f982970e4a265c36e89b1132e00e41778297024a27243848335018e20d48888a150f9a1f3c27b887316162e2433c84b3022611cc2a281a90bc91b7617e8ba517c213dc0e38a1517ee2a8c3de40bb944616740928c8b0b7a28544f9870b148e1aa444082e119b2265c4bc88f9127a44e48f489c913620cd441180bb226e0a5c30691110a96151c1d687cd1bc61b7266cc2fd0e111fd63fa83b298cb008c06f8a4c958b393c51044a399762b142514ba186ee06b480a4b9786062dca58cc3c119bd2c5658c88c2961f28743238a1a832703ac0c94927960e291a097c3090a1604bc4934803a242200c583814711252c1e8c68a38900744844018a4690b328dc42c8a44959f140c87d86ac954f48d451b496581720ccc6184923832a2f9c5d646d585c60a3c1ba865d0da922c60e481cb05c60c3c3628aa712da23b449888b10a9a153c6f1873d08321ea4119891f114e22bc3a587370c5a3b3c1bb894a923f2dac3a48ecf1b8922c64b688ed1262072c171830f0d8a2a9c5d3889d112e22844288af10f861cdc5b588b11d0a3a4a458c4170a5e14ac09e858d123d21ee6bd888890032004401c147145120060928a470602054a3e8c2d103b22d5416747bb819a001c6c24493877618642838411081a117c24947b18d7619442c68c3c8d431e7c2bb835f0d411e7e03e84c9077a39ba382cbcf0d4315dc0ec807d05a51a4658a82c48c4f340472f42d58c5e19cc1a586c51c2227f450d89a90c4e3c4c17182970c02227c4508b4110e61cdc51e809503521a448c690c30cf231c42c484730b0a283451384f70bc60b542ee46918d8a384433989fd0c4e26a4171834b0c022d0451e8147144d19fe7648cfb0c4f1524219ce4f14390b5627b85c9217108d67278549198908466bb84f7172e011488f86a101f222c427241a38a9e1d020a3c705223e051c2d181a31a3618643828dd51b1a3da46d6845f0a65051e0a38a0b1462068c68d861b0e0a269c6ea8a33131a18644f4802314321aac17082fd042226fc09282350f3e04140e581c905aa469481242d5866a0a9c01c84a112ca239449489fb017644dc3b49016846b0844092870503461aac17e89bf066a0a9c68d861b134e26346ea8a33173a18bc71d8a37234a27ea0a3c35d0346346c30d86190e0a1aac6ea8023028e26ac4d0899d134626a417e82111b7e18bc3dd89ae828f068c6ea8147141a283c31789870e0a19fc509859d006e46940929157137227d419a8db71c75051e1ae81a31a3618642fd8dd50046051c11a89e5130627b425086450c5e27c42ce8037234a04944da8803054e0cd434887d11c7508d611a8211024908d60a3835d0346346c30d86190bf61c146ea802305aa19fc2198627174a1c140d18dd5138e37c41168585046a1bda313c14706ba0f2c01187050346375468d85fb0c32186c16a86270867068c6ea8023143a291401b87bb054e270a16ac3cb05aa18bc5d289c285ab0a9c16a862f14390b562508f531e2a25b416a414786ba068c68d86190bf61c143558dd5004624b44b488e9143628ec4f5898f09420f2c01c82fd0422270409282a7028e1eec51f87b1158620d440388970f8e19341f58a85086638823ddc1a31a3617ec382822d0c8620d2326c64f0c9908d60d187051dfa416c88f82348cff008c44c91a51426128451045a99efa27ea292c6f31d663402116d01b15823acc00842118e0a0e0c587819d0dea33a418185a90421068e27b867f0a22261c28189f50046281c28689e3100204940d1836d0db629b43828a0d045a44e42928a130c263f62292c4f70a061b6c53681a306da2004092867f0a1a278c0118a0713ea14444c38a0d02ca08b6567891d11b225644dc9157018e0cd45d087c70f9e1f543e18b0b1c260c6c25984b50a4214941168231203119fe38291e903460e2468087050f761bcc321821b07160044223835d1002049436d84f70a0629b42868511004605948018803124621ec4c189eb136a0a9c33f49238046140c2868801024a1c141ae81a3071234043dd86f30c86086c0b290031006144470d898d137e0a9c19a892290f7386c1e587bd1b96215442b82a7055e36fc56687bf0f4e25fc4e188c9129226ec01c83eb11c6466c614480393f627844fb89b7054e20d23ddc1a307120e2c0088d010e0a20041b684f70a06143428891e91ee6049436d8a6d0046400c66c87bb146e27c44ca8a3f148a43f44d783cb0d82215c14b89c70f4e3e745fb47bb90062c0459d8b651ff221ec50e8991126225b43dd8a3a90f73df47274803a0061f8c4018829245e0cec16a887b131a269c1778d4e90f7319417e8f3f01ce13641e591a885ab400c5198a1d132224c44f68a3b05aa26aa400c3830345106e4fd89fd13c217fc20d41a389ee144438281a30dea3be437b905b042334042d3828310f63ec20d1cee30db613dc2818a6d0a1a14443828023024a068c4008211160e31944df898d05d247a44d34c6598ca3bd448689c1211623244a489b712fe3cb44da4ef5854e46a46328f2107963d4c8f48ef498cb0d744dd89e5054e3c846324b0786ba3c2c7908f1f07963ce458389bb054e319279cc9fd0c4e26da583cb07121a270484588c9129225fc796c7bb109d2c1e3608b07131d) (q (ReplayFast.packedGroup 6 0x1b342a786af02450fae59d84ab0c6e0d0435b86cd0a8a10dc0948b9d054e2b4c55682bf067e37e46fd80b902460eac68584c50f2214143578005005224141f581cc8d5f1f1435b85df854e200208acbe516761adc1a086cd086e008c10181290f8a2e74153811516be0b9c5f18ad3057e0cfc12684af1bf61d0448c86ae822b2cec35b83410d9a151443287070956236c2d184ed1662177c0cb81151d55236e011820311b62cec35b83410d9a10dc09487c5173a0a9c1738be315a60cfc1268dfb0e82128448e86ae91b7287c2508a10918324d44788a6290cb008c50b820314560b9c1a08b3b11c2249435b86cd0a9e10dc09487c5173a0a9c556824d0e82200643c86af8a4635a40de909c8407080c36286af00462c2c66990ea8d5f1abc1018b3b068220045118a2f1e26140c5024801828e420c0a386af173a1adc15382b3061e28a430987031266134450b84f11412128443c46af8406259c58581470d5e184c514820312ce2c2c0a390828d5f080c4b38b0b028e0c3c356890321062002101c6af0ce62cec76487c506e641fc0ac8437054e0d0c0948b9d06821b141018ad3057e1d14432863d118212ac25783930eb231d2460cb3b054e1f141b983431d9210dc094907f02b22e741018ad300a620fc372cb3b1d921f141b9907f02b210dc35b82a710f2148c2aa42038d5e2cec76482b305c20b8c3728203133e386c2858c5084072cec76486af0dca0b9417086730f8a0dcc83f8159086e2c24153834302521adc1a086c50c422304477820316e603542d948c19e5224144c288c112ce219439e8ded0c7a08c45e388db0f651b9617286c509561b946798827131533ce47787e1872616ca372c2e30566386c4d285111ba91abe59d8ec90f8a0dcc83f8159086e2c24153834302522e7435b83410d5e006405087450e821cf43c987af0eba1dcc3728c6105ca19fc06646e5837a0734764815906e60acc18781ed230218bc69582430fc201bc3298af1027e148437246af857e0b0c171801b037a37d2094c12912e22a143578cd992da18bc4b44a8592f2051c4b046af950a255409489710122023c5ce8b3b06821b1415386db06e63b241ce85450fc22bc466c89450c4233cc05c82bf05c20b9435789410a160f82679cca112b20a144b08ae512b933661b9806d00d601a4025808f008e01241a082e311ee30346a241298d262a144aa806d00d601a4025804700922e7459d86b706820a9c1878cd912ba1b342a28089025213241d582e707761a644a8888d100e37343018d44825302e416181c7025217b266cc96117ca12844ac8a8512aa2e7459d86b706820a9c1738ba7057e15148154a8596762a142a4895d19b225c4674c4ab072533662a4895d12c20d04153866d12822f9424c802112b133566be85ec97cb1adc49d467f895e21e21f5c2e906820a9c15f80b91c7638045f286b71bca24641f5869b0c0a24a21f5c925005e223440383eb122a0eec280867f174d0fae30783ea998f153c5a04c8d97d2017c6a54c8b95ee0e4a5fcc1d7066645c25c0c2fb01c12a860a5832e94ff18144d848b185e6265a41ad0c11a9a15023aac4ef00fa131a33fc545099519265808a7f0bd911461e9845108ae14aa2abc2ad15851386448873716fa0a44131836f0c9208bc3aa447b985e2a8410b42d581a6131a0abc6351d790176074805d08f6389427d80410c320f7c585835d22420e4c82c815711ea24e44ba89af144229145018995147e28dc14b849b018e180431984e110a20b547e890450a96151c1e0873d081e247c2398c8c89c329144d78601052e25d449c855685ab207c42884b709c23f420abce1b02ae26ac4c8918113fe287451d86d5018e126c2a4834b0cfe38bc44e82ab0f9622c40a241578c5e0b54518405d9c4a11ec02080e90c322c2c890839300ba20d482b405d944229145098a3f196622a440f8ab102ae453466f85b307560f0402e483597022fe44ff883514392fe616a8cc517f2227444b8af119163c9c4c44c8b903e413c5dd4bf9869618bc7704b81941e0b54505447b81d2186423d4a79943615244fe4467890e119a42ec85d13e911ee89c8cc717ad03a65858b810726322c0748e2509f61864890835d03c601041ef8a2912c224945138a17134a27e454a8a2509360a5c300847b0aaf21c445486791936360c48f84311d0111ee40f88510be20f04207840d23e611ec1d58fcb17f212da0b9c601115221448228d2281d32c2c5c0839322420d740f183df1132243c7128e1b14f225844708925142e26944fc898b141226f454a8f271806151c2a588a901d2207c3e58ab102e6155c5a94a79942e27e44c58a09137a3c9c53c8bba99172e0409281e31c992e0606f8b0b0066049435e861907be05945eb82fd1e7e13ec0738899121e33cc4548ab109ae2e023e8c0db0fa12c0e5818d8692cb3c4c4b28f1098cb02e46184b0b945e2ff452385bf17fa291c6ea8a0517fa291c3878b0b13e626c427b8511142a265c51c83931446319466a89c898cb291c10d8a4d0a920f2c303803912f224f45dd881b16022aac1388ac897fb19cc05d4b0b8c322ff4440c70f017520d61a588238a921f3e2c48c708f9b0ca41c0837f00211b761c98f94817702ec5028a2f234a43aa2f2c3071985047e30c83bb1672047c786419f81d603a453140bb945e) (ReplayFast.packedGroup 6 0xdb4048808d111a2d3410381dd11221cdc4ac8343067e25021a1cbe90346252219fc06900d60124036804700963514048808d021625c43028697111a2d3410381dd111e2e2404788eb02210b0e121806900d6012403680470096351408589710c0a07b44b6864b1cfe21c45be8d52840301a4035804900da011c0258d45021625c43028ab9021625c4161894900d201ac024806d008e012c6a28605040201a4035804900da011c0258d45011a042c4b886051b5e071c04782cd05a60bec05c8941171a1a72161c33f110e223c5c482c30e1a2582161c961021625c41218d891f8625744a6838f12b20d0c4a082c30172031c64489548687090c36d84f901f20d0c824438f894247821a1c48d0c2a2adc69c8680867f042c4b8806900d6012403680470096375c6a24243821625c4178806900d601240368047009635143028697021625c41788979067e25b41a1897511221cdc1218c128687042c4b8806900d601240368047009635143028695021625c417883431292224439b888f171222345a6806900d6012403680470096351408589710c0a0244046808f040e07741cf836d05ae0b7c17d828b81ce0a2a1a1c8910e6e042c4b882eb03450cfe085897105e201a4035804900da011c0258d450c0a024c47b864515cd042e542810b12ea086c4b6806900d60124036804700963514300864b1cfe21bc5788c2f129a16744b041b7808a04ba0cdc50b1ac6317c0cd81b68217042c66c41a386963cd2085c06900d601240368047009635140f68091011e068c4a4810b05c20bbc4a08e3d12a201143038d0312aa0e4c4ae833f1e26227445088050e6e0e741b6889522310cfe177894105c201a4035804900da011c0258d4503da0ccc1c7833b129a0cfc1c18979106232344ac410b834625240f6810b1e6a4244199833b06da253419fce4303d6021c13f87cc8217068c034806b009201b4023804b1a8a1f94085860712a20fe44b0433d85fa2342085c80517921dac4a4806900d60124036804700963514048808d011e36bc10381c703ba0bf455a82d101ce02e408589411c7a2fa491641a392d20d2c1718f350fc62cec3f2880517921b14034806b009201b4023804b1a8a1acc5d3833d12a2181c6d781c7034632aa19ec54507f238743f0432185ea0b0c5c5869a8587023404782f50225090e1998f3484030ccc5c28f3483470eac6e641898b22163450341598c061a52094c00505d6302208ac10f0302044a05dca2f110247a458540a5945e140c6ea80ba800b045410180a514960acc094815922e600120acc115014a28ba094c115014a080c5258b9d16761adc1a082b30d9a45cc19f40a5814a04a459d86b706821b345ce82b3122e062433540a582522cec35b83410d9a2e740f680a505ce0cfa052c373014a1f1458481bd034504a659d82030d6e0d043668437014a093400d81290f8a0a9c49a8373161241fc0de81590e561cf441e88791ae61b920d1c0a51676093435b83410d9a10dc094801b1be9062619f80058d6e0a9c09480a500362cec1a086cd086e21e412687450f5e1f145ce82bf095e37ec0c48523000a24641f5915c8313029459d824d0d6e0d043668437003604a412181a2815b12142378680814b0a9c35b8879173a0a9c1a082c316761adc366816318c2080c09487c5095e02940568637048a0d0c19081890a4604fc3bb875d019a0bb451e40ad814a12bc0b1843700321cac3af8d1e800f080c09487c5173a2cec35b83410d8a0a9c33986cd0c5e18ec21b8007095602b42a7820118c20b0c00c872b0e8a1d7c3d787bb05da428a100c0ad0f8a2cec1a0862f0d6e18ec36684370252153c00d87450f5e240c291893a815b001c2558b3b0d6e0d0436684370c7604a45ce80ad0d5e006c10082eb22dd080605686af16761adc1a086cd0c7618bc3e28200815b1b141018842800f2cec1018007022a19cc50086b71286292c2ef83410d9a2e74153833d015a19fc16140078bbe2cec08a86730d6e18ec1a0862f0d9a1f143578007140a0cf4100c0ad02b2427448181bd1b1e1eb2056c01b16761adc1a086cd086e18ec31781290f8a0a9c39587450ef21e4c3d78879039a240c05688da800f1abc00d8b3b0d6e0d0436684370c7618bc09487c5173a0a9c4a182010e8a1dcc3d487931206200415f82eb039a001c46dc1bd22d5200659d86b706821b34153867e8d5f2cec35b83410d9a10dc31d862f02521f145ce82a718c20b0c176801902c61cac3a2875f0f5e19fc3dd45df96761adc1a082030d9a10dc31d862f02521f145ce82a70a3e3c4c2a78b5f11aa246439587450e821d7c3d7824318c20b0c17687ba84872cec35b83410d9a1f142ef411582521f145ce8b3b0d6e0d041538023022a1b3421b880105ce2b4c55682bf067e093439587450ef21ebc35788ef0c5e240c050824311b604fa121c06f06e2090c58448ef943a3c4c4ff46af973a0a9c59d811510020b9c56986b706821b3419f8129086e2ab4126805310ce12ac6fd88ef12621abc31e48ef96761adc1a086cd173a2004173833f02520a9c5698437155a09343a287af0f8a18bc47789038d6e0d04153831d213a09ac12148ef8d6e2cec5ce880105ce2ab412683410d9a0cfc1538ad3086e04a42558dfb11b7148c43c4801822a1b1410190a28d5f04a459d86b70682))) (q (ReplayFast.packedGroup 6 0xbc17981030046248402d891d07160e0c1c4891118f2004454c893906762494242853309da1a648068918805f24c42fe802f14a502361798a56805f00bc4468a9318b624b2036c08f00b62474036809106da021c0468fb91211024604889150c0600bc185408d80da016c48e81ed011a07ac1758be91219023e121892501222454301805b123a01b407c84f900422d8c6c689210b0a004404786bb17aa1a5c1b68b6e8123016c48e806d01f213f40dc80210a6e0244490808d0d76242452d81b300222d8c10385850259090e1218908837301b402d891d09fa090c48482ff0371090e178808c840f17ec2fe860512622a6c484412d80d630f4321864b1262024e2468bae81230b8402d891d01f201ac29b808f0366169409685e307ee13a2047c05b123a03e4008808f112a16b2047cbab17d20242036c90500da242417a808d8c0a01ac0168029005e1a6c4468b4d100e2a4c103827b0bee0a3449886430d061a1c30a891508e60fb2036c905011a2434016802f00da1c72046cc3f111e2e241798029005623cc087406b811e24e4035890d011a24d401680290126090c4848605062a1bfc4988c29169a223443f4315811a24d412189090c0a01ac4868093005a00bc49e806d0d2d0c2e879892c848701ac4868a6b120a0c6405c808d012624d4014802b021e2e244478c3e812724d417982f1120a29ac484408f8d8a01ac486808d126a016c48e808f05e60bc448289091d163a74389408f811e246404689350616090c049430b811e023449a86c50e26024c035890d00b6247404689350c06181448a890909ea075c17c8e9d21a201e40f48e6709c9090e01189210a92126c046893500d624342fd86051212075c34c8649110d023e04686c500d6243402d891d011e090a161c4ef1c71090e04689350486223c5c4888d152601ac48682c3060b24243028e04858700a401581d706320c1405c810f1209023e49a82f305e224144848e9d112a358c377871280d7023449a808f127a0b0c2fe806b12610b0e046893505ce024a13dc02d005e17f48df4243811a37ca049c697111a2a4c702408f811a00bc016893505ce1a64036c06d11190236121808f011a243448482e3012624c402d891d0c262c744924093805a00a4017864b0c02024a04fcaa30bed024e2fb8aa31851023e0468909005a00bc047893904361bf40198931127a2444325860118e630ba047c243011a242402d891d005a00a401786b1124a1c3c498864b0c0217dc42b8a930f4e22ac61486e105de0db444a8904811b016c48e892509ee259a02dc08d127a027c046893d012624d42fe893100b601ae383892480b709ec49c80930c0a24243018915011e2484035805b12322bf40eb890d0586128473642c384f624e4046893d005a00bc414882d000a2a4c48885f90c86213202dc6b5099a016c2a4882916022cec60f83ab0bda075c5d3890c84f7024c30289090c0624542fe8931011a24f403584cd005a00bc37f86d10516246402d882d152617e432186f30d021bd43418ac108c209ea145cafd03aa15da046c08f12421284016802b005e162404684dc848702ec04fc1471249024e047892109423a92047c925011e24d4011893d099a00b40178093122a398448c808d00b5024e016802f0c06327434a409185ce2432047c023127a01ac0168029005e0e4c4928503241e15641d5808f1262192c04885f710aa2b345e88dce812317fc5e88914811f2acc1c9408d905a01b65498b7f125901ae492806b126a184c49885fb005a00ac017814717fa192c2fb88550f7e01b448c90fb124212842c484dc80db133402d406b8d26022449084a10bf62f9c7364069810a1f32025ca1d0436287a024cb331425005e0238017005229ca023c09112e2027c4ae839312c2011c7308950808f027c4ae809112e20e4c4b0920f07562b9405c85030516090c4ac806900d60124036804700963514046808f01260f2c1f4880b0ee2044c17086d8813f2584034806b009201b4023804b1a8a090c4ac809112e2027c4a2814712f20b0c286895116d2209c4b642c3812225c404f896712890a2e0488971013e25144a0830b12c214446614243812225c404f8945060225840488971013e251427b8cc2841713bc10541d38e0e3aec65c86670c4d068e0028b108123090c048808f0d32223c4488b890e6e0e7c1b681a3013e2514046808f05ae0b7c17f828a8347068c161896c8347074c4a482430d32224439b8f35066a25340d189751f862582161c06900d601240368047009635140ee82430d32223454985fd14de25a20e9c1d3013e2514121808d011e250418c80b9171d090e12182f31281090e0e982e71291074e06881d28403187418a41d3813e0c644a2410b81b60c140e98ff2813f042c4b882f1048601a4035804900da011c0258d45013e19544b4409f80d201ac024806d008e012c6a28091011a042c4b8860504860b0c10089750d2e22345a6820703ba224439b888515e2342404f894106da068c4a482fb05ad027e034806b009201b4023804b1a8a042c4b8860504860b0c10089750d2e2234549833f03e21ac461e8091011a2d3410381df111e2e2433988fd011e22e41908111013e134c38d8c0b10c218f219fc24300d201ac024806d008e012c6a2810b12e21814161820112ea1a5c4428af11a12) (q (ReplayFast.packedGroup 6 0x8de3118489082107f601f82ff219e3afa0f9c2ff19ed032e48180718d8a3e54511804b143e0bc434c88910e6e2214578807106ee32ec0128eb90195071644a805f17d1032e0258a1f05e21a64448873706ee026446e88871676251c5038b7d0d6e221457886e3004a0e6c19d890904f61ea42c2839f0dc201bc4478b89111a032c34784fd16c626241f381f903e60714315823681972374185875f05d61ff4182804b143e1a644478b89111a2a4c4438b1310f2012c50f80a30eae032c00581c3037e0f9c59481fd07a617d450c49038096287c17886990d8a3e54511888515e2240c3728d371431240e0258a1f05e21a643628f951446221457886e31206242631a8a1a9207288c0258a1f0d32221c59d88dd0a4e222e31b8a1a8e9b1a644428af11976221c59d894709320ad45be8b450e5a0dd43a646518e060c3c0d28902876f19441c541b78a1634741db81b6860f1b44510422589e23ccc445857e82430c1c0eb85e5044a048402148f39c4a13fc4b380450336038a451cfe707b9175e387805d0c32141c1dd85d68097012c3068a170e1e2b1450e486190fa228a112c1d70c360c1c112822904f23c8c602460d80961c2c50b4433844e086c08f805c83132144643404b9432242405d8861140e47a44d1869303122884025821b11e6279430683cb086636ec8798a1a90c347a448481891442086c47989e50d26012c4d180bb1ada2624401886105fa00cc59b8be1024a071c23d486193760624510821b23d2242440180bb0d26012c4d1843310c20492219c1891442167450b41898866242405d86b123d2268c46e86130d5224cc89c82e1131226ec1a58a1707f216fc58e89e513ee226450380390946062444e881f0ed61f2c5a988ff1b8238040a283ad0e81062648480bb140e22644fb89bb0d62268c46e894714361b543f8873903120cfa39cc6b10daa1fc43578739067d24260a38a16920b0cfc3f84903824a476476b86f2834b0e0c37a846f172a3fa40d28f4091fb18bc51048f395960172475c08701060c4246dd1eb0685207674881b5103a1c42468c2431bc123064c7862f19a11fe634f8994881b014c3fc43dd87761034208845f07b922e60de81ce914b0c146aa48819356283c4f682051465047e431821b03c6124c08f80408517187414548758c3a0a2c69d45b58b6a3dfa438c06515a121be1b690f290c30dcc8d18d2a90a70e0c6cb8a8c908f01f4262441f8622107c00848438aee12ec8cb411f823e124a41ec4e51ffa3692418c83113cd20d64f18607141520c63038a248713075457e42dd87120b7200ac4ed002920be0eb8ee4882f04dc20b480d867e3a02405c14b10692006401880090132024008405583ae0be466580548a733aa429c8fe490130e042894805810a40dc7c0480190ea28f23f8c6370c6a09ea3f4c9b9094226ea3f0c38f04f51f7619f827a8f77181c63f47779342268c4d389ab16d22672023c047118105ce0238de8805300a402381728ee300a40238ea0833f00a4023819e82af011c0ab475d8052011c77f47538052011c48f464d8052011c326474d808e00a45544417808e00a420b445b808e00a422d4749808e00a457d41618052011c0b04745808e00a456447438052011c6ca45b1808e16c23a0c0470052378a345c029008e1a2a39ec029008e313a0a1c0470052050a396c047005220ba20ec0470052107228bc029008e145a395c0470fe1130e014804709851ca601480471011048e02381228e4f011c429472380522a9214ac029008e0a5238fc029008e440238dc0290fb91bbe014804721dd1b9602380290ea5149e01480470a4d0c5e0238029062d1b6601480471a311ade02380291c2d1abe01480471d9d19fe02380291f6519ae0148047126d19260148d688c4f00a4795444d805211322efc047193116b601480470fd116960238e328a47011c71a44fd805235ca269c04700523792257c04700522292205c047005234821fbc0471bf50ebe0148047075d0fae0148728801b00a400643e980521c7a1eac047005220321cec0290e450e3e014871a871700a40238a60868700a4023874c867f011c0148748864300a4023872c862b00a4023874280eb00a402380748617011c3954305808e1d12029c04700a50bd6023874085d7011c538427b808e1cf2121c0471aad081e1e58a82840b181c3de40d58ab203520dcc0290e4d06ce334895e825b1a1c65182a08123143c205408f9f323aaa035c6051465016e3ff83d4805f28742a489fe805b26843058a0e805716842d28010805324a402d891d005e01ac0148da3122a181c8f489088053381442b87a700b62474017806b005a00a4015890d183224240478205038e1f2417e8b3717c1023e035802f05c241c2015c85710aa2e240478919005e01ac02d891d005200ac6b691e9120a24240638c20811f1e9c017806b00b6247401680291aca2cdc309861b05c224c4614890880db3ad463c402f811e241449a802f00da24f4011892100b62474035809105c20b9c178890d121203e4814889509160e0c4238c6918f2244454c89151ac61b0c49c86030b660cec59f4091811e241449a80910d322234549830500b6247463489150c063812048c08f120a24d402d891d00da24f40359028811f249402d891d126a01b449e802f1f6a24d4035806d127a) (ReplayFast.packedGroup 6 0x26c30d861319d2012c2a484fd0d8a12ac36e80bb097a046c66882110a220c0c1a58aff113a225c450881f15e21cdc5b5849b096629ec05c80c9209a158c0d489a105c6456a108c98713062da44c6411b8206145204dc2070c3633a402584fd0182084470d82bb0c26152424d8aff113a207c04d8bb91321026e57f88a10e6e227c439834b0c36184c2fd854909fa1b1425580c1028e1b7405d88030c76026c08d829706ea0ddc3178679074218e44f5898f08ea06bc47b409b813625f215dc2070c26415a103cce9009603041038b1d20ae030458e8d771182026e063809b15fd081e0608d7719d2012c27e86c50956051c36e80bb040e13fc2a480c123d21c3c15d84fd028e02ec31589b4840f33a40258549093613f436284ab0182051c36e80bb1c36145446489b5133226e44bf80390b12128c3b48f63040e02f42b1881b183e0eb44df8dc70c0e23422b1c58915e21f0c15a845d0a5a2dc409e42078b12081c4df4515809613f436284ab0182051c36e80bb09ff152424d8aff113a225c40f8ab115e22dac5dc85490936261c4c18e091e06230c53d83750e4d13f625580c1028e10362868dd5197e017215dc0c1028e02ec50789c3006a26445dd8bbd1d91095e00e8019096d06e63e18dc2834b10341d941618db206e209fc0a102aa04f208bc13f16e20e2a07dc0c70ee103068fb84ab01f6030408b861f186e0bf44de8303152a262c255804b1eae126c57f889d103e1f2c25b8c550289045e0b08a2f0e0612ac1c9804b1412030430f913f0d52262c17e81a5137a44d408b41618db628942b184ab07260304819898b09563d5c02580a5141239c45768c711e4e26f419988a9103e319412b40e39cf61d72060ce71095605844de80c1152a0e4c25582bb009503068418a29239a040c25586c50176030427f83e101c503060b089bd095628240528a7507260d2c73888e10956012c7ab82bb1c121dc463880c106ee0dd441484590e4e230a0b0d08314522efc25583930096420c514861309363d5c73880bb02c20bf461584ab09fa229c2ce85151349167617e81d71b5601e45e286e08a2b0bf40f68e0e89fb14545eb416189560e4c7ab804b11c2040c8f284fd02c220a227ec0a5074d132e62c91e483c7279c5b48a0882cb396431d873c821f01240f184cb09fa16748d2810f02ca26d2087c72502ca25fc4db88c9028e02ec09283731e12183433d85bd09ee089c4e085fb133226fc01c88cb21e622a41e083c50792139c073810e8cf702ec315c9b90baf2da44df459d89fa012410d8d9c89fb132c024814701760494385821b23d2054a265c59d009112f647d80ba83c7078c024445d96d621a41c54111822206c20d3c3211031044618a878681ab11dc0298818813f069c5d5404988ba293406a912b146e28b404f8a13097a27c451f90b102221c3c2df91e9221a0e4c4d780490f75044625e809f173e27c422e8a4d1eda291206ac09f08ba28b406a8a4d0092044206ac393241e03544054111946e117452681111152332451f4111945a027c50984bd13e22ac442892170b7e43f204fc09f0c26132a04fca2d09ee259c27e8a0308ba0e4c025849b097a27c45228a370bfe2a9c10889950dba29344d780390bae0acc17787690c561b8408882fd06da0f045f08e43038e077404f869e8c5726bc522829713e217fc47a88a911562f2442888730ff2396433c824d08623de417a411189ee117455384fd0dba293436f858509c5043e177876b1792043c0888c29017a06b412145d7897a08444ca89f1135e00e422e8aa709fa280c36e8a4d138e0ba406385d701ce043c3b38af10c560f045a38f688c5713f450184bd042226544e380c7135e0ba44f880390bae039c087876d152611745228a370bfe2a9c2f845d7897a13dc824452189ca379c27344fd897a20ea265cb1d145912f630c845d145a2ecc28683011fce175c353438786323cfa0d2c147034a0e1a22ec147145910f631c82ea880b1eac1c54327880a132a052c0ef014a34d44874323818203243f040a5944e0c8c4d280230176029409283730726289432a88cb1152229c4288005137a0bf45da89e7040a2822191c023017602940928373144e289401180bb1196229c0028c8b137902962c28805064602945918af8814b161407786c500461c541c983230cf62e5c1938041014a3cfa193cc5d0a8611a47b0432381de1b1401187150c2603bc36280230e2a0e4c1918b9700820c9c052c6a305fa0f740528a26864f0e4c01180bb0d5a1ac42c2814b0a7a150c66d8545087a12f474c8ecb06da26f45d39073112d0c8e1c988050b0a18841808bdf15f2117462e82d906460c9c550445d8a86336c20fc45d1db903be513841f09fa44e431586a70a0e26f405280ee851f052c87840a5804602944f389a50b0a28247268125144a20c40a583cb19b62ffc87940ef89fa44e42c2890f033a46ac092804b0c56107c68e8e1b0d6647dc3498203054e03bc504858b0b0e0a3c63082bd0f8e14842a787d5063a0dbc482428f8d4e141c4f389a51a3a262c01c8a090fc6012c48791391c3619cc758836d07320a3c0fd8745144918ae27e91390d6616141c9890f1eae06748d6889d0f9624cc268441f9e8647da1c3c6f70de60e1c333841e89fb184c8fb412b925e244c4ef40f581ea04aa1f3c3bb05a9)))) (q (q (ReplayFast.packedGroup 6 0x92e0258a1f05ce0bcc4dd8a6b131107466808718818702e406180c91312231c4fb41bda2fa0cc20bfc701016905561878563110e0014510815506da36ec5118a171fc614445034155861e0fec19a804b143e0b9c2b188910e6e0e6c1538887173a0afc0ad81551a563c3c5f187c50636384c0de817f014236420aac335061e012c50f82e7143a092c511812b1b7607ec6178d1716ea045c1cd8399004a099c18a88450ac607442ca4117866a0a9c3f287e30f961f1415f831b1c2609b40c580a102aa045a0fdc335054e0b9c45488a7115e1f2c5be87c50e6e2f8c15f86970636384c1cd8f0f073207ec0ad826102fe02845bc424b943a0c3c29a8585049515be3028a188a6b14d450e456380962cd450f45358096287c1738699110e001409a8a208a230c3c0258a1f05ce144450e81d10d3114461878dbb14460a9c0258a1f05ce144451083fb1696344c4fb44ad8096287c2fe8a1883a327444438005144207442c281350096287c17389d1054e0cd44438b9d057e224439b888515e21f14511812b1b76164c1cc839b1c26056c31380a11c05092e0258a1f05ce1a640e8c9d1110e22140028af11442345c51186ff1b62285a09ac13515320b7208ad03714a901c60258a1f131230fc4438b010956071c03881150696279403b8615189901c648484cd117e012c50f8989187e221c59d8947110a2bc44468a93100e1d2c25581c711ba26ec256833304960cec13d830513a21e4c0e888b905a603845468a23019601c450d86af0dbe114c31644ad967622fc339804b143e2374366824d04f60bac182817314321fec40a879303a2073c302800b037e06ec72c85f510f2195c2568e7307a514560258699143d14460118e4e89ff1a6444286b1056a36d43ee445594062d1450041718b0a243c7e0853480c7018c276817086fb01d41be43e58c061ef215ec54d07c904fe35d8ba714be0d2c15e8e3f058a1a3c154852d0a5631c40aa8455027d13f628483e687ab1afc3d983d4898f389c65c801118f2471a25ec2dd0ded128e17c81ea834b280424d80268003002400081a487cb1ad441b883886130c242a6854911aa0baa184c8dd13ee154417542c18cea193415cc39903060e8208ac9f7018e012c50f82ed173a2c0408a84b3058212d41d682b885831a3436482be857327dc2a98b9d0096287c17688dd10f206fc15c82ab071e1caa08acb9d11ba27dc0258a1f018e0bb4347849d093e338c1608115143a0c241d88c550e82185c4d1430996020c2208acb9d13ee031c0258a1f05da1a3c1608ae906a2338c24f849d160223743048ad70c722234447830905d60bd45498b89073a06ec50c85f50be60f9408a864c86132e740258a1f13ee031c25a84b90d962ba2132c309067e097c4488737110a2bc44438b3b099a10dc31b854911ba154c185878701362d7c420862f005e1b2c35986c50b6615143a18bcd0b2e1c1c68087a108920e6c13283a0889306a48f6810316b50c2618485490aa623743f8430991aa0c244fb440d984627d215dc34f231d084606882d083b700d408741d590fa076c550887082df132405c86c682a318541dd8501091a054420881d5008105462808f9917a1050e20a85470a5504fe76488970f861ac4371837710d20d2c22e834316e21924296813f0285030643d84c50182131a0a1ce2f055604f2060c4430afe05bc54540958d8a0acc1f08e4c806b03042818967018216fc1a5814701761ac4159821102a604940b2804b22420aec01a862f11d226a417182970c0218ec31c8143114e22ac4578b3b0fae21cc39b8f8b0cf20254783854f06ee0dd418582f511ee1de43c3858d089206c445487cb10a2396432485311f6e04f20a1cb6b19363c9c6c186df11ee28342c28151174500d60608211028e02ec2df8153024a0acc0b282bb00960d2c28186b1006a264447689ab1476386c36a836307f221440a143f9835a0ddc60643638d6222744548ec902360c262a787f082871f2c55881431c3a283c4ad89ec828726ac4768ca117a202e44f69003057e302c5b683c502850aee0a380bb0b7e44840a9812502ca012c1a585030d620acc2a2856f1f323b2442d8c71047e227444b88a106ea16142c48bc910a22bc439b811b057600d45078a3b153a0d8c6d28e3920050aee6ed834b05c61cc414b862f0742283431c8d6304f606bc4c74211818216fc6404203840629f20b2c5591016483a060c09b072627ec06081650422184c103802e8423026c4cf89f7028e02ec3588d77130a081c4ff8b1d07f227d444c885d13c2128c6e3895b0796181c01c882d0f7e22b440386e7062d081e04d8cc482cb026c4fb8827005e47a4694896682372dac64d833e8183051c04d80c1081a2782060c09b028e02ec764889d156227ec1c989f70182375467d40c1828e02ec27b895b13e9026e06081650a22026c18486ad023613f40908ede82cb12ac1c9804b02ca227478983330421059625580c109fa026c08d8121040e0e4c02581470176207c42882fd0a92126c12b90031c1e05943bb421181363bbc17e8f3f229e30c2103c4ab0726012c06081470176046c89082071e4d05965078a0b13c6261c3258164840f229c04d8b011676259208dc09b1dee030204dcce9009613f406081470176081c309809b023626d44dc85d71385046e0608147040e) (q (ReplayFast.packedGroup 6 0x22141b68673095623743808a2306ea0ddc6dd826513760c1c2a285730d9e17642ea8877182e36a411f8e9906520eac05c80c31e4a45f472b8b0f04a617b40938a5b178617ec4d183af1cb22862183c26503de1c045118dbb04961b5c199835b1f9601c450384ad085226ec0258a1f00e21a644488737111a2a4c439888704c2286432581f1060e0a5c72c8e95074211cc0d485dd0f7a2e74580803b11ba2794287898916a63edc3914307937600ec0258a1f00e21a644438b9d0956268c13689e50772121c30e86c71e4a143c7c4426d911a2a4c28a426583de1c045118dbb0076012c50f8a0704961a644438b0106da0d6436b85450ae6305c05c84be83df042c51081ef04ca15cc1ad835f0b650996085830683df042c3698a208217393c038c04b143e00ec2558a1d03de092c45f80711446074c4e88a1b0676042c50382b104da221c446888511222cec54987a30e6e18dc4a38b4f06121edc2248bcb07360dc41328a190c0a2b1a224ca1d03de22fc025803b021609b44438b3b128e12ac0388a2303a627445a787071436092c503863706121e142a288850f460ac413084491e3236640c28264821707bc50e80711446074c4e8833b0e0e092c0258a1f04c240a44c48c3f110e224459d8737169e1514085836d05ba0e6c2428ee6821728740388a230e0e098437b40cb86ee1b92038c0711346012c50f81ef0496165434b888d152616f42668a1b0db622fc01d80cb0cb630f422b8c0b143101c60258a1f03de092c2ca8697110e2cec50e88bf0076251c4488737110a2bc45ce85bd095609845b1898900e205144dd82f903ae45c403c833305b20db408545958b2a28622deca1b03de22fc01d88dd140e09b4443888516762bc45e18cbb0c6e1d0a2cac5fb03de22fc125804b0076287c46e86030c0a27944d185950c9a281c136874d0b7a01544dd464d83de012c50e803b04c2287c5b18989187e221c2de8071173a01540a289ba8b2b165444e45bd91221cdc4428af103de22fc01d8947049612ac4e88dbb0676042a0f7c1ef144115fe24684f50a6507be50e91450b79042e1cd83990d9a01641848626807709844fb810b0076288c0f789bb02aa27442bf8a1d0e0e06722bfcac513ee042c01d8b4b144514d61e08c7c83df27dc085803b144607bc50e8037158907be4fb810b0096287c34c89f7021600ec511870704c215fc4438b3b03de27dc085803b14464514510870704c223745a788d70c9907be4fb810b0076288c01b8e108217012c50f82e7021500ee424803b0a6a286432586a7111a221457886df152607bc37046a793ca012c6368a1e83df00ec50c864b03de012c50f853513ca0ddc1ba88731d2a11d410286e483df27dc4d181ef15ee26ea33ac4ed184d07be29a89e50096287c01d860905661a5c446888515262bc40f78a2114322e1c1bb804b143e360c29a89e50c1219cc4fb82610c961b7c28a8a070dca13b46b18c89088e20f228ac64b0f7907be727803b8a2a28744fb804b143e07bc4d18af7137605544e88fc3144214d44f2826111ba19d44c48d63140e09b465d888d16fa201c35b83751432180c46783cb067e00ec18b4675943a27dc0f789a315ee26ec0258a1f02aa27447e18a2111ba1a645a28887112210dc5ce87370cea222c1fb469f8c06339a33ac34b009e06bc4698ce317960aa43db878f039907be50e804b143e14d44f289f70c1e07bc4dd867b13121a74443888f16762e246cd8a210cea0d3c5ae86cc8cf7141417d87d08ceb012c50f853513ca183c34b888515e222344038887167628740f789bb13ee237433a86cd06660d347538989007219ec17a80530fee206445e8ce68cf7183c218843515c119d60258a1f0a6a279446e860f0d2e224439b888d169a10dc32683f70aaa0ddc4bd8293049a19d20f7c04b143e14d44f2860f11ba055434b89d1110e22344488b7d1f862cec5a6873714423b2435b843706ea0ddc0f783f70aaa072c4bd82930ceb20fc4838789036107be1a5804b143e183c34b88910e6e22345498887173a237415d816318360b1462182ab03de286434585f48c9b2244722896f0c9310dc1fb462b87123e6229ac535143a27dc50d8b2111f90e2630e83888a6b28644fb8501091a18541dd84110c5614d44d1803f02a22bf2315c6150776286c2468501080e0f04125804b143e1a5c4468a930be2302c3218a230e0e024a130c2611431187e069807d061909861308a230b0a09b44428a1b15e23322306c2430b3b29a446d42618b3a1c1c68082611d6516762ce8a23143a0984306870115891836511822d1589042e08589ba8baf0bec5b380e11e3516760258a1f04961a6450e85850b39173e34185cf0d0916f64dd81551f8627422cec88515e2307450d42618b3a09845118d010cd2287450d88fd006e3cc42d9c9bb02aa2742130c04b143e190c2c285b3182a22a45be82608b67012c50f86430b0a16cc7c9824b12c516ce798859d8dd616744248a228b3b1bac51186430b0a1b7c454859596fa09b2252c4a510f115fe0ce89d08adf06442b1c26f0dc914d6025856f143d14564548b7d0a2914460af83f68217012c50f82f105e6268c085898884230bc417989a304222622125c04b143e092c17889a283fb14240fe421183ae0842136c04b143e09861308d3f134509860258a1f0d32) (ReplayFast.packedGroup 6 0x26620b2c033024a043c0a380bb04063ddc08741218c96468a075c50301d5047e202823281d320d44d0405da3062dfa01ac21b1a6603a2019c11f006a0bf401980df00920d7402e8023017620140b2883b029604841b6837f20e600444de889711ce3aba090c14b0a2623ac147411f806a3f9c18182fd0066037c02e85071c7218640a5887b07ba0dfc29c40358066037c02e8023006a141c35690fb102d00d602e883b00ba00cc56780351e7e2a248a7811f0d52048425d880a824300cc02e814b006a037c01184c90ac215947e08ecb0e2a32ac73b81d4823f008c06f8049159e02941ae80bb0c26200c8ea8a27115218bc4288880806b00cc06f802300ba3f84180861b172e1ab435480430a061c5401a8fc1053e33d201ac033100a2be40a58eae806700cc1c180350602237c16c810ba2fa144a01ac03300ba00d437e814e806b00d40198383028e21c408580711c862d448be824b0661042e1c18e8d151a45f412582de80e305ec1b5403580660e0c0a3810b006601745fa8383028e2d4416c830310f6030465086a300e100ce01a804900ba00cc090811f176a141c30c88a2824300d4024821b00ba200c019810f004a02ec35d883b121e16e44de812123aa0c0446f8ccf1986186c454804310861f2c42886d70546289c7e581dd144a0ef460085f902de0ebc17285ff1305048601a80490436400c401810f004a02ec35d890f23aa22a442891f4806b00d48fb86c5006a02ec012805d0c262e5c09085c1144e279c512818309e202945048ca91991060e51280bb1316279c47086c50d762f5c1f08e1b137a26941a586d510620fe41b187cb10a23edc72c82648243184c1dd8bb50a0e3f9c1ee8d9f0912089201ac05d0a0600d46ea905700ba140c4bb40eb85fa3b7c5eb405d80ba012404d80eb040e19444ff40eb80ba012407580b509ee048409fc09b0e1e2e9401a89b68243026c67d40eb8726048402e80b50092026c4fa80bb10ba27f407589b70562435a075c393004a048402e8049113202ec04d885d016a04fc4fa89fd21ae0e4c012805d0092153c090809b133e23543878edb223e27844c2803905d203ac58a88b303061ce2075c393004a01242a781210136267c46a80eb0e7104fe04d89f5017627f44cf88d50d6a33ec3878edb223e27844c282ef056226dc36a8ec9113a225c5588af10f860ad470c84d7027e07240cf42b18e1e3b6c4f082fd22723cfc4fd8b2b0bf6039c62540b58092026c4fc405d82420e4c01286c50436043c1588433016a289405d805d03c510ce362810f043628a2158c35d016a1b1408788f30066086c0908393017610cc512920b1c1e412435186d10a8a27e480180251452126c70d88e1137a26944f3898b152a00e42598825103606b45788aab05622b0a090c1210d8a043c2bc839317ea1292090c049013627e44b391e90092026c286870f006a04844db44a5804a02ec3628033021e089c48788990d76086c8ea88a70fae22a4558881f0d8a043c51489bd144a289c4fc88e103c62824013814307be486c7148ca5055245841e78722847b0a9c09c87b30479112600c801b058902d610d86fd01690ebe1e090671fca283a1cbc12513b50e1e05d8a4a86b7106420a87e08693169415584a4804b009450b43099faa2dfa183c1e50382002c5f5426183da181418690e9180103c61a48bef1f6e03c2125c27f03d508461b98627072e2dc417582411c19067617d85e882ff01f42f591c481a3034486782fb070d05568be82de82571fd41c5412785f60e0c546917d05b1042e0de917d24163a642898cb5018723ac88d4071833a045437a404b85560e7201dc63104f5001e0038ad8804b00ec0388025137605544e8867302fe049a01dca19018600ec27a8a230216012c50f8071004a26ec1738697111a2a4c130864b1abd038e173869711221cdc4438b9d009e0d246c980c90d221a3c15482ab210e2c4c1d6815f071e0e843c68297039900ee01d804b143e279403880251376030c511810b05ce1a5c4478b89110a2bc44468a9309562374095824b05be039c07c89891e4a04340d68a190562084407142b18c961a3415482ab1b06099634585f084970db407142118216012c50f803b004a26ec1738697111e2e2406184ab01ce03e44c48f251d3e19b2095c04b143e01c401289bb1446042c1738697111a2a4c33981dd161e17cc50c40e38096287c03880251376288c08582e704961a5a012c071158a012c50f826513460bc4038887f111a2a4c01b8025164e28645e785d5042100964e8804b143e0bc4038887f11221cdc4428af1052e030c2668a23025636ec0718025073d0996061803b0956098409381d7006e0be45b1917100f20d6416c838d1871084608580c300e2098429a84e2821712b403840c384ca26ec0258a1f01860b8410840c384ca26ec0858a21006e288c061804b143e01c434c824b910a2bc4125426582162884061804b143e00ec50382b100e2237417381550d322744443888511222c0457887a30e6e3b3418382651e6215c438086d714460ccc7698b7707320a542c9818109ad0c1e21482658096287c038815513a2042c5108fcb05ce1a644428af101861b4c3808a2304973c0450d41ef831a06446cc40c38186049e0858a20818700ec0258a1f00e2281c0f7824b0d32223454988871602))) (q (q (ReplayFast.packedGroup 6 0xe2428d80c082cb008c36d8f5714da1b3444e881f096227e209fcc7909ca2a0427583f30cce0f62085c383037a0e0c0858283150204fc75d8164827f00cc011838302160a0c426827f22fa0cac1998bed05c22a042c2823901ce047436d812f0e3217242e685a3027e400444490a316aa29b434c8887110a2cec3d186cd09ae103209fd0cf027d0586851812f028f1a644438b3b0d9a08d4477413f80660b840738023004a04bc186884721461a64443888516761e8c366891b081900be0118699110e00bc53c8b45138100be59d8023240218bc0174121806635ba08ec0330706047416f81dd149228fc090848b135e28dc3028a2d03a6438a090c383023a051c4268a81027e00446808461024104761c1810b070606f411c816122fa04720b0c383037a09fc5f682e10472039c0a3884d150205d41b582c902c105d60a3884d070606f413f8bed05c208e4540817701ce05860b08165a41623aa0b0c0330b0a29242e685a316aa284c3d08a02828f04fc1c1814722fa3bec28941478066190c524838305be0b640ee8e4105c2199c5228a371db2046209fc38301c904be708802320c5049601986951491048601982d905be07ac02b82131fdd043e01986f503a21bea077c32110d903ae38385e081bf00cc7828a4881b700fc3118023091a143c68085e30bb610440ba844303fa160205dc0ab083210540b040b58a120f72052c2e72209026e4d989dd168a0e5a04ac3590e0901fe4148bac8093192c0c4404594b2377c6b0403580460092019c09505fa01fc0228033024a393403f8045006a026c0248a090066049401180250942040c4de804101de124c2688d27144d012603f809b014a47dc02440a5808a029403f809b145226943498033024a26f451280db070e02d437e8da2814b0bf404a409b808a03ac04a82fd00fe086c024809b13f2029406f88a901763f6c02280ee817700cc05d812481bf086c03f8049013627e401a8045134a0bbc3e58033024a025417e89bd226a0cec15f80b91ca6001445380a501de02ee68b80ba812b037c05d807f021e2824019812506e61af401a8045134a0bbc4708a25012a28a46bf909b052e180445488ab115e214443987370cf20e641cf815d00b210c419d81ad114a43b4014409580fe289406f80bb021e282404a8033024a086c024809b014a27e468b8817115220ac4f3410f80fe01144d280351a0e279c06f80bb0066049451280eb145235fc06d847b137a071c19e40df81be043c683883a821f01fc50480df012a01144d28035144a2ed44f3883100720f2c0778bbf1452043c0ee8ab501ce01f426c82d1105a071c5a68216821f0bbc3ce40df80fe00d408189f90136012437e86a90d56372403f804513f2026c02486fd0d5613ec08780b4812b01fc5128035008a269417788e10066049404a8a29052e180406f80bb06e635fc61788a9115622bc42888730e6e17c42f9867907320e7c0f0844b086216c40d6838a81bf01fc0228023004a128424d8a0913f22ce409f86190169025603f821b0092026c4fc80950046009438184a1166e282204ac07f0436012404d89f9144a01144d28033024a02ec40b837313ce20c40758a0907960482022c04500fe089c024809b10c627e2022c07f00660494022821b0c42012404d80a513f20c04354870315ee02ec4de8d17000a229a022c07f141228940228023004a128404a80490dfa47a204aca090066049404d80a513f23f844f38bad1052001457b89bc808b0c0403f85bb008a037c01240458066049405d86bd00fe0dcc84d88a90f960c045148a25141200d40818b6913ce18947f084d115de075c73a403580fe02545048045131600d490d89e7043633440198125144a060c2ff83cb01760dcc090d0f3144d025601a8227008900d60228095006a04840118146824301fc01a80331c5900d6022807f1316289401a86fd0f92060a01ac07f012a262c02280350726009451289a50436334405d84cb03c50256022807f131606dc04a40db8242387a04ac07f1316011401981251a3a1bf4726404580fe02540228a24812b01fc4c580490136333c4fc404580fe262c024809b13f2142c019812503920c0c06d89bd025e279c022819b012a1c0c0b28cd0825f01fc711898a81b72e5c285807f006604bc06d8bf1008a30c47d48326839301fc04d8d1d13f1060e03f898b04361bf466891d1134a180437e821b1412008c01284a1127e0c0c4f383cb100647d442a87bf237213620b2c5ff00fe28241e58023004a12840199135024a1b0c90140ef8066049403f8a09144a26944f389bd10620f2c0778a2902ca161405280490dfa1bdc912836d23ea46dc42b4165804600942508df1144d03be0118025094201fc019812504361c0c02480ef000a2e0a05ac83b004601fc05a81478dfa01fc0198d30827f3b7c59c410f85fa1bf476f913881d7086c02480eb0c2600cc09284f11c8e2ce403f82fd1c9903ae04d89f900ff043c04d8147017600cc09280eb06e604fc0ed89b7021e026c0a380bb072627ec01285e509ee14344fa807f13c104fe087809b01d604fc0ed89b6827f03ac087809b19f603ac087816509ee04fa0b2c0eb021e026c17e89f5028e00cc09280bb06e60e4c79f802501ce22ca075c5bf01d501fe1e5807e81d725ac0758033028e02ec8c0816503b6) (ReplayFast.packedGroup 6 0x6ae2a286cf151d062e509816d14ee280a036c6ff00da04d2044c37102721afc18f831d07320e6c12082310d1e0abc0d5818506b614c200bc9bf021e232401a818b0ce6270435f83cd137a1c1c28189c7004246ac04489b702a226d430186971682223444288910a9a153c4038a930f461cdc31b812305d61fdc3db881509aa25fc284847919ce098c01c8507002d098e13190428a13195c57144d58f6e1e1408184d5179606c4037850785320ae226ac10f0c0600d48229029137212841e587bd0cae13542c5838a82a313f40a88dfe8113271c8d5810f136600d42a48f13186a2274302860316fa26644da8c3f011225fa281c89b13790f360c5802f1f8626f20c5d0591c6e270c13289bf137a270401a87011e6226cc3698333021e23245a58d2f169226dc12d85450316245c179897f205226e44a7872f07563ba44da418b89361b0c52b84e11a1e221c4468891055a0abc58087d710e62a4c39b8a6f18b6140c0f2879707d210641e6852b0a5e062c46d4503852e3a5427882b908962c5c40643f589420fd227dc49b1bb23c4a27bc2a71b7113c6218867889af11bc36844d380562d8a20ac12f082900568148014809b18240264193835a064a0a1c6bf0285134628f85c28997147c2c044c78a3e15ea212c51f0849109e28f8426804b150401244bb8a7a0092256d14b0049052e0a580248283050401244a58ad200920a4c1490049125e2b38024892716bc01244918b3e0092247c59b004912262cc802488f7157c012446f8aba0092230c55b0049117e2ac802488bb16ac01244218842009222ac6c5025e1b32221c6c5025e2e9a20ec6bb083910ce224872a88371124269441595ea05b2208c30323e9103635d845c88031ae43a943f587be248a1f8c49b0ed1046e1fd918a813704bc04d40e38d76046a026c04d01c508d609782348327162c0c943e1883627fa1dec2e517410ebe2488496823304640b64393825e1cca0a1c49b02850c8e00c832280ab185402a419f8c1e2b82048c091080d000e001819e86d71aec5b5435d85f63b1a19ec90b01c9006e00d8740864f1aec601401d803a1c8a192c02b217d0c463118a9a805b00b40b0422d8e0208b2186c73503410c0e63781b686032c340db42fda3a60392174d173070d0b4681a81b6856f3f7c0c442b1949e0472132ca51021d06660cc900a813f3ee404f8264854714ec01241698a7e009206dc5430049008e4438b3b1ef90086179897f122e26f40108b63005607a4132402180421fa44dc802523a6270409782f312fe245c0f680231c6238dc32c8657005e26cc04489b50c0605641e58d3d111a22141568a930f4617d45d6858b11b5008606f802120ad008e4dc80df05e625fc8e98917004a1fa401189c9005e46ac06d884f15262cec4468f1302b20a8c4db40db85e625fc01189c907ca26d482c80898c462a6c38380da80473c9c2c488a91bee2ac44da803f0a1e337c1e086a520ad00864e0812f05e625fc8e98917004645cc7188021137226f4044877513690226044803f125612342878f450822166c232846d1dba2bac29f85dd02d233f2151c4fd1369008607c802118d226d43018695111a22145498af119ae302a144c46d1c820a24338428f89d6117c1fa83d884cb03e417f82da841b060c07281b90c020832130c6bd0dc509560978a4502da31ac51b403380660982125c0331bdd08ee019861e834b00cc0d2423580661152113c0331039011e0198046844b00cc12a421f806630b210dc03316b5085e0198a90842700cc619420d80660ada103c03321bd080e019821e811300cc04441fd8066481a0f1c0332145076e0198d4883ab00cc81d41d3806643820e8c03322ed0726019830c837b00cc38841b9806626b20dbc0331455068601988f0833700cc38b4189806628f20c1c033148505d6019871282db00cc5244165806627ba0b0c0331421051e0198518827f00cc28e411d80662802087c0331389042e019899281cb00cc51a40b3879e02cc0f840c19622274c43289bc816709c433240578d2e0014443402f8706042c16f80b31d1a09fc0f5803302160e0c16f80b31d1a09fc11d82510182395454682d905c2077408e812f05f2015c0d085ed021e428c008864308de11b4275802f0776051a060c38305be07ac02b80e50022199c54084610d0902ce1c1810b05be02cc13f83250a2502ce0608383066205b4199810b05b20b8416f81dd023a04bc059848b05f206841b5810f0022190c237846d09d604fc1c48147806635bc34c888d15263fe40a38a3307ca283a0a3c62f0c1217cc518413f8046051c09040b3806603041c183310666042c16c82e105be0474011813f02ca06847208fb101662a0418885c90b9a13140b0413f87060cc416f81a1027e059604381ea827f00cc1c182df1c823ec46608a8081830e0c198810b05be0474060813f03d600cc263811d021603040e9813106660e0c16c82df004604bc043828704f22a04213858502ea05942fd86150cfa179c1ec81831e7611142a28b3f1455060e0198023004a04bc1868c531eae1b3459f8897037228020b2c6850bda10fc0b2848f07e2139a0bac2c710c1059621f8401091d04fe0e9838305be07ac14388eb15010306019816d03a60ccc1c182d905be008c097848b05f2015c17f820d0bda0dac1d5813f02ca)) (q (ReplayFast.packedGroup 6 0x7ce0d0818900d2111c00a838702da18dc31a80e5023a08e4428881f0a8a092c10f81b708c2156c0f9835504a214e42fd87bd02c107ce0b683870342043c0fe821710b60dd41bb86e5067e356c3f840ab8312039400a8387049605b431a8637036e01a424284470a8a06840a88615023a087c11c881f015611842ad8251021e07f410b885b06da0ddc633829b06ea1b940f98bbb02150a6e35c8447010e06840dc86d510661b9419f868509321fc423680c91176101a128c54503b20d5429c85ed21ea05841d580b9093212da055c545043e047430a83870d72111c04380ab09361ecc128805505421a14236840f080e01041dc80d785f6035a128c16d070e1f4c35c810f03fa3b2415582a9042e216c44f858f06ea217c08f8047083218b2096c16d0c6a18dc1c38485088e02142a281a1025a047410f82391562214414d8161059e059430a8cff04a202ac3e7906500aa07f2128c55b04a209640a5832e859f08143de895b037217ec2e8855a853715140428485070e04b410f82cd02ca0a6c906814b08ca036a166c0850a6e03e42bf429b8342111c0b686370c6a047411c85450536229c0d98770853706840b686370c6a047411c854506d6232c1b68375067e1fc440f81a103663c4408580c9112a043a11cc89d1152146a0d9c49b0d72207c42887b30e7a12c40e18c0107c62dfa096c45f02a202c46b184ed0a6502c60b2816109423c9c2c48e0a802b06dc0348485010e00d4383889b1a02199c5ed86810126185c0968065015600541ed842508e101a60db80690b9217142e380b108be3e640a88165036608e48fd8d00847305842c284d1070e0624072824b1ba2332434088a90bf63a220d9c5850312168c015838705361a24072824b0bf6332445488510be20f040bed20b09cd02c60db80690b8e17142e485850a8a04740be84890b4600ac24d8ca3047215cc2b8829b0d0e1a2414382df05ae03e430b8615039202c40d9423999460e1c0c4816d01ca092c664821f114e0cb4141903e82fb06dc03485c70b9216142a28239006a11bc2ad817d070d08e6072811d02c201fc1c384d10496374434085fb101e18540b2407f8312047424c8585036e068444d802f1a0205b41cb86690c6e18d4049824100fe0592034c1b700d212f41c341358aae1c6a055c06500c2132a034c55d00d208540b6812f02c204742a281b7031202ac230855b026a3b247618b4f021e0ccc1cb81d9040e43d41668b811d3104d60c4812f02da02ac0be85910b261b6c44e881f026a06841038e990292004412f8239067e1f343f88f3b1ab6043a0bec16d0db63d8c1cb82071d32052400882390f9a0ccc1258216815712640d085891ec60e5c10383a9021e0ca4199834f0fe21dcc21888a9114e2ac43eb832d0a5a21e4055813d02fa238c008810b04fe0bec8c982ce886321a420043298b121f3c1948ec2875316241a58ec90f9e0ca626a8896842b04740b084990a8a06dc0c4889b0e1a11bc2b98f31070e0e5c2c49145021e0a9c35f87b3106e14b429581310c523d9c1b683731d320e5a034c55d036e01a410a80110ae61c3444d867106521a1c2e98d8c865309643694215836e226c1c3870d1e620e5c1b98573047e0474237849b03121afc2b886c50a8a19cc12f829b04960ca42e984f509f20854344816502161ba42fd86170b1a163c0dc832110ce19042188435160612c2194c89b0106039412f83870ae215cc237854516c61c34798839706e608fc08e849b0d8a19cc0d08533091a059410a86e90b1a163c19088670c8210ac21a8c7709620abc15688210d160ea40234215823a22a4453881f23c212cc08780b903670d8460340698a8a06dc034801103660e1c125821f040e482c16f828704f213942ea85d30d0d01a60db855d00d2151404180ff097a03940b68189070e092c10f820705be07745d88ec3113a21445ec8b7e80d31514032806109962d8c08582151b1a17542e98035070e3744125903f0d0e087c12c8068842b00d41c3806502da133408e81890022097c072824b043e081c11c83290666096c79d8c7110b63b0c0878377113a031c17286e5103e1f2c42882bf0d1e115c2f88215096d15760db845f217e15720d9c2dd036515760a881890aba05840b286bf097a0e1c2c486df11522ac44ad80e4897b1c1c25e455d8c86092c1c382dd0e0e1be22adc46108f6019a2acc40f08da3d122a1d099097515062378bce8a7f1cf40b240a1814212da11dc23b23810b561dd850b0a1a13bc16a453da416122c63c84ea8847052c20fc6170976036c252849708461cfc20f80668a770ccc19a8bfb021d14e60a5828110120f3490680db07ae397229ac6d10da6125c7e5426b83ba385208fc26b023d14be19f803a8a0f10a42838d8a82ff185c0bf451f85de2bdc0dc451d8296117228dc527119505fe0eb817f0bd9124e25284928a33052c05b4515829612ea04ac09506b215d2286c1c91c1d142e1dd875481870e0c86782d905be0bfc0f582870185011627980448663052c198450784563f2c19441358496087a01dc6330075045637f8135022a2132281c62d08260a8a26ac7c3150d124e24b806688bb0cbc1408e54846308bc1188046879b124c22e8010863f0a8c8988024863b353468291bb0975090635f87d70482106429542418fae21e46e182ad0db1) (ReplayFast.packedGroup 6 0xdb41c381830782039487988cb0c0219dc45488af0372214439b853b16fe482c1cc81dd20a1005616e8fe2800306dc0c4801516ae05b431b8001014602b408e80ab0e0e04ea056cb6302a213b47558d8d09c63e141ec84850bb902ae1c3824b036e00545ab8001031205b431b80a316c6042c31a812f01ca02b4058885101760c240d0814310be03ac61788af0e6e3f540554143913e22ac29386e081d70a8c20981a101d618b43d787ad04d20704182879900ea07941a782ef07f102ee0c4801501ca06dc5ab812f02da000431b80a316c6042c1c3824b015a02c442881a10176229c4578b3b0e961cdc4a387f10f52050c5bf80ab01d5050e1e083c909c613d40b240ab8156302a075ce970a0502ae19d8373015603ac0dc411f80e6115c2298c0b16fe18b474b81c106760dcc0f280eb85de07d41cc40bb83121b8436f836d08ae09ac5bf40b1915230bc28a8396815b0e1c5b1810b02da18d431b812f034202b405888a9193608e2058c49b16c6042c0d0881f10a21ecc0588d8d09c60a6c00883d70a7d02c62a481a109ea06cc0b240ad82da0e1c31a86370342097c056858f0b1a08e419f881f0fe2031478840ad82da152410f837f09360e1c66488a7065a09fc70a40a396ae05b409780e5031206842c285a3005612241c3824b199222a4453885116761f5c030811d034a126c2a48aff043e370c295837f01760cb40e18277050617cc2fd85ce80c316840a884ed1d56006e1ec913c800306dc00a80610002047400d83870e0e3ad4680407f8c2e0a74341401b82c203940a88165079616145ab816d0312092c66488a91562214410281b915ee02ac1cb895b09b6123c0a580e7040e222405b4001803600041c3401b895601840b081b7002a2d5c0b680e5006a1c1c2a4807e8003058424c81b7002a2d5c0b680610b0a062431a8637025e03940d086db0496349408f8cc91152229c5588b3b0e9647744a381650fe2048c24686150f2a0d9c00d80010b9a024c34480ad02d5006e3f781610ce606843088c0121da07c40e181e5073a09a4054832717d500060b080e5199222a455891dd02ca185424681431c560e5c0f68cc911522ac48ee8165114e2cec4a387cb0932349431a86370342024420783b90082040c00083cf01ae043c0fe82e305520c8c155801b0589000666488a71676251c3f8876111522ac48ee84991a4a137400080a906ee03b2030c189036e00545ab816d025e03940308707070e092c07581b9028602c4051811c816305840a881650796181c05840a383720e1c0b0816d0c6a18dc09780e50342047c051820502c9028e097816d070e06e40a1839702c218d431b80e503420f7c246861501460f041e8809104720eac40f84990a2a152425840a383420394097816d0c6e18d40b08387023e12645bf81df02d208e4051820282d30e1c0d0812f02da18dc31a811f16fe077c24c85911a4a028e0518000823f2a4c42888ab119e08e2051c38706ee0dd424c816d0c6e04bc0d080a30fe2371c19f40a3870e0ddc0b6812f0aa60d3c4a387cf042e227c2c8885f0546047c85640018c6a18dc46590f31152229c457881f10a22cec39b8b7f128e07d40fb81df0fe23c1c1cc877d0d96028c00084b68287058407281a106760dcc61788a9114e22bc4288b3b0e6e08140b28151023a080c4a382af055a1fc41c781f1079e2dfc0fa81f7073103ae1c3816102da06840758151023a12640a18397043e0dcc05585530eb20f3c3f882af055a0e3a0a1c16100aa07f40a140eb82c205b40b283cb015603ac1cb40ab985e22a44538851000a2dfc08781dd157901860db801516ae05b40558169072e018409d838680c3058407286db049630bc45488a710a200140878bfb037208140b2848d0c2a024c2f090651ba2034403081b482d305845ab816d01ca00bc1c3824b02d203ae0b08165079603aa0b4c387049605442468615012604742f085db0d123744287827d14ce06d4008806108d241940b4805503fa208a055c16116ae03940558397005e0e1c12581970796059424680930bc2176c6e8850f2015065e07583968287208c28a40eb82c214542c48cf11e4d02c61cb85f1152622ac7938514815705845ab818901ca19cc1878365015604740a88af71e8e05940dc810b0796181c28f8039016200d425080eb0df2190c1028c5710aa215c2c58587159a1e9c18b822f085a09d2075c2dd03321214075413b8dee149433382dc81630e1c1b990f281572d5c18783650956034410d900b0332020c0cb8ccd09460b62034c70718763ad416e8c40802b06dc055846f0ada047424d85730e1a062400a83870d7201a424284470a8a039412580b1028616242c78161059a05947e1839706e607cc199835f04b2043c34482a723c217ec3d9884f0fb217c4709831b078a04ec11841f3836e35ac0554143847e06840968fc3072d04b624d86b906e61ba445387d702860902058c1b7015615b403485a1042902ae00a8387036e01a4072824b025a172c2e2848f0b4202ac058412d802a0e1c0348087036e0624072824b025a17542ec80ab03e6117c19280b083e706dc0c48069002a03941c3824b025a17542ec80ab02ca05b431a86370d72111c04381a1023a08e440f8ab110a207cc24d87b304a2058414d873d09a6042a14dc1c3160a2dfa128c58923b9))))) (q (q (q (ReplayFast.packedGroup 6 0xdb446c80b5141e28344c386991b061004443888f062a2e743a58b890eca141c31980f104f505ae0d282ed02d60a1435d8b87141502ae2b680ab0dad074e4dc8caf1391025e56e8096837312ec012901c815715b47e580ab1a8d06d6523837313b106ce0e88373042503661cc80d9073506964c38285132d03660d680d8832f1a7444287a30f6227cc50a817d878e161c66e416b948e0a1450741699e4e2822012c0251a9a12ea0a3c57710a61bb40f5414393a62cbc6174131887e0eba04bc131141a283c04b89ce826316241428d17224e32cc4ec412d8b6a1bb41c28c7924090486179898282170bc44d840eb8322254a06cc1af052902ae0558d7b004a12ec21d901c8157131426485cd08760a8a051c653076d021e61380d9011d01be22f8972800707c4001400d80de0a2c590800d01461e7c0438583021e0b94085408780de0a2c62486d7066618741dd85ed038e1e7c05c8b21010e1a444de408780de2c840db406f801a028c57b806f015625cc6248a2f1af6453c0438001145e44840978699110a2bc48ea8585145a28a425d862f1e4e2832043c12f05c2078c043888505b22bc41b68f2e815703ac315800d15ee01bc0f183bb0d320e2405540eb85c203ac71c914f001a18741ee82db041e2bf2075caf700de003405183bb0a02078c1c480ab010e1a62055ca2f110a2bc40b886f0810f1a5413280ab067901be01a800d0146005c0378c81010e12847fa4087800203ac0068017014601bc01a802f000e021c09040079476001c4eb4121804e2c42075c00d002e028c03781e3230e005a05ac16105da261a055c2ed14a62642051c61d007e02d2043c2a7206101be01a812f02da284c51b8995148a12841768d0f054e011e01789dc801b13bc161914f09ca161443a807d077632dc2a2812f001a448436f88a716764804014c12f02da28dc52280df16f5003627782c3229e13941dd8cb707123e64517848b18f100060db8001024205b4006811d16960e1c0148e6309da3224192913d010e0f62014c0e51002062435c856d0306058459081650bfe1ef41e58a931eda22ac1b991d51e4e0e5c009c5850a2900360db8001024205b40c481830c6600a40b0849900de004c1c380e50c8a18c40d08047040e0e5c006854508de1624096400d801a1b5a023c1b7000204840b68189030618cc0148161093201bc00983870d7203943228631015611bc36b800d072e3f2c2a0810f0176059467583cb0bfe318c5f9884f1eda372c051859316020dd415482ab16a60eb402340bb8d720ee4243844508260cc4115862d10be14544558462801b1ae4072864502c212640d08c2f1152229c455885104061d2c8f0887319d60abc156810f02ca0d841dc8487044a111460081f121da104c00683eb0c5a20643cd822f08ee323c0f240ab836e0004090816d0312060c319802902c212640378013070e039432281a10b123c9c69288a9114e2ac442887d723ba059405586d701760e5c8f0812d055e0ab4087854b06c200ec1dc838f044a07c205dcfcb0772121c213844481571ae40d085450ae204b46e183970262212a009c189034200d40098b49045a02bc01b870105ba1afc2a2866f021e1bdc12f8335054e16143d983d5106e0dc46e184170a5501be00080bb070e20040c480290156060c090816d036e03942be80eb0d7212040b08499072e3cc4037854508de17242c48f271152229c55887d70a56104c58c847080df0e5c35c84990c66068436b8bcf1f96043c1dc9169082610842c48f271a4a229c15482ab0fae1d2c29585310c5a152c01d87730f5204f4037823281d70624072800101760e1c40086b9005206dc055848102c212640c18633024205b40d080eb185e22a4453885104061f5c8f082ad021e39bc1dc8225088a07c420984210b1216b2075c189000202ec1c386b90052058424c81830c6218cc090816d036e06842a2846f0b12090445391d48177111c0148161093206240008183024205b40db81a1006a004c2d380af006e1c0437b86bf021e0db415383351ae21f6411e8e13063604dc117852e815700a4000812102da060c0db816102ca111c042849909560624072864519d60f2c2ff88551526315c3df88ab0b0a02ac1c3895b014611bc08186d7028e402c61785dd072e11f47e540ab8312004c05780370d82043a051c6450bfe0f2c62b8ceb10aa1efc26c818f152622ac35c8f510152360c3934029800204840b681b7031200a42d080a32419029e2a28ed508dd028e0c183c108da0f5c072822d02ca17fc1c3886f01ca111c04380a303d63852051c18302ca17fc1c38c0b152622ac42a8b89109e2e7435c84cd0342134c085888305f2043c6c18f6d06ee0cfc1a1803b0ec603c2014c001024205b40db802901460f6400a83870306062427a920b1b1a0b7c272801103ba16140f4820d188a3072051c0ab005200040db812102da00541c388010306062400a838702ca03942ff86b9014622a46bc86de814721441358c00805300040db812102da00541c384ab0312060c318836d040e0e5c05180ab02ca039446588a90f96214401485ff1802324429d81dd021602c4053810e8163075c17c90d080530e1c07288cb115e1cdc0b281831eda0f240d081b9052e074c0e2810b05de0e7c0ae81ad005102ae0db84f502f9028e00a8207072e) (q (ReplayFast.packedGroup 6 0x17c40f8804b099e343a0d9c9f513fe1a644428af11966150202dc49b0d761a642c48c6b110e221453b87d715e22f0c65d86e31b06016a0d2c48909c5062622580d4830306c44bd415d86720e840ad815f0431051e0f78181073d035627880d4821b0934592410b886a10dc60f40ef8d32223454981f1110a2bc478e84991786360c1a1804b1a7902ae0e181e480b70c84055805a81cf2b7461740d98922004206ac0d50cf1030e1fd8cba80bf03bc331404d80be0fec0268189148227ac51d912702022b5a026c05f07f6006c0a380c3070e23e44ef8a0513e62b5c304888d110a223c4488a9317121cdc0d281b30c6618c451c8509062617cc1e083c503ba03641b6837106de0e2c175804d1392225416f82d7132e039c17080c5035e043206cc387140a23e406c810b13620a5c72c815d0e3609ea06cc8f9070e32444cb80b105e6036419a89c88367030c02f8b07028d069606181d0830711bc36b41818b1606043d040c38306017c0a380010872030c5968d408187006c06141978a963a3a061c4cd0c8e0fec0cb8ad7111a22144398af10c6618c478086df185e360c1b68191119a06946a182f11d2a11d422686e501860bac24d89b30a96225458980c5130106962c28ad7110a2bc47808191111a2a4c32384cd16c645e45b685f30dca077405881a4832f2cb456f4183800210e402f81470d2a221457881b31e01051e0c18439036a291c0c183fb0d2a04064428af11e5d017e000805f003604040a388e9148227ac4fe860915ae221c442889116022bc439b8197093632141b586bb1b06029c4e082e7009a1ec418a8343052a23dc3c38347074206c48a9866d02cb0eb402541478202017c00d814702ca272447c8a0513e601343048ad7110e223454981970936321431982f51472316c01383c50095065e244819682cb10e408086470d72051c02f801b02ca07244da82e70d2e473c443888d110a16143a5887315262bc47808d8306da06444f481970cbe17cc071849b10f2141c0e188db102611dc74a41c995ae22145788c1d0b0a065c0d2cad7110e2c0455d888515e230742c6849b1e020644323888d10e618c454986b90c66360c0618401137e09ec2f98c5b004e152c0e188db162e3a520cbc46f0a29059632389b705ce1a5c8e7888d0b0a2a4c4fd8fd518b5051e080805f0036150421c8147140a05944f941478d7e0d64323814717f62674178816f90fe0a5c3d891cf02d72234442858f10e62bc42788e951b0620320a3c14702cb04e456b414786b2006c5fd899f05e221fc4428af11e020db45e78895065615cc07084be8203017c00d8a470202051c21c8a4713fe126c4e189ed05ce1a644428af106d62234549888714761ae44768a331d06009c6058d3703860aac345414f85ae03e40e44147803627fc21c8695027304e4443410193da28ec35c84cd091211bc15184bb029215044e182e70d3222344428a9315e21b5c7e58421002210e45198f2f23aa097c5b681910dc9017e00081d10872006c0808695111a22145498af100be11bc1f090ff22420b9c891814713c6283450588d90c621ae45b680c2828f448434a888d15260f8418681470d7227ac3de8a30828f22145789121111a2a4c8918887173a1b5c7e58429028e27ac1368a30828f1e9478e8d8306860e2c31980c305d627a46c981f10095017e34a888515e2221c58081d30d76017c55d82e7029e065c0a389e3141a3214061414f95e2283c0a3d1211e4d030e60e8f010322030a080c001003610e434a8101110e281409ccb01014d04b61d6841907861e02080c6950a82221457888871602006c02f80a7979e15cc05381d91929030e6c1804d0c661f7202fc9fd13fe32cc4fa401b80021a8400d805f006a005c0618101025a00341fd8583226a274c512833514520c042db8d0f017212841618a08825b3044609857704b637fa080c0c30d42017c00d83fb002e00d42c188e1226a274c4f38a250606289c19a8697110e2234448887914ba2e743e28d5d15261cdc2548a0917c6034c284826307160fa40dd915500da28a2061c05f1f8e0404006814f003604e42bb86cf025a030c0a3412d9f8e04b209cc3bb04761322080c01b0d42160c02f8a2513ce3f1c51486090d2e22345498893144e45542088c5b03ba0f0429e838303a9017e02f801b145e1a8400d858315b6006c8cf405f82720404350801b0b06053c0b283bb0c2a13f46ff8699110e2e740b7857705161b3c12981c910c20cbc02f917d05b5012e154804a82cb1a8400d858306061a5c446888515262bc41818a25145e289c2e084111992302c0a9c3c11af10406350801b145e066c0b2814f001a05ac0a981010da105ae1fd8583138626fc4d98373170d0596350801b0b0628bc0cd814f028628a446289e682731a8400d89bc81a71b0c09c87c0816b0dbc6b340ab80120e94335401b8ada2d2400d4049938226d44dc89bf094216247f5401b9b36012464480d3009232242b684ed098236347c28b21026217742d0801a80932c8435080b5070e02ac1cb8161030605940b588a9009203920b5c801185d02ae0b08183070e05942b680e5034a2da405540b5816a1a840e8816b07f606cc79740b58ada02d40d2c5051cd102d635080ab016a05ae454885116fa2cd487f40b583a6074435d912123aa05ac793858d0b1e) (ReplayFast.packedGroup 6 0x24c287803f01ea1562096c293049a2fda085c49b00720fc4096819f096222d4217810a825b0ec41d6810b826a09ea052c50909360f2c09691dd0bea162c121403b80261c3426b8fc3030a00f401d80a502161a646ac82e705fa057430189b4821717ec442889115e21cdc08d858502160dcc61786431c6248a4341410b93aa180c4e5848d012613d45b18dd10a65029601d849b0d2a221c446888515262bc40528c2f23c238c2052c9d713aa26cc05f88cb18020b9c1b681dd02160b7c07c8032807705ac4548b7d0d2a1a646ac85fb014a0b9c01d8048830b004c7e1870d003627344fd8b2b06e62b7c45488af16fa1cdc0c1899f228a26dc17391750d2e0a343018b9113c1060e1788dd682df0c44269416b8236162450689cf2252282a0a4c49b0a9646d2026c8cb141500f68a2801280771234049803f0a1e1562018c149092212ea009c001009a004c01d803109ea006c01e90f9122e48dc0b58a41147226c44ef89270e1227247de91630bfa0a5c19a8a97110e223424e849f01922e7443984f1083505ae48b83fb224245fc0b585fd1aa630f40b7888c807b00ec0098031009a13d41ef801b007a07140998041030623e45028a41147226c449385fd1aa60a5c446831310e60f043198e95034a11cc225849b0812327c06a4183a24205ac2fe83fb1aa62e1c61e888d224e05be2c28a93160a316a0b5c3fb22f2269c79782f115e621fa01eca4713b226ac5199121185e0bc45798d52807700c4009804d003603f40ae83fb007a00ec5028a3913be1c244e483351a1e19b424d8997029f12245b1403b82ba0f7c01d814e82bb029407c8b630a6e027a01dc03d0bfa44841fd84cd170e295c61e8191111a22142c28a9315e22d8c07b865f0076158a0a7c3fb22f20bf4053403d948e27fc0da803d1385051e4fd89bf0cda263209cc03f1c9100f689083fb0dc2229c4ec81fb09364782018c03d027200c448b4139807a004c02684f5005a0f7c00d8139028e23e45028a47148228e44d889271392126c52b85fd052e22344398a930c663a5462d844b07820354648854b1752265a0a3c3df22421aec0a3815d14ae17f45c3888d06da2a4c2f981dd029e0b7a0a3d121147626ac51986051aa622344428a9315e2302c64b83c106da32440194139807a004c02684f5005a0f7c00d8147140a291c51c813914ad051e159830f0036448435d814702ba17f461e85852171057635d8a31134e182c0b741478d7644842668a3b13fe26ac519849b0c0a354c61e8887111a16142c6858f004e2a4c14d9045181601d419087570ffe00241e9403d8026013427a802d07be006c3a8810d0077029401d8a05148e290451c89271392265c24d86bf0bfa454c5d48d0f0626151c15482ab0746007201dc1ed099a448401e86bb0076295c2fe8b87111a1ec41bb837515260c843ff85f311b6002c1e985f080771aec4fd8a3111ca26fc4c6849b0e3a031c4428b1315e2152c6c18401007500f651d8a3313862b7401e410d9f720dfc269403d93fe126c35d81ed099a332469b840106d6326c2c283150e762d8c3b2803d13221a640638887111e009c5c482ab1ae9042e35d8697187a221c44688850b1a163c0138a9315e20aa46008d3711b500b624490b88027013401680130002042c17482e722420994596906c821703f4080c0d1026503f630e8c9280270004016803105fa0b9c4e189b9116e099434a888515e20ba46358589002500c617083590ea200c4099402d805a0002079c297012e05740a380ef9d2a13c406a805908ee0dbc0d340978c9e1a6444287a3157e17f44488737111a2d344438b01052e05740a3833f0f06025c19b83a1049a06c410480fd020e17bc7754097821609ea016c02d012e277c00d8a05142a1a6444287a3111a2a4c5368a4711f201341ef8a4107f6249c51c85fd14de343c56381f10c660ab415780bb07d20a4414b8f16812f006c016804d140a29b450a80ef0d3222143d1888d1526221c52388f907be29044938a390bfa009c0f88a6f157e18cc04b80ba81df1a6444287a3111a2a4c4438b9d1602291c47c83df1482249c51c85fd03e229bc563863301760a4414b80971362343c3a889c901e618c40c18295066607bc0778eb70f4103be34c88910e6e1ca40c2839b0666060a05dc69911221cdc44287a3111a21cc4438b0109e219e406a84771d9a204c0f7826f067d025e0e188f905220a5c4d880ab0ea21e5c4e482ab07d1016e2fe80ee805b00b404b802d07f602ec02d8a0d139e191c073405b805a0fec00d805b0176126434c8887111a22143a58a9315e22f0c0618d8307161eac3ed91211e5e30bc89391790bfa343c0f880f70c662fac0e18232817706d4053c1010d31016e7038add15bd00b6187804d07be06cc05d80a700b62834323802d15ba07b4323849b07be0c3c02d86bb06d6360c36f858d06861e6434c8a0b110e22342fe8027152602ac2f9402d8d7600b44d08699187a1ec414b816a814f06cc3628699110e22145808b9d15e2004c34686b911d2283405388b71b26042c0c188a506660432009c46f0026475205dca3b141e1ae434c888515e202ec2c491d4817728ec35c804d08de4484797836d030602ec7e541b3803627f44fa81b3136e27f435c8e0713fe23544fd82b114ae2e1c61e888d06ee0dd42c88a930686))) (q (ReplayFast.packedGroup 6 0x3c87e41e3801e078a112c01b1879087e00790ea8437003c8954219801e428210bc01b1de1085600d8d12841f006c4a3420d80360ad2103c01b119d081600d8dc68407006c6c541fd803612ba0fbc01b16e907d600d87b283e7006c56141eb803621e20eac01b163d074e00d8b8683a3003c47a41c980361b7a0dec01b0dc106de00781bc8367003c51f41ab80361b8a0bac00f02e905b6007816c834f003c4e3419f801e26520cdc00f140506560078a44831b003c51b4185801e28b20bdc00f149905ae00789f082ab003c5094141803618b209fc00f06c904be0078368824f003c4d74117801e2772027c01b1676110c21b80050fae2e74442889116fa2bc43d187370e5a233c65d8d3707160cfc3ed87eb0fda1e0c31e804f12f609342aa81b1054a107201dc00f2256232c01d40b3803621e456380b30095045600d8697110a2bc4071827b069e331a023c00f147e221472880468077003c00d89dd225600ea07ec01b0b12221c4428b3b15e2339431d87a5087a1032028c00f003623d44ee912b054e0cd40fd8c2f1a2e2dd408b917501920e6c133845b0f6a0a6402780511e1e37f4108405f80361e8c57884a10b123c9c15a895710d2017a066c04f03960a4c68a82c507420aac0d8875b0199034e3d18af10942034c075828481af0dac20086af06ea3422069caf101a61abc79340d380361e8c57884a1050a3c9c4ab8f0304e6017a064c01b1d81031600d83530aa6032471740bb8a8a15242448dbd00d902be6058c01119609bc2d240a58036164c830818d1979025600d83531682058c54b409380360bb434a8887173a2c0459e88ff1752454c69e83ad05520aac025838f05ea0d44219406d891213d424685dd14ce12ea026c01b0d3222143d18af112ae13fa00dc00f025d00564db84991371004e24d8cec801f000400a8013182630440bd800f006a006c44d806d098e0454658403d8c06278200ac00f0026005c1738035003600544fc8a25060228a434c8887111a2c043a58a930292289c0098035003627e424d8e8711c2003c00b82e71a1e458c322863314de44d415582a90706141c1ad827b230618b200ac015002600d424d800f002e1c0479880af054e0fec1738d10802b004c00780170e023cc405782a70da60ccc01a83fb05ce1b6c00d88d513f627fc15889fd0d32343c2708887111a29b425484a7173a1f14549801501a629bc223860c806f169c68082dd2001003e000800f0036004c049808100da00f401b8035110e2234442888f160221cc4038a93009a2aec1fd8a27144a274c16889a514520bc414b864518b629bc319867903ba112c5f4898b021603542a58339026e03140d7874e81030be40eb808117d24342049c093001f004c34c869505c2061407e84390dfe003c4174093809a221c58080f5110a1e8c4468a93111e006c00986db14da00f401b8035144e282451289d3157e009c1578093134a181405289e7012a1bfc6098c110c2a1dbc832844106c1025651289a50c0a0bc45138a290c8a0a5c53786330175024e01e8013006e274c443801b0db629b401a8a27144a009c1568a09110a1e8c4468a9303da03f4181841113ce0e9c32c83cb0b16236c2fa404d802600dc049403d8026006c1ac8383024e3a3454680950bae395413f81548027004c0db8013145e004c01e8699187e160c178898b14d6269201ec013234201340b5803d0026289c2e08a2501ae22a45be86990306160c3a889a481af004c470849b0d76232c1b58169193634dc1b683430716035c2c189bd0d32221c580874b004e0524283804b05d61064122862c81af004c24d830f05661d445e78895134a15144c58133030639f43028b13017a22343bd8a931cb1024e00d89f8807b004c513803d009b004c517403d802600f402685830d32221457880d70236161484a8093083e185c06b920b241a0a3c0a084ad05121a1414f8ca700ce125c36b40d7a416052c06b8515079a0dfc81340d78a6a1b3c29c404d8126004c00d80d12416013406b8585079a046c4548b7d0d320b8409981e905b5035e90580d109d6139409f861501fa0fcc70785ed058e076424986d6809b0d6429c403d82d6024c009803d0b061a644428af123321a644428af102861a644438b0101ea2214578888d15261ae42c289bd144a108c4658d370322282435c8d13134a0aa43028349181500f60b5804d0d72024c009919911522df461f8699007a12640688986807b0b8440f803d0f6606ac06b81858bd204ca06bc319105e0c7418f404d82d6006c3a88bcf0a8a129424b80d700ce025409981d90d323c6c2eb8887110a02e41b68b0115e2305c026416b8036004c4fc415d84c60cfa0a1ca271992289207acb6511b1024e0008013012603d40a184390bfa182c34c89a701fa160a0a1c0930d2903d60098a330d2a1a640c181950b0603f44d54093802628bc890888515e230bc4468a93110e1d2c5ce819b0036238451389f914523994512830122aa050c3198c97183a360c62d8b2706da0ddc22b85df0b0626f41a187ab0a0e3a5c291862d1b260e94025403d8da61b4424b83608027004c000403b854e0cd46a88be28027006c01d8a0500261c3426b849b1f86277c1fd8a41007a0ba438489c9066a28e40138e7d158613dc44389b10f8e02e434d861719c2180c17f89f3091a) (q (ReplayFast.packedGroup 6 0x3d411e8443051e032421b81110caa18dc664815702461fc411c8305061618143cc87a90f721e1c08f81b117950446506817303ee09d44bd81030221032e33988d513ea27f434c805d8696221c446888511222cec5ce8a9315e21cdc2218637040e0a3c13e843700ea0fdc3dc816302be0afc5e582a9055618140574051806201c4244805111ca063451889fb069601744f48699110e096c580855302462d8c4c6814702ca01da02ec699031a221c59d80bb088501462668051045e06cc02e816b0c061a641128313110a0f24578828f0196232a02ec13500e101460388051061e00c433981a50d321224443888d110a223c5be8b3b173a1d2c5498af117122d8c11e90cb04b60a3c39685450aa20a8c20981f70caa18dc66487f10282148c02e41f7931e05cc1268144834b1334595834b026a27843018697044a2234442889115262bc439b8b6d051e0324372413589ea00b2049c60301250146028817b070e2724062c1a313bd01460188051021e039408e8397017f05b400288a70fc60d0415381a1018a1c7c1b98c2f01920e6c0fb86610221014602880310ce601b40d3819b022e086c34c833503f6221c68b8c2f173a1f140fe406d80da23244db89bf136626e400a83730d320904442889115e21cdc0c38059009901b60d191ab20fa275446689cf139a36d434c809b040a221c442889116fa154c377824d04922e74578873712f6051415c828f0221014601880710ce601b402880bf119226dc4df89b3136a0dcc3018699048230d444288910aa203ae578873700b2232c0b940bf80e200c403680510346275446689cb139a02fc4eb809b0d32180c2a88b7d0c6e0c4c1e486ee80db12240d3819b022e0a9c19a866d16c6067a028c07109ea123424491ab00a226fc4d983731a5a27043e98c0d0a8a374a028d1ab00e21224266803100da04d434b80e9000a03ac3f188a71462269c8bc829100a104d6443888d110a2cec5ce820b000a2a4c578823d15aa27544cd89d7051e18140ab406d80e213d4244816f00da0694272846108f62d0c7ad80da81d718145b1871d12f903a64ea818313350146064829c806300040388151095600c451c817b11f227244f9834b0c0609a434b8887111a2214448800515261e8c39b8437026a285452082630a1218dc1fb809504821a3c075837c806301c40a88051026a1a644468a9300fe00c44df89b9136a34b41f2407f831a05ac0aa822f07c900c60a88031026a1a644478b89110e2cec22f84ab0ce62edc865823701d201fc0dcc6050c062672074c0e9037108de4f48a31131a269c31b8443086e0fdc0b18b6080ff2214578888d1526221c6d9807f03c2077c108865518163c741664211809e221a0dcc699111e2e2486588910e6e2214578888d1526221c5ce8a0b13c628344d089871cf20d2c14780c918163edc72c868a80ff223454988871802013a018c699110a2bc422f80310a2a1614247814b039200440dc864300fd014603881510ce608ec34c8887110a224459d87c515e21cdc02888c9034e26cc4dc91ab235e09f41b98b77086e09040fcc211073101464488737110a2bc44468807110e2e7411b818d02d6055408b821b00a20ad40c3827d22ea180c1038be303f20c5a11dc13500e1015e4f989df0c06015a11bc887111a001454989d51396273c05f83e48287152412d4071800228bc0a1807113f228944de818511c226941a581830c0a09a444688850aa62a4c578828f02ae289a10ec54909362ea43b84143800228bc0f68071144a26f44fc818511c20d2c34c825b110e2234442889116fa15442a98b3b0e962a4c57887370e5a0a3c06485c1144e050c31b87f104da148c3ca845316fe445c0a0420b833600144e641ab960215245dd877080e300045178071095619cc0d58699110e22344428a9315e228944de818511c228244d2828f04fa013c30286551816396416641ab80e239344e98a25137a061447089a5030622145be8af1051e05c41b18a2682e3482c11d851880e326f45178185043a082c34c888515e2221c0c2800513a613f41dd8175071205c40e481ab0c860db403f82c318f601c4624420b937a061451781750416087634c88910e6e2214578888d1526221c5ce81ed144a17040a18303144e279c64b85f3032214241a582630b39082e30b83bb09de34ec105838915fa019c11b821d05ed04d6276845f091206945b182a300da3972085c58f04c1006e00d810a814f006c0534029803604d2007c00f0051047e00d811e80b7006c02d42db8036339216bc01b09f50b4600784ca8317003c0c542cf801e3fd206fc00f01bd095600782548043003c010402f801e00ba04dc00f013501c60078070859b006c1a442c780360c1a108c01b042107ee00d81fa846b003c11a42c3801e21ea113c00f044d0ad60078b9e854b006c22842a1803633ba00fc01b003d0a7600d875c8537006c32f42998036255a148c01b0da90a3e00d8d368517003c5534283801e216213fc01b167d09f600d8cba84ef006c6c1427580362f0a139c00f082909b600d874284d7006c6d3426980362d02133c00f2219097e0078fd08233003c08c425b80362d12129c00f2205094600783928497006c7974245803630aa120c01b12dd08fe00d8bea847b006c4a1423180364752117c00f216104960078124845b) (ReplayFast.packedGroup 6 0x221c4428b3b15e20a3c01989b71e2632141a6811480671a5c4468a93137e01c471889c1044a302c015c58507822c6a00ec011006201c400e802b031a27a44d3834b0c1e09a42a2854900c227ea015c01d002200c403881b9007641d40e8816b024e221c446888511222c045a68a9315e21cdc147836b01c61e0c015819b190a052413d83470526072c1d08907036100ae015822f036606f41b68032807706e4339803b0d2e221c4468885111e2cec5ce880715e22e2416d8c9b017e432c10e899f0126278411a834b051e0dac261854d1f6e0e2c1e2867e817f06e434b88871676110c043c54500c100ee081802b0286024a015c4f9010e314c6b180f900c20a2401585c70b923dc200ec011006201c401d801d015900ee00884cd002a00c4038803b03a205ac3018697110e22144478b9d15e22e2464d828f06d6038c1a18763021a067c00e80f10336126c642874704f60eb41a3804b0cd900ee339810d003a1a64443888d110a223c4488b9d100e2bc45c487371936432c01d898513c208d41de834b051e180c2a6833f022a1fcc409897b049a11e4162810919cd0076276920b0a41004600a830f006201c40a880111192069c4df89b70a92126c00e89990c0a060c1348887110a0d341a78b010fae2bc41478c9b06d604541c5843508562dc410b84b6803b00c40388151002226dc24d89bf034e23244e0801d12fe3a6c61f888515e20a3c07187f0803b05bc038401180e205440188011015a007428640ad831a026e0a189fa803b07b40a883df0136066c0cf81b3187e126c0638887111a221462381f316022a4c578854705520aac25a828f19360dac00e88db07462dfa04dc1ed09ea026c2a4849b188e263c1a58aff0caa227444b885b0f962144578837506ee02b204dc15101361a62056cc9b19920d0c2c2879909c60f048898b7e81372354443888516762bc416d828f01c61fc44fe401180e213d430a801501f214dc008837f05be358414382790b9d024e46a899f069618140c18269110e2214448854d173a2bc439b828f06d6033408a408f898600e40f08e5b0bed01b647289fb0356282a02bc0d30fe100ee58080fb1e21007e30b8ea2802b00c4038801502da0684087838701ca0e5c153800506821f8c453813f017e0dcc68b836b185e047414285170e9240541cc824702c202e40e3815b051a116c13d808f04ba153411583fc802b00c400f801502f6069c0c6816b0c06045c34b8887110a2e743e28af1030e326c01d836b0809005600a854517a646ba01fc9d50c06272a00fc031003e00fc062817a807f00c40388151003e004c1ef80150a8a00fc4e489bf136626e44db85891b6a3eac43b8a7706f20dec024c205079e04aa01fc093003e01c40a8806c803f01c40a88031003e05ec4e489df0e1228141a082d6803f01c427a81510c2a0054018801f034e063408b819b054e126c10d833501da0e6c33681a9033e01243028127007e119c16881790271012624d869723c2221a00fc071002a1514018801f137e46ac8d78269113a18145be8999187e05bc4bf401f8346054404d40158062005400f80570092272202bc057015a03ae0c6815502d6032e30181ff12b502b60d189d5139e272c4ad8c2502b1007e00a80310ce6007c46489c9034e26fc4d989b50c060dcc34b8c35110a2244120854d01d5007e00a8057002a00c400f818d022e086c0b582a70c061a5c44388850f8a2bc41288d170a5207aa00fc0150062007c038806180c202b202bca3900ae05ea00fc1a313aa23344e689cb1736180c10e8886802b01c43398151003e032c4e480151365032e00f807102a200c4049806d018b055410d8faa812703140bd401f80e20544246803109ea032c4e481a7136626dc8d5854906e63d8c049801e819701c427a81510062032c08881db02f504460a8809b0346044204dc117139a152404d40cb80e2054401880cb147205ec4ef8a050a9230d4302816f1361032e03884f502a200c406582a7022246ac00288a705ae2cac56f4111854e0544246818d0436066c19a849b01da0e6c0d485dd0b0a34940d940ed83ea1f92065c151022e27544e691ab0a9209a4302816f1335024e2c28dd2802b0dcc4dc81a7119226dc6da8699110e2214448824116022cec39b801500b205ca00ac7a315e2069c31b89b9119226dc00a8db504ea0a8414c84ff08161974684405184ea1bba018c0010062014451c8a0502f623e44e48093142a29b434c825b110e22344428553173a2a4c3d18a410c6e048c3f88f150ec61e4442082a90556012c1e78a771dda063c0768597028a2b1c30281cc812701c4588848902f627241a588f916762e742218b630176265c4f980c715d2024a028c03100a223244db81a7137e032c4dc80150d32221c4428b0116762bc43d182a105320a3c6ee84fe819701444df8031136e01c469689c10d32122426681a71192221c446888516761d2c5498af1041e0a3c0de81c906da0ddc5b186e50066114c22b814116fe048c0e091ea80a300c402880cb11ca063451889fb141636d434c8887110a2df431b8b3b04ea149c39640cb819607440cd815504ce06cc34c8205111a221410a8a9315e20aa4155828f04fa02bc2d280750c0a2dfc3cd80aa819719cc06586990696221c446888511222df45808b3b173a1d2c5498af10e6e)))) (q (q (ReplayFast.packedGroup 6 0x2bdc4d8803907de0fb4047844f1e6d018e002805d08be3d1c037800f095619cc57b8699111e2e2486588910e6e221c59d804500c627548bc89a7220e005c04c864880c71a644478b8921962214578888d100e018c1b9801c80c7266c4c089cb139e030c14780390796017e103831680bb28bc5128699110a2bc4887405b8772014e1008004809703d446a404780d626aa022c1b913d2183c4d3403381a20012018c50b000900760e98697186a2214448801715e21cdc4658059086e05ca00bc373048100462a9834508a9003e276845f098a12246c68542800f0acc002c083001e005c01a8011000a001c0c6819503363ef424d800f008e005a003c005001e005c01a8007013600440078035002e007436d8a6d06960b9c2fe8fbd0c7209a4443888d112215242a78a930e6e27d446a863b05ea0084022401d828627fa003c00f002e001401a80ad000e003c00b834b000a0b9c01a8011146627fc57f8549003a2274134899116fa10e46a98c690b462d8a002c00f002e00440188005031a06540198fbc808b07c402581ea8063003c00b8011000a06340ca85fd1f7a223454981850b46013a002c00f002e0b9c0178011006201144ea8005110e1a5c02b800d092901160188007801e005c173802f002218bc0034031801e005c173802f002227640188005001a221c022400f801e0002022c4390d2d003e008800f043d00863c582c102be0baa007c0930022011401081d101be069c0c681950516066c007805300b60552029c0df002206540e981a71f7a2234549858506da17f42668053033e03e427c82df0e4213a2029c1a7002206547de888515e222345498873110e2e7458080df03a60dd40c885fd018e014c02e8051068e0934162405d89e20e4421a807680a7052414d86e480a30744029852310ce316c31f40218042011402f805d0d32017c032888516fa18ec03188e513f6282c31c805080cb004451988ed13fe421450782050d3236d412d8887110a22445be8553173a2bc439b86ef04fa0a3c4bd824d067e051403d405f8022232413289bf138626dc34b863b03a6221c446888516762a4c578863900c90176022805d010a015c443888d110a22445be8b3b10e62bc439b863b00c623944fd89a70d6e0d2c064863900be0a5c30585270146075433c40858d3207b402e80450126221c59d8b9d000a18ec03188e513f627541a58639041e04340a382f5131a0aa43c881cd0289018e4438b3b0c76224439b888515e222345498b9d0bfa074c1a58443089210dc03180658536149a02ec69900220d2c02289ff11da28cc0498887111a22144488b3b173a1d2c5498af10e6e083c57f8443051e03240a78551132244840a28433039209343ca87a9067e047c0b940458126004402280df031a06541458a570bfa003c44685851526013c0aa858900de08b2027c4ed09c60f0412f40458022415c25582e7008a013c1a5805d00ae221c446888511222cec5ce8a9315e21cdc31d8443089210dc0318a0b22be03f428840638696032413b864b0bfa045403283f7052e0aea02ec2e7002228cc4768a0f1356354c10886050caa473c2c4805c809f011417384ab012600440f6800d08721a5c443888d110a22445be8b3b173a2a4c57887370696110c06484490a8a10dc35b8375176e013c31d806300ca27a4505877f071635143c780951d8a2f72032c11507ee025415480f70536236a031c64b01461e2c4c681af05d5013e4438b9d069611244468a931466283c02789ed0caa0f92022c2e7012600440db84ed010a011416a843900c61a5c613888700ca2cec1d7809e810b024c27682e7002206dc006843900c61a5c613888700ca2cec1d78085013f3a442a284428127061400891f6808b011427983e6810b358c629846b013d020e00881e280e30dec085406d8c76351200ec49b0039017e31d8639047a0baa02bc87f14ae269a016c4ed005901262c9837b04c100c651989d913561814094401180020044010c2e700410046000803100d20042019c03502aa12840234031830a004401780c0803b1524623401597a61152008c001006219cc00880150092015c019869904b6221c2a4806d003a281202bc9c9137e26d406589b8809303ac0bd40338ce600cc51c88f9142a27cc1a584a10c060f2c0ac8269110e2234442854f15261e8c55f8bad0b1609c41a18075067e21ac3f880b2806719cc01988e5141627a434c825b110a153c02b805e806712ac339801d86961a6412d8887111a2214447889116fa00742a6854f173a201c5788b890e6e37ac64d828f01c60d8c3f9881304f6084423c824d12f6278c16281090d3d00761a58887110a224459d8b9d15e21cdc16d844308920dac14780e30a9a1e0c0c0827a802b0044018807107be054400980151392069c4df89b7137215242c48db51f5621dc53b837506ee012200ac151002a00740bd401582a2004c00a81d1031a05540cd85891f5608140c5837506ee0f3c1a1804b042900560a8809b0286054433989f511aa1a647568655042100460198011002a01c4041808501fe0e0416f83d916b100ee21a834d02e500ce038801109ea3632008c03100e2004451c817b13920d2c01989f30c0609a42a2854900c22812019c17b139200c40388151003b050c50240118062004400e88c9034e26fc4da86030d2e) (q (ReplayFast.packedGroup 6 0x15c31c88910e6e22143d1888d1526221c59d89fb139a27844fa89850c762d3c19d83cb153e2afc01080b504d6000a01fc013002e10e434b800f006a221c59d8071000a018c009801708721a5c4478b89006e432c007803500ae18e44488737111a21cc4438b3b13f627344f089850c762d3c19d80810042153c05a803f00d63a5413d8475067d018e009801708721a5c4438b3b001e00d403880370026005c21c86970096223454983e08097008c0028e9d0389005e009800f006a1a644438b3b00e200dc00b801300661a644438b010096224439b88850f4622344398b3b001e00d402b83df13f6273415889f5130a0cec0c9863b169e18e455f80210a9e0a5406a4017800a003c01b8033004613d4040801680af27644ff80651321005e011800f0b46004c01b803500d6005c02b8887111a224459d88730e6e018c038c5491201018e00b860b0c7200dc01189fb11aa273419d8297186a18ec01083a10a8a39ac74a4017806e004c0078035146627fc3028549002d00de0028007002600dc21c869711221cdc4478b89110a1e8c4468b4d10e6221c59d8023001e00d433d80710c72018c86582130c7601a403b854f00e60bd44c689e9020a269c3c881cf007206ec6144077802600dc21c814d0d2d01ce31d90cb006a153c13d82eb0676008405a8073007e0cfc55f82ce80e7260c4be8987207a3a5422683f480d32bdc0024063800a19ec031806880e30014011867b001e004c01b84390d2e224439b88850f4622345498807169a00d451989d9132227b400b833b0a8a00fc0348a0f07962afc0478af7135501a600284ed166203fc26080dd0262089a01bc0130046003401b8057110e2cec4b980638a8a240201bc0050026008c51989d91a1a30d42a289728047061400991f6802f30d44ec4013802601a40074013830a003c0098063002e018c0198013001e00d40a8803700d618144ea89fb00461a62035c97d133e266c032c5491b0230fa01bc00f006e018e002801300c6011457b8bfb04320efc41740638066004c2fd800f0092017651286051349012600281d715ee0c645fd82f900f208640bb82d900ce0b7414f8482802f00dc0224013801e00cc0318065006e00cc03180490d36223c5c490cb110a1e8c4468a93100e2d344438b3b001e19cc01a80130956005c02e8a31134e263450589e9220e18dc01c854d0a9e0bac17a88150fee39cc67383b508f2161c70c405d8d36223c5c490cb11221cdc44287a3111a2a4c5a688870fae1f1461a833b0a9a153c02e808904c61fc419f8509157e278a02ec9a9131e27ac0b980390051005e4ea8981139e272c4cd83cb157e005a024c00f0066018c0328151006e004e34d88871676003c01a80130b52017402440138d36221c580804b110a1e8c4468a93001e00d400989d513ae26044e7899b139a2afc76890451d36241201bc0050e0e00dc09d4065801e00d434b888d110a223c4488a930f462e2439b8a251316432c4e98c350676153c01f8a2714121fc41318abf067d018e00780690066003c01a8697111a223c4488a9317121cdc5128063219601944e9898b186a15342a78a27134a279c19d8637208a142401f87dc80cb001457b808080c700d401889d313f201762a48c3480931a6c4438b010096224439b88850f46223454987d70f8a27f44fa8c350676098c0448abf0a9e241200ec19d0009005e768808e801f003c08b817b045e039a007c00f21860074007c00f002e28e44ef833b00ba0124502405d800a0cec47c867315ee26c43028183186a2234448854d0a9e2d345498737145e19ec0a8899713e600e401f802902e60bac1318509071500a6149824d0411005e007801713aa289419d802913f601262a480148053001457b8151134e01145cc8c35010e282a00bc00f0052005c34c4029800a003c02489cd005215240314049800a003c57b8049002e1a5c0c181b902a2269200bc373110e2214448801716762bc439b8b4f1936232c038818700b210dc47b4049801e23344eb80e9133622343028a930c6e18d482281148053003c46689cd01d2266c2a4849b110e22145be860504d22c04578834d069e326c1b5828f022a0c5415e84350ef2028409e400f801e087c007801d814e449c31781b48023299c2f0400f801e017400e89df140a23e451c8a41009229b450a8699042a221c4468885055a2cec54987a300221fc43ca884100520f3c53b8eed031e165c0398459158e17e430281e48093290419d88f9029e265c61f8887111a224459d8a930e6e00445a787f1017627cc01f86030a12057201fc3711295007602e800f003a23944ea917913f60cec01f8a0b0d3236d45bb8887110a224400b87c515e21cdc02481f8807f0cec472814f131a28c461f88851122005c57887370fe2325c06486ae803b0074301803f003a18142fd805d001e01944cd91d701cd019600281d706ba2fec18c85ed0666038400a854500490076035800f0d2e221c580804b0d2e2214578888d1526221c59d8b01001e019400e86551802232c56f826f0542055a035c05d099a01943018135007f00fc53280e680cb1a5c446888515262bc408d801d1802232c14d856e803b449c4eb88e90039018e5fc8014801f0014339805d00de117c7a3800f0d3222344428b4d100e2a4c0318a3913e6265c50a86030796) (ReplayFast.packedGroup 6 0x320400f862f11da003a00fc3750d2e221c59d820f147623a431c863b0a460c4a005c0072186001c67d8697000e221457882310b0a42e40038697110a2bc41188585111e2e24019800309de13b4865808902e214542a2801e800f001c019800b0d2e221c58080f50956224439b888f171222143d1888d15262cec0118a39132e290450a8a6d17822abc023890511c600e2023d04504c626c4199807c8073000c0198997035a07bc779839b01720ccc014c51d00c5008e34b8887160203d425588850f462bc459d80290046003e34b888515e2003c4438b3b041e2234549815680531a5c4438b3b041e00cc58080f50956224439b88850f462bc44468b4d131e28c4506828f040e12646da8299009a0cfc4bd87f300b20db401c89a9025a00a40848107210e3bac1e783b2807300cc024803f00d60b62005c0070d2e221c59d80390066265c5e08a41147212ac47c84cd111a2a4c3eb8b0100060c3c01a854909363c4403b8f15017a1fc4091803f00ce1fec4d8800b037e09ac0e18b29054900e62558673000600d434b888515e2221c59d8b010a92126c7898257049e083c7258435010605ca01ad20b029602dc0128e0f00ca14e2012c05501022e4c01240078d2e2214578888d1526000c030800713f6281446a89f5165627f401a8c01040e09f40f88055133e027412140378d2e22145788093010d001e001800500c219cc34b888f171222143d18af1111a2a4c019808f006e024c0a8808d2196011c1b5805f134e28c450589e9001e05f401c800680bf2214578888d15260a3c6d9807300bd024e2e08168811f000c00280610ce61a5c4468a93100e2d340198a39132e26c45208a15155e28bc0a889f307960fbc04740378006001403086730d2e2214578888d152600cc0438151011a00dc4d38a31141627a4007827d0072001c32d85910449001e0198697111e2e24865888d169a221c59d8075062a0cfc3cd875f03ce001c12087f0800f0e441ca84550226058c003403780061a5c4428af1111a2a4c443874b061e0a3c6d9805f1992300460588cb0caa0a6c0ef83770bbe00dc3d587db0c6e0f3c119823e80bf2214578888d100e27ac50680390796029402f408d931a263c4c3907b1305021e5128697110a2bc4001888d1526221c3a5830f051e282451385c104fa081c60081f100ea0c8431b87af1022021a03dc4ed00f619d2030c697111a2a4c03089fb140a2cac11281530be10186001806902e202342768060811b00cc34b888f1712432c51780898d2e011c5138a2500e72214578888d15260a3c0ab406180f6018433a856b009600c403940879d2e08fa042c49b032d003e1ba800e80270a0400984ba802306dc008408381ae09ea023c54f069e09a200dc01b008d00160bf8004810320bc002407d97f6001202ac055000901ee06e8004800f001c06740798632001203bc245000901ce87a800480e33cec002406b80f20012033c0070ef50196164800480c70b4c002405786aa0012029c3570009013e165800480970764002404983ae001201fc2f90009008e505802309320a62011caf1141627ec5188499041a008a01bc9e31cf2283411285090dc900d64f089f519f21ef2011c63704d9005e4cf860513f5000e0028003002e00d4019813300460c6415b8031006e18bc02b4037800a2fec10c8617105e01241df403180fa0012011c03300060bcc0cf401f800a2fec199843904fd005e00280030202001400b800305c200cc45881d706322fec0bb801d025e096400f80430872088434a81dd111a1f9c15b401f800a000c0198bfb063205dc0978259003a01a407082e103ae01e44588017036e187402982d9044608a4201912106da0e340cc81e907fe06f46828cad114e178c06d82731676094c7be89f8803717f480340178036001400b800305c201a4019801d1162007c2fd8603024212345fd81d70632086403c90d102ee019c16c81e9053e1a141c68670803f001400182e10d2a223454981d7056e3684868401d85e6263200bc0170037000c00e8132802f00140ba806917f60c6406880b102ee07a4097829f003d004e24780d8801f19740de40038036000c0c6800f002606542fe8020801f00140018017033e006c0aa800f006a12840098195031a17f408b81d107be1a74443888d110a224458088730f461cdc0c98abf0046066c01b8031024e075c18c861d01723352018c5fd052e025c0774023833e06540c685fd0d3a00d44488193006a06340ca85fd0d3a22143d18abf111a2a4c44384a103a200340938283036607c408c8027055e090a00dc003002e067c0098195031a17f408b8023001e00c434e888d152600fc002819502d606342fe869d110e066c4468807160222140e880350102049c0d98633003500fe2d1804f031900c60018017033e004c0ca8117031a003c01a8031033602344488037000a067c0c68195011a2234549887307be17f40e88081024e0a5c14181b304be3a543198188806f04dc2a5833902cd005e0098003032a06342fe804b002e008634e888d152608b200bc0050006012c0aa8013001e063408b81950bfa074401a83df09fa066c092888d110a224443987a30e6e2afc53580f3024d000e009800f006a005c21c8697110e2cec0388037001e1b6c01f8a6d00c6004c00b84390d2e223c5c490cb006a))) (q (q (ReplayFast.packedGroup 4 0x26003818d02f6003c0cd8033033e30fc4428af1051e2234549888700060c3c0d9822f1802302c465829b06ee01d419083430f361ffc008849b1e4e009c0e180670156002405e80a91ff60f4a008c00702f6003c0cd8033033e30fc4428af1031a06cc4658377051e2234549829b00ea1e6c6648c0b0bbe1f6c1e08c01045e221c3a58b0103a2000c01a82c702aa099c03f818503da396430a848d015e024405e8d7c801f003c00381950066067c0c6817b003e00440108155181e2bcc6414021800601ec02b804b0062018a00fc00f0066001c0cf82f3002201bc0168020801f003c0198007033e0bcc0c6817b036608bc008815102d61a743ef888d110a05545498af10be200ac0e44011800e0612007c003000a001c0bd8033033e05c4607888d152601fc0a88184800f003c00380331162007417080330266012403582d9056e0db4045400f800e00cc03481328017003c00589fc801f035c3f8400b8a923c4c01d8e4a800f001c00580111fe2430c34b8887160203d44428af11676092c13a8db5003e003c293863b1475007e0198af1131a282c5198bc104ea36d413e827700d9004600390c3000e002c7f88cfb0d2e22145788033046244842c28f27006e117c03784bb0546472c008400b800e002c8618697110a2bc412582312242) (ReplayFast.packedGroup 3 0x12340198041000e17ec001807100ae119c83285cd0a290046019800301c2004c0278010801f003c002801f0042152424d80070bf600cc021800300f200fc26f80b901c201dc2898b13114e0db4458801d11960ada010c007007a27ea00fc0550005003e002800e8023001c2fd800300ae014c23f400f8066000c03c80e10049003653f8a38800b001c0028439001a006a002c00700060014022815100b9001e0038009805e000a003c007031a00cc0cf800f033605ec001830f05e630fc443888d110a1d2c5498af1051e00240ca828b04aa09cc0d9825f023218cc22b85df0f561f6c74b8203028201441d28085047d)) (q (ReplayFast.packedGroup 2 0x10e4001805b00e201f2002c005000e00cc339800f0266005c008849b0a92003434c8b13002a221c4428019069e2c0459d8af10015003600680068023003c0028033026600440018007002e1a644438b01167611541998029000e17ec01980030172038425c845d189900460018007008a151402e80110052) (ReplayFast.packedGroup 1 0x200240038003000a06342fe86050c060654093805502d5001600280070036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438848 : (runProg 6 (evenMask 217) (s2438848,get4 s2438848 0) p2438848).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h44 h48 h54 h58 h59 h64 h91 h113 h114 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u49 := (R u113 Z2488 113)
  have u50 := (R u114 Z2541 114)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u115 := (R u121 (R u114 (R u113 Z2516 113) 114) 121)
  have u117 := (R u121 (R u114 (R u113 Z2519 113) 114) 121)
  have u97 := (R u121 (R u114 (R u113 Z2522 113) 114) 121)
  have u81 := (R u121 (R u114 (R u113 Z2523 113) 114) 121)
  have good : Claims4 f s2438848 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3652,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z973,Z4120,Z973,Z973⟩,Z1839,Z2654⟩,⟨⟨(R u71 Z310 71),Z3841,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1150 71),Z2042,(R Z2906 u118 118)⟩,⟨⟨Z522,Z3941,Z522,Z522⟩,(R u91 Z1410 91),Z2260,Z3293⟩,⟨⟨(R u7 Z691 7),Z4018,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u91 Z1572 91),Z2380,Z3467⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3712,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z998,Z4138,Z998,Z998⟩,Z1880,Z2691⟩,⟨⟨(R u1 Z373 1),Z3879,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1210 u96 96),(R u57 Z2076 57),Z3096⟩,⟨⟨Z568,Z3961,Z568,Z568⟩,Z1453,Z2280,Z3320⟩,⟨⟨(R u71 Z727 71),Z4038,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R u32 Z1613 32) u64 64),Z2413,Z3510⟩⟩,⟨⟨⟨Z188,Z3750,Z188,Z188⟩,⟨(R u6 Z1060 6),(R Z4161 u117 117),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u70 Z1946 70),(R u54 (R Z2779 u50 50) 54)⟩,⟨⟨Z431,Z3903,Z431,Z431⟩,(R Z1293 u58 58),(R (R Z2164 u105 105) u122 122),(R u57 Z3123 57)⟩,⟨⟨Z613,Z3979,Z613,Z613⟩,Z1488,(R (R Z2327 u105 105) u125 125),Z3375⟩,⟨⟨(R u1 Z804 1),(R Z4058 u117 117),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1746,Z2433,Z3559⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3810,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1113 7),(R u71 Z1993 71),Z2824⟩,⟨⟨Z469,(R Z3923 u48 48),Z469,Z469⟩,Z1375,Z2205,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u6 Z650 6),(R Z3999 u48 48),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1526,Z2360,Z3422⟩,⟨⟨Z905,Z4102,Z905,Z905⟩,Z1800,Z2485,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3658,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z977,(R Z4124 u48 48),Z977,Z977⟩,Z1847,Z2664⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3860,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1156 71),Z2049,(R Z2911 u118 118)⟩,⟨⟨Z538,Z3945,Z538,Z538⟩,Z1417,Z2264,Z3301⟩,⟨⟨(R u7 Z700 7),Z4023,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u91 Z1578 91),Z2394,Z3475⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3718,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1003,(R Z4143 u48 48),Z1003,Z1003⟩,Z1905,(R u54 Z2703 54)⟩,⟨⟨(R u1 Z382 1),Z3883,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 Z1225 57),(R u57 Z2083 57),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z576,(R Z3967 u115 115),Z576,Z576⟩,(R (R Z1476 u89 89) u125 125),Z2289,Z3325⟩,⟨⟨Z739,(R Z4043 u117 117),Z739,Z739⟩,(R Z1661 u49 49),Z2418,Z3517⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3757,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4165,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,(R u7 Z1962 7),Z2810⟩,⟨⟨Z440,Z3907,Z440,Z440⟩,Z1307,(R (R Z2168 u105 105) u122 122),Z3168⟩,⟨⟨Z622,Z3983,Z622,Z622⟩,(R u32 Z1493 32),Z2335,Z3382⟩,⟨⟨Z847,Z4062,Z847,Z847⟩,Z1752,Z2464,Z3564⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3823,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1122 7),(R u71 Z2000 71),Z2841⟩,⟨⟨Z478,(R Z3929 u117 117),Z478,Z478⟩,Z1389,(R Z2221 u123 123),(R Z3237 u59 59)⟩,⟨⟨(R u70 Z661 70),(R Z4005 u117 117),(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1531 u96 96),Z2365,Z3433⟩,⟨⟨(R u91 Z929 91),(R Z4107 u115 115),(R u91 Z929 91),(R u91 Z929 91)⟩,(R Z1821 u44 44),(R u114 (R u113 Z2571 113) 114),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z981,Z4129,Z981,Z981⟩,Z1851,(R Z2673 u50 50)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3864,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u32 Z1172 32),Z2060,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59)⟩,⟨⟨(R Z552 u44 44),Z3951,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1433,Z2268,(R Z3312 u96 96)⟩,⟨⟨(R u7 Z706 7),Z4028,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1589 32),Z2399,Z3491⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3724,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1022,(R (R Z4153 u115 115) u117 117),Z1022,Z1022⟩,(R u54 (R u6 Z1921 6) 54),(R u54 Z2756 54)⟩,⟨⟨(R u65 Z396 65),Z3895,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1237 u27 27),(R (R Z2138 u44 44) u58 58),(R u57 Z3106 57)⟩,⟨⟨Z580,Z3971,Z580,Z580⟩,(R (R Z1480 u89 89) u125 125),Z2302,Z3333⟩,⟨⟨(R Z761 u48 48),Z4047,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1704,Z2422,Z3539⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3787,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1086 70),(R u7 Z1971 7),Z2814⟩,⟨⟨Z450,Z3915,Z450,Z450⟩,(R (R Z1319 u89 89) u122 122),Z2183,(R (R (R Z3205 u118 118) u122 122) u125 125)⟩,⟨⟨Z633,Z3991,Z633,Z633⟩,Z1499,Z2346,Z3388⟩,⟨⟨(R Z871 u50 50),Z4081,(R Z871 u50 50),(R Z871 u50 50)⟩,Z1763,Z2471,Z3570⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3828,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1129 7),Z2005,(R (R Z2858 u115 115) u117 117)⟩,⟨⟨(R Z500 u27 27),Z3933,(R Z500 u27 27),(R Z500 u27 27)⟩,(R u32 Z1393 32),Z2252,Z3257⟩,⟨⟨(R u70 Z670 70),Z4009,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1537 32),Z2369,Z3439⟩,⟨⟨Z955,Z4111,Z955,Z955⟩,Z1826,(R (R Z2615 u49 49) u59 59),Z3629⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3696,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z987,(R Z4134 u115 115),Z987,Z987⟩,Z1869,(R u114 Z2687 114)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3874,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1186,(R u57 Z2067 57),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z557,Z3957,Z557,Z557⟩,Z1449,Z2273,(R Z3316 u96 96)⟩,⟨⟨(R u71 Z720 71),Z4032,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R u32 Z1609 32) u64 64),Z2409,Z3501⟩⟩,⟨⟨⟨Z161,Z3742,Z161,Z161⟩,⟨Z1032,(R Z4157 u115 115),Z1032,Z1032⟩,(R u70 Z1935 70),(R u54 Z2767 54)⟩,⟨⟨Z421,Z3899,Z421,Z421⟩,Z1274,(R (R Z2143 u44 44) u58 58),(R u57 Z3116 57)⟩,⟨⟨Z596,Z3975,Z596,Z596⟩,(R u32 Z1484 32),Z2317,Z3341⟩,⟨⟨(R Z790 u96 96),Z4053,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u114 Z1731 114),Z2429,Z3550⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3793,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1097 70),(R u7 Z1977 7),Z2819⟩,⟨⟨Z460,Z3919,Z460,Z460⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R (R Z2194 u44 44) u59 59),(R (R Z3210 u118 118) u122 122)⟩,⟨⟨(R u6 Z642 6),Z3995,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1514,Z2356,Z3412⟩,⟨⟨(R u114 Z889 114),Z4086,(R u114 Z889 114),(R u114 Z889 114)⟩,(R (R Z1795 u97 97) u115 115),Z2477,Z3593⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3835,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1142 71),(R Z2035 u48 48),(R Z2884 u64 64)⟩,⟨⟨(R u91 Z510 91),Z3937,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u91 Z1403 91),Z2256,(R Z3262 u123 123)⟩,⟨⟨(R u70 Z677 70),Z4013,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1549,Z2376,Z3446⟩,⟨⟨Z963,(R Z4115 u48 48),Z963,Z963⟩,Z1833,(R (R Z2620 u49 49) u59 59),Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3653,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z974,Z4121,Z974,Z974⟩,Z1840,Z2655⟩,⟨⟨(R u71 Z311 71),Z3854,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1152 71),Z2043,(R Z2907 u118 118)⟩,⟨⟨Z527,Z3942,Z527,Z527⟩,(R u91 Z1411 91),Z2261,Z3295⟩,⟨⟨(R u7 Z694 7),Z4020,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u91 Z1573 91),Z2381,Z3469⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3713,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z999,Z4139,Z999,Z999⟩,(R (R (R Z1901 u69 69) u97 97) u117 117),Z2692⟩,⟨⟨(R u1 Z376 1),Z3880,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1213 u96 96),(R u57 Z2078 57),Z3097⟩,⟨⟨Z569,Z3962,Z569,Z569⟩,Z1457,Z2283,Z3321⟩,⟨⟨(R u71 Z729 71),Z4039,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u1 Z1644 1),Z2414,Z3512⟩⟩,⟨⟨⟨Z189,Z3752,Z189,Z189⟩,⟨(R u6 Z1063 6),Z4162,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u70 Z1949 70),Z2806⟩,⟨⟨Z433,Z3904,Z433,Z433⟩,(R Z1294 u58 58),(R Z2165 u105 105),(R u57 Z3124 57)⟩,⟨⟨Z616,Z3980,Z616,Z616⟩,Z1490,(R (R Z2328 u105 105) u125 125),Z3376⟩,⟨⟨(R u1 Z806 1),Z4059,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1748,Z2434,Z3560⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3811,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1116 7),(R u71 Z1994 71),Z2829⟩,⟨⟨Z472,(R Z3924 u48 48),Z472,Z472⟩,(R u32 Z1386 32),(R (R Z2217 u105 105) u123 123),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u6 Z651 6),(R Z4000 u48 48),(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1528 u96 96),Z2361,Z3425⟩,⟨⟨Z911,Z4103,Z911,Z911⟩,Z1802,Z2486,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3660,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z978,(R Z4126 u115 115),Z978,Z978⟩,Z1848,Z2665⟩,⟨⟨Z315,Z3861,Z315,Z315⟩,Z1158,Z2051,(R u57 Z2924 57)⟩,⟨⟨Z548,Z3946,Z548,Z548⟩,Z1421,Z2265,Z3302⟩,⟨⟨(R u7 Z701 7),(R Z4024 u48 48),(R u7 Z701 7),(R u7 Z701 7)⟩,(R u91 Z1579 91),Z2395,Z3483⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3719,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1004,(R Z4144 u48 48),Z1004,Z1004⟩,(R u54 (R u6 Z1915 6) 54),(R u54 Z2704 54)⟩,⟨⟨(R u1 Z385 1),Z3884,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 Z1226 57),Z2117,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z577,(R Z3968 u115 115),Z577,Z577⟩,(R (R Z1477 u89 89) u125 125),Z2297,Z3327⟩,⟨⟨(R u32 Z742 32),Z4044,(R u32 Z742 32),(R u32 Z742 32)⟩,Z1693,Z2419,Z3519⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3763,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1074 6),Z4166,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u7 Z1965 7),Z2811⟩,⟨⟨Z442,Z3908,Z442,Z442⟩,Z1312,(R Z2169 u122 122),(R u54 Z3178 54)⟩,⟨⟨Z625,Z3984,Z625,Z625⟩,(R u32 Z1494 32),Z2336,Z3384⟩,⟨⟨Z856,Z4078,Z856,Z856⟩,Z1754,Z2465,Z3566⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3824,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1124 7),(R u71 Z2002 71),(R (R Z2853 u115 115) u117 117)⟩,⟨⟨Z481,(R Z3930 u117 117),Z481,Z481⟩,Z1390,(R (R Z2222 u105 105) u123 123),Z3245⟩,⟨⟨(R u70 Z664 70),(R Z4006 u117 117),(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1533 u96 96),Z2366,Z3434⟩,⟨⟨(R (R Z947 u81 81) u115 115),(R Z4108 u117 117),(R (R Z947 u81 81) u115 115),(R (R Z947 u81 81) u115 115)⟩,(R Z1823 u44 44),(R u114 (R u113 Z2577 113) 114),Z3620⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3689,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z982,Z4130,Z982,Z982⟩,Z1852,(R u114 Z2684 114)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3866,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u32 Z1174 32),Z2061,Z3052⟩,⟨⟨(R Z553 u44 44),Z3952,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1434,Z2269,(R Z3313 u96 96)⟩,⟨⟨Z709,Z4029,Z709,Z709⟩,(R u32 Z1590 32),Z2401,Z3495⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3733,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1025 u5 5),(R Z4154 u115 115),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u6 Z1923 6),(R u54 Z2757 54)⟩,⟨⟨(R u65 Z399 65),Z3896,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1269,(R (R Z2140 u44 44) u58 58),(R u57 Z3110 57)⟩,⟨⟨Z583,Z3972,Z583,Z583⟩,Z1481,Z2304,Z3335⟩,⟨⟨Z772,Z4049,Z772,Z772⟩,(R Z1716 u50 50),Z2424,Z3543⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3789,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1089 70),(R u7 Z1973 7),Z2815⟩,⟨⟨Z451,Z3916,Z451,Z451⟩,(R (R Z1320 u89 89) u122 122),Z2188,(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨⟨(R u6 Z635 6),Z3992,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1500,Z2348,Z3390⟩,⟨⟨Z882,(R Z4082 u48 48),Z882,Z882⟩,Z1768,Z2472,Z3581⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3829,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1130 7),Z2011,Z2859⟩,⟨⟨(R u91 Z503 91),Z3934,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u32 Z1394 32),Z2253,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u70 Z673 70),Z4010,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1538 32),Z2371,Z3441⟩,⟨⟨Z957,Z4112,Z957,Z957⟩,Z1827,(R (R Z2616 u49 49) u59 59),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3707,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z988,(R Z4135 u117 117),Z988,Z988⟩,(R Z1874 u5 5),(R u114 Z2688 114)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3875,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1193,(R u57 Z2070 57),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z559,Z3958,Z559,Z559⟩,Z1450,Z2274,Z3317⟩,⟨⟨(R u71 Z721 71),Z4034,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R u32 Z1610 32) u64 64),Z2410,Z3505⟩⟩,⟨⟨⟨Z162,Z3743,Z162,Z162⟩,⟨(R (R (R Z1053 u69 69) u81 81) u117 117),(R Z4158 u117 117),(R (R (R Z1053 u69 69) u81 81) u117 117),(R (R (R Z1053 u69 69) u81 81) u117 117)⟩,(R u70 Z1938 70),(R u54 Z2768 54)⟩,⟨⟨Z424,Z3900,Z424,Z424⟩,Z1275,Z2154,(R u57 Z3117 57)⟩,⟨⟨Z599,Z3976,Z599,Z599⟩,(R u32 Z1485 32),(R (R Z2323 u105 105) u125 125),Z3351⟩,⟨⟨(R u1 Z795 1),Z4054,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u114 Z1733 114),Z2430,Z3553⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3795,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1100 70),(R u7 Z1978 7),Z2820⟩,⟨⟨Z463,Z3920,Z463,Z463⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R (R Z2195 u44 44) u59 59),Z3211⟩,⟨⟨(R u6 Z644 6),Z3996,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1516,Z2357,Z3413⟩,⟨⟨(R Z892 u81 81),Z4087,(R Z892 u81 81),(R Z892 u81 81)⟩,(R (R Z1796 u97 97) u115 115),Z2482,Z3596⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3837,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1144 71),Z2038,Z2890⟩,⟨⟨(R u91 Z512 91),Z3938,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u91 Z1404 91),Z2257,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u70 Z679 70),Z4014,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1550,Z2377,Z3456⟩,⟨⟨Z964,(R Z4117 u115 115),Z964,Z964⟩,Z1836,Z2647,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3654,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z975,Z4122,Z975,Z975⟩,Z1841,Z2656⟩,⟨⟨(R u71 Z312 71),Z3858,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1153 71),Z2045,(R Z2908 u118 118)⟩,⟨⟨Z528,Z3943,Z528,Z528⟩,Z1415,Z2262,Z3296⟩,⟨⟨(R u7 Z695 7),Z4021,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1575,Z2382,Z3470⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3715,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1001,(R (R Z4141 u48 48) u115 115),Z1001,Z1001⟩,(R (R (R Z1903 u69 69) u97 97) u117 117),Z2693⟩,⟨⟨(R u1 Z377 1),Z3881,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1214 u96 96),(R u57 Z2080 57),Z3098⟩,⟨⟨Z574,(R Z3963 u48 48),Z574,Z574⟩,Z1462,Z2285,Z3322⟩,⟨⟨(R u71 Z730 71),(R Z4040 u48 48),(R u71 Z730 71),(R u71 Z730 71)⟩,(R u1 Z1653 1),Z2415,Z3514⟩⟩,⟨⟨⟨Z190,Z3754,Z190,Z190⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4163,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,(R Z1952 u118 118),Z2807⟩,⟨⟨Z434,Z3905,Z434,Z434⟩,(R Z1295 u58 58),(R (R Z2166 u105 105) u122 122),Z3158⟩,⟨⟨Z618,Z3981,Z618,Z618⟩,Z1491,Z2329,Z3378⟩,⟨⟨(R Z814 u49 49),Z4060,(R Z814 u49 49),(R Z814 u49 49)⟩,Z1749,Z2462,Z3561⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3816,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1118 7),(R u71 Z1997 71),Z2830⟩,⟨⟨Z473,(R Z3927 u115 115),Z473,Z473⟩,(R u32 Z1387 32),(R (R Z2219 u105 105) u123 123),(R Z3235 u64 64)⟩,⟨⟨(R u6 Z653 6),(R Z4003 u115 115),(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1529 u96 96),Z2362,Z3427⟩,⟨⟨(R Z919 u27 27),Z4104,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1803,Z2487,Z3616⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3661,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z979,(R Z4127 u117 117),Z979,Z979⟩,Z1849,Z2666⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3862,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1163,Z2054,(R u57 Z2925 57)⟩,⟨⟨(R Z550 u44 44),Z3947,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1427 u96 96),Z2266,Z3304⟩,⟨⟨(R u7 Z703 7),(R Z4026 u115 115),(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1584 u96 96),Z2396,Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3721,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1013,(R Z4145 u48 48),Z1013,Z1013⟩,(R u6 Z1918 6),(R Z2726 u49 49)⟩,⟨⟨(R u1 Z386 1),Z3885,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 Z1234 57),Z2122,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z578,(R Z3969 u117 117),Z578,Z578⟩,(R Z1478 u125 125),Z2299,Z3328⟩,⟨⟨(R u32 Z745 32),Z4045,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1695,Z2420,Z3521⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3784,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4167,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R u7 Z1967 7),Z2812⟩,⟨⟨Z443,Z3911,Z443,Z443⟩,(R (R Z1317 u89 89) u122 122),Z2170,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R Z627 u69 69),Z3987,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1496 32),Z2337,Z3385⟩,⟨⟨(R Z868 u50 50),Z4079,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1758,Z2467,Z3568⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3825,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1126 7),(R u71 Z2003 71),(R (R Z2854 u115 115) u117 117)⟩,⟨⟨(R Z495 u27 27),Z3931,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1391,Z2250,Z3246⟩,⟨⟨(R u70 Z667 70),Z4007,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1534,Z2367,Z3436⟩,⟨⟨Z951,Z4109,Z951,Z951⟩,(R Z1824 u44 44),(R (R (R u114 Z2593 114) u118 118) u122 122),Z3623⟩⟩⟩,⟨⟨⟨⟨Z35,Z3690,Z35,Z35⟩,⟨Z984,Z4131,Z984,Z984⟩,Z1860,(R u114 Z2685 114)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3868,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u32 Z1178 32),Z2062,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z554,Z3955,Z554,Z554⟩,Z1439,Z2271,(R Z3314 u96 96)⟩,⟨⟨(R u71 Z714 71),Z4030,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1595 32),(R Z2404 u48 48),Z3498⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3735,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1027 u5 5),(R Z4155 u115 115),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u54 (R u6 Z1924 6) 54),(R u54 Z2761 54)⟩,⟨⟨(R u65 Z405 65),Z3897,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1270,(R (R Z2141 u44 44) u58 58),(R u57 Z3111 57)⟩,⟨⟨Z586,Z3973,Z586,Z586⟩,(R u32 Z1482 32),Z2306,Z3337⟩,⟨⟨(R Z786 u96 96),Z4051,(R Z786 u96 96),(R Z786 u96 96)⟩,(R Z1718 u50 50),Z2425,Z3545⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3791,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1091 70),(R u7 Z1974 7),Z2817⟩,⟨⟨Z457,Z3917,Z457,Z457⟩,(R u91 Z1354 91),(R (R Z2191 u44 44) u59 59),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u6 Z638 6),Z3993,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1512,(R Z2351 u48 48),Z3408⟩,⟨⟨(R u114 Z884 114),(R Z4084 u115 115),(R u114 Z884 114),(R u114 Z884 114)⟩,Z1769,Z2473,Z3589⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3830,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1132,Z2017,(R u54 Z2863 54)⟩,⟨⟨Z504,Z3935,Z504,Z504⟩,Z1395,Z2254,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u70 Z674 70),Z4011,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1543 32),Z2372,Z3443⟩,⟨⟨Z958,Z4113,Z958,Z958⟩,Z1830,(R (R Z2618 u49 49) u59 59),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3708,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z989,Z4136,Z989,Z989⟩,(R Z1875 u5 5),(R u114 Z2689 114)⟩,⟨⟨Z368,Z3876,Z368,Z368⟩,Z1196,(R u57 Z2072 57),(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨⟨Z563,Z3959,Z563,Z563⟩,Z1451,Z2275,Z3318⟩,⟨⟨(R u71 Z723 71),Z4036,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R u32 Z1611 32) u64 64),Z2411,Z3508⟩⟩,⟨⟨⟨Z164,Z3746,Z164,Z164⟩,⟨(R (R (R Z1056 u69 69) u81 81) u117 117),(R Z4159 u117 117),(R (R (R Z1056 u69 69) u81 81) u117 117),(R (R (R Z1056 u69 69) u81 81) u117 117)⟩,(R u70 Z1940 70),(R u54 (R Z2776 u50 50) 54)⟩,⟨⟨Z425,Z3901,Z425,Z425⟩,(R Z1291 u58 58),Z2156,(R u57 Z3118 57)⟩,⟨⟨(R Z601 u5 5),Z3977,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1486,(R (R Z2325 u105 105) u125 125),Z3372⟩,⟨⟨(R u1 Z798 1),(R Z4055 u48 48),(R u1 Z798 1),(R u1 Z798 1)⟩,(R u114 Z1736 114),Z2431,Z3555⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3803,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1105 u118 118),(R u71 Z1988 71),Z2821⟩,⟨⟨Z466,Z3921,Z466,Z466⟩,(R (R u91 Z1373 91) u123 123),(R Z2196 u59 59),Z3231⟩,⟨⟨(R u6 Z647 6),Z3997,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1517,Z2358,Z3415⟩,⟨⟨Z898,Z4088,Z898,Z898⟩,(R (R Z1798 u97 97) u115 115),Z2483,Z3611⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3839,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1146 71),Z2039,Z2902⟩,⟨⟨(R u91 Z516 91),Z3939,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u91 Z1405 91),Z2258,Z3291⟩,⟨⟨Z686,Z4015,Z686,Z686⟩,(R Z1560 u27 27),Z2378,Z3458⟩,⟨⟨Z970,(R Z4118 u117 117),Z970,Z970⟩,Z1837,Z2652,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3656,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z976,Z4123,Z976,Z976⟩,Z1846,Z2657⟩,⟨⟨(R u71 Z313 71),Z3859,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1155 71),Z2048,(R Z2909 u118 118)⟩,⟨⟨Z532,Z3944,Z532,Z532⟩,Z1416,Z2263,Z3298⟩,⟨⟨(R u7 Z697 7),Z4022,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1576,Z2393,Z3472⟩⟩,⟨⟨⟨Z88,Z3716,Z88,Z88⟩,⟨Z1002,(R (R Z4142 u48 48) u117 117),Z1002,Z1002⟩,(R (R (R Z1904 u69 69) u97 97) u117 117),(R Z2698 u115 115)⟩,⟨⟨(R u1 Z379 1),Z3882,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1223 57),(R u57 Z2081 57),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z575,(R Z3964 u48 48),Z575,Z575⟩,Z1468,Z2287,Z3323⟩,⟨⟨(R u71 Z732 71),(R Z4042 u115 115),(R u71 Z732 71),(R u71 Z732 71)⟩,(R u1 Z1655 1),Z2416,Z3515⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3756,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u6 Z1069 6),Z4164,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1958,Z2808⟩,⟨⟨Z437,Z3906,Z437,Z437⟩,Z1306,(R (R Z2167 u105 105) u122 122),(R u54 Z3166 54)⟩,⟨⟨Z619,Z3982,Z619,Z619⟩,(R u32 Z1492 32),Z2334,Z3380⟩,⟨⟨Z845,Z4061,Z845,Z845⟩,Z1751,Z2463,Z3563⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3817,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1120 7),(R u71 Z1999 71),Z2840⟩,⟨⟨Z474,(R Z3928 u115 115),Z474,Z474⟩,(R u32 Z1388 32),(R (R Z2220 u105 105) u123 123),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z656,(R Z4004 u115 115),Z656,Z656⟩,(R Z1530 u96 96),Z2363,Z3432⟩,⟨⟨(R Z924 u27 27),(R Z4105 u48 48),(R Z924 u27 27),(R Z924 u27 27)⟩,(R Z1820 u44 44),(R u114 (R u113 Z2570 113) 114),Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z980,Z4128,Z980,Z980⟩,Z1850,Z2667⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3863,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u32 Z1168 32),Z2059,(R u57 Z2928 57)⟩,⟨⟨(R Z551 u44 44),Z3948,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1428,Z2267,Z3307⟩,⟨⟨(R u7 Z704 7),(R Z4027 u117 117),(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1588 32),Z2398,Z3489⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3722,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1019,(R Z4146 u48 48),Z1019,Z1019⟩,(R u6 Z1920 6),(R u54 Z2755 54)⟩,⟨⟨Z391,Z3886,Z391,Z391⟩,(R u57 Z1235 57),Z2124,(R Z3104 u122 122)⟩,⟨⟨Z579,(R Z3970 u117 117),Z579,Z579⟩,(R (R Z1479 u89 89) u125 125),Z2301,Z3331⟩,⟨⟨(R u32 Z751 32),Z4046,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1698,Z2421,Z3524⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3786,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u54 (R u6 Z1077 6) 54),(R u7 Z1968 7),Z2813⟩,⟨⟨Z446,Z3912,Z446,Z446⟩,(R (R Z1318 u89 89) u122 122),Z2181,Z3200⟩,⟨⟨(R Z628 u69 69),Z3988,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1497 32),Z2339,Z3386⟩,⟨⟨(R Z870 u50 50),Z4080,(R Z870 u50 50),(R Z870 u50 50)⟩,Z1760,Z2469,Z3569⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3826,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1127 7),(R u71 Z2004 71),(R (R Z2855 u115 115) u117 117)⟩,⟨⟨(R Z498 u27 27),Z3932,(R Z498 u27 27),(R Z498 u27 27)⟩,(R u32 Z1392 32),Z2251,Z3247⟩,⟨⟨(R u70 Z668 70),Z4008,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1536 32),Z2368,Z3437⟩,⟨⟨Z952,Z4110,Z952,Z952⟩,(R Z1825 u44 44),Z2613,Z3627⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3691,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z986,(R Z4132 u48 48),Z986,Z986⟩,Z1866,(R u114 Z2686 114)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3873,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u32 Z1181 32),Z2063,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z556,Z3956,Z556,Z556⟩,Z1440,Z2272,(R Z3315 u96 96)⟩,⟨⟨(R u71 Z717 71),Z4031,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1601 32),(R Z2406 u48 48),Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3737,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1028 u5 5),(R Z4156 u115 115),(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u54 (R u6 Z1925 6) 54),(R u54 Z2762 54)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3898,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1272,(R Z2142 u58 58),(R u57 Z3112 57)⟩,⟨⟨Z590,Z3974,Z590,Z590⟩,(R u32 Z1483 32),Z2311,Z3339⟩,⟨⟨(R Z789 u96 96),Z4052,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1730,Z2427,Z3546⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3792,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1095 70),(R u7 Z1976 7),Z2818⟩,⟨⟨Z459,Z3918,Z459,Z459⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R (R Z2193 u44 44) u59 59),(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨⟨(R u6 Z641 6),Z3994,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1513,(R Z2353 u48 48),Z3410⟩,⟨⟨(R u114 Z886 114),(R Z4085 u117 117),(R u114 Z886 114),(R u114 Z886 114)⟩,Z1777,Z2475,Z3591⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3833,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1139 71),(R Z2033 u48 48),(R u54 Z2872 54)⟩,⟨⟨(R u91 Z506 91),Z3936,(R u91 Z506 91),(R u91 Z506 91)⟩,(R Z1399 u27 27),Z2255,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u70 Z676 70),Z4012,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1544 32),Z2374,Z3445⟩,⟨⟨Z960,Z4114,Z960,Z960⟩,Z1832,(R Z2619 u59 59),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3710,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z995,Z4137,Z995,Z995⟩,(R Z1876 u5 5),Z2690⟩,⟨⟨(R u1 Z370 1),Z3877,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1202,(R u57 Z2074 57),Z3095⟩,⟨⟨Z567,Z3960,Z567,Z567⟩,Z1452,Z2276,Z3319⟩,⟨⟨(R u71 Z726 71),Z4037,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R u32 Z1612 32) u64 64),Z2412,Z3509⟩⟩,⟨⟨⟨Z187,Z3749,Z187,Z187⟩,⟨Z1057,(R Z4160 u117 117),Z1057,Z1057⟩,(R u70 Z1944 70),(R u54 (R Z2778 u50 50) 54)⟩,⟨⟨Z428,Z3902,Z428,Z428⟩,(R Z1292 u58 58),Z2161,(R u57 Z3122 57)⟩,⟨⟨(R Z602 u5 5),Z3978,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1487,(R Z2326 u125 125),Z3373⟩,⟨⟨(R u1 Z800 1),(R Z4057 u115 115),(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1741 u97 97),Z2432,Z3557⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3806,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1110,(R u71 Z1991 71),Z2823⟩,⟨⟨Z468,Z3922,Z468,Z468⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),Z2203,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u6 Z648 6),Z3998,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1525,Z2359,Z3417⟩,⟨⟨Z902,Z4089,Z902,Z902⟩,Z1799,Z2484,Z3613⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3840,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1148 71),Z2040,Z2903⟩,⟨⟨(R u91 Z519 91),Z3940,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u91 Z1409 91),Z2259,Z3292⟩,⟨⟨(R u7 Z688 7),Z4016,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u91 Z1571 91),Z2379,Z3462⟩,⟨⟨Z972,Z4119,Z972,Z972⟩,Z1838,Z2653,Z3651⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438848 ok2438848)
