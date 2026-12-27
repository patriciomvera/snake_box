import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2398580 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 206716306915384) (lf 155653) (lf 155653)) (node (lf 125905692598437) (lf 1089543) (lf 125905692598437) (lf 125905692598437)) (lf 5033746499) (lf 14967038111)) (node (node (lf 1695919) (lf 3449251) (lf 1695919) (lf 1695919)) (node (lf 3288703019) (lf 17046757502) (lf 3288703019) (lf 3288703019)) (lf 12175256455500821782594) (lf 134706081112293)) (node (node (lf 711652314142883974) (lf 3244337) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3691405331) (lf 139650057355316) (lf 3691405331) (lf 3691405331)) (lf 8043744303020015894674) (lf 8781713157805590528170)) (node (node (lf 6375612447) (lf 3318163) (lf 6375612447) (lf 6375612447)) (lf 1116998273120764072) (lf 16711885015) (lf 9372026984762366017742))) (node (node (node (lf 303109) (lf 17114816747) (lf 303109) (lf 303109)) (node (lf 88858040197222780681601030) (lf 14227767301) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 46734412128323) (lf 14967054497)) (node (node (lf 3422740499) (lf 3211535) (lf 3422740499) (lf 3422740499)) (node (lf 4228259887) (lf 14630920282) (lf 4228259887) (lf 4228259887)) (lf 7315497029) (lf 61029808136231)) (node (node (lf 84628054252196339615170568) (lf 3277119) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 101716973740197) (lf 128655746220096) (lf 101716973740197) (lf 101716973740197)) (lf 121510599237829) (lf 7584194605)) (node (node (lf 14966841503) (lf 3391851) (lf 14966841503) (lf 14966841503)) (lf 1581213) (lf 12765561280206010400794) (lf 141303419363565))) (node (node (node (lf 79790579942186610048679940) (lf 1720444884026638398) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 89462576903014139050622984) (lf 17046683653) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 5839118407) (lf 1859683)) (node (node (lf 46731190542357) (lf 3522841) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040583343) (lf 105563317338136) (lf 16040583343) (lf 16040583343)) (lf 13893198023) (lf 1071983720075411622)) (node (node (lf 1270031589472165906) (lf 3424585) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 1515577) (lf 131955757547606) (lf 1515577) (lf 1515577)) (lf 47834326425623) (lf 62129856929839)) (node (node (lf 3422855203) (lf 3359091) (lf 3422855203) (lf 3422855203)) (lf 12953575599) (lf 9224371956933029609626) (lf 9445818464107210014896))) (node (node (node (lf 253969) (lf 17249067201) (lf 253969) (lf 253969)) (node (lf 8560118009301034123400) (lf 14228185172) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5973352519) (lf 15504007331)) (node (node (lf 7822230220957683957892) (lf 3162407) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751783081) (lf 125355600674856) (lf 106114751783081) (lf 106114751783081)) (lf 5704933443) (lf 1925227)) (node (node (lf 6241394717) (lf 3539285) (lf 6241394717) (lf 6241394717)) (node (lf 66524279119897) (lf 136354877866086) (lf 66524279119897) (lf 66524279119897)) (lf 999917878962077846) (lf 132507192090855)) (node (node (lf 55528088969251) (lf 3375485) (lf 55528088969251) (lf 55528088969251)) (lf 12953575609) (lf 1826911) (lf 1859795)))) (node (node (node (node (lf 1335429) (lf 136905641238745) (lf 1335429) (lf 1335429)) (node (lf 8412490009117514285188) (lf 1089553) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 13624713411) (lf 140202699612375)) (node (node (lf 270353) (lf 3383707) (lf 270353) (lf 270353)) (node (lf 11879686315) (lf 11275477032) (lf 11879686315) (lf 11879686315)) (lf 129206509461699) (lf 134705812644005)) (node (node (lf 963857191810515078) (lf 3391797) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12148170899) (lf 14630469686) (lf 12148170899) (lf 12148170899)) (lf 51132995625029) (lf 1941613)) (node (node (lf 4228112407) (lf 3391845) (lf 4228112407) (lf 4228112407)) (lf 1564843) (lf 14564368537) (lf 9372026984762097385646))) (node (node (node (lf 1351813) (lf 2056427) (lf 1351813) (lf 1351813)) (node (lf 127004935774371) (lf 14630469637) (lf 127004935774371) (lf 127004935774371)) (lf 6778626117) (lf 14832836817)) (node (node (lf 10403111059) (lf 3326223) (lf 10403111059) (lf 10403111059)) (node (lf 4228243495) (lf 15436226662) (lf 4228243495) (lf 4228243495)) (lf 6376005711) (lf 1612349146650951718)) (node (node (lf 101715094462613) (lf 3440961) (lf 101715094462613) (lf 101715094462613)) (node (lf 101716973625493) (lf 117661971955796) (lf 101716973625493) (lf 101716973625493)) (lf 121510330671253) (lf 132507057873125)) (node (node (lf 35736342732825) (lf 3342701) (lf 35736342732825) (lf 35736342732825)) (lf 12953493661) (lf 138003676373211) (lf 132507192074449))) (node (node (node (lf 368657) (lf 141304358756543) (lf 368657) (lf 368657)) (node (lf 10920724719606218145800) (lf 1187975) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 56630687948871) (lf 6778806307)) (node (node (lf 83418980732527781374738436) (lf 3277083) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62125695688745) (lf 125354526933016) (lf 62125695688745) (lf 62125695688745)) (lf 16040714439) (lf 136905372803303)) (node (node (lf 120407060603027) (lf 3162443) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524279136309) (lf 126458467762266) (lf 66524279136309) (lf 66524279136309)) (lf 12617969311018801217558) (lf 69826572574799)) (node (node (lf 6644097059) (lf 3506547) (lf 6644097059) (lf 6644097059)) (lf 140200686117023) (lf 6241869909) (lf 9445818463007429755056))) (node (node (node (lf 385055) (lf 17248952513) (lf 385055) (lf 385055)) (node (lf 1342130966160048171) (lf 14630838362) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 12101460473105837752328) (lf 1876069)) (node (node (lf 47830433718291) (lf 3375401) (lf 47830433718291) (lf 47830433718291)) (node (lf 132503030833321) (lf 136350717116456) (lf 132503030833321) (lf 132503030833321)) (lf 5839151123) (lf 13355938164705535475754)) (node (node (lf 10537361557) (lf 3473751) (lf 10537361557) (lf 10537361557)) (node (lf 66524279021593) (lf 139653681234026) (lf 66524279021593) (lf 66524279021593)) (lf 66526426882133) (lf 140203907735783)) (node (node (lf 55528894308389) (lf 3473789) (lf 55528894308389) (lf 55528894308389)) (lf 141300197744817) (lf 69825364451407) (lf 16712114405)))) (node (node (node (node (lf 1597575) (lf 141303956185273) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 11274616837) (lf 1368103) (lf 1368103)) (lf 14161600707) (lf 140202699579599)) (node (node (lf 1319057) (lf 3293449) (lf 1319057) (lf 1319057)) (node (lf 11879686309) (lf 1187894) (lf 11879686309) (lf 11879686309)) (lf 128656686538946) (lf 9003074085041039229092)) (node (node (lf 18143619768329) (lf 3522869) (lf 18143619768329) (lf 18143619768329)) (node (lf 31339638579237) (lf 16107044918) (lf 31339638579237) (lf 31339638579237)) (lf 51132995510293) (lf 7315742821)) (node (node (lf 10805829783) (lf 3539301) (lf 10805829783) (lf 10805829783)) (lf 1400987) (lf 1794139) (lf 62129856946225))) (node (node (node (lf 188423) (lf 3113052) (lf 188423) (lf 188423)) (node (lf 1035920284480454790) (lf 15435874309) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 125908377182403) (lf 14832771233)) (node (node (lf 7748434236364146507923) (lf 3211543) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702695) (lf 16107315312) (lf 11879702695) (lf 11879702695)) (lf 7449731147) (lf 131407277777095)) (node (node (lf 6789122479188201341064) (lf 3547567) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 34638307680295) (lf 128657088397396) (lf 34638307680295) (lf 34638307680295)) (lf 9003002018649834406036) (lf 131957302051044)) (node (node (lf 10805829785) (lf 3342703) (lf 10805829785) (lf 10805829785)) (lf 35738356211743) (lf 121510733373595) (lf 132507057856689))) (node (node (node (lf 630813) (lf 1153061709118423230) (lf 630813) (lf 630813)) (node (lf 97318121824393) (lf 11275395112) (lf 97318121824393) (lf 97318121824393)) (lf 127008023044291) (lf 7181459523)) (node (node (lf 117108525670547) (lf 3244321) (lf 117108525670547) (lf 117108525670547)) (node (lf 62126769446957) (lf 136349643374616) (lf 62126769446957) (lf 62126769446957)) (lf 7583965263) (lf 132506789388457)) (node (node (lf 14698143899) (lf 3178833) (lf 14698143899) (lf 14698143899)) (node (lf 31339772715033) (lf 139652607492186) (lf 31339772715033) (lf 31339772715033)) (lf 122610110881991) (lf 61030076833839)) (node (node (lf 11476967587) (lf 3408249) (lf 11476967587) (lf 11476967587)) (lf 1581121) (lf 6241820749) (lf 203416228479026))) (node (node (node (lf 1302673) (lf 3195139) (lf 1302673) (lf 1302673)) (node (lf 129204227498147) (lf 15436144742) (lf 129204227498147) (lf 129204227498147)) (lf 1477229061658411016) (lf 59930162274341)) (node (node (lf 47832446984211) (lf 3506473) (lf 47832446984211) (lf 47832446984211)) (node (lf 8855234388183685070992) (lf 116560312827956) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14698586323) (lf 131407546245323)) (node (node (lf 1319069) (lf 3391835) (lf 1319069) (lf 1319069)) (lf 101716973658265) (lf 66526426882073) (lf 140203907735727)) (node (node (lf 88255274414894044026257412) (lf 3383707) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 17248559265) (lf 12913148743045081579550) (lf 16443547829)))) (node (node (node (node (lf 873787397950718084) (lf 1153058410180968632) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628003282983) (lf 442373) (lf 56628003282983) (lf 56628003282983)) (lf 8338874188302428700867) (lf 14967087313)) (node (node (lf 1543675923) (lf 3260685) (lf 1543675923) (lf 1543675923)) (node (lf 15906218149) (lf 14228267092) (lf 15906218149) (lf 15906218149)) (lf 5436448837) (lf 9003074085041038983332)) (node (node (lf 18143619751945) (lf 3473719) (lf 18143619751945) (lf 18143619751945)) (node (lf 1387139475112869908) (lf 117660629778496) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 12544200348022960848916) (lf 7584194661)) (node (node (lf 12819095707) (lf 3457383) (lf 12819095707) (lf 12819095707)) (lf 12013887643) (lf 51133398212635) (lf 13577312605488510795824))) (node (node (node (lf 1237127) (lf 69826438225983) (lf 1237127) (lf 1237127)) (node (lf 26940786663461) (lf 16107044869) (lf 26940786663461) (lf 26940786663461)) (lf 125358554259588) (lf 1153043565163249824)) (node (node (lf 46730922074131) (lf 3408153) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819226795) (lf 17046839422) (lf 12819226795) (lf 12819226795)) (lf 14027448523) (lf 1071984270166999206)) (node (node (lf 7969822190145161576584) (lf 3162439) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11437260579666835947558) (lf 119861129461846) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 1761367) (lf 1957999)) (node (node (lf 12953329817) (lf 3457393) (lf 12953329817) (lf 12953329817)) (lf 69823216672815) (lf 120410684874907) (lf 141303419314385))) (node (node (node (lf 1286277) (lf 17249067257) (lf 1286277) (lf 1286277)) (node (lf 6789194545579406164104) (lf 1105974) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1035945575865442438) (lf 15369789635)) (node (node (lf 117110136316053) (lf 3178789) (lf 117110136316053) (lf 117110136316053)) (node (lf 91882494649641645491191824) (lf 105564391079976) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 131955422773392) (lf 1080992019110461608)) (node (node (lf 2214830107) (lf 3391829) (lf 2214830107) (lf 2214830107)) (node (lf 35737953542169) (lf 136354743648356) (lf 35737953542169) (lf 35737953542169)) (lf 122609976533143) (lf 69826438291503)) (node (node (lf 12013887651) (lf 3506553) (lf 12013887651) (lf 12013887651)) (lf 1441187619047669792) (lf 14832853149) (lf 2007219))) (node (node (node (lf 1433735) (lf 3293443) (lf 1433735) (lf 1433735)) (node (lf 15772016811) (lf 16107233392) (lf 15772016811) (lf 15772016811)) (lf 58829979623499) (lf 13134568224772871192612)) (node (node (lf 84023517546408279781031942) (lf 3244331) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3691421747) (lf 126455917625396) (lf 3691421747) (lf 3691421747)) (lf 14430134467) (lf 131407411962027)) (node (node (lf 1810589) (lf 3195229) (lf 1810589) (lf 1810589)) (lf 136902151184553) (lf 8120901657) (lf 140203773485263)) (node (node (lf 125905424130211) (lf 3506559) (lf 125905424130211) (lf 125905424130211)) (lf 4765294659) (lf 17114587355) (lf 25233924184))))) (node (node (node (node (node (lf 548869) (lf 141303956283625) (lf 548869) (lf 548869)) (node (lf 125906229469349) (lf 1106053) (lf 125906229469349) (lf 125906229469349)) (lf 6644392003) (lf 17114587343)) (node (node (lf 927837191354318982) (lf 3482023) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288703013) (lf 10200743953) (lf 3288703013) (lf 3288703013)) (lf 12175328513094859710530) (lf 130307766132933)) (node (node (lf 7895918115861830975622) (lf 3309873) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11289650596080848748562) (lf 12885426230) (lf 11289650596080848748562) (lf 11289650596080848748562)) (lf 1744981) (lf 9224444023324234301610)) (node (node (lf 2080595991) (lf 3342687) (lf 2080595991) (lf 2080595991)) (lf 1116998273120764056) (lf 14564384921) (lf 9372026984762366017710))) (node (node (node (lf 565253) (lf 17114816731) (lf 565253) (lf 565253)) (node (lf 88859811084653856798556166) (lf 14228168788) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 55530505150531) (lf 17248805073)) (node (node (lf 10134659219) (lf 3244303) (lf 10134659219) (lf 10134659219)) (node (lf 7449485359) (lf 15301640209) (lf 7449485359) (lf 7449485359)) (lf 7315628109) (lf 1612349146651181126)) (node (node (lf 84628054252200188107210760) (lf 3350935) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 101716973740181) (lf 131954281152576) (lf 101716973740181) (lf 101716973740181)) (lf 134705007239381) (lf 7315693645)) (node (node (lf 8191210140627843104918) (lf 3441003) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1482925) (lf 12765570287405265141786) (lf 132507192107217))) (node (node (node (lf 684626317392527492) (lf 1720444884026638398) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10920724719606218145828) (lf 17046741118) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 6912860231) (lf 6913040483)) (node (node (lf 46732801155093) (lf 3162395) (lf 46732801155093) (lf 46732801155093)) (node (lf 8781505959783715651750) (lf 116558433779736) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14966972619) (lf 132506789404901)) (node (node (lf 10671595675) (lf 3457353) (lf 10671595675) (lf 10671595675)) (node (lf 35737953558581) (lf 136353804124246) (lf 35737953558581) (lf 35737953558581)) (lf 52232641372183) (lf 69826572574823)) (node (node (lf 6644080675) (lf 3391859) (lf 6644080675) (lf 6644080675)) (lf 12953575583) (lf 9224362949183415074970) (lf 8892402629997261095088))) (node (node (node (lf 385041) (lf 17249018097) (lf 385041) (lf 385041)) (node (lf 8560118009301034107016) (lf 14362001415) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5973352517) (lf 15772442819)) (node (node (lf 7822230220957885309060) (lf 3211559) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132503030849705) (lf 126455112319016) (lf 132503030849705) (lf 132503030849705)) (lf 5704933395) (lf 61030211084387)) (node (node (lf 6241361941) (lf 3359063) (lf 6241361941) (lf 6241361941)) (node (lf 35737953443865) (lf 139653412798566) (lf 35737953443865) (lf 35737953443865)) (lf 999917328870719638) (lf 140203907735787)) (node (node (lf 55528894275619) (lf 3391869) (lf 55528894275619) (lf 55528894275619)) (lf 106115691389089) (lf 52232909938767) (lf 1859763)))) (node (node (node (node (lf 1597573) (lf 136905641238713) (lf 1597573) (lf 1597573)) (node (lf 8412526037914533249156) (lf 1187973) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 14161584323) (lf 122610245099679)) (node (node (lf 401425) (lf 3178761) (lf 401425) (lf 401425)) (node (lf 11611234469) (lf 12080021521) (lf 11611234469) (lf 11611234469)) (lf 129207314800843) (lf 128108474179749)) (node (node (lf 1253401) (lf 3424565) (lf 1253401) (lf 1253401)) (node (lf 1466531) (lf 15301640246) (lf 1466531) (lf 1466531)) (lf 51132995624981) (lf 62129722712165)) (node (node (lf 6375596055) (lf 3424613) (lf 6375596055) (lf 6375596055)) (lf 1564827) (lf 136903762026649) (lf 9372022478413690945710))) (node (node (node (lf 1613957) (lf 2056411) (lf 1613957) (lf 1613957)) (node (lf 127005338443943) (lf 14630821978) (lf 127005338443943) (lf 127005338443943)) (lf 6778691653) (lf 17248788697)) (node (node (lf 12013723795) (lf 3195157) (lf 12013723795) (lf 12013723795)) (node (lf 7449468967) (lf 15704342545) (lf 7449468967) (lf 7449468967)) (lf 7449747535) (lf 13208364209366475784230)) (node (node (lf 101715631349911) (lf 3473729) (lf 101715631349911) (lf 101715631349911)) (node (lf 9002839869819446395028) (lf 119860995244116) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 134704470204565) (lf 132507057873069)) (node (node (lf 10625473221738958618640) (lf 3162479) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 105565197271196) (lf 122610379350171) (lf 141303419363537))) (node (node (node (lf 630801) (lf 140203773386943) (lf 630801) (lf 630801)) (node (lf 10920724719606218129416) (lf 10200743943) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 98531217821735768159698950) (lf 7181492323)) (node (node (lf 83418980840616371454885892) (lf 3490077) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 62126769446959) (lf 126454038577176) (lf 62126769446959) (lf 62126769446959)) (lf 16040845519) (lf 132506789404841)) (node (node (lf 14698127515) (lf 3195211) (lf 14698127515) (lf 14698127515)) (node (lf 35737953558569) (lf 128657491050586) (lf 35737953558569) (lf 35737953558569)) (lf 12617996333166656798742) (lf 69826572574767)) (node (node (lf 3422904355) (lf 3539315) (lf 3422904355) (lf 3422904355)) (lf 17114325167) (lf 51133398294557) (lf 811091))) (node (node (node (lf 647199) (lf 1157564758855909568) (lf 647199) (lf 647199)) (node (lf 11745468587) (lf 15301640199) (lf 11745468587) (lf 11745468587)) (lf 1477224662940811272) (lf 59930162520133)) (node (node (lf 30238650343447) (lf 3408169) (lf 30238650343447) (lf 30238650343447)) (node (lf 132504104607917) (lf 139649252048936) (lf 132504104607917) (lf 132504104607917)) (lf 6107586627) (lf 13355929156955920744490)) (node (node (lf 1286299) (lf 3490135) (lf 1286299) (lf 1286299)) (node (lf 106115288703145) (lf 136355548954736) (lf 106115288703145) (lf 106115288703145)) (lf 48934106603545) (lf 132507192058063)) (node (node (lf 55528894341157) (lf 3506557) (lf 55528894341157) (lf 55528894341157)) (lf 141300197744801) (lf 69825364451359) (lf 16712114389)))) (node (node (node (node (lf 1335443) (lf 141303956054201) (lf 1335443) (lf 1335443)) (node (lf 30239321546787) (lf 11275378728) (lf 30239321546787) (lf 30239321546787)) (lf 15235342531) (lf 140202699579551)) (node (node (lf 1450129) (lf 3178765) (lf 1450129) (lf 1450129)) (node (lf 1450157) (lf 12885426193) (lf 1450157) (lf 1450157)) (lf 128657491869899) (lf 8707908163813707907236)) (node (node (lf 31338296188951) (lf 3359031) (lf 31338296188951) (lf 31338296188951)) (node (lf 29140480991253) (lf 16643981366) (lf 29140480991253) (lf 29140480991253)) (lf 12544200349672429731908) (lf 59930565189677)) (node (node (lf 12819112095) (lf 3359079) (lf 12819112095) (lf 12819112095)) (lf 12819259563) (lf 52233044189267) (lf 1657386792662171728))) (node (node (node (lf 319495) (lf 25502253148) (lf 319495) (lf 319495)) (node (lf 1035923583082487942) (lf 15436128358) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 116561454579844) (lf 17248788641)) (node (node (lf 1220629) (lf 3227927) (lf 1220629) (lf 1220629)) (node (lf 12819243183) (lf 16643981329) (lf 12819243183) (lf 12819243183)) (lf 6375989319) (lf 128108608413863)) (node (node (lf 7969714099905612644488) (lf 3359043) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 34638307680279) (lf 131955623329876) (lf 34638307680279) (lf 34638307680279)) (lf 9002984002601856041108) (lf 131957302050988)) (node (node (lf 12953329823) (lf 3375473) (lf 12953329823) (lf 12953329823)) (lf 69823350956087) (lf 122610245066955) (lf 141303419347153))) (node (node (node (lf 9887797121271134814212) (lf 1153061708313116862) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716705222821) (lf 12080021511) (lf 101716705222821) (lf 101716705222821)) (lf 127008023109831) (lf 7181459491)) (node (node (lf 117110136283283) (lf 3277089) (lf 117110136283283) (lf 117110136283283)) (node (lf 62126769446953) (lf 139648178307096) (lf 62126769446953) (lf 62126769446953)) (lf 7583965261) (lf 136904835899561)) (node (node (lf 14698111123) (lf 3211601) (lf 14698111123) (lf 14698111123)) (node (lf 66524279136297) (lf 126459138850916) (lf 66524279136297) (lf 66524279136297)) (lf 122609976631495) (lf 69826438324303)) (node (node (lf 12013838499) (lf 3424633) (lf 12013838499) (lf 12013838499)) (lf 35738356162593) (lf 6241820701) (lf 2056437))) (node (node (node (lf 1433745) (lf 3219847) (lf 1433745) (lf 1433745)) (node (lf 15772000427) (lf 15704342535) (lf 15772000427) (lf 15772000427)) (lf 1663051) (lf 1603340847750594628)) (node (node (lf 47832447049751) (lf 3522857) (lf 47832447049751) (lf 47832447049751)) (node (lf 8855301943827497320592) (lf 117659824472116) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14295916739) (lf 131407546245291)) (node (node (lf 14832378013) (lf 3440987) (lf 14832378013) (lf 14832378013)) (lf 136901614280873) (lf 8120901717) (lf 140203773485287)) (node (node (lf 88255274414894044227608580) (lf 3408255) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 106115288670369) (lf 12913288357382577569822) (lf 16443416757)))) (node (node (node (node (lf 1089541) (lf 1153058410180837560) (lf 1089541) (lf 1089541)) (node (lf 56628540153895) (lf 1089590) (lf 56628540153895) (lf 56628540153895)) (lf 1613893) (lf 17248805085)) (node (node (lf 1812111379) (lf 3293453) (lf 1812111379) (lf 1812111379)) (node (lf 1941677) (lf 14362001425) (lf 1941677) (lf 1941677)) (lf 6241787981) (lf 1892455)) (node (node (lf 48930482233365) (lf 3506487) (lf 48930482233365) (lf 48930482233365)) (node (lf 11363446580124630417428) (lf 119859653066816) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 12544200349672429617172) (lf 62129722662989)) (node (node (lf 14966579355) (lf 3506535) (lf 14966579355) (lf 14966579355)) (lf 1126004372394033306) (lf 52232909905995) (lf 1657386792661942320))) (node (node (node (lf 1368199) (lf 210015244632158) (lf 1368199) (lf 1368199)) (node (lf 31339370061863) (lf 16107217008) (lf 31339370061863) (lf 31339370061863)) (lf 1630279) (lf 1153043565163184288)) (node (node (lf 29139004465171) (lf 3424537) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040452267) (lf 92369177608216) (lf 16040452267) (lf 16040452267)) (lf 14027448519) (lf 8781695141208057757862)) (node (node (lf 7969822190145161560200) (lf 3227975) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11437260579666835947542) (lf 125358687682646) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 52232775721031) (lf 62129856929895)) (node (node (lf 7084274890716363292816) (lf 3482023) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 69823216672799) (lf 9224371956933029675210) (lf 141303419314353))) (node (node (node (lf 1417349) (lf 141304358969537) (lf 1417349) (lf 1417349)) (node (lf 8560118009301034123428) (lf 12885426183) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5436399685) (lf 15369789603)) (node (node (lf 117110136348821) (lf 3195173) (lf 117110136348821) (lf 117110136348821)) (node (lf 91882494649641645356941328) (lf 116559507521576) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 1728595) (lf 1117020816129425576)) (node (node (lf 1946378261) (lf 3424597) (lf 1946378261) (lf 1946378261)) (node (lf 66524816023605) (lf 139653278580836) (lf 66524816023605) (lf 66524816023605)) (lf 999917878962176198) (lf 110620845065368920025317422)) (node (node (lf 8338730055520019054755) (lf 3539321) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1441187619047604256) (lf 121510733455517) (lf 2056419))) (node (node (node (lf 1695879) (lf 3326211) (lf 1695879) (lf 1695879)) (node (lf 15771984035) (lf 16643981319) (lf 15771984035) (lf 15771984035)) (lf 50033081278531) (lf 1603340847750348836)) (node (node (lf 118207768879251) (lf 3309867) (lf 118207768879251) (lf 118207768879251)) (node (lf 3557187619) (lf 128654940913716) (lf 3557187619) (lf 3557187619)) (lf 14430134419) (lf 131407411765419)) (node (node (lf 1302559) (lf 3277149) (lf 1302559) (lf 1302559)) (lf 136902151184537) (lf 14564384981) (lf 140203773485231)) (node (node (lf 125905692565667) (lf 3539327) (lf 125905692565667) (lf 125905692565667)) (lf 5033730115) (lf 14967070879) (lf 25233924152))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 141303956283609) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229502117) (lf 139269) (lf 125906229502117) (lf 125906229502117)) (lf 97322144410151951708749891) (lf 17114587295)) (node (node (lf 1187857) (lf 3514795) (lf 1187857) (lf 1187857)) (node (lf 7315267629) (lf 10201735192) (lf 7315267629) (lf 7315267629)) (lf 12175328519692063703115) (lf 130307766132901)) (node (node (lf 963853893275631750) (lf 3195187) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1482931) (lf 14227767350) (lf 1482931) (lf 1482931)) (lf 51133264076883) (lf 9224435015574619766954)) (node (node (lf 4228112411) (lf 3514795) (lf 4228112411) (lf 4228112411)) (lf 1116998273120665752) (lf 136903762043033) (lf 8855513644349823500462))) (node (node (node (lf 1122437) (lf 2089211) (lf 1122437) (lf 1122437)) (node (lf 88859811120685952352403462) (lf 14362001413) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 55531042021443) (lf 14966988961)) (node (node (lf 10403094675) (lf 3260687) (lf 10403094675) (lf 10403094675)) (node (lf 3154468903) (lf 15302008932) (lf 3154468903) (lf 3154468903)) (lf 1695823) (lf 1612349146651181094)) (node (node (lf 84628054252200188107194376) (lf 3375425) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416622757) (lf 136352327729216) (lf 12416622757) (lf 12416622757)) (lf 119311307415701) (lf 7315693613)) (node (node (lf 1318945) (lf 3457387) (lf 1318945) (lf 1318945)) (lf 1482909) (lf 122610379350227) (lf 132507192107185))) (node (node (node (lf 756683911430455428) (lf 141304358887647) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 10920688686960707141640) (lf 1187847) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 6912925767) (lf 7181475939)) (node (node (lf 46732801187861) (lf 3195163) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 117657945423896) (lf 1450033) (lf 1450033)) (lf 16040714443) (lf 136904835916005)) (node (node (lf 120407194837147) (lf 3490121) (lf 120407194837147) (lf 120407194837147)) (node (lf 31339772813353) (lf 139652339056726) (lf 31339772813353) (lf 31339772813353)) (lf 12617996333166656897094) (lf 62129856897103)) (node (node (lf 2886000675) (lf 3424627) (lf 2886000675) (lf 2886000675)) (lf 17114341567) (lf 9224371956382669815962) (lf 9445818464107209818288))) (node (node (node (lf 647185) (lf 141303956250817) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 14362402902) (lf 1400875) (lf 1400875)) (lf 5973254153) (lf 15772442787)) (node (node (lf 1237015) (lf 3227943) (lf 1237015) (lf 1237015)) (node (lf 132504104607919) (lf 128654135607336) (lf 132504104607919) (lf 132504104607919)) (lf 6107619411) (lf 61030211084363)) (node (node (lf 10478164982626875818004) (lf 3408215) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 66524816023593) (lf 131957099724906) (lf 66524816023593) (lf 66524816023593)) (lf 1777753) (lf 132507192090831)) (node (node (lf 29140078370853) (lf 3416479) (lf 29140078370853) (lf 29140078370853)) (lf 141300197744825) (lf 69825364451415) (lf 1728691)))) (node (node (node (node (lf 1204359) (lf 136905641107641) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 10200743941) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 15235326147) (lf 140202699612367)) (node (node (lf 663569) (lf 3211529) (lf 663569) (lf 663569)) (node (lf 1417387) (lf 12080783412) (lf 1417387) (lf 1417387)) (lf 129207314768067) (lf 130307497435301)) (node (node (lf 18143619768341) (lf 3473717) (lf 18143619768341) (lf 18143619768341)) (node (lf 1466515) (lf 15435874358) (lf 1466515) (lf 1466515)) (lf 46734814781461) (lf 7584194667)) (node (node (lf 6375858207) (lf 3457381) (lf 6375858207) (lf 6375858207)) (lf 1466539) (lf 16711884953) (lf 1974385))) (node (node (node (lf 1105927) (lf 25502253148) (lf 1105927) (lf 1105927)) (node (lf 127005338427555) (lf 15301640197) (lf 127005338427555) (lf 127005338427555)) (lf 55531042086981) (lf 14832836769)) (node (node (lf 14161207443) (lf 3227925) (lf 14161207443) (lf 14161207443)) (node (lf 7449600047) (lf 15704662122) (lf 7449600047) (lf 7449600047)) (lf 5302214727) (lf 131407277777123)) (node (node (lf 119309428007063) (lf 3506497) (lf 119309428007063) (lf 119309428007063)) (node (lf 34638441930791) (lf 125358553464916) (lf 34638441930791) (lf 34638441930791)) (lf 9003002018649834406084) (lf 130307900350637)) (node (node (lf 10625612834976808796176) (lf 3285391) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 1564735) (lf 121510733439179) (lf 141303419347177))) (node (node (node (lf 237573) (lf 1153061709118554334) (lf 237573) (lf 237573)) (node (lf 101716168335525) (lf 10201653272) (lf 101716168335525) (lf 101716168335525)) (lf 118211393151171) (lf 6913024067)) (node (node (lf 99516071190675) (lf 3178785) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737416605737) (lf 128653061865496) (lf 35737416605737) (lf 35737416605737)) (lf 8781650092566125297862) (lf 136904835915945)) (node (node (lf 10671579283) (lf 3244363) (lf 10671579283) (lf 10671579283)) (node (lf 35737953558553) (lf 131956025983066) (lf 35737953558553) (lf 35737953558553)) (lf 12617996332616565440534) (lf 69826438324327)) (node (node (lf 87650737709102135901454371) (lf 3252619) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 17114325151) (lf 6241869901) (lf 811059))) (node (node (node (lf 647215) (lf 3162371) (lf 647215) (lf 647215)) (node (lf 129204361732267) (lf 15301927012) (lf 129204361732267) (lf 129204361732267)) (lf 1477229060987322376) (lf 59930162520101)) (node (node (lf 47830836387863) (lf 3424553) (lf 47830836387863) (lf 47830836387863)) (node (lf 132504104607913) (lf 12080037940) (lf 132504104607913) (lf 132504104607913)) (lf 6107586579) (lf 13355938164155175485482)) (node (node (lf 14832345243) (lf 3539287) (lf 14832345243) (lf 14832345243)) (node (lf 106115288703129) (lf 139654083887216) (lf 106115288703129) (lf 106115288703129)) (lf 8120901719) (lf 132507192058031)) (node (node (lf 88253503491431971867082756) (lf 3539325) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12953526433) (lf 69825364418639) (lf 16712114357)))) (node (node (node (node (lf 1597587) (lf 136904835801273) (lf 1597587) (lf 1597587)) (node (lf 56627600613411) (lf 12080021509) (lf 56627600613411) (lf 56627600613411)) (lf 14161633475) (lf 9371950412022486253726)) (node (node (lf 1712273) (lf 3195149) (lf 1712273) (lf 1712273)) (node (lf 15906250925) (lf 12886089792) (lf 15906250925) (lf 15906250925)) (lf 5167996997) (lf 9003056068993060733092)) (node (node (lf 48930482233367) (lf 3408183) (lf 48930482233367) (lf 48930482233367)) (node (lf 11363446580124630417428) (lf 17046683702) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 12544200349672429731860) (lf 7315742797)) (node (node (lf 14966595743) (lf 3408231) (lf 14966595743) (lf 14966595743)) (lf 12819259547) (lf 52233044189259) (lf 1657386792662171696))) (node (node (node (lf 581639) (lf 25502253148) (lf 581639) (lf 581639)) (node (lf 1035923583015338118) (lf 15704342533) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 125357547602052) (lf 1153043565163249872)) (node (node (lf 15944596496403) (lf 3277079) (lf 15944596496403) (lf 15944596496403)) (node (lf 16040468655) (lf 16644186232) (lf 16040468655) (lf 16040468655)) (lf 7449731143) (lf 131407143297191)) (node (node (lf 7969822190145161576596) (lf 3391811) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 30239992635415) (lf 136353669906516) (lf 30239992635415) (lf 30239992635415)) (lf 9003002017000365523092) (lf 130307833233580)) (node (node (lf 10805813401) (lf 3408241) (lf 10805813401) (lf 10805813401)) (lf 69823350956079) (lf 122610245066907) (lf 141303419347121))) (node (node (node (lf 1286289) (lf 1148555359906676926) (lf 1286289) (lf 1286289)) (node (lf 128105521160357) (lf 12080701492) (lf 128105521160357) (lf 128105521160357)) (lf 963883583311200390) (lf 15504023779)) (node (node (lf 99516339658901) (lf 3359011) (lf 99516339658901) (lf 99516339658901)) (node (lf 91880723694654925561987088) (lf 98967321215016) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 12396716465226540220432) (lf 136905372803241)) (node (node (lf 981871590655615122) (lf 3342673) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524279136281) (lf 128658162139236) (lf 66524279136281) (lf 66524279136281)) (lf 122609976631447) (lf 69826438324271)) (node (node (lf 11476983971) (lf 3449251) (lf 11476983971) (lf 11476983971)) (lf 11806208975238511067168) (lf 12839352759550854397980) (lf 2007267))) (node (node (node (lf 1695889) (lf 3227907) (lf 1695889) (lf 1695889)) (node (lf 11745452195) (lf 15704580202) (lf 11745452195) (lf 11745452195)) (lf 50033081294923) (lf 1603340847750594596)) (node (node (lf 84022336846697872777953286) (lf 3162411) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8855301943827363070096) (lf 119858847760436) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 14295916691) (lf 130307900137643)) (node (node (lf 1286293) (lf 3490139) (lf 1286293) (lf 1286293)) (lf 136901614280857) (lf 5973385241) (lf 131407411994831)) (node (node (lf 95119098552483) (lf 3441023) (lf 95119098552483) (lf 95119098552483)) (lf 9445602264933327044768) (lf 14967070935) (lf 1117027413064843444)))) (node (node (node (node (lf 73733) (lf 1121530463204868280) (lf 73733) (lf 73733)) (node (lf 56628540137507) (lf 12885426181) (lf 56628540137507) (lf 56628540137507)) (lf 5704818755) (lf 14967054545)) (node (node (lf 3422724115) (lf 3326221) (lf 3422724115) (lf 3422724115)) (node (lf 1433647) (lf 14362484822) (lf 1433647) (lf 1433647)) (lf 7315529805) (lf 61029808365607)) (node (node (lf 84628054144109948558278664) (lf 3522871) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1387137825643986964) (lf 125357211287616) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 119311307530437) (lf 62129722662957)) (node (node (lf 12819095703) (lf 3539303) (lf 12819095703) (lf 12819095703)) (lf 1581237) (lf 12765570287955625001034) (lf 1657386792527724592))) (node (node (node (lf 1630343) (lf 210015244632126) (lf 1630343) (lf 1630343)) (node (lf 26940786663433) (lf 16643981317) (lf 26940786663433) (lf 26940786663433)) (lf 5839052867) (lf 1153043564894748832)) (node (node (lf 46732801122323) (lf 3473689) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226791) (lf 98966247473176) (lf 12819226791) (lf 12819226791)) (lf 14966989007) (lf 1044962122311188646)) (node (node (lf 1269787) (lf 3375433) (lf 1269787) (lf 1269787)) (node (lf 11437233557518980268054) (lf 126458199326806) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 52232775720983) (lf 69826572574827)) (node (node (lf 1335331) (lf 3506545) (lf 1335331) (lf 1335331)) (lf 11732417495893667069982) (lf 8191345281055680184474) (lf 132506789224625))) (node (node (node (lf 1417373) (lf 17249067249) (lf 1417373) (lf 1417373)) (node (lf 8560081976655523119240) (lf 12886007872) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5973270597) (lf 15772475619)) (node (node (lf 6641530511650192507012) (lf 3227941) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 97318524526761) (lf 117659019165736) (lf 97318524526761) (lf 97318524526761)) (lf 5839167571) (lf 1117024664621465768)) (node (node (lf 6241361947) (lf 3473749) (lf 6241361947) (lf 6241361947)) (node (lf 31339638497305) (lf 128658296356966) (lf 31339638497305) (lf 31339638497305)) (lf 999917878962176150) (lf 110621361578709332567638062)) (node (node (lf 1351717) (lf 3187075) (lf 1351717) (lf 1351717)) (lf 11806208975238511067168) (lf 14832803997) (lf 2056403))) (node (node (node (lf 1433759) (lf 3350935) (lf 1433759) (lf 1433759)) (node (lf 1053937981860438178) (lf 16644104312) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 58829979639883) (lf 128108474425541)) (node (node (lf 118208171548823) (lf 3178801) (lf 118208171548823) (lf 118208171548823)) (node (lf 3557187603) (lf 131953475846196) (lf 3557187603) (lf 3557187603)) (lf 14698569923) (lf 9224444023324234498250)) (node (node (lf 2214846487) (lf 3162463) (lf 2214846487) (lf 2214846487)) (lf 136901614182553) (lf 136903762043093) (lf 140203773452495)) (node (node (lf 125906229436579) (lf 57349) (lf 125906229436579) (lf 125906229436579)) (lf 5570601027) (lf 14967038159) (lf 206716306915384))))) (node (node (node (node (node (lf 1204357) (lf 141303956283577) (lf 1204357) (lf 1204357)) (node (lf 6641602578041397330052) (lf 1187845) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 13356277955) (lf 122610245099727)) (node (node (lf 139273) (lf 3547567) (lf 139273) (lf 139273)) (node (lf 7315234853) (lf 11274616849) (lf 7315234853) (lf 7315234853)) (lf 120410416439491) (lf 134705812644037)) (node (node (lf 963857191877664902) (lf 3375413) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12148170915) (lf 14362001462) (lf 12148170915) (lf 12148170915)) (lf 48933972369429) (lf 9224444022773874507946)) (node (node (lf 6375596059) (lf 3375461) (lf 6375596059) (lf 6375596059)) (lf 1564851) (lf 16711885013) (lf 9372026984762365821102))) (node (node (node (lf 1220741) (lf 16846250203) (lf 1220741) (lf 1220741)) (node (lf 96218610196643) (lf 14362386518) (lf 96218610196643) (lf 96218610196643)) (lf 5704884293) (lf 17248805025)) (node (node (lf 12013707411) (lf 3293455) (lf 12013707411) (lf 12013707411)) (node (lf 4228243499) (lf 15435874321) (lf 4228243499) (lf 4228243499)) (lf 5436465223) (lf 1612345298024710182)) (node (node (lf 88520954929301) (lf 3408193) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416622741) (lf 139650862661696) (lf 12416622741) (lf 12416622741)) (lf 134705007206597) (lf 110016382146554406048989228)) (node (node (lf 35736342749209) (lf 3195245) (lf 35736342749209) (lf 35736342749209)) (lf 12953493677) (lf 122610379350219) (lf 141303419363561))) (node (node (node (lf 237585) (lf 141304358887615) (lf 237585) (lf 237585)) (node (lf 10920724715757726105608) (lf 1105937) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 56630687883331) (lf 6778806339)) (node (node (lf 83417800140907063963435012) (lf 3244315) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737416622121) (lf 119856968712216) (lf 35737416622121) (lf 35737416622121)) (lf 14966972615) (lf 128108608659625)) (node (node (lf 10537361555) (lf 3539273) (lf 10537361555) (lf 10537361555)) (node (lf 31339772813337) (lf 125358956118106) (lf 31339772813337) (lf 31339772813337)) (lf 12617996333166656897046) (lf 62129856897071)) (node (node (lf 3422871587) (lf 3473779) (lf 3422871587) (lf 3422871587)) (lf 140200686117039) (lf 1810525) (lf 9445818464106941382832))) (node (node (node (lf 253959) (lf 17249018049) (lf 253959) (lf 253959)) (node (lf 1342097980676988962) (lf 14630469639) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 1477229061658427460) (lf 8634112179769926238370)) (node (node (lf 30238247673875) (lf 3309863) (lf 30238247673875) (lf 30238247673875)) (node (lf 106114751766697) (lf 131952670539816) (lf 106114751766697) (lf 106114751766697)) (lf 5839151171) (lf 13355938164705535475786)) (node (node (lf 10805813403) (lf 3424599) (lf 10805813403) (lf 10805813403)) (node (lf 66524816023577) (lf 136355146301546) (lf 66524816023577) (lf 66524816023577)) (lf 5973401685) (lf 132507192090799)) (node (node (lf 55528357437477) (lf 3441021) (lf 55528357437477) (lf 55528357437477)) (lf 106115691323553) (lf 52232909938719) (lf 1126034062429536434)))) (node (node (node (node (lf 1335431) (lf 141303956185305) (lf 1335431) (lf 1335431)) (node (lf 8412526040113757855876) (lf 10201636888) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 13624729795) (lf 140202699612319)) (node (node (lf 1187977) (lf 3227913) (lf 1187977) (lf 1187977)) (node (lf 15906218155) (lf 442385) (lf 15906218155) (lf 15906218155)) (lf 119860593516738) (lf 9003074085041039229124)) (node (node (lf 48929945346069) (lf 3506485) (lf 48929945346069) (lf 48929945346069)) (node (lf 1482805) (lf 15704342582) (lf 1482805) (lf 1482805)) (lf 51133264076821) (lf 62129722712141)) (node (node (lf 10805829787) (lf 3506533) (lf 10805829787) (lf 10805829787)) (lf 1466523) (lf 1117012018962530456) (lf 62129856946257))) (node (node (node (lf 73735) (lf 3113068) (lf 73735) (lf 73735)) (node (lf 783718705347707014) (lf 15301910628) (lf 783718705347707014) (lf 783718705347707014)) (lf 97926681115943859833552900) (lf 17248788689)) (node (node (lf 14161240211) (lf 3277077) (lf 14161240211) (lf 14161240211)) (node (lf 11879702699) (lf 16107044881) (lf 11879702699) (lf 11879702699)) (lf 6375989323) (lf 128108608643271)) (node (node (lf 101715631349909) (lf 3522881) (lf 101715631349909) (lf 101715631349909)) (node (lf 34638441930775) (lf 126458065109076) (lf 34638441930775) (lf 34638441930775)) (lf 8117540287063797563540) (lf 132507057823917)) (node (node (lf 10805829789) (lf 3309935) (lf 10805829789) (lf 10805829789)) (lf 35738356211759) (lf 121510733439131) (lf 132507057856721))) (node (node (node (lf 368669) (lf 1153061709118554302) (lf 368669) (lf 368669)) (node (lf 101716705222823) (lf 11274616839) (lf 101716705222823) (lf 101716705222823)) (lf 127007486173379) (lf 6913024035)) (node (node (lf 117108257235091) (lf 3211553) (lf 117108257235091) (lf 117108257235091)) (node (lf 62125695672361) (lf 131951596797976) (lf 62125695672361) (lf 62125695672361)) (lf 1712209) (lf 136905372803301)) (node (node (lf 120407194820755) (lf 3342667) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524816023607) (lf 136354072559706) (lf 66524816023607) (lf 66524816023607)) (lf 119311441748167) (lf 61030076833871)) (node (node (lf 11208532131) (lf 3375481) (lf 11208532131) (lf 11208532131)) (lf 1144019871287591070) (lf 6241869853) (lf 679987))) (node (node (node (lf 9961593105864873607174) (lf 3187075) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11611234467) (lf 15435874311) (lf 11611234467) (lf 11611234467)) (lf 1477229061658427400) (lf 55531981545509)) (node (node (lf 47832447000599) (lf 3457321) (lf 47832447000599) (lf 47832447000599)) (node (lf 7084346957107568115856) (lf 105565196386356) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 14430150867) (lf 131407546245347)) (node (node (lf 10805813397) (lf 3359067) (lf 10805813397) (lf 10805813397)) (node (lf 136902151184565) (lf 139654620758136) (lf 136902151184565) (lf 136902151184565)) (lf 5973401625) (lf 140203907735759)) (node (node (lf 88255274378863047984037892) (lf 3359103) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 17248559289) (lf 69825364418591) (lf 16443547861)))) (node (node (node (node (lf 1597603) (lf 1153058410180968664) (lf 1597603) (lf 1597603)) (node (lf 30239724216359) (lf 12080685108) (lf 30239724216359) (lf 30239724216359)) (lf 15235375299) (lf 14967087321)) (node (node (lf 1204243) (lf 3244301) (lf 1204243) (lf 1204243)) (node (lf 1417381) (lf 14227767313) (lf 1417381) (lf 1417381)) (lf 7315497035) (lf 9003074083391570215076)) (node (node (lf 48932092846103) (lf 3424567) (lf 48932092846103) (lf 48932092846103)) (node (lf 1387139475112869924) (lf 116561118134336) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 12544182333624451366932) (lf 7315742765)) (node (node (lf 10671579287) (lf 3424615) (lf 10671579287) (lf 10671579287)) (lf 12819194011) (lf 51133398278219) (lf 13577312605488510795824))) (node (node (node (lf 1122439) (lf 2089087) (lf 1122439) (lf 1122439)) (node (lf 1384489) (lf 15704563818) (lf 1384489) (lf 1384489)) (lf 1026937276495052932) (lf 999920078052524192)) (node (node (lf 29138736029715) (lf 3375385) (lf 29138736029715) (lf 29138736029715)) (node (lf 11745452199) (lf 17046683665) (lf 11745452199) (lf 11745452199)) (lf 7449862223) (lf 1071984270166999238)) (node (node (lf 7969822186296669536392) (lf 3178821) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 34638307581975) (lf 139652204838996) (lf 34638307581975) (lf 34638307581975)) (lf 9003002018649834291348) (lf 131957302001836)) (node (node (lf 12953329821) (lf 3441009) (lf 12953329821) (lf 12953329821)) (lf 69823350956063) (lf 122610245001371) (lf 132507057660081))) (node (node (node (lf 1417361) (lf 141304358969585) (lf 1417361) (lf 1417361)) (node (lf 128105521225897) (lf 442375) (lf 128105521225897) (lf 128105521225897)) (lf 1035941177349128326) (lf 15772459235)) (node (node (lf 117108525703317) (lf 3522851) (lf 117108525703317) (lf 117108525703317)) (node (lf 91882494582086001678942224) (lf 11274731560) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 16174948559) (lf 1117024664621465828)) (node (node (lf 1286173) (lf 3375445) (lf 1286173) (lf 1286173)) (node (lf 35737953542185) (lf 131956697071716) (lf 35737953542185) (lf 35737953542185)) (lf 118211661586583) (lf 69826438291535)) (node (node (lf 12013854883) (lf 3473785) (lf 12013854883) (lf 12013854883)) (lf 1441187619047669808) (lf 14832853205) (lf 2007251))) (node (node (node (lf 1302663) (lf 3252619) (lf 1302663) (lf 1302663)) (node (lf 129204361715875) (lf 16107044871) (lf 129204361715875) (lf 129204361715875)) (lf 50032947060803) (lf 1603336999258325028)) (node (node (lf 84023517438318590189256710) (lf 3195179) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466419) (lf 125356405981236) (lf 1466419) (lf 1466419)) (lf 14698602707) (lf 131407411962059)) (node (node (lf 14832345237) (lf 3178845) (lf 14832345237) (lf 14832345237)) (lf 106115288604825) (lf 66526426865689) (lf 131407411994799)) (node (node (lf 99517145063587) (lf 3473791) (lf 99517145063587) (lf 99517145063587)) (lf 1597507) (lf 14967070927) (lf 2039929)))) (node (node (node (node (lf 172037) (lf 1153058409375531192) (lf 172037) (lf 172037)) (node (lf 56628540203047) (lf 12885991488) (lf 56628540203047) (lf 56628540203047)) (lf 6778560579) (lf 17248805081)) (node (node (lf 5570207763) (lf 3162383) (lf 5570207763) (lf 5570207763)) (node (lf 3288719399) (lf 14630469649) (lf 3288719399) (lf 3288719399)) (lf 6241755205) (lf 56631493189671)) (node (node (lf 84628054252200188107210772) (lf 3211583) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1387139475112755220) (lf 126456722931776) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 121510330785989) (lf 7584194637)) (node (node (lf 14966579351) (lf 3359083) (lf 14966579351) (lf 14966579351)) (lf 1581229) (lf 12765570287955625000986) (lf 132507192107241))) (node (node (node (lf 2751668233) (lf 210015244501054) (lf 2751668233) (lf 2751668233)) (node (lf 26940786647049) (lf 16644087928) (lf 26940786647049) (lf 26940786647049)) (lf 6912794691) (lf 1153042465383121056)) (node (node (lf 29139004497941) (lf 3490073) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452263) (lf 10200989720) (lf 16040452263) (lf 16040452263)) (lf 16040730831) (lf 1071984270166769830)) (node (node (lf 50029725442067) (lf 3408201) (lf 50029725442067) (lf 50029725442067)) (node (lf 11437260579666835849238) (lf 128657222615126) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 52232641470487) (lf 62129856929871)) (node (node (lf 2617548835) (lf 3539313) (lf 2617548835) (lf 2617548835)) (lf 11732696719070564040734) (lf 9224371956933029675162) (lf 9445818464107210014928))) (node (node (node (lf 94568470151300) (lf 141304358904001) (lf 94568470151300) (lf 94568470151300)) (node (lf 8560118005452542083208) (lf 14227767303) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 4765294601) (lf 15504007363)) (node (node (lf 7822122132367603810436) (lf 3309861) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132503030849709) (lf 119858042454056) (lf 132503030849709) (lf 132503030849709)) (lf 6107603027) (lf 1117024664621449384)) (node (node (lf 2214830101) (lf 3490133) (lf 2214830101) (lf 2214830101)) (node (lf 66524279119913) (lf 131956831289446) (lf 66524279119913) (lf 66524279119913)) (lf 972895731106496662) (lf 110621361574202983892762670)) (node (node (lf 29139809902627) (lf 3219847) (lf 29139809902627) (lf 29139809902627)) (lf 1441187618644951072) (lf 121510666338460) (lf 2056371))) (node (node (node (lf 1695903) (lf 3416479) (lf 1695903) (lf 1695903)) (node (lf 1417261) (lf 17046683655) (lf 1417261) (lf 1417261)) (lf 58829979607107) (lf 130307497681093)) (node (node (lf 118208171532435) (lf 3211569) (lf 118208171532435) (lf 118208171532435)) (node (lf 3691405347) (lf 136351522422836) (lf 3691405347) (lf 3691405347)) (lf 14698569875) (lf 9224444023324234498218)) (node (node (lf 4228128799) (lf 3211615) (lf 4228128799) (lf 4228128799)) (lf 864792845361676440) (lf 119311441764505) (lf 140203773452463)) (node (node (lf 99517413531813) (lf 1105925) (lf 99517413531813) (lf 99517413531813)) (lf 6644342851) (lf 17114587351) (lf 206716306915384))))))
set_option maxRecDepth 524288 in
private def p2398580 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x329e0118021003e007412388e911d6222443f89131326256419c87cd0f9e1a9c28b843b144215f463dc4ef0abd31e66528a1518f228c43668c7a994b008400f82f906360ce4651cb9d120d31e634d81a513fe008c0108581193a290463c87cd05f2285463b86d30daa28b451c86770e8632864c486a5193f21fc4ca4c798042007c19c89131112241c18d8a1518ee1b4c516864318f132762c088590bfe18f42ae8561097613e422b4c91944a000c08a811303060394026800113fa324407c4c9b89de20fc2bd8c998bc2157264bc4ef0af632562ff855c988b31141234c5798ae23ba648cc910f9e1ff4649c023003e273c4e8888910fe27bc4ac8517144213bc2bd855d0bc217fc41f8a4099230ce4643cc871225323e3088613010532362778c8b8af61572644c4f11909000e6278002990f22244e787fc990b175c2df4911910e2442641c37905da0982640cc63142931f643f89d10ff9000e0c1804d000227f400180f898c71ffc170c9d113ca242418d4003944a000c5088211022a044c0c1813d01ca0cd419b8c63147a0b8436986cd145a28c43218c7c98ff22144af4c7d8b0231e60118021003a19dc4c38989111221fc4e0893f0fa211b426d843b0abd31d628b8c69931a26ec4ae43e992be261448742e1834a042c50389ff003631a450e837918ea28c4021826105c20fa45168c79142a31ee2c08c768aa327944ac43e9940e27fc3f48655103a206435e83e908a615440d1808298eb008c010801f18ea31ae2c0881c98d316046358a3118d228b463b8a1518f3008c010801f003a0c6c484890d10fe220c49f898d08da19dc21d86410d7931de3f68373103931a62c087e90caa207440b86b906e6216439c8a1518d22902635c0230042007c6358c758fd21fb45168a150c860c6c33b8c7397a62432635c581103a205c1b9886310b2285451c8a410e8631a6609883c98c728445128c63042231a4518821f144a31a4518813d009a2814010801f000227f43ff89cf13a2222443f89ef12120c6c50a8c2b034a12941828beb14821d5c41e4beb940e27fc2ff882517d60e6c0d188550576020a634cc6b0046007435e843b188e11b2631c023003a31a45188c63145a1b4451c8c73100229044e789d70bfe222444189c1128611b421d869f0ac6136c3e84c738e862004638c83d18df273c636c9f113dd318e3218c6298d7190432a8c63145931a6011801f003a1b1c5168c630ffe1f2c4e889d710fe220c4ac89430a2e11b4510843b09de15ec2af4c678d46319661289ce98c7008c010867717d21ffa630c9d313aa26da62fc6090ac5317622186a298b7190c33b4c599286315e4dd89d691cb27344724c5580de227c437895109a9314e1b78c5186362852001c003189f03bc50c4c4d91d6312643f8909063d311662288ee90e7230c43788cd0359000e0c1804d000227f400180f981f221cc4584c3988da0c5662588f0800704540898183066a086c10b8c39000628f45128a31009a281400089fd062a30ae03788a110e721cc4628140862b008400f8c2b127e21fc4848315142a1fb4619893b873a287243bc6c5102d000e0c18113022a085c10d8c49140a008c00e800313fa01bc45188771276200422589d908da312e4428944989304540898c2b188f250c622c88313ae2002621c4490a8a12dc3514c4192ce30fe4ea89f4987b0dbc43288189877180431e4c39940a008c010801d000627f412588f1110a2514615846d00de112c45189cd127530de27285e30892151261ac4df0a2d2f9e5f389089857008c00e8c2a98670b4c51c8c318b0230be3648c2d90c6205a615c46d094e11c2614c2f9068a086c18d86a7184f241c612c9f11325308e2988c2182f2017a60fc42b0ced307632186749837216460cc58d1035305e26f87d0982b13bc2be855c98270be44f789f5111222044838925122e0c641ec810d067530463488c0f8e5e017a606c4330d292fde2648bf698171dfc2648082981309ec3834c078c8a1c2c3744c0584521b3435e4c038ec21c1a600c7ed0fcd2ffe32287110dcd2ff63228711105e1b9c5fdc9e117f327c44cf4bf78582020a5fac85710992fce330801897e3090c4c989f111d12fbe1c585c097db1f941c785be97d70f341e5808297d326245f3c9e513a12f9607980f117bd2f8e48c8be1937626625efc21d043e2e565ca800497bb0c5c5edc1dd0d2d2f661e6861310a92f5e0a985be97ab275c3398bd3910626325e8c0ef06752f3e10d8338979b151c28a8bc5978a258a5e5c65d0fcd2f2643980bd10e200125e3c87f12b214525e2c88912ad2f0e34b868f0da6081a5d2c00503d62e925e0c4ff09fa00625dfc30b061a00625dec6ff0536017a5ddc2bd03b52ee610881dd03b52ede4508bb580a62ece439889497631cec3524baf90da00125d6c663091a1c125d5c6630cca00625d4c0bd018a2e9e0028ba580a621b44ee8892974727744364ba186722e7e4e78b9d93e2244a5cdc48b0c1a16ea5ccc719105d2e5e2438418972b01bc43889df11412e4e4398b91914201ba5c7c82d171b22044f34b8b938227c44e74b89881a102437e4b8784521af25c2c0d30a652e0e2188532970307dc1954b7f81b214ca5bec34f0ff92dee1ad8b0296f32c0c5bbc36515ad2dd62b68b0696e72dc4581835b15d92dc61a4834f15dd) (ReplayFast.packedGroup 6 0x39400080f9144a330467b4c9d940e27fc2ff855d0ac21f5c3ee881710a221345fb86b10326327267bccf7144233ec011801f003a255c4ac888910fe25bc45c893f024a11b423881a50876133c2b0855f0c7e17842fa84db0b8e349a67bc4ef182a157c2f08c971482349467b4d3189de157c21d8023003a34be4a1846c9a5b101c22b4cc19982344a694c9e7106133066948cc11a4b0ecc50c4cc19982344a67cc8270fcd330651285811a52289407c80e519f228844318a39198233ee011801f19f533e651280f901ca13bc60a855f0bc233de21d8023003a20fc4f78889127a11b207cc56f01f1334e6888d20989b054c1cd40f981f233e2479c88711e5045e39487c281f3289408b85650042007c6698a1d01f233fc50a8a1919ee0cdc6264cf78aca039408b80f919fe285417c8cf699a7334c50c4ced8eae20ea674c9d511d9339e636898699a728946928cd3075a0ecc520882519e1334e0728ce9022e15940728ced066a334c6734ced8aca33b46734d25822e045469283b31a5134ae68e88309a4b3494694c859148134966928a1510c632fc51c4d278b3e28a2692c021003a3494508886314720b4c1ee8929110223b41254d258aca008c0108c770daa1b4c3668a39145a28c43a18643107a27bc44489870ced348e49d8a149a43008c0108c5a9a3f22144ec87fc8003313c0004d1d971a242a68dcb8d12b534663a186430d45345e32186a69a2b330c5104d1390ce2872688c98911d5343e3088d0d8efa2132685c2bd010534264af8831110a27aa683c6c9102d34163f6881a9a0333f449340018002340450e4d03895620ea680ca07003633161d0839f00bd31366268565004200742ba8a210fd6206c1bc8cc499ff1fb41b7881a99fb27944844cfb8a2e30d426d8a2918a717d42ae4c5198a2008400f8c5310353146010801f0fda314267bccf719d333a45204cf799ee33e62bc8a3c99ef15946738cc98042007c60a87eb0bc2206c1b78a15063633244834cf5927e26264f2898899e72e744744cd993b232964c288be991f1fec3a18c70987f30fc41e40f98af2219c51e4001944a03946478001194a0eb407c8a41104a3364678c5ff10a133be3a1883c99db1fac60a881b0bc220fc010801d13de27d4444888111d2245c123833914220be41b98a14994b329450c4ceb8e9a1aaa652c34d140e006c6528a1507460e9402f4cad922627c44924001944a323c50c800101ca0cdc6564cd38fd6305440d88170bc233246694ce9992e339e2ba8a2099bb1fec66dc88113a5230e4ee88c2995b15941a68023003e33746568a4107b2336c49384db09ee13bc43f8a29144225642e4851899cb0f64671c9d313aa24a2670c6c90daa33845184cd38042007c474890719a532b62b2834d0042007c6568a3d07b2249c494887f11022424476831f142a1fb440b881b19a20dcc5084ce18436284266ec565069a008c00f8cd91482337451e83d9124a249c444887f13de256441f85e1182a157451084db09ee14642e48a2899bf27bc444892507b1337666c8a410aca0d342bb8a2109de336e1ec8925111227bc64c883e99b33364656c5771959323e50c834d0002007c00e8125117622044948c8f075a0f6266ac83f096e20f2647c8bf110a276445c887f12b222dc44489ef122604f40728023003e335466d8cdd117221fc4848a0713fe008400f831f142a2094182884f10a20e6c15d8c8e99b70394011801f19b6337652083b3107e0ce43fe85e10f9e28f428b8c151441336e3fe8cd990b228f266ac33719a9335e3ee855c99ab22ec440892907b1334e6688a1106e63142668c021003a086c1258a3105a61b2451c4ccf98de20fa666c545096a20ea665c7491075332644489ef107d331e17683f48003313c0004cc5848e284265fc021003e0c7c4838909197e242a661c023003e3202660c95712b2256c65fc88910fe22044f7892713ce20f41eb8791105d32f64eb8be10d49320626e851691df243412388c5910623ba439c7d1120e27c44e041138c0e000e24585c48003000c08988c50001060e21d846c8003060c000404d8d9a0de440c4001809a28140008873028130ce483888913de20ea462ca25034a039450389ff01f229046198c9c81f3060c026800113fa0ecc07c41138006289408a81130306013400089fd147a231464080f8997732e43fe48c5822a044c0c180e5118932061998a3d0042007c49d8c80997320c465bc9d117d727944f14b9390fe278c41848c5834a008400f87fd13a221fc484831f142a286409e804d140a00044fe83b3075e29040a0830517d623142528b92996b1604648c867102d09066368906800728946488a3d00060454089818301ca013400089fd048203e2658c7eb0afa2072655c57d103530d6011801f1869329e431883d0e8628e263cc7eb0afa205a619c58110b217fc31e855d0ac212ec3eb88170d921362120cca5142a1fb463c8a11194e28c46558a4119620ce43e687cf048228741b780230042007c00e824711d621fc4ac89890a2e19dc5108a2d0afa1b1440e42418046008400f801d1866090447488eb111221fc4f789590a2e288460a8cb38bc220fa658c021003a32be489888911d2091a655c023003e32ac47488eb111221fc489895906721f3c28b8cad992e2882655c021003a091a654c36f1031)) (q (ReplayFast.packedGroup 6 0x22244f7883b0e721cf455887c50f8e1a0439a4d7b8bc215946c18a9d0bea160c5508a8509be35ec6c48aa50fe22a326c1c565012a024c26e8d7b154a360c384870d0ff22ac44e787c911121b0c4b18d919552360622285448a47171c2918a990c5636026c7c9d11b1b21fc6c5c9e310652e3e5c7895a9b131fe40618d859b0a27626c3c7c91561361663f85149b032ab46c08d7b154a360e2b287e91ae62ad26c0caad012a024c384870d15621f242b28aad012a024c4048ab51af62a9436187f10d021b445548a8d0f8a2a24325873906be1ffc4e7888913261a946bfc21b152135f606183189af719143888d79885635de3398b8f131535d63868d73905a35c669f89e29adf10ac3398c690a25044e41384f7022535b6037875b114e26044d7494993ba25226b5c409086d35a627885be9acf02ac0804d6589ee13bc2ef4d638eda358611686b89a73114c69c4d5f8b022cea6aec76d0f8d356e5178d598caa1a526abc35d1aab00fc0924d5385f2209458a4d51898a12e43e3499f90662784444899f13821b9c2cd87d09a9f1dc44294d4d86ee352e0dc81389a93281c4ff877f0efa020a63dc57f18f5351e4eb87fa9a8b178467d4d4397d21fe26a0c569198534fe43f8d3d93a21fe269dc9f519b61fe24a1c9bb128534e63b586b69a6f1c243474d158ad234546614d358c4e04e2699c43b0d8134c651a8711145934962a889d09a2b257c3fd888513b132fe2e38830993b10ec10886be98c70ecc41e48ed8fda0dd440c4883947a23b46318001141a32fc2c6834110361fac68a8a21131a220c4ae8c9d1a4734c45124c9d81ca32fc0008a0d0b1a0d0440d8d15130e22244f787d70aba327450c85e114820cbc41f4cf79112258c2a24cbf868233dc40f4c6391da28f465f8c629a27262c4408d0593ce2e6265fccbf1a25334e649882c997f0d0c50c4c9398da2782631ca3d1a2628f44768341142a32fc50c87ed06820004506834b14221b5451c8c63192532fe3f6800119a62832476ca3d197e23b2664c88913261a9a476c001141a23b450a8d051992289268ac7e9145a008c0108d229993332468a8c190046008400f8d249a2b163440f4cc98042007c1bd837d1432287450882f906362424487887f110a23ac4af8cc91a66205c2b2858b1a2934ce010801f0636243c442895f0fd62884698c5671985349e3b18bf49a0b23b450a8001141a008c010801f0b0a341440d881f1a4b28643f482f9145a0c6c4868883131a348e64d867b0e3228e2682c001141a16144768a1501ca008400f837b06fa286450e8a1105f20c6c4838909111221fc4f788eb1992205c3eb855d0bc2327467d8a409993008400e8cc8997f28f44768a1510ce218c42c8a1d147229046928cbe9a0727944754cfb876620fa627cc410a89259e4ea896691db23b450e8c4f19fe33de000858d141933865e28544998327c44b14c4f9a2623b64768001141a25161ba87ed183123b60008a0d06ea1fb464988ed19823384010801d1a4a218c6278a3914220b4c4a2824a99c3000450683750fda334e2c6881c9983000450683750fda33046494cd186ea3412660ca1911da14f4010801d076620fc4f7888911d2261c6608c9b1472318c5088cc999a2091a660c565000228341ba87ed10393286169824a91db28944768a1d000228341ba87ed0b0a219c40d4c638da61b346318a2d14620cdc321874319423482653cc25130d23b651288ed1431326e36486cf1893312451848ed8fda000450683750b0a207440d88ed1927306c5204c638da61b345168a311a421d0c629c98d107a220c4fb48ed87660004506858501ca281c4ff8021003a006c6278a1118a628e4169824b11da220449483dd008a069409c4c538042007467086c90d9e091c5188cd31459313e36986cd145a28c46908ce7194d31266908a2c986b01bc1de88a5135a2482000cc4f000128163258183888a1a8a07cc82510a1000607c8001147a060c1b08021003e27f63fe8c4913a124ee010801f05f2318a0c1c183143122fe2548d02830728540c18001147a03e407280eb117e24ea4bec9dd12f922fe1aa8a250046007c00e87fd13a2275c4ec887f110622144ac8943117e04940d289fd148217fc64b8a210a2e146c26d85c70ac618ec21d84cf08d127f61aa87fd13a221fc4ac89cf111227bc4898a250766324c64d87cf144230d44fe41839a46000407c80e5147a0d545128023003e00743fe89d113ae21fc44189591286314c2bd861f1442145c26d81830ac527f650289fd076620f441f8339096e17c415588a9930621f6037887d1151314e51e83550ffa274443f8959139e22244f78a25198229041d98c529983325c67d8a2098a733ec64d8a208003313c00049458046007447488f1111222144f78945107e150c2364c5189ee314a000ca25000231442c08341103628643f6834714293146689834d143100065128581000130e63e785168003330451280f901ca008400f8001143a33fc50a8a1905f231445208cc9066e30e45108cf7063530e60118021003a13bc3f5855f103610ec1bc8a111872091a628ccff142a286417c80230042007c6288a210636243c442895f186a145c51484db0c121572628ccff142a286417c8d31110624346284cc999fe285450c82f9199231445108cf7921e22144af8cfa8003) (ReplayFast.packedGroup 6 0x13bc3f5857d102e397c2af843b1d162a9436786c50da62ac45548a890e86086c41d8e8d9c721aa2745ce8d19f63a2c54a836f15193a364f789f5111222044f08997105a1c6455886d50d922a245548e7f8c86374272fc57d0fd6205c1a08a9109de03947468e5f06f639fa747cc2513c13a3636786c50da62ac45548a890e86086c41d89f51102245c4cb833d0f9a1a92745c2f9068233ec54a8379151220c40f48e8993da244418b4e8793de3a164f889b29d071e2437e4e8195222ae473fca951cd233ea73ec091011e0d041a48355151a2a142bf8e7b81b204ea73cce69107d39de4168e75992620ea739c5c7197139c66c787fa9cdf33744f34e6d99721fea735c61b103539a64f78e679112257a732c38d0fcd398e39d864b0d45398617c83189cbf01c45248a0b0202005405184350a6537f621d8dfc9cbb02cc7284e5b85f20c5a72cc3ad1caa1e5272bc3ad1cab1ce44274e53869e2a42728c41b0a65393e0f48c1c8df31be41cd4e4d8b0a3342725c6c50f11392638486729c8f144c722cc2512ad390e061831a9c83086c3524c9f84361f443528c9f138538fe1d98cfb067238f64fa8e3b93aa245a71cc9f51c6f27544cb4e3584f61c12719c1e9062e31cc60f4d859b0a1ffa718c7430e7a2aa45568e2d8cba1bf2715c57706ce1ff2442c88500aa17d42ef48858c2e2212714c96b130a246a711c3c5109d31f64b289e513852f1626e8445085615145e2851297e72924505865f17e52f3632a87e6910b2a6454e8885156a2f342f085c718fa2a147118a9d1c4f15a43fc4e238ad2137470ece27139d31f62b48091011e04e40998341016637cc63e8958910b186c54e8a99011e2f34048888502722a142b584dd0bc2171c40d87ed1c522a324afc9e1106122165e68a9d153217842e38091011e0d0430d8e1d151a38ac542813306fa02cc5488a8905f2257c40b8a99110a388a4afca99153a38b455281e906362216487888512be38be2b38df29c5b13743628aa90ace1114670cce11be538ae70e8a8d09ba15ac714c0c31be6255c713c88912c638967088a909c471fa45528e2183d20c7a70ec34109ba1fb41ba837306de2a445428a89152a03bc2b5854712c622244748957102e00fc70c8e031549386636286cf15522ac410d8e1785a609226cdc95f110a243c18c4bcd81ca2a6454e84dd0bc2171c048808f1c322a345e68ab50ad2151c70b89630166030c4448a85139e366a5e6ca990b8e178430d8e19151a039454e84dd1c3a2a142b580c31799387654680e515322a7426e8091011e01c45248a9102120be400980a3015202ac09d834106fa0dec5448a951c3a246c442896b1c3f159c2a34e1d80e6015c19e833b04360eb41d98aa9157220946f4839b0ee609f270cc091011e01c45248e191c3a2ad40838375027538760728a9d09ba02440478071149215a42a389631112273c0838d9b9b3604ea70dc3690ffd38660388a490146042270bc4dd1799385666089ce9c2701c402a80af02a9384607785469a3f347c4b54e0f92ae03bc706c88912c6151a6fdcdfb0631382e08683d89c130c143f34e0785a61e52702c565012a024442c863b0b8e380e21585129c0317e431d4df18e2237c26ffc4dd0a2537f639c86a29bf733044834df98e7a20ea6fbc38f0fcd350e6a18c1e9beb0dcc40c4df389ba14526f8cde30ce937be6a186749bcf0d545484de197d219d25c5c7d117161ffa6efc4910b89371e55687111a7e2ab43228675131622044f38dc69b5f36542158c74925f160454e4887910e24ba6c3c74d0d4534fe55686450a4607746d7887f1172265469f8ab51bc22a546c38ddf151207a45468305065602cc2c08a9d0b1a2a141b18de71bdb03bc5484d879a7e2ad440a88131b0e10ac6f5c587153137a6412884e9bcf15946f2c03f0241361e5568d870c8a19cc6f1cb8d1b11378669f8ab51bc20de41b78a8903d22a326f0cd3f156a36bc43f899503ba2ab43228ddf151207a41ce8a8c9bbf024c047825904c6084436a86cd15622ec45544b8d971a262a69fc5651a7e36ba6eec4450d4d376e3a686a49bb308e41eb4dd7885219ca6eac41f087a11b26e9c4e710dd374610d86a69b9f13842718ba69b9b0c1c18480189b97244c4f888b69b9302cc1954d87812a024c384870b1b0d371e6c48aac9b8b29145038085017203045d34dc38766370619c8c3f122d36fe322870b0ce536f62a4845f024136ee00288e310e3277c4384bb7976e01ba6dcc43b0a9136de07785489b6b0a0c1ef4db385f20cea24bc6ed0dd2125c2404daf9b5e2ab26d8c74d18c536be4f18d889b5b137454e4dab86922a426d4c0bf063132060618c809b4f264c44489cf0ff1369644980529b470ddc5444da18bc218ea6cfc1e9183d367655c873d1561366e1a087fc9b3313746cbc0c30a29365621586729b2710ac6a18672900b0d843fe45238a46201455a85650ff2274443f89e3155a015c02a8d89154a1fc46bd870d156221a41d54d898e2220ba291c565155a148c55a87eb0fda1fa42c0858d15322a345528a9d150a1914388842b09ba030c63a86728a472ab42b2852315321fbc3f98589154a2a34542871106c2360e3ff8d7b93a22ebe43f89e3105d21be4378bae8a47148c04a80910c76178455685650126015c6bd85c9154217e455c87f9139e))) (q (q (ReplayFast.packedGroup 6 0x1a8a78ac7430e7a2aa432e8aac9e270ecc54a4f1184060962787c01508a204042b14f0d8ee62132484c9d113ca242417c8d7c9e17190c38c8d949e13175c37d4f078856146a6e6ca0b14921fc46e687e69e0b171c5488cb90ff21fec73e857315311bee02a86fb0bbd2226444831a9e0707a418d4f01855a30aa77fc4451dfb15143518efb97c225a276cc7f91d5331bc41d4e9395521d345564e318e7238c268cce3910751bee37d8aa51db22a840ac80950122171c31e8e9306823bdc5588719105a279c4ea89971d522ad43f5885910ce3bec55c8a95153a13bc2ad881d0876346455486cd15120d8c1ab8a85110a2a32754ce931d523bd454e4ea98df62a9476c8159012a024431e8e931dee2ac42e387191d513bde4348863152a394c55a4e9382b2025476c80910c7a2a8437d85c71dee2a747498efb89ca2a9402b886310b22ac439b8ab90e32179441689e113e225bc4f7859d107637e423987390e862ab455488291c593bde2e38ef70fd63a4a77bc4ef02b2025476c80910c7a1bec55285c7122e2ad4431885910ce30545588ab9152a156c38c843b105a279c4f089d513e2265c4f78d191dee2aa277cc2290d713bde2778a0b1492114421a8bbf0a66028c5f987e710522ab439e8e81907a274e1d98a90922f171c73646fb9db2056404a809100aa177c31e87ef0df63b6402a85df1d0205642e38917156a20c44f389d513a61fec77ace7d152134be4dd8d2e922f0254048863d0fde218c4338c15152a245c4184ef3860a3bc248bc0e5156227844f889ef15220ecc48b883d06821d0c40e86c515513bc632b8eef90521f9a48bc9e113e227bc4f389d5122e0ecc19f883d04221ce439e8743155a2aa432b8eed8d8a1ae2775c57910013a060ac80951db2024402a863d0bbe1fbc74086fb8df62ae2740caa102b2025476c80910c7a171c7404ee99da62aa2740ca9d0bca20dc41889e713aa274c74e8ab510ce3a02773c6550d6d3b962728d80937326ec4dc4ee38ae63b863fc8edf9a4a144a76ec4ef0ab53b6e32a82030d8e1a5276cc0551d8a2ad42c385de9daf1da43b98ab1155a34fc76ac70b1d993b4e3a184451da3313c41d4ecf81de0d3470883b31c520cea280c013002e1402766c6450ce93b2e363868e9d930cdc3544ec786762f9419c48a3914601ba762c5651d87171c75f4ec1888a152275fccb90ff1319e63387f89d7b056c0a04ebb8d861a3a75ace730ff93ac61e288509d471b445444e9f80e2292406c80d302011bee37d8a91078a2a542e38859156a3a561a78e6c9cbf36ac5568657154a386638c88349b571c344164bab802a054c6ef48818e1619d243fcbfb0dd11bee02b80550df60c1443f46fb80ae015437d887f90c20eaa37dc39d152a18ac42c885d156a20940ac807500aa215443f85df0df601542ef8a991562171c5248a0b1aca2f042d78a9d073615a413d8d75155921fe55a85c700aa20c44f189e710fe22044e8898b175635947584bab956201d403987e71756034c299841b1b562ab43c28dbf0caa2a926d5c6411562195c55287190ce51bee3f38bab002a054c2e2839b0df612425d5c07500e629245058bf317561e120acca910c360562444c1e915112216048808f06ea162c73d41599b562ad444287eb1d4605642e385e1110a397c54e8dab156a3a5475a8a951d3e22245584ba389ca3842444cba3151a1fac4448a8906960b4c41889e310fe249c4da83d7075a20941828de90e721e5438c870d154a2ab470c865709b61f9a5d1c2f9068622245448ba31d7334ac18b4889948a281c04286d30d9a2a945548719088a190c41a89e11112258c4c985450a961a9c35184e70e8a2f925d1c1e9154a1b14554821b088a2e8c75bc5451cce258a5d1c7cb10623a3c35341598b8e17844428e5f153a36ac55a8eb5152a1fac74f8ab10aca206c1a08eb7150a33441be8a8d15120be416985d7154220c44f089e313ce222443f888112de2704493890b07ae0f7c18b831909ca291450380850b3e16743e881850806070c0ac809b000a2e8c0d54d039a06278a75bce5f0ade2a7270cc7eb0b0e205c40d8cd10da60d045428a891c2200fc4b688f31c313ad674a83c51cbe2a7474a8dab156a2a4442d88850fd63a7c558809301220fd41a0836f06f20dec5468a89150a37a417c80ef0e7232fc4f089e313ce222443f8881122626d4485833d062e086c0ee81e904722aa455287950d8a195438486909d670e343824dab9d662a541ce8a8d1ce6397c54e8dab1d413ace65f89e310fe274472f8eb1953a394c7504e9f8c363a7a757c05700aa0eaa756c7f307553a7e74f8a909d571fac7514ea9905a278c43f89d11d393a7e2e388851cbe2a7474a8e9f156a32e474e4ea793a23a862b687fc9d3f1fac75087390ed21d8c74c8aa9155a3a7c5448ea58daa3a8a74fc7eb04363a7c751c587102d3a7e36786a5154a264c3888e9e9d43025404987c70f8a1b2436786d50e122aa45528a890436190c22286a713263a7e44489e110593a762b687f89d37086c19e4e998ed21d8c554864b15593a5e0028ba39746233274ace5f110a01d403885d70c29397e442861b1cbe3a5455a8cab8fd632aa74aca91110a171c73e8e6c9cbf186c2ff8ab9110a17842e383411cbe3a4e7368ab49d231fec38c8d8e9d1727443fd4e5f9522) (ReplayFast.packedGroup 6 0x836014820c841300a4104420b8052082a103c029040d3e5e0138f969ea320ac7a84d6b805635aa7f1c6d31efd258e3eb855a922715c407787fd139e27c448989631fc30cfc19d82110f9e36e435f486d8c861934327800503de21b44ee88d89fbf15c47084fdd8f9a0bfc0f686749fb7122c2dd4fd988a61b027ebc63b0c6a06e42c74fd59d0e20f27e9c48b0df93f4626584bd0f8d3f3e3e084bf0f913f364f189f29f97122c32e87750df93f2638386fd04e61cda742c7691bd126ee1bc8e84934b26ec4d24fc7842210ec35e4fc5862e242e4ea890a9f87179459549a193a222864f289a0912b01bc45089df112a20bc38b871500a53f0613582c29f7f13945944fbd8e56017a7ddc1631061227e44f806e885f11bc23883f9085d3ee615682ab06713ede0b183189f6b1f3c19e4fb393c6274244dc0531302226a7d8c5e51f5f13942a24fad8e1a20ba7d5c41b08cd3ea65d789149f4f06541fa4fa585f203bc1a3833d1c52152a7d1cdf91f43324c6d54f9f8c862cb2438c87100092ece16a8053176623fa7cec2a1053e0ce27cdc0b306313e663858b309f2f02940b480e09f2b12ac3ce4f9388761ada7c8c0ef15853e3e7c48df89f1b35ec3fc4f8b86920cf27c4cbaf13e53e1e39c885493c727944f18b989f0b084419e4699843a193c35246938d261f5434c4f838e9a20ea7c0c5e110753dfe3f4881c9efb182442a4f759eea1a8a7bdc7e90da62062742c7e91031264e74289929ef31ca43fa4f7789ca2caa7bac7cb0a913dce3ca8f71905e2fac4da4cc59532288c6624f6f873605ac5de4f6d8e121bfa49cc9dd12713dae41386fe932f27544cb86a49ed311143fc8e150a953d9e1dd8f658bde20fa7b1c0ef0ade15227b0c7cd1e0a20f27afc6a9187f30fc4cb4f5d8ffa3d6e5f383169eb3129c2a24f5790ae205a7aac7fb18ca1a9a7a9c32b02ea037a7a8c82516a130366068f4f80561a526b7c6431add3d3636a8df49387270c3e84f4b83f21a4267accf508d927be10d89ef0d45342e01d8d0a9e931dc41e5884e9e8f009c01585329e8b103c2484f4389ee16fa7a0c4ef0afa14c260bc42b182e19cc5e989c69e7f244418c4f3d83d23cd47274f3b833a158a20ac5bf0b8210542484f398c8619145ae4f379a22091a44fc9dd113d3cd663983169e6710242484ca78d46329c3394c7d8fa231f42a24f31804e00ac29a4f2d86422ad45528bbf0df6171c2eb8a9909ba15a44d5c42b1dc1224e029875b112622d64ee89aa81eb01bc07a88a5135a22d2786c3db075a2152733c51318d219da6c5c3950fcd2f0677d854493df2f8c19c499985f22f424c6c71110592566384882c8a470b4c3ce43218df6175c190433797262652190cbbf06422aa437d8159012a02442e38a9909ba0cdc31e85650b1a2a142228523156226644f786a30c9a193c4ac89e512ca26324acc95913c6144c28a882d084e1c846e249ef8e721cec3a18aad1572209c426499989ba26644dd8969131b37b42a44523955213742228523154a025404986cf0f921f1c38487290e722ab43258d8b13ca26543514523812a024c321842b0a26255c4ac895d13e227944dd8993127e2634351846d1e161ce401f8ab115121b543e3433790b2218c1908aa915722ac43a18bbf09ba171c22285671cce258c4c989ef0a921aa441e83371521045e04a80930ec2045a190cbbf02b20c8437d88271e1a2ae42eb8a9909ba3cb432e8539012a024c02b8a4900ea171c2b38f310e721d845588f13154a2f044338a95106227844f8852297831fa404a80910c7a163454288191a12282c52485150a26030c20d8bc115193c4e38c8f1292b727544ad4f318cba209c35b845509fa123438386fd0b8a0e643f387e90e6e3cbe43187c69e1b21647864f2d8df62efc2e386c50d922a9455887190bae2a64795c4dd0ace3c4e2158e81971e144a5f9c7931b1a26d2190c3211d02218c5f94e8182b2381604a80910c792fce5568ab10e1a171c416885910ce278455c8a9513e21cf4291c9ef1d010c8603a81590df60c843f087db17e50c86795862b0a462ab437d815900ae20647898ab10e663cb4411884d0df6208c5df815900ae282c5248f2f153213747028aa50d1e1a442198321002e101c103824d0d79381676b8c691c093cbe2e385210d1e2a946d58b8d1dad262e4ea898a9e5b015c399807300ea1e1c35b8523177e14e4524807508aa101c3478f169e27148c40c8565177e1bec04a80930b8e3c6c3e387390ed22ae42eb858d15322a1426e882d13ce27844ea89f112b627bc28a883d01862a341b78f1315212f0634a8321864207f45e087e69e571b1478bcdc7154922ee4ea88ba9e0b3c5c4fb4bbf977e3c144978ab49e53216c40d4f27871e1712792c3b31e3d3c8e4328d069e432e4c48a4ef390ca33fa6e6c3d9195a0cea5dfc159153a3c1455a86fb09ee1574072855b1522025404885c70c7a218c42c886715622ae454a83b31e3e2a343f68bbf107a27cc4f289e31b5620b455687191de62a925dfcab109ee015c5058a490e721d0c39e8f1515522ab42288827177e373439b4f1f85f220c41a18f18928327544a04f059e0a2a7278ec5d715313c6e04a80930e121f143e487610d862ab43888aa49e33279c71d833a97e72eac5f9491d926224725dfc7e70dfa12345df4f1797c2)) (q (ReplayFast.packedGroup 6 0x421e01f8470a10b1954841c6c30d2142060f4867aa0ff130c799507d852e081a83dc7391f0141e632690778c9e2e5283ac7610d6d41ce2c2881a8a1b0c6c3e5850d0ced22f64a188bca0e331cc18d506f83a21a5a836c4e109c621ba835cb1d0d8a2c7a834c5e101ca3052833c4ed10e941965538a6f176d39764c48cfd0cee397418d50638ca24186275896aa0bf086410a8b94a0bb3aa43fd505b83ba1a4282cc6950d1e0a64103505785a60f5a82ac24b049206fc11250538436376a828c4c5091d413e4a48da4a09b007c010831a99ef33dc4e7504b883607746ac5049899e119a823c22f208b005c0e78c0ca087310441d5041910e27ea81fc6cf0d2140f6325874d12d627cc41d503b8992115281cc4cf0e721efa81bc6550d8a1ada81ac4f308621062819c6550d1d40c63648818a05f1fac2c5902c95432a84008800d001e2602816c37b103522ce45988a2a05725ac4f95029885a144a813c48310ea2532812c64312d5408e2728546a04340841b2835b15a9408656c835f15dd407e80f835306be2bb280fcad506922b5a80ec26d0e05406e203855ea0334004209855ea02f09ec7b75015939227344d389cb138a2df4809ccb71b114046077854aa01f403c56b8369157d403e1aa83531575403658787111615402e0cd8154a0130aec15f81daa00f08b4360500584f63ef437f50039f7a1bf2800c03d0072157a7ffc56f1c21376e3258dda9ffb01fc26381010abd3fde7fb8ffb96d21c445ad4ff98e761b9a7fbcb691fe22d6a7facf391fe71c443394ff18c8a19ca656ccad16ca1c445ab4f4f80523d3a73fcb5b15d62d8c73f8b149fdf00a4013832a9fdb0c1c3f34feb89e6198c3f34103833e040a7f4c19f02113f7632f86b6808b023c0224f0f9e1e2b5c1a68aba9e1f0d8c1a58abe995b1c3438c8b54978b2b1c0778b0883b3005c0ec8bab891e1c1a540c6630cca006253ec53302ee14b253cc30909ea1f9a53ac2890dfd29c62048fc894cb1fcc009830914c929b638c8af694d300f401d86c08a83150419e428b83a20a2a532c0d314c30cac14b820894bb13c424685a714b310d42964a5583d20c5a528c65709e210c4526c48d08310a3e37e828f0e0d0a2e1458206949332b41eb4a479712195c515c48f0df9280e0f38c1c93ff0be47ee49f189f23c3a4f2c82b1755277e2b38bc4803328ec00c49dd944e27724eaca2313a9273650f89cc9397286c4e549c9947e27224e3ca43138d271651b89c49387285c4e149c1941e27024d6ca331359269e51789a6930b284c4c2498194562602041ca0b010525e6505897892eb28244ba4037804a00da016ca010059248e00d8922808b00940224043804a010a020c087005e0102041ca03010500460088082801f003c041400d801a020a00cca7900312776532801893ab298400c49cd94ba00624e5ca590031272653e8018938f2a0400c49c594ea00624e1ca55003127065268018935b29c400c49a794da00624c2ca5100312606534801892f3292400c4975948e006203cc079003101de03b8018807b00f400c403b8076006201bc037003100b60168018924727fc00c407b80f6006201cc0390031014e4918052800b248c002406f930201ba43cc98110f122464c08890913326b444c487b935a21ea43ac9cd10e923764e688dc9167273445948ad939a22b2447c9cd111d0c0e4ef830292e3277c4d3496f93be25e24a5c9df129523de4ef88f691b7277c46d48ab93be22aa47ac9dd11e923864ee88e091ab275446a496b93ca270a202c9e5080924d64f28970919727c446548a593e2229244ec9f1113924c64f8896e839b24c40e648c1926223020b2c98502c924ce4c28974920b26144b547d193961f4246bc9c90fa123564e287d0919727043e848a7938e1f42202c9350809229649984048607241418141cd91ae073244ec8d503990596465816480df229c0374899914a01ba029c89d00a5225e44b805290f72264029400590f6001243cc879000921d643a8004981319944148c0892270d544894fe78c8a305a609c34718253dbe4148f6e9ed315b47b44ca78c86329a5f2c03117c92f0e3f48bc297bf00cc5ef4f0f80223c3a5d5c4ff175521b6010886c9eab190c7aa4fe58e762812675c64b19d526ee36989ba9e9b1fb47a64d638cc2358a49dc3491275302e01e8c0a81ef00c407b42d981160b62601c65d18050b5e04582d685b7022c16d41ad811206b20d5c0890355032600f80c88197007c06542d581160b520f8c02103e107b601081ec83e700840f941ef804207ba111c033044508860198220844b00cc112444b806a112a5cdc827173530163308c048083007402044d5811a1352063c01f018d2fb63ef8bec979720845e54d279042349a08bc6c3022d3d063f58f409db71fc476d4d2d807a34b26b3c0391acd115601e845488b300f422c4457807a115a022c03700892f664128bd889b3025426c40dd804e037206fc02701bd038601380e085e3024c17842ef81260bba17ac09305e906ee04881ba808700dc0214bf7807a2fda080c0390201040e01c8102820f00e4083410580720412119c03b046508be01d822e821300e40844433805610ca071c02701c50bce04982f2841f00a41074231807608c211ac03b04692eb64138bac886f00ac21b4435805610d221cc02b0871) (q (ReplayFast.packedGroup 6 0x1f643f1885910c6204452180191e9e0ecc5178719245d48fe2c68007004e009491ec13b247704dc0d88108a4731f943ec85871e8d48de4828f62a46b4854919c341000e002400587d9004e00949198a0f1836163409d8a43103620740dc8863143e00641ab8a130da61b3451791c1135948ce0038009001648c61a389ca9bf713742b580c31bf63842767c56b1d9d48be0f482d323a224a41eb522d88aa1b02915c3c510b62142914c6a701da417a913cf490105489638c801887d30fa428952238016002400386c90daa26b48688984a44310b490fc425174d487638487190d2e28ba90dc8cb13c148663258efca42f130c2e15215860a285a909c7e50fb215f47a351538af6454a766c1eb1d994846396805ea41f086c326833d01e221d2906c05d0e69482e2a492099df61a9a903c21b01de111401f8f6312d225b446288c1123a092409183d3067d4816222856f007e3d8c88c846ea407111c2248b94a40313742b580c30aa2145a8ffc39b23e30a5c8f851fd89ba15ac8a451fb8296170a8fcc9e7105d47de26e856b0186366c28b51f589ca23528f9c5c7106947c60b583aaa3df265435251ed851a0e6a8f5c2f91e7947a63c98c610ff5479e3f58536854b0a940e28266a3cb1fc48f1c2030d214786169879aa3bf0d5c0f491d09e330ecc17c8f19105d477670391db931226d28ecc64522c23b528ebc1a907bd475619d91af23a70ec444f51d19316242c33a91cf8f9a0c5a52ec82709e245b42eb90ff0b7e29742e14195832a06ea8e6d1610ce530863eb87d3184216fa8e5c64905f623525d2c1e3174941d632e9074a3931c9441751c78c920bec4b551c18e32190c3a191c10d4647165d78994a38700d48e151c1a3821c647b851c3976a46ca8e0c7430c861c643c9845b21cf439c33951bf93261e528decb9d11960cec19c864d01ce03ac5ef51bb86320fa428a51b990c233c28dbc197020146d632f8661138946ce25991b1831a2e428d7c33b05520cf221ec4e7087a15228d6c0b705fa0c628d5c3591216262c18f8317017e02dc3e682fb0cea19dc3918725083e2e9a5d8c64b176146a600780110071469e0dc813aa34b17a467651a38ec21ae28d0c027005614da8cfc55f098e34b28cec5790ade2d0a8cdc08d010e11c28ccc5e91075465e2f28b3aa32b101c219519389be167a8c8c0a301b9463e2bb80c3100a46365f38318a31715a48494ed18e9211047685189838607ba8c3c867205d461632688d4a3071fac3f48b2c9793425c3298bc8a3031c643c9517f8fde45b28bec9e1126216728bdcc5704910c5618a846aa2f3145c8bbcc7f11ad35f61ac8d7ca2eb137456d5173897213628b8c53322df101c21a516d89e2175c29848bd917a421a454c8a90be145ae85f88caa2d3103c26084549dab07a476a516787d2145a8b2c6010bfa42326dfcdbf19ce37e28b1c4cf0c7945865e988a6a2bf00bc0198a6b22bb07a4123515b811a022c3cd5159812202545df863aa2af1d2c41e5155a15e07a45514e0582fa06b20acce05012202540ac863ea2a713bc2985151806a00c42a4514f8e7a20f28a6c24b048e0a7c16c514b8c9625aa8a4c0c30a2d451e35187cb0a894516364881ca2871c844175141850e20ba89fc717105d44f63628690a277193c10a86a4a27314b489bc409086944d62a29133a232119a851c1dd214544c626f8512a23b10f488e512f816614d2896c57f0a6144ae4858318a2532fac48a512785aa1e72892c7e908661a5a891c35d1af9448668e8318a23f02cc26d85329e0b1d5c2218f0519d944762738544a2372fac64c42cf859e1c843ca5119998224f288bc7251b4944563628f7ea22713944b5511189ba1512887c57d09e21fac7a0852d21fe101c6b485bd104e13042485101a20216ea886c7290d1d442e1458704a2132d9c3228b58a20f02cc781470f89a61c3c3c951058cca1f9a699c2111a65440e01f846ca203066c2e150f5807e43d287fc169014a037287ec4a3176943ee0ef831aa1f3010423750f793ae2f8435450f5917e12d423750f38e4a280a878ca8d001a004400789c2a1df13bc29950ed831205fc091497b8baa21ec4bd50eb801e2612874c00f139124ee49d8a18a1cf2e3441750e58e9a2d82871c0b31e8143862be858b1589437e00f801d0002048286eca5b14be40bc52550db966a2d6427887ef0a6143660ef8ba6a1af10c429650d58fd21a42869cbe1114d43463218e32999b17b466650cf896a1512627c5ed189e33b2866c723174d108644f84211721432e32e86c0a193191457d50c795fa1d0c57c50c595f61cf457e50c381820492860c42b08d910866d2842110e142fe324864710e142f627084e310e142ee20d8694a173195c34850b78fd2195481b84511819326648a89f3067620fc0728c98a16b13745a250b39b3637ca858c8cb130e19d2857c0870116092a856c42b0a2642ae3e58c1ea1530a8c1558242a14f1ff44e885511b0a146c836842d1b49429627180bd1b09108627084210a2522ce19d8fb9116603da851c41b0d2d4286215867aa13f1d0c58f509d96ae1cf45aa509b96421cf459150998c8a2cfa839c37b20e5425e270865111a9425633282711ed5424e26e8546a123137446a508f818a0c62846c011001a00ea845c03f0491420e32a87292105422632b872d0d2d) (ReplayFast.packedGroup 6 0x1dc43b78763135a020c51b864b02f61fec4e889d7139e2f845ce86a50d4610ec8538851075a067450d85630d32087c19d8a2701e2480a853c00b0012001c309860f144e444c4c04509a4b618841a0800b0012001c50589c905ee1f943ec87e314122804015801b0052493c7988a230ffa27444e7855117d633f49308697145e1424509836b06ee270c4e091c9018636a418d925d03c617448534509945e002c0048007141627241a087fd139e274467e855105ee142446592591b06174c2e886490c8e0d0417b8a091402006c392866d0cd6369418b851710de285c05c836d141d49665f59259105914260058009000e282c4e487fd13a22fac4c488310f962824500801b0ba2174c28486730cee1c940f08dcea4c3002c0048007141627241a0925f8e12360a92ec3411412280400580090036001c1b58377138627048e480c31b4a0c6c0f1906d119619bc28b524fa49e496e0058009000e282c4e487e50fb200ac01385650a6615cc51152598aa225ac3358512a4a7002c004800714161ff44e4524f8b8e002c004800714162724310834119753b162f289808c43002c0048007141627243f287d90056009c31089d51e8e3b1429a50cd842e2e427d3c00b0012001c50589c90fb200ac01387e50a6a171c7a385651e9f0d6c65d46218fbe18847a78a43219a0f1442788510ee21dbc3d28fa7010543363f1802b0fb200a434b8a2f249e1884004800700160c144e18a0b139249440058009000e282c4e482f714122804012801b00521ffc4e889d7131233f45f08317063207a40f181eb017a031450982ed242a1b2c12c89ad042210ac32186a70ce610fc8664f4f801600240038a0b13920c144e192510012001c00583051386188492989d717c227444c487df0fc600940148f4f24b21b4417686cb145e09644d682110856190c6ed86a50ce6271439c87090dfe0adc11a52598012001c00583051386494c4e88cfd17d60bdc3ec87e3005600a44c2831703d2495e5179239a4861a5a7a7c009000e002c18289c30c42494c4e88cfd05ee1f643f18f4f145e48e490ac02500524852929c00b0012001c50589c924a649562b987fca4a7002c004800714162724928c349139549360f48de19bc21fea310c009000e002c18289c3143e282c4e4835b05ee1884925d18f13811886004800700160c144e18a1f249a290c9278a0b13920d6c92586210b062772310d24b143e002c0048007141627243ef82f7004e00943fe89cf13b62e7466088870c4204c4072918b0bc221441d6833b143518863ef81a507b20eb43108850a497287c0038027004a04ec09b819102121f7c17b8cf1075a492c50d524f801600240038a0b0ae62722926c00b0012001c50589c906b60bdc8c78a0f1396002c00480071416272417b8027004a0ecc92585650ffa273c4ed8b9d110e0cec1ec80e5034a04c2925c027004a04ec09b81a501ca373290ac2ed04c5282e5059214a46b1604919c86719fd48c635b86bd0eda08ba911c6470c9221ba909c25f04c60ac417951678856307c18d87cb22cd448e6cd851a9ffb0df440d4a0ba462282c5178ffd00160024003886710b2218c50f8a430032470438c882f1466279c36691df13093ff691a87d91036448c9098a23141628bc215923324620bdc0058009000e488c00c87191ffa1b344c281e91e6b3cd48404ffd8016002400380192246484c5118a0b145e10ac91889ad0db23c2c1be898f138231fc061924a941748d4918912324261f643f1800b0012001c01491250d8a1b4c3678709135a261400c924d1036282c89187e50fb2002c8398ffd0aba156c6b3807f08ad3ff63f2800b000e3ff430084571ace157a505c00b0012001c4c2830f0fbe1f945058a1f05a648fc5218cf10bfe15742ad884d06fe03f45fb524d90ce216450f8a4324930b4c91fc7431ee548d62c09122a463448c3ec800b0012001c91a8341103a161491889c0a46b1f643f18f4f145e448c9098a23085648d4486890f17a631fc91f9249142631ac925d1232426288c3ef87e500160024003837d138215d428d85c70b9226042fa85bf0b0246dc2ae52498fb21f8c7a78a2f2246484c511842b0fbe002c0048007046e07a48408c5b0e121c643888a33147627143b086ff0d720adc117523fa46a242c4f3890d17a61f643f18f4f145e448c9098a2308560bdc5048a010016002400d8007018602f40628a0f0b0a20741be89851062420471985d10e4a191c3248ba6a46b1f643f18f4f145e448c9098a2305ee002c0048007246a030c5078585103a0df491cca55130948d617b8318a2470bdc0058009000e289c91a923914460c144e1923f1382448c517842b23ed448e004800700160c144e19239144648fc4e08a2705ee1f643f1802b00521a5436286d3135a26148918445007e030c2b584dd121a241c4878943198231fc652846f1b0214546ab84cf0bc2171c0d292478c76203c31b52458e32490618c890b23f148fe004800700160c144e19239144648d417b87d9004e00942c69241102e491400c923f034a04cc7f481090c7a01fc26c52458d9e488c517523fa47e0024003800b060a270c1bd8a1f06fa261491c923505ee1f8c01482d307be24a4493890b17d60c5c0f48a2f224a490e384882ea4830024003800b060a270c91f837b143e0df44c28a1b246a))))) (q (q (q (ReplayFast.packedGroup 6 0x271432b9238a4bb1304360524b83d23d6e1a482f91eb61fea8d3c3bb0676062c41f51278e4642047f4c49f10593cc604d81409d8b4a142e383c91486286c1a4800b0012001c8d385650ffa273c6609127145e3fa42bd85890fde289c4e08f3109b613c47628e109fd3286c1e48a43250a469c8938a2f069215943fe89d10b8e0be40058009000e288c2e48981249620ac12b805b0056009c0128009000e00a41bb81b90b0604c451381091fd2067426e807d02a225ac1cd85bf0b82190413e87d70dea1a5a893c3490aca1ff44e78b9d18da275c4a189d119fa2fac2a88989046e0be45048a01004e009400d91c9224e288c2e885d3085649745da9291111a283c02081b90b0611c40988a27117e03947b391af1721449e1a485650ffa273c5ce89d717c208dc17c83d1004a002c0048007005215ec2c48a27138203bc893833d067628ec10882ed04ba1b2c4d68643088a3da441c86a2a34f171c11b834905f20f4401580270016002400391a7138215e43fe89d1131215445f58cfd1b524a1c51d928d145e472493d92919412280400d85d10186459c2158da503c641b428b528d86924a0e92f9282a50f0be41a485c7224e28bc94387ef2341449e17c83490af21ff44e78b9d251e274467e8da918da275c4dc8beb1412280400d871923924a343a48fb91722227c5da88fd0936449a947c3bb01d60cea946ca091402006c41d883d0f2606341dc84d109a62eda8d3c377234d4a2e3fe92899c2a1522943d18f14454a1650d83491cd94a0e01580290da21a4a940c4f10a693d1e2778f46a4ff0dec8d3527d8ba220b293dc9d524f346843eb852e9947328c18c51a7804e00948d35277804e00941a083470692283c51f84818b1a469a1e4c3c507910fee1fd8480879321841e48de8a4e7247419e5237a46e246a1f1c3e30c7149b61bd8c1aa4d31f74426526781e6151a333c4570ac50f263338825079149963078850a4b311147b143c98792181493350a782a216fa333c7391436002c004800724d21dc41e3877b0efe20943339259214e1fbc51184dd23722772853c00b000e00244d68a1b146e192c93689c924e6429c932843b0d4649d65f08d46a14f136c01580270016002400390a6a4db136c015802700160024003885b0fd22144853d0a713aa3d1c30b8534a4d71fec930c8cb139d199e50d92690ee20f1c3bf82b5057e002c3bd8a37000e00244d6864b104a199c93a926b0e7228bc0058007001226b400c8a1b24c249b451f52758016001c004873904ae136c3f39267214e27543f592751391429e0058009000e137c26e90a6a4eb1fdc0058009000e26b40128029197a284c36b825c997b086c1a98cbd0ff549a650d80830ede132c264877d0ef249a49329259801600240038019135a28dc39c886124d64962939c25706820d247f78a16a4b3192c0058009000e1c349398a3f13764962939c8d5119625ac4db89cf132a49c63c987f908c21a8a932c86124ca3ac2934c083099649a451f885b24df2094758526d8e16192c012802924ae23544b591cd142626dc4ca83790d460964162845b0f2d49a60418779146e002c00480070ede0064517877d135a08d426484cb0e720f149348a1b24c249ae17c9262a4d34994933c86110a1499626d800b0012001c411898109ca137c4ee89d50af6156a931c39d142d4986385864b004a00a446a88cb24ae26dc4e78a130f2a1fec162834104b149664c292578e76192c64f5253910e0f5a927c499093637fa913c3d902c2057c6f9521d85a20f5a853c9dd0c122602505c2cb1f721e5212bc0070016002450d83051386282c4e4834904ad3b462f68ed09f4f17e44284257a4a627445f5882f00160024003825700321f643f18621805600a490e425784ae1f943ec802b004e002c00480070c4227547a3862b0a69188685389db110e273c5ce8c6d13a233f45f5825710d2287c7d386211486002c004800705ee2824500801b060a270c50d8831105e0ecc19d8339062e0f640b085d1107a33540be82ab050e2eda853c25710d2287c9298fa7801600240038a0b13922e7e1a789ca8d430ee47dc883c8c43217412b450984f21bfa12bd2590a1228bc85387df04ae290c427884d03420bdc3f1800b0012001c4e88621144e17e430189810106123c27282b90e0e25ac3228a368c43429c3ef884f109a068430892268a13188485387df04ae290c4278a1b075a0d040058009000e0bdc3ec87e3005600a434a86d10d8626144d6821b06722e7c92c42578fb21f8c015802924b227445f592570c420d042848a1f24b2273c5ce89d7128627444c482f724c2286c1d98339060a286c8538509143e18841a0800b0012001c50589c913860e047d382570d96288c4d685730856190c33987090f8a133c23386a1249d49860058009000e272c00580070012429c3f186210a12287c92c89cf173a498435c89ad13b6221c1a082f7004a00a41d983390436284c12e82c507ad04560d280e5004e00942b281150266283a930c34105ee084450d925b87660ce292cc6210682494a853c6210682429c929d25b24a5429e2848a1f214e290c39c89cf18da318c50d524f88762e74636800b0012001c17b87e507660cec42080e50bc2444e2a1856313b9429e39c86210682002c0048007141627243ef82f70fca2824500801b0ed2) (ReplayFast.packedGroup 6 0x217431c4f478236016c50b8a1b04ae009c0058009000e00a485389d50fe63d1c1958a271062279c4f68e3b19b6221c3fd8a3f257e0dd495a89c1257703bc19f50a79062045608d805b142e0f2450f8a1b0016002400389e713da256c71d8cdb110e1fec51f8859257e334495a89c1067e0f6407280ef022a043495d40258792287c50d80250766290c003800b00120eb408d805b142e4afc4e492c110ba1fec00c89d117d64b1c3eb87f30fe2288c5178d89138a020e412800b0012001c95e8e1910aa171c2e487790ef626048538082a58f002c0048007258e188638687190c42271432b8a2ea58f002c0048007257e4b164e4811b258735ec3fd52c1804a286c1e48a1f0766290c4128e96a57b002c00480070bf24af295fca1b0792287c1d98a43104a216474b4025823600927f7c63910a2064c0dd4d9f8ad6384208dc05b142e0f2450f8a1b04ae0d041a78fef0fda28fa012c05b142e0f2450f8257004e002c00480070052009448a89191c7624744c4855117c224a44ed87fb147e1fb4195837306ea26144e083d907ae0b1c16982cd034e06a451d92b510c6341c4d692bf145e190c353811b1b3e275208dca091402006c35386a5096a2e445da842d18b619cc0f084a3217a144c08d8518a57f1b3c40b4d9f8016001c0048d07135a367c2228a26804b002c0048007004a24a466d92bf0ff6272295fc025124e2fac50d833b01ca016c50b8257004e002c004800700521fb41958375138203bc4ee8f471446314495ec98125731724418402594360ce401292b5147d009602d8a17257a1fcc5118a1b06760f2450f83d901ca009c012800b0012001c0d2811502661ff44e089d101de04342a892b8a57b286c19d80e50792287c01380250016002400383d9034a0454099880113822744077810d0aa227747a38a232577001c00580092573277495b8c5113014ade26f85c90a294ad602d8a170792287c50d8257004e002c004800700521fb41958373130a0f5c10d82d3146630bc51d52b38e721afa958c44504361d0c7af52af83ca0c5a956c1bf062d4aae6dd8222a5530c5c953c28307ad4a9636586b8a54723740f752a189661a8a94fcb93124d4a7616083ce9d2f095c02c8007075a214442786030c0a17e474b529b84f20f2c1cd52998b8e18e294bc3b305f20d0c4fa89fb121638ec44383171bb20ce273cc5c90bca39e294ac2f906860ec4079833aa1b3079486c529390ba2132672cce50ff94a462f684410a894a1e70a8d80a4ff1784426527986fa49de366881ca4c700ac0139278a47320fc66a88a8a42b192c46b51a1982633ea877d11b10613c1e69583189d2f402c04182bb0735367e2be8d9e9b7b13742b580c323ee0c64483890f198232946de405b8792016c02c830f0755383e36a837e9b37030c2b58d9b1b31372e40d88170da60dfa6cfc02b004e1fac8774a378aea3c1a44ec4df0ad636642f28e0e87930024003800b113a28fc1ce89c314360f245218a3713aa1fac17c83d1140200ac013800b0012006c00392770b0e49fc4338533234245b44e084db09de171c4c0881b144e17941bc80ef130a15bc01f8e1112ca25b467e893512d6230448e8da90b3e16740908123251e0cf4201809b035a084c74b4a37913a28fc51b85650aea49fc5074a378012001c005889d147e0e744e183c91486286c17c8d9f145e48544e083470186219c91c85e1146e1b4c3628985135a00fc10d8c9f01ca03bc4ee858100b2002c2ae85611aca115c25d8634993f04846e5833c946f219c3f485030056002c0048007005235646068cb5135a190432b8a27137628dc26e89850e9a327a8f7c21b23dd48e643387e90056002c0048007005226ec4c292391ab232d44d68a272497086c2228fa4a473002c0048007068e0be436786c5003226b43a1883b225627d290ac89d249628fa6cfc009000e002c44e8a3f073a270c1e48a4314360be46cf8991122248544c2834514a948560058009000e0de491c8019238228cc90a92629b3f227451f8d9f24c7283c925c58d24fd367e50d8009000e002c44e8a3f073a270c17c83c914860d1c0618d9f146648544c2916783d2459a922c0c324814856061834705f2002c004800706f21b3490a92450031367e8e08a3b1b3e284c1bc92398daa48526cfc6431b3d227644e9262a2270adc35c4ec5845e1b0244eca1b0792290c0058009000e3b144c2924b145e48e43f78a230fae1f4c3ea834905f22824500801b0ff627444eb89cf19fa2f846368b9d234e4a1c94889ad04360cf419c8ddb0772271488987390eae1bfc5c882650ae62274327864d10e202f4852831b0ba2174c0f28bb4913b280400d896b217a077c44e511381ca002c004800710761aa42f0843b22254a460148a1b0792290c0058009000e3b144c2924b145e00ac91c87d30fae1fbc51192870d260be41a487fb139e31b45ce91a713ae250c4e88cfd17d61f545048a0100361b0c00c91430ae64a4441e883b077220c42e885d323862ed45c88319117e144423352918792290c0058009000e1ce439e89c50dfa1bfc13c822f0d821304247808308aa182c946c151197e16fa943c3490ff62744942cbeb248549ee3a9889ea4730d2401580290ff627445f5927b1466195491c527b86921fec4eb8be113a22fac015800b0012001c014821b1bb6)) (q (ReplayFast.packedGroup 6 0x207a963c6d5258b1fac61652c1905219743bb8508870b00fc1c29086a57f17946fc47a38f4618ea63ac42b18ea405295ec5f925254ad6091823d07b94ab622292838856440a521c03f1485498e2e78830a2cf030c18f5119817e0c7a853c5ed19d93a5e2728e96a02b07a48b387cd183d3fbe3a6883c9fc3107c32386769d2f17942a34dd5917e13526adc72324f9290e21f846c947713542334a2f8fd6161c42c881a943f0edc5db4a1b8bca20fa50bc00b10e9284e2c681369413470400c4a0189ba15224acc5bb1243132c37e462187a20eaa1e4c7790c1a21521dfc17f030220fa12bc445251508fe42a87a710a1046e2b487fc822b15cc6c140839df6152202dc2d31ee500ae417802997d6249a013c921077d00964ac86968037238c110400985520022005c1c72559002614f83d6800f002c0048007023600942b281151392188451d8027145e006c9418a128037002c0038009005226b40418a1b022a2724012856502360f2450f8a091402006c40089d7139e276c5f08b9d110e0f5c1ec82cd058e086c19c87cd067e1a9c352817d04ae08fc25a816109462eda014c05b142e009c51787f10c4228ec01580290d863562511c30109c625aa013c027047f002c00480071485009e0058009000e04544e483c9143e046c0418a1b004a15943fe89db110e0f641eb89cf173a275c4a189d11312016c5048a0100360a1412b81610946225c6d288dd004e0cfc19c817d0f9a0c0417f8875083e19dc0f6823f058e11c423684a7113d009e50482570946006c08d83c9143e020c0058009000e04544e480250aca1ff44ed888707ae0a141ec8161176a254c47f89d71286188414f802705ae288c11e842b141f11c41c2c46d094e135212bc00b0012001c08a89c9004a159408d8cba804f282400d8a0f176a23fc12b80270052016c50b87f30656188408a802507920a7c16b82370b120e12507c0250792287c0d48589141d18860058009000e04544e480250aca046c02d8a171ab628bc3f886209ab7001c004800b0e32290e08a92c4947f02645d34a33883a2e9a513c42b1b2a1f2c28b4083810628ec1e48a1f14360ecc52188251d2d020e0058009000e04544e483c9143e286c012856500b6285c5be89d117d60ecc52183ad144e1f5c3f987f1144628bc0419014944f002c0048007022a27240128565023618866c1800b0012001c3104115a57e002c0048007004a3fbc1e48a1f00160024003805b142e095c01380290fda0cac1b98985022a006416983751382046c50d80ef144e292419d4a278792287c0058009000e016c50b8257004e00a43f6832b06e6261408a801905a6009440a811b00560f5c4938beb147e20bc51987191ab5045608a8a430016001c00480251fde289c1e48a1f14360ecc00580070012016c50b8257004e00a43f6832b06ea27041b98985004a2054409856502362824500802b003603bc2f685ef0b0e288c26e803f240e28cc6ac8a2f08563f8419f833b0426085c18088a310ea375488c843c944f0f2450f8a1b0016001c004805b142e095c01380290fda0cac1ba89c1004a159467d89f512ce16042c38a27144603bc84941158016001c0048025022a3fbe2c089dc822b002c0038009022a26b402d8a1704ae009c01487ed06560dd44e08373130a00942b2811b0792287c50d8587144613749034a3f8016001c004805b142e095c01380290fda0cac1ba89c106e62614012856502360f2450f8a1b0f9e481a08ac00b000e002402d8a1704ae009c01487ed06560dd44e08373130a009440a88130aca046c50d802b1ab21da45178115144e03bc51f8587144610ac7f0833f04221afc41284550c0621327f0c03f122a246448d8551128632944828dff210e048c84985c7099e36860d28da09e8f38ec4b38fe0947f0eb474241158b02009202cc8571a0d009600380090016016c50b811b004a1fb44e487fb13a22fac7a38830804b001c004800b00b6285c12b802700520cac012801900b2188441740598792287c50d811514860ecc08d805b142e279c4f68cdb110e1fec1eb8a3f05a60dcc50940258792287c50d811514860ecc00380090016009417f83010f9a046c5048a010036016441889e713c227b471b8cdb18da221c3fd8cd5107a20fc1ec83d7147e0a8c0c088631a0e4ad45c889ad10e210fc353405980b6285c12b802700520cac1e48a1f1436045452183b3000e002400580250236171c9318a230b9226047a38a3f06e60dd44318d07130a27044d6821b00b217842fa8cfb144e27d40778e3b067d016600580070012270450d882b0f9e0f2402c86390c6a06ec26781510b7e481427b89dc9e8f286c2e39263144617442e983c9143e045452183b302362824500801b0ff627444e789db17d631b4443882f107a335441f83d907ae0a8c0c08285176d045600380090016016c50b811b079201644128f470b8e498c51185c9022a26042fc8fef13921fec4ed8887214e4af451d8e9790ba3a5a95ec0070012002c02d8a171e8e171c9318a23022a17244c0811b00b20f242fc8fef13921fec4ed8887214e20bc96387190fe228ba7f7c82510b233447f750a78016016c50b882f0e1217e4412811b0792287c0158029214e0f6451781a50fe21a5c31b87e10cae16ec25c8490a14f046c1e48a1f105e0f6438c81a51476) (ReplayFast.packedGroup 6 0x5626a2ca9d0bfe45622a0c4e52056286a1b6c7390ee61e543868aac865f15b45488d451552368c19786c315621b1c544854101ca2914048808f010a281c07780f301e20d4c5428801027204cc4e889cf016633f46368b9d19820db4706911d111237945ca4e0d9b463514554832f0d8e2a241a9880113a215442a080e5011e02440778a85026602cc99685c71e1237cc54c436d86a60db26f2c3b90e9621021b6c07300e201d417f821324b62a541b690fb21e122266368cca865f15040728091011e01cc0388075154a3cb49968e9d13a2273c67e8c6d107e37943e78a91065e03bc67d8a85152a04e4099836d06ee02cc44490f09bcb2a9474e89cf18da3cb49968541198220fc41d82ad03122914042929117222a445228a0701e20ccc8b54da38a8203946a28aa9012a024c6f287fd13a2273c4c48c6d1b4619043ea87e10cba195432f8aad154a3cb421a932d0a5a20ec6fc8a990e722ac47c58d949b473514554854101ca37943fe89cf18da33044e88cfd0aa214e4048808f00e601c402a80751c1a2a94796932d1d522a6441d87390d6e10ec22a8545002a13cc20387cf0a5a14bc3f980b301ba43c409c831b1d5e07a46d14ec38b860e443824ea981ca024404784dd0856145c05981331bda2a12706cd45155215040728de50ffa273c6368cc11c1a4cb441d873924be4cb429c80751d521fbc34784311d6b115435b4ea9953213747c985449c1b15040728eb51bcb02440478ec28a831fe42a089d11d522fac70645418a822a646f28d450ff21ce426e8aa9139e33042a38549265a10ec7738f2c8a833c242a04f8b8e121f0a2a0cde51a8a2aa429c932d2666151c2a5843b1d3a273c7548b9d26564acc1088541152137967c58de5266e2a643f78f090a5a4cb426d9334a66f13743fc89d1139e2fac66085471c1b32fc9964de58836379499b8a991dc21fe42e389cf265a383299bcde51e124cb499ac547266724144ec8e9c9bcb01cc038807509ba139454c8aa11bca175c9964de59a8a2aa474e89d9194a273c6368f8b09ba2a64218807100e601d42728aa10d0e1a0c3618ab10d8e19547548df90e722ab47b5916d151202cc9998a8506d23792999c0cf266309ec4bc4f8b9a8a2aa4039807100ea2a94796932d1d3a3aa44e889cf0e7226245ce8cc10a96151c74b918b0876136c3e587cf15422a649988a890d962ac439e8f15155a209c7c5852d083610d47248b889f1701cc03880750fe61b0487882111f162a42998caa51d3a3cb44e88cfd131201cc0388075266214b429787f3016643c41af8f02a6632a9420d84350cee10340f48a8d0fe64cbe4158e08a65b025404885e10c6d4cae048808f00e20d046f38a85265304e409d80a302113b0e1a081391d47379c5424d459d863a744eb89cf17c215b46a28cc118da291404a8093010a281c2228d810a962e9c3e584e909ce1ce43a1874d0eae20fc3538ab1155a0624394905f1d461f0a761c07100e601d42f28aa10122178404a86370bae2a642b48ec29a8b2a946a28158a64f06247b4532589ba3602991c7f301b214c2990c6770f9a0c6a98fcb9915613516990931f152a025404889cf18da39cc31b8d4515213abe1878eaea63f21a498f53218ff6056477b931fa3822ac298ec4c908314c6e17687c0a6331c2c37345418f9e150298bcb89086938d64148e34a6234c44195531587460e9402f53138fe20c1c32d832b0d224c460ba930f8536017a5ddc6650de20a645dd8f6ea2af0a848ab52298d9a31da8a3cc2519822e9c2a2854b0eae1f2c27384e924512e9e6128cc1228d26a6143831300a636944b589a90cda070c393865110dd144620e8511063e0c6414381c105fa2e9a4fcc56b1b3124ce49989f8a61b15bc77f530b8e163652983c4ef260d4c263f4865b0d2d4c1e3f5857d0a594c1627f84fd1395419e0bc805e9e0313ac8334c2b82ce05520adc9350b3a464c41f84b1030a026c0ad8f0082bb168c2ce818502ba30aa981c98b12164c068e78676a5ff1b2c97ec22b0d71375e3918dd6a5f72a44007800d0022272a97cc6590cb6272a97bc83d19aa0efc1518b90944f15cc51352f58046008433d52f394460bfc43a52f180a626a439352178cda473a081c4f1242e35a2056c0ad02054bbe542800f002200344e052ed85f20d0c19c52eb95fa2bcc2228efd25d31cec57d52e785a22eda610c79107bd001e0038c20a2cb001c8b251a9800e46a2908c0072421308e0038c22a11b001c8465005800e401280bc007202d01e60038078a007001c8014077800e01da01cc007007101ee003807a8077001c01d5001800e400201ec007007929a60038a68a033001c80c4c0f800e303a7b7c0071edd3ef60038fbc9ea7001c7a94c11800e30425e1c0071785017e003805e977b001c5de4e01812a024470052e58e721b9a8f5c34523d54b8e0ba8530a5c3179441d52df910e0f7a96ec7390d81307638c8c1c9e23001c96e436b86d63c428d8c4a923614b7639c874314d226b296dc5ef076e21025d2c42d084a2e9296ccf9b0a691aee32e87610d754b5e32192d314064b5496b52d18a9212cc2a34a03983a280c96852d7a0be2e44121828517694b5610c90a90d4936862a38da1023d4b4e0f392d183c22e9a967c2f913954b360f182fb063534966928516a597030c63a52c98daa))) (q (q (ReplayFast.packedGroup 6 0xcac069858e9b2301c403980750fb61f841f781cd0cae196424885bb154237bc54e84e50dde2ad432a8aa90cb625e455685650faa1ff46c889d113ae2a648a58be11be214d40698ee721e137c632a8aa90cae2ab432084451fca1a8c55887391e2937be038807300ea1f6c3f083ef039a195c32c84910b762a8432a865b12f215946f78a851be236442bd8a989be31bbc6f38ab49b231bbc55a8d5b8ffa34fe4e889a997d64ae20e6c56507de1bbc55a807300e201d45528d3f0cba199433189790ff2025c4e8855117d607341a08d9121e23bd454c8d5b13522a746f78a8501864adc6f84def8fc203ec33349a98dde2ad43fc89d10aa233f45f591c91be6031426e8a45010a281c4d48ba51bdd26a606289890c8229140428a070ce619dc38c89a89be713745228085140e4b346f985170ba6174490f4ef580ea01cc0388d9121e234fc3328e0d0dde2ad42b287f913a2198c4bc83ef0fc21f6c3ea8535014a028c6b48aa11e2e3bd454e4fbb8b9a20d278bc6630cba1f843334ef58c8213944b58ee785f22a426c8c6ef156a159469f87f913a21544331866512f21f843ea8d911dce198c33289790dde2ad43fc89d117d60fbc039807100ea3bd454c4df19be22a8277acdf11cbf4ae45504df18fc21f6c5eb4def8dde2ad43fc89d11312190460f41cd954a1bbc55a87f913a215444c486630cca25e43f187e10faa19040e68d910656077433b841b0a6a307c54c4d9187de1f843ed807300e201d405980a501a616fc54c92b71541073655286ef156a197455487f913ae2f8446289d11312276c331866512f2025c370864100e601c402b807521e208346c887230e4a37bc544835f03d219dc96a8269039a0fe46bfcd7f0d4d07365038085112e29140e6821510e909a667e8beb1f760c7a0e6ca45010a281c44b8da510ea23d417d8269039937be049808f00e608d412c4d918dde2ad432e8aa90ff2275c5f089d117d62624331866512f2025c1f787e10fb61f543208a450126023c042807300e2281c03a88351bde19cc72781eb03c6106c24f8a8904b2084435383f910de36942e985cf15322a8429a80a50b7d34fe5528641155a34fc6f843ef8dde2ad43208d9107de159472f8aa51dea19745568d3f0e2237ba77ac6ef156a364455c83ef0aca397c55285e1012a024c55491c10ff22ac44e889cf17d631b441d873924863a4e30f87c49cbf1bbc55a8ab90bc23a4c76c43ef9cbe2ac43778d91157217843f087d50c820254049808f00e63bd44e889cf131231b441d87391e2a14b454c8e93154a365460f87090e2207743e287c3155a197433286db152208d467d825907de2a52749c6550cae3a4a78ac0950126383433e867f0f853bd63778ab50ff63bdc0ac4e5f8dde2ad46c88ab9065e2a742f08f1513ea336c3fc87fb0ae63bd454c4de59cd220ea6c8cd911cbe2aa46f280570e66195c39b4e5f80ae197432a87349bcb21742f086ef156a01cc03880750bf237946a28aa10aca13946e3d2870ff136466e38e5f156217843778ab5012a024c039807100ea17fc54e856d0ff2273c66085f910ba2a843e284e50ed2364272fc7e10faa3c5c2968a9921ce1bbc55a85731cbd439e039807100ea17242fc8aa09e2f17843778ab500e601c403a85650bfe2a743fc89cf198217e455084e51b022aa432e86551e2d397e3778ab51ae2397a797c5c91b55371e2ff8dc69d031c646bb4dc7881a371c21a4de590ba05626e3c6ef156a2a742f0864100e601c403a86550cae19f45548aad1b8e2ac439d85f9154213942b68efe9b8f025404987c3108a1f22440c70d1d011bbe3778aa50caa2aa432b8aad11022ac439d80750cb21244873856506421f843ed864100e601c42c3858115322a7426e8dc7088a3bf430f88590b76379455c48818dde2a9432b86551552439c2b28321012a024c048807300e201d436788810e12161c43185810c762a643e38a9d0bc213743c58d811c0225945508beb1bd717244164881812a024c03980750f861f2442b878a8ddf439c2c38a9911022ac437786d51512439c407842b1bd62aa42b28641012a024c79787c50e1219cc4c78c4b0b02163454e92ad15093cbe37790e7101e37ac55486410e72371e2b28321012a02442c0863b153a178426e8efe8ddf220455890e7012a024c6e38f2f0dde218c3e44f2f812a024c79748818cd2439c19087e10faa22045468e0d22d62a6429a8f1701a619943318978a2d737ac38c8aa923822ae4190864100e601c403a92b31af217247008aa09bd7439c32e8dc6925f27a46c44881a1ce190449788810cba37aa440caad1a7e22026f5caa9125e439c7858deaa1f71c647274dad86ba0c7a497d0e7125e1634542492f8642439c3348dad21f62a64215898f18fe1594061851709ba24ba87dc7e10faa3b9a6d6c98f18fe439c2c38055061e02cc2b28a9901c610ac2c28dad0a2d439e19087e10faa439c54c852d081a43ec21a515980520f62873c15922b243ec552916b0c8210ac87352b390b2470455c4f159e2a20ea8b5d0fb0e322a9287dc15921f645664318ab0a1f7195c556815906420254048870d0c6e21642f08f8f157140ae0a985c29f2726d47c5cbeb1b553cb6706852c9d5f11147574ee79c1a14d2757c42b0a8a19cc754c98912c9383620684349bcb17945504da38b02) (ReplayFast.packedGroup 6 0x2ad426e8565012a024404787391d323bf435185e1132a266c5f0863b0aa224144eb85c70a921ffc28a80e5068202cc0984de79a8a056426e8565012a024c04887c90f8e1c2439c87691d322aa42228efd0d4617844ca863b17d647ca546c95b0a23279c95c415b950a14442b58ee902b62ad46f387fc82b72a3455c815b0a221374542856b012a0244039807100ea0c8431d8e010bc22a844d489651c493f3636288189dd3056c4e88beb1f9a178404a80911dd13f364e78cc10a221374542856b1c492a360ad81590a2214e42818095012602445468ab11f9a18ec2f090cd10761ce43e3858f0a222a142b58a45010a281c36786d50d922a945448aa9255a11148a3893ca19b144404a809102b63f3431d85e1151a2ac426e8a850ad627d44f9896717d636045548f1b105d3f36281815b02b2144429c83210b1d2a36288815b02b214e42818a8d0b1d3ba665f863a951b14440ad815909ba2a142b5809501260244190863b0bc23b4c5548a8d152a3ba43f6836f10320fd436283ad154a3f3441f4ee980e601c403a90f1152203bc17c83471b792a36542856b09ba17847698aa900ea01c42818073151a43c499b8a90951b0f4441b85390fda01d40388615039a01cc02a882b060a300427f84fd0b6a037c4bc8455151a0cac40a86bd079e37160ea839a951b0c14039807103a20f3c1cd415b8a221374542856b02b6174c2e88ee9156a2164433886315722a545588a91266e2a341d9834d01de07345228085140e4ad45f5882f0e121c643908aa5176a37148f28a8905a60f5c49489251c76259c666833f263e433295ac3b3069a03bc45c8915124e25944f9833f07ae38442a492d1107a0024168874325694cde1a680c305f2328c8b552b5810a29145038da523aa0bfc44d88e7176a470c5c8833f034e4ad411153358e960ee441e533390fa4cc64c185f29dd314443fb807100e601d40ad85c91542171c29c8503012a024477485f90b1e18da997c7211b054cb615183d6a6572e448a18bb4a63f03b42f78546a19f12dc8674ccd998231b46664ee99dd22ae296ac4ff02a620ac2df4f81948a02141da83b717213ba628187f70a2214e42c7832e9d471c346c14e2b875a2f44548415b950a056c558886310d22ad454a8cb91c5538c61da8d998eb220f20adca851972056c55c886110b22a547158ab482b732e4038807300ea056c550851109ba2a142b58503039a1fe47898ab5154a0c8443387e9152a371469b8e31105a279c4ad8ce90a26366420d8a8d0d2a080c0ee8a89194300fc1b18ca09c630734384870d155a209c347843309fa12342dd8e311f013716190880f0d8a4cb4774415b950a056c55c886110b22a5455a8d3f1c55056e2888a850ad6056c4338d7115691bee38c8d7282b714442f284dd150a15ac54a86fb154a056c55a88631e262ac20adca45010a38ac1b3815a8df72a14288856b152a4b5454680910b221bec04a853900ea01c441b86150c6e1794281858f0fe2144426e8a850ad60734407931e9b4733ec5484511950a0254048807300e201d454e8bbf0a222ad42c08da30c6e216443388630bc217d455c8a9515622a842e484df1d462a942ba84df0b924cac36286d315522a243a1883b13ea27dc4ad8e3713724adc289913b059e109c20e8dc4a6571fa40e6931f952233ec69bc9f513e6256c5f58513105a106c69b52d58b9241ee0618d1b9062346c95b4ea39b46218c55885751e25144654285771d462a942888367152a4b5455c907b1a794b564308d44a0f72fac2888367152a15dc5df80950126024441787f90e121c644e78ab118da21a431d907b0f8914462bb8a9d148a0214039807100ea14442f085ff0bea2ae455085c909be1ff40adcd8513a2273c636815b107514462bb92d500e601c403a842b100227444eb89cf0aa22fac4a18c6d263e2ae441787230e4a14449958d43265e2a842e49130a65f2a745df842b0aa21c8c3928711155a1c645228085140e13dc41385bf0b7612349988a370a2e174c27084e3112e4cbc43a5331810a281c06080531136255446f8dd5210e07b4997c1bd02a625e2995c7cb0c8e19246e28516a63f217498f530d9056073441d8df90e722ab437f848d266114462bb87fd13a233f45f58551148a02145038df3106220bc21385d30a214b562bb8bbf153a0254048807300e201d431d85f51ab62a82751ca850aee2a740e6807300e201d47518d830ffa27442a88beb19fa4ae44188aa10ba6174427b92d5151a1fc499752d58aee29140428a070a2237ca6b8cd7125714ace1858978a50f12a425b8792a43f2a448b5c3b317a13c7624685ba9e2f24144ec87f89cb339641eb4f158c964c3277ac8cd03553b9e04a80910c6e17d41978a9c9be70d848c780c3187137c620984569bdf0a141eb4da78ff22fa433b4d918ada369c7f246ef834e0f620e6c6ef156a07342e38ebf0df62efc2b48f1c87df1c4433a41cd87de024404a81cd0c6d0dae70a811a839b0fbc3778ab50fc21f6c3ea807300e201d42b281cd0caa195c32c865b092225e42dd8aa11bde2a746c88a851be62a64067853506d637c463287fc9be7196c3778ab50caa356c1b5c093011e01cc548823506a60d3c1a48a89152a0dac5464d919bde073432c865b12f21bbc55a87e30faa042c6c8834106c20da45468a890406)) (q (ReplayFast.packedGroup 6 0xd5499a843d17222efc6a2cfad15592efe0a98a4500e601c45038075091a25e40de8871073a46b4878436d888a3dd20adc7891ed505660028a99022e2a544308ab910ce2ad41978589150a187c4348ab10ff2273c6608c6d148a0214039807100ea20ec41f88890e96056455084e5263e384461a4159822e218455c88691562273c6368df9155a27445f5808f000a2a6427888270b7e16ec92181532619045e047800515320254049809102b218ec2b285870bc22ad408b85f91572056c55887f913a2273c5f58c6d10761ce492187c482b70254048808f0c76045c2fc8ab9000a2a640ac8587156a17842b287f9139e31b40ad8da31529056e04a8091011e18ec08b85f91572001454c81590af62a742c38ab50bc2162454285650ff2273c636883f075a276465289d117d616440498085140e32e41fa8341105e1c7c390897b02c605846f6811e822f001454c81590af62a742c38ab50b122a1404a8091011e18ec2f0856500e601c403a8aa109ca38743fc408f800a3c2454c4005800a056c04a809100e601c403a84dd09be2a745df8aa10b0617d431b40059a8a001455c815b011e163455a8583153a0db46c685c70ba6045c5588e011521389641f8e1f8312151a700c7f9139e333463689d117d629140428a071ece4cd49954117822e2a546a2815b011e163455a800515721fe44e78cc118da160c54e8503012a024c04888691fae178441f8d81075a2aa41fa8f1b0682360a6c6c15b011e163455a8d451d7d0f6e6c68964811f351408b8a95000a2ae40ad8091011e01cc038807502b2219c55a832f177e3b9c55085c91c02145405983db027538062a88d3c9a8b045c6a28a9487b70d04736436d822e2a542e8836d105a279c4f0895b12620f6c6a2c56502b2219c2b98ab487b717440ad8095012201cc038807507b62a745df85830c6e17842fa8aa109be167424a851287b713744e9436d8ba2045c54a815b0e3e1284558886902b215942c68583156a2a7426e8ee0822f056c1ed85650b062a7426e8e0113a22fac190855113a6045a190c5d31061045e70089db110e056c1ed8583153a159426e800515720c8455a89cf199a31b41b6810b148a02145038d45022e21ec5da889f11a63e040d5883d0546394c1ee4e0187b6159419087f91569045e522808513a2273c5f58c6d199a20bc44f87250e2e1c841da8aa5155a2ac441e81170eb22aa26a2c15b07b6160c54e856506422ad41b6810b010a281c4668da50356394c08d8d8313b60a1496f49d38ba2109c2894543939e31b46d143db800a2ae41908ab5012a02441978bbf0c6e17846d1800515720c8455a832f177e01c403980751dce2a842e48e688643001455c89d306410db60028ab9076e0c8455a836d07b620fa190c09102b616340478503000a2ae419080950c6e17846a283750272039441f89f513e6259c2a18a9d09ba387a2a1cbeb0a853516039807100ea43c46a2837d15222a246f3d29719f53516048808f00aa04ec09c80a301c1150e0488321012a056c2c6863700e601c403a85f51cbd0f6e4fa8cdb1ca649521b6c0051572056c039807100ea17bc2f58a9d177e2a842c18ee6800b056c08581cd012a02446a2885d10c221645588a95156a379c70084dd1c4a171c2e985c90ba2439c31b87f913a2275c4e789db131226e45ce8cc1110e0014554854323161524968843b06da06340c083db05a62a2478686bd0d821b1c76bced715493c361088a911dd30d3c19f436d80e201cc03a8aa1104620dc78685f306da25f442a83ad21f1150e6a28de702b6380442c8ab510ba2ac471290e70ff2276c44389cf198227445f5807100e601d42e48aa1104617442e984dd10c22a540858085140e150c39c90cf10aa0eb47748f0d228621ec46990cca1f32334866c1ab07b53c365228085140e3b8e16592e68a8700145548d451bce056c7008859156a21745588e2521ce1fe44ed8887139e33044eb8943137201c403980750b922a8441185d10ba613744308a95106e042c0428a071d32369444b887b12fa223c46985430a8a11047718ee981e62a42771ca45010a06ac44f82cb06da3c322a1c18b0a8617cc268846f23c2010274cc72105a21e52002cd451bce056c7008859156a21745588e250ff2273c66089d717c2250c4e885510b9213744308a95106e291450384451b0215240c58e990d463b8c327864d0a2e119c04c84a9000a4cc2771c4450ff2275c5f089cf198213742a485d10ba629140428a07083a2a441a780f10d3221bc9978da49d33291404290cf0e8e4cca712cd451bce216475f8ab49c032a742c18d7e9bcf351442c8ab50aca15a46bfc09501222a745df85ff0c6d35160ad810b148a021450381591a8a15942c684dd156a38946bf8ab11aea3b8c3fc8aad083a27444eb89cf104215445f5893512862f8466085151bce2aa42228d810a92062c04c8a9124fe1ce4354869904362f7c43784d1111643e26f3c821039a01cc03880750ee621342f085f91542167441684730e121bf26bfce251a8a056c0ac858d156a13742b28de71afe2aa436189ab154935fe6f38e2502b2351426e8565012a024c70087c50e1235bc6bf8aa50c961ca45564e25812a02442e390e70c7535fe04980950f8a1c2422284dd1ade2a943688a891b1a26546bf4e0182b605646a284450b1a) (q (ReplayFast.packedGroup 6 0x1ff26cec0d91b1b0dc41954d7f8b160df440e4d47904a1f9a6a2c3b325d932be1af92c298bf075c1174bbfa4e6267255cc85b205d2ad613d86fe956313dc62f4aada3be47e2554cbd31a8d2a968c687fa953b004c0704a9987620f62548c71923d52a261ec83df05420b5a542c2f90679291e32481bf0ce9291600b8454940f36ec110497992d62592442c89f108f1d6441e82a9022d21163f591e70a621c7627984348df732bc19e4621802a03721ddd07302010cbe734883c83b3005421a41cd850a0f7a0acc3b7107d045e32186a4814f0d943fd40958e3a3692049c3b30c86086c61f86a4812327d44b39092811f3e2441e40858e7a01d67ea8e0680e7086c4cb4071881e115a02bc57f0ab901560b083d8800b01540028a99010a16245428159022e015c55c8859156a394c42e8ab11bda15b43fc89cf19822e744e888a117d62094049807300e201d426d84f11542023c4238e2b1b461f345488aad1c2235d438685950dcd023e0028a9909e213d427989791c261f941cd827b1a8901560028a99010a162454281170c3e056402b8ab910b22ad4729885d156237b42b687f9139e33045ce89d717c227444c48d8d104a024c04781cd00aa1f9c17b830506160c347158a9112f2037442a80ef0a6a0db42188ed71551021602b8ab91bda045c42c8ab510ba2ac46c68825011e001454c81cd012a024431b8a07108a17e45568da303b1015e0ac8005153201cc0388075010a2ad402b80a7150a221487883431521029e1a68a9080af02440478095000a2a640428ab50b0e18dc2f087eb106e024c0ac81cd00e201d41978057153a1854278882b107627d471d83ba80af02440478095000a2a640428ab50b0e18dc2f0809300e601c403a8f41016620ec4fa890b1522029c047800515323d0427793070fd6045c4318587039a015c03a830501a63a7c3f3855f105234b4203873312f210d40fe913c8a871c3402d432f800a2a64542888500aa015c3104085812605640478005153202540488085153a15ec72986370bc24172053ce6121e1021608b883702b20f443fb886b0f1a024c0028a99148a0214197856d0b122a141b387fd13a2273c4ec89db17d631b46528887107620f496d85ed0bca0ed47c0889f12de23f405388310946175402791d702c605846aa82d6814f001437d8a988127045c39c80a7104a20a455c8aad0e7a1d345588aa910c62ad404985428df7162454283671b05024e04a80930e121c443e186c31549150e0ac8e532585029e08b80a7155a150c55a885910c636722a1c0a7155a0564047809501221bec31b85e1140e35fc7298ab90a861fea503c117065e15b455c885d1562224e3868f8c8df7029c5568159022e001454c85650b122a141b387fd13a22fac37d8ab910ba3eb455846fb82b2001454c8589150a0d9c2b2857b153a1ff44e78cc1173a31b40538aad0eaa1d4c5488a45010a0ecc7b38bbf1721029e08b80a71dee029c08b8863156a1fec4e88beb2486045c0538863156a1ce442e8ab90ff6273c63689d7128623144e88beb1312291c552878d000a2a646d186e102b20f4404a8093010a01cc0388a0700ea1f0c98b8e7d0aca16242bd8a85153a1bec7008aa90fe61b2c8788a89239243d40f49127215209a44494e7d811e001454c805700aa3ab42964a47822e029c4318ab510ba2ae40028a990e72368c04780750fde1ca47008a9d0af63b9c523852c9c03045c053885d1572218c55a800515321ce46d18159039a0cbc2b68589150a0d9c3fe89cf173a0eee1dd87e68df7045c4318ab50ada05640028a9910ba2ae41978589150a0d9c3fe89cf1982187c6d1808f00e601c403a8e1d154216ec700848d0df625e270ec4e50bca3602700c1531ad11bee08b8863156a15b40ac80051532217455c832f0b122a141b381cd04f6497c37f43bb85ee487a053c00515321ce46d1815907a2045c55880a71572216455a8ded0ada36343fc86fb13a233f41dd4ded800a2a6454e857b1afd368e03a84f109ea13cc2478c0912f136362b687f913a22fac0028a990fde2e645524a9582c625ea37dc1cd0fcd0eee1e8808f000a2a640e6807300e201d43ec87e505ee0c14185830d152243c45b8897914e24b62053c739022e023c0028a99039a0254048807100ea20dc43585870fd618dc1dd861509e245b429687e7014e29c495943bb8122023c04a8637000a2a640e684ef0bea07660ec87e682b3045c0478005153207345228095012202140398071140e01d454a886110ce21a455c8ab5156205642b2856d0c6e3b9c54e85e1154213bc5488e7d0ff627444e78beb18da20ec41f8df9266a1ce43a483bb155a2e4441481d90fce1fbc55291431b1a3a420acc117152a219c55a8861157221a4558808f000a2a640e68a45012a0244042807300e2281c03a87f913a2273c5f58c6d02b22a742bd84ef0c6e3b9c2f08aa1107620fc6fc87390e921d2c5568a9107762e4441481d90fce1fbc55291430df636362e785cd17690766414808f000a2a640e680750fb20764186852d12f229c62188a70977f291450380ef06aa10f419d82ff060221c20acc005153201c40398075022e2a544308ab902b2179455084f10bde17b44338ab5065e1624542861f10d22ac43fc89cf198231b44e88cfd17d6023c5228085105616ec6b48a9101de) (ReplayFast.packedGroup 6 0x19143e98615109a2c043f58af109ba2a2c52987d71e8a26349a689e9134a0c0c41d883d17fe1ba42f685e50bde11cc1538af5172216ec47b85d9039609fc02f430386063d163708f450b8e1f5c30a87d30fda1fac57885c915ea16ec23987e917fa2bda7a2c7ed0fa618544268b0115f61fac57887d70faa1cf43a68afd15f21b2435b83030b8e172457a85bb09823d12181c7ed0fa618544268b010e9a2be43ea873d15fa1b2435b843b0ea61d543f48af70fd62bc426e8a8b14a626344f389671c5e0c0c5c84e2f8bde20fc0c4854c86071fb43f48af7131a279c4ad86450e221fac57884dd269a2854529830306020bfc43884250ace144a181c7ed0fd22bdc3f58af10c8a1c4426e934d131a279c4ad898b1c5e0c0c0e086749c5f1fac3f68af1013a38ba0e5c6e90396099a497c9a5125d4bce4f9918f97d63622889c2b91d5f490c37f426d800a12340a5815300be2eec03c413d8fa61f5c3f687eb15e2137430a884d160204f457a8eaf0b8e16fc00287d30faa05ac5de826d00bd3abe3f68eaf22264cac57d51138fda1fac57884dd0fd22bdc3ea86450e2226349a689e713c2259c636883f107637e43a68afd15f21b2435b843b15da0ccc2a6413d8fda1fac57887d90fa61f542e48eaf231e278463689311076167c09e932b15f61cf43a68afd15f21b24889839aa31f1fac3f68f8fa5722bc2757c7ed0fd22bdc3e987d5075a0ae441f89f317d620b44c687090dfe2bea30ac7ed0fa6463c30a8b0110b2180c302884f0f630f2c87846158bc2463c3f6861515f21fa457b91c115fa218c3f58af11f1e3abc3d892f326ca43c2979c5e10bee4bca9b2c7ed0fd22bdc3f58af10bc2185457c85fb25e72bd42e489de8f631fb43f48af723822bf417282b305be1ec43df932b0fda1fa490683aa8f631fb43f48af723822bf41718ad505ca2bbc15787d30faa1ec437f8aed15f644d63a680929d5f190c26e87c50e12159c7574f8f89ba133c2b3842b088a4bca30ad18f0bc21fac3f68af109ba1fa457b87d50d363e3c43186c90d721adc21d84c70c2a17ec87882b10f8e133c2b3842b226918563f688370bc21fac57884dd0a722a2c3f48af714a62bd430a85c902f64d9457d86450e2226349a689e713c2259c636854d107e0ccc57653658b921e34370936113c24ae29b0cc6d126220fc41d859d055a12c46b64f8f8fda463c2f087eb15e213743f48af70fa61f5457e87191f1e2bec9b08af50b9220b44f089310b3a11cc7e453618fda17842fb85fb21e24d844f08c6d107e0eb499553618fda1fa457b8b9915f94d6e3ec87d5045a076a7c7c7ed0fd22bdc38c85e11f1d463e2f087eb0fda2bc43f48af70e72132c8c7935b160220ec4f98beb26c2172457a85fb21e21db43bb9363995a20ba9b0c82d131a1c6457d876115f94d6e26586050efe43c28c7c4cb0bc21fac3f68af109ba1f643e99361160218142fc884b26b643c457a8afd05761dec2e48afb1b562784498918f0b3d4d863f68af90fd22bdc3218739107627d49afce3703054d7667d8b00a6b7132c302877121e13fce3228ff2a6b30a6c1064d4b86f6352a9abc7390ed61d9457c8afb088a1c44653535588564d4e2228ca6a6a313742b38d6e97eb1fb43e9885717ea21449a7c7710ede0f34878534da43620b29a5c34306ae2b5a969c00510a24b4c42653498982103c247534795fa2bc47858af8a68b001400691a8a68707a478d53418c8619ca974cafd25d22be299fc94108cd4cf6321933b88563a0299cc0fd0ab94cc68698e62a65700143ec87d504f23dba98cc273262f05d41d5530d83c60c5a985c61125ff1de442652f3a2663602973c2c10f09368617c84dd01de030c2b5834717a2245448d8551194a241428a85c71b41328e6518bd09c8b1a8c7228dfea5b321643e992d919e14b7e38486fd19594b6600287d70fa616042ff855d109a258c969c19d17ed4ad615f8fd7800a3f5a903c7110e322cfc3b18b40a32724c48c9918f827a0e6a8b5c56f240d42de1b0918e9feb0d348b54dfb85f237ea766c6c5216d26663708ff48f070d1c4cc47138e263b320b4c00502d2017a3c0c78101021e0a959c7cd25e535e63218d789be715dc6f9522f86ae48ba957c7191ee54ab601092d2974b00845d252078696481a901c0352405417e019905e9e2b1cec78a4d438ae6350a94dc367231d3c661a18f18a49b0d7c9264dfb868e37ea538c40d14e141965189064a4ff191498c521f86ae4aba6c3c64b1b0d40663f090189bdb1fb46f64c3d8fda30f28dbc645261546d63b692fe8793209c1e451b390524a6a8d8c08d2361463601a91b2a00f19848034a798fe629e27a4c8251e9138d63328e349f97209c7e550cb8ee6432a43bc7e910ed40d632c903480e31304038467f8cfe383289ec0a9236d43e632e91b4a1eb0014007800d002226b2873c7d30faa2fd436484c70d6d4336002800f001a00444e6508d800a0034008800f14d1342e0028d0a9faf003c8464fd591822582695cd2b1e353e063c486fe9e370d0c72d4f0d86161f9a784cc4b08cd3bde27787e69dcf0c5c18f82fd01913b5e05b831a9d5b161474fc375103939f622a86bc9ca7073c35e4e2b859a0f5a709c01301b923be01f88ef1c8538061c68ef09bdb1b3c61e4dbb81860d1c18c4d7f8da61fbc6bf4da3a31a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52600287ed03962bec8d48afd1f7a04f43649075097618543eb87d3081e123c7e985bf028a05248788d6313853f4e00287ed23522bf40e58afb0bb23ef2136c0050fda46a457e813d0d92072c57d907509761f543b086150fa61bf437f87c1081e0a241364a3b833a02c2181c7ed14762bcc2c083029e8b4d6c57a4eb78e12133c3df4303800a0c0c3f68a3b15e646a457e81cb15f604f43b087d50d9241d422886150fb21f5c2ae80ff033a405c8004303827a1fb48d48afd0faa1b2451d8af31a72072c57d87610d72342c1814e458fda46a457e81cb15f604f43b087d50d9241d42288d390d7218543f58af10fae15942ba855d157a03ec07e9001045a43c251dc7ed0fd62bc42b387ed03962bec30a87eb15e21f5c3e993690fda072c57d91a915fa04f4364907508761fac57884dd1d6d04f63f68f4515e61fac57884dd03962bec30a91a915fa349c5808af90fd22bdc3218a8b14a610ac2b38445189e04f47e990f102f6391465393510ce61d642e8898f10fa312c4aa8a3a9c8b1fb457c81cb15f618548d48afd1a4e2c047a28af30fd62bc42b384dd088a313c3f48af708562a2c50a8a530e123914239936f26d6172457a4e458fda3d145798af9088a1fac57885670fd22bdc21581cb15f6185432187d30faa1bf449787391c894dbe3f487ed15ee2be40e58afb0c2a46a457e8d2716021fac5788f4515e613746278a8b142a294c3eb87d308e64dc49b5c4dd0c8637fc7338957184a330446588a50d4e1a8c2a481c1055602845ca4fd38fda3d145798af903962bec30a91a915fa349c58087eb15e21fa457b87d30faa1d949b389df26a217943848fd315e94d9e30a87ed03962bec3f58af10b9224bc2458af4827b00143f681cb15f618548d48afd1a4e2c047a28af310c61f5c3e987d50ece04f42f28af526d61c1c37f8fbd0bb24d9a9b5c7ed039609e457d426d891e09b4003535b828a001a7a2d35b0e123d12824c197033a0e6a7a2c7ed15f21fa457b87eb15e210ac0e58afb0c2a46a457e86430fae1f4c3ea88630b0215744b1843b00e21bf439c8f450eca1a8c878899b01fa06446258abd0c7a15d4824535b8fda2be43f48af70fd62bc421586430c2a19cc5e9858113d2258c4168071125d46a63f687e915ee4dbc57991a915f2470496c8b00a3534dac00287e90fda2bdc3f58af108564dbc57987190c2a072c57d87d7105a3a044f387cb13163c4c85085650aea07742ae8963157a03ec07e845308a246a4800827726b54dbe3f6861503962bec3f58af10fae1f4c9b4936ea6e3171c9b3536f8fda1fac57887e915ee4db626e85671e254dae3f687d30c2a072c57d87eb15e21f5c9b4c5c70b9224bc57a936784da16fa9abc809100618d2987c4d90c69464e1e68850a263106c7404bfb836618e230ac7ed03962bec3f48af717f63d1430a50e793721e52649c82d192633ea7a2c7770ef61d9c57c8b011e13470457e4bfb8fda2bb400287ed0fa61f540e58afb17f61c2437f936716023d142f08273106227846368cfb15de0e8402f4bfb8fda4d9c5808f450bc2072c57d882d13c231b441f83ad265618525fac80d04c10c0e99590f083971fb45fa8f450fd22bdc3888bfb10661fb45fa81cb09960c0c57e877121e2183c57a884b0e721fa457b87110c8a27a44f089a5232609943744bfb8fda3c2457981cb17ea0c0c57e88570fa6213c0d08bfb0fda072c5fa87eb15e23d142f0830315fa1fa457b90e713be2be2784c7ed03962fd41818afd10ae18443098bfb9e9243c25fac7ed06062bf45fa81cba61e1fb458087e915ee1c4432287eb15e210ac0e58af90e9a19cc4c38bd317f227a45ff8473125e20b20e5c7ed06062bf443187e915ee1fac578842b1e124c3c580913115e6072c9ab873921e24da457a81510fae1f4c2e285bf08e6171c5ff8bfb13194da62e485e526d144c63f6830315fa218c36487e915ee1fac578842b1e124c3c37087d70fa61f5469c858121e215744b18197032203f42288639157a171c2ba8491131a17144f38af512b644c2784d30f0fda0c0c57e87e915ee1c443f58af10fae3c2439c876d15f2329c21d844515e64d962c0855a9e131fb41818afd10c64c3c58087e915ee1c443f58af10fae072c57985810ab6157421d8f0915f21d34653c42b194d3c2621d87ed06062bf43f48af70e2219143f58af10faa1b2422886b91ac6270c158842b01f635743398abd099e263c2ba8f08a61f00143f68b0106062bf437087e90faa4dac9b6874d15f21b2435c86150562218c3e0920d261d18563f6861526ca2bcc2fe90f0a6db3d142f087ed0fd24da457b536b9e8a17843f687e915ee1ce49b451938fd61fb45788f450bc21f643e99192a6d339d44c64f458fda1fac7a28af0a6cb1fb430a860115e50c0e9b283030e721fa43f68af70c8a1fac578842b236e261c7408bf9125e11cc5ff53678fda4b6430a8af286070c0c9b2c7e90fda2bdc32287eb15e210ac7408f458b92185457a85f515e50c0e3f687d306062c0442c884c86071fb43f58af10fd22bdc39e830317fe11cc497898d13d22f4c8db492f8fda1fac57887d70fa6171c2e485bb15e90c0e3f687e9125e2bda136c00502a6052c0a887d90faa122c24690f100be270c13b826d1ed60a5c80441cb8fda1fa457b92f3000a1fb43f48af70e22) (ReplayFast.packedGroup 6 0x17fc4128cf1109a0f345fb855b0ac213ec0805315800a4c52455c8ab119d4dc6002805e8f471e843d150eb800a0044875536f8aca1fe29b5c0a302013cde79b8c5aa6d31f8c35e8fdd26cf0afc1175133a266152264ac58119294d6e00285dd00bd4d3e71c8116a5930ecc4204e45827a0de493b8af91e522c047ed8afd1fc639127edc37910ca4b2277dc4450ade3f9477d854a99df1f5c3e985d90b7d122600b848904f932ce002805f0bb205142df4c858d9a1ae2489c30d0616270a340c77f10a9109e31c87b30c6d0fae6428913139e31b44e88beb084e2c041d687d70fa620fc2f08cb30e1220b42e383eb15f63fbc57c868108a6130457985bb14362bd2340c42716020eb448989cf18da20f41f58afb1fde2be4659873913a22fac3ea86b70d0233ba1f5c91313a22fac2138b0119661c2441685c7139e31b41d6883f0bc232143eb87d307d63f6c57a43eb922627445f58427160232cc384882d0b8e273c63683ad107e1784642807f0fae286c6f58af315e21fbc2bd855d0ab6113425d84350c6a18dc29783eb024e3f4e0b781ba9967109c5808913139e31b41d6883f0bc220f439c8c8513a22fac3e987d519662bec37e848b09822bd450d8af312c615ec7c74cb3827a109c5808913139e31b41d6883f0bc220f464287d51fde1cf457c8afd19662bd450d8af31a72114c4b186c30af61fd2659c91313a22fac6598cef9b122bda659c42716020eb448989cf18da20f439e8afd1fde2be441f85e10e7232143eb87d30faa1b0c35b84c11fa616ea645c70d15f532166428913139e31b44e88beb084e2c041d6813d0fa61f546458af526b61fd441e882d0e72171c659819921e2342c15c8cef0dfe4d3c862535b8e12322c57a8913139e31b42138b01075a1f5c3e987d5107a20fc39c85e1269e2bf43868afb0dfe0ae49ad90f0a69f109c5808913139e31b41d6883f0bc2322c57a87d70fa64d3c9adc1991fa616fa9a7c13d084e2c041d68913139e31b441e8739190a1fd43ea90f11a160ae47b58afb1fde2be4889c6c30d7134fe2b9842b08cd322e4898c851a7e2bc2642c913139e31b44e88beb084e2c041d687d30faa1fbc57b883d0e72362457d8c85222643c2642c199033a109c5808913139e31b41d6883f0bc21f5c6428af51436322c5794c858fae1f4c6424cef8faa33bc34086b915f132ce3eb87d3196616fa7e9ce73122532ce48989cf18da109c58083ad19653cc613986fe99df109c5808913139e31b41d68fef15f61ca46778afc93ff05bc31b4913827a2bfc4ff87fb084e244c03f8081079e04f4489842716023cc409e8aff0af22af42b2857315e206e42fe87ef1dba2bdc22984bb15f218f48e0886915f9244e2b2813d15fe1f5c7e981a1033a15744894fd3a1e204f457f8aed07822dc27a2c74d15f53cc64898afe9c8b470457b49ff827a1fe457f47b190d24c6a213c4270c06109c0d087b0925f238446c49138ada2bca213c92f15fa0eb45458a1514a62bb47228f3113a2275c4e789db13122fac49a88a117c22e74443842715f2244c1e683cb078a43c4577921d13fe1fbc57b86430e32307433991a91062127c44b88dd1e8a0ce435382ff06020fe443a4f45843608740f649ff95fa2bc44ff8dab15f62a2c50a87d30faa0c8441687090e3e1bf437f887b08e6122c244827b11922bd403d84df0b42167404b8187028127fe57c8afd0fae1f4c2e385c915ea16ec5cd847315f64ba4386864b0dcd244e576813d15fe0f145b84427878a2bb479889db110e273c5ce89d7128623144dc89d117d615444c48e45027a2bfc4978afd075a2a2c50a8aef16e20f341e590f1094a3d1421d845309822bcc2b6921d084e4d3c4ff887b046e0b4c4698381008a0f740d28fd30fea1b7c4898abd0b124ca27e9c13d15fe15b43f78fd315e2244c26e81ab01e64a2a9a7c9db110e27442a887d30faa489c8d48af10fde4b7a213c4d3269e119c57b84270fde2bc24ffcad5027a2bfc2b689891516285452987d5112e223c4ff8af70fde1b1c57886b912260844020833908da107495949ff8e3227fa8d4c9db110e27445f58055106927fe8d4889701e623744ff833aa69f134c2148466a353369444b889f11ba27fc5054fd38d8e415c56a4f45827a2bfc57e8a8b142a1f5c3ea86b70d82084419c833f0f9a1f3c17f830101ca158c579856d265e3d1433487ef0d8e2bc456a832113a60b4c44b824311ba07c27a2cafd142a294c09e8af70dbe1c643398675046e107c0f6887911bd3cc6722813d15fe3cc45b887fa9e631f4c430884c9c8b0f147224f2b837218f2722c13d15fe24bc5b887fb05822bf44e88beb079a43c43bc8e039f5a2bea497d34f0fa64a4a30ad2b312d50c0e2d0859d030e3cc2136c60303971dbc42641498bfa1804878413d8fda46a457e8863027903fe07f8076827b1f543f691a915fa04f436481cb15f61d8435c87eb15e21fa457b81490f7e1f1c38482b104da43c469c93671e562bca136c0050fda46a457e81cb15f604f43b086c902921efc7de872b060618546938b011e8a17945798581035e18f20a4c00506061f543f691a915fa04f436481cb15f61d8435c90750c2a349c58087eb15e21fa457b87d70fa612ec13687091f7a05244978c03105a0adc4f390f10286256c2e28af50bca137c5798e451c05)) (q (ReplayFast.packedGroup 6 0x119c62588d68e031c0c3ed8700a85b04ec7f18044a00b20a4802542b83d20d5c1234f2b90d23caa93ad275022d50a6186839aa84f15a42fa8b449e3b209c27e8f1c97af13fc5eb542591422652a11c7e10caa157c2ae84c71be1508610c941f8ea21a92a0ec6010bfa4f4e00793d2a663192c998541b89e2040c79985c29b4714d429680b30aca368aa0cc7650ece4d12a0bcdff0a26137c59c54159cde2e626b2c16d1ac94ffe3b993fea827184430992faa8231fc43f38307061200f29eec65504524f72a07cbeb1f59503632a86b70d821b1c117540b8b922202a04c6550d8e501e0fc8c0ca80b22142bf9322a807156c2ae845301fa4d12a00c2b70e0d4ffe4108854a7fb1fcc06c9392a7f71b0435f86550dbd4fe632a86c70d714fde1b29056a7eb049c9b553f38cc2197c4e551dd9daa1c2c8ee53f187360a3413e53ef92062a229f6c53314fa03729f4c61f27d14fae2e3852ca7d3186c29653e7904a4b4a952c76925494f962469380a7c7114401e53e184124f6c01c53d5a7a24f529efd2b50d794f7636386bca7b7114436053d982ea038a9ebc2b30f894f560d084cb05824f4e0068011138d4f4626581a10582003a953d2a7059a092a861c1a921854f3e3bb877526894f363e387bf052a0bba9e5c8dd112d4f264628248a78f1da45ec5253a4a627b29e2c45108a6003401e53c382e206ea9e0c011001a003c4ee50e793ae1c348734f7d90463df29dfc26104be0a4417953bd90421de442a53bb82de3d4a9dcc17102f23d4e26c86368413198432f803881bf3d4c06f805d041133661b4803f1002336409053b786d200fc62253b5897611529d9c58918454ec63f881fd06554ebe3be877f26894eb60bc8534a757011409c4cb38bf632ca0ebc1d703a6097293dc75524f54a262b484dd2512389a1d4c7fb06922c2a1d3c3a9074e4dc29d4cf41274705d49b853a1a1fa16fa9cdcd6921fb052c9b8492f80120f5c18b92a90472088c49781ee947f0ecc34e864d147d0a1649489e713ea0f5c1ec882f10620a1497b816121f94a6649489e707b220c40d29298a73313f427f89ac9a030f5c6808316a07715f476e435586aa2b041a78abe86ab0d9c1aa8b02832b18fc0ca8634947f0d0c17c883d13ea27cc4fd890b1c762fac4438339067620c441792a90632002c0b184a3147d3abe3a68d191bb5396e35c903b0d7909de13b800e97731dfc427488589de13c459c8a9b14c628943ee87e1273627444e78beb18da2ee45a28885075a0e2441e8cd5107e1ce42f5882f10621c2425185cf0dfe2cfc38b8755176d22169cd89d1139e31b4277888516763abc5dc8b4513ae2f845f584f509e6277454d8a250fca1f743eb87e11cb6055c0b5839b105e20c413d81d10e12128c59f8691210a1c5c3688b3d176a2b743a68ddb1b0e3fbc41d82192319396e9cd89d119fa13bc4428b3b1d5e13c45f5939909ea13cc4ee87e50fba4e8c1cd81552016063c41885c7274207740fe8af31cb62c1a9d0cc0f0fae1f846088697274214743dcc7b90c714e8e1379370a7431f5c3f086370c76147434b87ad0d292ee6277939b139e2e744e88cfd09ea13cc4ee87e50fc24c5457993a1075a0e241e28b0716323c6c5dc92eca74313bc4428b3b1d5e4e6c4eb8be113a22fac27a84f313ba13c43f287dd0fae1f849d0817902d605c41cd882f03a21c2434b86910a3a21746f487a90c7d4e864ee8c0f26e24e8c0fd828d167e42140ed839b167a0844805864b1f0e1a92757d39b13a22fac92187dd09e213d427784f313ba4e6c4e88beb16823abc3f093a1274709ec9d153a787420e7c9b84eaf89de2d049cd89d117d63abc9d0cfad167d11e623c8bb69d5f13bc5a284f1110a2cec9cd89cf18da27445f584f509e627743f287dd0fc209ec9d083ad107a1ce475753a193ba09ec1cd816b02aa484403f848f1c6922169cd89d117d613bc44293a0a74b1f743f0939f8dfe481e14d8736910b13bc9038b4509e22ce49cf939b139e31b44eb8be113a22fac3ee87e11536298c5128d89105e20c459f87090e4a1c8c2e786ff1b4a1ce43b0883d10762cf40c685e911094e8e37f8e350ef2123a903d39b13a22fac27784f509e62774278920727432e645a05207a742481c41753a19b122cfc604848f09862174934539fa73627445f584ef09ea13cc4ee827b1b122cfa9cec6451b121c4443f539b8ff64e662778b0706922bcc1a7839d163135b641e8cd51ad9084e1a582ff0426496a5ddc7650ece0032002c0051775419e0029066a62700149894007800a001a8b2c00522c948460029210984700146115005800a401280bc005202d400e0029002801f0014007400d800a0032008c0050021303e0028c0e9edf00147b74fbd800a3ef2605c005181530460028c10808700140214bf7800a2fda5dec00517794e5e09e8aff0fe22d62930c4dd24c2046a5d0c21b17421fea9cac0051fae0034008800f007a1afa02fc0050bb6017a9c9c4ef0afe14ca9c8c35b0ff53b062b68ec087df19141f7538f852e08329c6c39b271705ac0aa538986b246b29c3c85d19e14e16330865f13914e0e32c865b139143a6002801121d14e0641386fca6ff21c45da82fb243d4df63888d78a623001410187f1262247929bdc5730ff14de65b683b316454dde3e6833ca6eb136431e5373800a) (ReplayFast.packedGroup 6 0x54061c585c4a9ff133400854fd8da210d2a7dc607268906660d08198a9f31f9c186830b2001426684c8b3aa9ef19f43f3546f962a2c0417c946ea9eb040c2198527086a19f427894f49c971f8c3328e4aa9eb20aca79c3870fcd53c69a2941909161c02a77ce8f1fc953b6304946317ee2132a75c3871a8d518e3049462a9d320aca3982731ed61c142458788a9cf0e5c2e254e5833a4d12a71cb0f0e1a2c42a70c70d29bf1cec02d53d789ba4f5a62fc67d0d0e3f2c3638bcb0ee6527c62f86c0a9bb1c141469370a9b70d4c5d054d98bb24dc2a6bc4dd11015276598949d166d535657e8dab15f5534e2b38dfea9a3279c4f08cdb18da1fe441e8b6ea94b279c4f08cdb18da1fe4862943b0ae652767f78b2ea91b51ac57e548785822132a41c1db00f151e62bb856915894f5e2b48ee09c9702c403b484ba0423c3c59245c185824f5a0ccc07f03323ccc2e2438996b23a045b54103875a040c2e0882707121a1c33e94731c9610c42789487109651e4261807b17de1b3c3628789293a3daa425c4f1104e520c4258f6b07261f9aa41c4f1104e35a41ca8ef09c97520c0d085c1104e0e2433e9473294a040c1d694b9291a132c0088e4b17dd52961c4867d0d0e1704a41884b291a3dac2d9949d87263bc2a41c5c12972520a9ead2cf10874c548784389a9a20e24a4e94d30b82040ca4384c30bc213c441383ad226e52342e1873909964f541cb80110e0a2fbc320865d21ea210c4fa8e37030652949e054d1a93a170442594d0a9a7170416094d1a26e5232a67cb1115ce2c8c94b8afca99b51345b6549d87121704a3cc827071635a26b5c34f0ff50e262e088271ad651e41c48704a91b209c9c087010fc20e5c2e15483904e16ec2de87e1072e1c125f7c00d17dd392e3678e4aa8eb066403b84ff0b7d362e5ac8b6f29062d822e0d48d105619f434385c109e2362ca0d4bef938e01ec2f089c9107e27d466d87f90ada17d49e045c182065234a3a882b0b8219f434383ad17de1b3c36286d3297240aca4e94cd09fa362c2e154cd9396271c4e28019130a26b4a4b94cb9c723fbaa4ed02b10560f14a4990cd25f6004487a90eb138a00648dfd49718df0b4c39d870d237d2fbe081948d28ea20ac2e083ad17de532ca6685e10986528ca4e89c9138e27544ee883f18de389aa66d4cb10562f5ca6484fd292227244e389d513ba271401e8e27139e31b441e8fef0e72503487a54cb89ee17d4a64c82b17ae528c2dd547590560204a478f3328e9130e00684c3205720ac27f902a97df17e44158bd729462fbaa63c00b125d53165b794a10ff5530ea3384dd296527be1a289eea983158c2ad8585227952fe3c3908ca97b15cca5dc56d16514316a5a8b3687cb431458043e387ca0f8aa5cc409086552de2b98b16a96b159c5a254b38e1a2cfa77ecb6916da2d145b1844509ba192c39d8efca9632dbc5b38b4316c252be7f784451c72361aa56d0df141952ae5b4870d16d952265988b29160a2cbc5619489166552a658c8b1f1fca2c8a2e0c07f1e661702a53cb211fde2c7aa46d48d087152962be9000a9473ccc204807a9e8b3d1457c54a1962a0d245804e938c3a3a4aa43c07f290d527e2038454a93b13f4a3a549b89ba3bf2762c6cd1d8952660068018a92f086c5d84b7b96f62c4c1a18b2496f72dc45bd54959c76336c3fd8db3162551b65b48b6d1fee2d145b18987184a3f927f9d46d1fee20fc4fa8cdb0ff63fca401c8030fcd524e30685bb292313f427f807aa91f13f427f8078a90747045b5543b8ae62cc2081c1032876521c007882b290650eca46c82b0716506aa45cf89107d344e5ad8b6d1a263fda8f5cb5b16022c545758b631ff647aa925cb5f15ce2c44567924b168152260778efaa90f06840cc8d690b7a209c799548585a62c72a41c66528e5520618582bd28ff09d40ed547d87960f34007547b86aa1feaa3cc82b0fc251d61c585c2a8af515ca3a547795c22d4c5aa8b0b1fde38e4829547595d6029c593547385820ae437f5471a03e1feaa37caeb16de2c041af8aeb16c62dbc5d08b14a84f509c59b546d930e2f4c63689d7107e1fec5b745c1834206642dec5bd0fba1702887d10f207537765a28ddd16c551ae57c8af31fca2bea692cd250ff105be09b813902de0382a34c64b0d49519e59984dd16815196598864b165d518e27b855aa8c3208c30685c0a8bf262c71b945d28b35114a2c545d96aa2cec5a9945b888a361aa2cc67713322bec0f48ae49fe72d9c7f98b5899cf2d9c5ac8b611fde339c4cc545797d23fda872d0e516cd51565aa874d16a5514e42e8634a8a31fe45b0544f84363abaa26caeb16b62d8c5808a911629512e33087e69e2b3c545a252198e9a4862a24cb6d16be3abc5b25447888a2d7a78acb6d16d22d8c78a8ad2a88b3ce45aa864b16a5510e69d883ea8832cb459b8b311b7e2cca5f7c82b17dd040e415943b0716040aa1fcaf915e62bfc57e8d9115f550f617c8ba0a877005c2195439995a2eba788cf110e861cf487c89aca86f0d2497d43f180f201dc03d90e9106e1e3439c803d007213c42eb855f13ba15b43fc89cf18da20ec2f084d90c6a21ac2eb83f11ea546f68de88cb077241e2a1acbdf0671282650489a6a8670af41e75431832e02a4084542f8e1619148e648d78b922d22381c44509ba))) (q (q (ReplayFast.packedGroup 6 0x53245f68473086e53cc3438cad29ea4d8a761c82b2b56056c83f85c3071e1a1c21a4e0190ae3d2221bc4370fd6512a343c68729ed1bde5878b3f1bf62b320adc3f12b5620ac081815b17ae16ec2df93a117da05441c882971c02214442a86f710053806a79848b1c021994ade95509c0353cc245807929fa3dac33e95d882b7040c70083f11f4e040cae195ab02b6573c8158ec32bb31974ac355cfa26e056e08195c307e256ac343867d0d8a25640ad8ef0a9fb1e2436291369c0353cc1f8c3f11c021b5ca7e8e012b9d570e4158e350b6e569a700d5d92b860fc4ad59315020619f470086d10bf249464158ec30b6e569c4ac85e102b60e6c139827926e205d492895dd098549464e489c3135a00644e392510e8641720adc30d071a01e40ad4e018cfa1a1caec95c32b5620ac98a81032bbe380476185b72b4e1784778959f861a0e344e489c7203e567c7b54ec390563b0a700d5ab0cfa1a1c3b18e011ed5577e1f886dcab4f0c2cad355dd833e02c2aedc60f061a054c8d984c2abb310d4ae195ab0d0e2fb477855d795c61d3457255d596b6378c5b455c3ab8610d2ae9d0210ff55746a84883aab9f0fc436d55cd96ce378c5ac55c390561a1cad5867d1e1a570aae5c82b27415626ac48b12ab632dc43fd89d113ae273c66d8beb17c231b4ad89509107a56b4a3495c9961e0ecc59055b1956e290453f8b6316d256c4a3455c7a0424172ac4cb672b122daaae1c3f12b564c54a6485e120fe40ac4e489c3135a271492885f9138e1d3482e55bb82a20e6a1f8c3f10869317e1af905c87e356ecad5868707e20c2c77843f1ab5656ec960868718be1b1c361931507e21784ae155c58bc2130c87893d325f643ac6f390ccab873bc418689c90032271c80f8f1120b90fc6ad595bb258220ac32e8c5f0d864c543638bd70b764e8401e89c9138600e4016892312ea00644e389cb297209fc1399471203e0be47b589d1139e1ce45f58cfd18da2e7482e8563266a469c4ee85ed105e2e441f8871f176a16246d489c098bf040c3b98f7d18bd436e5a18aff15d2436c56882f903d20d1401f80ef0df556eeadd8434ab83131c26586c0ab7f0c2cadec66128fe08b400755bbab5620ac343867d0d8610cca0d81532b7656e43f355bb871e351aadcc30b297d56de5b18aeb168a2c54593916b15a521fe386887f1f5956d617c9330886f1b1421b54bf80f201ec03b94beab6356c4ad9cfad16d956c639e8839050a2c8a68acd15144156be9bc8b10ab5b2c7c1d98b0cab5713c421955a991421ba2ad3c27b073551de5858b1d076651daad2c7f913a22624a868d832b470eccad0cb1d0e222c82acfc73920b9378e6f18998a26b2cf456e8b19167e44d4583559d965e2b6c58b8b31226a2c12a2bd45716dd566e0a885fb0b7956667d68b5eab2f2d8c5b68aeb164e537e5b494ab29bd56561d989caa8ff51fc007559397c2414aac8c56d1679514e2fc9452ab1f20ac71a807b2b1b4e04ac5d52d0f1156267d689e71c6e336c5d88b611ad62c7aaa1d5431625561e03c807b00ee282277ecefd166d56167478daaab074a5c631524b96822bf4567856f249555feabf8b44ab032b547208aecaaff2d8c5758b01162a2b4c10d803f068a03bc2b78c9e9d07209ca9689591d0555f62c69232aaf72e34339557985a64aba7d3c82310b23e9aabbc55b0876361aabac7fb06ca55c2ab9cb1727ae2c62ab8cadd1c4e2b6aab7c4f70bea16eaab6d05f0d4d54f65b78b6916c62bac58a8b450c960d4c2b684452a7a1ffa91dd19d247555ae2c49322aad305841ef5567898e115aab2cc59210d558e3868794aac3126c843555faa124172aaed05d10760d6c4fa8b19162e556e66d8e269917322c57e5559989626f2146c28d03b542d685a8b36aaaf209c2fd8d692a22063caaac7a70f5218ea4acc82712b1554e06b93b292b3122c4ac555184ee520a490c82709162482aa7cb0106b62c9a84fd09f16455536413848b0bee16eaa41cf6b256a520c3c4425980860e0c12c4e11967a3844565554ba4ae2aeaaa4cacf1622511c7b15547a8f22d0c59a856b15a151e6a3c8b290ae22b0aaa2c4450d51550e5888b0d161e364458355418ec6214aa9fd04d142954f64eb953b97c23742a9cc381026154de2228dd0aa6b1f94804948e9d372cbc5828e9b15b507b69e581ecaa6734940b18ee0a90b52145705531a11a401c534552f814600e2a96c6fd05761c12a95c34906c22afa504c00d21ea003c50493d2aa531dec80e5527844e076aa92cb1115fa0d2418c552383ea076aa90c5f51db9547e58591c1162154768e08b22aa37131479955198abe028c80055178cca09dc7b555158cca09c43825511828a053ca889370aa27024c97d5511a12a01da91dc56d15892dc65b88b7b15d9299609d8a652475543e5ad8b691fee2e344c6550d96162c3c8068ff0aa1715ec628520596be2b9c5a08b1128ce48145675509aa121d0c39e8b5caa132d7c3a68b64a9ab523474794d493df27bc58055078bee13324f7cb6316da2c545a28b6915d6192c222873b05f227baa7dc4f1207653ec2af54f5a88a279c4f4898b134a19cc5aa8b571ff22d4aa79c6cf0869040ea7a81030d0e20ac27e840d29e5535e59a8b6716d62d0c2b394d687132d645b386450711040e08195058bae10e2a81c2730e09) (ReplayFast.packedGroup 6 0x20ac081816d02b616ac27885270d8a38343f3913707123c9a3c0c4fd002205442e2416d9056579c21c815b0bae040c36186c70cfa0e240ad85c7083652e421984fd080e17140b6937109fa1714a818151240a535c65c839d28e227445f5868b1b562ccc2b98780997355cc65c9574a40b156c2c189f09f834e9c58e4103abce040c21c4ee183224dd216ec0452a7108fe56e8b3d167e2c1c10d94688207040c16e8fa7047d16be41587e50b5e47b23c0cb6b1666519c770423f85ba08fc415867d2bce0e240ad85c70206106ca5c843309fa101c2e2816d26e2540c2669315274e3f02345d3d7167d1336678862b28c50b7611f882b0d1619f4af3838902b6040c16e86d3224a52e427e84070b8a05b40a893712a064c542664631a16a56da266c16d26e24d94a1893a70f02005c118801501c218c426695dd002118c602285c7099e18a43188133240a20c44f389e913c238dc4dc8c6d2952565ca84883d0f260ecc3868b0e85bb056c83395e702b608fc415867d0b8e106ca5c9503262a4e9c16e8fc1a9ae50fcab9852b90620d6c73742dd8206056c1c495e7297210cc11f867d1056540c27e852b02a24e9c20393150b8e164429c86dd10620b744f3950919b6531216ec7811062279c4f489e119b626e463694c50d0e20f4ad78fc1002209ac16e82c3042256c4ac44fc1a2b620f40c684a5099a133c3cd87930be2455c386898314e621f211fc82b0712040c367823f262a579c0ad882b29720e2421984fd0b8a05b49b88407002e1b442e3810304624e9c7e087391062279c4f08cdb18da574ca6295511079528e56d821b16093f0641584fd0b8a0544a5194f31f8200429ebcb6727ae2cc2a79c4d72a0d528e3de82df29fd515e3218182a89335d44e254419a263bf26dfc03d00721582295c5c50a5647b418694a29a7720c44f38e3719b6574c5b08b6f1686516c5b345ab8d8a10e22d4c6cf087116965738b5f1622086ca24452195b62cc45968b1723ba2bc21c4c52102063e9c1c445218a4254140ad452187121b1433e852102b6169c2d481030bae17642fb85fb0866563400886d32bbd14861c4815b0b4e16a42d285c70206106c36786d50d9253cc8b78e0d08721fac2908d3b0b56182ca7d87e729ee0c149d391eb28ee20c46f1945713ce2b94587834503d24c0a69dc8572b9916ae0ad83890d9e10e402f86d50d9216ac2d48103083634ec2f085c723da0c14a8793a72b7934ee0ad83890d9e10e402f94f304e62eb24acc2bb056e1b023ddcb6d166657442b98d3a8c3315cc5974389abce57942f0815b0b8e106c2fc85f50c321eeca2083892a1e4f5c59f8b411b7e2cea3ddc41b02b6171c30c95e50bea579caf094d70bf217649b885e1274e0e8c3dd8b712abe0fc230cd5e70872056c2ec93712bc2576416f861b0c321f14368876d0e7257942fc85f50bc24e9c1d189592a7957a65c683eeabcf175c0ad55e5abc2056c5d695e384e6419aaf0c15b0bae10ca295c30b04de0e6a0adc15b002e13f4204840d2b8e14aca6455d98bee17ec00854a9a9522c82ae1cb3316822c446fd8ace8a57056c27e840910561034ae381030a563e9c2fa85c32b86178420d95d92bc21b4c3668cad288a0fc4ae889f5131638dc339945cabc313f4204882b220217dc0088fa70b86052caef8438abab57547f88afaabbf005c362878104624dc4aeec26b05260b0aaecc40d0fd637daaeacff121022b92ae7cae5167e2bec5988acd09ba159c96555cd90461834307884f0ee20042ae3c827086d570e29586cf0872056c20484fd1056170c206852b0fd620ac6fb55bda8ee517c4fa8de31df956ae2b38575158956965968575159153de413952c8a57056c27e852b002e3c74a6447b98f7218daa4dcb6716c22cd45a1864b0e9a436aa13c4a3105d436e222856729353fce57881e915b5344e3fd89cf18da417441f874d2b5914ae2fc852a9097404c3fc452b82b61024206882b086e13f42e1852b29ee052c3dd841b0bc232b49d3882f1a26278463686868f7710c43639371262a1eec5b79427294252ac6c147bb8bc21eec57f8b6715d22c4c5b58df9252e0e7c59247bb8bc251c44e78c6d073e1a1e41f8efd1bf256ba295c15b08121034415843709fa170c081884b0d0e4c5436586c30f761e9c20484fd1056170c1c8838f008a44042f0840d08364e9c21c85030bee17d430f862700220b0c10887e707023fcc295813b21b5554658983b3164953d658e8cfb16151a1e1c78687262a106c9d385e129e91a1e41584fd0d0d54365988b5d167e50ec992545795ee378c57d484ba62a212a7f9d4571fe62de65bc94fd869e0d4c56c4ff39fe61fec4e889892a1a56941d98ec38ada2c62425d4f702b613f4204882b2202170c0a5840d086e3b0c365810329fa00443b68391071e01142f0841b26e210e49d382930a061f14161861d042217d43f39431070214ac09b884b21b7436c589484b90963fcca2b923b2b4953f6a7e829326e153de98a94f6a9fb12f426587c4a9ef056c20484fd1056170c76185e102b61024206882b086e106c9d394f5abaa57345b887fb1fe641744e795ad0e9a31b477ecb2119f62c3a761c82b09fa0e3c3434959ab8e20ec5b38b61168627d4325935e886f13f488089592a5a00421f8d0c51df9056e1f895ab1056106c0ad8ec30b76)) (q (ReplayFast.packedGroup 6 0x33be2e384730b75317e0a98bd723da53622dbc8f723190e2636e800782b61b441c48657201e53dc00393d30bf6195c80794f727a633bc32b900f29ee4f4c0a885b72b4e41f434b8bbb8fae1f642df91ed20cd16de1d6946e800f0e2432b94f7201e001c2db85fb2abd16de00383890cae1b440ad94f30cae17ec80794f70b6e09cc0088bbb0e721bf49b885a7074257122dbc5e1175a3dac38287390b6e2eec0d095a72b3e0e6a5ddc5e1001e00348788c5f1309001e1c4865729ee403c368815b1776557c0038cef8fe20c1434b81fd2a890b760ce928c800f195c80794f72abe33bc5a182dd0d2e1fbc59a8567201e53dcaaf81510fae16fc2e387d9000e403ca7b955f02a209cc8f68f6b075a1ce4a68883085bb05440ee828b052e081c9b895610616569c0ba939b20920f0c0c982dd1a2533be32b900f29ee557c0a884f70b7e171403895610d2e3cec6775561852e419aaafc00d21d12eee1c4865702b62eeca79c7f10d2e0814a7955459de213f427f8076a9e70e949b8528d82ee02c2849c4dd1d812eee1c4865729ee403c368815b17764a3484987d70fb21fbca7994fb02a216fca6c827323da3dac638c3ad0e7231c2a7dc56d2781424e32b869729ae424ca79528d8cae1fe44e88beb21261a5c3eb928d21ea003c008800d2782261422294fb0e7254f6a9d8f6aa9f7275c5f086a90436272a849c28b1ed61ce463883ad29f6424c0a8950d8fca0e6a849d09329f52eee32b84f717761594a86953b84e654e6a6c93a0aa1b13dc8078bad08ae156aa7bc76704f23daa5ddc6570ff2273c6368bbb29ee2be432b815b0d2e2c34a83c1dd1eb554162c18f2a97771fe44e78c6d0cae1b440ad94f7177553fea3994c4a9f7003c83e4bbb8ff2273c6368bbaa9ef13dc8078cef075a51cc41e94510e72067437e80710ac533be3ec84f7298a51440a88cef29e347b49b854c58ece4caaa28c011268a199a807c48b0eca4e025ddc4f70cae1a5c1458f6b0e0a1ce4262876700e220f48498bbb201e43aa849c2971965403e14581dd29e24bec2b0821b0766160c9db83d3a74e2b021c4c3d30da20e242fa953c87a70e242f086d102b6531484987f129fe1784a2894d7201e2b8c59e85e10ff2273c636883b0e7220fc4ec8ca509e2140c2c885d70bee17ecab5852d0a6a43d45658e9301660da401f82e519b243b409280ef07a551462f085f70bf653ec5ae8b2f2b222cf4a2890f509ba27444e7829d199a15445f58c6d1982274c41f94f7231553eea5e900ea12753141c485e10da2424c3f794fb29ff2d845b38b430e9a346450254fb82b6178484994d7201e2b8c57c8b3d0bc21fe44e78c6d10761ce441f835f13b2329427885030b22175c2fb85fb0a5a14d487a85891d2602cc56582e519b200fc6ab80ef21da0f4aa6bc4f10aca526e2eb852ca01f1fe44eb89cf17c231b4660883b107e33b43a68aab146a2cfc572911d088a3da48078d80a127424ca4d4eff8ace3bfa849d4f313a2273c2a88beb18da3304a6b883b107e54345979591167a0ab43a984dd2126274ca7bc1891062174c89f9064a9e71fe4ab887fb0ae60d7c57854d798da330441d874d2a1953162fa8388a94b4c54580500f83121f2c274956c98ab227c47e82d892ef15fc76e438987121fbc27886d10f1a056c2eb8c8917ae14b429a85650b1215ec05990ff201e25dc55b8a7f16c62da45758b4515a6192c2228369007e1ffc4eb89d912862f84652846f08da1a8ca108121095612640768c54a01f4e0c34b820502d125de18286d1201d0f4e01f836916ba29bc55387f9139e31b44eb8943118a27445f58b1f035220c41e9927b12ee175424f956087a720f441d83b507a617b445188e520a9403e80787e71002196432d92f913ae26b44e29593130951c6243807aa8830a5c9b8543d890e004268ad0212ba6273c66d8c6d28e10e269d383889a272d8459a8ae915fe2c4c5688895868a0be410d88ee8b57160c0dc87b887130e245eb86d1287a16ac182953d02b622543f893830fce1a5c27e81fd13912256368815b11292e8638b8d82912b2254a528ba115c62d745978b1f2b222cf4a28836509ba0c844e889cf13b6344c2a88c6d199a221c2f789d3107a1d548328def1b052e8668a8b3f15ca50ec5878b21088a0d943ff8ba113ae1f34a9d4d158e9a3fbc4fa8e3719b6376c11f8e27294522563f888950fce1a5c27e81fd2b2a273244ac6590cb64be41d989cc8b5754f468a8a3d14f62acc5b08b3516ce2c94a588b4309ba159c1db83b50b5611144f38c4f0642225268ad5d3139e31b48108cdb28e2275c5f094412b5a20e411f95451a2a28140198aab161e2c8457d8a3f030551c6a5394631fde2a9c5378a310509518e5558a73146a0a12a1fc20526e150f61c484f70b7e0544ab7807117ae158ca18c55b0b0604029ebcd3b0d2d3c9e5b08ae916ce2c9457f8b13252e3fba69dc29707550e269d383889973270c4e589ad139226141a9943c87131b441c493150b8e34ea2d5ccdb0b56574c2228b6087134c5436885c7071210ec2d58d2884df13dc2e2815304de09ac01e844d0f0116ae71b8cdb2ba605b45b7438989ee17649b8815b0ab6158c31586290b060e240ce85c1079d0e262d587e30fb20e222d5d13d23d9149e32c865b00710e2614b869682db2d846c38b6682b7) (q (ReplayFast.packedGroup 6 0x209c9cd55fd89e2140c2f0958d104e16442eb8c892a9a2f5c9d0815104fe0e8cafc89ad005a248c4e18975073e27341ad8e6f2bf7190c417835b10621c8c3fd897b13ae01545f08839031a0ed43518183096622a2afac7e50fc2209c7b587050e7216e441e8c5f875a0e6a51dc30d18be28ec006558d904e198c246900f29ee1e0293ac14b0b8914ae41385e10a562cbc2b987f924ea53649b88f1d17ae4e840a589ad18e31f846385275965e15cc3fc89cf18da209c1398bad24ea2f5c4d69095274e1ce4ad6883ca4eb171cafa452b904e1784aef8643262a14aca6c93711e3a2f5c9d0814b0fc2136c27b94bb13a2275c4e7898917d62f846368d212ae231c44ba89d513ba15cc8e48fe9108e3334aa84c7184f6569c63886fe8a57209c2f082370f1a16441398bad274e14ac5eb958d0cca07d4185909503b61ce41088b7124e957e633294f7001d14ae2e3852aabef209c3f085ad2a0514aeafa8b170a562bc2afac83113ce57ce66d937aab1b270c016892312ea27344ea835b2b1952ee9bd94bb0ff157c65b08b67209f1d3482753e5a02e272433193e48227209c0a9830d18be044c1cd860b04f2003280bc6650616405aaf7c30d18bd57b6aa28b8d106157ae4f38285143f0ed450f55e78eae112435155e5a1e657865c691c8abbf001c36d55dd82c60c7a9cdc05f27355736044808b07b943ae00690eaab8b129c35142ef85260bbaaded3a7162d56c65f58fe9143d567e854883d05420aa4121558d8ff6273c63689d717c2211c4ed888713a23fa45f58321239255b444d8bb519aa240c5c882d7030306041ee4a4d8cc6293208bc2190eb2045aac4c4a30ce555d61d38a92aae7022c04483de80ab276c44389d117d601544184fe997d626243918fe9268155c601a80330d4d55b632189d1131255144e78c6d13ae2f844238d2117d620e40c681170d4600cc259955111515586250882c9c93106c7248102aabb0e9c5904a1f8642287aaa8c5ef17220c845da5545885a1c8c339504fa5e620ea1fdd04f07f554f64c583eeaa770efc1ec5537831e53ce0b381baa9af0be44b554d1854a1bb2a58c1e907dd524e5708e411615520e4508beb131a33bc5ff40079056001aa38c5730af22b0aa37c07f0bf61052a35c9a513ed50de54d8a6311514e0e32686a296ff13c45bf5381a50e12cc4db8e371b0d2f6e3848bda9d9315b42228ec906d94c763fc87fb0aca15cca4d8af106922c1224cc87d12aa1262928c18b24a14c162eb85aaa51b0d7c1b48abca4a30604091449988da11bc24c84d4a31b13c42eb956aa1fb1a0c0814007a62a001a7d0cb4517df15b46c14007800e2fbc3848fa116c22dac5b78743274e2dbc6c8808e9f434e9c3848b7125853cee41f883b2b5e1d0cad64bef800e1ca436893a7262a1c245f78d911e4f40849614d91aaa22dba68ac05f1ad12fbea378d151e4d24860b8863a8f770be4a9b8ad48b6f51c4a4942dd8c1a072a13ed1a71165001e0ad800704fa195c3dd85b705ba24845f793151b212fbea3981a12abd1eee32b830b1c6a09ec669848b1ed607ec9b88789029651ccad342dd85ba13f427f89c885bb1eec16e89c88b6f4c5413e8657000e16dc490958d091a36441d694730342003c5f74d919242563424685b30b4e49422dbc5b704fa195c00387f91b2213f427f958f091616e487e8fa09b23001c3fc87fb04fa195c0ad87bb05ba563c2458d911e763e862b2807700f236fca7d4d918cae563c24586970fb2334c4e1807700f250da2dbc27d0cae001c0ad85b71b2213f427f958f091616e47d090fd84f6569c7b594730f113e8627e84ff03ba270c7ad93049b23056c003827d0b6e195c16e8d911e7707eca9c42dd861a054c62f8bd70b8a53a4a39848b26e20b740064d9182b61eec03d80790f1254f22dbc6570b6e1a5a3ddc48d08324e04264958c8b6f1f6466987d70f7616da669ce3504f6076c2458f6b057e1e223ddc9d117d632fc5eb45b78b6e122c03d931d270116deac6848d00ee54eca41427d84fa001c5b78b6916c62db439d864b2956503c4ca89b513a249c21c4ccd3107909f698a800702b609f43ea83890bc257444fa8e3719b61eec2db94d70ff10e263f1950907122dac5b3938318be2f5c1d685c71f4220f21c4c7e32a120e2462f8bd71a270eb42e3832e8713196c32c87e10a4e01ec4d689c5007a01dc03c80190ac6364213ec389000e54240ad8d1304fa0eb441e89f513e6336c5f588a11e762d845b58b672962192c3868dab09ee33bc3734f3b8ff23cec87e869703f253645eb953909fa13c42b989d4a1fb1f5ca9c4f3b8ff2080434b87d70fde50ec1c585bf0b8e15cc6d58b329a271784ae889f51c6e336c3dd87f90b6e159427887ef0a5a1a5c100805e8f772d845b58b671fca17d45a145b78bc257444fa8cdb0ff238dca8487bb0bea51acaae8573198909f61c4815b04fa1f6434b82010fca0e3c83385be84fb0e240ad827d0b6e3cec0fc94d917ae2724344c4fd274116de13e8b6116ce192c0038b6b0e1a2acca84827f073e3eb47b9887f164a279c4f082cb1c6e31b43528e632ba220f42db82a484fb0e24689918d03f21a2413e90fd073509f613e948f0fcd4636689815b1e771a5c87e8bba9b2336449e04d13800e0e7ca848b710ff627444e78beb18da20f4ad78fad2b91) (ReplayFast.packedGroup 6 0x2c3a202c1611511059e8278b3e822720ac0818057000e14fc089945502ce2cb2089d44502262d7459787110ae6364a0b3c5731db1044e27b811313ea27cc66d87f9287617d43a69482822751142c8883b107e33b43a68759155629cc51a8b3128761fe44e88989080a365457d87252b625572081c16716c2001c41381130a7e2d0c22285d709e2553402b8b590c863c145598a3d02061eb44fa89671c6e345c0c185ab0e72223488e854b17ca2c4a446c565233a14b42978ad10faa033c06b900500ee01e487447ad907e4e9c6c84167800e059c02b882702262d4c5518a2d0a7e2cec2b684451ed21fe44eb89cf17c231b46608ced1b0244743e586a717ca2c2a29fc5d72ade44dc29f45ab89e2209c2468dfd0296176c2e14167822613c44138057000e577c2eb9315020614fc0b389f519b61fe43fd85650ada48ec2978af301ae0d6c9b8839f163114fe2eb84f10bea15ecab7852d0a5701c44b1416789e2175c0818503046e1e342c8883b107e1ce41d682ad02ce15942bd85890ff227444eb89cf13b62fac67e894317c2330444393a70a7e2a9c5378a3115f22cf45658b1f23920d84418882f094625ec2958da90f9e333229fcbeb131220ec41f82ad0c8633b47f48d210e2614fc8e485aa8e2702340438a9b088a11ba2d5d5710a0608dc3c685912a5614ac5608b1916061114808453f95e62af4222901115d9040e4138103226e47ec7de42599316336c724853b0ff1059e278852d0a5e1f543ec8f6f274e4c62089c6e100ae001c2c88259147a29ec5598b6116b22cd43218f05262a2bfc202896513e620ec41f8739075a2cd4413853f264a2d0c08985f502ce4f9229fc3ad0aca15d42b38ad11686044c2fa8d9127ca1ebc79544058856190c4c48beb183e55148e4832103c6369444b894920da12144b582fd10ea10fc20242598dc2015c00395df0f1a4c543fa8259154e28c45a98b2f0ae61fe44e889d7139e26242a88beb128631b48e48321107620fc15683a91b4a22d43ad84b5095634fa1d4cdd70f96274a12cc82704b22cb457b8573075227444e78beb18da330441d883f0e720eb480b93251676044c4d38663091a490c37e42598c8608dc3c6859108723d0c4e889d7139e276c4c48beb1fd2250c5f08c6d110e211c676883f1a4255c412c8a97198a2bc458b91c906b614ae41883b712f61176037816127dd09664c48d211fd22fac2a886430ae610ac6a18d9523360a1cad88259274e2bba12cc32103c6369483688cb02db0c4c28b4057800e164422e8b5900ae096459a852b15fe2d9c2d58b610e9a2acc53d918f132a27cc0b68ddb107a12cc154818d00de23ec29f45ababc21c4a29fc2a5273914ae27885e10746017cae5416982d24a0212ccb6116ce1d345ac8711156629ec2158ca719ce26649a984b3031a261c4548c250552376a02bc45d000e2d645b086432bbe14ac2d58aff09e22acc53d8a3d0bc257fc1748b13073e0a5c17c8b251b222dec14294951c762354072853f25da2d0c108805704b116ae2f0852b074657fa295c45d166a209c2f093150a56059e3d687af0e56059c7de452b8a56563441394d926e24e845eb814b0fc22724ad3827b2006064caaa8f6a8a572bfc0038b5908562d843218ab314f628f413f839f0a5620c44f38beb1316256c6eb8c1f03c622342b38b4309ee16aa446c51b0a2603146e745ab95fe15942b38b43162636445bd82f9193114aeac688270b8e2f5c5f689c9212a400c3d387a902a218ec0c991ec88bb178400385910a565114446845d154629ac5a9945516aa2dc43fc87fb0ada15e459d85ab15912dc64eb89cf17c231b46ed8d8703062e4a2d5c5d70b5646345b8445d911a14ac6f9845d09e21784415953888bb1fec22e87f88a77159427887f3293511762f0882b0746404c8c7899513e614ec4c689e71316266422e8af92b2215e41ad8acb260a2c7a22ec45d1b0d14ee2b284f10bc216442e385bb00e23b74ac88d871fde211c259853b031a50da809cafb0ada15e41ad85d7167e2b342d58b209be71784415939b13a2463c1d189d117d62d7457d8a3514e62aac13f85030b2257ec1cf8b20911b14ac0038591111a2a8c5358b5328aa2d5459685730ff2275c4e78be118da376c6c38a0517273fbc15484b3031a22a2446c52b000e51142f0888d0e121eb43d78b930ff2159431a829b29b12e4e4e88b9313123652446c0070a56577c0ad888d0a56001ca2285e11be620aca5d84f72a7137ce5c9901313a22624aa2882b0bc253644e78c6d13ae2f845f58591155629cc51a8b5d108e350c6ca82872ada3354aa88b3f09ee4e82446c78d11192e4e8098b30911b09fc11b859107461fd47a189d113ae15445f58b9312864c7441787110e462aac51a8b31287610ac2e98df3176a22344a98041141d4c764e78c6d15f22bec5788a8b2ada3fba7a1d4bb09ee4c720b3d4d90c6a18ec0da81671e86163a801c665201e57e26fec8270cc6123420c8dfd200557d6331848d051d14ae2f0852b2aaf1eb43d78c718e563ef4490d4d9124114ae2f080070a5631c4278958d104e175caab8bd72a9a57e44d34c71800e14ac2f08b2d0ae61fe44e78c6d13a22facac688272bea53649b88bd72742052c63889a6abeb563441382732bea20c42e38bd70b7e55344d381512bf114aeafe852aabff))))) (q (q (q (ReplayFast.packedGroup 6 0x9ec00250e9802243a2266c82309991e064158780a987140ca615475834251d2a76c82329d9392e3f08e4aa8ff0c2ca3f52cb8aea4b2aa04c017281150863259420900b15e440253a190524e82b18c82719654da600b936898471fbc6114bd78b122f5a147c827051d4c962b393249fdb1fc47f64dfd8ef637f2afdc69b2bf5576eaed92d497771f4c5dd4b7f8fe62dfaae3c6632b8d540e41495028b6f208c2db55218af65482261c4c325a954a64109528a7530a6c9d454058a725012985c821261540163329004ac530f44b1855f98bea58a2ad3c7eb2bf154d641495a696f70c3c5bd541d8fc254d291dc7f724754ec62ff941c98570c1c9d8448981021222489c305122515560c78c2a815b1554056564b8812123a833c29b20cd59263a380090d49591e3a28b90ac8b1d4410f9468a01f1ca480756438fc213f46064e119c222c32b20c585103958fe0618ac49f233e445944dd389d2374a989c1fd2625328e0618347194558f63a6914b13e620f2b1dc58d2c6558e62238b068b572c7c58b8b1916062b042d58ad8a177080c1b9931304c6097c17182349903030c2b5895b1216320485d831eac6f077478d5635957e28345258a8306860a1471d88d5147e4bb2a79c63b29e616f2885c68f0d2252e4885563386fa207ab18d623069a2af2b16cad3141a292c5418acd2c5a0a124dfc8f3137d58be0fe8c0cac5b192c46a50bb83ba42eab15c567114d58a627b85810aba4d94411885925a5589e2158de2ac4b219c2c6837b103d32a63f68ca8a53338ec94c538f967a159c59e8af915c64e3c56552378b1a2b24222923717a1229e26e8643114d4e3e26e92cb86ba4b2a869c2ed04c2098c0e7938e914f434c453562386860d1c560521ba4362e6224bc4971659588646a8284a2570d640618eb7a2560a12453c4dd0c86229c5e9842b28ae1c0c33987391d6d587e560961d818628dab0dc64308565852b0ccaf915e22bdc9a88af2ac0358045af4c27984e3c6a8eecb3b15e62c6456e91dd167d585e56a8e0715dd58568bb8512ac270b4c6805611868a0d7455f560f95ba2c642a18b3e94932924976560da68a00340b7560b90ce16340dc837b26ea01fc9945559aab211bab04d0d30305581e5f18782ac0b00344d35603ac064704afd8ca7166d580e5b68b332a12329ab00cb4116664d445ab546da8da2d6aafecb570e862d6a9a3d34715ed3fb632d8fec9e531fb41b78f28abf7542439d8b68abf313c42eb85870a5916ae22284dd043616aaa4cc00f293157c68b9863481ab0dd42c680d5036a50b2af0c1070161577e2158b36a8db2cdc215946c9e8700347a14a6581b20dd42c58a64ab9738f419f45ab9ec603bc1a885ab12d956c62ec80e0ab13073c01d5175a2ea2b72ab6cb8d1fe151662159458aabb00540805557968a1d3459f4ff7a88a060c4ca8be1131227dc41e949d08563fdaaaacf4516015546a2a8b5aaa732cc43a68b36a9ff15a459954e7a1a63742a5dc0ef06a20cf2a4dce370d5116b63f085ad1f9142468488b42a55f0b2c3a392aea92b2c5c5778e4315814fbe59f8bd115994f96590834f161d4e7624f9588a63b2bdc3218af8a6332d9457291e116414c1626484c5083201ea940c07f00fa1e12912c8cf035547ee1d693f682d31fbc844805f02d23452844c20121113fe63258ff8851f122c147519d8326067409c50e9801a003c91289a685bb208c16e509590460f34af78076a01f195c8074b9389162e4a827d31515fd40767de900ea0271ce46f450038e262a9a7b4c0f324053d0e0078011134d3b66353833511953b1e5a98b2d264a2cea6fec3cb202e01e26f9c2731b9d10de331848d086d37762fc884c9b9f3dac3f1839a949b13f45264da3879a51f4008800d13a9364e07d80389093208c42494e699bf337c7f74d3f869e0ec47634d198f9e390a673c15300f52f5e06b916c97270a3caff4b718536017a446c3491b65015e13d81da800f015c00386d68f4f4a747e44497a3822cca12cd1c11681015eaef80570f4e17dc2fd93d305c62dbc2fa8b450ada17840038b5b16c6190c12c88690782125c3ff834107ea06e41ce8ad306c22c0224bc3c116c62d142228a41156e275c4e78be119822e9c6ee911d0a961ce410882c304f22c545b4874f17c9096641580570f4e17dc2fd93d316c617d45a28b6f0ada17840038b5b0c86096424b8f690ff2279c4e889cf131233047248d8109b61f3c85a888d1602553c4178da30e123fec4ccc7d529fd22365a2956b15a614ee0778b14892f17dc2fd93d30b8e169c2ec94d9092e14ea3d3d3a700ae001c5ad825913ce1e9a146c30b05191e9e6c48b69197e555c6c48b691e3a209c5eb89c704f619945f690030dfe05443d387a90736064c31d4259800e015c5ad8b630c862dbc66d87f90ff6553c12c8573166d14ee5b78ffb2a1e2234416841b166e279c66d87f90ff614ecaa7488d96b610aca87484b8cee31cc78d47ad85f2190c0f4834520a6059c4ca45ab923a0cfa29fc9150671143626e8b04892f3ef43b3901c82cf262467e850d12d5044e47a82a482070a9424b4057800e015c08181132be22d62089c00700ae040c089816728aa3464a2e416782ce2d74ac8884a82cf511478281670ada11147b487f913a2275c4e7898912862f846608d210e26361c68b911d17ca) (ReplayFast.packedGroup 6 0x279c4f08e3718da52a4631d50918c516b60cc807f00fa1e2441591bf2e025bfcb8185ad0bb24414ac38a3b262a038ab81d1bf02a220ac2df93a528e95bfeb8091bf0332422403f807d0f1220ac2c68f530b8e16b488295871476033405994f09ea7064c03f8f52a9e3125ca788b1916464db458e54f19062279c4c58df3268d422658a951f161937ce17c83431e0d06660a8882b2dfe37cc8449703075a0664318950929e106660a8807f10561b4cb7d94d90402590c0cc570382a220acb288105034618b6316946ea1135bfc03f807d0f1205ec8df8433211208ccb8083ad286e01dc27f830d1de150de2d58f0f0c62195c4158591061609ec98a86ff03b61c240ee8685105e279c4f089ed121631b44438f3b107a33541eb90c705463c6ca1b8b0519022afab80d1bf02a25944a9a8076a11346fc32b86d3181a42240fc94d925aa01da8dfc07d00fe5a226f9d6ff02a220ac6f997010c6254248df83ad29e320f44f98beb197e51ba8dfc151105659448df8105034606bcb8187e529e15c0e41585bf0fce18cc1828dcaae03054403f882b0da6205cb7d863329b2279410081052c86068c0ccc5c50332124432c8694adf70544415946e9be701fc03e878902a220acb7d81af032648446f99370adff01fc2c681b12df65bf402296ff233a06741ba81332776279407056ff8b1a5bf403f81b126ea05444159651237e5bfc3f291ed29b251bab7fc58d2dfa011441585bf0b8a1f9c78685d929720c140709059102204eab7ec37d1fc55bee03f807d0f120544415865709b218dc2ec94d9242209cca748dceadf32c5c78f8af09e132be45808f0915ed5bde02e8736aa7354e45974e8f9d1e361ab7aca3514e62aac5db56f3945a29ac5518bb6ade300f401c8562addf0d1c72156ed86f2219436a8818ad0b086c56c54c18daa5b52786c65b1e19105eb4293d28827105c20994c0add7086c41e8e391bb55ba607d855eadcf1c4457d56e5a98a26641d696e0a98313dca6085c4adc736241d982f90686446ab2ec2f907660d0c64c8beb19fa25acb2e8830adc31c24a45561fac3e2c72882c30b22094df6566937d15915b7eb6c95ad107d5b765618c1315e15b1e27b855b0aba01c4b6356db85f244aab6ccf831df95b5e607868eadab0df4b204ead8fda3ab2989c6d306e64c4ab69cfd7277d5b461d994ca8a43148459954cba996361ab67c34306962b52b66c3431b655b2e1008692ad93030c64f4841908256b44208f832b9109065768b0f161a2afc7c182411c85513e58f8ad9289e2c82b63d13d0b895b1627b855b00e216eab61ce691e755b0615a8260ad7f0a6c1d556bb852e083a741c65710563a0cb5d85c2812302447c156bd92b627e2b5dc14b24215ae6700885705ba5a6c9e056b7884a4acab4dc82b2d355ad642b8f4cad672c5c5968b33166e2cc40428adaad5b51dc5ad4841aa122102670c4dd19c15a366fe800f28fa5a3224bc497165d42563079094a5f31cecb5651bf8cb6196497c8019138a26144e691bf13595ac602e8732ad5f195c18281fd00ad40ae81589c6ad5b525c4c98e06a6231b4c1b99310ad571a5c0ad8690ad5337f41e4968d21e949964158e0110ae0b74b45926521992126383949110915a9e6fe83c92d1a4332b52c37f10314e0e2239382ad4703c454256a18fd21b3c886569f875e480ab4ec14b0735599e17c83432cce49d2b4dc60f23255a6617c88d4ad2f2b6c1ab8b0529460be492d56959056380442b82dd1b464994b2b5693806a00c4019920aad230f34b4651b3ac0a5a347a18dfd9bfa0c340a991b2ad1b0544a9a968cac0b0f2ca3e83cd00225812b47d1df15c55a3603e860f2d124252b45c3cb079a4332b44c48d0f0137f6415877b04f237f4331848d0e0d368e1e58da2ad0f1c449aa5621907e20ec1d68739202d49d617c83b30686588280ec82b091649d480e495f9196257a7fbcb29165e2c5c5968b052a720ecc7fb5685964e2c541a182f916b62d8c57591eb1e7a1c244cc5683891a09ec03b425984b22cea24bc497166d5a0607980f1172959fe2c69328acfb287c41f567b8da64792b3cd51d16394c4e101931304c6097c1588234a21b195c8865677932a3742b3acad9292e2c0ab39ce0713263902b38c82f064220c48a1966f89460c72b36c6430f962cec5ab85671da559ae6209324acd3189c9945667947e496ab32c6d52c65434e1bc90d2acc72c9c6be8ad2acc32c746be8ac8aca70b8cb29565f93f22b4ab2bc00d0022595ab2ec50b0631596e1ac8abeacb30df47bd5657801e2752b2ad62b1615594e36a87c0863b369444b886f11ba02f418c831d06ae07ba907c64f241d28ee4158a3a810b1c2c0424ca385f2328a902c4f9240956e618695b899b315e466c4005861600124ccc7d313311a264158688aca320acaf74e4b8cc6392aafdc78d2bf5571e24695c6a753419c9d4564f8ee6208442c884d0bf21974301884f0342342c360908d057259369a48706a86b0cec07980f12869280e97a8a028e07159c3814687906e1a1a51dc153147528fe0198a3ea5ef022c97b4a49868629223ddc7cd0f75248602e892091df0d7447748898bda22226e5c7e91b95313e2248c4e98ab022c62a520588a24812adcc7e32b7128260088a08a76f15e49db4ecf89ba3b3a9d2c27b27494eee0bb93ba800b)) (q (ReplayFast.packedGroup 6 0x3d842dccb37168a2c542dc8b009ec315944318f61246f48dc5978a21152e297c58b8b2d15e253de3219274a46f48dca57ca251536298c58c8af32db62b1291bc565114e44ce17c8abd15f22bdc0778445085644ca453c8a7146229bc5538b1f15f244ac56548a78aca218c45392369ec32c1c5828b0d16163d84453521982a2218c36a963b10565944b808105034618b440b40918332024490c93152b1d491615987c6a43356340cc4241802e4162048c199243217ec2fb88630d9e58ec0219313286e509417194af029617642f0882b1bf6491494e94332ca6098412e8709068207740fc8241291e1f343e785c308e60242922c1992432218c367963b00864c4c2fd85f7286e5094a57814b105653dc3849244812302445108a9714be2c5c582927515e102463e6960f05f22af457c8af315f603bc2b58090ac1f2c1c5868b0f264a1d3437388a112c949162f088632c7637eca1b82e3102e206430e83410f8e0aec95a839b04ba0bdc0ee82409bf72cdc5a28b15160237ec569424184822c5c58283b32dba33ea120c2412c1e2bcc9228ac4ac1f583c5608dfb15dd583e26e83b31d9e58b456554f785c6218c367963b0f9218746e554258e52195ca7b521983321b3c4319219284a135cac693c30bb2536460782931f9d4f0e9e1863aa84b066490c9425262a583a135d2d504ea09ac3448078ac1f5634ac7c6cf10c65a92ac6c6cf29e3218c2c68816a9ab34ec6085425a84a1b3c41588632c76010c9899437295e17640a58414a95f0b8c3678c0f26e2594c10092b504b950de86693c12cae4f4c97d92ef266e43c2a12d6a10e52563421952198d9e218c03f807d102e4864b7d878b0bb218a460787bea4335a848df8432947f595c9e98011001a003c9e090f5138a137422292188def259c37b43f186f606e4b3f4199a74e06642f083f10b8e28fc24b96c31f0128fe1f894d9033217642d3882b147e4e6632b827324221c129a3c58d1ffa1b6440b43f1833217841f884971f024c5478a4f8196c62d1485a94b516da2d6c6c08ea91e153c5684484971e7609644fa89f309ba262c5f5934705f22354b368b531d072e645af46f796624c945ae45b999462b4a1f8c1990bf617841f880430b72522478a95092ba227d44b38e370dee4c4c2d2823f0ace13747698e108def3c54ae889f317d652247418c8b2b863eb437b4f15a16a3c52741cf892ba10fc60cc85fb0bc2163474196fd008a0fc442085a513ea38dca548f8119a20dd4b344f8193e62fac4fa8e37291a20bc7d694e3252e2b92741c1990bf616e641593151f023bc48828e83061a12342dc4f8189fa13fc2da85b30b72302494e9534826b0dec0dc858d026914362868b069ebf5094373425984b22cf26ddc2f91b753a3e5658acf23822b220ccd3a70331001641592d50b7655349d089ef001e001414b8cd2947f171c98a8a3f29aa2d8c5a290b516da2da458a84452b6928fe73488812b5a56bcae48e8f1b5526b6a6c93a08b73270c4ea89cb0032248c01689ad13ba27344ba89c70e86111426e83b324ea28fc7af4399891a3c74a6c90672a0506660cc839921125c0c84484971f0213f427f95870b724a749d245b989fe13f43f09535202e16e439c958f0e1216c499ec82f13c231b441e8487ab5a56bc1d984869f03125c415910513de0c340a995ef25aa0eb42e3931529e202cc05880e51f022d8c5b6933d16b53e0641889e713c2262c71d8c6d268e5b3484f883c93df561c331848d08723f24526930508b116c65b18b4526aa2d6a2d5d679163d121e8e08b1c8733066424394d90b560f3c1cc87e1291e07eca404399890e0e640cc85ab079e02044f283ad29b2171c4158f0d0b6219643f3839513de171436994b90b592206a84883c8b57121ca6c85c7073220acb2885af1e1a16ac32c89ef0da608042d6869108361c247c08b37216a52d45b6888116d13e0698895ad2b5e57244168e8f93ce5bfc71b8fe5160d27beacb950913de56b4ad78631088a583a4f7d31129c65bfc4184631ab5a56bcae48e8f1b55121e1cc819925aa121c3f084db0c620eb47c083cf290207f40fc89ef2a124c4441e94cf29c627d43868e3b16ba28d45398aab1642599c57d5311aa12023a7c0c4fd09b64e644e2801913ba271cafd963d1ec311147b04631890e13f43f292d5073216ac318814b09fa1f847c08d3b2d7e44927c0c7e50fc24c440fe964321fa4c243849597295e3e045af8b0d286e2d72a57cb2316062c84a1bd6ff1f593e067c096ff105d3e06588924915ad18c641585bd23da0e6ca5c81d10e664c222d8c9c5135a2774a5789c6890f0e644158f0d299216fc0a585bb25aa066408485ab0cb2121c34487e709b216b418286d3248e3e5c02281bb0b1a04dc40886348b5727144d689dd139a271c4e584452da10e66415865707321764a6c92112bee540c13994e91e1a122c2d8848d1b9e594403c87888733195c96a8f1d073216ac0a585b92422563a2d5c3990fca3c742198657033220ac2de848b09b23e041d69433253a0f3c13c9473291e076c384921103f205c431b858d0c6216aca1b882f1e1e27844f68c6d110e54ea7c0c657105654d498a91ed07361bd45e143999e3a4b5432b882b2a9a16fc9d08f0d1de20e6439680791f0116b634a82990d1d06660cc90890b5a5c0ea3693632dff) (ReplayFast.packedGroup 6 0x9ac41f89f513e6262c71d8beb1936490c2e08e93099e2ff422c8e4b053a3dac320881b06820dfc085823888b32cbc58b969715e108e6a45883f13e62fac41884a313f6221c4fa89671c76262c3e28c1f0ba61c9411c8b1f264a2c6211cd5cd07ae0f645da88cf11fe06ac16b817d04720cfa135c5e110c65b843e0425384621784082808108b2089c0cc809110c609ac30e8253102d09ae11885e1020a020422c822703320244431826b04a7094c86882ef9fee5b7c72589f484a720ac13c82530b52373c0a982ee84d71f1c3df82af05be1cd4129c82b1f7a10e40a5942905dd08c6082822703320244431825304620eb415c90d104d6133c21c87af17fa1c0c7fb94771c963b3c3d6892913ea1c9438887232d9e573466a8a3514e657aa381c4cf0102116403e882b2a2e293437f948f00f219043f1815325aa171c314881b06821c0c5978b1715e24a64b4b47038f8a35e421580b3016203943818b1f163253c4577470390623c944f38af915e638dc3dd870284d743442e0870918e23fdc72591f88463094c082808108b2089c0cc80912ca21e2c3de843905de43447fb94771c9651644f38987226a32fc6129445010220ac13582c30462005c24885bb09b6232c4178d89201a1eec5ae47ad963e2b645778b210f5a2c0a725c98b1c6e5164a2e478b80fa218c31694d905be4d62129c1050102116411381990122218c8688253099e10e43c583ad05660af43e0870917fa392c7678ff69c973ef43958e4b0bb213fc9d04bfd96062bb49a58bfc9d9f51143e2842b28be47e2725c07d010229343958079041e1994a3f478b84a6218c3c58629102d1e2ea86814b26e20b7c90c42efa02e293403c425380fa218c3e382df29b218b2082d3150332024411392371d9e20ac431810504a61ea43cf83cf00fe064c3c592470c7a46fc2ec94d90b1a038cafb9105147601da129c1050332024411392371d9e0f3c0c982ef248e094c14994d885df089c0488199246e3b3c8688105079e06740a883ad1056218c26787af05de171ca6c86291c963fdca3b842b28be34a2725c2730dfe1904725881b01660d045fe8d79162e37cc5784d798f8a10ac6bc8b1915b22bbc26e856718e935e64188df313ce2bcc4ad94d28f8b2cec58e8a2d14d62a8c57b84dd24e90bbe0a8882b25aa566ca3785bf2d061f8437f4253a1a2218c923863d0f8a171c2c6870918e23fdca3b8d79271d04160cc8091044e48dc7678863020a1ce43d482530c5a171c86885b10eca3fdca3b842b28b2261c4c78c2518fe534c11f410583320244113810505de52baa89d5a3201943465b18b37164e2d6c58a8b0115d65b3c17c90d0a95f52bc26784d71e864f04b2b90f525f643c4321842b29e30be438154afa46e218c3e28c7127874834b5f462da786163431a4105844e02440cc92372ca23b3c415886302a25c048f58ff7295e0dfc08281a30c5a206aa57d70102a220ac431858d03621ee40d1863d0b8e536407284cf0b5e47b440d85c505ee0d0423994af17fa0cbc19d9455122a2624a2c54afa88a56b4ae4874d2b1e1374b045359a0ce1f1291bc5e10bee17ecaec800d21d643340078f432782595c87a93d32bca248c01689750c86277c9928f050ba225944b38beb13ea59f2767d315044e06644318ecf2d4944ce58b8b1f16324d5458e4f61a5de43ac7a193c12cae43c426e92ca9d9f53c40cc4bfd960e2ff458245b1a1d643347a1951321e9094e03f97010f15089e0cc88630daa58ec02182270bc217dc2fd825305c616c41b9881f04c2187415f87c68b63066443186d52c76089c2f085f70bf6094c1718043012216c41d6929d2866594c3e382610e12133c1a08dfb1d9e2c5c5828af11f223c62767cf61295e159c26e91331d9e2c7cb158b1c9d9f13747678acb2c6a2af27b0cb0717fb159c7b045b185c617ec2fb86d510c6205c30e87c70f924ad499f825d06164d62129d0cd2782595c87a93d325f60ecc2b384dd1b02310441f42278332218c36a963b0086094c03e82e30b620dcc13082632866089c0ff965100f21a26a6c86888b63066412982e300fa218c36a963b008602442d883ad253a50ccb2987c704ba098426781dd05320d04a6c87352742136c40b923716c62cdc5938b5b162a2c042158643109516c60cc825310c61b54b1d80430122205c40c83412b1a052cb5f85b0914f03bc56045b185c601f404088630daa58ec021882b2ca61f2439c8767256a4cfc314825d0fca0bdc2dd81dd08e6229c59b8ffb0b61229ea22958f114e2cc45fe8b2cab1f2cfc5fe8b3a914f218cac784dd1196241ca4a83b3114d563e583965516195636ac690672a1b20ac135950d0b7d563617186d510c6594c3e4933f0c522fb299fc07d010220ac15d92b5073609740a58d3a84a74c540cc88630daa58ec129943709ae4f0c2ec94d905d25afc7e74253833201fc129878b0daa218cb7d85d929b20ba490cd6bf0f81094e0cc921903260eb443186d52c76024441582530e563ef4a6c8cb3124218e426d84cf10320d042dc92378aca48dc7b0cb07160a2c0c5868a8f14ae28645858285088a10ac99f4253833248648df819910c61b54b1d80911056205c40c83411ec20ba4129824f29b232cc96a959b28ea1f843f2968303b53d861d681511056218c3e087c90e72133c31485bf09b6))) (q (q (ReplayFast.packedGroup 6 0x8441978b6d164e2c545ad871925da44a441a522ba52e20f290cc48b0eea3022906c45517e9415e593905715d5116600b801308b143f627e84ff297d434627e84ff1e2940763188d0b17ee1ae27fbc2c10f0d3e06373946b10793c5601d803d0d793b3e41585bb0b7e0544318840f00792e5e2278b9698030c146004e4b83f64dc26fbc011001e5bc26e7cd3b2b7d344e32f86612de1334e1698a48996710acb594ca795ee0be45854c4d966e2c045758ad325962d6a4ccd6512e024b04008800f007a26625fac6bd0d6e0afc3c34bad90560014adc94bf0fce1cd43c3950d283a052ca2049efa02e1ddc0074999a7be54c2406c73d16611e9e41586b9045a0754add93948e6b20ac360953103aa56ea37bcbed0fcd18c635e92b50d6d105e3668455180a105a316d31506fd116632a845508b230322d8c4c509821ada293c6b909921af222cd5890d79105e22a803b0d79001600295f910b217e47d3882324560f2c1e68239027a1fb43f4839924ca0b74693947d25f600447a1800d21ea09bc4e282f90686104c3888f3d21d50e6600282390fd21f5c41185f910b2213439c8fa72bf20e641f3c4c52a010e561e683cb28fa5a2c97d80111e86003487a90eb0032190c38c9672847300142fc882310b2213439c8fa7079a0f2cafc8239072a5a5416e8d272d7251f40088f43001a43d4b4389c4872b00142fc8239104621647d3922b2bf24d1c98a839487330f341e5947d1b4600447a1800d21ea4f0400c871926a90e5641185f9109a0f341d6826f0ef2131425f8cad29e6171c2ec9619037618f441a856513ce256c1ca838b0b8a136c28a80c326fa2b2a1cacb051f225be2177d6292cb508e60028fa710b257e498a823905ba1b3c137858d1ead0a361ba8c1a847300142fc8fa7079a208c9158859109a57e411c858d04de1de426284bf29e6536414684fd292210cc0fd85c126110a362e28153072a1bdc3f3426f879a0f2c1d690f11b464bec9e08ca325dd08e62fc8fa70796208c9158859109a205c36990fd0466041425f863529b208e43f0949103f60a3211cc4c51e1a17140a986f7260904161e683cb075a43c4a3e968b25f6004400690f521d63b3c00c4005a74e0012048c4bb0c79001600280910fae17d49b2843b0b0215743f487ed0fa65b1403885c70bb253642e2826f02a25b1c11c84130a4e47ac418810513ce38ec22c42398fa61f5c2e281510faa18c43d38398820b20c44f3898b1c6e5164a228b532aa21a8a002d3a7020a17ec2fb85e1000a02443f487ed027a08e491b84172dca0bba11cc1050bf617dc2f0800510c602443f487ed0daa104c021943705c608e41f39433253a0974b2982990e690f9e17186d50fd21fb43ec933f0b624834b294239a98a26641d687091b9d041604887e90fda04f41f3862d23d651dc7fb87ad1c9610ac11c934b020a378c41c94628c5b024400288630fda1b5420980430c5a0eb42dc880d0b8e1764a6c82e9065e1ce490c480d88261b5443187d70fa616fc0a89537079e50cc31c82e317e918b620986d510c61fb43ec8bbb02a2052ca9b85b1286e135c316863d29b22034174826305323f3a2d8c2e3267e48621f3c00501221fa43f687d70fa61f5480e89ad04e61cac4cc8f6b0e720f9c20990d10b620544b808d130b7d104e43186d52c750f9e80e943702a25c0465985bf075a09cc39585c71ed616e439c832e87331f643ea8bbb2ca2052c1cc96bf1a76334cac3400581221fa424b87ed000a178478a8f80800b02443f4800528da32b4a84931122660ecc844400581221fa43f687d90fae1f4c3ea8bad189a59442d489ef000a405c20992b507cd2eb65d68c4da40e491a5d6d6510b5227bc002827b202e536420992b52a45104ea6c82730bb2122cb5f8704812302442fa85811056104c43390732d8d104e0488413105617d427b85810aba4d94431881b00e21714b63812b0c7a135c6f88df68a4f50647de8700882702442fa84f726ca10ec293882b0b025b142e384130c6332b48448c4d16c6580c5ad4413812217d441584f726ca01c42e281530b025b14a6c826f0a4e125c21d91052b0e42242098bad0e0e1c2439c933d16c6329c5ad452789ee20ac78685f526ca10ec2c0855d2d8a01c42e385d929b24e642e281531b7e149c20385ad0da6565c3188e9287e720ac1f95299832618f2922d29d248a0f3a638d1c101262b9a631cc6318e11ba632586e8a48f20aca3994e92c620f3a869cb6316da2c9c58a8b0115d63b3e169821b14913a4e73488809b9f522c6fd4d798022003c00680191f5a2712638d51d163d3136a848487065d2ff632c865b00f11f1634785ad0e651ebe58c8b0315821e2e26e8d9e8e0756645ae46f78cb2196c03d45c1ad625afa2d4c5fb2e010fce1868c4c87cf0c2ca3f882b05160baeb4e8d3a8567086c3a18dc084d7135c2fb87c705d60f9ca6c863a84a74bbc9e090f521e24bec87580ef0ad6030c1a3803f05f2086c64f4231ab9e2d52113c86305d6536431d83f3103102469d380908333218c36a90d32c76010a048d315012104160828b3716b6589c5b44105a8ee3fdc21591352dbe378c37b89f4812304141138199012208c439c876721a23fdc11cd4771c9627d441e91352b5a544c9aa4231820a089c0cc809110c61e3411885e104a60eb415982b921a2) (ReplayFast.packedGroup 6 0x27ccaca883c81c7001409a865d0caa198432f87e30fc21f54415825b10ce013407189e521f2344c03c80770032248c0168975138e27544d3898527823c4426e9483136a27ccab182cf107a37e42b3936d1da21c3c150818d0ba62eda071c00500fe1cd403d815325aa17641ce80452c16038caf0425b800a04d432e8655195a198432f87e11056096c4f290f900f201dc00c89c7134e27343c38f11272a520c36689b508b3381c875425b800a04d4330865f044f20ac03f808100f60f3caf741359056001409a825b0d92218c3b584d70b621f1c3df829529b216ec31d86350b7a1f5c2c682272a6d096e9d3825a88332d145808b150f062b4a1fdc5af29b1096e98a825a872347745a0425b800a04d403f8081083212e4290825b08b21b1436684f7061612941e783fb2d76076c1c885bd0982131436043fb861620ac2c881d50736052c1fd4521a9b20f3c2d74459897213dc3eb84190616001409a825b010201fc41585910a4e08a40e781d5079e0e6c0a58459262a17043484459894a4c541fdccad105e278463689e713160eac13f86292b5e11641fd89ef1946577caea43fb905e27a44d289b913ce262c29091bf1ee6456c2e985d1290a4bd41fd95d488b320bc4f08c6d08b239f44f747c996ae2b3c9658ae689734e9c25c4679901a2cca25cc82b08320c2c002944b026a1f2433c85bb09724d5a33cc135000a1f24366873510561064185944b0fd2300412d86788f93001409a873510561064185944b0fd2300412d85270b6208a42dd86798b8e19e239ac45326c919e66568f528c53373cb594419a74e001441581352922300412d84190d8a1cc40ad8b97297e001436286cd105657bc96a83ad0b8e18a44f796b3195a20b44f3898b196518a6656882d13d227844dc8c6d107a16e62dc8b26883300144158135292216c42e2815300f6113c20c838f0fce1fa421c45b996da381c5754417931619e418988d487c32cdcb2f8b44851f2cb4653966084b720ac90c848b0eea0a3ca4894d90b7504d64158005026a1b24431825b0b72004c00b830b1ac6003c0a88ddf0fae13dc40c88170b1a105c22a86bd03aa0e6c1f0862c8b73001409a86c921a2096c4f28ecf0b8e3c54344899910563004431829320ce1f043e487390eda18a40088781102e05442078bbb0d7a0eb41178413065e16e212dc6c910561d8483a820f135a1a2427b8454841f09cc39586fe826b001409a825b002e083c3eb84f7175a219c026920d0d8a115439a95bf073a5aea39ac30b002e004c03e83c30f0e1cd25d6c20f09ee096c00b800517da115409a86c5195a1b341858013175a56fc03e87870e6a0eb4b59882f13ce262c98a8dcf9d6a27bc659c42b2ba92eb610784f704b6005c0028455026a1f5c00981cf052e1b04a6c8ff717592fb6107800509ee096c00b81352419083e12d830b002e04d441580051802512c3f48ddf02a256fc10786cd2d75083e41580171bbe0544007822d2b7e0c2ca2587e9180240743d382b517da0a5cb12820f06f2010c1304bed802e20ac24885bb0b8a17640a88dce84b704d400290fd026a00144f294bf1332096c1cf868893334f8c9b2425b84b600144158c01026a1b1465686cd13320e3c5f685c50b8e11cc41889e713d227844c589b9134a31b465991bf9d6a56bc3ca948517fe57245b44999800a20ac60084d9026a1b1465686cd0fce4d5c2e38f5284b704d4415800521a22fd44f293e3007a3b3c203840f0b8e53643c085c500fa40748df922f073e00142ec85c721a2001435c8739105630041c78d3b13320ad499f825b06fa010a917c7e90b5946fe600822b053232b41cf8f53933220c44f389e1131631b4659c9ef2baa32cc73ed5af19462cdc85a94b51e25328e41c868693df42745ad4999995a11662908eb52b5e47747b9936d29090a663f49058826b001409a8013002e116414c84f708aa266400787772a612666002813508b20a6427b86c513de005c00983c3274a1ce498a8ca2853327bc185882b135a512c401880926ea064c00795bf05324b0222cc005026a27bc4cc84f7203a0f0c73e873908b24c54002901d002e004c6514eb59d6a2c047a98af69d6b3ad47a98b6d164e48bc5754f53907a27cc4f194ce9d6b2c745ad8b0b24562b82651c193033a0eb40028417008a328c2c68f532b6204ca651c5b9107a27cca678beb105e1c645968b3b15ee2c2c6518ac888b3001427b87d708b139f627b80171d6927beb8089ee933304d413d830b105600144d6944b00ba04f43f48999075a40741e181510b7e171c5de82970e72076c114924693335c044cc82992b7d04d60028e7d0d9a1b1409a84fd09fe29a400c85a98e7213f427f8985134e55e49d389cc826b001473e86c50d9a20ac4d68c0109b201742d4926501c246fc91b87770d624f3c9b281351ec1499696a800d20ce4b0291bd1bf0e721ddc866801121d643a402d8018a37f29a42468fc88b5326b402e882b180201f48df85a900ee28ec0c9830d01c6200c2c6863c9cfb20ac00290d1135a300402e923700fa46fc2d48077147606741e180e31cfa1614628523790564074b2889991e2a1cb424680110eee3f2273ec00521a220ac4d6805d04e646fc2d4807728ea0eb418685c70fce2ef439c92371cf9491e1978b6d164e2bac5ad922f8e3248ba91bc7e9027a)) (q (ReplayFast.packedGroup 6 0x18366078d3b0d2518260a78dde8153183430488232a163224a9080a9032e114c2288c0b007a51f47be47c58caa16c479987c493430d543fe46f7a0422a92356c68302b5183e75a86be8c1b208c356865d0ee637f43068b9327fe0f34846460d8c1a183c84646ad90461ab43b492bc8d5b17e435687ef0caa175c41184f10ded1ab65ff8bed17fe016436f85f910460fcc27885d7191216ec96a8151287a32b430b87d50cc21ab49c2852d13ba21342b6858910c20d546c14617a87a11cc4d0861704521df492e49a18b6e27744e289c914d215b439c89a097971fbc32a84311e1a2f2c3f349e5904616ec96a89e485d7197c1754bff8bf2208c1f984f10bae32242dd92d502a250f44f2849093433d0caaf8bff13421fe25e5c30d1e2927962d886610b6d1e065b3871116b1041611593f880b30164082860920761144229857d0fd613c44118ea90f022794800405980b21e0608287eb09e22f2c3b9865d104644146fe830d196629a46fd968880b328bc02c88230fd613c408286550fce1b147548c01061a3c54218922f0d2a1a3c14c805f049a35fc29a92a52d62037202cc1050fd6161c02c95a7226e04144118bed1c1a0fcc21a865f05d61e02706d5a7020a1834307949f1c1a1cc40ad86309d6b197c22a4ea98616512a4e1c2f9138539f61ab8aba9bf7183430780109bbb2f7c5424cb389e2208c6594da38762480c905410590b20412659c60d0ef2122c5c985c50cc6339a5bfc00d002200da4e1d1211069000e6fe8823212a270c878815300052dc63218d9e87cf5b4c95a96c087c7033c29943c98b1613c49918b710b161fac1ba8b7f02b62072082cfa710460f9c3f584f1220a37f4b4d8105072a0eb42fc884d2bfe1ce43bc83a325f643d400692ef0022514487889dd01de15bc3c1891912362f84482836c872b1fac6d141059f4e0e541f38cb307c6208c1e4884d0ef204121e4c60d02090e5641183e70fd613c48828dfd2d3632cc1f183050fce3fac7788641072a213c1e496a72d521ce497d800d21d643a4b398018872b208c6ee87390ef20e526fac58b06fd373e89b867f0e0132ce1f385f91a4d19fe89b867f0e0d0f9e27888231966183442883e71099368e2c58ffc9b3f2eb43e7916a9a2719fc0ad4cb389e2208c2eb95a70bf23ccc2dd4ca39046183468643e38bae161c2fc8fa707c628ba5f6c73102b5000e3068002977f2eb422287cb1ec52eb6222821b06a203bc5df8dd08c531b243144b978eee4bf24e0c4550c6126663f68df4901b10cc14c47af8e7a4db459f47a78b62103c31840df81be2982387c7af162d1a063bb8706807700f401d80791e2a1afc32e878684df0ad413783cd1f4d09be15a800504de1b2442b8e0105ba18a63b4939484df09bc15a83c51f4d185e00b800f08aa1dfc803428f851e2bda2d7c3cb17710fce1e5868085d71df422786b684df0ad441580052c9e21642fc8fa7109a34341e5873928fa368cb458011001a271400c870d04de1b3436290eb2c0a381c8ed91b684df0ad47d3882b000a17e442c8d0d2d160f2ca3e80112c9e00344e2870d109a1ce4afc8f150faa1f8432a8819102e58142c6948304de26d41b98458856b20ac00280e305d6197c330865d056a05440d085ae856b4e9c00280e3056a1b2417587d50972218c2fb92450c2e00341f982af1ab9185e00280e305d61954330865f0bc243e49f989c7134e27341d9871129150ad615a800505d61f8c3f087d501c617842fa8867009a01141f881070c2e054c058839d27b1185e32a86610cbe43e49f9801913ba27544d389c109ba367c75491b68b6b38ecb6642b581c6001417586550cba0ad22d7c07d00ee0c349f845a99ac6003a290d0b518990bae9d3813581c6001409a86c905420bac6b185fb001d0bae00280e3026a1b2415082eb0ec241d42fd901d0c2e4e52175c005026a038c2fd882b0d92434460082a1203a0bac78a800d04d60fca175c6c9054218c40088407236a1db4158886305324f0c3e042a1898e132c35b425b9682519c2a24135826a038c415800504b61f9427e84f70b6a0a84175807d03420e6ca9a81d50f0e48b2175c00f04ea0e6c1608455200d0a8612d84ff09fa00148688a6900321b3436285a884b7038c2f0882b000a096c185944b0fd20bac0a881a12a6a0a82175c00501c604d44158c0104b60c2ca2587e905d61b34b5d95be85d70c2c175807d02a20684a9a87870f4d0bae185882b203a003cadf827505d5096e002825b0d8a1b3409a80e30a4216bc90392c08b5f17ecaec800d219a423487580190e7243a402d452184b60014362852084b700144158c01026a038c2fa85fb0c6240742d7861704d614841f987e9007a101c82c868f0e12096a30ec58d2df9096e2f0861d0b1a096a30ed6fd04b5185e415877704f21c1c1f9848d007916be2fd95d9001a3c52290c0e3056b1784150c2a126c50ac615a82b10d7112e630e8623102d0a864f389e1131631b43438b3716da2da48db8b5a84d70adc15d86b884b737ec7c48686844f185c30d8816826b17dc071c005026a1f5432f86610cba195407186c910c6205c2c0858d044e5bb461e825b13ca01e403b8f6084b720ac03d876b04d657ba113c8630faa1b2440b85810cba1954330865f0fc220ac11389e508aa43e401d89c7134e273435f87392906) (q (ReplayFast.packedGroup 6 0x46ba0d1c86110ba000c4a6410390c2217400181150bf2208c2c881a30f0a32ccb2b93c1001a004400792fb219a43d42b48019124600b44e287f9069e192c39d89d113ae319c9978be10205068e00194bd034510565988569167d068e08a87c510c2068c58393111631068e411800310ba218408a87c5079a05445fb85f910aa1ce499f8b0f16422df44e889d717d626e49aa83fb082a1b1c2e3863326321a2c0d1845b01ca4a229aac85d195a47cc0a8882328dd4cfe001885d10c22fdc99f9311267a2c4299fc86110ba2c8c99ecfad2ab6279a988cb7d13a22fac65f81510bf2208c20a4bf7966225365998b1717262c123e2c86110ba000cb2b93c1001a004400792fb219a15a44e28b93003111265fb84c529da2ac42e285832279040e32586a5088e112426e88a112d64acc47c894d02050fee2fc8bbb10ba208c20a87c507f61712984d07d0d2d4c16a438cf099df1c342fc882317d622846d58cef1ff12ff626e8fad0c96278482788ca97271c341a78d82899b1dfc4264115822a17e44118b92822b2ff408a885d16d62d9c38685f910460f2c1f98fad1efa2d844f389e90e72192c71b89a50dce11ccab784cd0876398a97ec4f70bf2208c2df8a910c56156a95ec9e7256b38dc731509183de0c7a79cc655282104565fe84f70006218442e807d0bf2208c1e583f32bde3df439c8f15087604545988a3514e62aac5b28b0f16424f945ae87fb13a2275c6328beb19fa26e432087cd288a3ce4326864f06423a646ef8afb106259bc417411590ba21842fc882307e601f45fe83cb2bde3c5421d8f7d0e7204545918b5f1622192c632c6a318ca35aa08ac5f9104601f45fe83cb2bde3c5421d81151cc6503c4ca411590c2000c2fc882307e61c345978b0d163e0d3c08a4f1589ee17e4a188ab097fb3c545fe8b6116ce21745b5864b1626000c59a8fad13ce4244827c2f9209d4a4e4f38fac97fb218442e8bfd16822cfc58c908fa5262c1a5fed2b5104617e41e595ef0006218442e92a50ad24af45fe92fd16e61ff44e88beb211e2c3c7d68b10a11f000c42e88611e2a4a942b48823256a17e439c92bd079657bc5fe92fd16e61ff44e78cc1140227442a88d41173a275c5f089b919fa2fac26e829d0e064c145558b6516422bec17c9295154a423c9c186991d3202f443a90fd2406228c38f9287174d4c162b48b730ffa27445f5870309ba452c6c182f919154bf66ef948f03fa507295ec5690ff250e44e84d3f89ba15a4930864d0c9e43f40358d3ea56b0f2c41185f910a94a965988b05162e2ccc949c70d24cb0d3c9614f158bf23c5292ec6451639493e49792eca48f1b344cc5245881e115291bc72f0f8548b632a86c30d6d486611492a49bef00346fb485f90be5502906c1d5045d423610d82489093208c9ff87730cba0f34426908d0916486442451af8c8a34f2704c0111c1144861a49120a1fb225c6d2887521fa03c48d751dd8faa198453051dba62a2bc28dfd31515d946ce3558339088e4aca661d15b19861e543c9924f1dc5448617c9260a22726248db4a01806a00c45008a62a1fb227c43780f125a134f64b58d3ca12b198411485269fef10ac6924fab88562d627d3c65522253dd68db8b1c9ebf304410093709ea74a2c19a86a696ef0d3c5bb4f3397c6525a78ac82307e53b3e36286550c613ad63fe83491c1b0e748784e09801a003ca244dfb806203d26f0c65d0d9a2e5a6efc7f11c1136760598aa49ac30be45864cb996522ccc7f28b2e95232a442e24cb3879a2152644ca8b22aa2a1a5cdc71116b92dfe3f98d9c96f72dec5b98afe952b1fcc87f4a918982103c6ef42e185c21fea43fcb610c961cec43f46d78caa351a254c6610d710f1e3ea8d6082d32bec7d68afc80b30f1c3bd88528007000c54a80591bfa32cc054d6912abd000e2fc8a951046000c3b1929280074c5402c85f9152a000c32b85d71e3a13c45cd8823191202a4aff8dfd2bb60544b4692fb04e61cb49a290f521e225d449183490dfe325c3fd8739278253ec4eb89cf088a250c5f08cc1174e3dd435493831d922f9465c84a91f5605a2001c4f1152a175c5cd9691262a016405486d7152a17e42eb8f1d09e22e6caff8dfd2bb65a3400191b325f63f5c87a8b7f21d2006432183491522378487581dd1bbb0a4c12e41459e3a16fc0a28fbd2a2132ce3bc848b181232ca6a7c2111a2d2a562fc80a909e2208c2eb85bb00e254842fc8a9510c2208c7584a95904613c42fc85d70b7611cc0548059152a2d9c5b08b431bba353c5b54ddd8c961cec3868f5f1fc90db622280ef1ec610f41b687cb0f9e13a43a286a717a20ec45ef4a958bf2353c54a83a30bf2208c9cd4d4f904632240a884f10bae16ec42e8ddd09ae1244a1e83cb1a9d377642e88231912175ca29863b0b1254da54ac4f100b217e42eb88230b762dcc0549543152a2d7451a8aab167e2d9457d8b210ada4e4417c89d113ae273c5528cfd17c22e7466080b3252a37ec2c493ef159a3b2407793890e8a10f46ee4dfb8bae13c48bf91370a5d35ce65b8fac952b01642fc88231912052c05485030b220eac13f8b732a861fec4e889d713b62fac67e8be1110e52a4a46882f10623eb417c87152ae6549451c8a949817236c5c84bff995a35ca5f4c65b03f61a425c9c3cb10a127763fc8be92681) (ReplayFast.packedGroup 6 0x1f943ec90d68bf30b4c94f83d68b6f0ecc418828513da242c71d8887062e376492d453f86b217246cd444986b20ecc7fa83fb9c760a12175ccc10d7a10ec7b1425b8ef21dcc22b417d82fe05f419d4103963215a458b40a9966e10ac5ad40599f562cd2001c00304de040c1fd8059020637f4054405982060fec08182eb089217e412d8059078a217a02cc5f900b25a4419944598e5629d43e0425b82060bac2fc882304b61d8c426444982061e349d3825a85d7040c17583fb89161de42fc8823181252444d685c52bea339a199c01129310bae430885d04b6040a16ec6c723c9096e2fc80031bfa2124b4696912cae00449a2800d21ea433497d8975124600b400c803d15624f0408ac569069e4cbc1994103822a096c08182eb05ba2daa1cbd14b0a7d0bae12d811500fe17e441182eb09ee33c4224884c85d7040c589810300062cd45b3825b022a328c1758b42822b045497e84f702062d9c42e8b6b04b601fc0a98f150b6e10ec5b08cef132a398a08ac10316ce21745b58b43022a2d84a7783fa85d72ff45b0411584b61df40818b13072e045433090950d720844827810310c22c945898ae90696208c2fc825b0efa21541d68339122a2fac1fd411584b60bac41185f90efa040c001885d16d62d9c59a8115292227244f281530b8e2a446d5940d13ce2d644c591b6872f040c58988230bf2096c3be8855075a2184592885d16d60e5c574834b05a6494c1fdc10316ce21747d68b6a872f040c589825b00062cd45a184dd16ce21745b5870d0d8e2d647d5864526da47342e382f9072e2bfa12dc103022a557cb4d81150206557c12d815125f9096e0018103166a2d0c26e825b022a040caaf83cd10ba17e4411878510a9096e0818003022a557c42e8b6b16ce3eb44f489a513ce208c2fc83cd02a21c344308b25166a215439c825b07f62d643228c0711aa099417b839a84b727a44dc89e71316381c57486c7236e2d62081c103022a17e4411969b04b613dc678884d089237da12dc1030bf2208c12d84591d622c8222cc25b02060454b4d84c31946000c5988b3f0ad22c3c1a782dd16ca4cbc5ae8b6500062cc459f8aab14e628d4199c56916fa273c6608b9d13ae2f844e88beb069e185c449425b84b6040c315833305ba4e9c591433384b6045400181032d364f04b2b92fb219a15a419989d11d690cce08181152d36000c22c96572782137487a92fb22960be4421425b822a000c081862b08b25a6c41b85910f8a129416e8b3316822c442b48b7d13a2275c4e78be1173a33045f58aaf14ee28e45a0946716be2c442b4914b0c960d3c4e292b3088e096c945898301e60ccc43e87510d151f1600190f52782595c97d8011001a003c32584dd0ad20d3c4ba8923005a2df493089d113ae2fac5f089c50f8a4aca4e2c3211b06223638a8717112d1a2e2b484dd256646cc2238335251518ae001862b274e1e34952933d163118ae0018d7307a21e3495287fb069e4cf45834459ad3617e400188231946213442893c12cae4bec008800d001e1ce43b48d49075a0f1426e856912ea00b400c89cd16fa1c34704834f13a2275c8d485d1265e26e444b868b2c0a195480e86c708b1040e08a8103138a21745b2800316624bf427b88610bf2208c0a981511bee16dc5ae8f15161e4f94264844d098200f43fd8f7d2ade27444e783ad0c5626245ce855d1e1603945aa888d1fda2bea4e2c10325fa13dc430885d022a17e4001882302a605446fb8f15098255bc2e389c516462c5c2b98d74938b040c41185f9022a13dc97e81511bee054c78a84c12ade171c226803d10ba000c4e28b330ae62ffc7a78fed15f9271600188231e2a1304ab785c71b56279c66d937b1ad62c122dbc4531e29130e008800d001e2712164c2c9113d068e9438f590f25040e43081030346130c5ae93e500062cc459f856910ba2d943fc89cf198227445f58aab146a129441b859106424cbc30b8da512fa4c942db909291272fac190856909ba225c69f92b30f9a1f162238f528987218442e84c30f8a2c648478b408f8b218442e80030ad24a92261c85d0986224c5a044c390c2217426188931645130e42e889309860d3c58844c3834621744498b5f14722abc0018103094a130c26e88370b221ff44e889cf17d633041908cbb0ba2360c38b8da512fa111412dc25b251616de0c585f28987224c59941a38346000ca5e41a382061df441185f910aa0eb4252886110ba000c08a81a3166228d45398aab16ca2c3c59f8b2127ca13745be89d113b615445f58887244e130c2e387c50caa274c2db47c5995a20b2261cb7d13a215443be88230bf221541d689db110e489c5f584dd094a01fc26190f90b6e185e38f927c8b6f2df44ed8887243a273c5ce8bb5119e2fda0d1c86110ba068c5838b1917262d020d1c86110ba068c2e38cbb0b6e35d459145b7869e35d458841a3820621840d18b7316f20e5e08a807f098616dc330830b0efa208c2fc8855212a08a40fb86c703b6185c1cb946083470454081807f098616dc33081bd034613743be88230bf221541d684a510c2217441b85910ffa27444e78551173a33046a08a011d462c445578b230f8a015407980f113a62e8444b8da510ea25f42f9911c97ef57343e280f301de3b8c4a6c1ab07b91f169458d33067d1a2e4c48ff12d6e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x44007800d006e320c8758bbf1c5138367eb8011001e003401b8c8321d64bec51f862921ea086c0018aa108ca1b3c4d386431c1a4f0422284e5241603bc714c3f125dd383651f862921ea0044007800d0d9e269c32180031542119498b89d509be17242159615259e383251fcfd70022003c0068037190628fc4214c838daa320a51fc30f27a611940078011001a00f498c82b5154238a49e085e5267e3d0c6fe86cf147e195c406533f801e0044006830f006e19a41f88f609c53003c008800d2632275415a8aa109be43ac1878037268a38a44d392cb25de0dec2c2816e9c531fa43678cb4977f086c1a282f901de2efc7148a84a6331fac87592fb05f22194008800f001a4c5c81793c125de161c40b8d070d9e43d44d3864317594c5e2be92fc9b7f1b3c6fb4465a6324bbc98b8333001a003c008856520ee36fc97e93c10fd64bec9aa90cd267e4f4c31488571eae3ff466890f50d9e43ac878821b088a269c68b81e90c8626544ce898911e619dc232942aa6ab4c64977800d001e00442b290771b7e4bf401b83f0a67f4bec83b933f26324bbc1ba90f105f20df48758341219a0ecc006800f002215946df931706661fac4ba8923005a218c68390f504360fec19c533fa19a4bec98c933f25dd4c66006800f002215946df92fd0ade4f0298bc00d001e00442b290771b7e4bf49e09317263215bc9778a2f10ce4f4c86692fb267f36fc2b28011001e00344ba8037124600b49a2813701b202cc878933d87660d0c17c8eb6a6334c5c83b8dbf0fd6159440d5317a62e36fc83b800d001e00442b292fd278215bc977837d21d60dd487883410f1a00f498c90f51d9e269c874933183d2462a98cd0f11b7e41dc006800f0022159497e93c10ade4bbc81790cd21d60b4c3f592fb05f24d1401b9311102e1e3434d844504364d1c52486ad07662a849e984e526622094261907d0cae484434b964b27324dc298bcdbf0aca0044007800d25fa4f042b792ef20ee21649e98811001e00443c6800d007643d443390cd06ea0df497d90f121d6379e10d8cd38766334a6dfc00f002200344ea8dbf0ace4f026dfd31920ee36fc866837b262d36fe0088565001a003c83b8dbf27624c642f0857525de0dd41be92fb21e2379c875531980221594006800f20ee40043eb8dbf006e4d1440d862702724c5e2ba92eea623035c0da8132a5fb13bc8005077aabe003c008800d007a4d14a7d85730af2275463d92ee9e631cb479849cd939a046a5f2c0f117ca1aa4353874720ed4ace0bc85de807303f407d85a900714a962ac819f0c6134061d982f91a014a7e32a903724fb4d9c35e525d89b61fec82e89d70bc22f84abb523182e606ea8fac8850a6146ce23e874f0dcd46be83381790cc61024a6e51a989e61fbc218853520ce1a5a86bc7ef21ad40ae21b902aa33f2a7c0018ab68d5b1ab4ad34b8d905a2e34840518ba3a247e2888d03708a219543628ecd039e093440650f98b0e45b285acabf15da2c142b580c3256e09bc5844e2d904238b2534c83f10763bf41d68739060a197441490171fd629e453441d583aa0c141e7839b21570e940aa5095a0ea1d8441493490df9423e32f840724610b1e16383dca09f38ec4594fed8bca44427d5d0b500062722758d5c90766497270ac455276a020475849c99c2a27245944f7d968e1c445a54f77978a2ce27a9cb051f220cfa78ac5c907113b5e2e4950e9d6b2c241d98b1a9d631dac9e64e1593923dda704c5c9162d35761588d5c9bfb48b43b58ece9bef218c6ecc581102d366e30085810ab935d67ea81249ae71b5463b4d69980e34b403f936a9a93086c22187450d5135068f693168b6b33ec1d985b513e934fe4158d6899df20ac2e14ce79602398458a41d989de157c2ad819f03b132ee5ff936a9967067c9b54ca3ab5e2c8c57e96cd1621319e2e39306987345bc81d4c078afa13bc8cf8c1497ff01fc0cf8d2d207507660ec8100814713bc3f5853327da028c00a8bfd982a559c2af4a5595a60d1c17c890b14aa2baa1f1c58b0fd613d41f14785a3ea2d4238dcb370f0a57cc5b740958e3602525d4c26f16a11e163c280a9166e2d6c187898b17fe2ff45938b6303321b24575962503d242ac62647858f0a02a459b8b5b12b6262c55b8a7f14822db41d487190ce619ec3e586490c8e07ac5d485168f0b262c3c28b370aea2b4c0548b5b17fe2ff45938b630d9258923c2cb370aea2b4c2b280a916b62db4785871916c6420457582b50f092ffe0548b3716b60f44485898b17fe104c575835703d2473c60f4bff9216256c5699663018615d461c4bfd966e256c4c5869b0c86001460f8b5103d2137c575841315a62fde06185750a2d2fc671b89671c762e862b7836c97272c545b1821b15092de60e78e5a956307a438c91d0952310fc2218b948923194c4b542e78b621242130c26104be0b9c1064a75a3822d324f2cb6b16c22ec45b349cd9c2a462a003c003000d272626f84dd1671271e12c8b44938b0d8417e8ed6930712fc265863c912713cc27a89c690bf036c1ba858b02e204ea424c34b04362fc4720482389be2d423e2c0fb27c11e165ad8b6d16a20df493b87d70b924db4a878b451bc24ec439a87518aba03f46fb472b856a0dcc5808b37162a0df456980c306f22c9c5a885c91be51a2e5d285168c57) (ReplayFast.packedGroup 6 0x214442683ad0e720f743cd81a522c5258619e833f06020bfcb4f492d84360d2c478891b04860cf419f81c10f9a0c041d78da284a700ec866800f001a00441f4801905a618a49e080031542139442c8465007a3f5c8658ecf0986269c38592fb069628fc878813d051a4bbc077803f104a037c4de892d1cb1037e65289050246151c0d285e126e900ee008800f001a037c01d8f2921e2094c4b086cd21d628fc4e549619e52094c8788629278243d44b087e90da649b487592fb177e4bba4b0c011001e00344d390f51e52094c31493c100062a8427290f107d200dc9a286d9088a35341bc92ef145e4bec7b189d512ca10ac900425390ce18a4b12881f102e0de43f487eb1ec100ee06f8867001e003400883e904a6205c01d87e92b0d094e31493c127a6037c007800d00220fa400c8465007a48cc788825321e2202c1bc837b21d64bec97780ef177e43d47678f6110122604ad38a5d17d9202674b85e520850986272826084a7219c31483e90022003c00680372466206c3f487eb141258343668f6081bf18a40078011001a00f42c3858d04a6205440480df27a6349c76786cd12c23d8206fc2531012205431493c1001e0044006858713aa13742c692ef00062a8497d80df21ea11147b18d379352259206fc0031542003c008800d13aa18a41f48019007a3f5c8658ecf0d9a130c4d38f610e16037c17b8fe684a7003c008800d0b0e27542c6886704a60fa4008800f001a4f4c01d8d278c524f040078011001a161c4ea84dd07d2006423290f5000a2a84130c5e51da5094e3148011001e003401b8fd7195243c49678d2704a626ec1bc82609a4f000c550800f001a00441f48019007a3f5c8658ecf0d7a130c4d386410e16305a641c1e91cb928fe17c862927820044007800d007a3b3c4d383e900323f5c00190cb1542130c27291d88c5316043144961860a037a314c00f0022003401e93450ac217fc008800d001e400427b8aa1007a4d142b085e10fae4c5c4ea83e9003211949e98f110c5243344339073246a4bbc87880c3107627d44ad92b68c530044006800f1396003c006801107d200649e98f11007a4d142b085e1259218a4008800d001e400427b8aa1268a136c3eb9019262e27541f484650076561c2e48d368c534f4c006800f00220fa400c8f11007a4d142b085e1259227d471b895b0c523d0c36286d321ea43ac1a5821b1c821f3471f462980220034007900109ee2a8426d931713aa119421585c90a250fa6008800f001a0fa44b08f4319064bbc3148d7f130918a61f4800d001e004498b93c1007a25847a18dfd21ea111436792fb147e433431493d307661fac10d8d271ba2267448e92ed1085349e10d834b088a1194008800f001a25d4491802d0c821f2c3e6864f0c96193492d84c31232246c39488c517c2241434886a90a924a440ee90a92d01320e0078011001a00f44b08f431bfa43d41f49317278228fc86692fb190643ac5b8cd9f0f9645aa4b0d2fb147e4334006800f00220fa498b93c112c24bbc64190eb16e243d436480ef0c5200f483a84c327a628fc86692fb262a1c4478c90f099071b5431493d307d228fc86692fb0022003c0068975124600b44318587103e0dcc8788be385f211224b0c86307d2162c3f58d0721ea190c006800f00220fa42c592fd27821fac68390f5088a4bec51f90cd0c524f4c1d9839519a243ac878821b1ba22f8c976462987d21fac3148f430d9e161c7ab462980062a8431490f5001a003c00883e9262e4f0422284e510ae4bec334864312c226141ca96b525de43c44bccf6305f225e24b0c62921ea0034007801107d24c5c9e0844500062a842728a3f219a4bec01b82371b3e3744977899514ca25ac96790f087d34bec2328011001e0034491802d13aa0fa44d3842b12c21b2436a90f5000a43ac3218aa109be320c2e48d6f1cce144cb0d87110e4607044ab8301098630944988d271ba21784221843f204e1672641c00f002200344ea89610d92001455083e9134e43d497d86d521d628fc9e984df219a0d2c321842b08ca0044007800d12ea248c01685c9012635bc289961b0eae1c8c4ab895d12b60c046368c2517a623144f38cfb1ba20c842f5843f25ad2586431800f002200344ea83e9134e10ac97d846512c209bc55084df190643d43218e0d27a65ad487882f90b925852706c9611c1a3d348784e0d92c209bc5508011001e00341f489a713aa10ac64190f50c864bec26f8a3f219a25d4491802d24e9320e26f92fb08ca003c008800d007a3f5c35e8f4d0c821f54878881905f20df446592ef12ae45224b0c011001e00344b0826f130125860078011001a275426f83e9134e43ac51f90cd25f60d2c21584650b92144c4ae896117a6244498a90f103d24c021f4c00f0022003451f90cd25f600f401b8dfd0fd21b3c87a83e921e242ec8758c832d42130c325886311da4bbc6cf8df72781320e008843287d3003c008800d007a37f40028aa113aa17240078011001a275401e8dfd000a2a8426f92fb21ea1b3c3f48a3f219a119464186410c96303426181dd2d423c6c20d83e899074bec17c895e947f4bec232800f002200344328a3f000618a455090f51c1a30f487882f919064f0463c89d509be1724b0d8f431c531fa465a4c838a7228fc7068c3d21e24bec31490f51fae)) (q (ReplayFast.packedGroup 6 0x3a8a4bac03b2abe3f5c29f93d3001e0044006803d054643d450984650ed248b44d387ff13a22fac8658d890985248e2e887151059246e30b8bb4922709cc4d642a38022003c006802d139500de01f8498805b00ecaaf803721d64e9c866836508ca0a8c9e98801139e2e7463689d717c2003c008800d12ea248c016821b0766084c19f925b0f9a0c0467d8849107a1a9c0c58759172210fc438484999da1d5c25986a890871f3417d82fd10ea417c45187590d490a8e01d955f08ca4d14008800f001a000c5508a130ffe274415184e509be4f0464b89d485470044007800d0546269c32193d512d50cce39d8e068547119401d955f001e004400682a313aa1fe44e88beb0006397a151c2a310c2433401b90eb0076557c97d835308ca1fe44ed8887139e33044e88beb00062a84008800f001a25d4491802d268a39b441785cd0b9e325c42e93c1003230dc1f4872127ee1d1c8e98da4854700ecaaf84650ff2273c5ce89d717c2000c550803721d60044007800d12ea248c97d835304360ccc1518019130a13941f487390e8e37a41d694db067e1f3417f83011ed23b621f4c9cf173a086c1a989d717c21a943e6833906db330476442a38cae2094001801105450cce01b90eb25f6086c01d955f08ca1fe44eb8be10986192cb2294690d4e12d401b90eb0076557c1a984650ff2273c66089d117d6000c5508011001e00344ba8923005a4d14736882f0b9a173c38b8c97176a4f045c884e50bce499a151c7290ec628aa01bc00f0022003401e8fd705463d0c1f490f5142600ecaaf84650ffa0ccc01b92fa8667003c008800d1092275429f898527a500de4e78b9d006e0ccc9d390cd25da087c66089d119fa2fac29f93d30022003c0068a1300062a842328975005a4a5461b889f108500de7eb800f0022003401e82a31e860fa487a92fb21e2080c509884913aa14fc9e993a7219a00ecaaf846512ea248c9a287f913ae273c5f08b9d198200dc368801912262dfc977836d192e4f0201bc9db110e273c5ce92fb05463d0c87882031426003c008800d10922754199853f27a64e9c866846512ea00dc49193451fae097c12e8371058a4bbc1ee81a7192e4f04077891b043e0cfa1f4c6c707d1284e9d390cd0076557c008800f001a2e7a151d3a7219a00ecaaf8011001e00345cf803b2abe11946c193a7219a0ccc01d955f08ca1fe429f93d300aa0034007801113b6221c4eb8be1046e00f44ba89231fae1c8c6f787110e322ed426188ff219643d432183d705ae002415186a494130a5417948498a7e4f4c0018aa10b9200ecaaf84651d7d0cce29f93d300062a8401d955f08ca0044007800d0ff227445f588490a7e4f4c1998985a7824d1464b4333a74e433401d955f08ca1fe44e88beb0a7e4f4c0018aa109ca0eb4008800f001a4bec41283af07620ccc2618985259e35e48a5885d1d0a43d24c2c011001e0034878891321564fc2199d3a7219a00ecaaf853f27a64bec1a784650ff2273c66080031542003c008800d007a25d40168fd7219643d461b889f001a003c008803b2abe14fc9e98003154211943fc89d117d633f442190f112ea248c4188d832572173c2e6870913aa36943f9932f0e4a0ccc7a186d10cae478a421c975124620c4967882f0b9e173418b82871b4914fe9d390cd0022003c00695950a7d100627285e502ba151420084828a7f14fc66d803b2abe4e9c866800f002200344ba8923005a210c496c35b0509246e6608b9d17a203bc3e7830105fe480c2a44849a572275235dc1a9151114fe01d955f08ca1fe2224c28904b90fa632a86bc84a730dc2728d81088a3b042f38be482df1b2c35d403b82de4f4c01d90cd25f60ecc007800d00220fa400c803d04a643ac1a584490a7e4a7c87a87430c53086c41e8dc100e727d43e680728a7f112497d803b219a094c875816f27a60ecc31493c1001e003400883e900321b1495890f48893094c875816f27a600ec86692fb0766003c006801107d200648748f1100e9094e12990f102de00ec1f48011001e003401b83732da61b4c366958684a718a49e0816f27a600ec8668011001e00344ba8037124600b49a2825325f60be499e844901664bbc1be8a1284a705bc9e9803b219a003c006801107d2006487589cb07664a5c788883c82df00ec866862927820044007800d00062a840b785870b1a27549778843259e14fa0b7c85900760044007800d04a626140b790f1027a0dcc40d416f8022003c0068037268a0c3c42492ef06fa0e540b748498022003c00692cf00062a84866891b104a212248dc62927820044007800d0fd614fc4ea48498c524f040018aa109ca1194008800f001a205c36986cd25f6269c87a80ef0c8611142a4896912da2f8448e81831cae5b32129d2fb001e003400883e90032094c87a8629278200ec86682d300062a84272885908ca25d4491821b125a03bc07880f325de3344878891b25da0eb41d788251bd2214439c85e11302480c32781df109126065e086a8923718a49e080f3001e003400883e90032000c550846512ea248c016891912362f844828c37088a37443268be4925b094c87a821b007643341a5800f001a00441f480190c524f0416980031542139442c846512ea248c49689050a92151c2f085e712c2246471d89b917c224a45d884c31042) (ReplayFast.packedGroup 6 0x409e3ee87e10dfe13143824fd98eea3f6280cc7e109f213dc5d5500f8fd23bc2800c4fb09f201da7f3c84d109e3d240d0800c9cb3035c72c4fd78b160dd406c81369f97114c150903a81072d5c5a98ac916aa2c2c2228fe501de020a7e3c98b12b6235460f83130a313e863a192e08a030c2c280944a9ed3343c7b48f99879a0f2c0064f699a1e21445dc86138c2600327abcabf15963d5c5664f6196222d7c5b28f5785f248527a1cd6f1abd3ca62c393710a62435c068c0d100ed3c460028b2f1692235c44e4eff85f25bba69fc5d71a7d3b4e0028b6316a22d6c5b686430b9202a47404a339f2e350205cc4df0aea4adc28989d3018202e45194a3b9056195c8078729284a083c37e86ff001a4dc4b4184ff25aa05dc51d47019ed64d2438045998c9a4182136c85d0fba09b2224c70d1ff2166441943e7a77e01f41f341f583ea1124a9142c3801a08b413b877705853b26330822d20121ae275fc65f08a23ac62ad85fd1d4d2e163f98435170a01da753c55f254a156a751d23b168615bc5684e858c02335c0c886369cbf1fcc83385309cbb1fcca1f869081b71fcc06d8e598bba14c272bcad30e7a2b32706d5350f0d20d6006822f2b811ede15086308f6b51c456885751669051632e934902891ece95b85c9171d13f62e48b3884a30f0c00641af8d72149c3c3407b89fe13f403b40798e7a2daa03bc07700f601e400641458de21ada098cb6f02621ed458a8869164e1b2c32e91b517aa08a40a28709035e47cc4f38cdb1ad506be58a8869164e0d3c3658bd50f6a19748da8229028a1c247de87b30ec21adc0d793c51f4106be0d782291b06159431b91650ada2d120a2c7610cba1f0c317862309ae003412890d1104e05123dac7b505d21b2c3b0865d0f6e20a437f86fd04f638323dbc2e3001a3f2c36582518cba4252098cb150d961d8432e8b6f1cae0bb417482e3164e0d3c9b88131001a34e426b8b450f7e1c246bd897504a206d456941318ec21b2c32e81310d7109463fe811b0aca2cdc9ad863e8263395c17682e305d21b2c114824f04a22dbc58a8b27069e08444148e5916fa27444e78beb19fa2e7472e87091f7a1edc0d783a5026220d45a285c722ca18ea098cb151602339c54280b301ca03bc0988ad29cbb1d8432e8e5c9cb31d8432e8e591cbb383437e4e598aca3ef43db81af0c7a18fc8b2819f26b605dc09894789caf395c5b74e0d9c1a41d272bc6cb0ec21f043848b15274e49945934e0d8cba4d2486896312691346659b8aeb15a62c04626835d1a3131ce061857503d20d1417c8e4318e640526fec37b0b0a207a6d1c58d185d35e659b876d8b922d423b5c76d0ed600326b8c58f0c7114de5768ad5203e086c7aa452f8a5e1f5c29b4cc797d62e4443e8bb513621c8c7f4875b105a126e24d852297ab19748d142f1958a2b7459492cb16750a2614482f0974715c45d146f78fba4ce20aec15d1646331c3fd89d117d620a4344cfad164105766b88689198e057473643318c0200320aec15d1632171c70487d322a6367c3ee857b0a5a106c66383310dee2c74322871117aa1fea37bc15d16321f4c8a980b30af62c0c3ee87db0d8634e46bc92a50c02157c00685a9236a4f8c0698aef05f21bda6bcc6c302ba2c642bd87dd21ae1f4c8a980b30aba35e4072952f15824dac66c819115b2109c0fc90849b3f15ec42e8c970bfe18e40c893f49af31f6c69c87dd1dba157407d80fd0b524f8a0aecd7102ba2094593415d89ca35e449a8cc716062a4c52d8a1d0bca20a45908d9f13ea286c7b392e12dbe2a2439c8753114605744b590631d62194c9168875087603c42b6928a82bb0bfc180887508fe05726cfccc719b63a826bcccc71d4d35c64158b1a9acf00549f64d4da46218d2693c1cf045d331e5b98355198e03643ee87d3160653f43ef8d1d96fe07fc9d94cc790562c5c58d8bed8ae635c25e0c4df26992ec650d8c411d2d1a264148b2086632c9c3fd89cf18da2ec458f8b270ff6275c5f08b0310522c846ed83310d112ec641494a68d131fec4e8874d0c9629a458c914b24ba137c2bd8b1688232c5c70484df22fa37aa016d4130c26184401640dd8da63f8c1b983412dfa037457787d9130a2b0417b87e3061a0c2c344841116362e7c2038b170d1e1a5438481dd1bd6347472140dd9fc60dcc57786d30fb226145938b032dfa2b041a080dd1762427c58c80ef164e2b04186830b0d12104458d8b9f101215ac58b4bb18fca4d942af86011acd2e7e3f287d908624fb2344c30b061a104415a85d70c5503765818837061e0bdc3f287d90fc649dc3668c0506fa1af435b8ac104221ce45cf8a851b8238ec18689f5082220ec2f0855b16324b8475a82b50d1245b402e80dc973f03942af80ef16312a860188033150a295a544c83b055a20fa1bbc377198d29a62729608947f0034517c60325fd28ae26f85e51dfd284e300810093ab2c549708b06939723144a18e171f8e11b24d6c36f10ce207a4d3c5e5257e29a24c2c859102d25d62b887fc8a7f0c3c2c08587160e2c1413790b5151a2c22261c081079d11965958b33160a3e443a18808882301ec03c807700750a8e72d84110d7900f658791b7161500462ff9304801f3e64596400d854643d4008853f27a60034007803d12ea00647eb90cb0986284c01d955f08ca))) (q (q (ReplayFast.packedGroup 6 0xbce38c8b8c84eb342428a41b7a0021f5c602854f24ed06763699366815b13dc27d84f920021f943ee87d70b0202b465a886704ea1b240db845705e618040ce42f390ce1f5c65a858109de13dc27d85610776064495987b8836f13bc27b85fd09ae18f431a81b70bbd09d62c080ad10ce154c3eb881b09ee13ec80087e50fba0bcc13a84fb09ee40043f287dd271e06722a9c07f036618049ba42f389f613e408082f30ac2115c25d83ed87da18f2179c4f709f640043f287dd04eb17f40cec00d04ea0f049c640ad8b021f5c3f0819d0aa618040568df70f6e20741bf84ef09f240043eb9367178d02b605686cd1c1902b62c087d7015a07c64318e0e815b06742fe860105e606742fe8601001a02b42a984fb09f21f8434d8ecf2a621ddc0f842f3a6e6178427784f709f21f8436c82f309ee13ec800827727a24e2ca9a42f3a3be0774acb96df112a27d44f98e3b17d6565cb6192b902d23824b4b8b2e833b16049b984ef09f613e480087e50fba1f5c3f082f31b8a3b4c1bf881b10c61b640ce856100e2115c04084c9098608cc604921323fe076a0cec101227a0674824953524270a2c8efc5c122493b4e6e282f31c1b1b4c36a8bc7a6e613bc24b8bc71da537169b982f30b0213bc27c90010fae37dc40e837f26ce1cac5e3cf09178e42242d583b318261e1e80087e50fba1f84440883d04f61ce480c84c31edd0bce2c0937309f640043f287d70fc24e3c6e28df7103a0dfc1148c8505e61e1c7068ec885e740043eb85811b8a20741bf82290fc21f9402181f51bee13ec9c78de105e60974706d3b91a75371627d8581271e1a6c80087dd0d921b143668dc50d62155c0f8827b203107c62c084db26e613bc62684f71cfa32b493e81f1259e38349d291df2425383699883e49b8b4dcc36484fb271e40043f287dd0fc21584080913d00fa06747068dc50d814e3e03f938ea74b3134656927d23be2bec5778afd010a2bda8efd1df162e2b04965906aa3bf4d8c02d89e723be2d5a6a6c983097e3532861d3a51d1f064c9ba4bc79d1e2b4a2e5d0c30b962f1c45c537d89ee13e4800827b26fa38d29d9c721247d39f69d98ac11cfa2af29d9d3b306ba0d6456c53b395de0d8c56a53a5a6ea05cc0dd537390b216049b94e0f902e383c40d41cb8c22072a9cdc5ff27354e860618df284ef40043ee827720314e6e42c8850a72b1de43bd800ca71f114c0808560912b2b1c5a48b2b15ea2c2444a8ade8dbf2bf436f8af6a70b2b34aa58acaa6fb409c24753678cb6501a9acd6292c462bba9abc6d32daa010c989535586124f8c91d5345905253e299fc6c910c6160498a837f103d11e623e8478a63322ec0915209888a48246c0531795be17945754bf7957610ac5fb530f96a62be457192cb15954c165a384df16594c0656184df158d4bfe59e8eaf167d4bf62af81d9033e4dac29952fb8f9e1f2c2728adf158e2c245d68b48a5df2c1c2728b08a5af2d142728b50a5ab24645f088c5122a2624321821b1ba207a4a15845f18b54b3e5768ad7160a4b2c55f52c995ea137c57842f185e22bca3d3c65f0f4d4afe572945b15b943268648af6a54b137cb0a482390462cda788cf11159549a659e85e51691465e8cb8b4690b7209442d8e228dbf46dc57841f18dbe1b640f88c0b992a21642ff92690d6215820f8cac9163a2d5c6288b4716b64a940f88b2d18164a9e1d98b0a98172b241b184c785a6494c95c41f189de30546cd855f0bc2131c006829d03e21c2496041f1807e2c741b182d3154629ac58594f5076627d44fb89fb252e33a471d89b9110e092c95382130f2a0f740f88749034e302a952cb1d16ae32b44f7805aa4fb2b9c5708abb15b62b7c572842b0aea502a0b9d37502e64c3a67cc4f719f1499e572871115c14996327896b038e1a9a92ec42b158548ee93e86b6a46303346c6522d8436370290ac7391779484e1d98aeea3c709bc57a4263a48e010c433865506e6080c16e8263052a478a900c581130947ce2c08f7ea3c7080c90951d9802e196cb174933926616728e9c6d313313aee32a8ebaa3470c1c1848076a1d7180c875517d8caa0a6494f880d089e527a8b5c2110481458e1ba858d222945261d68de8a1eb219c6544ddfa002377a81fc6570e5240fa878c6cd2da943ae302800c861b0c3403b4e5b802e198472d50e98fd6161c616402980520f7a5cfcb5b173e1fa41878d5309e2224c8748341274e415a874c27b0cae1a3c813964b1c69415e384872924222db441789ed110e415c7d4c3ad02d654d25cfc829061e0d045ad87e91afe2b4c7d491051de20c3403b8587173d3ea658a86570fca13bc4498b4504f607e4077869103b61c241088fa91509354e4148657220a3bc482c830d086201da293cbcb20b1032e09181250132032a120c5270d7a396ca4f82408ecb1d943b3800c85d72bac29c8503218a1f6c40c8ca92c4a0d045808b151aa62b4c01f80c301de55fc0908c9f116e084417550d1a2fa20b2866c7452b8a1e4a85dc6430c92088a48dc92913ce4874190891aa1572b3c5888b4101de15ac5d850a9907a0cbc4f985c917d62d345cc8b46898701fc261509595ea2bbc5808aed15e62bc42f285c919252f165e28b1b1e322c22211c87108462ed2821c7670eca410c006506186fa010c12e5043832606843d1d0670f45) (ReplayFast.packedGroup 6 0x114494f4557ac6e30320e8c55706ea0742827c1dd1d71155e3eb900109ee13ec3ee87e10b0a206c82780fd0aae443c360900703a2216491a81d483a31a6c0e8510fa22a2c4434d8739275e4f3c0e8923516ae2d945b6937925e620f2827c7d709de2ccc2c2911516ae10ac87880451036207409c86270ac2114c35881b116ae13bc59984f7169a09dc5b28cad2ada37aa80cc2b51699402eb4c8b109da7463c8f74ecf84de161c9638dc29d131fac2be94c1014615f46b94cef9f0633bc6c342a1a1fe0a82243c4872915370e13785870e62569c0ad87eb21f2000c0a78cad016631dc40e8f090682490417c90889acf3f945b14cef8bc210ec81d47db96d22d6caf48d88829f09bc2c3814e8c1f4d6455f8aed06b22c0a27fcaef07662c0222acffb105d0a86415941a829f053c13787eb24521afc27890f92b4e175c87f951b19dd053e366826f0542053c040822b0c1e3212150d2290d7e17d42eb910e829f09bc3f586cd24ee0de491486bf09e2000c15087db0fc6197c0a783cf086a14cc87f8d40829f343433087e30fb6053c27f81a127e10a8627886b90d6e08a4150807f08aa527c6b342a180060034a1982a1089e594403b46bf8fd6162c93c46098d9a02041158c850d7e1f5432f90f108a9093e35c824f0f8d13fe27f801500fe1822177c82f05de3a226b2c30726a934a65b68b5b015250ba687c2b104b9343632f866100ed2e061b98b809a0311447ee44cd90a234342668c3b879a0032342caef05f2340215ec2bd0465153e3f287e10a9d067605687d7077606722a7c1db0d0a409a0cec1d1015a161427784f92002136c3eb854f1a1e30eca608ffd033a2bf45918a3914ee2abc42c8b5729ee2db261dc1d11a1e153c056858509de13dc27c87dd09b61f5c61d8afd169a2c8c51c8a77155e2ccc57382f9068617246e2821b16da17fc42c8c1b19e221341d68d65072e2d9261dc69b015a161426d87d71bee218c367881b04da30ec5758a11149e2b545438ad929ee2b8261dc4ef09b630ec58b8aef163a0be4215864303d2232c4c38c5a987713dc34d826d09f2400461d8b0115ee024c39c8f45202e3024261848e98771a6c136834109b60be46948dc30eca1ea40d88c3a9b87136c1a0869b04da0be469484f91b86115c13b8e0d81fa18042b04dc389b60d0434d826d05f234a480084c3202d34a610d869b288a25ac48a925b23d509b627c87dd04da17fc0088457001a03f42b04d0f8a9e02b43eb8b0315da2c44a608ad7269613bc58284f7161217243eb8df70d9e2c2c21581e9260634a22a7c1d10d3602b43c6854f1a1e2b5c58182d315da0d5c27b8b0909de2c143ee85c90bf20eb49cd878d162a48fc384937d29c5343e2c284ef09f240043eb8ffd033a21648444d0195b2495c59045558e86370a2a7c1d10f1a1a6c056858509de13e480087dd09b61f5c2a78d0f10360d042aa85ff10a221346b292e7130613246804d658bfe4c2c12d93751a0304ac2b04555a00213bc3c6869b09ee13ec26d862905f234043a18d0515b2086c92b8dc116420eb4a9a855502d6359480586388c531a6c5778ad51602431c3144d0f8fae136c80084f909de02b42c2854f0f1a1a6c42c8d0f15de2b5458090c72d9e18a61d986289a1f13dc42c87d709b6400427c84ef015a16142a7878d0d361f8417c8d010e86341456c821b068a495c6e08b21075a54d40b58d3b2d7e44942d54d0585f24d2c1d98dc12946086c19785c915bd34063c6900115d62c9cacb8345171a2d6c82b937c8a9f1e3434d81bd1ffa067442c8f09092e153c3b1c71b1a0a2d6a2a7c2f90f1a1a6c2d5874306860ecc41e8dc113ea27cc4fb8033121623545f589b92a7e190c326915b2ce107460568585021613bc27b84f920021f5c29c81d129823ff40ce90f106fa2d4c57c8b49165e2d7c5188aa714de306c4338b63161a2c7c46b96c317320ecc99e82f906860cbc2f485eb13ce02f482741d1815a153c2c284ef09ee1f743eb81d115da2bbc57a8af915aa0d2c6d18afd05a6343c57885c915de2bb4580883104fb0ecc92941d1815a042c27784f70fae14e40e88ad7149e2b6456d8a8715be2b8c17c934b0b92368c7068ae715d64ae478383b313ce278405e832f1c7631b43a4827c83a302b427784f709f240043f287dd0fae1f843b18ecf1a022c145818b09161a17241ab8b8d0bf22c2c1d686c5181a34ec0e8816b0735340605687631d9e13bc27b8ed31a022cbc58f8a31154e29bc46b8dc49a0313bc1a282f909ee13e43eb87e11a022c5c58d85c905e62c748358c0d03ba3a2495c42f388560bca680c0ad021613bc1d982d3068a0be429c8b8d252e0f5c6808a4919aa20f449481dd00661ce4674890b1c763b348aa8319234e22cc05e8b2c9da70d1427784f709f21f5c3f08ed31c1a2cdc5a88b270b922e344188b5b13ce1b14606890b2c6d3b4e27784f70fba2cbc58f88d716c617e42ff8859075a21423b1c4ef09ee1f743eb8df710c6368c3678b2f163e2d4c5188aa714de2c3446b842b03d237144258b63288a1d8c2ff884c9d9f13bc27b8b4d164628e453b8aaf16662d7c5888e0d0b9237145b64e0d8fae368c2c287dd1a1f26142ff88591836302c687812b26e9371617c8c0586ae16da5e3c4c320312e361ab8ab197322ac44f3454f815a1f5c1ddc86720e5)) (q (ReplayFast.packedGroup 6 0xc267498b6c856b09ec3f287e10a9e076c0fb86d883ab020403f84fb20021f741cc81d484e31794b358a1a83ff2c8c5b6806b00320e645a68b330b92137c5af8aaf14ee28e441889e71c76599c58840198b162c440ff8afd274e2c8c00c8b4d00062db43f58aaf14ee28e423a916c803307fc57e8b11274e2c8c0358b5f0b161fac5578a77147200644c28b6d07c62d0427285e51e7627d471d966680331fac15a8b6d00320df460d4019856a2db4184806b0db21a0c33e8859061210c41ca8ae70b222c440ff8afd05f2162c0358b5f0032147c9ad827116ca28bc6968ab9168217fc2ad4ab9888a139442f4a2f8fd6180c41294eb10a109c64108a2f2c9654a4875800d03624dd200cc39515ce1fac2c5881b0b220c2458881ff15fa0be40358b5f081604ac09781b5180e14c49b88b4109b613d4222801910be2d9413890270fba592ca8a485f8c96452cb3b440b8c7218fc30184d8856b4e9c0ff858b00d62c8c58883b3106e2bf41a182f916be0f8c5a084e50bca286c15a89f315ce1b4c8128b5687c72c441d98afd06860be45578a77147213bc64c8beb22490c26184804500d62d7c1f181ff15fa2c442c587eb10be102c05993930a66479c73d8b410fc2136c27985c706f6111400c8b2315722784483883317b63c6a55ccb2316222d7c573821b05f230945ce88cb0d524bb43258739075a405c5b2440b861207fc57e8b11008a0f8c2c587eb1572479c73d85c706f6102a55ccd0d03fe2bf4588830915ce0d140358b5f04360be42c587eb1bc62ae440d8b2302520c64486890717c22e749768825075a213c39c86a90876511c63d8b409bc7343453b8b1103fe2bf451c8aaf16da4cf48178b229a1b0c240ff8afd008a0f8c588858b0fd62abc53b8a391a1a20446f18b6d1cf602cc99e9187164539ee9c9923c9bc73434408917c9a1b162c3f5898506122b9c0ff8afd1622162c3f58aaf14ee28e45b68d0d0b8e3714591837b103934360ff8afd1622162c3f58aaf14ee28e48f380b3103a4cf41bd8b2290bf07fc57e8b1100d62d7c573821b0b162d5c36c885f274e2c8c96a92ed10b24de242fc7eb102d0c263f5858b061214b429980b30b8e217a5c2c0031699217e0ff8afd16224e9c205cdf316450c261be8b1103fe2bf40358b5f0b161fac5578a771472136c40d8fe316ae190c9d38859164649d45b641ff8b161fac06c8109061207fc29987e509e62e0400c41ff82120c241ba858b00d6106c0ff87e50fbe0c1c9918077235e2d946f18fe316ad07fe06c858b0fd62dfc5c081ff00ee102c72c93708613162c3f58013002a0c2427a923104062e12084c0d906ea162c3f5804510be39ec7eb81911a1a04241849441065534362778d0d1c9947ae7eb83750b1639ec0c883e327fa04228bec7eb18354576538843499070be432183451905406610d88eb122a26544f98243234e045c4248c549c7b137c6ffc8d50a21299610d834522b911d6059933c860711d418143fb87f64bb2422c34b05f247aa15acb6d16be2c44ad78f3b026b38f45e7406b80d604d45a082b50ace2cca15ad21300d6159435f8045056a2bf41ba916301b239ec3198844856b1afc8be82b516da494c59142b590ce484a035c06b12b60ad459989e722fa4ae480c42b5a426163443382b524ae2bf215ac6bf00d6255c660917d16da04d45a08375079203640228b4d056a04da035c13500d604f457e83750b1a458c93b804514ca01ac57e916316ae45f409a8b41166610ac91f8dfe856b039474b406ba426219c15a406980d201ac3ad42b5a2fa2db409a8b4124ae2ccc15a8b4d2b5e39e215ad17d0569495e59186bf22fa2db4929c30f026a2d049298b4d0bca2c44a678cfaa4a7162c3f5917d16da2abc53b8a3922da02cc99e8b10a47f172480c5213a2fa04d45889213208a2d5c929834106fa0dd451c8a77155e2db4588937916462bf417c923ea4a7163409a8b11242641145ab917d26f22c8c5b68aaf14ee28e4668881f15fa1b3417c8343247f47ac5735213826a2d041bd902f0aae2ccca338b570ace1634919962515fa1b345738045068a12040598c74a3ff31a484050b185f207a485851ef9222473a8bec003169a216409a8b4109ca1634b278cd110ee2d946568afd16ae1914417900b13cd411643b96590fd21b1432a858b11da3f368be904504813da63f5858b1035155e3f48fcc84132ccc4d48b4c826b04d442c8135104a3da20e8c0fb041104d60e885850aae33449148045026a34361ba8585264618cc73d41358aae3ab43628b570b0a07443578b33085634348f785c9026a2d328f7cb57180220a45b28cad0c8a55ec4c64d0da46a155e57e85571a1a461c5888ae7068a01141bd82f916660ad45a685c9090202cc7834d0d8d9a58922abcb1115fa0be45b681d10b0a2abc53b8a3916464de41a18557222a2d5c1428c9912162fac892882f1666485cb2e46af9a1a1abcb74455796222bf4591834326f20be45b68aaf14ee28e41be8ae70aae19548f7455786fa07442c28557147229dc5578b6d15fa2c4417c8b2326f20d0c1be8ae70b0a21dc8f7cb5723d707a48efcfc50509155e408880715ce2c4457e8b2306864de417c8b6d19322fac67e855726862d5a2abcb6d16222bf45578a771472443c2ab912590624cf42e390e28aaf155c57e510f802e) (q (ReplayFast.packedGroup 6 0x34e27980e080ef034c03b4147828e01da0a6c14d00ed033e0678076819b033403b415382a601da057c0af00ed02ae055807681c313d403b40a5814a01da04bc09700ed005600a80e082ab00540aa401380260552080c01302013bbe56f85c915b53b7e7048b1a9d2748448134e8d8aee030c69249c3869a270a695c1fd20012e3e21883988b67435c1cc43e180be1ca43848657262a306c28e80dd11ae1b4c3f483e10032589484a8d2b03ba1a5420d85b316a2431459b85c9171d16ce2d987431d1a20bc4f08c6d107a0ecc4ea8eb49a5734142d987431a563a3658d8b191c12179473b4d2b905e279c4f0890b18da3c6c4ea8b089a0b2d4458a8b37164e17246954a13a16a2c1a3c3c0c30f650f861f08465966e2cbc5948ac30ade11921f0d5ab07c21e1c59c8ac50f66030c5794787a74e3a321f0c9c916c62d445a285c916022c5456983e1088a255c6608f6281bb306c3f486d30a3a48443948709240232d48f9872b01ba40047d48f890f0d037660d86d30b0214743f492010e5232d48f9872b00be5b5498a87090cae284c34a81dd1a0a403c17b82ef01b934166f18d04942716042198015080e4d94509855e8a3b14743f492110bba161c971451d98361b4c3f4865709ea13cc03b81f90d2a14744c28c1b0da61fa432b84f509e601dc0fc86950a3a3f8c1bc8d7f09de4c5402f87290e1219a47498b9f16013a4e7468af3160e2d0458c83b309f53a3674685e5178a2bd2746cf891e7539f62b782609cf700645674dffa74e2c6a159cadf05662d2268ac0c30aea4ada682caf5218e3c545784c7b8b92227260dd3a71127017c46b93150e5a48443948709098e16dc6f18c1b15d62c9c1ab9057112628fa60dc8d70e121ca402f9315098e16dcad795ad1d6a1d0c67b8ad91606086c9d48b1925c2111474645b7a1a616dc84f8b1f15de2b6458182f9068a48b22dbd0d30b6e28e453b8aaf16be006457e8ae7162239f410d83fa8b6f434c2db8ad724922c322dbd6cf09f618a457c44fb905e3c644f080e5291631b42f0883d182a13ea263cc0918f6306c68a85b716122bb456b8b052696131a2dbcd152d9e3414863874305f229bc5538a3115c6153c2db4d059a2a5b3c1c4854f1a0a18a268ad09f163638241c44c7b9a2a31ecad68eb50e8633dc58b8ad9160638246f5821b17e6279c22d949a9a2b378c63d8d152b59378e27f8aec9a2b1d0c75a8cf7162e296c50e8ad916062f6c7048deb07720be410d83451cee4d345f989e70c9e19348d8895b1c7621c428c8d0d81322a1267bc7430766016c56b4c7b94fe290455b8b6316022d445758b15164e208c59b85c905f237cc1d8805b075e4d3405e874520f1306e5a88aeb162a2c9c59b85c92d9e17e2604ca3914ee2abc5b6801915fa2b3c588937916465b6c59949c38186270a5edcb1b09be2c5a5c7cb8f282d00b6016919300752e160d283de9503050ca9a4a799b02384251fc7e90bba3ca2517cf0f15822b641a88b029243195c0fe96af202e520411948d79042216440983cd079628fa42fc1fd03b5204e42c882110a2213c3bd90ea8fbb29e47f580768deb179458383b3163116f631b88130c7516ce5868b1f165e235c9348c9287c70f8c5b6454f91ae2cba27dc74324d10f8e59990ab1699041e25386a881c707e4a9340b189ba15a467b811a80bf02c402f826e8163038c2f093152422052c001872d0cae17d4a6c85fb0bee003413c84fb0b66123437881ff1ede05d468583e316de2c045a294a1162a16f403b80b101ca041c4e6854f166d16f6a83947e87c7038c2fd85f72422052c39694d9001a13ec2f083e28a9f16248bf44fb904e11d4a4785c288eb54d49e88c0887c7209c384848d0dea07fc1cd83ad2915017e908814b104e1cb43f784f100be170c246839983fe3bc2071d211029605e42de848b104e000c394872d1a2a038c9d3886b09b22482186c4dd0ad23332104c56909ba3b7c08d41ff86160c3207dd3dd281903d65c28b6c8033163410480f500d600641cc8b4d16662d7c07d8965132a07fc5a093251c3a17845b6898510b21f4c3f4884d16ae1ce4a2b41ff81ea07fa19ac64308560ad67e38510841303d400c8b330ace2d040ffd6251d5a2bf40ff92d9130903ee03580190732082207ac06b00320e645a68b3316be042c5578a77056a2d0407d89a90f9a159c22284df12ca26549928c370a92060c35385e701420cd415580f481f7006459982b51682159c0358b5f088a03ec1cc8b4d0b92137c5578a771472586c5ab87e90da62b9c146926d10b2306c57e8b23068242cc06283e3122a26545888b2315ce2d7c10d92ed0d520eb480943e38ace172426f961b0aa233f44b5859913a6487c327831c856b03ec15a8b1086132a3495b42b580322ccc0358399169a137c5af92d9051a21642ff8afd033a3ff42ad82f9192a2b9c21d92d310be20845b240fb81f601ac00c8399169a2ccc5af830916820e7415a430996da11142b38d371fd90ad65888afd05f20064599806b07322d3426f8b5f10ce41cc3f48b570c8637fa07dcb6d00d600641cc8b4d16661724b61806b00322ccc1cc8b4d0b9256bc1848b5f16da09c45a081ff15fa04f42f081d50aba03ec5408277860a3bba0eac7e10fca13e480081d508ae158407e800d04ee40240fb81fd0db1075680081d50569) (ReplayFast.packedGroup 6 0x19c4b0a4a438aea1c44392842b2c3629cc5558da50ce3144c17f830112ba21bc4a18a42872f37549aa8cad0b0a0e5c981886319a10e5e524823d072e37549aa8585201a4e9cad09445195a41dc20d842b0ce24c9478d87eb09de3a24299890d24ce02cc4628c2908be299283bd3a72b4208f41cb900d288a32b442581e90826499a68dc0c30b9215d468d4fe782b6569a6eacdd51efa3b9611e80050fd61c249a195a70b0e056c40b4dd5a01a292422293a72b4208f4a228cad09ca218c6ea92671ba22dc44ca92f312d60be44a293029bab13948068a49088a08f4a228cad08264bcc7b1896512ce27d46ea8ffb2d6a535c9814dd5a74e544c50d4a2b8afa3bca4bbc8651c0243ac9374613a5e6000c51589772649184630886129737178452480030bfe3df47729354949308f45cd4a2b8ae61fe451589d090e713942b68b8a897b0be44398dba847b12f4656823d22921e0225ecf7d1492403465684bd0ed23fec39c823d0f020ecc41e89f317d64c5498192972572304c93393250d7e4bca25ec23d0f0232b4431823d0f0232b436487090f820b146489315264a09bc9818f7d0b9212f4979857520f529269d395a0897b08f43c08cad262a4c0c80684bd1ff61b246d196250faa5684a8986b90422292225eccad047a1e04364870910ae1efc42b8825099a12f47f3423d995a08f47fd8b7d8ed2238642e88251e9243ac426423da74e5684806834f2a2608f402a88e0847b08f44fa8cdb11c34e9cad083f99ad6403211ed3a72a264de466a823d00c2018c9b3423da74e544cad0900d069e0fe45be823d13b6221c6f743f9a74e544cad0900d19f633541a7937907f24d9c7b285eb077e062c9aa8f7d1b9a4c0c2b98579264a4bcc2eb940487f34e9ca89883d2b42403467d85e1053a1d541fc4471a31a3df21fcc7f7267215b4a1d907726aa2214950423da74e56848069513107a0d3c5be89db110e4cb480693a72b422df44ed8887139e2e744eb894319f6544c66a834f0d3634c49bc8cad0f1a4d9c1df818b234e0f74774830105fe00cc6d28bb511c221bc4a982231baa08f423783f908e14ce62b2856d0ae615e49aa932525e618044429338a717173c736537d82c2355a9bcc7230e2a2d52985c5c919c14526648826e866317f41984f69836204e25cdcb9b16a539564ad88d505fe02e21cbc7f7195a104c9338b53201a086c3c0858d16a62d5472a8cfd072e0d041bd837d06ea4c0c653831928ee452c0598ffb09b6000c7be930509ca1fac59d853322de17fc76e43979caa1e042c68b5316aa32b47b48005260a452c1cb8d73194d39563c08e550f0232b420983969cab265448a8b53288a32b41bd837d16160dd458e949326061ce4aa892ed10ae4522515c9a91ef90e5e3c08f69000a4c145a9944524ce4c2c5aa8cad201a086c5158ffb10ae1634668881b194e1f4c8a58397132a0eb472a949294572d4c80687811ed200149828f7d288a499c9928cad28aa4de44328a2b1c822cec4ca8e4d194e25aa9bcd4550f023da499280051efa1724a89832e9ed332b44318f6889230bfc24847b78ae6356a0e8cb870abe156c07e81d10f6d2e1e3f08b87200100e6228845300714d9e9ac8b550e4a5bd29acc7170e225bca712c5ef1c494d5659f871116754c2e985926726060d14806532596621c44596530b874e499c992930b16394d0e4318caca64b499c3888b2126170d5c98a9303adce2bda979cacd0e222b22973c56916f94a862bd84530ab502566d2809503d619ea676cced0eae4a8222ec9cf18da275c5f0884713b6221c22e89d0893b10ac2b987cb1b4e36540f481eb03c641b44458da50946127428d847101860102971c3bf03594b563fc8cb706414b1e1a482f9234d4ace3ab8c5c9f6f0be41a48fb71cd949f61d9892ca4f3162429741598bd605621bbc1b910d20dda8f3c725112d32463f58587185d1a363f5858719210ca62c38329040a1a349ad91e6a4db1fac3488e5d040a07f451f48bd807e19543628ca11c2e077410886911dda1c2439c83888e3b0ec40d383dc832b106c38e803f01b614c40ca80b3099e22f4090504b92362e424e5c363007e195446289cb209632828d9c9e913ee47248d952578a2e3f540904ccb8bda332a929cbcf0f9a3902924c43b0d5148fe3f486cf18593dfe2be8f7ea47b196403b523190b217fc64b92d3207548b62b7844509ca24fc4b28549186e03b424c4dc983ba3722909c859268d483e3f5858b10391a7e3e6869f067948260f18167238d36162e980c11b09480608d89d117d61744ab0820888bb11745dbcfe9108e2eda8d9d193176e3d961db8f64a3271d2c8bfc3b5107945f61ad941482cf1f2c3e78166a2cf43ac42850d7a5b24802866c8e70445108e85f86750ce6078c21150b58b1242ce29890ab81c2033a847c4d9097617f476e446188b61184289507981a61f9a82bc64324112f960798be484a715b412943fb86860fea177c30f05dd40ae41b96c28b9703042e54bf1869a2fc26e6c2f91b99409e3e6920e94f314e453c50138c8643327fec00320553fb632196729e53034c79445f986ae17e212bc56d04ad3f5e00b908e947f034c51f4fa9802e4d9a78ac35922cd3c3e32591b29d7f4004a8c485f80f65322183c30710bd2e061838b809c5b13e475f44f58ee638b2070c4f321ad))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc1e683cb001a216441290eb109a1dbc39c84bf078a235c1fc83ad0b1a161c2c094a901f22d045af8b33159e2c445b88da128ae2b9ca4691d316ad03e61fc8581015e0f141e683cb001a216441290eb109a1dbc46b94a90e7220dc2c38fab0b1a000c1ed8187158a2cfc583823f0e1a03e44e1948c87b732e4598418787f2160405783c5079a0f2c0068859104a43ac426876f11ae52a400185870b1a20dc7d583ad0e72020c2528565047e061c5ae8acd0b5e2c3c4b6834d030624743e693ee830f1c347f28dab14de2d245658b0d13ce27a44f685e7069a256c4dc8887244e330a0aac5c907b5020e2b2808281f32cf407c818681075224041899513362fac49a88a1120a29e47088b39167e2d0422485c90b3d020ea4494a9010608fc0aa8831291a279c4ad89670a2a29e4b1f423f8a9e172459c8a051695020e5a08b5f159e570c588945701062dc457e91d315cd0556789883113ce259c53c8ec701f3474c11f40af906e16042c38fab0b1a159442c8003102603e441283f91bd211c442887392502178487582bb14f252244b28beb114a1fb4182839b02d6055400980af0fce190486d8702914b209442885e1106e3eac53c89650aa22414a448003114a151c7b08f5713f217247bb8efb169522960018b5f15f22d745978acb0a9e27e44ad929290a7584455e835115d91e1e20390588c27411c12045af959a496458740b98b9202e22a3cafb0c964baa266d24723b248ea242c859090912f656380c3165503e62c080f9168211c642c88251c02459a07cc5810b0e204c59483f9167a2cfc2c68ac50aca216439d84bd15e611c487580f8897b2cfc38680030f0e2ce2242cbb922cd11c62c084711c022d020c3c565030e3d0a238c3f90b022cf42c08813167e161c5948003167220dc7d5856510b21c342e48d6f1abe474c56e839d00b62c620ddc8591036261436c934702e64dd41bc81ba87f3216441284cd0b5e43aa1b3ce0705033a1c970423d847a00445858b0f06ce25dc58a8abf0b0e3f6c56b803f19222c3443283d10f1a1fac3a683f9160e28ac40d8aed01460d040f494b10836261c4c88f3717f223cc10c86e904960a0415282d911ee23fa1fccc91161a1d342b7945b26a6266c20d89052b4e38745844367847a0d9c1fc862c88bb30ec428444393122fac339882d0836319a1fcc6d521d10d9e585801106ce1b541cbc8630b0e207a1b3cb0315ae2ab48df426d86fa0dd4136423d90c62c2c11e8b030b160044b32810904db2b5c5568aec847b219481740a189ca179c076854680cf12bca688cea80234e9cad081870f020fe40c38781047a15cc992857925e600447fd93a72b4234c44e78cdb014231b40308067076e24b441f93030bd611c211ec0111ff6061c3c093a72b4229243fc89cf13b631b444380a1076e0efc7f793e507b1028652493a72b4200447fd89cf18da38c411e944513ae2f84959957113a22fac050853926f24d9c02388310b9e22a4b6f40a180223fec1cb823d030e1e049d395a114925114698937926aa3a742b684452d2627444eb89cf1a7a313c4a18be118da33043899265111e51746c38f651d823ec45c880a1129621c4242841f114900461cb823d030e1e049d395a1149251149bc8cad00063df442e801126aa3a742b6844513ae273c69e894317c2330438981831886223c7608d8117361ce476c80a10bce214c9b38dfb075a06a41b38ce4802332b442e823d030e1e049d395a1149251149bc85ff04da0d9c77589d717c220949c3884d0022072c1d68739001a015435186a502f6110c9b3821f201909b62ff8cad10ba08f40c3878125e6184c2c1826d27ce15721cbc45d072e12f47fd80031efa137c2bd9324911f1a9c15586a28c2b0edca9d445d847a061c3c093a72b422924a228d31195a1e349aa8e9d0ada111427284e709d227444eb89cf1efa2fac4a18be118da000c389957103061a9c7fd82ab2aa24acc7b2872520be228c24c888f106201041b3845c872f136c0c38781195a14e41cb85c7097a3fec0018f7d09be4c9464b85ff1b3e21742ad91f50fa64b4a25ed3a72b42061c3c0823d201a35ac4ed8887139e2e7463689d717c20d3c3e78a49288a4de4a8992b31b62469c35080551bde5bd21cbd00d030e1e049d38e952b41061e9d395a1195a37549aa8ee51efa40341cb92f3069a061c98180ad05f212f426f93250fd615f44b98e0f0c2a215c7fd44bda01a4c0c17c92f3047a511425e88d5264a279c4b98830830f37549aa8581195a35cc0c34615a01a4e9ca8990ee830f37549aa8397030e25cc8068a49274e5684979834d195a18540d4802d1ff6544c521d159106125ce277823d0b8e3d049838d69180e32cc9b24615a01a2924933821b274e56841cb92f3069a3b947be8dd526aa4de4656861516aa1c940168ffb0126544c3ac87572dea17ac07595cb19f5185611e8dd526aa4e9c5248cad0e2251dc7fd802d90ae380441281cb0059061e1cb92f324ce00fc80693a72b420d345248ee51efa08f4a228d3126f24c9426f85c90aea172c5218b5514d62a8c38b888d1b4a19c420e81870c2a26520c3cee51efa4c942e48a49201a34c426f839725e64de4933803f274e56841a685750b96290c551823d288a29ac5aa87171caa25cc6e88e412842110c37293670b3a061c2d046718aea) (ReplayFast.packedGroup 6 0x403c9a582f90c5610c41e640af81061b14356828d0cd21604188909f20d62b64581821b068a0be40574311a6960c4456b8b0d29c22c3c32b8399201e18ac21882f7079b171c827869686230ecc27d8f250306171c2d9428d95de2be457696cf0c51061e04186c50cd2067400284c703060e6480783f705ee061c1468b00830f020c0028187164e2bac5a88b372696172441891291725061e38f8186851b2bbc57c8ad515da5b3c10d8554830f00140c38b0315ae2a3c50c8a5716122c149a585c91e0e3ae406280bd21b1061e0418005030e427c8358ad904360d14057c33d015e24642f08be124924d920c3c3b31e3e3bbc6f3854e8307565c64594e30e1a2b945ae8de7164104be69a855c81231b142c096fd008a0674041881b20e60244628855d0abe508c2fe8d2d08ae005c26c8183025e4e4c0c382558d2e0a5c5e141878e12131a0c1c6c5026618fc0bb93d711261702048c5811036067409580910bc24dd431e84bb26c902462c0881b068241cc36296fd0106024457c862915d90246041907300321604b7e86c501ca206c0948341033a042c04882f9015e2c9c5b18a7f156e2bac5c990d305a6245448c8e3b07620ebc67e8be11252339c6a483df113e057c77a40af9e7627d471d833d06760eccb4295ac81231b143348b0315ae2c345478a1914ae2c543a194e11e762c3c81589f513e6403c1cc85c7121638ec71b8beb05ee0fdc7a08e9b227659c2041c859010602bc3f4923f1036037c4a28183033a32540958090830709540c380af0fd2216406f89450106206c1bd89850da619a4001818320d62c6c56c8b0306222bba0c1c859047e1ce40578255010648fc06f80190fd2261436988770306150c5714183815e09540c38083247e037c00c8859128a1fa44c286d303060a3456a4183815e09540c387e901be020c91f8019130a1b4c001818315be2b5c22284e52b69060e12a8083015e48fc0c180de86230be455c4255830e02bc3f4885901be020c43b88d7247e00644a2881b06f60d044c286d3000629cc5558a3516962b945ae8b21161e2bec22282f9043608fc39c805b0d521c7c3908995133a29a45f5891d204e20c42e78896830f235c59f80af0fd2216406f8083130a1b4c56e8877167a206c1bd8b19247e060ea708018812317fc2ad809126e9048e45085971ff1037e9d388d726e6216404180af0fd2206c1a089850da621dc91f800302462cf45a48b5d16be2b2c58f8ae309ca0b4c01f856f161a03bc11f873901be558a091c0af0106216443b923f0006048c58d8b1929522b0422284e5133624147b18b02824702bc04187e9130a1b4c91f800302462b9c56e8adf15ca2aec7f2844509ca266c4828f6315ad048e0578083247e048c59f94e11681048e0918255015e020c3f489850da6216443b923f000608fc97d873903060a344cd8905030d0a366378fe484ab2b345b88b0e82471f2c42c8083015e1fa440d8341130a1b4c43b923f047e1ce412a8b3d16ba2d7c5658b0d163e2b8c01f856f0e1a03bc70380df936e26f445d80df024606944c142558c962c3c5728b3f164206ee5b88acc83271d1cb2340af87f202bc42c80830fda206c1b98985079a1b643b8876f0f5243ac006863d032611c2057c825079a020c42c80af0ed21dfc3be848521d6102c00640af879a09543f5813d015e43ac3bd8771288a00448fc883703763eac4c588d505f2402c01e8b04815f20dc0dd82550fd63eac09e83cd0e7202bc041885910a20b04146840b001a1de44c184bf288a00440d286350b8e5804188926f22650c461d68b9913ce27b49a6898b110e0be41ec8311183a2c32205c07f1d1d0a361e682c10ede30ea12ac3cd010621644c2825510a20b04146876f0f524a64006428d90b2020c40d8985079a484c36c8379218601fc6a6425590b2020c40d898503760f342f0860521d61dec3b882bf0576484c36c83790e06102c12a8af915e62af42b7854684ab484ca2281bb079a1ce40578255291210ac656881284ab2164041881b130a1b6412a944503760f3439c80af195a204c20d852d0fc21f9414648138ce647344c38c251025102e00184db139214c47e9840a8e070f348758771242606ec42c808310361deca2285e106821ce405785c7195a1c0c41989e71316242c71b8673291a106c40988d5223e0c62409c2f91ac2515c5834703a88a522499d96008b5f2c242e48b0488930b04a7241bb90b2020c1e690d7089217fc0dd877f0efa302c770800c8377216404183cd21ae112496c881b0bfe1b641b9819d192a4d9426492d30376208494044498bfe1dc43b787a9001a18f40c9819119ae33c21e6c859047d0a360ed80d2847f20946f4884d079643aa07cc341068a04f440d40af815e11c4470876f2c0902be0578003168e329c41283f911ae51149b189e711aa4c142729231167502be04188590fda48cc40d8b1d16160dcc57080af16ae0fe446b8b5316aa004497c40af90b2020c3f6881b06e62b84585828d159248cc58e8c2f16a62dc40168b3a810702bc1e683cb001a216441290eb109a1dbc39c88d7078a0fe441b85810b0e3eac2c685650006020c07c899513362fac4828187047e2ce45948f2f167d08fe5f58187047e22842d7870d1ff2061c38684450a923ddc1edc595106508fe5ae854f1b55061eaa48b4081f3)) (q (ReplayFast.packedGroup 6 0xdfc06f8ad505862bcc55e84c7267e2bf2263caf3027a1e34263857d222a0f32263c59115e62bc496485750b02445457b84bf8b923c4a161cabd097e2bc40418abd15da2bbc2b780ef027a2c046f18bb10b0e324457a911515fa29741618af6897f2bb42b780ef0a06020c5808de31762478a06fc4bf15f22af45778ad515da2dc4579858101be48fc58090c7010912fe56a8aed15f20dfc55e8aef16e22bcc2c0813d103a206c43186d8897720dc6f1883d13ea336c205caef1ad62bb2042c8371bc62b5457684bb15f6102c21d808515f2086c61f8cea810b12ec57d813d06fe2af441b8de315de2b5499f8afd010a2bdc41e86c5222a27dc2b289ca89770dfc41b8de309764cfc57e883d13ee26e42c0911515ee1c64b0b44bb95da2bbcb6788371bc62b5457c8aed0436024c6e08af705ee02b4807440b906e378c56a8aed15f6102cb758af8851b20dc146440b95f604f41bf88371bc62bbc56a933f15fa021457b86c50caa4a7c8878f7f1ca630320fac1fb0cb6010c080807f1a5a1b1488a869106fe0a540eb822903e902ae21d804301fe02ac307848508162db45b188311de2279c95a8b6888170394778843b0816378c57d94cb15f112163628655222a4f14158837f045611c6100825c881734b40408235081656bc13686d31a763772205d50911020e244fa94e31c7636ca1e6c4ef00ea160498a83cd0816186c2ee8c15207646448b8440ba60e45bc03a931522a616040ba840a84732c9c5ad823916d90f3603a83cd07751046a428f72881718847098ebe87f313bc2c09170879b45bc2c0881b18f24c5403a80a30d9a4e9c1bf43bb89de1604199d2fd26c90bd6631844313e503561d1935a80eb16040978cd106ea01d4277932327fa0364319861b285a30e203ac12f077601d406a91630b025bf400c808305e90c465938aeb29be2d8a17ac00504fa07f61828657201e40040fe827b12424024749878884fb565ca84826d1dde3b7c2a782d304fa1724a328b0529462cc41d98eaf0e1a16547c0427d96122d2cab1899320a509b61368b0315ae2c3458794e31f260cca136c26d2b5a0eccae495852ce909b6a848881071227d43868e3b1c6e2c845ae8ae503a70d2c9294075825e0eec041826f03a6075403a8b3701523b5c5a841d59d5a1604041826d0eee1dd43588e0d001901d60e9812f1d5a1b341ba83bb0032075438c8075162e2b6c58282d3069609f441740758e32020c13782f51dde3b7c2e48eb5010a2d2c136873900e90bd638c826f060a020c41689e713d2262c4ad89b906220bd456b803d1c0e1ce4136431197b610ac8508dc90a310bd641689e118da020c1d98389229e1ce41368ae505a60d2c13e426d90521974600900104f62f1c80b41d584de2c74a428ae116162cb45a3834b04fa4ae20e9c26f025e16041dd80190106125c84481830b560ecc0e98b532bfa42a20e9c3b304de3ab400c91c108561c642a7838919263a04a8485e10c82075413b418396b62d8c0548b510c861724740412f830602441dd8019010604bc3668f0921120be41368b2716b62d8c1a18719105e49044f380b313161c6c0e9934084db02440418183077604bc3668f09033a422417c85810b560d0c1d98c99077602440c1812f0d9a16ac041819d21120ecc7848343003216045f5826d26ca157403880e501fa5b3471d89f5229e518c41491051b26198c226800d248654b2136c5ab010642241a18cfd05f241345f583b30032178479d89f513f638fc71d888700662e64ae68b531062599c892933d0a16125a0e9c41b272504be0c180910db206742c086af008a00641e681d3103604bc07e826d06222c7456c8aef0e320d1417a43118b025b3c1d983f9195a061c1888af687f316044149345279e200c22892050d820bdc2f082111c7d09b65858b0315ae2e3457641d381220f3400c81d316162c0c38c826c879b020c0488019164e2d6c5808239971a2baa0e9c341010616040ce809103061b643578019047232b40e982f50766061c188c2c315a90bd656c933115dd08e61a0858110524d1488287e708a20bdc2ad855f0bc217d4300883502524f3c4ac92c10e0e1b04384867f08e608449c98e3f08222c6a0c1c0830b0206740488cb5103a0064b6a818303a60d0417a823904da2c0a17acb0115d651340f4812b0fb508e68e0823915de2be456a8de302560b0e0428afa8473060c0c3933115b1061e17c818683a70d045ad8b0b163a329c0c3c3b3223620ba0c1ccad02563c248448719299a2c745708de716a504ae4148e2d0cba53e2048c19d00321604b7e8091102e060c32a8eb11c5a114c26c81870256186c9ad855d01fa074c6c9412b8b02207432a8e2d033a3ac42298f410256035c067860126e2074e0fd95be830f02442c0881d00325bf40c186551c5a0674758845309b2205c65a8045101a30340fd81cf05ea3bb40c3812b0c4e15640998175153904ae2c0855d025616f20c3c655181a074c3f381fb0c3610cc2ae86f70d1e112416187328307160465a819d0106060c2fa882b2d8a175c11c4183830e131c38481830cae20a488541879aa6565c0c185b72b5a3ad4ae48cf72cea2c0ca278685132a164c7c540918b025bf4022819d003202444338811025e03940c393a9015f1b140ce85810106061c14680af2b2e2c9c58a86570732) (ReplayFast.packedGroup 6 0x69c59b88230152172428985190aea02cc569837b0901069e4338b150fd6161c1e68cff25ae42c4580416596da3b548db83e5166e04fe2c39232816b020c05a909b164d02d62db86c5010627bc36686270c8a32b422d8a7714722abc73d8ae7169a2db41b1803f155a1d543a981a713ce27844f5898b18da0fbc7f88dd702b2089c0f081e7083e228c6d288750b9e06a409f80b502c9069e09e808316da39ec5578a3914ee20b48e48deb0b9e1734599887b176a36941e688af1722089c5a081a713ea15bc45d80ca88b716dc362808313de1b343138cad008a1cf45758239027a0f946c48083162a279c4f4898b12ce26e48db8ff10a462cdc20d846308b60f348f58b4525ae36dc5694627810627bc6568b6515ca2d2c5908b690e921d2c4178b65171a04f40418b6913ce27a44f0898b12ce26e463689310a46134c31386730cf6079c31485cf0c670564b7a46298c8e1f2c5558a3514e60564b7a887d1722253c85f8483027e1682313c08316d210ac231845b16623ec41e68b3e8c0b00fc1b182d30c8a3a044c684290856279c4f489ed131622ec4dc888707de148c8eb81e708c621ec5da88af1722069c06545b78b6e1814a84808316c5181604195fa8b6f54242d9c08316d90436086867d0a65165e2e48ba88ac71cc47f3826e8a8f1fac2c38fe71039150e58f8a6f154e28c458695ad108913ee5888b0f1cc62c3227cc58109f24d942af86012ab9131e362903289771cf493f4485a282473a23cc56d1b8d11de1db86ee844f056444f927b233102be5578a3914ee56bc14240ab8afa13bc3f480af01560384a978530815f15f427787e90aba157c0578431180e010c113853101a24dc46cd8484844f1b143f48226815f13bc2be855d0fd214b4113857d0d8a028a055c4ef0fd202ac2998a7d0c4254ba055c0e50b8e02ac36986830fd220c44f38e3b015e020c65140ab886213bc3f485c701064d6c2ee8227015640ea195d2bd1b5508160ec8205184507663f781d9065510862f185e71145102e415826f09e21fac3f343018bca588434342c78e9217a482e428d83fe1b5a0ecc7e32352468a086c65b2479037e2c28c2f012102864d48af0810b2b540428aff01be2be4576821b157a2bbcb678a8b142a294ca3d89d113ae273c4ed89b917c231b45ce888701422bd40018b011bc612ec829828d109238c47a280551c560cfc39c8cfb01d617846638a3b15ed02864e78cc1173a2bbc57f821b151628540868af30ae203bc272928b01422582086c9cf18da2bbc08685e10bfe4d72086c9d717c2273c5ce81d901d6039c0728aef13b6221c4e8855104362a2c50a8a530602015419c87cd05fe1a9c720843b096a15842b2810d15e213bc2b1410d9c56172495b8421021a0b1a180caef1516285452983ad09fe0ebc41288550e721aa434c8a9083b3086c19f833d075a13fc3e685ff104a3e1c72040df810a2bfc55e8aed15de5b3c56a8a8b142a294c06f81d9081627444e789db0aa224d46368887098e2bcc23c8b011bc6084c67d815919aa015471585e109f6039419d833f0f9e0c0410b8899172223245da88710282173423b85a089f72a2c50a8a5301723234578447995de2af40428aff01be2bb456a96cf03b2102c2638af30bfe276c44389d7137227445f5855109f6039423c44fb904a0fcc55e8aed2d9e2b545458a1514a613ec57d87730cba4ffc5ec83ad07d600344f88e2b1fb207fc1178ef70a8513ee41283f315da5b3c56a8a8b142a294c27d885517b20eb40068e2b08a6165c2b1822f09de150e0de80b915e113ee39c876909f511e64128aef15fe131c57985ff07e6276c44389d111422fac5458a1514a6151c57d854306760cfc02a8e2b0f9a084410b8597001a05ec9e38bd908f2322c97245978efa114c36087e10caa2bdc4c685c925422bc22a3c82507e61dcc32e93ff17b20eb4006833f04223f622a1c3ad270e05a2263c9cf1982275c4dc857101de13949458ba301424b4474b843b0bc22c0441284c7075a21449ff885510ba2bec39c84fb95fa0b4cab144c781de276c44389d111422a2c50a8a5317a20cfc02a8e2b0f9a084410b90cb00de2e4457d88fb176a11e415287150dd50b0e875845c83b3021457f891d13b6102a06fc08515fe2af45768aef2d9e2b5457a80df0ae2321c5768abd01de2bfc2b88003160212ec5778de3151628545298ff504260cfc3e783010556102c4e78c6d198233347b38b91087a21c206fcaf515e6037c1f581d90bea314489e8bba83b32b540428aff15de2bd40018b0101be102c4ed88870976378c55e81d905862bf43ea8af515e613dc39c857b0bea3de44898f6a85874fdc57740df95e6021457f8aed15de5b3c57a8003160212ec6f18abd01be076432e8cf905ee1ce477589cf173a496c10886c108a207fa0ecc56515fe2bd40018b0115da5b3c56a8a8b14a62bec3aa8753007e3bac4e789d918da32940ec40df95ea021457f8ad515da2bbcb678003160212ec6f18abd15ea2bcc0018b011516294c01f8eeb0af2273c4ec8c6d194a037c57d87550ea6076641f92511151037e5ce84f70e722bbc0018b010cba33e417b925b04221b042289344810b0dfc56a813d01be0b0c5798083160202142638af509f60f9432e8cf904de07fc2be845114a2076452644fb86fe45142be826e898f))) (q (q (ReplayFast.packedGroup 6 0x16dc05a87390d1a219c87a83e505f23eac69487e90caa40dc4dd86b90646184c040949e87c7020c05f8b1486df0be46de43258caa4792191c695039e0a62118cb4529762c52088c7e30cc2197c03b91dc81bf037c118837b016a0de41b78111017e020c34689ef15a62cdc58a8b0118e62baa118c0df016a219c0fac581103d044605a8e2901bf16dc06f8111034f160488a4111816a037c65880db017e160440e813d01062da438d929281bf020c06f85b7016a1ce468080bf0b0204443f58c7909de0f3432a90370d723f2c26c81a7182a08c48a9935b03ea02ac72f926c83eb1fac2998be91cbe07d2118c7eb2a5e4dac0e781911ab214a42de41a78c364ec48a9822b045a01dc1bf4111816a02fc2db80db01be2b4c2c0872b034e201c5758b3729562c9c39c8d010aea044432a90371d9a272c35c81cf13d24444800882d1e7217247a8411181b602fc08880df15a61cac5758b3729562c9c55b8a4114fe1cfc3a089ef0472165c30241a7902e21dc11c813c82ab030c6d740df86ea0df42db80bf01062c0411c87e901bd044605f808316d1036e2d980bf817e19e40888e7b106e036c1f280c316ca2c4417c826f034e137c2ba87b3256e1b8c8bb40db817e20dc08880192a1202d439c80db073a56bc13783e323e60c9476640db822239ec58880db168203bc05f86790ad632b413781a702aa3a5a06dc7ed2a12036c1b9858124ed036e41b89ef017e19e408887ed2a1210ac73d857516ca191465680b50e722b9c01f8673130e263c6368c4b08da10ec35b8cb50fc21a1c2f09364817f02d405f868d213502fe3f581112a1220dc05a8739017e0f942c3881d04622d0468084ef2346036c1e690370caa2f34936937108a60ca472f922f09b214a403b8e851d920032118c111106e0f4405a85872b5e2c443f59509103a0d0473d873901de08c40d384e50bca286c4fa8e3b12ce0cfc64e854c846320dc3f59509016a161c40e80bf07ca06a687c8323062a102a05fc587022239ec1ac83d116ca1d5441b8aaf147229dca84869b035208dc58895af17c64cf414283fb168202fc485800b044613bc0c388e5111906a61e881110fd602d440e830f00320dfa088d509016a1cf408881a90cf2483c35f858b06f62b94304909b171a158c84e41a982221cf4a848837016a08c457281a90c12189c88a89ef171a116a313c73d0a0608c408881a90c1209bc0d385c915ca0dec84d95c90bf1182641b80b5027a3a7c1f24563822202d4b12909b0e7a2aac51a8a732a1220dc39c865522c63bb41f28211161e57241fd445bac4a426a118c1112a1202d439c837d04623404b208585036e07443ea860908a61ae40068229054303fc6cd4231822220dc0d496fd054106a62c681118e7a542441b80b5022219e411881a915ca48a42c08263054327bc6e187af0b92069a109cf6518824c7a0d4c0b50e7a08c487a81110cf21d243a58213124e24945f58c6d0642185c77e81a922865bd20d4c5eb0351084e05a873d046243d484d8b0f0e961d245398a35155620dc72b81110cf257241508e3b0426256c1b1921d04de02e40d342a186c60b4c494891b0e3a2e42118c1110cf21cf411885c9035108c60888679106e395c1f280c30e7a2aac51a8a73054220dc1f28563022219e439e8e572a12219c1188877195a27bc587882d03d2279c4858efe84631cf441b8e5707ca158c1ae8237022219e406195090e7215942c0845b167e08c4a6189f9206e255c21d8cc11ec62c3a2b1c1110cf220dc72b80c30e7a542405a85630c4e426c4338557103e27bc2c087ae8c4f030c5558a3514e64cf458745638e7a2b945558a3514e60de4150cb0f267a426a088c73d106e395c5558a3514e602d43f5868d0b0e426c40e8341054204441f2883113da221c58783b3267a382c78f411185421faca848587106e044432087e10caa197c33089ef00ee39447404111816a542439e868d21361fac2c3881d06e62b941698b0f2b920a841a088371cae1ce435c82110ac632b441689e713da33a471d88871c2e0cfc08883dc8ac71cf43f580b52a12161c40e837315ca1a34ae482a10682426c41b8e5724da1c2445e8d0310590a863f580b52a121cf42c3881d06821a3484d85030e921d2c15083732b922b9416983d7124e24945f58c6d08c6189c8a185628c4f055c41793630e12195472e4563955628d4319897a88c71c7c41743158cbe198403b42a18b8e1fac05a873d0b0e20741a0868d213620dc72b87490e960c544f688870542069c2e684770b9e5bd490e83b3161d0a863f595a7054243e218ac73d0fd6542405a8739105e4d8c384878f206e1954263843b1dda1a4420d824d03ba2b94650803f0629116e3d981a984de2d2a0d3cb4d0e7a2d2a0b2c1e915b102d62db86c50ac616dc3628cad0d9a02d40b28ae5034e2b340418b4b16d22d945aa8ae5230e55f433c8afb0b920bca0d3cb55034e2bec0f4835d2315069e5b28b4b01062da491a92330b0e19e42e487ae82cb1ce405a885b016a16dc3628cad0d9a27bc0b2873d1cf62b9c5a681a7130e2f4c5ce89e9198220b42e48b330fd60f340d48b11168220e40f0c4e51ffd06a673d87eb0b0e0f34588923316821e0c57e41a7a9623fc457e842b2466161c59941658b6e1b1405a8cad0d9a01145758b5113de19140b2898f18fe) (ReplayFast.packedGroup 6 0x1b14219832300b61ce477641fd8582095400b878d015607545ad8657105209bc0fe42c18f1a02ac0ea8b5b012e219c98a82550cae108460d8309051620a471a86ff098a1e2416091f12a6910865808b5b0d8a2e7c88a430984aa005c3c680ab03aa2d6c32b87e92d5620a40fe4255a62a2bac04b8867164e0b4c3c680ab03aa2d6c32b82550e12306c908872d0d8a28fc40682991ee6101c39c8fdc84ab1e3405581d516b61fa41848255087210845a8826f086e43e221cc78d015607545ad8657012e2bac4338b2716020c240228439016637cc58a4437905209bc2eb8437019d10e61ab82d30fd220c44f6888707be069409d881120fa1a42210c5c70b922cdc0698431066f033c29842558f1a07545ad87e90156195c12a43098f1a02ac0ea8b5b0cae1fa412a8ad30f1a02ac0ea8b5b16021fa411c80d3171d08e659b826f018615d41848b5083fb09ec20c409783aa2d6c11c858710ee2d8c0fe8b45088a1e340558c1b0cae1fa45758ab7148229fc58a821b04622b4c0848b01102e0be43568b5125ae539c326864f05d62c9c16990d310520eb41d883af066e35243548b910e7221c437e86ff202e025c139840917850f0e51f9370866f0d144ca899d17d624744438831204e0f7c2e788d103550bae1758b1484632c545a2856f04621f2c3e78bac85d7161c817923315a62efc58041fd83aa2d6c11c858710ee1e3405587e900ea13bc0fe9235171e028a11cc1d516b60bac2c088770fd2206c1a0878d0156306c5b18b3704722b4c2ba8aeb007e195c58a821b03fa48d4580819d05f2030c4778c9f03ba03941cc901b0d2d07f643b878d0156372c1d281fc85d72cdc11c8ad30aea1e3405581d516b6195c3f48aeb168a3eac1758b27162a56dc07786c50aae272c1bf89691b721332175cfab168a2cdc11c8ad30aea1e3405581d516b6195c3f48aeb04622d8c36290f505d609043098323056e52e43404231968a2c54077844504363d8c905896d0f9a247411842398f1a07545ad87e90b1a01d443b902d166e00145a885c9168a2d8c2228b15218a3eac5758ab7148229fc59382391e421f341a5821b204e2f3c1d883af114610843a2898084730cdc6e841d58f1a1c6433480ab0872132432e81d5168a16cc11c8777078508e605588290cd21facad38239060a10f43ee8feb00ba09ec39b8418847319a45808239230e2c5452a91f889931e3436c81830fd6569c1e692d7299a161c4d681092b6d0f0e3c687190cd21ce41e18b630f12132c264818320762d148e2945683072cdc137818287871e340558775001a07545a283c30b672cdc137876d26d90f0e39c84390f1a2bac38c858707862c049199579164d0f0e2c387eb0cd202ac11c8867230e0f0c0d98b1526ea29540cd89e72a6a20b406993ea83ab19a43c681d50ac71fac1e641d58b021c643c680ab166e09bc4118b510b9220b478989e70aea16cc569923303a910e63348563087116de07e8d9a8ac7106c3c687190cd21fac1e68b450ac616dc5b19341088a261c6128e7e8b6f02ac13d80d30fd620a432e8e648ac702ac33487eb079a2d1420d88291b9e1ce49a98b630cba10d42798c0116024e9c11c445b883620a433482791b9e1ce43bb935316c510f618287dd04f62ef220cc6ff20a21c12188c5e516350b162f28de485030a043cd4135906e2be45798af51bc62b5409a8a1a84c71c340d7c3b3011d037e17c88ca8157098c580845b13d226e44f38e3712b62da45b680db0e1a02ac5a280df166e1c6c7f287e916c6195436281af04ca2c9c39591150b1a2b4c1ac8c8084cb219c4dd41af8d8a19543f48b4516022bac12085630646589420d91fd15a5037e2c387eb01562d141318b0108b6279c71b8b6916da3f945b180df10ce461c43b804d162a29545ad40df81562d145b68b6908b6279c71b8fe50b0e098c580870d13d226e44b38e3b1216036c593856315d62c5417c80df16b6370c322878481bf2c0458a8f1b05f22bac5b18b45148229fc88a83412dfa2b4c20c856f235a03bc19e83af087a06fc95540ab96d22db4386826308b627a44dc89e71c6e036c2db87eb079a04bc02180df04ca16e432a86c5015608a40fc8d0f035d099613185b70fd62da422d89e7025e2b4c58080db1c6e0f3406f8b2706b2010c2c08b6d0e1a27a44d28e3b16c6028c3748c071ee60c4413280e5058a1b4c0558b150cb607e40eb81db0b7b0be47c240df8b02219c4dd887715d6037c5b145b784c6116c4f385b384de2d4459b8b0112b61c6c3f480911a2a2b4a2cbd6991629098e22d89e913722da45b680db04c62bac2cb8b5b0e160e742b1459781b62da422d89e71c6e27a44dc826315d62db4386856321ea037c3628b628ac72db47038b2684c72da422d89e71c6e165c1f186d316da16342c082630ac5165e3f6845b13ce262c5b48b6d16b6165c8db83cd166d165e5b4845b16da2d6c4f38e371316158c9148b6d236e161c59b45639ace2d1222dd5b316d10f8e1b98fe281db03b40748b9482ab15d40aa40df8c96390458a40db817e020c39c80b501b616dc06f8b690e821cfc1f1845b164e52940418b450e1a2adc5208a7f1f5a0be41a189e7248238ec05992951722158c3f590f90f0a190432886530d7221c410896a28ac7290453f8fab166e2f2446a445b81be02fc04183e316d2)) (q (ReplayFast.packedGroup 6 0x60c43180ab0cae219c01d80df0da61cac3f4823915a6163413792771a0a0f8482d4239807608e20c1c0a901be3dec05480df162a1b4cb1d8ad300760bbc2c08b4501de2cdc1a0837306de2c02054c0df007602a459b818316da218c2098f4d04be2b4c5808581162a0be41a391f71689060e0c1825d1601060e01d8b5b01be060c91485810b662d1212ec03b0ec5060e01d825d168a160412f818316d90bbe33f80de84bf037c431868284bb00ec002882316a22d6c5b1864301522cdc06f8567088a097443184130daa3d3456980431602172417791fd1cce255c0ee8c251a9e097a12ecb6300762cdc0028b5116b62db42e4871926a1060e01d818284031fac34881f904020f0a01dc5bd01562db42c387eb01be116c63b881d160200ec5cc8b9e8077037c2c387eb08b62c5463b8b010e02219c59385bd015609744f3890b1e36077485c870101be161c3f5845b103a0df45698c7716020d0458a82f913ce242c6d48867164e46b478d89e9137238ec4c5803b0b7a2db411b8a4114fe2adc5ad83cd0e3207ac2118b4525ae282c47180ef0b2e42ec542445b8e0200ec2de8b6d0fd6037c36986cd16b60f345b186430e322d1496b845b16021c744f3871b13161e145698c1d05ee03640ee8d8c8e3b16f45cc8b6c8e3716f43f580df0da60f345a28b6d0e021b345b18867164e290455b89e717e22c52380c03b0b7a161c3f580df1036205c1b986d30d9a2c045ad83cd16c6190c5a292d7088a0bba2dec5870fd6037c210c8630daa205a12ec25d00762db421086690fd60f345a292d70b7a2c04210866907461cda2dec42116c6190c22287090b0e1fac177881b08b7190c22280df046e290453f8867164e2ebc417899513ce4abc68b898b0f0a472c33982f905fa107c50342ef81be0df456989791629097621086690fd60f345a287090b0e037c35f86cd24ee48a432e8b970d1a2b4c0218b1506822c045938a0901de0be441782ef13ce077471d85bd04b910862c38b5b00be02ac1f093150841017e2c3923e8077161c01d8b5b08b6017c38d445b81be175c22d85870e021c6e91f80aa88b71fac0fc82011e5100eead384f10bae037c3348ecf226e553441391012ade00ec5a2845b0e1238d47fe470f8fde303c39795528e0b15e4ab28e1a8e07135c7e787c71fa21e8a380c6570fde5aaa37bc82110c21dcc71146f5965a17245a346ef8c862cea375ca7b147a2e52357c7bf0f821ae435b84d7056229141174687a6b644ba342c287279618fa341c6d50cff1cac40f467d86f23f8a33cc30f10a62b5c1a38aba8ce3077481f466d8fd6207429883411f35194e365931a8c7f19b48c445cb8b9620c231ecd9318a118ce960800c8c53140c137462780f620ac42f907f0b85182653e93708c0b31843ce45cb8b8e14ba2dcc7191f1914ee3f182f717b9033e06785328833005c33284188a430a5c9d144cd94ce3ad45848ac71eee15ac7a38a29153e412a188cb1906221c3a21cc83b087220f2265d19715922c2c3c58b3a822f045c3ac83b5187d13268cb91c124d112563a18de4830b1c6441689e118da279c4ad883b107e2a243a481851722252c2648495084a120a264ce810a32026c85f44c5a3822d2221ece7b16662d345888c7b168110e637a8eb4886f2d2c2e48b3087f33f0c59443bbab161bf2199d0010fcd0c9e41481ff0fcd0c263b0870120e90bae3918725112e46b450b420581b20812160c65d268909569838f410252301a118c57d0fd63c8c51580a281f313bc2be87eb0665037e575809716da218c06f87eb1922161c5b180f902122b4c118923f10360eec19383f881f32bac04b8b6d01be32445b18863160243a43678b5b03d203e45a28445162a0bac73f8c27164d07f6222890d19fa2f84447922c83ab33d462d40f995d62c0404b8b6d01be43a43678b5b03d232445b185870fd6218c40d834101f22b4c051803f08363cdc10d8b1481f3037c277809716da32445b190e90d9e2d6c3218aeb03d2161c3f58863205e2c9c58a8c83109623ac4ca8a6508be39fa06fc09716da218c5758b3703aa037c36488771a0e4c545ad87d50fa61f5c09e81e901f207f460f899112223464b128b151e362c9a0feceb11a7238b45ad87cb0c8a31345b480390ec22f54628855d091e50049d840f995d6025c5b6886303aa037c683813d10ee2d6c0f486c9103e0d040549315166e2adc5208a7f1f5643142908c752c4a02f40628b15164e0be478d8e33121a243c323864917a631fc43a90810752479a06fc0f916020014411809716da2d8c0ea8aeb247e2d6c05481e90c86316c4c380df162903e659b809716da00145a885c910462d8c0ea886315d62adc5208a7f162a07f47269235247e03e45698b2716b602a401f85750c8635bc2e586710e46445a0fec09716da218c59b800516a217244118aeb16c62d148628231088a2b4c47686cf0152391c73f41d595d616042c68ad303aa08c45b141d595d61634569803f0b023eac5a28565166e025c5b686c9262a2c0429080c306ba1fa432a82410646106c29d9256812f2bac3c680ab03aa2d6c3f48657012e219c59381fd0aca16042c3858d101e3eac59b8ad32b6e272c4ae9315168a1fa4580824123fa106c19141fd812e219c593878d015607545ad86570fd22bac12a8017262a0b040fe87091836) (q (ReplayFast.packedGroup 6 0x2a4c43280290112082c545825f0742466c801841b20e608c45418a97000a030c54f8d571faa4ada1d0c20b1516251c47982ef951e0184031804900ca011c025802920ca022c04383452119097e030806300920194023804b005241942b28a8f04362a2c17c834510ca022c043824911d230945ce833d01ca097c54d9073015a157c40b843b0d9e345cb79425f951e2194030806300920194023804b005241945df8567150640bc54b420b824a2a4c10585651de5082e0928a931bda0184031804900ca011c025802920ca5bcc3218a8f04360494549923515361c4c2228cc912790496092834b151d0496ab9892919d20184031804900ca011c025802920ca022c0438249019b086c547402980ca018c030804b008e012401496f5019a0bdc105825f15160494549871d1566165cab983d5125207747e2412584be2a2c02480650096018c023806100525bd40928ab305de1c6cb7942ef85de2abc36181251566082c06687d9046e0e840ee81ff1fae3562177c1251566082c02480650096018c023806100521814b7a412584be2a2c10580cd0fb20124032804b00c6011c03080292dea0bbc5418125155e036c35986c507de32d454d43ef90ce022c0438089011a21dc38685650f2e2a3c4db80ef2631049612f8a8b04160492177c0cd0fb200a41bd82ef155e036c12f8a8b041603343ec87e3009201940258063008e018401496f5046e022c04386b3222a1b14380858522d60922177c8652061097e18280cc848b114427c420b84be0dba066c049009601840318065008e116cb7980cd15661a0c0ee80292dea0fbc4c888f305de42ba066c049009601840318065008e116cb79868303ba00a4066813d04be082a066c0290092012c030806300ca011c22d96f30d060774066820b809201940258063008e0184b7a820b215d033602480650096018c023806100525bd422d96f30d060774045808d019a1b2455780db0e161e5ca9e89b6819b0124025806100c60194023845b2de61a0c0ee80292dea0334105c72b11d503361a0845b0d06077411b808b010e0914108846f0cc2197c1058a61019a2a0c1a88a8e88df0d0440e85650092012c030806300ca011c22d96f30d06077401496f5010e023435e843b08de24fc395c98907dd116e34181dd0052022c043808d0caa116c38e8ab30d8a1cac55780db0e0242bc12283410422207435e8565087655648ad472b8e3a2acc362868308b6195498a8a8b0e5604946d18c911bee2a4c5418a971536320449495728e574c54545834106ae155c4328a928e3b1a0c0ee82ef07411c064df915a88b707743f487f10fde2acc5458a9706be116c38e4683809201940258063008e018401496f5262a2a2c3418ab306be1c6c55187010fde2a5c38e89d7118a250c02480650096018c023806100525bd43028aaf0d86195404580870492084435e843b010e02342b9846e8e3b0d7c92a471b86be07a4a588d11215d1c0602480650096018c023806100525bd43418ab3262a2a2c1af8605155e4214384868315664c546578a8a8c0b022c046870d0c091ace032806300c2012c02380492de645546888ed48d074c54545804900ca012c031804700c200a4b7a83d504be165c549808b011a049455780db0f3226dc4c5895b1daa2a8c36287e91ab258943468cb508362a0c54b91fd153504963648087011258946488a83152e030c2ba81251172154495b867f84de2a7a2cbc357005700acab943d580ca018c030804b008e1c249ac86550d8a43521d0c45b0ff500a698a808b00ca018c030804b008e023402483d5155e00a4b7987190f3a2a2c01489b719d2455412fc345151d00a62cb8a8b04be197404580890cfe2acc3f486910e1248441d08a93105e0d5c014467f87aa2abc545825f0cba19fa302c6050ff519fe1af87fb0b7a275c10889b90d721ce48ad45bd8116021c1af917b0ff50f561ea825f0cba08dc5ea826b241916ce9d38a9287ab1d84545825f0cba019403180610096011c02483092de616f41ea85b30bdb08445ea43d581160224462892b10523dbc5de83ad07422a4c1ab83d48b7b097c3ef90751806103c0ff45b383d2022c04382448b2f0774545808b01124e9c549835707be24a44858f1b151d0c26394865d0611116e62b90ae86df4c54545425f86de097c1778ab287872a4c1d38a8a84bf0124025806100c60194023825f2de6022c04683c286df0124025806100c60194023825f2de6022c046836f15660f0e3648aaf0e323dc43ce436f84be08dc3fd89d7118a4c5464442d599c655ca164c65d04ed097e12f86c3155e1b14559865d0116021c98a8a8b06be0b243ff89d713722314124821125ba456a164cab3046e022c04385650ada0b5454d855b0abe18049e787fb27f6275c10893c884bf1b1455986c30cba1acc164825f15150b2621d8ab306be0b241b787ef0ae62a5a12fc43b05de097a164c43b156619741af82c886df021c0468c4708dd0bbe1a98a8e85ab15cc2b68885152d0b265578ab30116021c04687fb13ae26e446289430f3a42bc23587092145097e3f88087011a20a4b57830504ee1f748008a97153615a492a8c5908dd09763ec878726d108e62f685e91671068e8ab82d483071e540d182c881bf198c24695c72a065362055c3a11f7902a641885cf0b9a226a01dd4a50152) (ReplayFast.packedGroup 6 0x106c16a8a770e860bbc52586a91336312c2b7846c85df001c019956b2c4a294c52b8a5b06860be42aa42d5a1d2001204bd31514a5001e34d8033006a001c53d809714d6190c68b899513362624482828114be0b545338e492b4d0b560038a7b006a00cc04b8a6b1a2e266c482803109ca1534150c5e5051f020c01d4097800e29ec3678a770da600cc01880350106025c3a186a9133624141408a5f0d5a299c27285e50a990a0629c8567140107de0fb8a7714d643ec52741f794d6190c019802f0daa293ca15915f06ba07a452d8c1f10ca4372003c56d0d361fdc0038a6709ca3c5c8a841878cb61964067414384e6050c9b8413793923b7c2e48b3916122b1c2b5834d0426133204ad3491f9102369d380878fae197436680870d6e1dd404685811d4d023632e86cd010e1adc39c80830fda1fac83a8c09007602244f98beb0119021e04187eb0fda04f43f487d900761974366843b010e025409b8bd50422102c4e4818703ee2b0458c8b1716363b7c44e41f785f2183c6a2891517d633f44b5882f242e0a3a0c3cb07157e2c1458480c30ad6179498541378076302409b87390d720844205808b13ce256c71d8967062235145094137823a302204ac0870fae3784366845108a6003402180950c0216046cd80ff032208a49ba8807277d02566f0800d0d9a2f5411487d70541021e041865d1bc21b3409b86b9042208a4209843b0fd61fb409e87e900763024043808d13ce27844c5895b1c76259c63680890e961d2401481871a8a296c50e8b19162e2c7426e85671ece02520c3c02914ae2864583850d160a2c2c2b38e2f012b274c215936d113e174c04a408d8fd61fa40464087810e4f1209bc7eb0fda1fa401d87390ec21dd4604800d010e047604489f317d60236137808b90622e6437a408984de10e2043c7d70b6d0196519813680c71a542038c0c80c33c4c585404ba62a2bd2024c6112805011e3f5907880571744814402980522a7c0fb8ab300560014ad3841b0fd643e4059808b030e2a6c030806300920194023804b20ca021c044808d088a15bc2348947118204740778a8e8053022c085806100c601240328047009600ac8328187153607dc5598029150e020c55b85e5050215942c38a970086172422289df19c22a8c061931315150a060fb8ab301062adc16a808b030e2a6c030806300920194023804b0056419414085c9152e0bbc73e8aae85df07dc9628ab2850307dc5598083156e0b541408a970fd60bbc6168aae85df07dc5598083156e061c54d806100c601240328047009600ac8328e691f410b560fb8ab300522a1c36a82ee85032a3c0458187153615ac0fb8ab301062adc077889d17622a2c1d989ad1525022e030806300920194023804b005641940c38a9b03ee2acc0148a871506022c54b8005153e172416a8ab70bca104c24a8aae811707dc55983d5050207dc5598029150e0df40458aaf0daa483a177c08b155d0a060fb8ab30b1600a4543837d00c2018c0248065008e012c0159065233e0a0440f96650da60bba140c02b03ee2acc0c38a9b10c60a04557408b830e2a6c030806300920194023804b00564194045808d0741061e0148a8703ee2acc0c3837315162a3c17c837d15060d041b78a932ae624a4493890b17d60c646be80b3152e32fc7a04187830e07dc559806100c601240328047009600ac8328029150e020c4318581156e2abc7f191c12de5061e0fb8ab300c2018c0248065008e012c015906500522a1c7bd96f30106160455b881f0daa061a1b7c1f715660f540fb8ab300c2018c0248065008e012c015906500522a1c2c082651fb60bbeb798187a3822aba015c36f151e00a454381f715661b340c38a930d1a07dc5598a970cfe00ac54d818715260bbc0148a8703ee2acc36685c9113a5894541418785de00ac54d81f7156600a4543808907660d0c1ec83c3124a03bc6368a8314361afc33f402b85de00a454381f715661b342c08c77151e2a2c0158a970fd61afc648868d09de183c5578a93030e1c340958aaa805707dc55985030056172433f43c386863732015c1f7156600a454386cd0b0231dc5458a8f00ca018c030804b008e01241f787e92de600ac1e18a82805707dc5598029150e104cb128aaf15261c641a1802a8787021c04480c3068e15d46ba83c287df07dc5598029150e1b342c08c7715162a3c65a90f115264e8454143c383ee2acc032806300c2012c02380490fd204f4b0e96f285df2adc16ac1f701062aca0fbc5b303ee0b52161c7d50cc2033a151c7e10545082e412885d11c23d243b782c2824b051c9b840cd824a03320fbca8f06920d3c1e1412596fe07dc06940cd81b21fcc68e402980c2018c0248065008e012c014906504162acc0928a8b019a16f2092c1252ae90b5616a87fa8417082c1b7428180c2018c0248065008e012c83284450116021c0468083156e1d0c8ad8281136e2a7c4a080052b4e106c235420b84162abc030806300920194023804b00524194045808d05de26dc3cd874307ab020c55b43a18e860a02177cce905dd097e06185751aad082e030806300920194023804b00520494549820b0fd204f43f596f3152e001454f84df0b920184031804900ca011c025802920ca190c0f4823708564b2c60f80451506263c1bd8c7f0a3202cc240420b824a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x296c52b83b31dd100d64e78b9d14ae00d41f7404994be00b49bd8a7a806b00b41ea8a7a804b297c0168a7b000e29bc019802f0006299c26f8035149e012452981a714ae0d4c92a857313a231142a88beb03ba144c20d842b14d619543f88024809300d4527802d14f60d7c5508035149e00b453d835f14be24744ed9254806b297c0168a7b000e29bc01780350ae601243638a6b085611b44a189d726f501260168a7b14be001c537809714c615cc98a8a53005e00d40fa845100921f843eb9001281248641148a6b14ee1ae4215825b08da29cc889893e8093001c53781f508a200b453d804914960d8409040498bfe160c2ae80491b261dfc11584a8824300b453d8573005e00c409041f5805a29ec0038a6f0bfe15cc0178031170e156c2c18a4b06c20486061812108b622da0d3c0030b92299a04bca5f005a29ec52b83a10a7200b453d856906d62802016c02d14c6001c5378033005e069c0fa80970ade292c8c386bf14b6293c12e88e905dd09760168a63012e15bc52581a7230e296c0418a7f00662e7412e85e514ce0f245298d4514ad0976636808314fe00b453180970ade292c0d3918714b633ec52b409783ea069c0038a6f012e292c35f8a4f0b1600cc0178031230e296c12e911522c60d045298a571c2e33cc542425d83ea025c52581a7000e29bc8c38a5b0d7e293c5358b8d0212294a04bc08314fe07d43c681a70fd600b4531800714de00bc01880350216025c2f28a672b4e43e42c3841b016611b44a388c111e6048414083410a8e445452e8730812f097404b428183ea069c0038a6f006600bc09f858714b648a452783631c2d097601a802d14c600cc7d28a5683eb069c0038a6f192229da0d3c02d14c600bc01a8a5f0ace069c535842b050234bc4b441a7834e292c0038a6f0d8a07d4b128a5a83eb069c525802d000e29bc82281f510c629da0fac1a714964c5452980330106163453f96fd14ae334c52741a7834e4c54529834714ad069e0168a6314be159c04b84dd005e00c40618121116e33048a8402d800e29bc019802f006a00b4535825d149607d452d82a1149e0d8c16a87ed034e297c2ba842b08da251c4798e17186229da0d3c2d50fda001c53781a7005a0e9a16ac1f514b6097452582a1149e0d8c0038a6f034e00b45358033005e294ca1588eb13120b5452f87eb074f15f468383cc854307d412e8a4b000e29bc0d38033005e00c492386cd14a631e452b860f14be0be42ba96c883eb001c53781a705421b341bc81f48543293c2c081a719fe294c1508a5685ab15d40619014854300b412e8a4b06ba457c4748b9d006600c4542425d800e29bc0d3802d14d600cc01780310b0a393452b8a5305f207dc527834503d21bea0fbc6cd2c65069e0168a6b0106218c433858114fe29dc52d8719034e293c5c68096834f001c53780312452295c78c8a5281bb160443b402d81ba299c52b802d06824c545298aa1122a2fac67e8831257239842e390e314bd0376016800714de1b1432a80dd06e6359420540dd800e29bc3628655000629fc529840b04de07fc18582d504b900b600381a714dd001e0038a63074e0a8434d8033006a00b4320864b0c8629cc53580dd0fd211bc354873903ee29fc3a18dbf14ed07de410884f109a51cc308402d874e0a840038a63006600bcab88995133a2624479846f14d600b42348a4f03ee457ca15835d14b637f45254469805a55c42378a6b133a24744cd8c4b132a26241d382a1000e298c017803508d232ac52f842b08da159440f8f0b0daa29da016d57108de29ac4cd8c4b000e298c1d382a1005e00d4529813d005a0dcc655881b14be1594860402d94a655c44ce8a4f14ae0a840038a63074e3934525891d11e600cc017803106a200b2237c99d123a23cc0038a63074e0a84019802f006211bc52991d3149e125452b802d867e0e7452d8e17076629dc0168a7e892b0a840038a63074e393452591d3149e0d8c91a8a5a88df267448e83a70542295c5508341068a3dec527446986822a821f7caa107dd0f561a483ee874f29ec52b83d507430d241a78a53074e296a150c2a107420fbe1d38a5287ab00cc01887fb13ae273c5f08b9d26ee55c2150c2a1006600c401a83d507de275c4e78be1173a295c19e87cd0d4d0f5652d8a7b069e295a1d0c2a114f60f541d08a5a88b72e7455043d587aa218453f43d5854229ec1ea834914ad0f561ea8a5b08b621a453b445b854229ec01980350e8643dc3fd43ef85421fec53d43d585420f0e53d83a186b6295c550836f923a276c6b542a1854229ac0418a7f10c6470453b42a18542020c53f42a18542293c019802f006a218c4338a7714b61d0c354899d11e60bbe70b834b14ad0a860038a630542294c2c083e28543001c53182a114fe1b4c3f4869b05aa297c0028a670b920bbc65a8a5a85df00c47928a5685ab1b4c018857d1efe13bc33e834114ae2a8452d82f91e4a24542e38cfd0cd90a860038a630da6435a003c2d514ce1394003869b006600bc018803505de29ec150854d12d2250c5f08d170d4e1aa453586410c961ce43f48a7307c21a3c20d808314fe1d0c53b88630f7e133c2354311a74e296a16ac2d514f60bbe0198031006a3a744eb89cf17c2330435387cb1d810b560018a7f000e1a6c019802f006a001427895a70bae) (ReplayFast.packedGroup 6 0xeea454cb4f0aaf26ec3628ca90aae0d041bd88770aca2bd458482f9158e1b1432a8adf0fd21a3465a84bd1eee090401f8211193d229617788e50441228e32a8b790d210c26361830890b7216c82a40cd819a042244fccbb180d226e7e582290456459400680ff182922664db89b31c6e31b4677489797fe301a449d16f01f108162c5837504092236277912c840b03641028c2b01a521f6040807d1381218621881fe86e3114481a41d981b20dc410181d88a4b12b406944718aba4eec8c84295852a11c2256c2291cb50a7e02e92370522304211dc20324520dcc76d852503b10716696868e811f07143258743047637e404789a3114238dc66d89b524e108ee4fa89f71c6e336c4dc9270838b192c3a19381107627d44f98e3711421a8c2568ff8811f0a7c047818d05de23943a186e9105e279c4f48e3719b626e46ed87fb0f2a0cb40e2823b0441023e3a1808e853f192c3a1829f13ee453c8ab82a710c2558a14fc74313722f843ca829f1bb5189e0a9862690f7156c229937480f3036c03c487983ca3d6a096c011105d04a609681290a6521d6008882c80f301e45b348718fde13c441584310732506a437d52b1eb921b638b871504b52186ad489b490b7239417748599b261572428c9a9165d1bbe6c08b488b2f2f3c0fa45159f3e2cba141c6ef167908e610d8237139208e41418a2516722bcc56285c90bd60be42ba80c3007e327c28a80e70b2e255a018c3f500620e6a427cb2f167a159c11b8b4900762cbc59e854f113a2b2c0dc837b0b1a213c4ab8cc11d2e03949d5484f846e0dec5978b49256e02cc02284808507179498b8813158d091e10d803f06a2256c6748e37048e092434c82830171060e59e8b410e86060a426c343050a38ec356484b868e096a422cadb1586204c59448438856307c339828703d920d61d980ef266e2ec457a482394422b0c3b68af08aab26545f08beb13ee0c840ac827185d6096a039c74304e22b7410d834b0aaa01cc41e4271a5622b7c1388ada82cb05945798af504e22bc237ac6f5012d059617c89c90c8625ac46589f3130e20fc69083f90d66059460f404980922d4a409c445043603bc2b783511ec6482c4b687cd24e50e5e36a8373072d15063dd85410bca28a43bc8af48f7728943bc8af28a830ecc2a0883f0b6a27d457a8af912ce1394222854c8a8303bc3fb8883076620fc4fa8e370ef22bd457c931d157a150420987ba901f190c2a0480d93ea1f344cb4809ab5a2c7c5718b49252e286a403cae323822b8234fcb3d16922b2c264c0ef0ade20220c1c21b107627d471d8e370d4a1a6435487cd088a289456283511b824a3c34f83b901ce1e5a014c9c70bca13245a64007800e00a40c140a9805202a2375c0290dd51a160148684900700a4978449d800e00a424e47f3800e00a493e40ed800e00a407647ed800e00a491c4227800e00a41134193800e00a40c947df800e00a48d944238052001c21147dd800e40623edc007005230d23e3c029000e2eda3dfc029000e21121fdc00700520fea3d9c029000e477a3d7c007005237123d4c007005244923d1c02912351e66014800721b11e5e0038029152102e600380290171094e014800704a51e26014800710851e1e014800712591006014800708011e16014800717c91dfe003802924411a2e01480070d151de6003802926791dbe00380291d6d00de0038029006d1db6014800717c51da60148bf083db00a40f64763800e00a487e473d800e00a4999472b8052223208ac029000e045238ec02917411c6e01494348e2700a46fd4701800e374a18ec00700520c7237dc02917651af6003802922551ace014800724e91ab600380292ccd1a9e00380291dc51a560038c548d07001c01495ea8cff00a400388a88c0b001c0148a1e893300a400384988b7b00a40038d6c850b00a400382848b67001c911459f800e00a493d4597800e00a48de4547800e00a49b045438052001c9bf4513800e3c02266c00725ed12a60038029255912560038029174911be00391b088db001c01491aa88d3001c813445b8052001c8ea44298052480a1f7c02923850f5600390bc8793001c83643c3800e42fa1d3c02912f50e86003802911650dbe003887886d7001c4384353800e21d21a3c00710dd0c46003802917210bbe003802911450bae0148007113d0b56003802910f90abe0038029113101be003802900dd0a86014887a851300a444d40538052014a140c029112d09760148bb484b700a46d241fd8052417a0fac00710d907560148bde834f38e4a2b41858052001c2f284450c862b5c0f48a190cf22afc01f856f03fa075482b8c7d228e4464214841f05fa261c1758a02824300a40038a2515e62b7458c8dc5160d025e014800715ee2c2c6538a2d163a3014570404995f2150c571403590521062019d35b22a500c61578288805f53fc5a0402d969a172459940258052001c2e484df0e32434441689e118da24c46fc81850b3d001e1888a57005a29ec1b7802514ee00b453d8a57000e29bc01980311dd20ecc5be8a7e804b00b453d8a57069e1fec62b8025005a29ec52b834f006600bc70b4025805a29ec52b834f149e00941e8931514a62a8448e89db28f50096012803514a60c140664035805a0f0a012c049004a29fc0168a7b006600c44e78b9d006a)) (q (ReplayFast.packedGroup 6 0x224e0f48efe8b3b00ec04680db0111075e041803b0a0609bc02585c909be20c44f08c6d1262224c2f292e11096167439c88290cba11cc0eb86fc91272bcc59d8add171a2c6243fc5c909be20c44f3895b10ee048404b85e500490afe17c83b306863262119c6571bbe09ecb5786ff057e08ca43bc023003e146242bc17d1531184617c8ad688bb215c41281cb9e92072c308845c90eb026c75e484b81b639d443a481fa572012a40ad0011de12036ae88fdb2dbd1f7e137804a8fbb2d741238ae48f532bec62986de8d4f16045624155961e2bb45858abf160a19140aa462d84ca1b143468fcc82ab137c0aa44bb97f2232c2cd84ba8b970564544831085630ac40d543078e96085c6e04231912608c2158c2af11a508b69ad852e83af5bdcb5f40e398f232c4021861b0bfa1804147800d04d60ac4116830706fe075c0714585856e48322abc017089e5032293cb6710fe2daa205c7eb1d5219543628526804f0abc01343db8e1a268c4f383db1ff10dbe05e80c510950c561b790cc82230c1436286cd04de102c2788d13062a044440a8532830f1f840c342e186be07a41704197831e065c09c41878fde061a262c31f239e02cc33b841b0b950f9e3a19252877707346c1404b810600ec98a8af5274e012a1d2c1e905f20d1418b8f3d19fa1c943ee436390520e9490a8f72869b0e7458d404b963601cc5a3804b15be28a45848eb50f7d07de1a2918a826f1d24188404b83ee2cac0398b47069a2d243668363169a1c64025837921ea219cb12804d103e2bd4563808d0b022d2c4e4864502a9012e0398b4706c62d3438c81f70096020c1a68b490d9a00ec59585d30ba228a458d83e715ea0eec9148ac70aca160459c89c904263b4435387df13721e5439c874b026d0f9e0fb808306c60d345a486cd00762cac03983e706fa163440e808d1d6a036c85443e786c62d340398b4703ee2e644f3890b16562b1c6dd8b0886c707dc041803b165601cc98a841315ea2b1c1b1858116720664584933716350d8e1a68b49262a2bd420988630d9a020c01d8fdb1612161458d434d83ee020c01d8b2b00e62d1c51491c1169a1b54431841313322b1c57a80c306c62ce42c08fdb069a2c6a1b1c1f7165613740258083007601cc5a391c1169a104c563856b10c61b544cc8af50186190c2e88a29085636bc0cc91fd189e1c9458d895b06b21a0a0fbc073168e03ac56386bf06c62d2436a81f716990a3e983889f1e8103ae0858073168e020c2c3803b051e218c4338b4d16361c648e08b4924522bd45848eb5178a3c6460980eb23261fb2147c0830076161c3f58073168e205c36a86cd07cd012e0398b4700962cac3f5931515ea0a3c1ca8ac7098a2d342ab86cd1692020c2c383cd0076206c59c874306f2515c5848eb52c0d155e0258b2b051e3aaa262c04b16560a3c3f58ea4851f218c147436386fa483a147cb4d00e64c5457a804b16562d1c5148719051e2d2435f86cd158e0d8c4f6888701061a3401d8b1b06b22c2475a87791c163c62147cb4d00e62d1c0fbd1c1051d012e0258ac708262d34041803b0b1a0df40398b4723821c645a481f724ee219c0468eb501b60e221ddc413169a020c01d858d00e62d1c91484c480970eec02544bda69e20f21f3ca7516910eee0398b470186342451b436380e62d1c70c8b4c85673e7437d423b881e0eea039c0730476219c58d423b851e01cc11d8863169908ee11d8adf06c60acc1a58b0886c70f443c6836314521ce406d87430cae2d2436291630d722bd41088b091d6a0fea159c3d104760acc1b1823b15be0f448b18af516123ad49154363958e08ec56f807307a20f9c4318b4d06c60ace5a4874315be2c2475a821b0566203441e43e780e6218c5a683e716561fa4362823b15be2b1c2ba89cb13d2490c0398863169a0f9c59587e90d8a08ec56f8ac70aea272c4f4861713ee195451484c70d22106c0ee8ca111e233a462589b72206421c21d84d1206e1ce441e82cf0c090f9e2c3911504760f44316435da0fa421211dc04b0c3a08ec51484bd069b1de4584423b9afe010c1a68af504764c4a1a6cac716120d341e88eb514520c3c17c876d167202b42be911b0f51037602183e680e703745a48073158e2c24041803b06ba2c6c3f48557169a1b3c40c858515ea0dcc56f887716e22ce243bc7e90aae2d343678dd88b0b2b1c514876d0ef22ce463c84bc8aaf020c01d835d163603745a48b0900e62b1c1a683b30e8620f44fa8e3b1c6e494c56f91d318262bd206ec073158e2c24041803b06ba2c6c43b856501ba2ce42c38b2b262a20d2039c0730aae2d22039d65915be0d7458d808300762c241d98a2904360fec57a88ed1c9a042436780731699155e43b858520890d7604187e906ba2d34367881906f62b1c61e8af51612155c5a489bb15be1fdc44a8bbf18f22ce21aec7f7112a04fc3fb8895205e2bd44dd8adf158e0d742ab8b491612086c3f487f7112a2efc2c38b39014602b4603843101ca0e645428f331695225644a88a9169122565a788b7073a225245bc7e911670dec60c489595ea2d3c4dd8adf158e225459c8bbf161122565a780ad16562b1c2ba89bb15be00fc57a835d097a1a6c01d85811612225410d82f903ba327c072855d0abe17840388eaf16961fa44148657183640fc1cc83bb889a) (ReplayFast.packedGroup 6 0x4f43eb808d0d9a58942ce803da36e00f415f8b2080c3013420980190a0600943f4826f009604f4041803b00c2024c5a9808d0d9a02fc5aa8b0b2c4a098c58e40939bd6278463689e91372279c71b895b145a172426f95fd234a0e2441d8793031a118435186a9194e2c2c32681d5065a02f49204061809a104c00c8503004a1fa4137804b0b1a1f5c3e987d5010600ec3848011011a2d4cafe809313c231b47d0883b167617844b1855d00e208ec71a8d92809b009409e87e90a0609bc02584df0b92013456495a5018609d2026c04d00c2140c137804b0b92024c4f3895b146d0186026850304de012c2e484df24ba2a3428c404d8a060094026826f0096137c09e80c3085601846f589e7082e19143218acd011a2b2a030c42b004a04f405e80c5003e140c137804b0b92137c392872304b616cc15a404d804a04f402686290096137c2e4806113ce207a05ac31b120e243c4658c7f0cd61462030c98b12b6242c5fb81e900c2030c6d6406183d221dc281925d2102146460f8fe10e4a1c8c324836e809b009409e87e90a062b24ad280c3009a256c95b87de809b140c4f392b90fbd00960308867116601844338183010600ec28180b9004a0de4026881b000a422478485650b02012c21e825904c23c42012c0b900c2219c0c18503010600ec08e826f0096009426f85c90b02067465a87c90db209141608011109602d45f985e1099e1cd40b985df0c690476281811d04de4b2208ecabd0aea2bf457b8503048e3c4a05cc0610306066405c88530cf22b5205cc6290096172426f81830a0601840cc809313ce27844c5895b121638ec08e80b902aa2b24ad28d9682ab1f3463684df0a06020c01d878d0c8a4b3c3218bf7234e4c3c0f48547185e3bfc2f286a68173172426f887715ee2af456a86490aea02e4856411d8b92137c4ad88771316140c46a8ca7259e0be417f8abd15aa307c05cc1e70171024e314881e80c3140c041803b01260184431811d1c1e1604265804b000a209c32e86c920621d8483a837f08b2093ca6c84b91e3a4ed208ec06110c604740c18503010600ec2c68da32cca052600280490dea012c32184df0b9220c44f3842b1f8d018608e81830a06020c01d8c0900c2163403a826f0096022c43f89e106fa31b493b80291e7501860418503181209bc28180830076012c04584df0b92132c4f38beb0b0206744ad961f057e2afc2ba8060823b060c281808315ee04746048149157a15d4137804b259212fa0a4c18315ee020c281811d18121c6403a826f21290476041803b15da378c577818315ee2854049850310c6047439c81550b1a368cb32800515f24c7456a804b2bca045c3ab81650b920674af6855510523744882843b26ca157c2f081491b26324c13c86631ed9055643185030106055401d411d90c6020c01d8de30306140c41e89f51c6e04740aace0f0b02093208ec8630b1a368cb328af9263a5602049c183010600ec0aa858d023a2bdc5768aef1bc609944318da32cca2be4aaa809315a90996041803b0a0602fc3d4411d82aa060c28180830076099403a8c09017e0472132c1550b1a060c0088503010600ec4318da32cca0014a2286f500961eb45568611182d0556281808300760554126c4cb0fbd05560c185030b0207c40aa82478b921f7a0aac5031062279c4c581550dbe2bea0aac0830a06302401d883113ce262c5f580bf033a160400883892b9209bc7ba804b057e05520c1c503010600ec314804b0b92060c2c0819d247e091c1328c09049a0fb441889e118da203444085e12b5a57249b2843b06550fb612681830b0248fc13ec0750473067411c424d8306160491f80830a06091c1328fe30da601d40ce8629009600ec32a8eb1049a018c39c81dd0b92140c418827d15da346c55f427d93c231b44f3890b0c1e20f41d98de305f25252123c1830b0248fc03a82470ad60dfc88a42478c52012c2888183033a1604041803b0a0618a4025923f00ea08e405f85a50bc24d9421d85c91c6e13ec123827d10ce187440d8bf3099e0fb230ec2470b92137c4ad887719160be438687dd2709091e2e484df12b621dc5678ae7048e2d7a2d2c5c909be57442d289f513e6256c5f58877105a36aca7187dd159908e62c0923f0106195c1f08829064e08ec27c41838c52012c26f8503010600ec30e862d030648fc2b2858d0472179469b8a788473060c367886310320d0491f858d0a0618a4025861d0c5a020c01d8af3160e2b7459e8ac505f2086c11c88ef0ce24bfa0c1c5030c52012c30e862d106a060a30ec0830076099430e84ca906b213c44a86290a0618b441a48958c52012c2e480830076159440b881d10ce132c1be85670241213e31486c50da6060c2b388348307012c2e4808300762b74090886711662bcc5838345167a140c11c8182906b012c041803b0bca20d400c924a906b012c041803b106a0984041803b0a062c34571884f101120d61308af88c5b19543628fcc8ad719543628cb50c59093632a86c527f240dc1268062899716442658aef15e62af4576856b1069132e2658ac515822afc1d98e788997172406184cb257237cc4f396bd160d132e58c889d16050096041804b0b92140c01d843d004a279c416871916762c2c44e8ac8804b172426f895b1216259c43b84cb004a17945628add160e))) (q (q (ReplayFast.packedGroup 6 0x20c01d80eb000a161c3f5856321124d2c03285d70051065e00287eb0b0e108404180bf01d642242b180830076161c3f5830f0052175c52e802d00324704516402980760ecc12c87f7009600a427285b51106213205fc0eb000a161c3f58011105e278463680bf084204e67678083007657442b18028817f02fc041803b01d6004441789e118da279c71b898b000a04e47278ae519de4afa09ccb5519de517205fc0eb002220bc4f38b532d1e03ac00285870fd60c3c05f841303e102fe767804b010600ec008882f13c231b405f92e10ac6271a075c0830076001402f81391afe060c05f819701d62d7c1318b0c83071b4c28e8657040103ae0418005027235fc02f803b01d62b3c58895af030503ae041803b000a017c09c8d7f032e192c05f830f0c1e1c347d6826313ce27a44f089ed14322afc48589a518da221c9c4847702aa3fe4420919301d611fc23e859b0b2a0c449a682fb06d5065e58795c9159a060e609888082cb279c4fa8831105e024c2e7886c8273001402f808300761fac0aa813916be28c457195ad161a1de42fc88090166171c8a98b3c82ab161c3f585d72b4e20ac278887101c23c340a94139810600ec002805f0b0e0c3c03981390b8e17749ad883120562fac2f085e5024213bc76e82bf26922c44136814990524e6209cc03b26961fac07081ff00ca2c4456b874329c2016c58787090cae20a402380b984f61062032c2f9076600b40108a392c262842016c3b30ef2213405984db0a610016041803b002a2c5c5108005165e019405c802d160a528c08ec3b307f500b63f48015010600ec369811d005a1d0c582801514420c3c1d9884d107a2724b6a96dc823b1b4c3f4808300760c3c00a923f082637dc29f8823165102e6032808300760054597800516562c5c5108b2d092e190c05c841315862c1435983b30b26468205cc01501062cb40028b2b00ca17342e7803b165e2c5c510830f15b63fcc1ab81172bca0a8412d88af012627d4485846d1dcd024e0ac91a505d502361ab864313ce27844c5890b1c6e31b47f0831719da05643c44065810600545978005162e01943348497010600ec41889ed110e279c71d801514422c14b4b86ad1e4a37cc1d983430826382c9804065802a460c5968065010600ec41889e118da279c4b38b2f000a2cac1878089247e2ccc7d0870d165209f459840898106023401d4065810600ec41889e712ce00540028b2b165e01945968089166648fc046c5650b0238745944089802a020c01d874307120ecc582406593ce262c041803b002a2cbc51086692382393c24b8adb08262b0c4f3890b27120d644c58e4f0c8627b4443867308da375c20f81eb03c60d1c47e86bb04b501862d89244809b0b449d9403d81320cea018c3e1105208ca012c27918bd005698a80250faa1f4c3f4804d00c201140188863002a00f403286c901121abc35c86b7011a0adc70a840f0e0e4f0a044c083002a013401880650a0600943f48061008a00f401d87390ec2022400889f317d637ac3ef408d8d721adc11780171c29019628180250fd2013403080450062005401e813d0106052401d403d90c61634b1281b906f604e41f8919d033e0fd43de8f2a802b00c44318061008a0134012813d0fd21f643eb87d50a06020c01d85b7007a0014025808d00ca0dec2408015001a135c2fe9504802b06e417283f52d7605d415e82b903b600546c9408d8a0600f4002804b004a013403080450b1a04f43f480830076352c032c5c909be012419a8096807b00943eb804d0b6e00c44318061008a16343ec87d30faa140c3648d392c4a3ac480e800d007235742ae8625146604ca018c061009a1634012813d0fd21f5c3e987d5010600ec00c808d006216dc0b9800d00ca0dec4058e2d04d6059408e803d078e18f45d54065804a1f5c02680310b6e02340b9800d00c201142c687d90fa61f5428180930172055415b82bb03061f140324183804a1f5c02680310b6e02340b9800d02aa018414595be82e717f439a41658e12004438c86ff15c22c7458587392b05055601287d9027a1f4c28187d50fae0134030808d0062024c00c858d0fd2020c01d811d02aa1c2437f801082ab020c01d8503004a1f5c3f4813d009a16340308019011a00c43ea87d30fb2024c08e80b9265600f6041882f13ce262c5f580250fd20184018804d0032163409e87d7007602fc01e8410823b1ce43bb801126c63dcc4f38beb290a262c01e40b98a0600943ea87d30fae1f640268061011a00c404987e9003201142c6813d010600ec8ce84c3253a50cc1e793db04de0ae40458bab13ce27a45f58011017e262c4dc8795007a5212049c0450b1a219c0dc8553090221ec09c8f970bfa156400689590736112468586c080630234026801900c201142c680250fd21f643e981d707e2219c0dc837b233a065c018408d809a00640308025027a1fa428180830076001436c8807009658942e485ab05e64a9c2fc4061809a1634012813d0fd21f5c2818083007608dc13784130096006426f85c900c2470438c8deb13ce27a44f08beb1316256c4dc8c6d10ee0234215936d0a323f1c8508283018a02f48e5864703d6108c1b78b0d11fe134c15f81a30f390236041803b0a0600943f4826f00960134209801900c21c646f589e118da279c4c58beb0b1a) (ReplayFast.packedGroup 6 0x2c3458a8079014610c41cc8b0f1f16025a071c12f0052036465893150d1a0dfa03bc12f00ee1b140718563022101de98a80d9005201dc088807906fe31aa03bc07900ee044465a858110ce1b242a9411181b22b5c03c8029002a2c146488587162204449198aed10a615ac0d4407781c62c4406c8ad7005205cc576885300ee06a65588b0a80ef01dc0b980790ad505ce1ce807781c603640148015160a161c088824509de158c0b986c50caa4454006837f1aca49b41948e5f1d9201da088c015160a020c58a8b031622036456b807903521b145858719171a2bb40888029157e2c1c2b780d915ae00fc58182d3145e1a6c03c8b0925de269c1b38ed1042627d43a58ce910b506a60148abf160e15bc0418015160a161c58a80d915ae2c0c1698a2f00f220741bf81a91612269c2f289f513e627dc4fd8ce912ce2fac4e5888719423a5c88e8b0b23ae03a425487191f7506a601480d900f200545828587103a06a41bf40e3802a324458240d981b21b3403c8029157e020c00a8b15160a161c648868d24ee48a45888b0306822bb40718b0b173227b4443847700522afc5888b0b1732279c485938913c231b44c58719002a2c140418b151432158c583846d2326078c444831106d60f0c20f867281c7036400a8b050b0e48a4366868d192201e40148655008608040ed824509de05cc44d829526b600cc79480e308e1076e06c86cd002a2c14346858724522bb40418b1500522afc581807924ee0d0432a82010e1220bc4f6888708ee278463689e7121632445888237160e12b4292919311120c4446d81db0bae4d6c21c872d01b5076e33485870cda3ca429882fb04fe02cc84840d980f204bc04185870842422433e83e300ca2bb203cc7eb025d00a6097807915da00a48c38b0280f304bc084812f040a2c2c06c81db00f220442c587eb0daa49dc5c08b11161a034c32193230a66171c898402987a2076c03c8811025e162c3f581f324ee00a20f9c3d103b601e4408812f0b1607cc88a802883e72b5c0ed8b0b171a218c5884079825e162c3f580791039076e097858b19a22bb41ca8ad7205e2c0c3f5881700521b2403586c5171a2c2a097c015160901e61be8ad706f62c0c1ba8aed0fd6162c40b807910c62c445c68155161501e61be8ad706ea2bb41bd8b0303b62c445c68b0b0b162c2401486550fd6261458a807901c204bc1208b0710fa08bc18088a3250a27ca03cc7eb0b16261458a87f70b8e4d6c41885ad13c214a428f8c6d025e02fc03c89d483b70054582858b2589075e10f83af067106760ce85cd0b92288412e419d94522cac091c5d104b904564ed8887139e2e7442b401d80962d3c00e8adf1656174c2e88a290e121c343908719033a075c21b825d168e153c32b88e30ff6276c443819303b62bd410187f10d2e52e4584811502460c1471a881483b71fec4ed888713ae2f844e88cfd1eb60c5c8e782fb2c92088435241d7833a1c645a3870900962d3c00e8adf0d8e0c9457a8f5b0b5d067659585d314521744390828111ba1c640258b4f003a07cc34281ef05f62a94285926a83271e440cb81928333012c2b98b4e832f065c1eb41839d321a9414081bf254505fe7028cd8824713f4594401d86ca1fec16989db110e0f5c1b282d30ff6276c443956913ae26e40c188c5003a048c16791e104b6097446783df02fe06ac26882eb022f0aa408b412386ca1fec4eb89b903060b4c462801d13b6221c091819782fe0f7a0c1c71f0935007600e80210495048e15683ad06ca1fec4e88beb0246060c175914304b5060e59584b70e8a1d2425a873f0a9e35e4058843727fe17fc59c412386ca1fec4ed8887139e33044eb89b913a22fac2e481230306042c29187210e1a096c12e843705d6064c16384b7096a153c6bc93ff0bfe272459494790a89048e5108b2b0b9a173c09181830a461c84610825d2449060e3c7882e82470b4c167825d119e04860d583de822f0da484540eb822e03ac5b04117822e2d4c25183570ff6274467e898903d228c43928317239e0c7c17d82fd0cee058c140841f06a5045e5568b5281d70f440144097932a27cc677407397c238dc4fb83db2ba10196041803b00522c7c0028b03012e2b64032878d00be0e9458e406580522c0c04b82f9010600ec00285870fd60c3c2d5815500e6019428e86570172034c1cc8431261102e641480b8817f2e0c1cc409780522c0c17c80050b0e1fac041803b084216ac0c18065011b055403940659642427c5918b1f143a02342f280651631023638695d1207a39dc09189f280cb192c2f085eb0bd20f6c76e8e3711aa10ec35584eb09da0752014c0050b0e1fac041803b061e03ac0148b531462012458684210ef22d7c059871922da3c6424380e50bc230549344029832e03ac01480050fd6161c431881b102e02fc041803b061e07c4032804b022e13bc04685c704a902361878831012e279c5f5898b057e326c56b81e90119045e00280bf00520c3c3f5858703e20194025886310360d040cb80eb010600ec08b82f9076606642e38097101e048208bcb0b15ae286458392ef0c865794556811703d217947828723011a20c42e7825b05d6024c1db89f50f66262c8e582fd1fc20d1a0ccc0830076161c3f5830f005a007c2a040658b0e1fac43188171fce2f5c7de4029832e)) (q (ReplayFast.packedGroup 6 0x2c62023c7eb02e2405c0698829008e3bc413b85871e5909deaf1817982e2405c3f5882904ee05e415acfeb014a0e6a0bcc17904ee05c480b80d30fd620a43f1830503fe1c1c20482838a5a162c0ba862082f309dc0b8817926e20a6c80b88290dfe4c549d387e30cc602946a04277850605e49d38276850705c480b80d30fd620a429a8b8f1b9d09de0b8901701a61fac414937104ee0c9c1078a7104fb161c299427782e24c5480b86630cba195c04180ce82e30e2c4148277050609ec20c93a705064c54b5f817104ee00d413d8665002e20a404184c3091e2eac23a904309b209f201ac27b20ce00d2141c7eb10520a0c1c38fea8507020c9d387eb01a60c9c32e839903e34c54067c0d30fd6161c0328f0903e210d4067427d8b0e18da13bd3a7262a1fac41484f1220a000c2eb85c3091a0e64193826d0cba161c03281f11e1109d60bc83aa81735afc05c426d81a61fac2c5833680af199402b426584da09d45908265163109d602d870d058a2cfa136cae515ba09962f28fa2812f110c04b42619922158a12acf8925c109360328af0847b09bc2804233803e008418f420980762dba0efc6651569072e21482fd04990276a5c86fc807b027401e41bd8f9619bc69241ad881e50320d4c2fd06a506760f4959e83370aa43ed40bf87723662025c70111b10076a9a819b02d6004a00dc04b169e4e9c58d80bf00364c5457a835b0ff627445f58503003a20c20ccc4d10e8a1e4a00ec01d105d02fe58493a716362d3410483b300962d3c1a7801b017e1ff44ed8887139e31b44e88beb0a060c841ec882f07ae20c46f7819d099902fe0cc801ba74e2c6c0258b4f145208f412a8b51262a2bd47a8801b169a21740e58b39161215b47ad82f91e9e360c0d68aa480374c5457a93a71636012c5a78b2b047a1fec4e88beb19fa3eb45a58261161208cc7308b4701661fbc00d87e5017d006e9d38b1b262a2bd4595823d00962d3c3fd89d117d63eb45a58b0904662d1c32b82f913b6221c4e78b9d19fa09547a88b5103523bdc59c801b16921b5c9ff80d3075a06f4927401b80962d3c2b693a716364c5457a823d0ff62c2417c811513a233f47308f5b139e2e744eb8be11372095451481df03ae1cf426887450f363a6400d426196122cac2c48ac70af62ce49d38b1b262a2bd411e804b169e1fec4e88beb1f5a2d2c4e78cc1173a275c5f0825516a206a451487830e3a0eb49ff8b4884ab09545844119823210ba12cc5791aa909569d38b1b00962d3c1a7825900962d3c9d38b1b07660d3c514825513a2276c1308beb110e37bc417426193a201545f59427074d09560258e95169d093e0f484c4835306a41308b50835b058c2518287074d06a610593a716362d3458481a904662d1a0d4ca2900962d3c2f0825516722d34584856d274e2c6c1a78801139e275c5f081df169233045ce824f0caa06a456381ad1a6640420efccc1223a11145d3854b0e8a1e120d4d3a7163617841278255169a09845a890eb1612077c2c487ef00962d3c1a78b390ada20044e78cc10352151426d8f51047e3c3430d90b283531fbc8758255167206a4127843b088a2d24803865501a637a41468d470c3618aa0efcb3900962d3c2b6834f1002273c660911d13ae23144e88551053a28a459589c90f1602c44e686ef0876110407980f10caa041417786c115be22b41a9821105a6385c121845f03be031a130c04b169e095459c8e9d274e17844e78c6d1d6a20fa12cc04b0ff62d3a12bc7c10c461f0a12ac23d0bfe2d449d385e11d6a09520d4c1a9079617849d38b1b00962d3c5a883ad16120d3c12ac04b04aa2d3a0d4c3ad21d64e9c58d8b510bc2333c0d44255999e1fea127c04b169e093c5a890eb0ee21dec5a68b4b047a1c34961425187f60be4a63424f80962d3c39c85e1047a4172126c4e912d5092e17c86a0828750843258ced20a63fbc7c1818d0fb5049613c8273028600342448124848f0f0412841ad96722c240258b4f158e3ddc7da8fde82fb05f40d6423d847a012c5a78b09069e0d3211ecaf500962d3c1ad8dfe84770ec4188423380962d3c7d98d6a83eb291c17f833880370b4c165804b169e4e444e78b9d13ae2f84514801b09d2026412b401ba70607d435286a3037e10a41b592950035084e47e82d68413082c5a842038c9e0d4a0f9c5690ba20d6c10487fd0942363a0edc9cf1982275c4dc90cf250e3d648f441a980962d3c6b58b08830b2d1c0018b5a82e703cc19d818d1399031e28b9533018d04fe3fe89cf199a4804138412f85f21ff44e78b9d18da1a844e88cfd17d625ac2428321067604bc562920125160fbc4e6412f92121ff202bc30b00ad044659a8f4f162d04363b58fa681c7286c57940d9a19e1d04188408d90421fbc77b885507261bfa03cc7ef10c214ea03bc6431a2e223c45240298052020c58a402981c601e403b8b0d011a547c0978587047a2c2c8e080d9005204fc5768a5d161208c458392ef0309038e03b8b0d011a01e4a8f8029025e161c98a81f0811b04bc046805f162102360148077025e020c55f80e3160e15bc58a8b0d04c20232071c12f00f215f427780e30222043413b811101062c5403b8b0d01c61b3c588874301b22b5c0978b0f29c6226470392351605044607186cf162201dc097802901060a3c2e384ef0afa) (q (ReplayFast.packedGroup 6 0x160401d8015247e2cc4597946515b62ccca9c80731c81011e00e87e900324d5c00a824c8087364ca11401d8fd2007400b86590862010c1028d7f008e0a62021c57d003a03843f484ef086214cc53e80d50c4100763f48019003a010c9ab810900d6040403f819f08ae40ea035c57d09de2ff2021c01d0afa006402180a3180e225c0804043803a196c02181fb0fd20a6c34880478d9e0242021d37109de1fa400e80190afa29f460388971cb2040200ed315003a54bc6c9801900864e9c0328084808713bc2be87e90a62171c00c801300521b4c33e8065010637dcaaa84ff0076322c1c4401d8afa13bc5fe80198032004c00880190e124c5402180470fd6195436284c70d2210c42908297040e4e9c45182751e81006600c865500390066035801b010600ec00980471922036c2c3931500861fac00e86c50ad644541bf80910032090413283230b8e10c413685c1114500760358013008e324406d80830076161c98a804300520984043801d012a214c56a40878026010c98a8083008e324401d806b0036036c8c38086812b19e400ec01b003a2af42648af2803b006c17c809510764b848cb9099167e2b745a0801d1da9025617c89f513e6262c485896717d620b42e380952baa463c20d8ae5220e14ba04ac01b232e2cec0f08ac8810f09541c8406b808e324404187eb002620ac27885d72b4e0554754885f0c4e1cc42fb865f080e056c5fa4043a62a1b34023868d00d6011c36686bf0fd6004c0218c91079a091432a889b04020a54399406b808e1afc30786cd002600a40418c910076036c035843913ea38ec04386550402010cb589371052a084415a82f915e62af427f92ba810f020c01d8013008e324406d806b087227cc03acbeb025901ae023801302aa053a023c015010600a49d38b1700760ecc0098b3104de006c0458047262a1b2491f8af1002201ac1fc948a80d700a46fb87d72dc6460a023c029274e2c5c0098b3101b6098c59940318106082200ec4bb130d004e0098015198a004c00a8b170052004c137801b011620a400e8031010e1b1432b87e9008e01d4716812b181a34ac0564047803a00c4014801304de006c04591150682020c01d83b30d8a011c34d87e90cd200545108829165208f450d89f513f6242c443825115e20b241b9806a8117020c01d83b3002a15942c08094810f195c3b08729013a5a82018c01d0052020c01d8015002609bc597808715b6528c045803107f20e7458b83b3069633ec4fa8e3b1c6e3d4c1f3858d247e2cca045c08700260054597801d0fd2020c137802915e2001404580a504721192052c8671165022e3f48015247e1b3c6fb858d13922112043c01d07c2195c00a8013198a59ec126401d802a020c009801d198a021c24b800510c63d3457840878052020c01d8015002600746628b1707662884137865d0d9a021c57883fb0422321439c8bd5107a2ccc4f98beb0115021e00a8013198a021c014808300762c5c1d9826f00360b241b99229036e159404ac58d16523e445d8406b845e0a8a00ec01500262cb456d882904de0294597806b16661c6432e801d012a0e7458b82d306c5025600a801315b620a4137806b16661c6404a8028803b004c00a80a5165e2cb456d882904de01ac59987190cba00a400e8c01012b2bc47f981f6803b20a4009826f002a0294597806b04f6007439c8b2d16661c64041803b0036400412a8b28803b20a4009826f002a0294597806b0cba02e413d8279012a007205cc015002620a413780a5165e01ac32e939e80d719743b086c90d6e01ac35c40a5802a004c34d80a5000a476a052c015010600ec0098b2d23822b6c01483d1073a0e94578406b8b0a5932023c65d105209e496081450d0100d646a85a10386100c1a9401d9d8a1ada009c171008e034ca9a84f102d6004c0c78035003a161c31c8867262a54d40b580b8808f011c3f58829220a01ac0678399064e053432e9395014a4d6c1cf81f0814b1fac414910500d6033c0528399086a14d2067c06b0fd620a41c78fea80d71fac4149105008e05c40bc8feb060a01ac37986f10536419c067843126e24e9c39b820d02ea300c3b387a10f4a1e7c2988235103241846fa40cf8fd60a0c29a406b8fd620a40b8804702f23fac07c806b04fa04a49b8406b8fd620a40b8804702f203e47f58305016618843f588291fd60c1406780470e7200a404180df230e00ec13b801b010600ec2f28c330106162c18287eb00520ae403596cf0686108435f82ba80d7006c041803b230e162c18282f70fd600a4730806b026a108415dd6fd1e1101ae041803b19221afc035840b14da095215cd187060a0bdc0148aef00ca1afc2058ad9163a0d1478140f982ea03e215ad25b067a229c58c40f98fd605c4023817901f210249d640f98fd620a40b8804702f23fac3318eb2819f011c0b887eb105213bc88280cf01f2051c0bc40f98fd613bc2be8a7d00ba10c4203955301f105e64148178819f033c9b8417983fe1be419340cfa7521fac41484ef220a15f40b88273019e14b47a082b502531f8c0ff84092a05033e0b884ef0afa4ea43f58829019e47b43f181ff2a0646bc207855f0ab613e40948e6a819f13bc2be839f07461fac4149105008e0e3c7f58ef1058205349ca80ce808f05e41c68046856f2e2430442778f76) (ReplayFast.packedGroup 6 0x2bc42e487a3105a0c443c88180859f15ec76e8047089a07fa046d2e90e72022c57c8003059e0b5416d88210cae1bf403886ff0bfe02342ad8963297241bc80042d5859e4ba4410873901162be400187090e5a484416a8af30bfe21541f582dd15e24dec2e48d8e85bb4d6c019908f13fd0b3e57c92e90e72022c16787091af64dba167c08b00060b3c16dcaf305ab139423c42cf9042195c37f85ff10aa0fac1c981af06650b264e7864d1982309412940d981b2001a0b4c9d117d605a2162cb77014a0d2c06d410d9a160432032c7cb00c9068e0d182da841b0bec986415d82ba339a018c1af0061023e386808e83b31df410640ed8cbe03b207dc10501f505262fe81d880bb01740a442c38b22124a160c591091d006e2e1801a857b16ec00d42bb8b7e006a0a9c15300350ae62d3801a856f176c00d414b8296006a0a8c15100350ad6305801a854717ec00d429b8bee006a14cc5f500350a5e2ec801a852b175c00d428f8916006a141c607003509f6246801a80f701ec00d427b89ee006a13ac4f1003509be415801a84db209c00d42658cbe005c228923a830700840c140658f9a0192130c4f3056d09661d9884c84831954120424b8692092a12ac3b9060d09363e68596848b4bd4211423d86b211da11cc5771b0908d629b808a846315cc4d54031905200c2117c6d11ebd083e1b48258841b02042ab4207803e0dba076c7e10585000600080ec840b00843cc420180461dfa0f6c02103d907de1ad8aa483e313bc29241e1868639820efc0210d09076627792a083a7162498841bb8cba2e5a0dbc829041d06be41481de834f24ec06a4195850e18fa095c20b0255063e32a82dc8207040c0674179904a0fca0b8d59101050576aa7820882b72dd4052415582ba033a0a7d01f01b505362e2801a800b00148724111800a04420a2c00516f504f60028526827300143754135800a4422098c0051ae104ae0028130825300147514125800a1ed202cc00500b1044e0028780821300146c84101800a362a07cc0052a8d037e002886a81b7001457440d5800a28f2067c005164903360028b66817300141c140ad800a0e02052c0051625028e0028b6a813b00143fa4097800a2d0a04ac0050b1d02460028b348117001457f4089800a2b42043c0050db9020e0028b6080eb00145ac406b888e01ac9c14073800a1b6a030c0610d6d01ae447875c80cb191c324876280bf1ff4025c07513a101260028e3719b61fec4f240478fde3bda01dc6930d1e1fc483e40318dfe049437e4029a78a503200ed0eb10a9006687593fe802b0b544d84013800a2c9c84f8b1f16462c0c59285ab107a323c4fa835516e653f466d81d9296e1fe2001c003003500169d3800500320192002c01d002a004c5778b17060a00a406680048053005400e8013162e161c5778083007600641cb83e30b55001600e80131582006458f8005163200a456c8031003613944094031802a00740098b170b0e2bbc182813d105613c42eb95a702aa1f9c2068a5880270054041803b027a001400c80130052029498a8af315f62be457885871c8a2b5410d8eaf0bc2179400d916d21fe34fa00ec0150062006400e8669008e020c24b4047806200645978a21008e09bc00d8005139200a4041803b0766213409e808b0841011e018801d07a20064009808300760054ace4031808e00c43f5801d07a2001400c80130052020c2c3806510c6108401d83b3226a1114a658afb15ca33440dd4047806200743348019000a004c06d8047010604e40d389c6808f004c06d8031003a00a40418c71007500c600e801300322d740188b5f0e160f44014808300763e246314031800a006459e87eb003a19a41e880290106161c0328863084200ec40d8af915c60ecc1a08cd1159615bc0778bb10036175c0ca95a6803b1fdc0188029076600548c1801d13ea27cc4fd890b1c76259c5f58887008e01ac024805f05f220c41a1929725da413478d92a904a2171c609821d0d5a07bc016804b21c1017e009801100be322a024c029076600744fa8967008e01ac009801100e6036c024407380520ecc00e89f512ce011c035801300be0042035c0130022005400c826f16562cc4597870d1666022491f404982aa161c71b8e3b00520ecc0028019002608141f1869f03a64afa023c02907663e2400ec015106e00640098881107a527402f9550801f044c67540058032004c00e8005001e117401d804728ee0014007845d00760064023806b003a4c54024406b800a004c007845d0076006403995d7008e01ac00e8011288a00a43a6821b16425724221834b122a27cc19f90691df901ce023806b00260074007801108ba00ec00c944500e6021c04b8b20810f003c009801d0022117401d81af005101ce007804700d615f42778013003a004400c845d0076001402495ad0712171c991828e808f01ac0078865008d01ae009801d001e005400c845d000a5114014953916622cbc56d8ed31659011e00787eb003a41cc118400f801e4e9c002801900260074a228029010600ecb56801105e9003e9d3801301b6001400e8019005200545998b2f15b62cb458b800f1fd9001600e80050afa1fac2108562800b007400c8015198a020c2c0800515e235cc24b401d802a011c00e8cc4808f0074137801b0032004c01480470106))))) (q (q (q (ReplayFast.packedGroup 6 0x2bcc1c48aed01de4a2c3fe843b139e2e749d3808515de378c0b782111dd10bc600881811b0504be5648b3b16161374077812e80bf060402f414f81f24b540a787f913b23294a5689cf198231b44eb88c513a22fac2a8816717ee472401582f103d2096c7128ccd2b3e0baa02fc0f900bd0e562bb8b8a82cf45d40f481668727025c04482f90122030c26e8f3f0fa108ae13d822b051d0e462e382ba851f0a3c15d81510019053e946814e871f15cc599438d96222bf45af82f920490e2e55e928315a90e2657884dd15e50e1e26f8fbe870705242bd84ef08e1085e12e828904760c4446f8339042e07ba18dc0c523750c4e1898d2484071664101896a8047081c0de831a8043564c4eb401f8046007c01093211429069e0d38a148703030c9c4868b13f90dfe0a882a305750df613d82990ab50dee0d581cc8337137441e8e252242066a0b6c9890aa225ac0b68c1e810f08dc0434379854600321b2c5ef01e6273217fc7cd05f20bfc9ce8842802b00543ad42c580f60b121a7c65704f21dcc18a802997b206bc01442c38d8e0d3c0f88bca83b307641618370862b195c3b986ff09ea0d948b486c70b0a432a08fc4c12819039e05b80e7023d06a617d81a88013002418a43758b8e3674298436783c6144a0b4c55b0aba11440b48d9286af0d5c0a8876482eb0a6413a91390579038e6f180e282d709d40ba816b06ce14d21b9c27505760d9c9f441c1838207b21b7c801139e33041638b450882178c7d74369955219ea1b3c01b20fe0aea1b2c4f50ee601821b1c52f152a14b21adc18d1c3d08ee1d7823a851f0a3c15e43598b922f021abc14b06aa40140a94247848e0dda1aac26d04fa198c37e421f87721d6410f84bc86a3198477c434f8caa3b2a13cc82504f21dec37f434d8d320d343268352869b1a6435286a3043e1e5a1a5c513230a0d4a1a0c583035e4b0480083408693160c1a041f9867e0ccc15e82bb2972054434981f90f4e0b121a2d335107611bc41e422983f208a402b431d8b060cc4800831d10b10c96414952d1c6a003403d82a305790176414828f00ba38d4192406d80da17c209bc74b026d0cae32e877506550d0e0db937086830cc43a8433f84ea1fbc17a830105890cde636830d1ece0c4219ac1d100721572076c57f0d9603b469c901c827303cc07881388177035417581390176096a199c7d71f5201ea196c6c708a60742195c28f0df90ca632a8d38864b06fc03d828f05360af2191c7ef26e2035c019431d8b0638b2123c1b910d21c0c123430f8296006a172c447068d07166f881c480cf192c259806685c71b4417187c0858b09bc0a982ba8583279c4fa82e4849318bc3e041bf852e4dc20d9c03f06a20922089d3a7022504c6434826f02a20a8c0d982bb04f604c20c7c2990c71044e08980a5262a05140c780030212033410481bf012219a404582f9019e035438b8715050a04743bc890b212e002c062831c831f4e9c0c780db061e08240df80910b920334388801d0022137c05280d50e12033c08482c50f5e4e5c16080050dca3aec20d832310da0c844f38a4312b6057c28c43238eaa167c11385eb12650b0608482090b920cba0c7c30f041200440df809109be029406680d50e120b0400286e3031e022c35993a7019d0b0618781bf012217249d382c104110c3e105801c837f4c540668113274e007406787ef011605140df820b041106fe05282f90e2e19a406a8709076604743bc87b3050a07740df8e3b210a020c66f8bcf02be07bc46e872a85cf0b9c0a642dd83fe09bc00685a904d60b72185c65523690ba61749236860f031478343018cb63d2a17ac7ef0cb210c434742e58c0a3fba16ec15307350b06084832e856b0be4052428388e60af2115c2b5050600320d6c08b014a051473041698cc253e2050d4b316810076066870d0145005e00e82c115fa05a411580a1002e0234384871909ea4b040d68af6803b007417a4169803a4e9c160808b02d2574a115c01d274e0b0457e808d0e721dcc57d8aef15aa0b4c04590e72ba500769d38145011600743fd808d0ee60b040b4401d85822bf404693a70116007407d8af7028a505200ec08d0142197c22782dd0d7208ac4128f9900390b7604580a1011a1144579856d05822bf436382e515ed0b065be808c814302841058afc8143023400182dd15ee0b04363830713a20c2c3b9830127f20fac114828d01a60282185c30713a22fac701430781160c160c087fa860306ec00c42c181164e9c5778ad520421fec4ed888705ea1c24046878d0006322c27a82c10c0647ec9de42f5a74e3c9c04542dd83020b72179c5ff02922f640bc800c85cb16e4045408da74e05140468af704162bf416ec7192586022a16ac64b0012507a167c64b0e9e3172046c20b274e2bf404682cf15f50236046808b274e2bf457c8003028a2bb43fd89d117d63e3c045800305aa2bcc2ff888505b715ec3f7855b07320384207805d26b50b564e78cc113ae2f840458a152706094a167c08b1f5a0514737408d811606043fd89d117d602320c0d3a7028902360468afd15f21d1c3a2808b274e2bbc50a800313b6221c0c08af30bce0c440a2882f0f221c8438f825d2ad239b20c0c08d25d2195c4108afd15f21d1c3a287390bc221541d689db110e336c9d38aef142a000c0a28f99059e) (ReplayFast.packedGroup 6 0x250c4e88d3d238e0bf406040c79052055c9318fbd053209ec736835707210306029825b12aa0d1c26a841f087e119a028c7f913ae2f844e78c6d108e33b44e88beb2392250c222805109ce13a468b87cf01821f1c175849903fa01dc4458361008103062f79327288501de7368163154901463fc89d717c2273c636884719da27445f591c9198233f469e91c71c4a0be417e84290f8e152403b871303d20d7c88c404b8416012c0288a2d16b615cc3fc8cdb16161fcc7e040b582963ef41ab40018ae61fe44e8855109ba274c4e78cc1212611144eb8be119fa2fac96a83611d1a03a420e83470002096c242888e80bf15a426e8d3d05fa0bec8908e2713a2072c389928880a31e3401c804b00a20c1432189d113ae26244a18c49016a15cc02f40b597d60c842a8898901690146518857308561fe402889d10f96192432389890aa22fac7fb83a92392081a028c5730ff2350c4e889d703d2078c4c4855102da250c3e7849d079201444458951141e42dc02040b5893a471a039c9d12412017a032c64319da1f1a02fc7f913a22fac8e4898925aa551412d83c91a7a0bf410083131b4d012e01c8af716024c7457c805f0a7215cc21587f9009627744e889d7139e1c24391898917d62f846368b9d108e01cc2c189a90532060457680b5046e03046f183210fda01948d340c190d206e448b8638816b275c5f082352b0210ec39c8561035e0d546c9407395f24c742b987f913ae2f8495989cf173a31b44e8855115ee10ac4ee87091a860a1c50a8abd03022bb40398237016a1f3c94787c70ba6030451b40b58ae61fe44e88989046225ac11c82fe80e72af457c931d010a2b54ac0807310d240e438240aba1da510a032cda726820a1c0e0404b80961fe202fca1515e60e242b48e27189e27444eb89cf17d62f846368cc1064238948e487c680732df403280910116017c055858300b2060405282f902de02d436581d1018e00e40898135026102d603a80a505f2036c0f4809d016a1f2c283812fa0e2307a05ac0b500e90276052820901aa027205ac2f901b607a4097858310d206e405a85c70b92063a05ac6470c920be40b381e9016a42048f78990816b1c8c10380b482df160c0b780db0d9607440638039026a03e42e492a482df022c03a816f0f9638ca0b7c16703d231d409786490c8e05ba097d161183d02ae0328091012e159c0328091012e1374104808b00ea035402f8181014a0be409780db01560424067876f050a1acc3d9895b2396191c0f5802b040d02ae36580aa825f016404884dd00ea31d409786490c8e059c0b7c2070e4647fc015416783d21c9479a412f80ea38cc048409d82121efc067406596fa017c0328af1165a060404e87fb13a2463c59880c7025d0276a5e8065013a2cda097cff31eb62c1204ecaf103021ff466d8a21198a2c143f98b1680cb15cc0c0805f00ca05bc04e85831ab609b409740c78ec21b2c0dd835106390196063818100ca2d6c59d8b0b240244841b287fd13a2273c5f58cfd18da2e741868321090a092cb794065818e06040b78761034e1ff44e889cf0aa22fac5ce8cc123920c840b38b451f562c5401582f9224205cc03241678ffa27445f583212392336c4e7824710d2059c92f865282cf1ff44e88beb064247244e78b9d18da275c46285511312059c904802b033a09dc56e81e918ea3f8410342778ffa273c6608c6d1c4a04fa0cec24b033a2b5a123c1bd03cf2c643f98b06837b33045ce8c6d09ba48041868e2504ba1a0c188824b1605031e2b98af702de017c04e87f913a2273c4d4826d018e160c09740c799822e746368a1502162c045f5855115e60e241908e2500560604576842b239215441408065115a288c063416f8ae60bc2098c35901f104be14c827b02d103e614c827b0ab902ae176824680bf2df404e805f015601d40458091011203e432e8761014a31cc09780da81f30494055820901aa02440458089018602943bc80cf05f204d403a805f00b231cc06d917909b6137c14c80f9073e06fa07cc26f05da1b2c43482bd057604c46a887a70b52054a055c181015603e45108b37160a04943fe8cdb0fe656f207cc0ab01f22b2465390b6829f09f416240f980be03e409280ab030202740a78ad3141a2afc92a8cdb0fe60f4a0a7c65d018606040d387fd13a215445f58cfd256e472419092cd04da09ec3f382f71c8606f41ca84e30792125412d85d10a3503e609282f08157060402f878d013a2bdc5788abd0aee1ff44e889d7131215444a180ab0cba1d841d480f9025f1b2c1a88d0120020c9a07cc42b157a15dc50a85390d362b541c58705070a10ec253895112a61b0449c821108964edc27081e72a660972055caf7002243246ca405f8302017c03a808b012202241048097014a4cdc067886901f21d8463980db0156194a07cc1350725017e0b7805f14422cdc5618b29160a1db4ade405f82de060407c805f145a04bc5ad405f82de017c0c080f9029e2b4c0958aeb162a0e5c400414f82de017c0c080f9034e1ff44e889cf17d633f45ce8cc1064247241cc80c3029e0e0417c8eff04ee06f493043818ffa27445f5832119fa1544581850d07010e665628abf24020d940329120829f21a407c81810ffa27442a889890ec2053c3298709144d0e5e5f3889282df017c0c080f9157a)) (q (ReplayFast.packedGroup 6 0x3e47168126825b09bc1bf4123803e008c0968b5702464b0a0c4c3b304a104b69d3801f0062008c281812d14722b9c59187fb03d22ab44e88e6d0e4a1c8c67e802a825b007c0964127852a09d413782c505760af40a891370b5214bc1b181270f7104b6961802302470a54384801101db09bc3b0832b06aa4b040d78379058901666608c6d1c4a3334b79402babba0e9a00fc0310056007c5ad8059163a2d5c01180ed09de15ec0b6812d17d60afc58540ed9676179475089cf18da53d202cc02b003e2d5c5ad803116161b2c011812300b22cec442857b1c5a05b45aa81890ffa15e45648377066a10d40d080ec831327444e78beb18da2e74931882d227e092c96385cd2de617a43a9883a80b3048c5f7401f8056007c5b6812b1cde115200fc7fb005600c44e889cf19b6016400f8a39030b2c8cad78284803f2fac011801f09de15ec096816d8d9638b43b0907503760d449e2833101fe157200fccfd13121a6c00f918f007300e40f34059806200ac4e88beb2392498c4e78b9d18da33f44c48023003e463c02c8b651622092c963816d09de05242bd882f0e121c8c960825d001a0cc4188855b0aba17a4228962101fd05b634d803916810166091882e802b330463684e50bca4b846668e2515120052015c03100b22d6c01592c28193013c0f282cd243e0c7c1ef82fd035622ac06440c1998231b42b684e501820d6c50d402b945a008c3fd8cdb02da00ac58e416d802219743848b570ec21fec0db92c1139e00443708b570d364d6c4348039167615ec0a4833117f6003202cc031004601645208aeb03d21fec4e889d713122fac46292632392449c144890302da2ab49268e7106d245343e685c7083600fc1708ad3016649e20b6caeb0ff627445f591c9148226248939263050233f40f49217062e19dc097c41f0351016602c92c281970564113859f22fd016601893a70e461c9434d87fb13a2273c66d898917d633f449a8c6d24c6007c12e825b1186016414281590fe60ed418885e920ba12c456b81e91c420c5c43a87cf0b45016656c87250ff627445f592630e460a2448188e7139e31b44eb88c519fa07a47ad81e92b3e0b64121820d044900c657b941500b208dc580812f274e378c577802304ea2bf45768af7142a1fec4e889cf00aa26245f58c6d173a472467d883d19aa178439c80cb1ce207d42e3826f0576052c018939d03da19d2097cafd00b208dc57b8023025e378c5778aed1602285434d87fb13a2273c5f58c6d173a47240718cfb107a02a4277857b0bc2239c2ae80e51dd20cec15581c7044504be961805902471b2c38480110ec21ec202ccaf70ff627445f58b9915ee1fec4e78c6d13a22fac5768b01142a2bf402c93a715de378c8e48cfb107a335402a85e1019620ba018c64121923ef401840cb8e72008c13a869b00221c44391865d04da096c45a875b053a0d0c15b828e80b32bdc3fd89cf18da27445f589891602285434d802300b22bbc0718de3010a47240ac84ef0292335402a8349053a16f417586451bae096a02cc7fb13a22fac4178af70ff62c0401180110e221c943918e6d15fa1d8438483d1139e2b5450a869b0a06173c01c8af3029201641a08abc80b315e401f8058818b464c0ac82ea818331b401c859f25c101664ec8ca5139e31b412e8281119e22b497180ca80733304636856d09ca286c9708e2525220ab400a40238072008c05180c10202024400185c900ea020c32180591d0103060c0802300ea022c01c80a30e32024406080030b9220b44f3812f13c224c44f489b91c76242c4ad898b09be1a6c06a91cb0246238c0b386f7019e2e3405281ad05f2282c06280bd06b2088c2d9864725da096c1a9823b118e0c0a0b3c135056a232a07bd1930c2a03da091c3d50246174c06281730a320bf4212836a8247048c12e8245085a059a060c0c113e626d448a8023041201d401c80a30e32024404580d51732279c4c5895b025e029417c91a7266a05cc07b825d048a174421684e302cf02f428c412f83d6474207bc311026e22fc8c040c1804601d401c89e30145026e26f8202804700e40118af1165a2ccc8be95bc80e70b84241809b0bd6168a011d3a700462bdc0a280730f6e0612039cb1d009728b43fd8cdb00571fcc5854023a74e00ac0a28573004500ae01c8afd0e3235ec9bd40238ffa27442a88cfd17d647240118989003e00aa011c7cd004500ae03987fc80471f2c32486470056008a01cc1810182012c03a80390106190c048808b056a022c07b83191e0e241c28288ca81ef143c283895e8183012c03a80390122022c02c82b504160604041864301aa1e3410480c109c6138407b812f03c60d4c0b381eb031e174414041678ba6448a07bc78d01aa082406084dd09c2138c321850b014a35dc06180c50e4a1c8c12e82071162482410e8915150a0ce40c480f68183190c0b6961b02ce232c8e69179127e26542e889870e4a02f49598c1f03c603020c7c4e30792080412d851b18d255120b9c5d3060d05be0f5918a82cf174c18d41319b0e376c7f782a90851012e01c804b165a1454098820b166d04c65978af102ce52f40c08a2102621fea0b3c167198a05120b3c78d14422bc4597805116521fe4098c9d1231e2cc44eb8be1139e31b46768beb23922e7406387c7258e2c12074c7f913ae) (q (ReplayFast.packedGroup 6 0x4e9c3c6801f004500ae2bd84ef052a09bc14c837d00e20af200fc0cf041203540528109013a0be410f811d0ef2096414287b3043a027c71d81eb2d9a039400f84eb0a260d1c48082d707ae249c5f5882f24c61c8c12d401f8af603e2008c01f002228b457b8b5300a22d5c3fd89d113ae276c5f58cfd17c2221c8a1802b000606749318281054209744698059163a20bc0c98065167613949c181a924d60c5c10181df27120b4c0cb812080cb007c0088b5300a22d5c3fd89db110e2bdc4e88beb228628b40158003033a498c12e8059163a20bc0c989cf173a33f401184ef0af6325c2ff855b01ca2c2c653843b067a3c6c632821b03bd016601580030022007c5a9805116ae1fec4e88825078a46e459d8a2d139e33044eb8be11616329c2cc825280a3082c015404f84ea0a5413682bc80972fac418882f094624d467e89cf13b6336c6368cc1110e1e1c8538f651c620c44175894b12de25c44668727009e073414385d5035627142b884008057004457b93a7163a012c5ad402583aa0d3441c8338803725ac621806b0351004600f80230022000c00b801b00561fec4e8898917d633f46249263282a4724054882f11ce1c8c1408059004a2d042bd84c506ce014202cc1e918b604bc18b405193c60e32015c20b0021006e105802a8023007c008823700361fec4e88989189200aca0a8b6d00b24e9c2d5402b8ff627445f58e828037004400f80230a064e9c01587fb13a226245f58cfd1892472400d8b01105e20c43918051074e3edc58a40518ff627445f5882f0e46190c4c491c919fa08dc93180a90502239c0128b450af613140f1851312d60be458a40258ff6275c5f089d10c8613948e3896b05f206a42238f55111e088200dc7fb139e31b44e8878d046e014413a829500b2463c590826f025a02d415d801b0bc20a6c13e883f001a07fc01240598ff6273c63689d717c227445f591c913b6221c30a864319da211c032806f1206101473640518ff6273c63689d717c2190c676884713a23fa45f591c9173a031457792630f8e4b1c581402ba74e007c5b18e8b003e2be458f8a310046140c5f591c9105e20c4391802b074e058c3bc8b0c8057007c57c8b1f14621e340118051167a15ec5f591c9146220bc39192630542232405489af0502097467e92171b1224d44c487fb098a273c4ed8cdb03c631b444387870a2618541da896b20ca0bf40d485e9005501465f591c9105e1c8c93182a1119202a44d7828104ba33f490b8d89126a1794272896b05fa06a4015c7fb20ba273c0348c6d0282172c23d85a28023016400f80230a061fec4e889cf13122fac67e8cc1189247240088b6315d6190c0f49127183a20c426283172bba15942bd87cf074e2d1461b80e88023016400f87fb13a22fac8e489891892273c63689d717c233f400886e10046140c02880732382211c7f48ae703d24e9c2d58831018a00aa039d1c916be2b8c38c8e9103d2449caee83a704b60b1c0394051803e1fec4e88beb2392262462489db110e273c63689d717c2008c9d380eb00a2048c56c80c70c2a0192091c57b024501463218ced108e1e345f591c902da07a409185650b1209a40328051163208f456240518c8601420b6cbeb23922b7456c8f6510621f1c17582132ad1048e67e8beb1312093a075cb1f15c603ac41840598022007c0118a1516024c7457c8ad50ff627444eb89cf13123fa45f08c6d21e6211c414805915e622142bd93a715de031414a8299057a14ac0ba40c58ff6273c63680932716096a02ccb010ff6275c5f089cf18da33b456a89d1131243cc50a93a715de3d943e38de300a9004600892c2803f016400f80c50ff620843b9865d0416008c4e889cf17d62e74417870925be0bcc96091690032432c1d682111616329c19c40c580b2007c5be80c516ad0166a0a801f0046005c00187fb13a22fac67e918f16fa2d943b982f3105e2d0490b84e512d60be4588401f803e0164a0a8b5a81db03b4159879481db0a244d78fb90df63e543af405980b2007c3c680ed00460a5413a920702b503b600f80c582da1fea04cc26f0245016600f87fb058e27444eb89cf17d626e463692632286067407681a1145a097412d816d00b22cec04c80c516390266011857b11fe08dc3c683d10132068c585873903730d143cd41a1a82a007a076c01f006206848be80ec8343007c0ce87fb13a22fac8a19263139e2e7463682c7145a2b8412d8b0b194e09548d382ea80b331b427285e50ada2a2402c419d8e3e1734738416d93a22fac3c6936281db1fec4e88beb2286498c4e78b9d18da275c4dc8989058e1c6474892f50b9a463c12e825b11fe01cc0d18795026e4b1c56b407392921fec4e8898925ea273c63689d7118a24d40f4924d2b3e3f843e587cd0b6601cc17540999052008c8ae92071052052432e92c106821bfc198838304e608b200fc09916b62db400f8023052a1fec4e88beb231e2da492180ec81330264011801f04ea0a543fd89d117d620bc9b1870902b709b40968123865618ca04cc123274e007c365802304ea00c414a826f025a1dac04c865d01da05b47de812780c20c3a04cc0230022360c2b2809905320524093409982b604a417c810b1d8620bc78c924113ce278404c8e3b031f31b41d98cfb107a33540c5853d074105b62bd816c824f) (ReplayFast.packedGroup 6 0x19c17481be80cf09bc36181f90576052c607405f86160032015c26f0d86195414c827b1a7200ac132805f02a204b417382970ec20d0a02fc6c30caa043416e402b8d8600ac32a8d3904f60a6413791b5001a0544096814d052e06fca5c8c0f2d9500ae13d826f0fde0a542bd8bcb0a59009e3f78275052a16243878531210a027c06b8e4a8003009c00080d5011608240418091274e033c015809709ba017612c80a4805700049d380cf01060824137801f0a720a6413d80e9019a044c002864b105e01744f4892713e6269430a883d10761b9c1da802a80bb2fac45088330dce171c1414001804e007c0008b63166e290458093a7164e017c5a28fab03e615a408d8f4f1b0627444eb89cf13b6171c2e98be11982221c02e8b690c961cac436914b12fa06a422380b12516062c62185f280bb1c2413786690f1a1b8432b805d064a03dc401827d001a09fc6f782a326e20eb454082c480bf017c4e8925480bf09ec14c826f17d620c42e382bb016a2da467e8b01162a057417c850b229500060138001142a2bc457c805f15e60e242b4811b13a2273c4ed8beb18da330444383211c4a4e9c5778e31027e360c6f18dee80bf00040138af1003e4e9c0748f4524aa273c636800f9bc620f2000c027003e4e9c000800f00be28c45ae8b1f165e2cf490085690236360c4e889cf19b61c5c5f5830d0c0a1e1a02fc6690f1a017c04a8067297a1ff2033c9d113ae273c4ed8cdb0aa22fac67e88a117c231b44438d23064220bc4188e310c2a128c038874d227e3e0c43682c111ea019a038c415167e200c038830d0776042c1584095943a2c640818b2109ba480408d864b0e9a313c4e889d7139e49845f58be118da330417d82fd064244fc0cd825b05ca33aa02fca21162e2ca45988ea113a2275c4e78beb19fa2f84636882f106244fc7b284a3074e058c18c82fb05fa04c2007d3a7004e003c5188b1f165e495466d87f31619003e00093a7004e017c92a8539001d01c65668803050e3c52007c9d117d60c844ed8887139e31b44eb8be1114233f466d96df00e220bc718861504661fb433f8069107212bc259864b227e21b400786ec80e3273c63696df13a22fac1908b9d13ae2f8450e8b031642529c17c824b124644fc8a583ef00e2096a02fc539162e54e4a3287fb20ba275c4e789db17c231b444392b31c62185433f4001a74e09bc013801f0cae1ca405a805d01d203dc0068001167a28c458f8b2f0ad2046c7a78cdb0b8e1e1c09683ad009754d403d4001803e4e9c07480270e520174137865701ee003415186e10cd21e3402594bd0ffa27444eb89cf13b615445f58be1110e348c19080f900be025407580011e9e20bc2e385d110061ee40d283ba800315446918b191582111426e830d24ca000207cc9d117d60c842a88d2319b6273ca5e872900ba09bc32b80f7001a0a8c05a86d106660aec0df827f048d012e3c68a21162e2ca40258ea081ef1d9c28440eb8e52017400682a301d5017e3fd86e1021627444e789db19b615445f58cfd18da221c691832101ee1fcc41788311c62185458384a310060c34242805e81ef27445f583210aa2348c66d89cf1632040c56c8b0310f206f2075c0b504de274466d855117d6348c075878710620eb42e3953500f60a3a075c26f16322b048fe89f90836171c88687d7051d012e02589d081d31ca402e80b50cae09bc14c827b0576053414b81bf04fa0d0c13981ff0eca4124333402b895e19fa013c01f004e0824041802b01d6025c0668113000a192c417935f13cd009e9d3801f0a0603a45b18a4116022c9c73687fb13a2275c4e789db17d633f45f08cc1110e20bc251802b01d62d145b4856d05aa0b3c38b83a700ee3edc02a87cf06b6009a074d3a7003e00ac3fd89d717c203ac0748af915e63d145028afa81d303ac074802b0ff6276465289d117d60a5413a826f0a0619a43c68121025252b407c80f7024503e65ae8acb15c644fc418882f09460e9c0b1937c81ef273c63689d717c2274495f80f90432085407b864b0e9a050c6c392db039503de07b89d082471fec4ec8ca5025252b44ed8887139e31b44eb8be113a233f458c8b3d167e2b7456295571c6218546c3938922761e5a090c7ef1e1a027a07cc9d717c227446ed80f780962c82075c29504ea04b43f786570e521d941aa832681d30a5413a826f0fde031c01581290ffa273c636806501d205ac60740e98da20a5413a812d04de1fbc19f80a905ea178414d8153107600341b9873905c5031e3f7870f013e02a63688300813f1fbc85a409d90da3eec12d407386120a2c841407187920874675406b84360472034cafb2b921e1c59040658da21ca403282f503fd019636887ef0e523bc418080d280871b44607822f0602010a02cc4ef0fde15fc0c38a7d2dad007e1058009802208240458075274e033c00480a30e322e640b789e713d227844f6898b121638ec4dc8c6d110e03dc0528109035a00f41ec815f048900269d38011019e0824045807501aa007c34d80a50212027417c811d0ef20a1406d87b3131638ec36581e3007a016408980cd026a19cc8c786b3124e0ff4004405981aa17b408e401f80224e9c0678209011601d406a80830c86007c04b80a502120be412c828509ce38ec71b95e70e3501463d58636803f004404180750116)))) (q (q (ReplayFast.packedGroup 6 0x8245938b45162a2bac5698b690ffa3d3c07782f919b227442e6906310de02dc102400f808a003a00dd3a7003e00143f7800d0d86195434d80010cd21e340f8822f02ae17740638129034e00541048b01164e2d1458a8ad302561ff47a784e501de0be45b489d1139e17346c18491022a21bc5ce8cc10e2e4b4410b40158252069c00a80610115005609481a7134227444e78cdb17d631b40718039227e027406580c11631003e00a81b1001d005636186550ed61fbc2c49329036a303c608937117d20a4414f80d30492027a007c07d0fde1b0c022800f1a4e0902007c5890fde1b0c32a8c11002a067c0e9400d803e00149d3800f001a006c0928021034e0294084808b0412033c044809105f21af2010c01f000a00049d3800f001a006c09287fd13a2336c5f592b915e2017c59b401b8c0201f436183290caa160c0d880fd06920c742b087d72812018c02281cf02663e9c54e817700a218e2006c01f0d860ca432a876b001a18c480e85a91a0246d413581ff0036303c0a3843307361f4c82c401b8d8619548ca803a801f1b0c3f784ef0af638b400786010aba064407f801503f64e8c01940158fde1b0c32a90850056109a007c6c30af638b43f78329001a16a40078c0f0e5e0344019400f8caa46d43f7835c800b000400f800f0116082404193a7019e001400a80d5019e022c104809709ca017200ac6570106035400a809109be017200ac0d50fde15ec052806b005a036c2ee822e800b020c06a80cd02260014325882f13d227844d28c6d0dd23c3c37381591f063fbc153847f0b2a0bbc0d4899e801f000400f86690f1a4e9c007801b002a52f401087fd1e9e27442e4885100b22cda00dcb0115f2009c57940158cd21e3400a8b6314822c9c5a284e5088a15b474e8e6d1b0627444eb89cf13b617342e78beb19fa2f846608887186e36042f3804305de0c4403782eb04ba26bc43684850035010e16a888f090a200a00ac78d008601945188b3d02e21ff47a78d83139e173c00a80c110d9019602185030cd21e3402c8065025101663fe8f4f1b0627444eb89cf13b2276c02c85cd0b9e33f44a18c6d194a221c86f91a51c62024c49b895104b61354143809503990196021810b0ff601664e889cf13b62fac67e8c6d110e498c418882f0466056471880930b9a23341bd825a80872c7c0138b18804b2d1459b8569006d00860818d5b162d003e9d38001003e14e40108001001e00943db8af0806f17247a74025801e4e9c02c8000801f4e9c00f87ef0af6003c57c8de30ff6273c6368fef107a2bec39c86570e5220a40d781b70169003e9d38037001e15ec00f87ef0a724e9c00086690f1a009405687fb13a2273c66d8beb19fa31b493191a5008620c44178e310466171c2e681650fe647d44018ad70166079418f40438ff6273c5ce8c6d13ae2314022817b16062b6443c821b017e1a5454281b301ca3da45604025801e15ec300807f274e000400f8043003e1b443f78539004a01942bc8f4f1b06171c38480e123ea02a40e2952f0ac1003e29c93a70002007c00780218ff639b44e885c70b9233f459b87ef0af647d4059815c801f4e9c00080210ff627445f58f8f0ff6273c636801f014e55540074021a74e008401bca31163e1fec66d95ad0509008603893a70002007c3c680b10ff627444eb89cf13b22fac67e894318da329493191a500420494a5689a915b6019c58b81111c62056401b85cd27120c4421f854280431fec4e78c6d13a233f466d80a7004238c411981652b920a12053c57b0fde1ca44148765014e06bc05ac03326e2098406840b1821602c45f6806681630c8c13f80a700421fec73689d1139e173467e8c6d046638c4062402195b22c0c59080210ff5029e32b8765036d01c69d3800100e228c458f80a7159615e4ad687fd19b60a12053c01f0086020659786191ab501c69d38001003e19a43c68071010204943fe89d113ae273c4ec89db17d633f44a18c6d194a221c8d294ad13522b0c58b8111047a20bc71885cd05d6031449b895107760a1c26a809582320c7a040c071003e1fbc2bd802500ca1fbc36885390af239b46c185c70e1203848fa830126d60344a11822e80cb283455f89170059009600f8a1d15822c0c402857905f227444eb89cf13b201dc2cc8be118da2e7465291a5017e4b1c17782af11a605f4073802500ca5b62038c01f008601663db8cdd00bd010e2c186d10fde13bc06380590bba10c40214067962e288456d80a71cda27444e789db0b9a33f463688871c62056406480c480bf2c5c51087f3160900ae3f785dd1821009e2b68d1f1c39000600f800100be0354045820900564e9c0138061812e033c044876d0149017e00f80010056009c02f812900ce1ff4739812c80bf00ac361876b00ce018414a8297037e017c607807101620032033c6c300f609d46b1806680c31dac040802b0d860a6c0304027a74e00ac13786c3004e025403e82a302a2019c096814d052e52e430640678666019a04ac0270d861dac02f8071001a02540408297037e303c058c2df0f8218bc3e140958b5201ea040c76b0caa1b0c00693a7005609bc03081270d86303c12b82df075501c601586c30102135c14d806700c206fc149923680cf19543eb861280c309bc32a80610579017e3b586c30666017c36184d70536) (ReplayFast.packedGroup 6 0x1344448804108d5007e0028013011a4e9c06780010146020c05282f90006005404b84e5003601d43f780d5028a450c417883124c61c2400e871f0cae0a0412d88dd088a007c326864f06a603c40158f1b120e2e74660845b0bc61532015c1dd03de021c348401f91aa582449480728037190c90d40158026023400280a505f2020c00080a3274e033c06a81450006005401b801d019a04f4417864b0e76279c46a8f731c6e012427682d10d320a941a588f8802b004c0468005014a0be4041800101464e9c06780d5028a000c03a8c970c861c645cc80e513ce27a471d8e3723a223544dc96cd03c613b4275901306d608ea002c005274e051400980030102004c0468015000a4e9c0a280110cd2000c00d9391033a39b44e889d7139e276c2e485cf17d633f44dc8be1173a221c5108b05228620bc78d81e105f201cc0238599040a086c686401b800a004c9d38145003d0016009808d00362c3417c8005002a4e9c0a280110fde000c0008d6b033a39b47ad81f700ee27442e381dd01662fac4178fad22a61c245ae8b3d0cae21cc34880870055006e0028013011a00549d38145002219a40019391033a39b44e889d713b6173c5f58cfd13722f844439143105e08cc12e828100e6233c00d80330b320c5c02382d3040a0f7c0cb93890355011e0ef818280671f3417c81a92c721a8a00dd3a7028a0044009808d002a00149c889d119fa2fac417870900f208cc4ed88871cda000c0ce914300e63eb44eb8be11372173c4128669006e011c58786411eb632f40c14005802602340008b1105f228e45af8015274e051400887ef0cd2000c6b58e6d03ee01dc4e885c70b9a02cc5f5882f0036454c4018005168100569d38145002602340018001163e2c8c50e8b030ff60be40ce89d100ee2fac8a1828100662c5c2b9801480674e9c58f800116462c0c0a287fb13a22284009808d13ae2f845f59143143a0be403b8003033a096c47a804d1642004401b8032809b1cec38686e92c8a1a641334033802602349d380011646051458f8b0305f2000c50e8033163100de27785ff05b50086599802f006d007e00180010f6e2cca009c001274e004c06a808b019e028c041820902021d0c0a280a502120be412c8779023a098c41e832f0f66142c10880cd1826171c0ee80910112015c02e401380024e9c0a280110cd2004c5808b6316da29045938b1527220be44e889d7139e276c08a8e6d1eb601dc5f589b917c22e744439143105e075c38f80730502097434c88dd062207bc10d810723c1004e9d38145000201b4009806b009a2c7c581909f162e007c3fd82f907d248040b98020809b01ac00993a7028a01b40088669009a28c45978b0d2b5a0be43f987792536242c71d8cdb017a0624b6687fd031e2492026d3a7028a1d0c9c8804d191e01bc82e8e6d13a2275c1d983b50ba2174c5f58cfd13722f8450c828104ba0fbc41788dd08de1a8c8f08195239d007e9d38145163e2c0c58b8061003d004e9d3814500da140c035807d002601bc5188b0d0fe6336c0b887fc802701f49d3814500022c7c58c8b03213e004c3fd89d7139e2f841b6407d80d6140c9d3814500da15ec03e806f14622c3466e87f280df4e9c0a29391009a323c73689d113ae273c4ed83b317d62f8463688871432118c037406ba74e05140008a3919ba01aa03ed3a7028a01b400080df163e2c8c581909f0026023c82e95c900ca178414a95f1009d01ce610819302c20972038c3bb050e0bac78a8ef480df18548c98743018a01bc1d382d32ad101be06283a700ee1f3417d86a519da2292036d3a700022be46f18c8f15f901ae9d380010309019e4148f3080bb034c04f400f801e017201fc97513b232944e88beb0ae2450c01f883102c2058c107403f939e31b4665803f00ce01ac12e89cf18da275c4628137062220f48ab811680d71ff44ec8ca50bde02aa032c2f90ff601dc4e889cf17d633f46368b9d228608cc03240678e3e134c738849f0e09019699a92c70071018e2c1832d0d8e0d2418e87d7281101862e484df0ff60b1c4e889cf0aa22fac6368b9d10ee009c99a92c70621017e061817f04bd017614c8001052a1fbc1c19152801f09ec32a87ef0afe09bc78694f902d2003c15c837080b31fbc00184e5104a20dc34d82370d8e0b0c0f88709051a03b41fb84910ec5014659f804390420d3a01dd2c1045500e6163819d04e100368a180270c2e04dc00640338ada21cc16487fe805b179c079856d204500ae7ad81df105d00863fd89d117d6450c4e78c6d13ae26e467e802a803f323c3a1905d031a1fec4e88beb2286273c63689d717c226e467e86170642008417c83b9209a19fc00f821b109100ae17c904d003d008650c8021004f450c30b832104b900860c6891f12fe01b41de401f8e864cd4006401ba2823d6a00ac5c9214a026a007c7ef21562232006c25d0df606e2000c1810001001632588728003082c000800d001e4e9c0028209164e2d1459b8b15257232dc9734005a74e003c0068001000a024404b81091cf100169d3800f001a0014000869b003e19a400a94bd1ab500561c38af116522c5c5108b0500be0be42f2811d0d660ecc4858cfb03924104497400f801a007c00286c30caa1a6c000878d0fde4e9c00d8073015a003c00a815729a900560428129002a)) (q (ReplayFast.packedGroup 6 0x19543f7800d00021c2400c801c801f001c00587ef000a002410488250caa022c05282f90d8e0b0c0f88709179649042d68686801b2094277857b0bfe53e4228855a8017001c04580a505f2001400482090006000405193a7019e008c03a8719173249044f389e113da02cc4858e3b110e3c6c0f18825001a025c272816711aa1dcc8ae8647047e002c42a83ad1f320f5cb6684a5059604e2006c007274e033c0458001014601d45c680db00460024104800509de325c2bd85ff02920bcc9d7855b01fa1ac435a80b901b9002e30f861b0a5d002641b8001000e028c9d380cf01160354002869b014a042400482f90ef20a14334890b1c760624493892517d631b441788312286464c66a91a70e3e058c13840078302001c00093a7002e2c0457e8aef142a1fec4e789db18da221c8c9800d15aa0b4c0058af31eca332c15788d31bc600fc02a894c80174e9c0038aef00022bf40068ad505a6005c58087fb139e31b48c989db110e285429c8de300aa487466a883f07ba0efc005400d8002001c57e801716024e9c57787fb139e31b48c98cdb000a00c432a8a15001a2bcc7b28ccb0622378c071883d107e1e8c39c83e50bc22bc40338229009e4d6c0a7400d800a001c00093a7002e00c43638afd16022bbc3fd89cf18da464c4ed8887142a14e46f1883d00aa487466a883f0e72041407d8351278a05ec005c0390cfd001e0008007001e002c0068013274e051400880050ff639b44e88beb105e3eb43848015000617240218b30802b001c00093a7028a1fec4e88beb105e1c2467e8e6d0b8e0034005800f000a004432a80df166e009458a94ab04de0be404c832b2cc60a8c0d8832522e618ea009c02101e90036005800f001a0054009400b8036002c002800f274e051400887fb1cda27445f5882f1f5a1c2400f80030b922cc43b992c10051007e38485c7000a000459b94ab0b9220a401d401b8016001c9d38145002219a4002869b00021fec736801513a2276c2e3827b17d633f4443882f04660624384815b29c5002e00793a7028a0004599800b16da000c1c78d5a801f006c41280050006007c00793a7028a00443f7800700021fec736819d13a2273c4ed85cf17d633f46608887105e450c7d682330e120a8412e805100320b0c46984e515ca538c16993f70ada0be408a83df047606ac07792d08037007c00d800f274e05140088503000e19a45208b45162a3a742b682f91cda01dc7ad89cf022a4cbc6c18b9d0e3e0e9c439836f0386085a00fc01b001e4e9c0a28011000a001c0008a3916da2c445a0800305f213942b687fd1e9e360c4e889cf022a17342e7870917d633f44b58b9d1982006478d848503862d9432887628037002c9d38145000a1fec736801513a2336c2e3827517d633f44178fad04661c240ad8068801f4e9c0a280110fde0014277800f003e006c27793a7028a00443f78b150af60be41ba8e6c803f00dc0ec828c8037006c007400b906e001c9d38145002219a4002869b000228e4ad78b11050a0be43bc811d121638ec66d800b125e5b3401e87fd124a043c0c7401b906e001c9d3814500021fec00a8cdb015d003e9d381450022003c002401990420c5200ac007274e05143fd8e6d13a2273c4ed85cf17d633f46368887228608cc30a91930071003600393a7028a000451c8b33168200bc08d81f31e9e360c4e889cf13b6336c2e98cfd18da0c3444382850c2a0032009c003274e051400087fb13a22fac00380131f5a450c736882f09461c2467e823313b6221c4e78c6d13ae26e42e38cdb002200141428615075a00540138683026e0c3445f80a123c2056c56e822900f50056598809902b60544025401380024e9c00381451cda1fec4e88beb105e128c67e823313b6221c4e78c6d19b62db45998b41005e0c3414286150ba6003634183b500e1001e00093a7164600140a280110caa1fec4e88beb000e2c0c0068e0900ca20cc6d58b270e122c8427a82790ee600640d7811f1f3100369d38b03028a00043fd89d117d62c8c50e8007162e009c46789d9194a273c5ce8c6d13ae26e466d801300ee00140018b27266a4b1c19b800d026e0c4458c8345094a09ec8f487090e1a017c0348ac125820d22003d3a7028a00043fd89d116462fac8a189cf19822e744eb89b9002601dc50e8011000a00540ce805304b609744d88b0302aa0194593801b16323b0c272802d00b22b640038b210e1a0362003c011000a1fec4e78cc1173a275c4dc869b0dc20c54384800703b63ee43af401ba74e000459180370d1100569d381450022001400087fb13a22c8c5f59143139e2e74636801300ee28740018b2716064cd4963800f16323b0c665831104ba1c7c6c14013a74e0be4581400580024e9c0098003011a051400280d5019e028c04180a505f2005401180910cd24ae42e48e3d13ce27a44f68df31d7219343278e3b1372221c05e834706d6236400d864f005607bc126801f00b500ae90e8e99003f1d1411d401b8e3e1c8410340158026023400280a505f2020c00080a3274e033c06a81450006005404b84e5003601d43f7801f13ce27a44858e3b128238dc46a89b91e3607840eb92950c82193432784450ed200ac0cc82ef027223742348a8503de1a7474c402b83ba01d404180a30e121c7c3908697005602ec20d88df1a92) (q (ReplayFast.packedGroup 3 0x172411b800b07fe534a005c0070116029417c93a700120824001800d0122172475c80051c7a070c06792b913ce38ec04b92951be602f406189ed110e05cc005866901aa0dac1a388cf11b206ac6da81ee800b001c0068091011600049d380a5019e002410480030b9237cc061808901664ae44f688870016028c00285ff0b0605e403180db015a01141698b8502750036002800b0caa19a4003808b014a0be400482090006000405193a7019e03543f7800d012e139400780db05a60044417924100b6279c4f489ed121638ec46a89b9110e3c6c90f92950386148c1ef84ab09a6057c10b4011800a001c00482090016) (ReplayFast.packedGroup 2 0x98a81810002001c05193a7019e022c06a80090412000c05282f9001a024426f92b90b9205cc4f389e113da37cc75c8e3b1262221c06180bd000a025c94a800b01b60b4c1ef81ab119a234446188750069002e00380090412000c00680910116029417c80051c7a025c95c89e712b6))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398580 : (runProg 6 (evenMask 217) (s2398580,get4 s2398580 0) p2398580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h36 h52 h58 h59 h61 h62 h64 h91 h93 h94 h100 h102 h112 h123 h126
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u29 := (R u93 Z1428 93)
  have u30 := (R u94 Z1481 94)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2398580 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z3078 u52 52) u58 58) u64 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z884,Z3897,Z884,Z884⟩,(R u1 Z1653 1),(R u112 Z2415 112)⟩,⟨⟨(R u71 Z313 71),Z3333,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1060 6),Z3978,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1874 u5 5),Z2578⟩,⟨⟨(R Z521 u91 91),Z3547,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u57 Z1232 57),Z4062,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z2112,Z2749⟩,⟨⟨(R u7 Z695 7),Z3756,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1423 u91 91),(R u112 Z2255 112),Z2853⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u121 Z3142 121),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z919,Z3917,Z919,Z919⟩,Z1698,(R u112 Z2468 112)⟩,⟨⟨(R u1 Z382 1),Z3384,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1118 7),Z3998,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1924 6),Z2613⟩,⟨⟨Z551,Z3610,Z551,Z551⟩,⟨Z1297,Z4097,Z1297,Z1297⟩,Z2154,(R u62 Z2768 62)⟩,⟨⟨(R u71 Z732 71),Z3803,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u94 (R u93 Z1510 93) 94),(R Z2301 u61 61),Z2887⟩⟩,⟨⟨⟨Z162,(R (R Z3236 u59 59) u64 64),Z162,Z162⟩,⟨Z972,Z3937,Z972,Z972⟩,(R u36 Z1751 36),Z2488⟩,⟨⟨Z434,Z3439,Z434,Z434⟩,⟨(R u71 Z1156 71),Z4019,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u71 Z1997 71),(R Z2646 u123 123)⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3654,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,⟨Z1375,Z4128,Z1375,Z1375⟩,Z2185,Z2810⟩,⟨⟨(R u1 Z800 1),Z3833,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u93 Z1562 93),Z2326,Z2907⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u112 Z3300 112),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1002,Z3958,Z1002,Z1002⟩,(R u36 Z1804 36),(R u121 Z2529 121)⟩,⟨⟨Z472,Z3498,Z472,Z472⟩,⟨Z1194,Z4041,Z1194,Z1194⟩,(R u57 Z2072 57),Z2700⟩,⟨⟨(R u6 Z648 6),Z3715,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1391,Z4155,Z1391,Z1391⟩,(R Z2221 u123 123),Z2833⟩,⟨⟨Z849,Z3873,Z849,Z849⟩,(R u94 Z1614 94),Z2382,(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3092,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z894,Z3901,Z894,Z894⟩,(R u65 Z1673 65),Z2420⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3341,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1086 70),Z3982,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1890,Z2582⟩,⟨⟨(R Z526 u91 91),Z3564,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u121 Z1252 121),(R Z4068 u91 91),(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z2122,Z2753⟩,⟨⟨(R u7 Z703 7),Z3776,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u94 (R u93 Z1456 93) 94),(R u112 Z2262 112),Z2857⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u121 (R u93 Z3149 93) 121),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z928,Z3921,Z928,Z928⟩,(R u36 Z1705 36),(R u112 Z2472 112)⟩,⟨⟨(R u65 Z405 65),Z3390,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1127 7),Z4004,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u7 Z1967 7),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z556,Z3616,Z556,Z556⟩,⟨Z1309,Z4113,Z1309,Z1309⟩,Z2161,Z2780⟩,⟨⟨Z751,Z3817,Z751,Z751⟩,(R u94 Z1519 94),Z2305,Z2891⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3247,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z976 u52 52),Z3942,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1763,(R u57 Z2497 57)⟩,⟨⟨Z443,Z3446,Z443,Z443⟩,⟨Z1170,Z4025,Z1170,Z1170⟩,(R u71 Z2003 71),Z2678⟩,⟨⟨Z613,Z3661,Z613,Z613⟩,⟨Z1379,Z4134,Z1379,Z1379⟩,(R Z2194 u59 59),Z2814⟩,⟨⟨(R u1 Z808 1),Z3840,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1570,(R u62 Z2335 62),Z2911⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u112 Z3310 112),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R (R Z1028 u5 5) u29 29),Z3962,(R (R Z1028 u5 5) u29 29),(R (R Z1028 u5 5) u29 29)⟩,(R u36 Z1821 36),Z2541⟩,⟨⟨Z478,Z3508,Z478,Z478⟩,⟨Z1202,Z4045,Z1202,Z1202⟩,(R u57 Z2080 57),(R Z2722 u61 61)⟩,⟨⟨(R u70 Z664 70),Z3721,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1395,Z4161,Z1395,Z1395⟩,Z2226,Z2837⟩,⟨⟨Z860,Z3877,Z860,Z860⟩,Z1622,Z2396,(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3096,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z898,Z3905,Z898,Z898⟩,(R u65 Z1681 65),Z2425⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3357,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1095 70),(R Z3986 u91 91),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R Z1901 u69 69) u102 102),Z2589⟩,⟨⟨Z532,Z3570,Z532,Z532⟩,⟨Z1271,(R Z4073 u91 91),Z1271,Z1271⟩,Z2135,(R u62 Z2758 62)⟩,⟨⟨(R u71 Z717 71),Z3783,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u94 (R u93 Z1462 93) 94),Z2276,Z2863⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z948 u91 91),Z3927,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1727,(R u112 Z2476 112)⟩,⟨⟨Z417,Z3424,Z417,Z417⟩,⟨(R u71 Z1142 71),Z4008,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u7 Z1974 7),Z2626⟩,⟨⟨Z574,Z3620,Z574,Z574⟩,⟨Z1333,Z4118,Z1333,Z1333⟩,Z2166,(R (R Z2800 u102 102) u126 126)⟩,⟨⟨(R u112 Z772 112),Z3825,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1540,Z2311,Z2898⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3260 u123 123),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z983,Z3946,Z983,Z983⟩,Z1786,(R u57 Z2505 57)⟩,⟨⟨Z454,Z3471,Z454,Z454⟩,⟨Z1178,Z4029,Z1178,Z1178⟩,(R u36 Z2017 36),Z2686⟩,⟨⟨(R u93 Z622 93),Z3689,(R u93 Z622 93),(R u93 Z622 93)⟩,⟨Z1383,Z4139,Z1383,Z1383⟩,Z2201,Z2819⟩,⟨⟨(R u65 Z824 65),Z3859,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1587,(R u62 Z2346 62),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3319,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1037,Z3968,Z1037,Z1037⟩,(R (R u36 Z1825 36) u52 52),Z2560⟩,⟨⟨Z490,Z3514,Z490,Z490⟩,⟨Z1212,Z4052,Z1212,Z1212⟩,(R u121 Z2096 121),Z2729⟩,⟨⟨(R u94 (R u70 Z673 70) 94),Z3735,(R u94 (R u70 Z673 70) 94),(R u94 (R u70 Z673 70) 94)⟩,Z1415,Z2233,Z2841⟩,⟨⟨Z870,Z3881,Z870,Z870⟩,(R u94 Z1629 94),(R Z2404 u48 48),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3100 u123 123),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z905,(R Z3909 u91 91),Z905,Z905⟩,Z1687,(R u112 Z2463 112)⟩,⟨⟨(R u1 Z370 1),Z3376,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1102 70),Z3994,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1918 6),Z2593⟩,⟨⟨Z538,Z3577,Z538,Z538⟩,⟨(R (R Z1292 u30 30) u58 58),Z4092,(R (R Z1292 u30 30) u58 58),(R (R Z1292 u30 30) u58 58)⟩,(R Z2142 u58 58),(R u62 Z2764 62)⟩,⟨⟨(R u71 Z726 71),Z3789,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u93 Z1471 93),Z2285,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3231,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z952,Z3931,Z952,Z952⟩,(R (R Z1745 u100 100) u102 102),(R u112 Z2484 112)⟩,⟨⟨Z425,Z3433,Z425,Z425⟩,⟨(R u71 Z1150 71),Z4014,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u71 Z1988 71),(R Z2642 u123 123)⟩,⟨⟨Z578,Z3642,Z578,Z578⟩,⟨(R Z1344 u59 59),Z4123,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2170,Z2806⟩,⟨⟨(R u112 Z784 112),Z3829,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1552,Z2320,Z2902⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u112 Z3296 112),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z998,(R Z3950 u91 91),Z998,Z998⟩,(R Z1797 u100 100),(R u121 Z2522 121)⟩,⟨⟨Z463,Z3488,Z463,Z463⟩,⟨Z1187,Z4035,Z1187,Z1187⟩,(R (R Z2060 u100 100) u102 102),(R Z2696 u100 100)⟩,⟨⟨(R u6 Z635 6),Z3708,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1387,Z4150,Z1387,Z1387⟩,Z2214,Z2824⟩,⟨⟨(R u65 Z835 65),Z3863,(R u65 Z835 65),(R u65 Z835 65)⟩,(R (R Z1610 u30 30) u64 64),(R u112 Z2359 112),(R u121 Z2934 121)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3325,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u93 Z1045 93),Z3972,(R u93 Z1045 93),(R u93 Z1045 93)⟩,Z1860,(R Z2566 u58 58)⟩,⟨⟨Z500,Z3521,Z500,Z500⟩,⟨(R u57 Z1220 57),Z4057,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u121 Z2104 121),Z2739⟩,⟨⟨(R u94 (R u70 Z679 70) 94),Z3743,(R u94 (R u70 Z679 70) 94),(R u94 (R u70 Z679 70) 94)⟩,Z1419,(R u36 Z2243 36),Z2846⟩,⟨⟨Z875,Z3885,Z875,Z875⟩,(R u1 Z1644 1),(R u112 Z2411 112),(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3089,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z886,Z3898,Z886,Z886⟩,(R u1 Z1659 1),(R u112 Z2416 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3335,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1069 6),Z3979,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1875 u5 5),Z2579⟩,⟨⟨Z522,Z3550,Z522,Z522⟩,⟨(R Z1237 u29 29),(R Z4064 u91 91),(R Z1237 u29 29),(R Z1237 u29 29)⟩,Z2117,Z2750⟩,⟨⟨(R u7 Z697 7),Z3757,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1424 u91 91),(R u112 Z2256 112),Z2854⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u121 Z3143 121),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z921,Z3918,Z921,Z921⟩,Z1699,(R u112 Z2469 112)⟩,⟨⟨(R u65 Z396 65),Z3385,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1120 7),Z4001,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1925 6),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z552,Z3613,Z552,Z552⟩,⟨Z1298,Z4098,Z1298,Z1298⟩,Z2155,(R u62 Z2770 62)⟩,⟨⟨Z735,Z3805,Z735,Z735⟩,(R u94 (R u93 Z1512 93) 94),(R Z2302 u61 61),Z2888⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z3237 u59 59) u61 61),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z973 u52 52),Z3938,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u36 Z1752 36),(R u57 Z2490 57)⟩,⟨⟨Z437,Z3441,Z437,Z437⟩,⟨Z1158,Z4021,Z1158,Z1158⟩,(R u71 Z1999 71),Z2674⟩,⟨⟨(R u93 Z609 93),Z3656,(R u93 Z609 93),(R u93 Z609 93)⟩,⟨Z1376,Z4129,Z1376,Z1376⟩,Z2188,Z2811⟩,⟨⟨(R u1 Z802 1),Z3835,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u93 Z1563 93),Z2327,Z2908⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u112 Z3307 112),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1003,Z3959,Z1003,Z1003⟩,(R u36 Z1810 36),(R u121 Z2531 121)⟩,⟨⟨Z473,Z3500,Z473,Z473⟩,⟨Z1196,Z4042,Z1196,Z1196⟩,(R u57 Z2074 57),Z2701⟩,⟨⟨(R u6 Z651 6),Z3716,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1392,Z4157,Z1392,Z1392⟩,(R Z2222 u123 123),Z2834⟩,⟨⟨Z854,Z3874,Z854,Z854⟩,Z1619,Z2393,(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3093,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z895,Z3902,Z895,Z895⟩,(R u65 Z1675 65),Z2421⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3351,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1089 70),Z3983,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1892,Z2583⟩,⟨⟨Z527,Z3566,Z527,Z527⟩,⟨(R u121 (R u93 Z1260 93) 121),(R Z4070 u91 91),(R u121 (R u93 Z1260 93) 121),(R u121 (R u93 Z1260 93) 121)⟩,Z2124,Z2754⟩,⟨⟨(R u7 Z704 7),Z3778,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u94 (R u93 Z1457 93) 94),Z2265,Z2858⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u121 (R u93 Z3150 93) 121),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z931,Z3922,Z931,Z931⟩,(R u36 Z1707 36),(R u112 Z2473 112)⟩,⟨⟨(R u65 Z408 65),Z3413,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1129 7),Z4005,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u7 Z1968 7),(R Z2620 u59 59)⟩,⟨⟨Z559,Z3617,Z559,Z559⟩,⟨Z1319,Z4114,Z1319,Z1319⟩,Z2163,Z2783⟩,⟨⟨(R Z761 u48 48),Z3818,(R Z761 u48 48),(R Z761 u48 48)⟩,(R (R u94 Z1533 94) u126 126),Z2306,Z2893⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3257,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z977 u52 52),Z3943,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1772,(R u57 Z2499 57)⟩,⟨⟨Z446,Z3456,Z446,Z446⟩,⟨Z1172,Z4026,Z1172,Z1172⟩,(R u71 Z2004 71),Z2680⟩,⟨⟨(R u93 Z616 93),Z3663,(R u93 Z616 93),(R u93 Z616 93)⟩,⟨Z1380,Z4135,Z1380,Z1380⟩,(R Z2195 u59 59),Z2815⟩,⟨⟨(R u1 Z809 1),Z3841,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u93 Z1575 93),Z2336,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z3312 u126 126),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u93 Z1032 93),Z3965,(R u93 Z1032 93),(R u93 Z1032 93)⟩,(R (R u36 Z1822 36) u52 52),Z2547⟩,⟨⟨Z480,Z3509,Z480,Z480⟩,⟨Z1204,Z4047,Z1204,Z1204⟩,(R u57 Z2081 57),(R Z2725 u61 61)⟩,⟨⟨(R u94 (R u70 Z667 70) 94),Z3722,(R u94 (R u70 Z667 70) 94),(R u94 (R u70 Z667 70) 94)⟩,⟨Z1412,Z4162,Z1412,Z1412⟩,Z2227,Z2838⟩,⟨⟨Z863,Z3878,Z863,Z863⟩,Z1623,Z2398,(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3097,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z900,Z3906,Z900,Z900⟩,(R u65 Z1682 65),Z2427⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3372,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u94 (R u70 Z1097 70) 94),Z3989,(R u94 (R u70 Z1097 70) 94),(R u94 (R u70 Z1097 70) 94)⟩,(R (R Z1902 u69 69) u102 102),Z2590⟩,⟨⟨Z533,Z3572,Z533,Z533⟩,⟨Z1277,(R Z4074 u91 91),Z1277,Z1277⟩,(R Z2138 u58 58),Z2760⟩,⟨⟨(R u71 Z720 71),Z3784,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u93 Z1465 93),Z2277,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u62 (R (R (R Z3183 u30 30) u58 58) u61 61) 62),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z949 u91 91),Z3928,(R Z949 u91 91),(R Z949 u91 91)⟩,(R (R Z1741 u100 100) u102 102),(R u112 Z2477 112)⟩,⟨⟨Z421,Z3425,Z421,Z421⟩,⟨(R u71 Z1144 71),Z4009,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u7 Z1976 7),Z2630⟩,⟨⟨Z575,Z3621,Z575,Z575⟩,⟨Z1334,Z4119,Z1334,Z1334⟩,Z2167,(R (R Z2803 u102 102) u126 126)⟩,⟨⟨(R u112 Z775 112),Z3826,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1541,Z2313,Z2899⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3262 u123 123),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z988,Z3947,Z988,Z988⟩,Z1789,(R u57 Z2506 57)⟩,⟨⟨Z457,Z3472,Z457,Z457⟩,⟨Z1181,Z4031,Z1181,Z1181⟩,(R u36 Z2023 36),Z2688⟩,⟨⟨(R u93 Z625 93),Z3690,(R u93 Z625 93),(R u93 Z625 93)⟩,⟨Z1384,Z4147,Z1384,Z1384⟩,Z2207,Z2820⟩,⟨⟨(R u65 Z826 65),Z3860,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1595,(R u62 Z2348 62),(R u121 Z2931 121)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3320,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u93 Z1039 93),Z3969,(R u93 Z1039 93),(R u93 Z1039 93)⟩,Z1852,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z493,Z3515,Z493,Z493⟩,⟨Z1213,Z4053,Z1213,Z1213⟩,(R u121 Z2098 121),Z2730⟩,⟨⟨(R u70 Z674 70),Z3737,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1416,(R u36 Z2237 36),Z2843⟩,⟨⟨Z871,Z3882,Z871,Z871⟩,Z1630,(R Z2406 u48 48),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3101 u123 123),Z35,Z35⟩,⟨Z907,(R Z3910 u91 91),Z907,Z907⟩,Z1693,(R u112 Z2464 112)⟩,⟨⟨(R u1 Z373 1),Z3378,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u94 (R u70 Z1103 70) 94),Z3995,(R u94 (R u70 Z1103 70) 94),(R u94 (R u70 Z1103 70) 94)⟩,(R u6 Z1920 6),Z2594⟩,⟨⟨Z540,Z3578,Z540,Z540⟩,⟨(R Z1293 u58 58),Z4093,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z2143 u58 58),Z2765⟩,⟨⟨(R u71 Z727 71),Z3791,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u93 Z1480 93),Z2287,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z956,Z3932,Z956,Z956⟩,Z1746,(R u112 Z2485 112)⟩,⟨⟨Z427,Z3434,Z427,Z427⟩,⟨(R u71 Z1152 71),Z4015,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u71 Z1991 71),Z2643⟩,⟨⟨Z579,Z3645,Z579,Z579⟩,⟨(R Z1345 u59 59),Z4125,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2175,Z2807⟩,⟨⟨Z786,Z3830,Z786,Z786⟩,Z1553,Z2323,Z2903⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3297,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z999,Z3953,Z999,Z999⟩,(R u36 Z1800 36),(R u121 Z2523 121)⟩,⟨⟨Z466,Z3489,Z466,Z466⟩,⟨Z1189,Z4037,Z1189,Z1189⟩,Z2064,(R Z2697 u100 100)⟩,⟨⟨(R u6 Z638 6),Z3710,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1388,Z4152,Z1388,Z1388⟩,(R Z2217 u123 123),Z2829⟩,⟨⟨Z840,Z3864,Z840,Z840⟩,(R (R Z1611 u30 30) u64 64),Z2362,(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3327,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u93 Z1048 93),Z3973,(R u93 Z1048 93),(R u93 Z1048 93)⟩,Z1863,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z504,Z3524,Z504,Z504⟩,⟨(R u57 Z1225 57),Z4058,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u121 Z2106 121),Z2742⟩,⟨⟨Z686,Z3746,Z686,Z686⟩,Z1420,(R u112 Z2250 112),Z2847⟩,⟨⟨Z878,Z3886,Z878,Z878⟩,(R u1 Z1647 1),(R u112 Z2412 112),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3090,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z889,Z3899,Z889,Z889⟩,Z1661,(R u112 Z2418 112)⟩,⟨⟨Z315,Z3337,Z315,Z315⟩,⟨(R u6 Z1073 6),Z3980,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1876 u5 5),Z2580⟩,⟨⟨(R Z524 u91 91),Z3555,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u121 (R u93 Z1249 93) 121),(R Z4066 u91 91),(R u121 (R u93 Z1249 93) 121),(R u121 (R u93 Z1249 93) 121)⟩,Z2118,Z2751⟩,⟨⟨(R u7 Z700 7),Z3763,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1426 u91 91),Z2259,Z2855⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u121 (R u93 Z3144 93) 121),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z924,Z3919,Z924,Z924⟩,Z1701,(R u112 Z2470 112)⟩,⟨⟨(R u65 Z399 65),Z3386,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1122 7),Z4002,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1958,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z553,Z3614,Z553,Z553⟩,⟨(R u94 Z1306 94),Z4099,(R u94 Z1306 94),(R u94 Z1306 94)⟩,Z2158,(R u62 Z2771 62)⟩,⟨⟨Z739,Z3806,Z739,Z739⟩,(R u94 (R u93 Z1513 93) 94),Z2303,Z2889⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3245,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z974 u52 52),Z3940,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u36 Z1754 36),(R u57 Z2493 57)⟩,⟨⟨Z440,Z3443,Z440,Z440⟩,⟨Z1163,Z4022,Z1163,Z1163⟩,(R u71 Z2000 71),Z2675⟩,⟨⟨Z610,Z3658,Z610,Z610⟩,⟨Z1377,Z4131,Z1377,Z1377⟩,(R Z2191 u59 59),Z2812⟩,⟨⟨(R u1 Z804 1),Z3837,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u93 Z1564 93),Z2328,Z2909⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3308,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1004,Z3960,Z1004,Z1004⟩,(R u36 Z1814 36),(R u121 Z2532 121)⟩,⟨⟨Z474,Z3501,Z474,Z474⟩,⟨Z1198,Z4043,Z1198,Z1198⟩,(R u57 Z2076 57),Z2703⟩,⟨⟨(R Z656 u30 30),Z3718,(R Z656 u30 30),(R Z656 u30 30)⟩,⟨Z1393,Z4158,Z1393,Z1393⟩,Z2223,Z2835⟩,⟨⟨Z856,Z3875,Z856,Z856⟩,Z1620,Z2394,(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3094,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z896,Z3903,Z896,Z896⟩,(R u65 Z1676 65),Z2422⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3352,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u94 (R u70 Z1091 70) 94),Z3984,(R u94 (R u70 Z1091 70) 94),(R u94 (R u70 Z1091 70) 94)⟩,Z1895,Z2586⟩,⟨⟨Z528,Z3568,Z528,Z528⟩,⟨(R u121 (R u93 Z1261 93) 121),(R Z4071 u91 91),(R u121 (R u93 Z1261 93) 121),(R u121 (R u93 Z1261 93) 121)⟩,Z2126,(R u62 Z2755 62)⟩,⟨⟨(R u7 Z706 7),Z3780,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u94 (R u93 Z1459 93) 94),(R u112 Z2268 112),Z2859⟩⟩,⟨⟨⟨Z88,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z88,Z88⟩,⟨Z937,Z3925,Z937,Z937⟩,Z1710,(R u112 Z2474 112)⟩,⟨⟨(R u65 Z409 65),Z3415,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1130 7),Z4006,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u7 Z1971 7),Z2621⟩,⟨⟨Z563,Z3618,Z563,Z563⟩,⟨Z1327,Z4116,Z1327,Z1327⟩,Z2164,Z2786⟩,⟨⟨(R Z763 u48 48),Z3823,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1534,Z2307,Z2896⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z3258 u123 123),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z979,Z3944,Z979,Z979⟩,Z1783,(R u57 Z2502 57)⟩,⟨⟨Z450,Z3469,Z450,Z450⟩,⟨Z1174,Z4027,Z1174,Z1174⟩,Z2005,Z2682⟩,⟨⟨(R u93 Z618 93),Z3665,(R u93 Z618 93),(R u93 Z618 93)⟩,⟨Z1381,Z4136,Z1381,Z1381⟩,(R Z2196 u59 59),Z2817⟩,⟨⟨Z814,Z3854,Z814,Z814⟩,(R u93 Z1576 93),(R u62 Z2337 62),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3317,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1034,Z3966,Z1034,Z1034⟩,(R (R u36 Z1823 36) u52 52),Z2548⟩,⟨⟨Z481,Z3510,Z481,Z481⟩,⟨Z1207,(R Z4048 u91 91),Z1207,Z1207⟩,(R u57 Z2083 57),(R Z2726 u61 61)⟩,⟨⟨(R u70 Z668 70),Z3724,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1413,Z4164,Z1413,Z1413⟩,(R u36 Z2231 36),Z2839⟩,⟨⟨Z866,Z3879,Z866,Z866⟩,(R u94 Z1625 94),Z2399,(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3098,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z902,Z3907,Z902,Z902⟩,(R u65 Z1684 65),Z2434⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3373,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1099 70),Z3990,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u6 Z1912 6),Z2591⟩,⟨⟨Z534,Z3574,Z534,Z534⟩,⟨(R Z1290 u30 30),(R Z4076 u91 91),(R Z1290 u30 30),(R Z1290 u30 30)⟩,(R Z2140 u58 58),(R u62 Z2761 62)⟩,⟨⟨(R u71 Z721 71),Z3786,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u93 Z1466 93),Z2278,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z950 u91 91),Z3929,(R Z950 u91 91),(R Z950 u91 91)⟩,(R (R Z1742 u100 100) u102 102),(R u112 Z2482 112)⟩,⟨⟨Z422,Z3427,Z422,Z422⟩,⟨(R u71 Z1146 71),Z4010,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u7 Z1977 7),Z2639⟩,⟨⟨Z576,Z3623,Z576,Z576⟩,⟨Z1336,Z4120,Z1336,Z1336⟩,Z2168,(R (R Z2804 u102 102) u126 126)⟩,⟨⟨(R u112 Z778 112),Z3827,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1543,Z2315,Z2900⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3263 u123 123),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z992,Z3948,Z992,Z992⟩,(R Z1794 u100 100),(R u121 Z2516 121)⟩,⟨⟨Z459,Z3477,Z459,Z459⟩,⟨Z1184,Z4032,Z1184,Z1184⟩,(R Z2035 u48 48),Z2691⟩,⟨⟨(R Z628 u69 69),Z3696,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1385,Z4148,Z1385,Z1385⟩,Z2209,Z2821⟩,⟨⟨(R u65 Z830 65),Z3861,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1608 u30 30),(R Z2351 u48 48),(R u121 Z2932 121)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3321,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u93 Z1041 93),Z3970,(R u93 Z1041 93),(R u93 Z1041 93)⟩,Z1854,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z495,Z3517,Z495,Z495⟩,⟨Z1215,Z4054,Z1215,Z1215⟩,(R u121 Z2100 121),Z2736⟩,⟨⟨(R u94 (R u70 Z676 70) 94),Z3739,(R u94 (R u70 Z676 70) 94),(R u94 (R u70 Z676 70) 94)⟩,Z1417,(R u36 Z2238 36),Z2844⟩,⟨⟨Z872,Z3883,Z872,Z872⟩,Z1638,(R u112 Z2409 112),(R Z2998 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3102 u123 123),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z913,Z3913,Z913,Z913⟩,(R u36 Z1695 36),(R u112 Z2466 112)⟩,⟨⟨(R u1 Z376 1),Z3380,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1110,Z3996,Z1110,Z1110⟩,(R u6 Z1921 6),Z2607⟩,⟨⟨Z549,Z3579,Z549,Z549⟩,⟨(R (R Z1294 u30 30) u58 58),Z4095,(R (R Z1294 u30 30) u58 58),(R (R Z1294 u30 30) u58 58)⟩,Z2145,Z2766⟩,⟨⟨(R u71 Z729 71),Z3792,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u94 (R u93 Z1508 93) 94),(R Z2297 u61 61),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z957,Z3933,Z957,Z957⟩,(R u36 Z1748 36),(R u112 Z2486 112)⟩,⟨⟨Z431,Z3436,Z431,Z431⟩,⟨(R u71 Z1153 71),Z4016,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u71 Z1993 71),(R Z2644 u123 123)⟩,⟨⟨Z580,Z3652,Z580,Z580⟩,⟨(R Z1346 u59 59),Z4126,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2177,Z2808⟩,⟨⟨Z792,Z3831,Z792,Z792⟩,(R Z1555 u29 29),Z2324,Z2904⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u112 Z3298 112),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1000,Z3954,Z1000,Z1000⟩,(R u36 Z1801 36),(R u121 Z2525 121)⟩,⟨⟨Z468,Z3491,Z468,Z468⟩,⟨Z1190,Z4038,Z1190,Z1190⟩,(R u57 Z2067 57),(R Z2698 u100 100)⟩,⟨⟨(R u6 Z642 6),Z3712,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1389,Z4153,Z1389,Z1389⟩,(R Z2219 u123 123),Z2830⟩,⟨⟨Z845,Z3866,Z845,Z845⟩,(R Z1612 u64 64),(R u112 Z2368 112),(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3328,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1053 u69 69),Z3974,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1866,Z2570⟩,⟨⟨Z507,Z3545,Z507,Z507⟩,⟨(R u57 Z1226 57),Z4059,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u121 Z2107 121),Z2747⟩,⟨⟨(R u7 Z691 7),Z3750,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1421,Z2252,Z2849⟩,⟨⟨Z880,Z3895,Z880,Z880⟩,(R u1 Z1649 1),(R u112 Z2413 112),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3091,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z892,Z3900,Z892,Z892⟩,(R u65 Z1670 65),Z2419⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3339,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1076 6),Z3981,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1889,Z2581⟩,⟨⟨(R Z525 u91 91),Z3563,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u121 Z1251 121),(R Z4067 u91 91),(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z2121,Z2752⟩,⟨⟨(R u7 Z701 7),Z3775,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u94 (R u93 Z1455 93) 94),(R u112 Z2261 112),Z2856⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u121 Z3148 121),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z925,Z3920,Z925,Z925⟩,(R u36 Z1704 36),(R u112 Z2471 112)⟩,⟨⟨(R u65 Z402 65),Z3388,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1124 7),Z4003,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u7 Z1965 7),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z554,Z3615,Z554,Z554⟩,⟨(R u94 Z1307 94),Z4101,(R u94 Z1307 94),(R u94 Z1307 94)⟩,Z2160,Z2776⟩,⟨⟨Z745,Z3811,Z745,Z745⟩,(R u94 Z1518 94),Z2304,Z2890⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3246,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z975 u52 52),Z3941,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1760,(R u57 Z2496 57)⟩,⟨⟨Z442,Z3445,Z442,Z442⟩,⟨Z1168,Z4023,Z1168,Z1168⟩,(R u71 Z2002 71),Z2677⟩,⟨⟨(R u93 Z612 93),Z3660,(R u93 Z612 93),(R u93 Z612 93)⟩,⟨Z1378,Z4133,Z1378,Z1378⟩,(R Z2193 u59 59),Z2813⟩,⟨⟨(R u1 Z806 1),Z3839,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1569,Z2329,Z2910⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u112 Z3309 112),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R (R Z1025 u5 5) u29 29),Z3961,(R (R Z1025 u5 5) u29 29),(R (R Z1025 u5 5) u29 29)⟩,(R (R u36 Z1820 36) u52 52),Z2537⟩,⟨⟨Z477,Z3505,Z477,Z477⟩,⟨Z1200,Z4044,Z1200,Z1200⟩,(R u57 Z2078 57),(R Z2721 u61 61)⟩,⟨⟨(R u70 Z661 70),Z3719,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1394,Z4159,Z1394,Z1394⟩,(R u36 Z2225 36),Z2836⟩,⟨⟨Z858,Z3876,Z858,Z858⟩,Z1621,Z2395,(R (R u121 Z2945 121) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3095,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z897,Z3904,Z897,Z897⟩,(R u65 Z1679 65),Z2424⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3353,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1093 70),(R Z3985 u91 91),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R Z1900 u69 69) u102 102),Z2588⟩,⟨⟨Z531,Z3569,Z531,Z531⟩,⟨Z1269,(R Z4072 u91 91),Z1269,Z1269⟩,Z2130,Z2756⟩,⟨⟨(R u71 Z714 71),Z3782,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u94 (R u93 Z1460 93) 94),(R Z2273 u100 100),Z2862⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z945 u91 91),Z3926,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1718,(R u112 Z2475 112)⟩,⟨⟨(R u65 Z412 65),Z3417,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1139 71),Z4007,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u7 Z1973 7),Z2623⟩,⟨⟨Z565,Z3619,Z565,Z565⟩,⟨Z1328,Z4117,Z1328,Z1328⟩,Z2165,Z2792⟩,⟨⟨(R u112 Z769 112),Z3824,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1539,Z2309,Z2897⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3259 u123 123),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z982,Z3945,Z982,Z982⟩,Z1784,(R u57 Z2503 57)⟩,⟨⟨Z451,Z3470,Z451,Z451⟩,⟨Z1176,Z4028,Z1176,Z1176⟩,Z2011,Z2684⟩,⟨⟨Z619,Z3670,Z619,Z619⟩,⟨Z1382,Z4137,Z1382,Z1382⟩,Z2198,Z2818⟩,⟨⟨(R u65 Z821 65),Z3858,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1585 u91 91),(R u62 Z2339 62),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3318,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u93 Z1035 93),Z3967,(R u93 Z1035 93),(R u93 Z1035 93)⟩,(R (R u36 Z1824 36) u52 52),Z2551⟩,⟨⟨Z484,Z3512,Z484,Z484⟩,⟨Z1210,Z4050,Z1210,Z1210⟩,(R u121 Z2093 121),Z2727⟩,⟨⟨(R u70 Z670 70),Z3733,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1414,Z4166,Z1414,Z1414⟩,(R u36 Z2232 36),Z2840⟩,⟨⟨Z868,Z3880,Z868,Z868⟩,(R u94 Z1626 94),Z2401,(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3099 u123 123),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z903,Z3908,Z903,Z903⟩,(R u65 Z1685 65),(R u112 Z2462 112)⟩,⟨⟨Z368,Z3375,Z368,Z368⟩,⟨(R u94 (R u70 Z1100 70) 94),Z3993,(R u94 (R u70 Z1100 70) 94),(R u94 (R u70 Z1100 70) 94)⟩,(R u6 Z1915 6),Z2592⟩,⟨⟨Z537,Z3575,Z537,Z537⟩,⟨(R (R Z1291 u30 30) u58 58),Z4091,(R (R Z1291 u30 30) u58 58),(R (R Z1291 u30 30) u58 58)⟩,(R Z2141 u58 58),(R u62 Z2762 62)⟩,⟨⟨(R u71 Z723 71),Z3787,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u93 Z1468 93),Z2281,(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3211,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z951,Z3930,Z951,Z951⟩,(R Z1744 u102 102),(R u112 Z2483 112)⟩,⟨⟨Z424,Z3432,Z424,Z424⟩,⟨(R u71 Z1148 71),Z4013,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u7 Z1978 7),(R Z2641 u123 123)⟩,⟨⟨Z577,Z3632,Z577,Z577⟩,⟨Z1339,Z4122,Z1339,Z1339⟩,Z2169,(R (R Z2805 u102 102) u126 126)⟩,⟨⟨(R u112 Z781 112),Z3828,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1544,Z2317,Z2901⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3295,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z995,(R Z3949 u91 91),Z995,Z995⟩,(R Z1795 u100 100),(R u121 Z2519 121)⟩,⟨⟨Z460,Z3486,Z460,Z460⟩,⟨Z1186,(R Z4033 u91 91),Z1186,Z1186⟩,(R u112 Z2045 112),(R Z2694 u100 100)⟩,⟨⟨Z633,Z3707,Z633,Z633⟩,⟨Z1386,Z4149,Z1386,Z1386⟩,Z2211,Z2823⟩,⟨⟨(R u65 Z832 65),Z3862,(R u65 Z832 65),(R u65 Z832 65)⟩,(R (R Z1609 u30 30) u64 64),(R u112 Z2356 112),(R u121 Z2933 121)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3322,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1043,Z3971,Z1043,Z1043⟩,Z1857,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z496,Z3519,Z496,Z496⟩,⟨Z1216,Z4056,Z1216,Z1216⟩,(R u121 Z2102 121),Z2738⟩,⟨⟨(R u70 Z677 70),Z3742,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1418,Z2239,Z2845⟩,⟨⟨Z873,Z3884,Z873,Z873⟩,Z1640,(R u112 Z2410 112),Z3052⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3103 u123 123),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z916,Z3914,Z916,Z916⟩,(R u36 Z1696 36),(R u112 Z2467 112)⟩,⟨⟨(R u1 Z377 1),Z3382,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1116 7),Z3997,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1923 6),Z2610⟩,⟨⟨Z550,Z3608,Z550,Z550⟩,⟨(R (R Z1295 u30 30) u58 58),Z4096,(R (R Z1295 u30 30) u58 58),(R (R Z1295 u30 30) u58 58)⟩,Z2148,(R u62 Z2767 62)⟩,⟨⟨(R u71 Z730 71),Z3801,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u94 (R u93 Z1509 93) 94),(R Z2299 u61 61),Z2886⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z963,Z3934,Z963,Z963⟩,(R u36 Z1749 36),(R u112 Z2487 112)⟩,⟨⟨Z433,Z3437,Z433,Z433⟩,⟨(R u71 Z1155 71),(R Z4017 u91 91),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u71 Z1994 71),(R Z2645 u123 123)⟩,⟨⟨Z587,Z3653,Z587,Z587⟩,⟨(R Z1347 u59 59),Z4127,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2183,Z2809⟩,⟨⟨(R u1 Z795 1),Z3832,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1560 u29 29),Z2325,Z2906⟩⟩,⟨⟨⟨(R (R u70 (R Z280 u69 69) 70) u102 102),Z3299,(R (R u70 (R Z280 u69 69) 70) u102 102),(R (R u70 (R Z280 u69 69) 70) u102 102)⟩,⟨Z1001,Z3957,Z1001,Z1001⟩,(R u36 Z1803 36),(R u121 Z2528 121)⟩,⟨⟨Z469,Z3495,Z469,Z469⟩,⟨Z1193,Z4039,Z1193,Z1193⟩,(R u57 Z2070 57),(R Z2699 u100 100)⟩,⟨⟨(R u6 Z644 6),Z3713,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1390,Z4154,Z1390,Z1390⟩,(R Z2220 u123 123),Z2832⟩,⟨⟨Z847,Z3868,Z847,Z847⟩,(R (R Z1613 u30 30) u64 64),(R (R Z2380 u102 102) u126 126),(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3331,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1057,Z3977,Z1057,Z1057⟩,Z1869,Z2573⟩,⟨⟨Z513,Z3546,Z513,Z513⟩,⟨(R u57 Z1231 57),Z4060,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u121 Z2109 121),Z2748⟩,⟨⟨(R u7 Z694 7),Z3752,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1422 u91 91),Z2253,Z2850⟩,⟨⟨Z882,Z3896,Z882,Z882⟩,(R u1 Z1650 1),(R u112 Z2414 112),(R (R (R Z3076 u52 52) u58 58) u59 59)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398580 ok2398580)
