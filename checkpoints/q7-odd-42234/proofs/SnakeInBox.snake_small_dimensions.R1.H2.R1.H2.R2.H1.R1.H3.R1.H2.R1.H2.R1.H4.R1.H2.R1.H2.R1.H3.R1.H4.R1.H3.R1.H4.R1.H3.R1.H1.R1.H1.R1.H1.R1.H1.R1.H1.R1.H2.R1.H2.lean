import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2449881 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1085498367650955440) (lf 286739) (lf 286739)) (node (lf 95668787273890) (lf 116558433779736) (lf 95668787273890) (lf 95668787273890)) (lf 139100906021037) (lf 188022797295638)) (node (node (lf 117110136316053) (lf 3244303) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906218155) (lf 128655343566906) (lf 15906218155) (lf 15906218155)) (lf 11806208975238779568160) (lf 53332690001999)) (node (node (lf 50031738707987) (lf 3211577) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538661834789) (lf 131956697071716) (lf 33538661834789) (lf 33538661834789)) (lf 1468216364308684866) (lf 130307766132901)) (node (node (lf 10625756967207516225564) (lf 3473761) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 136901614297257) (lf 1062963875027697860) (lf 132507057873101))) (node (node (node (lf 13423149193) (lf 2072701) (lf 13423149193) (lf 13423149193)) (node (lf 128104984289447) (lf 116559507521576) (lf 128104984289447) (lf 128104984289447)) (lf 35738356244535) (lf 123709622493385)) (node (node (lf 10256777031044749778962) (lf 3408153) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 4228243495) (lf 139650862661696) (lf 4228243495) (lf 4228243495)) (lf 869298094524989600) (lf 123710025195679)) (node (node (lf 2214830107) (lf 3473729) (lf 2214830107) (lf 2214830107)) (node (lf 1499191) (lf 138555109113976) (lf 1499191) (lf 1499191)) (lf 1477224663142137864) (lf 132506789159081)) (node (node (lf 2617548835) (lf 3457387) (lf 2617548835) (lf 2617548835)) (lf 9150449853405299277976) (lf 16040730831) (lf 8855504637150434525356))) (node (node (node (lf 13825851550) (lf 140203773386943) (lf 13825851550) (lf 13825851550)) (node (lf 58827831877675) (lf 117659824472116) (lf 58827831877675) (lf 58827831877675)) (lf 96111964126363120197550110) (lf 6376087579)) (node (node (lf 18143619768341) (lf 3227941) (lf 18143619768341) (lf 18143619768341)) (node (lf 62125695688745) (lf 1736788) (lf 62125695688745) (lf 62125695688745)) (lf 42336097181763) (lf 6510338129)) (node (node (lf 1302559) (lf 3162443) (lf 1302559) (lf 1302559)) (lf 104465886920854) (lf 1663051) (lf 13355938164705535279146)) (node (node (lf 29140078370853) (lf 3473779) (lf 29140078370853) (lf 29140078370853)) (lf 104466222637226) (lf 12396716465226540220488) (lf 132507192090799))) (node (node (node (lf 46730922074131) (lf 3449251) (lf 46730922074131) (lf 46730922074131)) (node (lf 1053944579064430763) (lf 123157516910646) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 140200551866527) (lf 6510256205)) (node (node (lf 88520954912905) (lf 3178801) (lf 88520954912905) (lf 88520954912905)) (node (lf 132504104607913) (lf 125358956118106) (lf 132504104607913) (lf 132504104607913)) (lf 125907840311491) (lf 6778806339)) (node (node (lf 10671579287) (lf 3359063) (lf 10671579287) (lf 10671579287)) (lf 66524279119913) (lf 981897982156300482) (lf 62129722712109)) (node (node (lf 125906229502117) (lf 3441021) (lf 125906229502117) (lf 125906229502117)) (lf 35738221977629) (lf 1745091) (lf 13577312605488510795824)))) (node (node (node (node (lf 1335443) (lf 2039929) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 125354526933016) (lf 1384489) (lf 1384489)) (lf 139101174472885) (lf 122610110881943)) (node (node (lf 954862087250813074) (lf 3391763) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12684992677) (lf 139650460008506) (lf 12684992677) (lf 12684992677)) (lf 106115691421881) (lf 69825498701855)) (node (node (lf 102815008792731) (lf 3440955) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538661720085) (lf 1917034) (lf 33538661720085) (lf 33538661720085)) (lf 118210990497987) (lf 129757943210148)) (node (node (lf 123705863954585) (lf 3162467) (lf 123705863954585) (lf 123705863954585)) (lf 136902151184565) (lf 6376005711) (lf 130307900350637))) (node (node (node (lf 147339658756124) (lf 16980476092) (lf 147339658756124) (lf 147339658756124)) (node (lf 128104984289445) (lf 125355600674856) (lf 128104984289445) (lf 128104984289445)) (lf 35738356211759) (lf 119311307448473)) (node (node (lf 118207768879251) (lf 3522841) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702695) (lf 123158724870216) (lf 11879702695) (lf 11879702695)) (lf 6644342851) (lf 140202833862863)) (node (node (lf 2214830101) (lf 3391811) (lf 2214830101) (lf 2214830101)) (lf 11437260579666835947558) (lf 119311039013061) (lf 1080992018976014504)) (node (node (lf 2886000675) (lf 3285391) (lf 2886000675) (lf 2886000675)) (lf 34638576115755) (lf 14966972615) (lf 1957999))) (node (node (node (lf 3422724115) (lf 140203706269886) (lf 3422724115) (lf 3422724115)) (node (lf 10994520702001000833058) (lf 1474612) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691405487) (lf 122610245001371)) (node (node (lf 18143619751945) (lf 3227943) (lf 18143619751945) (lf 18143619751945)) (node (lf 62126769446957) (lf 138552693194836) (lf 62126769446957) (lf 62126769446957)) (lf 55531042021443) (lf 1585320401457250336)) (node (node (lf 6375612447) (lf 3342667) (lf 6375612447) (lf 6375612447)) (lf 31339772813337) (lf 58829979607107) (lf 131407546245291)) (node (node (lf 10773132750418941878306) (lf 3375481) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 104466155389082) (lf 132505178595533) (lf 140203773485231))) (node (node (node (lf 46731190542357) (lf 3383707) (lf 46731190542357) (lf 46731190542357)) (node (lf 3020251173) (lf 131953610063926) (lf 3020251173) (lf 3020251173)) (lf 9371810785588751548590) (lf 8389402653)) (node (node (lf 119309428007061) (lf 3375413) (lf 119309428007061) (lf 119309428007061)) (node (lf 1080969475564863656) (lf 136354072559706) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 125908377215173) (lf 13060772240729089523746)) (node (node (lf 14966579351) (lf 3539287) (lf 14966579351) (lf 14966579351)) (lf 66524816023577) (lf 5436448837) (lf 68726792478797)) (node (node (lf 1026919682631073957) (lf 3383707) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 68723570810925) (lf 1761427) (lf 132507192107217)))) (node (node (node (node (lf 1122313) (lf 25233924152) (lf 1122313) (lf 1122313)) (node (lf 10920724719606218145828) (lf 136349643374616) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 139100905971869) (lf 119311441764553)) (node (node (lf 47830433718291) (lf 3195157) (lf 47830433718291) (lf 47830433718291)) (node (lf 1433647) (lf 119859653066816) (lf 1433647) (lf 1433647)) (lf 106115557171361) (lf 69825364451407)) (node (node (lf 102815008776339) (lf 3277117) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464594523139899412) (lf 2080894) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 117661570228418) (lf 136905372803301)) (node (node (lf 123708011454621) (lf 3391845) (lf 123708011454621) (lf 123708011454621)) (lf 106115288604825) (lf 7449731147) (lf 132507057823949))) (node (node (node (lf 13691617436) (lf 2089087) (lf 13691617436) (lf 13691617436)) (node (lf 128104984289417) (lf 136350717116456) (lf 128104984289417) (lf 128104984289417)) (lf 69823350956063) (lf 136904298930329)) (node (node (lf 118209782145171) (lf 3277083) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819226795) (lf 131954818023496) (lf 12819226795) (lf 12819226795)) (lf 11880144576919061954627) (lf 140202699612367)) (node (node (lf 499741) (lf 3342661) (lf 499741) (lf 499741)) (lf 105015777091751) (lf 128107668971721) (lf 61030211084331)) (node (node (lf 11208532131) (lf 3408241) (lf 11208532131) (lf 11208532131)) (lf 11584834534455804051482) (lf 1712209) (lf 69826572574799))) (node (node (node (lf 10134659219) (lf 3195139) (lf 10134659219) (lf 10134659219)) (node (lf 129204227498147) (lf 138550545711156) (lf 129204227498147) (lf 129204227498147)) (lf 106115691372703) (lf 6510305357)) (node (node (lf 10330428900450345598984) (lf 3424553) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11216124835161333661736) (lf 125358687682646) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 55531042086981) (lf 123709622460577)) (node (node (lf 4228112407) (lf 3211601) (lf 4228112407) (lf 4228112407)) (lf 66524816023607) (lf 120410416455883) (lf 130857723322538)) (node (node (lf 99517145063587) (lf 3473785) (lf 99517145063587) (lf 99517145063587)) (lf 35738222026781) (lf 132505178579145) (lf 1144046262788145326))) (node (node (node (lf 10182981046451145187346) (lf 3178765) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 4094042157) (lf 105565599039546) (lf 4094042157) (lf 4094042157)) (lf 9371806279240076607646) (lf 12839492374438240419868)) (node (node (lf 7969822190145161576596) (lf 3506485) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3557187603) (lf 1835104) (lf 3557187603) (lf 3557187603)) (lf 1026937276696404162) (lf 55531981545509)) (node (node (lf 35736342749213) (lf 3178845) (lf 35736342749213) (lf 35736342749213)) (lf 106115288719541) (lf 7315497029) (lf 62129722662957)) (node (node (lf 30239724216359) (lf 3506559) (lf 30239724216359) (lf 30239724216359)) (lf 95509714816837451367415836) (lf 5704818709) (lf 132507191877809)))) (node (node (node (node (lf 145140367032329) (lf 16712007864) (lf 145140367032329) (lf 145140367032329)) (node (lf 97318121824421) (lf 100066832859176) (lf 97318121824421) (lf 97318121824421)) (lf 9298023808194401632412) (lf 123709622509721)) (node (node (lf 47830836371475) (lf 3211543) (lf 47830836371475) (lf 47830836371475)) (node (lf 7449485359) (lf 128655746220096) (lf 7449485359) (lf 7449485359)) (lf 869299194305118384) (lf 105784551419033653416149022)) (node (node (lf 837756402579759250) (lf 3350935) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103366442524820) (lf 139653681234026) (lf 103366442524820) (lf 103366442524820)) (lf 44535120437257) (lf 136904835899561)) (node (node (lf 1008911880453079196) (lf 3539301) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 7084382990303170461848) (lf 100949364644900102929465414) (lf 139104127590605))) (node (node (node (lf 148439304618014) (lf 210015244501054) (lf 148439304618014) (lf 148439304618014)) (node (lf 8560118005452542083208) (lf 102266661453876) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 69823216705583) (lf 9150593986187843240088)) (node (node (lf 963870386017198226) (lf 3211553) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 16040583343) (lf 117661971955796) (lf 16040583343) (lf 16040583343)) (lf 13624729795) (lf 8265145767599913156766)) (node (node (lf 10805813397) (lf 3375433) (lf 10805813397) (lf 10805813397)) (lf 104465954168998) (lf 8560226109437932765320) (lf 61030076801099)) (node (node (lf 1351717) (lf 3506545) (lf 1351717) (lf 1351717)) (lf 105016045559979) (lf 62127843418185) (lf 13503521126143666798638))) (node (node (node (lf 1237139) (lf 3293443) (lf 1237139) (lf 1237139)) (node (lf 129205167055019) (lf 109963377180726) (lf 129205167055019) (lf 129205167055019)) (lf 105015911309487) (lf 8389353557)) (node (node (lf 119307280507029) (lf 3195179) (lf 119307280507029) (lf 119307280507029)) (node (lf 132504104607919) (lf 136353804124246) (lf 132504104607919) (lf 132504104607919)) (lf 112713432342723) (lf 123709957996704)) (node (node (lf 10805829787) (lf 3391829) (lf 10805829787) (lf 10805829787)) (lf 35737953542185) (lf 129207314784459) (lf 1941613)) (node (node (lf 125906229436579) (lf 3219847) (lf 125906229436579) (lf 125906229436579)) (lf 68723570860085) (lf 1080978823360118984) (lf 62129856946225))) (node (node (node (lf 99516339626131) (lf 3293453) (lf 99516339626131) (lf 99516339626131)) (node (lf 7315365933) (lf 119859250413626) (lf 7315365933) (lf 7315365933)) (lf 35738356162593) (lf 53332690034775)) (node (node (lf 1269787) (lf 3424567) (lf 1269787) (lf 1269787)) (node (lf 3959840803) (lf 138553498501216) (lf 3959840803) (lf 3959840803)) (lf 43435608825923) (lf 1603336999258325028)) (node (node (lf 53330676293661) (lf 3277151) (lf 53330676293661) (lf 53330676293661)) (lf 106115288719529) (lf 15906480331) (lf 68726792429613)) (node (node (lf 96218610196643) (lf 100065759117336) (lf 96218610196643) (lf 96218610196643)) (lf 139101174472891) (lf 118761551593620) (lf 132506789224625))))) (node (node (node (node (node (lf 548883) (lf 1085497268139327664) (lf 548883) (lf 548883)) (node (lf 100066833784994) (lf 117657945423896) (lf 100066833784994) (lf 100066833784994)) (lf 139100906021021) (lf 188022327394326)) (node (node (lf 117110136348821) (lf 3260687) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879686309) (lf 131953878499386) (lf 11879686309) (lf 11879686309)) (lf 11806208975238779502624) (lf 69825498701911)) (node (node (lf 10404224882845128286226) (lf 3227961) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 29140480991253) (lf 136354743648356) (lf 29140480991253) (lf 29140480991253)) (lf 1468220762757857351) (lf 128108474179749)) (node (node (lf 106113677910173) (lf 3490145) (lf 106113677910173) (lf 106113677910173)) (lf 136901614297241) (lf 1695823) (lf 132507057873069))) (node (node (node (lf 368669) (lf 8389500989) (lf 368669) (lf 368669)) (node (lf 128105521160359) (lf 117659019165736) (lf 128105521160359) (lf 128105521160359)) (lf 35738356244527) (lf 136904298930389)) (node (node (lf 10256777044239291965458) (lf 3424537) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 7449468967) (lf 116561655005256) (lf 7449468967) (lf 7449468967)) (lf 1597507) (lf 123710025162959)) (node (node (lf 1946378261) (lf 3506497) (lf 1946378261) (lf 1946378261)) (node (lf 34638307680279) (lf 139654620758136) (lf 34638307680279) (lf 34638307680279)) (lf 128106595147973) (lf 136904835670185)) (node (node (lf 2885984291) (lf 3309933) (lf 2885984291) (lf 2885984291)) (lf 1531963) (lf 13893198023) (lf 9298240007368015970476))) (node (node (node (lf 1204243) (lf 17114710238) (lf 1204243) (lf 1204243)) (node (lf 32438747488291) (lf 119858847760436) (lf 32438747488291) (lf 32438747488291)) (lf 96114251527134608856825886) (lf 1558297154224209946)) (node (node (lf 13745439023113) (lf 3309861) (lf 13745439023113) (lf 13745439023113)) (node (lf 62126769446959) (lf 128657088397396) (lf 62126769446959) (lf 62126769446959)) (lf 46734143692867) (lf 6510338081)) (node (node (lf 2214846491) (lf 3195211) (lf 2214846491) (lf 2214846491)) (lf 1515577) (lf 58829979623499) (lf 13355929156955920744490)) (node (node (lf 55528357437477) (lf 3506547) (lf 55528357437477) (lf 55528357437477)) (lf 104466222637210) (lf 12396716473473078771788) (lf 140203907735759))) (node (node (node (lf 46731190509587) (lf 3482023) (lf 46731190509587) (lf 46731190509587)) (node (lf 1053944578930204834) (lf 125356540198966) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 140200551833775) (lf 8389402709)) (node (node (lf 101715631349909) (lf 3211569) (lf 101715631349909) (lf 101715631349909)) (node (lf 864788446912544936) (lf 1785946) (lf 864788446912544936) (lf 864788446912544936)) (lf 125908377182403) (lf 6778806307)) (node (node (lf 12819095707) (lf 3408215) (lf 12819095707) (lf 12819095707)) (lf 66524279119897) (lf 1053955576194228418) (lf 68726792478821)) (node (node (lf 810742502202319010) (lf 3473789) (lf 810742502202319010) (lf 810742502202319010)) (lf 68723839311925) (lf 1745043) (lf 1657386792661942320)))) (node (node (node (node (lf 1597587) (lf 3080313) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 1245208) (lf 26940786663461) (lf 26940786663461)) (lf 139101174472877) (lf 14967038103)) (node (node (lf 954862087519248530) (lf 3490067) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 15906218149) (lf 109964048269376) (lf 15906218149) (lf 15906218149)) (lf 106115691421857) (lf 52232909938767)) (node (node (lf 120407194837147) (lf 3506491) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363464596172608782372) (lf 1966192) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 118211393167559) (lf 127558718357668)) (node (node (lf 123708011454623) (lf 3195235) (lf 123708011454623) (lf 123708011454623)) (lf 101716973658265) (lf 7449747535) (lf 139104127639757))) (node (node (node (lf 1417373) (lf 2072764) (lf 1417373) (lf 1417373)) (node (lf 128105521160357) (lf 1376296) (lf 128105521160357) (lf 128105521160357)) (lf 35738356211743) (lf 136903762026649)) (node (node (lf 100615985504407) (lf 3162395) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819243183) (lf 125357748158536) (lf 12819243183) (lf 12819243183)) (lf 5033746499) (lf 140202833862815)) (node (node (lf 270365) (lf 3178821) (lf 270365) (lf 270365)) (lf 11437260579666835947542) (lf 128107132035269) (lf 1117020815994978472)) (node (node (lf 3422871587) (lf 3309935) (lf 3422871587) (lf 3422871587)) (lf 34638576115739) (lf 16040714439) (lf 69826572574827))) (node (node (node (lf 1812127763) (lf 140203706269886) (lf 1812127763) (lf 1812127763)) (node (lf 10994736874783114616866) (lf 128654940913716) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691405471) (lf 14698504347)) (node (node (lf 10330320810210796666888) (lf 3309863) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 62126769446953) (lf 139652204838996) (lf 62126769446953) (lf 62126769446953)) (lf 46734412161093) (lf 123710025179345)) (node (node (lf 2080595991) (lf 3457359) (lf 2080595991) (lf 2080595991)) (lf 66524279136309) (lf 12175256455500821782594) (lf 130307900137643)) (node (node (lf 10773348923201055662114) (lf 3408249) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 1548349) (lf 123709085573321) (lf 1144046262788374734))) (node (node (node (lf 46732801155093) (lf 3178761) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094009387) (lf 136351656640566) (lf 4094009387) (lf 4094009387)) (lf 9371810785588751548574) (lf 8389304397)) (node (node (lf 119309428072601) (lf 3391797) (lf 119309428072601) (lf 119309428072601)) (node (lf 3691421747) (lf 138553095848026) (lf 3691421747) (lf 3691421747)) (lf 125908377247941) (lf 1876069)) (node (node (lf 14966841503) (lf 3359067) (lf 14966841503) (lf 14966841503)) (lf 66524279021593) (lf 663629) (lf 68726792478765)) (node (node (lf 1368103) (lf 3408255) (lf 1368103) (lf 1368103)) (lf 68723570810909) (lf 1794243) (lf 132507192107185)))) (node (node (node (node (lf 40134926082057) (lf 25233924152) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920724715757726105608) (lf 138548666662936) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 7084401006900703232156) (lf 136903762043093)) (node (node (lf 30238650343447) (lf 3227925) (lf 30238650343447) (lf 30238650343447)) (node (lf 3288719403) (lf 123158187999296) (lf 3288719403) (lf 3288719403)) (lf 106115557105825) (lf 69825364451359)) (node (node (lf 120407194820755) (lf 3309885) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464596172608667668) (lf 131957099724906) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1646665) (lf 132506789388489)) (node (node (lf 123708011454617) (lf 3424613) (lf 123708011454617) (lf 123708011454617)) (lf 136902151184553) (lf 6375989319) (lf 132507057823917))) (node (node (node (lf 385055) (lf 69826438225983) (lf 385055) (lf 385055)) (node (lf 6789194545579406164104) (lf 138549740404776) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 34638576148527) (lf 136903761928345)) (node (node (lf 118209782210711) (lf 3408159) (lf 118209782210711) (lf 118209782210711)) (node (lf 16040452267) (lf 136352864600136) (lf 16040452267) (lf 16040452267)) (lf 13356277955) (lf 140202699612319)) (node (node (lf 10805813403) (lf 3211591) (lf 10805813403) (lf 10805813403)) (lf 105015777091735) (lf 128107132035209) (lf 59930565173323)) (node (node (lf 11476967587) (lf 3441009) (lf 11476967587) (lf 11476967587)) (lf 11584834534455803985946) (lf 62127843434573) (lf 69826572574767))) (node (node (node (lf 10403094675) (lf 3219847) (lf 10403094675) (lf 10403094675)) (node (lf 129205167038635) (lf 139650057355316) (lf 129205167038635) (lf 129205167038635)) (lf 140200686117047) (lf 8389402715)) (node (node (lf 10330428900450345582600) (lf 3457321) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 132503030849709) (lf 1753174) (lf 132503030849709) (lf 132503030849709)) (lf 11953868503918762827842) (lf 123709958062288)) (node (node (lf 6375596055) (lf 3244369) (lf 6375596055) (lf 6375596055)) (lf 31339772715033) (lf 129206509478091) (lf 1071986469458493610)) (node (node (lf 125905424130211) (lf 3506553) (lf 125905424130211) (lf 125905424130211)) (lf 68723839311931) (lf 132506252353741) (lf 1144045712696787118))) (node (node (node (lf 10182981059645553156114) (lf 3195149) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 7315267629) (lf 109963645616186) (lf 7315267629) (lf 7315267629)) (lf 1581121) (lf 12839492371139302883356)) (node (node (lf 7969822186296669536392) (lf 3522869) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3959873587) (lf 128657893703776) (lf 3959873587) (lf 3959873587)) (lf 1026937276964839618) (lf 59930162274341)) (node (node (lf 35736342749209) (lf 3195229) (lf 35736342749209) (lf 35736342749209)) (lf 101717107974313) (lf 893005) (lf 68727060930637)) (node (node (lf 30239724199971) (lf 3539327) (lf 30239724199971) (lf 30239724199971)) (lf 106115557187765) (lf 186922681532436) (lf 132507057856721)))) (node (node (node (node (lf 110512261243017) (lf 16711876792) (lf 110512261243017) (lf 110512261243017)) (node (lf 92919941079177) (lf 102265856147496) (lf 92919941079177) (lf 92919941079177)) (lf 9298010295745849426076) (lf 136903762043081)) (node (node (lf 47832446984211) (lf 3227927) (lf 47832446984211) (lf 47832446984211)) (node (lf 3154468903) (lf 131954281152576) (lf 3154468903) (lf 3154468903)) (lf 869299194305118368) (lf 123710025195735)) (node (node (lf 981871590655615122) (lf 3375425) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 101167217803412) (lf 136355548954736) (lf 101167217803412) (lf 101167217803412)) (lf 1477224663142154308) (lf 128108474212521)) (node (node (lf 1008911880453079192) (lf 3359083) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 9150449853405433594024) (lf 14027448523) (lf 139104127590573))) (node (node (node (lf 1433759) (lf 1720444884026638398) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034123400) (lf 105565196386356) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 69823216705567) (lf 9150562459341049888920)) (node (node (lf 963870386419859607) (lf 3277089) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8781505959783715651750) (lf 119860995244116) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1630403) (lf 9371954918370892693662)) (node (node (lf 12684894365) (lf 3424585) (lf 12684894365) (lf 12684894365)) (lf 104465954168982) (lf 8560262138234951729288) (lf 61030076801067)) (node (node (lf 29139809902627) (lf 3359091) (lf 29139809902627) (lf 29139809902627)) (lf 105016045559963) (lf 62128917192781) (lf 13503584176538449985582))) (node (node (node (lf 1269907) (lf 3326211) (lf 1269907) (lf 1269907)) (node (lf 129205167022243) (lf 116560447045686) (lf 129205167022243) (lf 129205167022243)) (lf 105015911309471) (lf 6107602973)) (node (node (lf 101715631349911) (lf 3244331) (lf 101715631349911) (lf 101715631349911)) (node (lf 106114751766697) (lf 138552827412566) (lf 106114751766697) (lf 106114751766697)) (lf 117111478853827) (lf 1013431976446263456)) (node (node (lf 10805829783) (lf 3424597) (lf 10805829783) (lf 10805829783)) (lf 35737953542169) (lf 129206509461699) (lf 62129722712165)) (node (node (lf 99517413531813) (lf 3375485) (lf 99517413531813) (lf 99517413531813)) (lf 68723570860077) (lf 1080987069898670284) (lf 62129722499121))) (node (node (node (lf 117110136283283) (lf 3326221) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879686315) (lf 123157785346106) (lf 11879686315) (lf 11879686315)) (lf 35738221944865) (lf 53332690034767)) (node (node (lf 50029859676187) (lf 3473719) (lf 50029859676187) (lf 50029859676187)) (node (lf 3959840787) (lf 139653010145376) (lf 3959840787) (lf 3959840787)) (lf 47833655337027) (lf 13134568224772871192612)) (node (node (lf 53330676293657) (lf 3318163) (lf 53330676293657) (lf 53330676293657)) (lf 106115288719513) (lf 14027432133) (lf 110016382146554406048989228)) (node (node (lf 100616656707747) (lf 102264782405656) (lf 100616656707747) (lf 100616656707747)) (lf 103916399665325) (lf 1761367) (lf 1085498367919587536))))) (node (node (node (node (node (lf 548899) (lf 811059) (lf 548899) (lf 548899)) (node (lf 100067236446375) (lf 119856968712216) (lf 100067236446375) (lf 100067236446375)) (lf 106115557138605) (lf 1540282755446259734)) (node (node (lf 810733705035423890) (lf 3293455) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12685025453) (lf 136351925076026) (lf 12685025453) (lf 12685025453)) (lf 11806208975238511067168) (lf 53332690001951)) (node (node (lf 10404368998033204142098) (lf 3359035) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33538930286629) (lf 138553766936676) (lf 33538930286629) (lf 33538930286629)) (lf 1468220762757849154) (lf 130307497435301)) (node (node (lf 123705863954589) (lf 3514795) (lf 123705863954589) (lf 123705863954589)) (lf 106115288703145) (lf 5436465227) (lf 139104127639781))) (node (node (node (lf 630813) (lf 208915598770236) (lf 630813) (lf 630813)) (node (lf 128104447402121) (lf 119858042454056) (lf 128104447402121) (lf 128104447402121)) (lf 35738356244511) (lf 123709622493337)) (node (node (lf 87421443301523) (lf 3473689) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449600047) (lf 117661166649416) (lf 7449600047) (lf 7449600047)) (lf 4765294659) (lf 140202833862871)) (node (node (lf 4093878299) (lf 3522881) (lf 4093878299) (lf 4093878299)) (node (lf 30239992635415) (lf 139654889193596) (lf 30239992635415) (lf 30239992635415)) (lf 128107132035271) (lf 1117024664621449416)) (node (node (lf 3422855203) (lf 3342701) (lf 3422855203) (lf 3422855203)) (lf 34638710399019) (lf 14966972619) (lf 9298226494919463764140))) (node (node (node (lf 1543675923) (lf 17114710206) (lf 1543675923) (lf 1543675923)) (node (lf 58827831894059) (lf 123157382692916) (lf 58827831894059) (lf 58827831894059)) (lf 96114251522628260181950494) (lf 14967070923)) (node (node (lf 31337759301653) (lf 3162407) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737416605737) (lf 131955623329876) (lf 35737416605737) (lf 35737416605737)) (lf 55530236715075) (lf 53332689952801)) (node (node (lf 2214846487) (lf 3244363) (lf 2214846487) (lf 2214846487)) (lf 35737953558581) (lf 50033081278531) (lf 13355938164155175485482)) (node (node (lf 55528894308389) (lf 3539315) (lf 55528894308389) (lf 55528894308389)) (lf 855787295844155546) (lf 114912858317001) (lf 140203907735727))) (node (node (node (lf 46732801122323) (lf 3514795) (lf 46732801122323) (lf 46732801122323)) (node (lf 1417261) (lf 1490998) (lf 1417261) (lf 1417261)) (lf 140200551833759) (lf 6510256157)) (node (node (lf 119307817394325) (lf 3309873) (lf 119307817394325) (lf 119307817394325)) (node (lf 1080961229026328744) (lf 128657491050586) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 117111747322053) (lf 7181459523)) (node (node (lf 14966579355) (lf 3424599) (lf 14966579355) (lf 14966579355)) (lf 35737953443865) (lf 1679437) (lf 59930565189709)) (node (node (lf 1026915284316102818) (lf 3539325) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 68723839311917) (lf 1794263) (lf 1657386792527724592)))) (node (node (node (node (lf 1597603) (lf 25233924152) (lf 1597603) (lf 1597603)) (node (lf 31339370061861) (lf 128653061865496) (lf 31339370061861) (lf 31339370061861)) (lf 139101174472861) (lf 999917878962077846)) (node (node (lf 1237015) (lf 3522835) (lf 1237015) (lf 1237015)) (node (lf 15906349229) (lf 116561118134336) (lf 15906349229) (lf 15906349229)) (lf 106115691389089) (lf 69825364451415)) (node (node (lf 102814874558611) (lf 3522875) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363464596172608782356) (lf 2031736) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 113263121064130) (lf 129757741613220)) (node (node (lf 106113677893785) (lf 3228003) (lf 106113677893785) (lf 106113677893785)) (lf 136901614280873) (lf 5302214727) (lf 139104127639725))) (node (node (node (lf 1679517) (lf 16980476092) (lf 1679517) (lf 1679517)) (node (lf 101716705222793) (lf 128654135607336) (lf 101716705222793) (lf 101716705222793)) (lf 69823350956087) (lf 136904298930377)) (node (node (lf 118208171548823) (lf 3195163) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040468655) (lf 1638472) (lf 16040468655) (lf 16040468655)) (lf 6644359235) (lf 122610245099727)) (node (node (lf 4093878293) (lf 3195205) (lf 4093878293) (lf 4093878293)) (lf 11437233557518980268054) (lf 128107668906181) (lf 1117024664621220008)) (node (node (lf 6644097059) (lf 3342703) (lf 6644097059) (lf 6644097059)) (lf 94902964506261946789871642) (lf 16040845519) (lf 62129856929871))) (node (node (node (lf 3422740499) (lf 3162371) (lf 3422740499) (lf 3422740499)) (node (lf 129204361732267) (lf 131953475846196) (lf 129204361732267) (lf 129204361732267)) (lf 140200686117051) (lf 122060489179290)) (node (node (lf 10330428900450345598996) (lf 3375401) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11215908654132681343016) (lf 119861129461846) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 55530505183301) (lf 123710025179297)) (node (node (lf 4228112411) (lf 3539279) (lf 4228112411) (lf 4228112411)) (lf 35737953558569) (lf 12175328513094859710530) (lf 131407411765419)) (node (node (lf 10773348927599370608674) (lf 3424633) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 35738222026805) (lf 132506252353743) (lf 1144046262788374702))) (node (node (node (lf 46732801187861) (lf 3211529) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315234859) (lf 138550679928886) (lf 7315234859) (lf 7315234859)) (lf 9371810785588751483038) (lf 8389304349)) (node (node (lf 6789122479188201341064) (lf 3424565) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959857203) (lf 139652607492186) (lf 3959857203) (lf 3959857203)) (lf 954875284611965122) (lf 59930162520133)) (node (node (lf 8191210140627843104918) (lf 3391835) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 94298575369917379513745432) (lf 7315529805) (lf 68727060930661)) (node (node (lf 25841275035683) (lf 3441023) (lf 25841275035683) (lf 25841275035683)) (lf 95507501207548606221221916) (lf 1794195) (lf 132507192074449)))) (node (node (node (node (lf 145138219417609) (lf 136904835801273) (lf 145138219417609) (lf 145138219417609)) (node (lf 10920724719606218145800) (lf 139648178307096) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 9298023808194401697964) (lf 123709622509769)) (node (node (lf 47830836387863) (lf 3277077) (lf 47830836387863) (lf 47830836387863)) (node (lf 3288719399) (lf 125357211287616) (lf 3288719399) (lf 3288719399)) (lf 106115288670369) (lf 69825364418639)) (node (node (lf 120409073901723) (lf 3162431) (lf 120409073901723) (lf 120409073901723)) (node (lf 103915996881045) (lf 136355146301546) (lf 103915996881045) (lf 103915996881045)) (lf 44535120453701) (lf 132506789388457)) (node (node (lf 864779649745649816) (lf 3457381) (lf 864779649745649816) (lf 864779649745649816)) (lf 136902151184537) (lf 7449731143) (lf 139104396091597))) (node (node (node (lf 647199) (lf 210015244632158) (lf 647199) (lf 647199)) (node (lf 8560118009301034123428) (lf 139649252048936) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 34638576148511) (lf 9150593986187843240136)) (node (node (lf 819742003801809042) (lf 3522847) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12819226791) (lf 138551887888456) (lf 12819226791) (lf 12819226791)) (lf 13624713411) (lf 140202699579599)) (node (node (lf 10537361557) (lf 3227975) (lf 10537361557) (lf 10537361557)) (lf 101717107859607) (lf 8560262142083443769540) (lf 59930565173291)) (node (node (lf 11476983971) (lf 3457393) (lf 11476983971) (lf 11476983971)) (lf 11584825526706189451290) (lf 62127843434569) (lf 69826438324303))) (node (node (node (lf 1220755) (lf 3227907) (lf 1220755) (lf 1220755)) (node (lf 102816082649251) (lf 102266795671606) (lf 102816082649251) (lf 102816082649251)) (lf 140200686117039) (lf 6510305309)) (node (node (lf 88520954929301) (lf 3522857) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751783081) (lf 128657222615126) (lf 106114751783081) (lf 106114751783081)) (lf 11953940561512800755778) (lf 1013431976446263456)) (node (node (lf 6375858207) (lf 3293521) (lf 6375858207) (lf 6375858207)) (lf 66524279136297) (lf 120410282221763) (lf 129758144315562)) (node (node (lf 99517413499043) (lf 3539321) (lf 99517413499043) (lf 99517413499043)) (lf 33539064504365) (lf 132506252353737) (lf 1974385))) (node (node (node (lf 99516071190675) (lf 3244301) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094009381) (lf 116560715481146) (lf 4094009381) (lf 4094009381)) (lf 35738356260913) (lf 12839492374437837766684)) (node (node (lf 7969822190145161576584) (lf 3359031) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3691405347) (lf 131956428636256) (lf 3691405347) (lf 3691405347)) (lf 1026937276964864197) (lf 1603340847750594628)) (node (node (lf 53330676293663) (lf 3277149) (lf 53330676293663) (lf 53330676293663)) (lf 101717107974297) (lf 14027432139) (lf 68727060930605)) (node (node (lf 1324083581899038754) (lf 92369177608216) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 106115557187757) (lf 14564368581) (lf 132507057856689)))) (node (node (node (node (lf 11275534473) (lf 136904768684216) (lf 11275534473) (lf 11275534473)) (node (lf 128104447402149) (lf 105564391079976) (lf 128104447402149) (lf 128104447402149)) (lf 9298023808193998979228) (lf 119311441666201)) (node (node (lf 47832447049751) (lf 3277079) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228243499) (lf 136352327729216) (lf 4228243499) (lf 4228243499)) (lf 869299194305052832) (lf 123710025195727)) (node (node (lf 981886983952621714) (lf 3408193) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 103366241058964) (lf 138554572243056) (lf 103366241058964) (lf 103366241058964)) (lf 1477220814650114056) (lf 136905372803273)) (node (node (lf 1008911880453062808) (lf 3391851) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 9150418326558640242840) (lf 14027448519) (lf 9298240007368016167116))) (node (node (node (lf 1695903) (lf 1720444884026638398) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034107016) (lf 109963242962996) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 69823216672815) (lf 1794139)) (node (node (lf 963870386419851410) (lf 3178789) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1450033) (lf 123159530176596) (lf 1450033) (lf 1450033)) (lf 1663171) (lf 9371950412022486253726)) (node (node (lf 12684861589) (lf 3457353) (lf 12684861589) (lf 12684861589)) (lf 101167352037526) (lf 8560262142083443769480) (lf 13355938164705535475786)) (node (node (lf 55528088969251) (lf 3391859) (lf 55528088969251) (lf 55528088969251)) (lf 103916399583387) (lf 62128917192777) (lf 140203907735787))) (node (node (node (lf 1220629) (lf 3350935) (lf 1220629) (lf 1220629)) (node (lf 837765199746654370) (lf 117659958689846) (lf 837765199746654370) (lf 837765199746654370)) (lf 140200551866551) (lf 8389353549)) (node (node (lf 119307817394327) (lf 3260715) (lf 119307817394327) (lf 119307817394327)) (node (lf 132503030833321) (lf 139652339056726) (lf 132503030833321) (lf 132503030833321)) (lf 125907571876035) (lf 123709555343520)) (node (node (lf 12819112095) (lf 3473749) (lf 12819112095) (lf 12819112095)) (lf 66524816023605) (lf 129207314800843) (lf 68727060930667)) (node (node (lf 125905692598437) (lf 3391869) (lf 125905692598437) (lf 125905692598437)) (lf 68723570860061) (lf 1761493) (lf 1657386792662171728))) (node (node (node (lf 99516339658901) (lf 3162383) (lf 99516339658901) (lf 99516339658901)) (node (lf 11611234469) (lf 125356808634426) (lf 11611234469) (lf 11611234469)) (lf 96716463925156082222497824) (lf 69825498701915)) (node (node (lf 50031738724379) (lf 3506487) (lf 50031738724379) (lf 50031738724379)) (node (lf 92484965266054652776169490) (lf 1867876) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 47834058006599) (lf 1603340847750348836)) (node (node (lf 10625612834976808796184) (lf 3342687) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 136902151184567) (lf 15906513101) (lf 132507057873125)) (node (node (lf 100617059377319) (lf 105563317338136) (lf 100617059377319) (lf 100617059377319)) (lf 103916399665309) (lf 52232641372183) (lf 1085498367919587504))))) (node (node (node (node (node (lf 141841429446674) (lf 24831082546) (lf 141841429446674) (lf 141841429446674)) (node (lf 100067236438178) (lf 123155503644696) (lf 100067236438178) (lf 100067236438178)) (lf 106115557138589) (lf 14564384919)) (node (node (lf 954848893111279762) (lf 3326223) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 15906250925) (lf 138550948364346) (lf 15906250925) (lf 15906250925)) (lf 11806208974138999439392) (lf 69825498701903)) (node (node (lf 10404369013426501156891) (lf 3391803) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 31339638464533) (lf 139653278580836) (lf 31339638464533) (lf 31339638464533)) (lf 113812943986883) (lf 129757943210180)) (node (node (lf 106113677910169) (lf 3539297) (lf 106113677910169) (lf 106113677910169)) (lf 106115288703129) (lf 5436465223) (lf 130307900350669))) (node (node (node (lf 630829) (lf 2072812) (lf 630829) (lf 630829)) (node (lf 101716705222821) (lf 123156577386536) (lf 101716705222821) (lf 101716705222821)) (lf 69823350956091) (lf 136903762026697)) (node (node (lf 100615582834835) (lf 3490073) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879702699) (lf 119860189937736) (lf 11879702699) (lf 11879702699)) (lf 5033730115) (lf 123710025162911)) (node (node (lf 237595) (lf 3547567) (lf 237595) (lf 237595)) (lf 34638307581975) (lf 128107668906183) (lf 1117024664621449384)) (node (node (lf 6644080675) (lf 3162479) (lf 6644080675) (lf 6644080675)) (lf 33539064422427) (lf 16040714443) (lf 9298240007367613317292))) (node (node (node (lf 1812111379) (lf 17114579134) (lf 1812111379) (lf 1812111379)) (node (lf 58827831861283) (lf 125356405981236) (lf 58827831861283) (lf 58827831861283)) (lf 106115691405495) (lf 14967070875)) (node (node (lf 18143619768329) (lf 3211559) (lf 18143619768329) (lf 18143619768329)) (node (lf 62125695672361) (lf 136353669906516) (lf 62125695672361) (lf 62125695672361)) (lf 55530505150531) (lf 6510223393)) (node (node (lf 4228128799) (lf 3293515) (lf 4228128799) (lf 4228128799)) (lf 31339772813353) (lf 58829979639883) (lf 131407546245323)) (node (node (lf 55528894341157) (lf 3252619) (lf 55528894341157) (lf 55528894341157)) (lf 103366643761306) (lf 123709085573325) (lf 140203773485263))) (node (node (node (lf 29139004497941) (lf 3547567) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288703019) (lf 128655075131446) (lf 3288703019) (lf 3288703019)) (lf 7084410014100092207262) (lf 8389402701)) (node (node (lf 101715094446217) (lf 3277107) (lf 101715094446217) (lf 101715094446217)) (node (lf 1080969475564880044) (lf 131956025983066) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 125907840344261) (lf 7181459491)) (node (node (lf 12819095703) (lf 3490135) (lf 12819095703) (lf 12819095703)) (lf 66524816023593) (lf 5167996997) (lf 59930565189677)) (node (node (lf 1026919682631049378) (lf 3359103) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 68723839311901) (lf 1761475) (lf 132507192107241)))) (node (node (node (node (lf 13020446866) (lf 25233924152) (lf 13020446866) (lf 13020446866)) (node (lf 26940786647049) (lf 131951596797976) (lf 26940786647049) (lf 26940786647049)) (lf 139100905971885) (lf 123709622509781)) (node (node (lf 30238247673875) (lf 3178773) (lf 30238247673875) (lf 30238247673875)) (node (lf 8707709976289488486564) (lf 117660629778496) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 106115691323553) (lf 52232909938719)) (node (node (lf 120409073885339) (lf 3195197) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363446580124630417428) (lf 2064508) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 117661167575234) (lf 1062977070777794724)) (node (node (lf 123705863938201) (lf 3375461) (lf 123705863938201) (lf 123705863938201)) (lf 136901614280857) (lf 6375989323) (lf 139104396091621))) (node (node (node (lf 1679533) (lf 16980476092) (lf 1679533) (lf 1679533)) (node (lf 128105521225897) (lf 131952670539816) (lf 128105521225897) (lf 128105521225897)) (lf 69823350956079) (lf 123709622395033)) (node (node (lf 118209782161559) (lf 3244315) (lf 118209782161559) (lf 118209782161559)) (node (lf 11745452199) (lf 128656283091016) (lf 11745452199) (lf 11745452199)) (lf 6644392003) (lf 140202699612375)) (node (node (lf 237589) (lf 3227973) (lf 237589) (lf 237589)) (lf 11437260579666835849238) (lf 128106595131529) (lf 1925227)) (node (node (lf 6644129827) (lf 3375473) (lf 6644129827) (lf 6644129827)) (lf 11584834534455804051498) (lf 8781650092566125297862) (lf 62129856929839))) (node (node (node (lf 10109040946669330530323) (lf 3187075) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 102815948431523) (lf 136351522422836) (lf 102815948431523) (lf 102815948431523)) (lf 106115691372719) (lf 6510305365)) (node (node (lf 10330428896601853558792) (lf 3408169) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11216124835161333678124) (lf 123159664394326) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 55531042054213) (lf 123710025113761)) (node (node (lf 6375596059) (lf 3178833) (lf 6375596059) (lf 6375596059)) (lf 35737953558553) (lf 12175328519692063703115) (lf 130857723322570)) (node (node (lf 95119098552483) (lf 3449251) (lf 95119098552483) (lf 95119098552483)) (lf 35738222026797) (lf 123709085556937) (lf 1080995317913600174))) (node (node (node (lf 10182836931263069331474) (lf 3227913) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 3288703013) (lf 139650191573046) (lf 3288703013) (lf 3288703013)) (lf 9371810785588483047582) (lf 12839366270349736509468)) (node (node (lf 7969714099905612644488) (lf 3473717) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3557187619) (lf 125359358771296) (lf 3557187619) (lf 3557187619)) (lf 1026932878649893058) (lf 59930162520101)) (node (node (lf 1318945) (lf 3490139) (lf 1318945) (lf 1318945)) (lf 94300641436780481776779288) (lf 630853) (lf 62129722662989)) (node (node (lf 30239321546787) (lf 3473791) (lf 30239321546787) (lf 30239321546787)) (lf 95509714830349899919622172) (lf 1744981) (lf 132507192074417)))) (node (node (node (node (lf 145140366901257) (lf 16712007896) (lf 145140366901257) (lf 145140366901257)) (node (lf 10920724719606218129416) (lf 98967321215016) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 9298023808194401697948) (lf 136904298930391)) (node (node (lf 47832447000599) (lf 3293461) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228259887) (lf 1572928) (lf 4228259887) (lf 4228259887)) (lf 7121298999747529801888) (lf 69825364418591)) (node (node (lf 120409073868947) (lf 3277119) (lf 120409073868947) (lf 120409073868947)) (node (lf 103366442524836) (lf 138554169589866) (lf 103366442524836) (lf 103366442524836)) (lf 40136939708425) (lf 136904835899593)) (node (node (lf 1008894837821505688) (lf 3506533) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 136901614182553) (lf 7449862223) (lf 139104396091565))) (node (node (node (lf 647215) (lf 210015244632126) (lf 647215) (lf 647215)) (node (lf 8560081976655523119240) (lf 100067638165556) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 69823216705591) (lf 8265118743802991411352)) (node (node (lf 963857191877664914) (lf 3178785) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 16040452263) (lf 139651399532616) (lf 16040452263) (lf 16040452263)) (lf 1614019) (lf 140202699579551)) (node (node (lf 12684861595) (lf 3342663) (lf 12684861595) (lf 12684861595)) (lf 105015642742935) (lf 7969930299079227113608) (lf 59930564976683)) (node (node (lf 93469629776035) (lf 3482023) (lf 93469629776035) (lf 93469629776035)) (lf 11584834533905444192282) (lf 62128917192783) (lf 69826438324271))) (node (node (node (lf 10403111059) (lf 3260675) (lf 10403111059) (lf 10403111059)) (node (lf 129204361715875) (lf 105565330604086) (lf 129204361715875) (lf 129204361715875)) (lf 140200686117023) (lf 6107603021)) (node (node (lf 101715094462613) (lf 3162411) (lf 101715094462613) (lf 101715094462613)) (node (lf 132503030849705) (lf 131955757547606) (lf 132503030849705) (lf 132503030849705)) (lf 11953940565911115702338) (lf 123709958062240)) (node (node (lf 86441664369572614550798358) (lf 3342673) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 66524279136281) (lf 129206375243971) (lf 130857655943338)) (node (node (lf 125905692565667) (lf 3187075) (lf 125905692565667) (lf 125905692565667)) (lf 33539064504349) (lf 1008921229322191048) (lf 62129856946257))) (node (node (node (lf 117108257235091) (lf 3260685) (lf 117108257235091) (lf 117108257235091)) (node (lf 7315234853) (lf 117660227125306) (lf 7315234853) (lf 7315234853)) (lf 35738356228145) (lf 1826911)) (node (node (lf 7969822190145161560200) (lf 3408183) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3691405331) (lf 136354475212896) (lf 3691405331) (lf 3691405331)) (lf 1630279) (lf 1603340847750594596)) (node (node (lf 35736342732825) (lf 3342685) (lf 35736342732825) (lf 35736342732825)) (lf 136901614297269) (lf 13758980293) (lf 68726792429645)) (node (node (lf 1324087980348203042) (lf 98966247473176) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 106115557187741) (lf 14295802005) (lf 132507057660081)))) (node (node (node (node (lf 13423018121) (lf 136904768684216) (lf 13423018121) (lf 13423018121)) (node (lf 101716705222823) (lf 109962437656616) (lf 101716705222823) (lf 101716705222823)) (lf 1564735) (lf 136903762043033)) (node (node (lf 10256632915856673923090) (lf 3375385) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 7449468971) (lf 138551351017536) (lf 7449468971) (lf 7449468971)) (lf 869299194036617376) (lf 140202833862875)) (node (node (lf 1286173) (lf 3440961) (lf 1286173) (lf 1286173)) (node (lf 846777897163456660) (lf 139654083887216) (lf 846777897163456660) (lf 846777897163456660)) (lf 1477224663142154248) (lf 136905372803241)) (node (node (lf 1335331) (lf 3441003) (lf 1335331) (lf 1335331)) (lf 9150449853405433495704) (lf 14966989007) (lf 9298240007368016167084))) (node (node (node (lf 1695919) (lf 1720444884026638398) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 116560312827956) (lf 1400875) (lf 1400875)) (lf 69823216672799) (lf 6376087627)) (node (node (lf 1253401) (lf 3195173) (lf 1253401) (lf 1253401)) (node (lf 35737416622121) (lf 125358553464916) (lf 35737416622121) (lf 35737416622121)) (lf 1613893) (lf 1843297)) (node (node (lf 846764701413228692) (lf 3490121) (lf 846764701413228692) (lf 846764701413228692)) (lf 855785096552431766) (lf 8560262142083443753096) (lf 13355938164705535475754)) (node (node (lf 55528894275619) (lf 3424627) (lf 55528894275619) (lf 55528894275619)) (lf 105015911211163) (lf 12396644407632502292552) (lf 132507192090831))) (node (node (node (lf 29138736029715) (lf 3416479) (lf 29138736029715) (lf 29138736029715)) (node (lf 1053937981860438178) (lf 119858981978166) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 140200551866543) (lf 8389353501)) (node (node (lf 119309428007063) (lf 3309867) (lf 119309428007063) (lf 119309428007063)) (node (lf 132504104607917) (lf 123159932829786) (lf 132504104607917) (lf 132504104607917)) (lf 117111747289283) (lf 7181475939)) (node (node (lf 14966595743) (lf 3490133) (lf 14966595743) (lf 14966595743)) (lf 31339638497305) (lf 129207314768067) (lf 62129722712141)) (node (node (lf 125906229469349) (lf 3416479) (lf 125906229469349) (lf 125906229469349)) (lf 35738221977645) (lf 1794261) (lf 1657386792662171696))) (node (node (node (lf 117108525703317) (lf 3211535) (lf 117108525703317) (lf 117108525703317)) (node (lf 12684992683) (lf 1523770) (lf 12684992683) (lf 12684992683)) (lf 11806208975238779568176) (lf 53332690034719)) (node (node (lf 50031738740763) (lf 3522871) (lf 50031738740763) (lf 50031738740763)) (node (lf 1482805) (lf 128658162139236) (lf 1482805) (lf 1482805)) (lf 47834057990211) (lf 130307766132933)) (node (node (lf 10625756950164884652056) (lf 3440993) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 101717107875993) (lf 15906480325) (lf 139104396091627)) (node (node (lf 100617059360931) (lf 109961363914776) (lf 100617059360931) (lf 100617059360931)) (lf 139100906021045) (lf 188022797295686) (lf 1085498367919390896))))))
set_option maxRecDepth 524288 in
private def p2449881 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10841954d098eb220b2683c6df0eca134437a48f591ea27a444f4d058ec62092681c2f3100d340636f8cff8eb61bd228bc6030a2e033a67ec17700ce033267dc007118e21464ec885096cb2d9401c4cf984ea09bc2434cf785d60caa67ac17508561212679c067061933c603585f299df0f342404ced86ba0bb41e6830a99d721c40144ce98cee1b62673cc11101d339626786f499c70d8c407484f92ba1bd2426c84f1099338620f83cb0939337e229849e99bb01ac186485f90be277266dc0390f7222144bd89aa99b303f40808cd78a92150c5ae4cd597c21bda41dc427107525064eb8940882f12d42bb84f2882b105c0158414866b06c419a831a98bb174c62e4bf5881a2fd2669c3790671333e6678cd18f32209a667cc17104d33360c886d699972e342b04cc995de185c5684cc7998e2aa430b8aa4998f186c3168ace8f37209c3cc879b198d1e5e41387970f2a331e0188cc5881a20aa661c35f1983004c0694cbf8b4e166c40049bb90d226ec4034cbd88a6211a65dc391032603d265cc62f0db5323e204831891d7323c4754cb78d461b4a65ac35d101d32ce5c3880a99630ab43fd4caf83f208e2656c1fb067925662f9895910bf217c655c9cb101532a6430880a927b26dc49e4ca78d46142c3064ca58eb21c1a651c4e90bf1328621b8c52993f10b441b4c9d871e206a64dc38f1031258643489610bfd32665ec89da992f187c40e4c958f7a210a649c7590fc1324643489e718a5323e4ef88ce991b1a0c645c42d107132265df85fe990f273c4b24c8593d22582641c2cb042d32064ca883710c627ba63fc039088231f644189a9122d31ee0ef87150e11243e4ec890e98ef10442078c76988b16246224c79870a30925ffc38517fd31de3ca803098eb0b5424b497d87e60c5a443c97d10bb00e442e888698e70f641d84c718b7a1b22637c2eb061d31b61bb881c98d7045c1e44c698f2200c2633c4091055235643388d491a3273c4684c6597b2263a631c95d175931863ac882498bf13a43834c5d8f22200a61ec7951879316e2298c0098b32cf44764c57888e0cea62ac45d0785314e341883898a326444674c4f906e2d465a889e6914331044504bf9908a2fe44234c4d856a0102625c37710353126620891c90cb21944e9880e988f1a1c3648c458b1620d2621c389103531064ef88ea987f2fcc41a499193be264261ec7970061229e4c288a698771c7440b49cd91ea27a448d486190c22732455c9d7115530e64e689cf123d30de48f8c3590c227344064be38e462f8a619c8390b2e20da618c6b5008121fe01c810510fe22b64ec88ac984f309c4744c2f901e30b65ed8838985717fc2ca883498531ec441a4c2790d2279c41c4c2585c2127a611c69d0aba1932610c3ff0785307e4f38869135e1f7a60ec7c30b9a1ffa60dc4eb006130661bb833a91a7218c4694c178f3600c260ac3931031304e43489e7106930464e58c0f93be2772606c617102d302e309881a919b23344f34c098c2e1a9436d860d0bce167440b85250a19301e30d8816980b11345a54c038cfa20e2600c37106752f365e688f497ff0b842504bfd976e0c2a5fdc86913ce20da479c86711e52fe635b87c500812fde4e5880e97eb102c0184bf397b6203a5f8c8111396277c475830e97df17cc5f6c86512bd25762f98995136e25725f5c5f3061e257c5f4c98511e12f9e4ef895897cb2f6449c4be3871a20725f0cb7d11dd2f7e4098bdd906e2f6e4e48bd993d2279a5ebc9cd139e26ca5eac93d136e27425e9c623102d23264e388c897a30df440c4bcf875e24164348904979b21a45e5c9c910212f2638984e90a7d2f1e432893e978b1e144144bc38c4e205a5e0c83f177f25944e789ec977b0e2440c4bbb910224d64e38934977313a43864bb790222e165c288ea976b0ddc19e4bb3881220a25d8c8b111bb26a446e4baf85da0f641854bad899e1be25d5c63110352ea618e8ba7880e10140184ba585d6279c4f6886910c223a448d88f9061a1204060832a9747129c2b3854b09aa25044eb892a97431c2c384857f0f2600c25cfc70b0e1215fc2764b9d8b562e525cdc25b0ead2e6636f875b0e7d2e5e36f87630e79266e4f4899a972b0ae40204b938af20a040184b9184aa0f22466c9e911992e3e3008a07012e29825c6c579104d2e2e230845f00812e263e18842970f26445c2c9df13952e0e0dc870c9703112c1e14b7f8dea2df6431899496f7025c1954b798d661ac40204b7790be23ac1864b758e1a1c1c38c81e296b7001c0e38b5a96e717b45b8c5eb001d2dbe2018b4c96db1d443ab828d0af200c25b5c1b9036d2da63e48b678f8e01025b2c87f10e700a4429c85310e52d8e4278065109b21340034b618abe1d525afc06500da2d760038b5b805221344eb887096b327245abc9e911e92d5601c85bf169f2d3c43e4b5392c22d4643489c910152d3e4eb894e969b1e343c5803096970fcc1e14b49886e20da5a3c76d168b0f8c4124b43901a2bda5a0c007007221444ec887e967f21fc01c4b3d90c2278259dc807101a26ec4f489c896730dfc07a4b378bce17a40074b3586a2203a597cb2f16552cce1ae8a56965f2cb459781df1663295c1b38a18965f2cb41aa835103be2872596c343062e2cae5948a5706ba28da594c34b06a228ea593c1350061) (q (ReplayFast.packedGroup 6 0x1c6460a4db386f636ca6adc7171ab539d61c4897c9be70e146f94d998aee3662739c719103939c640282f503921bda737c17b06b61202736c02f083939ae00d80f49cd315743aa4e678b8a14da732c01f047608f40d882069cc71b6436981930c7539864f388369cbf1dfc4144e5d8aba1d3a72dc5ad0b3e200272cc7fd0b42200a72bc34916f526864db89a093bb27744074e55803603da729c1dd0479394618588ed939e23b24cec9df1339393e099849a9c9b1e1c3a785770e0d27764ee89ca9c9705941e14e498ba61b62723c7c11c8b1efc0204e438f021e0c0184e41969a20a271fc253078121f643e80389c7b0a0412f4e3b8d4a211a71cc5b10d9138de28f8521094a135a71ac2a505460ca2719c43f1c631a2441c4e2f80ce0fac1864e2d825e0c3243cc02912f621e2715c68d0bfd38a63ac870c9c4f1d744124e258da2200a711c7fd0afa20024dac9b5136e2602710c6171035387e1fc882a9c3b187c40d4de19bc21f7270dc191093931f663e80389c3321b4428c851000d214e166802910a6238a497c9c7125d385e14b82950651385612c83c0925b27644964e1387f220a2708c7231bf925964e789650c01383e39188189c1b1d6c5614e0b803603b2704c1b50781381e36387e49c0b025c5004e03977e34f2700cc99104937fe1e589dd93be27744124dfd8c6620726fdc27d078137e62e786d4969f2d3c01c4df784b60f026fac677106937ce0ef897c9be3056409981969bdf062c08a816c9bdb1c7c40c4deb8e3220626f4c7231ab5379e391881c9bcb17544004de38fbe37864128c0f1361377e27387069bbb023419f4ddb87920f0409b8b6c98d31e143a8479f8f2631a23cec79d005e1e7a6ecc6f70dfa1b842694dd785e610dc1d84dd5969220dc6e9c42714ad11ae016802b0f4111a6235803b08d1374621f8dcf8d2e20e26e6c2b304bd372e34086c91b93161c2ff4dc7805a00bc2094dc58706206a6e1c16b08d936e618d8317027a021a6d9c45101560cea6d2ca8107a62a62695c2f318a310841944c098e3e34aa5fccdbd17f2302415587c510861a946de8db91b6636943ff8c51149230f46e0c411105526f64ef89bd100d367e0e98708981336f402081670bba057460485e518a2367c38f8819071a290c522864f147d367e6de80410d6e059c6dc85e70a1a183430f846508ae36f402086b71086209c41587e7103231dc1cc4c519b7a31446cf8dbf8f8a117c4224dbd8d6a2e226ddc2d70f8a2002618c6b718613146628882a9b73186c61d4da988ae0102628cda9104e1e3c3f388170c2e17946284db788ca211a628c80918a236d65718db18c9e2bc26d4c843108a1a9435a86b71b4636a440c88170c3e186c6d8838108ce0aac6d9c7fd10021e542eb4db185fe36bc1cc4da9908a210c35a86b71b461c4438e871f1b4a36a46d7c463008136a61e5846705561ffc3ac877f0bba36a46d6c2ed05d629526d4cafd1a8a36a46d68359068e295a6d6cac11b5735445564da99a8a287c5108da7899e2dfe5bf88069b4b1fcc4134da388aa01026cfc0411716367a6d0c04108ca367e35b884698a3314456088270fce367c40b861315a5367e2ee8ad898a32bf46288ac09b3b193425e856298a31ef46a285df18a1351636f8b0898a31ef44138d970fce0a343ac87c51b3a17e42f085e3161a2b8c40c862b0c4e188c0078c3d0686282c5568af1080619e41308a7f1a0629941c08c509a07340c6a28d3c98a30bfc0f48a2b036e071400981eb0dee31441094d9d904e1f9c6ce487d93ae21f25bfcb7f138136765868d9b8bea205a6ccc4b50ac5365e09e8c3c9b2b201c6a285fe934f275c4d34d938072027c44189a911393646176830a9a930b2c3f2495b939e256a2fec5fd0a3d264e4e789929147273c451493f9a9224fa6c7c9e11277273c49d4d8d93c223e419548ff924e23fa5efc42d06a22f7a6c5cce1106d36261c884969b0f2f6c41a4d859afa24826c1c7a9106d360620f83389aff27bc3f18d7d936e26d26bdc519042d35e63898c5e97d319f46ae495f92be2fa41864d77884e20da6bac75b1a45322664488349ae7025c1a78d3d085a352c1954d718e26200a440c881007135be3d487fe930726144c14d6d8eb21c226b5c9e511e60c2a6b4c7dd13cf279c4f489ae9acf020407b4d65870603d26b1c2eb0615358620f87df1abf1ea4422439b873602041cf4d5d96a220d25ddcbbb0071356e30d881c9ab301ac1874d57885a322c6aac3291aa727b447cc9cf11f135460e2830b17c22eb26a7c0af06f603d26a6c3cd0761352e4b38d49930a23f26a3cd03065226f44ef88f69a8b258c4ef89bc9a870b2c10a4d4186d6204269fcc85139134f604b860090cb180443289669a7334e41864d3b85961f7a69ccc8511d134de3d588349a6b17b408c48698dbe1d6c4344d338f52210a698c381067934be6598bac9a5b0f2c4164d2b871a2062438c0290a9625044384d2999661bda693c813170e1bda434c7ab10d220d2692c17b18e1348e36f86f69a43109c6014995976e0c4a431c863132a1bda68fc3691021249667284cf12b9219e433892490d3279c4348d1d931e1bda68dc7ab1a331a0c41a4b3d967a341268bc0971a2b0bcc1954b3d967a264a689c377062d34462de87dc9a1f16f43f244cd899a1bd2686c0971a17) (ReplayFast.packedGroup 6 0x1b9437387390f6a190c440810110a925ae1b08839087210ec41a880f139232142ff8601095a165477f8881037625ac4454f01937a32aa77ac9cb1e210eae1d58afc99230b043f1496b90aa1ce477a43ab9dde17bc75f896b07562bac57c8a5116422b6c5198b251df6071478a43ab9d7e0eac56c8add144629041b08efb038a309c17689cb13922a3c4c88c4117b23b841858839106a2b541eb83d5087610e436f87b50dee2cfc3b2887287573afc6488a53142e29145278a431e02202c5f489cb139225344de8c8517b20be417d85ff0c0220e42ca815108720eac440864309562152648cc911e2d3c6e1eb8f19887610e45b24f1785da26ec4e48f17101628c278bc2ed13762724788cb0d1df70d844064c919e223afc36f8efb192228945728ee1184e2a4277dcb23146a3bec789c98b170a32d2648c6df1e2628c45168ee11d8e2874406842719222722789c5ef038a309c7898a9d06c2203478ac9cb139231046428bd90bfe180477f88389e271b7c78a8361101a2f6c7894f159dc22c52789c1c50dbe17bc7708839162a0d8440689cb1392310464285ff1dfe1802788c2ed1d7e2bec5138af7184e0d84549880d1dc2272c57986df137925ae75f8ad312d62b8a787c2f31db13c3640d837d070627f24b5c96b15e13c2e3158dc492d725ac5244f09811a0cea780c8050dc21b8c36f8a4b1dc228ec2138c5313da27ac4f78c87120e35f478085fe9e0f04045ae4f019056209c1e587590efe0ec41d78a4d01fe040469d88550b2a0a7c440496b945625ac1768f07137626f44c789eb10723c02783cb0f0dbe3c1c77d8b1913160d641e68c41104e24743bf847f05962c7a783c6e30dc207141768c5313da27ac4768c87120e180441583cb062236441d88045068e0d7c07f88511e0b226404f4eeb8c563baa4b5c1c505da17bc4b589bb11ce26f46ca898f11d224a44f586011dfe3c0659281c51e013c0e44988749e033b5c37b4eff82a210e441a859510ee21f444a8ef985da19543288ceb07aa0c446c8804506be01c24b5cb0f12d6310477c4efd80e221344474efb96323b845504ef993161b7c0e28ef710560f2c6c8834306be206c31589fc9def3b845844ef58096190a779c439106a16545dd850092d71b7c7798b191dc2209c4158aa10eb21dfc1e58359163e0b2c4b54ef3984e3514778cee1152d3bbe6da8ac09ddb0bb44de4eeb872a206a774cecb02053b9e42a88ae9dcb13242804ee387062062770c827105610345a64edf8872364a76ec89b11013b6e7428ed9937a27aa76bc759104d3b560be885b11753b4e2c68501000e24da768c84d1d9f1984675494590aa2512766c67915e1309e2138c2713153b2e4568b3e9d9322440374ec79d8e0d9c1ae8a169d8f28741b08a3a9d8b27b44308ec3901a3b06760835506c228da760ca17069628624c5c3cd13153afe75f8ec115be1a345674ec18cfa1a0c5664ebf95f62b7433c8aec9d7b0bcc1944ebb849a1d4a75ccaf70ca62ba275bc59f0b5214f275ac4211d670f4c23f4eb184b6376a757c5bb0b6e2d92608cc111a093ab6041840706313aae7558a1906d627e2755c35706aa27d2754ca670ec6298a753c36b0026085a752cafb0ca62bb2751c15f032d3a863cf80311d3f13ac3864e9d85660adc0db4e9b84b6390c3a84e999c861d3a74bc5a90a213a56579865315c93a266e98e889d27109c21b8a569ba720e47428dd29d1b3a34748cb190ec62c1a747ce8514d234dc5334e8d96323a1c5834e8b9a8a1d8c37a4e8994e2322c52a4e878dbe1bd24efc9df16261d8c5804e85886e20e2741ca7f14ca0bcc21b83ae9d0300ec3e84e7f8b5a1f4473ec03b0d7539ee0b480b69cf3139429b4e7189b614da703c169017927a64f48a19069e27d24f4c365069a27e24efc75d0eda2bfa4ecca31150a293c4e18b0293af298c4d48a36939f281404b8a5e938f02c419d49c585ca0a1c13d875093870f643b689c1935226fe62c882492e71d3c4b987a6936f1c344b6c1b312d926a60e28bae931b0c6c18c828903c9262e1768359038a0c2a4c4c421069a11fa4c2c62712f71c5c40e49738e9e0a043ab496f82f60d94243496d84fa078a4b5c91d1362381c243491985d639c2014c9190051001e48c8006807325ec01c485992f621624aac97b12a9251e4bd8946912f25ec44b4877935221da42dc9a910b5215e4d488569117271c4454855938e2152481c9c7120523064e388c09137271c44d4893938e224a437c9c710dd1ba64ec86e892cf27644b9494393b2250a46cc9d911b122fe4ec88be91232764448488d93ae223248ac9d71229235e4eb88d6918b275c46248b5939e22d2258c9df0961013e4ef804e929b277c4b6490793be241a493c9e912d5055e49381569107249c441490d924e2432454c927115121ee4c2887a929726144b74929930a259a444c9b71111201e4e2880691cf270c40348b5937e201a459c9c1100d1ba64c586e8911b2624374488b931a1ba22ccc94d0b3122264a58598896324a425842fd91ce0bf20abc8b502ad22164598156809f22240274883911a013a43dc88b009d00e6442803890ef220c01c402990f600a243ac8750051216e43b8028800f216c003485990b2001a42bc857000d215642a80069cef1b7c6d34ba586922e9267ec35b19f938461cb8e10982b))) (q (q (ReplayFast.packedGroup 6 0x29327dbc06901a53ed637186e110a13ece3418600824304845784fb18ade17ca7d7caf50f562bca090c121161d3b7e25f870a875706d412e430788763b7a090c12107560c1c5884f83879a3e0a7d6c6331f3d3ea6550842114dd3e9643e82c519d534764dd8d1c91bb187c6e24307860e23747d28a311f523b1a7d5cb5110713ea63cd8a2905da33144138b4d145a3e9e40586df1e913e9646e830706c22c327d1c4cf0be53e5643780169f270cac5354f8d85320a8c1084f89895226f27a3cf63167d3b761958e351dba02824cbc5e515b114567c2824a860f0bb451588dd06b20d7c54b8cc5060e265c3418f951f1a14544134ecb9e8e263a4cbc2ed14560c1c1af8f8d104e3e247cd898f132e32145ec8bed107210ec21c8ecb0bfe26ec2ca84ad0dc62cfc7798851099e01942f94ecb998a1e5c5a68ecb0f562b4c70e8a0e9f1b07147c94307998a0d7c41383070d063e540e285159f36263c5a68f471d950c1e1a3835906be209c41a89ed13de27c44c98d7d13060c1c3ac8f9b1f1a3c343cd879714122c0431987dd0b7a2aaa183c35f06b207140dd81c1060e321c4ad8f950bfe19943308f63116a18042f984ad19d600a445c884d1262026426a817d0a2a1b227cdc759198a1bdc5a68d449d972b5470e8a0c91bb28ac76588dd1f36209c7c488270eb220ac1e58d9111de2df47708d450ded3e6e7658f9b0d063e762f28ad29f3728ac46e8f9b13da3e627cbc4cf0df923760e28f9311ba07147cc8683104e3e5c3c2878f0bca2b5c3d58ad4976304145d8824a9f3320e4768c427152d23760e28f9311ba10ec7684f93904e3e26662879b0f2e2d347bdcb010f562bfa46ec63d13e6219c4f5890713da237454b4ecb9ef61a0c7658f9d1f123e641768f9311d2209c6628b4d0bca26ec7d0c6df15a93e7e38b88169f3b27b47cdc8ed1f253b2e7bd8683145607147658f891f331e6c7cbc5e515a13e267cb88369d9728ac0e081c51ef61a0c343868913da27bc4768d7d1ef23b2c4138cc51f113e5e2138f8e9d9727b44768f790c7a3b2c7c7c5e5151d3dee515883513da23b479c8f7b1f1e3e4a7cac79b14122b4470ec3951c393e3e21d88351da207147c5c79b15f93b460dd81c513e6219c7bf89ed11da3ce47bc82ed152a209c3c2882b15320f2c7c2830d00ca3b427bdca2b106a27b44768f791ef63e3c7c98835038a209c415840d1f153e3e21c863d106a27b44f5890713e6219c46e88ed1ef23e3c7c9cd911f230f2c4154f8f93de35f40e28a95104e1d643c78a9b1d5e1f727bdc63d106a27b44f5890711da3de4176882b07963dea7c6c79b14c53e2e4f78d7d1f131d6461e879b16021f7c3ee82c11d5d23764768f7905da109c1e6847f1b220c341d883af057e0b140dd8065020a22bc45888dd04963e1e42a8f858dca22d27c1c06b1cde31241864f8184a21d427bfc3cd1efb05d42404f7b87620c3402381051162198442d4f7985da0f5c7bbc06d06193b2e4f9886713d6241c4f688ed05da109c1e683b1075e0c3423f8047020a0a4c7654f75802608527b9c8ad11b2092c1da804702093dc646c8b3e9edf004c29045bb8ede16ec3ee4f57838a2edc6c8487f838a1bf2090c3ab161e04842ef8aca8243177c51081210d06179455c4869853e21fa090c2ed0c7a21a455f879b151a109c1e68359024220e2434c1c5184e2a343cb8ac510d23d5a7b6cf6507613dae370854c9ed3133c51e4f678f6e20da1d5c3ab15e13d9648689f287570eac7ad4f638cca19844394f6186c23ce61768f38914b24f44524f5f815e0dec19d4f5d83661c327adc73315c53c7678e881a9eb312bc42a4f579dc22b0a78ecf1d152d3d5605780f09ea7109c1b38c2e9ea33b1c4064f4f901a2f6c7424f4d8c26205a7a5c6df16753d264de89ca9e8f1b7c4dd4f458e3a2c7a7a1c6e513793d0638587070516078a79fca311e3e2c6a79ec2cb08fd3cee057833a9e730f5479bc1c106153cd610b8215034207da1d5c5dd07553cce165896e9e6319f45784f2f85961f8a796c94119d53cae3888f170b7a2c2a1d5c3ab1ddd25864b089c89e531e144134f27977e20d239ccaf10e67193c56043ab87561ce43998b0e9e4b219c4f94733962229243998af09e471c443844f219e1a297278fc2cb06b211fa78ec39514153c5e38b8aac9e2b0e5440f47339d7e2b4c3998ae2824327b44f589f311da241c433830d076239bc2408121008e050c0828071112622ba77ec43706551cce3998a2a9df327ac41a473385da17bc399842706b20f3462989ed13d627cc4768c87116a241c4338d91061a17fc30083b11cde06ec02284ad01fa3bf2399cf171e2a2a5c399879716151cce2f78d370f5627b44f589ef11da321c4a68d7d0bfe180427b8ef90e662ab431384e91e391cce37386e50e653be637386e50e2e2ab4399c5bd0fba3be439981010c853c7640f853b072a007278ac2ed137a27ac78a8f179dee2a5a78acd37161625ae3cb8a968e7317bc1d586eb1d7e1ce45758af914a22c8456d8a33164a0bb41b0880f13962724620894d137a2f644b5473994921ce45884ef9909a223c32a86511df20704675473995a61ce45154eff8c5214d239ccebf1e2e1ce44f688611e213bd63b088728e733bd44a68c410dd62c345718839084e10e421d88350bde25ac5498ee115e6) (ReplayFast.packedGroup 6 0xc3c5b18ceaa19713443b7887e9def0d8440689c917b234dc77b50bf96122f142068ccea16f0d7c67982ed1e72409c85b8f18a0e73b8457f4f9586c22fda768d0c720e63b4454e8427217d3b4640689d510ce3b447ca497990ee2cfc4bc86990cae21ca864c14f206941ce86082ed16362a6c21383cd101a272c4e48c41120e2f6479c8ced061a0ec41d78c33106e06ec0a78047053e00e459f885111be41ca863d0c121862a5c862c427217a3c9441c50c396363d4c54d45fd988a164c28f457199e6004c79c86970d2a15c441b87b310ee2cfc45d9077030216e42fe80d08ae320cc78c85b90fba15c47b7505798820d84176801319e606040689057209606ec4de81ad042543061b08359153942e685c8ed11fc627544338f95a17a2a5a184c8811f2a0c2285fcf3f079a423648f891d123623b44838bd91e7236441d8908d075d42f61e68f3ca177262c57050b985da1afc58d8a9b06c2109c1e690b9101a272c4e489d51882241c5ec8867061a0ec41d78c33106e1204094814f053e414285ccb1b06c22a6c1e68f5716020bb440689cb18820c34840805d158a40ce3108ca29f6306a41254309967e23644568f6106c20bb47bc8869137621cc7d882ed061201941098105035a40ca716c69518823de47164f3f953a0f3479f50b7838a1dbc18786f700be3ed285ac365203935fe3d982c11afd42ce3ba90b1858e1f92857c3db215b1dd441250ab90fa220447088c9214e3cd2854c2771049429e167827307b62092852c4390876217478c89ad07b61ee4851c76b104935fe6bf8836a143027c300509f86ca05ec242509d896a15dc277492d925a21cc0e18dd8a037109c80d509b8dca215284ccb851df5425e27d85fe814301140505051a0a205fa7f4c1af1fd14256476830ca10b19ac33690851e31424e2df87e09f9f07147e78fb49f830bb41ec9081086e19ac3368f1907aa01947e050918c6625ea804c87911be0f641769008a1070f6447488f317b2279441a88250f6219ac3369082a11f10e421d90271e3241647b944f9887210ec1ec82ed06be41dc7178baf061a409c80188750376017c2da885509f24192846cc33106e06ec0a7829f206b2cfc3d59034a1170b343f2508993b62f6441b8fd185da276c48283af053e00e443b88df11623f42843c7090e1a1c5c2764f8f9f1e2a42840c35f19b940265d790092101421616387750fbd3bce41c843b1d0a3bcc1838604a1071dd478c4fd38f663f4a840c3b50376092a83fc62b141540be1ad902ea0fb0234300507b8f563dcc59f4d65815e187c6b250798b7a1f8a83bc35f19e63ce44395075884e3c7e1e68f1ea0e73d0c1255071884e20e27f8c047076d0f5617683d51fe141be3be8706a0db2144813506b86c228aa834c96d0ea9419e46b824aa0cb21cc6758b3f109a1ec42a28888a0c72c5436f8b02a0c3109c82fc3cd1cdd41762de812b0d91416e5a88b0ca0b316e43af87dca0af004c66180a381a2017c051505580261472829c17d20a321dc45d504f8ad61b22812c013204941362af800ea097024442889bd095a17fa824c1ff0671411e09a805301094116483891ca087177c571504197ea20b21ebc2ed07ad40fe2ef85dd1d7d40f62ee8a8ea077177456b486985da0c341d883af00ca053c4344e2da04e40ec2b5887287af0f5c716503b9066409c3ee90398ae621ca81bcb3f206b2364125503384960eda818c7850e1933ce17683d719e540be1768f82a05b0ed4815c23f0ea13f561b08fd4a0530f6c412826d075d32463d98c90a04f10ec21c8b3ea04b31142ca851e9dfb0bcc77e501d884e4072811c3af07660bec082502196c2003a80fc5750bad40761e9901b82f6120280cc595060d405e32c8abc824304845785015939627244838bd90762190441c4fc7920e401a090cfc70242404e3298ae2a023194c3318abaa01f198c560414b8296012c082500d82a2051c068500b82aa1a0459f5009829a3f62803c047076a26f414e8fe8a00b0bb41ec88250ae62f3c8018127025e0ec418688ed121123ae17683d9104a15cc4759003025604bc71788a101a5400e337897590b625d2475c1c11e7209cc4758216a00304bc7ffcbb706193ff62b9866f12ee3f540144ffb889e01027fccceb11563fde7ed8105029618025e7c2ed179d3c0e78180709d171cbc7454ff5808a18027f9c71117a13f1e7e38fe69fe307041884fef86fa206a7f6ca5b151a2afc55c8aa306fa356a7f5c6130c56280a7f4c73504953f9e2ef8ac09fcb21847f1c80f16193f862ef8ac69fbf364479c8fdd83762d727edc04b0c013f661768f39061a216c0238fd7916204127eacbb71ec13f4e43c88df04953f4617689e113b623b445a890507620ebc0d7873b0496008c0e081051f9f01941884fc985da0f647e68c3313da27ac47689071ef23ce41d8866b1f9222ac6754fcd85da0f6443b887d11623f34412866b0cda33ac5e7cf3904da2f3c4744fcd85da27844ed88ed120a3f241d84fcb8e76092a7e4c2ed1ef20c3403281049f8f04847e2c66315e130ae34a8c2a9f8716542ff4fc1860e1802786cf0d13f13c8670e8f209f7f0d8417683d9139627246078c41120e20947b08d911ef20c342b981bb00ca33ac43a8855137622ac46b86e5020a3ef612583b4824304845244fbb8dbe292a7dcca4b0f56)) (q (ReplayFast.packedGroup 6 0x258c6078ff9a15e3f027f2c3d51f83197432f8f1892170f6417689d91e72242c374883913da27ac6438861120e20341d88ac70cda19ac32c8ff88dd33f0437489ed10c23f92374cbaf03763ce44e186e91fcb203432c8ac68dd320d43d8902711b234dc21c843b05da0f6418689cb13a2303c4de88250dd212b41eb865d0fae3f1c8324fc188723ce41ec8fc113da27ac4308c0f120e20344128ac70cda19ac3ae900892c325844064fc1906a1ec469b843908762ebc0dd8f39204e3f944b189cb101a3f045635019921a27927f2c2ed07b20c3448383d71ee527661ec82ed11d223cc4828bd913ca275441c88351a6e2094857880d0f521ec458a87590ee63c64093902c92171afc2ef890b1072252e7f289ec92170bb41ec830d00ba2ebc0dd8f390bde0e8c48589ed13d627bc4308c0f101a20944ec8ae907ae19742fc8ceb10b613a446b889515663f1c27c8070921710e45d781bb1e720bb41ec830d0bde270c41a8d370f62426480c90271122236412590a5076a242448588b512961ba42578642a14b040407e8070a0332ebc0dd8f3905da0f6418683d72031426641a87b11a6e2ebc0dd8f3905da0f641868e2f20320bb471787b1087210ec79c865d16c9406621c843b15d2203481389cb120e3dca617cb1b06c230bc56b85dd158a2edc1b083d905da0c34840805d141e064c7aa8f4f14d13d561bd8f54985f0d841ec82ed185e2b1477d89cb139231046428bd9061a42043008ff50bfe20e47429019106930be1b09099185e0d841ec8f5716020bb4186805d0bbe2b9c83d8ca3156141ee1b0880d139627246078c8517b217fc41a812f0cba13f48524309861228aa7b0c2c308fd33760c986d691370d6c66e43a58bf21b7436b859f0af6205c29585d886130c2417681211ec20e9483d8b1d153e109c1e68359113541ee33b82ed07462c2c86d86310c46185c31690e120f62a3c55c8a03079a0d6485e8c4921014386413882b1b8e0a3420981370276193436c859b0bb1436e33b83a321b542f621390bca1bf1774569507b85da1a5c34a868d1522109c1e68359217a247c48e891b11da241c5ec8d91061a3ce41d88e2d106e06ec091907aa1b71b5c413882b21b304ec862c28d08250e961d28b0ea0e72cfc8138d7e9f37436459f48a580d60d7c7bc9077030216e42658cc3114a3dba1d2c2ed0d7e2c2c86286310c46185c3cd83a51992280c55c81c506be01ac770830f15aa3b2e4778b7d1ae90e963cd90c50c5a188c31882ed0d2e1a5434683a506be28240e28ee1104e28347658f9a874b1afc83987ab074a23bc47488f116fa35f45ec88a71aea38b45048abf15562cfc035905912ce330c0958670874b0e944f689931aea282455f90d715550e963d58e2d106e436c0e28d751b22263c1d2899b1731436e5048abf15562cfc83b90d713664162839d07321b623c45f690df1dc2283286fcee115862abc443c06b1f451a66443869892f31b7c4bc8d74a18b19dc86250dd8dca2d0286dd073105607141e58d90a1b33ed44dd50c5904e20ac369857d17e93d867b090c4a1af004c035835f05da256c45188ed116a17cc067830f19e63ce426584a901223f72862d0c51615431e36b86dd0b3e1762862ca97216f0d648624f6196163d845874beb899e2faa6bac1c51ae9423630b8ad29ec31e6c57e81c51dc23b446a289ed13261bdc78dc75b16113b4669b8b08999f188c40d4309861228aa5b1c6a70d460102184c30921820bb4768489ba11a42f2184cb6316162c3c090889b06122c324bccb7d11650c260108361101a272c4e889c9188224f45ec83091c5a1e6c66787ab106e2d2421d8f1b15a217745558979157d3c6e1b0880d139626747ab83a51731333e3cd8cce92f33d841b086bf1ef225e462285930bfa146c00984cf14122b446668a62999f0d8466790729c5b10e460bc7b3106d2a9e3cc8c1686130d8440689cb18823d844e48bd913a235f434a868d0f360c2455387ab106e416478d85df1c5a42da82bc4cf1a013c6e1b08ae11e363d5a553c361101a1e6c34689cb13220c245538ee115fe415c56150b786c220344e48bd9106e107c5a489cb1882264455f8a5b1eae42dc1e590bf940242e60c9837b0935415e7ab84cf0796342443f4aa78bbe3b8457243098d1a0d8440689cb18820bb45538aab0bbe0714551830f00d60c2277bc1930c4a1b5a6a7c35f068e28446668a6a978f2f1c478489b82422c340108d4f1dc20d8440689c917b220d43d88839087210ec69b8e851396274c4538c8513a2234c23986bf155e2b547478ccd167e21f44408a0d116e226c82b4d4f86c220344e48bd9106a1ec469b8c851396353c41c843908760d841768c4120e607141878b3f1fea3ed44de4d4f86c220344e48bd91a6e42fa666c1930c32353a5b1c12116c6430485c90c696c73bdc5858b0d161e0d8440689cb18820bb44c88121199a1e6c57e81c521962d8c4de4ccd86c2333c57e8677199a2b025b1c6e10dc62d8a184c361101a272c6208f6113922f644e88d7d1c5a0c2486ac7ab106d0c2634686950d2e0d8440689cb18823d844e48bd913a2234c6be890717ce38b441b87b30611333e7c88f56999b18846668cce9def2c2c77b8b0ea1a71a6c36b4ef79dee2c32868c5bf0052255a867c643020203f4866c65716b92d8e1768f391ef2) (ReplayFast.packedGroup 6 0x3fbc54d420d86120f64090820d12ca27644cb88a1114a13041af8a110c32189456c8ac70d2e1a54121d08907b20bb441290af0cda19ac3b6875d10b621d443988b1167e38b44f689eb116a241c1d783b104860414001888a914b276445083d905da1a344868ad913c2186430788ed1422420456344c193b222841ec82ed114a27844ed88ed120a2f646bf8baf061a0ec47168c33158e06ec0a784c1167d22964ec88a107b20bb435f90050cda19ac6bf88e921023db450886970c322b62450c833114a22841af8a110c32189456c8ac70d2a353e81689e31afa4212452c427087210ec35f86910d1a409c43e8ad9116e185430c860f1566284456388a518b3316481648a190660f6417688a113c2278c4ed88ed1afa24145d7830d1e7206ec6a78ac721023de4508862f0c322acc56c8695211d353e3078d8f0d2a2b62450c42708760f6417686bf104a42bc3b98d4f205a19b434a885b15b222ec30a861903022acc508806b210222846614d4f8d7e2b1c31086251566284400988ea932f25944ec8677132e3cfc1a1835f068e43045088a6b1eaa1a3456c8d4f1e7602bc0108451089e183428580409eab25944ec867707b22ba42f28ad90d2e1a547aa89db17b220dc7e88fe09eab2ba4860835f1422064c1ec8825215e1dcc36a85b11fc219b443990729e7f265c4b283d905da3cfc3488693121a27844ed88ed120a2f645d78f39075e38b441b81bb20692436349869107b20bb485786410cba197c1d88873121a2cfc4f98e2c9e7f25944ec8ae91e7e276c6bf8fe09e7f25944ec83d905da1afc41290050ee619b46bf891b11d23cfc186908100ba28440c98f6d029e1a5c0a983b115b224247aa88f91f253db61ec82ed1f923f647b68e2c9aff0f64176890517b20ec47168c33029e3f324cbc96513b2107c21b8a6b1afe0d0c1af8a111e762b64346896513b2265c4f18d7d10662ba42f28ad90d2a42147f04fbd8eda1f726bfc96513b235fc47989e5132f42bc4cb8ae90d223f024cbcfe1200e1a544cb4d7f93b2109c54e843714d60f641768baf061a06ec02e8d7f13b63ef43468ad90bba2b1c84090649f7b2414176830d00ba3ce42138a9d086e29ac21c843b15d2177c56390811ef2019450881931eaa2b6434a902713763dcc37288509aff3ce41ec882507ae1dcc78c86910d2a265c57449d987b20bb41b0880d139627246078c41120e2f6441290af061638b41eb87730eba06ec4ec83af1fa620da4ecc3d705da0f64675900911ae19047de496587b20bb435f8b1b06c23d5c77d8fd5139627246078c41120e2f6441283d70ae621e44d1877b0dd2242e1d78731106d1ba64e58c0f07b220942b98c4106c20f5c21d84391e321a447df8ffc841b0c241ec82ed02421afc485820d2142430c374883913da27ac46888ed190e303c4838825215e0ebc1d887730eba049c4398ceb113222ac6bf835f068e284430c8ad91fca3fda374d0c30dd20d7c508862f0c3218945598ad9158e0f5618389ed13d6321c60785ff09fa40b2183d083086e20d43d883d5205a01944f0830712c91ba686183d905da27645d7830d03761ba4310860f0c4a2acc56c8a110026363c3d885b509fa20d45f2851e9b1f10e421d90270983130444046e987b20bb456386e921022b6430c8a1089830f6431086251566284402f907710aa1dcc2dc84c1104a363c7b750c387b20d844068fd513b2272c4e48c0f17b2209441c88351c5a0f5c3b9843b0f622d92850c3d916360d847ab8efb1faa272c4e48c0f18822f644128839106a0f5c2b98f1910f21ed44d1877a9217430486190b713b22a7440689c917b220e44858834a0cb28440c98f54985f10e421d8efb177319647df420d86120f6417681210d7e30bc1069065107227b44f588d111da303c4838825215e0ebc1d887590ee61db43ae8d7f06c20d7c1a38ad9160628445358d4f032600847aa85e500ba2ba4188865903722ee45634d7f824e0bb41ec8baf061a06ec4398ceb10b6254446b8895049600cc01b82c11afe0a6c7ec85bf042a196400990a4a0cb107c21b906506860d841af8ad914d63cec50850998a12003a832c43907b2276479c906513da27ac4308c0f120e20344128ad907ae1dcc3ae90090cb21774563506593b220d4586890b8f623ce41ec880d1396303c41283d70ee63c62106c121061230bc1ec82ed12160d841af8a110326083441c89ed13d6303c4838825215e0ebc1d887590ee61d7411f812719d62c5446b87510eaa169c45a81af04960a443e84fe5990e03fc08088b5013e06bc30284ad109908364858361041a23a4479908317b2279441a90af0f623f04779cfe115d1083621c843b12160d841af8a11068e0d0c1ec82ed1fca2b1c77989ed13d627bc6438c0f120e35f441290af205a19b4335875d0f62216c43c88b1113a237c8328659041a0c42832c0652141083617681bb041a092c3f183b50b0e052c3024ef385da20d43d883d500ba019407b83070042144c81689e1190e22d430284ad1de540b6857900687ab0f54803c66d0cd63c627f2c90b06c20d7c508834307b20bb42f785df15d23f944f589ef181e241c6be8825215e197432f87590eda3f04675885b16061ec446b8895205a0c440388001200d40b60dc820d0e1a1f8c27485b515653f9641a87b11fca0174078808d0c02)))) (q (q (ReplayFast.packedGroup 6 0x322466385df198e0d7c2ee8cdd13923f8a66ecc85155a004c5698cdd0d1a17fc27d84fd20d933761af8ae919ce23aa663c35f158e2a8c009880f139627444e486e9181e24f45ec883511d640947e04c89883e1c4c44e870892d713e44b58b0e98b3188c7f74bfb987a209a4b5c42712d52fae0e28bea97cb1e3c4134bcf8d2220d25e4cf431fbd2f1e0c9837b093e0a1420d813d0dba03dc2ea8020970b174c36e49c3952a298c85c8a08913b1e7c0c8889c932f150c5b2496585be1ffa486c5d51791229630085ff20961654813489d893a1fdc36e488d8326126a445c3cb10562c3a28fc1f7059e084227cc0a31455130618383ae861301ac6718b8506190c1e0d1826904950a6e3d884fd1911090e2808602841b069c0e540a38612048435f820d05360c1c051851f0c62188c30b862d05da0f64260835f1402280c27c86970d1a090a444cbfb13b5130626083d905da229432c866b0cda23a48408a030d2e3db2260c4c112ca222228fc51f06b20d7c1a3889d07b20bb444581c50eda20944f089db132623b44828bd90dee0ec47168c33029e3f3c59f488b8a3e0d641af8347113a0f64176888b13b624145ec83b1106e30cc0a786411fa1222e28f8359068e0d7c44e83d905da2094857890d0cd619b43ae885b10e633ac458888b0d2e1a5459f8e2d13da27ac45a8907075e0ec44cb888c913b3c3444e8ac092cb0f641768c0f120e2094857890d07621dcc485c127200522767758a968a3f147c452891b11d242f444e48a58cb235fa44ec51f0cda19ac1ec865905da42047b6814f0d2e054c1d8890911f20cac4528a969113247485e4571837235b228fc3d905da1afc28f857113c2276c476890517b22ebc79c83af076238b441b81bb219115c648690048a3f1a446198c992009028e183829b07b20bb435f8833014618c431186170c5a147c1af8a0109f2353a28fc2ed07b2109c26084f918b23ce480344f98d2a164c2c48cc71406004c8408bc70a3d13065008ab915461a3400988eb13c2278c4ed88a311da24ec6be8bd90ae1028e14d8307014613044f18d7d11120d7c213843709f23c32445c8a51f1d13e641986770cb2421434a8cdd09f1222621c84c113c2276c48282ed07b223b418680651e723de432c866b20123e147ef44c1884e10dc81686590d2a130427cc4271f1d13064448fef0bca2972051c29b0146109c21b835f09f2242c34685df1111028e14d8833084e10e421b843b060e0f6417686bf09f213044f088ed175e0c342ef88890d221a34813887d10ee22dc44e890b20ee38bc3b981811116028a485d03d114b3c8478640a39146028a445c20f1bc522265488fef14bd130621b842709f210e41ec82ed0d7e209485787730eba0f5432f83d7024e23a448283b509821a5481388d9049606bc4dd44f9951a3fbc52d44c18bba177c56643d5a0061a4478c430785360c1c1ea86310c46283c562835f09f10f561ea84c109f30f64176888913c2276c476890517b22ebc1868f39075e0ec441b8c330376019427c488987b20bb4412866b0cda2f3c43c8873134622243bd89a911d224145ec83af076220dc619814f053e2cfa444c2ed0a2a23b47c2830d00ca3f7a28ac90913da242a1eacac507aa0d7c1a38a0f1e1629a21eac3d905da1afc1ea89e113b623b44828bd9175e0c3479c83af076220dc61981bb008e13e60a7829f110200e442a88df0a290f5656290050d1a40ea183c29b07b20bb435f843b0872109c44586310c46185c3168a0f158a2b5c558908100d61a54478887d114e22dc661866d03010a6e1ec82ed053618c431186170c5a13e4183883913da27ac4768c87181e241c41290af075e0ec43b9875d024e216c45883d506be280450186591fed0f5617683d9024e21e446f8875175e0c340dd8047049600cc7ec88550cb22ae484b8aa2860f0c1c1af8a0114060f544ff430785da0f6444489e113b623b45ec8ac121020c1c501488987b220943ae8773215e270c45288890cb225924ecc0d1114322a44b4488994022a8c43a8f19002624bc3d885b5106a2f9471b44f987b20bb45078ac515ae2ac41af908121ae004c47788e913c227b44698c8510723a1441a85ff087610e4213859521550a6e1ec82ed114213e441c89ed13d627bc60789071afa209485783af07621dcc3ae88890535223608280031119265e0d788b4853723b417683d9061a2ebc0dd812711a21afc42d887910e6225446f8951049600cc01b87b305820a6c7ec8659214a1f8c10a80130b7d13e645084f9111342dc1af8f1c89f310e421d83d905da13e44f089db11da24145ec8baf061a3ce441a8d3703761ec459f88d904960ed409188730cba3dca27cc3d9104a1d743b990af216e10dc4e1843905da1afc4528f1910b621d443c87b1112a232446f883513da27ac4f788d111da321c4838baf061a40240dd8fc70cb22154038854509f222d4256888903ee1f6c10a80c30c063fb42ee8a8f1fde29724b2c3d9104a42bc3ae88a50ee610e480390830f6240247b28834914b10e421d82ed07ae049c47788e911a624145ec83b5106a1ec43ec9037037606a410848a187b20bb4445883913da27ac6078907104a40a41d888a109830d641a384c09143049c2b98879134621d447683d905da26a45d7830d0ef606ec0238f86911710dc21384c194d2) (q (ReplayFast.packedGroup 6 0xd14215809d06553f760e08fdc9eef0f847bb5123901e30e424051218d2a13f42ff511f82de03ba677c345084233ba88ec83918661a6288dc6791a79145e035895f061a23a44788c85114e145a88cc71f0731445e40d88170e320e6288ac0cf11ea0cb2889c71d103d44463da887ca21f31142df510d925621ac00b806b09a516462c8864282a710fc19581531071442e3bb856f10fd42b61f490aca11715ac8455109887e441e049832aa20b16e45b25103901e440669f8602a1ff216c48850fd90d2400a87dc31b09120c7287cc59121ef129c2a550f5872a2eaa879c09d0c0143c642d891107d943be3558846a1db0fcc1e050eb855a0b927bfc4251efd38c621d8e3086130d8c18450e98f621a5441e50e7826243960958480a1c71ec43438834a1c30b0c71a87de85371a5414d50db8d3e211a86bc1fd089e0cfa864c85f1049430e7c986c11a6d43060e383df061542fe21e8e35106d42f612c8750a17310b419450b78de217ca855c5f1061d429e1b081c50dbe349a850c193093d423e0e28d26a1131aa45c45085811a05bc076508382f6120448f88611a3d41ee30b8c42a0ef1b84371884ca0e70e5c40d506d8dd61ca2832c2cb0421412e37086e316b940f60b786d8937f26fc18649898596262269cc06b1a7234f281dc1c505963c4448f847ea06f3a5c29b503581ee03cc0ad8198a05b1134423502589a213245ae50099376276a803c16308cd06760ce81950d9a057442350058d063a22691c1c71a453ff63c4878700613fde04083189fdb00b401587a49fcb1c7429f4fe3897616742884fe1881e10440184fd58802100c7ea4fd99f8e0caa7eac0311fa715fc4134fd193c220927e7c18f0db9257e035895f0be53f3625985109f93175436e4fc7937a23da7e0c7a90ff93efe1958b7796ee23da7d8c3c304fe0f227c9c7dd1f1f2f5c4064f8787860f1c1588e3c9f0b077c3844f7387c60d640e28f109edb1b7c3d586f51ecb34ec7abc991136124b62df892d12a13d561f38177090d3cfe195889d085621f2790c82507ce0f9478ec56b21a13c464c988ed1e1b1bdc6c7c805061535fe41d89e71a750e96413882b051a0e94018857d0da61b742488d6d82be06521d2c13b027a0e926a7c45d0781331e0ef8c898f121e1c18b831b027a00c2617c6e305de22d25adc1bf16b52f1e1f48bb98ef220924e1c6e305de26f24b5c377067124361c3897c91d7164c452c155167d227619582a106591ba627d86028bfb017c178830c87ab25ac27c87d5024222742fe8b0d185e23ac1ea45fd961a10e421d87d51df617f45dc83d59df6272c6208361181e0f5c17683d9061a20947ea86bf114a0f5430c862515722a8c7fe86e920f50f564528efb1396303c1ec88250ae631041b083d705da0c347ea86bf140227fc30783d51ffa41ec50148a58c5e188450045fd87b23bec4e58c0f104a1d644e48bd91faa1afc2fe85d50e261fec3d486e91069227627c8121074625ac410889d082a0f6421b841f114a2f1c4e1890d14d52f1e45284f902420e8c4b58821113a10541ec8437083e298c486c90d178e3222486c90d114b13e409083a312d6208444e8415086e107c66388a514d62f1c50848a592d630bc1b08cc709f204841d1896b1042227421b841f114a00846a7841514b628041bd8193093e03dc1428d6c9a9f0d841d18821082a2edc6a74d6d827a106a6a7c3d906c21f54176830d00ba177c2ee85e3155a3c340c986d701ee03bc1bd8e06914b13e409083a3104210541ec82ed0baa22944f088ed061a01746518d6d1401331e58683a312d6208444e84150bfa02fc00e835f19ce0f6427c8121104a1d646a7489d92d60f641768121113a35fc2138437083e30bc6634d7f86be0c245864cc79e3a2a72452c12109f217541ec88250eb21b740c9801d1a9d22764b584f90242229444e4c89942228244e1c3611ead23ae1ec842708720bb435f835f191218843078d8f13523ce41868b0315562b4477d801313961ba4607907b11d5229621388a5153a2a3431286210bfa27f2452c3d9086e107c3ea82ed0d7e22946bf8f111e3a1894310860f1df63f544ff8a0313961ba46078c41104a0c341eb907b1ff9229617686bf06be270c5638efb1faa1ba44e589c9198e31046428bd90c2a2ebc41a8ab9037622924e1c621161a17f61af83d9087210ec77d8fd5139627444e48c0f188224f45ec882519e615cc5568013138620d42fe83d91df6272c60788250ae63f5478c49c3a04a2d9244ec427152e04844b583d9084e10dc20f889d121a270c7888f571e392436486896a9b1f0d7c1ec82ed11de23a447988d3120a27944ea88250ae620345598b030026071468287790426085c85388e111c6235c43981271f620ed2644cac71eae2afa486c35f121a23cc4ea8fe2921b0d7c4d48afc913b13e4090896b086e107c6448d7f121a363c7888f1d101a272c620889c9e3b29ac85c8a109e230d0c1b0849b0326284244ec2ed07b2107c44e87d5175e0c340dc85df0bba1c247868193093a1fe436e4f0d94222814501868d20f5363e52c90b913fd35fe85f8a5a921b1754486801d1adb064c36e4c89991223cc4ea8f10996f173465b4d4f8baa1c4c29e86dd10061fec2d5818b19bb0b640204c89824213e41af896b07b20bb435f8baf1e720c340dc81bb00be) (ReplayFast.packedGroup 6 0x8240514f6d8eb63db2802c473200913e641884f8a3ff0bfc9504d39869e47fa691c2eb1a711f363b38d228f971f2c01f87cca37720148dd491587d624521eac20907a940ee1ac903a814720c405144f985fe13e2950c8310241423e1b0908e9a730d2469c51d78dbe475a79bc3591e6d3b4e2558ed2a1af0de486b4fe984da3fa21d5c2af075546760d9919ca53f14ec2ce853ea303015c8c0529d83c61c3294dc38321214a660dc84bf0e1d4a5e4e48bd91a354a561b8845306714a4e21b8ebca523017418c528f801207646dc528d87c6358e1a28d62a517017c187514ba2961f72944c01306ca085a25ec4bd0ac14a1e22e8338a50b02bc1ba833c810b002404252839b7247ec004918aa5031c445de527f90e6229293ec3d9137d49ee0358349061949e61e98988a4ef020493ac38b063549ce1ec8824a4e3077c1c28316a4df10b48d9526d981e2d12107cf97041e1482935c6330e5149a61e99207229e2622933c1b303c949961ff882ca1ff43fc1f8526384b61d42930c09b0659497e1e590c8a4bb020418e525b87c63dcc7e8525983f60ce268ac4211a29495e1c586290102395292ac01500ca3862929c44d1089494600481b11b71493e1f28824935b1b8c0d086f68f7726b43dd524d88a6334a925c6df0eb634a25dcc3db177149260dc8d28a48f17e42f084ee9caf0bac72b52459fde387405a524380260d940bd82cb0b7a1b244bf898111a224ec6be82171ede1bcc6875241918e07da91fc27304f2121a91ec689247710c441c5239808a0c3291bc1e9036d48d61c180b6a4671d8c36f8d050dee48c61e581b9062d48be0d881e4a45b0d9c406522b8ee233aa730c7ab1cc234ea914c67d1915489e3bf882697071d645c14d678c4a359a912c65f0cba21ca911c0090231488641c921f82a2180290ec383103946a616191a8a437107c6c15219836a0f2290bc34f00d60f8c1758b7723fd48563d99213887a20da908c3e50eea2772907c06b0625483613887e4a417025434b86009f87165c7e14c2b990a2f64615520983b20c72641c01306ca320a652c4bf1949481e1e98824a40b021c18e52038b12165c3ee52018f5635da85bd0b71ab147fe2168b7a9ac3358423f51fd8596121a3edc7db0d9147ee18d80511b7147e6139847e8fb31d643ec882d079611fa8fbc34104460cea8fac80b170e1be28f9c117078d47c63b186f6a3df31041f5812f062547b62de84cf0fba3d5c37a51eb937a23dc5bd51e99db245720f6c2c103da08528f3cbd918510bf642b82fca3cb03dc07a805101793f3629e8fcd0a7d478e22391e1026a2d2a8f0c3710631477e17087fca3bb1c7c8edc381103147661ff83c0a3af1d6c39e518ba3160cf28eac00b010d411682283aea3a7096c3aa51cb86360c5c09e91caa3a30c5c8e7c3fb07fa00c28e6c31b062e1c24385813d0afe472e1468030935b21744d651c98d0620d42ff85950a01305e14b8c16a38f18dc00e85389dd3190c0a681271dd147164158827080630f26e0cdc11699470e4c988ed1b1e1be28e0c5d50c421b4a266c777099924561ec83e90882245467546b78d6e46fe22b88468d871b0c89151bd906e30cc8ab8299167d46ee8a382f510a946e601489a50ef546de3778d8ea36b20345c38d009cf7016473d51b385d60d1419451b186720cf40b380b69fc714fc7f1853aa35f015404451ad95a60cac04b8a0aa3570c6c02a8db8a3530b245b251a7894a17fa00cc06b02f645f40698f6310da00628d2c57f09dd468e3468834a34315dc2b042e7850a0b9a841c3692105467e09b8118a33b09f412e519b8d1a361a8ccc13909392ff61a582eb17f922962c488a4a32f1a5c218883c96b713442648b5a8c07065436c45938c06164c30051418c02450406651959fc220aa0dec1c3037a2d728c9c5f3038a4644264830f0626201417881310dee215413c8874a32306fc177830ea31f025c066518d8e3a45fa8c5d15306752576035895ca3131c7c40f51878e3e205a8c2c68d1ea5460e0098f6f0b0e14728c0c161016d2fae3468d368fd31fa436c495d899e25745f5517f8c5a205a8bec3df038e0c4a71cc6790bfd31f671c8536888b31f4222517b85f60eba8bcc09522f1055e07f842502ad45e634786009fcb17547f25177883e211a8bac6931071019e1f58067062544c68988200a2e7062c24f51718552127a898c2b722612fae0e28beb100a2eb28b7c4c50dc21be28b6c5190fc945ae15e847ea2d31a34300516782f603328b2c7a90ea1458e1618eaea2c31174422515f88622d928aec68d1071456e33c8600a2b316b43a75157828e052441c4c398596203461c847ea2ab0dec0578c56a2a70ad4100515185960f8c6f1514f981e24728a6c37b0326125a8a5cca9136545260c586d4852b0a8414a41ab835606841854295852a11fa8a3c2f71379161e2c385c2a28b130c5ae51438eb227723edc7db090d23ee00988fb11fa24f445389291ede034430085b1228305bc674513f87fe0c7283cc2cb20f1447e046911e9e6f0f7c79b513d89fe33ee67d81f4a2770f7c185913984de11fa441c065110544de1348b5ca26b09641e451339182072a898c2af0ea144be46481f4a25b0ae4237512b84b2117c1e4512987c610b4175834513da27cc47688f910ce0c2c194820b224f0f8c23f512585d6))) (q (q (ReplayFast.packedGroup 6 0x29145288663147d4fce00684ed0aee15ec28785aea7e31ac49f883bb27e619329f8c6b1089a117401e841f0e4e1c94297852b0bbe14b436993f7001a002425f84f3082e00b48e985e50332022c05e80ef27df4fbc9ff93fd27e22c829fec9df27f94ffe47b89cb101629ac5088e5715b14ff660793fb968a2a349fcc66315254fbe9f78a4ea7ef074420b864d077e0c5c11181b6a7eb177c27984f10af6148c2d753f38bbe105a9f8cb1d153e2c5c582835d23694fbe51b8a4d1496291c59491b4a7db1a849f5c15d0da94fa65ca86d28a5314a42bd84eca7cf15ac8014e998062156474c53e58ea21e0472192f1a39e4bc29f1c16702c20f229f0c2b508dd4f7e0b0805701794f763ad86df16fd4f6e32c8ae2a7b300b4017841aa7af03dc7398020842707141ac8212886b10cc21a8b3ea7ab15ec36e53d385aa4f46227849e9e8b1d64583841709e61d3c2bd8b190a7a1d6c7a253cf8ffe1fec153827b0e2a0b8a9b8c031174e4dc2673c35d19ce2d1a9e6c03b007a1f3a9e5c5d519714f2638a8f84a78f0bec4dd53c583a62e7a7c7c36705963e3a9e1c1db063d3e3e7c78d0e9e0f03f478353c186ce3cf29dfc4650d56212a9dec75d22a13d966ba875b1ec94eee0b283c91c9609fc12f53b9a29e3c7a80cd01907614ede1bd833ea76b1f1442253b387b2389a9d8c1fd06814ebe2328040a75b07f419f53ab8d52210a9d4c2d504654e9e03589bea74b196454f5145899645129d1c3e309014e861bf802101dd4e7e0bd8afaa73b260c364539b8dba1a8c2ec5399888e0f0a9cbc5d90db94e5615587fe972b16b40b58b94858b44e416282169f6f05dc7db5393847e2daa7fdc4511ff54e4640087fb050e0b8a9c7c8c110e94e362af825ca5ab4b541e0538b8596378a9c4c13b03294e1e1e88eaea70b101c0cb44a38946153261bcc3726a5161e28e85870a414e0e1b992b8a70300b409c937f8bb21b529bec28305c94dee0ec831aa6f3118c19c51cb83c2472c386537788ba212a9bac281078144463db9110a6e70dec62b5101a202202a9a5cdbf269621129b8c07d063123163179285015e3cec6d98ca71899082e1f1829508fe0c2c89d820b03ea23140e5503987c6247c4f089ed224e12045a28273237a04ac81c526b8bda003a64dcc9b24d632729b7c47f18920c2a9b6c3830702007271fc4011c7d4dae3918627070220729b4c37323954d9e9b389fd06a227e29b3c36906ae295a9b2ca0d06d22a626b6c6dd1ada1b4a9b1d1b103f6003a9b0caa70dfe04f42fc535f87960f3462a8a7ea6bb35d45f089a8a6b706dc18b935984fe09829abc1d30e154d5681583aea6a70b2c84f535183a20c5a63bc82b18ee209a9a7d01b1e4a48a29a6c1d90e1948961ec82ed2029334e56e8809106e2d2420f8a5d0672334c1b88a2307aa29027fcc9cb1392303c5ec92251ff21ec45e7522593922f6471689cb181e42bc41c8c330d26489459f534b8f8601029a4d3410f8a1f0c9a3c04121df115c8775345803a14da985c42126154d0e12b8040a683210c422816b0d52368a5dbc35d176e33b299fc1fb0e593a7e99f840f08223a7a99fd337267b2a9c416533b8d56010299cc7b716c94cde041831ca66b0fdc1fa8030a6671c342759331905a4cbe201840100614cb6415882708062a9a74fc031154e3a7a740c03d1d014cae5cd875116de0a342bc87a6a6531aa4020439b862e0e6c18e5327888e0ce2992c8371866336a8fcc27923f144e613a9138a647241c6eb5321849e0f02722c74f0eaa0acc722531f8bc2178c98ec31b03a2003a98dc13b1fed47c636f91f0a6330a240f3531787924c5609b811aa6271acc020531190a221cc1778f36a61f211495183409f0b077c7c2870b0afe472a986cb1f085a2a6a985c35120ce2032292c6a51c76210c15c84672586057430685250db54c263528e3b108611845ce860d0bd202d2983cbf322b9407680e9305a29e481a981c89111714c065a68750a5ff077c18d4e4b82d6392a12ec7550e9e0acc12e4dc19b82209a8c4c39323114bf6006855b04bd4bee0e98e9ca5f3002c05b52bf82c24afa97bc13903294bd63ae8a4aa5e7133c28d52f1821e0f1a952c72125494bbe1ab8a36a5db0b2497448c5918a22f26d7c4651b5d4bae1f282c908fd4ba6675887510fa230448c90e0a5cf064c36d506793aa219c4e48b571396241c60783d305e6481c8578ebd07620ebc2b981270eba33ac14a81a920cd200e3908802a5cb115c6d14f4985e63d22116c22d00394b8e04b89f6a5c3176436952df824228e296ec7fd04f60b8a96dc6cf03224b6672187fea5af07f466952d5847e1cfa969cd771932481a968c5a918994b3e34e8040a59b481c64c9070a5970df419c52c98baa18b436952c7868a342a962ca7d038a286a4ebc9d714314b0e0b38466a5832a0c3b68a7ca57f015c08c52bd9f8a2b02808d011157a196456f52bb8b3615d42ed52b983fa0ce28b3c06b06b6459a95bc381256b0f240da8200a56705a495152b188c64ab235ac6b5255f1f1c42152ad8f92211247ac2b90f9d03361a282eb012e01ac0bd8b7b11ea03328a0c2eb012e01ac1a48b7b11fa229c494914096ef2ddc5bd52ab8a224aa629d853d0af613ca953c01b04794a9600d823aa5470adc02052a19ee628aa48ac3e312290f5617f83d48147) (ReplayFast.packedGroup 6 0xc5a81dd1d30c9a04541df8041189a112422f81b703723a44391871d1d6740ec588452f9c26517c29585230a5a12fc29787030e36139c38b871328b63664a30804127da05aca30804102c605740b3841f0c1a51943e8875104a206d40188eb308d24104a1a93f313da256c430946702423b0c5425467974e0c5c09f834300ba204c2f98ac69d67059c20f8451067a0d0c413943527e627b44f9886110ce204c58d8a31150a2a7459082cb1d655196a308daf040a06dc3a68842a8c30ae415887509c0f028c527452f9c26517c295852f0a5a003425f84f3082e5174016945b005e010415c874f1c0e518439181e91886312c23454638df2263c5ec8ed1286951860dc8e90a7df263c5be8bd913a220e44068b229c0f002408c864d00820aac15c841f1b5e115434f86af1c0e1ffc0cc882728c2022c0f480ef0e464fbaa30c1d10e4e326ca119463150e2c1458e8b170eb65182a31d42313be2c2c57e86f528c226645388a1b14f627ec4339352a8c31bd45bf899905e6219c52b8a6114324d4c4fc545f801a13c427687030aee516ea2d945d82d6058c326545b8082313415881b6a86747fc5438a1b14fa50b45405417826a04629fac02b04c1384e2ef8e1298e70bb46394e139c2600fc01e800d083e4fd438194330aa215742d3859b0b4a421c276852d0e26210c23685e52082505aa2cca2b14fe2a5c78f8a48a8af0c5c18e837525ed515602e945395822564586545181e603d409c808aa89f219ca23caf114fe2a5c524905f1415510e5418a9b149a2bd48178a0ea8674fd43818e13007e00f40068009097e510c238846d2866421c1be802d0232193433b869d104e1c64a238317289b048453f5447883e4f649bd805d162220e44f6895b0be62b02a19ce1327ea00f401f944308e211b4381841f2866511c356869d0b5a1d3ca2284e720824a5aa25cba728930dc418b5445801a13b499f9444a88f00f400680090c9a04640168137026613b4296852b0daa20b49fe5445836e00bc1305433807a384c01f944308da4fd40068009083e1c4c3cb84ed005a046432686770d3a50caa21d3f50e06384c01f803d001a002420f86b128820464016802b026a04dc099882d210e13b418e852d0a5e148c295871b0e261b542d787c704c206dc10283370662114c07a92bd16422c7457c8a33153e284c7638c36a7eb384c01f803d001a0024279841709e200b42968119288211c42368fef27e9506e37a9403a8062afa9face13007a105c004800d09e600b408c9441083e4fd432686ad0d3a16b43a7941aa8831ac432653f5882e00fc01e841f27ea11b432686770d3a1e5ca19d4332869384e2ef8e12a87f264c57e943da8461be47458a4b038a28b2a1dcb1516063a2c5905437870e3fdaa16c763211d50865ec93f3a83220e29f8cb23164a202c5c38e8c9d23508c57e91f51619384e709800d1d221c7438884f09d23508474853e9907227b4430880b28253a467098e9127d2003438984ed0aee15ec01687150e0600fc004841f27e2179432693f3077e0eec3d481b7285a081422393fd0db205bca1b9439a0b620daa1bcb23164a2a845298ec707c6448aa1ad41516494fa638986b10f8617949f94e919c2600fc00684bf09e6105c278802d005e15ec8e9872127ea4fa42d686471d2207a40d983c707e650ba748c5ad0cee00fc004841f286a20b4a168e90a86b0ee40db8205088e50baa19cc2d28014fa600693e8a863202c58153f58d621f0c9fa4e91a8462c3c748883913da264c430880b162a3a2c581542f85c61ffa748cb23146a2c1c748908f14a550b601f803d062e0c74043890d06ea11ba709c5df1c2550ae1c69350a8530e3418b5427964a2b6c3418af8a84b50645885405a80a2b42a0ccaf10d062b4aa05cb1f15ae1a0c57a4e13a832384c38b940b28431a749d1c82727f93d165888a9715e22b4c5158b091416346c79293529c2750649d1800d083e12fc279841709e215ec8e9852d0a5e148c39187cb281a1ab434e9423284231947099265105a0f2c7a2903b96162bf454b8a2b1eda2c227a2c4f1163e28d45838f4514a640ec5504c65963a2c9456d8b17160a2be43ad86f518ca346aa10d4230cee5082a11cd4515f950864ef841f282a20e44f6941f9326507637a8afca833177c9d1841f28321ab42d2869d23a6506e4139296a8334e8c20f93f10bca502c29685230a5650342ae94178da64a5ea0b8b1d164a2c8456d8b1715f24a5c4055417a7ee504c40589c917b250546298af0a82b2bec3318acaa8272b1c3318af6a8232b14a07c66315e950368e987cb0b5d502e2f293a3001a13b49f9857723a61f2aa04cad90d062bdaa03c1fb036d50163418aeea807198c577540190162c329ffc317063a0e2c04353a3807e003422e86b127e24e8c9ff87170e061c6410285df036e13b41df85770c994ffe2ef800d0d624fa69f884f3082e13c42bd93f50a5a4fa49fed2bd161d4fde567866315714fc69f8855126614fc632683bb10594e8e2ef93f10e061ac422e803f007a4e8c38d8205036e0efc32685a710854e8e381844d08ba0034004841f09da1cb401685770af619342f283bf077602f40db81eb0446089418b808b27ee1b640b78a49161e2c34597880b13aa219c9d18a96a7ef18d407993f7161a4d9c40589c916ae29941758328a7ef)) (q (ReplayFast.packedGroup 6 0x198c0778b8eaa933a745b95199827a4662aa3c06b12b15516a988040aa87126424e83911be155069c781c8aa7f2a6c2108a68a0b7416c52d553d825e25621d5c827075554eea119537a9f22992971d2e31481416e2108a8c93bf538482d43ab875614bc4ef85df0bda13cc20b802d005e1d3c3aa953104ba54dca9955398d425482a9bc03d0fa254d63598846a7d35024535843727d154ce08c93430b5a1932a98c74f05661d52a97c34b06c627e2a96cb112a5729fc7428a64aa53540c406552783f206daa92cac914a233c45095523839e06da659c76d1615277e1d584bf16d6177c2f684f309e213d420b802d0a5a508c4ef95210cee1a7c65955218c9a1b540ac8118aa3f07f419c834106fe51baa83d507150154760ed8316a8631b640ac8194996732cca70883513da264c43086f52861546e2d38d98a59f1a8496750a786360c7429184910db90eae85392270755334e538842d14a90eae853852f097e177c2f285ed09e613c420b802f0e421d3c3aa825d07561ef43f787bf03664d0c66995198d4253fa669c7a9289a50d4a8b8cd3093e061c6dc4cd386860dc453f87a9161a202c61f89c917b2334c5a4868314c1545e0168523063a530418b805d0686545c542895914e9545e4a58dd4aa2b062c7e4551387b20ed2a88d3430ea1543e0b08113068206d4007550d82422a145448ec7187d542e3418c3ea9f72a845478d19152553d66bb8b10a9d3505c18e50a78a5e12fca7485df0bda13cc27884f5082e14b43908827214d4fc61a0833906ea39ea9f7cad515e653b462950a7805e00b4a7d867729ea19dc9f890a70d421a74a848b0d06864fbc61f8d6f99ba35baa84c3392867003c0ff8040a14f19dca11800f214e50cc19d8339066a2b0402e895916062c545908763109d53ee3268119257e00f401d81590fa61b54a1790a7180253eaa82c43714b54fbe9f7880d29da53cc4e589912a09416e82d8834a8672c34a11943306864fbc40689cb13222bf452483712a0a53b2a7ad4f527e1541e21b8a66aa0b3a2c58754f5961a53d4405550396522ccc51b54f5939627244c88bd9161e53d441c5501961e3a2c58454f59d5210dca7a54fb961a508ca7d4b59950e2c845368adb14260bcc21b880b1d562d645bd54ff8a5a53f629586d2a9f7202c4e5899114fe2c3c75494f985e626f2a7ad4f514f93aa67548a62a9ef0bcc21b8dd71692054c8148c3307ba38d45b254f59d162a02754ca671d523a1aa77cb0d1016272c4c88b0f29de2c22a79ca7d084e2a52a78ca2b14fe0f545245005a00a2b6aa77ce8b15f953b65408427153153ae7498a7ea9d314bc42393b516f1539e0e28a50a9cb0b643ff54e388422a52a6fd4df29c32c2c3d58b08a9bf20dc4f78d7d29bb1f8c58554db87120c62a6cc69d0b5d535e22d94d588b20102a69c2b105560a3a7d0cfa115a14ce63b49338a9a3518412994cf8ea21d542ae87d0a99b01ac50554cba3a6003aa64c25b001d531e533875d14d15316127800ea90f521c56e54c39a3229da703c80b1c0d530618e831706ea021a87dd0fb174e021c1c38316a97f0bb418454bd93c2276c4308bd9101620dc59154a1807a5282a5dc373063552e653b809713f552de15c8842a96b2e9c18b54b3891a1b6aa58c1b7001d52be53a8acb09f228faa56c5af008130de1b48c36a9572b2456d8a6d14a2450450954a986ea0c6a734c2511cd20102a53c3d907a628eaa52cec713d22a72a51cba706314e5615c9394a94300fc238549f85e62dfaa4ec76315f9526e26e800ea933473c18e549794d228bc54d912914995256a4684ed005e0972105c1ab041551de59194771019524e586880b139621846078b1114922c245878a7f05da0f6428a9272a92351fc588548f8cc62b0c7138ac49c0f2a145918e0714613ee67dc8a52a91b15dc25a84eca917512c1b885770636505c32653b395122c6458f93b314a536b66d68a48a9132a1c59284f914a1521e53b84f91481521658c875d163d520e1e98a96a9032c44586880d139621844838a971492353481c8a869a9b0bb46a6547da8fa51fe52484f914fd51f60908a88a8f700fc2335479896a003a962d2c5147151de537834b14a551d62e68040a8e70dc44c6547180a2003a03dc07b001d02c6058800e9c27384c838546f80ae02da853c121150229f45438a85143628e43b190a6a8db2a0453e8a85236a2a0aa35c38b063150ee08b800e96672ccc535834515392cce5948b32a8372a341a88a5aa7df4fbca32883913da2184406943a98cb2c1458b86df18c932ce5918cb3160e2c646808b1e8a5f14bc5b9541780a6505aa09d42313bf33fc40589cb1322277a67fd4131641277e67f89df283533fe5828b1719fe2c72a34c9df1049519e5a893f2a8cb3a3459244f58a5615ec27a545b8cee3eaa291c02d005e1062259c523096613c285aca9507c6291a709cf2521692dae4ef945b160914be2ef8e13001a14bc5b587031716517c020811502d619346cc855904b613b43a887130fa1517e15a923784aa06da81dc46100812dae2978e13001a107c25f84f3082e13c401791d3207605ac0208c4d04aa117c5b587230e3a517c9329236a8bf19dca118b1115fa20e44f689930dea277ca2dcb170eb62c725b5c16b008209546268b6a9d234d9c4064b6ba3a62dac74853ed8686) (ReplayFast.packedGroup 6 0x5242a8cc4f91491545e53f84f9162153de2ef81130e06520429794f7210d5436aba8b10a9ef00bc01687190e221c0ca7b94910e321c443818389063617b40438c9d01ca127c17282a7055206dc5b954fb8c62310aa7bc02d0e321c4429194eb292153c6a84955d070639eaa75c5ed214152064139480a9872bf45158a9713162922a40c5df2901524e54b842114c952062979456a7ef4fdc56d5457a1b64ff2a07d40f16394fbe7e28b0ea1430c7418b838f010d419e286860c96871794a3343ab952e29fca0c90708227209c089422189f204666bb8a3a8227177c2f293fd161a419c1d582210e261c545a18b1109da15ec089852f0232398c33b869d00820b643ff87a9187e0d0c8508eaa823352349f7864d0bda04625a1c5e5168551162fd90dea8673cec9414b438bbe2d0a95fd2bf162150be3fc849ea57f53c4a4951598d3a1b4a06bc33901ae0d025a1cb4327f9452658b90a795e6198c5614b438756088438984ed0af65234833871502261c0c2978b4327b2429c73186770d3a2c44586804105b21ffc24c87a9257d429e588948d161a3b1c40689c917b2429c33b8f6ea14f193407c915896872d0ca0b864d0d3a2c44853837100820b643ff92a31d3a51c419f50a78cee2c3440589c917b23dbeaba8838968752a431d90a684432d0c833822122912f565ea8f6ea7f349cc52453e98eba1f7a669cdd519a620da747ce8f27d22a029f7c67710162f6c7444d5d96922992110c5e520ce044c5a1852f0442177c6ae53b3a9c24c8e40589c917b24bd6aba8836a57f0d0c61f4d5da91a13b42bd802d1622538428787cb161a357433b864d0b5e4afc94bc5ed2ab93ea654184f91499381e02b800e9b334bd45264221a0ce044c5a183ab0e0614bc296852b09d21c6c2738221289652bca448e07139627246078bd90cc64ecca7088350cee53fc0908a7a84434fe436986dd0cee1a7411094e1106a27b44308e0728ae04ec6b694a901aa0dd403a9433067d08865448b23164a2a8451a948507a60d9c4ee41138756088438a906716861c4c29787030bbe044a600d4eb04c33ea45444113807a366401d84ed005e15ec1308c01040a06dc00781130c9a19dc3509435161a202c4e48bd92a5530065ac92971cd230040909566a52f00ec017803d0fa650ba8acd575290108865a19067075614bc2ef8220a2932c445869005a9c2299440589c917b234665a48a7e96b305a48ac4225a8122c8a110c03d1b3200ec38184bf288a401438d84ed005e15ec1308b5904422c44a7085e5252e2c3c67f880b27ee29944e4843717b2346453d42218d42062c8a4864d01f2044c0b0800f0bca06dc31d822304420894076849700ba0f2c5888b0d101629944ac89cb264629d25acc5231cd22d628acc1610c9940168ac872c96b350d42f28cff10162cbc4e4900517b2502c9f787ab16b14566296852b22b2452458785e519fe202ca1a93f7139253845ec94959a322bc2a22c03b0e06525438d944524d55256a4a872d0e0614b429584e72292512cab75495a2b21cb29f4cd3715054566a8c95689687177c5a14c238d9e12725c7c36717e52d66a7d8d77298629ea5a1c3ab18461c5438990670e0614bc25f948d09da52543a787550af600240da87a90fde1efc9a18e690bca54cca8691590bca50d42b293d9171e193433b815f106a127c4f68343070e21845ac8ac10cc62d0a5c7d4350c6a008407c816102b2127c1a1838716b24fa45c7880b13962724607890717b22d5c9fb868329ed5436a1a9517024255e4a865533aa1e55f41a05159893a057c0ac864c9cd31a8432681590db1308e83395651846419c1d587030a5e1c6c27395452afe17b4935956b007e15748ac8e690e9e1d54a99864d05ca553aabfc03d00761f444e2849d030600c47c0926aaa8b0eac274871b20ce5514ab4556ba68655aaaa2d4ff0d421a743229544aafb05a432651598aba4562abdc4272af329ec3418a76aaef294c1ae8aa0a8cf519cabaca972ae7109c53f557186e60c5a9f4d3e9150955b6142841a9847419c61195658bbe5592a7bca7b29ee2982ab2d48d09da52543a787552a6200b40049533007a1f42611d56520ce0eac296852b2ae2452438185ed233e308cab65005902627245ec957315f22a7c8028b24aae73a245449575163d559629195732ac955d6550930b14dd55ce83383ab09d21c6cab4852b0a5a53fc36e813b083209fc3228754aae313a438d84e7174e55bea5781212912198c53d556daad64d0c007556b8ea24a8ca5851498d424522ab4c5e527f32c34a1a880b27f227245ec956927e60d9c2138a1aaad3204c4e48bd927e64fe42139567950e29ec3318a74a7f32a349fc8a9eaacb177c2765563875e0534082556195a634f4505555f8612282aaaec0412a96003aa8dc84b2a361932833c82720cd54d63f182730fb9419e297953520cd47f654b91fd1455556e1da83b1053a092a3a6c74d04a219340858030aab333c45035557947e198c52255558d6614bc42350678bbe419aaa9d4a714920f8c53855518f7a21227ebc85b1fad393e09b8e4eaa9f04cc24e506787561c0c29793fd0d3e17b44259549023219342d3804082330464016813309da14b429586d4a0b729d45628a5b151a416c833554daa222dcaaa5c1ff06812e3e40589c9190a2b044ac805d27ee))))) (q (q (q (ReplayFast.packedGroup 6 0x8ac0db4c65a9c220d260fc7c529c92c9e40689c917b22c44a70957c8a5f299c2168a9889eb34dc3d58c1e8227093c0db40dd8226177c2f69413082e532c41380dc89670bac5348d75143103762f285df01ba33fca09942309e600bc59384f10e4607a438e852d005a12cc20b84f50bda044c29784bf16d6003ca2b8c651d520f0c08a940c9d530f2c20e88251fde27844c988b51d520bacaab545799fe17b4a0985df01ba13c438e800f0f9612cc20b84f5022614bca9c94d9008209541e4864729fd33fe06e85df282613c4391871d09e600bc593852f03d217b467f800ea827177c06e85ed02261c5ca4694cb104e03742ef8703210e15ec017802d0bca1c5c287948d0e321c440898b270a5e12fc93594130f96177ca2b93fca81b0f0c7048647281a48daa2bc5df2a72536402092372a9e095470483c90796107432386d90326292453282eb158228ac505834712bd504e2ef9456a2b30f8c54b4cff908e21143588e9d0f9d30b6a458c2c81bb209c2ef80dd082e17b408994cb02260374a0985df09e600bc59384f10e4207a4296841709ea12fc9358cff2a72456267fd42329de33fca31943d131e26ec8a4955706022cf2a31d4e7146545668ac9554a827177c06e84f10a5a12cc20b84f50bda044c29784bf0e4e518c00794cb0f96504ca9c94d9008254cc12a81f904520aeaa31c5df082e17b4a6584bf2a3649aca1194632a661ac442354638bbe06e4a788cfea747272c4e88c0f133a35f4a31530da61a29a206ec5ed001e044c5938703274614b42ef8529291a179431a88270a1e54e4276802f005a14bcab795691cc617942ef863521b654e431d841d1c1248dca6c87a90db203741a08b11161a202c4e4957f97b255f6a458836aadf177ca4681130bca143c297872d2a661a74423940ca8c7389c3ae81310fbe1cfc3a082710dca21c2a07d40f15894e8e38185ed28c6209c9d1800f0226177ca46953909da15ec017802d0bca2c9c297956f2afa1074ab48e62aafb0f0c32386d2aadf177ca4681132a7213b42bd872d22b254caab2cb09152e2c2ca90c3e31c4d4e8e2ef93a2a9fb54cc007548b952e10b4532548199e2282aa31c5df0226139c998946327f94c8601883f52641518e2f6800f022614bca7e869d0d425202989c25b079137ee8e78dfb29312c9e2ef8b269c8b0fcca1b4b27822614bca318b270a5a13c42f285ed09da00b4381920524ca391431a86370e221c6440a90a129160c6c1e580d916e63064a7b93132a4206da722cb270a5a13c438185ed1c8a20543188db89c8b14bc08994630bda2c9c29684f109da1c0c2b28529097e391438a948b21b6003c2f2863b2ad6499458795392ad25592ab5c31d01d20c5aab4c69d2aa955961e585e50c7654e432683bd036e559401f820529520dd406c833aaacb2c44020954f05222c3440589cb1392303c5ec8c85104a2c24a75876b025e2ab45698a6510e64484aa2cdd1167d39162f2863b0a1e17b4396927501ca532c00795392a8a1a7c36c4b27822614bca3185ed24ca12fc59384f309e200b4722871d001e474cab283cb28462dac57e86f516fa278ca348b0eaacb0f040d990a0aa370454359951aaa03303ca344e45964e044c29794631c8a540259ecb3d1d1554062f6800f24ca474c25f950129dd555602092371d3a0aa43ff554f808207fc91b4cffa9de47d467f54efa8062c12722c4bf022614bca319265164e54e4aa78e4529dd5406586880b13962644a80554f822614bca319539164e12cc27a85ed0e4e53c400791d303a255163e594d92a6554e608a86a10c9954ce91b81f9008153c634f86d2964f044c29794630bda1c0c59387110e2e421c016857b214253c493293fca6270ef412a951b28824c4aa90c205036a3a741e48647109553c62f692652996179428790db0f9653641e58e750bda1b4c35094f129ef2c44a708b0914ca53dc41b842d152d53de4f58c0f161e53167138b0aa46f48dc0204b278226499459393fca91717b4a654b27822614bca318b270bda1c0c38984ed005a522c2bd84bf298a1a743509481001d53162f692050c9a1b5408a816f032a5154a6254eb92b22b02a62c31b063a52a41a183cb16222c3454b8a65085a448a902c3f3121a4812a45d555022614bc5b988470d6252063238b91008151e63de8e98964f044c93287030a5e17b425f8b270e5a13b46f9802d0af64ff46b6945524e951963a795310fa12c9e38184e7239e52641e083c3298a2c9aa31c577082e473c38183c10786526408b8b27049e51e2089c827022550ce7d98ad29d672d6405b4e7d807e39f268ccafd05d3341458441138bbe0ba408994f709e21c8c38e953285d3044ca7b84f10e461c7429684f3290214bc17484bf005e105c759943307122c4468c8317037207940d985e50eaa29fca118b6b15fa50645bf946305e629a268cc3cb28ca2dac58794e1104a27844ed899317b234647545465871254c43aa85ed233a32746dc54338712105c25f8c1912d62d64917948b28660c5c33b8e7f07961d3c6328b0b28d227844ed899317b23b44a324eb3805e00b429194eb03ca06cc3aa8eb285d3044ca7b84f10e461c7429684f5290214bc174852d18850ba620b84f3005e00b429182e929d607940d981b100121d54a9c95210f961a7415d8040a9ef209ca7b5533a902) (q (ReplayFast.packedGroup 6 0x111c67f87a30af217943ac85ed088e2dcc4388e090796202c4e58ec5981e2094587487186820ce41bd8eb2895f1d645888ec519fe1e8c2b28b0f0c7a179458694e11d823b0c61f89cb181e26744128ad3079604c434a83c1047e12bc52693a3149512be1f48b090e821cfc257887099ff0fd49ba49df8d5a1104324872d27f61794223943916221e8c2bc857d13be52b42f58cff24d54fee220956927f553f61a58c3ea7f7110439687cb0c921c049fd87a30af215f4a0ac5ed0c9a04542f585e50a1e16bca7e53fb961a177c58786490d5a11043ac8b110e5a2b04132820908e6299440594e1139627445ee8c0f1afa10f44128b0b026219ac42987de8d5b110432487590d5a1c6c9fd85e5162250e43d1802d0af215f420e9415295a19dc632951f93d6303ca188b0ea9df2d1452454ad8c9a04542f583bf2a3e52b2a1cc281051a50529fdc64908821d649fd541587822c4420f94e128714fee9fd8b0f104a5054ad3543194922d1454b5415aa06203443095ad16214fee4f089db10c22f64a3b94e1106e54a4a7746ad8eb21cb458894e10d5a1e8c01685790afa177c5868ec7187e19dc32685e51c963b1c4068c3f1396303ca0594271f264fec3608a449c971b4c31794308d5b2c447628281051a0f02220c6490e021df438a87130f261e443cf87f3021e505499a95772b5652645a58e4b0106112402086ad1622110458655ab8bbe19dc9fe869b2b822c42abbc5df0bca398c9fe5415821e5054abb91cf293256c472583c701060954020869d27f955de33b810f0bca55dcad583c2aaef1d641e585df2b822c8c592957713b953bea778b22a82b043c3f985df2b86473ca4c83c30272107c36c85e5161a2c3c40589c928425052ae1d5ab021e1fcc1e1813b0bbe1b649fe556f9546198c55445c981ba1c34add80dd0e1a1c54324896d2b8617240f1896d2ade117c22683bb17160b8ca2087c30b361ffaab7c1b10792043c08a94ff2b920104358956eab931f1416c82baab87075c5b955b98d622e22ab7c7c3109117261e383c1021e117c2268b8b00620b8c3e185c90ffd53764b683c08c93209c3244fa58896112402046498c923e942f585ed299615743258b7304b64c4c3a894610fa1523e8e9825b036e15743a882b70fa1192658895b90c91277e33b89dea81f19dc6c346498c92571c0e98b728c933e9476280dd281e1c344b6956f0cee1c344b68c6513de35f476294e10f9657240f181b107920f04087864929fe4cd42c085b10b3e010415d82bd29b9503e7d28ec501ba503c08a870d12da0f22762d4e11d8a2c32a07d5c71f4a57244b683c1079204dca7f80310bbe2c341e581e3036225b439687cb2b86010415d84932b322c3c40589cb181e523ca078e2715e5570e06e95c2ab9325b4a708289161a3b141e055c781ba1c32a62d4c51611570e2e285510b01566636c85310dad3b1620f9599106e111c7624fa59f4a2c4285ec38726e13e9658680dd2b6a3e9485e93b70e2a0374ae155c5883e1ea45ee55c390161c344b687510f522f7420f80412adf04541e450bd8f8242f2973c61925cd4ede2ae87bf0e9d3e967d28b10a29b111c9db4fa5a29a1c4c38a85e52b863e945864fb7889255ba7d2c5df088319dc1d193fd0d3a1a845878a2b155a2c245608ad3280201044e589d11392274c1488c2b181e234c5ec8c85114e19ac41c8601083e0544220866d16ca1dac41283cb07ca2a5c1c3958288832b4c300815110ee245c44088c9141655841b5801308823cd47db8fa4ab8717948a686770bbe5706586880b139627246078bd9190a20d441c8b09161e2b045248ad3054a1ed4300866b02a219b45b295bf87d2428a8a6c5df229956f6157833eab7707645b9514da29a4ff2adcc0dd2b6b17b4ada55999d8e3d444309598ab630f0c1e382b104bd45362f687130e2a56c42f28e630ba617346ce810f006245340f09204ab6f259401855b18bda1c5406e85e52b6256d638695b38bd6076400755b196222c347a889c91396303c4308ec72b322c3c5848ac1152e29245698b450ed61da43368431085e56be6158b64ab5b522cacc55ab883e2c34763880d10c22c44accca97149240e45875339a2ae4ce2a7fc289083945368a6841f0892112c2238b0d16223b0440689c917b220dc3d4947512c9453616f93352b3212748a6818b1f620f04a37824f04fa53fc1a0494b929620daad4c3891319569e54e83e3149d56960ad86d6a9ff53fc10055a39aee29faad0d467162109867498260ab3f31143f1559d957a16f4551559ba39e4282accc2df266a127424c81930739565e2e694d8a95b1f2c28794acab2b2c44a4591acab270b7c99a828eab2329144af8a06a9ff0abca7f40dd8bd60372ac7d4c32acd507ea11941eab1b29843318a5aab172b1456b8a691a46283aac4c3f30712560aac3c7df2b0b1d74584558387820a9c24c5581955e28b45258ac312ba2832ab7c2d9093953a68cf94e8aad319dc4ef8b10aaaf0d5452d54e3a9c629f2aaaca3f038a28826c3cd871015546ea458838a9ff0aa414754f19072518c69b930ca9df29ac2168a9ca9cf2a546458a6296632cc41a88355143953962cf85ad0ffd518e54c8c8b14cd515e5338ad51a462832a09c1c51455346640589cb181e3462a06cafd1d531d8c5844d87a9c2361a67fc1fb0672) (ReplayFast.packedGroup 6 0x2f6441c841f2b760f2c8e78825149246dc0e294390df157660908a7cabaf3f8441655d580d605faae1c87d0d9217064a785c0ab770f0c1e0810f2b85031ea1692272b760884a16872b14562c3c40580c71ab9574e7c68837052e0a8410840c78cee572454b8367018d57262ea82a32b921efcae8c7c100823b960c586d885471e0406e95c0818f1afc28985e51396303c9278ac10cda275443389c917b227444698ad30d2a1a5cae788732b4e22e449982bf085e121441b817f0546085406480c712b23b9488055cf8cd62b02927c779249d57363438689167e19a443955cb8ae61bd2ae4c5d52b921e0c4b255c980620644acc55c384a600c2ae0c7812b5943964ea886707ce4392addc22115f956b62ac85809efb21cc87f8f7d167d499e13e9266ab5719b48af542da85a2c22ad3c697167e52b63368872a85b50b4110872b14562bf4a568cab2b562c3cad3879710722e3c54b55ab85fe264460791f11d1634140e1856f02622d44488c85b122233ac41a88390f6a444478c843107d952b657e863d1016272ca568c77161d569e3cb841f2aea30840878c3d24c952b633b8991181e26748f88e8b1a0a09d42b78131005233ac4a49577172e444434b8689295a2b4aabbc58f21ed48ce4c88c0f246555a62bf80dca797064c9e5542d844250b43cb8a4914560d8440689cb1882530c8e28a7eaa530564a67c133032952b657894958baa1854369542d961e0884584942314562924a168afca87317c418954159ff60ceaa04c5d300614fee9b485232ae14e2e1b3836913e940164e48bd92b4532a642f92728c932d44356422184422c42220d38b1789088658686ff088232a43c2870d0372192411081df03a6077412e85592082292454b835d101a272c6208ced14fd088637f844119521e1438690050c923b843c2882b271625b43a88f510f5227245ec822114fd4e2e144878503b23f842ac825c99532c34220879b195227b49c54cb590c2292465a8a968233046451c538b8c9240149c553a393922f649c5d5750d5948165418b4914d147e601e86a11b3919262208649154e100c08790050f0a2c345a891f90d5926864d089eea3f3107c1e1510f9ede35dc5788683151d40165f284409abb1794a0c444188822c425a7c66d0cd633aa27ac3d32715110658691f9088213d440589cb181e077cab883cb0dfe2c3c714882489eb48148fc844109ea1cb45a7880a998f029c0074b4f969e2c3c4e58c0f0dfe56d43ac87010f0e481ca258a96969f27245ec86ad161e27245ec8c65087610e4a708513161656144e88d7d13922f643ee92030ad61b045a7910e888347e422084f50dfe331c38d8a7f1aba202a644c701191135768028b0f13922f646ae952b0b2e20cc53289c916ae2f644e58907181e0bcc81495b51ffa047c2ef8b0b0f6628ac56083550cd6054c5b24d5d93922f646ae4cc7a3f2110427a86ff0e5a401453f8b0f03be1c3440587591396303c9038cc7070a2a5a762d1311d8a07fca67537585da29225c1cc41181e49cc5c18baea673272c607886107b249cc95fc75921f548162208a7ea3f3110427a947f14fe202c37f89cb181e292458792730eb217ac386916583a649aa87ecbaf14912f7651f834b14b513d658886ff17ba13d43be95b497bb2f7458650fb921227b41d78837047e45925eec4410e2a18f453f81210d7e202c4e589c9181e31044838bd9161e28ac52483d924e60f541b08f390ae62f7441c8c3307ae43f2762c1b52261392e1ec82ed075d37fe1b0836b13ed13d65888b0f09ea110438a8dff161a202c53f89d510ce27245ec89cb120e303c5848e4b0bca2b4c76287b50f6e47e441285730ed61cc487d883907661a5c0938b64a1f71ed487d8f18a3f30f2cadd83169d8b2b4c6bb8837106a2a5c20f84390876506434a8ec5104a15cc3b58b6521f719b47f34ec587960f6c1ee831709362d940f081910aca00c2725c34306e20dd454b9575141635dc1e99207090205dc8fc8c33267137fe586880b139621846078a7f1612299417984371bfe14544124dff961227245ec8a6516920bcc515835516ae054c88889cb120e303c21b902907ba33ac3358fe68dff1bfc06e44f588821c5495f44418c9211047fe84f5161933fe99a939889eb2c3c087875924be13d24efd1cf09eb17b42f594c9078d12be326874b078d110622086490e021d6425789df0bca33fc38d8dff005a15e42be8ec5162a28c427a837112f913d65918b1b153a0b2c27a86771c965022762c5ed0bbe4814a6083cb16223b14a078e4b9c961932762c80b139627246078bd9104a509c6324dff8f46473ca4c91d100560a041ba91f30bbe021a67fc7cb0eb21cb458893692ae215e42be83cb282a19dc6328ec513d5277e25784410c921c0437f89df19fe37fc5864cff99fe1e8c01685ed0bbe481267fc3f3005e00ac1408cff23e6177c87d4dff8eb24dd43d1802d0af215f42ef8b0f162253849d1867729e230fc4f58dff165d4e8e58894e10c9a392c2f2880b13922f64a4a93f6a6eb00bc8e583fb05020d0c1e0841f10e12f6e4068bdb0d59277e25784410c921c0437f872d1be6277c3d185790afa2c3458887cb282a19dc5a894f093bf00bc8e583fb05020d0c1e0841f161a21c640989c917b22c44356d4e1106d12be586864913be1ab4220871b095e))) (q (q (ReplayFast.packedGroup 6 0xf2cafd882704e157f61448285046557ee5b785df152e2924560957514fe0d74176880d1ffe272c4e4806d1882241c5ec8d77107230cc43455f9905609c2ae8ccb513d9569e54b835d149143ee21383cd05da43ea887d10f161955a62f29362a21f09c411080c70e4e443c20483852ba2508cad34bbb8f662eea887c271018e1794ab48dc129c22c2c40589c917b220ac1ff8ed1221e55e2ab4c5df04e2179411080c70e4a1c9cab4880b13922f64ae894e12bf20ffc669837326c557e6a709423101627245ec882d0eb211ac69481b92ae2334c9ff8009022e3e1aae8cdc104e155a61c58dc12846569c7f095691fc2173c00d862f0a6e57bcaddc5eb1d2d569e416875924920c5aa35c62f071601f40c78e54a4ff173cad6520d905a51ac03e8b4c84e32c44138908b8bbe4ff2790c3030df109c61108afd1e42031c1108b0d0e4a1c9c13885e52116202c5248b0f16161db435f863d139627246078bd9190a20945e39273106a3b4441c83cb026229fc3d487b30f62107c758927f141648342f790030aca56ea93fc391032618bc00d80f701ea17aca38508b961a202c11080c70e4e3c843928b0d161e2c2c3b682710bca2b4c4e589c9181e2f646428825106a20e409887b30f62422c50585df241b2b4cae7860102a202445b28b3f1f6a5742845c385032618bc00d8971a0fa03d2138cb0f16161afc2398513041218f42f2880b15a61a5c34a876d139627444e48c0f1afa2f64412813104e21ecc43e88e112e248342f7866f004e422a906cad30d2a1a5c3b689d11afa27245ec89cb181e209413887b310fa253c56095cf2b4e16fc906427182621f7c3ee883704e2305c2b5927ea75307e49d455f7805225dc33853638bd617b49b155f5869633da8afc25b036d3c860638221161a3c8457e8b0b161e2a5c57895f51016272c4e48c0f17b2493c41a90e31072199c33487b322bd57d65788b0f10161db44e589d1181e35f492786c10cce1f743d995cc9e43177c79055f399ce2a5a790c6bf018e088458687250a262c2c57e8b0f15822a5c33585e50eda2b044058ad3139627444e48c0f1afa2f64615924f104a3c843ee87e50f6611d4ad38838abe304e409d8318abdf173c369501f8ffe407c3a953c7a78e2132af6c7812b25031e0638b10ab571fccad58c3c97c31be45f08d62abd70ac41e155e985da26ea724ce4926694b6e16c87c125b534d669a864cabcf1b340c993449d77390c3e08ebaabcb4cd4224849cabc3002404355df870a076c11940c7818e2c325a1ca7f039f3bb452440c784422bf411080c70e42073caef95e10bbe29fc5848aad28462b04267880b139621844c88be719ca57947768a4918ce2d0aaf2c75914fe31dc4178a4907960bb467885151416107caba95e38722064c61255e1a38a073aaeec86d2bb9577e91381ce938f0c0c4ac49a786f249644e3800e92230f341ae847e839f2c3411080c70e42073c4d38b0f15fa508c5568b090ec6202c69489cb139226446078bd9099a5744682813112220c044dd55d18ef234a413a8824a5e728e48388a3a934f177c4d34e99a66a56ea4d3cb0d0e5e073c11080c70e421f5474c8aad15fa2b045878a491016272c4e889c9181e24f45ec8bc70cda20d441c82a50cd633ac4d387b90b2a162c9795523860617ca74cce99039e031c560880b13922f6441c841f2aea4fbc15193b785c20e145d384988547174c1514e99818e0fec0e7880b13922f6441a88390f52107c2e8802d1d31073e0e78b0c87f71e0c1fd41cf8bbe073a754d207152d073e1108afd039e0884a1180c70e42202c5878ac113962644754933999ca2ab25b0c1db27fd073e0e78e430fe6031c39085df0cee4ff436986d9031e179431d41cf8bbe2c3c4058b61039e031c39093b726724af29c6cbc719d54ce69c680dd285a00c42f6867714fe003c97a81850dae179431d8a4905da4ce421b95751b6629929dbc1cf018e548c95e52f5a76e4bd29c6c00d2719548e2f686770bd60374a1680310e42179400795230fda1b4c36c818f0c75548e9db81d10e4254440c286d70c7601f493a52f580821f04a8841cf8bbe2d840e78b0f018e202c4e48bd90bd649ac1288f810f52559c5a4958d03f6548a0e7cb61018e4bd42f686770bd60b740e7800f1f024edc3f695d0839f105400781cf04a20a3a97ad5df25ea202aaefc1db05ba00ac0178385174e572418f85ed010d4bd64e48bd90bd617b40078f810f524bd2aeec0150a41576e72387feab930e44ae2c19309412d8633b8b611c86043c40589cb181e2c3c3ac8825079612baae0c10f095e56ae09d86d8ab2715648e94b618bbe2d849fe5439a5e215643aa52f1a5e200c25b0c0dd018e50b44058b61006217ac2f6810f2872003a5b0c80b13922f64a16825316c217b400781cf1f02548cac987a903f655f2a1cc25b262657143a8542d8ba657021fdc3fb05ba094c0ed828e818f031c586522da3a637dc2ac93349ea740e46b7c42f2b5533864769038818f177c06347f5802e085a2e8d1cf2b7501de03b800e818f50b4110872b018e28ac57e92270fea1e042ac85d101ba16023facb0f15823d4c54b93ef1016272c4e495c91ade303c5ec87590fea1f9c41c882525b633826b7c5d5139257245ec86a10d3a35bc41a4f5386ce48b47a989cb139229fc4c88c0f1882) (ReplayFast.packedGroup 6 0x614aff8827169a1d1c5d8c64d026e20aa0a1c47f09020a4c0a18bb09b5315bcae545d7813a2cfa0c2cb0f1b5209340c280c72bfe4f342eb88471b3223d272ec375016d36662f685a716e619340ec94e88baf36a4845824d0bae1cb42ef81850dfe031c53f8e5d1d8e3d444e58c0f1706366480f4e5d94fe32f47618b0b1396303c524959907b2064c7138e5c9df3108454b45d7961e09340c295ff279a36a438d908b0dfe17b42eb81df1d1753a4aa4864d0b4e1f3a2ebc5df0bca29fc2f5926b0bae4bec3e785a11cc5175e2f5926b0bae074c7144e5d9df2292a65ad48313b9175e65a89e1203d088e45c817e830b031caff87c9211636a412682230e5a175c37f80412c0617ac2f6800f0f921c348ce81d70eaa156401881852b31175e3e3855d216d15a63e38e5c84472c3c0638da90dfe17ac95785ed04461f24020800f03a6580c38642238bda031c8458da90dfe17ac95785691096107c74587590e02202c4e589c9181e2d5c2eb93bf28ba003c3a581b703d6088c644901f1b5a540c1948a548baf3a2c3c38c4d0bae4da423382b12961175e40589cb181e3a2c3ac85d6ac073ff43a3810b0c9957e67fe8e8a9b532c3c063824d0e4a422caff96032bf2211c15c8da8ac0700f42d39599288258060998d34abff210c06355fb85724ebaafccb0b15fa2a5c53f876d10be481aad6cb0114fa2a549858a62ab1f05740b380f4a8f30e14a51534ba9f229a29a4c2db092d42de2e5803d0b5e510469a852702661b527a4c02d1a6917263e284551091093612680c717ca42dc1268f49018e4d242e487e7171621229a4d5b9018d3d261268be5018e3d2485bc69f21153d261268be5018e211c58780c71e924d2485b88430fda1f1436c902b82ba119a7a4c5df2579368e22b8da29d1751843a88d33a33a1c32126c24d161919ce1e98c0f120e481c1d787592055093657e80c70ce63a2c34f8797205a031c3398e8b0d3e32f42ef85e5049a508c7a4934b1016175434f89cb133a211c587845721a61a7c69a85411a662e5a9a5c69f1cc61fb44214f4990162a047a48a669d1719cc3cb908a9ab30d844d44673818e19cc8e2824d2846202c4e58991181e2674745934b15fa2c3c358863d171635629a5c673018e56e45c58846a1f311749a54e8b849a2c226acce8b1a0a1d8c8f8856f079604c413a83c119d608fc4a0873f21f21d0a339cd590ce61c8440589cb188231dc4bad4c314fd19ce6ac85df049a508c31e8b0918ee2bf440589c914fe19ccaf48a3c8ce7202c4e589911042209c3ac8c3d0dea339408f856f147e19cc3e68974a6633394560527f90861f9c413510fab72443a8e4c4631089443e42188470f8a4eba6acc80b1396303c587824d15fa29fc58487631d51175e80f85d6849b031c3de8d590499434e34f8f8183221b626acc0c7209a210c3588f8096f30e4424f424d818e09346ac8e43021e44ac3de8b791085410622f8eb1001d3566126877f0eb241044058b0f1396303c6ac901fa94e20926acc9cb181e175e51c8b4514e109362ef824c8ad34b94424424d818e1ef46ac87210ad2325435886b300820b5c3ff901f0bae09348874d59818e434c41390411ea2272c6208d59018e1ef4421869f2b1d35666ac80c728f2043c5b992f508c24c4a887c02d28f135666ac80c6a083177c82050d38f7a41344228da3ab72368a85bd5b91b5d413622b86b310913e066d188449ab31ef47c08d590e9d410656085691b824fba6acc5ed209925c6054800e8b1301d40074569818e1ef4253c69f1085031e0638b1084e301945ad4221828a05fa063c22115fa2c344b8910f018e088431e84a70eb22c2c5248a0b06c620344e589d1139226444ce8d7d17b209c4a1194e116121bd47c987df23ae34dc41b8569188a305c87b8943114909c68878a4912e2282c1b1880d13922f644e58c41018e09c425385891fce2bc458591c914fe25165b7882a8b132d3408f8a4914161d64410863d0d7e3f9c1b1880d139631045f3806b0b12201485b4589901a272c4c88d270dea071c26895f6894f25c48878221018e18f46ac942329c22c2c5248a0b16120d8c3ad880d236a3e4c6938c3f139615a42c481bf133a475c4de90f7094e0bc44a24ef9941a2b0ca5f8a809ab303744b8910f04e2088406387251492282c1b1880d139627544338d592082156477c5041a082434a6accc4117ce49fc2ef8ac119e24cc453f82ed1dda1bc46ac51c986c60bb47188e2d21c60c246ac82751e8d434e5788a9720c220bc9978a7e9df356b42e294649b0f094c8f9497192e22c3263ec2af036a081a5ddceed1df125c611080c70e4e1c9413895f921a625c42f294191b0d25c68698af116160e4428989710a6218a4296861d10162b04a0c8ad313922f646428601011a31f45a6818d1c1601744ac84c921c64fcc41a91c902a22eea63ed5ad208125c68698af10722006c2f2941915a6202c4e489d3190a260c63e80dd169a06344b84c7d8c0202342ff80f509ee05bc63e50d38722006c0c9862f2b32434c34e86a123ca4f4c02055f9961a031cafc94e1221e57fc06382210e4a144c88795f928462c2ca70863d0d7e2a5c5248b0906ba1d6cafd55ff952e29241ae8d5d187d57ee8da880d1f2630fc4e585690b1226742df873d129e250487b55f9961a443c138863d2bf2)) (q (ReplayFast.packedGroup 6 0x210c3d482b91b1a2c2447a875d0b42454454b8cbd21ea29948a08a0a9b1b1f1c0209603237e1c3454b81b905964dba1a3c34706b2299465e8a96975729fc587814f14920f641768051030a2b0457e93fd21b6210c5d58723155a133c6c687c7167a2c226c6c8430572010423291bf02ba299454b86d7068a18c44af8a0a975701449fe90db10860ae43d48b0f13822c2c57e876d14fe053c52482ed1456454454b91bf008225e43e38b08829f01440c28b0f14fe2704585814f0dfe1c6451593fd21b6210c3d482b917562c2447a875d2976168427a8a970712434c8e5803097571f1c02096032b69053e0c28051161e29fc4e08b0b15fa17943b6814f071a4ff486d8bab141636343ce80dd2689363642182b9083e2b4cb1787c714ca0104179809708ae2a5c903834f1b19053e58789c116162bf43b68051030a29fc3948a2b27fa18b44218c430f5213d454b40cb908e527c42140519582014452489c1162229fc0c280cb15fa1c6427c40cb961e29fc4e08b0b030a1db493989e11326256c27c8723155a133c7cb86f5038e19ac2f9866d00ca412a028c9c1161e2c4453f8b0b030a053c58494e10eba4ff481e87191e2e28ac27a8a9720f653ec5698a0b0536014453282f3086e584c5a440519e2e1c6451594fb1416004c560907b15a60e243ae928f231658c4b15808d28de0144326831907962e9c7138de30aca15d44f082c705821b644518c8702de482c065806916c940f60c28a7f13822c2c5888b0f029e2c24a70875d15822bf481e8723071a2ab491984cf136227ac59e90590fba04c41ed85b51e3220da81ec18514fe27045858b11161e053c58494e127fa1d743948a2b09ea586c54b414f93822c3c5888ac114fe2c2c0c2903d14ca0bcc21b93fd029e1c5c38c8f170bca28ac5699635023e4f5c14d8a0b06a62dec47b88fd11f2303c49489ed0cd642bc9058e2d16c9053e7ce8ac115fa06144e08a7f161e40f453293fd24d21c8c55684cf16161db41798b1116fe0a6c37086e32c4a2a5c969824d259a481c3d9814f13c222044ad8855008e17cab12c185071a2dcca7d961f801207446dc5269961e2c2c57e876d0e5228acb0d9269152d40f60c285e527fa587c58789c116160614b128afd0eda2c4453f87291456586c54b957507a60b2c90389e313ca35f44338d49090616c481e563986b22a5ab1bc34706be27e2b1ac6ff1ffa56d2b19c847108651ec47a563186ee462cb1580b6ac5f211c421962da5621f1c9d7562b80761144b14c20112d5589e1c4928ea7af0e3c318807d031e4f5ab12c6ff06ee3224ada5623899e2adab10c62d18954d160c290db10864f3447a8b9d0b42169c9a2838d17564d8ca3d90d31a694d163948c9b0c5a4d12b0fc38d2c3b37149b1561b8c5a310ab0ccec5176a25ac0b3946108d9585e0dc805d063527062ef89c0ac2727b41a988f92359270658789c1192a584c53f8a4907b20bb40c2871115fa1c745568ac1099e2c4438f8a2b02425854505960f19c329245158a7f152e55d4a61835919c158561af895eac2706143888afd0e3a2ab456084cf13823254588871f145629fc9fe85e52946299421b88fb2c2318c464e48fb94fe0bcc5698a0b06a6025c47d91ac9b8b18c46e254a398960ddc31885ed0bd6528c941542f8e3a1c7c0108395032618c407a86db23ca059ca17560f832618c436b560d832618c407a91e502ce126a631c4cf06320c5c02e81b918c5528e8d8910f8362003a83ecca11445270688781850e22508c38f94a32c1a29fc5158afd15e22c445848b0f0ec62704a0c812120fa3c3e5328f0f2a5541f63b192cd152e0e244e08ad32466258c4f58c53083e41f419d49c18c26206c1a1960f14920f644e0560f86860e2464e8a97203a282ab06d4a327f957fe3318b0ea947177ca5181850e221c7453f8afd16122b045568b0f152e133c1e98b3cab530bb41e68d50a87b133ca1e54a3830a1c7c388871d2946177ca118a7f15fa2c245608aad161e42dc267876306fa2dfc42782ed00ba0cec19c8a49066a56a2a82d50514e9528e0c2871d0e22177ca518ffb216d528ea5d81850e22443ca508c5906fa508c38e8a7f15fa2c245608aad161e1d8c2678b7f109e0bb402e94a3149152ee01e802d0aa234d2887c5df030a443c388871d216f508c53f8b09216e2c3aa4fc7c725c942de57e8ac1155a29943b1904d899e527a80cc5d3174d3efe9e6904c9d170d1c5274d9985da3c7c4338806830b0614586427180da09c24d7c99b135d2ec604d80651f7d093617983d3240e108480c4185849a42dc74595ff279a2dcc0c28d9903b255243e74185830a42dc74586ff2bfe17ac3cd94bb005a58145d856099a7628eab02c5a70ac552ee553882d0e1a0a24209539395aa2dec506535b83be52ea8cfc843279a17b44158847233e581447a4e8b849a1c9c85b80c70bda17ac9ad87a9279a4e4c5b981d11d1558162d3864ca727202c4e59423272636b44de53939016272c4ce89c9284629fc58495e92c0a291c0078b99249607ec9c9535b8bda202c4e585eb284658249ad960baa6e29fa9add503001e0dcc0e881fb26b5582653f8a491016581e4e494232bd15816af48a4cab972a641a88a66a107420c507547b807a51eaa81c463109552c6232884aa9070c2c52453bf8c9a4bee3a38826a16f) (ReplayFast.packedGroup 6 0x63c7fe545994fe2a5c771944325a72c445848b0b29c21d749695443a7fa06140288ee324fe205c86d863108ca210cb1688f527eb16849ebc5a726db1b64a67864ca4ff014440b862d21b6210c15c963308ce580c3838709291a49fa771d3fd030a01449b693d71dc629fc5608a9714922c446868a0aa0d31df43838709291a41a29ebc05126da36b453f8ac1152e29245888a65294e10847958a0b278b18c440b4d0d884e34329dfd0fb069e27da9b6c05121b6205c40c95b90c5a18c46d783990bda17ac9e2800ea68b0f34176817b06b640bc44d8425084623a44788c41190a260c48e8dcb090e2cfc1648f62994b01ac1ad895f194a49f298cc1d9173d4afea46953124ff46743aa5269872e2062905cabd15722a345658a3f1402109c8dfd0611e4a314a89bc38f21213b7e0dc8edea16f27f421089f89e93014442187c5192a302410285ed0bd6003c0ec8ba127ea06da47dc9cd0a2d061658785e50309093617983451e91061657e8a7f00a209345e88ac127fa061412688fb155a133c0288f15216e299278ac6311e2942de5608051141642dc5de8a48a16f0bcc1ec834912bd23ee028862d11f6207c5888389072651fa47dc62d103e436c8df84552966172c020424d95fa29fc560818527fa014485b8b0b152e2ab43b684cf240e19b433589e11326256c4768f970dea17cc40286e10dc6093453288fb239618c4a408a48849b481c4ed890507a6108412683af008e44da8e5c377103142de0c293fd00a218b485b8b0b152e48743b6920713ca219c3168a6524f206f451550b7a7fa18b40c2805116162a5c5698a0b0eda0f4c41289e111da23e428b88fb14c93f961bb8baa9a1b0f4c1768f2a91f7207c62583812985145e179834f1a1906169fe8051030a0d0c56088fb06fa4b241c48393072a30346d68ce114fa298c5688a4714122aac04b83d90a2d33865248a2b1416389455648fba7fa014460693fd030a2b0402888fb06ee0e041c18ce114fa28e450d89fb1c4a45fc5394ce1830a23ec9b6838307020ddc9fe8ac1294e2bf45248a2b14160bb47129615155a12fc3168fe491f729fc9fe818515820d0c57e8a9714ca2b4c1e9842105e623ec9058b7b14160e3c1cb91cb19c22c4464a90b6a4170f4c47b88f9181e26f46a28c9516224afc41248fb868618b43188aad1416133c4af8a49071a23ec51551cb8baa1b4a712c35f12b9079e170823b047a06c498c81e709420a2c71251b185c208ec11e81b1040e0adc15a88010da2127a6d1cda321b543ee1a2834913f9242e814890b0761425645a90389e9340e447c92c69e570d6c035909520712cf62678b3c9a730bcc4de88f71a7136e68388eed13d52eae2f685eb2362443c6dc408780a604d404341bd872e20720c2c81900a3177c0288185037a2eac3888cd199a220ac4238843104e17ac3c28aa72c0a23d409b9440975701440de8843108e0ae47958f49175658cc86cc46702c64efc42150d3a8b2312662494c2975706f402888471e56210cb178baaa10b291c3ad8a4aa097582450b503da8862b127a4cf2b037a014442388431dc22eaa795c05124fe06f25d5c8f50dff169c423882708d62eaa0dec051037a1bfc4158cd1104e1e145538d51826e04ec6ce864d0b361b6237fc051030a06f438c944d0f361c4438c86ff1aa23d245858b11291628ac5788a971e560b2ca6f4f498f0a56d2730c82b19a23f826a8c6ff06ee17b42f5800f03b24a3c9bd870d00fa2a9a0dec051037a354441588272b560a346bf8dc708261e8409b813b0c9a1b642ae95990bb135fe4158cc517ea2e342be8e691a6935462f28d51037a36b402881851afe0824391871f161629fc5608b1115fa29945248af115a62ab421b8ca11e920a6c4f689ef13e62a5c4c988ed11f222d46be8867079a0d1433090e7227644948db92e89aff06f4a264d51830a39841c08d7f0bca2bf40c28e610e460e046a881bd00a229fc5608b1114922bc45699419155a133c2de8f49152e55d47cc902f13da27c45058f1792b624ec64389830be63c5c2904f498faa209c7708759284653848f64e619aa21f540de818500a21ca4a26862d105656647f790d9104d35460c28d510e3e2c2a6bfc5e52c3935460de818500a229fc5858ac116222bf45158a4905da1c743cb8aad152e530c1e6835911da35446a2877f21f506f602881851b1a35fc73081bd0e460e342f28a7f15822c4457e8af114ca2ab45699419086e133c2de8c5313da27c44ad893b190e260c2f985212ac23c5e7d986c900ba004484241bd9cc235fc0288d8d18ee1ca42898a7f15822c4457e8a6514560bcc21b85e516222bc4569941927e627b44688c87116a19847d98d3d1a8a1b84371809b1dc2214454b886d05960d343328017037a085a730c05118ee2c2a6bfc18500a2363463b837718ce2a5c53f8b0b15822c4457e8af1084e35fc39185e5155a2b4ca0c93f3099e16f44f689f112b624ec64389830be614847d986c900ba004404680c302de03b45054d7f95fa2c440288c77161629fc6338a971b1a28ac2f28dc128322c24a70875b1afd363641588271fc215e42be8e691e912eaea2e8d3493830a2c18b434795aa3ecc579414f8eb63982028c5df161e29fc4e08b0b030a2b04028814f14920bb41ec8bab0dfe1c642f28a2b15a60d1c9fe90db083e)))) (q (q (q (ReplayFast.packedGroup 6 0x10943308f3916c924e653f8a97268a282c3328041079a0bb417f8afd1b562c2495887c914ca211421083451762313415590d3072e384455685bd099e2f840dc81bf038e08cc008852112723214330909716b936ae17695e912f2263c51590571c222ab2279cb0f15824ed420f846314ca03341a28a0b17ca49a42798afd1b5628aa662c4552559102e35986b10cee0bfc6ee8cc51d4601043cd8455108a0ab424f849d0726102c0f495489bbb4fdc17694bb25ca284c42292a3137a340c4b18a6d0c020df46ee54bb85da0f644de880712c623cc300808d0cc6281c0208d3d2102298486b8a26a94f0e54889c6332225527e22a93b4a9033e44691547d868a51be1ad89f8a8b30e5c6f551db8e46476aa27c3cd05da226c4c589f4a4d31c7c93444f38e3a13caa21c57d0bb550be38f87fca7a7061458653bf85b60774668529980d633c494c8310a77718bc9d0c1890dad4d8e6758875109a2304032830d06220d640e5532b884a3532795c3e31e552dde1758b76975717945d5525582d64952441c2f11105478e1fe91e280330d6c00c48698b2e21a2292c6150a494bf641894f0a3cf1a548f343d590620f521d2c62307494b1e36795e6a57f50bc78a52978892560a93fc1632a1d49f612d932aa4ab00ec9dd40a385fe028a8e3c4492b1137ee0178dfaa34317ac94b48c586ea231287bd3a101e14106176927c9fcb0bac9634ebb80563aea78bc7c9208139ee16d95de9bfb0bb4a894d8d86f24f4a6bfc473277d159e2b3957696670bfc5994d5186e2323a69ac03f25f933e62b390f68c17182c73d44b5896a4682668c391254d09be137827719f21b143f24cbf884a05d489146ff8f0a1c22130cb891b5e211a116c0472ab506160288185045a34d437f85e504c11bfe7708d8d1056209c6e38b4d026e04ec40b864d0db218b42ae85d884c31bfc0c28d351dc208b4028936319a2354465f8b0b14fe2b045788ad32aea50645568afd04c216f49f984cf071e27b478b89f084c308b40c28d351dc21bfc9b18cd100a2354465f8fe504c132fe65f80bf16162b4c53f8ac115e22924aba9419155a2bf405193f30b7a133c4f6895b1276321c61785f30a42425c92a4d518f0a1c1c95f8708997f18dc65f8d7f103933460288cd11aa20e3c6fe4d51830a34d466893630dfe3b847f28a7f04c309848e393f299a31bfc0288cd124fe5132668d363030a34d4770822d1aa229fc5608af1152e2b4c5249345141532fe6d68cd104c232fa6a8cd5115054d8e37f8b10a5c71e142208708a4ff0e5c6fe520b814e2dc28f6d423137932fe65f93f2a38f27b4643941921b35584532503d95722a34500851714b538160f087089aa32a6c213903c9a6b1bfc0c280511aa234d48e588191aff0e04a264d519b1a20ac413828d1afe371c6a884129a6b1bfc116818500a220ac2f283cb103234d43cd8e6116e638141cb947c9c0b36b41a1839919a2074c130920b0e1612fcac890d929c2381286cca1514a640bc5504d35830a014440b8819104e20ac14685eb0bca08b423587a1171a15fc2be8d35007a144486c8dc7071e0e348e350d9872a0e4c8e34fd98eb647b2702cdd5197f513c4f9422d830a489c11644f38c66205a116c1850f2e31dc116882b104e371c61e813b026e1b642e68d9c845b0614028822d0f2e209c4158c3d0f2a17ac09b88190c9a36741cb9605007e166c9c8422d8bca06140288be5104e20ac61e87950bd604dc40c881709e619346ce8637197e168c2cd822d0a71334653d8a7714e22a244fd8a550d0635ca37fcfd92c5e061442388431c0a23d466886ff10853f660c28843108e0ae47ec8ee121b13f660c280511c0a20644239633091220aa702c1851086211c15c95b90f2e36bc2338e0502ba1fa44134e05830a1e5c63b8c9517f2014440c83431086211c15c841f0c7a119c0a08be51c0a0e5c53f8a49284657a47ebc8e9298538166d68be52846381453a8a7b14ee29c451c89fb019a2952702ce05151e27f451d8a571f8e395a702cf831c0a3f627c1ca5b146e29847c189f89c0b381497183cd24fe281c5018bb12bd222d448d88e912121984873913b1fae353293fc3cd205e2ddc5674e059c0a2ae20c2c5e50309473612681df047a08e416a82069dbf15e43834d8383be55c2126c1d923990616028824d177a09340288bd1049a06149fe8d83161d3a4ea92856f2bed360e53f8e931b062c4460a95189d27360c02890db10862064246949f11ea368e2d086d89b072b4c53f80511e2a368c5888dad158229245328a0b07b210dc5bbc06b06922dda126c24d161d19ce31881bc849b4ff4028824d0ce60ddc90e8baa8ce729fc54b8051030a4ff41268edf24fe4b4c7e08b111d2629945858a2b05e649e448e891b0ce62f646c1527f9dbe01447718a7f1e932a5c8e58fc1162227a47a488f914ca0bccaca4fc183be0e348e64f49884e0f4c48f89e113da11fc9038837057a1d647e04ee38c620e3c40f4edf80a2472c7a4927e849b093453f4ca580d6256c4768cf11dbe0c4a126ca97294e510c028818527fa09347718a49243a329427c838126c532961768acb194a285290ec63124390936771944327fa0614a2c8a7f152e0144a538dad158229245888a651a1a55d427c83451416093481c8631072e02344768d63061a06e402e870901e2) (ReplayFast.packedGroup 6 0x21ae08783c8907b1acc2308846819b292457e8a9715a62b0406693fd10122fb47ec8af116221a0c33288a114560d64165886b219625fc4d9883d0cc2343c3d987b122cd432e26781c51326470c7cb83cb1a1121ae5158b110d06199443589ed1a36432c58451678ee21f5c5b281750d91432e588886da6c62dca41ec9ed13660b2c3419197107a1f8c69d842f0ee23aba435c2cb038a0d644c9895b11a223b464390cb2326085c2ff806500d6005c435886d20ee4c4425286f891432bc458886830cca082445085bd22ce25fc4d989ed0cc21b240ba91770f661ec45b282c90ee2343a8bbc83d08f21f8a8b3c4cf1326256c49d8c8719e217cc290909700ca00544359077109a06fc5d648a195e22c443418aad1c22282c4508097011a299469885eb03f649aa450d167114218027ecd3831615033657e8a4927fa20245f68827128a1d649c18a9715e22b4c560942327a6247c4d98b0b16120334515835905963e446b040cd8cc219940668aad0b7a3f6482b87e50f521ebc3d6898f059221145ab8b6508ba449453240cda3b638445328a0b019a45dca40542f85861f7a8bbc67722ed4f4e4c988a311da2c2c5848d7520ae28ac55680191c22282a895cb8b275a010478bcf17022e44aa9d6c11526262dca0dec72303793c5e3e482591e2e157c3ab539797362dca9c1c80917da47149fe52b786764adc1a05363907220d420f92e38f523ac284ac2eb085a0d1484a52db8abe532281dd03b108d0a8e0c286a10d3a45c463383890d3e19dc151804115a62c4457e8b0f14ca2c2c3b6952b13da27ac6438c0f1a7a209450583cb03263c3e25082ab09350a8e0c286a10d3a45c434f83890cee010458882a328463c3a8b8c3891fde3fec366c3390d9a45c402042a385b21f0496d84a1174e0a8c71152d38c6247927a4ca7f030a1a7c34e867714924b8c7308a9716222c3c21392cd10721d644f988671e922c2c96985eb28ca156484381df1456586493c8a649e9339840c2869f161e1c447718f48a5eb18b44bd52e39492061434f8677152e2c449718b0f2596370453294231db54b8e5608afd030a1a7c58886a10d3a010433b92cd0cd619b43ac876d0ec61de46758b0b16121f0497a85eb127e003ca51804320ee3c3a965c3771b8a2eaa5f6cbed16193b6e1798edaa55b077c86bc24d1b8511063c284412b8e4b8a6e1c23d04720aa41034bed97da370c5248c6727f93c3e7878a7e9cfb4b2c6d64dc397da370c5608a4927de370473094229b87061433b8bed15e22b4c53f8a971492435c73e8b111b8641c44f689eb190e3ecc0468c192a6d435e86b8b0b15822bc45248a9714fe061433b86b10d660104956837708c64b968248b72a55b2b4c5248a6505e63ce43318a0b161e37047308c9d16122bf4319875b1b4e2ab286bca4915822bc463b95fea1a7118c9c14e0f871a383a79ccd3d1a96145a773c463276936ae0ef91fa97eb0adc4224bed88162c322a5d1d71a0e152a209c37f2759102e9e9840b17da29fc34f869d0d4219dc2098dab15a601045888b0f07b22fd47738b0b09f23ce44128e270eb21db4584946515fa523438c87069e7327844ed8c8717b21804a95808d21ad3b9e0208ad3158219dc17f80f505b2282c6918a6506fa3fcc227942325b6127a5facb1105fe18b477384f912170e4c6f34413900a1a7c34e867705fe242c415882707960a346e38413027636545608b11152e3e6427c89ed11da226c50586311c224e5a485c8050d3e1a7435086bf0cee18f4485804116222a5c58782912aea4b3441c866b0cda27ac60789072052392c43c88df1fd12fb69e9840b0d3e1a743508677158229fc58882ed1dda26ec4f5898f1f322fb4587879b1dc2209c3cb882b15fa2c245858bf520ae15f479c8aac97db2b0453f82ed137623a44738bed05fe0f6486980f51dce282c556806b19e2420418684cf14560d0c6f58afca1a729fc58882ed1376276c77689eb161649cc5dd866d215a20e42b987b11e313ce631686dd0922206a773c0f50e3a3a8e31685d5231200747e640f59e2a064c1ca8631294e1c7c01091e501ee03d4053804101160b64227919883cf0e4c0f391889b332a5444d8a08927f0b5ca17490b85da2a345658ac9079a109c96690710ae627ac60789071215102e9e986770c7a102c4028af115822b4c53f93fd1b562a5c1e6893f162255d4838866513da27ac64389071f6617fc1d883af095a3f6c0a581af1dcd24fe53f8dab152e0f345608af1100a1ac43598d9500822c2c9a28665141624fc57e8d9928b23eb45848a2b155a1b9437382cb0b7a198441387590fca26cc4768f3726c524fe53f8a97268a282c14883cd100a0bfc37586e31a8a1f24958884514ca107c1a28bb121a63ed41048e1110da231c556801503ea16f426791b3127e14826eecd4b1cad36e63c286ff233a1d426d5c79b1dc2508a6ccc7850f9251844224d9597ca13ce913942288174f4c5788ac115a629fc279840b16223bb44f593ef1dc21e5c5848d1b1615102e35886b3008213cc22a88450f922c24a4f8b0b158229fc578840b0cc636ac7c58b0e89e729fc33b8a9709e636e4588493993d641c2279cad30d661ac4020829114fe2a5c1e682ed15822bc433b866309e62c2c9a28a0b12723eb4a2c8aad14560d6433282ed2bd236546cc88e909fa)) (q (ReplayFast.packedGroup 6 0x159499049bf87124dea44fcb0f162229945698ac1161628ac5248aad14162c24b1b82eb00d6025c009875d053626fc067911507d60fa444f81f116ca2f646e849e98bda0df45ba833918ae17ac00781b527c5278e066963513c62b040eb85ed0bd6003c4f48a65243a107c2258449008215743268b9b0776168436c8193091a021c505831915a64504524521d8bda17ac00780cd15822c3c74c922d1bee15f43ac83cb07e61b4c3188a0b1fa223b45248bab85d649ea4f4c44706fa2f4492c872893c7075c2aa855d2a623e9474c45558bd617b4a6595490c99075e2aa80cd2c6a075c56089e313d22dac588948b0d5a27b45568afd099e507a4f4cb0f0bd617b4007825b13d244b4237875724fa192caf549e98bda17ac9898eb11bee192c3d483cb29961d6458888252afe276a4f1c0cd2c6a075c587855513d21f2c5b58b1129c217ac2f6800f13c6107ca8f883706ee27ac5d58c0f243a50aca3449e38bda48d432589e2a46b0f2412a81b5256e48d419c49e38bd6143c2f694e10c9a043ca8494d90b62171c018824f07820f2ca3489e31afa1f7458549e9819a58d40eb8b0f0bd617b4007825b13d2107ca6b855d29961d5c3ac87a9162220dca1889eb06ee303c5d58825243a50ae1e5942b0e5150c641b908793d6303ca1849e98bda003c06693131bee043c32594cb2b1225ac1bb81fb17561ca490e41d7819a58d44f4855529ee107c5b981d708de517c0ec81d316225384587951f106e5614a4b41d7819a58d42f6841f16e617ac28787cb29ae58f4087864b077653642e3803103ae530484387591622547ea70951f106d58f62f696350c9a52342cd85512c7a00ac12781d7078e421cacd9588ac7b00c43d1870d0db206cc09d83c6a9ef17ac28785ed13d21f2c2aa80cd2c6a2dd40078fb1021e192ca7b83c1049e095401880410b8e5362a7bc3cb29ed3ec63268fb10792523412a81b300821c342a887a296eb17ac28785ed019a2dd4087864b16e25424a6c85c7006213b412781d707820a343865509aa1255741c1918096eb17b4066864d07922dcc12a81b500824adc19c859b016e036c36c49e98bda17ac4f4810f0c963ff4a6549e9819a54c42f584ed0bda1554b1a864d0aba17648b28b7527c244b4237825928c22dccaf581b71ffa074c09d86d50c6227a2ac7d15709012dd698985d11f620f243a58b74a2cb535cac74eb38e160a2c3834555819a58d420e81151d662994587916528462c44a70963d28d20f2c2f6953923f21554016800f07860f1c0d9841f214220dc4f69595116958f64ed8bd92c772a5c64fd4e1193d4f4e08a963b2a714596759803d00761f449d68f5d8bd604542f6945d24d64b6c93e83c69d67033408a8eb31eba0574a2e91f90aea1b627aec1150bda54e48fc948d0aaa15e40078f5d07913ace0669635083a3acc01e803b0fa204542f59165040a49ac4f4ca9713d2096c9e98751078e06dc3ac83cb03721c04587882513c223b45248d63194b296c65289f8ab1f4c4c00751658bd61c648b28b9ea7030454a9c91f9291a3b7a759c03d019a18c40c48eb326fe0084b1e958f02ce0e3c07793810bda022ab1ec0cd0c62062408a816d16b258ee36a857523f14dfe1cb8e729d6700f4a98937e883b045401d845b256e0f247d885ed078602ac2f58eb3001e4b6c0da91f912d600b420e56359056209c70f8403265e15f45c686d90da654e43188194ac672c7c3b68b06ac6301ac188562f805a00ac3d3562b961e0f041e58b3d95822bf45848b3d155937b61c98decac4b0b5cb0ec1fd0475586e850810f2bd757ac1e356199592284c5288b051466389455a561381660102b04c82522921d8ca01560594022b2451f83e31749176e29e853b0af6176a64bc38f192d580e53d8abd1526281c52283cd11354ab638c838d255957fe2188eaeabdb07fc0074de78702379a066c5e50199579e1c08deaabbf2c5c5288a9f163a3d9451955ab93de35f454b95c716114ae622c92b8a28f538457e95ab152e56c48a355c7961628acadac75b1a75451e57e94e12b56508c97e89eb1612451c4f78d7d13da23b44c98b0b0eb6412c37b8e8705d63ddc5ad55b1868a0d3450b55ab946e299c52b8a691eca2862842d085149933de1a28cf6ab33298c533875b14d156561758a4885130a240f44ec584b63b148e987510672157415c87d0ab230a2c0f45589851a1072656c0af1959560e3918816928b251441355778276065a6aacd55106d03369fe80cd1012387c5f6557193da321c86c5531aa622dcaaa4c10f1ff954de1ca9090aa631e1cac940cd819a2b02a92c45d24b103364048bed019a544c9f7551985ee2152a89c3ff1055543e37b8afca7cb2dcc12d94f127ca1efc0208115078e57b48e754fb990a4362a78c7c104b24f92a6fc7911bbd532601694c8a99f1c24385857f2b36532601587a2a97707648af54a3805607845d0548f810e56c2a40c38f28b13f0638c8fc0a8b3473c8e8831903c201f401853d383b2096ca4787890f0e4bc29c1c70d01ba1c22066c0cd10122fb499693fca6231a04342888110ba252467c87410e7a06bc84d4c9388fe12141e586c7192620b28e1c3df1d5d464e2ae9396a2ef4eb402051679f62097a3edc75912fe247c363882d07961f6a865c429058612127ecc5bd23521f8a450c71120dd) (ReplayFast.packedGroup 6 0x38f45c9800d0082143cacb46cbab82390a278c21f0112033496784f10bda04549d686cb073202e40b6881b0da239a43ff857923f11b2e0668631274113c606691c51b8a10742784263843e08c404480cd238a098c8e586cb08de00f408a87a527ca1f4a3d2d3910ba6473c1e392dd050212bc3d246cb819a02241318ee3043e08c48e285ed05ae1b2c11384f08d97388c3fe91cf0ba21e947f6828b2141098e10f86cb138a022406691c5043e1b2c20e826300811d3654b83e314911b2e9e280cc85af0b8c13d82850781089e01e93ad0fa5087e04480cd0e3e19cc00f821f0d3a1a8402082d7044e0e3440f823b0d960adc4004227811203348ee871f0ce6087c34e86a100820b5c00f8227225a2004366c6cb102d089e16b871f238a205c36586cd1001087e06680890e3e19cc00f821f05ae089c1c6823b03f22dca113c089043e0b5c01d80cd0e3e19cc00f91dd046247143a6841f225a4f8449f8e23046e0a2c01887a5021e089a3a6c089043e47143e5810f0e9a562444fd17107811d3616b80cd0e3e19cc00f874c8f9745c41e4474d927e1b3601d803f05664a8c1e483c1046e043ca7f421f8112302406680890e3e19cc8ee821f08de13c602085cd1bc5087e04480cd022a1b340ae821f0db2174c8fc421f819a0224366841f022a1c7c33991dd238a087c113c7cb095d087e06680890d9a17ac06680890e3e19cc8ee8231238a20642788227043e17b4a9c926b25b606da278c0cd0bd613c4a16841f022a1ff4935874d078e1f2e1e587cb15962b745378b7514a51f2e53287931582565454b8a491e56282a3c9cadb159229445bb8a128d9b045401e871f0ce647742f693ad01721f4c0b688170da239a48fc85790ff508c606680890e2208c4366869d0d421f2c44f804113d2228489682ab056231743fe879325e12286450810f010e1e7c6fd80310ba632c462e48a187860f248e782a718b9227e06688a101111f2e06686cd0d421a7404487110ce6007c02082d718ba227c0878fb1011203348e282310d9a1a8434e87110ce6007c956804105ae19dc6b99087225a4f8449f823b0eb21f2a843c089019a1b343888673003e1a8434e804105ae317444f810f210d1f2e1a187cb2b2a2992843c04105ae205c365880105660f226b9cacb15ba29bc5298d2314291f2e58787cb151a296c216960519151f2e53287cb14824e9c50147cb8f9627f46918a3a8f9735cc50546cd8462022406686cd0f9600fc2e6846f1142378e36c9529032a04ec1e147cb819a022436682310f9622846f180410bda421cad9961aa2e317b412a8b70a10f473c1fe85d30c05378e45089e98e2227161cc881891431c449e247cb819a1f2c3888673003e010416b8c5d113e043c6ce489f85ae1c443cf8031127e077495182368f972284a4685eb09da174c369863126d91b3638880cd270222849d6948d28b908c60668dc513d208c2202c60b234108c606680892bce371438891c5083a08c401f82638b9a4f5c9c84231819a02248e2841d1b8a53542f681d7816e4682044c0cd1012022420581851e921a743508a4922e20a8c066880908163d245248389030a1a8434e86770f3648d400f928f255a075c58894e1259e2c3c1188263057a126420f9571107d098e58894e116163b444f78d7d2b0d08c658894e10f96080c1e5840504c608c415e82bb083e20fc4f58c0f298908c658894e1161656146f141d783ae08c436682ab28c212840c88ffc8d9b126c24c8191055a0a9c7fe8750846311c43e889c50931075e5d384050ab21e1c12e4089819a075c34e86a1113e1b3433b808900822b045328449238e2b4c1188a0b1a7a258c5f38c41149233c4175806b069226f418786f115f908c678a8395032618c48f287290462127a044c0cd113e075c34e86a10d9a19dc0449087246b3c541ca81930c62479438c8020a43b0e540c992d28113227ca989335011239d41c48df3238e07849be8319006204e42504089819a227ca98933503ae1a7435086cd182a008488a86452a624cd434e85ed28ca02243238ffd032204fa88ac3952c191b367f7844706fa1b327d8c3cb2bd526fe1298ffd0ea9227e0eb8677137e445444f8b11243a2dac5328b0f15a64bf47d889ed13d6321c69e8b0914160e3c9198afca43b075c33b889f162244544df80cd10560f2c1ff916515fa48744f692fca43b2b044c98a4928ae562c82b8aa514b2348c4ff51658c6241cc3948816a22b075c0668dc513d20332670cce115f92dd65bb8a1493c723a46b149bf819a075c350867713c62dd44df9087962255c46324fb1a10e31925bac0cd03ae278c4f4c6a10d3a182ca6b91a093c7033499681d70cee18c444f937f13c62c4458792fd16162a5c64e89eb181e29245a29521298e44a451649e38d421a741c1804108b24b9244fc0cd03ae1a8444f89bf8bd617b43238645001e2e6c8969312913f03340eb869d0bda17ac323916483af0334b1a889f1582278c0eb89bf0e522f445de89e914c926fe06681d7113e26fcb1a8ac113c60e4cab48a6513d239d41f981db06320744a4749e9a8462dac57e8a49155a0bac6d349bf9e2a18c48398728913f03340eb8c1513c658d44df84472c1e2dccb138b0f2b9e227a4dfc0cd03ae30544f187cb2c6a27a406685ed2c1e02e46f78b731f62043c04389bf113e))) (q (q (ReplayFast.packedGroup 6 0x485c82547f7819a45fc0444793953e10b43c94231843e075c04480cd03ce29941188205161e2c44a4582e90fdf508c5b594e10d5a27b44f79497116a35f4175904a85d317b45b88df704b603d40db4231819a06f631681bc843f075c0668089043e0ba43b187ef162253843f78b6b019a18b46f3823115f91fbe01d803f04b217ac1e481172a111d8e316882b08064cbc20ec5cf1ad90ba61c1833b2092482a118d5df152e2c2c52491511455087e3168dc503ce1074020869d0b9617b405b92b72a521b520f3d2cf2c69075e0448717265a0ba410f82e90462033499680890e2e079c3b182050bda075a3b1c5ed265a107431680b7256e4684a9486470da3172c36a41e783ce0332174c2e90d9717b401d803f0bd6003c0fc81d3246d1016ab28a4885d30224066932d0e2e079c5b9840503a65324174870b1c12139c0898030880b367c5b942e9a99256220f3d3ad00821a740f342319f5a022210fc21f022e1f2a10fc21f04aa0f041e480f5021e5624384421fa9363d020f3c55d0aa9075e0f3821f04621374273870503ae003a118d4dd0e15087ea6e870883cf079c3858707299253fa0f3c4dd09ce003c07a870903af044c3d140f592da21aca7f4089819a202404480f508163d245249281054503d6066808903ae03d473a83f307120c640f38447250208c400f8087078e499c38f821e84633c5488a871f0041079e1f98b4b0936064c04340f583ae022406680f50896111c224823103ce00841744231819a1c4402085cd0d3a08c43688e590f3e06443f442318b9a1a744008227891e1b6207ac08903ae089c11880cd03ce00fc01d80f50a1d0b5e11f82ba84630b640668711046231741598263a66a0f02113c089019a47140eb84050f521d8c0f3802104c62c3c16b8227008217342d387bf0fee1f9c3f780dd0b024cd424c83430ff20f0411f8ac128461b2c4cf949d0e7d1fde04480cd238a10140eb876303ce098c01082d7259e089c02087bf2846173458787a90da239643ac87f709320d0c3fc88a1133e4b52450c6cb15811fe6ac08afe8fef392424888188ec703347f987111e2a007c10f90690fa6173434e86d118ba396499a8e1b0f3d1b4636c84951031101604480cd03ae08c40f3802104c60ba628782d7a57e1a8490e426386fa371462b833923024ad20f3c71f03ce19cc00f4231819a3fcc3888f15003e087c11885d3266a098ca6e8f2284c7174c99a879f0fee06440879199027d08c63fd87910f3e4cd40c8810f235e04fa10fc393236246220ebc089238a08c413181d70f820acc15c962a83af03340448231043e075c1318291238a0b5c20f82ab05620ba4a7884050ba61fcc8e792f104ca534c0dc8b0f1622508c57e8aad15822eb44c78bd910722b4c61986970cda13c63358b64880b022406691c504c6075c118821f09e20b5ca7893950eb2101433b8b1115fa2ab456084cf283e27b4a8d4405880a57ac36986d90c6254a2202d1cf077615e432642e99c461ff48e792f123e600ac14542d785c60f2c17482d685c70f0c1e0810f022e499c85042d7967a2c3a0ebc263043e022406691c50462075c3d487c105660ae415b82d7161e2c445568ac10da227b4abe41d784c6087c04491c50462075c33b8405083e0ad41588b0f162220e44f689eb1326303c1718ac10ea21b2e3688aac85c71d6441283cb216a47cc1718aad287a2b02301ce01107110160eb867704c6087c04480cd238a08c41748405161e2c445568ac12a361b444f64405807600fc6e2840485d309643a8886b1c850b5e6e2834105a746041e441d784c6087c04480cd238a08c416981d7083e11641588b0f16220b5c3f98a650ea22ab45608afd0da2228454b89ed0ef21d8c3bb95b118663d4c52542d7a72a1d643658aad15821b4449f41d785a6098c10f8089019a471411885ed05ae1fe430181d7161e2ab45608afd0da227848b882bb040638241e582e883af03342f68263007600fc6e281d68da3264ca1e8afc85af00ec36842d384c6087c04480cd238a08c416b8b0f16220b4c15582b50ffa1d6453289c5155a228456049c58bda0b8a450d4231142133ca1f893f952e2784a7742e3807600fc2f58783001e07a491b42d3819a0b8c2e982d7238a45c43e5810f00620b4c3fe82bb2b12382410146039d622dc2171c03b10020aac36842d7807647146e284590bda02dc1a082af05520f041e487fd021e5622131c089019a4b3c13182e309e20b5c3f686030fda24fc11342d7819a022410f82e309e24b3c13182d70ba617343f987a500810b5e16b860388de1b42145c28b2b350b5e49f811505ae0f0c1e487ff07fa2e4ca9c44f1a5960332171c0cd01124b3c13184f105c61fb4301846f127f057436c4603819a02248e292cf04c60b8c3f68dc5083a4f5c02042e389e203340448231043e4b3c171846f02ba180c10f823101120334967826305c613c423785d30fe61e92450ca95212a291a3d2c1150bda54e48fc92db0ea1180e06686db0c62143e6708ac085c703348e28dc5083a01042e6850f0ffe0b8c01586028a1f17348e2841d1b8a1b2c7f6860289e3033404492cf04c613c43f682270da113c604491c50462087c27882d70a1d13c610f811509e20b8c142827b0789143e0669475019a4b3c3ff86cb1fda562428783c08da3378c31886d28a1f) (ReplayFast.packedGroup 6 0x235c4a08f4704921eb42c650378f5a3cba6bacaf315de29146ba8a26a0432ac46728b009c93567456247cb90563924413458d8e821634743464788be191c3e54ecb9d962a5a7f9c2df0ff93fb69a187569fcb097c6a74fb188c6552a7d7c37f003658927bdc9cb1ea13d7640589c916ae2b4c5058a4914ca2a5c53f80971fc91e9e3d38a4696672ccc5958a4e9e931c6c9ab4f4188c64ec279ed52f25de27da795d3cd02c6212a735c3911cd53a4e7498a7e8b1b163467c47a794c6538c3d34e99961629fc74c8a649e2b42bc8a792ea9dc70dd419d4e5385b6394a16ec2dd03b608f276fc36914153b6654b8a491a9a29fa765c80b13a2274c4c18d7d13962644a118aad16122bc45858afd0b7a1d6c82e8d9d0fca1b246d487ad1d8b05d48d44d7386ba35ca751c38b1f093a6654b930b161d3a4e52483d9161d39b6585958513b939a624d956d093d392623590c49c4754044e54e1b9faa20aa6f7c80b13962644a0e4de39d8e3ffa6f0cd85131136763ad914a9b1329145268d0f1479361e0c38d889ae70f8c7ff4cb1a16e27ea4c5cecb131532960bc8480993f05ec5044c6b935e475a47dc42111f64d4a61dd18106812f0e1ac89f497270bb453f4b758c564dfa5b8c05d223d2cf63138be293d31db46f049c58c5641ca4d0c8ed12e913d654b84f5145524fe313958291434ef4584489f8e2e2f0a2d1c5a3148d21aeaf881988ff32a7c2168a6c8fef459c1e447ef948e1e9e5688a631cae28223d2cadd14a629bc72b8a14895f12bc56245a3957e168c6cc479d84a61e0c3a845d1a3e217423c9cf7b160d1d8e0168e6c8ce71b7c3d586728e97093c1e346cb95423cf451a46738e7a268441b45d19f2e2aba2d1ca4705d6298a2aacacb156e294c51a8a151c4a2c1a257c7ab1585102e7d78afa880b2a345478a93154228ec52b89fd0d06348a200cad1160e50142ff42e98546043c5538707105a0b8e273932e854719346ce85771dbd08c65c581e78b961b4a0c2cd7f28dd022606680890d3e061486d8461205a210c0f3863127ea2e2a0f3c69f21b6210c5c581d78b421b4a07ad3350935037638f8672811317940668809011203742058f4914920e2497a82a281bb033404480f501ba529c38e8ea30d3a4b2206ec0cd01ea022431680dd08961124020869d0b9606f6a59881a81bb06f406681e70d4203d4044862d1216387c34e804103ae1e7440b881b01ba0e5400e95bb258e14dc2e793352bca087e15383c083cf03d406680890c5a57bc99a85ed1fde206c1ca80b91bde1b4c2e5889f0081075e07a80cd011218b448593ad03ae1a74020825903ce206c1ca801d1d3217ac2e7857f206d079e635922d2041075e066808901ea18b4af78e98837b0334044862d1f3d03d606680890c5a30ec07a81bd03ae079c20f8231043e2c44145cafd29c256ac356421f811203d40eb81e7043e08c6066894505c608c417491cf0f4e00ac6c3828a85d31564a9c912d08de0ac43ab42e3aa6208c43c492f104b21d2ca9c846e84635184a68943908de17b496d953883cf075c0de80f503ce0b8c1e583ff239e2994587823128d2276c5ec963b162108c658785ed04621d64588948b104a276c2f58bd9001e4b8c41b42318bda564c5b841e781ea02240f3821f8e2e17b49968b7303b2533a0f3d5310ba1075e07a80cd2c4202220dec0f5019a02243168be281eb022406680f5083e101411881bd043e075c41581e7080207a4a2f8b72843f033404480f5043e08c40de8405128a299458782e9095e292454b8b4507c627844768d6328262bf2257c75928c10ba6237803d0fa23d72118c21f01ea107c04480cd0d7e18f43b182310f261d341744405843e03d420f80cd01124cb42d18b0f1622101420f84af28c21d647fe810f2bd60f2c41289e113ca23b44338b7325ea517c5248a97068606e436544afaa62107c2378205007a1a8408a85eb0fa21e943ac8555095e49ac3a583cb25ea06dc4128343037227844f288ed10ce292454b86cb9ac6449c53482cb1431168e0668089043e03d431685a30fde1b2c23747ef8d4205749e9479395962b745508a6f14a628541f18b768b471b2ca98863d019a1afc07a841f043e4cb404481bd04621c5c237803d0d4204542f587d10f4a1d64a9c926b095e1d2c0e983cb25ea06dc1a181eb104a278447c8a49152e46cc652423195b62c9454f8a6d14a2284c3c98e5707c20f7c47b8be71d25087e07a841f019a02243168de704621d8c2d181d708b61164020841f0bd6157410f85ed16e60cc4a65825b2b2206da2d1c0cd011208c43168de701ea116422d8717003a010434e85cb0a7a1b542d195290c9908c66e280cc83af2c445b594e103ae2c3a10fc55d16e62e6c76287a90eb22c3c58881d7906e27ac4f78c0f1afa209454b83e32096293207ac21f03ae033404480f50ec62994588823128461fbca4584058d5a27ac60784048fdf2a7c5288c9f05d63b62118cb1101ea08c412c821f05d20f2c1e042e995a629945608a0b29162ddc52440f58462087c0eb8089019a0ba453281bd161e2c44a4587ef04b20f042f685eb001e03d474e8eb085d3087c0eb80cd011258d44a28e110cee2c448a38ac08463087c0eb8089019a08c43b18ac114ca1fdc3918205161e2c44505948b15a60ba43568b6b29c227bca4b8a971afa)) (q (ReplayFast.packedGroup 6 0x272c4e48b571fce2bc48b8858313aa219c62087a90f5e292453282eb224a2cfc425841f22763d8a7bec2eb1675026640789d510ce272c87389910746492c6839127227200cc34280991ef945c63ea91678f9e01048b1c461109541161e682ed084609148228f1ea2a306e49c14ee381563b8a8a7c2ed079a3dfc6a689112bd23ffc02382c30dca1b9c5a0514b8ec20b1c3ef514790fa213404d85929d9f0bcc2108e351f863b3a893c80f13aa219c92591391396264468389c9190a27446be90e7224e21cc89ec7af1f862cfa893c75b1b3a458c3ef511f950210845335115a9c6298a843d0871531436e99783c6a1af133c4ac42e98bbe022417450b594f629842108a92a10f2a2c82b8a949f3b0f2c7ff42e99f3a0ba48455037974207740184ef18d0a43ca174c09f0b1a0ba4778879b152d3bc681b809f0b1a0ba477885fb0bbe2fb440589cb013e2a5c53f8cbd2a7540de04f859588be211a2c6c7c510850ba62c6859505d22c2a2cac03b007e1f243c2954c85d3177c2fd8fe705d22fb42c68af1013e014453f8b090bf60a4401d803f1016272c4e889c913aa31046be88671d963c5c532950308c64a8c2ca4f1793922d5c4e88d7d13960d4421082f318a20cac4de809b013a1b943738851118e2cfc0fa85b7206d3b2e23995a714920bb41e68f7f2bd233b47ff86e50dce06e403288510e122cfc3ac85b70f5a1f722cac5ed0c8d1636585863d0522177c2fd8fe705d2027c0288bed0b1a1f24a818af11d9609be40589c9190a27544338b5713a235f453f8a650cc20d4421082f30a2e31441958a0b03d6027404d826f0bfe3b3c2db84fd0b2a3cbc3f18aad14560af400d838b04753b3e7678b3e9d97202c4e589d510ce27246428b57188239762398b2b1b5a2bc453f8a65149210846289125079a2ec413790b50bfd163658585df0bf63f9c1748bed08e6027c31e858c8c8f0ce472e83408b1b508c40589c9139626744c8829116122bc453f8afd1a0257a43ad91ed14920bcc17d8a652a063b2c3d4931085d32c342c6809f210e1ea47f38f17101627446be8647052200fc5848af116161a14340866521422ab41748a2b1a763cbc3b08eaea14341647ec46479fce202c4e48c850b1a117c04f90870566476401f803b25461ea478b86010bfe0234850880b13922d5c5788b0b1492299482591250c8d428601d803f2341191e40589d31306199458489cb13a235f46208291007e191c1748a2b1e6e3abc797508788be212a2c6cfe708be3c5c2ef82910c7a202c4e5899121420acc8ec858d16122bf46839086a143117c84ac09f1095421e5848af115fa292434286810f9a19945b2458d8bf61632174c71b05d13b3e87387f484df1a043428351101e272c4ea890710ce439c43b8b3f10fa22c4082826f05e63b3c1d6c3cf08fe099c1d647f5a35221cc1e7847e84df203c4ea886713a235f45418a7d0cc23ed4439826f0ee234a2358c3cf10e51abe16587f4813f1acc35880411fce027c3578ee127dd1abe2ef93fd013e489c7f390d7152e027c85090870bbe19dc78b86af17da4254569846315e2202c4e48c850c02023419089d510ce27446be82911616569c52483cd05da4d147bf8fff14163fd42098d93145616dc2ca8f2ea1af027c78b8a7ea1432a5c8508b0b0d5e2b4c2ef86af013e3c5c5f68a7f15e2202c33b89c9190a18044e589d510ce2d5c620829114ca0d4421082f31d7a026c04e90b5218b370452450b5879a44ec78f81ab227a3d1a850c5df0cee1abc04f8f1717da425640589c9190a17fc569508788c61abc9f885ed0bd657b2834d20714e9027e2ef8089161a1abc04f8ad28837126424f9335174e0a3409d841a813f3f9c04f93ee9e834d2c541409f8cee202c4e48c850c02272c04f808d1e82387c3cd94232c153d0622a86b30d62468204fc5df27fa1abc2ef8f4117da027c3e28c7723922cac407809f1e8231dc82ec9cb149229fc1768be523d93d062ef8ac115e2198c04f8f13a38a2c3a76ccac7151a29d455f8a3f1e26288204fc5df01122c34357809f15a518e60ef8a6506a2203c4e48c8521b20e2c00d90d6813f2c24585809f0cee3f9c31c8ecb901627246428601011a275443389d313062744469829108c60cec1a08f4106860dd40f58af1152e282c515866502f6025416582110cc2372c8fe827516c918e63578fe70cee202c4e48c8513a6260c4e88d7d0c72027c1488ecb14ca144c40589c9190a27446be82ff15e22a5c86c86651db216dc3d68f2f0fc628ac15e81df0e360e2c9534ed99016272464286010136027469e85ff167e2204448893500de14048d389589d9717fc3008a9715e2299404e86478cca2ab433084fd197e1d845b246398d5e2b4c5848b0b15fa177c357880b1392321433b809f0c0202342ff84f713963b2c4c894231a0212fc323960b08c60cec7a083750e4e18e400e853a997f16f427e8d0f1d8a1b2204fcb0d16161abc56986470bbe2b0457886771016272c4e48907190a17fc5248665161219dc64286010c7a2a5cad38a7f079a32fc17695e9268a3ffc25686e700ca214442a8899115e027c0a584211db1412e175834114c90b5e15e82d68b1b0a445858a4916122b0457e8ad30133492c0df880b139626443ad8d070f9a34041d189c9190a26742ff860115e219945ad8ceb0132) (ReplayFast.packedGroup 6 0xebc1d881a90096050a075cb0d01d6001c34f82a3108616842d3803d000e1a7ca2096010db10a8e2a582a307e11ace4fd8bab14710fc60039347152d0a8e075854b05460eee1f880408547001c34f884708e6401c5328b351396001c34f805114fe0bcc15191ec81d72c242a583bb01d620f402095b916151a163b4876b10e903ae003869f01d640b454b40eb800e1a7c41e8041013203ac406864786a22992075c473107a001c34f89cb181e548471383cb1086001c34f85a70b424db436c86d301d6039418c8a488c7328741b589fc8c6b0b0443e45eda40637243ee43bb961e17b42a580070d3e0eec8cf908900810eee00384a7077647143e743bb800e1a7c42384a70b4e51041dd882a8bdb001c34f884702c651745c691f88b2b0b2c0f89051090915a6003869f094e0ae4423454b800e1a7c2b4854b161915a623188468a9f52dc71d454b800e1a7c2a7854b00a215a453f8b0b14ca1f142e48849152e0aac1a883d322861ff22b4c0070d3e153c410854b0faa3a6422a88468a9f152c58780070d3e16348cf454b800e1a7c2ca4441830e2de21f8c6b31b6d001e2ef8089000d0ba65478a9905d22dea1d6cd8526a50ba636f8fc684df241c6a640078bca001a0f9ca97155a41e4515415194fe524ca2340078bbe0fc40038bec821704140d183b4813f42bc5a740078bbe4ff4003810b013e1e142b4409f813e0ba400383f1021609bc3e38ee1109651ec2ef805103e63b8453f8a9710162754433809f05d209bc3e3884b083e3b842c18c9515e22c2cad38a490cc20542137c55d0f8e00f43ab85ed233a53a4a2041f3951a29d440589d510ce272c620841f147e3b640f9826f06ba0bb41e6891103720dfc1868481057a08d411e805d02de0cdc00d863521ed09be55e8a8d147e417c500410b95a6001c794810a83e729d45468bb7147d042e0f982e9275e042a0a8cf7f0cca46a4488410b800e07cc40589cb1fce31041f88151013e0ba457880410bd632545858cbd021615643a3926b2bae29fc54b8975149249649a2837f1415042e326810b24fe2d343aa4151813e0ba40a841f3800e027c1f8805103e61e6c22086ff1b5a2cac0dc880f139631045e283cb290507ce0038ee1000e027c64a854b07e23f9c02887a90e5e18f45328a971016272c5788a7f05e627246428ef113aa219c5ab89d11afa31041a8842118a2439c5858afd0cc209bc01b81f30a9e0eb2137cb0b04de39722a7d1990a9e1dc4796454b87e2001c174809f212a3f9c0288db907e2001c04f8ee1192a0ba4233880b1396275443389c9190a2d5c4e88d7d28ba15041748467028218f41d6819f16e50eb65788a9714fe2c2c532949315fa0d4487389070cc23b3c1d686e1099212c464984ff23510eb6179832b0136215c13c88b1020a0eb21f8c00705d20fc43e38b8b22ed0fc604f82e922c6464c020427990ea33ac42a91470136227208bc1050769026622e8846800f177c9fe85df013e02643cd8cbd205a2fb4003879728463d04655400795a6177c174809f01321e6c3ea8fbf205a2fb440580410b06272464289cb0c7a2b04578800714fd02665868099022e09e2162cb89275d09e604f82611615045e56981170132027c3ea82e915e22a5c13c85830bbe2b0453f80510c7a202c4e589d1139227546be8c8510ce0b145248e61000f26744c88b0915fa47b4680905705f60be42648851000e215449989490a02152c2ff87af0d0a2202162c90718822c2417f835d05da453c8f684231d9509e63e78151a962010208bcad30bbe0ba404c845d0faa027c9bb93cd022e1f54174809f26ee1f3c2c187a90bbe2b045788b09152e569c0a88278822f0ffc8ec8c21021e045c32394c1036a09f613e825e84f3203c33289d11afa21848cc875f23521f8c36087da82a3203c4ea88671392321422e868502ea1804046815116e60d0424083cb1c110266586809904f229945858a9718ee0d4482e880e84f302648e28b0a81332c2404f809900a22b4c578880b1396275443389c9190a2d5c4e88d7d120e29fc54b8a651e2e524c17983511de23af401b87af0586432c0f890e7229e47b43f186c51456428452486391559026604c8ad2826b0b243b087de8133449c04c8a9707fe2cbc2ef881313a227246428ac115e227544338d7d05fe0e8c3ea882105d2027c53291671de2160c09a827921ce46643af876121fe46a423f427987fe107c77a8c21023e05e4098811723fa077c9ff4135902627246428ef113aa219c5ab89d111a60ffc17f83a31042027c3d487af167e2204448890f10de2324425841f21ce04d459693c1186e0fc413c82c51f1e005a596ca2b03ea077c17a831716f60e2c50541359026272c4ea886721ce27246428ef116ae27446be8329065e0bdc8dd809700de256433091a70fb246a436087e48133449c54b85df0faa2b04a1183ff22e2160c04c8351165a56649248a628133202c4e48c850c7a2bc41ff882114ca2bf4778924b013206e420f8429227e308459f8135022e4ffc7b181c3145545c63ea82e9013e459a893ca971656027c40789d113923f9c5788c851afa0ba48b88583224e468440789d510ce27446be85831392321453290e71de246643af91a91925468653286651deb3bc42148b3f23321d7c77a51998fbe1f742b591a8a24f027c1748b2b101e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x344300816f0cee1b5a77ad1690d1a3c9a778c37d08a60cfa646c68319193b6617589789d9f01fc0c780ee9d9711341e14ea590560a344134ea38b9e39e273dc02b04a64c0267accf52196470c243486b871e359479d815d10d5399e9828eb49cbb007429f4e0b870239ca701c6830cf229bc0038a5e8d6309141d743d187a21ac26ead61701a536e65498a61140e145c53d4db79d4a2c926c3cacf15b6194c5664c8d9c0632326a8c65315da2edc3014d0b9526298457d8af9085a180a65dca8d14b628045658a75269e2aea657c00718ee2cba628c6df14cd0cbe75e94b9065d273e4e78acc97db19642f98be3956a133c5824bb794be10b45484bb3953e19645464b7983fa49325b0d32f07852d665308a3713f2295c8308a5493cf547401846bb9e4a417a35cc71f1e9918ce3b7922a8b3f02bca28419b82b6066a29dc1e1006113663c78d78897707143b68f10862b2afc570864f15dd0b6e4e182ef0ef608a637389bc843334ec4f38dd481ab05a406c40a990ba24dc30085ff1b26000c28040a580622a9c6ef40758152035403a8391014a323a056c5570e9d029607284092ad610241c88229094101d606a80a5015218a400d80ad05b600c410c8075062a003c29d84d9097614e210cc391191d02b606a8391191e029466881db006207441c8801b0476035420480a900ea03948878c93015a086229dc4090afa20b210cc4d90082141c3194207800e2cba056c219015a081a19bc71b1d450296052839100fa063470540d5815218a431793fc815b11446c340a9814a0e4400d80f3197602a4735808100ea061c05683370b3e1ae435d80d5165e03340638fcd0a76176c2bd82dd00610356052801b072203cc03a8e6b030e167c35c80d48d774264306459f80360e4405280f3010201740548cbb0b3e033406386bb05b600c42e28be30a7d1aee052801b19760e440798081019a031c11d8cd103622dca2cfc0ad014a006c1c880f3010232ec5974337814a006c1c880f30102017419b8eb70b52167c3918be30a6d12e68088ac8866f006c1c880a51cd6061c35c8cbb066e12e235cc1d12752010225cc01b072202942c480f2866f179c06cc6b9000e1aea056c0ad014a006c1c880f300ea0204054831501ab12ec00740ad80360e4405280f300ea02040548315001e102465d80ad16c200c2056c4d90a7614dc39085c5288620b2054c39100fa029e0c68e54814b029405680a901b20e4400d80a70bce003c0e893a90082142c29b85c52969029e05280ad015e02a41c8801b014e03540c6833700822fb426c800f03a24ea219bc03f263a003426c8207017b39ec01840a7814a177405e84bf0e4603641c894551ca9029605e872301b20e4400d80a50156029c19b8b5900ba01f406a8bb316f22edc25c8be3897e514a5dbc5cb0b9e01042278db68973006c06c80bd0e46023425c85369767102418a94c128e2076c1148031092e13647fd85071ccd2de619b80bd0e46031c0468db896b3029419b80bd0e46031c06c808d072239546a881931b710cde1c88336814b0e44052833781024c7a052c0bd0e46031c06c808d0722006c05291e5032603546478db8818f001c06340a5817a1c8c06c808d0722006c05281871caa01f419b84b989ee105e586910115a50cde0b38db70e46023419b947109b214dc2e7857d0aea2d645d98db8866f059c6db81690e461c6c390808d062a37e420b853725760cda20bc315011a105c19bcb591b710c560e8840927fd02f606c8391003602f401e80ad0156061c8e69257062a0034955431581b20e4405e81871caa01f492b80ad0156006c01e8fcd28e20cdc6e1853b03b60c5425c80310b9e15f45ac882d165d02f606c808d0722006c05e8e5518a2064c5f18b790082142c75b85070b562edc00480a7040e08ec24788491a152de606c8c510722006c16a8cd1047607440fe8b790152426205ec0d90722006c040807500fa03546579471066e14ec2838509008202f416a961c995f00340e8824d195e01045db850b25510cdea3884d9174e00c416d83369b6f2e9c9a480308c67171429c40d98722036418c8db7000e1874314862f0c6602342048db9a8022724642901115b62be48ad8aea9b6f18743178633011a342e5698af1161a202c4e48c851f662c4219bcc930476125c19b8206992700fc01d82d50476313424b4c518722006c72a853d0a7606342bd8bed974e4f0c0184b79840e00fc01d8b78976f003c05e8b8d83a207ec11c4b798a222d3e00580bc965f40445874b2d857e108c84f494986c60bc49454301932247c460786df1a0a0c044de4933960e2b2c174884e9223209c2be86dc912316842d686da90af076441ec5e10bc6003a3edc3891d591b165ba80210d03020c1c7862b263603da27fc1f5118e232c42880390d0213fc2ff469f91f240e22b4c82b0a97209c09e8aa6828f051c0a2832a894f2c34a0783bb800e2c42174cacb2c462c1a003c5df0112001a151ca57152a27f417982e881d70d3c5084007961a03ac003869f255e03ac15180070d3e325458542a381d618f4003912b094e0eec1518cc5268d0eee95883ba894f001c34f8569108e010400384a725f651721f8c7c92a050a8e3978b0f14ca2a5c15182f314fd0a8e1a8880d13aa219c4e48b571396241c53f83d308423c546288d0b21ca) (q (ReplayFast.packedGroup 6 0x209c61e882b081a47148ee82a30efe20641a1926918ee08241e5875917ca1ae4a11801891533eec2d186df1532283444d8ac2803336b440388f30032168a37dcdad14ae3e0c52a40199b5a022440388a911e6580c65d8da7147a27fc00c8a8a8d9b1bec6c88f688d73209c8e291dd05461dfc9348c771b5a2f942ef86b91d7e508c95342a390320d0c9348c77238a47744138c3d105604ec20683cb0efe1d645f2800717f24134366858d256a1ea4a118a6514fe0a8c20f90b70842211c54786771a050a8e6d688b5100e0a8c3f58909133e23fc68a83b1075e4e4c4e781a90e7a090466c46cd8d9a1fa442146cd9cca1b346dd52c9a76a4afe73288468d6729543598a749f773eec52352b5908a05ac421458d808203642c652af88ae1272955c2eb14c94aa636f9392a45348a457152a791ce24a486c522da45a2b4a945c68d1e71362616587d51b1149fe7b28a48928f28f482b8a3e8b1f163c12488df128e00e43498566a4fb00b4970527b8e26537a936c453067249b473288490f864a8c0c5849f0fe21b62936cc5b0c161722935cee7246d495e16c8455093d087e10f82e4a49b04f404580090401492616c93d0a46f32f48779328a46b064c31786dc9fcf3f9c5005201945e286c9008a2ca457108c21283cf270d34862138d211e4a427a905c4112415485e499872899331ad49588da08a9f185c64c854e9deb025c77a4c6d801a4c6203cc07918d9464638384e10061407e4f693f2a00f01f41ba83189e4701e40074e658d524cea6a8c0870631352e4238845279a351e2d680d89a1737141bb91cb104e588494187010e51326671d86170d4a119440d884306662e765ce860c965705ec31f86c8929714ec18b481f9a96446a3f3c77d1e451f0624d84a105560b92365caa107c61d643be8ffd163e2d144f288670d96107c6fb8137262501ce06880d3008a01ca3a3d17d061e464418982f107c240920fac6e303e9131e01e900689132144263887288b71dfc58787bd16221ef43bf8e430e8e1f043df80410f02122422d87490fcd1fae1798d468fcf05740b187eb0f52107c3f3844b09420d0c444881f0712252a40fca7f0eb24fe23f3c3c708d1116e587845b103e2c4222dc45b08a21ea43ac841f14e22a243f38837147249b44f5481f88a21ea43ac841f0fce20dc64c901e8fcf05740b58163027e51743f48083202112260ae816b0fd61f9c3d48759083e0f2ca2e87e90912114422d8415239652f44128b25189e2c82244c3cb1656354468593350912207c59786271cca5132685cd0b165d35461fe840708d12cae1e5841f16562e9c6a88825164a2bac5908af914da294433e94fc96570f2c20f846907fa2cac4128d5193c2276c4308bd9106e51da595cb2515d62c8457c867d165630fa685c5dd1d7e342c6a88b0ea41f1d442d38754a26b179c2f285798ea21d5c2bc85609f670f8c9074d3986f2315a5e0c4592269176e28885da92671c7c38c838d126637045e08afc938327047a04bc1a846188c3189513178234e44138c6710561d642358fe11f6606742be86d90cee2b0426786f5131e321469e8a649a732b04532942318c61024a118b11152e29fc69c8a0a9783485c52c49338c4618c438c838d245624cc8fd821d178124ce38c86232456022438f838d18320cf420f821d063601746e0942312665384916883f13da256c57e8ac11f462ab2499cb1f160e2c643ad89329783022438f896b176a107c0468dc117822c44916c68d15c52f06588860129c22f02915c71f243a434e35486ab21a6010290ec8270c6232f442188472bf61f1c2d0846b033a1b6290bc9ff2a2629cc17989bd11ee145c6338a8a88df0f1c1e0816308dd482e235882898db0ddc12681df2416462c6368607016d482e1bb918b0076059cb144197abe2065a902c25b078d47e62f185e1001e13a47a44c1b8e121c1c0f08c1aa3e71b4c6e088270afa1e828e6ca15140a3bd450151c7a40a2c7a3f0c9b50fc1470e22583c0a37728541ab8a6ea3631eac58d51af916e06028d3c3851d5a2e9c4f351a195b62b7453b8ad71ff22b328cfc41f0f49464e2ba874ea2ef1e042e987faa2e34cd4225849c9cd7064c3178e6a9ccb1c7c31591dd1cc9459e563865915d1458e36c86d70baa18ea8a7c68d15d5451e53f8a9714ca145c505512b95ce2bd43298b1c84f709ec172512794ee0bcc52e510786ea3cea781c2f30fba1f7c2da8e17086a441c59f4de58c5e006c6f24bbfa2ba2efc8b4412d837e00048c8830b025a3c0a87fcaa1000e2a4287bc851094a17ca879c835054a20e2612c3911849432e38d8c5ea17743bc662902b80821aa4957454fa65a38ec352854f0f3640ac36b509994de468c52e5095945a0e045334bab91362eac52b5079a2ba2b4a6ccc2ff079a0c2c6cc944f2aa9417654890bb144941468f48a409b33366455f504da8f621142d68846a00f00fc2374fe7899e27fa7e3c5df01113efe38285f89a4b282c5858af11a4a2ab27d9ca09140227e482689fa9f1f29cc55289ff1e72296235bc6b700813d36352854e9e83103c4144f2d95561d6c5574e0d9c1a2afa347c68f21e53c9e3468ee90bfe12ac2a64f1786ba40e26f2c5d50e4214f2442c2e10e423792137c0ff02e61094347809504de2212478c2ed0202024402f85fd10f623c278ac8a71252) (ReplayFast.packedGroup 6 0x18bc7a4870b294a2c3c0dc89dd149e2a7453582eb0309089658794350c0608945ce8b2913b9277e7fe810f0f0e277a65cc1931971329e30a8ca69e9b0ce415492369db7414cae142ab85564df275dcdf7166d394636b86dd0d521762712c0812951387607f8b648d3f1a7c8d94d95869a0bac6ca47b9a50e117442388450d561aa49514035806600d43dc4d95838a36524f1c2eb038a26ec4f14d1d85d6071468e4e038b4a2e6a6ccc44d0935365681c83e31ca135fe04090349ad7189c40d4cb782f21b225f6d48b22b2180a2ddc5bb13f228dc1ad8a5697c328ec2168a52973b29847018a5c830b2d141f181851ad5270620788151381273e33b9242932f006458548dd930634923f5cf6515f91bee708916480af117404c88450b5a4f343e7930f0566353c1e4840300ae046a30fc2b50409167638888168aab02d459b83830b3a32b4010454f816a187c839855515e235fc00c8b0b016a00842ce8a651456153c37d8a968a9f303400c854f0e511bee52480b50c3e206c1a180210b3a177400c86fb265a545a37dc2cb05d61bec1748b07038a3e449b78be118021b7c4a28b188df70bac21684f91f220b2c9b7847f038a4b1448d894517b2435457f459f8d4a210a2cec61f0bba17a41c1859e89770d645a383e3097627822aace1d016b02d44e7450d8bca2b8a05ac6fb0bba17942f485e7166e185c46e8c0d1fde206c1a18393016a006438885552c3232dc286859d0d4e01044cb8dad0fd606e40f4802f0ac23aeca11880711e643f453f47eb9b5a010459b8e9d173a508c45a880714fe242447989d7086e1fac0f58a49036e08fc725459d8c2e17a430695a5248902d630b88dd0b3a206c1c98fef0df602d22cec18b0d4e1b5a05ac5e90bce02d45f6859d0c192fb62f285e9166e1a8c020899729212eae32c8ae6932f095422483c9262a0f0246ecc0d17da1a8c35380410c16185c59b88dd0e321c7c0fc8d311756206c11581b72a664d0c3e548dd97da1a8c35380410c16185c2ee85e90bce265c3888c272aba535c15c88dc932f185c39489971aff17742f28d0d95c631445874bed8666185c2f485e70b3a1834ad280b497571bec5888a65141629242ee8ac10bca2eac54b842d17da2cdc356883704b61ea489a84c71bb52eae5608a0b17f22eac5874bed80d627b45d2895b22b22fb45754cd583ae3352670ccd519b3057436b4cbb923a41d25e1ccbb13fa2f0c4fb4cbb99760d7c1ad8a1c997728ec1b28a168667177430b881b0702205c2f3859d0c1a02cc1998cbb19aa1c440208b3719b200ac0f48e9d2a9e23765ce88dc99b3065436b4cd58dae49f40ca4cbb8c2e1bec2ee85e50da61b5c2e69529271220ac1e1948917f252bc32c8a05175719645218aed1a1a29e22cec50d0b3a1b4a37dc5e70df62eac4e786170d4a3d344218cbb1b5e16ac1994cbb8d4a4c24961947b20cd32be82f8f1f13e90cce30683331035322e5718c518cb22b0246ed423158223745564c27902e446440d4bab9756211a5fcca8d274a2a425d5c6a5139d2e7659b9343226929565778af30eb62bd237dc5dd14721bea4a3ca4d128e291a51cc5e921de38ec30b86a5268249145ce4997904e2a9c3cc8997139f177437d4997803220ac09d939b0dad1bee2f28eee8d7707ec59b45bb9afe43ec51d451b8a8e265a1d2c019074913ce2ef8ae314162a5c137801909e60e961d28cce89e7282c54b835b079a2c2c2898af10b7a34944bf8981130e23b449d8d7d10ce3644679905f083e21143d482c58fba16ec3798fd909fa146a00cc79700320b14206c5dd158100668e28a7f058a2b047e3801915c5084e33b8c94803313cc63b840d1e160c8400c871f17ca2b4c57e8a2b14162a5ca618a49002607141af88ef11e60f3417688d3100e23c410992890dc63ed415f92408d730bb4473440d98ee1bea162c797058a31dc35c42c5881a3b9c35d82c5108d1aee2068ee70d762fe42f780190e3a1c7c5f28e650c6e312c67046bba38a13cc00c871f17ca1aec6ca88dd94922bf454b8a2b14fe0d64ad446bb881a17bcb088cae89e7006438e8aac881b006438e8aad18ee17bc00c871d0e3e2f9435c86bb11ba28e45238a29152a28241ac91c5081a0bb427989ce94731ae435d88dd00321c7c5248a2b1c4a282a35dcfc715c62c448e280190d721c7438f8be515a61a346708dc52bb2292454b86bb1455273e176835b1b3125763468ad29153541456546fb8f2e1ae2366c1f114551aee6138a7e8d7347146d680190e3e2f944ba84f391d213cc4dd45a3980229dc5678a0314822a3c52e86bb1915103651c8a7514fa286c4ae8a72880b42249648ee7275d0a8e50d82ed142d006600c8819104e0d0c3bf875917ca2bf4a118a2b18ee292441583cb238a071453f8cd51b2100664138c3d105610348e291dd054630043bf881710320d0c9348c771b5a0f2c08f8be50032185c8c68623080a23a45ab89bb0d7231443d34405980236b43ac85a30d6622a445a88071166242447f8b7d075e40f436681a304d2101451b8bab13f1101645a89090762201c47f87590656012c8128b7e8033209c61e882b081a47148ee82a318021dfc40c834324d2205c63b8dad07962f9400c861b0c4e2c4420286fb0d72246c47496030d6622a480d8edb0d06280a35ccdad16ae26ec95487a68033))) (q (q (ReplayFast.packedGroup 6 0x12223a0cffd18351ac63a087430f5e1eb486e443585e621544288881086a1ac2651c8ed113530e630f8bf5040916561a6859490d33de4434469f868a1a7a2d1c8310b45015e0038056976317ec86c4bab8032352a5cfc2ff1bc52ce640483d4965305947954a8585d62ec2306cfc7018d046e1ad8fb2821b001c571400f821a003a088c111001d016e02d800e80ab0154007405380a6003a02cc059001d010e021800e8017002c08d40098012046a05bc009016d17a65158a0b155a2c2c6418a968bcf28045028659142502ce51286591441022e2ee85e9166e179c059833d06763ec40fd910f08a636bc618808b235604740108b291c4221aa08ec50b0c3a1832045cb3701660cf419d8daf150a11942f4800708ba047422981fb0bba2ce40458b9f03321fe407680f10c3a00825cfc5e90bce443c59b85dd2112329c61c4a8581660cec23285e9000e117408e833d166e3ec46188daf08a6179c88785dd150a0c5c59c8b290a16183430e87f896532e7c6de933e950b02cc19e8b371f6230c419d8daf08ba114c20f85e90bce443c0fd85dd079604f418d8b8916522ce45638a4f150a2eac61cd33f173d2eae54e8ca70a162bdc306902f0c3a284259ccd5b0aa92ca65858ec7145630e454b497b8c8a483a059cb370bd2001c059897b08ba4a1c0da93171c1125ee3038b370bba02bc947897b016617a4003811d015e182c2ee8cbd0ff1290e0eb884292f725ec2aa4905941e27f44fa8f1f13f51fe65248b0d1582282c54b935f297e29fa365c1d3046608d438d801e87e300fc01d80d907e11ace95892368bd701fc65145e380362ce20d7c5eb0f0a089468640798eb21df43c28ffd023e17ac03c821f044a1cbc2f18b2f0e321e1c40b90bb1f7e1b1431686312bce16ec20f947b1b5a2fe42ec94ab2aa620944f089db13ca23b447c88b5120a219c359903d075e11fc5d581af05860b2412588df0cd621e22f1c7850bd60894597821f0e323032112c21f0e32178c2f0800f03a6366c385421f8d963da410f85dd1fa1087e3c28b0f0efa1e1c7fe85eb16521b2c7b48d89044a087c3fc80790eb21774a438e010d1a290c27c8a789c03554c7008f6e844b188c2f085dd0bc6003c73382250daa17642cd85a11735089612d8225026e04241e086bd172a380a112d313044a1694a6b4e67827604cc9024d89843e1df43c28b291ed21fe42f580790eb2227c2ee944d161e44ac75f85e10bc6003c9b189eb1b1227ba10fc77d0f0e3ff459486cb1ed201e43c48c59289a0df42238cff266a04cc10f84968ff32ca458846cb8d961fe47c185eb0f0a3e7c3fcc6cb0f0a17ac7fe87870efa399c58787f91915431e32c8a789f3f3e7c3168b2e9f071c5c31384e92a6e17747c147f98c46064486346cb8f0a17ac59480790eb2343487e8c0117c21fe488c8a3515420d64365883ca2331e1459487590bd601e4686948b21fb2c3c54b8b1114920f8c30190fb8bba48b2833c65915951fe63fc8b2497c32f8451b503594ca28ac54b898914fd40ae22e8eb09fa34a6c38b862709d23e0e00e8fe29e932bc48ad8ae28173016405c4d89981e35f454b8b451b12285a594cb291ccf17ac3c28b0f19132b8c636c65315e12ca603c8ffd0f0e1df485d8fbf0e023da46678623113e0e6440ac18f1ca11c069588465205504e61658e6680f301e409c86c50f0a1e1c8e787011e923f042f588450c3e52ec81a47018f921f1c3a4804108c20f02362cfbf08c2117c81541399e923f0403c8ffd0f0e1df436287170e02322440a83891652394409d813906392ca63c385eb209a12f43c290fb206a2114421875702d64d0a362c6c51e9217ac7fe87850eb220641c48f8320ce40d40ec8c6d266e17741e58b0f16523f4287dc5eb0f0a1f243a48205206a42de0ec81b6a0cf17ac3c288170c4634327dfc847108a1f247324f83a2fe17ac3c2889f165d1b162f58ffd0f0a584489b86c5165d1f6e0f98af080f33ff43c387db239e52047c183771a26322403c83189f071f6c3c385eb1ffa1e147c18fbf1a19417e346901b94ba10b45474fbf8106188c7df94989f071f6c3c391cf1f06406c2f58785206b20f4597501b84b607646fb945f08dd3e0e3ed8fc10f0e473c7fe877d071239d4af882aa8fb73ff47b487db1ed217ac7fe87850efa3e0c7a4c3771e913e0e5888f831f82227c3628d21961629fc5718a2b14162a5c57882cb1a413e0e6008b1101061d6431185f90bba2c3c3829337079648b43014f698f0a17ac6864f4999122062155c4a10556126a654d2cd152d2ca647c89dfa28e2b4a322c785161d17ae2ef8fc7018e1e143be81850f121e1c3ac86450bd62c7458d8a8313be32a452649df8686277c7c28a2e93bf0d9c1b58a9b217a283a2f5c5e51f8e001c3c281851ffa047c53f8ac1161e2c445699401139627246078bd9185617aa322c5e515822b4c3be87851ffa047c00381851f8e2c2c5868b11101e272c4e48bd9181e30ac53f8b0f0bd738b433590af16ca3c646e74531849a3c8c18c452983a6549a0c2c1851ffa043c3228b73044b4c4c5ca8b9a830b277c7fe810f000e1e1c3c287590bbe02245b99313240a107c1e593350c9a17942ae94d7044a3ff40878b7326264814326855d29ae1e143be85df01121e1c99a813b079617ac4ef87592b821b5c2ec85290a62) (ReplayFast.packedGroup 6 0x4eec1cc45b180c2290c47a41e7908e03bc030918d0d8a079c47a423180c2211c118806110360d0c910918d01de211c15c85250f522bf437d8d5b08ce057436d85b1161e06f4b088b0b2aa627a237dca7f11ea23f4625947a8a4b018435286fb03ce1bec3528c0d108e28e45c58daf0a491bee03080ef181a1bec40d86bf0e520e342a746fb8d4a1f143e187ed00821b6c0ae8e3a81df167c37d806101de312c53246fb8df603bc030881b071a205cb088c43109e084e53f82f30e522b4c54b8a0b0a2e23dc79c821323d91bee03080ef18962994427806101de310c625881710360e348c696110df62bf41a181bd14fe0bcc5699147161e23dc6e091ec8e3b06dc41e46fb909e14920deca7f29262a5c56981bd161614ce3b69206837b0f4c4f089e511f2219c585847f0596286468b89f481df03bc2cf8ad281df06f454b80ef0d7229940308817109e29fc299871f0df604e450586771e7114ce35c8a65109e29fc52481bd152e0f34a498afd01de018440d88170e520e6451589a10032278c4848b0f2846392c11f87510fe63f3c72141bd81de1ae45328a4900c2205c40d8afd07261ca45158019037a2c3c7df940d2846347209cc84928f63382077c7b9109e29fc910884527564ad4020845501de508c4dd8fd681df018440d92210d7204e442292b52756010422a839910861a941588817000e20ac4138b4d031e04f436e853301de2d3c66587568273488403088170e3a206c1a1884f14fe2bf45bb8fbf108639945858139145642ec58784bb152d04e65288a170eda04e25bbd22100c2205c38e881b06861ee457e942316d628ac524884f038a1bdc4cc88f31d260c2a4afd22100c2205c38e881b068629fc57e88fd94922c2c5848b0f26ba28aa3dcc84f0f7236b2427c8451086117c73247b985a64dd453f46b9a7564ad48e48040837b115422b80411cca01842e681bc8b434ee4a9042d388ba1ee404c88451c760e0c3558e650d520acc169450f90560e94030881b1c36132e99785f901c62442231d51300c2310c625904d104e0064732884323e61e343e740618c2e0184569435397de1ae2030c95f00c2118c73283530032132caf3921c8997001c311862d0b4229fc030895f06a6006468584530c622b8c54b850f14920f34265882686a7188c93e40618b42257c20f86170c62213c03088f714ca0d4c60a914686a728ac53f82f3235a0d4c505406194ca241c42785a114fe257c20f86230c5a18c41798aad1582282c4de8cc916123d0c373806114563f0460a8a49152e0f345bb4061812e001c57182f30d7e004c1a98b7b11fa229c49480d1019e45e42c9812900d6018421a8a4910a2398445c8b0f07a60602664c5a114fe0bcc427895f0c6201e485d9461228e2a5c73288f9192a247c5858cc914563ca493c8b0e999301e43188a0b0c462b046208be70b423f0438c8f291d264a64524484f95fa188c91d85a114fe257c20f86230c5a18c40038aad1582282c53284cf012e0bcc42788f712c6451c72b832b176229241a98677177a28ac065893328462dac5bf484f95822f9c8f68cf1218a34322d0c6c52512508c922895f08c2117c0208e651086168422e841f0c4618b43188cc915fa2c3ca8988270eb22924560884f13fe450452c484f899e53344275289a48a42369968b0e9993185c31686230d7e2a9455c8ad514ba2b6ca898827265a29043ac8cc905d639da4afc6170c4618b43188fbf211a257c4228a4d108e4f3433b8e650d520acc1698bb112c6303c6919513161e0f041e594c49a47211c33b8bb112c62f9c560924114922c3c505932d105633c457e83cb099e348c52c42d385a64c3a93ec0071a1949a6b1b89f706a628da922c6232481257e311895f2483001c645495fa4821f5453f908d1f7e188c3168631000e2c3c5568ae31582282c42288470cee399415b882b104e0f2c3ac924514ca25ac524806b24d2132c4928afc8997292417686311416188c560862d155a1e6c55395e7152e2f0c08f8a2b1136257c47888ef0986132a934ca4905da18c45058623158218b45568b0928461b943cd8aa72bce2a5c5e1811f1456226c4af88f111de132e26588d31fba17a2922cd031a46508c7308a48a4832c2c311923b800e00646864a4d9b7e4afa09cca4d08aa118c51d8139146d48863169582a36713e451d51ab85de072a3e9c5ab0fa5466e218958e9fef0dd47fb40f380ee03ca401c2e10baa200a35bd49f1b7a1ada8bfcdbf1cca210a3f8c18b0fe2174c8b85159a336204a8abc7fd1cb21f4a6a9cd53194108a617a8228a26f18bc7e451358d2e4882895cffb220d44665d3849b0932064416f8030a21f39944244e079c0e05840044e079c0e058400550fd83164aba86ecceb0c66071c37e50ab804e15cc2b5874310fe5772844d157030140f61a582eb02a53f462168f169f671a4c91d4f9f8de242aa7c1c167016d30a634a8c289acb05bc6b24f698702206a784cf0922b53cae315881c9e1b064c1bd849e9b771c846dd42998b2e0a6443e4c798ee2070c7cb415b85c2114c62d8e9f18f2056c9c24e9f88a60de424c485790ae3a7a710d4231675380e336866b19d635bc88888369c031dc41ef81c71e19373e2188dce9bc71ecc6cdc42f106d05f68ab817c9b130bc4032830e9ab71c0495892be8e873ed437b86f5037e)) (q (ReplayFast.packedGroup 6 0x210c8e48c3108ce29243d4884508ba29fc42191c91862114c33b8aad09e62b4a23ec2a30f52211422e8a7f1086114c20f8677002e11f424684a914922c2c5568af10b7a2a5c5058caf02f64e7449144a9908647246188017189618dc248c8570e51123638b8afc88fb0a8c3d4884508ba29fc42191c91862114c20f92b50dd641b423e83771896189c4e0928303ca48bc05b8bb488fb29245e182ed08fa2c4c5168a99038a0b2c1e6936e88fb2c2c515898b152d119e00b863718961f2a1cac62318850cce1c7862b0d0235fa151c60d29c22c3c1518b1085a7005c63642ada9c22c4400382a3802e3222138ca9714ca522c6ca40cd819a4042118c7ab23ad08b61f490a91b1d07f67fd8041269207f4afe422b88a60dec0c98f0d09360a1417290eb2391084e7d9887d22222f3a0f3c6790d0643fa0dec2ed1016272c6208c0f0bde49cc71390ad0eb21db43b98a95037a04bc32f831122a22a420dec2ed1016272464289d1127a272c4838c4119d621d446b88931182079c0eb81bd01863c020f3c2ed1016272c620830d06220d840e581a71e01075e0388001045906f617683630bfa0c2c42681a71675030e27d84a90dd2030c28e41958f621a4461f413989c61c3207dc02f0f324a72077c843108a117c61840cb9cca40ea05dc76d15f90186a4880178d7e018400b88170e2e02ecb08854f002e02ec6e280610b3a2c2cb08881b072a205c38b871900420d0c0038ad301de04e453f8dad037a2b8c5568a2b14ca524c52482cb0b420f34587819515822a140eb8969100e1b94373885103ce032c33b8e650c020a442eb40cb80c2005c2ce80cb01f6210a0f3c5b50f5a13f42a3868b0b31075e1e688f311fe219c1868d1516e211f20dec0bb00c2206c1ca8a96832b209c9b0882a827302ec030881b072a2a5c42787a9002e4cb407780610b3a02ec5859611102e1c645158b0f277a2922077cb090197005c05d8dc500c2206c1ca86c51f7e01e48269461019502ee05d8061103604e473280ef08be494c159819509220f020cac0bb027239940779253055a117c030849d2bca0fdc9ea80610176310c00b879b000e343441e80850bf104e685d8061002e206c2ce8843108e23d4246889081df018400b80bb1fde310c3cd881b0686205c38c87170b3a19dc3528e650d52115442282ad01de1b740b78ad3155a282c5158a650026025c4ec8d3c81df176436793d9093902ee00b8061102e1c5c2ce80bb0d8a3efc6ad807928f651847328ce08177005c03088170e2e167405d86a501de065409c93cd19a90656352801700c2205c38b881b06ee0cca077c06105a64c2205dc061002e206c1a188170e321c5c2ce8ad3155a2c245858a0b152e28ac16580130176445c5328e61012e2c3c0ca884f0f5203bc9f4419594ca2a5c53f9147139a3ad205dc01700c2205c38c8a2b152e167458582cb14161c5c556800715c6206c1a1837705a6292453f826f032a233c48e89b10bd207040dd81bd074a2c3c3ae80bb1a9241147aa87ad220906f61e682ed158223c4b0a865b228906561698a7f00c2005c40d837714920f3417688170e3228ac505859d1616303c620952121022c3c1d28ac081f716c442340ef9e2a26e205dc4f51615005e05d806110360e3440b8c4b2c22310c00b852501de1ca43e287c30fda399402086db02ba29341098a648197399466c8040817703bc03088170176211c15c80cb0f861fb49f580408197018440d8817002e03bc8b287290726075c67040bb80c2206c40b80170a4a03bc33b86ab1cca21043e487c5056e0acc8b28729070202ec52480611036205c00b872907260e048b294230a4a2bf40ca8ac1019629fc0de846301f506f62678d2315490656030881b102e005c394822b0e3903ee8258b7e81972b04a1183a31b5a2c2c4598b7d210e29241e68f8f20ae515a00bc017149203ec030881b068648840f380ef019639943e487c50d56149457e9611189606f4587920b032a20ac4888fe081f701840f380ef0196399415988410d5603ecb0883c1239e4e242e786dc81f7292400bc00715c603ec07780cb1cca1f243e28afd002e29fc58582ed12f22c2200bc0fb0462267c17f806110360d0c91081e701de032c73287c928461f1428987a915fa0b4c1cc80bf1616118c0e28d1d0dee295c5338999059625e48eb88d5042e0bc417785491c32005a07dc231133e09c457e82ff2442079c07780cb1cca1f24a1187c5052214943d48007143a288c5128a2d145e54848eb8b990eb628cc2a385490a861f2c1d182d30a1e286417588b311ce218c17582ff037e071c124955511be21e442c803900da03ec04d887a84632bf417f922101de032c73287c928461f1423381c5046222d416982a288cf264c37b84638eb2209c5b5427193b6278457e922101de032c73287c928461f14af4823105a629fa118c993116a12cc1758a6683cf01844858c4301de032c73287c928460adc420852515fa001c40d90f50686079c70f83a514fe39f44dd8ac111d22b4c5248f791dae22cc5be88e716fe1bdc13881c516b628944fa8101012221ea0f3c0ef019639940308c430f920acc42086ab000e257c1e083c907ee002c004805a819703bc03081e70196206c8c688472966172c47a41e781de211c15c806110364634910823108c6079c2d88d5b08ce) (ReplayFast.packedGroup 6 0x15cc3ea890718820bb41ae8ced137a0c341eb822d236e069c43a91b90dca1cd41da804710a90b4e373876b05a51fb624c93d90835089e176822723da12cc3f3c7bd2681089e259814318820f6417f8227037236443f38b150fda0d8c0c98a0c903f1ef43a847ed962a0d841a583631456299c50684531849089e25987ed08ae11540208e65183a173411347ed8966207c2e488490f860104384818b0fda1b6240fc4b30d5239943e2870d000e12d43a78b088fcf1ef43a8896d0b1b1c548ef4415920e392c639824501fa38721ddc4b50e190b4e4838f430e6a3c1c1da425198820f64176835d10c5050e0a1819b181e49cca06887b002e241c156875905a609443b68aef0ca62b821a4c277271e0832169c017192a1ef4422841f02d6392c11f87530b4a17742c6414382862c420cdc14307762b8c0a1819b05a620845768db70c46419a0cdc1431622001c00b87e70e22066c128caf50ca62b9a0cdc349181e0f640a18b111fde005c4108007165e178493985730eb20e8c17f8415120e31041768e27215a3a542ee883d07e2067c40f834307060c341eb8b8300ba21e427588df09ea556c11f81b504a203e41d78031083e04fc0cd8340903f20f4003881d241e13d49d784eb067206c4386481d847e06d46c083ae8fcf310460787e68693310460783490fcf20741a192730ae22eba1a4c143077620845888017181e0f641a48711165e17bc9398573120e310417682ff1036445c1a18b0b017e0c341eb8e27215a21e442d88df112a075a1a4cc4107b20bb40a183491622206c1a1830d175e06e400b8007120e303c410927304ee15cc59783d710b622c441e8c39036e08fc1d783b5029a011c636810486930e4c7394143903e050c15683490c46206c1c984f882870d24156881f0c46050c6208c0f153649cc3b68759152a1f9c1a18e7309f11f9e17f8baf03721c2438c91b28693050c54b881f055a188c4838c4107b20bb417f8c5923123bac1a48baf0372177c51589a90b3a2b843f389d71112375a2cec6230b391f9e7a18afd0fce2c22444cc4118b2188c8c48eeb06920c3402381230cba3f721a4c2ff24d228641a489f490f7177c15648418066041240fcaf1055a1abe3299042855b022464541438d5e207c37588411582177c40f847302861bac62082ff2985050e357871f0bba2f4c357871f084e11cc418882105fe0e8c75f8d8720e227cc4338143055a511a0a1c81f181e2d141768c4107b2050c1a18863a36e26f20a1d07113e6219c4f68c8711f2303c5a28907084e392c357881f0dd621041ec8d0518e6049c2b982ed205211cc62082ff07463caca3e8db916b234f47ed812d0ca6050a420c47318820f6417685ef0cc6226c32c80891882208482e8adf01ba179a41dc7351dd9207e6078b450d5e1f54483842718e6049c2b98e4b05da40a41ec887913461dec28a873511691abe6078907084e31cc0938b450ae6392c176902918820f64357804710f221d467588c311be224c4558b0b168e207c6c8835b00e2196408280331fd226f240fc1a30396049c21382ff074608247d495211e3e0c1c48d80330f662f64082864110751abe186831106b2068c5858879168e1aba40cc93d0a390836377820c900f4a148a98f3a8fe729bc1aa8a348f9304545c047b98a0244023d1c80b17ae1f9238ec7071d661e8a37dc6e30db70be44dd45b78b6e1eb46ce46af9186072a1f7c87910ea244c43786af07dd1b166bb88cd19051a0600684f48c1b20d430688368c57283c54d8a690a2e2b5a306d05f176d175e5728659158516c62e784e70a7d168638b8c068b333484588454f83562152279c5e1107a096c27a920f09e514960c591708a1f058c00444fb907a096c5b6920489eb1d443aa85a70ac113ce3b184e280c3463403044e3a9ae0f02265c0891a19123621688892a41025604a809116810ab61c18f2a843b01ac49240efa9c22c4410e8817002e2bc40038ae301de18ac39940efa9c22c2c58882ad043a2c3c40b87a9108a107c421867710324ad400b8af11416132c54b80ef2a260ddc1c6904d145603649a9861b11ba248a077ca0b29c22c440038ae30f520ab45878845083e005c5788a4909c6015c0778a65091a2b4a271ca4929c22c4400b87a9043a2bc440c84cb152e282c40b8845083e210c33b8a7f288e40bc4918ac11306189c69244cb9416001c5718343108a107c4218bbd24a62f4422a8a651b5a30c4569881f235912ce0038c8888fb0b1c3ba8d0e8547188c40d8e1b1056132c1d2421da9c20a8c3d48b11002e210c42292b5083e087425980d915a62994271947b2a26292417584f311ee395c505847d2a2629245848b0b265a271457e8979145513ce10e8a6505461ea45888845002e4ad442184b301b2138ca3d951314920bac99691ec89c712cc56982a31f8e2b8c10e8a651622005c57887a9108a107c6338a4909e625a447f8e5709c513ce7e38ae32236138e5058eeb0e6512ce588801709533f1c2ee8eee891b377488d421d96220874785847d802e119e7e38eee843b1ea415192b5239201042c1884508ba29fc4218c3108a619dc00b8fc708fa579c8ed8467104e1d64246821d26d215945858aad15e22b8c54b8ad3141605ec6928981130e35f432a8d0f2352055e04a8156891b182c698446795fa1ea4422845308ba)))) (q (q (q (ReplayFast.packedGroup 6 0x303c939827707b215cc620882105da179c1b183091c5e203455d81d79e324052059c5cd0d7e03140dc8143181e218c93987591cb21fec17082df0f7e16b4a068f8103ae1c3c01884e71cc617940628c0f24e609dc1ec85731882208417685e701660d8c1848ce3167238bc912900283af17340eb8e590e1e0b7c2758f810061075e7c0879e837b0b847fd849f0fda062c4018041003e58920a6c5cd1cb2200472d87e8818b310417683d9062236440618907181e49cc2b9812f037a1bac062885b237222c444a886306c626f439a83af076a053402381d70209089e60792730286241c17689bd07aa1cd472540c598820bb41ec8311181e04bc9398d910066050c483826d20520ed40a68047018a1964b188105115e240c14d8b23086e109c113429b98820bb41ec8c0f120e40a406296310cc617bc20f81171b220d0c019882106c233b451582d3053655a42f3429b883e0e8c7e2829b2aea2a82169c36114560d2c16940c598820bb41ec8311120e303c939826d076a011c814814d083e06f409781171b220d0c410886306c233b41a58363145601c444788ab020a18f432980c505a7298452b95e32a5d03160628a01151a2cbc14dc2e11e19089e1ea836e837b310417683d90622303c09792730ae636440a189bd037a0d8c02f8b03041b41dc9c641bd85da303c939940d0e5e31041ec8311037a2bf20ebc65900e106f660783d9025e49cc2b9890705da2f1c4e1885b10f222c444a88df03ae556c32c8226822f030c58540c5907a074c40e9406818700cc0a189071882303c1ec82ed24e6389c85687590ae61db406185ef022e18f432f81bd1b220c44439885b10f2225446f81d706c603141af8b23160628c486582d315662b6414d9027177d06f608b8c0f00661f5485692730ae6197c43c88c305da26f410680a31621045e06185ef181e00cc9398573215a310417f8117037a08241b0812107ae1afc80141bd822e10e460792730eda0f648568e27120e12b208bc143018617bc77940c3981e050c2eb80330faa2b1c04f88d7115619b459181bd07b249cc4838c4105da028c061831100ca089c4de81170761175e0de8c0f00661f54939876d215a0f6471389070872175c56580a3095b030c0938dfd095a068c89988da8187303c06145d78872303c939876d07b215cc8568e27120e3104176866d013e21e445588d7118612b4113830d06c2072c00081a32ac5089e607866d24e6241c1768065137a04140a682268873303c1ec803324e615cc8568e27120e31041768d9106220d8c097885b10f222c444a88df03ae01944de82271622045e21c843b1fd2045a113ce4b18e621047f441bd981e0f640a180330faa49cc2b990ad1c4e241c62082ed0c7a196432f91671596216c43c889511be028c0648d9106220d8c0eb40c9981e197c061d2730ae60bb416d40338286241c6208c0f07b2208417682ff0746001c11380c324e615cc43181bd175e0c341eb827710b621e4458889511be03245fc85d71c4e12b407c80470066041432c90a5017e20343fc905a806700cc21283071c95175e57382518cb22b12064cc41181e001c25982270186218c0de83d724e615cc5d782770052269435f85ef2006032454d822d04a21dea064cc0f07b2089c0618c41000e218c0de83d724e615cc5d7827710f2237c4838e27019212b61ec82ed076237f414e83068193303c11380c324e6310400384b310c606f45d7827707ae0bb42b985ef0d7e400c4de81a71e0e0f646208c0f000e12cc11380c310c606f49398baf04ee0f5c48382ed0ae6216c44a887911be0c342f78e2703ae17f425688c3041a203c4ea886713a224f4469876d10e6231c02e8f8920aa175c98582cb1e3e121c21180c91e69175e54a9033151512b66078227018649cc620800710c606f45d7827707b20f5c2b98879118608342568fde837b0f64939875910420bfc1ae8ec715362fe43b68a950bba432c54781bd15150b6e1a489bc85a717748b340c390c612cc11382d30d0a206473280c3197a175c16d8b0a8baf1ad49a342db800e2b8c1ec8c41181e42b41eb890705da49cc2b9885b112a0c3443c88df0cb2075c05f8baf101e272464289bd034e556c32090d8818712cc40c8e6518820f641768c0f044e0b4c342830d00ba2ebc0038b1328d249cc856857307ae175c16d8875206617f42ee8aaf137a2b5440781a713a2272442a893d190a030a40ccc4107b20bb460784b3044e0b4c342830d00ba2ebc0038907052233145898ae528d249cc85686590ae60f5c2eb885b10f240cc44a88df155e0c1c0eb89bd076a069c1a488131e0e004c4e884ad1f1220623e2c76d157d1a161a1836106c628ac3428e6508aa0b5424f8193141a4ac4a9746858696001c17f8cbd2a5e297c77b865917b90b6e2eb8ef714190b4e003822707b2303c7138ae7045b303c1699272844f12cc0038c41181e0f6417687d524e61d642b9822d044e1cbc3b5940d10c61f1418683d70d0a00a44d2888905b60bb41698abb00ca426c4de42db8ed615cc16d48898966303c9398759045a089c397940d10c622243e2c34306c228ac1708715183a1ff43e2804108ae45ca444cc0f24e617bc3b585730d7e31041eb900305a715cc1ec82ed05a626f243dd2571cc908b60a1822d1619218e0a18b0c845b2a5c60783d924e6) (ReplayFast.packedGroup 6 0x2743418c8f00fa4cf42f38afe824f01d435a8797029620344e98983139232145ec89d11afa10245328b11017e11cc289882d0eb2128421e843f094e1eac2d88a27159e30ac09387dd129e15ac2df45b18f56430a253cad715ea502c5628c2b0cc2199476d44a1a1aa502c41c43278296299435a82bd16223afc5978f4f1c3e29e453a864f14f50af63148081286e2e9c27285f8829712840a582658b9e48d210ac00d04b9052e3178ba7286e052c0c986bf14ca1ad403a85131f920e1c406826528b2085415e8ab9159a196456d42bd901a27245ec89d11afa37445608c2b057a28945758ae715c219ac33692150eda21f44a78ceb0b7e42c215ecbd91ba21a342f38659160909964e48bd91396303c8d0821504ca22a48ae8aba84cb2d5c5ec8c2b0bca37441798e85217e1a342d8887d013e2b9a10acaed20ce2c920a5c193042a18bc132851300ea1ad453286bf0bbe37e49e58ba71056052c368804082972e9c0a087c9101a27245ec89d11afa272c0a58a87151229dc50d8a7515064854615866b10ba2cfc4ab85bf0cda1cd20a5cb5717b2241c31e838705e62c4477e90bf086e4a4c0a58b4884cb085453286b5032618bc6fc8b11070e2e9c3df8291101a27245ab8bd91396241c31e8a7f05e63bf494984371692054c0a5c08d186603c443b803900fa22c446f89bb006206b41328fcb024b0ebc1db81250295085653286b5101219dc34e86a1008209b410a84a71dc22c947a78a8707e6112470a4215870e1a74350804104da18bc0c991e5002219dc53286b500ea2024588880d139627246078bd91d0a20d441c87a9042a0f2c5d383f3104a4b0474780c71c99085620f880d13a2234c3df849714ee286c15e8865064e08523dfc44907820a9c24b477ba26a31fa39ad0b310e512862048075070e064c25046ef832621ec9e544a198ee128235ac6b506aa2992250c829050f128414387c08c1b064c1c386d70c1a48d435185cf00822e9c78746b580ea28aa136c193226d08ae136822a8d4f2114421946118611a1665e8ee7186119061f9902d252e30c231ac37f1959183635393ba895b0e14256871503be101c5d045ed85ea54622f3cc850c02026c5ec8c2b107243cc1918f9a8bcb431c543410984b6094c08881090aae00c22ebc03b007a138c23745b1a29e2b6a2c3c0890c1914564e589c9181e2f646c58824819745fc6df87c3019510e61708438895b077c18b443987224a9220ac00f00610f661c8888c87af064c1bc862f0e3639ac00d8e55277e02ac2d88031027a324c02085cb1d6e32e21eac03317ed0dbe8fd81d1166d0d7e6188d4686231c5462e42dba4ee0b4e0e8883c85373a5c751426d86e249b465e8e6503264922116c06b1985089e608880a83af393c70341bd982e0b32093c7df0bda18d208bc0331f29042e1c395c4820b197c32e887881931c240e9883c818b263c4ed86f7104a06e41e5942881672f546a04033806602cc58840c38c423f22059c0b304120314336822c8167030c0598c4105fe3b1c113826c818b030c0598c41041208b41eb865f06ba2a442ef8a8c8187303c0a180b324e615cc06282770186241c1768a9d084e392c639812710f2268c4de82770dde1cd43bd40b38186032405980c5120e303c93982770ae604140858e4b045a071441d91b88217031460792730ae602cc064810502860bb41ea82da820b050c4838c4107b2208417682ff0746047c334812707ae2bdc1d883430326107c73440c9816611cc06281b90186050c4838c41181e0f6417692730eb209dc2b98117020a19a432f812707ae089c1d88dfd068628ac20f81a305c20b4c7868adf018e08f46688011155203244058aef0396274438788c3127a12fc4aa8586820b031460792730ae60bb411382da81931bbc4de40b3818a030c0a189071882303c1ec82ed01662c6c50780a324e603241b183091c5e17f413b857310b621d480181d7116223046718d05039627240d18bd9076a38c408240b3816606f48ff82090536032460783d910422cbc2f791ff041249cc2b980c504ee241c62082ed140a2b7c1b18e2f0bfa338c42d887503ae272445888c11a0a042a14dc143181e49cc3ac80c50372031c384829a82172f640e58e3102150a6e31e81bd181e02cc93980c517ce503439785df28061bcc14d86632ab10a6e62083d914020d8c2fe81d7981e49cc1ec8573018a09dc061890718820bb41b18e2f10b621e480191b91162237c67181bf2ab627240828bd91c6106f66078143016649cc2b980c500660bb457b866905b60bfc10481208167050c58681d70166310441083a3044e06f4136c3d7045906f617f83432a5e06f4515422d85da031460792730ae60b6a113c0c5181e49cc13b8573018631046ac836107ae089c8dc41d78d7e03140618c41181e0f64176886324e615cc13b81d71ab22ce41b083d7101a46e4430851483af050c0eb80c9018e2812064c0c90189075e0628c0f24e609dc1ec857318820bb41b183091c5e032480140b38b9a02cc35f81d70286160c01e80c50186303c93987590ae609dc0638ae90cbe3c6420a8b152372391c0e287ff05c228c20ebc583018a030c0a18c0f24e615cc13b80c704da17bc0eb8a05045a197c8dc81c50191075e0628c0f24e609dc1ec857318820bb41b18e2f101a075c801426d818a)) (q (ReplayFast.packedGroup 6 0x43321a9ca4b1902251a10ecb0f2a2601845568353043a29221a9c2a3158108765878061265a01a41458afd002e3f1c57188270eb225149968b110032133c10e8a0d141e3a1c7b6898f13ea2f641c08beb1036185c501421da8460872034cb0f00c20a2c0349513128a209c99682a30eb20d4c0eb8a8b13fa28ec54c8a95076a2a320ebcfc707f2075a1a9c8270eb2251499682a32a260a2c204835305d6387c51d440994ce28dc53189f914b2296c1dac6df04390d4e99682a3128a2b04413875906a60ed470f8a8a86a74cb41a943b5a846369a1a9ce1f152901a65878061152e3e2c034839520f62ef4621840907121bac7708019242e1bac5528fa118c62ae2034c28b074a29fc5608ee10516006403489f7141a283c7f382ed27b901a65568fc715c61bac00c8ee101de133ca11806900d60d4a034c6eb14963eec84289471cee24944c782fb00d20be21ccc759002e2c4453f8f0707321cdc12290cf0d261a4432d8b64873329fc69683b485f3266c4dd873d0e7e0be42a4854304822d72145c28b0c62005c00c90732c222c44996947e851700648b24061961e18b440b87170e460184b088dc51492005c588801909f229fc4a2839880c318b440b872314562c3c00c8b0b00c20a2c3f58b0880c318b41459621102e1c8c4a280608fd718b47f79621102e1c5c00b8b110fd61eac523927f14751fae00b8b110f5618b47f788170e2e1fac54b428b8c5a205c391871700320a2c6218ee10733299457e8a2b1616292476c8b088517005c316881b102e1c8c38b8b1100320e64a898dc118020a2a088c1110785242e7d990f3167d24160fd915e83e31ecc0f88d548b8331142e04903a0ee1be22e0c87d0b8123fe6a98efc81cf189c07348fd8362080247bcb31101923d609b8e0691e71a0c33c88f1821a2c42474d42515e2001c571867915a5110622b844085372a6c1a88a68851b0d8c50540a780fe029a0afc13d051a00c4488857d0da6057c2f0883d05364e24633808485371b4c09e803101c20a6a473cb07163246d458f45e38bf20174386882d03720f2c4ca428386c20a0a053c391014d171621391e889b720345c386fc850707145f8423b87c60c4c6c7805d0df212fc2fc42398156178a079c01b06fe1714018929f09b608e40fd8cc701e508e611c82830475171627285c50a7d23761bf8e5491b70f9491f89dc8c833c4448f89b31ac10a9e1c48017180a40b432082a724a514963ff85cd0ba6149402041d786fa315c22381d7273123563d88b3e85cf35247ab887e85530e5c795421f843e13ca11ec1df0e320e3411c823d05520b9c6898dc2919f117477390f902d2059495b4609802e00642298cbd1fde21146a58c310c120adc77848cd807e00ec06c40cf819e034443e8129235d0a6614c8cea8f2b1e5441748b3848a090428d48af961e2bc45058a2b1c262a5a0b5c16b25a122a63118c4a88db58b423640b18162462a44dc4e91fc5223e1c7883a88db3a04236486d8c4e2b3c5668feb151e2a9468889b510d9223669289b51a2122263ad8a9481cf13a44c287171fc617e48fc80e6903b005c5d58019103a23d495a487b82f205d4850486d8b7a2caa431ce650db1210622e8c3b18a920ee040937b10790ede51d8a37076e290240ec0d9008252dc42347e18fc21b2240cca7f084e418448247f981020e2c97f46ef89d61bba073c0e700391fb695687e98e2a0dcc7c2453b8a76512a3e4c5d30b011efe9a6883c8ed326cc4bf8c711d8a343a3abd2f314a504fe03f813e8e6b18a42fc470f86d20d9c50482db14511836077860c8e0300fc1bc8ffb18e91bbe3c8870e838307041f48bfc8d6b04c4801461daa362c42306d1b1162917963b5876919d516c67608a311d1629aa2cbc1d9121914d66dc8ace894f0f84652427184e22bf2250c0ef080110fea458a9714562b8c894915c88032b4c5718ef514150ede64689f683cf2a4c0f38a8e84e329245158271161d0d1e1f991c2864f3a5c29a42f7867a3e0c19c42ab8f7a4ac4380910e854f05946a342879b5e0ce213dc7210a6909ae3ab85a50af106160c9861d1f91049e09381850c3a18320c2cc67024e17749fe40f18b1225c4078400180023b72025c90705e62d2474284371dfa42fc0a985971dba00e402588df137a375c1db826b1f95049e6338127057a001c0c28b2e8297001c1c383f3180a11340a58e4f030e002c00482658b120c62121c2a704f5061603a8387032618bc377818504ca2e9a0c2c7c105560a1c24d94d31cca1b5a0a5c3f31b31049e19385df064e052c53286b5070e144c5888127101e272c4e4818527ee452417b8f4317b22d5c85f8dd1190a2cec61586e710ba220449b824310a90bde9fb8c8517b20bdc55e8fc515f10bde3418c53064618020c2c18507962e9c1f98559101e272c483956705e610dc7a783b10cee03e43264185901e27245ec818515722af43418ca110da559a0c2d29110124fdc40789c918562f646e889cb17ce321428985f3097e15bc1a382f32ace1f2420082f7018e06143834401852210f402088370aba1ea49cb42f785ee0bd44408b3f0bda43dc2648400868f203c4e48c2b17b237444e58c8516ae42fc59d8f8910fa217459f892b126e13547da82438136090a093cee10d6a052c40689c9190a10245328b11070e049c56a834715e6) (ReplayFast.packedGroup 6 0x160c1dd874e8ad33b5c6a4454985fe2c2c19082091d86272c6078b092a422c3c4ea886708e64cb441583cb2069115e57e8b0d05d60bfc585832104123b0c4e58c411e6e275443389c917b225341ac84730a3e4f048fe8989173e10a4215812910b621cc5b288b10b0a048c4528457000e190c571451f87960f8c5e28b0e88af0c84239861c81270b2c1ac847301ba2bc41d389211afa247c47681c50126358c9468d3b07df0f2c6848b0e81bb037403040938fae162c0e286eb0ad60bac1ac82ff05960824239899311a223b447c8f111ee61bdc43f82171f1a530c1878f3702621b847cf8519221a24b475783ef01263cfa1d3c6c7090e04c467a426f802e2bc40038ae30e662a5c585845714160e9c79480ef002e2bc444f8aad0b7a4cb453f8f2902f6001c57186510caa209c4158759154e177420888e915a6207452487e104de160c8d44457802e2bc40038ae3047e2dd4515888f14922a5c585801715e23eb49968f291e1629fc0778a65079a37840f943a7802e0d865788007064f2b8c11fc653161d03860708a7e8477115422b80410f864d02070c3d51491031e16f917080cf18840638afd038a144c2f78363101a272c4e889c91322303c620830111a62f645e3910b0476019c4a48b0910e600a46758a9720ee231c47189310df2134c0028f8905d6299428f86b32ba62c42063c23f161e038427480bf05fe031c57886210bf247e441e904714561c3404281b3027a045c19340c7847e2c3c4048361018e404a1b0c0e118bd0c9e1e38a7e847f209c070c549064e150c0708a0b064e2bc45858ce3139232145ec89cb133a25341b187590a261e1455387991612047c2ee8ad31a362c440038ae30cf245e471c915b012247e441e8a2b033e3b4c32186b10ca203e411f836121b629fa1b0cc4105da0e9c5e4432789d2188419385690bf10c9e0708a0b06c61d6417f8b0f206601748208a7f0eb240cc823880d1396303c41e8825010a0f2c90294c881c313a431485f90c5213a42c385430bd63ff458583610c5213a42ee85e11136038438e85cf064e37e21b0c6290bd63ff458484e90b0e2c3c2ef8ae30eb21c6c5158361022e203453f89cb139217746078bd915a620f44128b4517d60f2c54b8b111d9643bc0044587954e01fc2fc454989d21e7c2a4807f0e69152626c84f30a87123482144f38e2613a431085d523f23972246cc6d161d10fe0798faf008109c69978bc4844b0dc42e985cd1ff6446210fc2e12b91066e06e8a968287096c6fb87630d0103761568623002e2c4417f882103362bf406e8271230e2c2c3b685df21f62fb206ec01716220ab42ef8ae301ba29fcaba814313d6457486f40dd855a066c06e85df15c62bf41f180171622188c1d185e1043e461c1c08b0b0bba1db45a3922d15a627844ed8603190e30bc5ec8927083e10bc9b188350676010c3d8808d1dd2242c30284ab10a1087e156819b01ba177c57e82ff104228ac92d875909e503760cd940d168a278457e92a103360ab431182ff043e03748ee8c26843f3f1c5718017162250345a289db17b253848d190de83370f8c00b8b11055a188c2ce819b04122dd47058e73044a538410f8b0b091a2992112c719044a032210fd0950a5e28345d286ac833710fc156859d002e2c4417f8821161628ac0cd8a7f0bbe087c2a1419b833632ea2a1d4e1114110fe15680171622177c532843f21bd13e6022832a88134ce457e43f995a60f3ea45915c876b01042e686a325cd0e962678e868733251c52542058bde02249ed42038406081430f82b71d610d36532834d14550df62a091d286a7001c6da42a39dce36f46d0428b8c6a2cda10ec00727b5048e0238123020508664578a7e83db494c1be8099264e315c2d692b2835b233c04c40b587ba3c62034c3cf1e8d01865878061051601a410e80b505460e945568a49002e2c4453f8427051600646e080ef1f8e2b8c0d68c4b06ee185c0f68fc1251e462c941808d03722efc8e686c5144507b66e08c4b0c2e472c00b801901de2c4421394f513da07b455f8ac31572053c4998a2083db312c30b8dc1132607b4568905715a907b68e58c4b0032485a0d6c0171b8200640778b1108e60a2c0d6881b0c2e161c4f688f908e6277a0d6c0171b823f1c571801901de2c4453f842708e60a2c1a1838d035a299c52d89f914320b2c0a780130cb635dc10c89ef13e61d843af8d7d10ce21e443987e3090a230c36288d30b6a05cc0e681ed167d06b600b8b11068629fc00c8dc101de2d244f689ef1afa27ac4a68907084e0bcc6aa838d1f8e2b8c239828b116a06b41a98a0d140227d47a18219229641641cc43539b822c2400b8b11068629fc00c8dc101de2d244f688f91a2a023c7e38ae313d60bcc7a188b50dce21444f78d7d129a241c781813520b20e6456040b580d20874587806105160e9453f80b515820f3417680171622109c1458fc715c62b4c8ae89ed1946282a05ac2ff051602d2151c997161d08760348473161e0184145801716220064a898945104e3f1c99682a301de1d64571821d081216ec2168353161610b441b89ed12b60ed457f8aaf141a221c56143b5885a27b447c8cf705d627cc43388ed227627bc6be899313d60ed455f8a01029e19cc5d291090a8e150c1f092e8876b0bac7a18f77137a1b7c3738a09011e))) (q (q (ReplayFast.packedGroup 6 0x22d206ec8b501ba20f20ebcd25152d037606e8b0f03ae006403088b505ce0a2481f85dd01ce0e042f6825b12f6116463445ed961e006403080ef0bd90e061c08b7505ed17b600c8b110bda3192144c2e7116a0a242ee83811e160bda144c2e701ba2c3c0eb951303d22a5c57e8905145507a68af828903d200ac7204905961e006458580ef24fe2c2247ad36318c90b9e06e8b0f03ae544c0fd88f5152e29241738a2a91eb423406ec0dd191123be9b1883c919f194c4128a4507c62a4a22cc4590fa1037646788b518b2037452488a91169238e0e88904919f22d462c8a968fb7022445745ed93de35f43ed8b0a88b311642f648c7a8662bc245ac089116922964a288a4916b2b04457cae3040a01846d848a58032015a450c35d21811ebe3d7942e913f0cf4928918a89f321f427c8669209e33aa27cc6672b99012602484f891173f8480389e6910f109c8de847b115a21cc133902280970dd47f090071295000661982f30002012a361c42717e61b0c838487f8de22562037c875204a224c0374829859630dc79983cb245634243f243b98f7a0ee4422481d85e221523f5c76b07b627723f0cb3704b6483a3b8c2f31f4d1d4e6fb931302ca0f8609b800880470d7440689d510ce272c620802307c23ddc036899505de0bc44ac84cf098604ac4268487117a0b2c0e5474786ba20344e8893d139631044c88e01099e551c4ac8065215657da379d53d00da1bcc3a347379c060f9485147239e42256238fd17d0be615bc2648ceb10aa0bc47bb471da39e1b1e27587be8d8b0dd441d46c1859621fc0e28d7b1a911ac6016862500fe491a060c9c916ae33dc17589d510ce272c620899109020c3425d80c1008a05fc3a188b885af20344ea886713922d5c4e5890708420b5a351c3751842021c89f42d785e60f4c6958eb5075e07ac16b44e389c61a7e47a83c88ceb1754389880084170f8c34f82eb041519ce1ff920c8c83107c86a431185c20c4231cc2eb217d10562ea87130ff5042612c8253021201042a98d35082917262be919288ab17342e98041174e172422a82d9184518d61708385093118c604393988c5b051c0c0461f8256400a169c2d3062d18760c98625170a2e9ca1b45db9c5a21f404f443f80ba1c3425f895881e718a40538239087e006c07985e10bba176a21fc6290e4210fa11cc18704710c1637b83051049185e17095c4885710ac59f4611a25e220217ac9ad05ea0ca22f8c8c5024d17b615982b717820f0447a83408b77356c02b45af8fc61f7c13b856d10e5147e22e87c31a8e03540b2851e8b17132437885ed1375161e4e48c8513a235f47e192031b923e4a2c2d10f21fa2d9a037c5f32a7a01ba278c80f139230ac27842f9937a0bec17c45698f5e2cfa2a4d04d1039149e00e87170c4e177444d42a98e3e0aa21dcc46108be01043e1877f171216943a983b91051147e92a9219068113169c586388977275443389c916ae10ac0a3848086930d2441240bd8b9a174c9db8ba717fe05740c88c4d017912967218e470ff6259429380310aa616ba111c8730445121643e83e519d50fbe1b58f748777064c1ba83f3088e126a15fcae31aba41c2049caf1111e019e0448f5a80bf017c1738b0c80bf082417f847300be31047bd405f8412024c02f87d515fa0bfc23989751e2615cc1ac880d13aa219c4e48c85139631044c881c507c61de41858d8f06260bbc17886f900ba04bc81284bf091221d456085f91126215403884c5094a2ab4033861115e22b4c737896f0bfe0afc80543a7a0862b02173c05f00322c3c23980dd15e2194c8458ae28127017c57e81c506b2082417f847301263c444f083a71882272c4128f5105cd0e9e0e283591b1e423c92d82e7961a0064587409395fa0f2c1f18b0f00322c348478e5f2845017e57e81c506b2082458582cb0126017c2b582e7161a20344e589d113aa264462088d310ce38048328217074e04c401489310776423c43f88050dc214647cf84d2877708241ac81c50ad620344e58c4113aa219c4c88e0113a2234c83283a709760fba1d3c47307750b9e585820906b211cc06e8af10d821b1c1738b11074e1d643b687d7161e20b41e591fd1826246a1d3c5bd0d8e15ac16581c506b2082423983a702620f7c01489310a3e247c4d984851a760a94aff451f838a0d644c988ed1bb221fc2f88746874f47f4788891e85cf11cc06e8af116160b2c0e28359000e2b8c3298b0f104e20ac3ac83cb0c81017e5858afd0a920e9c0498b0b05962bf40e283590a3e1f9417389b3097e15bc4c988611e221bdc406813107be201437186e11f3e2c3443a830f10aa2b0402e805f20fe17e228fc1c506b2082423987590eda15cc3b88b0f0ad226cc4689065105a0f2c1ddc29523fa0c4c0d5812903ee232443a43a796162bf428f892081272c2c1d38afd01260eec2a4c8ef0a3f35f46a487590eda115e4138b0e87772bf40e28d63251a222a1d3c2eb06420d6417f8b0b059608245868ec3139627444ea8991188235f44338f3707762bf40e284bb0506358c58783cb074e34246a443a7825e15ac1d3802919d625dc33a8d890be2240a1ddc2ff16162c3419082091d86275443389d11afa272c62086eb0a92147c9e08d63085a10a421581b9077615ac22b43bb9622001c39782cb0fc635243d487bb0eb2) (ReplayFast.packedGroup 6 0xd3c1bb8a2b07120064587940d203a194c4784389961203bc58583ad2b690dde03c8a7f05e60e346f491eb15a50376505819b01ba2cf403340dd86ee2bf406e8b0f040a35ac56040dd94560a245848a97033600640778b0b2b8e361406e408981120e245714393993e2a521c1c0510b310a26144808915c60e0c1c4c64f03350e0e56082899b820a220aec8e903362a5c5158aad161605745054381961e0df6193819a8513177c1448ae286cb05e476242a78e7e22cc39e4289961e194c0cd427d961e081402884b883e71b24327959c83db00cc4f5419b80a22bc20cbc05115e2001c571805111d228ac5568a0b02ba2c2c00c823e82bb1f54921826f15f9053e1bb8c0b1036181c44f40dd859601e453f935312de107c21383cb12d62c446898bf511f9024e066802100a201e453f8a9715e228ac5858aad0b7a0b2c049814f02ba292443580dd141625fc4d9836526a605ec4b78b2d1a921094213923f0ae6349409888f10cf62d920aec05114562bc454b807914fe0f341ac8f3323fa3594505414f80a203345858af100f229fc48f891d124223b46be81f301de0374524897500663ca458740dd91a2228c0498aad145601445788a97019a00844358377141617a41b2817b00263752049caad00a203345858a2b15e22a5c03c8a7f2926024c588826f0e522bf406e891f124223b46be94c303e6325c3d48a0b139e210a06ec2cb00f229fc78f909f1492325c505409394562a5c532807914fe524c0668b0b0596014457880dd20ea427c5248a0b01261ca464b40dd923617745ec80892451033600c828880a30df403c8a7f002e2c44311881710360d0c06688a9071e30042ee80dd11f227b46e9867700a248b206ec07914fe299417991ac819b07b403040c58a9201e603c8af100f2031458786af019903160628e1f152d01e60a780610336081403c8ac10726333a03cc37d0bbe01840a780dd00f22994515815d2846503468e8afc82bb005c588838106fa2f4c0ae807901ba299438884a082bb053c030820503363bac560414f818a2a5c0a78a4900c208141ca8ac0829f053c0ae8a491bda0064587838100f20a9c73a83f30712310c9408b110372536ca11940d24ce2bf437b898f2842107c24d83c502b2065a0aec0c5152d053e0628a9702ba292458780cd029e2c44722807901de0e0406e8a651f8e1002124c1b304f9065e0728196829f0e0403c844d1a9503160a780c50fb5053e0628ac081cf3dc412440c581ce01e458483fd01de2c2c0628af1029e23c42458a2b1eca2924329838289170314073807916120ff4585875b127e2bc41c088e9161601e40778ad301ba2ab468889b3190e27145d8414f818a2bc41c088e901ce01e458483fd16161d6c0778ad301ba29942168c65191a053c4f78a0b145635f47088d1115590316073807916120ff4585875b1a8a11cc06e8a65002e01840cd8b112c7629242168bd9029e031451543fd87022b4c23980dd14ca006458783fd002e188c0cd8b11149210b464e8a0b012e2efc82143fd8032150a193c0072025039e23980e71622001c00b8afd15e209bc00c83268417189c38b889a81cf082c0308fc71dde0e0456980dd14ca11cc1058b0f00c205741c0842d00324fcc4f78d7d13da23e45858e5700f203bc1c08afd14162bc40738b7503e5082e06e8a65085a11cc1fe89ed13e623b4433848b14920d14105448b89160ab403c940d098e03bc25444c7855a177c24582ad00f250342ce8c88891708145608afd08e60374532842d07fa27ac6078b4509162924254c5df01ba29941c0888f0801122e1028079101218345608afd0b3a116e3578af087fb081406e838100f21ab4560951b15fa167447443bf8032132a1c1d513161d0e062ee84a906fb0ab403042898bba132a135ca8f223627f20d7cd3d159d01e64a28b0f040a01e4560415daa26292203cc945035e177447485df15c601e441e93131bee03e41e5875302ba1ea44238b11106a27ac607894d07020df432141af80f220f498985df1bee04dc00481590ea6188c36b415d80f23ac441e4079907a05742f083bf0bbe143c01684f500f23b84135845b035e58ba135c5dd00f211342ef8b1102ba143c7d28e6715c617841df80f9173609ac2a0859b07063afc321894d13d64d8a03cc15d077e177c2f0850f005a13d40b180dd051215e413584c7192a251403c415d8bbe057441e825b240a0ff4340926328c2483c7d28b8b0ec600643e843fd8bbe20f4902825b15c62dbc58783fd07ee4cd42458b6d0afa2e5436c8c6c87fb20f49028b6f0eb20f2c2ee825b001a05742ef841f2b120ff427d8b8b0f8e09ac64a807980f258ba27dcb0f11d211663018b1087fb20f42ef825b001a037400b84c70af20a2422d8e8082bb17840ae83f329b6481402a415d8bbe2b8ca898b0f083e037441e92050796473c1fe84fb0f522e54144815d08c22c4441b89eb181e0e048e9857518da0e0e31186d487033184587428996d244b20f6c19b1491037645a85df01b906b60dc950e828700ac09b8fe481bb037422e81ed114a06b4144902b1bee4c4c12d8b69026e4f8c60c9589028506b645a883d01ba06b422e838106823ec470492b7026e2ca4004438181ba06b422e88b505ce4a1c1c18381016f177405b4381a79a05a49bb42e7836a1a7c7044289907a)) (q (ReplayFast.packedGroup 6 0x26406682b11095033606687bd0efa1d3c04c80070b4a233425a8d32819b1df43de86a681331df440f4067a81a233a02dc05b007600fc22e800722c24c3c15984e280b7016c8b0809902d239941af405b88ba001c1a0806703f61fdc0668b2900b6050c00540cd9a72032c22e833b06e60d0c03c800715c62c3ca0688cf13c202de430880d0125019e22e8341000e2b8c10081b500ce0f2459480cb091901e622e8079068202dc7048d4f055e080403c845d068202dc7048d4f055e097c017802b01b60cec1a18b0f06e634e43a680cc81b711741a0820123ee40da05bc45d00f20d0405b81b5055e0ef43fb40b7816e11741e5807906760d0c58780cd802239b458640b788ba01e458780b7019a036c618884681b701e47d88b36819b032c22e8341019a080415b88cd26ed033622e83c9000e019c0b28846816f032c22e834103f620f4050c007202101e622e800700f21a7c1e04079800e117403c80a105664582055c4b70e1902863fb825f0056381a03cc45d000e028412a807881434f8c033407980f239949bb800708ba0b9c94380a10156036c06f88910081028603c80cb1cca4ddc58793cd016e490203ccb0f00f20262049c011161902260038f4880f30044003845d05ce4a1c1a1808d0cee30c475c8007101e272464286011b0d019e1e083e1079101863a881090e9d01468ad8ada8033175431780179cca1b4a008c8b52086004400b88b5072a2bc411f801718ce004200bcfc7115e2b0400c8b1100220144770860914ca1e6ca1180170bba3bac35f807914fe23a45698d03141500660088051002e00647708a4901de2b8c33e807914fe018460a94231775018600b88310d7e0372028cb0f15c6194c00bc017115e103200bcaf11492005c5888061115e2b8c008807914fe00cc4b18ad30d1a2b047758c591761004654b812115a60224532815700f229fc02888f90842395c0088a0a80a301e4033808900a2247c0a8801180222c440cb89c5029d00460448a6500f229fc210812100a2407c090805111d2048404981d715ae02245328157068a019c03c8dad11f242e453f8efd011a03341e688ed1b2206fc0e38421061a012402e893b0336065c0288e850b4627cc5d2839710ce3dfc2538cef052a0284757816f1c2222640768aa50912004429041d782ae03340448a65068a01e453f83cd11da36440df88f900ce36b485c819b032e08240f640cd819a0224532819b02ae0d1403c8a7f079a10840cb82090242019c6d6805115a2501465088ff1aae27b44f589f3013a026c643890710ce0ebc14a81a909fd03360448a6500f229fc0668e8503ae27b2066c1210199075e0448a6502ae0d1403380791b5a23e485c81eb11da07cc53f83cd0842065c09080511d0a168c4f981d710ce45aa0f9c08914ca066c0ab834500f229fc1e68421032e08240338dad11e632844f58d57120e0ebc0d481ed994227cc4338345079a0a544f68c8711fe026c04e84fe83af1c6403c8a7f072e08d40dc8d90832f065c049806700f229fc0448b0b14922a5ca498a2b1e3e09bc624414f800e2b8c399819a8243177402884668113019c028807914fe02240eb861b1bce04840eb814f040a2c3c044809300ce01e42d08c990f95053e0a78ac083af2ab4044851300ce15520a7c5dd0113053c560814f0111055e0338a48829f024c0338b0b149201e453f82ed029e4dac0498067033601444e28a9711d22b4c5568a0b1a4a075c1e685bd06b605ec4bf8981130e2c44478815711da24ec6be886704de1954a238afd083e357c162830a83af01e453f819b152e2b4c5059575237d053e785814f152d065e033805101b9053e0338a4903362b4c4798197029e28aa0cbc093033601e453f8b111f323c9440c414f803a024c0cb820b14162c2c0cd807914fe0f340338f331342247a049c019161e0efc0498b11029e0aa40eb85dd00ce066c028807914fe23a41db81ed1ba5075e0288b1100ce2c3c7b4861311d2292403c8a7f152e00cc49c414f80a2024c03380dd80f25132049c0190701019e049838f00ce00648898b0f01ba0ab2033c09300ce38441c790911935019e0cd806701bb024c0288333018b0b6c0104093818a17741448093029e3f1c571942301de03740cd805100f229fc54b81d70cf619fc32783150caa2a8c5618ac50eb642844d782a683af037404982891f8e066c13e8ae301de014432788271c92280456287590fba05ec4dc898303e505767968ab08127302404940c58126037400f828900f229fc0628b11019a057400c8b0f0fda5034654415d818a01e458880cd1ede27c44c180dd00a2075a0a7c093071a037400f8719049a08f2066c05111d103160cd800715c608fc1448093181203bc02880dd000e2a5c1c6819b1bd6206c31b88270eb203144798aad111a2c2a062c0ef033601445528ad115aa2b5c4368c6b1a21024e0628b0f06fa031404980cd1622014403c88e90431024e0a78b1101ba0a24028807901262c2caba8f44829f0374028809302b9031606e8289029e0d3c04980c4869f01e47e380190705053e0a780dd003212448e5414f81ba0144625814f0c6d037606e87171c1e472c53280dd033601e453f8a97141628ac1a78b0b11f61684569434f80322c3c102852715810376144819b00f229fca118a9715fa282c06e8a652926) (ReplayFast.packedGroup 6 0x299238cc81313922f647988f6e881729ec2058d768e2f468c569471196ae277a387c81313922f6435e86ae8e0f020436dc6250c9a17e2315c62b15051af634692fc8d5f2b5452e8ad70d4f10b486a46a198064574567467f95de2bcc53d877114c10ce604083388c9b12dc8d241db8686193404981db0cfd1a7e4ff83691515076e32683430cf631dc0ed469b95420d9c51a433989ca1cd20edc64d03b6215c1a18e25005e48bc9338093037200b482190df067a0ce4046841f177e2c446d7869b169a483a34dd42308c634a434d469d810218947e985f88d371c3c54a46818c9a0d0c33fc67b0989076e049864d06863f847fb8319062e020c01881db098919ee2ee883d05b60bde0fd82f68c9b036c16d834d869a2cc4103464b832618945c2463d82aa487a31dc3cb265e11fc240856502ef05dc8d44639a08619f461f4637809201c2215c4290855189ea1182f31e0116966019042891f173474d8b9b1cce169436c42358322123c96c4233846608d4390801e8c474d4403d461b873e1d521f0c10f0c363a6c1f0461b87421d3a309c39f28c90fd60c986091f4a184c1fa93488c27181c1cf93350c1b16c40184609876e181e8e9839c8bdb1ecc46a45eb8e9e0e7c01845df97b230acaa245d78dea1bf437182752a8116ee32c855e8b6b16d43d88d6918510b363d982cc860b264460783048b63043c2d5d2050739169e3cf818d07ee126a1a5ca6501260d2c52445a38ee621ca2d0d45b0db1167ea7091a32085167640789c917b2166ea0c8c648b3316fc42a89528b1b059438345298e36367c59b4255908e1ae43e18dae83ff2cdc12a954b03fe412405785288af30dd4a2c45758db64f1a2b6d0f3042514a685b8529041514f629e85ab1f9915a62e685a71f0256da2b0c2d9056e1ffa159c2d905661ffa2afc5cd077a1b622aec5d51ae1156638a82e1031631748b84237921227b41d883af01fe03f4398824519d620fc348887c843f087c38a82e10b1a007c8ab82b7046d15561e68a7e8aa3139c7f04549a4f6528c9b8454386320c740ef82188a4f0dd4126838083631c548ab87fd05720acc1e040e7853a039a02cc1b103a6082c02c451f85d629fc02d81ec8a1f1d843af8cea84c3098428f916082432f646158120827304e403d44fbabc2482227ac00b00121622279c3c72bd609221bec03b04920df2271c3ff23b230840438319063a0dcc9334457a81a1d6422b44cb9536222454c44c795ae2b543ae8ada836f4d640db44bd95aa1d6c56844b99c1a2b1225aca0722b6280a02cc2f700b20cf2248c5bd196e1da43d68d10884b194424843b38ec21d7c0bc887b10e615a20b8c81313a6260c63881750b7a32dc086865113aa219c4e48c8513a235f44188e3909fa32fc7ec87bb054a1f620a4c42501fe0ecc1d8847f0902099c12382fb02e2052466b8642868b13cc1a2879f1af112a64e582f913911286383870d0e3625b2248c6552351122e04d8850891332145ec8683185644d48798f4688db1f7c2b687e2856b4a1415a910685a3063c36a41bd837a0b42233c3711e9904b6177812c887b31dc8f9415f82be209a20bc8051f3d01869318060882700ac4df44018c7a1af2004c63d0011002e31e800a87fb18f42b043e1a8762b8a087c10f15c5045608a8ae2878b192c57143bf8d422b8a1dec69d15c50ee634d8ae2876f157457143ad8aa22b8a1d0c55f15c50e7e2ac8ae2873b2dcc57140ef900a03ba1cdc34b0c7107c621e81f082bf057c41543979042582205ac3db01690e5615c846c83fb0de40fe438f86ba38021c6ce9901250546ad6815087131c5481b438386d633021c0c375100d0df68e185d682b749ac0ad41d79016075a1bbc44f25ad0d7e1ba888a86b747142dd40a78c52029a1abc37128290d3e1b98b8c868b18a42f543338c423a8a18ac6251d9d0a6e14d81ea860f1e2470242e7ab4e024a16bd5cb04090b169b282048563001c02d42af8c9a2b8a00cc7211f5e0062156ca5103ae0d7454f42ab815e104a154c357141507960188f23175251e40f2401180222cca153c0110b610a560089062851300448b1427d8022105a137c0111cc508fe008946c847b00441cd423b80224cfa10cc011073d082e00883a0840f004454e420580222c520f9c011073907b60088a6a83d7004458d41d780222c820e8c01115b1066e008863a832f00445274169802228420b2c0110e59055e008872482a30044581414f80221c9a0a1c0110e5505060e89526824348f4879887c8213481c075c65314f5001e91383610f7a0aac3f39227000e032c008910f161a2c3c5328a9714fe0d4416b400781961f9c54b80110f7a167c3f382ab28f62b4c53f8a6505e62c340038afd161e107c1e9835101d601040a08b3513ba272c4e490e50ef21ddc5ab8c85137a03be37086e304f103ae00882ab161a29941a88a7f161e0f4c0088b0d161e450ca3040df8e42006c3178fcc81bb235c426830722dd036e008936714d603ac54e40cd8b9a1b4c7c084a4813353ec4e440078f7a001c3be80990e9e033406d858d01ba554488785a50d56307c25a8455136d0376066823b01b703343de877d01324f3c2e6874f000e174c25e405180a22be2066c7bd0efa0334931883d019a0ee410340cd8f7a1df43a780070132036c8ce870d096a03345c440db8f7a))))) (q (q (q (ReplayFast.packedGroup 6 0x45745208a8f14ba29dc1c787d9079a33cc06040fda1be20f43469362810b037431080892086051c27491f9107a437c2fc8085208e00b476189c917b22d5c07e86af233e2d8206ec169244e47142ee8175040e03748214175980202246d6834b101e272c4e48c4117b22d5c3d288391866410c8ae81770d2629045478a5d15aa29dc1cd95f524de3d0c1e68881011e153a0b4c0930bba05a482180890696203c4e589c918822d5c6428175178a0f2c0cc8a531542285455b8b1f14de2b743d285fd012e0bac135832d0dd210ac0d5885083330f2c3c280890696203c4e48bd91396241c0cc8dad1802334c8ae87a926aa29da0ccc34b101e275443389c917b206a20bac0890696203c4e988a7139232145ab89cb1882264482186bf02ea06645298aa1160e285458f8a6f15ba145c3d2838f22f209ac04b8429265e21f467e856519d506661e5834b101e275443389c916ae2f640d48c010f4e18ac8ae819914822a3c52e8027004a1dbc06041a987964cbc2b28199079e406a0ccc17722ba09146198173151d05d6044834b101e27245ab8bd9139631044c881690e5e410c720882d023e1d640d48175033230020d4c34b101e27246428b5713a2234c6be89cb188226445298aa1160e285455b8b1f14de2b743d286c1071e45e4135842925d21eec2dc8f928333047c0ba841f02f337dc41e41758fde05dc8ae82451f5620dc5208a8f14ba1a4c2f6838f2bea023c3a14169a0861774044834b101e27245ec8728828f3a444e48bd90696051c5298b07163229bc36f8f7c828f1c3c35e8a8e81fb30045ec8b570a2e18ac86a80fc81cf039c5cc40fd949628345338b19012e14bcafa40dd83da2c440b48a7f25160742044c1db012620ac7f0840f0822215c0d480810672099c19280dd1c4a0dd407e808d21be204c4e48c85011103f619d833d08ca48bc0cc821b01d9037604981db10563f8442b81a90672099c63b9445064a204c4e98983139232145ab89d11afa043405f856507fe03745388a8f15162a6c54981e714ae38e42de865518e20bcc0a384fd20a63b5471a953481bb024c0ed882b1fc2215c0d4833904ce31dca22832507fe0f2c191872f01ba42d412380fd14ba108453b40fd821a19e41b2842102e2296206ec1db012620ac1e583ff1fc2215c0d4826718ee0ce419283230e5e511440989d510ce27245ab89cb120e2644086856508fe120407e8aa515a22b3c52e8ad714ee449c0bc8ebd1c2e0b241d883af19d6040406e40fd83b620ac1e580931fc2215c0d4833904ce31dc192881313aa219c240847f07fe0c8c39789c9190a04342b280fd02f205d471c836516164f0416182c907262d9427e8aaa8727043440989c9190a456c5ab86fb14ca3af404d84fe86cb043433c8a8302e229ca07ec81313aa219c23f89c9190a2d5c4e5890715de29ec57a8a6105920bcc25d8f01076203f4077432390262724642810d06ca42d488a911f21be29947d3832322b50d96a22881313aa219c2b2847f09020e4c56a8ad1159e2b5c2db836487270ce440989d510ce12044e9898313a235f4430810d0aca19fc33c862702ea2a0c5408a7d14e616dc1d9849084cf2a5c4158093035251141ff81db0726099c1ba880f13922f6464290430e9a107c20e8725067602348ad8add20e229da20ecafb084e29ea133c82b1fc2024ca22839310ae15941ff83cb03b63004821880f139627244ea890717b22d5c64288670d4211fc5838a6f15122b7457d82f309760ebc32a8f0104ce03ba1d5cb0714de2a243b88b18872720ac7f0869d03510c963838826835320ac0d48325072631dc1ff809303b6204c4e889d51afa219c398873287273f8420888270d7215f42ee8d6d033a1b6435486ab1b5e4a8c9f8432587260c9441583ff0126076c40789c917b217743954393864a20ac2ee83ff0796024c0ed8a97101e27241c98bd911e2109cabc8f6e872727244ea8bd910ce12041d5939f14290c96415841d18ee17741c98324896b02447934425963e109c541439390560ffca86432faae62c42192c82b1fc215941e5809303b6204c4e489d517b2219c821824502ee09ac0b98aa122ba2a3a0b9c47f02e612020bbca0322ba28520b9c17302ed09ae40989c9190a065455b8add09fa1a2c2ff4245963e457456b41a990563f8442b856507fe0f2c04981db0ea6043463b82450bba09ac0d490b51962091c748817b1392274c4ea8c851306219c243851b14ba45e46e5842484d7295c549880f1a7e09aa0d4c1a90a6a3a444e489d516ae3214433847f09020b240bd817502f20e4c4fc8a03096a03bc19783251e0114d65e685348353420c57a40dd8352037228dc4210e7d091ea9f8a82848b1d4c63b810d10563f842b2841107fe0f2c04981db104e37043ac857d14fe35b4532860f1026272c4e48907133a2d5c3158ef904830bcc1d783b12726091c120824501fe03f4783851b19d61b9443e87ad0e791d4e415904307fe024c0ed85dd1802204c4e48bd916ae41e428bcaa1142a29bc544851715b910767f084110c4210723a6c6a116211cfe4fd911b14ed1cce54b8b0b15e229fc51588291415136e0dc84db15f91cc61b9867a8e5b468c41a867d159d1cae5888f6f0d4255ec0f3472996221abe35e86af151d16962d28b108e4f118400547258cf219f456e46278c4e) (q (ReplayFast.packedGroup 6 0xc5c89f80710182482c1ff882d0002022407186d50afa17643d0803f073a093c2374089abc20e72038c0e90335011654a8aff160e2c043538a628003024c54b804501120004ad38a49028e01c426c91f909d2203c4e589d113aa31046be886714fe0bb41e6830d00ba17e43148732828b001c5854071811201c400095a715e205842ee880d13a6260c4e48c8513a235f43ea8ad3028a2ab20b0c5dd011200040388af12b4e011440789d11392274c6be8c8513062f94558814515ad051e9968044828b043432a810d0cf2456c71c8145161501c654b807120862c4404480012b4e1c62094c1b90dfd01c602280710f1e35e409490430112000402295a700e2051c2ee878f02c2203c4e48bd90e4a23bc5884161901e27246428bd9139631043928b1116122ab4569923d0e5a1ed43288655212e43cc5b2888107be028c18581b92665028e177881c80e3022400095a7008a1bac2f78b111e524cb40b0842702d20bb41e680a302e216944f689eb13e623b4430890710ce33b4186913b1a3e35341d784a70346072c02388c3112e01c20b8cbf3081505a604480012b4e29145f985a482c329ec5408a830f5618e2022c0450125053e07f932a80ff108c7b0404595fa2a5c04480012b4e053c03f8a49021a05a4397880d139627246208907190a2bc40b882ed079a073c450830d0dc60584022915b21bd05c60a78a7e82d3508c4068b4313950586370885911be556c3288f06829f024c0b88169107a177403f8001029e05d457e414f84b600348e2808908ba40ac6a7931316d21f1c9978b6f02c2144427291d306820cec95d81fb0416053c77f417580fe000486f80892b4e203c4e48c85021a05d471c8af082eb022441e8171000201fc0b490df0bba569c0c491c5149204345858a9714ca203c4e589c916ae2bc432a8c850cf231044c8838f09ee449486c81750ca203ba0c4c20303d105d63148209003605d43ac91d3105a4aec73c932e82eb203c4e48b5713a235f44e589910b0e1bd42b792e882e3024c2ee80010112569c40789c9190a437c03f810d238a20f40b8915b011a29240c48afd02ea29920c4c10d08ba0d040da8e090792100c594800882eb0bac7d38b0882e3569c40789d510ce272464289d11afa272c4c883a3149204344188a9315de2bd45798a551aea05c47d385870f5e281c175917914c211140fd863b108105a6049800100fe4714044810d2b4e437c54b8af10cf205a20b8ca4915e635d47d382eb14c20dfca92416996162ab4086880d13a6260c32a89c9190a456c71c89d11afa0516086865118e205c427e8cbf028a0eca0afc881000624d42804003800612ac774414781122922094c00115e101661f081151c8d0006044800100fe1014415835b1d4a209c35c8d5b0bba371c01887a1027a04ec819883d001a371c72886250bea01643858e9d047606da03fc5dd00fe2f9409440498092203a094c08900fe471491390430252081c588819703a229fc14a82ed0b8904a682180892b4e2c44044880f13922f6403f91c5244e04a47b7868d14ee3e84af4412994821a343ab407f8126022482190df00fe2c4434695d11edd01fe58890df011220f4821868d00fe57449b1407f8d1a01fa024c9c917b201247b7883320f1040658895d12a1a1ab2042c10f154d01fea7095a7187d01268d18837151e109c53b40019056209c2ee8001187a04ec0618827105617740008d9717ca01fc024809280ff1b6c41340498bba00048e280891eb9000600088271d4a20ac08680490c4220f40af85f9001a13a42728fd5209a00c43d083fd02761b5c3558b691fd901260498001104e0224415834b00922d345b7878b0276203472889c90c4a1c42024c001104e0124312807f154e1e6440a407f907a18944138ea5021a02243d087cb08d615f448886d303121aa4732800917162e42024c08900022924413875910560f2c086834b101e272c4e48c41120e26745ab807f265a36b453f862b061a299477c9393065201241d882411e8606ac07f84350f5a16cc7c9407f800220ac1e580891492209c75287a10f9611ac2be8d6d14ca2ff40dc883d109e067474e886280030214312800100fe175436e818f17f501fe2ee8093162202241a5814700fe3004094407f81120d2c821883d21be1a345f993628003024c2ee8001238a3004042922700fe2f941d5407f97ca02248e28dad2086489c312810100fe17e4326882680ff47140448dad0696017403f8c3d1f3a20ba080cfbb20a10006000809281fb040467d40018bba000206ec34b17b5000658880dd000203f46008089069604a6821930721bd03f63c28bc5265e20f499984eb03a61632000c0dd010a02fc044834b0d7e17bc40689c913aa2d5c433800114a62a8453782eb01fa30045448cf7079a33bc7ff812904424c0c31b40fd8c4a1ac47208b4d07963ffc02e85f9107a42748e9400181120d2c40689c916ae2f644e580dd010a02fc07e8c011d1220dc821915d0d2629740008a7681fb03f4821414781120d2c8218bf30d5d0376044834b101a27245ec8b110d5e410a060c67725f9021606e8621010a17546b686dd027620aa042c0930bba037431080890696021406084e90f0a178c52440c19622022474889c9208627544338b5717b2272c6208991010a0d2c35f80fd180218ac3d38cd302ee) (ReplayFast.packedGroup 6 0x3e00a8427161601140918a7f083e10c4217800f01521afc000880b139627444e48c411afa2f64a45818f0a1a20d40b08691155628f4440885d10fa05d432b95a712ae13240ce80a31eed0586000818f101627245ec89d11afa1afc41081608333043c018416195fa2924267802302ea1d1a091c015084e29fc00080451616005421887a90f6217b4560883315fa2ab440589cb129a26444a188ad085e10c443e8427083e1cbc2678e3f02ba195c86b953d024618cc3218f6b19c9003e216842f084e10c4000880b001e02a40b08aac831f0ffc27190071c8105864e489d11afa2bf456984cf02c105d632b88352a7a1a4443e91a90c661f7a0b0d1e72a7a21f407cc633233102a60008ac081130efc020400f9016272464289cb129a26443d487b1106617b443e88ad12862b040078a7d14ee0224539400f883e1cbc0ba800f154a195c05484b50c01003e7588657001e1d3c2a0864315fa048c86b400f8e5e2d345b783c301f2003c25186428113133c86b953d1fea18cc0c74015808a000400a8c4f0f0a1ea43a78751291a40c40d98b370f0a1ea43a8874f291a40c40d9880b13922f6483c839c802b00546274063a1a21f8a00acb0b008a0004560801515fa202c4e48bd900c63ecc28640638f661ec443b88bb10fa17b42fd86bf03320224031836706d20d740da81ab02c106d635f911c80c721f42fd86bf00c629cc88e81a9901a275443386570cb61fd2044c1a9011106ae40584cf0cae272c4ea953d1322219c319817f2352175c241408990fa02220cec633033716fc8d487e48333191c3d887b310fa17b4044c5fb0d7e2ab4031c80d13aa219c4e58991099e447432b953d10e618cc89c8f96802b2bf40228b0b00022b0400a880b13922f640cd4015901627245ec89d1127a272c5f389910f661ec43d4872f0d7e20842f6888112ce21bc49a819d01120d9c1b48015155a133c290851d0fae16e46728fa30dc23ed4031867122ba1412044c80b13aa219c4e48bd9139626440cc88d910fa202c4ea886713922f644e58907132245748738633035629cc37d87f5004e1344125895901121bd20d5c967117e275443389d11afa272c4c8874719ca3e5c33886e3227216e46a481c8833b06740d4c36706d2282c17386731455067640589d510ce27245ec89cb13221afc0ce819983322a920ced15d02e9066e6e78ad2813b1a5c04e88648333133c43e911d0cae54f48d4887321ba18cc23f8c790bad063e7da8ce483132d342f541759cf605760ae839f265e18320b8c1df02c905a63f08b3703fe1f44931411184b604420aecb9b073901c63c2882d0c0e0e7c9974045808a01c41028b1929da1922074cfb51e0102264028ff11f6901c65888093008a01c454b880b13922f6419790d480e32a6c2128b1f0c9207aa022c09300e21afc0008b0b008a2c6454c8aaf1586202c4e889c913aa35f45ec886701122bfc28686571f66378c0748a4b2b4e008c0ca8877110246a45b288bb07be121c0bf95470612130c05140e98a1a3ecc9328759154e5384768811f0fbe1a448d44089800201145618b0b155e202c4e48bd9139631044c88a9916321afc41080891496569c011838f0e8e195c7d9819510e6378c59f4089800201145618aaf1016272c4c890d700ba499489f875903723e5a022cb1116160114038800115822ab42868a97101627245ec8d370d221eac4e88d7d20b2022452440c19c1a2afc51f86df2b4e203469389cb13a227240e381bf133a35f45ec80e6808b2c2c060804501d22c420a3c80d0596065461f89d113921a4c6be8bd908da3cbc6f18b5481d303a43d5880b0cae27444e48d7d17b234dc93286930d221d6455387df023e46a454b40e98f560ffc0008a8d17be296c6c18a2106ce203416589d11afa1f7c071c75924c901161ff8001008a2c1c5658ab701c61b7c1a18c62808b2c2c03880010f56051c0228a8b155605745ef8a5901d20d9c0b0c69f0516287a022c0011016272c4e4899117b2415c86a8045083e055688384e2828f1eac0008e0d157e2a345ef8a5b01d20d9c1b48a2105162802074c6df07fe203469389c903722f6418b86410d4503062868071a65a01c2044cd3721aa05543d58160810b0214932407187461afc00088210126202c4e5899101820ffca118ac115fa03a40dc8317227e4994905807106ea0222074c6f71a5e0572060c0931016272c4c883992b4e038c4e48bd9188205a40a380c101d220147d086df0cae1a346158a99121622847bb887281d3202c4e48bd913a235f44e5899d132203a4780815d1a5e0c0c86b41479016272c4c883992b4e051c36f8a99155e2c4c56180230e8d05a6049880b139626441cc95a701c627245ec89d11afa2a5457f8aab15a22c0455f879320b2373c61581619bc6008c09a8b64828f202c4e48bd913a235f44e5899d1882264407484cb02ba12e469782770ae61bccafb40e98dee071c0df80e901ce2abc6728ac281cf34dc86a87ab2406055407340e9a0422b12071c2e911cd03065618ac517d62ae2044d5e1010e3e1a038c3ff105a1d64000880b13aa219c4e48bd913a235f417f804500e220147d086df16322a64557852f16262b0c53390d705ae2d5c19590e121ce177c5bd809b1d9101c6000880b13922f6402283ff105a1d644e589910dea1bdc17481b90d5e))) (q (q (ReplayFast.packedGroup 6 0x143c6758691129e0b24849404b96222a5ca708bdf14c90126049800f004a01b405c80490232569c3c2834301f21314025802d0b9e139c9a685812262155c663833f072a57e208cc0932b4e03e434d8a9706ce2d4490040f9a6b6152c6c140b98092009400780b90f0a02949328a2b1d8e58e40cb40b981260124036802505ce02161a183ff02460c6418b84c500fa13cc0ec837d04ca002c04240498126012458840a58f0a1c6c6ef82708093029402480a5004a03e43c2800f105a02e41e58fe1015220344e589c91882241c5ec8f6f023e04640ae8a712366364438d812882bb4014406411f906629244348a7e814b009407c8785001e144c35f807124ca02b43d4815d101a27245ec91a3106e2a3c20f811f1c7e1c6c052802d04e105768ac8ad681f303e49d1880e82470ffc6c1411f828e288a07cd32d004901b6012800f00da0d2c06d8337069901b603680928173173c27380f880db2c445f9806d08d230040128b27001e334c74487a90cee41e43c287510e9e20b41cf83b704fe3f84018839d094204ec09b9511036605b437f80b90a5614b4168406d80da2c42056c7850ea212841718bc480db2a5c593802500e20e8c007851300da2b4c407868d139627244b0894d17b230ac6e788391bc6057a036d30d17e60912012c093152e01b4012836706d202b408f8a0a815b191c036ca97162201b40128b0b101a27245ec95a3000220344e48bd90f6229fc56095750a1a3ecc056411f851628aa056c1a90bd901b658880250a1a003c0008b0b0a261afc0368afd101a27245ec8de3032a3ecc4408b3f0a26047c41a8837083e05545608321126a232440689cb188217ec28180ac823f20344e48bd91f6627446be85130d7e2b0432d8122815b29240c7815d1f6a28ac6c4828b0de2551c505406d8bf62bf4000880d13922f64a8d957d101a272c0ca89c917b2378c7d98881126a2cfc4ea886716ae310456088330a0629940368a4905d6270c0c78f7719ee49bc0568fb5011e1652036c195101a27245ec8de31f660bfc59f88bf101a27446be89cb1322196c0b440259622024c012932315fa2a5c012806d001e2b4c40589c917b20004560880b13a235f44e589910a261afc6e78f6f0d1a1a5458587b30bda22fc0cd835d05ce0d9c1b4835102d228ac5058a65023e54f41af8b4d097e05da0cdc5ed117e1a543d9887d1066202c4ea886713a235f44e5899121ce18cc0ce816990fa253c319819b09a215ac0b486fc83132d347a0818882d31bd437180c080c711b40314025804a024a091c7b30f6221f4091415d86b207144e589d11386234c0fb9064804b2a5c57e815d015205a4585880b139627444e48d7d004a2b4a0c7c9bd0146132431f84b0804b003c28986bf004905de2e780f9873e1602012cbd9232e30ac6f1887d1102253c07c80252a7a16fc26487dd0dda26f40518a4882bb05a4036800116a2057441b841f085a063c84c4169961605a40548afd101627245ec87b30f622b4c52482e71016373c0ce89cb10fa18cc62086f282d32bf458580a900da057400785130d7e49940008b4d16a2047c1ff87b30f623ecc43e816906860da41a8831900fa27e40bb841f09c505a640689d11afa048e32b812282bb0ffc932815d1c821d2408783c682bb49943c6815c81c721a46bb406d80da2c42060c7a31a920b240e4406d80da4ecc049406d9622118c000800f00da0e8c2898b0b012603045848afd152e1afcae894e1106e378c21895a71f2646d462284d116a901b6071806d1616024ca118169161105d6000841f02aa14ba0b4cafd07fe05a486a89ed1326218437b880d03724fb20b4c001083e0554a45406d801e1afc000816902ea06ac0368b19163e1d6c58341ab897a2b5a036c1691042000435f800f02ea024c84295a70972132c28981ab1e36024c40789c917b227446be89cb18822bfc3c987610ebe465c6158de316ca2cfc43e81311eee01b445f894f06260bbc2df8f2f039506ae049880f139627245ec8c4116262c043b387650de633acafb868d0ad905d6289809316222b4c5858afd152e06ac40589d1139235f45ec87df0fba465c161856b2b4e05d2073d24b1f4e069407340c181822b0a0d5c4af1f72569c0cec80b13962644620838f13922f645f387b30f62270c6e785ed110221f438f806d00ca1d0a0b4c09324ca2c440078a970a262c2c56994e108d61d6435f8169083e10c421791d9050200c42b2880b13a235f43ee87df08ee05d62c38b5482d3538435f880b13a227246be8bd90fba1f7c8cb90e90ad60b0c5aa4123929e0672056cbd916ae30cc6f18fb30c2249ba022c99117ce26f4a918bac801f003c04940238b7215cc3f2401586a234aa007cb11152e00542138a7f015a01140078785002a107c585807102ea05a4216842f08621afc0008a5b14b2202c4e48bd9106a1a4443b8b3f10fa22ec932880b13aa219c4e88d7d0cae0d2c5f0802319d646a42d783df024505d63d48eb1166d02b6022800f002a109c585880b139627444e489d5129a35f45ec8c8510ce02b453f416184120592056c0010f0a10bc21384310d7e01c405691a3106a2a9455c86910cae21dc59f88bb178a49941e58a412b4e008c8d485af0247121caea8994815b01c43c2841f0e5e1ea43d885ed1d62250c5e2932f0aca02b456980431e4d) (ReplayFast.packedGroup 6 0x1ea40868ac11016272c4e889c9132226746be86fb0cae01243ee807f15323e9c82b8d0123ae0bec26485470b3101fe3ef810d0cae0bfc69d82c900fe196caa0407fa8461bda024c10d16261b7c32d82f8802b003c63b951314fe04340248a9516022bfc531911506a20bcc40789cb1392275448382291e862d5c43380151f2201a6179807f131203f41d84049aa2629fc0248a990ee2295a024c00f021a012463b951314fe209c3ac86bf05fe196c32b806910561a941e580ad05360b5c36f880b0952272c4e889c90f5a26446be90571a02132406040ad901e272c4e889c913aa26440568d7d16ae321443380dd14ce447c56a898908fe1a3c2c392ec81bb203c4e589d510ce272437d8c85129a241c4c886df1f4e052468084a905f6449c26488512279030637d86df249615d445e894f0b7e0302056cb1314d21b7ca7c4069801e04340248c772a2629fc41382ff0cb6195c8ca882b005e15f41e5843d0db205bc034829b05ae0d3406d924b01ca06e493a4069901e27244ea86fb10ce12042438247223e0b2c1649541249501260008ac314b62afca89877114fd003e000800f0e72024c54b8b1101ba012405695730152037402480ad00d2569c40789cb139231044838bd9149229fc1e680e320e101a606e804900d202b40078a7f02320d9c1b48a2b14160d7ca2d839f0efe04041578e4702c63b8a08cc80f13922f6415f4101abae00b40c440ad8efe016405680f9873e181a056d32f0b5501a658880490e5e03743ea800f00d2300454b80ad15e101a602480dd00d2569c40789c917b2522c3bf88370f52498c1ce4069952e003c06e87d5009201a46008af10e5e02b65328a7f10160d441798f4f13921a2404acbd916ae02b2034c77f24c9012604980490152193c080404996121434024800f2b4101262868b1101f201240078af1152e2b4c19086e50dce20140549419023e569c524880f10ca272c4e48c4117b230ac6e790f3012a3d1c6c983df24710126588811901f202a402480692b4e203c4e589c9120e2f64669873b152e29242aa8e8280d3300406e878f001e31ec1a6880f139627244838bd919a630cc3db873b15e22a5c7418a7f247a01a208ccb11001e012406e878f015203e493295a7101e275443389c916ae2f644e58c41100a2bc4a8d8a65152e2924a45923d0d0e42fc08c40f99622143407c83210152003c09095a7152e203c4e58be7139232145ec941915e243cc41a923d15a6231c52487b5167625840268d93167e0bbc03590f68243047c0079466823f0374024878f24c903e65888a97001e2bc407c95a7101e27245ec951b0d121a1c0548a65101e275443389c917b2272c620842d106e29243db82eb023344ec7a340f99016012406e878f14ca272c4de82f324ca29fa024c0490125039e2c4831a80932c4454b880b15fa003c4e48bd901ce000406e87d528462b0408c8f6f15e22c244e989830cca27245ec89cb13220c8441c8835247a107c888804902aa03e4524404997b220d43da923d21e61994642899115a601244634119985a202a024c9bd0cc201340248d9319ca05ec2e086c881cf003c798850d01cd03e668380f881cf003ca0c40dd8126039c7948a970002003c58881192b4e2bc440689cb13922f645608a491616037457e41199b82039e049880b152e27245ec80e7162253846bb932d14fd04060078af081cf202c54b89c917b2272c4ce800f162253846bb8b0b01ce2bc40808119150104060078b1129c2272c58580e715e227245ec80a917d2040457f86ad02ea0374525410193922f644e5923d1bc6438c59f894315fa26744c881011a01039e0078b11161627245ec89d11afa53840738b09106e346c2ce81ab08ee1f7a073c9c917b235dc4e88d7d139626745798aef14aa04d40734119a1c61eac86a81191aee334c20f95a706d2441c4fd4119a47a378c59f89430f5634dc86a8d770cfa53cc11f810199f208c206ec99118820e3c6f1923d21c63d1a024c6830ece0484675400f8126003c9138048810b0bb41e684c119d901260248b1080970bc481295230df101260078be5152e012c04280010092037456040fb95a60a2c50540dd96120b9c57e957501ba29fa07cc7cd19d50216025880b001e31dc04289c917b23dbc33b839d104e20ac0068c3d026e04ec157855f0ac5037640889c917b23ecc32b881113921bec5ec8c33106e275443389cb13221b7c3db91111e02220459f82fb10aa0f44264847f2a7a3a1c1398cea81732f645ab8fb3015b42fc99240a58f52105455640859b8e1e52036cac30dbe2afa025d1c5001d012663b800e804b1a347a7400f81260124012800f1042012c03680850c8a524459b882d0aa24d32042c06d00962c4454b957514562e3c356406d80da012c0248025001e03e408087850a5101b60128f2900d901c6560955f149101b60258c0100e201b406e8b1080e33004588834d17b501b600780250096300419b80db10e1012e0248025001e012c3c29265015a3a0403694610fc21f42036c0a500e23aec997840309ce03ec004931280970094025806d0172021476340b980da0124007850d0a261afc58894e116162a5c0a38a2a80db0094024800f00961434289800102460a2c58886bf29c22c2c54b8ac1161229245058ce313a227246be8bd90cb6195c69b8de30426)) (q (ReplayFast.packedGroup 6 0x53c86f405f82522924584880d0602272a002cb110252292440689cb181e264462081750e5e1afc02285ef000a2f1c5858a2b0eda07148858163200633ac0ca806502d500160228005152e017c515412d9c8e1fec3fe85cd19b9001623987d50bde28ac821812d000905de7f9803082eb04a4524940d2846203484789cb060228b2032c941101a272c4c889c917b22744469894d038a423cae9916f100a41dc032887c82df1a3484b868d234645744e1863d21e645a42f6848b18fd05b634689cb1392303c5ec865f215a209461485a3121505ae40689cb181e42b432f89d11afa26440ca8ce70eda197443c887310ea23944a8892f0b7e37647de87e5038a0b320b4cc8517b21a348d18c2b226a43cc66d415d990a2f640ae863d22b9011e7d98168800b197c40689cb132219746078bc710ea24bc43c88e5119633ac4398b4513922d5c5ec89d111a6253462081c5211e0014ae99077207a31bc59f80470d22164461f4169a222366c109412d8ef220344e5865f0eee21e44728875125e232c4e48bd913a2234c6208991038a00144118bfc800b0714ae982cf042207dc002812d0dc63a9c26986f882c704bc0988312824b064402b402782621db40aa88050dbe1b8c0a98149115a236448789670cde009c12583ed086e049477e415f8eda20344e58c0f104a04c44e48bd9032a3fe4329865d02be43c46758de31f6621f20afc80d13a2234c6be89cb132209d416386fd0fca085c28c892c82bb2f640a791112345055609886f71b5209d4801414f990a2f648ae91a3226a44841528cda808b01140494149967e17b46228fbc808b2b040228fc5025101160228ac080cb0a0c2a680470d26190a022cafd00ca011452481292be62c2a025cda30f9d011657e8045149205240258afc829329241a5906b06c6282c3178193051608e4735801b11ba023402e827d12b213dc25f85370b96173c02081fd006204f43804135901e27446be89c918563c746488118808b0114524407f80022be45928bd91c66509c2f38ada80cb2b0409480651f89012e40789cb181e31040948bc7009601fc09a404b901e272c402804a80ff1b8c370866b00fd051e666828b0041047e17083790d7608ca032c065012503ee00082ed0a3d012e4c88be7181e270c4de8bc70cda012a032c065158101ae1f5900080cb01940868659025101960328afc80b3043c721805880cb2924035804582522ab4267880b0cda435c4e5866b00ca303c106804480d72924035814702522c440a4880d10c2047c2fd80bf145603ec5328fd104da2a5a0a3ca4900d605240a381288293569c83593cb1bca10e40b595e2828f051c58841359022272c4e18134828f20344e589c910c2303c5e3811f0c5e17545158ad30e42006c3358c2b0a7a3d4c4428a9680d72924094828d1016272c6078bc700d6282a09ac80b1396303c5e3866d1e020bc481289c723e904a60008b0e8247200c17088850eb2390c3d48e4703061452090d00d1f55047e0e28efb139626446078c4113862f1c336910b1b1233ac81289028233203c4e48c8517b244d4278405787ee015a035c80f139631045f3806b0be6105c59d866d05de0bc481240d5812e45a2056d06b1491015634387b5187d0006000879700a902a60c58451093d015e7d2849c80ab024c0008c6700aa02b452480a90232015c53f82ed01aa508c8358b3a81ab0004056811901aa2de491b40d5800232f422988450b5a03549e687cf1a8e0aac16a8d8d2aee3a7a06ac00106f2114c65e88450b5a326406a833a823300047708e1f1b5a508c1a58b3a82030e1c0c6807d01ed02c68ea80b0815702ac27640ff856a23f494240fd973a54aa074ca61035e281a072c2a914c9038e53e8a7519ca29ca06ecdff145502b602a80ac81830a841f740ad80023b845888afd1616202c4e589c917b226744c88b090f56492c680823121aa34dc5cc8fa703460a7413483a90b1d02a67708000810b203c4e48bd91c5a2d5c0a9843716923bf488e85ed013603a2034d4e1101627245ec871680ab1e6c000400f8aee0ff2000c093001e0004086864f0151000654b8af1001e02141908d5b0152003c0868001149201549968a7f05da20ac1e595a7101e0c244e589c91882241c4de8c850cb60c2c186814f034e0194034841f1c76211c33b8b090dca2b4c4288f050c010216054800f021a015441583cb265a00046d68a492b4e203c18489cb188226f432d830d00ca0154007882b079600049968dad1492569c40789cb18820c2c0d3810d14fe29942108069920e0ec407f83af1882203c4ea8867090211fc0bf8293116e235c4268f43010901560498a9715fa02a403480012b4e203c4e58055001e292408680ad001e00045248007054635141308b93137902b640789cb188226443278af5071e203c4e5865b132202b44e18f0105e2409439140ad900a203c4e58c410cae22844e186e100ff2d7c43f830e80d3024c00095a71022003c0008a4900aa356c1ad960714fd0156000800f1492569c0868055000e20444e589c913aa241c5ab8867128a36b44de8afd16161b8c3708a9714ca29fc1e6842100d234aa02ac0011492508cad380499022272495589ba800300040494015a6b6077c055805480033984054800f06a6370400788270eb231dc35f80012a2629fc00a86b915fa) (ReplayFast.packedGroup 6 0x2924578812901e6455406e80291622202c32980d90f525384033900e81bb07ac02240d993922f64a0c883480cf111c6ed825300ce1e1c275839f0b921602033c19919fd00a601482e700ce0374014926b0695019e01482e700ce00a406e8a4901b241ac04940d980520d2c1a18453000e016c1708e9f093e066c09d838880cf03745248007021a00a4a1180d92b4e072403380fb2011036604980dd00520d2c229800700b629241a1836320d60b8474f83cb033606f406c8189141a089c50440d985c21a1465e844129ca036206ec09314920374014836320d6569c50582e100520d2caf181931ff605342e68715008a189436e40dd81262924014836314160374014906b2b4e0d2c0d781e901eb04a4079c1db10150376014906b06c60374ad3834b008a03d40798a0a81eb2c4440589cb025203d457e940d28460c1207ac72f101627243ea8ad3155a053c82140f38e4203ca06ec09300520d0c09195a7069605dc06e82e1015203d438a8311023e007cb128e5316c6010401885cd1f01047e2ea8615100604fc08f870504f505de0c281468247024c2868123031a194c52241238052048c146415d83f61b2a09fc5090a163fec4d341238052569c1a5915502460a2c96f412380520d2c145906a81eb177402240c9838e0432014c093025203240148a490196079a064c129096600a2063c79f02ed018684c91a3169229da014c0930052018410281810252292458887d5152e0f8c5698aad101e27744e4865f02d205742f24061962229240fb802903fe060410281290192314409481cf0ab220344e58c0f0cbe27245ec80210faa031c0ee855903161df40f1806119d1031e0c580f50c96031c09f40c9805204a462880290302081409481f703fe073c06481cf0faa203c4e589c9181e2f6432f812303bb2b4c5568b0902ba56fc10341238efa391c0f181230e9e19dc2a9856881930c4406482e1266a07740c895e503e50776188879f0062077410f41f385c21c5418880410712173472d8f8080c3112c0c585d30fe24cd4030849b19fe07ca102c129005206eea228c508247391c0208fa505b204943cf8122830304a40ff81cf0052041e1a28c5081bf30ac7a9402981262c4452490430052037c286812916122a5c5608ad307c619ac40789dd139221843b58c2b1ade3c5a06fc02903ee01640948a97101e218478b841f0409015e2ea80de805307dc1d1904303fe1afc0e786eb08e608c402b8129161228ac560821715a619ac40789cb13a227244e989d517ce303c4ce88d317b2321461588a70cda56fc89a887319d600a427888b9115644440e889310302041c41b8a65053a086c0108aad045a574c50581bb047e023437488831099086e289826d141633c45d184d50dca1d1210bc129158208c458484730d7e085c10d8aad141620344e589c913a619b46078bd9114e19acadf8220847f111c0c9837b229a4924076924d093508c63be80590c123e941024221845a21cc45c908884370ee40c986190dad07de0fb809284171c4c2ea820b03160efc36c421787725252109c88708fd06c61df8e4680af0b84188933503621e7c0c8855f00ad08362af8ffb093d082e3be812c840f197467541ff83fe2bc2102d313073907fe0f58ac10cc604a20fec6530a19010e53a8663008507de5248a7f07aa04a20f1c77d106a078c41c41ed87d227720f1d363083e1ea43ce806103c63a841fb83c283d7116c09440c98e2a1df406441e9888e0de438a85a70191079e40681db939600cc53f41d38eb2180a09fc1930c964cd4018831527be04fa07ac4470326192c1bd80f4818718842ea80c32a2a09b48e08191003a10042d48e431ce2074a0ebc4470781074e31091c10baa030ca8a826d1d2e0644723801d066656da0e8d111242621f20e7c0050125000600084c68393000415641c78002123202dc00100b501e6000807880a3000402841c580022eca0dfc00117c506f6000841a836f00043b141b580020e320d9c001229106be00093fc835700049fd41a98002509a0d3c00103ad068e0009566833b0004291419b80024f620cbc001162d06560008a6c831f000454f418d800229420c4c0011425060e0008ac882ff000458e417580022be20b5c0011649058e0008ab4820b000456d40a38002106202fc001160901260008a3280870004543400595fa0004002836102522c44022800514921774578941915a6203c4e589c9181e2f643348667178e43cc01acc8517b244d4ad74005800a29240008b0f006a2c2c4068ce713962a5c18090bb161100d65fb8001000e508c587803314fe0ac40244005808a00140948035149200042f786bf101a272c4c88301006629fc6078bc713922f644e88d7d04122c2c5888b0919ce1db454b88250262017c801815527ce15947de87e50f5206f44b988e107420edc83b8fa51d62010a02fcb0b101a272c5888ce7006627246428bd90d7e17bc0ca816b02de437a01ac05f02522c445fb80452086292454b87d5181e2f1c5a287770cbe216c4588105135621d44398c4107c646dc6828033129a20344e489d510c22f644338f17233610bc4de8b6505e2028c348880d187e272401a8bd90206242c2a2864282471ffc29285d304b2098a032c779104a09d437b405f808a410c0948b1100be0014022872f0faa20344e48123155a)))) (q (q (q (ReplayFast.packedGroup 6 0x481c8ae87772005021621390e4804b04a457e8b1101b2029c01280e101b2029c53f8a6515a62b0404e82f3086e203c3318b3b010a272436f809481c303640539043004b29fc532802515a502ce0598a5c81bf203c06ec9c917b25064a9640d995fa00140538a7f16222b4c06c8ac1101e19ac33189cb13922bc46078bd918562ee433680ad1e3204642ed8839106e0a443db8b0b0cee2c2411286d30db209bc7c0818b094a010206cd043000a2b4c1b8880d139627247fc923302d102ce21b82f317b22d5c74290bf186602ca060c00505c202f477280288167054c34c40a7823e04a2038c3d3101a272c4e489d521ca19ac6078bd910ce2ee48388d7723360a6423f406b9582011632c850c806700141128371015200a63ac95db2819004617f8005812604a40598129008a29240388a6505d6029c1f18033002200140868029166a19745fe8d7300d6272c32981b900ba303c5788b4520661d6459d870902c204fa038c09300e204a2059d241008901c60229241025201140198a492b4e00140f3803300b6117408685e1107a40ac6fb93130f8e06dc09b83fd022d01160498b11008a00cc00881291492029c5328c351fa10116588812900660b9c0598a49008a203452480dd0066272c4e48861181e42b454b8ac115a619ac06f4045816600cc06e8045101a272c4e889c913aa21846078d7d17b2219c8568a97158228ac81c83e3233619ac07d82cb1ade17b4acf4045901a082406e80b3008a1bac01989cb181e31048568a9715820f8c335866d051601c443a8a0b05de23040e5811a816704a452485ef03fe1afc01995a70bba02cc05383e301ba20344e589d5181e219c8568b450ae62b4c8fe816d0c3d02ce2ee80332b4e00143758029041220344e589c913aa21846078bd910ce029c1f18b45233615cc81c842f161642b456991e7167e2d9445f806b235647ba053c033152d026e90a8de314ad01e622d92bc806700cc04940678f0e03e2025c43b22e900de40989d3114e274446989cb181e012c01b812b025e0e0a01bc9c917b230a4009803700ce21cc4e48bd913a2234c2f68b3f106e305c0604067901e274c45386970241018e56b8a0f01aa29a2025c775058e209413a8ea6806f16e42b780b2806b194c80b40338252019c01480350696292483583631416064c0198b110d66114c6c68e650096443a019c067006a0d2c524906b06c6282c1458ad3064203742398029006e0f5c556880b139627444e48c0f006635f45ec8c8523ce29fc22380630d1a457403bd0f30ef5018e07a813b16123b4435693e920b2389c34b8c17122900de033803506962924835836314160a2c56980dd08e6011457e876d006e0e8c8218063155a202c2da89cb13922f64642816e80c7111c312828b15a6064c52480291cd6006c46e80a7047203646078301104a2c241e58df72732002c03b403781e6292201aca4901c20e8c00280dd00ce1afc2398029023e2b4c08a8035162201e453282eb029a203451589cb13a227240e0894d137a35f44698b57190a19740358873029e1a3c01b868b16ca018c36682c10a2608443ef81650ae100de347885b122e22c443a8a2b05d605dc01b84432bea0ca404d81ef02063d64321417790e628ac1758b6500c61b34160889d212e084404d8fdc829f1ea4427414d80ce00140708035162201e4532844d022a047c06e820905d62b4c406865d167601ac4e589c9181e2d5c64290ad10e604fc1e583d91416558404b8e5722062274475413f86922ff201ac115023e2b4c3468c3f022a047c56980dd0f6620344e589c9181e1974856865f0069045608f8ad301ba23c408a8a6505d601ac09f880d145627240e081f117b230a46e8814f16c904fe03380dd000a045453282eb00d623c408f8ad301c200a409f8c3f0d2e1a540a6814f16ca1dd40f6414f8cd60e9a0a6cbf3242904fe17588f115a6538407a8a0b19c627245ab8b7b083e04ea08ac8f101c2043408f8ad30746037423980290642111c09d880d13a227246be8bd9187e30a441b869718fe0a5c14887df27d21d64584860928ca01041cf811519fd04ee3d494e11d620e72031cb3f0582018a091c44d1c75047e0dd850c81f742b433594ac80f31acc03c40f587220fd47fe83f70b610366346808d12c627ac30288f509ee51c4199800b19fd02b634b843b1071019e0948af1064e29245788b11015a019c79e880f139627246078bd90cd203ec06e406795e20c9c52480ad051a2c4406c8af10052203c4e48bd907aa31b40028ad3283229fca85866318ca1ea40338ac081b307f457840ad82522bc406c80ad064e03d208bc413006103d65888af114920a9c06e8a6514560bac40681f100d627240e08bd91c66438c07a40ad81b202b45248123023e29ec08b8a268247114c1bd805b22aa4a1c1f88db304022da4758411f81b202b4524906b08a604341bd811f101e272c4e48033190a3c2453b411f88a63d7a056c0d9015a2bc4588811f201e00a48aa880f13922f64329800515a65064a858c650f52019a08fd44d01b304a457883270252292457880d900522c441a58b0b101e272c607866913922f6407dd0ad21c6299490a8e3301eb199c5b240dd80522c2a06cc39101b20434524845324b203d402d92b926e636cc6638b690082156c3a7883d008a2b0432c864481b3) (ReplayFast.packedGroup 6 0x3b600283870216064c16c82df0abe126c0208167077e03b4137807d281104561748e8c82131cc4002410789f60012075cacb01d629d207ecb110ca629ec7fc8af481f70014b0f839c81d73fe456240cf838a196483440c583160efc14440b7838643c2045c1090ca62a4a012c025025101c6002837108a64a5462d80e108ce022c8fd853b19be02a40ef88fd09ce4be401f82b70a224b1c4244025804a033a027c00503260e1c229846719bd00960128071009e06d2012c005002201c402780fb101a274446989cb181e03143758025021a1b14075865d0bba29fc85780b70cbe21d454b8a0b155a17a451588c1039a004c0d08d42816f00140ef935b016e06ac09c40fb818a013c4068a7f000a13a43df87591396303c75440d9800a18940408ff70bf2067425b84ee818b01c4027880d1396303c5858a7f15fa14cc54b40b7800a0dcc17b40a5800a036462d80e101f614ea027c04f014a01c4012810d016e0314047880d139627246078b57190a2c2c32e8a7f215e17745058a6515a643641799179012e1a2c44e865f16c903160028025014a013c85d8071016e049c086880d139627246078b57190a2c2c32e8a7f215e282c2ee8ad322f2299458482f31c4e08a47a183dd04f102de002837108a6316c36280e108ce14ec24c84eb079603ec05b89e1104a1d64063404f8022009403880a501fa11cc2f786bf021a20344e589d11392274c4c88c0f1afa2d5c453804f1616197453f90af011e2bf45058a65155a1db417988250cbe21cc43a88b91e06224c3168e3500e6004c2eb885322d9023e002862501020e1c0c980c501ed013e0028071101a272c4c88c0f004a029407e85ef021a144c09380eb0cba29fc8578afd141629943b682f3104a197c1e5883d19d621d40cf892f1bb22cec0dc86e120ee0c74783808f00ba013a07ec00506e2114c6ad846709320f2c07c40fb8b9e188430586d281f3388c40640eb80e22c2a06cc00509d2020439a40c9a52a316c0028081066a51ca042c0eb0ca62bd4549853315dd01c60388128802f17543178dbb002d01c6038802501920364052881113922d5c04280f913bd021606480d901f620444e48c8513a224f40128007014a1afc04286eb0faa043406785ef14fe2c245158a0b15a62ab43f580130cba197c439887512a224bc8c18e3709ae170c345909681f702940428345019d03e600290d304a903662ee80cfa4820092064c071004a001c05f80a50d7e03245848025021a29fc54b8a65292620343f583d305e64394891865d0976088a064c005004a021408686c518a102e6362800481674f2400240ad800a0dd404540a581920092038c005010a12b42398025021a29fc51580711416029435f926b14ca0bcc0568aad1a82004c4e489d316ae321445386591582177456991ad21b2025c8bc84330d16033a056c10702190296259802480e3043432c8071158102160428025000e503465a8a7e812b001453e923315010216012800716122bf453f810d18da49ac53282f31e95018603290f0804b04a45888025012a0212012cb11010a01840128c0114fe2a5c53282f307a60294584880f13ba1fac430865d046d02963ea872f01722f2a012c08500c2009453f8c51000a2a5c3f48a2b230a437a042cb112086018453f8a972aea2b041e9850d15a6203c3359123139627244ea8085120e2f6443380ad042501860948b11014a018404aca7f012a203201ec00509d61e1c3df402d805a00f2052ca7f023e018405286bf01b2410c40689cb1392303c5ec80b3158203d60568c2b0bb62c2a06cc005004a0dc482180d9080e401c947839c81b300140128a7f023e018405290430a76159440689cb13a227246078d7d000200f606c839f007a3ff4a32403d807a0ef491182ae80032f645858ac118ca1ab4857866d1e3230ac0009202818f001460d81710e19029608f8a7f101e27245ec93f3086e03f46368005023e203c4e48bd900c200941b880e10a76166c7fe80d9073e1d3c9bd8e811cfe505c1574061823e02940308c50803b00141128371095a1c4c07a801d018e00b42038531223213747fd85070a71031e00284ad01ea007438982250f3e14ec20a855d09ce0b6429c906f0fa501860028025101a27245ec80a700c21ea406384070106037e904883c818f001406f84eb018e1c0c2fb8ba881bf00143cf87be814f00141b88ead0f3e1b1c29d40a5800a009408f8a7f101a27245ec80f901be1afc05980a520862b043368c2b01f604543be802d0056029c9a6839c822b00143cf839d001a4d34a4684ed0af61d3c0d8826e81f719ac0568b0901f61fac3db84f0814b047c07c8a7f101a272406f86bf01662f640128513068a082c2ea8ac10cda19ac61580fb0f52029433a879f05b206447c085bb011103ee41b8b491e321fac53340df823e037c07cc005101a27245ec811f004a03ec112904302061e7c07c826f0cee0ef41df88351ff601043d482d90ac20acc15d4103800a0dc401681912232157c7fd40fba0864af207cc00506e21c4c126839c81eb00141b887130a9103ce00288c5028d038600283710056101caf88d830f8103660178ffd073e0972053d48d042a13b204acff9161501c60028387107500960948b1115fa00940538a7f152e55d456983d3101a01c44e589c9010a1b0c6078bd91772)) (q (ReplayFast.packedGroup 6 0x1200ec129003a4904000404f8142000200ec01d018d012e00290c9246234a200ec005000200941a18c5b003a012c6d5804f025101465a98050809f000400e800502b6114c25986b308ce118c92f8e9e803b00040028c5b015e013c046810d1016272464284b300a100060128001003a0312021c0bd15190076012800100520094000801d01c5007e6c181ab033a02ac386401d8096007453f8ac105160252000c0050002010c012801f016a0d0c06e928f003a0394037813f10163fe41ce40b5804a27ec1b58a1a813f555c5104001800a007c00e8001024e008401280ed0fe603740218343016a0594070809f000a064c183824d0c3204040788ffd2321038600f8001004a03b453f80430236202c0fe810280030004094402b877a0eb4157400181ba00ac070804301e60002015c0050a7600ac85e40e1800a0374021801f003a00941a18b1101c214ec017856501ce504440589c917b203ac0d1859b1ffa3fe430940eb803e007401f858305ca2c4402180250686202c4e589c9181e2f649f9841f09320f2c8648775034610ec78c85db0cd22af2073c0051e764a14057912b070203fc293841f04760c5c273811d07961c3433b81d281bb007c01280dd02410396507836b145d037600280e50086007c00e802514fe2b0406e8ad301e617c40768a65155a0d5407a40e5835e010e00f80250242007c01283430086008407280050326359a072c129003a202c07e904280870af4002401f804a007c09480e5003e03ac0218b11013f007440589cb13922f646078a7f16162b4c5608a65013e38b46e88c2910f9010e0128043003e03ac08b834301ce2c4405ac01d29c2202c56089cb13a227246078d7d17b254ac35691c70cd6541c3ae8e2714fe480c05a40e7800a18640ef8193026e1e1c386857b09c21b540738b6304ae050209bc005174e49c208bc00501d6007c104801d004a03945608075155a04a407ac66d0022202c4e5899116162bf433584cf0eda175c86440eb803e031e01280e5005b0b6c002401f8252001407a80c7003e360c5d380430003159400e880b139627444e480eb181e35f40168b11000229fa07ac0c7003a143440580eb0251031e002801f1b062e9c20383cb003a47e427580c70eb24324094401f80860074012834314fe03d40258ac1003e025604a8ad2803f00141bb8117026e055c00f834f166d03d600280f305b62b4c06ecac1012b202c4e589c9181e2c440948bd901e9010e0128043012a0392021c04301ba0074405812901fa1432021c00500861fe40d7404395e2010c094410382361fcc07689c92b1a2f641aa907c81db01241aa819480df01241b58188803b0074037802501c7191c54b40cd831e0d440ca406f803a01bc01280c594560d9c54b40bd86ce2882037c129003a009401480c5017a00740128343017e02cc008880b13962f9c4e48bd9120e303c53f8b1115fa2b045698a972aea0f4c6bb8bb90cd630ac3368dcf16ca1bec037829f22f50316012801d051600a2060ca0906d22a5205ec005004a007416d80288153063c1b38048812b04a402592bc8113038c655404b800a00941a1867a80533b7c54b401d82520014012807900520074044804b1d55022600e8c51000a0224014811f004a04fc40589c9139600743ea8343014e02f4919816915a502260028079003a012e30e8c50803b0014014811f00f200941a1801d1d561fcc0938193004200ccae2849f174e107c2e985a08067001430e82d9009603b480c826e803b0014014811f00f200941a182250206022409f801d101627245ec9043015200cc3cf87ff0f5237d41374033800a08940a18033027500760128029068601e4044811f003a410c0548095017b28a41b58a0881530014044810305b20b7c0258031051203142498041075a354415740958022410c40589cb132227246078be7004a0d0c01980a9104a04c41e58ac1093219ac2278ffb00960334a118095145601944de86fb06d60bec0374089800a08940c992490db2012e1de80888053009402580e5000a00a408f80790c3a578c20f8b111f5619643468ab88053001402584ad05c201e40128343028e46ec01480bd0baa1c8409d880a817b001403c84ad028e00a4012804b05c20d0c00f880b017a272c4c88c0f104a0f2c5ff8635031652842388c4d057208cc11a81b92846543a014c00505c21d64401801f017a03041df8028828f001402584ad05c2047c03c80250686049c30e95e30c2e107c1e58ba70ba609bc33b83bf00521162025c11f00f2051c5888c51000a12b41708033044a469c2b28a7f1016272c4e48c0f17b2209432f804b07960f6c6758bff0c6a107c41b915d0f52444411a8ad4828f01e40128343029a051c07d413b939627246078bd9104a0f2c09d414d800a12b417080330d7e17bc8d3880b0aca272c60788250d6a0f6c53f414785c2064c106413f946a0dac50a413b9002486c24c4137800a0dbc653412ba846102456040dd96220374405412194160dac5154043802208241908473004a0d0c05f836d1202202c4e58c0f0242010c334866710e62ee457e41218cf6001208dca2706aa298208cc653144e0dac5034117800a584c1ab40df800a020406f40eb8cb203aa031c063163d038ea068991181e20946d280e307a62a2c54a83a51519038e53e86df01c5) (ReplayFast.packedGroup 6 0x44847014025957e01b40aa401d800a000401382db0049006e000801d00565034a118721003618bc2ea853f097e37ba015c0050e420e2c00d82dd28d600c428680590056015a012d40d1016272c4c8812a803b082400e8025005a2c440118011281a00041d1880b2192272c4e48991181e2d5c02183e707ca500cac681b306a210b417a86df23e236a4aa04027873a008600280590041009600e802d003e503440589cb1322500cab781b30dbe4cc200fc001073a238c002401d96220014008801d002a0b6c104801f1016272c4e48991181e2d5c011940d0cc6500c336866b2b1a06cc549924f06a210b417a954123e1008e002800100b20e74010c25b240a473c3c0861a803f001416d8ac0803b0014390801b069e0e7200ac129000a00047228c51000a005400085970739005600280011c8a0e1c00a801d004e0094024805f02fe060c0b5801f0046064c1dd80ed024e0654406802102c606fc4e589c90cae435ca9e899117b2017463c921501ee21cc30c85df0209008e002801f0002005400e8027004a39140c1864f02e9007e00280011c8a005400e8027004a060c02f8049003e0eec093880b037e272c4e889911afa24f40b1817f030631e435f80232a7a57da011c76f0b72083c011401f8002005400e8027004a017c0d389c9003e0654286807e804f00141c383f3021a301422690ed24ce090c18f849700fa061c27a4025800a005400e80011c8a00941dd802704a219640088a2115962afc04f815e804f2bf40028015003a000401283bb024e391423986bf004e202c4e58aad0cda00444c8866b099e11cc00083a316161db48648f97016e175a013cacb157e027c5628a5b101a1db44e589d11392264460789071afa2f645ab8825002248540134025800a005400e80011c8a11cc00f81271f8a004440589d11afa00041d18a21157e2a8c55e8ac508fa1db4333866921e2432200fc005070e0fcc22384990486075a00ec129000a01d400a80011c8a2b0410480f51559005e05d8b0a802b001400084730746005400e814b002e05ac02480ed06aa45541dd81050352069c7d589c917b232146158076802f0014000801d002a0e1c72283f3003e008400b81930776042c7db849b013e112c1da86590065007e0028011000239141f984730746049c1dd880b1396264460780352732016422b9423003e432200ec005000239141c383f308e602fc03a861715820074027816b00be06fc0ba880b139627244e9899117b2260c39c8025032e3a1c3b38d07091204143328f6322aa33ac45c819502fa38cc62381d0809f001400083f3070e185c7228075002f202c00b89ca802b00540944025800a00041f9850d00b201fc9cc8194802b00140008015029639141c383f3004a008440889cb13922f6400b819302163edc24d841f08960ed401990670cb2457455c4017981e264423980010746010c01a8016808700441cb94032ade04c485386df00ca13348784025800a000400a83871c8a0fcc2398127088e478c1dd80251bee390c18c913101ad0096008880d13962644607800107465034a1189dd003f500c6d4813100c1007600282e107e630142269542802f001400083f300b216aa00ac005000239141f983870c2e06ba000c005004a0d0c00e8017098a036c00081df26b6360c0d5813d01460a140ae8014803304e400240018086009400e8017000204340608019009e09443b6801e809f001400e8025002e1a02021c017003a00940c783690311007e00e800100de043200cc001000e5034012801d002e03040128017003a000400382c50dbe0d0c02540178002009400e8019002e043402180a8802f009400e8019166202e400b4019800a005c00e802503be1fe400c80cd03064d6c0d5843e8033001400b87f9003e006410e8000803f001400e801703be0cdc3fc801e80330074a0d8024802f0074000810d004a005c0548019008719640214019800a005c00c8025003a2cc40548001068602047128ff7131a075491780a326f20a1caf8804f0c4a036473286d0809f0074000810d10be021200cc025003a005c00c8043000208740544019800a009400b8001000e115c00e8b310152497c7fb4017803a009400c80cd002e00b40284017804a006400e8017019a0004003802d009d005e012801d00320334000810d002e0a6c0a8876d005a01be42f80ce802f00640008007002e0074000810d004a0334a06885f0115006600282db003204a4028c01d1016272c6078001021a01441284019800a0b6c00c8001000e04a4027c01d011100660948005003a0004027801905b6043440582511396303c028c0cf0cb21f12027c129000a000416d80a0803b00140008025068600740278eab252a01bc028926b00e205941268201056e4722038c0a500e101be0028001003a00940278eab08a601bc1a180510d66119c22b925f09310146012801d009e000403781190219013e002801d00020434012804f00a203b462d822b015a02340ba810522b624a44e981a680a30074000810d004a014404a8005003a000411584b280a300140278025068620ea027c005003a00040868025009e03b462d822b011a02bc028404f800a0074000810d004a023c027822b012b196404f404f809e023e002801d00020254093808f003a000404a8025021a194c08d40958192))) (q (q (ReplayFast.packedGroup 6 0x403089c917b20e746fb9205083e0f1441b87a9173500ae54b801514162bc4588817b247a236c62384f91bc62c2a00fc0630faa1cbc00a8005003e131440689c90bba009600e9042803f0054002800100363aac40689c9190a177400080170036178401280411c8e410c329801f0186050c096848f22ee1e0c065402580c202cc2258110803f00540748acf0d1a2bea00dc06103ae499c05a4005800a01440864005803e508ca068005041243245608131006619ac1f2802500362c1a012c01f000a009440589cb158200cc60789c917b22b4c6e78034803734a400d8f00803f00ac0028209002a009440589cb139227544c88b57190a219c0258a0b15a600a4560866d0cb219ac00f8a65012e164c54b806721920f9443a8ceb11823cfc48c8afc80cf00545059633104610b40b98b0a8097009439780010faa009c025880a80c731440114051800a3142019d423281a00041d1880b2192272c4c88c0f0cda19ac010402b802a0014560802b0cb203ea012c00500d50086052806515f9005e2248259017d001600b810d000a00941048015000200cca11805b1d22272c4e48991181e008457e4033802e00142ee80250412001c0848afd002a3a444e58991021a036c32f865d139232145ab8c0f00662b4c5058b0b152e29948bc921101dd00ce08680218cbe197437b8065015606944dd4017800a00941048017284600cca1180151d22272c4c88c0f104a04c457e8da900ca1bdc055819f1079005e00285dd004a082400a802114162b4c014880d219204c44e48c8520862a5c32e83e510ea33ac46088c90212299403180d5002e2c1a010c72f000a177400a87d520860084748804b803a2722010d0430002028c012802118da43241e5806d00ee035c721803109be155c3e44033804200b60258afc804b02eca068145002a00940028028804b410ca06872f101a27242ee801d95a605a45884005800201840158004802b00540944017966a272c607882507ca27245ab89d11afa26441a889191676438483b81f524c1005600b801518a1005e00a811f0059005603c800100ea189400a80df0bf213ac044401580f2189403a801d002e00540128b31101a17e44e584bf181e20941e584db019100b60198094803b007404a802d023e00ce5698ac111e20054405866b002e432409889c9190a2f6454b8c2b226a378c242401b834a02aa00bc0b918a202e400a8033002e23dc59880950eea23c408f89c917b20054a8d8ac115a619b434b809b09e1005e05c8c510002005c066811f003604340338051290902e60198017000202e404a875d00b22c2204ac01b161500ce00b87590182013c04a870d00ba12fca7540178036005a012c079000200cc01240118022057a002c2d30009038e9a6800481c331ec00240dd8f7e001206ccd830009035e3118004819f150c00240cd8af20012065c1e50009032692e8004818f1c7400240c588aa0012060c7f9000902fe8768004817b478400240b7a412001205ad449000902ce1a38004815f301400240ad8e82001203dc07b000901ce008807281570044aa040a9a9760012052c01121e1028e1fd8004813f37ec0024095a4ea0012047d4990009023611e800481174a3c0024089a39e0012042d1e30009020e8e88004810337cc002407f92fa001203ec371000901de041800480eb0204002407196960012037c31d000901b618c800480c30fcc002405f83c2001202bc1d90009013e0ef800480570e14002402186e6001200dc01b0002032c09484b3003704a458880570036008400a802b166220344e48bd9009e314202cc005040652ec41e402b800a015c00d80010af21e440158c5080af000400d8021002a1434821880b13962724607805116622a5c0138a6515a6027401a4051800a410c00a880b139627246428bd9181e00042bc806700932a5c5699135006b2f645698ac1161230ac39b402b8e3a3fda010c005071602ca00dc1290056006c0108c51002a0132015c005002a006c01a8021166220344e48bd91396264403c8001010218942fc802b107a12fc84e84b7234a474c746402b800a410c3128081002a00042fc90df107a12fc84e84b7234a1a348e994e728c650347434021806a01e400d802118a200960028001010218947128ff724ce0f2c8e785f9213a15fc3aa8d18804300141ba801b006a01e400a80010a1a008440589cb132200940138114804b202c4e58be7139232145ec8c0f13221afc0008027281a209409880250cd600ac0028011079632145ec8001074617440dc8275063e43c402e8fa3154a2abc61591351c05010e021880b139626440008027281a2bf4a119330806b0124628801b002a00d40248b11166220344e48bd9009f0f3c86f4035806a0122019c0330009012600d8049002a410c026cb31101e272c4c889c9181e00040138afd281a508c5608da91a521bd4032866d10ea162c5324049a086144c03c801b002a143458880439016272c4c883210d7e0004013940d219204c4012866b15fa0314008940d2846202c4e589911392303c00083a31a521bd40328e21099221d40d2893505fa01345698c2b0f710086002808100020dd47fb898d0796008468c403598a2001400080339fee0ce48e7401b8252006c00ec00505b6314200dc12900360072015ca9515fe2aac5688dcf07ca) (ReplayFast.packedGroup 6 0x1dc00c807b00163e1a008c00f000e0044000800300b6177400280151d22272c60780170026006c08680db13a22a5c32f804f019e01dc4e48c851afa0f0463e8ad3176245e4585865d0d1648444398b3f05220074089803109d6038c3ac87af1611007671e8018802f0f2c4128759018d00360008003001e016c00380151d22272464285dd001a0432008c001000a0094008801380020014001805b002a0864015810d019e023403b8057002613cc3938052802704341e083c304be014c01d800a80230014000808909d61e4406e400f800e000c00280150002003c01680cf00ee00f40568ffd0062017c129802b051e08bc019400f807a0222006c00d1d9a000c08680150ca603a2006c003021a194c56740078002000c002801500c202bc22680bf001a003c01b8087016e027c0038dcd0022048c42488110cee0262008c003001a0282003c005001a00040408003089a02fc003824300c2005c2c280a10005003600280010102000c22680bf000e090c0578061021a003487e849d0266002441e400d8966000a003c0010006113405f80af00c2001400a80070d6e003404380b700de027c6e68249109200fc16c8fb7119a1b3c092879f183d003600180070002113405f80af021a001400a800d026605646f8879f0012002c06282b304be01ec04f400d80c212747db82df049201bc03b8ea0800704a40068003000a0054014800f802a000404080371d5500360018343000a005400080110006003c00685ef000a00540008081027e3aac206801f00d1003e002800f0686001400a80010023131406d804f01b2020c1e584eb1c524322007c00106860054030808100fe3aac223850d2732075c00f91812b7a0922006c003000a005400080251d56029c2624003901a27245ec8005002a00040078003001a2c443568c65023e107ca458ad300c21a34038810f2086041c1ce400d9622000c40689c917b20014000811f001a0fe400080050006047c006802118a100361ce80a904b6080c0fc800d01020224237400d8f0e186a001c00f001a000c588880d0bde272401b8bd915a62a5c585866d185619ac6e78de324222d92001cb11001e00340018ad3158220344e48bd90b3d000e5888ac1000a0034008872f101a27244e5894d002a2a5c5058ad30006410a008c0010102007a006c00f081a2c4400285ef00260034008880c802700540008061010201f404280bd011602c2008c9c917b21ab4a708a9713a235f44e58c0f16122c2c713847527d1003600a80010bba00343c38b370112022c05483311bed003e009800f0022009c588880d139617bc4e48c8517b2303c02440138e5e004440687d5139200740114011808a003e560840d004e003c5698b11101a27245ec951b0d1a410a007cb11064200040028025081a003c013880d13922f6400a802f068a2a5c5058a2b16122b4c55680111b9e004c01a87b50d2a30fa01ac80d13a6229c4e888d3007221dc43e88cb112a3cd401a90e500e6179423d89dc806b11e4069812f00e500be40689d510ce27245ec8a9700362c2457880550022199c91e817b0cd2236c5b2402b805e017c0414025809e1c5407086ef0f3e01dc047400f9582103439787d5101a00944e4400d8a1a2cdc3f0800d01c6003c8e94027962220342398005000202040158027002a274c453801b006a17bc01b8fc50d7e01844e48c8517b228ac5848ad314ca19b4615809d012e34f40e88677116e42248c780d100ba004c144806d155a064424a879f0ab900de0008061002a18c405e4035808a00aa013c02b00021964013402b901a2b04206904300562c444e48c85002a257486c402b800a029c56040218002020402c801f8002005c0308015016a01f4223939911fa460419f401b802a282a008c42f1ecd00160948011021a001400a8001003e0084a06942300b63aac07c880d0796272c32c89911582006c0d6808c80370084239801a804300440868c51003e0004008810d000a17bc40589cb13a2264460788d3004200ac412865d0cbe0f2c01981b915fa005454b83e510ea24bc6ec85130bd100ce046802d88ba05e2015cafd003e32ca010c001002201842268178803f0044003940d000a0054000805b2846006c23982190059006e00280150002004402d802a8023001400083a300225034a11801b15fa007c07c880d0262272c4e889c91322303c4ce8d7d17b2019437a8da910e6029467589411622538463286ad0066159c218842f172e0524589401f802a048200dc01b0022503400280150042131400f881113ba272432e865f07ca2f646758b110067011c5844021803611cc0089423281a00041d1880b2192272c4c88c0f0cba197c010401b9622143400d8005208606bc021804c803f001400a84c5003e2a5200dc0010022001400a8473003600ae7558afd003f20444e58991181e508ca068001074643240328da902620292008c02b18a200ac00a8a0b0e5e001400884c5152e20344e589c9129a17745698b11000732145ec8001074641e48b4868d1c5630ac21780911216000c77489430cba1532008cb11003e00ac00280150002006c75585ef161628ac0088afc8057005400f80050a1a2b4c40589c913a627545ec898310ce410c5608033098a2a5c01586bf1622005450580050cda2c2c5159211006e04d2019cb111016)) (q (ReplayFast.packedGroup 1 0xc920800d0002000c007805b000e005474889cb181e04340028017019e004c03b804f0022118422f8b8b25ee399400580090e9600c42e386d88017) (ReplayFast.packedGroup 0 0x930252)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449881 : (runProg 6 (evenMask 217) (s2449881,get4 s2449881 0) p2449881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h44 h46 h51 h52 h58 h59 h61 h64 h105 h115 h122 h125 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have good : Claims4 f s2449881 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z2910 u128 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z947 u67 67) u115 115),Z4021,(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,Z1516,(R (R (R Z2193 u41 41) u44 44) u59 59)⟩,⟨⟨Z463,Z3385,Z463,Z463⟩,⟨(R u70 Z1093 70),Z4085,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1610 u64 64),Z2387⟩,⟨⟨Z599,Z3582,Z599,Z599⟩,⟨Z1274,Z4149,Z1274,Z1274⟩,(R (R Z1769 u3 3) u51 51),Z2580⟩,⟨⟨(R Z763 u8 8),Z3761,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1410,(R Z1952 u110 110),Z2782⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3158,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z984,Z4037,Z984,Z984⟩,Z1535,Z2260⟩,⟨⟨(R Z496 u3 3),Z3433,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u7 Z1127 7),Z4101,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1639 u128 128),Z2412⟩,⟨⟨(R u6 Z635 6),Z3617,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1322,Z4165,Z1322,Z1322⟩,(R (R Z1825 u44 44) u52 52),Z2692⟩,⟨⟨(R u1 Z795 1),Z3806,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1427,(R u71 Z1994 71),Z2802⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3257,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1013,Z4053,Z1013,Z1013⟩,Z1555,(R u46 Z2280 46)⟩,⟨⟨Z528,Z3491,Z528,Z528⟩,⟨Z1170,(R (R Z4117 u51 51) u115 115),Z1170,Z1170⟩,Z1694,(R u46 Z2437 46)⟩,⟨⟨Z686,Z3661,Z686,Z686⟩,(R (R Z1374 u89 89) u123 123),Z1852,(R Z2724 u61 61)⟩,⟨⟨Z856,Z3839,Z856,Z856⟩,(R (R Z1476 u89 89) u125 125),(R Z2034 u8 8),Z2836⟩⟩,⟨⟨⟨Z425,Z3333,Z425,Z425⟩,⟨(R Z1054 u69 69),Z4069,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1576,(R u46 Z2340 46)⟩,⟨⟨Z564,Z3545,Z564,Z564⟩,⟨Z1207,Z4133,Z1207,Z1207⟩,Z1725,(R u57 Z2496 57)⟩,⟨⟨(R u71 Z723 71),Z3716,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1390,(R Z1900 u69 69),Z2757⟩,⟨⟨Z889,Z3876,Z889,Z889⟩,Z1493,(R u121 (R u105 Z2098 105) 121),(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3052,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z951,Z4025,Z951,Z951⟩,Z1520,Z2203⟩,⟨⟨(R Z471 u66 66),Z3403,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u70 Z1100 70),Z4089,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1614,Z2392⟩,⟨⟨Z609,Z3593,Z609,Z609⟩,⟨Z1286,(R (R Z4153 u51 51) u115 115),Z1286,Z1286⟩,Z1774,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z772,Z3765,Z772,Z772⟩,Z1414,(R u7 Z1967 7),Z2786⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z990,Z4041,Z990,Z990⟩,Z1539,Z2264⟩,⟨⟨Z504,Z3439,Z504,Z504⟩,⟨(R u71 Z1142 71),Z4105,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u1 Z1650 1),Z2416⟩,⟨⟨(R u6 Z644 6),Z3623,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1344 u59 59),Z1836,(R Z2696 u115 115)⟩,⟨⟨(R u1 Z804 1),Z3823,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1439,(R u71 Z2002 71),Z2806⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R Z3261 u125 125) u128 128),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1025 u5 5),(R (R Z4057 u51 51) u115 115),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1562,Z2317⟩,⟨⟨Z538,Z3501,Z538,Z538⟩,⟨Z1178,Z4121,Z1178,Z1178⟩,Z1701,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u7 Z695 7),Z3670,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1378,Z1869,Z2730⟩,⟨⟨(R Z866 u2 2),Z3858,(R Z866 u2 2),(R Z866 u2 2)⟩,(R (R Z1480 u89 89) u125 125),Z2040,Z2847⟩⟩,⟨⟨⟨Z434,Z3341,Z434,Z434⟩,⟨(R u6 Z1063 6),Z4073,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1582,(R u46 Z2345 46)⟩,⟨⟨Z569,Z3563,Z569,Z569⟩,⟨(R Z1215 u72 72),Z4137,(R Z1215 u72 72),(R Z1215 u72 72)⟩,Z1733,(R Z2511 u51 51)⟩,⟨⟨(R u71 Z730 71),Z3724,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1394,(R u6 Z1918 6),Z2761⟩,⟨⟨(R Z897 u66 66),Z3881,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1499,(R u121 (R u105 Z2106 105) 121),Z2888⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z141,Z141⟩,⟨(R Z973 u52 52),Z4029,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1526,Z2251⟩,⟨⟨Z478,Z3413,Z478,Z478⟩,⟨Z1110,Z4093,Z1110,Z1110⟩,Z1625,Z2396⟩,⟨⟨Z618,Z3602,Z618,Z618⟩,⟨(R Z1294 u58 58),(R (R Z4157 u51 51) u115 115),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R (R Z1798 u67 67) u115 115),Z2684⟩,⟨⟨Z781,Z3776,Z781,Z781⟩,Z1418,(R u7 Z1974 7),Z2791⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3211,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z996,Z4045,Z996,Z996⟩,Z1544,Z2268⟩,⟨⟨Z516,Z3446,Z516,Z516⟩,⟨(R u71 Z1150 71),Z4109,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1661 u41 41),Z2422⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3641,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,Z1353,Z1842,Z2704⟩,⟨⟨(R u65 Z821 65),Z3827,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1451 u61 61),Z2011,Z2814⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3319,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1037,Z4061,Z1037,Z1037⟩,Z1566,(R u46 Z2331 46)⟩,⟨⟨(R Z552 u44 44),Z3510,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R Z1189 u8 8),Z4125,(R Z1189 u8 8),(R Z1189 u8 8)⟩,Z1710,Z2479⟩,⟨⟨(R u7 Z703 7),Z3690,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1382,Z1880,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z873,Z3862,Z873,Z873⟩,Z1484,Z2049,(R Z2857 u115 115)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3372,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u6 Z1071 6),Z4077,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1586,(R u46 Z2353 46)⟩,⟨⟨Z576,Z3569,Z576,Z576⟩,⟨(R u57 Z1226 57),(R (R Z4141 u51 51) u115 115),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1743 u66 66),Z2551⟩,⟨⟨Z742,Z3742,Z742,Z742⟩,Z1402,(R u6 Z1924 6),Z2766⟩,⟨⟨Z903,Z3885,Z903,Z903⟩,Z1506,(R u46 Z2135 46),Z2895⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z3100 u122 122) u123 123) u128 128),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z978,Z4033,Z978,Z978⟩,Z1531,Z2256⟩,⟨⟨Z487,Z3424,Z487,Z487⟩,⟨(R u7 Z1120 7),Z4097,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1635 u128 128),Z2404⟩,⟨⟨(R Z627 u69 69),Z3613,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4161,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1812,Z2688⟩,⟨⟨(R Z789 u72 72),Z3783,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1422,Z1979,Z2796⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1001,Z4049,Z1001,Z1001⟩,Z1549,Z2272⟩,⟨⟨(R Z524 u67 67),Z3470,(R Z524 u67 67),(R Z524 u67 67)⟩,⟨(R u71 Z1156 71),Z4113,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u65 Z1679 65),Z2430⟩,⟨⟨(R u70 Z670 70),Z3652,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1370 u89 89) u123 123),Z1848,Z2712⟩,⟨⟨Z845,Z3831,Z845,Z845⟩,Z1456,Z2023,(R Z2829 u51 51)⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),Z3325,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨Z1045,Z4065,Z1045,Z1045⟩,Z1571,(R u46 Z2335 46)⟩,⟨⟨Z557,Z3519,Z557,Z557⟩,⟨Z1198,Z4129,Z1198,Z1198⟩,Z1720,(R (R Z2485 u110 110) u128 128)⟩,⟨⟨(R u71 Z714 71),Z3708,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1386,Z1886,Z2753⟩,⟨⟨Z880,Z3868,Z880,Z880⟩,Z1488,(R Z2060 u72 72),Z2863⟩⟩,⟨⟨⟨Z453,Z3378,Z453,Z453⟩,⟨(R u6 Z1077 6),Z4081,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1595,Z2383⟩,⟨⟨Z580,Z3575,Z580,Z580⟩,⟨(R u57 Z1234 57),Z4145,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1747,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z755,Z3754,Z755,Z755⟩,Z1406,(R u70 Z1941 70),Z2771⟩,⟨⟨Z925,Z4017,Z925,Z925⟩,Z1511,(R (R Z2169 u110 110) u122 122),Z2904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z2911 u128 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z948 u67 67) u115 115),Z4022,(R (R Z948 u67 67) u115 115),(R (R Z948 u67 67) u115 115)⟩,Z1517,(R (R (R Z2194 u41 41) u44 44) u59 59)⟩,⟨⟨Z466,Z3386,Z466,Z466⟩,⟨(R u70 Z1095 70),Z4086,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1611 u64 64),Z2388⟩,⟨⟨(R Z601 u5 5),Z3583,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1277,Z4150,Z1277,Z1277⟩,(R (R Z1771 u3 3) u51 51),Z2583⟩,⟨⟨Z768,Z3762,Z768,Z768⟩,Z1411,Z1958,Z2783⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u46 Z3178 46),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z986,Z4038,Z986,Z986⟩,Z1536,Z2261⟩,⟨⟨(R Z500 u3 3),Z3434,(R Z500 u3 3),(R Z500 u3 3)⟩,⟨(R u7 Z1129 7),Z4102,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1640,Z2413⟩,⟨⟨(R u6 Z638 6),Z3618,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1334,Z4166,Z1334,Z1334⟩,Z1828,Z2693⟩,⟨⟨(R u1 Z798 1),Z3816,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1428,(R u71 Z1997 71),Z2803⟩⟩,⟨⟨⟨Z368,(R (R (R Z3258 u123 123) u125 125) u128 128),Z368,Z368⟩,⟨Z1015,Z4054,Z1015,Z1015⟩,Z1558,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z529,Z3495,Z529,Z529⟩,⟨Z1172,Z4118,Z1172,Z1172⟩,Z1695,(R u46 Z2439 46)⟩,⟨⟨(R u7 Z688 7),Z3663,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1375,Z1860,(R Z2725 u61 61)⟩,⟨⟨Z858,Z3840,Z858,Z858⟩,(R (R Z1477 u89 89) u125 125),(R Z2035 u8 8),Z2840⟩⟩,⟨⟨⟨Z428,Z3335,Z428,Z428⟩,⟨(R Z1055 u69 69),Z4070,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1578,(R u46 Z2341 46)⟩,⟨⟨Z565,Z3546,Z565,Z565⟩,⟨(R Z1210 u72 72),(R (R Z4134 u51 51) u115 115),(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1727,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z726 71),Z3718,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1391,(R Z1901 u69 69),Z2758⟩,⟨⟨(R Z892 u66 66),Z3877,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1494,(R u121 (R u105 Z2100 105) 121),(R (R Z2884 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z952,(R (R Z4026 u51 51) u115 115),Z952,Z952⟩,Z1522,(R u105 Z2209 105)⟩,⟨⟨(R Z472 u66 66),Z3408,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u70 Z1102 70),Z4090,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1616,Z2393⟩,⟨⟨Z610,Z3595,Z610,Z610⟩,⟨(R Z1291 u58 58),(R (R Z4154 u51 51) u115 115),(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1777,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z775,Z3767,Z775,Z775⟩,Z1415,(R u7 Z1968 7),Z2787⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R (R Z3207 u110 110) u122 122) u125 125) u128 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z992,(R (R Z4042 u51 51) u115 115),Z992,Z992⟩,Z1540,Z2265⟩,⟨⟨Z506,Z3441,Z506,Z506⟩,⟨(R u71 Z1144 71),Z4106,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u1 Z1653 1),Z2418⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3632,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,(R Z1345 u59 59),Z1837,(R Z2697 u115 115)⟩,⟨⟨(R u1 Z806 1),Z3824,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1440,(R u71 Z2003 71),Z2808⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R Z3263 u123 123) u125 125),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1027 u5 5),Z4058,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1563,(R u105 Z2320 105)⟩,⟨⟨(R Z549 u44 44),Z3505,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1181,Z4122,Z1181,Z1181⟩,Z1704,Z2466⟩,⟨⟨(R u7 Z697 7),Z3684,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1379,(R Z1874 u5 5),Z2736⟩,⟨⟨(R Z868 u2 2),Z3859,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1481,Z2042,(R Z2853 u115 115)⟩⟩,⟨⟨⟨Z437,Z3351,Z437,Z437⟩,⟨(R u6 Z1065 6),Z4074,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1583,(R u46 Z2346 46)⟩,⟨⟨Z572,Z3564,Z572,Z572⟩,⟨(R u57 Z1220 57),Z4138,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1736,Z2541⟩,⟨⟨(R u71 Z732 71),Z3733,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1395,(R u46 (R u6 Z1920 6) 46),Z2762⟩,⟨⟨Z898,Z3882,Z898,Z898⟩,Z1500,(R u121 (R u105 Z2107 105) 121),Z2889⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z161,Z161⟩,⟨(R Z975 u52 52),Z4030,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1528,Z2252⟩,⟨⟨Z480,Z3415,Z480,Z480⟩,⟨(R u7 Z1113 7),Z4094,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1627,Z2398⟩,⟨⟨Z619,Z3603,Z619,Z619⟩,⟨(R Z1295 u58 58),Z4158,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1799,Z2685⟩,⟨⟨Z784,Z3778,Z784,Z784⟩,Z1419,(R u7 Z1976 7),Z2792⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3231,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z998,Z4046,Z998,Z998⟩,Z1545,Z2269⟩,⟨⟨Z519,Z3462,Z519,Z519⟩,⟨(R u71 Z1152 71),Z4110,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u65 Z1670 65),Z2424⟩,⟨⟨(R u70 Z661 70),Z3644,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1354,Z1844,Z2706⟩,⟨⟨(R u65 Z824 65),Z3828,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1452 u61 61),Z2014,Z2815⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3320,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1039,Z4062,Z1039,Z1039⟩,Z1567,(R u46 Z2332 46)⟩,⟨⟨(R Z553 u44 44),Z3512,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1193,(R (R Z4126 u51 51) u115 115),Z1193,Z1193⟩,(R Z1715 u2 2),(R (R Z2482 u110 110) u128 128)⟩,⟨⟨(R u7 Z704 7),Z3691,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1383,Z1881,(R Z2750 u125 125)⟩,⟨⟨Z875,Z3863,Z875,Z875⟩,Z1485,Z2051,(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3373,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u6 Z1073 6),Z4078,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1587,(R u46 Z2354 46)⟩,⟨⟨Z577,Z3570,Z577,Z577⟩,⟨(R u57 Z1229 57),Z4142,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1744 u66 66),Z2560⟩,⟨⟨Z745,Z3743,Z745,Z745⟩,Z1403,(R u46 (R u6 Z1925 6) 46),Z2767⟩,⟨⟨Z909,Z3886,Z909,Z909⟩,Z1508,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2897⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R (R Z3101 u122 122) u123 123) u128 128),Z187,Z187⟩,⟨Z980,Z4034,Z980,Z980⟩,Z1532,Z2257⟩,⟨⟨Z490,Z3425,Z490,Z490⟩,⟨(R u7 Z1122 7),Z4098,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1636 u128 128),Z2409⟩,⟨⟨(R Z628 u69 69),Z3614,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4162,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R (R Z1820 u44 44) u52 52),Z2689⟩,⟨⟨(R Z790 u72 72),Z3801,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1423,(R u71 Z1988 71),Z2797⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z3235 u61 61) u64 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1002,Z4050,Z1002,Z1002⟩,Z1550,Z2273⟩,⟨⟨(R Z525 u67 67),Z3472,(R Z525 u67 67),(R Z525 u67 67)⟩,⟨Z1158,Z4114,Z1158,Z1158⟩,(R u105 (R u65 Z1681 65) 105),Z2433⟩,⟨⟨(R u70 Z673 70),Z3654,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1371 u89 89) u123 123),Z1849,Z2713⟩,⟨⟨Z847,Z3833,Z847,Z847⟩,Z1457,Z2025,(R Z2832 u51 51)⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),Z3327,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨Z1048,Z4066,Z1048,Z1048⟩,Z1572,(R u46 Z2336 46)⟩,⟨⟨Z559,Z3521,Z559,Z559⟩,⟨Z1200,Z4130,Z1200,Z1200⟩,Z1721,(R Z2486 u128 128)⟩,⟨⟨(R u71 Z717 71),Z3710,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1387,Z1890,Z2754⟩,⟨⟨Z882,Z3873,Z882,Z882⟩,Z1490,(R Z2061 u72 72),Z2875⟩⟩,⟨⟨⟨Z457,Z3380,Z457,Z457⟩,⟨(R u70 Z1086 70),Z4082,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1601,Z2384⟩,⟨⟨Z584,Z3577,Z584,Z584⟩,⟨(R u57 Z1235 57),Z4146,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1748,(R Z2566 u58 58)⟩,⟨⟨Z758,Z3756,Z758,Z758⟩,Z1407,(R u70 Z1944 70),Z2776⟩,⟨⟨Z926,Z4018,Z926,Z926⟩,Z1512,Z2170,(R Z2906 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z2927 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z949 u67 67) u115 115),Z4023,(R (R Z949 u67 67) u115 115),(R (R Z949 u67 67) u115 115)⟩,Z1518,(R (R Z2196 u41 41) u59 59)⟩,⟨⟨(R Z468 u66 66),Z3388,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u70 Z1097 70),Z4087,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1612 u64 64),Z2389⟩,⟨⟨(R Z602 u5 5),Z3589,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1280,Z4151,Z1280,Z1280⟩,(R (R Z1772 u3 3) u51 51),Z2586⟩,⟨⟨Z769,Z3763,Z769,Z769⟩,Z1412,(R u7 Z1962 7),Z2784⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z987,Z4039,Z987,Z987⟩,Z1537,Z2262⟩,⟨⟨Z501,Z3436,Z501,Z501⟩,⟨(R u7 Z1130 7),Z4103,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u1 Z1644 1),Z2414⟩,⟨⟨(R u6 Z641 6),Z3619,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1336,Z4167,Z1336,Z1336⟩,Z1831,(R Z2694 u115 115)⟩,⟨⟨(R u1 Z800 1),Z3817,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1430,(R u71 Z1999 71),Z2804⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1019,Z4055,Z1019,Z1019⟩,Z1560,(R u105 Z2313 105)⟩,⟨⟨Z530,Z3498,Z530,Z530⟩,⟨Z1174,Z4119,Z1174,Z1174⟩,Z1696,Z2444⟩,⟨⟨(R u7 Z691 7),Z3665,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1376,Z1863,(R Z2726 u61 61)⟩,⟨⟨Z860,Z3841,Z860,Z860⟩,(R Z1478 u125 125),Z2038,Z2841⟩⟩,⟨⟨⟨Z431,Z3337,Z431,Z431⟩,⟨Z1057,(R (R Z4071 u51 51) u115 115),Z1057,Z1057⟩,Z1579,(R u46 Z2342 46)⟩,⟨⟨Z566,Z3550,Z566,Z566⟩,⟨(R Z1212 u72 72),Z4135,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1730,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z727 71),Z3719,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1392,Z1905,Z2759⟩,⟨⟨(R Z894 u66 66),Z3879,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1496,(R u121 (R u105 Z2102 105) 121),(R (R Z2885 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z962,Z4027,Z962,Z962⟩,Z1523,(R Z2221 u123 123)⟩,⟨⟨Z474,Z3410,Z474,Z474⟩,⟨(R u70 Z1103 70),Z4091,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1619,Z2394⟩,⟨⟨Z612,Z3596,Z612,Z612⟩,⟨(R Z1292 u58 58),(R (R Z4155 u51 51) u115 115),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R (R Z1795 u67 67) u115 115),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z777,Z3769,Z777,Z777⟩,Z1416,(R u7 Z1971 7),Z2788⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R Z3209 u110 110) u122 122) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z994,Z4043,Z994,Z994⟩,Z1541,Z2266⟩,⟨⟨Z507,Z3443,Z507,Z507⟩,⟨(R u71 Z1146 71),(R (R Z4107 u51 51) u115 115),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u1 Z1656 1),Z2419⟩,⟨⟨(R u6 Z650 6),Z3633,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1346 u59 59),Z1839,(R Z2698 u115 115)⟩,⟨⟨(R u1 Z808 1),Z3825,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1449,(R u71 Z2004 71),Z2809⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3317,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1034,Z4059,Z1034,Z1034⟩,Z1564,(R (R Z2326 u110 110) u125 125)⟩,⟨⟨(R Z550 u44 44),Z3508,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R Z1184 u8 8),Z4123,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1705,Z2468⟩,⟨⟨(R u7 Z700 7),Z3688,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1380,(R Z1875 u5 5),Z2742⟩,⟨⟨(R Z870 u2 2),Z3860,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1482,Z2045,(R Z2854 u115 115)⟩⟩,⟨⟨⟨Z440,Z3352,Z440,Z440⟩,⟨(R u6 Z1067 6),Z4075,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1584,(R u46 Z2348 46)⟩,⟨⟨Z574,Z3566,Z574,Z574⟩,⟨(R u57 Z1223 57),Z4139,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1741 u66 66),Z2547⟩,⟨⟨Z735,Z3735,Z735,Z735⟩,Z1396,(R u6 Z1921 6),Z2764⟩,⟨⟨Z899,Z3883,Z899,Z899⟩,Z1502,(R u121 (R u105 Z2109 105) 121),Z2891⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3098,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R Z976 u52 52),Z4031,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1529,Z2254⟩,⟨⟨Z481,Z3417,Z481,Z481⟩,⟨(R u7 Z1116 7),Z4095,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1630,Z2399⟩,⟨⟨Z622,Z3606,Z622,Z622⟩,⟨Z1312,Z4159,Z1312,Z1312⟩,Z1800,Z2686⟩,⟨⟨(R Z786 u72 72),Z3780,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1420,(R u7 Z1977 7),Z2793⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z999,Z4047,Z999,Z999⟩,Z1546,Z2270⟩,⟨⟨(R Z521 u67 67),Z3467,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨(R u71 Z1153 71),Z4111,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u65 Z1673 65),Z2425⟩,⟨⟨(R u70 Z664 70),Z3645,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1356,Z1846,Z2707⟩,⟨⟨(R u65 Z830 65),Z3829,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1453 u61 61),Z2017,Z2820⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),Z3321,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨Z1041,Z4063,Z1041,Z1041⟩,Z1569,(R u46 Z2333 46)⟩,⟨⟨Z554,Z3515,Z554,Z554⟩,⟨Z1194,Z4127,Z1194,Z1194⟩,(R Z1716 u2 2),(R Z2483 u110 110)⟩,⟨⟨(R u7 Z706 7),Z3694,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1384,Z1883,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z876,Z3864,Z876,Z876⟩,Z1486,Z2054,Z2859⟩⟩,⟨⟨⟨Z450,Z3375,Z450,Z450⟩,⟨(R u6 Z1074 6),Z4079,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1589,(R u46 Z2355 46)⟩,⟨⟨Z578,Z3572,Z578,Z578⟩,⟨(R u57 Z1231 57),Z4143,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1745 u66 66),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z749,Z3746,Z749,Z749⟩,Z1404,(R u70 Z1935 70),Z2768⟩,⟨⟨(R (R Z921 u3 3) u51 51),Z4015,(R (R Z921 u3 3) u51 51),(R (R Z921 u3 3) u51 51)⟩,Z1509,(R u105 Z2145 105),Z2898⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z3102 u122 122) u123 123),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z981,Z4035,Z981,Z981⟩,Z1533,Z2258⟩,⟨⟨Z493,Z3427,Z493,Z493⟩,⟨(R u7 Z1124 7),Z4099,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1637 u128 128),Z2410⟩,⟨⟨(R Z632 u69 69),Z3615,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4163,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R (R Z1823 u44 44) u52 52),Z2690⟩,⟨⟨(R Z791 u72 72),Z3803,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1425,(R u71 Z1991 71),Z2800⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z3236 u59 59) u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1003,Z4051,Z1003,Z1003⟩,Z1552,Z2276⟩,⟨⟨(R Z526 u67 67),Z3488,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨Z1163,Z4115,Z1163,Z1163⟩,(R u105 (R u65 Z1684 65) 105),Z2434⟩,⟨⟨(R u70 Z676 70),Z3656,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1372 u89 89) u123 123),Z1850,(R Z2721 u61 61)⟩,⟨⟨Z849,Z3835,Z849,Z849⟩,Z1462,Z2028,Z2834⟩⟩,⟨⟨⟨Z421,Z3328,Z421,Z421⟩,⟨(R Z1051 u69 69),Z4067,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1573,(R u46 Z2337 46)⟩,⟨⟨Z560,Z3522,Z560,Z560⟩,⟨Z1202,Z4131,Z1202,Z1202⟩,Z1722,(R (R Z2487 u110 110) u128 128)⟩,⟨⟨(R u71 Z720 71),Z3712,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1388,Z1892,Z2755⟩,⟨⟨Z884,Z3874,Z884,Z884⟩,Z1491,(R u121 (R u105 Z2093 105) 121),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨Z459,Z3382,Z459,Z459⟩,⟨(R u70 Z1089 70),Z4083,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1608,Z2385⟩,⟨⟨Z590,Z3578,Z590,Z590⟩,⟨Z1237,(R (R Z4147 u51 51) u115 115),Z1237,Z1237⟩,Z1751,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R Z760 u8 8),Z3757,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1408,(R u70 Z1947 70),Z2780⟩,⟨⟨Z929,Z4019,Z929,Z929⟩,Z1513,Z2188,(R Z2907 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R (R Z950 u67 67) u115 115),Z4024,(R (R Z950 u67 67) u115 115),(R (R Z950 u67 67) u115 115)⟩,Z1519,(R u105 Z2200 105)⟩,⟨⟨(R Z469 u66 66),Z3390,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u70 Z1099 70),Z4088,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1613 u64 64),Z2390⟩,⟨⟨(R Z604 u5 5),Z3591,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1283,Z4152,Z1283,Z1283⟩,Z1773,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z771,Z3764,Z771,Z771⟩,Z1413,(R u7 Z1965 7),Z2785⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R (R Z3205 u110 110) u122 122) u125 125) u128 128),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z988,Z4040,Z988,Z988⟩,Z1538,Z2263⟩,⟨⟨Z503,Z3437,Z503,Z503⟩,⟨(R u71 Z1139 71),Z4104,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u1 Z1647 1),Z2415⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3620,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,Z1339,Z1833,(R Z2695 u115 115)⟩,⟨⟨(R u1 Z802 1),Z3818,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1436,(R u71 Z2000 71),Z2805⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1022,Z4056,Z1022,Z1022⟩,Z1561,(R u105 Z2315 105)⟩,⟨⟨Z532,Z3500,Z532,Z532⟩,⟨Z1176,Z4120,Z1176,Z1176⟩,Z1699,(R u46 Z2450 46)⟩,⟨⟨(R u7 Z694 7),Z3668,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1377,Z1866,Z2729⟩,⟨⟨Z863,Z3854,Z863,Z863⟩,(R (R Z1479 u89 89) u125 125),Z2039,Z2846⟩⟩,⟨⟨⟨Z433,Z3339,Z433,Z433⟩,⟨(R u6 Z1060 6),Z4072,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1581,(R u46 Z2343 46)⟩,⟨⟨Z567,Z3559,Z567,Z567⟩,⟨(R Z1213 u72 72),Z4136,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1731,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z729 71),Z3722,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1393,(R u6 Z1912 6),Z2760⟩,⟨⟨(R Z896 u66 66),Z3880,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1497,(R u121 (R u105 Z2104 105) 121),Z2886⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z963,Z4028,Z963,Z963⟩,Z1525,Z2250⟩,⟨⟨Z477,Z3412,Z477,Z477⟩,⟨Z1105,Z4092,Z1105,Z1105⟩,Z1621,Z2395⟩,⟨⟨Z616,Z3599,Z616,Z616⟩,⟨(R Z1293 u58 58),(R (R Z4156 u51 51) u115 115),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R (R Z1796 u67 67) u115 115),(R Z2593 u122 122)⟩,⟨⟨Z778,Z3775,Z778,Z778⟩,Z1417,(R u7 Z1973 7),Z2790⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R Z3210 u110 110) u122 122) u128 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z995,Z4044,Z995,Z995⟩,Z1543,Z2267⟩,⟨⟨Z510,Z3445,Z510,Z510⟩,⟨(R u71 Z1148 71),Z4108,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u1 Z1659 1),Z2420⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3635,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R Z1347 u59 59),Z1841,Z2700⟩,⟨⟨(R u1 Z811 1),Z3826,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1450 u61 61),Z2005,Z2810⟩⟩,⟨⟨⟨(R Z391 u41 41),Z3318,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨Z1035,Z4060,Z1035,Z1035⟩,Z1565,(R u46 Z2330 46)⟩,⟨⟨(R Z551 u44 44),Z3509,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R Z1187 u8 8),Z4124,(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1707,Z2470⟩,⟨⟨(R u7 Z701 7),Z3689,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1381,(R Z1876 u5 5),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z872,Z3861,Z872,Z872⟩,Z1483,Z2048,(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3353,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u6 Z1069 6),Z4076,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1585,(R u46 Z2351 46)⟩,⟨⟨Z575,Z3568,Z575,Z575⟩,⟨(R u57 Z1225 57),Z4140,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1742 u66 66),Z2548⟩,⟨⟨Z739,Z3739,Z739,Z739⟩,Z1400,(R u46 (R u6 Z1923 6) 46),Z2765⟩,⟨⟨Z900,Z3884,Z900,Z900⟩,Z1505,Z2117,Z2892⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R Z977 u52 52),Z4032,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1530,Z2255⟩,⟨⟨Z484,Z3418,Z484,Z484⟩,⟨(R u7 Z1118 7),(R (R Z4096 u51 51) u115 115),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1634,Z2401⟩,⟨⟨Z625,Z3610,Z625,Z625⟩,⟨(R (R Z1317 u89 89) u122 122),Z4160,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1803,Z2687⟩,⟨⟨(R Z787 u72 72),Z3782,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1421,(R u7 Z1978 7),Z2794⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1000,Z4048,Z1000,Z1000⟩,Z1547,Z2271⟩,⟨⟨(R Z522 u67 67),Z3469,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u71 Z1155 71),Z4112,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u105 (R u65 Z1675 65) 105),Z2427⟩,⟨⟨(R u70 Z667 70),Z3651,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1365,Z1847,Z2710⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3830,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1454 u61 61),Z2019,Z2821⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3323,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1043,Z4064,Z1043,Z1043⟩,Z1570,(R u46 Z2334 46)⟩,⟨⟨Z556,Z3517,Z556,Z556⟩,⟨Z1196,Z4128,Z1196,Z1196⟩,(R Z1718 u2 2),(R (R Z2484 u110 110) u128 128)⟩,⟨⟨Z709,Z3696,Z709,Z709⟩,Z1385,Z1884,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z878,Z3866,Z878,Z878⟩,Z1487,(R Z2059 u72 72),Z2862⟩⟩,⟨⟨⟨Z451,Z3376,Z451,Z451⟩,⟨(R u6 Z1076 6),Z4080,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1592,Z2382⟩,⟨⟨Z579,Z3574,Z579,Z579⟩,⟨(R u57 Z1232 57),Z4144,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1746,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z751,Z3749,Z751,Z751⟩,Z1405,(R u70 Z1938 70),Z2770⟩,⟨⟨(R (R Z924 u3 3) u51 51),Z4016,(R (R Z924 u3 3) u51 51),(R (R Z924 u3 3) u51 51)⟩,Z1510,(R u105 Z2152 105),Z2901⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z3104 u122 122) u128 128),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z982,Z4036,Z982,Z982⟩,Z1534,Z2259⟩,⟨⟨(R Z495 u3 3),Z3432,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u7 Z1126 7),Z4100,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1638 u128 128),Z2411⟩,⟨⟨Z633,Z3616,Z633,Z633⟩,⟨(R Z1321 u122 122),Z4164,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R (R Z1824 u44 44) u52 52),Z2691⟩,⟨⟨Z792,Z3805,Z792,Z792⟩,Z1426,(R u71 Z1993 71),Z2801⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z3237 u59 59) u61 61),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1004,Z4052,Z1004,Z1004⟩,Z1553,(R u46 Z2278 46)⟩,⟨⟨Z527,Z3489,Z527,Z527⟩,⟨Z1168,Z4116,Z1168,Z1168⟩,Z1693,Z2435⟩,⟨⟨(R Z682 u110 110),Z3658,(R Z682 u110 110),(R Z682 u110 110)⟩,(R Z1373 u123 123),Z1851,(R Z2722 u61 61)⟩,⟨⟨Z854,Z3837,Z854,Z854⟩,Z1468,(R Z2033 u8 8),Z2835⟩⟩,⟨⟨⟨Z424,Z3331,Z424,Z424⟩,⟨(R Z1053 u69 69),Z4068,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1575,(R u46 Z2339 46)⟩,⟨⟨Z563,Z3524,Z563,Z563⟩,⟨Z1204,Z4132,Z1204,Z1204⟩,Z1724,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z721 71),Z3713,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1389,Z1895,Z2756⟩,⟨⟨Z886,Z3875,Z886,Z886⟩,Z1492,(R u121 (R u105 Z2096 105) 121),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨Z460,Z3384,Z460,Z460⟩,⟨(R u70 Z1091 70),(R (R Z4084 u51 51) u115 115),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1609 u64 64),Z2386⟩,⟨⟨Z596,Z3579,Z596,Z596⟩,⟨Z1269,Z4148,Z1269,Z1269⟩,Z1757,Z2579⟩,⟨⟨(R Z761 u8 8),Z3760,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1409,(R u70 Z1950 70),Z2781⟩,⟨⟨Z935,Z4020,Z935,Z935⟩,Z1514,(R (R (R Z2191 u41 41) u44 44) u59 59),(R Z2909 u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449881 ok2449881)
