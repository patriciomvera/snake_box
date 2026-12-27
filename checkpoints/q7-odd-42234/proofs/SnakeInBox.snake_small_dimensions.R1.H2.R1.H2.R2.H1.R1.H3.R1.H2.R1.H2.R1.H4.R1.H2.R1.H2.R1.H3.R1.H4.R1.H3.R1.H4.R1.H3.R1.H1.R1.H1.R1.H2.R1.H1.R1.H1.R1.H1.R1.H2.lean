import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2462268 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1071985919098699946) (lf 155653) (lf 155653)) (node (lf 95119098552483) (lf 3178845) (lf 95119098552483) (lf 95119098552483)) (node (lf 12819325111) (lf 139651399532616) (lf 12819325111) (lf 12819325111)) (lf 53332287348821)) (node (node (lf 647175) (lf 17181909176) (lf 647175) (lf 647175)) (node (lf 837765199746654370) (lf 1105925) (lf 837765199746654370) (lf 837765199746654370)) (lf 97926681115943859833552900) (lf 51133398294557)) (node (node (lf 47830433718291) (lf 3326217) (lf 47830433718291) (lf 47830433718291)) (node (lf 3959840787) (lf 15301640199) (lf 3959840787) (lf 3959840787)) (lf 120410416439491) (lf 140202699612367)) (node (node (lf 10805813397) (lf 3522869) (lf 10805813397) (lf 10805813397)) (node (lf 16711622825) (lf 98967321215016) (lf 16711622825) (lf 16711622825)) (lf 1728595) (lf 125909316706469))) (node (node (node (lf 1597587) (lf 110016382146554406048989228) (lf 1597587) (lf 1597587)) (node (lf 56627600613411) (lf 3408231) (lf 56627600613411) (lf 56627600613411)) (node (lf 9371806279240076607646) (lf 14362214486) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 66526963769417)) (node (node (lf 139273) (lf 140754468700348) (lf 139273) (lf 139273)) (node (lf 11879686309) (lf 12483338298) (lf 11879686309) (lf 11879686309)) (lf 47834058006599) (lf 121510733455565)) (node (node (lf 7896026205551422750854) (lf 3227925) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11363464596172608782356) (lf 11274616849) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 100344827939109294114947140) (lf 53332689952801)) (node (node (lf 6375596055) (lf 3162431) (lf 6375596055) (lf 6375596055)) (node (lf 103916399648923) (lf 102266661453876) (lf 103916399648923) (lf 103916399648923)) (lf 14430134467) (lf 8121016421))) (node (node (node (lf 1122439) (lf 69826572574827) (lf 1122439) (lf 1122439)) (node (lf 3825541157) (lf 3482023) (lf 3825541157) (lf 3825541157)) (node (lf 1153025970560958624) (lf 136354475212896) (lf 1153025970560958624) (lf 1153025970560958624)) (lf 1117015867454570708)) (node (node (lf 5570256915) (lf 1153061708313116862) (lf 5570256915) (lf 5570256915)) (node (lf 91277957943850287122169894) (lf 15704563818) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1646665) (lf 9298154428528259072156)) (node (node (lf 32437673631771) (lf 3375389) (lf 32437673631771) (lf 32437673631771)) (node (lf 11437260579666835947558) (lf 15033171985) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 7449747535) (lf 141302345474265)) (node (node (lf 10625473221738958618640) (lf 3457353) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 68723570860077) (lf 117659958689846) (lf 68723570860077) (lf 68723570860077)) (lf 121510330785941) (lf 8121098281))) (node (node (node (lf 9887797121271134814212) (lf 7584211053) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58826892337187) (lf 3219847) (lf 58826892337187) (lf 58826892337187)) (node (lf 15235326147) (lf 138554169589866) (lf 15235326147) (lf 15235326147)) (lf 122610379350171)) (node (node (lf 29139004497941) (lf 3219847) (lf 29139004497941) (lf 29139004497941)) (node (lf 11215841098488869093392) (lf 12080021511) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 972891882211803272) (lf 69825364451359)) (node (node (lf 981871590655615122) (lf 3244331) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524279136297) (lf 11274616856) (lf 66524279136297) (lf 66524279136297)) (lf 16040714439) (lf 7181459491)) (node (node (lf 12013838499) (lf 3375445) (lf 12013838499) (lf 12013838499)) (node (lf 12685058205) (lf 12483084346) (lf 12685058205) (lf 12685058205)) (lf 12617996333166656897094) (lf 13355929156955920744490)))) (node (node (node (node (lf 548871) (lf 62129722712141) (lf 548871) (lf 548871)) (node (lf 125906229436579) (lf 3342687) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819292335) (lf 125358553464916) (lf 12819292335) (lf 12819292335)) (lf 53332287348809)) (node (node (lf 9961593105864873607174) (lf 140754200232120) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3020251173) (lf 1187845) (lf 3020251173) (lf 3020251173)) (lf 125907840311491) (lf 68725987057749)) (node (node (lf 47832446984211) (lf 3260685) (lf 47832446984211) (lf 47832446984211)) (node (lf 12148170899) (lf 15704342535) (lf 12148170899) (lf 12148170899)) (lf 981897982156300482) (lf 9371954918371161194702)) (node (node (lf 14832345237) (lf 3506487) (lf 14832345237) (lf 14832345237)) (node (lf 34638710399003) (lf 116559507521576) (lf 34638710399003) (lf 34638710399003)) (lf 5704933395) (lf 125909249589412))) (node (node (node (lf 73733) (lf 130307900350637) (lf 73733) (lf 73733)) (node (lf 56628540137507) (lf 3309929) (lf 56628540137507) (lf 56628540137507)) (node (lf 12819308705) (lf 123159932829786) (lf 12819308705) (lf 12819308705)) (lf 103972048106303450790821912)) (node (node (lf 1187977) (lf 210015244632158) (lf 1187977) (lf 1187977)) (node (lf 15906218149) (lf 14228168788) (lf 15906218149) (lf 15906218149)) (lf 98530627489893313900199942) (lf 139103053766813)) (node (node (lf 31338296188951) (lf 3211543) (lf 31338296188951) (lf 31338296188951)) (node (lf 101716973740197) (lf 12214255633) (lf 101716973740197) (lf 101716973740197)) (lf 15906480331) (lf 12986944728738600517712)) (node (node (lf 12819112095) (lf 3547567) (lf 12819112095) (lf 12819112095)) (node (lf 105015911211163) (lf 119858847760436) (lf 105015911211163) (lf 105015911211163)) (lf 8043744303020015894674) (lf 7584145481))) (node (node (node (lf 40134926082057) (lf 69826438324327) (lf 40134926082057) (lf 40134926082057)) (node (lf 92919941079177) (lf 3473779) (lf 92919941079177) (lf 92919941079177)) (node (lf 5033730115) (lf 128658162139236) (lf 5033730115) (lf 5033730115)) (lf 1794139)) (node (node (lf 12013707411) (lf 17249067261) (lf 12013707411) (lf 12013707411)) (node (lf 16040468655) (lf 16644087928) (lf 16040468655) (lf 16040468655)) (lf 5973286983) (lf 53332690034767)) (node (node (lf 10404224882845128286226) (lf 3326241) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 105015642841255) (lf 835601) (lf 105015642841255) (lf 105015642841255)) (lf 6375989319) (lf 9445746397716005126304)) (node (node (lf 15100813469) (lf 3244363) (lf 15100813469) (lf 15100813469)) (node (lf 11658617006051033448476) (lf 12214648886) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 121510330671253) (lf 13282196226605524254760))) (node (node (node (lf 1286277) (lf 811091) (lf 1286277) (lf 1286277)) (node (lf 58827831894059) (lf 3441021) (lf 58827831894059) (lf 58827831894059)) (node (lf 14161633475) (lf 17046683760) (lf 14161633475) (lf 14161633475)) (lf 999920078253867210)) (node (node (lf 83417800140907063963435012) (lf 3293443) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702697) (lf 12482723847) (lf 11879702697) (lf 11879702697)) (lf 58829979623499) (lf 123710025195735)) (node (node (lf 4093878299) (lf 3522861) (lf 4093878299) (lf 4093878299)) (node (lf 66524279119897) (lf 13422362648) (lf 66524279119897) (lf 66524279119897)) (lf 53331750412361) (lf 15369789603)) (node (node (lf 15235080355) (lf 3490133) (lf 15235080355) (lf 15235080355)) (node (lf 139100905971885) (lf 138550948364346) (lf 139100905971885) (lf 139100905971885)) (lf 12617996333166656798742) (lf 131407546245291)))) (node (node (node (node (lf 9518817198302440767492) (lf 68726792478797) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229502117) (lf 3490145) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325151) (lf 136353669906516) (lf 17114325151) (lf 17114325151)) (lf 48934106505241)) (node (node (lf 1302663) (lf 208915598770236) (lf 1302663) (lf 1302663)) (node (lf 4094009381) (lf 1089560) (lf 4094009381) (lf 4094009381)) (lf 125908377215173) (lf 68725718556749)) (node (node (lf 84023517546408279781031942) (lf 3211535) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550824099) (lf 16643981319) (lf 12550824099) (lf 12550824099)) (lf 5167996997) (lf 9371954918370892693662)) (node (node (lf 2214846491) (lf 3359035) (lf 2214846491) (lf 2214846491)) (node (lf 34638576115739) (lf 125355600674856) (lf 34638576115739) (lf 34638576115739)) (lf 6107586627) (lf 6913024071))) (node (node (node (lf 1122437) (lf 139104127590573) (lf 1122437) (lf 1122437)) (node (lf 100616656707747) (lf 3457387) (lf 100616656707747) (lf 100616656707747)) (node (lf 17248526521) (lf 14630649946) (lf 17248526521) (lf 17248526521)) (lf 123709622509769)) (node (node (lf 1204243) (lf 1720444884026638398) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 14630821978) (lf 4228259887) (lf 4228259887)) (lf 113812943986883) (lf 139103322218701)) (node (node (lf 48932092846101) (lf 3408153) (lf 48932092846101) (lf 48932092846101)) (node (lf 828761849185206420) (lf 13422362641) (lf 828761849185206420) (lf 828761849185206420)) (lf 14832738501) (lf 12986944727638820388896)) (node (node (lf 14966579355) (lf 3227973) (lf 14966579355) (lf 14966579355)) (node (lf 855787295844221082) (lf 128654940913716) (lf 855787295844221082) (lf 855787295844221082)) (lf 51133264076821) (lf 6912811049))) (node (node (node (lf 900799099506311300) (lf 69826438291503) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 828759099802173604) (lf 3375481) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5570617411) (lf 139653278580836) (lf 5570617411) (lf 5570617411)) (lf 52232909905947)) (node (node (lf 14161207443) (lf 141304224751841) (lf 14161207443) (lf 14161207443)) (node (lf 12819226791) (lf 17046741118) (lf 12819226791) (lf 12819226791)) (lf 114912455614661) (lf 69825498701911)) (node (node (lf 102814874558611) (lf 3227941) (lf 102814874558611) (lf 102814874558611)) (node (lf 828762948696850582) (lf 917521) (lf 828762948696850582) (lf 828762948696850582)) (lf 14027448523) (lf 6913040483)) (node (node (lf 2885984291) (lf 3457359) (lf 2885984291) (lf 2885984291)) (node (lf 12685107357) (lf 138550679928886) (lf 12685107357) (lf 12685107357)) (lf 990909030104334484) (lf 61030211084331))) (node (node (node (lf 1679517) (lf 1859795) (lf 1679517) (lf 1679517)) (node (lf 129204361732267) (lf 3359103) (lf 129204361732267) (lf 129204361732267)) (lf 46734143692867) (lf 999919527894007962)) (node (node (lf 117110136283283) (lf 3449251) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691421747) (lf 14227767303) (lf 3691421747) (lf 3691421747)) (lf 12175256455500821782594) (lf 123710025162959)) (node (node (lf 4093878293) (lf 3178801) (lf 4093878293) (lf 4093878293)) (node (lf 101717107974313) (lf 15033171992) (lf 101717107974313) (lf 101717107974313)) (lf 62128917192777) (lf 1876069)) (node (node (lf 1351717) (lf 3424599) (lf 1351717) (lf 1351717)) (node (lf 34638576148527) (lf 119860189937736) (lf 34638576148527) (lf 34638576148527)) (lf 122610110881943) (lf 131407411962059)))) (node (node (node (node (lf 1204359) (lf 68727060930637) (lf 1204359) (lf 1204359)) (node (lf 8412526040113757855876) (lf 3260771) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 140200551866543) (lf 123159664394326) (lf 140200551866543) (lf 140200551866543)) (lf 53332287332377)) (node (node (lf 1695903) (lf 141304224522429) (lf 1695903) (lf 1695903)) (node (lf 11879686315) (lf 12080685108) (lf 11879686315) (lf 11879686315)) (lf 8412670172895966150788) (lf 123709890978005)) (node (node (lf 819742003734659206) (lf 3326223) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 31339638579221) (lf 17046683655) (lf 31339638579221) (lf 31339638579221)) (lf 7315529805) (lf 53332690051153)) (node (node (lf 2080595991) (lf 3522875) (lf 2080595991) (lf 2080595991)) (node (lf 11584825526706189451290) (lf 136350717116456) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 14698586323) (lf 61029808365639))) (node (node (node (lf 73735) (lf 1135037413930401964) (lf 73735) (lf 73735)) (node (lf 819750800968704134) (lf 3285391) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 855787295642878112) (lf 125359358771296) (lf 855787295642878112) (lf 855787295642878112)) (lf 136904298930389)) (node (node (lf 5570207763) (lf 141304358756543) (lf 5570207763) (lf 5570207763)) (node (lf 7449468971) (lf 15301910628) (lf 7449468971) (lf 7449468971)) (lf 927851487757353094) (lf 9298167940976811344076)) (node (node (lf 84628054252196339615170568) (lf 3162395) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 34638441930775) (lf 14362001425) (lf 34638441930775) (lf 34638441930775)) (lf 1695823) (lf 141302345490649)) (node (node (lf 8191210140627843104918) (lf 3227975) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1548349) (lf 139650057355316) (lf 1548349) (lf 1548349)) (lf 12544182333624451366932) (lf 8121000009))) (node (node (node (lf 237573) (lf 139654017663182) (lf 237573) (lf 237573)) (node (lf 828759099802157192) (lf 3473785) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 97322144410151951708749891) (lf 16912449638) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 12765570287955624935450)) (node (node (lf 1220629) (lf 1157564759124410592) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 196615) (lf 1450033) (lf 1450033)) (lf 7969930299079227113608) (lf 52232909938767)) (node (node (lf 120407194820755) (lf 3309863) (lf 120407194820755) (lf 120407194820755)) (node (lf 31339772813353) (lf 16912449553) (lf 31339772813353) (lf 31339772813353)) (lf 13893198023) (lf 7181492323)) (node (node (lf 6644129827) (lf 3260753) (lf 6644129827) (lf 6644129827)) (node (lf 139100906021045) (lf 117660227125306) (lf 139100906021045) (lf 139100906021045)) (lf 48934106488855) (lf 61030076801099))) (node (node (node (lf 385041) (lf 2039929) (lf 385041) (lf 385041)) (node (lf 102816082649251) (lf 3473791) (lf 102816082649251) (lf 102816082649251)) (lf 55531042054213) (lf 68725987057755)) (node (node (lf 954862087049461892) (lf 3383707) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3959873587) (lf 14630469639) (lf 3959873587) (lf 3959873587)) (lf 129206509478091) (lf 140202833862815)) (node (node (lf 10805813403) (lf 3391797) (lf 10805813403) (lf 10805813403)) (node (lf 136901614297257) (lf 917528) (lf 136901614297257) (lf 136901614297257)) (lf 123709085556937) (lf 7315693605)) (node (node (lf 55528357437477) (lf 3359067) (lf 55528357437477) (lf 55528357437477)) (node (lf 69823216705567) (lf 128656283091016) (lf 69823216705567) (lf 69823216705567)) (lf 972895731106496662) (lf 1071986469458690250))))) (node (node (node (node (node (lf 286725) (lf 1941613) (lf 286725) (lf 286725)) (node (lf 99517145063587) (lf 3277149) (lf 99517145063587) (lf 99517145063587)) (node (lf 12819325103) (lf 117661971955796) (lf 12819325103) (lf 12819325103)) (lf 48934106603593)) (node (node (lf 385055) (lf 140754200232120) (lf 385055) (lf 385055)) (node (lf 1053937981860438178) (lf 1089543) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117111478853827) (lf 68725718605901)) (node (node (lf 30238650343447) (lf 3178765) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282405043) (lf 15301927012) (lf 12282405043) (lf 12282405043)) (lf 129206509461699) (lf 140202699612319)) (node (node (lf 12684894365) (lf 3359031) (lf 12684894365) (lf 12684894365)) (node (lf 1116994424628740264) (lf 100066832859176) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 5839167571) (lf 130307497435301))) (node (node (node (lf 1597603) (lf 110016824881924623227781164) (lf 1597603) (lf 1597603)) (node (lf 30239724216359) (lf 3424615) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819341497) (lf 136353804124246) (lf 12819341497) (lf 12819341497)) (lf 53332287234073)) (node (node (lf 270353) (lf 139104060407996) (lf 270353) (lf 270353)) (node (lf 12685025453) (lf 13422362629) (lf 12685025453) (lf 12685025453)) (lf 56630687899719) (lf 139103053766869)) (node (node (lf 18143619768341) (lf 3277077) (lf 18143619768341) (lf 18143619768341)) (node (lf 11363446580124630417428) (lf 11275477032) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027432139) (lf 53332555800657)) (node (node (lf 6375858207) (lf 3277119) (lf 6375858207) (lf 6375858207)) (node (lf 103916399583387) (lf 109963242962996) (lf 103916399583387) (lf 103916399583387)) (lf 14430134419) (lf 6913040457))) (node (node (node (lf 1237127) (lf 69826572574823) (lf 1237127) (lf 1237127)) (node (lf 2751766537) (lf 3359091) (lf 2751766537) (lf 2751766537)) (node (lf 1153024871049330848) (lf 138553498501216) (lf 1153024871049330848) (lf 1153024871049330848)) (lf 1117012018962530504)) (node (node (lf 82814444134824463330082835) (lf 140203706269886) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879702699) (lf 917509) (lf 11879702699) (lf 11879702699)) (lf 44535120453701) (lf 9298167940976408625308)) (node (node (lf 50031738724379) (lf 3178785) (lf 50031738724379) (lf 50031738724379)) (node (lf 11437260579666835947542) (lf 15033573472) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 5302214727) (lf 9445746397716005191888)) (node (node (lf 10625756950164884652048) (lf 3539273) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 68723570860061) (lf 119858981978166) (lf 68723570860061) (lf 68723570860061)) (lf 121510599237829) (lf 7583899689))) (node (node (node (lf 1286289) (lf 62129856946257) (lf 1286289) (lf 1286289)) (node (lf 58827831877675) (lf 3375485) (lf 58827831877675) (lf 58827831877675)) (node (lf 13624729795) (lf 139653681234026) (lf 13624729795) (lf 13624729795)) (lf 121510733439131)) (node (node (lf 46731190542357) (lf 3227907) (lf 46731190542357) (lf 46731190542357)) (node (lf 11216124826914795126800) (lf 12080701492) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1663051) (lf 69825364418639)) (node (node (lf 1286173) (lf 3260715) (lf 1286173) (lf 1286173)) (node (lf 66524279136281) (lf 12080021528) (lf 66524279136281) (lf 66524279136281)) (lf 16040845519) (lf 106993846205060452603936802)) (node (node (lf 15235063971) (lf 3391829) (lf 15235063971) (lf 15235063971)) (node (lf 16980091061) (lf 128655343566906) (lf 16980091061) (lf 16980091061)) (lf 103366625961301253300994070) (lf 13355938164155175485482)))) (node (node (node (node (lf 286739) (lf 62129722712109) (lf 286739) (lf 286739)) (node (lf 99517413531813) (lf 3375457) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292319) (lf 14227914836) (lf 12819292319) (lf 12819292319)) (lf 66526963769431)) (node (node (lf 1302673) (lf 2072701) (lf 1302673) (lf 1302673)) (node (lf 4094009387) (lf 1089553) (lf 4094009387) (lf 4094009387)) (lf 125908377182403) (lf 53332555767837)) (node (node (lf 47832447049751) (lf 3293453) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550856883) (lf 15704580202) (lf 12550856883) (lf 12550856883)) (lf 1053955576194228418) (lf 8265145767599913156766)) (node (node (lf 14832607389) (lf 3522871) (lf 14832607389) (lf 14832607389)) (node (lf 33539064487979) (lf 117659019165736) (lf 33539064487979) (lf 33539064487979)) (lf 6107619411) (lf 1062975421309026468))) (node (node (node (lf 172037) (lf 139104127639757) (lf 172037) (lf 172037)) (node (lf 56628540203047) (lf 3359083) (lf 56628540203047) (lf 56628540203047)) (node (lf 17248542905) (lf 125358956118106) (lf 17248542905) (lf 17248542905)) (lf 123709622509781)) (node (node (lf 1319057) (lf 210015244632126) (lf 1319057) (lf 1319057)) (node (lf 15906349229) (lf 14362001413) (lf 15906349229) (lf 15906349229)) (lf 98531217785703672605851654) (lf 123709890928845)) (node (node (lf 48930482233367) (lf 3227927) (lf 48930482233367) (lf 48930482233367)) (node (lf 103915996881045) (lf 12215001142) (lf 103915996881045) (lf 103915996881045)) (lf 14027432133) (lf 12986944728738600517664)) (node (node (lf 14966595743) (lf 3490115) (lf 14966595743) (lf 14966595743)) (node (lf 102816351084699) (lf 123157382692916) (lf 102816351084699) (lf 102816351084699)) (lf 1744981) (lf 7584145449))) (node (node (node (lf 79791760533807327459983364) (lf 69826438324303) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318121808009) (lf 3506547) (lf 97318121808009) (lf 97318121808009)) (node (lf 5570601027) (lf 15301738596) (lf 5570601027) (lf 5570601027)) (lf 52233044189259)) (node (node (lf 14161191059) (lf 141304358969569) (lf 14161191059) (lf 14161191059)) (node (lf 11745452199) (lf 16912449541) (lf 11745452199) (lf 11745452199)) (lf 5436416069) (lf 69825498701915)) (node (node (lf 10404368998033204142098) (lf 3457315) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 100617327796375) (lf 1187942) (lf 100617327796375) (lf 100617327796375)) (lf 7449731143) (lf 9445746397715736690848)) (node (node (lf 1008894837821505680) (lf 3260747) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 11658900734477227884572) (lf 128655075131446) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 990910679573217476) (lf 1925227))) (node (node (node (lf 1417349) (lf 811059) (lf 1417349) (lf 1417349)) (node (lf 58827831861283) (lf 3473789) (lf 58827831861283) (lf 58827831861283)) (node (lf 15235375299) (lf 138555109113976) (lf 15235375299) (lf 15235375299)) (lf 999920078253867162)) (node (node (lf 83418980732527781374738436) (lf 3326211) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879686313) (lf 12483354682) (lf 11879686313) (lf 11879686313)) (lf 58829174300739) (lf 123710025195727)) (node (node (lf 6241361947) (lf 3408175) (lf 6241361947) (lf 6241361947)) (node (lf 66524279021593) (lf 14227767320) (lf 66524279021593) (lf 66524279021593)) (lf 62128917192783) (lf 15772442819)) (node (node (lf 12013887651) (lf 3539285) (lf 12013887651) (lf 12013887651)) (node (lf 139100905971869) (lf 139650460008506) (lf 139100905971869) (lf 139100905971869)) (lf 12617996332616565440534) (lf 130307900334283)))) (node (node (node (node (lf 1204357) (lf 68726792478765) (lf 1204357) (lf 1204357)) (node (lf 6641602578041397330052) (lf 3514795) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 105015911309487) (lf 138552693194836) (lf 105015911309487) (lf 105015911309487)) (lf 66526426882073)) (node (node (lf 1433735) (lf 208915598639164) (lf 1433735) (lf 1433735)) (node (lf 7315234853) (lf 11274616837) (lf 7315234853) (lf 7315234853)) (lf 125908377247941) (lf 68725718556701)) (node (node (lf 118208171532435) (lf 3244303) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550824083) (lf 16644104312) (lf 12550824083) (lf 12550824083)) (lf 7315497035) (lf 9371950412022486253726)) (node (node (lf 2214846487) (lf 3391803) (lf 2214846487) (lf 2214846487)) (node (lf 32439015923739) (lf 11275124776) (lf 32439015923739) (lf 32439015923739)) (lf 6107586579) (lf 7449927751))) (node (node (node (lf 1220741) (lf 1135037413930598604) (lf 1220741) (lf 1220741)) (node (lf 100617059377319) (lf 3178861) (lf 100617059377319) (lf 100617059377319)) (node (lf 17248526513) (lf 136354072559706) (lf 17248526513) (lf 17248526513)) (lf 136904298930391)) (node (node (lf 1543675923) (lf 1720444884026638398) (lf 1543675923) (lf 1543675923)) (node (lf 7449485359) (lf 15033171973) (lf 7449485359) (lf 7449485359)) (lf 118210990497987) (lf 139103322218653)) (node (node (lf 84626873552489231146975240) (lf 3424537) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 846776247694688404) (lf 13422960712) (lf 846776247694688404) (lf 846776247694688404)) (lf 15906480325) (lf 123710025212121)) (node (node (lf 12819095703) (lf 3342661) (lf 12819095703) (lf 12819095703)) (node (lf 855787295844155546) (lf 12080513076) (lf 855787295844155546) (lf 855787295844155546)) (lf 51132995510293) (lf 8121098341))) (node (node (node (lf 237585) (lf 110620845065368920025317422) (lf 237585) (lf 237585)) (node (lf 792726454291169416) (lf 3408249) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6644359235) (lf 15704342630) (lf 6644359235) (lf 6644359235)) (lf 50033349713947)) (node (node (lf 12013756563) (lf 17249050873) (lf 12013756563) (lf 12013756563)) (node (lf 16040452263) (lf 139271) (lf 16040452263) (lf 16040452263)) (lf 119310502125765) (lf 53332690001951)) (node (node (lf 120407060603027) (lf 3309861) (lf 120407060603027) (lf 120407060603027)) (node (lf 855785096552431766) (lf 1187952) (lf 855785096552431766) (lf 855785096552431766)) (lf 14027448519) (lf 7181475939)) (node (node (lf 6644080675) (lf 3490127) (lf 6644080675) (lf 6644080675)) (node (lf 16980091067) (lf 139650191573046) (lf 16980091067) (lf 16980091067)) (lf 990910679573102740) (lf 59930565173323))) (node (node (node (lf 1679533) (lf 1859763) (lf 1679533) (lf 1679533)) (node (lf 102815948431523) (lf 3383707) (lf 102815948431523) (lf 102815948431523)) (lf 46734412128323) (lf 1810525)) (node (node (lf 117110136348821) (lf 3482023) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959857203) (lf 14228185172) (lf 3959857203) (lf 3959857203)) (lf 12175328513094859710530) (lf 140202833862871)) (node (node (lf 6241361941) (lf 3211569) (lf 6241361941) (lf 6241361941)) (node (lf 136901614297269) (lf 15301640216) (lf 136901614297269) (lf 136901614297269)) (lf 101553310987325458780586000) (lf 59930162520133)) (node (node (lf 29139809902627) (lf 3490135) (lf 29139809902627) (lf 29139809902627)) (node (lf 34638576148511) (lf 123158724870216) (lf 34638576148511) (lf 34638576148511)) (lf 122609976631447) (lf 131407411962027)))) (node (node (node (node (lf 1335431) (lf 68727060930605) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 3309923) (lf 1368103) (lf 1368103)) (node (lf 140200551866527) (lf 125358687682646) (lf 140200551866527) (lf 140200551866527)) (lf 66526426865737)) (node (node (lf 1695919) (lf 139104127525053) (lf 1695919) (lf 1695919)) (node (lf 11611234469) (lf 12214255621) (lf 11611234469) (lf 11611234469)) (lf 1630279) (lf 123709890977997)) (node (node (lf 963857191810515078) (lf 3490067) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 33538661834773) (lf 17046757502) (lf 33538661834773) (lf 33538661834773)) (lf 6241755205) (lf 53332690051105)) (node (node (lf 4228112411) (lf 3178813) (lf 4228112411) (lf 4228112411)) (node (lf 11584834533905444192282) (lf 138549740404776) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 14295916739) (lf 56631493189671))) (node (node (node (lf 188423) (lf 1135037413527748780) (lf 188423) (lf 188423)) (node (lf 819750800901554310) (lf 3309935) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1153025970829459632) (lf 15033221216) (lf 1153025970829459632) (lf 1153025970829459632)) (lf 136903762026697)) (node (node (lf 1812127763) (lf 140754603065566) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 835589) (lf 4228243495) (lf 4228243495)) (lf 963880284776317062) (lf 8265136760400524181660)) (node (node (lf 84628054252200188107210760) (lf 3195163) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 31339772698647) (lf 14362484822) (lf 31339772698647) (lf 31339772698647)) (lf 5436465227) (lf 123710025179297)) (node (node (lf 1318945) (lf 3342663) (lf 1318945) (lf 1318945)) (node (lf 33539064504365) (lf 102266795671606) (lf 33539064504365) (lf 33539064504365)) (lf 12544200348022960848916) (lf 8120999977))) (node (node (node (lf 368669) (lf 139654017663150) (lf 368669) (lf 368669)) (node (lf 1400875) (lf 3506553) (lf 1400875) (lf 1400875)) (node (lf 13356277955) (lf 17046683750) (lf 13356277955) (lf 13356277955)) (lf 12765561280206010400794)) (node (node (lf 29138736029715) (lf 3162371) (lf 29138736029715) (lf 29138736029715)) (node (lf 26941189365801) (lf 1105944) (lf 26941189365801) (lf 26941189365801)) (lf 936859236700815496) (lf 69825364451415)) (node (node (lf 120409073901723) (lf 3457321) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339772813337) (lf 16912621692) (lf 31339772813337) (lf 31339772813337)) (lf 14966972619) (lf 6913024067)) (node (node (lf 87650737709102135901454371) (lf 3342673) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 139100906021037) (lf 119859250413626) (lf 139100906021037) (lf 139100906021037)) (lf 52232641470535) (lf 61030076801067))) (node (node (node (lf 647185) (lf 206716306915384) (lf 647185) (lf 647185)) (node (lf 129204361715875) (lf 3506559) (lf 129204361715875) (lf 129204361715875)) (lf 55531042086981) (lf 53332555816989)) (node (node (lf 954862087519248516) (lf 3178761) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 3691405347) (lf 14630838362) (lf 3691405347) (lf 3691405347)) (lf 120410282221763) (lf 122610245099727)) (node (node (lf 10537361557) (lf 3424565) (lf 10537361557) (lf 10537361557)) (node (lf 12416622761) (lf 16643981336) (lf 12416622761) (lf 12416622761)) (lf 941365585509941392) (lf 13134568224772871192612)) (node (node (lf 55528894308389) (lf 3391835) (lf 55528894308389) (lf 55528894308389)) (node (lf 69823216672815) (lf 13422690376) (lf 69823216672815) (lf 69823216672815)) (lf 999917878962077846) (lf 1071986469458690218))))) (node (node (node (node (node (lf 155655) (lf 62129722712165) (lf 155655) (lf 155655)) (node (lf 125905424130211) (lf 3342685) (lf 125905424130211) (lf 125905424130211)) (node (lf 12819325087) (lf 119860995244116) (lf 12819325087) (lf 12819325087)) (lf 66526426882133)) (node (node (lf 647199) (lf 16711876792) (lf 647199) (lf 647199)) (node (lf 1053944578930204834) (lf 1106053) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 125907571876035) (lf 68725718605853)) (node (node (lf 47830836387863) (lf 3195149) (lf 47830836387863) (lf 47830836387863)) (node (lf 12550840499) (lf 835591) (lf 12550840499) (lf 12550840499)) (lf 129207314800843) (lf 140202699579599)) (node (node (lf 14832378013) (lf 3408183) (lf 14832378013) (lf 14832378013)) (node (lf 1531963) (lf 102265856147496) (lf 1531963) (lf 1531963)) (lf 6107603027) (lf 129757741859012))) (node (node (node (lf 873787397950718084) (lf 139104127639781) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628003282983) (lf 3457383) (lf 56628003282983) (lf 56628003282983)) (node (lf 12819341473) (lf 138552827412566) (lf 12819341473) (lf 12819341473)) (lf 66526963769369)) (node (node (lf 401425) (lf 2089087) (lf 401425) (lf 401425)) (node (lf 15906250925) (lf 13422862408) (lf 15906250925) (lf 15906250925)) (lf 56630687883331) (lf 121510733455517)) (node (node (lf 31337759301653) (lf 3326229) (lf 31337759301653) (lf 31337759301653)) (node (lf 11363464594523139899412) (lf 12080021521) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 13758980293) (lf 53332555800609)) (node (node (lf 10805829787) (lf 3309887) (lf 10805829787) (lf 10805829787)) (node (lf 105015911276715) (lf 116560312827956) (lf 105015911276715) (lf 105015911276715)) (lf 14698569923) (lf 6913040425))) (node (node (node (lf 1368199) (lf 69826572574799) (lf 1368199) (lf 1368199)) (node (lf 89462576903014139050622984) (lf 3391859) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1597507) (lf 139653010145376) (lf 1597507) (lf 1597507)) (lf 1117015867454570696)) (node (node (lf 10134659219) (lf 141304359002361) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 1089648) (lf 11879702695) (lf 11879702695)) (lf 4899528773) (lf 1826911)) (node (node (lf 50031738740763) (lf 3211553) (lf 50031738740763) (lf 50031738740763)) (node (lf 11437233557518980268054) (lf 15301640209) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 6375989323) (lf 8302034753247350751392)) (node (node (lf 10805829789) (lf 3162443) (lf 10805829789) (lf 10805829789)) (node (lf 68723570810925) (lf 123157516910646) (lf 68723570810925) (lf 68723570810925)) (lf 121510599237781) (lf 8120770601))) (node (node (node (lf 1417361) (lf 7584211025) (lf 1417361) (lf 1417361)) (node (lf 32438747488291) (lf 3391869) (lf 32438747488291) (lf 32438747488291)) (node (lf 14161600707) (lf 16643981424) (lf 14161600707) (lf 14161600707)) (lf 121510733373595)) (node (node (lf 46732801155093) (lf 3252619) (lf 46732801155093) (lf 46732801155093)) (node (lf 11216124826914660876304) (lf 12214255623) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 58829174317131) (lf 69825364418591)) (node (node (lf 2214830107) (lf 3309867) (lf 2214830107) (lf 2214830107)) (node (lf 31339638497305) (lf 12214255640) (lf 31339638497305) (lf 31339638497305)) (lf 8781650092566125297862) (lf 15772459235)) (node (node (lf 11476983971) (lf 3424597) (lf 11476983971) (lf 11476983971)) (node (lf 16980091053) (lf 12483166266) (lf 16980091053) (lf 16980091053)) (lf 12617996333166656897046) (lf 131407546245347)))) (node (node (node (node (lf 548883) (lf 68726792478821) (lf 548883) (lf 548883)) (node (lf 125905692598437) (lf 3408225) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325175) (lf 128657088397396) (lf 17114325175) (lf 17114325175)) (lf 53332287348761)) (node (node (lf 1433745) (lf 68726792364093) (lf 1433745) (lf 1433745)) (node (lf 7315234859) (lf 1187973) (lf 7315234859) (lf 7315234859)) (lf 117111747322053) (lf 68725987057741)) (node (node (lf 84022336846697872777953286) (lf 3326221) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388643) (lf 917511) (lf 12282388643) (lf 12282388643)) (lf 1679437) (lf 9371954918371161194654)) (node (node (lf 8117414157133615939732) (lf 3178809) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 33539064487963) (lf 119858042454056) (lf 33539064487963) (lf 33539064487963)) (lf 5839151171) (lf 129757741613220))) (node (node (node (lf 303109) (lf 139104127639725) (lf 303109) (lf 303109)) (node (lf 88858040197222780681601030) (lf 3391851) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 17248542897) (lf 14630568026) (lf 17248542897) (lf 17248542897)) (lf 119311441764553)) (node (node (lf 1450129) (lf 210015244501054) (lf 1450129) (lf 1450129)) (node (lf 8707709976289488486564) (lf 14362386518) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 98531217821732469624815622) (lf 139103322218709)) (node (node (lf 48932092846103) (lf 3277079) (lf 48932092846103) (lf 48932092846103)) (node (lf 846777897163571364) (lf 12482723857) (lf 846777897163571364) (lf 846777897163571364)) (lf 14832771277) (lf 12986944728738600452128)) (node (node (lf 10671579287) (lf 3178821) (lf 10671579287) (lf 10671579287)) (node (lf 7010609527555859234970) (lf 125356405981236) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 48933972369429) (lf 8121016393))) (node (node (node (lf 79791760605864921497911300) (lf 69826438324271) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716168319113) (lf 3539315) (lf 101716168319113) (lf 101716168319113)) (node (lf 6644342851) (lf 136354743648356) (lf 6644342851) (lf 6644342851)) (lf 52233044189211)) (node (node (lf 10403111059) (lf 17249067257) (lf 10403111059) (lf 10403111059)) (node (lf 12819226795) (lf 16912523388) (lf 12819226795) (lf 12819226795)) (lf 44535120437257) (lf 53332690034719)) (node (node (lf 102815008792731) (lf 3522851) (lf 102815008792731) (lf 102815008792731)) (node (lf 855785096552530086) (lf 15704342545) (lf 855785096552530086) (lf 855785096552530086)) (lf 7449862223) (lf 9445746396616225063072)) (node (node (lf 1335331) (lf 3342667) (lf 1335331) (lf 1335331)) (node (lf 12685107381) (lf 12214730806) (lf 12685107381) (lf 12685107381)) (lf 990910679573217428) (lf 61030211084387))) (node (node (node (lf 1679493) (lf 679987) (lf 1679493) (lf 1679493)) (node (lf 10994736874783114616866) (lf 3506557) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 8338874188302428700867) (lf 139654620758136) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 999920078253801626)) (node (node (lf 99516339626131) (lf 3350935) (lf 99516339626131) (lf 99516339626131)) (node (lf 797232803100295312) (lf 13422362631) (lf 797232803100295312) (lf 797232803100295312)) (lf 58829979639883) (lf 140202833862875)) (node (node (lf 2214830101) (lf 3440943) (lf 2214830101) (lf 2214830101)) (node (lf 11511308765289750265880) (lf 14362001432) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 53331750395977) (lf 15772442787)) (node (node (lf 15235113123) (lf 3359063) (lf 15235113123) (lf 15235113123)) (node (lf 9298010295745849426076) (lf 116561655005256) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 119311441748119) (lf 130307900334251)))) (node (node (node (node (lf 1335429) (lf 68727060930661) (lf 1335429) (lf 1335429)) (node (lf 8412490009117514285188) (lf 3195235) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 105015911309471) (lf 139652204838996) (lf 105015911309471) (lf 105015911309471)) (lf 53332287332425)) (node (node (lf 1695879) (lf 1711436585126035516) (lf 1695879) (lf 1695879)) (node (lf 7315365933) (lf 11275378728) (lf 7315365933) (lf 7315365933)) (lf 7822338331541218279556) (lf 105180088500219139439820828)) (node (node (lf 118209782145171) (lf 3260687) (lf 118209782145171) (lf 118209782145171)) (node (lf 6863008549520194945170) (lf 16912449543) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 5436448837) (lf 1843297)) (node (node (lf 4228128799) (lf 3440955) (lf 4228128799) (lf 4228128799)) (node (lf 11584834534455804051498) (lf 128654135607336) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 102157552558725185994768402) (lf 7449927719))) (node (node (node (lf 1351813) (lf 1135037413930598572) (lf 1351813) (lf 1351813)) (node (lf 100617059360931) (lf 3309933) (lf 100617059360931) (lf 100617059360931)) (node (lf 17248526497) (lf 138553095848026) (lf 17248526497) (lf 17248526497)) (lf 136903762043081)) (node (node (lf 1812111379) (lf 141304358887647) (lf 1812111379) (lf 1812111379)) (node (lf 3154468903) (lf 15033475168) (lf 3154468903) (lf 3154468903)) (lf 118211393167559) (lf 139103053717709)) (node (node (lf 84628054144109948558278664) (lf 3490073) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 846777897163456660) (lf 14227767313) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906611405) (lf 141302345490653)) (node (node (lf 14966579351) (lf 3162439) (lf 14966579351) (lf 14966579351)) (node (lf 846779546229620890) (lf 136351522422836) (lf 846779546229620890) (lf 846779546229620890)) (lf 12544200349672429731908) (lf 7584129097))) (node (node (node (lf 368657) (lf 140203773485263) (lf 368657) (lf 368657)) (node (lf 828755251310133384) (lf 3424633) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5570650179) (lf 917606) (lf 5570650179) (lf 5570650179)) (lf 12765570287955625001034)) (node (node (lf 14161240211) (lf 17249050849) (lf 14161240211) (lf 14161240211)) (node (lf 16040583343) (lf 1187847) (lf 16040583343) (lf 16040583343)) (lf 119310502125705) (lf 69825498701903)) (node (node (lf 120409073885339) (lf 3211559) (lf 120409073885339) (lf 120409073885339)) (node (lf 855784546461073558) (lf 16643981329) (lf 855784546461073558) (lf 855784546461073558)) (lf 14966989007) (lf 6778806339)) (node (node (lf 2886000675) (lf 3178833) (lf 2886000675) (lf 2886000675)) (node (lf 103916399665325) (lf 109963645616186) (lf 103916399665325) (lf 103916399665325)) (lf 1761367) (lf 59930565173291))) (node (node (node (lf 918828892453732484) (lf 1728691) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204227498147) (lf 3408255) (lf 129204227498147) (lf 129204227498147)) (lf 55531042021443) (lf 53332555817045)) (node (node (lf 810733704834072708) (lf 3514795) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3557187619) (lf 14362001415) (lf 3557187619) (lf 3557187619)) (lf 113813212455107) (lf 123710025162911)) (node (node (lf 6241624093) (lf 3244337) (lf 6241624093) (lf 6241624093)) (node (lf 12416639145) (lf 835608) (lf 12416639145) (lf 12416639145)) (lf 101553901283135817486237712) (lf 59930162520101)) (node (node (lf 55528894275619) (lf 3539287) (lf 55528894275619) (lf 55528894275619)) (node (lf 69823216705591) (lf 125357748158536) (lf 69823216705591) (lf 69823216705591)) (lf 999917878962176198) (lf 131407411765419)))) (node (node (node (node (lf 1597575) (lf 68726792429645) (lf 1597575) (lf 1597575)) (node (lf 25841275035683) (lf 3375461) (lf 25841275035683) (lf 25841275035683)) (node (lf 140200551833775) (lf 14362132566) (lf 140200551833775) (lf 140200551833775)) (lf 48933972287513)) (node (node (lf 927837191354318982) (lf 140754468831452) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12684992683) (lf 12214902838) (lf 12684992683) (lf 12684992683)) (lf 43435608825923) (lf 139103322218715)) (node (node (lf 963870385950048390) (lf 3178773) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 33538661720085) (lf 196625) (lf 33538661720085) (lf 33538661720085)) (lf 7315497029) (lf 53332690018385)) (node (node (lf 6375596059) (lf 3277117) (lf 6375596059) (lf 6375596059)) (node (lf 105016045559963) (lf 139649252048936) (lf 105016045559963) (lf 105016045559963)) (lf 14295916691) (lf 13208364209366475784230))) (node (node (node (lf 319495) (lf 1957999) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 3408241) (lf 1384489) (lf 1384489)) (node (lf 1153025970829459616) (lf 128657893703776) (lf 1153025970829459616) (lf 1153025970829459616)) (lf 136904298930377)) (node (node (lf 3422740499) (lf 140754603065534) (lf 3422740499) (lf 3422740499)) (node (lf 7449468967) (lf 1089638) (lf 7449468967) (lf 7449468967)) (lf 963883583378350214) (lf 9298167940976811344028)) (node (node (lf 84628054252200188107194376) (lf 3244315) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 34638307680279) (lf 14630469649) (lf 34638307680279) (lf 34638307680279)) (lf 5436465223) (lf 141302345490641)) (node (node (lf 53328528793625) (lf 3408201) (lf 53328528793625) (lf 53328528793625)) (node (lf 33539064504349) (lf 109963377180726) (lf 33539064504349) (lf 33539064504349)) (lf 12544200349672429617172) (lf 6778593321))) (node (node (node (lf 630813) (lf 131407344681134) (lf 630813) (lf 630813)) (node (lf 58827026571307) (lf 3539321) (lf 58827026571307) (lf 58827026571307)) (node (lf 13624713411) (lf 15704391786) (lf 13624713411) (lf 13624713411)) (lf 12765570287405265141786)) (node (node (lf 46730922074131) (lf 3187075) (lf 46730922074131) (lf 46730922074131)) (node (lf 62125695688749) (lf 11274616839) (lf 62125695688749) (lf 62125695688749)) (lf 972888033719779464) (lf 52232909938719)) (node (node (lf 120409073868947) (lf 3162411) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279136309) (lf 17046683665) (lf 66524279136309) (lf 66524279136309)) (lf 16040714443) (lf 6913024035)) (node (node (lf 11208532131) (lf 3162451) (lf 11208532131) (lf 11208532131)) (node (lf 139100906021021) (lf 123157785346106) (lf 139100906021021) (lf 139100906021021)) (lf 52232641470487) (lf 13355938164705535475786))) (node (node (node (lf 253959) (lf 141303956054201) (lf 253959) (lf 253959)) (node (lf 129205167055019) (lf 3539327) (lf 129205167055019) (lf 129205167055019)) (lf 97926090784102505085681668) (lf 51133398294605)) (node (node (lf 1237015) (lf 3211529) (lf 1237015) (lf 1237015)) (node (lf 3691405331) (lf 15033171975) (lf 3691405331) (lf 3691405331)) (lf 129206375243971) (lf 140202699612375)) (node (node (lf 12684861595) (lf 3473717) (lf 12684861595) (lf 12684861595)) (node (lf 16711622837) (lf 16912449560) (lf 16711622837) (lf 16711622837)) (lf 1008921229322190992) (lf 130307497681093)) (node (node (lf 55528894341157) (lf 3440987) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216672799) (lf 136352864600136) (lf 69823216672799) (lf 69823216672799)) (lf 999917328870719638) (lf 1071986469458493610))))) (node (node (node (node (node (lf 286727) (lf 68727060930667) (lf 286727) (lf 286727)) (node (lf 125905692565667) (lf 3318163) (lf 125905692565667) (lf 125905692565667)) (node (lf 17114325179) (lf 123159530176596) (lf 17114325179) (lf 17114325179)) (lf 48934106603545)) (node (node (lf 647215) (lf 140754200232120) (lf 647215) (lf 647215)) (node (lf 1417261) (lf 139269) (lf 1417261) (lf 1417261)) (lf 117111747289283) (lf 53332555767885)) (node (node (lf 47832447000599) (lf 3244301) (lf 47832447000599) (lf 47832447000599)) (node (lf 12148170915) (lf 1106022) (lf 12148170915) (lf 12148170915)) (lf 129207314768067) (lf 140202699579551)) (node (node (lf 12684861589) (lf 3424567) (lf 12684861589) (lf 12684861589)) (node (lf 34638710399019) (lf 109962437656616) (lf 34638710399019) (lf 34638710399019)) (lf 5704933443) (lf 129757741858980))) (node (node (node (lf 1089541) (lf 130307900350669) (lf 1089541) (lf 1089541)) (node (lf 56628540153895) (lf 3228009) (lf 56628540153895) (lf 56628540153895)) (node (lf 17248542909) (lf 139652339056726) (lf 17248542909) (lf 17248542909)) (lf 66526426767385)) (node (node (lf 663569) (lf 69826438225983) (lf 663569) (lf 663569)) (node (lf 12684992677) (lf 14227767301) (lf 12684992677) (lf 12684992677)) (lf 56630687948871) (lf 139103053766861)) (node (node (lf 48929945346069) (lf 3162391) (lf 48929945346069) (lf 48929945346069)) (node (lf 11363464596172608667668) (lf 12080783412) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14832738507) (lf 53332555735073)) (node (node (lf 10805829783) (lf 3350935) (lf 10805829783) (lf 10805829783)) (node (lf 105015911276699) (lf 117659824472116) (lf 105015911276699) (lf 105015911276699)) (lf 14698569875) (lf 8121098343))) (node (node (node (lf 1630343) (lf 69826572574767) (lf 1630343) (lf 1630343)) (node (lf 97318121824421) (lf 3424627) (lf 97318121824421) (lf 97318121824421)) (node (lf 4765294659) (lf 15301656676) (lf 4765294659) (lf 4765294659)) (lf 1117015867454554312)) (node (node (lf 10403094675) (lf 141304359002337) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 16643981317) (lf 12819243183) (lf 12819243183)) (lf 5436416071) (lf 53332690034775)) (node (node (lf 50031738707987) (lf 3277089) (lf 50031738707987) (lf 50031738707987)) (node (lf 11437260579116744491030) (lf 15302008932) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7449731147) (lf 9445746397716005191840)) (node (node (lf 15100813471) (lf 3195211) (lf 15100813471) (lf 15100813471)) (node (lf 68723570810909) (lf 125356540198966) (lf 68723570810909) (lf 68723570810909)) (lf 119311307415701) (lf 13282196226605658701896))) (node (node (node (lf 1679505) (lf 13577312605488510795824) (lf 1679505) (lf 1679505)) (node (lf 58827026554915) (lf 3416479) (lf 58827026554915) (lf 58827026554915)) (node (lf 15235342531) (lf 16912449648) (lf 15235342531) (lf 15235342531)) (lf 122610245001371)) (node (node (lf 46732801187861) (lf 3260675) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702701) (lf 12214919222) (lf 11879702701) (lf 11879702701)) (lf 58829040083011) (lf 105784551419033653416149022)) (node (node (lf 1946378261) (lf 3457325) (lf 1946378261) (lf 1946378261)) (node (lf 66524279119913) (lf 12482723864) (lf 66524279119913) (lf 66524279119913)) (lf 1712209) (lf 15369789635)) (node (node (lf 12013854883) (lf 3473749) (lf 12013854883) (lf 12013854883)) (node (lf 16980091037) (lf 136351925076026) (lf 16980091037) (lf 16980091037)) (lf 12617969311018801217558) (lf 131407546245323)))) (node (node (node (node (lf 548899) (lf 59930565189677) (lf 548899) (lf 548899)) (node (lf 125906229469349) (lf 3440993) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325167) (lf 14227996756) (lf 17114325167) (lf 17114325167)) (lf 66526426882121)) (node (node (lf 1695889) (lf 208915598770268) (lf 1695889) (lf 1695889)) (node (lf 3288703013) (lf 196613) (lf 3288703013) (lf 3288703013)) (lf 125907840344261) (lf 68725987057693)) (node (node (lf 84023517438318590189256710) (lf 3162383) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282388627) (lf 1106032) (lf 12282388627) (lf 12282388627)) (lf 5436448843) (lf 9371954918371161129118)) (node (node (lf 1302559) (lf 3211577) (lf 1302559) (lf 1302559)) (node (lf 34638576115755) (lf 123156577386536) (lf 34638576115755) (lf 34638576115755)) (lf 5839151123) (lf 7449927779))) (node (node (node (lf 565253) (lf 139104127590605) (lf 565253) (lf 565253)) (node (lf 96218610196643) (lf 3441003) (lf 96218610196643) (lf 96218610196643)) (node (lf 12685090977) (lf 128657491050586) (lf 12685090977) (lf 12685090977)) (lf 136903762043093)) (node (node (lf 1712273) (lf 1720444884026638398) (lf 1712273) (lf 1712273)) (node (lf 1433647) (lf 14630469637) (lf 1433647) (lf 1433647)) (lf 98531217821735768159698950) (lf 123709890928797)) (node (node (lf 48930482233365) (lf 3375385) (lf 48930482233365) (lf 48930482233365)) (node (lf 846777897163571348) (lf 12483436602) (lf 846777897163571348) (lf 846777897163571348)) (lf 15906513101) (lf 12986944728738332016672)) (node (node (lf 12819095707) (lf 3195205) (lf 12819095707) (lf 12819095707)) (node (lf 855787295844221098) (lf 12080431156) (lf 855787295844221098) (lf 855787295844221098)) (lf 51132995624981) (lf 8121016361))) (node (node (node (lf 756683911430455428) (lf 69826438291535) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 6789194545579406164104) (lf 3252619) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5033746499) (lf 138553766936676) (lf 5033746499) (lf 5033746499)) (lf 51133398278171)) (node (node (lf 12013723795) (lf 17249067233) (lf 12013723795) (lf 12013723795)) (node (lf 16040452267) (lf 17046683653) (lf 16040452267) (lf 16040452267)) (lf 99135164195684672269221896) (lf 53332690001999)) (node (node (lf 120407194837147) (lf 3178789) (lf 120407194837147) (lf 120407194837147)) (node (lf 855785096552530070) (lf 15704662122) (lf 855785096552530070) (lf 855785096552530070)) (lf 100949364644900102929465414) (lf 1859683)) (node (node (lf 2617548835) (lf 3457357) (lf 2617548835) (lf 2617548835)) (node (lf 12685107373) (lf 136351656640566) (lf 12685107373) (lf 12685107373)) (lf 972894631594852500) (lf 61030211084363))) (node (node (node (lf 1417373) (lf 203416228479026) (lf 1417373) (lf 1417373)) (node (lf 102816082665643) (lf 3539325) (lf 102816082665643) (lf 102816082665643)) (node (lf 1613893) (lf 139654889193596) (lf 1613893) (lf 1613893)) (lf 990912328639266970)) (node (node (lf 117108525670547) (lf 3416479) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466419) (lf 13422878792) (lf 1466419) (lf 1466419)) (lf 58829979607107) (lf 123710025195679)) (node (node (lf 4093911069) (lf 3457327) (lf 4093911069) (lf 4093911069)) (node (lf 12416639157) (lf 14630469656) (lf 12416639157) (lf 12416639157)) (lf 62128917192781) (lf 1053967672365564066)) (node (node (lf 8338730055520019054755) (lf 3408215) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1564735) (lf 117661166649416) (lf 1564735) (lf 1564735)) (lf 122610110881991) (lf 130307900137643)))) (node (node (node (node (lf 1597573) (lf 62129722662957) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 3228003) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140200551866551) (lf 119861129461846) (lf 140200551866551) (lf 140200551866551)) (lf 66526963769429)) (node (node (lf 1433759) (lf 141304224653533) (lf 1433759) (lf 1433759)) (node (lf 90673421238059478307651620) (lf 12080021509) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8412634141899923931268) (lf 105181121531399715726917660)) (node (node (lf 118209782210711) (lf 3293455) (lf 118209782210711) (lf 118209782210711)) (node (lf 1482805) (lf 16912539772) (lf 1482805) (lf 1482805)) (lf 6241787981) (lf 53332690051161)) (node (node (lf 6375612447) (lf 3506491) (lf 6375612447) (lf 6375612447)) (node (lf 11584834534455804051482) (lf 11275206696) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 14430150867) (lf 6912794663))) (node (node (node (lf 1613957) (lf 1067481769849749676) (lf 1613957) (lf 1613957)) (node (lf 783718705347707014) (lf 3342701) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 17248493729) (lf 139652607492186) (lf 17248493729) (lf 17248493729)) (lf 123709622493385)) (node (node (lf 3422724115) (lf 141304358887615) (lf 3422724115) (lf 3422724115)) (node (lf 4228243499) (lf 15301640197) (lf 4228243499) (lf 4228243499)) (lf 118211393151171) (lf 139103053717661)) (node (node (lf 84628054252200188107210772) (lf 3522841) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1499191) (lf 14228267092) (lf 1499191) (lf 1499191)) (lf 8707854109071898132676) (lf 123710025179345)) (node (node (lf 14966841503) (lf 3211591) (lf 14966841503) (lf 14966841503)) (node (lf 855786745484361882) (lf 138550545711156) (lf 855786745484361882) (lf 855786745484361882)) (lf 12544200349672429731860) (lf 7584129065))) (node (node (node (lf 630801) (lf 140203773485231) (lf 630801) (lf 630801)) (node (lf 828759099802173576) (lf 3449251) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 6644392003) (lf 16643981414) (lf 6644392003) (lf 6644392003)) (lf 12765570287955625000986)) (node (node (lf 7748434236364146507923) (lf 17249018081) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781505959783715651750) (lf 1187975) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 972891882211819716) (lf 69825498701855)) (node (node (lf 102815008776339) (lf 3227943) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515577) (lf 16644186232) (lf 1515577) (lf 1515577)) (lf 16040730831) (lf 6778806307)) (node (node (lf 6644097059) (lf 3211601) (lf 6644097059) (lf 6644097059)) (node (lf 103916399665309) (lf 116560715481146) (lf 103916399665309) (lf 103916399665309)) (lf 52232775720983) (lf 59930564976683))) (node (node (node (lf 253969) (lf 15168323762) (lf 253969) (lf 253969)) (node (lf 129205167038635) (lf 3441023) (lf 129205167038635) (lf 129205167038635)) (lf 46734412161093) (lf 53332555817037)) (node (node (lf 954848892909928580) (lf 3547567) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3557187603) (lf 14362402902) (lf 3557187603) (lf 3557187603)) (lf 120410416455883) (lf 140202833862863)) (node (node (lf 85837127663781805736280084) (lf 3375413) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16711622839) (lf 15704342552) (lf 16711622839) (lf 16711622839)) (lf 123709085573321) (lf 7315693637)) (node (node (lf 29140078370853) (lf 3277145) (lf 29140078370853) (lf 29140078370853)) (node (lf 69823216705583) (lf 13422608456) (lf 69823216705583) (lf 69823216705583)) (lf 999917878962176150) (lf 129207851638955)))) (node (node (node (node (lf 1335443) (lf 68726792429613) (lf 1335443) (lf 1335443)) (node (lf 30239321546787) (lf 3457381) (lf 30239321546787) (lf 30239321546787)) (node (lf 140200551833759) (lf 128657222615126) (lf 140200551833759) (lf 140200551833759)) (lf 66526426865689)) (node (node (lf 1187857) (lf 140754468831420) (lf 1187857) (lf 1187857)) (node (lf 15906218155) (lf 12482723845) (lf 15906218155) (lf 15906218155)) (lf 47833655337027) (lf 123709890977949)) (node (node (lf 963870386419851398) (lf 3195157) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 11363464596172608782372) (lf 1187864) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7315628109) (lf 53332690018337)) (node (node (lf 4228112407) (lf 3309885) (lf 4228112407) (lf 4228112407)) (node (lf 103916399648939) (lf 100067638165556) (lf 103916399648939) (lf 103916399648939)) (lf 14698602707) (lf 7584145509))) (node (node (node (lf 581639) (lf 62129856929895) (lf 581639) (lf 581639)) (node (lf 2751782949) (lf 3457393) (lf 2751782949) (lf 2751782949)) (node (lf 1153025970829394080) (lf 15033303136) (lf 1153025970829394080) (lf 1153025970829394080)) (lf 1008925627905638600)) (node (node (lf 3422773267) (lf 140754602934462) (lf 3422773267) (lf 3422773267)) (node (lf 7449600047) (lf 15704342533) (lf 7449600047) (lf 7449600047)) (lf 963883583311200390) (lf 9298167940976811278492)) (node (node (lf 1269787) (lf 3277083) (lf 1269787) (lf 1269787)) (node (lf 30239992635415) (lf 14630920282) (lf 30239992635415) (lf 30239992635415)) (lf 6376005711) (lf 123710025113761)) (node (node (lf 53328528777241) (lf 3424585) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723570860085) (lf 116560447045686) (lf 68723570860085) (lf 68723570860085)) (lf 119311307530437) (lf 8121098313))) (node (node (node (lf 630829) (lf 139654017433774) (lf 630829) (lf 630829)) (node (lf 32438613270563) (lf 3187075) (lf 32438613270563) (lf 32438613270563)) (node (lf 14161584323) (lf 136355146301546) (lf 14161584323) (lf 14161584323)) (lf 122610379350219)) (node (node (lf 46732801122323) (lf 3195139) (lf 46732801122323) (lf 46732801122323)) (node (lf 62125695672361) (lf 11275395112) (lf 62125695672361) (lf 62125695672361)) (lf 972891882211819656) (lf 69825364451407)) (node (node (lf 837756402579759250) (lf 3195179) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 31339772715033) (lf 17046839422) (lf 31339772715033) (lf 31339772715033)) (lf 14966972615) (lf 7181459523)) (node (node (lf 11476967587) (lf 3227987) (lf 11476967587) (lf 11476967587)) (node (lf 12685058221) (lf 125356808634426) (lf 12685058221) (lf 12685058221)) (lf 47834326425623) (lf 13355938164705535475754))) (node (node (node (lf 385031) (lf 17181909208) (lf 385031) (lf 385031)) (node (lf 129205167022243) (lf 57349) (lf 129205167022243) (lf 129205167022243)) (lf 97926681079912863791333380) (lf 68725718605909)) (node (node (lf 30238247673875) (lf 3227913) (lf 30238247673875) (lf 30238247673875)) (node (lf 3959840803) (lf 15033491552) (lf 3959840803) (lf 3959840803)) (lf 129207314784459) (lf 122610245099679)) (node (node (lf 14832345243) (lf 3506485) (lf 14832345243) (lf 14832345243)) (node (lf 136901614280873) (lf 17046683672) (lf 136901614280873) (lf 136901614280873)) (lf 1008921229322158224) (lf 130307497681061)) (node (node (lf 88255274378863047984037892) (lf 3490139) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11732412989545260630046) (lf 138551887888456) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1777753) (lf 1062978719843958954))))))
set_option maxRecDepth 524288 in
private def p2462268 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x372c4bb4dc78da2374a4adcab3153604fc016802b12b62b1c1bb8db9069e2a5c17788750616350c54f8d1915960efc1918d7592f623c4534889111262b0c3398679100e2abc55f8d458a0e19ba4adca9b005a00ac014887b14a6296447788f312f2256c6a28d79152e0c9c1dc843d087e0dd416c8dc69a8b2a6c5598d45027e35d454f8dc986160d3c21883b09aeb2b2c43d8a5311de25e40168d0d1af22a5a6a2c13f1a8a372454b8d7505de0bcc54f8dd587a60ec26bac02d005635ba6a2c8c910f62b3c5618a510da223e453888a910862aea123ca9b0376016454380010e2a070c4a188dd127205240a58d75081a2b3c36d8dd5158e235c1238acb005a35146df8d0d152d091e46b802d0056091c54b82f31a8a0c8a6eac40d159e0fbc6e9c87b1a9a22b2123c8d5150210241f1830306de110c196835103ba091c11b4d75953600b40158d75158e0ddc46b8db9087a2a5c1dc8d45064d37462f0854b1151373e42288a89b9b294436d8dcb91f229c44564dc987c60dbc21e4dc7848a2a4a6e2c30b069d35164bf88f513d237046a24dc38c7222126e0c02f005636ea6dfc373110136f610787869b77160c2dc4db986060dcc1a74db791e6256a6a2cd45154d36d6437897714e6290a691c3711a4536ce37d85050ce136c641880749b5f1a242de4dad915221145614dab952e0c8c4bb8da991f229c44544da7870222026d2c79f156d368e49d8a611251368655d8d739ae62b1a6cfca531b3b299c5324d9b91de29944494d998c66365e46b887e9b2318bc4424d8f9b1e36426cac62f1105364e1b988849b2306ec5408377119a10341a7835308820c3416282369303213c4c04d17805e00ac68b4d8f86f2363646688809b170df44404d898c6a21fa6c3ccad12ed36162038ca69b07232c43f4d818d9622b26bdc6c50bed35e6181836f069d35c62cb862b0de617da69cc7af1525348e69c8a9292af1bfc2fe4003825604a40cc80fd1a4635dc083800312ad25562cc8d7880072a6c549821b00b2000c0008a7f07de0aec116895511c224ec0a4839107120d4c1bc8ac7005a358c54b8d2f9ada0c7a4abc0fd033204a40958d231aee041c54d8a93043634bc56383791a220d4454b82ef06162a7c6bd8957157534be07e8199025204ac6918d77020e2a6c5498d7105de086c02c8a87000229fc6b18355152e0bcc54f81491a5e105c49d8539159e2384488887b0112294415e8d7f91f229c44554d71825204ac6918d77020e2a6c549821b01fa00b40158d631ae135f628386709af70efc5658d1991a622024abc059150e00b40158003000229fc193897711f226444f68395056a08b44aa895711c2239449d8913029634640444d798d3219aa4c0c851011123de47b89809aef2aac6918a931aea2b1c55d8381110a18d456187a9154535ae6b589e29aeb2aec6b9c7a7158535c654b8d6f864635b64bc8d6b91de35a6529887a9acf0f9403a4d659a9a21ea6b1c30306e20d426b0c5b91abf23d44f44d5d91a6220a6adc3231ab327a46abca1312fd355653389e29aa70dfc4424d5186f6353e10782509a9b29446a5ca7314e1352637e85fc9a8f19e44494d458c7221fa6a1ca81004e3506187830d004934fe4698d3d86ee220269dc88106fa0c8c54b4d398f5e2aea69bcd2b152d34d617983229a670e54698c8f9132134be185835515122a0420a8413013934b6464889c9a570bcc694c02d00560c8a693c49109c13496412889e9a472aec3d58ac29a4318ec43f4d1f93e2295c53b4d1d922626e652789b89a371d644374d198b161b6425385e09a2f16142dc4d158b2e18b42fc4cf199e225e2689c3e308853446181837306a1343e46483e3113d258e51c89629a1b0bcc1df831e9a17124c2e3833307c20f7c03a4d098b0a21ba67cc52719f1341e2cb862f0bed3416224851109e211fc681c9c514be26b2680c7890f0e14cc24a4cfb8ac233ea67fc27f100133f65318a2b94e628aa67dc2d5013933e6294889c99ef21d41d0866a99eb09bc1d94cf38ed221da678ca6714a533be0858109194133b65b880e5175528965208a2499d703642db4ce9863e07c43c54ce788de1e12672c0cf10ed338e1908ce181ca2dc266fc15d0cd5333e6678c3e99bb23cc50f4cdb820e0d0a66cc2270681335e0728cd58bca16dc669ccc913d9334629a87f8999f30e43cf8c3a999b17fc2fa8c72999723bc4bc8320999323e44f04cc78b4e16940124cc58d4e01d2661c3dd195533061888313004932fe3fd8801055614a403a4cbd922232ee0308cb991c2241265bc83f187532d646d801099671dac28387fe9963004403088db14be240a657ca5f11b532b65398982995720b44158074995314143808668994f0c141e683b0994b0fd44554ca3896214042364ca1845208ac64fc0110112237c5308910993b24440444c9b911e32664788a68992f118422e87f8992b323c61f4c938916173a648c49117e5323e3d38c3a991b1e9c5e44c8b841e1e22644cbaf190f1e9c5d94c859816320e3d38c0e990317fc63985cb092231fe63f8c190c422fba63fc60b0c1e2fca63ecc7718f7313463ccc570f3e319263bcc77188e1e9c6254c778f421ecc62a4c759836182c61c4c7398e631d4601860b180d31d630b8605183131ce6088c230c023102638c033018e05ec0af808b00e9) (q (ReplayFast.packedGroup 6 0x2b2c5678ac30d1215c42de89e311de26f450684cf0e52126c36286cb127617f26fdc2f1064537de22d84b89beb0f644514ddd82ba0eda6bacd751b4137161f188a09aeb17fc6b1cac315761eac6fb4d4386ee221269cc84f115134d61bc88849a4717fc4424d15864e33260958892993329c447c8977064524ee2cf8aae8007000c6d0433d89221e1202cc40d1af1000e02c8107153604fc07e800307de36e454b837711ca0d3c54f82ef10ea350c440802d0056235c4698ab315960efc6ba8324825732644bd400380b2041c54d800302560cf41ab893b1b1a2b3a543c68919923702540cc9913c924ee0018059020e2a6c095833d127629fe1ab888092770cf41ab88d711a62acc5658ac30da222b453888f914161cbc39585710d122a8c6e98aa6867b00ac014813d125e23e4538833d1a7923962008dc491c30c2c20b83b0875b37ac54b433d91ae23345598acf025b1b44456412b8bfe184c3068ac71b2e2aca02cc003033203f402c800114fe2aac0958337022224a449588e111ca24ec489814b067a04b46918a8915022a1c53f83ad06d60da45498a971ac608cc6bc8abb081a102c567809d0a72022442888ab14e223e44f08d17154e1eb455184b51a29348e1f78d2306ae0da41a78303152d348e0008059033229fc19b81111252238449d814907120fbc00180fd1bd62a5c1818d23069d0eb601580291be904b619e800100b2066453f812b066e044449488e11276052449588e512262aac07e8a8915022a1c2ff812d0c3e18943138ddd154e2acc5518acf0b2e34542fb855f09662aec37a8d43013a0abc044884f075a0fbc1a783751a710eb65448a810bfe187c55385970bee189c5518d150abe189455986f5013a1b146ee8acf005a00ac4598a7111f225dc2048d791a6a2a5a19ec0590332000453f812b066e044449488e11276052c0a4800301fa2b1c1d683ef071236e454b833d1bd60d5c55d888111ae234c4668ab315962b3c56186cb0cf2210c3958df9915237b66a58a0a9bd700b40158029027a0c9c457c33f12610eb656380590332000453f812b066e044449488e11276052c0a4892b11ca244c555800301fa0cf41d68357115e22026efc2d10139375e2de857113ca1cc46bbc8f1141d22be5438a7f11ae234c4668ab315962b3c56186cb0cf21cac50588f914e222bc4228847011133264f4889311ea29b24c0ccc914e10eb6017802b005204f4498893311de23c44bc89e3141e34ac54b8db9075a0cec319862f15662a9c33a85bc875b103446b88d3159e2acc56586cb0cf21caa19ecac700b206640008a7f02560cdc088892911c224ec0a58649155603f42ff837711060ddc46b88cd1bda35dc5518aa71a2a12cc683855f1a861c3c205834e86770dcc441412b9556000c0cc80fd005600a454d812b06720cf419d8981158e0eb46fa4dad8daa36ae3978d738a8222a21d6c3ef027e0164543800114fe187c31286271bba2a9c5598aa3159e0fec1fa8a9f029224ec4708911011214e42cb85ff15122a04016802b1a2a17dc25986c50dea2aec04e884f1b562a040138cc1079a0eb413c802501e2035a4c0c02b0052378409e893111de25e469d493586fa220a19dc33b1b410cfe5338978867704fc02c8a87005600a40008a7f11ae234c4668ab315962b3c56183fb07ea052449d88e11222022436a88450ad636b45388a7911f223cc4978a0b13a204f43968ded1aee19cc33c8aa3154e2abc2cb8d15093619bc271854e8257000c01580291ae6260419d833f1bae04f4498893511de23d44bc8a5b025634ee016802b1a75375e6d085ff110e0e046ef49819ae6000c09f80fd1302375c1ab836311022b1a6ebc02b005204f449788f913060d0417882f9152e2a7c6eb8d85159d26066b9819901fa17fc096887f158e187c55389811bba2b3a6b9c003033200ac0148deb067635cc09e892f126a23e447a8a7114b637e45598dfb159e23340954dfb80b22a1c0008a7f115a22ac36a86cb057a371a6fcc8d7025535ce2ff8abb1ae62aec1138df7952637be1c088849bd7000c07e802b005237ac6f78acf119a2b1c1b18df590f604f46f9ca5b1be3284c49a4def805e00ac6eb835f06b60d8c5498a97158e235c4698ab315962b0c6f78aa70d1216f44f089e313ca23e447788f114e2283453488ab0e62218c4474def8c5e354a6ebc02f005600a409e892f126224d447c88ef11ea260c53889e314b6375a6f5c19901fa04b46f58acf119a37745634deb9aee2a9c4c0c5970bfe26026bbc61f0c3237aa4c0c059000217dc2fc86c5093622b455d8a7711e2261c511834110d60be44c08d77029137b631186271bd72acc46b8ac693032a1c53f89810f3937a624887889bcf21243ce4de5891a172a6f1c8f114a924e652f89389bbf377c55d4de18bfe21fa6efc2271525377630f8625154e35c45594ddb915a15344554dd98ce60ee44504dd7915a0d0443d86c510da2b1c2dc8d07154d375618283b09b8f02240a58d779222091e530893a825721ec5634003833203f4094812b000635dc083824692b70c2c6ea4247953606ec1238ab312b60fbc2068acf0da2371c56383771a7e2b2c4568a7111f225dc4f088811b4b0ddc2008a9f084e2b0c0168d0d1b822a5c5538303065a369454987c31546374e31d88849b4b083c6d28aba9b97) (ReplayFast.packedGroup 6 0x181409085830d8a19cc047808b0e222c7c728887b14a2294c47c88ef13da278c75f8ea316560394762c059164d394605680ab06ae0d8c7284d77811e022c03380630e6a1c4446486c294ab35dc52a4d638772224a66accd50e6a21fa66bcd631d453356047808b00ce018c38886c3118a21fa19dc9ed11f2282c3954121966e1b14339808f01162b5c033806302422d0c38886c306762d5c462888306ee047a19dcb3b0c0203f466a80d91d8a2c9c0728b1e82432cdc33986c50e6a048459380fd1676160c58f860719ad04860458ad702423b145ab833b023d3b1607e8b3b0b06022c56b86050bca27b447c89e10b6a047c2378ec5061200847638ec9166611e45a38331041e1f145914ec9815e02a40478ad7097e1362763c0af01520dc459187c509c22cca762c08b15ae046a090c0fd1676022c56b80d9018a048419d8b570c0a33562c18cd49d8734ec5284ec18f0a2d1a75fc1070bc93af60458ad701a2046a75dc9e1020e23e44f685e49d633ac41904eb988f216d275bc3b9063d3ad62c185b49d671b1c3944d879b0e0d0a758cd3b12ed3abe5a98ead908222a2755c5a702bd3aa61bb8b2a9d4f0de41a84e959d2a2d4a752c37f11013a8e2c185b69d431a744504e9f8bc2126c26d4e9d8a1619c274dc76f10ed3a666888b2a9d2f126425f84da9d2b1e7c5a54e8b8c763a2a749c6d111513a4654088949d1f041c58f4e8d86e60c0c1964e8b96661e8c5a54e8987de0fd421f83d3165d3a1e2c688dc9d0b161c2c48cb09d070c1c18480249d03018c546832d066a0c2407b492f930629cc4974e7f901a224273ecad51512027c06e80e3196139ee1a28227169539e617c886e9cef231444e4e758936136c31f48df94c2237a65eccbd011139ce08383449ce30bc41a14e6f8fc61f7c28984f09cdb0dfc12c4e6b81c20c826ddc0e51b7539a6362866a9207240c0304e678d8a1d22732c8931b3e21ea64dcc9b14a939367268b569cc717fc31a8b3b163e39862c18e5f81ca16da72ecb470f422d2a72dc36910f539661f783ae996b393459948dd91ba32d272bc8f913da39565a58e5389461782728ce4b1655393e64d89e49c9b1eb45a54e4b881a11026d9c0e5064128ee2cf8db290a702244298917140e28ea724c26304d6195c32a8143028e13bc2748cb0938b297c4e24e4788ba149424c4e458b3219aa721c89314c623e45388ca49c83033c08c4d6787ce359a71fc375069938e671c8e3d8d6220bc44e4e399b6238e271dc1c90d661d1a71cc89d113e1acc6b34e37917622fc2088cfa9c6b1eac62b4e338a621252718cc390c66306a717ce2d17e618cc5f74e2d8c6a18f460c4e2b8a621262709ce131c562e1c3db8bf49c571f0c3da8b909c5302ac0578b3b168618cc3a54e2798361e7c60e4e239c462e5c5c387a91725388e71187c31c4b1ec462a4e2397f61eac5fb4e218f622d2a709ce131895387670c882f1062387270fcaa50f622af270eccc500ea386e1f388a09c33227444f83e51989385e1b2804902793856613862f1829384e5fd87bd172d38463658c32998b1aa46624e0f881a22fa706c3e3065d382e43885ce9c1312143c44e078c0a3702702c22f04a9270652089c09c07200c3c24e018d8e1caa6ffc3f5025937f66aa8a529baf0a9c03a4daf80062a3a6d2c21b06a136864478d8f9a96298a6bac6d1025a35ce68f85e09adf295c4f84d6399a6178269dca7313d934de4c088a8934702241ff89151472268a543c76510ed287e016802b05e235ba504c92714be250a4dec5810bf9264629f8d728007000c6d0497985d210e248cc02f005636ba478c305079a0cb2476ca09075b02244768918800703f41d681071536000c1ab8d75025223c4440493b877e0e5a478c357005a00ac39088f1152e235c46988cd11ca2acc5658acf15862a7c36882f3077e2a1c1928aa712f218ec4778aa3141a15c439748f18e4236e41f788d711a623345598acb159e2b0c368812d14e223e4505872f0e5615c43448aa30c762a9a001c3ad020e2a6c07e80031aea23c469e48f58b161b1c32b48f191e2235c55948f1953623d443e88d3119a23945658acf15862a7c36888f1152e35e41f7812d14e223e44bb89e11b4923c601682f3077e34344bb897b11f223c44c88a7114d20e5c1cc88a911220fbc12d883d1082200c1a78abf10e61fea47acd4315350eb65558d75075a04a453f87210c6618bc31a8ab3154e2a8c017802b11a62b2c56186891bad23ce4f18a6714191c861ab8884875b2aac6ba800301fa24ec6b186330c5e2acc55383ad07de1c844f488f512fe26f454d837711ca36e469b8a9e8e432a24017802d0056009c2de86730d122b2c450889d07720f8c1f383e510062a5c03a8327105e16e44be8ab710d223cc50f877a875b18bc553863315661c84567802f00560eb46fe85bd13d223d44bf89bd1b1e2a6a4dec8811a760df41788a968e4318cc559862f154e18d4551802f005600a41d68dfd0b7a27844f188f911de29c44de88ad0d8a1c8436584cf155e126c2cf85fc9bfb00b401586730d122b2c45083b907c60f4c54b8a9f064e0bcc498c97b072e23c44ca43ad805e00ac014813d126223bc4f185bd0ce61a2456588a107720f8c1d64d6390fe24ee5558d7501fa00bc01580291ac618cc317863515662a9c55188d3119a))) (q (q (ReplayFast.packedGroup 6 0x167c2fb80cd10ee3cec33887f1119a22ea7a1cee71e862d5a7a2c3ef07ea2cbc63b83b710ee1fdc3384f4386fa2212783c1211dce2d5c05780ab00c6019c78386c29c533b9c5ab81211e861c5446b8e289e872cec7738b570d82167c090806300ce1b0c3178d070bea04544428b4b00c62a3456b808f06e60de407a8b230b9e37dc69387a5168d26fe52b89be9e8326a44c54f3f8eca1e12792c8770ff21fec28381eb1e493cf63188cb49e7700840668e9c9e731e843d68b47166618b478d4f378ce21fdc1da4f358fee0eda799c20f049d3cc604580631e5f034c0af4d41951a2b5c6a04f2d860621da795c0af01522b5c04784df09c2120c25f4ea99a9a22a2744c0ad01560fbc7448ea908813a2605680ab1d113b663048ed88d831b04794ce95168d3c6e3d68f289e0f235c3a549ed9e462d2a360c121015e27b4055806300ce3c6c35f874b0d82235c5a98f0716ad3ca66938b329e372d4c78d8ef29e0f349c7834f27841e2c9a693c0af0152349a51fca41147d3c6e5a989ed167e048403180670ce621fc44b88d10d763c6c7938b4a9e3721fc4688b43015e02a456b808f0f0a13844388767166612e42fa8b3b0c123c6a793c4910f522cca792ccc1050137f66fe85b49e2b0c2443b4e578b2e17d24f6c12113da1c543a08e57167638a43188f149aaf27a46ab83209e47210c2518f219ae622a278fcec70685395e7738b5700ce018c4f686390d8218f45998b1f166e2cfc2c587410bfe19cc78f8b5f0db6395c6898b269caf03947518e5713c13c7e4f68ee716ae2c7c03380630c721b0459b87410bfe048433988bf07de3c4c5958d13164e3c761ad8f1c9a2702b4055837d1a2516a600f80230b513c7608380e505e23a8c1a18cad13c133be1a18cef0681244e489808893db2cfc03180670d761afc5a185ff0ce627b45ab863b0c5e2ccc59d8f1b8d8e162c5a985710e52283c52b89f11ca93a7e31d8b330f522d2a4f6ce9f16be2c7c5a185ff024202b40558b5313da396c59388c907c6110c3e0837b164527b62ff89ed1e362cea4f6ca5114e627b42c586c71d7e3a3c5954e9f8b8619cc74f8f1b8c5a32d274fcb430d9621e42ff8b3b0c8a162c74f8a57141e29dc78d4e9f815e02a44f88e9e9e371b2c39488a910ca2d4a78ccded0e553c5e4568ed506853c567268b329ddf283c3984e8f9192383a508ca13142139ee403888e98ef00840ae8e9c930707c43c448f999fa1f7a477c8750a0e32cc1d586709173162c75f47138b0221da090c7131dce2d5c7898b2b119a2d4c7778b5b18ee2cec09086c50ce639ec1f78407165e0be44778f1111262c9c1dc837d117123be5318a6511f223bc4c18a0d1d1e220c2ff863b0c722ccc76c8b429d1f0d5c74783429cf731dc59d87131dce2d5c7898b2b119a02b40558441087e0d5c1be8381164e2c8c58f82f1020e3c5453188f9130639ea78ac3b91dde2d6c33988929e27233405680ab081a0ddc22048b9815a02ac21c88b908853c461df88929dcf3b9c5a94f0f8ff221cc1d84f0d882e22f2785cd3b14153c264778a65111d3bbe63b8121011e022c35186ad0e1532be0088caf12851c4e63b8121011e022c38886990e2531de63b81211dc62d5c5a98eef0c5a3c1e3df8b329ddf2d4c3d98eef168d3bee42188a89ddf02bc0548b530f7e349c5994eed81162b5c062811898ef31dc77d86c50ce6023c04587350e1e197c5a98b5f16b63bb44478eef14c53bb65a9808f011a200c40a8807168e3bb45a74f059b1e224a781c88f1e03363c4544eff9686189458f4efd9b3a283277dc121011e022c35186ad0e1d31de09086f316a6018c03386fd0d7e3bec5ab87bf16661bcc090806300ce1bf435f8efb16ae02bc054862d09c2124463b4efb918a3b8a77cc13f0cad3bde18583ae9deb03c41994ee38c5e21fa4f1c76f10ed048603380630242278c37986fd0d75278e4f18b529d971fcc1db49e39d9604845a189e30ce63b8a779cee716ad3bc63d98b469ddf23e45388ecd11513b8e5af8b370d8a3b8a776c7651dd7217c3fc4ee98f3e2d1a773c7a71695347668e80889dc73b8c5a54ee58c6a2212771c843115229c447c8a0b1db62ccc3d38b570c6a3b86469887e9dbf2c7c0f88edd81ca0c8a76dc6151db315c43944ecb8e661cd4765887f16ad3b5e1a08ed594ee3b3e52b89869447295c5114ecb966e04843748b3f0b0a3b2c59386731d9e2c7c769c61f1da303946b5cd6b0b6d3b3e1b48b1e9d9b210c5a54ecb966e1cd44f18b5f1d961b1405680ab1d9a23e453888ad07de0f8c21f4ecd94a2398a765c0ad01560d5c6894e6390f6187c58f49e38242019c03186c30dd21b02090c08f011604844f187108243019c03181210d861bb4360412193c6048436286410ce6398c46288809d93019454681e10425398e59b8b3b1686180458f863f1cc60df45934e638b06398c4f088f913da3afc7544ec793e6284c4c4476f803e00843b74e9793de299c5224d778b06128c23c85e119a616d266ac0af0152023c56b8067151a3a5a4f1c7331aee2cdc59d8cd516ae1b143398b1f13c62cec30280ad015221ec1ab836906d62c9c59182591696083c3d08b4693c718142c180ad0156294452988f911de27b44f18a651d7e3a8c59580e5164e0dbc22183b907c6224c5ad41219aee2cdc59d8cd516ae) (ReplayFast.packedGroup 6 0x12ee02384ba897b011c25e44b9808e12e22bec0af0af915ee057857a81eb00cc07a40f9806603e207bc03301ed0bb605682ec809f01040274051808201420e5c0ab039533ee0238cfa8233010c08c411b8086046a08fc043023d0476021811c8473011411c4495806e125207dc03301f5086601a82188477011411d4237808a08da24cc0370931125e01b8496842f00d410b4215806a0852109c03504253de60558f789e8714947a14e47806e391a46dc7510eb61d7400881ff11b6297c4a74d1b8eca209c3c34a4594ce291468d4987977e0d8c5b547919f0a369c7c28c0b0f2210ac2008bbf080e30541f78c0f108622ac53b8a57130e1e7c6048f99174a3fc43d48bec9fe30bc47728c0316d63fbe1ad8cda8f231e447c84a31948228c2532ca6510f53f9e0c286ba93e3378c43d47919fce1e447c24911841a09623c8c791177e302c4888381119a235c60a8c0f180e1e7c6048ee51f32300c5d286d11d2629dc52b898713e2221417885ff16d60d6c08385e90f2e0d127c8cbed1f22302a7f6cd651d253f9e6428da7182125ee52b897a945b299c5164fd782f210f27dfcbed0f52302a488c911181e20f445e8fbe92233f9c60749059fb2212c044891114c224147eb8813102201827f5c48508d93fa641387f90a4a1e12532ca6514a53f9e7df88cd1f093f960d883b09fc7162c6014fe181b604da7efc277075d243e48780889fbb0a7c1414fdb8de622fa7ecc68f078e224a7ebc891111e0f1c1e2868d00c13f5615f82bd06813f4e1fe8fd18dae22b2070c0e1078e0c827e7c1730641242e0308a0712153f3636d858b0bc13f2e40388909f9319e46024fc785e2041c1ad83451d8e17a27e2cd9d13dd3f0e7568fc19b1e39ea7dfcf7718293ef67bb8c0e9f771d4460448df91be004265cc2e100c232e44b949b1949e26c24d7ca61135d3ee61e9889e9f6f295c4f885e49f6b077c10b4fb383ce07941d74fb190e61d943b48283075d3ebe33c888e9f5b041c5b54fab9a3e3afa532ca6714ca22427d4c2cb076d3e9e401878c9f4b14a441c4fa3909222a27d0c27f075d3e7e25985f89f3b189409d4f9b890a1e127ccc20f11e13e5e25985f49f2b1bf44614f8d8b3e21da7c2cc8518213de60d28179039533063398e7a8f230dd46428c1111023e54601837506160d346058b3715e623941198c8518223e1460a8f8d046203f455488d311ae33047bc8c0f1826301c0128a7714ea210c3cf86d101a2033452b8a67181227c451685e9150e1e4460688070fbe096c1db4cc186ea239407e830b15e62aa446b8f79181e301c53b879f0da2295c60489f10ece17946608f829f2b0dd46428c111f27302c7728bed1f231ea46074f8f8f3e303a443c8d7110d3e164668f849f1b17fc69a4f8b981e3e263cf8c089f0f300c3098b6a9f0b22f445f8563036a02727c1c58b18093e064218c0e9eff123c3c24f7d81fa0d4a41ac3b7075e05f465f4833906601cc41a49e381aa278a4daca5f13693dee1138c0a9ef3235c4668c0f180e30547498f779086302a7bac2f907ea0e5a7b9c07100de20da7b8c5990d4622847228f6f8cd20aac0be8cf900e93db65348a0f0d1e224c0b7872a9ed70ff47b4c6e511593d9e08386110bcd3d9635b86b500e93d8e35886b300e9093612684e09ec31b3c397853d0bc13d7e218842706993d763008eb49eb70cc4196818701ed340668080370f113d66522886e9bbf08143c34d09808a377a4f4c9e91a12284c5254f57806600dc2e74f5597ae2f545ee8bdb1ea718542c28eb89ea322bc1904f4f85e60bc45dd4f4d8b2e18bc2e64f4b883e3d2638388be9e8f2c4c04e44698cd619b4234850a9e8b1d443a98c529d2f05f43374e799cf23a5c75f490f94be243a7a1c45d0a153cae619863b17e13c964378e970bc13c7601980370ba13c1e20388c294e302240868915147224b24f2c2f3063d1d0620b83548d83019436087410d462cdc34e8b430c02048433989e5118a22fc1f78d131e262c9c5958f1d163d27960328b4b0e821b043518b3716be1a745a186d116a6210c33988a90b06180453b8a7114ae29cc4f289f1141617943958b1f1dd3048c7514e9f918a22ea4c5ca6911291d065a9874100ca17544c58b4b0f523cac599498b9d3e1d065a58121015e02ac03180670d861d043a5863d13151d060328b4b0baa02bc0548ad7011e1d045a9893316663ba427084df090a12fa499c93316953a0e5468ad71d05349e31d8d269dc3223c54085b49c53295c4f24cc7861621da660ccc710ed01965a58b3b1dce2d5c032863513172ccc499c7a916a51fc652b893280cb3b9c5ab8ee100ca3b9c5ab8b3b00c6019c31786330d8501967148b2b16b62cec7738b570d82167c090806500c619cc2fb80fd1e0e3d0c59387f113162cbc1f68f1114d2295c4c38cc116be3c941f78f37919a22fa792c2f106860d5c776c8cd110533065978f1114d2295c4c38b2b05e202b4055808d011622941fa842106860d5c21c498b8d82048459d859f0bee17d45468ad71982116c77685ce8fe319cc3608ee716ae2d6c714812116763d0c5958b2705e2167c2fb80fd011a022c0328a8d15ae023c0338b1f02320d6c06687f116be3d141a189851316299c4d48a6514fa3c44447889311562cbc40183b9107a31dc79b8f249e8b023c0338f448fe3)) (q (ReplayFast.packedGroup 6 0x17942a5816d016a048c64e891f01d1412e43d8a511a9622b41fb83f91152296c5088d3b14a6274c17987bb18122c045a28c39183630ac2c585e10cea277432a854b0e52115c3ec850f193a271c27950498b161792823c72b1b5a1a1c65e5045a08a0d841b38b9ea08b2e041ae8b82a0870e2432b5041a082410c61486db1831410e36586d1182d41066228c270d8e30da81fc2f9068140f66208679186540ee3828707003940e613f883498eb21ec63a87bb171e182c5c55037958e31045888b5518ca2dec3958729037e06f481ac56f0ad632f2819cc1f1842307441f87dea06303cc1f0832ea05f041c2f4502da02a2dfa815d02b17060dac5b2502b86c60d845b05029971e18845c35027988a19e461b502598a21eec5ce50238356072a810c4930f15407e16782d303dd407604d855b203720045308280a033011c02185f8a02f2de45ba87a916d140565b3900716c9404e2aa857ea023157c25f500f987a19e4617500da00e2f347568bcaa01720fc3ee50098362057a7acc08f01161c42406cf5918ba2034625500787ea22b2802c09710bd400e2b1885f2003025c3884fff806a00cc1984ffd8eda1c3618388768e131c3404c87089ff7166c3b588769ff306d408d4ff59fea3fde7fb86210c4e2dc27fbcbf30c4a2da27facc4116f6188c5fe4ff3891a1362573cafb15cd32de65b8c3c9f6b0cbc19a830704293d664038815189138e62cc87650916141c2e887f914c219bc4138c70960f2bac58388151aef30e433c8c2a96372f1c5668b9e9607305c33c8c1895f72bec60c861316e1295e52b8b03111d2c5e01b848b06292c4e2e781890b952c3e184859d10ed2c2e08a834e960f2bac581c891077e2eac33c8ba895ff0bb415282990ff52bee305862516d92bde51c860b14912bce4f9867914712bbe22e848715bd2bae788888f102a2eb2573cc41184618345bd4ae3877e2054566812b11210c5618a8043008a0d4a2efc5df06892b7e3fc8a6110752b6e5e78a2703ca0d3252fc1df14bd2b5e3b287fb0f0e07ac52f4acd83f63432542c79f172529ce198832f054e085252bca57111d299e283846c94c31fe414f880094bf0a6c1094a5797ba19e45ed4a4f91aa38e2526c6031aed0096562802494932ab45244a479552291a521ca9d148529065668a4094732ad451c4a279592289a50dcad1143528665608a18942f2a9450b4a1595322852509ca911425281e55e8a0693ff2ae44ff49fb952a27ea4fccaa113f127ce55889f292b710044ad409d951a02724d3ca8d134d01060188040949700d47da404f8062013a028c03100a1012e050804a809b0284026404b8072012a026c03900990276542809c803b007404e401b8036027200cc01901390096587802494932bdc0124a4795e60092521cae70049290658b802494732bfc0124a279626009250dcb1b004928665858024942f2bbc0124a1595c60092509cadb0049281e583802493ff2c0c01249fb95be00924fccaeb004927ce57d8024934f2b5c012409381260092048c0910049011e0238024808b011401240418082009204ac0950049010e021802480c3269c0304011934e00424a4c9a7129124064d38900924b269c4924089940e0222474ca0711d125a651c8968921328e448448eb947223aa473ca3911cd276651c89d8939728e44e54967949e259a4a5ca4f1295238e52788e293bf293c5134951949e2542495ca4f12552486527892091ff293c47f476394c21d8a4e3ca61138d257e530895e923f298448f459594be16524d0ca5f1341257652f895c924f297c493496f94ae25ba4eeca671eb1274e53389fa9327299c4c9496d94e625b24d4ca7313f10a5e4d48296921b26a448649999352266249bc9a9126d2506509894088b3284c22c40c39426030a4e8ca1313fd273e50989f28a9f29042a7452194821482160ca4105812456520891483b729040ed486f949a21ba4d5ca4b10dd25be523886e92db290c437496b949221ba3b1ca150ec525a650c876292cf285c3b1494d94361d8a2cac9dd0b29252e4ef85948a9f27442a7494193a6153a290c9cf0a4111664d58458858325bc160491b92d60b0248bc96d05810a5e4b48296922b259c14b41db9296076a486c94d03b505de4a081768187246c0614089922e0222484c915011101864868060920f241c03048eb92120182008c8eb002123a6474801091cf239c00848e391c600427f4c7a716a62b143d78b97041e1eb45fd84910f1221c43b38b0f0ed2009407885d110e60ccc0c5878d055614d403a4cff8eda33fa685c0371a15328601e8ca093c7034c4f14f3b8b4e3cea63bc5a718ed38de0238e36990321e464048db805a236a71dc7651fd1372620b8dc89bcf1d646f34e358f8238d250fc8d51c750b8e1ae8a1e821f00ec08740a5814a0b8a172c0a505c9070605181c08387028c0e140eb805603aa170c0a505c107fe01681fe822300ec088410d80760432116c03d045912a601f84a8895f00fc25744ad807e12b2255c03f095511fe017847e9a0b00bc682447d805e11f2240c02f090115ce0538572809700a40254575814e15d2026c029009903a601580e89f6b0a6c7da4fb991a63ee27f8c37d11e13e661bd8f989a27234c6894df7808e37da719c0371c6538ae01b8e2a9c83010c720457f815e15fa25fc047097d) (ReplayFast.packedGroup 6 0x2eb462886750c020bcc4568a7714ea29ec7148d6f12de274c50885b51d46178422986550e52144426180df214d345e84885831a2e2ee45c08bab152e22b433a8a7714ea38a46b789d30b6a3a8c2f085e50caa11e423a80b320fd345e68b88ad188a420c5ce4d1785e6160c53b8a751c5235bc4b789d31a2e178483386750caa150c83e491f923e22fc7f34a2b935228ac72487de9fcf41047f38bdd17ae2fac54f8ae9165a2f7c5d08bdb17b219d42c28601215235544e98f550b6a3a8c32b8655098211d407380df2156273c69d8a7b141622b4454872b032a151c15f9051029142ae2f085e5212e06644ee814905ea238c49e50a997ae2f743008bdb0b0a19d45968ae913de283453a85e10bca1ca439588ad115214f40c982bf075a24244dd89db127e428c32b89fd1c523d542da9043098211ec4218574a147064c05d81650291410e5eb8bdb0b0a2f7433a8f550b6a130423a84aa8bc7050c0a289ef141a1ca439581bb0a1e14ec0e08a09128625142f1843d088227144878cbb089e0ee416c84f304d2203e40789149fcf41047f38bb9174a2e045d58bad152e2b845928ba9174e19d42c28601208635544e985b50cae195423c8475028a051c83f85e1139e29ec45688a907ee0e442a38c9d13ba1d5c46f507fa12e277417f87a520fd425e3a8875720fd410e5d28bab174e18042c2867513de283453a85e50e56401c07e81bb212e2e7a7f3c2f32082410c60a8c091712301c6018c131fce18345b54fe7980a162c5788b35154e2aa459b8fe713a627743a887550eae1d4c606907b0ce6195c32a8145028e237c84f85e1139e29ec45688a907ee151c64e509f8f7a41fa83dc89d11420f9c6554fe7980a162c5548b3713de29d42f085e5200e126c07e8fe7177d410e179904120862adc5808b451872314460d8c2b0cea162c300907b1aaa274c4ee85b51d46195c32a844d01ca037c0a285112146178484f90a78a86429623f89ad136a23743ae84aaa147273c69d8a7b141622b4850c3f720a9427e2f085e50a86130c3948a0b1a9622b4803909d87ee29c284cc92b122541ee53a90071a7a2f1a821c2f3208241ec2c29043173a42644ee909b8ea22e4a84ccb8f1716180433a858513de283453a85e50e56401c07e81bb1706425e1bb844106a60d3c1629095861a08da821d04321223064849c61916d94246303860116e1423e3a8908da00e422e4ee8a74a08716148209043210631146218ab51686419c4f78a750bc21794803849b01fa2f147f3c377069e21cc43a830d061e0c548458d6711423f9c21e508b99f211b429985311139419e1799066a1131d4461d507585e60c8c4f280e701be0ee41dd88e31142241c3399074a10716141798675210627bc50685e10bca1ca4395853d1b5e064c844835906ca282432b89fd1c5241f44b74a098326050c0a381c114120432844c0a70a7a00fc0fd858521121d543ab907d13c227ac4d488f70cae19544f28143028e143c82e507d8eae1d543a8803f0b6a3a8c23c80df20f9422605381fb0b0a0bcc4b789ab10de27f46af88f70cae195475189e50286143c07283bb210f0704842c8eb128d420e33a858505e635544e989dd1a2e16d475186570caa1d443aa87570ea611e423d80e701ca037c0a2907f0bc234ec50587290e5614ec840c1c109e6272c4a3507f807e150c83ec4ab002226ea821c1fb0b0a2ab46138c2516762ce457a8c190cea418c5068a75200e22b45e083f907ee0ddc82a83652085418e1799062a0f7410461b8c29171a305c53f858303f6180459e8af9155e41dc53a900720f334f45e1507785e6355419f89dd064627943aa875701ce037c1dd88dd12061a1c83ac47b0b6941ce62690718f4a315a48fc8bf123d41be1b3858b05e621ec52989dd20db1d44605506b90f6294c833d067187541a627988e31391419e3a889dca0cb1eec5c5506393ba41863a88c1ca0b72eac82bcba90d8e2e9a829cc07180a1b1c601504b8ea230743638c3aa04b1d44616491f98e64104812891f18222b1c6208b99162231346198be718d6308c5da86750b0a0bcc8258a7714ea29ec714896f13a6284482d8ea2a0972f9c179867503f62d545888b5715922b1c82b835716f603941918d591d45247e8299025208231cc8258357123d417e56c8b1d16e241545b75025a04a31b282ec3bb1961412e639904b18222b1c5648b5718822e645888b55189a30cc5f38c6b18462ed433a858505e6415c53b8a7514f638a44b789d3142216dc82dc7550eae195c39580b502ce039446e814520b3250c0e0505785e6161433a81fb115a22a41fc83f720860d9482a8a0f141a38a46b7896f13a616dc2f087550eae195c05a854b193d41562c286750e521cac4c88909128e07040b2816d0cae16dc71489fca08722b482a8a0f141a25ec4e9904313c9415645683f707f20bcc394872b132206ec64e843d138e0ee46b389e50a1a25dc4d4896d0caa1d543a984f2a097412c829cb850f762f7a828c2471939412e48f904b209f2e44826c7b3172d412e1b387bb1759247e43d8a5314a2296c6aa833f13a634ec6a58a11115a22a41fc83f7123e0bcc695904b171e2e445c48b2115ba2e2c5c6858b0bc219d432a85e513ba152c2da85b7089202cc3ab8c9e923f2e945d58ae1164a2ea45d386750b0a17842db872b0cae)))) (q (q (q (ReplayFast.packedGroup 6 0x2a5484d89dd14ea16cc5ca8ead172d178e1ab8320843b0bcc2c585e3165a0874637812d14ee34744b7421d85e6162c821896d135627744b78f251416273c4e8898514ea265401f880f0e521cac2f286570caa22b429e850f0376064c6d78143028e113c66e8e49072a0ee41dd843d087e240c1ab837705b2243c46e8bd31faa087448b50438ea634744568cdc9a3b1d5c3aa87510b1629dc53a8d6f13a617842f286570caa36bc0a3909e965b0bcc2c585ab1a3a25b44d589dd141625dc4e78a75101e17944568b2c9a3b19cc3a88d1d18b13d561b2810120ba279268ec75319ba1d5c3aa81fb05e6162c0968a7714ea25ec6b789930bc2179401f8daf11420ee419289e5072e02cc1ac8365028a345e46f89290219247e5bb8b1f152216ca2f1c1fb05e6162c2d5891f12da26ac4ee896b1e4a282c4bb89cf13a229d401f880f0bca36bc50e8b2d101e07ec179858b0cae19543958389064a2794091835706b2178a596cdaf03f60bcc2c5867b0cee34f45e983591d7e04244f2832301d60eec4908906943b067c407803f07ee22a42a58909121e248c4a38a1d0cae1cac0a18b2c943b0bcc33d867712060eec19289e501660d94075491f8ea231643a987570eaa07ec179858b0b56247c19f89d319ba287432b8143028e0e2419289e500560d94075891d15b2237266ecad116be16cc6314a1d8ce61d4c3a881fb1d12314c2d988a115220ee450e49cb87ea272c5e54b2d8712070450ec36513c9276605d865c923f162c4f785e5123e17824e5ca9d165616ca48fca0d101e067c53a87550ea21ef462d891b807e0fdc454854b1a3a12aa407c0a701461cba3bdcc4518862ad45a18bab05e616cc61e875313ba3c9453a877b200e2f123bdc377110618ec5f984a3187516ce83d86b70d6a09766558d67113d076e48f83ef1a2e076c5c28bdf17422fa412e87bb17cd09761f7825c85bb0d5c441425d97ba2f5c5ec860117b6161433a825d1aaa16dc0728b6684bb3a7c2d9883d17b62f745ec86c717ae18042c2867513de28342f085e50e521cac12e8e8f1e9d09760c9853d17ae2f6c2c28bdd0cea2cb45748a9f12da26ac4f089d11eaa16d42db86570caa130423d847501ce039406f90a3127a24fc49589b911c6272c4ec88eb12120434821822909e615d412e82dd123516ce3a88be083b7076c829877b0b6631cc40749c9a1562e32407d05b101e30a460b85832105203e2c2880f0d8e308c5c58aab16722bd4836477b9872306c3638c2a8b67416c1798de10b66305c60c85850cea412c4b689e119b916ce17983ef0b0616cc3638aaf15f22cf45c68c3503f627222d9c2f307de2bf46218ab316822e3c83381fb130a42244b68a1d13c225dc2d985b5081a11d43bd50ab8f7630ca830cb3f003a006400d89f283b7076c63990611812313455b8b91160230e45d68c1b1856429e1b382f30b0619d443d8a5314a2296c6aa89dd1a7641be50885e120d73dec394506198e641845c48c0518062e948378c10a0c341846118b8b15562ce457a8c17174e30641b381fb0b0a41aa830c583101e4184852cb810f762ed2830c58320c2420e5578af9167a2e34619906d83f60d9c835c87b20ee294a830c2f30b0619d48418b9920c225b44d58a0b14a2273c4e8872b18ea396c2f2865706ba2822830c75118ae1eec5c9480f971e31045d5836705e641aa0edcde1101e302455b8b91160230e45d68c1b185619d4179858303b635544e989dd0b6e16d432a845701be144483685e11a76282c394853b20c141fe23f9075802226ca836c6750b6a14442db80df08ae2c0455b854320c1076e2c182f30cea2d145808ab713de28342f085e50e521cac29e819320da25b44d5896b13c227442db85b50caa039406f84470986145423f89ad124e271448788dd021a13cc11181f304ce076a836c6750e5214f45808ab708a63dec4f089a90cae19540a3850f20c3311c3ae875920d13dee229853d0b6e16d406f84c30a2a4292407c3ef101e2e246028c03174a162c179906d13ba26142068bbf06b23dec1a0480f901e305c5d38c190b0a0bcc33a8cdd13c241844b64cdd8b6e03945b6480f87de160c4078aaf15f22cf45c68ba9186a07ec17989c9a04a25b44378a1d13c225dc2d985b5081a11d45e1835920ea087c7a08340901f160c66e907f17022edc854880f13ba0be47478b9e901f2c945708a970cea160c4f78a0d0bc21794394872b0a7a064c85389e113ce357c4d486570caa050c0a3844f0a1e26ac17f838d0726237c4718c9d1392241c27982db03f2203a854c751175d429e2db812316c541fe33a858305e6420c84d89ab1abe160c2db8fe781ca2d8266ec58307de2bf46218ab316822e3c5d581fb05e6419c4c289ef0bc242244d5896b10de357c4e88cdd11ee16cc32a840d089e1dee5e283590682087c83a45b38ce62274450880307721dec2d983249a2f345c7f3506385e627727f3d04117ba2f5c5f58a9f15d22f7c5d08bdb17b219d430088ad2152161453b8d5513a635bc7aa8f5d1d46195c32a84c108ea039c06f90aa9a2f410468b8c15181230146018ba5115a162c1798a7720da25ba68bd0411a2e306c6138c17174e22b42c2906314e9345e2c18d17186e30a46158aaf15f22cf45c68ba9115a18040fd8a7520ee0d945b74d178b06345c55b8b011872) (ReplayFast.packedGroup 6 0x401c867cd3d178943361798c05185e160c85b4b2d85e6432c820858b165a42c45ca8cdd1a7a2f2a865c765104a227444f87850a6243260c586ba965b410459689cf14f6431a596c58b0ee217842f28daf007e0bcc6058675165a431e8038d3d1791431668f88a8a18719d42db4b2d94ee29ec714896f142241aa48dc1db2082246c5968bb7173631bc860cd3d17a2316466ed00707ea0d6411390be965b41045968c27186e37842c58d3d19ba2f4c62d8759217b39e45bf4b2da0822cb45d490bd174d42fe76a903ea17b162c5938a990b662ec469e8b9f05f242c45d750bb987a42ae8588c3a965b378482090ab17162cb453b8ecf183a0bcc69e8bc107ea0d6466c50b5a1623072855d0ab167e2ac42d98c2f139629dc51190b5185942e61fa8342a16b2e3443c90b51bce089c3d88bc31e561dea85acb3f10f2126c2518bf11e5642d285bd0b1185942ae179858b21562a5459185b3172a42ce5c990b18eb221244ee90ad94ea22a2855d0ad215542be75f8bcca15b42bc3ac8c550eb22d2c2c58ead14ee35bc2f0849b0f862fdc31d90b4a15742b42c590b114ee35bc2f0849b2166128c85550b3a16618ec69390b58922013c26e50b397f22a9459985b2a16322a442190aaa15f162c17989dd14ea28764548a1d2156210c856cc5d16a62b142d950ab957a2d2c2d98c52943b3ab44248c54923716ac0ed87712082287461a8c43176e31ac6128b9b18de162c17983670c1621ec5298a51067e274c4ee8d4b1235287650e90a59702427e5da908f8f822eca50eca1d18da309c8478c36a1371244600508f8b160bcc5ce8367188a182c43d8a5313ba33743ac8c5a943b28746119065971634763d78c1c965b2cec55688a90b662cb460f4a1da082419450e8a95164616cc5ca8759172528768209065143a347475bceb71881347653b8de31a3a0d9c305887aa107257446e875f04d9347668e875918ad412e2cd848b08d9287682589d3067e1dc410e8a1d15622cfc2d98c2f0eb230b250ec3671a5622b41fb83f9115221a42d5891b15fa2d0455a8b430b6630f43af87610fb2212c32e8913028e238a48dc3671a5622b41fb83f9115221a4305887b14a2296c69d8a110bc21794407803f08a61e642a58a1d122607cc48d8966a0cb0bcc8328b8f17322e34305858b1e4a277453a88a90f262e4a832c2f3209627742c58c2915622cfc619860b06ce21ec5288d4b115216cc160c2c1185d412e5298a75043a0d9c43d860b1d6f1ebc61d421da09622a20edd0410e120e140ed821d189e2eb46288c1b18560bcc2c58eb714ee25bc55c8b470b66416e6248759188d3ade55c89d9968e22a42d989c998922124623491b91c61f644ec421d8e120e140ed85ab2082087448d8c3518862edc6358acb184a2e6c637858b0c1624740fd8eb69237246c8328c2292374294820891b20b62722836c3f907ee32f282dc2f30b1625b4528905b18da24745ce505ba0b641368268b98a0bb21cc1a7505b85e6162c4ee8a75115225b4528891d2097347463ac84918ad24761b38c7492372474820875319ba246c5588b3f0b6630ba48dc75312362c8c54a85b317293ade5298a5114b60cfc4e98d3b1a9628442f085e5143a22b248dc7531a3a0d9c3058c751a9a246a68ecac916ae16cc62f491b915a0fbc0fd875310d20bcc2d5904b12360cfc4e98d1d0b6602ac0568b57087e0d9c75b4d1d915a009c564836718ea294468e8a5a923722b41fc87550ea221a44f78a0d0bc2203c3de891aa09722b462f8abf06ce31d45298a5114b60cfc4e98d1d9a7628442f08a1d0bc924761798ab516862e3c6148c410b160d9c63a85b314a630f43a989dc843b16ac820821d155a309c6128b8b15562cec59c8af5182e2e9c60c81fb05e616cc60f87531a3a29dc53d897b1d9e25bc50885930b2234f45e083f506b20d041a189e50646087c1de83bb11c62374483891d0cee03ac09181270e5534764548b2d9092307210ec5ab043a30dc5578af915622e3459f8ba9186a07ec17985b3185e1d4c4e58a7712f63b3c4b7858d0b1e34f45e183f506b20d041a189e50646087c08383bd01d6239c49149cb91520b064248c2c843b162c10e85ff05822edc63782f30ef62f448478c5885830b045d5860d16c5247e17c908a858317fc2c582c10c1a2dfc179877b139629dc48f896e939722b480388a9139621245e4477b86ee220a160c2f3188a2ad45a185b3187a1d4c4ee8a751152212461d421d8b161dec10e83ef05822edc63782f3025a29dc4b7875118b10b061f7858b1a3a2ee45c0812d165a29dc53a8a7914f635bc4b789d3142217842f282ef05fe0be41808b9f2096195439486570a1e050c160504b8cf619dc160c0fd164a2b845938a97153216cc1bb8bb111060d445b1863b043604145d1849f0942238c489890705b6213413482c09a3b0fbc2c582f31a3a277453a88ad173a3d563d28c5a9a3b426c3a98cdd03f61d5c3aa83ef0b1604b453b8a7b1a3a25ec6b78a110cf619dc2f085e5101e00fc6d78f55123f1d4c48f421d8b1608745dc8bb7165a412c0968a771ade25bc2f282ef05f203f45cf8377069d412e5938a9907ea2e7c1bb85b31762410c53b8d6f12de179417780fd069d410e4548849175d2cb65938a990ea616cc5d84917828e32c210ec58b05e608745ce8b9b1646)) (q (ReplayFast.packedGroup 6 0x25dc4bf896d1abe37c42dc8e17089a11fa812c6d70d960bcc2c38589204a2be455788df03e6091c59e82f30baa18641b280e5064621fc4bb897f0c6a34c46af8df117e216f470b804908ee06fc09c8cbb029604441dd8f74a0bf0fdc455883d109a42d46175025967a2be455787170e3616bc34586871d0a417c5b74e8583e607dc7424caf995e1b2c5b781fb05e60d94072832312ee40944b64caf8d960bcc8808b6f03f618641b280e5064625fc6af85bd08f232ba880c7170e3616bc5b781fb20bf0d94191897f1be2385c657cd8917e1272e1799007115220f46578c0515622cfc6198bc306ee272c4418c2f0bfe18d485a907b16de2fc4615867306ca03940fd8479064640b66ac85bc995f22b46578c1121962dea657c8a9107a22b41fb83f905e60e1465785850cea40b486591090bfe2dcc82f90b5141e28345bb896f13a61f6432a50cb8cea1614179836501ca397c4f089eb135223dc32b8389064140b60fd902d0bfe18d485b905f16d2283c23c8e290b6942de1b28eb8a05b220c1ab8eb90ef640b275cc0e51ab6397a657d00705b734f45df429794f6284453a89d314ee38a41798385195e30445638b1116aa30cc2c286750d9625bc72f86570caa1d3c0a18147028a138c75c8c4d052e317c85a8825113e22743ff818b053a0b3c35d82810a62077c3c5429788ae29d44e98a7d1c921d8427484ed0fa6237c46e8903193a0eec0fb82db052d3ae622b87530eae237c0088945139a0704396850f0a7613ca657ca77195e1b2c6028b3d15f22abc4bd87f11c520bcc43f88810bfe18d41ab8b6f17e2039419183211c2e07cc0fb83bd0e36397c2de910b08ee240a657ccaf180a3ae461590b7219630ba85bcb3d15f22abc53d8a1114ee25ec179887f0bfe18d45b78bf106ca0394191832103e607dc1de9101120642dc885c5870b122372880c68721c13ae643f86350f7a2fc2657ca771c523ae465791010b0a19d472f8b7721962dca884c77b16ca33745ba51019812432c6064caf94ee38a4880863514fe32ba882cedb16f132be53b8e29220217fc53a82f321ee29ec50889d312f634a488285850cea25bc32b8e5f0e561d840a18147028a2b6465781c0a20b44145f65107a162302a882c7b11815440617988832202161433a90b11cbe2dd275cca771c5244141ab8365110617fc31a8b6b16d2161433a8eb8a20b07ec53a82f3220a27742c287bd10fe18d45f651058ea229dc4bd82f30646302c0728b74a20715c43118728a2030ddc5df8cdd181543f687e8b9aa1ff378c72d8b60a1fb2e343658b890cea161456e8a9316420bcc87e8b9521fe27844d48d4b12da195c32a88ad1152051c0a2845707ee20f42a390b512262e443ab88e2a1ff2d8472fc6191cbd43f617990b2a14f1b1407e8d068b27164c471504d86ee2e7c1fa903f044e2eba50eca1d03b6429c5c88ee32099429e50e81db214e3b8c83950f996922c1465e50a78f761ebc6234a1da14e43b450e90a721f21b2c5c68c3321f71ebc61650f9a14e43c287bc75f21eb16444ee50f383821cc2110c2250442327a50ed0a7143a43c66368b9d21df1ebc62d4a1da14e2874876ceb7171d287685381db143a43ae5cd8c6b21d31ebc62c4a1da14a28748718b9916ae2b2487487b117f943a62cb84910c5a172c35a8f651ace439e418889ea1cb19dc87050e38f5e1e9c5cb50e18ada1ca286fc1f10f0d28762cb90df0bfe3d5c1798c5717262d2c50e862106ce29dc5fb897b0922172c2e78f6501b220c419181f10f19437e50e8a771bc6437662b90db172543663c487850552084a866c3bb03ee0c7a853cee303b542862c98591028a327a48dc3771779130e4b786550cae42c43ad850f0a76050c27989c51205076e82081db0ee2246c2618c13186a310c5db8b1516b22b2c6128b9b18de160c33a860105e641bc456900707f20fdc5e88d3d18d60d9c43d8a5314b6355450885b701ca4152837c6010b0629dc53d8e291ade41bc4b7506ba00e282669e8bd089871dc482084c318e628246368c45159e2c645ce8c27182a30dc8538bb89413130c63990411412300c6118b8b16722bd460b8ba71832161433a836710f6294c5288a5b1aaa274c6a58a110b6e195c45680e5028a4282504c4c318e64104865906b174a2e045d58bb517522ec42c18675208629dc53a8a7b1ade378c4e98a110bca21ec32b872b06d60d84504506ba082130c63990cb05e643342c590bb05e61dc42c5906b21b242c45ca87af18bd41ae2c58a7714f638a46b78de312de28442f0803f21ba21ec1b38b89152641aa86ec03f18222b1c83550db86ce21ea86ccc531d5a315286bca110e5143265d8883d216941ae33a906aa16b1d9441287f9113a227c67c90c8898741042618c45184e305461b8bb90c0219d42c182f32196318c62d875913ba25b44f78a0d13c2179439585b702462dfa596c99513fa39241ca44c3a082130c6018c17174e161417990cb216a307a492c8431bf23b6a261c7712082432c5968bb1174a2eac5d485830c0219d486a8a7714ea29ec7148d6f13a628442db85b50bc2179432a86570e521cac059844709d2050c261812308fe03a449289b2a1ab401c869cd3d173d2cb6865904105e62cb486985830c0242ea869cc05181630342c590b0965b0bcc8659041219a162c59690baa1a3) (ReplayFast.packedGroup 6 0x17fc88450d1a0d222a453b897b05e6228436090c10646039469e90cd21a22a7466e8abca1a338745b950cd8f6e1e9462a50c9901e421c39550c194ee3b3c0fd823f847e34f481f90bb978e2a7470e50b58b0e42ae3af896ea13f1db413a87faa0e7160c2f25069952a2c8c70e8a8597222a145cb5067820e2d82821c58312dd087617983bd01ce0c820fcc1db03f208748754f71835610fa7b7c01d00320112757c32102ce0e5a670ce970ebe338274bc7df0a261f8a734c24712be09b41cc8de1816a052a6e5cd3918b131c63b288290f15087610e8ad116be2e7463687bb1c3a314210ec21d182227662578b88843b16643518f1d1b9608741b38b571c3a41ca10ecdcb0d46228444e82ab0b323c741c28de1043a1b147b88e450cd2019c0478b5718e21eec2e88b47104a3d0a10ecdcb0d4622742cc8f1d043a1eec4ec8e1d104a3abc5a749d98b321a8c78e89d89bc31a8c45083b90b323c741798a7712f624544f28b571c3a07ec6264dcb8d46228444e85991e3a0e1459182c193aa0f9c6b38cf90a6619bc16085d0922b25ec6f1832110f603642ff85cc83f3076c0fc8c1318de24543688ee3184924568608b9a83f30e140fc8b5f052e30520fcc1f9122a2e2250ec2b91b8d2756450889d1ede19aa48acaa9166e245470e8c08922b1edc607425da0f61a9c354825c872732ac44f41f985e60e142cc86a311422274155829700ce0e4c7a681f918e239a214bc6a31142227415585991e3a3dc414b8825105e01d40be81870cde174440bc55b1e850e4e35188a107722cec7ac8e451d1204fc0968391a0be0e5a14bc6a31142227415585991e3a3dc414b818700ea33e433782c1818e402214bc2ab0b321a8c78e85cd0ba218ec299849700ea117474b41f985560ee478e862f1e9a172c44180d9030e14cc1ab807506423a246e541db83b6287414b8bb917022edc84f8bab174a0b045d28bab175219d436581f9175a0e445d58ba90d96410c86488a8872329ec508887f0c6a2e8c76d8bb283f319d42c286cb164a2b840fc85b713c235544d48d4b141a195c32a9043115a22a439481450a8e0fdc1c8850f075a25b44e6875509e50b0630c8b6283f319d42c286cb164a2b8454b82c105f22e7c0fc88ad0722195c1bb89fd110638a431a85b508f22e8a0fcc30105fe19d42c28a7714ea29e453d8e2913a628442da86570caa1ca423a847b08f20e4c0a1838d0a7623744ea89030aea07e440b82df12290b0633a85850d962c945708a97058222b480388a907f20fdc5cf8377110618d45b18ba301ba11e42da89e1135225b432a87550eae151c64f42c18cea161453b8a7514f638a44b789d3142216d43aa87570ea6195c32a872908f6051c29d9068852f0a5c16090ec9ab71d6c3ae8c9e99c31d8446f8c9d07ee213445542c1943a0a5c6038c290b0a2e3c6218c4505e6076c4e582c119c230e45b880e51bc2419c4bb897f12da357c2db86731ab6422461e50678b0a0bcc19083b91a4a30f483385b713c225b4844c759187541de4208ca4a0cf0bcc19083bd0dc21b7c33e864d16822acc57e82f306460c840fb83b91976349464e8c3d07ee09a4426839b1156417e4cc8a7c99c32e3c1798ce112ee42244b64d5b96862ad483d4ce183f6272c1798ce10645272e1b28b708583310c17982c118722dc407290d114ee25ec4e54c999876210c61f49cb86420ee469290ba85832e3c17981fb058217fc441837716e22f140728c99200d0b065a18c43171e2ad417990ab187a41ec33981fb0baa419c53a9007178a0ddc4418e2f16e211e40728d5b0b690a5e1798a1d03b60a5c5678b1916ba2e746378c15186e161433a82c118da0d9c30b887b14a6296c6aa833f13a627745088e5f0b6e16d4812874f01ce037c22689cb0d9a417c628898313ca0ee46928c630ec2239c46e8947216a240a4c1c46f1305417e0fd90769397113432a87290a2214ec48189c511ba1d8427942c1982a19d42c28b9d16ba2c6456782f3058231445bf861906ca039475c8e5f139607c44f089eb0d8a25b449b874f10fe18d46008049027203f43c48d010b42116c2fe49cb8cea161417986191d72397c0f981f713c235544d4896d141a195c32a87290286051c22b850f19610b0617981fb216e2dfa14bca1d03b643f414b836705821b2c36b86d5180a2abc57c8b3d186a1eec30b8c2b10f6294c5288a5b1aaa0cfc6a58a1120be3274489890f1286272c81290811cbe16d42db80e7197642d628a90f2a1031a2c3438cbaa04b0d9c657c2f32199272e6028617167a2be4557836705e6161c2c488e303e60c8c4f280e701ca16bc1dd81c119761cc42b78c30858343f41b389cb0c2e21ec5298a5114b6352c50888a9195e1eec6158c35107a42d41604caf915a0fdc1fc880f1152274c6aa82f30b0a19d4865905513ba19542da85b70e56002404087d90a22039c84049cba1fa12be3d78c0a852f0a5c6098c350d9612bc45690cb16f912be33a858514ee38a472f8b7c852f0bcc2ea829713961b2c36b86d5180a2abc57c8b3d186632bc615905f193a244c48789af125626e45b7861906ca03948129101216e397c0fb89e113ce27ac4b689c111ee0c841de890310fe18d45f8804908ee15b426787b108a612ba886c8431949440607283650c320bcc38d868b0d0e240c1dd81f7064e))) (q (q (ReplayFast.packedGroup 6 0x2edc5c09125224e2eb2894d0350e51449e3d28baea24b2c9c54c8e1ca23b2ecc4218baea22f228444f8831198944461fa90d2a0d721445d74f558c2e243c64e90811eaa43346b54f5581c60374239c90308e6237a6e5c7570eaa237a504c6d120e5012e0ed804b18862e3c5a18ab51c3a30e43db8c3e83f330fc4208c3c8097076c0fc804b173631bc5be8dcb18d603941b28acb16b22c5417986491eaa0c844bb897f1a62352c6af8a0903e607dc83586d70daa442464e83f7072a0ae44555109a102397c866c5870b12237a504c0e505e60d943248dcb18d63d54190897f1be225dc6a58d310c322d6458a8a09072e0e5409688ad1156067415c8c250d8a1b542cf8c9d048e433470b813717fe03f431a85f6a19b06740df871b0296162485b509d817604427aac0e506ca18641de909d141234f45e88f55184a1b442c18fab02593d560fd8c4f03e22b2c5ac8b1505e621fc31a8bff1eaa43344558a771c5225bc2dc874f08de1e22866cc591086319a7aac2f30b0e16247428f550d0e11dc4f085bca17f210c11390bf115542761b280e505e60c8c4bf8d5f12ee352c65683bb077a18645658b59162a282445688ab0dae1b5469e8bd106860d047ea80ff043e243c64e891311c6240c84084729b9703941b2861915962d6458a82f30c92396c5298a51067e352c10e8caf064607cc18e910907f20fdc4538dcb220141c60f28280a09f0fe484e4d7b930a29d41a188ad01fa35ea7aaccad1a62352c1a088ad11563f4c10f86d5222128261fa8a089b6f185c43d8a53067e32bc10e8a5b142229446a581f3063a44241fc83f7114e0af2025c1f90096076a670c825048b1d943c3404b8096091247dc583184d09165ce8b5f15a23874110cf5518a101f63e28c00809701f4025904e814b0da45b0404b809601f41b39070809701f41798649209e4474838861710f6294c52c8a5114b60cfc5168db71a962844694821d195e279419183b901be03943dd9119222e0acc1fc83f7070e0af436a86d1114e44044878c9d001e23ec4a18971120642040e08ce10e6215b42b7804b014a09141108c47208f34945608e1d00ca228215ec617219a070482342b385e6185c43d8a53067e0c8c07280df195e08746948a5b142229446a58a591b6e264c45588ad0dae1b541599101121e327447d894312e2240c12390810382052c398839b0ada15bc0ea804b014a0912159c2b305720af4122839b02961f1449e88ff0095448e69c8c56a243315c88fc84318c9444e15c8cbca0e341c4889511d85e6192401681fb03e607dc889861710f6294c5288a5b1aaa0cfc6a58a11043a446488b9109063a229c1fc83f7208e43340e080e52202264469c884b0e521a1c742890b223727742dc844d1299440630b887b14a63554880511795062b5470e8b00863b185c43d8a511a9622b436a86d71156294c19f821d132635540f9802d05e6445c4c98d5503ee07cc0fd802d05e61a1c8408e85121632744ee884d10a20ae44a6844d072a0c742dc51199516027c70e8b44a22f43f488885870b6a445622689dca223239c471893f1226052c888511395922d5c70e8c4ca09f2c8c54a8b991c3a413a888c2b90735442630b887b14a60cfc10e8a511a96355445488ab0dae1b541fb9101921e244c64e8903210211cc47190fd8b12037c6b544738b0e11cc2da509986863f5484c810ea1a3185c5bd50cd9286251448790812183264439450838c2e21ea834d0b504d901f653f906900fa430487e86d70daa1b444539083219a2722841c2f3113e227484183b907ca19cc3608977198a32b4698802715062a2c1cb839505722424489892d21a20d0c1a080bb021e087c4718587216d43f687e89c9219a41a287ec89f113a0ee41f286c113ca33144bb8d4b200e434669e8a9ca18307c40fd90d113933a244e48b47104a2d4c4208b4e9d132ae44128ac110822b124e4ce1b1c3a32ac4e4407da0d201f436286d70daa1b4488490c1115632941f783f71d1243f41799101222225dc4bf8df10f4a2af48808e1b1956444c4ea85810b3e25b43a98c1ea22719cc44d8cc5054a10ec21f8377221e06ec5728b290c32039485b8137121216244968110a2230bcc4f2832307720394450910f08760a945488cc4a21f0ddc5b25101913e227484183e50ce625fc6628d5f0026005400b8aad153a0ddc44185ff0c6a2a4450b80e508f216f2860ca7712f627941dc88a10d82433488090c0a21341a40fd91091156329474490fca21341a40fd807d0da21b141798a751326440486086c1167622842cf83b90cd604fc74483969c371aa470d5101955a362470f50c19c3a306c6c48e12a107227c44e83b907ca1b041908cc5047f0394548407da0d20bcc4548a7712f6430403e89e506460ee407288a10d8243345b98a911c3901f61fc88a9010601f403b8a7712f632bc10e82f31a5229ec5088a7513263b3c0fd81f3047e22841dc8321072e0e5406f819103320d0c841872b0bfe1dec59590baa1071a1c2d78903210625ba11fc1fb115229dc76786c1047d434644e86c121a1430683490c107ea3a2486690fd9a7a42ea868c89f113a0f9466280370f1a2ae2860c64920d222a453b8a75132625ec10e82f31a5243441dc89e506420e5c0fd81f301be052c49e90c115aa1b045a388e3113a42d44128b4ea1d7) (ReplayFast.packedGroup 6 0x1924256897714d23c443468673077e22447ec8a77132a0fdc1fc914922b6451c4548a8f0f1f3c4434683bf11223f641fb83f905e632ec482828d103e0e640a580c1001600344b6878f0ec5456e1fb83f905e60efc36286d5193a2dac547915a895b29a4788868d0ce60efc4488fd914ee26541fb83f905e634a44f28caf064245648a581f312060364578839912ba3d341368af50fa23a4a24ec49d16aa1ebc5a4449d877e0bcc2568a6912f60c8406c8acd14da28445318d4b1a6229ac5188de3137e1274891915f8f5e18945ba515d89221e32891c5ff182231342cc8e398b9e12447fa4723909609b224ec2f310f612740708b7a893b21ec1df89e503e62b341798321195e34a432487230ce61a3424e472396220fdc1fc82f3077e11cc0448913193a28a465d8e6910221c8c39488a91d5a15b44dbc8490f8d1c8e58888a716f6036c471875f09ce1f72256c3f707f20bcc1df8f111fb22244339868d1fee38e44bd89bf1bc634a44f28caf06422b340f98cbb121623ac06c89b7124612742ff87170e46250431280eb001a02e44b78005095a32724a0cc110b321732256c60b0c421ebc256894d120a1f4c454894114f512767fb82f31a5232bc1df832101b232ec56683f707f221ec6088b11189a166464e85d108de12445fe856916f6036c0249155093a133a7fbc2f3077e2d5459a87bb0b322d147fb85ff0c42455c5984ff790f6294c19f832101b2174424887c5166138e61798ff71c7200ac0148ac7000634a431290dd92fe37c409c4e399fee29dc4ca8f110d1a0efc4488fd907ee0fe432482f31c7200ec00380391622189443d8a5314b60cfc6f88caf229604ec48583990e36259445487d104d938e67fb8a77077e3c447ec83f707f238e43468673112217fc312871715ce3fd4608859f224538e6324915911ee297453b8995077e22444018f110d1a19cc7ec83f707ea0fe41c2887b18222b245e7859922ba22a441e890518be4374143881f189a1d9471c88770ff60c3418780930501437653b83f707f232ec64e8d3921b945761fb83f905e60efc36286d5193a456e65d828d073204fc722515994ee2654788868d1fb20fdc1fc82f3077e2794657914b03e632ec4858399193a259436a826d120a22a27fbcf110d1a19cc7ec8b7b16d62b6454787bb0b322dcc8a785ff22ae3fda8a7c3f707f2453a891d157189a207c65d91231939455e24885caa2ab2794657915383e632c28a8c58f017617928a7c87b14a60cfc6578cbb193a1b548a3514d8916172a8a5c2f3195e0c8447580b5127e052a8a3ca77141e25148a38c9ca04b35b4812514994ee283c49f89391212250c36a91479322070439744cd809613346228b9d219f433c89dc36516fd44be0ca872aa19f1a247888a6912f60bcc1df832101ca2dfa266c04b099a44bc5c790cf13960bcc1df913b115a338c53b513b85e60efc0ce8397132a338e4bd8ce2a19f2e3c32490cf13962d0455982f3077e451489d88aaa28b214461d50cfa1da2e3c3248afd15662d048a08359219d450e1798a6914c625ec4b78d31072e0e540ec87db04da016c0fb814b01be0c928a0c2f3077e44d46ed913b94ee29d44bd8d9d132608746578f11072e1a4489d8939120544d617983bf1212243c49f91351e2222443488693120634ce657828d1a6625da89ac2f314d2298c4bd8d3122760e5a897c64905e60efc3448f1114d2298c4bd8d311a960e5c1ca88ab115a0ae436b86d5226e44bc2ff913516422b74484893f05ba44ea89ac5ff14d219241df82dd057225ec17989e5195e0c8489d81f30b5a24fc4b789630fb609b2897c6891e22298c6a588ad0daa1b5c45583bf05e634c41ca82b9072e29b45088a6912f638a4324891921fe44bc5908add1212327449f814b01ce0c942db81d1219944be71490ff115a1b5436b88ab057225ec32482f3225e0d9458e8ad9226944fe0738324a26b242464e893f226944be71490ff115a1b5c45582b912f60bcc4f2821d195e0c840f980e5225d44de36a86d70d123c445348de3226e2e640529082a26f192489b913d8c2e18645bd513b85e60874190913981be052a89bc6891e2229a44bd8e2905e60efc48c8fe706ce2c445aa8c9d048e43fc89ac14b01ce0c942db81f3219943fe2c480df0b6d3f9e3448f1114d238a448c8a6d1422298c6a58de312f60bcc1df908313ca0874657832116222d540f980df2181133602583f521fe13348674dd18dc637426b9c6e31ae634e2266c3f707ea0fe432483bf0d123c445348a6314da38a43f8897b1a62352c508913517063f9c09a85ff0ef504d65c1837715ba2a4c590887905e611cc4878c9d12262634123892b06da039472f83250b7a3a8c2c490cd171604440e8839902963b940df8b870e62133409a4fe785e63f9c1905135a26a0d941fa8d3d16c944d63448f1114da28445318d4b14d225ec71483f707ea0fe417983bf1a52279410e8caf064207cc06f80e5225e44ce2ff91318ef62d92897cb1d15b2430287fd12f171e2e6434486171e2243fc534512f9d6e4494896c36722570d945bd51278e5622a439481bb0a8210f4220890f0546250c1f68163038144963448f1114d2378c4bd82f3077e0c84072908316f543060ed84738daa43020edc90f08e63272025c1db00964492160c6a3113a22842cc82c0a24b)) (q (ReplayFast.packedGroup 6 0x3e7619280b501d5252e00d8a268fb71b445bd915b110500268b085990c920bcc1df8eaf14523d445348a6312f634c46a58d2913ca32bc1908397072a04b445588ad03e602d415c86d7029624f449f892112c603ac13688490fb625bc4a58009169242727a8ceaf05e60efc78888910ce61a346998005115a29dc53a8a7b0fe225ec4c98a111a5227941908397072a07cc06c80b50b9a17fc4078cbb120e242c8a589d712422594041808503320644075826d100e45a26c3cdaf1a52361c54d40059e221c6c38b86d10d8a19cc17983bf22ca00140508b391e9a341c58e80d901fa3d4409d40059e221c6c38b86d7077e2244699868d1d5e0bcc7b088eb000a00ec01c893f02962b641cb813b0fe22652757c2f3077e3aba514c64905e60efc7ce8a2914d2298c4bd8de31a62352c69489e5195e0c841cb8395025a22ac45681f3016a0ae436b814b127a24fc490896301d609b43ed896f1296002484e8b551fef189472d4a298c920bcc1df8f11112219cc3468d331fee28a44568a7714ea29ec3f8897b1d9e264c5088d2913ca0c841cb83951976241c48581f3016a452c4eb892112ca020c0428199032203ac1368343100e2f3c312916894533c445148717158e0b8e1718a9a9f3b192417983bf066e448c5348a630fe225ec6988d4b1a5227946578321072e0e5409688ab115a07cc05a82b90dae052c49e893f124224ac4b180eb022209b43ed896f1296002484e80a301423e745aa51238c920bcc1df8f11112219cc3468d331fee459c4568a7714ea29ec3f8897b1326284469489e506422b341cb83951976240c47581f301b202d48a589d712ba248c041808503320644075826d100e45a43129122a2d31cbc09d80490ae9459e78883bf0e2e1c6c51491659bd62a3a514cf110e2e28a47b0887b16214586257916106b20b6a8b1d15101d6052c192819903e617a42f2845111c5458617983bf1a7a2efc8b08eaf9fb229a4531897b1a623aba8b0cb35154e192417983bf22c222b453b8a7512f63b3c6ce899306863c441cb81990d1a452a8b0caf1166a2a9c324909d16d543867ec812b01c1427636a86d705e60efc7b08a6914c625ec6988d4b06420e5c1ca88ab01b628727b0c6d50dae0bcc1df8f1111221a346998cbb1216327451a8f61115629dc53a897b1326452c1cb4f6185e60efc42682b9108e0e54410899512f62b32699c2f31a6512be2578c1094530bcc1df8a5314a2367419f89931a963c447ec8397115a1a3436b914a8007012c1fa8003170628a469e8b989b5729b4508872a98eb1a348704a298c920294496410d9252251464e81c1021924b656e8a9316420fdc1fc82f3077e2d84312887b14a6294452d8d9d067e264c6a58df11e223f6444889e506421a3414980db1fc232ec4758903121622a464e893f12ba28d44828845029620841cc81f504d9000e266804b000629fc49649b781b20c92086c72f1ec214f42c7810d0bd124b602584cd225a000a3c7cc7518bd1c960fb83248a9f0364120c2410649000e1fa849d0a9e17fc001877b1651000e24e854f0bfe0fdc1fa83f90c920bcc1df800312f634a44f28caf064207cc06c872501c21834311812f01b636ac2cc85cd0ce63c445358a6314da28c46988d4b14221c9c273872d1152264464e87c7109239a2393cae515da0ddc6e947258bfe0fd489840038bfe19244ca8a6914ee12b4788897712fe19cc38b87251be21c9c306862300061e3c01d803915e22bd409980d91e99000e0158029000604ca3c7c8a907ea19243c78d390f8f30744418d8912351c9e54783f515b222a4324878f1a721dec5e4454f87ea153c69e8b288a9f0fd4324909d0f8e090c69e8ae484870efc179897b0642036c07089e503e62b346578d2910f20fdc1fc824314d6298c5368a311a62352c50884e71152153c8a5890307322574391890e8a9f22a41fb83f905e60efc34684730e52022464e90350ada28a44db8e6889cf0fdc1fc82f3077e1b544538913193a238c65d8e6909ce20443af87dc84870efc179897b0642036c0708acd195e279469483f707ea0fe478888910d1a452c481890b22aa243c51a86d504860e644cc8a7d115224144228820848725ec69480e10d1a240c48786d512ba23ac49681f30fe2451c136896f120a1f5c2c684511152044453c854f0e4e090c09d4dab977e300c5f683771dc91f1e4bd83bf05e60c8443c83f50c9236ac5368a1115b21f1c347816d0e561b445b5913122b718bc5b647c79b5629b45088a631a9634c44bd8caf05e634a41fb83f90f8e452636a847313221a34843872e8f8f0efc4bd89e503e62b341798321195e34a44848089193a248c4a38a29197639a407581c10d1a02e4398896f206a15b43ac87c69b570efc4bd89e503e60bcc1908caf1a520fdc1fc8f111fb22244346914b120632ec475895d128a248c0e080eb000a02e4487896f0daa451c1cc89971332284453e8daaa28f1f54136509d8c9226545348a771e2219cc256897712fe34ec6f89147213a00fc01d803915e204e409d80d90e363d342f48af4a13b431c788868d077e22447ec86491fc24272863c02b0052000c09c509d915219243c78d39218d1e3e1fb83f91212327449f878e9fc30fdc1fa83f905e61b54368871b121232746f5893f125a32ec1468399029642747f0514795b2) (ReplayFast.packedGroup 6 0x1732121ca5314a2264c6a583970c9a22b2097c3f5178a34f475b40118006012c0978eaf099a2abc57c8b3d21f630cc008897711ee352c5378f61115900462668b3d15f22abc75780110b560bcc1df838513ca32bc0f98b6f213a22b453b8a751b3a264c52b8f111ea20e5c1ca851f0b02242c8a5896f12ca020c8a3412f87ea297409788f714de3c4433c9078825f004452e83f707ea0fe417983bf1a522794657832103e6090c33c86cb1e2229a45318a6d1ade26a46a58a111922438406d8de10bfe1834311812f0e4e1cb40538991193a1f1c46f859109853786365880f0e562474091803f0bd23b8c57a4c919e2229b45088a631a962b648998ad3901e11cc395890f02da4162121c3f50b562be459e8bc3095a0ddc5b788830bfe090a52ec3f707f2004417983bf0fb219e47888a6914c629b44bd8de31352352c5088d2913ca32bc1908acd03e207cc06c891516222d546268b7b137f438406d891d0bfe3fd457384910b2e173a48ec6cb08e61ca464e8cbb11be143c2c88654922b21ec3d7891510e2165c48e8de918fd24562ff8e39188d1f6661987d914d2378c8af887a8fb31eec6158b3d15f22abc1c28a5710061f6447b8a5d10f618945b747d99e2219cc17983bf13ca45640f889150eef21c43c3401185e60efc00884cd155e2be459e8c050d123c445318d311a960e5445588ad1bb60ae436b9134899b19e43658f111b1e22b216dc6891e2229a45318de31a96420c70888ac80230fd422c82db07ea0bcc1df86891e2229a45318a6d12f626a46a58a111a52279410e8caf064207cc06f80e5099a1b2c2c288a90caa25bc2a387d908ae004428791330e51004627989cd00c22b4c00844cd81ca037c3448f1114da28445318d4b1a6229ac5188a691c520fdc1fc8af9167a139c87590c088b312bc1fb83f905e60efc3448fe71e22185c5348a6318662b1c5888b5512f626a46a586cb0b0a279419088a90caa25bc0f980df00fb151c22b8c9e8007000c5ce913b099a000c60a8599173a2d745678c450c920bcc02583bf08b23abc03e8c6d0eee25dc4bf88f71a6237c45378397072a3c44448828d0d1a23ac49f80bb16fe26fc2ff863b1802012409d8139037a378205dc1990176052a3bbc07d18da0bcc1df877680fb30543dd8c51192223dc5378a5d1e2221ec339807c992330541df87bb18a20bcc19080d922263c445348de3192221ea889c3bf05e60c8406c8caf182a1eec6288eaf16ba2b3c339868d122a17342e88907132a17fc2488921072e21ec600914b016a296c0cc819101d637c4024813a88b313340018c150b322e7462282f300960efc0048c6d08b229a44bd877786422b343bb8c5093833b8c613477781b230543bb863b22251dde8a285ce88b330545ce8599001231b432483bf1e223f64448868d100611644be897712fe270469d8df10eee204c40f8c6318a21d943c291458922444a3bbcc1516ba2c645678cbb120e26c45bf89bf0bfe385431d8c01009245843bb83f11a7a2f4a3bbd145193a12848a885e10eee112c2405161833e065409d51518ad21284267514583461b3c64e49bf8ce626fc889cc0121371ec462d49bfa2ae088222cc67316ba2c6456782f313ca32bc19081f3121603644b28f4d0b9a174461385ff0c7611bc5bf8c0101b601248aa858d093e11646e38399132a26fc6b784cf0e3217826e3c19b2295116615b826d228e1f5c22c89aa8013305417983bf0f7631440048a6912f6378c190887b01b232462ff86212136173a004c7bb18a230547888673001223dc52e887b00fb17fc3109157180100261df8c150f763144179832101b21744248807c80071334324804b00062e3c60385990012272c501cb4115662bf417983bf140229a4531897b1a62352c1908397115622b46ed8167016a45140ce8dc694030bcc1df8f111122147c699869502d605cc1cb8969864225ec4ca400993960fd45e283f9001234f462046958d2a23ac5014009980e0bcc1df87bb18720024534897b1bc60c8443d80d90bfe1f1464885ce8013301c1df87bb18722d0455982f31e2222443398915132a00240b9832111ee297443d85ff0f8a455c5f940098a3e0bcc1df869514022814501893900c232bc146881312ee0e640a5800b001a03043d7896912d9000e266864905e6012c1df800300122e245908a9322260d5c8b088ad14ee29d44bd8d6f1b3a264c7888fd911220e5c1ca868d051a241c475892112a224fc8b18b99110617fc317863b17162e1c8a8814b033217a42518b92a2c70da48b15165803627ea8b1c28d22ca03ac19281d122c5459600580b5064a458e3bc81fea2c30d5c3688b8b014a36545cc511395262c8417983bf1d5e444c4568a7714ea25ec6ce899313ca0c847888397072a0a240e880b50d1a241c48588eb12a2259449f81ff029639fc898c08304d9444e7578add16420bcc1df86d70daa444c5348a6312f634c46a58321072e0e5445580b51439444e3688b8b0daa1b5c7578add15262c841df8f1111221a3438b87db10f63b8c5cc47db85e6294c528833f1326352c4f2839511560a4c889400985e60efc8b0800906ae0d641b383650fb622b453b8a7514f625ec6b7899314220e5c1ca8d9d0c920bcc1df8f111fb22244346828d16f62b6489891238bfe456c4078a8f120e23ac490893f22c5))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d841b48e5b01ca294c19f899306420eec8408e3911560e6c1cb828b0572420464e493193823e141b287170e36039449880a116aa04f46f990da92630d9436886d50dae1b14339864905e60c745638b111846167c335813f1fc222ac6328847193a42041dd8931195d3f8618e8b11158e1a1c34583650e2e1c6436a88a71c7242041dd8caf18ca25f44bb897f05be28fc6988df11fc2219a4e0cb6b16f62c744e04f6188c6156425c49c18e2e1b54324836709d6436c529833f1a5642044e08ad91c710c7636a86d71eaa0fdc18e42b386ce185c86d8a53067e34ac15940098c920bcc0048f61115a0fe41fb907916422a4c56e8b9917120da430b8e5b01ca294c52d8b97067e284410e83210e520eec81a5079915a0fdc1fc8365206e2a9c59a8af11822189472d84eb14a6296c607833f142239ac894503786ca22b41fb83f911520bcc30c80e51f9241e45638b1118ca211471c8247206e0eec0fb8caf216e25dc2c490cd1a62097c1cc805b029540de5888ac706ca18640728fc9206e283c714897b221207cc191507986ca18640728fc91cb63d5452d8a1108e53d867b0906b973241665cb904d8f4e2e4a812c8250f153d867b08f849fcf1e9c6054e6b85e60ef47354f6186ca192430c80e51f923d84455831d18ca19241b2861901ca3f24708831d81ca18641b286d50dae0bcc72d8f5514a601fc19f831d06453f2605380a301421cc409e87f1141d3d861fb86d50dae37847aac0e50c320d941798e5b09d6294c52d8d55067e37c4695832303e63d5401d8039027100260048b609ddf2e5c6dbc8431725002600488a91f7a29768688db716aa29744074db7915236dc8904e119086315a6dbc8ad07ee0fe41b384eb111a436c5298a5b067e284469582bd0e561ca40e08945161a15bc65d4009895e43440048db7014e028c5aa873114bb295486d4009a1a2002452e80a701463bba6f0ce3518c936de3248b7b13832a3c56c82b386ce36dc1594009a1a229744e0800894bb378c86d8b7a93832dec446c36710f633c410e4009941e00248688b7b09d70d9c812404ba06a43ca004d0d1001200bc0158ac70b7a0d9c6ac8d2a8013002458887c1161900261fb86d50dae243c4a181c10e6240d45bc40038096000c5dc8b81175600245d284eb175219e485289c114ee29d453d8ecf14223782275c00300962ee40048ba5164a2b8454b8bab1702192452e8e1114ee29d453d8ecf1b3a264c5168a111bc21a343478d3d173e0be41fa8eb71976240c49c895d16c60d7c1a1903f020603fc05d821f04460e5c1cd88dd193a2234136875f109613ac3ee4eb78782224414683949c730fe41fb8c9c9bc3367444983b91bc22d8c71c8ba70c1a1cac0dd8eb71a7a2e7c17c835f19b53ade1f783f5087a0ddc5cf4e398c5e220c1ab904c9c23000c0258bb900122e9452e8bab21aa1b447718ba69bc31b143688ba70c5e341c44180fd06ae0ddc5cf8ad785f242e252ec0032149051645683f707f2224c447872908e60f0428c8cbc80132c9454b8bab17020e14344800917521b2c2c2908f176a270453b8a7514f636744e98a1114ae224c32b8655052a144c1e18145071a0184475896f139a251c22b87d309e614ec394872d0c3207024e0cba917561b2c86a400993222ed45c0800916c60d7c8694991a11e2e02004cbab0d122c945708a971702423c5da9111001229a45318d9d1c523b3c6a5812d115622b46ed8ba70dae167c5b186191a7a2e7c17c8343207e35ec7ea80ff043e18d464e8913219a238c5d184710b6900265d58b81211e2ed48888689164a2b8454b8893111e0f041e18b630c3200244568a7714f638a47678a110e561ca428c89031a7a2e7c17c8343207e048c10f910b0b6d00465938019003a006c50a400997562e048478bb516c61864344889307860f044479111164a2b8454b86d70daa34f45cf82f9001222ac53b8e291d9e0d0c81f80ff043e088c0ed400997561b445d3859f0daa1b5c4018b2515c22a5c41e906b193a32ec40e8811175a2ec43b28ad710ed000e0258003002200224c6c1230e5500265ce913b173a263460a90271e2229a46f18d6f186e31140048c6d14ba2dfc69e8bd3132218344e049919dc622e46134009982a002443d85970c16309a4c6d0cf1889004600183850096222c008835713222e3c5908add171a19e436584cd1e220fbc1fc83f507ee29a45318a6d1c5235bc4d48d4b142226345c480a517322d8444185ff0c5e1cac5c581292091263636588a906ae161472f8655224e151c30b890f131a0db2671cd9d1e2132462668b6e932300441ab8881225a00423bbc6891f91004600182f300960efc0088b8f16422a4c56e8b8d0cf21b2c2668f1107f20fd41fb8a6914c629b45c1897b1ade378c4d48d4b1422279419088a9025e2e641bb87771712220c5b085ff0c5e1cac5c5812320911dde2c280df12de19540e9807c825f2e3c43d862516c1004600182f300960efc0088c29025e1ddc4bb88f71a62352c5378397115a19347884777825e3adc3bb8c0705e60efc4f28caf064207cc06c899114c6352c4568a5d9dc641024c8cc2916822acc57e82f3077e0e1452b8f110a3e19cc34289071e9a410460c88ad0b1629dc53a896f13260e5c0a388e30f8f1d6c61d477798520bcc1df867f1e22338c53444c38eee) (ReplayFast.packedGroup 6 0x3c441fc83f507ee29a45318a6d179a25ec4d48d4b14220ddc1908d0d195e374c06d81f317f6188c48e410d80121f6471290a114ee29d453d897b1ade36744c98a1116f22b641df889110363c4434686731fb2166432485ab05e604347a883972246153c2e6410d877e224440d85991e2219cc3468fd905e604348ad90c0821b0fdc1fa83f90b320efc179810d218140d60539034821b17fc407810d151e32ea860c5cd01b2090419050b980b60bcc0b68165064a42de1cc81f304d942865bc88a910862dd2734cabb21f138962cc8649001216ac3ec83bf05e60d948708e2514ee29d453d897b1b3a264c5088d0d1a520c846578f111ea222440f980d901b619cc34683f907ee17347a685ff101e452c481839912ba451c13689dd100e2c34610858d22a93896454893100121f643248e251152401c8508843179222a48508843108a3ab41b288ad0b560ddc6918e68a143401c5e68c21210b0ddc6c84e259152401c45685ab0c1a38945e68a9b16522b947568845132e25ec2564e2586ee374c7128b0d0f862bb2712c365115a22a430685ab1c4a3ab442288431cd312b43f8897b218e2d244cbc3651a1a07cc65783bf05e60c841fb83f921c238e481a89151cd21a3486b8996895b0fdc1fc82f306ca43841df8a0f14d2203c7888891121e12b4346881b12fe240c6f890c69c4b374c7128bfa8fb3002400187d911a62e6a814cb930f3e2e426cfc5830bc128a6627879f18b11f663ec8c670f5631624dfc9a9141524b63e18bfe922b0d947358caf19751f6e3658b6e8fb3000c46980088e4b154c2be44afa06e3d3222cc2f307761c921c4c63b22ad0b6e7a690371c8904be1c48668801304bc5cc8009225631045cc83bf05e61f6422c8c1105b61a247888a631a62352c1cb8395115612bc45647d996aa2c445638c4117320efc1798915186640f42668f1107f20fdc5348a6314da25ec4d48d4b142234341908caf159a07cc6268b7b01b226fa097d0ed025e1de61b380a4895f0ae489b412f80120efc24e812f14ee29d44bd8de31b3a343443d889103e21de440184af171240a48ae8b90895f002424e84af001204bc53a8d9d1e2219e4514412f80121f643ed8b8d0cf23c445348de3025d1f6e56e8a931642192449688ad1bb61b5c3ed8ff716c11f6e75783bf14a6367478888910d1a1f6a3ecc009093a1f64257449d8d12420c6cf8f1088b31164892849c8fb300243ec86cb145343ec48ac5ab093a3abc2d5849d14511f662d583bf0f760bcc456849d0fb219e47888a6912f6378c686832103e2036448a4009801243b282ac5a7061e21da004c0091bc1152e33d854a857b1cac3948193038215bc8424009801229dc6f18ff70579002600490ec9b5b0c3450ec76d10ed04460248e170276036c088454b8286195a004ca1d1152448452e8a1d115200247774389836219ba004c7c1001228741c48b7889d70704484894687130d9c45683f70c4a396c2758a5314b60cfc4e98a111a5639ac40787c1161a152c6188dad1c7232ec33b87290a1e195432c8389214207cc4f2454b8a9637cc35185990c5a455c82a4dad9a7231522a5c6a30c4a396c52d8a1114a234ec529833f06ce22b445482f3184242dc2a5884b1b5a17a4091832106460ee40fd8c5d1f9e312a85bcc210c4a396c52d8a11101e37cc71c86a30b320d9c72d8a53067e34ac5288d3b145a0bcc82a84910ba2036481b8321064619bc1dc838703e6138c4518fcf216e200c2f28c5d10d21f8285bc10111be16344ee90a588a61782847c235069941e63d78c54a0ab1eec625503782f6031c07a4ed1915a0fdc1fc82f3077a0acc5698320943b28746f0cde1173134760bd85d0943b297415e83690c4a21ec529833f0da21b2c362800905e60e1468e8b8d171628743168b870f7e2e5a68ec2bd001218941b4887b14a60cfc36590fb06d21b141798385143a1b4468e862d0f8237ce3e28bfa94bb43a45cd4a1d8b321a8c78e85cb0b9a391433480d902f6031c0af845d0a4a0c8404c808b0772142c65588a2857b2d843e08b7885670bcc6f94009801243b2145c2f306420e5c1ca80df033a2872040c843187500261798009051622b445483f907ee02045908add171a2e645c485850cea185c5cb8ead108a38e44e382b306d23b42040c8ad07ee0fe445482bd06ca02045538b3515e2304460286251cb613ac5298a5b181e0cfc50888451cd638e465d90350cee1ca2040c8ad219640dc619868b0d0e020215ec2bd111b303c18ecf7711510af64568a5d0cea1a2c3438aaf15f22cf461983670c2e436c6f1914e8567161482a8a0f141a38a44b789d30b6a1954226851109e50a2e36586d70daa2abc57c8b3d171a30146198617063a13ac86d888d0566296c1fb8e39142224248408947038230c481a87308013002414582bd1fc32e5c7aacdb711510af615e8f55095d3f3e41288a29eab22a4345868722420206072861906ca22b41fb83f911520bcc72d84eb14a6296c6aa833f142234ac191880f03f607cc7aa890b010234e44258e8522350af645482bd1f7937ce1de8fce9383070481a872e857b22a43459121115a0fdc1fc88a906ce185c27590db14a6296c19f8a111a56203c15e8931961a210c582428b8ce60bcc36286d70daa1b4438b893116422a4c56e8b9917122e2c2cf866b027e)) (q (ReplayFast.packedGroup 6 0xfd45e28377187e2e3c6e987c317e5001600487d9077e00140258b890d123c445348a6314da38a43f8897b1a62352c50881351dde22aa09ac2f307f20fd41fb8b971eaa1b2c5b080e50c3204d4190404b800a1f64004804b172e13340c7825f9b6e22aa120cd9d1309063e5c6859915262c841df82f314ee29d44bd8d9d13263c447ec8891072e0e5475b86730d1a200c4038815027e096c48388eb12162e545c88951127e25943b287fb1c8a19bc2ae818f0296002c05a81ff0649063e0c780830e2209b47a681d1136d012e002800907ea2e0c1bb87d900961b446c88b8a80972e5c1fa8b8306ee0efc0258f1114c6352c7aa404b972e0fd45c183ef070a19e45c685991fc229d46ce8891100e20545ca8b910eca21dc187830d162e4362002c7d90012001402584cd077e090412f86d70daa0b7c3448f1114c6352c4558ad9163a130e1798a631a620e5415c839714d225ec3148089121232744b2893f22861624866814b03e644fa16fc24116d5097e1df82f3115a29dc53a8a7b12f636744c98a110c523c447ec8891072e3adc4e0868d0d12200c4838c0f1242201c40a8c0d18121d943c381f11f39090626683bf05e60904456825f0d12017c095c12b1e21097e1b2871905e643842668aa715e24272120c3650e320bcc87083bf14ee29d44bd8d9d132618a402f8d0d195e3c444488397072a303c0f9868d100e242c8a589652261017e1b28db28097017c261872716d62c7456c86cb16f20bcc1df8f1114d225ec3148a631a6229ac5188a3f1c52229c36a83f707f238e44898247111a090406f80e702960e64025881b05be097c43390cd11c61c744b7844d0b69012e1798f1114c634c41df83f901ce1b5471c82470d96037c0a5839907ee24244a38a6912f618a45368a1114d628c4273804b03b216b44b7488d85e60efc31486cb1a1a0c84657821d03e6037c27347278d122daa261c3bf05e60d9438c84c315e21a240728f110e3704ac1904719966a1a2407286191f91130e179836521c21b2c1df87191e2229a45358a6312f628c469886291a1a0c8465784c28e330bcc1b290e1114e1b5434686890e322a9c48a8c0e80bf0fd438d910f132e1c9c5318d4b115224c43938a6d142227045318d4b115229a44bd83f707f2223402d805f08b2258c5698fbd0c2a27dc1d684eb13b61cb4432857493ef21144278c5492c71a247de488d8e4e29b450889c114c6352c45482f3077e29a44bd862912c622344fb80e7048127de17983bf12f618a41fb83f91a464524275872a92c71a3c4b149978e4e29b450889c114c6352c4548a6912f632bc498899693832cd43448b02932f0efc179897b064222a431483f707f222142ff8ed115a6258e346868920da2114607472787ee0fe41df8f111fb222443468689154e2cd45788c0f103641b44758845128e22a453d8a111a46270238dc3bf05e60d9438d8a6914c625ec6a58321115203947de471b85e60d9487083f7077e3c44448868d0d1219e45538b3515e2303c403881b20da242c4228965115229dc53a897b13261c5e6868dc7216d153e2cb8599208112b624885ce821b16342f0400580121f64001810d000a410431784ad0a9e2212256c6cb167a2be455782f306ca438484e83f51a862f0a002c6d10dae1b2c1df82f3095a1c5c38d8359000a3abc5348a6312f63b3c698832106860e5c05a810f1b4602ea38dd10f0da2456c44247178da2456c1fa910f110918a6015802d064912b636b86cb077e0bcc1b290e1095a18a40028a6914c625ec69883211a1a32bc1cb839501b607cc0a5893f12c6352c4558847108209b2314c36505e643841df83f50c521c5c7888a6914d6298c4bd8a311a6234a41908d0d195e036c0f9871b0f861c9a38dc6d10d96139c6c88b388e2f229c179836521c21b4436a86c5077e19cc34687170e361c646f58997122a0b6c57a49159c7241b448a82df103625f451f8866932f0b6c59c462987ea0bcc1b290e10b321b4436586c5077e21f41bb8f5715ca2a6c5948b2b17820b6c33986a10d4a3c4403a8a6914d6298c143897b146234c41908d0d0987036c0f984e6895b0bcc1b290e10da21b2c5868ac316a2308484e862f07ea350c5e6410d8fb20024001810d095a130c53a8d9d14ae3c42261c00300121f6408684ad15b2130c4548845115a0fdc1fc8ead00121f640868003095a16ac1df887905e6265c5348a6314da25ec69889a91422295c5b78b03121238e44fb895f138e18a485c84ea8c531cb439585710ade18a42c5896f0caa115c2794b03814e028c3964a578cf22dba4cbc3851e223f6452b868d0cf2206c5578b3d20d9153e88783f51921130e00180090fb204345bc84ad877e0bcc1b290e10a9e2b8c26184ad14ee29d44bd8d6f1b3a0c846948f1101b2036c339868d0cf23d3457c8b3d16064554306858d214a25ba256c5ab115a401c4548ead108a348c2568af90e4e19e48818efd1e2112b61fb83f905e60d9487084ad0fe225ec8638caf206a265c33c8b079e223bf43944997967a265a256ca69095a247633c8f1089870efc179838510fa0ddc48e8a7714ea25ec6ce83211a1a3c4452b8b0701b207c4339880309852476803900d17862f1c3b286791e2229a4536897b1422343488181f11bd2246a2a7c2f306ca43841df8b0d15862d446188679099a) (ReplayFast.packedGroup 6 0x264c1ca839704ca052c05d800d0bce128c4b348af81ca017c4578e168c9b1b8436f83bf05e63c444e0864d0d061a141cb8cbb1332327453e8efc87230efc179914122960e4477e4e11877e0bcc6988d4b072e3bf46ed819d22691f461ca87d11155368e05d90729b0f160c22c8a7714ea35bc6ce85e109421d8a22cc1350b060fd44548ead1086211422c876301be29a48278fb69af719cc78847639e22270466e44599c720efc1798459064a07cc0fd8cdd1e2229a4714896f0b7611343b14cdd8d261a448364c498d061a148364b3f94c626a432a45dd933229ba16ec147028603aa111c2f302223d541118b9b16462a545cb88d105ba17742ff86390c6618f45b08b8917162e1c07285830db62e3434e8e1d20f62e445ca84790ea616e450fcd5f135517764688a9516460bcc757877b172a2e0c42083f5115629dc76785dd068624b61ad8b608bbb23443bd8b83152a2c8c7578b950d8a287c07e9067171617dc527858117221d4c4b742dd85e60e1416e8d9917150b764688a9516463abc5ca8b931ea242c42c18b8884473d540888cdd11ae088c63385dd05b923b622d84968f7b166434c85cc8bbb18f449642dd8ef62f4462c83f506b242fa111c7bd05ba18f470982dd0c66235c179871511da0d942ee833707ea361c38b86c50db62cfc6d1822314ed23b658f8b6d15221b6c70e8b6e8bbb0b7438a85dd0e2f1f0c71745dd8ee2235c36286db167e34f46bd42dd91ae1dec16e871706b2235c3bd82dd0e2e0fd42ee8a771d9e40fc11387b7188d177646b877b05ba1c5c09085dc8dcf23b437347178f6e2f1a2eecca510821edc55c8eaf18910b7646b82dd11ae1b1450f81211c6a29dc76785dd07ea40fc1138abd149d17767f088d70ef64292111cecf0ee21b9437186db1c22382c6bd83f5068640fc01d85dd0212088c10f89130e2e25ba71ad0a11fc2235c3bd8e35108232948524e359796423c6524da38ee2382c4208ca51af742ec5e147bd91ae2d4c5628d7b0c6618f46108bfb0db630c470e87bd189535ee46b8ac516a63abc62e877b179a0d648688c4b03f61d4c46b877b179a0fd4179838516f238d44bb833f12da16046d18d7b184138d6179832313ca03941dc8e35181d43463628a1f158a2d4c52750cf8092160c072836505e638a43f8897b12de16e409c83231cd632bc23b844d0202454a865c6b3114143063a3874d0aaa15ea859c8d110fd33767aa81112166337285cd0b51ade160c839896f020242de3b088e2a1673f843d587c317ed42963e18bbca143235c6d588250d82227284ec8a91d5a423e4218c529fc3235c7cec63d10fd337646b8c671f3a3084319888306ee2f3466e8c549f3b235c5628b531d5e317417983851b463e727e4c63911053e768588c549eab32448354eafa0f61acc7574f5191aa2a5459182c10b662e345ca858b21653bf61fb8eef908e22aa6d8c82f1b612cfe05580af167e1a743a44e0b9b5630bc5608e1c9b5736ac3b28825006a00dc3c541218242382a774c033006e2aa435685d2824302ac05781210e993b462cb85cc9d5f41ec1c983e51ec5382e05580af0e952ac650f801315621a742cf8e0b0cd6071c0af4e358d5a2282712c03f0076179a708d1191679382e34e86e90e8d37ae03089da9b8f0bcc1de913e9b6f38444544dab9a4a0f9c5274da3958a2d4c2c1858b181e0b046184c919c6a3242691c59722ad324683c8c64962f03942dc4b038c6e1a642cc915695a72704501890314af1a3440c888e94071a3c1e1889293ef0c3484741118222258a240c4811362241a4e5ca0f1eda31d448149c1878226de40d8890932f35bc7148ee920e5263653b8a7b12d338a46b78a111d462634839496397662e043d58bae9263089c81f47d988ba149424b4221a06e1742088c00502222e7489d82208e331ea462d4221973a08845ce90ef18da1f6447b8a6f0e323c4248ac769040e1e1a38ccb9d204e31143448c150b3219cc63489150c761c6248ad1570e311f665ce83bf05e61f6448a8b9c925736ac788491598d243bc6368d0d03e20efc179832101b2223438c449f893e1782446c63b0922382c3c44111800a000c63788d302211f663938c148f8f23fc483472780be2dfa38ec74f0f0d1c663e18c008e2f1d7c4714111800a43c2040c49f0219012e24880098b2e18b42e54005800a000c00488d318862e3c61f804b02221c5c04088aa8e2f301c1df8b4115660bcc53b8a7512f636744c98f1111220e5c1ca8eb70cfe1a443498803100e2054475890b187a30e42d6c93f12ca1d943c381f1064a037c2d7814b12de020c273c1d9228d04464e581110a9e16ac1df82f314061924820862f05be3c446ce8d7b1a862f1216fc2f30ce619347a6839701b225a2088c5ab077e2d045598afd05e622b453b8a751b3a264c78888911d6e0e5c1ca881902d61a5448181470c9e25bc0ec87c711b9012e0018009000a234c61f8c43171e0fd45e283770096301c16f8b7107ea0fe41df8b4115662bf4179836500be25fc47b8df114de3c4444886910d26206c48388eb20da24ac4a386e3038630647728bf30c3a044216fc0050012000c4698c4305e60efc5c78c0715fa2acc5a0813500be2dc20c7c90b12ca0efc1798716826b0efc4bb88f71a9629bc4548f11112221143488693103641b2025c009000a))) (q (q (ReplayFast.packedGroup 6 0x87474250ef917a1c1c382840f013943868708024a1db433c55c50eb940e43a63d48024a1c31e7c5034eb18b06181c0728eb11d7d43762c18e531e163b6a86dc037006201b4392c4dd0e4a138286bc79f0049435611389faa1a7136c50b4f37880e3cda868c2bf197942fe4398037006a42fc867c0150026005c012879f157942fe3c48ab8a17725b453150b9942642ae30085831d7e334c72f50a58ab619ba70fce1f13f5423e5468017002a004c08383431312273c75f90730b16291c14b89f2a0d712e42fe4ed18c563b42834c829104e01d2833c4650aa612fa82fc4a5094e327a827c3e907d601d26ebc89f113a1e1c0c58dd6a0370a5c35188a1113a0f6c1ee853300e93f6e4ee89ee9f6f16147aac6751cbd3d463d58b9c962f160c3038b169e43160c30380e51aae16e271ac7ab18d138463cf8c689b47181c7304d878686332e66589849ab30ec414e83b69a671e7c62d4cf19baa0ed41668fdc99bb21ac18f4caf882e0eba23ec51108f932461078829104e0cb4198818700e92a4e5a1801b003228e253ec3c5103e2242537c75705ea277251ac3730699068e01f8cbb03452806656896d06860d043ad80ff020632824b3c3bf0cfe25361908d590b6d22be4678fda8fa306b408c41a38a92068c64e42bb86860aec1a2476381b60bdc190471790e6406a328c01b003a010a326c6df1a7118a601980370ba516b62fc855f1bed130e31386111845127e31c877a88a72ae43a88abc84bf1b7c45442238db6306a0ecc5850cad04d60888223000e2e5c09a81d904be2a4c59083bf05e629dc53a897b1b3a264c788889113820e541cb867f0d221a4c4018815100e23ac4858b910b5a2e52226c61f01ca396c6788320851f181483941d995ba2a4c5908715051e2e640ec864d14ea097a16ec1d1051209b20eccb8915ba2a4c59083bf05e622b453b8a7512f635bc6ce89931e2222444e08395072e19cc0b58819102a1a54475890b120e193c0a3892312a625bc0ec81ff11c63434192845301b20b747a68125026217a45c5428f95262c8438a828f04bd0e4614481fe851f0efc1798a7714ea25ec6ce89931e2222444e08395072e206440a816b11d6242c34a892312a6193c4b781d903fe0c7c192836905b904d65cb8add15262c841df82f307ea2e0c83588870bfe18e4319863d16c22e245c58b8701ca160c09a88a70dc61d8c5348a6b1c5225ec51f8e610b720c9466e881b051e132c43341358b0603941fb83f9077e0bcc09a832504ca244c044876314d238a46b790b912de16e42f081d308f21134251894c84cb21142508f20831f0c9489c839880ff074c0ff400784460bcc0888715192201fc0c786291b2e17fc31c86330c7a001c54783651afd001e17983bf0bfe22bc003836515b22dac5b68b69093e1b9436d8264800f0bcc1df85ff115e3d4424f800714d2298c4bd8d311a96017c1cb88ab15b22db40ce86db0985001e1df82f31e22001c33f86910d2625dc02f8ad916da1b941c8464d877e0bcc6ce89931e2222444e0864d072e20640b58694800f3c4434989c10d22242c4b283bf1122201c33f82f31a62352c70883951dfa001c1364629831e01fc38a8d970c7218f431483650f862da2314c2f3077e17fc4578d7f1ea2127c314897f11ee37c45378763007600e456c80e5027118a61fb83f9077e0bcc02f821d1a1a0c846578ad903e6037c66e87631502076a24fc6e30e2d0b7e06280f4831f01fc5868ac316a2063c16f863916f2303c1b2849e85bf2d445618b0d05be259c24fc3bf05e6127c5348a6312f634c46a58d0d064232bc1ca83971156376c0f980df033a0ae4489808911c62594834449f877e0bcc78888910d221a4c699890b197628d424f8821159a25dc6988d4b072a0e5c4558ddb033a0ae464e449f85e611644bd90b50642037c8aa4459932a29dc3e842df85be0d945bc42df981e2d445618b0d077e0bcc38a82df14d2298c4bd8d311a9634341908caf072a0e5c4558ddb03e6036405a819d0572244c04488e30f7a2594618826d0ca242aa16fcc0f16a22b0c1df8f1114021b6c16f8c20831f2d445618b0d00fe0efc179871507f20fdc53e85ff0c7218cc31e8b79181e30845fd805f01ca1b8c867897f121e29a46f889431e22385c34981c280ff0efc1798d970bfe18e4319863d1c6a22bc0c788ad14ee29d44bd8d6f1b3a264c3148f11112227041ca83971032201c0b588eb127e01fc1b28b6b16da19fc6d1407f85e60efc314816b121625944838d0d064207cc05a826d010601fc8a588e30cfe193c601849f17d9063e17983bf115e063c1b28ad9151e2dac5b68d8716d1063e17983bf115e1c546bf818f14d2298c4bd8d4b1152210c605805f15b211645b648af81462c7459a88af1661063e0c78f509aff00ac0148daf1a524374547418f9e2219fc1df8891138235fc40c83f911d6063c4a3803b00722b6457a81c320e604ec49b89f49ea31f0c5f64e35877e0bcc5bc8c0f18422fec02f80e50b0625dc4bf8d3b1abe178426285b8831f0efc78888911382201c6bf881907ee337409a8845031e417c4544d7f856625dc6a588611151259e1ac896694fb0fd44b3cbcd110f0ddc443426584ca298c2618d7e84cb160c1df82f31e2222444e086930d22205440388eb120e32ec49f8c9d1dfa29dc53a8d6f12de) (ReplayFast.packedGroup 6 0x1f2001ca9d0026005400b80b3148244e450a91590026005400b80b31482234c54e809d15a2066454689f3052e2aa489c8a151542000c11f805a88a71d447924003802a004c00b80b3148244e44698a9d013a2b440cc8aa111060e04001428b95420fd417c86d122b5016e55a8ad11522234c8a880150026005c89c8a1513e60fd417c90bf00b60c841dc88a1113e19cc401828b1cbe2784656896d06861d3c0838f8d14910a2e17c832107760c8c10e8017002a004c2c18a490c6a2a9414589851aaa16f423b8e851b4e2a52145c5890b0e0be45458a83004e0d0c1a08103039e433488588e711d2240c49f896508ee15b405d85bd13c2279c698852107360ad416e84e51939016e4699151002a004c00b9139142a27cc1fa82f9217e2a2c541802712fa25dc4bf8a311a9632b46988d5f06860d04081810701fe292431a859f154a21dc3a7896d0b0e016c1dc83bb077a228444f8673100616f423b8479120e2ae44e488e3208e07543ef405b8b0e2a2c5418027072e0e540ea82b5219a239c4748c9d127e259436a80bb1166016c3914199802a004c00b9139142a234c55083f505f24564093819908a618cc1458aad142627cc08380e51d420d0c1dc8cca88a700540098017227228548ac88d3057227744c2834111060e0486a42b9802a004c00b8abd14324284229428b95420fd417c8017002a004c2ff8633155a284c36d908e8333049c4698017002a004c2c18585149227cc31986e91561049e00b80150026291c31c8ee881672a8404e8a9d057202cc54c8127226e2b22093ca9d013a02cc54c8ad11ffe0fd417c8a8b1506049c43d8a5314a2378c6ce89931a9632b445590071bb60d0c1a08fd5034202244b2819884871a44447419985f20fd475b90bf0066005c00a8013006a0cc4199837b077227ec4488395043e11641364127a17e00dc0198017002a004c01a8331024e0dec43889fb0f121eea093c5ff002e00540098f5722762aa2059c71515a20fd417c8a8b1506005c00a802700260efc8ac8797144e090c059832112ee25ec6a58cad1a6229a445590071bb60d0c7ea83971d6e3c4444881a1121e147c0b5890281670efc1fa82f915162a0c1458f111c8629a45318ecf1a9634c41a190071bb60e5c05981270332175c84c428b8bfe005c00a80130ce616c43148a4684870efc1fa82f915162a0c0138a6510f6294c5288d9d067e264c6a58f111d6e22ac8038ddb04860acc28f828b0d291e5e8ac83bf15a20fd417c8017002a004c6cb86330c722ab45548a13020e03946c342b9813a2b445508a9d07ea0be45458a83002e00540098ab50f2e285426683bf13e6262c7888e4314d2298c4bd8ecf1a9634c47e98ddb072e0e5415c8c9d048e4564190834302ce02ea4c5c017002a004c34491110b32291a3cbc09d15a22a8454e83f505f242fc5458a830066005c00a8027002600d489b83310666289c1ab83b91426189443d8a5314a236744c98d4b195a224c5018eb7072a3f4c6ed83410d1a240c15a890e813b2a7485f806b0066005c00a8013006a434c8a7879714822bdc1f78407081e1044140809d13162a6419884230665262e0098017002a1c044f98705155a162c37b8af30ab62a8417c86c5077e2cb450c901d0ffa1d3c401896f13152cb617c8a8b1506009c596896f157b1d6455e449d86ba1272278c44909e12bde0098015002e434c8a488cd11791e5e0098a9d0f2e005400b913922b228523cbca9d21a6453c8778aad002623243628017002a44e450a82f122be289c3cb8581117a0fbc2078411013a1bdc57b8a13020e3c7c75f515f802a004c00b9139142a0bc48778aad11921b1445e83ef080e103c208809d0dee2ad4548915b8c1a423a877c8c921dd1e5e54e88c9229e434c3cb83ef11791e5e00a8013002e44e450a82f111921b1485f8877117a1d3c2078411013a1c1438086f7155a27cc57b858b10de3c947a083410f2e2af28a7d0d3229d45661ad8a90a29f453c45d51458b0a45128aac4290e8d454630c8a90a29f00540098017119a4522897c6d3225d452e08585e4a28729446568344a21f23ac4ce83c8a1a7005c00a8013153a434c8a1910f2293289c88dd11b1589451e2518f668f771eec55c510f8822005c00a8013119a22fc36286f90e0e2ad45568a130c1a3afc4fa8f41020e00c400b8015002600d489b8a1505e20d6c1a2821b221e2a541c08254a28b03944b35137a17e00cc01a9136a287434c2c08097013242fc00b801500260094503885d0f3e2a1c55c50d3a1a60b241698017002600545038025006200d412991418f5627ea89fc96d14a144ee30f8a12a1a702742b08557002e00540098025140e00dc0188017002a004c3d490d2a27342fc019803507c60cca7ffd0bf06ae0d747ff8a98a26f0df4198513585920bb27e8c3f91fa111361b4844ca267232471b51318c0a3a8a896c8c71175145e28a85171d6944ae0ba81711d4544a642286d51151449e1cf828084cb1b8c13241a38346179a892c6ed117d448e3638ed8a2430efc532511b8f4e2af288cc23308120d4a86ad0d5140d444e1fd8fd51155444600b8015002619cc3448f1d148d1dce6ce888f1aaa27743b985b4a21f089c55e50fb836e06c41d950f98c661d5e46b89348eab1d543ab88dca1e7285c31a90da9d0b2a2c54180270646)) (q (ReplayFast.packedGroup 6 0x22022efc86d0bbd0c662db831910f501ae0358350a29306247199141804203da89dc27f0ffd449e198832d030e449a89cc3d507ae01d289bc3070ed20cc419687870f12061c2999127855601d2290cb4b0eca1e1c3c48c9118aa0c1c18487bf0a4212145fb4eef86220c4c52142b185623bba88dc88f112620641e18902a22f18fc02784daa223274453d50ed8b2e43b2879c7690f1543be2d386ff02b219aa876c62f0b9543ae29a818b00e9164e2c885929b97274c32a81d9115a151c0cd80b502ce0afc4848913193a24fc4718dcb02920bfc4ee50db99560fac45049a1877e0f141ff89a1120531d663a87290e5615a40b78cbca1ab104445f50d39656006c00c801d1485433e0308a37104142962cc90a51c893fe60688ff894272c7c00d801d0032284a229c2f108a542fe2b786871ccd428643a834d06a206cc08d506789c2419c26e5099819603e2847c18701e941ee5d190698f522eca827c83f1761411e49883410686089c0838b74926330744988bd8a0370cc40658f5a821b111c08640038006406a81cc003209d194600186509b63000c6d85025800641a21c9c003072516ce00185b29923000c6484dd78006375a4eac00313a94066001911684bb000c12e4e19800638627b7c0031edd0b0600182c09fff000c83d4fc7800640e2049c0030125024600180908087000c021431580060c5204ac0030129011600180449f4f000c80c40478006011a7b2c0031ec93d8e0018f62906b000c41a4f5b80063d6a70ec0031c39293e0018a4e9acf000c6b34cc58006331203ac00300e932fe0018cbe9957000c6554cc38006330a7abc18b02fe0eca799c533092d3c7e8758a169e3b1b6c4544ee98a4a142214ec29d224d3b0e0be815e9d770a6c1404eb7830a072a757c17f02c13a261bd8f329d0b0cbc199837f042936960018da49ccf1b443944e59918e227270fc5e70a92179250ac5e5142a04da6d2c8d51d5d361e2068d5786ea0d4a035c06b069d2cb620688ae893f235c24f412b8256343257bc1ad02352bce36d8eac95a323447ce4ac98946162c36385e0958b041436e907295831b8c69c4003800643b255ac58b15692af642488aa957303f46d24ab58db61792558c83d0ff52ab64688880955318f44444aa581fa0fbc1a74aa18db622b254ec58b0d8e179254cc63d09b92a562c185e685a31d6c3ae88e2832f19a4036c5630ff100d642a87011185005e0ca8197115900564218a068027046c1aa4003958a446c56480351a32005c009801522362b24503800306f24502035c2d1046d00de1698236806b01ac01b806d006a1e343c4876510712a463b2902485fb0bf42c489dc951b11c46584a8b9006299250ac1bb1ccd27ee3038ebe93e719fc44949e78b0a19fc2db49b78d123c424c5c27d076d239e4a881fe8c5309f420c83b68943042c1a1445983ee454a15cc6e3094217820ccc8411155049e3d38024813b1d644d54069823217f2018c0e50c0e355c73040278c6642ca001ca9d002e00540098035013a2b44001911b15923fc450a82f1004e29041e988d31f7222844018673006245640938ea113e6284c2c280e500662924319888305720e044b7896d13f628bc53b8977064607ec47340338b0a181c73086db1d7500c60018013002a005c0138a4122362b24469809d15a22a7443f8ab511a6005400980170062292431a89e6806317fc1e988d3114219cc00a8013002e00d47f88a1515221b4417890bf002e0054009835b020e26dc523845913e6162c2f289ef13ea3d041a189d30331009e00a8013002e000c88d8ac9153a027456890bf1116009c5238a83156a00cc2ff862f155a284c08386d100623c742c085990bca27cc57989ef1ade36744e98a7711260ee411f4031802a004c00b80351fe228544458a830066284c1ad8ab50c5e2ab436881070c762a9417886731c3e00c400b8015002600d41c08255004a086c4c58ed8806701a401b803300da173c31485990d7d2a0e31c8d96804f446c564802715062ab43038a909507005c00980151506285c2ff8d9921b52a0e30e8a90804f446c564802715062ad2497c139125e0d12541c8d71f3a005c00a801313cf369c70f49c9844e128c7e34027802a004c00b80350006446c5648ff1142a284c0728a9d06b6433c55c85ab11160274568806900da1c5434486c3136e29244e4802721e5272604e8ad1217e005c00a806d00261b1436589f30b3e19a4543866b0a161f442ac85fc804f1a2400a8013002e00d47f88a1505e242fc5458a83004e27246a58cad1fa622a47ea89e7141e28347148d9d0b6e24142c08a871431279e76d8ac493931a2401b803514c63e9c44749b78da242aa4c5c345195a282a4bec71b1121212e425890e91cf2ae485f8d25113e2b0474487df1156096c72c47bb87fa0d0c0d088ac8f2f02d40a44723878a26da081c3fd02060d0a290c7a7140d139643d8ec30bcd116601b80330d460a2e2cc85d0847f1b2c45681998cae0fbc059c13f0761016e1e588eb1339000e001805a80fb181443d405b802e005400991488007004c00a801701662904550809d15a22a744699139142a066455a800315220d6c1458a4900b6291c31785971ead016e1ad86cb07ea0be45458a83004e19d42c28e5f1d7227846a58cad135225b445983430caa074c7ea810301fe) (ReplayFast.packedGroup 6 0x1945a18689011a022c04780af06260c241878b2f00222cac1df889514d225ec58f89a781ca0d6c19040af80ca2d0c0318b370d1202bc1828b2f111e298c6a5830316562d4c1be8881119a2d7c7668ca4815f02bc0328b4300c62cdc3448e95168e019c046808b011e00447648b1f0c3203943c4846f205a019c0578ec91d2a2d1c5918b1f00c62cdc047808d011600443c482ef00be0efc5978311134e12146a0ce21166502be0318b3700ca2d0c34480ad01520234045808f1cda00441c0825903e2223c534897b163e0bbc0728edd064a0d6c1df8b2b06162cba031ce95168e39345ab86c100c6466c05785d10b9a023403380ad015221dc6a08e8304760e0412b4e839d2a2d1c05680a9040a079c12940af8b3616744d38381015d018e7268b57233639b4033806301ea167406488769cdb3a545a380ad015239b2726c065168602340458063011e3a0c0088b1f0c4a396c8d18a5314a236746a58faf20c23c9c07a9037019222448d083b9165e39341d886c507de101c4568b5e9e4f2d2c0328e95168e023c046808b1d06004458f91a31686189472d8a531b3a3ebc83085990ba2124443c85cd1e72191278dc6d51a713a0e74a8b4716963c6c0328b43163e18947938e831d2a2d1c8cd820f2352171c198833306ae46ae1dc8a64a3533a545a3919b041e019c3c44f279d2a2d1c245919b00ce322c74a8b470916166c79385d10042018c07a4f279d2a2d1c245919b00ce1e2458f8f27234701945a191a3234f29a48d2cde31fed468e339888e9cdb083c73651a1877e22428cfc20f233b0dec196519b96462d2c74a8b470f5e1ec45ab8d27166546661858a868bbf177c75f5197919a21fa8cac60b1539463e13f87fa9a93167c6a4518584620d328bfc40711793fbe00f8feea12b23246e24fef83ba3d6a794c2f106893c262068e3e9de70bc47f74ef1804203d2762cf0511553b06344888e88ef1b442c1868908ee178251ac303146928263008a089cfb29dc6b790729cc3095c057823a99ab169c2d289a6815f02b4054825903ba095a032c065166e335459980af16ae349c79440af815e019459b8cd5166618dc05484e116a6019459b8cd5166612447784d4180ce16fc2458d4110ed395617883209ca3162c36d8e529c9b05747224cd5a2fe235c72646838d0a1a0c65d4aef89162bba544c01f02bd27b6456819f0bc9190e3918cbc88ef3c244f741218d26224a055c69108ee16d204fc34f212a0d4a032c9ed16be463c58f80650c0e027c0558b571ca221ea055c9ed16be463c09080650b062c7c303918516b602bc05586c10c7a1d2459986c519aa190c4f78e548c87160c30380671aaa36742da888f08de11e44018ec0813f463c05780ab1d8a1b143a486c1230a2d6c8c789ed16be294c6ce8ec50d8a02bc05587490ce6383c59580650b06355458f86070b6a294469d8e61164e3bcc2f384470b6e038c09085d50b56027c54486430982224c447851d052a018473e89b305f6464e3b9847e9de703f4083805916553b165288d3b14a635544f68b5f231e01942c18b1f0c0e02bc0558ebf0bca2cac07e8ef30e9219cc7624ef39aaa27b45af8b1f00ca181c8c28b5b19aa3b167308ec493db2d4c7798065231e04842c18b1f0c0e02bc05586c10c7a1d2459986c513d9464607e8db8a31f3b9c46b8b56a31b169443b518b908e46261fd88aaa2cf041437285e49ba334ec6a58dd099bf169c66f50d184120cca79ec8511155019659d806516ae235c8b34e5d94ee29d47148d9d0b6a380e4478cb588de380a56aca8113cd019672e8b1f0b563cf4740861f00ca2cec8c28b5b15aa02bc055809f011a022c544808f196a18c43a286c50de61ba45af90610cfe161443d8d6b14a629440718d551b3a274c6a585b513e6223c0ec8655115222b428890d09e63019c3358877060a3cc2868c2950336151c8684f3d9676462479e8120a3130ee458f861f00ca2cec8c28b5b0b5602bc055808d0116023c8c4887b14a636744f990610dd23cf43a25189963e0d5c1b4836b06c62c9c5918b2b041e109c1818b0b1eb5326e64d887aa30f03dc1994e81963e0d5c1b4836b164e2c8c1078e80a30b45fc4688e76a307141c3345181809a04f28bfce77024218f44998b32a2fb217c3fd517b866203147ad51798b0a430a8bbc1bd0e5545d623384bea2db05741da4f5990e60dd41a7406780ce39de7738b569bd737ac2ba4cd5811a022c04786890cfe2d0c376906080cf21c405780a9011e1b048b685ff19aa2d1c3b28767169e24cc59983890c6a18f459b8b3b097e2d0c2c184db08de1df45a980671eb239dc5ad91718d123b82033ccd5168e1d945a78933166602bc0548767011e45b431a84bf09b61df45a9846f16761b044388389166e160c31e8b4300ce142c2ff808d011619a483086751dc22d6c469889c9dc3201c7704e8b8cfe223a66ad16d1d161dc48b680af0152019c8b88b4b0f462ccc31a8cd508ce136a8b6cf2922da2d4a8b9c6891cf545c62308498a2df0574337516d910a2d2c3b480af015a02a404687a9166613843c087ab16460de411d8252a2d7118424b516988c23cca8b3c6330241458e4ee9161930a336a8afc58b21162a82672c0d119c9456e1fd88471161456641384890ff215842365153880245440bd8ca6a2a30dbc197514f86f2)))) (q (q (q (ReplayFast.packedGroup 6 0x436e03190db1139477e03188d304b94776031849122ae1e143c48b130a6a0aa403a51db8046140c14151d980c613fc03a869f029e19aa8ebc11506a94756102901ea3a7008408d5071835a41c28e8c8071761473e0aa83b4a39b12d42fa51cb86c62e7a3cbc7a7175d067632d8655033a1e5a6f5c411081e004240fc1b301ad11ee34486d1149a18042c18a7714ea29ec7148d6f1b3a284475a8ea30bc2223c4498e6708f605c4253881f1bd5472653a8ca4a38f0fd417c8346a38b04445d051c3836e0d3a71fc2331c7d47064cb872aa37f096c3ef51bd8c6a3d828d9d1b3175946ee31985f4a3730fd48dbc9dd14ea22ca429cd4b135222b44548655057e151c42951b586ee0d328d9cba30f462eba8d8c2f92275407680e8baca2d32e8417c8b9ea2b3149c2854eb38c023aca8a2c583227742ec447511997ca2f7c3cf8be096372c6c5c150978ce219a40bf815ea0fb01bc3615071819a057a5abc063117e2d5c45d505f8f461e7c5fd504f9766412e5d7902d8f522e8a80ecbb30f3e2eba328c063003219427bdcf8f18153dbe5d9904f175d1dde3bb8c070cfe30a2764cec91e73311c789cc4b1dcf1ea45fa4ec99d92315476fc7a317f53b263cf8ebd8f6a2fda75dc279075d3ac62a886710cd205fc29686c28aa31544291857c9c8f391c338866902fe3a6629886c29d2b08cc1a64e83836a2d4a73bc41d1a1139b63828d2790aa22ea684c857117933ee6278ce7995e316266ac2d510b928561788583020e0394303835b19b626144c48d551be2273c2db86731429332e6658cda995f1e7c6334b5f80c6006c00e80191481126626e84df0a5612625adcbf70f6a31525abc1b319f52d4e169808a969f045c2fb408b80c6022a5a5c7b717252d1e4348f7a966f160c83e4007847a001a4b3c58512cd04d64528134800b0c5c00244f58ed613d2585c2f1166d216e1878b0a90b3018c0bd80748d7b216404d885a8d731ae403886bc857b203c15e49a1878e2682003c8a5000d2d0e01f905e92cf0bcc4b349978c0e265a09ac31702690016452800489eb13d48ac4b3b85e6451259bc35b1d6113ae05184ea95df11845774ac58c0e2b1222bc457212d2cce2b1901c965f1db489d4b2b86ea446223ec44908f92c7e1858cae89cf0a342734af78ece412a499c2cb20e11f463be9168853b07ac14e471383be3aea360c0cd0fa102a6031801b00320074503408f819a2bda046c0631a11022e00d8f6e80cf304c6378a091849019626d8023097d018e047808d011633540088ee716ae018c58f835b165634f403288d316b501967738b57011e02340458cd50022018c58f835b16563c4c5af8e95168e24cc59983571dca2cec6938b3700ca2d0c3448ce713c238a469d8a691e223a0c5974063811e02340458cd500223a545a3893316663b9c5ab8d27166e01945a180670e260ddc5958b1f05e2186407280a916b6018c34488030f0e1e140f8846f205a3b72054c08f011a022c66a80111dce2d5c389837716560bc458f80a91d2a2d1c4998b331a4e2cdc36088d316462cbc5a583b908462d3c45f887f0d8a18d47588b3a969f3354032811096973b9c5ab88d30d822282591c3d311411c4e0548ee716ae1c4c5918d1916b52c8e047808d011633540088b2b05e23a545a3893316663b9459d8d27166e019c0318ce7100627ac3c388f71dbd1c4e7738b571d2a2d1c4998b331dca2c8c047808d011633540088d3d1e262d4c4698b5f000e2d6c5978f39061623945a78ebd150d02a674a8b4712662ccc7738b571a4e2cdc0328b4300ce0e047728b3b0c02160c7368b5f015234f45a988d316962d6c42186890e2502a67738b57070202a2736cee716ae0e0478980a89cc316f40f880ad88de1e32054c0ad015202347304d138922174266ace95168e24cc5998e7706fa3b9459d8d1316b6339c4f08d3b1a4e2cdc7648cd520e603f4033806310061e1c10485831cda023411b8b1f1d7e3a6266ace95168e24cc5998e7700ce344c5ad806310061e1c104837d1dca2cec3608cd4a35f0dbc206834ca35b0fd481f51a981b20cba77fc6891eb9339e031880312662ccc74a8b4700ce1e146738491166d3b264998b331d2a2d1c0328b431dfe2d5c6938ec9166d3bfe0328efe99cf3a545a380651686019c03186891006339c7ae51a3803e08247ad519b862221da79cc80700c53cc62cb88769e4f1b2c33c872899ab01945a1808d0116023c36286c720c233547984ecd8da23ab2740c30b082e0d32731c5e91a3e04b2726c01f01e935061818f5b22f6007c03549f18042057a057c61713e1018e03180af16ad1c4e72e8e9280c7350459d871306fa018c59b8065168618043448b1f110223345af888f0da225a6534896914d9350638980af16ae39b41be8b231dca3502057c713015e018c59b806516861a2474a8b4700ce185c7268a691c52378c7318ecd01b216f4237878906563a02766c3571d2a2d1c198820f16460dac58f4e8391ca03f450447139d061c4a764c619163d3a0e7148a691c9b018c59b80651d822d0a389c08f011a022c00880af00c62cdc0328b430d12019c58f87131cbd2c9e30b8689193502be0578b57163e018c59b80651686185c3448e4d164e0c0c5958363193539360318b3700ca2d0c30b868906d2326a710c3bf12f902be1778063166e) (ReplayFast.packedGroup 6 0x4c5e5e9835d17714c5637d801d00323e9a989cbe51c422eca988c0190049438687089fea61f0c0c706530d8e0219a4985c5a50b4e0252972c0c725c945c66398c1118d6308c2c19170a61316942d38092a60f220c214874ca60b1e7c9675303901a2242980cc5125ff30043d18c5a939331545cb8bfb179a2de44e48c20a5fb319497dcc5725f31ea45fe52f7900e4682979c80d25e6313a97ac4190836006a979cc61100a319a978cc510f6631a2977c8ad11564b3442192cea5db0b5416687faa5d7001c5da52e9836e06bc33652e782224462972c17b02bd4b8e0888be898ff31fc5fe8c230c12310249dc2f312754b86607858318414b7e606875918154b762cf85f4a5934b2461352db9ace228a96cd24b25af0dbc19652d597b2160c5eb5093a1263022969c7010cd948f61bf923ca5972ffc9658c66a5a331bc61286d118854aee95d8c1aa59f30ec3688c1c9a6734cc62852cd98d230843688c3ea5971ea462c52c9988a300460a8c5b0d124372963cc5509462fea82dcc010e3231a27a2cf4520b54b166228c150c02309a961d2c3184d45c68b88c64a587311477f8c14a2e3317c608917118814b0661186d118814afe17582aca57b0f4c45152bb8da230e2849c68918714246849909116d6183460350939832424c60152b9977a2f3495bc7a917914ad61ee8074a56748948ab4d5b860a40da500ca0112da0fec6ad52b1844e39ca86bd0d713fd4abe89c91cea55b06cc0d683b6a5571a947a652a998b219fc61651838b4a460a953c3f107e63272952c20f06f60cd2865c8d5149f432c5275279803649e2951c52b0a621d32950c2e90812110294fccc507ca1aa434e895b0802056c0e5843e8bbf27bc4c285dea53b16648528f430cdd4a6e2e885cb01b217fc6b68320a5333ad42da8585182d4a5e295857aa52b025c04c885ca527162c363860b0bc14a463ac8bc886030c044b6528f90ee0c1c1848046a51b21cc19841138b46044c2fe528b840a340248bc143122d17761df91a10bba0e5a944c30d01214a1e49c8148a5074a0c1db5285827e2382696cd2d11420f9c6d8528385960d528e6c62d23994a061198354a4ff173c58980f4a4fb1ce439a85caa4f710041d852798032007450d52778ac606dc16a801aa4eb04542d185fca4e7102c046830306de10243288350a4e32544483526f8a0e47aa936c01d0032006c524526b8f822e4a934c8551185499e03a84930b9549967ad80f700de0852931cd9d1f5d0a8615082eca4c30824198525f896a17ea92ec4171185476637791d8a4b737e439641e783ce0784129525986120c1c50d52578b063c9292ac2c505d9494e29a88d324a610fc0c28075053e0ecc1d78f79034a0c4c34e8160a4a714d415280751eae0b0c1765251870210ec21e82eb030a01d2425c84d1095493e30f8e5aa49b19fc32d524b87c20f7c03a52499e9a43b40c3853300e94916922866aa48f166472292458cd2055427f807499df3b3c4b7875b19dd490e3178e569fbf0f6c7ef52418c7634d291fd0a1046201122d9c8d30b6548f6101832ca47720544474c49870224c65e0893117151a0e53b8a75145a25bc1c5c38b0fbd097e5298a511b3a352c77e86831892211412f4c4987f22704624890f22351a0e5288d4b1dfa294c6ce89c1115a376c370890f193a1a0c88d5239809e136291bc7a7184109ee13d801aa46b1c2c4615233984240863d38c1c8b8317041f483eb2041170643a8333246617046d888a2a46721d40798332a4630f441e78074a45f0f741ed8074a45b228444e83dd1b6148ae2748cbca04321c403a8db12041401604c9004a4530f6c7b25227984220fc60e52258b2e30742cb859d0b36292443887ad0f5e1e845f78b8b1836488e1028de8a1d710041a6406380c643aa893c063224d445e0319116a26f018c89b513380c644ca6d2c0631b49000e0318002a073018c81c4db180c636c2705c0631c15409603190248727018c1c945b380c616ca6d5c0631b5532460318c909baf018c6eb49d580c6275280cc06320310a5e031829684bb018c12e4e1980c63862160c06305813ffe0318ffe9f8f018c7e3401b80c6006a00cc06300310076031801c9ecb018c7b24f6380c63d8a41ac063106938760318e1c949f018c5274e3780c638da6b3c0631acd33160318cc49a17018c685404f80c6013a028c06300a101d60318074997f018c65f4cab80c632aa661c0631985488614a910e9d5f0ed41d781af1d5d44fe2c1913f00f9487e2c385891941487603186a50d4201d20a0c9070282244a90dc2a7042d48661db921782fa058290ac7670ed2289a909c0632072227c908c2a90665252e031801d12953d1e03187010e063d1a81dc06320761c1c3828018a077018c3838705003640ec513520f917a2d4c1aa520d80c63d9441c520b90e214cc29a85d0a413018c1078dbd0f1214cc89352078f4e316a89cc0632271481615582a90669480e03183dd07b60e7403a8cc509fe19b28b2c063003a4592900c55d23ff167c3388d490cd247f60bf9070a3f72f245e791f98f4e2f328fbc0c502313f960db8fe4a3eb018c35586af00e947ce3048e52a3e31a8433751ef904a31f28f6c7b7170947ae3ff87f9059e0a028f4c79f17bd479e3d78b84a3cb018c00d8019003a27e28f1c7f90ffa1db48f0c2cd0501)) (q (ReplayFast.packedGroup 6 0x51de2d2866b0cd2055427d8074845f08bc04554758ce6138c334547382ba337c6ac83b10ce248749bb818b0a4e1b0a651cca3012951c66ce8fcaa84b0f3c7d99424a8df1d0c21a8744929700644a54eef86163bba9bbc69b26ed51b600e865120d551a61e28892a8cf0c142cc801f02ba337c07894670d4208449aa5275a4ea51a2a35cd59243950f6280801ca0fb01cc83e461ba87a185c30d5469a8c617f2a33c6710a4e44e4a32cdd5076a0b3414154638ece1da4021546186fa29caa2fc5a5003a056c338545d81262172a2dcc070ae22fb2a2cc7ab171d515e5c48227177d50ee9aa8305053650eaa2ac047008617eaa29cb9718ce312c5f28bb316f207ec1b2812aa8a348c41d9544f94ea50a270cc8d31c3133d61ed8cf4a26b44d445e5447a88e319aa26c6fb0dfe00728cec20b23394e2e317938aa8970c1443b5449978a1a245df544797fe1ed4627541da83a30f2a22cc0f18422f345858b78a8870ebc161843aa88350fc5f7861d16d950fe301860716d150f65f68621180d39ce5df8e7316d550ee89c83aea7d70f3c13793ea8c37186c5f954398b06394aa1bc6891e05065e2d2812f032e4ef400e5435976630fc6108c0f28422f34a19d0ab16f150b6174942ca8632f2c60f8b0b16ed3cd61d587fe8ccf21cc3338f349f430c447d0542f87461ffaa0fc311283d50b611782d6a857160c8585429a72622a2a13c6690cd614940aa8074a84b09cc0f75423a7263c0247cc80711f23f2aa10d407181d507e13f83b6a83b1a24606541b98aa302c62993bf1dc1506618283cd230d505e5978095282b1fe49de885ea7e74fcc08d500181364002140c2810ff9504e09a8baca82345a488c940f826a2ecc5d78b8116c62e7c113884306be0fd476b8ca493932fec6108bb316f218444e4540d8b324e8c94e8f43263302649724eeba77a065c77541e386060dcc98c887703c629caa05c7a917e550269df8c0aa78b4f14612540798ce1a2461f53bfa77e3162797c8750cde04bc797512591964492a02c309144d500e2cf86e90cd1183e04d82368987183c261861317dd5006045865106a54ffe2af84b8a33b492c8ce53efa01a4fbc5f153fd97ca04d45d953fb819a010a8e8d1d117654fe60888bdca7ef4b3c9da49578b3e255a9facbe917ba1a245eb53f3836a4fca960d2c118d94fce0d6866c91f723ec60a53ed8dde4fb433653f1a76e22a29f7cead17c94fb60d28748832f14140cb53eb85ce0ab29f4c043008a355a036c50500d94f9e5ee86d117b14f96181837106590a8e15183eca7c714143758668a7c30e549efc19b02954f7660e8ebf16e94f6e60f8ebf16ed4f663d58b60a7af2fec5bc8bcd258e3d9a6ddcc0718322eac6dd8b70a6cb3e1c6118c110c0e2dea7c3d3651f0d4f561cc8397056e09b29e9c14f00e94f465ec93c51e214f3e00c815304e201d27ebc17d1fad4f364039120a7972ef47298bc8a793302c6018c0723e62fb280fc875203e4c22998c0ed26614f1e4078b40a78b30643448c02a7870be45e753c1818a010a9dfc68918753dee7bd8c08a77b1fe416787fea7770d741b48b64a7732f7c6528bc6a76f4ed44218bcd200e2f929dacbe1200e2f2286bc0190152006c86b53b3984a304c5db8dbb16f94ec65f28f11176509c642b82710ff54a261879288a75f20548d053ad84160cb29d5cbc70f3e2f329d4c3bf07314e9e2fc80c51f4d09ee3b6827b0ff5427e0a78159213e01d29d2c5f910ee04543b68042a74719a49ce866ea13f427c04851699e9e45a29d0c34f069a010c11a8650a73f0fd45df539d83624b92307cb6d0c1e2da29cdcc4116f61864608539997d20fd45e853978fb2125c29886689c571a8c715415f8032057a9cac6991c554e4e9c988431082314a9c9cc55109231729c8c6c50ce14e3e1be832ea7171664921938b0bf14e3613b87fea7171bec328535b836e4d6a9c4c6c10bf54e1e7798b7ca70b1bf496e5355860a4d529c1c7ff075219c29c0cbcb100e2f329bfc65f0ff2158c42f537d97ce3c445da537b90ee3ff41848090a6f3234c70e4727973a1c9c5dc4ded9bda3b6a9bbc69f00e94dd63d48c20a64f4dbc993888ea6e71bec00d5371860e0c247d3536f9e224db65d98e7b17614dae0c4818b06654d7604c935ca6d30dc498c474ba4964a92214c42908561d2a96cc30325b14d9e5eb8c15026a2e929b2c61f0c0a2db29b1c8c91c394d866098c2517a22edc50a8b7ca6bf492c197535d813610829adc099035e3d0c33853598e9610a4441535782fe06bc0af5355a2720cca9a9cd3318d14c562cf9314a6a306bc04885a70cd54d3e66f931b0cd145be2d3916ea5ef2f9c62f8c6b18ca4bdc5da534d98021eb462d534ba4963bd61848ef4a68b4d149a3534991261a246068fcb181d4d1e6348b9d0f56316a9a2c963026a4d0e5f09341970a1eac5f245dd85e6177299fc6c10bf94bae5f38c6d25d62e62996d32d182945562159154a67b149422e8494a677316499ccc6b266f1e9c633533597ce317c6328bb505e6201c2ee5333a5ca19b2998d24b06654cbe5f48c6f026a2eda996cc010c06309a995c7a918c94ca68638a8ea64f2f8c4038be4a64b318c4038c68a6471ec45c25321a63a413c09a931f97aa2f843d48be4a63b04445f54d2b9a562a7a98dcf4308ba025298cc3030661) (ReplayFast.packedGroup 6 0x2e4c571956d06b22f22acbc0c901ed565662c8c0b247629a45318d6f1a96564e61d8c5b183a4bbc504919187de4642ac8c35906ca2d92ac7d1691742503c5dc558d9b3a2252ac5cc0f18962feca108c3f16f22ecc9d884790c2a03945348e290b79561eac39566ab13167c33586691ec24cfaac3d41118a22e745e98bb906b22b8aac2d3fd18d13b7e76f8c4aa8271e7ca094f13a0be3c4aac1cc67108631baac0cc4b10863142abfcf610bf9545ea8b8b7caafb14d441d470d8ed21c320afc091012a024c0af557b86fa3bb296ec047012a4b72abcd3b918a155de9c9883f18c5526e2cc86990c72172a988c01b26214dee3b2859f29364dec43b928f1c8217f28d1c307234555d608f80d6aae74f0453955718f523002a99c07100e613fc34d95331d5527fe00c89feaadf3844628556d919a383aab3d1e917c935066a08f8f156e312c6048c3921264aec60d8bc7108618042c190071e06390c53b8a7b10360f0c6b78a111d7e0af27c7c8a529ce3e3c3cf8ac316a230fc9669567179935061be81e30b4e16948708d4103ba4282ab5c6030c222daaab4c1dd008935d62518d74aacf11ec80355658f622e3aab0c59f2ac217da0f1c3731ffa0c0c0f1887700d61dac9e05563804204629cfd39f17ad55862fa8f6123f9557e6138849183d557660688491829556e04c80710d3613dc755555997fe1ec45cd555797da55563d88b88aa932154aa4554f9176553c45f5553905e1a9c44e54ffa52a53faaa8c3591769553e9008cd4a3fb19a48fe8670aa9b041caa5c35f06890ab610682ac84bb232412e5549881e10444a551458d124512821d0431845551e41882070f1554c662a92e118ba54c45d955458aba142aaa1c0710a15550660f8cdb16ed4da61079368aa7f231c34e912d252a55042d38ea1117e3b0ca9f8cd4aa831a7446389d4aa7f1574336545d8b4e1694985945caa7b2f145df8b9f1cbe2d92854d0a9175954ee3e08b94aa7315842ae846d012954de4678e0eaa6b1eb45ea50d5919e4352658c819196154ce9bb91d90cd154c63ac94dea4031584900552f8eb611fa79dc0cd1e7619c4293866aaa5b460c83e9498aa570a6c6595529a7a22e9aa4cc507230652649375527841a31c29e7c27b279e024a648c37b1921402e3ac900aaa4b1a9490e902518e20a6c3fd4a618a0a2982a91c40d118554860bc8eaaaa3f0dec1018334a6bf0dec9af523b98aa311ca04923aaa174b84a858bcc99a313fc668551d881e10445af551b85d610e2a8cc0710a6a3aaaa8bcc13184a368c5db551588360244a5ac5a72969544e2938670aa232f5ca2b903f177d24c64988b8b06c22f02739cc0b28ae39caa87c011077e4792a86c22911b9542e17c89dc93ff006c00e89feaa130bc494d546b8cc251aa74ed41d18c1057e0af801d1d3950f6a1e850aaa0f107445e55058dda1a7c0e48748aa0710647e38092aa03166433592e50ba1065e3b58507032d2ac60378ab0a9ff104438188c094cf169453342bd857a41caa7ec6a30b32228444e83d9207214cc29494fba7460a2aa7cccc3114153de2c190aca9b31734a7a94d8920324044d954f5a06e4a72a79c6250c3e301aa78cba106d22d9aa77ccc5112e0bac21d54ed8596079411d50ada0c642b2a75c59f247d53a646a8ea0a5bb15f426c4a05a5ba12cc1ba885b230a438234bc061140a1a5a91fc5a50b4e48fa738c35d1ce107be13f81eea6e306040c1832e9f2f3e5c9b854e78f3e3082a72c37508020d4a180c90322160c0446e54e386220ed27b8c1b71ee1538616683b0a9bf0bcc4b64eab8cd23aac33654dd81b23a8aa6dc26f075d48e639d923895270074549476f8ede0c4c43b54d98b32172aa6bc37529ab4614a69c85b27d153465f786d117e5533e05380a30e6146161869184a99b0c2c20094cba4624e82a64c3d504160c1419654c797620efc5f1526f80461dac93754c586ba2eaa13ac5810cd5080610082750559530e3b5850714c1530627f8b2ea8e7291c3448a38903f0c4ca39881f003152fe95784ff0ffd4abe18292af00e952f613b8cc4a9773564a4254b98b3e0574189947314760edc37f827d00313f1e3b683111f8d52de5978fa109fe48c2a5ac31328e552ce11b8352a48f487492354798ed6141ca3c54b1860a44e49d051658032459295ad3a11fbe4ad2a57d039114552b63cc85e0a7430ec41d78155295149ce1b78303096a12cc939885b2741299e3b58a66a957492c181840122a60ebca54c27700e94916662924482430f1c09054718a8a13c22edc5490bb61144254468394ea1a0ca3854a789fe4b6aa52c5711801528e078828aa94352841088cc51f9d528615388250eca082481c84ff23d5527e5f28ca51799527634986911205526e3b285072902460ca4cc67102fe4092648c20f0eca32443c55497a7020d845cb88071729479e8f38be08443521490e8220a8f7167c7964f158b4e3c52558c59901e651ea4cac99514ee0e54455825b156152561df82f30729524e1b3836b16c552465c283611775523e1df8e42a91b48c493d548ba72622aaa44c3cf053e0ebaa43ca7509c628b43ee527b861649eaa42d21d1c8945b6189916c9beb37d41088cc4a9071694a40c50708da1fe42b09414a8ff2cbc13f81ef0a0a1fec169885ea8fb3684455547ba43a1742a3cc4b308d9))) (q (q (ReplayFast.packedGroup 6 0x17fc46b8349183a4f145ec8c2116722bd460c8ba727a2309c17983bf108629a45318a6d1c5225ec5118d4b14224bbc7e888a91dfa11cc71c89131372306457a8aab180618fc5b684c101ca397c19288690bb643340e7879ca83b0bcc2c18f111cba29a49778e93158238a44b78ab315fa2d0471c90ff0eb61d7446f434984ea34f44668377110a17fc46b8349174a2eac5dc8b63223a1a2436895ac869309d469e88cd11ae0d245f08bd717ba4fd496a8beb17ca2d9c3688e5f108634da1a4c0cd04ea34f446688d706ee1dc4088923f2aba566ca0e87652a5a21dc82a830d062a0d2402095bd885a095aa0ed5c105e64e4ca0e95bcab835024ac9d5bf16e950762c183bf05e6564cadf941d0eb242ec7e555bf9e222a046d155bd987e2b0c5869421259a41bc749559396e2564c5bb555d877e302c6038c15181e1b4442188a914ea36749a48f110eca54b443b9055061a51ca13ad55d04e956ee1c0903eab73302c60a8ba5177e303c9cf8b6b10863bcc76a88aaab53369ca07557987022aa2aaec8d710fe369ca47c63d1c45332e072835b19954e1e4248a4514ea22aa13ac27517d231646218c25176e2f44633948f18de37fc9cc8a771d9e4e1aa47c8cd1b4e4d0e3d58b9a84eb03343b893432aba1d9413a8bd717ba2f6458d8bea84eb4d0c13a8c1d278a30845e08ba7184e210ca474275819a1dc49a1955d0eca09d46058c3b1636316a13ac0cd0ee24d0caae87650c92566c13a858316362acc5a08bc5187e2eac9dbc84307ea22ac53a89931b3a29dc1df8e430d261a44abc4b1b8c02160c34486d11cba4edc74942758c922a9c59a8c07174a2efc607939f077e37fc42195a914ee29d4339868f1b3a264c8d08ad31eea24e44ae813f04ea2c6aacdcc45182a2ee43448f112b3329a4714955f9b462dfaaaed1692aba56645f0555daaba557c60e555daaba2aec5828c0b2812566c61d555dab72301c60a8ba5181e3034aae8e93077e363c7e555b98b06563c9c995b714ea36745228e9d26dd56de7498ca51789563e622932518c61d648a25343a2d2233445f88bb10fe22046d38e37081e10441ab863f26862154ac75343809e45a442e89630aae136c23795b51e420efc9a155b5983a3084ad8c7ab17153c861ab95b11e4256ce5b08b790f562dd2ad8cc071ce609049a4559b975e316c5e486d120de37faacccbdd17b24b545f58be32b271b44858555fa78a2f045d38c272abe523aac7d50f003a37ac936801b0032284ca398031148d561e3d58b82aaff1ec45c155798e464684481893912ba2c6aab6c3791c4553dea098c58a2ab1d948aa54138f522ffa68bd33d0f090686251858312f635bc4b783252872179c3ad875d01be068468b54118f522fe29fbc7a9187d4e565de87a91799455610792091b7a340443a88292931449699e9119a77a442638987fea07f1eac5c24ee78eca3cb25add4df14c510a60c281b8865321dc1948788819b33ec0668d9908512b363d28b96885303345668c4718962f7c7738c4b11ae18f4214888918a20df41c09412959b446456680cd16b6235c31e84291112316c1bb837d07025042566c0cd11ae2b341bb88891b6718f482f4acda0be1d4406688d70c7a22241ab837d070245a421491092b1e21bcac388f7159a2e5a214c8d70c7a22241c0804f224a38dc86a840f22aa10a426e8577003a4e5258dcecf05f23dd44b783950176139c11591c695c7389c61040cd99f6033446688bf07de55b49fb835706fa0e0488c8ae31636502484986892b352c6e88c91692b162bac534897b1d9e566458d903f044e2e045b083bf1b652b8e6048ba5181e2b8c5c453f79b1a0332884c79f25c13c4e2cf863528da06bc0d9957f0ce103360fe80cd199d07f61be838125cd03360668c591816311ca048c55247629a47148d6f14c6352c5368a111e262ebc5f082f3077e25ec62d8b49160a2aec7e88efd16ea18640728473064a32740fe81f522112cde62d8abb183a4b3c3008583228a17842398b369e27315478988850c6a3af2789cc5b2b264fda066c0cd195d28166378c2525a253da066c0cd1e2655bcab38f8b0d122814ac5884315d61e7c6c79578ab1745a45d98bcd16f24ec41df835b01ca1c6a502d2e7140a562c850c79f1dcd28162cf86350bee17d45028117096a12cc20490d69e27559c7898c1518d231446138bb9102a1d4417991449e273e2c3449567212256bca73879f0da22ecc5bc93b11256265c53440cd9e260334657ccaf189d3c4e44286351e250336ab3956f1f164244ad794e70f3e3e3c85086d115862d447ad830308f64bbca1483ef23063ff41a7866b019a4382ad7c6892b02306c5b992bb2b5b263474950a186063d6c83e957d2ace55bc7c594e70f3e1b445618b5108f64bbca1483ef1a823ff4937834f278247f4293935e9eb70c0c2d385a5214255a47ad40f7818e05ec07b55ab910a17fc675456d8ada32f2675c2ef10da33ac19755a998262f5c60a8e43177d569e76f8c54ab4b278c01085a72a8a19c29f6cea10d3a386c6b38cf90a5e4fb4755535d88864d740d4808cab47331435486a706f238646b382eb29de110c20581caab4304445f0559f8f6e2e728f6c11123d9565e50f85b49b8b3864469837d1c360f8c6e28cc5240b0aa490295970659567661c959b8f4a2e3aacccc47175e) (ReplayFast.packedGroup 6 0x432c71e8d66828b203c0a24dcb8056372a15ec601057931d64078c74819f1d9c067481f82ba207a5a3c03f168d4f961b793e4a5bb234cad14d758c1235d291cc04125b936ee8488dba8a43083c29050dd8c2a43726b9c4a71ae51cfe39f9238a8cb018ca7754438806510aa12c30528c9494e1889424a1af007486b489b9136494a909c073242542fe30090be99e30c146784007862e001aa92c7652a49328e9858ca2a87701cca1d533180e24cc2a06c5c928194d460db93509d6719d475951ff8dfa47fa710c2f31c413e5e43a8f96aa0b233ca8254398c0650e2a81c8572a05435637c90d4a8f31694a3c527590e249d29d4c2f3275148f6183923ca4930aac92452a186ea4a82906c535241947563b491d49593182456451f18b3247c28a9c30322a5382e46a8e0aaa8f1da4aa3512d8dda44b2a38c51128e1407e438901ea61f0dbc98744c390f2130a930c30724c1476e04d91da89e3144427851498b9245226d5c8d51b553fe62f98ff89dd3117477440638556018aad2c2f30d1242ec788559d8b06397c39487310da60702aacc7ab173154b65f387a717c94fb699b8c58a7bb1b447d14837816a4f52066c0cd23be20da9aed05f17e94d5e3da8c46a24b1d944128785224a1e1a9a2c765104a52843c351bd8f3e2fd288bd57118d142be7a289dc9d5717dc8de85fc9c3b42449708c2116f24b348574e11a7ba2f224eace1118b520de06688d31c3a03344ea88371b7e22041bc903e93ab1a749f6889c906f03349a29379019a275443f8881113a228415585a50b3e3dcc41b8cf90a6614bc7558099097e0e0488b5345819a371470e80cd268a331470c82a505521a9c6b3838129de4d741284f13ab3a30ea70ec0cd23be387271bcb751c571e7c5b94e1d819a231443f8f13110222fc74f953f19aa4a5470e8e19070238dc21185570aba5464027863f1142136cad293571c5616943384fad8642537c4bb42759f5a300a066c2751b3209d4066837d070254b481fd5a12b0a044481f552d919a3c4c43f537b9daa2b5a789c8bb2a9e22fc73688571e253e96aac8c58819b09d477280cd2595033e3c28fa508d9033613a80cd11024dec6c68ee520b64e4c06780512b9e2f84a048c5518a62fdc73d8a631a961f0c6528b9327ca2f229bdc275019a36340678ee50b3e3b9ca9695891c664deaae7c275019a22040678ee500a2573ca6993e5841e4f942198258ab9f3b940288f9329a7534cab4c7b10f522e5aa69cbfb20d71eac5c34f93a26e083c680c25904aa0ba411d40cf84ea3b949658275019a363477280cf110a17fc2ea8f9301a630ec9fb8e2e81a7534c98f40cf84ea03344408d8d1dca01442cf87652a5a21dc68081e1019e55a418a842d04ae4c82067c59f01a6033c51d906aa9a71a24028905b209e4e4c99383bf05e629a45318e431c5225ec6a592b9202e039419285bd03e211bc09a88ab04aa1e241f782310ece534a7c9cf9304e957361358e6ea5c71ea45ea427584ea4b8cae5c8d71b15571e2948784a5c7033413a837d226e36349718c591886309463792d12b0622a453b8d6f00ce03f4ae58bd11a7a0c0cae38db8ab97304c2c18c430c02572675f8b7ca5c7033413a837d1b1a54349718c1d278a2f646108c272b1e2f0444285ff184e3074610884318322bd459c8aab0ee219247ad863f1dce130460f88070eb239ec5358a6314da28c46a58a110fba1f7c97784731a0a09ac71c90cd1dc1563e4218bd9194a29d46ce8e7b111e307c40187651b7a56c2971c0cd04ea4b8cac795ab86fa22142ff950d0b0636347ad8ee7272656b4ad58c3d17ba30ec3ac880706060df434192ef07de35e48bd820f28b156ae44285ff0b061a247498e5d14ee29d43a78e2912de36746b195aaab5b30fca1092cd2b5a2de2ac7d2e3019a09d4a86837d1b1a0d1a971c0cd04ea54341be8d8d17d64b8c180cc450d1231a49628b5d16322b3c62d85831eb62dfc773958f18c64c94abb886b05fe39ec7708a6914d6298c7148a311d461f743ef80e30a2211241318300aa1b0df46c6950d1829571e03595c5884e56de10793e4aa1b302c60788431806301c36888a914ea28b46ce8af1166a2a9c5eb950d15a63d6c7738c0d25be201c3ef826b0d063a1e2c78e86a26f082489b4fab93821a2430086d11232280c15e43478b0642441a38be117ba2f945dd8b670da2210c7d588a8868f42442c1834718762f2496793dd1a3e37fa1a3d0912b8a210cadb8a7714f628441a382f916ca2f14a2486d123810d1e53b8d6f1d9e160c4b7874f1cba2c6ca248b7107ea041c2f3879b068d57162c18c3f179a4b3458d82f921621d9462e550d97ae302c5538b35180e2efc607939f1bfe1b4417c8a7714ea3b3c6b78d9d2a1a2b4aae1c7ab171154365788aa721222dac81781071d7e12941a3858f2a194b8e066827506fa363462d8beb188a23ec60a92c518d22f4c17c958f0eca4b8c5bf555daae2316a971c2f916ba2c645678107247e26144f785e7094630041a48b9d044e552a91fc6891aaa36744ee8ea315a61d6c3ae80dd11b90d2610792090f12121492c4275819a1dc413a83771a7a233446b834917d231645658b151826310c6128bb725c631bc968958305e6160c85888a9140a3184837874f0ce6415491f887723060c34520434984ea34f44668377110a)) (q (ReplayFast.packedGroup 6 0x45a41bb8409069a08cc9914db5a5aa18f45f288431152221c53b8f4f12dd2a960c7847d0d8a0bcc552869d11a2227445093791ace14bc7c58ae915c6160c76f89ab139e50e48de4ae98c7a1d342178888954b0bcc0c7847d0dda1b1418b88d7135a2a946128c6f0b0626ac4ee89cf14ea50e45ff863d2b0622cc3bd9398954b0c5c37786eb0dda26b446b86c5154a0e0444485ff0e7618f40288ae924da0ba4220808d04ad2ba617985831e4a128c96392ef18012a961df82f3062e04d447d8db50e4d26b660188d71a7a56e223ec18f08fa2f8c4d68c1d18162f84ae08c58935b21ac3628751135a2f8c5528ae917b22a7c5eb8bdd17d64fd483788a910862f92552c9ad0d8a2a946138c21184a210c78093d0954b21a44d687510eb2376480190010eba1d6c435874f0d8a0c5c0888381154a389c6228c43187a0d1c82a94eb10ee0c3438b85071471389e18b8aa52122389c5658b1518de319cac18b7d1e4622a453b906f1c5235bc34393b3141211fc08090749c4f424418b959b0d1256fca0e884316f137663628c03180e30546078843115229d46ce8e4e9abf3b1c7794aa5989e424cadf8b72940b1c4c3fd49ad8eb21c0438188cd140a2a944d68be3a6f2477c7a24aa597c6278c8f24a05983e278c93649ad919a26b43ac8a05081e22f442b8c611d3a56fc5bb4a058032007400d8b5f28e656fc50949ada5be278c49e45e39c5235bc5a385e088fb063c362847d160a30ec6058abb183a2f84300858305e6178c62d906312de26ac5068a7514d2357c99889ad277e051462c49ada3be314c7668c548bc7302c2f18be088fb063c362831708fa26b46138c21108622a453a8d9d2a5230949bc8e26935b11f436289ad140a2f945f58b671e422f742c193f5154928164d6847d20021b1476182f30b06424450288d313ba27bc83980fd1bb234f42104ec3935a11f480086c5036e06d46ecc2f30b06424450291df11a627744f78dd91c3a55dc8568dca9bb30ddc8a7809e940b160c5028dd9187e4bbc6224a05ab0628124d6c47d0d8a2f5c6078c07182a210c4548a751b3a26b4727cec31c9e1c424d6c9ad181d3b0e7c58c13077e46849a488030eca01b2727cc150d8a303c42188a914ea36740db81b5135a301c5eb831718264d9c1df95b9112646841bc9349069e19cc4018197251111f6381870108fa3b0c5ec8be51c9e4792790d37923d1393e466840f117a215c18b8b671c9e086610c8e1b0395393e5f18be927ea201c7278da29d871c0438185e308f9278e2078d088bc7233438187010d8a0c5c2f191df1c36408c10c8a9310ba22f42068f2124d9086670c91df26f2233420788bd0592110421f83811ace0f9403182190a52407c33789e31d853c86509899521a5178e84882f3119a3c8460c8c25278a49b45b683bf081e0394788892b117a29a40dd82c912f6178c2204f2185e623342c18f212a3a2df445e8b5313ba39e44f78bd120e60ddc7be4f218b060bcc1df89dd10de27bc47b907301fa37645b88a931d7e017c5e28b2b171d11f64668bd7181e24f420788bd107a215c23e89ada6f23e2223ecc0d05e62bc45538c071806303c4668c13077e23e440387a9269209ac5348a6b12de28c4743900b135a11f46d38d8d1a7a3c82552c6011cbe42ac4f08bbb1a9634ec4b68377025a41cc1778aa49bb3160cad24dcb96fe3afc5e9493d8032007449e4ccba6ea2fba50bc019003a006c50b499596163764855493d8036291a2b4c83f18190a36297857c834716342528f24831f033462b8569031e31945f386490ea231343ac8e0b18d6317c6118c110b062d5456381a318da4edc5e7831725d60dd45f38c2316f653acadf95330ce6460c9f1866b011e2cac42f894b213e053c81241a398ca2f9ca9b8bcf077e0bcc6118c110b062d545638b7b26ca03944d395bf020e0d6c5858ccb12ee1a44349897d07e234ec40d81a2831f15a4066893d189a203c066893d189a15a45f382f3184630442c18c5718d60efc4b6886f12de298c4bb8999051a1d944ca8c6d1122200c0c7499597ce0bcc2c1896d12ee0efca9b8dca851b0c5c97b418f94ee2f9c1df82f316222d5456383170c9222449be812115822654348906d1c720fe4149828d048e063a153c2a70f19372e5e789a716f524f6066877118f91536518896a8a7f153429f88668ad303346088be718ae308c18b864918e653bc3a787510eb2313462f81a111164d8c4128ce11b9604443c2848f041a331496d41a198ca1d6462f8751189a1d743ad8c4116222d545638c6b077e1a2444981a114d229b48128e291422058c77f90ff11ba250c4d6959d0a2a15c423f41a18d120efc3ae875b0ea20bcc2c188932b7e29a45318a6d1c5235bc6988a111dfe4cc487f846f11ba238c46f878d128626b449e81f12b3a14545a3847f0bce06842b480bb254e24eaa77c0cd262b304498a8be6a663039c34585b6a62b3104611858318ae56946358c65262a4cb69b18c7ca62b31b496092ef908642b2892c0e70b6d372e6359125189924162c28dca8343180c0d0484d909a2412341c8070d054b9e45292e6a5934cb4964511b9382446a96ec8a525dd493634e92dc99970bc46654f5b8b3e3d6a924c6ff2629226e44d8fb8a3af0c2499851538b0a4932865c063249138f618791d687af0f5c8a9480f91aa) (ReplayFast.packedGroup 6 0x240423f4f3f8d0e41fa790c703083622fa76fd0192aa648ba761c68b1d4f06fc3954e4f86163a9a5c8c7ab1721389e6df862916be37ae20d8e0a8c5337ac189815d0c51382e0ad941f012e1c0ca8a8e038a0e517a6f5c85704fa540c3b58dd98a0e20026dfc701006a141442a8cff26164c34338907d2afa0ea43fe4d419a0a402a684d07d2af91e4e45688a907de20f47e344538da2160c300879308a532d63b5918c97bf2eec4fd8b66911318f444241a1831e06846088c2318ae2ed46208c730b06222463692c117be1d3c3a88759189a317c9a28c6b0d122f8c72e89ef295a22a25efc1a1111231b46118c110b062f9c639818f176a4b046208c7d17be0f8c9a2942914ee35bc50480fd196a0c0c1b7832d226e083c0354cb5979e3afc5bd4bdf9822160c62b8c6b123e1a245e7836f0bc629d488f88a8923f0be48464889834231cc0c78bb51846247c3a78889179e0dbc7ad8f2c91132f9c63e936318ae247c3ac8c5f18ca1d3c6358c11188222243628bdf2ab12f8e3448d551b3a380c77f4bdf86f62bfc8aa488990d62c445aa8ac716f6160c4444b1b917e552445d4aff841e1e2489b9209090a501248fcc11188231f49b18c6b0d12160c48f8bcf081a0c0c02c836f069a03f42f189ef0bca1b14a91913705a616c248fcc1118822f9c63e936318d61a242c182f912da565c531846f18ca39ec8a28c5f068f200c79f4301998a19aa0d0c18f019a1b140d0874f10d221ac5f1891f06fa0c0461d8c0b183a4efc62c86011b1a316c1a38d551b3a1dcc77f8ec1196a311a1a3c9ef14ea28249da919111590c060c7891f06fa06845f188690e9e033436287510eb226b41808c251826310c6378c4f18c21804ac188a914ee44dc6b78b3300ce1c4407e81b71b7257245e84301831e068448f89ad0ea20d1c1808bd917d6389c5ef4347935a03348018be320021d643a786c51a120d1c6138c21278a307c4218f0310061fec3898786868f543457f834718892bfe06686c515fe2c6c6ec4affa00640041be91371636318c1a48aff166638ec388924b036e06ac21c4d098ea2333cab78c1b18121804ad74aa5a8b230fa48fc1a117c621a43a780cd175e2e9c5d28bab21522edc3ac86010d122ec472e82191772447474942198e021c0c4668deb1a1200420d0c0cd0d8a086461d8c0b183a2f845d785831b8a31640d08c5b123e389caca491f97c22f2448f93b4834330743808703119a02a40d0840f1792315445e82f910ae45144038c52843308646e289ad154a2f645eb8be917d6559c7138346954b37144d680cd0d8a2a941808c4318de319cac188a914ee35bc03380fd1b721e7c62787ab1b7e57145cd4301860603348018dc520020df43628e0b0602309c60c8c21278a539c4218c1b115229d46ce8ec1112639ec40183b9183e0cb43b28a048603382c1be8d410602389e6e295aa9a83382c6e28ccf0c0255bc18180cd200640041be8f5b2b5e1e7c5618b512b5a11ec9c992dd1a823ff41f788771b721dac0da86512782023c8bd855b26be19bc38985350ff9382ea868f8a954b37144d680cd0d8a2a946128c13188631bcac18bd10b06345e30088a914ee35bcae44aa5935a37145528c2718424f145e094e72b1e306a552c9ad019a1b1468b8aa52a1937669648c68954b0d1c5524d6385f22f12552c583258a2a9268bcccf2ade3e3c7c58bc70b060be48458dfe954b42f45e949ad86fa36320d0c8cd06fa103451a81a12801086606686c517422e9c5d28bab0b062ecc10c8bb9108622a453b8a7514f6367450889ad26f2234c5d691ed13ba453c8b449ad9ade38a45d28601176e3eac34491c0843303345d38bb3174a2eac2c187010e0623346f58011117a2d4c42b8bb1135a08645d28bb712da1a245318e7a935b0bbc8da916891133afc91f89ee8e4f1eac5c045e39aaa36744ee8d6319d516c611b847d841e45ea0d0c2d31179063e3248317031e1b1423e8c1118462b1c5aa8c5717ce160c17981a10dde1bac376894b18da178c3a88759189a382c63583bf18ca210c9db813511522f3c1748b2b06ea29dc53a823301fa09444bd8d6f1b3a17940f8937d0b620c922f1cc230bc6315a301c80f18f9178e3768c6d0b061b149778c64834311f45f38c57184630440c7864918e6180c3a787510eb2313462f85e320020684412806d282a4dfca5345e3989a31042c18be7158e1b1418b936318d61a249be8b070bc629a2301d31508fb063c362847d0dda2a94435860317b22f845eb8beb11ae2f9442188a914ee3b3c6b7943917aa18f444389ad11122eec5c28b6706ae4ac2301c74f0dda1bac37786c517c61c9c6058c1d0152316c62c83bf1bb22fdc3018c55026a389c4488fcb1006205462994151a2e311a713ca6914c635bc6a59073276a03f45954dd99bb2316a393c72711ae369c09a4dd991ae18f46dac135135b0e044444727862e2f8c4d687590ea2235c4358c2718de49e46288c63077e3e74600943913de0cfc6da902503922dfc3938b0b25422f4a6dac8d71f3a1d3c68b93bc95d3347ca1c4aa588fa2a9446b8db518b21a749bc8e1929d2311c62a8d670f6a14bc5748bf69b6b235c6058c1d0b062f84179896d12ee0efc5ba80e514fe0c82552c18f08fa1bb437586ef0d8a2a945f58bd723ca2f6418b8db517aa128c301925705de)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3db4910477398a2560474944538432371423b8cae843311dc43c81a10432114c4668407117e53fc45e870116a63cfc3218f7b199e4bcc4668407117e1b147a2893d175e31643b98bc8927b3634a1a838117211dce17891448c87101c46683d316461a9c23dd2511135114e23b821908a64bcc51c8ccf1ef62a94344888f14c6352c68b956e88a711dc43c81a111a638641e98b231c36331415284531e260e04a328443080a072a229c4771ef621e40d088d31646386466282a5253e086423b93530c02160c4698b230ce61b4423d838111360fbc8c6845314ee35bc708445387021b44300918d08a629dc6b7899727b2387223dc60111a62c8c33983d30876110c1f781bb08a71b4478c918c843311dc43c81a123be114c4668407117e36fc3148e271e421b1410c8a93127a190c3a0445388ee477c6678f7b154a21e40d089a126a61a242c1860108a62ebc6238c5517920bc440a87731d8227bc5068a7514d238a459b4453a75632c46258bb316a22b0c23d84531d2532c6368868910861e7c7498ab716022eb4178906e9343333c1c2833708020c2c1bb88e5299603f428693530d1218043688a0913de35bc6aa8d9d141e29dc7b68dc11d82224c9e3872b1d2604b49108017057e2682552ccfb08ef11dc1be8d8d08ee21e40d08f99223e4de443c81a108ee3e647f8820904220df418283cd065e32c467780d914722a9430086891d4627847148d4b14d2223c9928d178da250a2677ccef18b132c606c83cd060a1e649d0807510b20fbc2028403212206243938b5f24f22a4c49e86890da222b44c08ea28e4f1414985866e8c87284c34490aa88ef190c4668da7223e21e40d0864308ee2334a7f8407117a22fc3808b531e7e1b149bc872718762ebca048cb117911c9e32188cd1b4e2a949bc84770c86233443c81a1080e22fc36288bd1a2e1a24a7f870116a63cfc6d38e7d1f8250d43ac8807228a0bc43934fc1ab0e2f3279fc3771d0139f65d88d3d16ee42ac5e54d179b4e33be9a18c668c8711dc9bc8879034228e43218cee947330ec62a8c5b18a63164a048fc11d99190e9bc847710f2068468b8bab15662bf45a08c3f188a30f46218643178a0c2c51c4643900e1d642c182f1270e42c44b7913b07fa0fec3718a690d221a4c3214a39a6f230f443c81a1080242441bb88e5069a03f473e86c5296a518c66385a5147208c4a2c4e7d9cfa3e8a68bcd17177231bc99286892b32223a68bc6010b061dc49c986d1115229dc53a8e291ade36746e08e25141247cc2f084a51a2e1a249a4936d1d460c6c8374d178c02370436885830ee22edc63090b105ea3cfc5be4477a6f221e40d091bd08ee233420386291e4200d445f80111c1624f45af801d21a6006454986c528e642e223bc879034211dc6058cef8f22423223bc87903424de48de847718762ebc62d8bc928124b3c658d0ab16e911de43c81a10f3248c43b287711a2e11dc9d08fa110ea0bbc1898cb1177231145678b19258a31a450d8689088a141c8e08803204a451444781550eba29a453686711c5228443628eff21fe4374394851520fd32c643c81a10f3248c423b93a1062621d47d0925688ef47a468b858310f206848de83ef080a100c23b8bb9188a2b3c58c8b5d258a31a45e98b9d24f21a241788359044e14e41a08cef130a29a46aa89dd111e048439190ff0eb61d74658447790f20684201840507de47a42c191bd08ee4b745d58ab315fa2d045e28b8f152629dc17883590a7233ba3ccd23f211511de68b876510f2068495783ef08ee52dc8f6941e88ef1d9468b92af07de47a443c81a1211648c49d082ef062611dc40191c1048a02540498a5f22f911de36886890c02451423b87991e054abe34486010b06397496e51e99a2e160c43c81a1237a1d941c091e910ea0c4418988850bfe4abc6228a1b17c6141c8e089ef204a055433886c51b954abe43c81a123d20c4c188887524af345c8de876526f2495c9578a390d8a141c8e0867123db055481251e99a2e21e40d091bd26f2473c84592312742101420192b1177231145e991e924f21b148f652b190f206848e78d17237a1d949bc92572561473e3b291cea5634de443c81a1255e1b148459231274210142018a9323db141498591eca1171d9441384ff21164c2ca0a52af987e210c43c81a1237a2f142c188a914ee35bc4fd8b70a4af160c30086890da239747498843286948fe41394c0a39f09fc102947f1a36409491891cea3db19a433881550d8547a634490ab16fd345e2c1937910f206848de8c4318de4b44ac18d1717a1470628388ef20061fe28dec76508020c2c1bb8cb520aa23941a680431f6652dc1e89024a36b2b348da8b4b9696311a8dacb91159b312c5668c5497231e7c5c88c46a323023c1db518d8da24e4c4584cd78b06335a705c62900364bd470551558b4a141c7759481277a4dfc723511fa11a302a85ecaa51875427e038806f107107be3b28305041207ba849c5e314e94236ae18c0ea1171d9441384ff277a5054775937f09ea19c40ae9416a0eb0dfc9045063904e4aba6fac765104a37d43c3501f8c5200d4705926ca03319941d94fab8f522fba7c7c629006a382c0544f8b85ea41fa3a0c08b003a19448698eef0e813e266ac82829efb132c3944f4f86160d3279fcda3162e040479f4901809a) (ReplayFast.packedGroup 6 0xba47fe8ccf0d8a32d487094470d120c54449888f0772200c197832d01da082c8118075087213fc16a91e28913095c8ef8ccf01f6011406686c51c4e40746678f7b288e1a2418a8dbf1e22559a18aca6314da352c50893f10e525294634425780da011406686c523be03ec2cf876510ee095c18a83091ffa0df437d88850bde393c049850714ce5054244878324960cd48a493a2862b4c749b3932f2b0a04449fc93f10d1237b45ea4257a3be0bbc3b28045019a1b14036838100a236bc18a82e904ae096410d82cb05a607c43fd88030f32268465e83bf174a2eac5dc911d286d32f65f08beb17ca4fd44218f02934322445348a6312f6352c9f88c1516fe2ee407283248f3331646378bb717a22df4ac1939906b611da18ac6ff0df61084a26801b00320c5207dd1df00da011406686ff0df60ddc07d90d70812216c4fb90e1196a1dac3b7c50722aa3424797842d80e201bc41d40fb81f601b42cf876510ee0c3482a8ee706ee0114066888521b217c499e8e4f08120d4c16582d3100103ee036859f0eca21dc186905506ee011406688850be22cac727404580da1e6437f86fb085a18d407d80450b3e26843b790d7080621fc44284311d2a0c4475d4abfa846223a4d0c6350b3e3b947908e9510fe0c4c0ae801908623c623ccc06d085a18d407d804513411c6e55f8b09169a32f2321cab716022d1465e44998a6a20e2230c047008617f207dc06d08c203ec32184990dfe18d4022859f143a3a52321c6350b3e17d42fb84b5096628742cf9455278252e4201881e89331bfc37d94b90806006207dc46101f601b42cf8f7b09321b1437d86ff143a3aaa24cc0fb08c201b42cf8a1d1c3103ee230804500da167c5438f210f320c4c24c80fb0806393a07dc06d008a11842cf8f210f322a1c189849901f61bec2cf8a87060a0c4c3b28f2121b2393c99e827d282a190c7ab9024893301b42cf871b2b11118607d804500da167c8ef937911361dbc2028403085a18d474a9373093110b671180fb80da0e0407d8f991dca3b2207dc06d08c20e04022859f1dca10b437d86ff1cfa3b244428f210be217bc0288d01041a407c78f831302ba006478c80d707a203ea80ccbb717a20bc480c501fa89a100c2cf944d019e0ba42448257246201d41658155076540665db8bd116fa3d3e1ad8edc9cfb01b437f86fb0d8a0e0477284610f22167c50e8e7d1d57333c86b840304fa52e4870876b0a0e32cc4008803107a511c3448f03260139f6036859f143a0e047728045150e0c4c3cc805124623404106807502aa393c201827d0765393e37f86fb289a391e50b8aa5a1d202a2216c06d07023b940228aa51d9201b41c08ee52b1211842cf8da71e4201447238403085a08ec12b4e4780da167c790907d296a391c08c8eab0bfa19c402381551cfa116c36185350f09391e04c809702b60244a2f82830a4e5142552c06d08c201141c08ee52b1241f42cf8a1d154a01447274e1980da167c72380452b12342470c90e1297205742028403147651b270cce7d29052a96036859f143a11841c08045150e3b9418995890f321c6e36181550ce23aac283804288c30e044698e1907a62c8c662946505d61c6a022c401154a0c2c1bb806d009e3d3c42d88e50b3e331ca3181e9008a119c764863508c1226e469889b16452a96036837711ca045c200885b1e9e167c5528a49230a022c9f48501096e19c43348155249a1b0c29685310aca299c35e4fc1996217c44424f9f890a4362790c76923353c66a7083b49cfb11ac2338e7c9e2755546054eebaaca30ea76bc1170ca13a567d381191f3d39f62cf933f0ce128761888a1c9c9f085c6804aa586f22924540837914922a92657c7a316e502b605685bc9343167c2fa85f7134212d46574e279c362fb430c8b689c3718543118b6a9b8b137c26e852b0af936fe91d8c589b5f0dfc7c94cb19a2202346dc4caf8d822cde33891590cd52a9637d86ff0be2022c72744998b3e17dc4d086c1023219c4335809922b1118626e846109312a0637d86ff00364922524c30b08263a5251ccbc7179a1ed45de4a1f81ca24ba4dcc6a9198a36c44d2c20d0f0d26862cf85f50bee118c49ec6c10ce10116021804506a1190e3b28eeb23da19ba10cd019271901b643c81a10432307403688cd080e22fc3218f21117a3084380901f10ba0b243d58b8b0702110421d881d8306072a036c21900da2b8a38dc443080a3ada036c21910f206840368f992b6901b610c937918064f1443c81a100da2e9a23bced71155114e38d889287ff287c72f406d9832309c9bc8c25183a2bd459c8aab070a30840368c1f0eb2201c3d48e7b14d229ac5318a231462352c8198ead25ba0adc36b86d5122602244dc89a507fe0bc44b6921f0bb6379a036d379184a114c03695b488a71d946138c1d1842210c43a83110626292428391c1100640947818155272101b63cc87651832309ca6591cf07de101420192dd24da29d4282930b1b3a3b04401806d2705086610c837d1b1a08641be887903420c141e6832f01b211dc6e284531ef6333c3008c4718aa3164a0488151d462a04760445388ee08647bd8ccf0c020df443c81a1060a0f3419780d9062e0e1422986891d4627846aa8e291a9634ec5068a690ee61e7c447881d259a29a43448893111e180483993c71b5e)) (q (ReplayFast.packedGroup 6 0x84412b934b242928669648491156242342cc828b29464e8c90a876e85834234153846b17ce3d1c1578c4118ca2c44563923f0dfa1b145da82c10ce64874351828718d62b9c5bd8b0726f224aa160d08d18be319496484910b320a2c9d184e3058231ac97b8c570a17201c5358a31201511ae84682a71e8e4b2491f84910b3211ac50c83052946142a235d08d054e3d1c20c923f08d651ac1898c8088d742341538f470832319462f92c9247e1244145908f206e096c23583131e32315c1dc8759107e4d8c47c8c6a88d716649648491051640dc337908d1e8e10648478279144e118c9b1935c854f4b2491f84910e061c04235921d054e084412b8dc91dea018c3c64dc98ece1da46ee8b2b824e02a250cc6610d4248749648305239e47b41ea8f190b8a4592153c46b243a0a1c3518673259248fc24887030e021bf4362908d1b922b9c75b8a1900320abc20782e7165621ec1ab843900c60a9a595ca5314b63674508932718ce2b2c58a8c4326fe2df250cc7030e024b24595918d00362d7c0088a13004a2864a87880706d229928b2c7030e02463400d92389b9311ac33086a1243a4b2491f8491080e5144a35829b053e21cc3c54c81a43a4b24595c4911bba095a235d2c9247e124438187010dfa1664145846b1562528c59593a30aa24dcc26d876f0ed237748be4b2ba47e1664235870325921244a518701060a3e6428580a90f5e4592285cddd10ed11ae91f92c909220a2c06c85990dfa320438090370cde15449c193730a16372423580c5165539561b4929a96573954595935e9cab395484f87a724cb319c5d983bf17c9427e9328be088d7124407a846b213e0cf26e4d23f0b324b24248828b206e19bc28586fd27064dcc06c8c810e061c0420c935d0626031478c83b91b92395672a8bb1268a2f2a6e4cdc9241d395672a8bb3179a4d169dd95089cab395452987a710f632241ae8bc89cab367419f93451f964eec72a8bd0a6bb1244847827904de166406780928a171c0c38092c9231a00649ae850aa7074d8c91f508f997a423a9bfc7290e564de60df9375837a40d2847c28b206e423a9b9c4632021145628d85150e514d7e02784daa6bb01c424680f4a68b2ec45d98fcb176d03d607a828aa687103c42b88c0a67f37ac4a553258f4e3162991c21118e14c863b28256a62b223c62c41a38eb6068a977d3df073149363d3924ca5bf314c96ac7a718b94b2684692b525f924461758910a58b3bd40af52b98b3219ac81b828aa56b492492852b186163d7c58f52af8622006c13c92f5075d4a7e6298baf18b20d749e65265975e0efc62c52578f4e314a928cc55249b1eb45fd52498f4e1efc5fb523fa11a31f2160c8c9058105660ac8b36a4771efc5fa51f38f6a31328f6c0f1239d47a691883aea3bf1efc5fc5071a3fa142c59b807120e1473e182935507aa0a6c1da51c18b320084189815d2a2a047c66f85c501ad46f620e88c284431664110519baada2212679c30d19e546363808703003939f60ae86710aa239f28bec019003a01028b7c76523b945b63b38256a2b316649d185cc8bbf29a46ce8d6f0bbe40ba8aad40b1875452631d8d52a1d302a400c801d142e006c87447d18fb21ff43ec87d1100111ae2cc85d1274603d42359542a1c34874145508fa11e0eca001c5990d4653f44508003211e1742846c8cd1b1a21fc1c0908ca1af348471150b98c763712846c63b1c45422e1c08d8c813f10341bb809ea07f49945394bdf97b22f5c96a8bdea067200c3c292f299f333e48b74f89812e0244189873c9e0b3c14454473d9f120eda39bc7370e7a21fa80fcc152abe309a63bc15d19be544c63b481f9e32207a766cbef17e62fec7668bf89f83397c5d34f1f91a62c8a230c01d003611820fcc1f9188933de66f8669269e011c020855109b50866353922f198a1aa46558277043120ae67b8875256a20ac27f88a3285e19b267bc877248a33dc41688a288d311a40aa8db10f0a228c247922e88d319b423485252b8d3aee2ae8f210ce2057468495389d572ffc3d18c589d2b0de45244e7d8ab2135a554c8d706fa2aa22f7c06d11ae3e742f74e199c322f32727cc5518ba38ae3ac87de9c33561c5e44e0389f614da6f6cf1922da0c440494ddd8ece1da40494dbf8b0627ea684c7670ed20252651cca3090a025265ec3131bb92bae4218476925f284c9368a17015200448699165020e181c072835b00920bc4113892e94cf22b4154cd8f1121085e1548216934f1d9492583df09fe209c8f549a18eca09dc81287fe8f33235c6d3476f84ae1e1429480748bdf01b446b8da71c45122617889a6862b2dd47158b7884af1e24154878484ab4eac5e4422f819a056ca5a941f0121033604b80991c0501b603680450dfa3cdc06641fd880e22fa07dcaeb2761034e9ae8bf6808b01b4069804503f9034e764804501f601b406686ff0df61b149bc905b04ae388c9f78381110a29dc2ff897b00a236bc7c880d303e209541178d0081a745a480c904f2572034c5ee8b71077e269a12bc06d008a033437f86fb06ee095c7e0932084af0ddc4428da70be201445959401011656f207dc06d008a03ec0fecee506fa0e0481f40fba3be095c07d806d008a033437f86fb0b3e3dec86b8ccf03fa12247fe8e270bde0c5471145ef90e60c243b790e0862b) (ReplayFast.packedGroup 6 0x2d5458885d518ca0fb48b89173100e1b3c3698a6b075a28c44e684f1201509ee08586fd006e042c996853d18fa17546398c850aea160c04b809b11d22d4c16493370f4e30fc5f28c5d04f61d6443d95a50f5e0d5c5d98d4f172d0e2e5168d9d0eb245cc4038a451f960e2c5ee45758baa15d437ec85711d115d662a8c73012e026c2538a691bc621ec3e08357172623a45a982c904a2083c5d7924f16e914f6638932d0c52175401b8c7318fa14f43d387af18ce501c62e8b9719ea3e645298bb310f60d741ab8a49179914f662a84a70f8229a45c98de310f60d5c7cc8baf06ba29245e444a79876315462c917318a511a6369914a8603232445f427b98ba31543ac8097013600dc5298a512a1611a4a984271812e026c42b8765104a38ec13d827124de4f3c984830088d346f420e830316a611a41aa85a71e7511a6181801285cf3774234924d0f4e1ebc1738b9688d331543df87c117ee2e4c173c9b908d10a3e2d28463212d042e01b85ef0e061c04085918d1e8e02a400d8019024d042e01b85ef0215048e01d8a708217048c31486fd006e068491981230216129c31486fd006e06842078c73055e1b142c18c95051e1a245af887b18fa0d5c3b889f726123b9c6448d051e2256945838a691c5235bc6e08b471b3d0a3e09180370dfa097431493ed0341042e09186290dfa00dc0d09233094e048c31486fd006e068412e840f18e6215c36285750b060abc9f6868916be21ec8fd8c7d06ae0d741b18765191244dc5f18e3b134e27bc5068d9f051e3894394872b021614f40dd84eb0872058c173807496bf1a242c18a5314a2296c6f18d551a7628447b68ea31b3e0a3c71287290e5614f45af4d0597ca28663d38be08aeb048c31486fd006e32540d044a7824618a437e8037190a0682091c0370bde1bf436280370c92048c62b81a114320fb662f8c6b1822308c6208c7318ca45c440391730f5229a45358d6f1462367c805879f094e3412091c6fd024648ca0c1c43b088248c492582ab03060fb2091c6fd006e31cc15786c5256a1304638932d02462d445868c3f18ba50846338c5518fa1ebc5cb8cf513de2834529828f1b3e1cac394807d094e064c09483ad09d6276c02e857499eb160c6aa8d9d148a3a8c44980d907720c6c9528c888247495c3d38c3b18b24efc8b98a6914da38a46b78a111d460a3c395812316e93206a858be49433232420783d314322282638c03719092d7e0c9812309d52cae61d87ad17e51ee65fd87b918952976a2d8c0e943333143308cf487ab0f543384235883a08d4186835482bf4f4ca424037a11a4b240af8036854f018c9084037806e0a9c90e9321247d25d604c8505212d23a620788c2854f0a9c01b8599230619a427f88e9294625d4a808ffd012125d601b8407296123a695c82a7806e0a9c474865f247e487435287652a4a40946388857221123a615380370b3223a4558828b274613fc03a9323247d23a615393830e061c04846859911d23d1c5af91e50022284ca8782f31ca923a601b82a70b320a2c9d18507247e1d9443b80c9012607843c4455998b22ebc8908be088ab4eec8e58b62854f4e0c3818701006e42343148e0b1e8e463400c8b2a81eb1e9c0544037a59200dc8468b0318f900de84692c902be00dc07a82a7247e2ac42cc870d08aa4874350821104ae1e343b38063258911562cc866b058254020afc49118f900de9648037092248fa01bc0f5054e4b248468599247e4ae433986a5243a1a84351828704ae1d3c3b4876702be02c401b8c57158e2c445aa8c5f18ca31045da8c6b17ce4bdc41f880705e60efc5348a6b14c629b447c8a23147e28c46988a1104d209ac3ee84e30ce204fc06393350b9e17fc3168c23225e44ec5a184550f3a23a43d5895907e208b201bc2a7247e4ae4350921d01ea095c3b485990ece21cc2ac95232a8a47f420683551eb200da2acc2a7259248fc95c86a1243a03d412b87690d4a16643b3815f10e61a8c2ac867107aa2cdc2a884d7013247342e295748ab3095c3b48673018e173c2ff8f790ab208343c6880300c60a944ba8a1906ae110c45b8438943321ec5298d9d264e4cdc98a49759176230c215840f047609422acd04510f6294c6ce932714b911ae106825087e32f9c5da8c6518be2d545888ac7266a4ea41f783f107e609ac46188e3107a25d448982e10ad6219a1eac55908c62cda160d295035e230a07ac2a701ea48fca338c8125921244182921d0d4208441ea82c108d628649aa92af003a171491c4c81854e48fc07a92c90922519c18285990cd219ac145815b190201cc1ea846b143250f2640c8590a52320467bc20921e53206a3b8cf688d71064a6d40f5854e4b248468599247e124407a8673243a1a8c640846b18be31946358c57100e39ec3ac883f14d628c43ee84e30ce2095c0ae921499034b2424885992a460c2c20b88771d762174a5a8ddc88d70a9c91f92c9092203d490e859908d6320473e8a18990316641538c7708d648fc964849101ea1a8490e8f2122da48e2235c2a7247e4b2424880f50d4648746408a1908d53206964862d003e470250cd2c90922342412b446ba5920a9c91f849101ea48742cc8c771e0e4a546e4825681eb16643358cdf02aa03d2160c41b02b63562153d2c9211a48fc24882a708d60b0450c921d0d42))) (q (q (ReplayFast.packedGroup 6 0x53c812878c808700dc24e810b00260334058859f024e08646f58c7d18e2081c08991ff12ae141c0d680430cd61c34339857514a6367423040ad96fa40645db81f101ca02b22f1c46f0b7911862308d04840f004c08580b10b3e049c06682191bd631f42088f950da631c43b284b3251e15d45298d9d1a0a081c339846188c21e9c253cc591e222eba103c4b30b3e43bc335812f008e06b40a784ff0fce17dc03a84d3040e1e3224ed4f316d6185c5b84461ab16319a10cc25d019b042c05880130b3e049c066859f036606bc1ea8d48824f006423040cd90ba3e52009c037019a068401b932d019a004c63e8127246631cc642849d266e325468282190d121e9c64495bf16f112763b28c3b18b250245f08c5517c6294c43d83570f822e4c2909593175d0866773836f1eb5049e919803718e6004c066932d18fa08646428127192a34148fd8765093a1e9c3d78c89249a2e5c6de820f06f640943c4913723ae121401243f19382527488d4219806e321499b81278eca30ec62c8be1179212745d78be314a621ec1ab83610a422e4a066c0130162042c01b8127010e4cfc42a850519fe4c2c986867120fa05540ae8075094e289a043c0871296033420d821907e1129e3b58cd0845f0cdc20b8035045e1d021f6c8551e0d049e20381268717334436141278716042ca5a8013045e02c47c78035003a006c093408790aa021c45d421982b6507c10c80910fe632f21c5c10b00260e2c63e8edf0eca22dc10cc21910550e2e085801318fa230c3b2882524061feca5e8fce810f141467f930b261a491444b82770ff9004e009932d006e192462b8c6b18be308c6088c4118ca45c41f69173010e29ac518828f8f3e1c0a009c037265a31cc058810b051e1034461885d0aba15842ab92330026129c63e838b10f61e9c1ab924d0f5e186c5cb834f230a51748fe438b806e042c6828c850b061034461883d14a629446aa8d9d266e0e2c61e8e9d26924c9c89883b906de0c0c8d4438b8eb20e2ca03953106de178a253d23318e632142c18c592836315423792490c82135a009c28f021610344619295265a52d400980b110ba31f468484a70f4e49343d78ca304622e5a253cd0918aa4924651823124d5004e185840d00250a3e91984a7265a00dc1474301a26e08ea147cc73190a34142c193ed134e31545e68c7d280e2d4461f8c5d161a2b0c3ac82f906020a3c89d959710061c04a4b49a7a7da323c92b8c7322e629a46f1887b0f4e47ec474c36316e9129e9198037021631cc99687b9080e52d405893ed094e30fc203803706020f341828ca7075e05544748c7c860331745e68bb306ba0c02253c03718e64cb408587b9080e52d40588c7d094e0f341828ca7075e0554474d4190412084414144a7894e15d643d857523f5129e5298d9d0f4e129a3dccc0b0f221ebc5c4428f85f221ec89f8a5314a21d7c3b08d9d195a34ec449888f140611a41e08811051d128640382f90b0621ec89f8a6514a629443af876107860f046ce8cad1a7639ec348828f07e61282180c6890b0621ec6b58a5314a2296c0158d9d1a7628448b9936d111e0c04a678bcd05e243f40738811102644fc483875f216d0a3e483890311c60a3c08482ba8f67052c1cc47038f52201c6a0470188de1bf6107878c8d9f23240fe462990ba497230dc873061a0c3c65144d590ee1354338453d85360a0a26ac15d1a110fc620d88c2860300fc01d8a9515e90a3e48788dd0212387a13dc7bf0f822e1a11ac2350f72319211ac6cf23e62ff2058c0370bde025c04d810b006e09ec11a8c41184630442cf830118d6103c45f88c318ca315c42b8b53059e317c97e9173100e29ac518900b09c602c49588e3d212d02c62cf8c65081e230c42b8c5f100e315c01b8c1122e629ac518900b09c619c409f883d1c56298c6988a3f14d20b2404d809716a62f3c3d58b99051e2f9c8ff909723fa0be413180b10bee42d426a83f11d1231f2147c0970b3e0a3c04d8c7701260c448ea8c7c8603042c207830085cf1e341079558851f008429e427197ae185c5ee423582161bf4085809b05ce09ec13892330b3e025c4748cd516a60b2430d8e3d212e3d0c11a828f18f908d604d9071046a024a147c59f006e3ac414785f50c8e136c027837508d6033a30dc03705ce09c40858d0511d20b2404d809716a6186c6078c3f18ce31545e68c7d093a2ecc6a887af172d186e01b82e704e2042c682827b246623a4164809b012e2d4c30d8c850f4e129c5e4929f0f6629a46238de31aa221ec1b08b9284e30b9c085862904e231f2369c0370c8e5582314c10b05ce18a4464954e8c37167c01b85ff0c364e142fb84b320e11b3e3d9923a8c5309ec91942e78c52106413d80970136042c91b8f95117e2d4c16792b1083200dc13d82e70c5248dc2cf810b296a025c04d8c950d9e303c6339407179a31f46ee944b17660d748418a531b3a224c1dc92af012614f492646cf8f4e18a620c810b05ce52d401b862904f6025c04d8c0b183a30ec2cf8f950c2e22fc5a982cf18aa129c95887b30f7e29a45e48c4717ee378c6e480690a7a21ec947857586ba3222173c10b0c52026c173827b246e042c314827b183a026c173c59f18ee0b9c63e453d896601a213dc2af006e19242ea932d04f6315c0d0862907db31ac62f8c111882) (ReplayFast.packedGroup 6 0xa540b8851d120623ac0308923136628dc23880b701d20c6c3a0875513b902de00680b7232511c66aa85850b6a14744e9847908e220843a080e9016e02d44ee87d322a51d066aa85b50a3a43fc3a088dc8a8b003405a915303b215142794d098da21b1c5e98013178533f62cb8f4d0b9e124c35f4b378c5e167c87685cd0b5a2cdc8fb86ff1cad33d65e48bd310861b2c4544cd18c721ef265ec06f0d7d32a64fb8b72994731bc3658c34990f4fcc9748db89907409c6374a739832309433c8c16818b29cc062903e990351245e84c718da204b468f8d9e91f723ec00986b198e21ac46014c778cfe51f2638c6b11f051d0e3798742966f16b46fb809923ed2c6e637958311512a564698ee2944f289c8fb4a71a75a01d2537cbdd17aa440c5f245ad8c5e165c2d68d06944f02640da8df72485286e2cb85cf24fe03140108d0727fe17e24fbc1070c1a2a724dcc5ef186d269e31c90b292eb084403a495783e20c9a49ec67b1d4d22de61f8c3b1df6311245ac777186a310c33a8c12911b389c5f9861d16e120ae378925e87b7227c44e83db1ec51d563aa875f10411d0653782f510421d844ee470b836a1b3a381c3ad1376160c83985e114e20034255470180ea36c47bf46ed90e621d423646d39826309461a86751c011b3e38580130e211b0e29a86ba8c531ac431485b68d6316142c18c168d3b546c03a4641986230fc54e8c208c531ddc33a8c348c3703cc30d863b0922223458982090b36167450d461b96fe3004079806f0b560df48188c6910ea0c0c92c8bd309162ac42e88b13186e19cc8fa85ff0c5e38542c58c452082041c76c8f0b0bc915d61be90308a17161461b44d587c6234c44f44a191a2227c44e86b120710d261bf834888c31e9c63643ed8b5617ba180cbe71c422ed2147c8b5116e06e20cac013100207ac38b91e10136025c91a40f5aa5649ba034c36316f1010eabb8c5a806f06540c98342802700dc2f780f500d2004c3768b1b008503d602180130dda01a4693804300d203d400986ed2686435408540f5808601a407a412784221e1a07ac01313c6435407a410b803a4c42066c8572379010e0218c65019a01a400986ed0216167c45d954f0aba158412e83ec8217004c376953700862f3c01b80431822308c2c180cd00d2317c0858c6b100e315c3ac80130dda0a3c5f382f9227619cc180411399fa38aa085c0130dda049ca9f40cd8086042c4a5806929fd010e00986ed00d20a3c2308043240222ea021d2df2466004c376953700860a3c25091f90216010c034828f08c2128428585830eb2004c3769537019a0d5c1ae8c8709aa19cc0899491292e46c226ac0130dda0c0626a88ba82274ddc63e82eb060211aa066c75900261bb4a9b955b006e01f489f8a5302260bbc8b482f9190203342bb924b0f5e169c9859505170a080c8c3450b806e320a250c0130dda54dc01b8abb1692302c5828be11792315430288e9094113562ab855d0132004c37692d32a421d22230c10b00d21182269cb6709122e82230c0130dda217445d43ed927a3522147c069051d0e2e4088813120d0a3e00986ed03f9097620b88be848701f4810422f8f4e2dd2103c8190485010e02193ed0216004c376953f002644b442e812780261bb445f869d225a1574969839d1d41044e2c18a53148a0be4a9a410b80d2004c376840f117d033640380130dda36745168e7b28ea402a058c44d16f1021e2268b7480d3233c00940438026231c9f64013806e17bc0094035a6d6461a009c0b1021600dc009859f00863104608806917ce021c6358689019a00d44a582071a9247fc08981170a0e289c5e78b7b05f231f4386812684330d6c22940358b3e00dc04c803510aa141451d8ca912ea054c83e86c32a32478a103c043188200dc608808718d61a240348be7002602c4085894b040e045c20f8059176a0efc1798b7b0da60394259845325120d5c1a7420780862f3c63e804300d22f9c17c80cd188200dc608808718d61a24009859f02161d945bd86d309664a3c093cbb5077e0d6c0728452819b010c62080371822021c63580690026317c06691ff09c6315c632850b22e50336009810b00d20864066408784ba01a4009810b019a480446488ba80d300dc0218c111882004c058810b0c9201a492e913d107a021c635822f0d12317c093853918ca315c8b988070eb229a45358b7b1c5228c43ef825b163e0f345da80e5051e16f2093c10b016201a40098043010e08bc1c54087810e049c3144069808602c4085820700d20fb499f40698026167c0858f07071602642ae856100d10e2e0858f0701622172103c10b0d9d01a6338815d00d102b60ad8b368087004c0858043040e4804a91810b0086004c1039201265a167c01b8c7d015a28ec654876512ea054c1c540ad98fa042c0098043040e480445d8f95084e10ac01b932d0132167c2308d490bea17fc36091f71c8219ac339907d09323214197857514a635546ce833f264e02b2230c2070216004c0218219896a1b4a103c0430026042c1038127824e31f2103c2190026167c021809902164cb410342198086042c2b08f06840f101ca5a8068824f167c92e830b0aba1352021c0130b3e02c40858127019a08646f58043083e045c45f8d490bee31f436984b309a64a241a7835506ea10dc11b81b903ba)) (q (ReplayFast.packedGroup 6 0x2e9c82b86d100262ee2527d1110cad128646884a1149e0fac6d84f638ed2084a72cc30706120242463c8c707d20fac6d88e58918f231c5274e599ec639628b8c0ed012145be41881268df31bdc37c516d8b523c828b2c0f7065d454e462914d917e22f494a914b8ac61b3a89fd0ef289544f676389f69f6b0c1418491eb08ba02426f6c43d08860b1c17647e783120df47528fb48df31be400c41eb9bda3c640f58313862602420afcbeb204a209c41483170b32200c33591830cd2057c09f81530fce1fbc28280190bba02441f7942d263944be31d916ea25b1d9450e8a8722434364189848b0121446e8ec812e9c6b38d462d4e159c2a2ee259fcb3f111d44265bc8bcd1842041c3038ab4a1fb0c141da46b98d72063287ac87121e71fec2ae87fea1df168c2d08090a1d30dd4472498b8826262a869c5ef208143161c08ee4a173312c4928bf49c8f391c60349ff9cfa27fc61850b78f6a30aa859cee500a1425e3d48c3a8e6f31545fb8737188d423e5fd8f53189542364218f1ca0fb2fc461687a91861334e7b9889e93f72eac60c8b711b46334c4fd50738e0e006204ecb6516ea02745bb5071979a315462e809d85e20272830c5ef0d7240fe4698da6a04f2844881447ba462234c23d501b8d963c0a7f9c3b1291205fc03a4fa78c723b7c2e6914d1f2b03bc0484f8fa4620ec27c1c5ef181630b401986731e3e4aa27bfc3d3075d3d3e1788f4e99bf460c66f809096372c6c62c4a5d982a301c6028a5d1e4d3d261b99137041e3d1c181806b1b26046c2f68f2c95ab2b547454f4786060dcc0358097036608dc51a4a8da4aa11020e5d371039502ae2c2861d13ce16d405580e301ba2a326bec5a51af93d0e13f94e29e7721441fb88aa9e0f1d6c87a4ef58822103c00c4eef8b3a166c048887124453b9e5bc86131841130e2618c2316f618445fe4edfa3ea499a75dc7870f0a084424980749d6303cc35785cc9d5f2dfc4208b769d4f2de430f8c0e893b12749cd4ea196fe2dbc0238b6c9d3b21d480d4e91911e31ba744c6cb180d3a165f986cb180139f66288c390d9630aa72ac9e70cfe3a42723ca5d0e510b368f082cd1c7b101400c4e3b96fe0d8c5e94e258b4e1694048406980d22f32538c8d31b15024e078859d0ba102460488092812b0dec818924b14e1024e04a80930031148e29187f8829f053c3374e1fa462101421f4e1591f6309c80f8cd31b95382e608867f186538063a88b749bef31ac7828c6c854710f42208fd70545375e4668d3c9b930a6417648b98c2622e26add3a31ab619ba6e2c63722ad365e3658fd318eb0afc63a46d98db24a9a68fc58522752ad65508d1f1569361e90e94fa9a4f00ec01e8f2915c90afe45482bf11593446305872a92bf257c46f814727a933c686a88cb13c62a9600c86f71a4d1ace95b8bbc87bb101c44d43db87b636c435983dd11412a4e309887a948f1d94412889d0f0a290e2988dd694831e7c6164a17883e00622b4c569181d284e1be8d5c8a6714cc2e549ff8f6a2fc24fcc47916d125fe1b9832e925f30146078bbf04ea210c02343d98b9617342998858806b234c1ec88a1125e00d44a5c6a30bdd24be1ec889f114214d43878305003e24bc1c9807519e2031c909492f80de0624742403587b2227c45085350e1e0c14757829f1eca01d401a818903be3a1239bc7371db508fe6a589a9047d23ce33a91030e6f23cc7a9470f860a0f6444f88a11a4a36c4418817f26d60824a124651919a278c736801108223d222fdc8151f5d0d8640983c51121042e408888e820314542da40db86c2089c8d640a988023bbc1aa409f9956228a045c473003b13ac395401b8cea161475c4019803a006c00c80250022372200ac2f30b16051c08080db0ec6030c4bf401180222a4c00a8d96808f2ad436d90c48083162c02340158036007400c8011152618e4523863d11ae1944045801506a6010200ad279002a49b400d801d003200445498639148e160c31e8a17004a042c05485ef20c2011e36d8f22808300546c58da7125d004600a926d0e1e004c83086c70bf6285c38a801b003a006402380410ca2022c6e2863b1426291c33a88cd1b1600448558a431b0e027a387c01b0032007401292790152210c00a871524f217ec50b926d0da2042c4548a771c5235bc387873714263afc8694737802a49b400d801d0032011c02085832172291a387c6510116344400887150036007400c804700823714509863b148e17bc7db9060802b005431a90e88bf7006c00e801915490d4e1bb840d06a5005600d801d0032011c32885fb002a1bcc0208dc51c8d005600e801900363e9c2cf9061008e19442fd86c50b021cdc5238025021649e4387801511ae43e44418a1300220e040728135115227e453b8e2913ce16dc520867316451cde31785971f4d137e2bc8ff2821702a426f810b1295137e05485ff0036007400c8047008200943cf87a913fe285c6e284dd09be12445238a130c0e49b439b945482171e9c0854deb8c6e1ab48ab4ddd8b1a1d7c4ee4dc981521e9c4a54d518b9e14c47a64d4f982a1a246374d4986064822482c905115135063d58c2c9a6321b41b48320904316dc60a4755a44a17323a0c8d72af111c62cd848b0ba2018c3c5431b802630c2074cb3d00262d7205bcd9d1aaa16144f9888f0b6a) (ReplayFast.packedGroup 6 0x332440f86c50026016c68487b9100622445318a6d1a9628445938bb317722eac34486171a2e22a2593c82700b634243dc8803164d35f69038c68964f35f45938c949afb0d74a6691fa9a2f21943944cffa83e49dc67f4d09a04a05544148d0880b73324412881f204a0554414882718ce310c635805b182634262cc921d0cde141c662c311150d016e58a801318de2edc56586c502c6185c6628cf917a20d7443d8a5314a2296c19f8d4b195a28448ad8d090d0e2d64565838502c64064148805a9a130bc43958729006e15ac81a82911e9e13aa67cc155291933160aa8cc5291a2f42662c2f1089a2df240fd02502aa209c40f92311e85207e81281551afa0c44414882519be331404880630312169c40f4cc9a04a05544148827227233e47a187ef199219c46be85a7012133268128155104e44e47a183051e323f94664801899f31d9483194be99930c149858a86998b337c98585050ce205fc0ae807509ea0242643c5830c0a3742189c6050b0637f403e431186220c4a4abc8a30f1a0ee44ab4c4f8d8a50a218ccc6505de0c645d983e3065a31f410782c696471b2ca14431998ca0bbc17982f117ca2f341e9840112b63dfc09f8b2311aa232461f8c69189e0c6414c8f7908710c66339886d198a3d946188c0f0d96185c0ec89fd1c52378c18c4c4f85de0bcc5f282f1179a2c8c4648c6911aa30fc2008f7f07a6319445191ef1006096c9c98e4f145e2d7e6f18ff716f12c8e20083d316462ba444f42c5869a0b148c64ae98a6a10f421d8185054a01d218dc5d50e2a1b1c18d92cc93ab425429a889e92970fec7ea88b0906721cc1a881e900d50b1e83c8b9685430b1c15041758c1629445af8d4b057d05be0b781751a2115fe3d18c4a88431b6c5748aa0865719e480d431f91421adc1c9401d8da227846aa8e291a9637445068f6d1ed60afc00e42d999920c7a049c3810bde275414b8093189e004c6738ae3199e4bcc764863b129619cc4478a631a96345c9a9420b8f524d5a049c32b247a0a5c2f789d519ce20cc6a9914901263a34181820b065e025490e85c701e2024427d8e0327e6321c80988e52665024e02888330b323404105921d05b2024c2e88ab1012201d427d8e03202615fca3b93190cd90b660098255062a17fc66785990b8e1f6419786690cde04bc18483050d8a4004804817908424c7c21c82d915c6041c9798cf92726345c06983f514f2398c51f92c7098e219a67cc013260127566e185ee865717bc4ea949b19a21a642cc940d253a056c0638cf906fe0caca649139284e123424386eb00a20244702801899f317bc4ea949b19a21a64a7a49d58772004c14b92f30bde333c627889114c6352c4ea8ce78c5e37ba4ead2f315c6275468b8c5093ab22445318d4b1a2e2752627c297189e0a5c6734c71978a34245e041598b320564338931b24fd05662d38021013205620d4c443087606a475b4297852e17ba537c5ff0e2a39d4638425984b2384a14bca6f11a60a5a537c6a31e3d252e2cc94d88007252c2f788a1245e33e400149ff983e2ddc89e95408e5f1cbc7858ebe88f723145918fb9080e14d423d49f9876a3c6414148f38f562e32417c8d107b506466cc81911876165c6cc8191187e168482f90ee832348442cb819121de168462d905f18d106462c090ef0b42167c2cb921111e636640c88c0f1eee3a24713882f1bf2391a417ce890ce622d478f88d317ae3ffc17991071819064687785a10b3e165c90888f31c4e36640c88c3116de2fc44fc8673116a234c450889d1ace20bc85b49f98b3e2fc461885710b2e168487785811cbe355450687290f862e348ff89fe8323160487785a10b3e165c90888f31b3227e47138a6f032241465bc87c316c10646365867501ca3edc4f089eb1aaa352c4d48937141a195432b94cf0e521cac76d853b03222c345cb8365009204e408882bf20a2428a537c6750d962da47db89e11aaa352c5068bfb02223ab4537879317f127e633a85970b4243bc2c091ff13f227846a586cb0cea1cdc85c88a9247e210c5fd523f8d9619d43d1873691e72ecc5b18ba9174a2e8c5dc86cb11e62eb43e191ff170148ee3e18b80a4731f0c5c7523585e23ae2919cc45182a30dc5bf801b17a513361fa84cc93f3389c72f85b513f22dca90bc3b7242e0eba915c13516cd417e3d494d320be47fc5fa51e5a3ca30f290ac7a916f1484e42a88570031006e178801aa423422c71151e5a3ca3032901d3d916e948063d58c0aa3ff1da494551f38f522fc24f4c9e91f6d42ce6d7837f216547b63658fa2a3cb2ddc6178fb717613d565ba8c2d18763d545d744ed89da48aa8f1c2f3135547865c686db17393a267448c04a3b330b42c28c0aa3af2fc42c28beca3ab2e342c28b88a39f2fc48e6cb8d0f6230b28e5cc270b1630da8e0d39f182946f64f789f681af035c04844d39776134c5eb450b8a163052111c2231855290e521889ca2ff23348bf51b1917e104400c4ff38a6a018c7f951a9a29622f2052c0a51701464e18582ed05860eba8c6c6f91c1d27e64fc8b6a9c671e1c3c687671c66228a8c3c3eb00de20947e78a9126d63ed61838fb4a2fb0d7c669c22708ed20b639593750e511b0e45086c3113d1f9e1f58cd289ab234c1f18fff09aa0e4c41687e6a2e7141c0484f4b9cda39dc7a58018a0af)))) (q (q (q (ReplayFast.packedGroup 6 0xfd4640457b8eca009478a80ef00b6004c41480910a0e0b6c65a900320021c5a0d0cc57034231942accab109224be2261c0ef00263114012805b1052409441286731a9e16642bd8ab101e649643c18d0b0b990b6e2d294988547209499d41e7ab0631620c1c6891cbd058e997818302c604445dd418397d630545bf8b9d17720d940728e2082c704449b385a727ea2e84760861901ca29a40a9ce2912f616f44c18f4e804b2094077805b100600940a9932514321e5c8d08a691bc61e9c0afcc3b1fee2dd20a9cc67187e2f945d991a116be29a2012c013104a03bc02d882910061d940a98c6718d231945f28bb3008a468400285990af6298c6738d4b259a4fc467990550049054e0a98013104a03bc02d8829100617bc0d08c1118d631b45f38c5718824bac5da8b7b0b3e210c34480e5077e3c147628e4306021b141f78bcf06ae5264a6a415380262094077805b105240944018765243a15ec0a9815f11b231ac6368be718ae4bac5da88432342298c6a588a9194a22ac3628bcf07de39141ba81790545057e0af862f15020b6a0afc01302be2f8462c8c5b175e427c967813514ce0fbc1fa83811792461482a809082bf16641c480132ae216641c4941303064b8a0a9c82900b615ec90e8599002620940779025104e026c0b183890972079c80094f70b3220a402d857b204a48747228153012233cc09f80131006057c5f08c5b175e2f241fa85dc82bf1664414805b0af6409490e8389002603bc40192e30306057c5dc41e78b3218bc9558b371b5a4e9a0c1c8430b320e240c18a751b3a468481641838b3222a465286c51c8a0b6c0a98c7119e602420b1c80311b231ac6368be718ae4bac5da88432342298c1748d4b194a22ac5e783ef06ea060a077c1eb02c62c0c40f92fb10524ddc0b1859927c62bac00c81eb104a28ec812805b0af62c0c32f84c3103e014440181e70122054c07789550ba21ef439c873b0f061564a498b0f25424162587c3571a0240aa2acc7a70ab1079e414937702c616649f18aeb003207ac581881f03ce058c2cc8a8683cf014413d82e903cd2bae9bb911a947720a402d8163031f15ec2cc8765161e063a40fcb0324a231920c7c70d0121058e0f5876502c6063c632846117661c461b48b7888c30d5c2308b971a9201a2230c36b16f1063e0b183570cbe07ac02d876508c2315c0c78bb50f561ea45cc8aff17f911860b183570f4e1f045c98521044b32241b48b7482c7197c0f58013104a016c81281631006118401e87111f0a08948108c22844b200c412902502c6004c02d81eb0cbe118401e871110524ddc38a88270b06207c6358c6d158e2d545f38c57031e210c5da924b044a28ec4548a7714ea29e46b78d9d147e50e410389c1197625cc4eb8aeb0ae64d946b94aeb90ce1eac1704a3b96aa2b1c0098c6d0d8a1b943719183121e0fc45318d4b194a2f3c181836f17090896112822b17322f3c10792d8903f481c03e8a531aaa381c5288d4b1b3a18142c1803d1ba21e9c5f08c5916923bf410389c11cd241b47b4471195861c42230c65f03d6004c412805b204a058c401846115862c34388cb5118ce31a46078c6518aa2f9440f8891111e0f0434889030e2229446a58f3b1842321c8368f69121d197e4149377204a167ca0186e90cbe19ac2838a0782a6024240fca691bc61c46753887a88c307ac4149377204a118462b8c0b0e2229a46f1807d183a167ca0186e90cbe19ac2838153140d1c464128c5900b607ac62b88031122427c3e08b9306f61482230c1eb1f0a07ac02d881f002607ac2308803104a004c02d81eb14764094388882926ee210c57588ab14ea36743d3889123420ee45da830306de44dc1978f5b01da45cc9d14aeb83d6004c40188250c92016c38a8a3b10864094388882926ee209c3b283ef07f20fdc3d38b1116aa2bac5318d4b11521b148c18b270dce17540c78bb506060dbc9258b85a26e45c41974b2790524ddc42181eb11521b148c18ac10f56308c5cc865f06ea216c0484aeb96aa2b1c5888163040e27048d0906d176a51ec61193650b0635ca51dc7a718d51c4640f84610f4e2f3c17c83f50e21207e3d38be68e231e9c5758c6c8cbf20a49bb859f27c6197c2cf86e90cd6008c36087108e9b1d343dcc7c117091d3609a89908e2317dc2fe86310971197e3b2830d1f19169e9158b628af71664283848b1b0d07ae414937703d6007c2d38fa70bdd07ae81281eb0bde03cc66841eb83d616642f741eb8bde3344812818110524ddc9f1882701f20e2431c857b11ae1d3202dc05b1a1217ba02dc81f00b61bbc375902502aa20a49bb80190cbe141c413923103d5197e67f93090cdd016e40f86c51006016c684865f18ca31046088ec114c6352c0098db718d9197e684805b00262094664881f0d8a409441388030eca1ee4593865f14ce35f232fc0130d8a200c32f8cf9262e22b453a8d9d111e3b04a628c808cbf05541dc8f430026200c64d81b70cbe1c9c38880190b3e35140f5465f836e0ee4339865f1e32006451d8c728cbf197c3398311074a31cc40082d52899326e1dc880307660ec413e87ef10ea0c44337944d0ce631ca593d025103e209400988d900b634240aa880307de2c9c1dc83b307621fbc43a83110cde19cc68b8c7304fa5132639cc731935345e1ab8ae8964f) (ReplayFast.packedGroup 6 0x17fc1518b7d16f2223c5318b7516de2db45bf8d4b21190a8e82088b50d6215644478a631a9622dc1518c0f063a30522acd51713022c6a151d04114d20a8c71489971f810c2607780ed004a20946cc83090ab109061208b7e8ab32edc61a8c1318862df47db89e11a96194421bcca316350c260328803104a009407680ef1b32194445a888f14d229b47148a1107023b9416d8a5d06122ee461b8b7f1f6e3112184c2db048241f44f380e5223a0cac5d540ef80ca339c03280ef204a209c184806501de009441288030ab234d42ff8dd7086e17746348c5518622fec6108c3f1ca23f147d745dda082177c83e86791f5e298c5368d4b14221ca42b88bf71df630022acc5590bfe01940778025070236342ee8c3f0bbf30a461d8bf31832010462245dd904a009403280ef0702363421b90410ab217fc401907d0cf23ebc5348a6314da35bc6a58a110e52177461391cb1b95177603280ef1152219462a8bfb1ca230822accdef00c9130e8f98c2c886f319c6378c59186a2ffc5be8c2502f3184402040ef9dde44ba06acba9026a2f6a032c827204a019406a82ed01de03b4414849f0ab205e408895a125c64ff2176c82505da33ba0bcc377080252349188179232610e2176c0ed12c603bc06a806501da00944018e23223e10dc1768b791862039456a85ff1a8510de8ec8c2d16ea3a2c0728a6915aa38a42ff88871ea90bb601288250eca210c09a843706ee0bb221bc5810b0a331c5ed42ed9dca22248489041116a3974454424196d22dc4261910482c703644f340ef80ca4d1a06ac825004a0194076880301aa388c17685590482200c01280ed104a019406a8e2305da3f843b280ef022218d4772887f0856058c2188fa121de10da120cc5b177230dc5ce8bd3182a19fc1788359111e090466c45a79752447463b8ba485db31bc5db8c5917a22e6cac182ec8547298c5368d4b14221cac45b41a19eaa302a06ace2301da0fbc06a82a30b4e0194012882510061d942ee863d0c6a0682151c8270eca48c415145dd81aa169c1f7806501da10da2d4c67f0065068684881a1263910de41288030eca221443f843111ae04440b182a39f422a1c7cf831081ab169c1f7806501da00948128827104a200c3b280d51b3218d477290ef022221fc2188fa102c7058c5ee40d5a13221d42d490d9090a024406a84370bfe18f445a90411c2a3e3c0d0c1a1054510de442887f086e10c446b86b88b4f388c2acc63b092244bc2cb850f809e419a184c8d70d5e18e40e490c085db0bc41ac8cd285b7389c4468c0680cb01948cb4195a8b230ea032ce230bfe375c28782db114a03b40128829104e209440187650c6a013c47d88cd13c6363417683570ab215ec36281950772108c45e8855051a0c24237806521b10c2645a85a71826302c5df8c0316d6515c18445a78b6a27ac71488f714d222445db8bd109122df22bdc8cd13c622ec45f8855082200420cac9e31ee200648a58b330ab616a40ca88768ab3233479b917f24623dc48a5450f919a435a230d5b11839110e672811c8613177c44843079c224f2c2f28e53020e2da216dd48f1b050b36465818f08361064552418f919622fc45e88570df103b61be8d8d01d901160228c6881db1d9416d830520ea209c89c8825004a20a481288030aea0df47f894ab26e2468c197818f01da216446b8091076a0ec43f787e907de0b3445a91a3060a41d4a25888508ca43bc2ff8709208215942b3830718b62f4c7488b9d16fe309c113835f0bbd0c1e82088b501de4b7462c8c13188630945be8a772b06265c92d42db904a0094812882710060b6c079861b0aea0df4925874b10ea0c0c19a87830ba22c4c33986af0c5e41041518da127e10b6e221830706120244222830305de2094012877106fa0b6c5658c6718de2c545f48c59182630d45e888430b0a220444288d70bfe329445a8c4314ee29d453d8ca31c5225bc4e98a110cae195476d87290b6e16d43ae80b50a1e41fa16dc82708860c0c412802510061d941be8881110a235c2ff88b5111e29a423081a121660b6a290cb8f0d962e32261c7db16e1118671485ff18d2142c62d8c150b6e03643a58f50888720940129025104e200c3b2907506fa221489388810bfe492c46b832f116a03640768f490546223c5348e2905b6142c41042db83423b9471142a398de2fa462c8b9b16fa4e645e882f92b0645f2150d2a91815068645a90410d6203bc9f88e5d2381063e22182a1087903be96e88b51b410116607910918610096414801300b603bc01281a1031e01120d0c8252676409402d80ef004a1d94151947b0342200c009882506062b9c2308a531b3a22441dc888f14a2352c46c836f09864dc496e83ef08790a8e01280ef00b620a481288030546148416d85ff15ce175424e921d01e61d52230c87b06ae11843e09209209914860098c5718ca31b45f38c41179e210c6528a751b3a3b042ac8c1085b715ec2cf82a30026009441280ef00b620a44018765031e3c54386809105b61b142d385dd0a42315c6328c6d188230445fe86891249177624294788b4f294c5288d9d1a96223c9f885a59a9e3112290c87b06ae49342908e228af70a8c0128013104a03bc02d8829204a200c3b281a1031e15ec10491370f120d5c237887b14a629446aa8d9d1a964b0c44792dd27ea)) (q (ReplayFast.packedGroup 6 0x24bc452863911f618f41668db31d790b3662a8bcd05421d4417c8fda831f18f416695a7059a063c04e841b0832006446586f91176155c20b83ef0c7218f456d8f391d5600d48d98fbf0f6a2da450a8bbc859b063c465809d08321be445d841b0032155c20b83ef0c6618e431e882f26c23a947d242a1a7ae30820c7c09d0836106400c88cb0df222ec2ab841707de18f431c8633031e308462a8c0f16f22fec5e687b1142a2e5c752904e831f18f431986391f7e0c74319809d059a004c31c88a511f6105c2ff82a1031e0bfc3d48c5285ff1ea473d8ee116ea2f245348d6f098a3d9a150c63d013a106c20c801911961be445d8557082e0fbc5fb8b69177a28543d58b271745063e44587a90541027631986390c7a17fc465818f15aa0bfc45e88bf252a1be437b873305a60b3c59b809d1d4a388a04ec8a511f622fc362830713de35544e78f91161e413c965809d245a228458b8f39077211e45858bbc961f229447d830713de35544e78f9100262c3c83d9071013a368c33f91f2966f0c2c8c8920e961f222c0098baf18162dd41508da313c234ec79f830685ff18e431e85ff11962c3c17f8b37125e004c53f8b4f0f522ebc6168c0b16762dd25afd59116c60d7c5cf4b4f97e22e8c5f68b3b16d12cde4658d8a964f3a945c344a197f22ddc8a38bca85ff18f49658ad50942063c45286330c7223ec31e85ff119622fc362873311420ee417f83071f2227bc84a916920f627743ac9430894324bc56a818f114a18cc31c88fb0bfe232c62c8c0b16ea22fc362873311420ee42508bc9163718f417f44a19cf22c2c7a284a1175d2c3e4978c550c7a2fec2bf818f18ba2b5431e8bfb16a22b0c5868b79002630c431c8c0f114a18cc47d88cb161e291405582f318ce12845d94b0f97f6128c4f78f67179a0bfe8a78e22815719fc6aa8d9d148a0bfc05583c110262252575cda717252b6e319863d06392b563198c1d0c7a332a36ed0370b9d182e2c586dd020a17921c6c6f5169d064e298916a817b1b1c33c8a5314a2296c6ce8d3b1422224c14a80bc82df1c1483940bd93a6182c2c585e502de3444a6789dd0cae064c05e8903071a4a1a565c15b194d2ae63058fec954b2a4c6a68f1c8c33186459d4a819daa37fa05bc67f016d27b637289ec94cf1024205801894770f3418283d706de1004472834d035a0ecc16581e50a7a23c20d6ca3b035a007a51dd3fb035a058250cc8cf1c95262e0728e611e9d005e00b81c293070d7417887ba930324bca9649699dde47724b3cffd012125563718dce925f24bc5eb85ef17b64c7c4aa867f0cea2fa45688bdc92c7368c4c0908c92ab4c7c7f08be517c256ec4978bd716ce2f7430c8be5263e17bc5ed8be11b1a3b945f58bd920822634846457d822a16b2146c491051a15f419e878d00e63d8a497cbe126820e046e9931e91df3e8c53b8d6f144617a455c8de6916f35249b49137111b1d9c04848899e162b22443c5ad0b9d0cee363833b159121ae4f085b690cb1b1c33f89690bf51e6e435879b0689216e35192da90af3964199443b881a0dd421d45c18b82082407c40e38d26038c6b5431380fa294c6ce86910626147444748218dae005c395481f8dae45da05bcd55016e279a3edc2f701be0c8a3dec62d23b91e5e086847e8eab402c325888e8e77162c73c4739918a22f2397c0f910ed18a62d58628860f175418347178c1a1cba386c6d11cc51ae607893a485cf1e9c173465f81f23e9a30dc5991b0d0b060d882c08bdb3964ab945df90ea356a054c337015116c60ab8f888b3b1864761459ba1de4e9a20fce25269d0c3e4778310861b0c2c4c540f98b360c3a078c30d01f10246078809082a30544048415782ae024208ac115012105760ae80908193032404840cb81960242187c59d0121031e063809081f30c3c04840d181a20242010c02101f105860108160823b008408e401f803e058208cc01f0231046e00f811a811b0c0c26b85b1011a0d3c42d94631e59023620f808c8b63026c8d183030b6201622eed02521e9135e43a84d7081a0d3a2d3cee50321168e16385a18f4e49aa26bd0ef0b4621d4009811709ae105c74081e524323eca26bc4d721de165c8d185810b4253c45b38ba117ae187c0728d6b0b2e2f5c0098bdb0cfe19d45f4880f17b916867fc90ef0b2e10348c28c890aee0bcc8718c0b089a3a3c84f457796ea15663d38b7889af17b48778597234622147fc81170b42168c43a8b7b18222ed426b8be70ab22cb424e455981ca004c6198e8f081a31ac8c2896706ca2e6226bc013066e105c56d9216861315dc25a84d6819b026c04b86cf01990a8e46780ed9cee4632022c025204a209c412880301da01940778309054617740228c59186a304c6128c6f2b061b6c78e8a771ade50e43a08bfe88431b6c78140458e82011446b914e808b108446b8044884330546058c0316d62fb4308892e808b51042ac80450842305c5b68ad501ca2e9a210c3ef0d620e040e4843d077248c44488a6912f635bc269830707ea1b6c5e140458ab2011421085a68ab31ac462d8c37184e19fc2ac44218bbe2db45b48b7508422dba2efc0e515aa130a2d3c5a7177117764018825004a03b403280ef061233c4151455997722f4c6008b7f203e128c4f08d3b1ecd0c767d58c1c85470e046c688b5110a) (ReplayFast.packedGroup 6 0x15a441f9393008620f425381e30e720fbc4628881009232dc0098a711a7e0e042ef4569a726186402184a703c6231441e8881009232dc5ba8013185a0d5c39c83ef1d3e29c48bf8d3f081e0e045e4916902de2e4c60e913d208d129e30c93930086012465b8013107a222c3ab856918a630b48bf88cd135a375c4978f6f213e2f242538a6912f635bc5ba848913ee302c77192268ad3186441f8b77272618640218013185e012465b8757107a45fc46689ad1bae24bca638f6f179645a4788835b08a629a40728d6f0ad227dc7718c1e8eaf32dc8078679107e30b230cd39318d2375c62e939318d21fac3e6883d0eae319c5d98b79179a0d6c0248c3f002630c45bc917f119a24bc7718619181d1f3641e875718ce004c6188049187e19e45bc8c210c1a1b1c2c5917f125e49946eb8bcd13ee39e44f787cd2b191fae9c989ad18d11f663ac913a8f6b1614522475794e21ce41f7804900262ecc3ab840d0ccd1d5e39c8e9f0e6b103c0b747338da2399c3958863132e29a4760466796f230c461f8667184115a62b48c0a8def19d484746b996f230c461f8c211766199e5e68d5f13ed177e5d88b95185e2f2c1ac82f113fd15f62c5835b05e2458a2b6cf6500c60a940d4454181b20c14a30430d8cf2223c365902714d90a0631c875683c73164633883f18c106f60de81bf861a1a84a6641bd802616645bc82810ce61a64351921d0d4230fc143857d01e231542ef8c21259a18340de919d03c506f66338be518d22de45a88ac3161a2ecca299265160e24ac9208f050a8206f40df8bfb10a215b22efc599050219cc34c86a3243a15f46d6862f022a1ae4683855f0dfe32c425c924128a515f6633801318d216647fd850729860c0c41e92651e0a1b1496691fd1a0d0a062cc8dad05023fec3b591830a0e3cbc599812f0bbe4aac66886ce85031664078887705021fac8ac93a30c760a2c90584968503199c2cc801318d215f4140924103c64ff22bec0f10b3236b40098c6921da17449d18091278214149fe92b90d9e0de48e142818b3236b400987d9092e4e5c2be807320064004140430d861632d41864667a936334431c85991b5a004c63491590a0e1f64048924127f90c362cc8cc71b5a337c0ae830d0cde429400c93510ccd15c631a905a8a770efc2444515978a31140fc8ca4890324bc44983b9271e4dba20dc7350e661bdc31786330c6a17fc20d90510bfe18bc31a86330dee1ccc20d8837090231a460786cb0a2a38a44f382cd01b211c41dc89f314da28447be4515941e29a453b8893111e0a543da44818bfe18bc31a86330dee1ccc20d883709021f0c5ce44818ae21b2c7938a0f141a38a46ce89d31126223c2fd8295103212043e191d489030ee401786570caa05a42248515166a120228acfb713ce0364238923a88372fec7428c01170e475c5f68b690a7614545078a0d1c5236747db89e711262e8c06c841a8a772fb48eb8bfb1dc214ea28ac8b11c523edc4f38ba301b211c41dc89f314c6352c4d48ead0f6e1452458c9fd14d239ec2fd85148a7720dc5768bfb1d0a2a8c5988c0123ae2fb45b485b513c235547148d4b135228345348f6d03b21954394881f1126223c103853b10c60a5448188b11272271483684f3001a052241bc8371e2522363e18b88906f16142da89e11aaa38a46a58a0d14d20904449888f052a1ed484d8b9c8f6b207c3659103161a2b0c63a47358c6a473a28ac6cb0caa3c9c8818515089214ec23f8d0309e51cce3198c3f0baa48e471746f78c5e18cc036877688370ee423843358662106c19a46af81d6002c41b428d892218ec27084dd0aa60a3223cc4a30c2240ba238c30312fd106e43984711cb10fa620d83279eca0fa4193441b8b82106c6d880f307d617443c1848b10ad106e23c841b0f0a12863b4888c88f317042e8841b892652ba193c6b71eca36c41088327066610664398e590687122c3c543279eca084435b8db10b921e2caa3888c863b35b419342ff8cf251a2166cc3116f23edc5d9416d8b2e18cc0b68ee3059a1cd435586af1a0e490c16f88ed0b9d0b360b690ed1da20b3422d849700e239349e085ac859b3b442cb8633237617e437a919b23ed063e8fb9563092e173a0b6c6331aa6384a09cc187076502ae3428906813b2e2c3db8c208093360c0c7892f114a18cc31c88fb0c7a17fc009871500922fbc60b8c0316da307404e8bc101562e9c1ad8b3b01ca309409c880f1c6104e63a884791ac2478a055c633009218f45f788cb183a3a943d88b8a8093012404ec8cb163501260c7809d07de18cc31c863d119601244c289ef0156369c45288fb02722e1c5b09147172504e649782f914fe411a055cbbd1792369cabf4049859a18cc0c7892f114a18e447d863d00922efc5de8b65179202ac6788bca8157004c5e18ae515362ca452280ab22d2231c5e840498c66063c497809d07de229431c88fb0c7a17fc46582f905fe2fdc6058b7513ba33c46298ddd0ec22bac0838013185a2aec58282f90e2a01241af8cdb131237c44e7813b02722b140b680dd11be25140e142ff831e24bc04e83ef114a18cc31c88fb0c7a232c67882f913ba1d642508b7713ea041c7a0834306be369c5ca42cd8c66063c49788a50c7223ec31e82cd17ea311c5e38b7309460be47b389ef19e242ba166c633031e))) (q (q (ReplayFast.packedGroup 6 0x4e047ba813f253923be56288a50c320efc1c28d9d1a8e224c33991a110060cfc179831706ee2b3c6188c5516f24ff45fd85990c46339c56a92cd18421744963848b01e22b344778c5c959f0efc6ce8d47112619cc8d08803158a0cfc7e58acf185a314c2cc8ada959f18641df82f3070a41f42cc8ad50ba2122ca088acd8eca17b2136cd9d077e2294449868f1a8e2b143ba8993188e2adc62595811f961c8c5698005127225741369241214109b61df8385178e4ee47ba83f514ee02eca4a8ecf238e08a4115826c958b17bc29dc33f1b3a0efc1798ac5180a2b3446b8b6f0a76017c5e1914f17192b3644588b51e212b166ce83bf062e0e1456288a51116224c9b3879911692b166ce83bf13e51dd65668b550eea2cd46ce8b5115d62ca45a8833f1b3a0efc8d08fcb100620545a68b450eca2b3c5624aeb877e127c5a08d472342224c7e58b3d100620543398b4d0b322d1456dc765032e17b2567c35b16392b3602b805300f201ec02a8077159a190c03d807900ee015c02980550f4239a2566c775166a01ec03c807700ae014c02a833f1b3a0efc1798385159a2cf42cc91a11126200c3398ad50ba212445678b3095ab036419281f10f0e1e343b2940c959f1eb47344acd9b3a0efc6a38b41159a162c59c8775166a0cfc6ce83bf159e03646bd8ed0959f34c458e4acd9b3a468417989dd0e9e200c566836916392b3619f8ac5a1be34323bacd9d1e2216ac33f8b3d0eea17bc5aa4775877e0bcc2268b1c80ff1dd403f4753892218dc2e785d310e219cc3a9878a8897112c88a49a5802631a44d28d328d834874a358d590d82341a554c48315333bc42e74a6f82ba0ed24d2c013134a1d942b48a6e934b004c54c8a6f0bde15a490e802513492a66009934694ff004c2f78a1494df004c50a441f9c4a107c40b866e94830da45bf4a3b8ad61b24394487590ea43448774a3586064b5a26cc0f90c5a00242e78b13009e024403a84b309b128ae3b285710f0d20e63c2825710710c7e4dc9229063d28566be8c6c940f21cc1778ce8937353e444e419d91d6241c49f88e3089206723f5cc83112631ba0a7ce250316061c0a7850701ad1f9e34c815b0dde39123abc75717d5181e011876d0e3117b607888768ae308141068075140e5212111c22316e62f1c6df8c1a8acf01945668065169601945c840c5955203122a0c79f102a4aa44474481999e39f43f586cb148110863f386c2818b0194538837d1dca108444285ff0bde3dec18a86b109020c0c2f68a35018a36e2240d04115c6333c9a382551d7e27bc6b78d5514ee18a49f887930a8110869a3806514e217bc82092f3116a2afc67d4065a68e159c032842106fa3b9489b85ef0d622aa445a9091208250a453b8a751ade36742b883031e8e28ec03591d301fa4f042f28481184915c682088b50d6233bc848942914ee29d46b78d9d1c3a39ec9ed8bca884317bc2104521981e3f0c60644218ace33bc2b3842111ae22d40329347272614846078c0d180a15c46034521a726181c45485210fd642f43658d408fd730c43658c3e8c0f29dc53a8e291b3a479473d82cd187d10862b38065009e4d1c9c98d3d1b1226e43038ba5175247445d3867f0841181e09a892f0b52181c5df8b6517862f045e4867f12c5181e9c9911f240611847c181070c0e011c47945a996f2303c6188bcd0b523082032c5ef126a1d941be913700ca1e1c3c28211091e12147da924b0fd601d24ffd169281d273e6c78e8a937330d46338c13184a2df46308af30c0e29dc7148d6f2a2e4ecc7e688b508de126c54c4935808a1d943c389350f092626617867f181925fe73d8c3c926b297c24784850e31232e53d8a1114ee35bc7148f5d0c02370485f810d21fe3e2c837456791963f842f78a71268e234c44d8f1f148e34f46c483ef0ce64e4c3589041116629dc53d8e291d9e35bc50890912a7a387447687290ace24d45d28c031de62daa49ac04f253211bc2708a6f08c123b64fd8c06919729c44978fe10221231e3b28ce1104a44643c28ee9091e121404d87130e3122c6188887690c7219461b44d98a5a1362062cfef018917b61be840b10c6474c2f6486386060df41a8806b1fde077431d8e8d084e24d22f6c11b0bd920de2458cc48fd745c49c747cd877e114a238c0d908e11d5e7888bb8831f165c31792430bf206d40c74753900622520d7c1af003d1cd646b81108e331fec3ff855d0a11177eac08c468ae3201c19545698ad231a438c84a71fc23002253cc692aba0dfc5dc84a714c6318c71a8b9d0ae2339c920861917a6314404982f10ea6472c4b645719c6a2e741bf8bb9094e29a471485a5218a407a1bfd34706fe15c482d8dd30bdd15c66a985df0ad215c22efcc690c7a55722b8cc6318d231bc4038c370bbe354c2538a6d1422298c5ae8acf1632010c6228c831f3224bc2b88c27239641048918a2b18021d3c1a445df86fe177c77293008bbf024c61b8c6918a2309c62d87a91802354c8a4903f0bfe18f460a8c6f16fe219462244a7894e305454184a7182a177c82d86199ba60df41c0804f0519177e634856918de311462885fb186e024cacf44a7894e31bc2b4d03f268d129e6318c69100e16ac447867f1371078e4038fae8327165c3178f4d0326173a021c619272620f402184a703c63a7c39c87350c32) (ReplayFast.packedGroup 6 0xc5c1c289dd00fe08f43e092ea82d70e5c2d58d9d077e02e444991a10a3e1c8c3ba833f062e05cc168802d02d608f41b3811105661c5434a416b82e60b446ce91a1102a0efc44987231f96264c0b54173870a0c5c4458d9d04da46844018815077e224c33983970b56147c3918fcb0eea264c19f82f3158e30cc97b8c4d032e1d9419e878715aa07c44a089e5064a05cc475890b0d2a248c4b287150d5e0d6c3228bcf01e23e321cbcd9d0eea09b43e28ac7017230441f8895d127204846368633077e224c8d08993067e0bcc00387b3064a16bc06f874313ba139c1cb47c58c66367405c91a1102a1c8c1df8fcb1126264c16887c5182a001c0b5c7b302d64ea42ca81d111ce25823d9c02d1b3a468440a83bf1126147c3918fcb0eea264c17988eb121617b449f895312ca27740ff859501821eca3e2c2d1005a36748d08815077e224c28f87231f961dd44c9833f05e604841f8890b127225744a985950e860c841b381ff00161ece0e893e08e87367409083bf112646844c982f30b5e037c4ee814b03361d0a168cd9d077e02e444991a10a3e1c8c7e5877513260cfc17989e5064a0da4015817311d6242c483893f1246259435785af01be27743a184e716320b4462d44e787ee0fe427387b28e87525449d88ef09cd18ce6ce83bf04da02e444991a10a3e1c8c7e5877513260cfc179864913e61a147058c15154e2bc4475890b120e248c4b2800709a2279419283690d5d13466ce83bf11261a148d0851f0eea264c1798a2b09a10b7616e94948b2b0efc179839727520adc16e44d18bda2772076c8cf13c618ca05cc26d0f8a02e46ce83bf05e603b4268859518be0a8c50244d198ca233c00986f30db2317c40388950ce6382c31585970bea1d0c2e584d10aa64a5a36cc6f3119e1b62076c26d0f8a319405c88cf00260cfc6ce83bf05e60c8406c80ed0de6129c44a880718be1b669a18988894f19cc7688e0a81db0bcc13687c50026129c3e280b9119e09b462f8c5701da0cfc686801304da1f146198c230b160bcc4ee81d3179e31945638b110eea274c4c98d9d077e3c1c3ea8895052620644af8917072e1b6432b47d584da1f1461183bf1b3a004c619858b05e627743a88c4d067e34340f880b906420364705875326562ff23e2c0b90f8a1f54319c8cf0c66435442a80189313233c73690d500311f5605c833f077e0bcc6ce87d514fa0c8406c8d0d03e2004c62e9303112626243a991de8f8b0cfc1df82f31b3a02e43ea8a7d0642036468681f11a52004c3ba8993155e31746178b092606468444987230a3e0acc4c489070ea628ac5fc89dd0f8a17b2557c0b9119e278a53ec8cf06d229f437c8b771cee4eea53ec8cf1c1e4eea3eacd9d077e3f2c3888013077e36747e58c31161a2b0c19f8d0d0eea36741df91a111261a141c5851f0eea264c1df82f30faa28ac4ee4a05979e0d6c5bd47d58ec2204c3ea491d8ea2306a38ecb11158e327a319c8bd1176103c37c45958026129e6198c23094e315a05cc633002609b43ba833f1b3a0efc44582f32342224c28f8673116a35dc81e871d155e30a47ec891d0716204c4a88903140a34341908c2d148a03642d58581253602e424885cd17e219142ea8595001e1ec40ff4a0580260da45b7491d8c66004c6ce83bf112635dc38e826d207a46844018013185e1d9444588b5067a4934616471d802609b46ce83bf112640f43198d771a8e28141df8d9d1a8e2acc57e88930d0a468428f88030eea264c19f82f31a1a07c4149890714561c744ee47d5932643dc3ea891c9457193c2c981d1275128161b48b70925b30b43d38c308c67004c319491d922e0e62319cd9d077e468440a8a7c894f162c522426d84da129c6ce91a10b7e012450288151872247461545ed852649c403f45bf802609b6253826d18a236749d78c68894f09b419f888b125a17b400985ef0c72129c00985ef16fe0efc02287650f0e1e142df81f117a60d6c4f245ed9b3a3c442f683bf04da24b4319804910f2222c45a8f2b119a369c8e645ed877e09b44968633009217b419f888b05e6338c45a86790c5e2f1460c8b710b160d6c4ee8d0d0e9e07c461d8759201e01143c346339b3a35544458c370fd618e43198c150cfe407a2f6c92d04da36741df888b0bda30dc3f589f30c7230522f6c92d1b3a0efc4458049145646844498fcb100622d480787650f0a16fe24585bf0bd929f661f8d47186128ae0248d9d140b30fc48e8c30925b09b419f8d9d077e222c179888506ae46844498d0d0642200c33981f101b21e1c43887650b9a17bc4c488b5100e0124634426d958a09b424f88d705e60c5cad4468f862e2d7c4968b8284db2b143ba8993067e36741df91a11126147c1368771275e29f473f9303187e2de45618d470d1e30c448588eb037a259449f8bcd1eea0fd41ad94951a1a1d8c16e88ef8106052a136cd9d077e224c33991a10a3e200c56285ab0eea0cfc179826d18762acc61c8c3f0c323f2c391800517e630f43b28ce70f0e30640f88205064a03e406c81730b9a1a542ff804084db36741df88a5112619cc8d08803158a0cfc17983851a8e09b430c800519ce41f42cc8ad50ba2124c24588ef0eca28ac3c3900320022812477cac51b3a0efc4498673070a351c30c88ef20fa1664179833f2342200c56a85d11326)) (q (ReplayFast.packedGroup 6 0x32ba2d3c0931c25169653b8a7b1ade284476c8c5508f22de2268cb2f0a4e181a267d1f51da1129e0d8914a88e34f0c5f34421a76a316a1cbc01307c62324210433b977e2f5c7449006865b0dec19642c3835a17e20b9c2c31b91022e01c82bf1eda022a05dc395073605a405d40a1a0ca01f44ec40838b0a19d430b8d6a807b00f45c1403f978e1e845e4403d8f5e2f2201dc6f1010500e6582803f15ea05cc0508ee315e200f401c803b1b12220443f8aed06ae17fc3d88ad915ba453c7528ae515c20bc450f42b3a28621ea074c3cd060a07f4a21816e814f1d9c79640a38c5a12b2050cb0d01460cec01f8af5207e2c544668b1919ce2bc42f78af90cfe36641c08afd161a3b94365892515d900fe0748b1902e623340508af90b1600ec01f8173014e17ac4fa8f4105660cee56e87ab16190ace4408357229e3a946938ae0844745741068f6482e72c443d38b0c81d300fc0508af90b1600ec36d85eb1ade29dc2ea817310862c32053c6db0d8e002c0248afc81432c3405080a38f4e2c42050c5ef0b32028431c8699161a1e7c3d48b0122ae2bb2050c01316322bf436880a11ade29dc77d8b0c8143004c58c8afd0da200ec01f85e90c1a2b6203dd057175501e613f827702ae053427e807480ef17ec1114057994a31c445440558bf62fd2014c05300521f1c026405380aa014c02b807700f201ec2538b551cd20acc59e85ef01d202845988b030b4d02861598b3d094e2d542f780e9293611bc66880d90c722c742d28b3900ee01e402a807b00a6015c73480a10146029c2518611099e270c49b8721027903a615980e9163a169459c807700f2015403d805300ae39a45a083970c1a4f1c5058d4b1d26210c5a842b3963a13445ac85a5167201dc03c805500f6014c02b8e69094e2d541598b210146029c324858b0b5e2d041cb87170cf21cb43068b29141e283419d8e291b3a2cc49208b3511263edc31483b908e22c922d7cb510c3a2c72268c4a716aa134414b8b3c89a316bc2d28b3900ee01e402a807b00a6015c73484a716aa2c743218b5d009223145a08d210c1a2cc444484d08c872c742d784a716aa2d442d28b3900ee01e402a807b00a6015c73482b3164205e459886338c7637ba2d7cb1d094e2d5446985ef167a16943588b5116720acc59080a3014e18745a083970e2e16ba30ec5a5167201dc03c805500f6014c02b8e69094e2d541598b2100921d045ae8179166116be8a78b288b4f190c3cf8b508b4b0acc59084a716aa0e045a884a716aa01dc03c805500f6014c02b8e691dca1ea459844a7894e2d222cac62d09223bbc5894569864e1744249848b2072215a28fceef22ad0cb6107832d10e6382472c450b9fe6227a273c15100e913465a086c7278d129e3d38b50872f1b1c36880e886ff0dc445b4367841e0b721a4c30b21d50b7618183e325ad0b4618191ae856701dc03c805500f6014c02b8e690f562d42136c0e50c3a385a132c4830b9507d67eb81ac83d733840f5916f104a1e1488c88c70a4a4cf47b294ae83d737d4a50417395f23c7457a416b85620b82098c3691525049e3b28126824b0c0c8a840c18016285205cc07523ea3792005d34700161d0482d40ab80164bfc62880ab03d615a2055d34700161a6405582450ad102ae102820d0cbd002e0058def268d002e0058c5b0c76445a005c0ab0c6a17fc0058c51268e40fc6378b7f188a31a46138c150bde218a005d347015640fc637800b17720dfc3b2834881574d1c81f8051268e0e046379301001622045dc807fa7ca3e4a005c5ff00162f4c44585a5182a2dfc072835b0ad229fc3b28c372466279c0f88e290f0e29a44018e908017222c2d28c15001617fc18b83790c7e169c5bf85ef01ca142c2db8e2914d215a48cc8756801717fc445863b0c6a30542d288fb184e2dfcadf901f17d6278471485ef1a7626a45348c372082195c3f58dcb027e0ee493d40078172001c005826d21e1002e09880c1047a02e40038125005a1dd44c98d9d077e0bcc6228d472342224c149851f11d617b449f89dd015601fc00581d125dd04c605c800704da31b452080b9000e0cfc1df82f3064204940f88d9d04da31b49a680d916fe039460a875325e1030605c800704da31b419f8d9d077e224c52082b2815736741df8893024a264ca4a893b03a2193c03f40838dea006203fc1251b3a468414983bf1126147c3ba802d12162594483895111d624fc4c982f303fe39fc9ea80c10296020c0cd82dc800f0494016807f04da1dd44c9833f1b3a0efc1798c65161a2de400391a1112602ac1b4844d01c21d8c149851f11d6241c34a8131127e25447fb8e7f03fe29440e88d4b07323f440a541319b3a46841df88930a3e0494149802d00fe1dd44c9833f05e60da407088eb12161a54867893f12ca3fdc0fa93d514a2052c6a58fd0815704946ce91a105260efc449851f005a1dd426880aa824b01fc1df833f13ca09b43888c6480ff02e4136877513260cfc6ce83bf11160bcc18b83852342224c7e587231006147c40a83970b5605ac324868500fe2794192802b01b232ec475890b124625943578369026204945888c6d25ee313481e8765067a129c5fe8c230b16099471c8ab480ff05ac4c98d9d077e09b405c8fcb0e46224c8d0851f0eea1a14016890b12ca1654327895305e6) (ReplayFast.packedGroup 6 0x314196820f0772492c7828d1b0085035649785f111a6235c35b88b5180a30a461a88cd00162ea4788853b14d2298c4f78a751c52035460b90410d6218046d18a091bfe0afc6e889ed21fe048a06acc3101aa37bc31a84c281ab17c446680d500151ade2f888d70c3241f22f8cc31185a369c479435380921034747877b0e7245340b785f105a60d4a301c6ed0621025e04d80970d9d046646488a1113e25e44188603080e10345e78be718be315c3ac801318662dec08c82b918462b9c39d41199192227c450897916f61adc4188603082210342078013207644cc08c46b79062180c6208407081a11c462f8c570eb2004c61986731b621adc0c48c110b0a0ffc6f092a51769046644f8f730d86165c2fe8e410232558c74d48318c0623245748c6518ae20c45da837b2ab120c662088c915d2004c6198c5f0ce631e46268db110621adc0c28c11087e16144ba8375226925d662b8759179e0bc44ba49799192349463e497587fe2dea1f5c18907d60cba04acc91092602524b2c35f19b125864e989ee8a97152c4df893c9243359c95f491584d2098c276490996de1b1c5b848898d8a19b482045c98b920c1c3048b688fcf3d3451385ac8f1f401c8538ad68c2701844d945539112448a270c561097901ae078811500d5137624884dd09c2154c8ba906723b9107620e84f28b931834183438989220e248338eef009d088e35b82228097012c2ca82239b62088a2d3c07319790916012824486370c6c610441f985632a45e3441d938e1d0a20ac3811ba601446d393e51b5d0f563b287f8849b124429a852d049a45721c1c97525b10a6620e8a1684a7083c8ae42518eca44643c541ed8eca0cf20d9c15d083d069e021878e82b3026c1ba8a6712f104be7778d12815b0c2c056801882132dd43098c1c815b105439e405b815a008c02d87e702b6025c2cc8013080a2b2c097873d03660c2c722948507aa19cc35186a128a20a6452581ed0376069c0ac85fd0bfe0e0c2d38253021253b412845a78c76169a1c1c5ff03760d5c1298381056718ec709425384a6053c5348a6d1bc6284443d8c4105721caa129cc6b25a23094621887b14aa34420f6c4051596016c0ad81b31c8a1a84a288a4b290a0a6409786a3079e19cc0568023012e1cf418582ef10e606e470f843901fa0d5c0ac84430bfe18b443e80510706094c10d81ed18d60acc5e841ed829e29a47678de3068a21ec5e741b3825e101456580ad0046056c2cc81b3083e1744484806f1de106ce00980ad035610140ad8acb00b61f9c351921d0d4a1a841e794510532387c21c81b310fa23620d9c1ab087216640d983811552384a0d9c01311b104be20280ad02b61664283812f23e2487413b9450829f203444740ad82b602b41889485080a3562056c0ad062216640db81b528d6053c09740ad8b320c4404c80ad036e056c1db85b103da21da02dc5990366016c2e4414f82b60ec46ac84ff283e053c03a405b922a016c659819704ee487248ac48b0ece056c12b94851213008c04b8599243a0a0c09790fb09f648c22e4cf21198a16c20d9c15b036e52142cc85c91212056c0db9485036616649ad848b00b60c4448a80d68b93056c0db8e45290a16642e489098132095c9908767015919ee3b3876914dd164e9dd8d2e867338940ae866e85ff204c408865e8573310461192c10d8e004c619412d8cba19642c9867b0d5d04268228b992aa22f3a075c8431bf2440a040c5ab0c762da45b88a8f0cf2182404089ef1ade36745078a7711260bfc484408185e219e430483fd0b16020415c8a9d08d203ac53a8a7b1b3a28447ec82ff21ca4322075c10905e204b415f808b06721cb44bd89210ec6074c66e8323078e03aa045ca0f01150ff62c5915f13ba25bc1fe89ef141a29d44fb808a92bf30ac3cf8c3092bb1864032495394ee35bc4fb8b6292a32e9c2c58ba8928331543a88c4a926f3eec60549238d6a3d946b390e6923b247460e49178e82159a489c7570cbd11e65c591e117022d845c38ef31d8e11e238ecbf7183a30b45ba81070c22011a2ecc22709460c1c5b485d92a95014e029871c8bdb014c2f6490f80a6433a0cec053210d00e601c80530339232e01c88ca816f00e402980b689db014c01c84ec921700e402989a2803b00e400e49098072365a416c03910591166029803908b1241601c805312091c0e01c80530e050fc602983f08717014c1c5412380a6048a483c0391d0d240e01c907e91df014c65c469780a61a5a475c053221d1b9e02980390dcd239e0298039254d238e01c8053122d212e01c80531095237e01c80531401097e029803904bd0506029803902812376029922091b7014c90f48538072014c42945938072164a440c0531395218e0298ad290af014c5a1484d807243323f5c03922151f5602990808f8f00e402991008f8b00e40298e388f67014c01c906c89d700e427541db8072014c0ed4145807205123bac03911bd1d8e01c88e28eaf00e446e47438072014c64e472d8072014c489472180a600e448743ad8072014c1d647178072014c48440898072014c04446f580a623aa378c0531215018602980608d5f014c483469580a632ea32fc0531205190e01c88da8c53014c01c884c8c3b00e40298e488c0f014c65045eb86be2a122f4c9ff125d16be53b8d6f08f2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34dc7db41498786002c2d585ef018a1b2c2c2868902922b0c62a8b79059a27846aa8e291a9628344408f1b057e207c39041499db6283c71489251ea902de5368a1114d238a400585ab0bde031416682410d963edc76d8ba2803b16ac23a83c30d12002c0a48a751b3a223c365858513a619542898893052a195c0b48a7b142202dc3b8801d005e112403089b308fe18542658f26803b052453b8e290786161400e85ab0d12389c2da41498786002c3658585016e0074344814f029216d4237800b28521d940228784829316ac71340b5816a059c0a4414f80161b2c2c2868913c238a44d48a69111e224c14a865702d2200c32a851309c622b445482bf033620f43e7854707aa1c6a05bc01d07da031451c83c300161b2c2c2868904aa29dc53a8a7b1c5236744e98a11111e053c44986550cae144c3e58169052a02dc7a98aa317ee1bc43a8899f12de247c17883c884ab0f0c00586cb0b0a1a2445688a9200e0fbc41e892f04aa278471489a914d2195432b888f0aea053a12ac00b07861b2c454868904a915d644984e3027e200c1dc8f0e84ab1b2c39b88430ded01563448a7714ea29ec7148d9d14221bdc76d805483f7010c780814e816f2fd455b8edb121d01de07280b6803b007403b412386be07ec91a40778b56159a00ed0c50786002c2d585ef018a01dc00e868904aa2b8c019831480ef16ac2f7801d0786002c44585ab018a1b2c1c08ee5212201dc45683ef0aea048ca1a8b63174e21945d6457580161b2c4979015200e2f345e388651781048e65383cd060a03dc9c740778b5629dc53a8d6f1b3a01dc70e401d89820f0c00585ab0d120f7c1c085ff0c6a017c2f786b1003a054c72e81231f324fc20a9c6890e9e1d9455f94292126474200ec5ab0bde1dc400586890b5200743b28abf2852201c4658c1e82472d8c5d38b9f17c627bc6df401d8ee21a2400e8b651782232c5f181231d2500763b88689003a03940738b6d11962f8c7498fd3057e283442284eb0e550076344815316da160c00e8ea282a70bc434490ab06b6054c5558453141e29dc7b683c5057e20b21e1cc3f0786333a2b8c013126901b603680c484bb45fc466837704ba0d2447285631d0511d62f780c4878716ac2f780c50cfe161423a8c450ae226b41e14571919a36246eb89ad00be23b45e2447596e230ec2d585ef018a19fc4528c9922aa01941ef84751c5a017c4b18f0517560ee419644758baa37bc84b8e2e8787004c61485850b560b6c3bb83c30c7e017c47688cd0ef62f121e1c013185216142d5877719da16dc714865114d225fa0fac3c30f65009e03384750ae2009a001c00307a607d22b8c82f1c260e04556402780ce009c0338297018a15c42c587992b6915c60338475125e572c2b8916900920a5c0628da50086002c3cc95b50db6272435983f5116629dc2ba868f209515d6024800b052e031436d87991d9e35bc183943f134e39ca2b8c06711a234f22a7c4ef09d2098c489447595a2019a21bc9ef1ade355453b8eb50b6e11d4482438995022b5a033cc6700ce28a20f3c57300c2276a033cc6729ee0e24033863507bd019e1c48c6f184a019c5be83771fc20f7c6e981e718864b442ff85ef182622a41988a7714f6265c50886d280cf2f44612838916fa041c7f08c4307be18ec2f780671ade29dc21b43df9fc237bc4ae4389a11633ba198c673116a18ec1c441dd83ba08da067c4171f8d02466358c5f18ca315c3ac883f11f1017e04890d31346024418787e70d8a004c46681fd21161ddc829892f10b639ec534897b135a01ec1df82f300be033a0f4cda70221033e4848b6c812307a4187888b0d8a15c4820800b0a9e26fc30c883107be024472c848b1562095c3b7861a81230f7c418837d110a44dc2ba8ebb066202442e285c704ae1dbc067866d25ca026425e433186fa4e3c19880630f060a2a1efc37d10e612849c7928d07be1e048704831860a0f34a2584a1271d15c64d681e983d24104845898883d3004c00581e90702268c6e9883129a107a642d807b0026044449781e918e20d64178830f0b32002c3f386c5259e2124113847707de1e9495d8f210ae24484397457190e6257a0f4c5990d8a0ddc2008cc706160d240f4823705960edc1d7815d079e4874a3b430f8d8a15ec820800b138616644df8025048a1d9418780f5223221dc49784ff1cb215c408849c38d8a15ec86949bfa5764c144d149899312268e18d8c3e9313216c3d588f28eab201c5178a690ea925e60be81ac8eaf1d5c4a7497581be039c489495f8ece0574a5d48f398761ce460e485b971e1ce45c548318f524b3a3f3cc3d183e1ce636886c70016004c062430f8bde16641878a86846b16cc39982348d6f1adc399c765104a33843c284930916359c42d87191f9e0a6c7b246b78b6631f22f8c8710b9914ee85286ce894f227c7b986c281d30df446680491b0a07f407484a722fd07d61bb88e5080207d493d44c3908a1d0a06ac7e721d90316616895f0ee217c446688d311ae002c61a8c3118521adc60288b5018a03546f783811f3217fc5d4907d09823b945b78c172082368c46588a91aaa048e506873281ab17c446686b700ca41f2062c5f101aa0314091807f86fa3b94028807e824703541be80c51dca473a062c5f111a6235c35b88b5186a2334005904120fa) (ReplayFast.packedGroup 6 0x3f402a80ef0086374c44580c5001622142ff862f1d42011c02f8c19183a308453980eb17dd03be381830b01de1d94397827f0a8101561bb88e50e6e031400587030902333c33c80550ea2203455f47518b2e0c2c7fd8a1d022901561bb88e50802002c381830b066e0e1457181fb0b163fec02a8a6311260ee47d093fb24f51cde24f87038e06000c033801d1712303c00e92008e371e9460447038006019c00e87908007234c00146f79de21742378c2f122bd1b4e4978be68ad312842b446c3801631b2274c4ef09d2244a2b4c5d10ad2124c3c194ae8d671db48c7422d845a07540078e6e86871d9c1a1468f8ade197a33ec79b0bcd19460b984388c7f48b40bf86c28c7b29446568a5305e239c44ee80fd1379186e46489230bf50cce15f8512865f0fec79e4215879a0c14199832f06f6085230ac1a5087d181e1b78303069917ee4648d2c83633e84a0f81b1091b05f400f426581f2099424645df84fa1d9441a44f992f20eda16aca2d0fc506de16a81b70ac60062273c2f1222501e613e827700f2006427c91db09cd148e29785228bb3100c71e43d788020f5a2e0c03703850f5e6bc83d7035a329a2d8cefd0e420fc2062c0c5125a30ca0b8c17111d516ae3b289688b5318ac3798d710aff2d5c2fa45758eba1d8a2b3cc5b002630b22aec01d00cd151e3628221208110de1bd84368a831ffc3fd90050aba2d4a28ec7692445123607c85cb0b9a12347ca80748a27296c50882fb08e6242a0cbc05b032e0c440ae83b7214a09f400c408b9bc60bec0454205840a0a2c249848b24620c449d083af076206cc52f81550a2508161458493091648c418893a1076206cc0aa82050a271da4929807489db4a445e5428d9116009c146863b09220c9c2e085ca88eb386423a8bc90702374c9ca44cb891606ca23acbbf003a40fc5e84469a3f22f220a2ca0f14d229dc7b68729111e224c0a2851911b911668d48e0e82a71ed46084001801a00040a944578a3a243a21bc20f1a9248243c48e59090a01447c9441b8f862e4a1f6c6c71a210f5617882ba8793174406c89568787316461d91a71f5d0dce274867d0ca90bee52d8a1114a2352c41042cd8c5a4aca133c20d22b9042e346810a84c3163c30342399926331200ec01d0f32388c00e863d00920f7c11c425596c21edc5b94239803a1d048da41ef8eca44fc13f81ef0ff60b4c11c40b3a0d62fda00ec0b3135a0072059c0b3003a23348458d891c4509064d481d8833718046cf90ff08ae02da0a9c61308fd05265348f6d0e460af2059c0b300be007400980c50b0a0f0c34485ab212205240a98b9f175e2a5c5d38dbf020e27bc4fa8d5513a63d042db85b50caa0374224851103361dc48458b810f620d7c113890305f60d120cdc01d002603141e1805f029202cc0a98b9f174e36fc4f785ab1b3a222c5d685fb2869054e0a485ab212202cc02f801d002603142c283c30d1203947db89e113d634ec4d488f71c22195432b84e3027e23340a9868f167624bc8bf840703fa025c8a582411b7e2e0c0cd87a5178d066e00985ab22da066a120cbc109120ee47b8817321f5066e00980c50b0a36fc66b93cb093615c439e85b1090a180a0a4c14902a7422c00e414996da2dd405985ab2122017c00e83c30d12222c5b087a516e603443ac8b770ae22da486e943481a3004c062858516ca2dd45478b6316c21e945b9822705e2068c4ee886f12de25b47929597130a27bc4fe89e109461764234865521fe4cc42b88511120611645bb890d04ce098427640b78c02367c6e08b471d6502ce6eb801c80ab352c4d488ad00aa22a203fc6cb1a9626a445682bf1e36195c0cd890a80ab0afc32a86570336151c485401d803a0f0c2d5868900fe017c05b85ef018a1ac40a9805501a229d40a48d9d13a60c2c4498657077202ca068c3c3003a01fc02f80b702a601542d585ef0d62002c3449429115201143b2911d0482224c4db83b9125e0c2c5438fa106ee2394068845f0f0909062d585ef14d238a416688431ea901562d585ef0d6203140058337203a2b8c02a86010982090415f825514d2298c7148d6f1ba20b347db89ed211a1c0a12ac689112626dc1dc892f06160ddc472808f076109062d585ef0016222c3448a7714ea38a46ce82cd0a82232a0a9c00b00fe16ac2f780b700be0f0c445868907de4b7453b8a7514f638a46ce8a11059a150476d8153203a232c5714153801601fc1f792dd003a10040a4414f94f6284476d8bef11962e8a0a4ca751b3a16ac03f85ef0d6202dc1e18689125e4c9c0888def0eca17fc72e40b78b5602dc2b38e22816f16ac03f85ef0d62002c00e8373062e017c1e180b71a6a35242ff8152816f01fc02f83c30d122b8c3008315131a0f0c57186010b5617bc35880c500be0074005868925ba3a4c1f78db901fa282421b85de80ab1a2406980550e6e29343b9407f803a0f0c00585ab0d1202dc1b985ef018a1b2c0a48ee500fe034c39b89250afd01fe03f914e829317bc20d8d92816f02dc5318d4b14d238a41e1800b0b5617bc06282cd0b0a1b2c77d8f54816f02dc1e1800b0d1216ac44983b9003a17bc06285850d96388c032901d062a4b9c7db89e124f626a477c40b7803a0f0c00585ab0d120de477280b7111e224c14a82db0bde0314365814917ee2fec5d18b691086)) (q (ReplayFast.packedGroup 6 0x35e2e881871de10046065804506723fec50e8011023e064c2e785d101ae18e40c040d781ae0c7a0c9c487027201d20c0c63b023a03547fd80450b861afc27e84e10c05047e06580450672004410c411d832632ca06bc8991eca09dc1d940118196011419c876b143a03540018011030e06240c083b3032e110c3fa80d70906122c2e3811d009250542b185570e89047608f830f107a11d400588a90e3a2b8c2d780d281af032c02283391ff603543018b130ac2035a008c0cb008a0ce4008845d0fea3d5c2e840118196011419c8ffb0ed603543ff839f023a18ec008921310aa12f437685c3038a0632008c0d50006032c02283390ed604742218639143a1ffc0c980c51ff60e7c9de830508ea1c248208011114617442458067001617fc41e818f95c6011e1bc80468023170c0c2860303721584008411d8196011419c806f01aa20f400184751626173411c84830ce647d40c2830f023a047c00588a915c6333c2d280d2823f484c147887e823b0354001811c81ab011406580030b2e287406a811f02a20ce208fc5970c5e2c4c038818e81ab03542cb8a1d008a032c08f8075069206bc161833986223b2c45842c38b2e047c03a834904333fec0d9c3051de106be0638ffb0ed613f479a413990e60c4422e938c823f032c2cb862f01aa0f3c13b83af076621cc188938d1966118c16140d58b2e18bc02280cb0fca06bc3f490cb289622c41d980d500ea32ac81284af0dba18bc2cb848308b605b42fa86610b4d03560378f5707b1011606580031f8e03e409c827701aa21cc18880450c5e047c0d780751626063e241848b08b6063a0d7c5350a65047e3fc8c9709fa2c4c03a40d78c7612f2022c13901aa0eac188830510e6032c7e3819304fa000c2d9917f15061c2422180d71de201c40c081b90032140c3fc804515bd035e00180d510e6032c7e380f9027209dc0c983111506110c8bf8709075609f406b85d1023e1fe427e850300ea10a4008411f81963f1c07c80d70ba204e413b85b3008a55f206bc0d5062216cc57740d581963f1c09c819304fa09dc07c80031ff61cbc54387f7035e0ec40d980d70b961734132916b0a564f0406a84bb22fe0ce408f870911ae4a8a08fc5650372004206bc5b30c7218bc033830f01963f1c09c8193018a1cbc0018ffb035e1d3c07c8a8708ea047c06b896722fe002c10c8ae306f318e4083808116c5086631c862f00ce0c3c06280030bfe086423a411f8c7218bc033830f01963f1c09c8193018a1cbc00185ff035e1d3c07c8a8708ea03f408f81b51186329c10cc3790cf229cc5d582f1074906ce06581af07623f1c397874f01f22a1c7fd8139032609dc339818b1eca47d403a85310366086406b83490b9e1c2c2ff88c306f3002c033830f000603140658475194e0de21d2c58b1fb617921bccccf15c6407417883fc843304e40658fc704ee3d9403381af076219cc1dc80f9150e3fec001821908e90ce62178435110506ce0658fc7027209dc7b28067035e0ec40c580750ce60ee407c8a871ff6000c23a80990366086606c8967203a0c541788218836703e41bc80d6835f04e40658fc70e5e1fdc07c8ffb032609f413b8151018e055c03a8019069206cc8fa85310a5a173c31d81ae8367032c7e3872f01f23fec063813904ee054403a834904fa055c00c87f7032617c42e886390c7614ac0d7c4bb0aca45fc384419384fa09dc02d9247243a00642ad90a506720eac65a413981963f1c09c819310e6376418841939ff605741db413981963f1c0c981391ff6031c1db41398326032c18283111de240dc09c4193832606bc29a85270ff906be06581931eae3f1c07c85b324621afc1d7863906222bbc2e7419381963f1c07c85cd0ba218ec41b87d08197032c1d381af0e5e1d3c7fd815d018a03e4543815127f6031c1ce83ef000611d42d985d9080e4e3c0c9800b203a1bc457141938c5e3d340c9834910561afa0d7c0cb074e3fec1d48a1d0eda16640d780710e3216cc022842c8197032c50e876d04fe06cc35992ed21ea4bd442f41b38366032c7a181bf04fe1db450e80c51006330c03385d9080e0f442139231084a17740058cbf0a5e20f493b874904bb0cac66741bf84fe018c26841b7918a0c7a065c0f9019606cc06283ef000611d42028407036e3314458825d0e9e109c21188831b2a047c31c8709037d06de203800b0b66019c2ec81b3018a3fec3b58503074a20043ff883d036e155c40180450656333c31c88d726b109760018475080e002c0d984050bb203e406583ef0622331445883b50e9e09dc3f687f704ba035c07e811f099e407418a848105e20d6c78b437981f2047c1a4c62f1aa1097606283ef1f2a4f0403a81bf0aaa157c12e91f50b8a166c384425d8a6e171c2cd870911ae4c1a0dfcd07203a0c542be8ae281970c147fd83cd271e3d0c06589668367166450e85990bb21c9c28286a1243a19c49188277036e0ed44398a6080071c0c00181bf06ee1c0c6e9870300060c2c2cc887704ba0d243b48767106622149e083790b8606ca1bcc00306161c0c2cc88770ed21d9c0ae85d10d4252321a4ce1304bb100474a837900060c2c381859910ee016c8c2834f0e7a0574233938b011d000e12e800280ab079427c8fb280070154001806681df1e4ca1440558e061cdc1bb834911ca) (ReplayFast.packedGroup 6 0xbe439c83811ba6016c5b48bfb1546041c0c380c500260a5c055806707ea22b43868a7714ea3b3c6b78d9d1326471c2f2858f0b1a218c5018939136a241c11481d509560e6c042814a830f000c4978a9d1ade29dc8458dff001506060098389015505f600389ee82a322eca83816e825b051c27440dd81ba240a08ec4a30b163c92082c8e30069035602d80d516d9016e304805a81af247c23a40d58c462fba065c58b074a25bc0828a2f003d020600980c480b718345b440478006231a01ac12d0cee196200fc7df122a1f72008c11f1995000e06a80cb003e000c230805b0329000e065804700ce004406a81510016017ca148a751b3a035c00f8035062e000c5cb89c918aa1e9430c8c4a80b7032c023806702a2004406a800b00be50a453a8d9d006a3f6406b8a77062e000c23a8723010219cc346805b0cf2031408e8619040a036480b8d6f1d9e25ec3f882f10c1a041c1ad90c7205e17241a283230d5e11442c781cf0ec5047602380670022035406581510016017ca148a751b3a00d43918a771d9e25ec00f800308ea0bc47a2902912de0d642c7858d062a34a408386af068a087c3b1405b810219cc065804700ce004406a81510016017ca148a751b3a035c53b8ecf006a000c23a83ef0bb23bcc02d80c50b3242941d383a9073a21dc33d83148103032c0238067002203540a8800b00be50a453a8d9d01ae29ec50881fb1db23f0c30c8bf880b7032c0238067002203540a8800b00be50a453a8d9d01ae29ec5088035000611d408e81e30cf202041ef912317f1011e00f80cb000611d401a80d500220a5c23d889b0086002c82083ef0cce22cc53b8ecf08c23bcc901401f8196007c83087911e3e157200fc0cb006a0c5c06a80111bde18ec028817d07020544005801f0b32016c04989111e424874265921d0516011c110417d81960e044698f1f0ada3ee20abc3811ab9032e013801d11ae032c3c883811f91032e54180ca806b00d4013801d02ae05b65418ba482af009c00e804905021e4460589172aad00d6008804301aa000c23a81510016055c14b8035018a2e9c5d589531e39055e0a8801102ae3fc40b6820f023a024c062416d86fa05b444240d7803a00442f78c0d01ae30120b6c067003a05b41598f7a82db0544711863b00c905860ef853c82af019c00e901d174a1864827415181aa00444668407229904e64f78ac881d318ec26e40d581d203548da411f919a3b8a08ec0110086019c406811e81d3047454a806701aa03a4008880d0c5e010c04980c507023bb408fc25d001503a63a0816c81ab0354074811d8f2240fc2ae40e99b3203542f780c50022010c0748585003a019c01a83d311a60f7444d8fb9217a18fc6c4800b07de100c0c886cb1e4222cc7ee8a7714ea0ed471482ef034229148f240e981aa447a06bcc0f03c6301a06ac0d509161d9c2cb862f1626173ca258ef081ab165c79080d5062218bc2cb801101ae4f042e680e900de062c4fc40e981ae4f04074862f152a2a0c67e40e981ae165c9e0862f0b9a0c4400188850d8210ac77140d78c5e165c68385f90abe12e4690849124fa186206ac62f0b2e035406393fb0146221a06ac5971e41011e81b853a808b2d844fb8b8a803f0044033805f008622a453a8d9d018a007c60f8c2114e639ea00fc5ff0006011c23a4011808a004400f80cb804e007460588d7004e00747ce9556808b007c013801d00221e4200fc011003e019c00e87911712011438d8045003e019c00e801101aa002c7c080ca81ab011400f8067003a00443c880e90ae2555a065c01f00ce007400887910bde3a244548a771ade035400f8067003a00443c882ed000607bc2f780cb126a064479040d5803a3a2445286b100ca4f22065c01f00ce0074008879105da1d943c28787000643bc0f78a870272084a022c01f00ce00740088c0a803f3ee400888d31372418441291b4802316cc00f80cb002203e4a0f85991f4204fc1dc81b1018a160406a804500ce0c3c2bd800b023a035c597411d90060aa43c940d780160c3c41e84e302c2197200fc0cb002203e4a0f85991f4205f400f81a5037e06c431c88d70e8d004606a8045107a032c50e801101ae0c44458815102ba055c3f99213075e047408f83cf23e9047e33983b90016410408f86b51e0a019a08fd22f0d7d047650e801101ae22c40638cc50ba217c431d849700e6085450e80d70022031c45885f10c76014406a815d008a055c90986392082031400580cb06221fcc1d78003198a20f423a921b023a0c7c43e871d1a02534a08ec5ff0016063c03340d78022032c7fd876b0756035c3ff845d023a3d5c68e411d80223fec1d5876b01ae1ffc22e84fd09c6287408e8305027e047c37b80c501aa011441e86730d7e06dc00590410cb2058688888a8823f00447fd83ab0ed6035c3ff845d060a18e454c40d780223fec1d083ab01aa011441e80cb1006035c7ab8535195601d41528181023e334446b861502c1060606580111ff60eac06b8f570365047e0338673061e1afc78189a481af3fec182801101ae17440bd8ef081af3fec1828a1d090e120c245821701ae01d4152811f1de2173208fcffb00220e8406586391ef210fc028887d04b1035e03785b31075004602280cb06723fec18280110fd20ecc15580631986035c243848b1075))) (q (q (ReplayFast.packedGroup 6 0x4400e8281001600147918c3f0f46002c008801d000a1ea43b99429012a2e5a021c9ad002100ce00286110baa004400e8281006630fc0bc8f23018a017c14b8066806735d40024027820e1c32012ca7100210076008805b002221e400e89ad0d8500760088047003a229400284c1181e2dac60382db0022000c2f780c514ba0c345058815100e352c6048c0d06761d941819075111900760028027003a1e647894011802200cc012401180da0042012c01100860a5c033800500be00948348bae804b004c14b8067001617bc0028003125e16fc53a93f1004a082c0de40258b32000c122802501ea2b32021c0110bde010c036804900c901b654185ee80cb00440098043052e019c0058003125e2eac02f85bf289d010e008829700ce004c00580050982000c49780432852413c2df8a7480670044009800b0bde000c01940438022004c005829700ce1c542f7800300be00ce6c88ce706ee17a2008c0110066010c70d800480230044019804318160014260806500ce40fc7114065974a0014032908b2aa90196001892f000e283438a800509822972021c0330e2a001443c806500861b0c466806d0b66454c1a983ef0d721ea443c80430d86233403685b306a611d430d8f450066019400284c101aa1c540628003125e23cc60e873b16e9010e0328033018a0014001892f00f611d41fa804300ce13345d38baf12a235d2021c003125e01ec23a83f500ca00cc38a8005098216cc35c80430f521c7203dcd3f00db01940338033018a001403687a9000a000c4978bb31842001c09c406d818a00cc33c8005000624bc5d78c1d18aa001c506912280cb421400180330e2a047c0058475018a1b2c3178005098224bc50d85ad01fa37bc0328067099a4712032c003125e0fd42d98d5d00860d5c9bd88b2806700440198d99180e012631780051bde3baa019c011018a0124032803302d9019661d93f700090126001892f11a6235c4668067175630ec60c8c3f0016001c53a908c8067012400580270022031400284c1000624bc00389ef0066162c36d80651816127c5ba8611060d01960628049001600440198003125e009c00389ef000a3944ab580050092002c001892f004e001c4f780c5002200cc72885ff130a0bcc260849f110611d41ab838107ea411c23c4033800624bc0138007130a01240058c03093e18e45b6847511060fd41ad8c488023001400884c12421004600e806711a6009c00181e9125d0016001892f000a00445f6801d00ce009c0198065207e0442032c00500222fb402dc01d008f29c4033403380222fec84580b2802300440198dd708e900ce0238011000a23346c489ad0092229447d803300b6019c68c838100d9016e02d88a511f626b4001892f066e23340248013212200cc0338d190702019425383b9288a021403d8b0b04a901ee04e8c1a80cb012445288fb135a00cc0338d190702424402d88cd1ffe02ac33989fb00ca306c5b681231715019619b88cd132a03447008b7280b7229447d89ad0092000c4978ba700f62e945d5860116c642a473c4047802223340248013018a22940028003125e1dc48458d891bae26b484888fb08ea00cc03385fb008e19cc02d806d00ca2e9c54b8b63176239e46df87610ebe27bc6aa89d3253216dc1b980dc80db01244c440659b1a0d5c6eb8003135a45a402490911afe016c45288fb08ea00cc03385fb0ce6422c00980c5125e23b40328b6d1716307c0728fb71d7225344f081f303ee0ef44d48655025a0762032c049135a229447d8dd708ea00cc03385fb0ce623b402d908b119a2654ad9405ba116447a019d091000624bc00e805f18062dac5d2817d1d7d0046002800b002200cc23a8065000624bc1fa8fe1070240fc4428ee500ce17fc00e8c0304ea2ad403640339fc2002c001892f06ee34fc77285ef0662019403380c5208200746018c0b181e1484846876514ea35240038ba4802300140198d3f002100ce002847500b6002c2f780c50022234c5689091208202ac069891d12823d1426a8fff215219cc0198e3681a717bc82086b10016000c06b892e815717bc3588003125e02166018b6b126e39e202dc635000624bc008815714262b44088401180ce00747bd400580b6001400880ab010a18cc31d83df203a002c06980030e6a24ba069c0031b6a24ba055c0110c760f7c57140118c76465a002c05b000a00445fb400580b62fbc0058005010b0df46c8400580b62fbc6c88003125e2e8c00288d300ce001c53a898500b62fbc1ab878f12350016001892f1746021402d8bef1b2a0e04002408580b62fbc001892f004e127c87c88d708ea45a45d18d9516d20fd40038381130a2e1c4b28bf680b7000c497805b010a2fcc0248027093e235c1408639001611d44418b6922d22e8c1fa8357000e4582042c63b110a0e041be887f000624bc46b88cd0221016e02d83771ba6016c69f8e2317ee019c02d8377000624bc5fd80d3211622dc0058ba31086001c53a8e9280b711d4042804f00b602ac14691b4815718ec0278475000624bc17c85d500ce03a40558013018a55ec2c5867901f629a46b7896f13ee380420f40ab800624bc0058315020e17ac1c4405b88ea0214001892f05f22e1c02d8b69020e0d7c05580c5153a27d47a08345044e2fda055c003030224ba042c003125e) (ReplayFast.packedGroup 6 0xe8e40588090cbd0e860308a3710450e7e36581448483090406a835300ca061c178807b1f320642120c241014f0cec05f406b814e01aa1cec5ff009203ec69180328733096481b85d1091605743b48cc68713138c183429b88020b9c1719231291a01d41d7829b04e60d0c0ae424186a6019440182410da60bcc03d8d0f0d860dbc1f182ef01d2228c0d38673064e0fac0428049070633ac161838193c21b2c6d4424180da0bbc07483d30802256c451889f075e04fc0bf8f790ce6232436181a707020904161869d0ca109061e9889f11921b0c451895b02fe04fc1778401075e0dbc1ba807b14be0904139815d0ece1e1a1c0c86d0d96293c454437d82ba0b343b38876848319cc4368f6500ea02141618e5f0d9609044f04379858601d20b0c0f721fa3c640b0437781d21b2c2c290b086e70e6c3f1813f09c606921b8c0930be90db6134826b00a50d96160828b00310d7e44f889d0586359a10ec36500d9041606e884d0fd6263c32f859d06da087201ac9d3145a00d4329864f020900d64e9899307321f5c135803486bb061c8dc4359860e4e7406241058fc61954135859102090d4e3b88348869b0d34610427b84f637cc5cb434d983e201c612434981ae034c40280648677035c40380d286730bbc8b483d30a150cc643d807a863f0c5c1b481b5000e2df2172c2f31f5902de36380b682d705ac172425586de09520bac6d102e908863568220843301bc10c40118d66004218cc765230d079646481e4862b01bc4d0430f8c921afa186c6490d750c263248508818b19bc06243078cd20312180c66b018905760ae80c485db140406242e78d420312171c6a501890b6e35480c4859f1994062415582aa03120adc15b01890b3633180c485971a8c06242c589f60312161c6a701890b0637f80c485731bbc06242b38dd60312154c6e901890a6634f80c4852f1a6c062428f8d320312146c50501890a2e37d80c4850313dc06242798a0e031213ac4ff018909c671280c484bb167c06242598b32031205bc675016d00e6015803884ab0c0c162424d86ba139a122c67f0a8907d61e081f48473103422c4237849a147a110c8970ad9087e1c293f081c7187c07142198556481210bc0431c210856498809c84170a6490740b98c6e02e2102c073124107ee015897482bf057c03341f79a0a1b4a017c02f120507ce2048e3e83df175416641eb8eca07aa016c02d0bd907a62cb87bc83cb0f8c4ea41e380c62ba20efc631061107561b88d48839b18dc26f40a38b2e028a03cc27f00f1071617180dc824f20a409341bf9d4e034a0decb2b01d106e664a80e8836f09c436941b5a9e21b4a0d9cc85010906c6644807a814b029407a41af9c0e03720d6c66d0189069633880c48343019c0cbc7a90165064e3b387690229064606980670f5603d20c7c8e908d1054e1a6836f06ea0442001c00302a5062e00182b88233000c08c4091800602420c3c00308e1014e00180528303000c18c417d80060b9a0bcc0031bed05b60018ccc82af000c180414b80062bfa0a3c0032085050e0018c7a8273000c97b412d80064bf2091c00326c9047e001937c8227000c9754109800631fa07dc0031fe903d60018b9881d3000c62040dd80062b1a06bc00318bd03560018bce81a7000c63240d18006236205fc00318d502ce0018bfc8157000c322409d8006308a049c0030c8d02160018c1080f7000c5da406d80062dea033c00318ad01960018c4c80bf000c63e405b96ea1e845b940558b9a17443168f328093000c24e40438006042462b402782122992012c00318fa004e20b830b004e0d540098fb3163e0b2c11b802721d1004e1858417004e0d5400981e505960e8c39e4013804e43a4013830b082e0edc1aa801305820094307830b082e0d3c218920e804f105c1858013004e13e41d740278616004c20b802700860b3c78682cb00923d7c1d8404980260c2c20b802700860b3c92e93fb0ece012404b85f310ed012601380130616105c02182cf24ba1bcc04740478ece117c3c540438e7a0a0c03781ac804f105c1858013008609e40134043a55a0092013c25b004e1be4a9b40278616004c20b80551d020d5c3b4801d004e497441e80431e120f5c0238f3100061274009877710f6294c6aa91e510f6294c6ce8e7b058d011e0018c5f207a315c6328e7b100e044a021c01d004e4974019830b0026105c02a8e8106ae073407e804310f6294c5288d9d145a34ec0248c1f14e6011a024c83d01fa004c0629049153a30f4023864b21121f8a023c0fd002639ec32040438006004c0628ac718be308c81e82b91882162c82489ef1ade274c93186570caa204c3e989dd1eda02fc274403380062b9a013c1b502de046a012c3af091a0eda00ecc5900064ce2008c7fb00f21fe2002c003158e2f9c62f8147028613a2001c00318aa004400e8005004a105420d4025800600141058c5480170f8c19388a0800700143d88003242a0012001c0052ad20094008801d082a000c571801106fa364400e40038022007420a804300160a040028003125e18442c584a3018a024c66787a9037a11d41fa8026804b0094008801d06fa364400e801117161054571402580220074140837d000a000c49785d50c22128c021800b00660fbc1fa847506060d3c07e85e71ade29dc012806700be)) (q (ReplayFast.packedGroup 6 0x21ec1ab81a8839f035c06980bf03163f0a0bec0c114a629446ce8d4b111e4b44a1441679dde12441298c8b10e612842e882a7093104e60408153036200740b38139033a05f42c59236833b054c7778c53008631545ba887b100e294c1e18d9d198237120bec13902ce054c0d8819d23f2009496a816502f9067617892d502fb29143d38a531dce21ea09cc153036200740408eef01ae000c03380d300da02743ac858b0272009406a82f1020e29144b7913b13de1d5433990491b8a0e7209cc153013a162c03380d70eb2059485d813882cf054c0d8801d010205f42c5819d01ae019c036875906b6059c01281b516b604e20cec1b106d24eec5ba8b7716f200943ac8807036a2d6c8d0417d813a0da45b640cb85e617fc31b815f02da037406b800301a601b404e80e9031620fc2c5854b0eb2032a0b6c3690ab1059e9dd80d482cb0bcc4c0415380961244004867303d221cc05184a10a3a1d9c063862d0b3612d477793c10bee1b140a9801d02ca059a0b4ceef0c5a147405181e90ece4f042fb816f0b3612d44398ef502d24a049dd41699dde18b428e80a303d21d9c9e085f70b3612d40258491001219cc06c859501023bd46b8816f061e408c1748535046e1e3421c81f1077234520b3ceef0c5a147405181e90ece4f042fb859b096a12442508873001219cc025859500f601b436180811dea35c40b7830f2502408c1748535046e03543c6843905e20d6c0b34165809607a405184a10c5a124428e87670b360074004867310e6031c25a8eef278217dc36281530b2a05945d98b7918d20da40408ef51ae205bc187928120460ba429a8237179a1e3421c82f102cf07c41dc82d882cb00743d38c5b0ace2ebc6298b751ae2201c1e14153a72622a453a8d9d003a3c1499383b9028317641d8412d82ba0c0208ec1dd0f15042614b829900e904161fd872080cb1b1418040038692000c19d880f017d00d61ad806c80070d4c03280350d860cec05f861b000500363d480668007019c0698197098200d436183530482020406b806701a6202c40480e9010a200c0018a2100921d642c2896f145e26ac4e8896d13c219d441f80dd2b2e16dc08286cd0d920424006800f09de111c32d87e30f3a059c15a81da821311bc03280dd08fe26cc03080e702fa01ea082c5850caa07642778108814f03a404286750b0a019c06e809d0316051c84880a7034627f44b6810503b2278426085b7021311fc0b38612820b062c059809d02120472053d0912b2d02263c3878514be290c2988899061a01bc0bf821303c20ed201ac80306a60194120803503220ddc04480d700ce1d640d38085050e097405383d311460b6c1618075041a4fac102836504b609cc05d83ef07522af40d28a7509c60b5205dc78710e60df41d840a786a60194120803503220ddc06b808500ce0a1c12e80891f3201ec11e81a701d202fc05380d5061610041ba834f149246140c98117022a0d9439e801905da055425b83071d3211b2053c75901ba029c53a8abd1e363f4c1fd83ad0e421d0c4e682ff02420f1c0738a6914d625ec85a896f14620c9442681d11cdd029e34488111026201c06e8d551b3a291409082ff07161a543f589df014e2af478d8fd307f61d0a053c22901ba29dc53d8a231422379c3e484c9098e13142de87290e62039436b819c81130d4c0328241006a06441bb81a700ce021406b86d3011203540538759194a29d417e899314ee25bc85a8ecf07ea03a406e80d31016202405d8f75072a09a413587eb0ec60e8c0a0868b02ca041205dc3f510060ee445182db058601d4106820504b60e6c0b483a312721fac05d8229238d041636a856b24b50226369835300ca090401a819106ee035c0d380a7010a019c40188a5050e09742ea8337047a1d6407480dd01a6202c40480890b12161c0b68fa314ee29d453d897b1446264c5168a1106ce01ec082826b0fc608b41f783f907ee073c2a18de7043604b40a988731f3603c2116c25d06e60e5416083650772056475b88a2839f0eb402989cd2b9905b63ac86c50dae1b540b68abd14ea264c516836d06e505b636a86d70eb203741f783f70f8a1ecc1d68053138e26ec1358e6f145e25ec51187a90952379c10d81cf0c0e371c03d40898eb225bc4ee90b1145e29dc51086c50dae1b5455e8efd0f8a0eb404489c70faa26ec4ac822d0f52379c24d84a902da111cacb437781ae019c1bb8084815b09741858cc71e420df478c80ad06ca49d40d284b51ec10c9e916889f058648ba16fc7671fd50a1e04e818b285500d601a80a6844f089caa640eb8ed2377a01ac35300ca03a4401803507a6228c33982cb01a61b2c0338191044602cc075806c806b019c14386d306a601944528241100600d412c835f11461af41f183e51ace0f9c21384330222124c2e88359058a01b403d825901ae2124369903705be3934180828501921b1443b8fa31eb229dc06a8ecf064d00d607486cb01ae21243ac82870da6090406e88031146034ca1483b910162024858803514e90c9e1fa835b08ee336c10d809d05ae0d92143c6d306a6035c033806d01d20b2c3658f65050e019419386731116229406e8fa314f628440888223016603ec07590e5127a0e821bcc2db06f10e9e2cb862d0922002467b8b13064e1364039830e874b0bc4369802501a9) (ReplayFast.packedGroup 6 0x459220bc60b121510569c9949e8827071401a888b1d5a2f2c5bb8bb105e2252c2268edd0b3a0a44204c23310590a96152830102b600620b0c3e3060a23c40b08e0c86b71efc766421fa7ce2f7a02bc057043e229c96e420184ba0c1c1808f61271107ee0fd809f87a6102404f835b04e107ee1e982db058632ac03a827705d608040fd440987a6228c04f817d04f20a343f783110bb23dfa202cb790c4a30fa201d3ef0d96100a02acbcd187e2f941fa8054880714545ee40a5a92602921fec16d10f50f9e1f1919e87bf1f045ca907717050f762c28fe287b3203c02f43d79f6e01b21e7c54d0fbd0f263ba83c8806f1b3401b872a879324a43a1810f07a90f06783857513b90ede31e8bbe876b1b2c2c28a5314a2296c17d8d5513a6352c4298a11020216d432a82bf0c9a112420e43b3977e185c5e243ab8ce635aa080c687020102d62c28d55016902b612e8cf30616331c3b3819302ba02b4096836508264a0a056c327113202b205ac9d30b6e02d40ec43a98586076a0e2c1c5152d06be0d78aaa8727436c16d82c320720e4a193d22d064e0b6c6d843a38b0a1a0489242b982b60ae4180413597c204d45d743a18f4e021e6058087175d02c660780b117650e769c988ab14ee378c1cdc87b0366187c11781be872b09741548cc7032617da0f3c51703cd0dce2bc848f06e50e2e6df806c86fb146c34b437784ba0aa42fa4355810a02742c1812306a90dce13a853686db373403e435d82aa01d21adc1551e850d568b3806c825b09c4096435386164ab41aa435195f6359417e434981f621ea00fc0dd0006035c41f801e864b172c35a872485df02ac81b82ef0b950c7e0aa8db0861f0c3c5509020863b165c2d44309a1e60c22187cc691542308217fcb6713ee2f6217ecf1d11521b2c60c42ef818a205c18042d99d920dfc13d41e185da078216ac27501890b062bf85f6856b18b412d42ad8f96000c06e87dd0a9e1f7a155c0850b0a1f2c00180dd12d625bc8db8a3113fa0fe43ef801f0d021872153c0d506ba1b4a0ccc0e923da1b0a02acd8104b20b2c02a8d67115a22ac362830704ea4e4a02ac8ad1b021b1402a417b9346066460f40558596228c12c8301060e522c04f8fcf04f205ec02a92dc854b0a34183401b80da035401a801b00f50a7e13a87fe812b083c20c8094850f19fc68f40118022329a133c007239105264f08d551c5234ec506814884b716ac065424984ea5052120ce2912de54bc2dd41fb83f643cc11b41fb90e61dac0ae83b482ef13bc00187df13c2161406e86d304d6098c30e800503f61b342db801f0e3e0ef40bb423784ee4e342ec82cf28a108ce345868707961bd44ce422d85d60f3c13b82ac833b462c7e984c3115100d60ce8455006a01ea111cdb107ce046210dc6db0cfe3f0a109c07502aa0c02102c28d03c30acc183408b94a2352c36586790115076e13a8306836b0f9c380419d88aa03520bec155018905963d587a701e904e614782591b8904be065812f009e04e431b84dc827300cc3bc887b14a2352c8718c5b18aa4b3c84e412f8322032e2488eef0a3a054c09c8deb044600cc09780d902ca0cf46458789100636c40f88f95019605f406b806701a601ec04e818b0eb220fc2fd86c3285229dc53a897b1ade28b43ee84e315ee0c8c24d886d0bc105f60658139044604bc0b284910f1207c464580d902a63bbc6f581b1006621ec529833f06460bbc43b40cb8922059464580cb1912059e1b485768197054c09c8223025e12440b28c8b206e0cf44018eef0b9637ac06b806701a601ec036809d01d21d6441f835b01aa17ec4ad86c3036a4f7453b8a751bc628b43ee84e3019603120b2c139044604bc777851d10e61d9c2b48f95278236c444e88a302ca059c03d806d06b603542138f5882cf0d5c22a8427069d059609c82230a3a04bc3b38f951b62228c1dc84910f1a07c4777856901b2054c6f5803302ca0c740d841658272088c28e812f0ece3e546d88eef0ad2054c6f5849101ae034c03d818b079225dc6a58ead0c361b0a09cc1530a3a3bbc0b3813902ca3714097839d018240dc9c9817d0e9e21cc3b393c1033a076c06b800300ce02fc04e80e9039e19e49ee94870189076e060887b14a2352c0d4d429259e1e9c4d1419d86ae06740b6845514a20d3c6a583ef291506761ab80bf00f601b407481cf06b619e406a80c506020d3c2ad8a6682fb054c0b38165025e40dc09c8eef1b8a03041ce8491067a40cc41c8529111250a400e8a7714ea378c6ce888f033a05b40be419d90f605f607486790189059677781a923ba054c0b38139040a3bbc0d484ad01b214744398767018e07840be91f504ce0a7c1558803076a06740b38c6718aa2ecc0b29312833b05f40a98167027208140ce932482fb054c0b38139040a124457d817d10f6099c0ed419d82a6059c09c8205051e06c43d3819c840b19cc06b80d3017e1b0c04e81cf1f861b6c14741e186ae14743b38eef035212b49e080c710e6054c26e867302ce11541a882330492457440180631fba0ed40f08a5302da3b9c3d3804283c3367418f888f176d05b60d88e5b02da2dd20d4c67302ce04e40a984910bfe18dc06081cf02fa099c0ed81a910f5076e0608a511a96151ca1441a9836205b40af417d8ce603040e780d11006126403182a502fa)))) (q (q (q (ReplayFast.packedGroup 6 0x824108805504e20de403580c50602156c385809714ce52ca02ac0110012008c98780f712b6017c16e8211041203641b7836706060f640248055217a1b2c02b88a90f8229dc5c48e2922f1015e420953a80ab0f8c41287651f9e47ac1f585270619008e1ec801100be008c088805500ae07dc03cc95b0616091c0aa815b1b624af41bc82cf059a09bc139801902ba12c416f4057804609ea028c3d312b60c2c123815514be36c4719402380a20f64004801100be4e4c95a8023037206c40fb82f3036608bc1b4924f089a0e745298a5107760ef41c383f907ee0cfc5168d4b1dba34ac89487c70f66074c3d38e9718a5015602883d9191e2c8c3d38a77036246945ba402386ea0f4c200895b0616091c7bc81592a363ec41418701004608c40a694d50236355a028c3d90012004402f805500f2011c08887b8808f01e43b28375008e338410683790469011e412835f0eca014402b8fcf06f20b6c1619527041a4cf424a80470ff25054802856313e2069202bcd6707ca10cc14f827512664464127405580be20941ec80090092004419b8055014a044443d82eb14a21b2c6a582bf115a1e9c28986751815015602f8765104a004495a8ce10f0a08342478485036a1c047e7817f030a256c0ac91190e260c22004c05f07d21adc008805f07b2015c1658055014a4e4c02e86c5115229dc6f18349092200240fc405d8596096418090370ba2122c11d80f10efa21da02ac05f0d6e015202bc6b700be0f6402e804f00ae12440fc8597043d015e02e80a500ae1b2c35b83d901f621ec5288d4b1d5a477a02ec0570d961adc02f83d901964e4c07d88a914ee378c0b6834880af1adc02f83d9217a015606592b48023017c1ec8011179a30fc5bc840506c60154607887b14a2352c02b805d176606740b08414833b0f8c6a584030b0a19d4182823e80bb0f6461f836310f629446a58c5d1fa6296c5088cad14a628b419f8d55181e2b0c02f877109123d3c126805d2726329202ec29101ca3edc44582331cbe43fc23985bd10d2161c390872d075a266c5198763139a0f2c0e884f100ba208c3f0405780aa00441ec8405179a2de41b1887b14a232b4529833f1aaa303c61f805f0f9605ec5d983e300ae3f3c5cb8673076a0e4c5f280db18a905ee07284891e9e0ee417740ab8ce6178a02ac05f07d200441ec805f187e2de43998bb31fee29446a58055015609641658c4f063d02ae5bc8bb31fee29446a5804b8e662c8a008c05f07b2012c81580ab009221ec5288d4b033a00440bd816107be479a0b0c3e30e1e0584182842b076203dc0aa943b1b620de495e4011833a02ac02f8011072607aa008c05f033a1d9441283d901560124025902b10f629446a583190d96360445487a707de20f400893b4833b0f640558049009640ac43d8a5b142229446568d4b14a60cfc088819d06320c9418a86d12b690c5618c83d901560124025902b10f6294c19f8a511a9632b452d8a110222067419286c5062a017c12e91e7064e0c7c339889713b22644024902b10f6294c19f8d55191a262c90143259d5a104c606431987b2012c85e4315833a0f640558049009642f4815887b14a2352c36587c11d5a2e520cec04b01560f64088805f104a0674024902b10f6294c19f831906f20b0c3a682378eca08dc146831486333f3c04f83b909a50bbe7e781f10ce6178c548419d80be2094055804b07b20444024902b10f629446a582eb0d9622a467a819d1f790bae1ec804916e22eac6038bdd01ca16141d592bc8157017c1f4804b2056017c1ec86b705d62bec0fc887b1a9a02aa0fcc12f036102ae17586b707b22bec025902b10f602ac5288d3b03f2096416582ef0b9907e617e81f910823abc5e589f7183d0bae025805f05d60b2c0f7827a85d7165c35b804b009e40ac02f83d902f629dc6f183490922087e316832482f72c8c85e404b80be012c1f1832d2569015e1f38e5907c64a94107873306324502025c23d00be1dc41ec888b006a012c57d81c500ae087c43d8a5314a2355419f8a2d1a960bac20c86cb0da21b5c36a8c7120ae307c5b68c0302f60fec83b884101ca12247a78721075a0a444a789cd046607fc2de876103a251c43f142eb95f600d443d8a53067e35540e28bc516e207e45d58c191b76301c1a880e509123d3c898912b05220df210fc05707b2012c57d803500be032c43d8a511a960d6a02bc3d900962bec01a805f07521ccc43d8a511a9634ec17581fb00ae087a175c6cb07ba1e9c10b4235836a3f3a025c03500be0f6411a83a92726012c024887b14a2352c59184190d8a03ac3d38bc9194a2f82075c25d063e03ac106837884770c1c45185251acd03ae12e83d3064e0c7c44b837901d60bac9f5823b017610ac235431f87a60c0418f88a2883300d443d8a5b142229446568d4b14a60cfc20c404b80be012c95a4419a7de40342098790846b00d402f83d9075208d4024887b14a60cfc20c87a7036633845e48b7501ca07c46fd441994a2352c5cf8ba5223a329420c4235809608d220cc19d03f62e821d4c3d90371091e2008f7e80f30f4c200895b06163e847ef8f7f04fa01e40ad815502ba09c400c8cab00ea1dac3fc85630751067630b8a511a96294c36580b58cea3f4c0ce824701690e4e1e983050726027c16d82c300ea09dc7ef90fd0856) (ReplayFast.packedGroup 6 0x35c0d3802300ce0044004880f0eb203540c582a721623e64178807a80470024033800900be0d9c03d8041034e035c01e80850ee2004404e875900461b6c02288d507b61b4c17982aa808b1b6c45280d301d206643d486751195008e004805f06ce01ec02081a70022027401e80850b06203c0c58023215a1b4a020c00900ce017c6d580110012062c01e8085013a010406a804507150106452805f1b56004401e90910012062c07480850ee20274069836700f6011c33a908d0082232a025c00907c60462022c01121220024042818b01d2027406989ef1ade29dc6ff86d3016a07ea015c1c708161102008c00901a600441f1805f065a0682008c3d9001201ec06980e900220204464805500a20354033800301ae0bc43ac883f00be186c2fd8085023219cc2c28d6707a625bc4b6850d13fa28bc0bb900a8023017c004801100f6011401e80850012035c03387590d7a0dd43b8823d0d86069c00180e901a60374036802b0da60bcc4f487a90166012c53b8a7514f225ec4b78a2d147e38ac135826904c61fac4a7897103fe0b846e3868f10cd012e12e8cf31f4622ac36283ef29aa1d9c259848510ee17f43c4846d04ae045c1a5855105da0a1426d801904960b5a022c05f00121b0c00881a701ae000c03d8035007a00240338759010a03541788771047a1b0c06980dd00da011436983f520ee11dc53b8a75045225ec4b78a2d0fd63d3c715894f0721011600480e90d86019c3ac808501aa0bc403689e90092034c06e888b070a03ac36283651d5a0abc53b8a7514f625ec5168a111e9e1224715859d0512102201ec00900be034c02581a080570dd41e9840112b60c2c52491851efe3de4a8d8282802300f43b28825001200ac02281130022022495e40458e6600f68da802b80121b0c074807b01a61adc01580671086017c00480850d8601b402383811f6d00ae00486b7010a1b0c074807b01a60354033884300be002c00886d3221a29dc714897b010a01b4024817a80171b2c4548a771c520f5a004c0570012203c8da400980ae002401581e507c64254464808100160c340378189030a37b4987835700ba0b1c01e81950142294469d87c10089017601580570012232484a81e50102002c186818503124c3c1f1806f1bda343c028839710ea01ac43b805d1cb2116c2428093058217e43838e4080d721cc3bf936a80bb0ca4015400b80ae002401588c9001646d202bc00900560794687837b00ae017410c807480bb002401590951192343c1bd81e3081e104400c840707c60fac0c48873254a547c7b98b33242622ea02bcd0f04424252015c00900be015c015806b00ba0b1a035c80f1192103411c88bd148e4a5202ec0090362017c40780570ef200ac57d887b14b628445288d3b195a294c6aa861b0bf619cc3b88081012e323c4ec83a321fe3edc01e805d0d8e1182015c057058e002446481b100ae1de402f85fb101e186c015840d1d1e05440b787050e0e012475b82c910f610fc52983b91ace018c19f8531140e082c0c98ff910ed00ae00488c90362015c3bc805f0bf619cc407861b0ee2020404b819513b2020c30b85850056039c07280df10f6294c5288a5b1aaa32b469d8a1100d61b1402e803c80d7020451d80510baa22fc1f7806a80bb185c51d85850b6a1efc080805c80af002402f85fb0ce6203c30d81b100aa015c03c8bcd187e308460789a3286501e6004805f0bf6203c02a80970c36229402b88fb15f600d433987710362020443d8a5314a2296c6aa8cad1a76284464780790d8e408204bc8c922d2101c19c40798e5215bc3df8a3b1fce3edc1d185b521fe323402ec72b006e13ac0e082bb1286251449389af0f2e043a02bc00900be203c02a85fb0ce6186c0d888c90102014402e8057179a30fc62e8c55181e0bc43ac858507fe2de202ec80f0c36012202bc009119201442ea805f101e015401a85fb0ce6186c0d8808110f6294c5288a5b00ae0cfc6568a11226622fc45d81fd07de33548b48d2b0a72017403588690b0a0eda035cd5513ba3f9c7db85b521fe112c27680370682075c1e4405d978a30ec61e87590c79015e00488c900be203c02a85fb02de103c19c82e90d8a0144339861b0102015c2c281b280af296c5088a5300ae1cac0dd843f07720e8202bcc3b148a30f202ace8f1192103445e856300aa4a5442e82e92542207421d405591920dd42068e8f117a158c7a58e7724263ffc38581ab03c60d3c7ac843d053a1ffc2938d6680a339b44f1816f2361012e39980ca801300246be402387a610044ad830b02aa091c6d892bd06f2083413980ba8023209404f8379058608da004c05f07b200440048c3f00460f8c1b382dd06de08241088181009609c41bc83e900d63f3c62a831b25c242c462e404b80122de402f801100460d9c5cb836b261e03641ec8c3f01060fa460740238012004402f8023009601549fe807900a10156004804b181e008c1ec8c3f16f22ecc7fb8a511a96294c516833f06d22b0c008805f06ea011c0c08c5d272602c476e88ab11520a444d186d518aa02b43ac8be51cd60e1c74b87b28097008c1ec8009187e2de45d98ff714a2352c008805f0e66313c02e402387b2002461f8b7917663fdc5288d4b14a6355402f8fb70096303a004c01100be0f64004802306ce4c3c16e836f01ee)) (q (ReplayFast.packedGroup 6 0x5a05dc445094a043427286c501fa04b411894e480032ecc561887b14a601dc0408c691b3a2de402f8771179a0bc407887ad10f6294c19f8f4f14a2352c6568983065e0bc46ce812101ca296c6f88a59144a02ec69c884f0a92000443485890b0e1e74114875703fd000643d8a531b3a04840728d551da616e44ee86910002190a05dc7170e5a251c47f85c1230102ae12e837508025354058876705da078425b80ab08d901165d980a710f6294c0038be514a234ec02f8055008a31a404088cf063a30842c580130542011e31b825a80270a8c009404596f2029c43d8a511a76352c5d98a53000e017c62a80bb18422b0407d8045008e214455240fb80aa034612c828f1b8a4ad205dc05f00aa18ac0bd40a798aa029c87140b58dca0fe445640a780be17fc5bc81bf0c4e096c5fd405580aa0172049d199004901562d181b9016a06c4040805508aa19e405d80a70066071443d8a5314a2296c6ce89d3000e34ec5088fd90e463ebc40c86f5127e024c81040a7817602d404081b100aa115402f80d101f621ec5ba80a714a6200c4038d5518a63edc3b28c0b067a4ad207dc7a7017503460c080b4817702d404081b100aa115402f8c5515862f340c28b7910f6294c52880771a7627dc61087ad02d102d60d880c100aa02d40dc8455006621ec52d8a1114a234ec6568d4b14a636740e28fd901761c8c89487a717922dd4967918b1fa620b43468e68817700cc0e28c55179a2de44d18c211e360bc40838fd31d7e068c1308344816b06e4060805508aa02d40bf887b14a629446ce8d4b1fb202ec39191290f4e2f248c58fd314ae39a205dc05508aa05fc43d8a531b3a3f6452d8a1114a2352c0e2805f18aa2f341978f1b05e202ec7e98c5d0e8603c434a868d111e1464793825d01a103c61e288910526164a068c50d0d1a48c444788030a3208b439480750d8a055407d405580aa168a052d225150d024e47a8a9d21460fb202ac1b102ce01540dc408f86ea2924012840d016205bc9344055814a01540d880810cf20344019887b14a636740038faf1cf6224c40183b9011e024c5f0408fa1d2023c470409380be024c96a81ed2569034602f837500aa10340d884d729ae1d9c068815f14a6001c6638be081a31e9c052c05f00aa10341ba91850362020461f8ac3030a19e443d8a531b3a01dc9d88791004a0c2c07c8a8680ab06c4060805502220b1c06881b9014a00cc43d8a511a960cdc0bc805f02ca04d460e92cf02e9034606881b881df09740ed40d180aa0b1c052805f02220224060833702ca04d45ba815f0c4a03c406883b91cca299434488030152302a02ac1670182015407781b9006621ec5288d4b020a0cdc0bc805f0f4e30749678be102eb2ae40ba9429107a05dc7de40ef81820154647805500be0cdc3d38b7502be189408280f103122f8202ac05f066e30fc5bc84051fee04140788a5117ca352c0c489a318424b74a1480ef057e22a40ba851304e201547de86730731062620080b104ba535c14582ed0ece12dc0ac8af706e1061657d86170c4205a20c0c1b100be17fc30b862102d24ad412d8fe682d32fec0b48c0e82ff017c2ff86170f2205ee12d92b4816b322402e80c1016a32645ee8267178902d601a80b5020a341205ac0c1006a017c2ff86170c4205ec12d80b517a905ee1d981b71f7a099a0bccafb06a203c464c41778eca1004185883504ee01ac41382e7092609d4291853680d70d74a46405d80ba1e9c0354173a926087403d40eba9be03aa0b6c76706b20c049e0855b14ce3d620b0c8490eb242d4737826b0ec5056e25984b514ce535a049c09317ae2d9c2c28ed282b312cc7f541518cfe3b4a0a6c97b1bc60c8c1984141939e22a203bcd5500ee279a03ecea900f900c633f803100d9046e2c2867f0c0a0c4c03e836d1ae6294c0fa8d9a82330bc4113410f8b061d646aa8a2d148a2c5c6d187dd05ea0bdc28d8449005d042e6ce8a2d111e1f743398388820b001c6b44101851e18ac154820081f7069413c828d0622050205dca5314a236746a58fd906c2042c05d865e81e329446a580f0815310041858597198e33cc14d8767032604b41cc80a91f520d92078cd810d9619e419940b5800e294c43d81bd0c4230045fb80b5177903ae5318894807700ec20080b1096e535a073c4011ded0346200830b24f60ebc7bc8173087d02fe42591890e4102ee7e98629115222ac36a8104816b001c4c282670f2a46b2058c30b21d207cc76b40038006073a056c00306990076001801c804b000c01240138006004a053c003078502460018090813f000c0bc40978006427a049c00327e9022600180d08107000c5e8407f800602fa03cc00316f901ae0018c6680bb000c62c4051851e0174152827904ea09f4028405d84b20a3c18340578cf201fa02aca511a960cdc289867305aa5232028c31123d100ee315830b03e600ea025cd3b195a40bc4538ef2808f105c550403b8076395a022c6db117101062c283c0807b000c17983a480470f1c34980e708a50046154825d0bed002604e858b01d2021484890c2800700240c880110012034c04e805f0ee2008c3618081101e186c2fd8223009604642c58055012e359c1e9850d0a4e14c4369825100ce000c06b8759107e0f3c13180a68047017c0088009013a00f404285830082) (ReplayFast.packedGroup 6 0x462026c09d010201fc777833d00da024c40180d524c646f2022c00100ce034c02287ab0f5203d40a980b2808b00042cb806701a600ec896402d80be008c040800100fe03a433c806700f61b4c08f82f3000e04ac53489ef03e200b404e858b159225bc059874f1bd100b6000807f00460204074867900f61b4c02880d900be019c06980a3032d008e00086c301a601ec06e807f0286019c4218097010a00b404e8583009a1b4c011908d04361b6c33f8a7501ae050404f89d30eca200c40c881b078e1954020865f09c603544e2941505e214e478384f2804700040698067032e000403d80d30d86025c042802d009a050c022807f00d60cec06b807700ce1d6404e858301ba01fc1788023148a051c89d90b114ea29a434886e50dc602fc391865e80ef000406b807f06761304042809d0b06034c03388430ee21c5403d80dd00da048c0878d7313de28f453a83551156242c15882b710ce024471583c7078a28bc71481e680d7000403d80d30d86025c042802d009a1b4c0338143008a00640b24053a46201ac13b80e680430a5c029401980ee0424029923100ea07240aa818d1e86426401080c91e320062029c82706e5013604e806701ba01fc1798007077e29d405a8efd12aa16c4534897b028e0c843ad875d01be014a016c00101a6019c0168164808301fc33f86c31152027c53a83b913a649ec09f81d8805b02a40008097010a034c0338143008a01ec03f806d00820cec06b81970eb2039411e85d50d86210c38a80dd00fe02ac01680d504ba0aa4178810b004602c44be8985144228f453a83c5020622a4373853f0a9205ac4778de712e21a4411487eb22750106042806d00ee01040cb802d8b0a039411e86c310861c5406e807f098202ac06a82f1004600b436f86e101621c5c3968743128e23fc05381c3009a29a453187f111be03fc09940b184560fec23b40ab816210040ef848529ad010612e82a9021203bc109402d80fe19fc2c280230d86210c06e88a9013e050453b8a75078a20644bd896f0d5e00b43ed80408153000404b80850d86034c033884300f601fc08986d3000e099c53a80d5115222ac1ba86c507de01b4a6a918501ca43bc02881570ce619fc19d8279060d025e000806701a6059402280878002050c0698067008e065a03bc8290459012e04e807f0d121b0c069807b009613040a7405781ca1a24449845314d221b47148182808b00040698067008a059202ac5970002034c42180e900fe0c2c20080bb06760cac3d480a9016633cca44920d0c5a0992022c0010d86034c033884300be1dc4074807b00fe011404e818b0f523a4c0598a75000e1b4c0258085025e3bbc3b2833d1006409419583d102aa0b8c0be8301051a1fbc87d86ce80971a244654045847a0004033805f01d21b0c03d807f008a0214344806d0092039402886d3009603540c48fb70b0a015c4f0404b8002034c03387a900fe01ec074868901ca0bc422983c500461b0c06980671086017c3b880dd009620641038f0328fa29a436b86d507f638a4511814d075a060c87f86431376176c46d879c80971a54357804b136229dc71482410b7a161c23f405185e61f32025cfd323163c6c3a140458002034c033805f00770ad40cb40299f5e223c33f8c06804f18c40ad85f48003017403b822500010096318815b06ed004e1518024800306c400085a100ee015402f801300024924023803a802700042d080550002017c03b802917920bc405585670026307404b8045010e1b94371804b00a239a440d83c5004d02ae0118c0b02724922028c05f06260344605404ba3160fec53b8ecf1bc639c42eb887a808b0bc42b38c1d2726211c4228b75008604c45298a511b3a0cfc6a58cad00961c8c0708f6b19b6126c73483ef06260114605831104f22bda014c0010b42015402f809700ee159c1858401008a004c60e8001010e1b1437286e30156010c1fe8a531b3a1c8c0148121078e302c7e5825900a2314a055c40106161434189923100d6302c073820d29120a3c1398343025900a611e8567061610040228c1d15761c5437a8695128e25cc4eb81c324921efc014857316ea010c0988a5914a2296c51f8d4b1be205ac09e813b10ce039407e880318163d6419e408780be01f492480471815011641e93931f8e177c3b28271106a006413b81088027000403b926b00aa00040098077249218c402f825b0077302c0558b74802f101c457401380021684009807717920bc40408c5b1576025c02f800100aa1c5411e804516ea021c605861f01ca0f1c9278a5314a2296c6ce8d4b1be2029c47e8945002e04f43df804c8027025c02f800100aa01dc5ba80130156302c01d85a0815716140a8401396ea004c62d8abb0e2a0114605924f0c3e03945298a5114b635546ce8d4b1be202ac09080a71726251400b826d026e2fdc07e8631002102ee1858597150d029e391820702421a5204bc1b10002168402f80010f4e2f8404b82f3000e294c43d85ff2492096c04340778f4e000200cc2b9040a0062022c62b0b2e0a3c6e283950201000662a90e317661c4411e80a715862ecc62a80550e2a017c43d877114a6294452d8d551b3a001c6a58d3b1be22f945bc80450f22039403b8121010231a400080ab18424b846d18313162e19cc05d87ad08fe24044d9813d1292))) (q (q (ReplayFast.packedGroup 6 0x4e4c01388030a5200d436288a914ee06cc6f1807d0486308201ac001035a03dc09191ab0249009e2bc848f052e14dc14082c5097e4d7c00dc6fd00010036000813905b100160038d0515f621ec5288a5b1bc6352c6f892dd07ea006c00682fd1932022c8638004803731c49f8400d8002001c57d887b14a2352c044805f06de007c1c181a90eca409400c82750ff233dc9309005200614c497281ac801306bc55340079a0a017c00392b5006206cc33f8009001a0e6c5298a51005e36746a58cad194a46b444788610f2a3152006c0010c620dbc89b90ef071a49cc00981930bf1002602f92b5006206cc0038d05004e06e40578a76800f1754682805f256a00c4003801b0e2a0024528839a801300248fc800c803700040d992b503720124841868914a6294452d8e6505f635546ce8d4b14220ee448c8473065a16c416340078002017c018836f000e012489b808910f6007c5288d4b003500c600081e90942028a017ca9b04be2f32013c089004e0fbc01683f527e21b2c5e2402d80020c0c1b7801f070601cc3038d79022e45ec0e5820f1519009e4558d811931009660591c12a21008e0938074803f00041b7830300de0f849b895b71bd9006e000836f060609741c1801929160fbc1a78193022a0b140ac401980e61d94812827523d5005e00081ef0a6a0e9a002c00300090056000837b041e0cd407990250129004e7968000801f2f04004c3f505f2352c6568009200d00365f08bc907ea0be46a58cad084200268898ddb0011002e00189f302e2279a004c7bb0dcd001e000825d0c620e349398376800b19e41cf4003862e0006001800d006a0004069807b00fe019c004800701020a8c009833b01ae00f43698759107e0efc005809d0b161ea4a6f886f12de26ac1e780b314c62664517826304d6225480580050ce619fc342893b010a007c15686370922174c0cf80d90185002e006803500062cb4003c00100ce034c0cb800100da01ec001800d02e603d40058087010a048c04e806701a61b0c42180090ee200d419b84c1000e1b4c03b80190db60102003c067013a160c6b9884301ba01fc17980072b7e27bc53a869113da22ac2d887c514d226bc71481472a5e2c5a005c001001a05cc07a806701a61b0c4218009032e003401a80010d86000c1ab807b00fe02ac02380250da6021433f83bf013e3b1436283ef004e461487740098002050a001c00101d20034069807b01ba01fc0338003010219e402f8771001602740c58553001e0214848800913c235540a48d3b141a2a74094872a8013021404e858b01d201fc00480072b4a27bc50680b6801f017c000800300ce03a403f80810cf2002c04e858b006e1d9406985530166062c006807b00da05cc01980f5067a013440186d324c624ac4f781291539002e00180010016021400080e900fe020433c800d006a01ec03681731f6e03d4714808f14d2047a005c00100ce034c0cb8001001a017c15a817301e9000e000806701d2034c361814310861e7c0018085001602740c5804b1d25002e0008003010a034c361884300f6002c00781968017002c074400f800203a403f8003010a1a2406986c31086003401a835700f6037412e800f0da6044c08f82f3000e0efc0ad8a6914d6283453a809f1d8a01b40248e291462207c77e8f1b0d8a0fbc3e290ff0e5a49d4a6a89c702b2058413c80d6801f003401a800102e6062407a40038002034c361884301d201fc00787a90166124400a867906560d1c0014015800201fc03d86c3013a3a4c53a80070da6003401a812f0eca014c413833c801f000406986c3001a00d402a803b02250036000806700460204069807b00fe017c0078017013a162c00a801301aa1eac07a800d0166011c00d867f0109006e04282f1013a01b40918da3020e27846568d3b0cfa25b200ac02301020004033805f001e005c04e858b01a601ec03f86d3077e005419d80d70eb20b94a6f87a901b2298c4bb80b3112a343433f81f10ea6021200ac0010da6019c0078015010a000403d82f300fe0efc0118017013a00c404040158002008c00782a301aa01fc03d800713de26141df82f30102019c02f8017013a162c06e806d020e005466d811907aa3ca41f980f50452011c42b8f670165005e040800100f601fc00b86d90da60cec06b83bf0eb2006c04285850cfe03aa00dc8cf0639003e02f87710002019c011808101a601ec06e807f01d219e40168085008a0e1400d809d031642442a9800913c205244d490ab00ae23d406a83b925090026848818b013a02142c2807f01d219e406e8eff00124cc487f800f24c62cfc4f78a0d0a22066c224914505ea00ba007c819103601844d9847f001e04344b08038806f01ec035807e8037000403380d302ca01140118081000200b4042858500fe03a433c805f0ee2019c069807b047a023c06a82f100da012400d89e900ae397c3ae83c513c2355432181ff195a283407f894f006e28ec1ea8720808b0004016808500fe03a403d86d3077e015c036402d80460204000807f01d219e402f806700f600b4022809d0b160144035c33b01ae00f43ec405180be00040698023010201fc074867900ce00b4022809d0aa602cc248840700f61d9402680f500da014406a8093019a03e4067827f1f42484c1e88353204a0472028c9f71d8e) (ReplayFast.packedGroup 6 0x51f404e83ef004a064c02181908003008c00f80470c6e00bc027800100e615e40e686ab0172003c1328465002e4044a3780488013001402b806702861d940218164800f001402b800300ce1b0c0a18139010a002c04e8583000e035c00480d500221b4c01581648023007402b875910861a0c8864009800a015c0a1800300ce059401181390056004c01f8043001200e401a80f7052e05b2003c057000a019c0a180070005002e09c8631055200ec0058013001a00c4008400b82ca015a003c021006e012c0b2400380ae007400280670d86210c0a180e900060cac401833b0eca002a001c005003a014402b80e900ce1b0c421800701aa00540428689003200a404e818b21223a4c0018f051e0629ec7148d6f2256206c5088dbf0579006602b801d000a210c19d80d70eb2014c3698019003500a602b801d000a09740748015010a1a2400380d500ce1b0c4218143005a3c0ca3e86c507de0fd43698041005100b602b800502861d9403388030017002c0b2401580ae001400380d501d2019c3618843028601b4016809d031600cc749810714ee3b3c6b785e510da089c07a8015019500b60028143056a0642003c057000a0074028808901d2050c03386c3108601640428689000e02740c59091013e000c1dc8e2929ba0132003c005003a03a40428689005a001c1f7833b28f9016600280570286019c022816480af00140694055850e021200dc005003a006c04286891d8251f453583ef146246fc1d74053800a014400e8759010a1a24760947d14d6298c5188d4b0fbe3c6c135838f0f8a213489d405181ba001602f80050056168a020c76504ea209c1248b2f034a13d40ae4029a462006c01483af02aa52a2007c5970c560104007400380060512000c38300010136092800080970cb40004049946a0002022c37f0001010e0ea800080833ac4000403fa6d2000201ec14b000100ee7cb800080734b640004037a496000201ad1a3000100c68bd8000805f40c4000402b9f320002014cdd50001009e02c8000804b35e4000402386de000200fc3030001006e182800080330f34000401784120002009c20f000100361bd8000800b00140098005001a063c3d38068801b0004006800506ae0c0c02c801708fa017a00bc00106fe017a006c005001a004e2d08b7906d62e5a007c5970c563b7a006c00f000a005c006805f256a00041078357065a38ec00991a31d3a261c21b83b924961d9c3b2928d091e15e4063939301b2006c401852900c6031472a81410bfe1b14a37400d8002005c002818f1fd20032007c0c1000a0d5c00b8013001e003495a8001041e0cb421b924b10e21d94946848f2726006c40185290a6a0cac1ac4017a56a000418180c1000a0d5c02f95b706fe083c0ea83b9249645ec68d848f20ba006c1f78803291629d46ce88910039004e041836300f1003e5e2836316e1003602d8363007d0026000827104063a72002c05d256a002400280ed0002003c006805f0f4e06cc3e08b7518a62e4c30f880723560cb2007c001000a0024006805f001e020462a8be5181e06fc33f8585179a0be43d78b97041e0dec21b874f251a25b406c886a801f0004467830306de10341688059003e0954046917b07062864015820f03ba123c8e9809b05a612fc39f88c0801b4ad402f8009008e1684000805f1fd23152004c00900b9002e6de800080134ad4000805f000a0204004804910f6294c5288a5b1aaa36744e98d3b1be200a4994800b187630fc5ee8b71180e27041f88819100e161407189f313ce271435783b901b209140928d630781002e6ce8d5509821dc404086791a8e0a540058a03001a003c40c86af13621e9c6aa8bc918160be42c285b5089611fa007cd5518aa303c5e685850b6a0be45228456801b0004040836f05a2016404680fd001900260dc805f0026294c002800f0011004e43d803115f500260008005010219e46ce89d31f5e351c401829504a60e9c57d887b14a2296c6568d3b1be2284400493291406004c40c8a3b0d2a005c2c586c7252623d405e8655042e113c3ae88e2802f2f0447382148027268c6108bcd11722de2007c00101020c0c1b7805906fe40c407e8383002e2bec43d8a5314a2367469d8faf232a0294056400b953e2f945eb8207001500360008d47153a0ee46018163024900265dd82ff17b90016002805c800f09743b28012800b35f4000805f1a0a001c0068005001221ec0218fe902450026528802f1a960fd41874005801a00140038d0500be003c0048f8710f500265298d550012097c62a8c210236303a007c00106de0c0c818838300e6124c16c80b9008e18dc287400d800a1c540038d0500be0034068800f0046006401383b9256a123c0918a8b0035006614b80710031008e0008d05000e001438a800d00be0344007837b041e492c01380230532467c3a58e9d006e3962007c0a114a629446aa8d9d1a9632b40078009004a02d464385b118aa2f3406d8b96804f017c6828005001a034495a8001065a0e7416383f51919008e000802300bd00360008005000e017c1b7800d004e01c403783e105320494adb91a310b245c4050827114a2352c01a803784f20d6201ac0652851009e000805f000e00141c18027256900663b2801904ea00d48129414806b02641598a890359009e14b800d0042)) (q (ReplayFast.packedGroup 2 0x140338165000a019c02f80050eca000c003c0b30f52015a000c00500ae019c0cb800500ae019c0a1800700020024005c0d70eb20594002801d067600ac065818700a90026002805700ce050c3b2816500070014006803c8003015c00e8005000e000c03386c31086050c004833b01ae0004042867f0436) (ReplayFast.packedGroup 1 0xa019c000800300be00240058005000d002e04080050016015a004c057000a019c02f80230002009c0b2801f00260114018400380ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462268 : (runProg 6 (evenMask 217) (s2462268,get4 s2462268 0) p2462268).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  intro h32 h52 h58 h59 h61 h64 h76 h96 h115 h120 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2462268 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2752 u125 125),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z872,Z3742,Z872,Z872⟩,⟨(R u96 Z1561 96),Z4112,(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2224⟩,⟨⟨(R u7 Z294 7),(R (R (R Z3100 u116 116) u122 122) u123 123),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1051 u69 69),Z3896,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1718,Z2336⟩,⟨⟨Z478,Z3359,Z478,Z478⟩,⟨(R u57 Z1235 57),Z3965,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1889,Z2422⟩,⟨⟨(R u70 Z670 70),Z3570,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u96 Z1419 96),Z4032,(R u96 Z1419 96),(R u96 Z1419 96)⟩,Z2064,Z2577⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2776,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z902,Z3786,Z902,Z902⟩,⟨Z1586,(R Z4128 u120 120),Z1586,Z1586⟩,Z2240⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3207 u122 122) u125 125),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1095 70),Z3912,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1751,Z2360⟩,⟨⟨Z526,Z3415,Z526,Z526⟩,⟨(R Z1292 u58 58),Z3981,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1926,Z2444⟩,⟨⟨(R u7 Z704 7),Z3606,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1460,Z4049,Z1460,Z1460⟩,(R u121 Z2104 121),(R u52 Z2649 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2808,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u52 Z966 52),Z3830,(R u52 Z966 52),(R u52 Z966 52)⟩,⟨(R u96 Z1638 96),Z4144,(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R Z2272 u76 76)⟩,⟨⟨(R u1 Z386 1),(R Z3261 u125 125),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1132,Z3930,Z1132,Z1132⟩,Z1799,Z2380⟩,⟨⟨Z583,Z3451,Z583,Z583⟩,⟨(R Z1344 u59 59),Z3999,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1968 7),Z2473⟩,⟨⟨(R Z760 u32 32),Z3656,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1490,Z4067,Z1490,Z1490⟩,Z2150,(R u52 Z2665 52)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u52 Z2860 52),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1011,Z3868,Z1011,Z1011⟩,⟨(R u65 Z1676 65),Z4160,(R u65 Z1676 65),(R u65 Z1676 65)⟩,Z2306⟩,⟨⟨Z433,Z3320,Z433,Z433⟩,⟨(R Z1184 u32 32),Z3947,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R Z1851 u116 116),Z2398⟩,⟨⟨(R Z628 u69 69),Z3521,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1384,(R Z4015 u76 76),Z1384,Z1384⟩,(R u71 Z2003 71),(R u57 Z2506 57)⟩,⟨⟨(R u65 Z826 65),Z3707,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨(R u96 Z1519 96),(R Z4084 u115 115),(R u96 Z1519 96),(R u96 Z1519 96)⟩,(R Z2191 u59 59),(R Z2725 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2756,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z880,Z3757,Z880,Z880⟩,⟨(R u96 Z1565 96),Z4116,(R u96 Z1565 96),(R u96 Z1565 96)⟩,Z2228⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3104 u116 116) u122 122),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1063 6),Z3900,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1725,Z2341⟩,⟨⟨Z490,Z3376,Z490,Z490⟩,⟨(R u121 Z1252 121),Z3969,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1900 u69 69),Z2429⟩,⟨⟨(R u70 Z677 70),Z3578,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1431,Z4037,Z1431,Z1431⟩,(R u57 Z2074 57),(R (R Z2591 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2786,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z913,Z3799,Z913,Z913⟩,⟨(R u96 Z1619 96),Z4132,(R u96 Z1619 96),(R u96 Z1619 96)⟩,Z2247⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1102 70),Z3918,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1768,Z2365⟩,⟨⟨Z533,Z3424,Z533,Z533⟩,⟨Z1297,Z3985,Z1297,Z1297⟩,(R u70 Z1941 70),(R Z2456 u64 64)⟩,⟨⟨(R u71 Z720 71),Z3620,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1468,Z4054,Z1468,Z1468⟩,Z2112,(R u52 Z2653 52)⟩⟩,⟨⟨⟨Z161,Z2817,Z161,Z161⟩,⟨Z980,Z3839,Z980,Z980⟩,⟨(R u1 Z1647 1),Z4148,(R u1 Z1647 1),(R u1 Z1647 1)⟩,Z2276⟩,⟨⟨(R u65 Z402 65),(R u96 Z3294 96),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1146 71),Z3934,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u52 Z1807 52),Z2384⟩,⟨⟨(R Z601 u5 5),Z3475,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1359,(R Z4003 u115 115),Z1359,Z1359⟩,(R u7 Z1976 7),Z2485⟩,⟨⟨(R u96 Z781 96),Z3665,(R u96 Z781 96),(R u96 Z781 96)⟩,⟨(R Z1502 u32 32),(R Z4071 u115 115),(R Z1502 u32 32),(R Z1502 u32 32)⟩,Z2161,(R u52 Z2673 52)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u57 Z2926 57),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1019,Z3876,Z1019,Z1019⟩,⟨(R u65 Z1684 65),(R Z4164 u120 120),(R u65 Z1684 65),(R u65 Z1684 65)⟩,(R Z2323 u125 125)⟩,⟨⟨Z442,Z3325,Z442,Z442⟩,⟨(R u96 Z1194 96),Z3951,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1860,Z2409⟩,⟨⟨(R u6 Z641 6),Z3534,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1391,(R Z4020 u76 76),Z1391,Z1391⟩,Z2016,(R u121 Z2523 121)⟩,⟨⟨(R u65 Z834 65),Z3713,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1525,Z4088,Z1525,Z1525⟩,(R Z2195 u59 59),Z2730⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2761,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z889,Z3762,Z889,Z889⟩,⟨(R u96 Z1570 96),Z4120,(R u96 Z1570 96),(R u96 Z1570 96)⟩,Z2232⟩,⟨⟨(R u71 Z308 71),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1074 6),(R Z3904 u76 76),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1733,Z2346⟩,⟨⟨Z500,Z3384,Z500,Z500⟩,⟨(R u121 Z1260 121),Z3973,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1912 6),Z2433⟩,⟨⟨(R u7 Z688 7),Z3589,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1440,Z4041,Z1440,Z1440⟩,(R u57 Z2081 57),(R u52 Z2597 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2797,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z926,Z3806,Z926,Z926⟩,⟨(R u96 Z1626 96),(R Z4136 u120 120),(R u96 Z1626 96),(R u96 Z1626 96)⟩,Z2254⟩,⟨⟨Z368,(R (R Z3236 u59 59) u64 64),Z368,Z368⟩,⟨(R u7 Z1118 7),Z3922,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1773,Z2369⟩,⟨⟨Z543,Z3433,Z543,Z543⟩,⟨(R Z1319 u122 122),Z3991,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1949 70),(R Z2461 u64 64)⟩,⟨⟨(R u71 Z727 71),Z3635,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1477 u125 125),Z4058,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2130,(R u52 Z2657 52)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z2824,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z999 u116 116),Z3858,(R Z999 u116 116),(R Z999 u116 116)⟩,⟨(R u1 Z1655 1),Z4152,(R u1 Z1655 1),(R u1 Z1655 1)⟩,Z2289⟩,⟨⟨(R u65 Z409 65),Z3302,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1153 71),Z3938,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1826,Z2388⟩,⟨⟨Z612,Z3491,Z612,Z612⟩,⟨(R Z1372 u123 123),(R Z4007 u120 120),(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u71 Z1988 71),(R u57 Z2490 57)⟩,⟨⟨(R u1 Z798 1),Z3684,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R u96 Z1510 96),Z4075,(R u96 Z1510 96),(R u96 Z1510 96)⟩,(R Z2168 u122 122),Z2704⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u121 Z2942 121),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1034,Z3880,Z1034,Z1034⟩,Z1695,(R Z2328 u125 125)⟩,⟨⟨Z457,Z3333,Z457,Z457⟩,⟨(R u57 Z1220 57),Z3957,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1874 u5 5),Z2413⟩,⟨⟨(R u6 Z650 6),Z3545,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1403,(R Z4024 u76 76),Z1403,Z1403⟩,Z2028,Z2541⟩,⟨⟨Z845,Z3719,Z845,Z845⟩,⟨Z1545,Z4104,Z1545,Z1545⟩,Z2203,Z2738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2767,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z897,Z3771,Z897,Z897⟩,⟨Z1575,Z4124,Z1575,Z1575⟩,Z2236⟩,⟨⟨(R u71 Z312 71),Z3200,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1086 70),Z3908,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1744,Z2356⟩,⟨⟨(R Z521 u76 76),Z3390,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨Z1272,Z3977,Z1272,Z1272⟩,(R u6 Z1921 6),Z2437⟩,⟨⟨(R u7 Z697 7),Z3596,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1453 u61 61),Z4045,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u121 Z2096 121),Z2606⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2803 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z949 u115 115),Z3823,(R Z949 u115 115),(R Z949 u115 115)⟩,⟨(R u96 Z1634 96),Z4140,(R u96 Z1634 96),(R u96 Z1634 96)⟩,Z2261⟩,⟨⟨(R u1 Z377 1),Z3247,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1126 7),Z3926,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1795 u115 115),Z2376⟩,⟨⟨Z551,Z3441,Z551,Z551⟩,⟨Z1328,Z3995,Z1328,Z1328⟩,Z1958,Z2467⟩,⟨⟨Z735,Z3645,Z735,Z735⟩,⟨Z1481,Z4062,Z1481,Z1481⟩,(R Z2141 u58 58),(R u52 Z2661 52)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R Z2853 u115 115) u120 120),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z1003 u116 116),Z3862,(R Z1003 u116 116),(R Z1003 u116 116)⟩,⟨Z1661,(R Z4156 u115 115),Z1661,Z1661⟩,(R Z2300 u61 61)⟩,⟨⟨Z421,(R Z3311 u120 120),Z421,Z421⟩,⟨Z1163,(R Z3943 u76 76),Z1163,Z1163⟩,Z1847,Z2393⟩,⟨⟨Z619,Z3505,Z619,Z619⟩,⟨Z1377,Z4011,Z1377,Z1377⟩,(R u71 Z1997 71),(R u57 Z2499 57)⟩,⟨⟨(R u1 Z811 1),Z3692,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1514,Z4080,Z1514,Z1514⟩,Z2179,Z2712⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3052,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1041,Z3884,Z1041,Z1041⟩,Z1707,Z2332⟩,⟨⟨(R Z471 u76 76),Z3341,(R Z471 u76 76),(R Z471 u76 76)⟩,⟨(R u57 Z1229 57),Z3961,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1881,Z2418⟩,⟨⟨(R u70 Z661 70),Z3564,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1410,(R (R Z4028 u76 76) u120 120),Z1410,Z1410⟩,Z2048,(R u52 Z2554 52)⟩,⟨⟨Z858,Z3733,Z858,Z858⟩,⟨Z1550,Z4108,Z1550,Z1550⟩,(R Z2220 u123 123),(R Z2747 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2753,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z873,Z3746,Z873,Z873⟩,⟨(R u96 Z1562 96),Z4113,(R u96 Z1562 96),(R u96 Z1562 96)⟩,Z2225⟩,⟨⟨(R u7 Z295 7),(R (R Z3101 u122 122) u123 123),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1053 u69 69),Z3897,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1721,Z2337⟩,⟨⟨Z480,Z3372,Z480,Z480⟩,⟨(R u121 Z1246 121),Z3966,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1890,Z2424⟩,⟨⟨(R u70 Z673 70),Z3572,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1425 u76 76),Z4033,(R Z1425 u76 76),(R Z1425 u76 76)⟩,(R u57 Z2067 57),Z2586⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2779,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z903,Z3787,Z903,Z903⟩,⟨(R u96 Z1614 96),Z4129,(R u96 Z1614 96),(R u96 Z1614 96)⟩,Z2241⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3209 u122 122) u125 125),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1097 70),Z3915,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1754,Z2361⟩,⟨⟨Z528,Z3417,Z528,Z528⟩,⟨(R Z1293 u58 58),Z3982,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1935 70),Z2446⟩,⟨⟨(R u7 Z706 7),Z3610,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1462,Z4051,Z1462,Z1462⟩,(R u121 Z2106 121),(R u52 Z2650 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2811,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u52 Z967 52),Z3833,(R u52 Z967 52),(R u52 Z967 52)⟩,⟨(R u96 Z1639 96),Z4145,(R u96 Z1639 96),(R u96 Z1639 96)⟩,(R Z2273 u76 76)⟩,⟨⟨Z391,(R (R Z3263 u123 123) u125 125),Z391,Z391⟩,⟨(R u71 Z1139 71),(R Z3931 u120 120),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1800,Z2381⟩,⟨⟨Z590,Z3469,Z590,Z590⟩,⟨(R Z1345 u59 59),Z4000,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1971 7),Z2482⟩,⟨⟨(R Z763 u32 32),Z3660,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨Z1491,Z4068,Z1491,Z1491⟩,Z2154,(R u52 Z2666 52)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2862,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1013,Z3873,Z1013,Z1013⟩,⟨(R u65 Z1679 65),Z4161,(R u65 Z1679 65),(R u65 Z1679 65)⟩,Z2309⟩,⟨⟨Z434,Z3321,Z434,Z434⟩,⟨(R Z1187 u32 32),Z3948,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1852,Z2399⟩,⟨⟨Z633,Z3522,Z633,Z633⟩,⟨Z1385,(R Z4016 u76 76),Z1385,Z1385⟩,(R u71 Z2004 71),Z2511⟩,⟨⟨(R u65 Z828 65),Z3708,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R u96 Z1520 96),Z4085,(R u96 Z1520 96),(R u96 Z1520 96)⟩,Z2192,(R Z2726 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2757,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,Z3758,Z882,Z882⟩,⟨(R u96 Z1566 96),(R Z4117 u115 115),(R u96 Z1566 96),(R u96 Z1566 96)⟩,Z2229⟩,⟨⟨(R u71 Z301 71),Z3158,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1065 6),Z3901,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1727,Z2342⟩,⟨⟨Z493,Z3378,Z493,Z493⟩,⟨(R u121 Z1255 121),Z3970,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R Z1901 u69 69),Z2430⟩,⟨⟨(R u70 Z679 70),Z3579,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1433,Z4038,Z1433,Z1433⟩,(R u57 Z2076 57),(R Z2592 u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2787,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z916,Z3801,Z916,Z916⟩,⟨(R u96 Z1620 96),Z4133,(R u96 Z1620 96),(R u96 Z1620 96)⟩,Z2250⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1103 70),Z3919,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1769,Z2366⟩,⟨⟨Z534,Z3425,Z534,Z534⟩,⟨Z1312,Z3986,Z1312,Z1312⟩,(R u70 Z1944 70),(R Z2458 u64 64)⟩,⟨⟨(R u71 Z721 71),Z3629,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1471,Z4055,Z1471,Z1471⟩,Z2117,(R u52 Z2654 52)⟩⟩,⟨⟨⟨Z163,Z2820,Z163,Z163⟩,⟨Z989,Z3840,Z989,Z989⟩,⟨(R u1 Z1649 1),(R Z4149 u120 120),(R u1 Z1649 1),(R u1 Z1649 1)⟩,Z2278⟩,⟨⟨(R u65 Z403 65),Z3296,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1148 71),Z3935,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u52 Z1811 52),Z2385⟩,⟨⟨(R Z602 u5 5),Z3483,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1362,(R Z4004 u115 115),Z1362,Z1362⟩,(R u7 Z1977 7),Z2486⟩,⟨⟨(R Z787 u76 76),Z3666,(R Z787 u76 76),(R Z787 u76 76)⟩,⟨(R Z1505 u32 32),Z4072,(R Z1505 u32 32),(R Z1505 u32 32)⟩,(R Z2164 u122 122),Z2700⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u57 Z2927 57),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1022,Z3877,Z1022,Z1022⟩,⟨(R u65 Z1685 65),Z4165,(R u65 Z1685 65),(R u65 Z1685 65)⟩,(R Z2325 u125 125)⟩,⟨⟨Z443,Z3327,Z443,Z443⟩,⟨(R u96 Z1200 96),Z3952,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1864,Z2410⟩,⟨⟨(R u6 Z642 6),Z3538,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1395,(R Z4021 u76 76),Z1395,Z1395⟩,Z2019,(R u121 Z2531 121)⟩,⟨⟨(R u65 Z835 65),Z3715,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1526,Z4089,Z1526,Z1526⟩,(R Z2196 u59 59),Z2732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2762,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z892,Z3763,Z892,Z892⟩,⟨Z1571,Z4121,Z1571,Z1571⟩,Z2233⟩,⟨⟨(R u71 Z309 71),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1076 6),Z3905,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1736,Z2348⟩,⟨⟨Z513,Z3385,Z513,Z513⟩,⟨(R u121 Z1261 121),Z3974,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1915 6),Z2434⟩,⟨⟨(R u7 Z691 7),Z3591,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1445,(R Z4042 u115 115),Z1445,Z1445⟩,(R u57 Z2083 57),(R u52 Z2600 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z2800 u120 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z929,Z3810,Z929,Z929⟩,⟨(R u96 Z1628 96),Z4137,(R u96 Z1628 96),(R u96 Z1628 96)⟩,Z2255⟩,⟨⟨(R u1 Z370 1),(R (R Z3237 u59 59) u61 61),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1120 7),Z3923,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1774,Z2371⟩,⟨⟨Z548,Z3434,Z548,Z548⟩,⟨(R Z1320 u122 122),Z3992,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1950 70),Z2462⟩,⟨⟨(R u71 Z729 71),Z3641,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1478 u125 125),(R Z4059 u120 120),(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2135,(R u52 Z2658 52)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2829,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1000 u116 116),Z3859,(R Z1000 u116 116),(R Z1000 u116 116)⟩,⟨(R u1 Z1656 1),(R Z4153 u115 115),(R u1 Z1656 1),(R u1 Z1656 1)⟩,Z2294⟩,⟨⟨(R u65 Z411 65),(R u96 Z3303 96),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1155 71),Z3939,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1827,Z2389⟩,⟨⟨Z613,Z3495,Z613,Z613⟩,⟨(R Z1373 u123 123),(R Z4008 u120 120),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1991 71),(R u57 Z2493 57)⟩,⟨⟨(R u1 Z802 1),Z3686,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R u96 Z1511 96),Z4076,(R u96 Z1511 96),(R u96 Z1511 96)⟩,(R Z2169 u122 122),Z2706⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u121 Z2943 121),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1035,Z3881,Z1035,Z1035⟩,Z1698,Z2329⟩,⟨⟨Z466,Z3335,Z466,Z466⟩,⟨(R u57 Z1223 57),Z3958,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1875 u5 5),Z2414⟩,⟨⟨(R u6 Z651 6),Z3546,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1405,(R Z4025 u76 76),Z1405,Z1405⟩,Z2033,Z2547⟩,⟨⟨Z847,Z3722,Z847,Z847⟩,⟨Z1546,Z4105,Z1546,Z1546⟩,Z2209,Z2739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2768,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z898,Z3773,Z898,Z898⟩,⟨Z1576,Z4125,Z1576,Z1576⟩,Z2237⟩,⟨⟨(R u71 Z313 71),Z3204,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1089 70),Z3909,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1746,Z2357⟩,⟨⟨(R Z522 u76 76),Z3408,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨Z1275,Z3978,Z1275,Z1275⟩,(R u6 Z1923 6),Z2439⟩,⟨⟨(R u7 Z700 7),Z3598,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1454 u61 61),Z4046,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u121 Z2098 121),Z2610⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z2805 u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z950 u115 115),Z3824,(R Z950 u115 115),(R Z950 u115 115)⟩,⟨(R u96 Z1635 96),(R Z4141 u115 115),(R u96 Z1635 96),(R u96 Z1635 96)⟩,Z2263⟩,⟨⟨(R u1 Z379 1),(R (R Z3258 u123 123) u125 125),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1127 7),(R Z3927 u115 115),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1796 u115 115),Z2377⟩,⟨⟨Z552,Z3443,Z552,Z552⟩,⟨Z1330,Z3996,Z1330,Z1330⟩,(R u7 Z1962 7),Z2468⟩,⟨⟨Z739,Z3651,Z739,Z739⟩,⟨Z1486,Z4063,Z1486,Z1486⟩,(R Z2142 u58 58),(R u52 Z2662 52)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z2854 u115 115) u120 120),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1004,Z3863,Z1004,Z1004⟩,⟨(R u65 Z1670 65),(R Z4157 u115 115),(R u65 Z1670 65),(R u65 Z1670 65)⟩,(R Z2301 u61 61)⟩,⟨⟨Z424,Z3317,Z424,Z424⟩,⟨Z1164,(R Z3944 u76 76),Z1164,Z1164⟩,(R Z1848 u116 116),Z2394⟩,⟨⟨Z622,Z3512,Z622,Z622⟩,⟨Z1378,Z4012,Z1378,Z1378⟩,(R u71 Z1999 71),(R u57 Z2502 57)⟩,⟨⟨Z814,Z3696,Z814,Z814⟩,⟨Z1516,Z4081,Z1516,Z1516⟩,Z2181,Z2713⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R Z3075 u58 58) u59 59) u64 64),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1043,Z3885,Z1043,Z1043⟩,Z1710,Z2333⟩,⟨⟨(R Z473 u76 76),Z3351,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨(R u57 Z1231 57),Z3962,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1883,Z2419⟩,⟨⟨(R u70 Z664 70),Z3566,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u96 Z1412 96),(R Z4029 u76 76),(R u96 Z1412 96),(R u96 Z1412 96)⟩,(R Z2060 u120 120),(R Z2566 u58 58)⟩,⟨⟨Z860,Z3735,Z860,Z860⟩,⟨Z1552,(R Z4109 u120 120),Z1552,Z1552⟩,(R Z2221 u123 123),(R Z2748 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2754,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z875,Z3749,Z875,Z875⟩,⟨(R u96 Z1563 96),Z4114,(R u96 Z1563 96),(R u96 Z1563 96)⟩,Z2226⟩,⟨⟨(R u7 Z296 7),(R (R (R Z3102 u116 116) u122 122) u123 123),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1055 u69 69),Z3898,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1722,Z2339⟩,⟨⟨Z481,Z3373,Z481,Z481⟩,⟨(R u121 Z1249 121),(R Z3967 u115 115),(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1892,Z2425⟩,⟨⟨(R u70 Z674 70),Z3574,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1428,Z4034,Z1428,Z1428⟩,(R u57 Z2070 57),(R (R Z2588 u116 116) u122 122)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2784,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z905,Z3789,Z905,Z905⟩,⟨(R u96 Z1616 96),Z4130,(R u96 Z1616 96),(R u96 Z1616 96)⟩,Z2242⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3211,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1099 70),Z3916,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1760,Z2362⟩,⟨⟨Z530,Z3420,Z530,Z530⟩,⟨(R Z1294 u58 58),Z3983,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1938 70),Z2448⟩,⟨⟨(R u71 Z714 71),Z3611,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1465,Z4052,Z1465,Z1465⟩,(R u121 Z2107 121),(R u52 Z2651 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2814,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z972,Z3835,Z972,Z972⟩,⟨Z1640,Z4146,Z1640,Z1640⟩,(R Z2274 u76 76)⟩,⟨⟨(R u65 Z396 65),Z3291,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1142 71),(R Z3932 u120 120),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u52 Z1802 52),Z2382⟩,⟨⟨Z596,Z3470,Z596,Z596⟩,⟨(R Z1346 u59 59),Z4001,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1973 7),Z2483⟩,⟨⟨(R u96 Z768 96),Z3661,(R u96 Z768 96),(R u96 Z768 96)⟩,⟨Z1499,Z4069,Z1499,Z1499⟩,Z2156,(R u52 Z2667 52)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u52 Z2865 52),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1015,Z3874,Z1015,Z1015⟩,⟨(R u65 Z1681 65),(R Z4162 u120 120),(R u65 Z1681 65),(R u65 Z1681 65)⟩,Z2311⟩,⟨⟨Z437,Z3322,Z437,Z437⟩,⟨(R Z1189 u32 32),Z3949,(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1855,Z2401⟩,⟨⟨(R u6 Z635 6),Z3524,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1389,(R Z4017 u76 76),Z1389,Z1389⟩,Z2005,(R u121 Z2519 121)⟩,⟨⟨(R u65 Z830 65),Z3710,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R u96 Z1522 96),(R Z4086 u120 120),(R u96 Z1522 96),(R u96 Z1522 96)⟩,(R Z2193 u59 59),Z2727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2758,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z884,Z3759,Z884,Z884⟩,⟨(R u96 Z1567 96),Z4118,(R u96 Z1567 96),(R u96 Z1567 96)⟩,Z2230⟩,⟨⟨(R u71 Z302 71),Z3178,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1067 6),Z3902,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1730,Z2343⟩,⟨⟨Z495,Z3380,Z495,Z495⟩,⟨(R u121 Z1257 121),(R Z3971 u120 120),(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1905,Z2431⟩,⟨⟨Z682,Z3581,Z682,Z682⟩,⟨Z1434,Z4039,Z1434,Z1434⟩,(R u57 Z2078 57),(R (R Z2593 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2788,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z919,Z3803,Z919,Z919⟩,⟨(R u96 Z1622 96),(R Z4134 u115 115),(R u96 Z1622 96),(R u96 Z1622 96)⟩,Z2251⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1105,Z3920,Z1105,Z1105⟩,Z1770,Z2367⟩,⟨⟨Z537,Z3427,Z537,Z537⟩,⟨(R Z1317 u122 122),Z3987,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1946 70),(R Z2459 u64 64)⟩,⟨⟨(R u71 Z723 71),Z3632,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1475,Z4056,Z1475,Z1475⟩,Z2121,(R u52 Z2655 52)⟩⟩,⟨⟨⟨Z164,Z2821,Z164,Z164⟩,⟨Z991,Z3841,Z991,Z991⟩,⟨(R u1 Z1650 1),Z4150,(R u1 Z1650 1),(R u1 Z1650 1)⟩,Z2280⟩,⟨⟨(R u65 Z405 65),(R u96 Z3297 96),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1150 71),Z3936,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1812,Z2386⟩,⟨⟨Z609,Z3486,Z609,Z609⟩,⟨(R Z1370 u123 123),Z4005,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u7 Z1978 7),Z2487⟩,⟨⟨Z792,Z3670,Z792,Z792⟩,⟨(R u96 Z1508 96),(R Z4073 u120 120),(R u96 Z1508 96),(R u96 Z1508 96)⟩,(R Z2166 u122 122),Z2701⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u57 Z2928 57),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1027 u5 5),Z3878,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨Z1687,Z4166,Z1687,Z1687⟩,(R Z2326 u125 125)⟩,⟨⟨Z453,Z3328,Z453,Z453⟩,⟨(R Z1212 u120 120),Z3955,(R Z1212 u120 120),(R Z1212 u120 120)⟩,Z1866,Z2411⟩,⟨⟨(R u6 Z644 6),Z3539,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1400 u32 32),(R Z4022 u76 76),(R Z1400 u32 32),(R Z1400 u32 32)⟩,Z2022,(R u121 Z2532 121)⟩,⟨⟨(R u65 Z837 65),Z3716,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1532,Z4102,Z1532,Z1532⟩,Z2200,Z2733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2764,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z894,Z3767,Z894,Z894⟩,⟨Z1572,Z4122,Z1572,Z1572⟩,Z2234⟩,⟨⟨(R u71 Z310 71),(R (R Z3183 u58 58) u61 61),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1077 6),Z3906,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1741,Z2351⟩,⟨⟨Z516,Z3386,Z516,Z516⟩,⟨Z1263,Z3975,Z1263,Z1263⟩,(R u6 Z1918 6),Z2435⟩,⟨⟨(R u7 Z694 7),Z3593,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1450 u61 61),Z4043,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2086,(R u52 Z2601 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z2801 u120 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z935,Z3816,Z935,Z935⟩,⟨(R u96 Z1629 96),Z4138,(R u96 Z1629 96),(R u96 Z1629 96)⟩,Z2257⟩,⟨⟨(R u1 Z373 1),Z3245,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1122 7),Z3924,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1777,Z2372⟩,⟨⟨Z549,Z3437,Z549,Z549⟩,⟨(R Z1321 u122 122),Z3993,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1951 70),Z2464⟩,⟨⟨(R u71 Z730 71),Z3642,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1479 u125 125),Z4060,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R Z2138 u58 58),(R u52 Z2659 52)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2846,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1001 u116 116),Z3860,(R Z1001 u116 116),(R Z1001 u116 116)⟩,⟨(R u1 Z1658 1),(R (R Z4154 u115 115) u120 120),(R u1 Z1658 1),(R u1 Z1658 1)⟩,(R Z2297 u61 61)⟩,⟨⟨(R u65 Z412 65),(R u96 Z3306 96),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1156 71),Z3940,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1834,Z2390⟩,⟨⟨Z616,Z3500,Z616,Z616⟩,⟨(R Z1374 u123 123),Z4009,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u71 Z1993 71),(R u57 Z2496 57)⟩,⟨⟨(R u1 Z804 1),Z3689,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1512,Z4078,Z1512,Z1512⟩,Z2170,Z2707⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u121 Z2944 121),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1037,Z3882,Z1037,Z1037⟩,Z1701,Z2330⟩,⟨⟨(R Z468 u76 76),Z3337,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R u57 Z1225 57),Z3959,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1879,Z2415⟩,⟨⟨(R u6 Z653 6),Z3547,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u96 Z1406 96),(R (R Z4026 u76 76) u115 115),(R u96 Z1406 96),(R u96 Z1406 96)⟩,Z2034,Z2548⟩,⟨⟨Z854,Z3724,Z854,Z854⟩,⟨Z1547,Z4106,Z1547,Z1547⟩,(R Z2217 u123 123),Z2742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2770,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z899,Z3775,Z899,Z899⟩,⟨Z1578,(R Z4126 u115 115),Z1578,Z1578⟩,Z2238⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z3205 u122 122) u125 125),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1091 70),Z3910,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1747,Z2358⟩,⟨⟨(R Z524 u76 76),Z3412,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨Z1286,(R Z3979 u76 76),Z1286,Z1286⟩,(R u6 Z1924 6),Z2440⟩,⟨⟨(R u7 Z701 7),Z3602,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1457,Z4047,Z1457,Z1457⟩,(R u121 Z2100 121),(R Z2620 u59 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2806,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z951,Z3827,Z951,Z951⟩,⟨(R u96 Z1636 96),Z4142,(R u96 Z1636 96),(R u96 Z1636 96)⟩,Z2266⟩,⟨⟨(R u1 Z382 1),(R (R Z3259 u123 123) u125 125),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1129 7),(R Z3928 u115 115),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1797 u115 115),Z2378⟩,⟨⟨Z553,Z3445,Z553,Z553⟩,⟨Z1334,Z3997,Z1334,Z1334⟩,(R u7 Z1965 7),Z2469⟩,⟨⟨Z746,Z3653,Z746,Z746⟩,⟨Z1487,Z4065,Z1487,Z1487⟩,(R Z2143 u58 58),(R u52 Z2663 52)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z2855 u115 115) u120 120),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1008,Z3864,Z1008,Z1008⟩,⟨(R u65 Z1673 65),(R Z4158 u120 120),(R u65 Z1673 65),(R u65 Z1673 65)⟩,(R Z2302 u61 61)⟩,⟨⟨Z425,Z3318,Z425,Z425⟩,⟨Z1167,Z3945,Z1167,Z1167⟩,(R Z1849 u116 116),Z2395⟩,⟨⟨Z625,Z3517,Z625,Z625⟩,⟨Z1379,Z4013,Z1379,Z1379⟩,(R u71 Z2000 71),(R u57 Z2503 57)⟩,⟨⟨(R u65 Z821 65),Z3697,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1517,Z4082,Z1517,Z1517⟩,Z2183,(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3097,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1045,Z3886,Z1045,Z1045⟩,Z1715,Z2334⟩,⟨⟨Z474,Z3352,Z474,Z474⟩,⟨(R u57 Z1232 57),Z3963,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1884,Z2420⟩,⟨⟨(R u70 Z667 70),Z3568,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u96 Z1414 96),(R Z4030 u76 76),(R u96 Z1414 96),(R u96 Z1414 96)⟩,(R Z2061 u120 120),Z2573⟩,⟨⟨Z863,Z3737,Z863,Z863⟩,⟨Z1553,Z4110,Z1553,Z1553⟩,(R Z2222 u123 123),(R Z2750 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2755,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z878,Z3756,Z878,Z878⟩,⟨(R u96 Z1564 96),Z4115,(R u96 Z1564 96),(R u96 Z1564 96)⟩,Z2227⟩,⟨⟨(R u7 Z297 7),(R (R Z3103 u116 116) u123 123),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1057,Z3899,Z1057,Z1057⟩,Z1724,Z2340⟩,⟨⟨Z484,Z3375,Z484,Z484⟩,⟨(R u121 Z1251 121),(R Z3968 u115 115),(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1895,Z2427⟩,⟨⟨(R u70 Z676 70),Z3575,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1430,Z4036,Z1430,Z1430⟩,(R u57 Z2072 57),(R (R Z2589 u116 116) u122 122)⟩⟩,⟨⟨⟨Z35,Z2785,Z35,Z35⟩,⟨Z907,Z3795,Z907,Z907⟩,⟨(R u96 Z1617 96),Z4131,(R u96 Z1617 96),(R u96 Z1617 96)⟩,Z2243⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3231,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1100 70),Z3917,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1763,Z2363⟩,⟨⟨Z531,Z3422,Z531,Z531⟩,⟨(R Z1295 u58 58),Z3984,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1940 70),Z2450⟩,⟨⟨(R u71 Z717 71),Z3613,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1466,Z4053,Z1466,Z1466⟩,(R u121 Z2109 121),(R u52 Z2652 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2815,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z978,Z3837,Z978,Z978⟩,⟨(R u1 Z1644 1),(R Z4147 u115 115),(R u1 Z1644 1),(R u1 Z1644 1)⟩,(R Z2275 u76 76)⟩,⟨⟨(R u65 Z399 65),Z3293,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1144 71),Z3933,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u52 Z1805 52),Z2383⟩,⟨⟨Z599,Z3472,Z599,Z599⟩,⟨(R Z1348 u59 59),Z4002,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1974 7),Z2484⟩,⟨⟨(R u96 Z775 96),Z3663,(R u96 Z775 96),(R u96 Z775 96)⟩,⟨Z1500,Z4070,Z1500,Z1500⟩,Z2158,(R u52 Z2668 52)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z2883 u64 64),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1017,Z3875,Z1017,Z1017⟩,⟨(R u65 Z1682 65),(R Z4163 u120 120),(R u65 Z1682 65),(R u65 Z1682 65)⟩,Z2317⟩,⟨⟨Z440,Z3323,Z440,Z440⟩,⟨(R u96 Z1191 96),Z3950,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1858,Z2404⟩,⟨⟨(R u6 Z638 6),Z3531,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1390,(R Z4018 u76 76),Z1390,Z1390⟩,Z2011,(R u121 Z2522 121)⟩,⟨⟨(R u65 Z832 65),Z3712,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨(R u96 Z1523 96),Z4087,(R u96 Z1523 96),(R u96 Z1523 96)⟩,(R Z2194 u59 59),Z2729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2760,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z886,Z3760,Z886,Z886⟩,⟨(R u96 Z1569 96),(R Z4119 u120 120),(R u96 Z1569 96),(R u96 Z1569 96)⟩,Z2231⟩,⟨⟨(R u71 Z303 71),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1069 6),(R Z3903 u76 76),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1731,Z2345⟩,⟨⟨Z496,Z3382,Z496,Z496⟩,⟨(R u121 Z1258 121),(R Z3972 u120 120),(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u6 Z1909 6),Z2432⟩,⟨⟨Z686,Z3582,Z686,Z686⟩,⟨Z1439,Z4040,Z1439,Z1439⟩,(R u57 Z2080 57),(R u52 Z2595 52)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2796,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z925,Z3805,Z925,Z925⟩,⟨(R u96 Z1625 96),Z4135,(R u96 Z1625 96),(R u96 Z1625 96)⟩,Z2252⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z3235 u61 61) u64 64),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1110,Z3921,Z1110,Z1110⟩,Z1772,Z2368⟩,⟨⟨Z540,Z3432,Z540,Z540⟩,⟨(R Z1318 u122 122),Z3988,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1947 70),(R Z2460 u64 64)⟩,⟨⟨(R u71 Z726 71),Z3633,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1476 u125 125),(R Z4057 u115 115),(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2124,(R u52 Z2656 52)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z2823,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z998,Z3854,Z998,Z998⟩,⟨(R u1 Z1653 1),Z4151,(R u1 Z1653 1),(R u1 Z1653 1)⟩,Z2283⟩,⟨⟨(R u65 Z408 65),(R u96 Z3300 96),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1152 71),Z3937,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1821,Z2387⟩,⟨⟨Z610,Z3488,Z610,Z610⟩,⟨(R Z1371 u123 123),Z4006,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z1979,Z2488⟩,⟨⟨(R u1 Z795 1),Z3675,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R u96 Z1509 96),Z4074,(R u96 Z1509 96),(R u96 Z1509 96)⟩,(R Z2167 u122 122),Z2703⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1032,Z3879,Z1032,Z1032⟩,⟨Z1693,Z4167,Z1693,Z1693⟩,(R Z2327 u125 125)⟩,⟨⟨Z454,Z3331,Z454,Z454⟩,⟨Z1216,Z3956,Z1216,Z1216⟩,Z1869,Z2412⟩,⟨⟨(R u6 Z647 6),Z3540,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u96 Z1402 96),(R Z4023 u76 76),(R u96 Z1402 96),(R u96 Z1402 96)⟩,Z2025,(R Z2537 u115 115)⟩,⟨⟨Z840,Z3718,Z840,Z840⟩,⟨Z1534,Z4103,Z1534,Z1534⟩,Z2201,Z2736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2766,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z896,Z3769,Z896,Z896⟩,⟨Z1573,Z4123,Z1573,Z1573⟩,Z2235⟩,⟨⟨(R u71 Z311 71),Z3198,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1079,Z3907,Z1079,Z1079⟩,Z1742,Z2353⟩,⟨⟨Z519,Z3388,Z519,Z519⟩,⟨Z1269,Z3976,Z1269,Z1269⟩,(R u6 Z1920 6),Z2436⟩,⟨⟨(R u7 Z695 7),Z3595,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1451 u61 61),(R Z4044 u120 120),(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u121 Z2093 121),(R u52 Z2604 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z2802 u120 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z947 u115 115),Z3817,(R Z947 u115 115),(R Z947 u115 115)⟩,⟨(R u96 Z1632 96),Z4139,(R u96 Z1632 96),(R u96 Z1632 96)⟩,Z2260⟩,⟨⟨(R u1 Z376 1),Z3246,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1124 7),Z3925,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1783,Z2374⟩,⟨⟨Z550,Z3439,Z550,Z550⟩,⟨Z1322,Z3994,Z1322,Z1322⟩,Z1952,Z2466⟩,⟨⟨(R u71 Z732 71),Z3644,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1480 u125 125),Z4061,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R Z2140 u58 58),(R u52 Z2660 52)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2847,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1002 u116 116),Z3861,(R Z1002 u116 116),(R Z1002 u116 116)⟩,⟨(R u1 Z1659 1),(R Z4155 u115 115),(R u1 Z1659 1),(R u1 Z1659 1)⟩,(R Z2299 u61 61)⟩,⟨⟨Z417,(R u96 Z3309 96),Z417,Z417⟩,⟨Z1158,Z3942,Z1158,Z1158⟩,(R Z1846 u116 116),Z2392⟩,⟨⟨Z618,Z3501,Z618,Z618⟩,⟨Z1375,Z4010,Z1375,Z1375⟩,(R u71 Z1994 71),(R u57 Z2497 57)⟩,⟨⟨(R u1 Z808 1),Z3690,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1513,Z4079,Z1513,Z1513⟩,Z2177,Z2710⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1039,Z3883,Z1039,Z1039⟩,Z1704,Z2331⟩,⟨⟨(R Z469 u76 76),Z3339,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R u57 Z1226 57),Z3960,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1880,Z2416⟩,⟨⟨Z656,Z3563,Z656,Z656⟩,⟨(R u96 Z1408 96),(R Z4027 u76 76),(R u96 Z1408 96),(R u96 Z1408 96)⟩,Z2042,(R u52 Z2553 52)⟩,⟨⟨Z856,Z3729,Z856,Z856⟩,⟨Z1549,(R Z4107 u115 115),Z1549,Z1549⟩,(R Z2219 u123 123),Z2745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2771,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z900,Z3780,Z900,Z900⟩,⟨Z1579,Z4127,Z1579,Z1579⟩,Z2239⟩,⟨⟨Z315,(R (R Z3206 u122 122) u125 125),Z315,Z315⟩,⟨(R u70 Z1093 70),Z3911,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1748,Z2359⟩,⟨⟨(R Z525 u76 76),Z3413,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨(R Z1291 u58 58),(R Z3980 u76 76),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1925 6),Z2442⟩,⟨⟨(R u7 Z703 7),Z3603,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1459,Z4048,Z1459,Z1459⟩,(R u121 Z2102 121),(R u52 Z2648 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2807,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u52 Z955 52),Z3829,(R u52 Z955 52),(R u52 Z955 52)⟩,⟨(R u96 Z1637 96),(R Z4143 u120 120),(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R Z2271 u76 76)⟩,⟨⟨(R u1 Z385 1),(R (R Z3260 u123 123) u125 125),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1130 7),Z3929,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1798 u115 115),Z2379⟩,⟨⟨Z580,Z3446,Z580,Z580⟩,⟨Z1336,Z3998,Z1336,Z1336⟩,(R u7 Z1967 7),Z2470⟩,⟨⟨Z752,Z3654,Z752,Z752⟩,⟨Z1488,Z4066,Z1488,Z1488⟩,Z2145,(R u52 Z2664 52)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z2857 u115 115) u120 120),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1009,Z3866,Z1009,Z1009⟩,⟨(R u65 Z1675 65),Z4159,(R u65 Z1675 65),(R u65 Z1675 65)⟩,Z2304⟩,⟨⟨Z431,Z3319,Z431,Z431⟩,⟨Z1176,Z3946,Z1176,Z1176⟩,(R Z1850 u116 116),Z2396⟩,⟨⟨(R Z627 u69 69),Z3519,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1383,Z4014,Z1383,Z1383⟩,(R u71 Z2002 71),(R u57 Z2505 57)⟩,⟨⟨(R u65 Z824 65),Z3701,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R u96 Z1518 96),Z4083,(R u96 Z1518 96),(R u96 Z1518 96)⟩,Z2185,(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u7 Z293 7),(R (R (R Z3099 u116 116) u122 122) u123 123),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1048,Z3895,Z1048,Z1048⟩,Z1716,Z2335⟩,⟨⟨Z477,Z3353,Z477,Z477⟩,⟨(R u57 Z1234 57),Z3964,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1886,Z2421⟩,⟨⟨(R u70 Z668 70),Z3569,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1416,(R Z4031 u76 76),Z1416,Z1416⟩,(R Z2062 u120 120),Z2574⟩,⟨⟨Z868,Z3739,Z868,Z868⟩,⟨(R Z1555 u32 32),Z4111,(R Z1555 u32 32),(R Z1555 u32 32)⟩,Z2223,(R Z2751 u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462268 ok2462268)
