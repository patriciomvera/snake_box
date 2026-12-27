import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2460513 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139104127590605) (lf 155653) (lf 155653)) (node (lf 127005338427555) (lf 3539285) (lf 127005338427555) (lf 127005338427555)) (node (lf 9298023808194401632412) (lf 125358956118106) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 9076798002144061472918)) (node (node (lf 1187857) (lf 2023651) (lf 1187857) (lf 1187857)) (node (lf 4228243499) (lf 3383707) (lf 4228243499) (lf 4228243499)) (lf 13624729795) (lf 16980353237)) (node (node (lf 963870386419851398) (lf 3187075) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 103916265447589) (lf 14630469639) (lf 103916265447589) (lf 103916265447589)) (lf 120410282221763) (lf 57731139018789)) (node (node (lf 86441664369572614550798358) (lf 3522857) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1531963) (lf 14630469672) (lf 1531963) (lf 1531963)) (lf 16174948559) (lf 8121032745))) (node (node (node (lf 73733) (lf 7449960527) (lf 73733) (lf 73733)) (node (lf 1400875) (lf 3318163) (lf 1400875) (lf 1400875)) (node (lf 106115691405495) (lf 136355146301546) (lf 106115691405495) (lf 106115691405495)) (lf 16711885013)) (node (node (lf 10134659219) (lf 136905775456473) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 327685) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 117111747289283) (lf 14967070935)) (node (node (lf 10404224882845128286226) (lf 3178765) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11437260579666835947558) (lf 327697) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 7315497035) (lf 1062977070778040484)) (node (node (lf 12953329823) (lf 3506485) (lf 12953329823) (lf 12953329823)) (node (lf 103916399648939) (lf 131953475846196) (lf 103916399648939) (lf 103916399648939)) (lf 14295916691) (lf 61030076604459))) (node (node (node (lf 368657) (lf 1974385) (lf 368657) (lf 368657)) (node (lf 129205167022243) (lf 3359083) (lf 129205167022243) (lf 129205167022243)) (lf 4362592289) (lf 121510733373595)) (node (node (lf 46731190542357) (lf 8255266875) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557187619) (lf 15301640197) (lf 3557187619) (lf 3557187619)) (lf 56630687948871) (lf 14832771233)) (node (node (lf 1286173) (lf 3162391) (lf 1286173) (lf 1286173)) (node (lf 9076626847213796245654) (lf 15301640209) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15906480325) (lf 128108608643239)) (node (node (lf 12013887651) (lf 3277119) (lf 12013887651) (lf 12013887651)) (node (lf 68723839311931) (lf 117660227125306) (lf 68723839311931) (lf 68723839311931)) (lf 12544200349672429617172) (lf 1941613))) (node (node (node (lf 918828892453732484) (lf 132507057856689) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11611234469) (lf 3539315) (lf 11611234469) (lf 11611234469)) (lf 869299194305118384) (lf 68725718605853)) (node (node (lf 30238247673875) (lf 909375) (lf 30238247673875) (lf 30238247673875)) (node (lf 6863008549520194945170) (lf 196615) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 12101532535098593296452) (lf 7181459523)) (node (node (lf 12684894365) (lf 3211553) (lf 12684894365) (lf 12684894365)) (node (lf 66524816023605) (lf 12885426200) (lf 66524816023605) (lf 66524816023605)) (lf 14027448519) (lf 7047274597)) (node (node (lf 125906229502117) (lf 3162443) (lf 125906229502117) (lf 125906229502117)) (node (lf 139101174472891) (lf 138551351017536) (lf 139101174472891) (lf 139101174472891)) (lf 12617996333166656897046) (lf 110016824881924623630434348)))) (node (node (node (node (lf 9518817198302440767492) (lf 8855504637150434525356) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1035923583015338118) (lf 3473751) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 35738356244535) (lf 136354072559706) (lf 35738356244535) (lf 35738356244535)) (lf 66526426882133)) (node (node (lf 663569) (lf 1859763) (lf 663569) (lf 663569)) (node (lf 7449600047) (lf 3506559) (lf 7449600047) (lf 7449600047)) (lf 15235375299) (lf 139103053717709)) (node (node (lf 48930482233367) (lf 3252619) (lf 48930482233367) (lf 48930482233367)) (node (lf 846777897163571364) (lf 15435874311) (lf 846777897163571364) (lf 846777897163571364)) (lf 129206509461699) (lf 13134568224772871192612)) (node (node (lf 14966595743) (lf 3260715) (lf 14966595743) (lf 14966595743)) (node (lf 33539064422427) (lf 16107044904) (lf 33539064422427) (lf 33539064422427)) (lf 5839167571) (lf 136905372803301))) (node (node (node (lf 1220741) (lf 132507192090855) (lf 1220741) (lf 1220741)) (node (lf 58827831861283) (lf 3375461) (lf 58827831861283) (lf 58827831861283)) (node (lf 106115691372703) (lf 138555109113976) (lf 106115691372703) (lf 106115691372703)) (lf 51133398278219)) (node (node (lf 10403111059) (lf 136905708339384) (lf 10403111059) (lf 10403111059)) (node (lf 35737416605737) (lf 12214255621) (lf 35737416605737) (lf 35737416605737)) (lf 954875284410613892) (lf 14967038111)) (node (node (lf 120407194837147) (lf 3293453) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437260579116744491030) (lf 12214255633) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6241755205) (lf 1892455)) (node (node (lf 2885984291) (lf 3424567) (lf 2885984291) (lf 2885984291)) (node (lf 105015911276699) (lf 105565330604086) (lf 105015911276699) (lf 105015911276699)) (lf 14698569923) (lf 131407546245323))) (node (node (node (lf 630789) (lf 62129856716849) (lf 630789) (lf 630789)) (node (lf 1417261) (lf 3539307) (lf 1417261) (lf 1417261)) (lf 96716463925156082222497824) (lf 120410684874907)) (node (node (lf 83418980732527781374738436) (lf 8389501021) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3691405331) (lf 15704342533) (lf 3691405331) (lf 3691405331)) (lf 127008023044291) (lf 122060556402848)) (node (node (lf 6241361947) (lf 3375385) (lf 6241361947) (lf 6241361947)) (node (lf 35737953558581) (lf 15704342545) (lf 35737953558581) (lf 35737953558581)) (lf 5436465227) (lf 135805324288199)) (node (node (lf 55528088969251) (lf 3473729) (lf 55528088969251) (lf 55528088969251)) (node (lf 68723570860077) (lf 128655343566906) (lf 68723570860077) (lf 68723570860077)) (lf 119311307415701) (lf 68726792478821))) (node (node (node (lf 647199) (lf 1085498367919587504) (lf 647199) (lf 647199)) (node (lf 12685025453) (lf 3449251) (lf 12685025453) (lf 12685025453)) (lf 869298094524989600) (lf 12839492372788972978204)) (node (node (lf 47832447000599) (lf 1024121) (lf 47832447000599) (lf 47832447000599)) (node (lf 33538661834789) (lf 12080021511) (lf 33538661834789) (lf 33538661834789)) (lf 12101532535098593296392) (lf 15772459235)) (node (node (lf 14832607389) (lf 3178789) (lf 14832607389) (lf 14832607389)) (node (lf 35737953443865) (lf 15301640216) (lf 35737953443865) (lf 35737953443865)) (lf 14966972619) (lf 62129454243881)) (node (node (lf 1026919682631049348) (lf 3375437) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 139100906021037) (lf 126458065109076) (lf 139100906021037) (lf 139100906021037)) (lf 119311441748119) (lf 132507057873101)))) (node (node (node (node (lf 1204359) (lf 1957999) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 3391835) (lf 22542605918217) (lf 22542605918217)) (node (lf 34638576148527) (lf 131956697071716) (lf 34638576148527) (lf 34638576148527)) (lf 66526426882073)) (node (node (lf 1204243) (lf 16712130775) (lf 1204243) (lf 1204243)) (node (lf 12819243183) (lf 57349) (lf 12819243183) (lf 12819243183)) (lf 6778560579) (lf 52232909938767)) (node (node (lf 84628054252196339615170568) (lf 3326211) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 846777897163456660) (lf 16107044871) (lf 846777897163456660) (lf 846777897163456660)) (lf 1053955576194228418) (lf 128108474425509)) (node (node (lf 12819095703) (lf 3211569) (lf 12819095703) (lf 12819095703)) (node (lf 67623924883483) (lf 102266661453876) (lf 67623924883483) (lf 67623924883483)) (lf 6107619411) (lf 136355549880548))) (node (node (node (lf 188423) (lf 132507192058031) (lf 188423) (lf 188423)) (node (lf 102816082665643) (lf 3506533) (lf 102816082665643) (lf 102816082665643)) (lf 864796144299327646) (lf 104576584825608357357961242)) (node (node (lf 14161240211) (lf 1024123) (lf 14161240211) (lf 14161240211)) (node (lf 132503030849709) (lf 12885426181) (lf 132503030849709) (lf 132503030849709)) (lf 1026937276964839556) (lf 14967087321)) (node (node (lf 102815008776339) (lf 3244303) (lf 102815008776339) (lf 102815008776339)) (node (lf 135802505339063) (lf 12885426193) (lf 135802505339063) (lf 135802505339063)) (lf 14027432139) (lf 61029808365607)) (node (node (lf 6644129827) (lf 3359035) (lf 6644129827) (lf 6644129827)) (node (lf 855787295844221082) (lf 125356540198966) (lf 855787295844221082) (lf 855787295844221082)) (lf 51133264076883) (lf 131407411962027))) (node (node (node (lf 1417361) (lf 111225344864161882050265136) (lf 1417361) (lf 1417361)) (node (lf 7315234859) (lf 3408241) (lf 7315234859) (lf 7315234859)) (lf 106115691389105) (lf 999920078253801626)) (node (node (lf 117110136283283) (lf 14020088513050138345532) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550840499) (lf 16643981317) (lf 12550840499) (lf 12550840499)) (lf 1035945575395639430) (lf 1859683)) (node (node (lf 4093878293) (lf 3490073) (lf 4093878293) (lf 4093878293)) (node (lf 35737953558569) (lf 16643981329) (lf 35737953558569) (lf 35737953558569)) (lf 5302214727) (lf 9076870068535266394278)) (node (node (lf 55528894308389) (lf 3211591) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723839311925) (lf 116561118134336) (lf 68723839311925) (lf 68723839311925)) (lf 972894631594852500) (lf 68726792478765))) (node (node (node (lf 1695889) (lf 1085497268139327664) (lf 1695889) (lf 1695889)) (node (lf 15906349229) (lf 3187075) (lf 15906349229) (lf 15906349229)) (lf 6644342851) (lf 16980353243)) (node (node (lf 84023517438318590189256710) (lf 991297) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11363464596172608782372) (lf 12482723847) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 58829979623499) (lf 15504007363)) (node (node (lf 2214846487) (lf 3211559) (lf 2214846487) (lf 2214846487)) (node (lf 106115288719541) (lf 16643981336) (lf 106115288719541) (lf 106115288719541)) (lf 16040845519) (lf 66528037642341)) (node (node (lf 30239724216359) (lf 3211601) (lf 30239724216359) (lf 30239724216359)) (node (lf 139101174472885) (lf 138552693194836) (lf 139101174472885) (lf 139101174472885)) (lf 122609976631495) (lf 130307900350637)))) (node (node (node (node (lf 1597587) (lf 7584211047) (lf 1597587) (lf 1597587)) (node (lf 89464347790445215167578120) (lf 3195229) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 4228341791) (lf 131956831289446) (lf 4228341791) (lf 4228341791)) (lf 8120901657)) (node (node (lf 5570207763) (lf 16577650871) (lf 5570207763) (lf 5570207763)) (node (lf 16040452267) (lf 1187845) (lf 16040452267) (lf 16040452267)) (lf 6778626117) (lf 6376087583)) (node (node (lf 32437673631771) (lf 3482023) (lf 32437673631771) (lf 32437673631771)) (node (lf 31339772698647) (lf 16912449543) (lf 31339772698647) (lf 31339772698647)) (lf 1679437) (lf 130307766132901)) (node (node (lf 1318945) (lf 3375413) (lf 1318945) (lf 1318945)) (node (lf 94905178115550791936065562) (lf 119858847760436) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 6107586579) (lf 59930565173323))) (node (node (node (lf 1368199) (lf 1080995317913796782) (lf 1368199) (lf 1368199)) (node (lf 129205167038635) (lf 3424615) (lf 129205167038635) (lf 129205167038635)) (lf 1581121) (lf 122610379350219)) (node (node (lf 46730922074131) (lf 1007723) (lf 46730922074131) (lf 46730922074131)) (node (lf 1080961229026328720) (lf 14362001413) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 5839118407) (lf 14967054497)) (node (node (lf 837756402579759250) (lf 3490067) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 135802505322663) (lf 14362001425) (lf 135802505322663) (lf 135802505322663)) (lf 14027432133) (lf 13208337187768711561254)) (node (node (lf 12013838499) (lf 3522875) (lf 12013838499) (lf 12013838499)) (node (lf 1548349) (lf 136351656640566) (lf 1548349) (lf 1548349)) (lf 12544200349672429731908) (lf 1071986469458690218))) (node (node (node (lf 1679493) (lf 132507192074449) (lf 1679493) (lf 1679493)) (node (lf 4094009381) (lf 3391859) (lf 4094009381) (lf 4094009381)) (lf 106115557171361) (lf 51133398294605)) (node (node (lf 954862087049461892) (lf 16980345020) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12282388643) (lf 139271) (lf 12282388643) (lf 12282388643)) (lf 5973352519) (lf 6778806307)) (node (node (lf 10537361557) (lf 3244315) (lf 10537361557) (lf 10537361557)) (node (lf 66524279136297) (lf 327704) (lf 66524279136297) (lf 66524279136297)) (lf 7449731143) (lf 9076870067985174806694)) (node (node (lf 88255274414894044026257412) (lf 3424585) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 95509714830349899919622172) (lf 126456722931776) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 52232641470535) (lf 68727060930605))) (node (node (node (lf 1433759) (lf 811091) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 3416479) (lf 3288719399) (lf 3288719399)) (lf 13356277955) (lf 121510733455517)) (node (node (lf 118209782210711) (lf 8389533761) (lf 118209782210711) (lf 118209782210711)) (node (lf 11363464596172608667668) (lf 14227767303) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 12175328513094859710530) (lf 8634112179769926238370)) (node (node (lf 6375596059) (lf 3408169) (lf 6375596059) (lf 6375596059)) (node (lf 105565532897460) (lf 12482723880) (lf 105565532897460) (lf 105565532897460)) (lf 7583965261) (lf 66527500738601)) (node (node (lf 56628540203047) (lf 3391829) (lf 56628540203047) (lf 56628540203047)) (node (lf 139100905971869) (lf 128657222615126) (lf 139100905971869) (lf 139100905971869)) (lf 9076798002144061571270) (lf 132507057823949))))) (node (node (node (node (node (lf 286725) (lf 139104127590573) (lf 286725) (lf 286725)) (node (lf 127005875298467) (lf 3359063) (lf 127005875298467) (lf 127005875298467)) (node (lf 9298010295745849426076) (lf 126458467762266) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 9076798001593970114710)) (node (node (lf 139273) (lf 2023635) (lf 139273) (lf 139273)) (node (lf 7449468971) (lf 3408255) (lf 7449468971) (lf 7449468971)) (lf 14161600707) (lf 14832803997)) (node (node (lf 13745439023113) (lf 3195139) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916265447573) (lf 14630838362) (lf 103916265447573) (lf 103916265447573)) (lf 129206375243971) (lf 13134568226422340206660)) (node (node (lf 10805829787) (lf 3162411) (lf 10805829787) (lf 10805829787)) (node (lf 34638710399019) (lf 15301640232) (lf 34638710399019) (lf 34638710399019)) (lf 16174948557) (lf 132506789404901))) (node (node (node (lf 172037) (lf 7449960495) (lf 172037) (lf 172037)) (node (lf 58827026571307) (lf 3342687) (lf 58827026571307) (lf 58827026571307)) (node (lf 106115691405487) (lf 138554169589866) (lf 106115691405487) (lf 106115691405487)) (lf 136354006221012)) (node (node (lf 10403094675) (lf 136905775456441) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 1089576) (lf 1450033) (lf 1450033)) (lf 125907840311491) (lf 14967070927)) (node (node (lf 10404368998033204142098) (lf 3195149) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11437260579666835947542) (lf 1187880) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 5436448837) (lf 1044961022799544484)) (node (node (lf 12953329821) (lf 3522869) (lf 12953329821) (lf 12953329821)) (node (lf 103916399648923) (lf 136351522422836) (lf 103916399648923) (lf 103916399648923)) (lf 14698602707) (lf 109412288176133265261609034))) (node (node (node (lf 630801) (lf 7584211053) (lf 630801) (lf 630801)) (node (lf 837765199746654370) (lf 3391851) (lf 837765199746654370) (lf 837765199746654370)) (lf 35738221944865) (lf 122610245066955)) (node (node (lf 46732801155093) (lf 8255135803) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187603) (lf 15301910628) (lf 3557187603) (lf 3557187603)) (lf 98531217821735768159698950) (lf 14564335777)) (node (node (lf 2214830107) (lf 3211543) (lf 2214830107) (lf 2214830107)) (node (lf 9076653869361651826838) (lf 15302008932) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15906611405) (lf 135805726957799)) (node (node (lf 8338730055520019054755) (lf 3350935) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 33539064504365) (lf 119859250413626) (lf 33539064504365) (lf 33539064504365)) (lf 121510330785941) (lf 62129722712165))) (node (node (node (lf 253969) (lf 132507057660081) (lf 253969) (lf 253969)) (node (lf 12684992683) (lf 3252619) (lf 12684992683) (lf 12684992683)) (lf 869299194305118368) (lf 68725718556749)) (node (node (lf 47830433718291) (lf 778303) (lf 47830433718291) (lf 47830433718291)) (node (lf 1482805) (lf 1105944) (lf 1482805) (lf 1482805)) (lf 12101460473105837752328) (lf 7181459491)) (node (node (lf 14832378013) (lf 3244321) (lf 14832378013) (lf 14832378013)) (node (lf 31339638497305) (lf 14227767320) (lf 31339638497305) (lf 31339638497305)) (lf 14966989007) (lf 57731273498665)) (node (node (lf 810742502000967812) (lf 3195211) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 103916399665325) (lf 117661971955796) (lf 103916399665325) (lf 103916399665325)) (lf 12617969311018801217558) (lf 110016824881924623227781164)))) (node (node (node (node (lf 1204357) (lf 9298240007368015970476) (lf 1204357) (lf 1204357)) (node (lf 1035927981061849222) (lf 3490135) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 35738356244511) (lf 138553095848026) (lf 35738356244511) (lf 35738356244511)) (lf 48934106603545)) (node (node (lf 1319057) (lf 1728691) (lf 1319057) (lf 1319057)) (node (lf 91277957943850287122169894) (lf 3178881) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 8338874188302428700867) (lf 139103053717661)) (node (node (lf 48932092846103) (lf 3260675) (lf 48932092846103) (lf 48932092846103)) (node (lf 846777897163571348) (lf 15436144742) (lf 846777897163571348) (lf 846777897163571348)) (lf 129207314800843) (lf 13134568226422339960868)) (node (node (lf 10671579287) (lf 3309867) (lf 10671579287) (lf 10671579287)) (node (lf 34638576115755) (lf 16643981352) (lf 34638576115755) (lf 34638576115755)) (lf 6107603027) (lf 131957033582820))) (node (node (node (lf 1351813) (lf 132507192090831) (lf 1351813) (lf 1351813)) (node (lf 10994520702001000833058) (lf 3391845) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 105015911309487) (lf 52232909905995)) (node (node (lf 12013723795) (lf 136905708208312) (lf 12013723795) (lf 12013723795)) (node (lf 62126769446953) (lf 12214902838) (lf 62126769446953) (lf 62126769446953)) (lf 1026932878448541828) (lf 122610245099727)) (node (node (lf 102814874558611) (lf 3326221) (lf 102814874558611) (lf 102814874558611)) (node (lf 101717107957927) (lf 12215001142) (lf 101717107957927) (lf 101717107957927)) (lf 7315497029) (lf 57731273482311)) (node (node (lf 3422855203) (lf 3473719) (lf 3422855203) (lf 3422855203)) (node (lf 105015911211163) (lf 116560447045686) (lf 105015911211163) (lf 105015911211163)) (lf 14698569875) (lf 131407546245291))) (node (node (node (lf 630813) (lf 7584194609) (lf 630813) (lf 630813)) (node (lf 3288703019) (lf 3178861) (lf 3288703019) (lf 3288703019)) (lf 106115691421881) (lf 999920078253867210)) (node (node (lf 83418980840616371454885892) (lf 8389500989) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3959840803) (lf 15704563818) (lf 3959840803) (lf 3959840803)) (lf 127008023109831) (lf 122060556337312)) (node (node (lf 2214830101) (lf 3408153) (lf 2214830101) (lf 2214830101)) (node (lf 31339772813353) (lf 15704662122) (lf 31339772813353) (lf 31339772813353)) (lf 5436465223) (lf 135805324288167)) (node (node (lf 55528894275619) (lf 3547567) (lf 55528894275619) (lf 55528894275619)) (node (lf 68723570860061) (lf 131953878499386) (lf 68723570860061) (lf 68723570860061)) (lf 121510330671253) (lf 59930565189709))) (node (node (node (lf 9961593105864873607174) (lf 8892402629997261095088) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906250925) (lf 3473785) (lf 15906250925) (lf 15906250925)) (lf 1597507) (lf 12839492372788570325020)) (node (node (lf 47832446984211) (lf 1024113) (lf 47832446984211) (lf 47832446984211)) (node (lf 33538661834773) (lf 12080701492) (lf 33538661834773) (lf 33538661834773)) (lf 12101532535098593280008) (lf 15369789635)) (node (node (lf 8117414157133615939732) (lf 3227941) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524816023593) (lf 15435874328) (lf 66524816023593) (lf 66524816023593)) (lf 16040714443) (lf 8121032807)) (node (node (lf 1368103) (lf 3359055) (lf 1368103) (lf 1368103)) (node (lf 139100906021021) (lf 128657088397396) (lf 139100906021021) (lf 139100906021021)) (lf 122610110881991) (lf 132507057873069)))) (node (node (node (node (lf 1335431) (lf 62129856929895) (lf 1335431) (lf 1335431)) (node (lf 57727649128487) (lf 3440987) (lf 57727649128487) (lf 57727649128487)) (node (lf 34638576148511) (lf 136354743648356) (lf 34638576148511) (lf 34638576148511)) (lf 8120901717)) (node (node (lf 1543675923) (lf 16712130743) (lf 1543675923) (lf 1543675923)) (node (lf 16040468655) (lf 1105925) (lf 16040468655) (lf 16040468655)) (lf 46734412128323) (lf 6376087639)) (node (node (lf 84628054252200188107210760) (lf 3350935) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1499191) (lf 16107233392) (lf 1499191) (lf 1499191)) (lf 1053962173398221003) (lf 130307497681093)) (node (node (lf 14966579351) (lf 3244337) (lf 14966579351) (lf 14966579351)) (node (lf 94905178124558541550665770) (lf 105565196386356) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 5839151171) (lf 1925227))) (node (node (node (lf 319495) (lf 131407411994831) (lf 319495) (lf 319495)) (node (lf 129204361732267) (lf 3539301) (lf 129204361732267) (lf 129204361732267)) (lf 864796144299262110) (lf 104576584825608357357895706)) (node (node (lf 7748434236364146507923) (lf 8389615723) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607919) (lf 12885991488) (lf 132504104607919) (lf 132504104607919)) (lf 1630279) (lf 14967087313)) (node (node (lf 120407194820755) (lf 3260687) (lf 120407194820755) (lf 120407194820755)) (node (lf 101717107859607) (lf 12886089792) (lf 101717107859607) (lf 101717107859607)) (lf 13758980293) (lf 56631493189671)) (node (node (lf 87650737709102135901454371) (lf 3391803) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 855787295844155546) (lf 126456051843126) (lf 855787295844155546) (lf 855787295844155546)) (lf 48933972369429) (lf 131407411765419))) (node (node (node (lf 1679505) (lf 132507192107241) (lf 1679505) (lf 1679505)) (node (lf 3288703013) (lf 3441009) (lf 3288703013) (lf 3288703013)) (lf 106115691389089) (lf 990912328639266970)) (node (node (lf 117110136348821) (lf 139104127525053) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148170915) (lf 16644087928) (lf 12148170915) (lf 12148170915)) (lf 1035945575865442438) (lf 6913040483)) (node (node (lf 6241361941) (lf 3522841) (lf 6241361941) (lf 6241361941)) (node (lf 35737953558553) (lf 16644186232) (lf 35737953558553) (lf 35737953558553)) (lf 6375989323) (lf 8781695141208057757862)) (node (node (lf 55528894341157) (lf 3227975) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723570810925) (lf 117660629778496) (lf 68723570810925) (lf 68723570810925)) (lf 990909030104334484) (lf 68727060930661))) (node (node (node (lf 1302663) (lf 1007715) (lf 1302663) (lf 1302663)) (node (lf 8707709976289488486564) (lf 3219847) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5570617411) (lf 14832853149)) (node (node (lf 84023517546408279781031942) (lf 925761) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11363464596172608782356) (lf 12483354682) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 58829979639883) (lf 15504007331)) (node (node (lf 4228128799) (lf 3227943) (lf 4228128799) (lf 4228128799)) (node (lf 136901614297269) (lf 16912449560) (lf 136901614297269) (lf 136901614297269)) (lf 8781650092566125297862) (lf 7584161893)) (node (node (lf 56628003282983) (lf 3244369) (lf 56628003282983) (lf 56628003282983)) (node (lf 139101174472877) (lf 119861129461846) (lf 139101174472877) (lf 139101174472877)) (lf 122609976631447) (lf 139104127639757)))) (node (node (node (node (lf 1597603) (lf 7449960551) (lf 1597603) (lf 1597603)) (node (lf 89464347826474012186542088) (lf 3277149) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 4228309039) (lf 136354877866086) (lf 4228309039) (lf 4228309039)) (lf 14564384981)) (node (node (lf 1812127763) (lf 1117028512710705334) (lf 1812127763) (lf 1812127763)) (node (lf 12819226791) (lf 1089553) (lf 12819226791) (lf 12819226791)) (lf 6778691653) (lf 6376054863)) (node (node (lf 50031738724379) (lf 3514795) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638307680279) (lf 16912539772) (lf 34638307680279) (lf 34638307680279)) (lf 5436448843) (lf 128108474179749)) (node (node (lf 35736342749209) (lf 3391797) (lf 35736342749209) (lf 35736342749209)) (node (lf 94905178124557991190806554) (lf 125356405981236) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 14430150867) (lf 59930565173291))) (node (node (node (lf 1630343) (lf 1080995317913600174) (lf 1630343) (lf 1630343)) (node (lf 102816082649251) (lf 3457383) (lf 102816082649251) (lf 102816082649251)) (lf 35738356260913) (lf 122610379350171)) (node (node (lf 46731190509587) (lf 1007707) (lf 46731190509587) (lf 46731190509587)) (node (lf 1466419) (lf 14362386518) (lf 1466419) (lf 1466419)) (lf 6912860231) (lf 14966988961)) (node (node (lf 981871590655615122) (lf 3178773) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 7010591510958326464662) (lf 14362484822) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14832771277) (lf 13208364209916567142438)) (node (node (lf 15235063971) (lf 3178813) (lf 15235063971) (lf 15235063971)) (node (lf 35738222026805) (lf 138550679928886) (lf 35738222026805) (lf 35738222026805)) (lf 12544200349672429731860) (lf 1071986469458493610))) (node (node (node (lf 1417373) (lf 132507192074417) (lf 1417373) (lf 1417373)) (node (lf 7315234853) (lf 3424627) (lf 7315234853) (lf 7315234853)) (lf 106115557105825) (lf 68725718605909)) (node (node (lf 954862087519248516) (lf 139104060407996) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12282388627) (lf 1187847) (lf 12282388627) (lf 12282388627)) (lf 5436399625) (lf 7181492323)) (node (node (lf 12684861595) (lf 3277083) (lf 12684861595) (lf 12684861595)) (node (lf 66524279136281) (lf 12080021528) (lf 66524279136281) (lf 66524279136281)) (lf 7449862223) (lf 1908841)) (node (node (lf 99517413499043) (lf 3457353) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557187765) (lf 128655746220096) (lf 106115557187765) (lf 106115557187765)) (lf 52232641470487) (lf 68726792429645))) (node (node (node (lf 1695903) (lf 811059) (lf 1695903) (lf 1695903)) (node (lf 4228259887) (lf 3441021) (lf 4228259887) (lf 4228259887)) (lf 13624713411) (lf 139103053766861)) (node (node (lf 819742003734659206) (lf 8121098305) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 103916265447603) (lf 14228185172) (lf 103916265447603) (lf 103916265447603)) (lf 113813212455107) (lf 1876069)) (node (node (lf 4228112407) (lf 3424553) (lf 4228112407) (lf 4228112407)) (node (lf 136351858475188) (lf 12885426216) (lf 136351858475188) (lf 136351858475188)) (lf 12396716465226540220432) (lf 7047258153)) (node (node (lf 88859811084653856798556166) (lf 3424597) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7084401006900703232156) (lf 131955757547606) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 8191327264458147414166) (lf 132507057823917))))) (node (node (node (node (node (lf 548869) (lf 9298240007368016167116) (lf 548869) (lf 548869)) (node (lf 127005875364007) (lf 3408215) (lf 127005875364007) (lf 127005875364007)) (node (lf 9298023808193998979228) (lf 128657491050586) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1777753)) (node (node (lf 270353) (lf 2023603) (lf 270353) (lf 270353)) (node (lf 4228243495) (lf 3441023) (lf 4228243495) (lf 4228243495)) (lf 15235342531) (lf 16980353229)) (node (node (lf 48929945346069) (lf 3219847) (lf 48929945346069) (lf 48929945346069)) (node (lf 101716973625493) (lf 15301640199) (lf 101716973625493) (lf 101716973625493)) (lf 129207314784459) (lf 13134568226422340206628)) (node (node (lf 10805829783) (lf 3195179) (lf 10805829783) (lf 10805829783)) (node (lf 34638710399003) (lf 15435874344) (lf 34638710399003) (lf 34638710399003)) (lf 1080978823360118928) (lf 136904835916005))) (node (node (node (lf 303109) (lf 7449927759) (lf 303109) (lf 303109)) (node (lf 58827831877675) (lf 3514795) (lf 58827831877675) (lf 58827831877675)) (node (lf 106115691405471) (lf 136355548954736) (lf 106115691405471) (lf 106115691405471)) (lf 1794139)) (node (node (lf 12013707411) (lf 136904835801273) (lf 12013707411) (lf 12013707411)) (node (lf 26941189365801) (lf 12080021509) (lf 26941189365801) (lf 26941189365801)) (lf 125908377182403) (lf 14967070879)) (node (node (lf 87421711769747) (lf 3244301) (lf 87421711769747) (lf 87421711769747)) (node (lf 11437233557518980268054) (lf 12080021521) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 6241787981) (lf 1062975421309026468)) (node (node (lf 864779649745649808) (lf 3359031) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 103916399583387) (lf 138550545711156) (lf 103916399583387) (lf 103916399583387)) (lf 14430134467) (lf 109412288176133265261609002))) (node (node (node (lf 237573) (lf 62129856946257) (lf 237573) (lf 237573)) (node (lf 1053937981860438178) (lf 3441003) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 4362575905) (lf 122610245066907)) (node (node (lf 46732801187861) (lf 2072701) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959873587) (lf 15435874309) (lf 3959873587) (lf 3959873587)) (lf 118211393151171) (lf 122060556402896)) (node (node (lf 1946378261) (lf 3227927) (lf 1946378261) (lf 1946378261)) (node (lf 9076653868811560468630) (lf 15435874321) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8707854109071898132676) (lf 131407277777095)) (node (node (lf 1351717) (lf 3408193) (lf 1351717) (lf 1351717)) (node (lf 33539064504349) (lf 125356808634426) (lf 33539064504349) (lf 33539064504349)) (lf 121510599237829) (lf 68727060930667))) (node (node (node (lf 385041) (lf 132506789224625) (lf 385041) (lf 385041)) (node (lf 15906218155) (lf 3375481) (lf 15906218155) (lf 15906218155)) (lf 869299194305052832) (lf 68725718556701)) (node (node (lf 30238650343447) (lf 7449862207) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339638579237) (lf 327687) (lf 31339638579237) (lf 31339638579237)) (lf 12101532530699875680264) (lf 106993846205060452603936802)) (node (node (lf 12684861589) (lf 3277089) (lf 12684861589) (lf 12684861589)) (node (lf 66524279119913) (lf 14362001432) (lf 66524279119913) (lf 66524279119913)) (lf 16040730831) (lf 66528037642343)) (node (node (lf 1026915284114751620) (lf 3244363) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 103916399665309) (lf 119860995244116) (lf 103916399665309) (lf 103916399665309)) (lf 12617996333166656798742) (lf 132507057873125)))) (node (node (node (node (lf 1335429) (lf 9298226494919463764140) (lf 1335429) (lf 1335429)) (node (lf 1035927981531652230) (lf 3539287) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 4362592315) (lf 126459138850916) (lf 4362592315) (lf 4362592315)) (lf 8120901719)) (node (node (lf 1450129) (lf 135255098540210) (lf 1450129) (lf 1450129)) (node (lf 11879702699) (lf 3211649) (lf 11879702699) (lf 11879702699)) (lf 1613893) (lf 9298154428528259072156)) (node (node (lf 84626873552489231146975240) (lf 3285391) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 828761849185206420) (lf 15704342535) (lf 828761849185206420) (lf 828761849185206420)) (lf 129207314768067) (lf 130307766132963)) (node (node (lf 12819095707) (lf 3457327) (lf 12819095707) (lf 12819095707)) (node (lf 34638576050203) (lf 16912449576) (lf 34638576050203) (lf 34638576050203)) (lf 5704933443) (lf 136355080093924))) (node (node (node (lf 1613957) (lf 132507192090799) (lf 1613957) (lf 1613957)) (node (lf 10994736874783114616866) (lf 3424613) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 105015911309471) (lf 52232909905947)) (node (node (lf 14161207443) (lf 1121531562716496056) (lf 14161207443) (lf 14161207443)) (node (lf 91882494649641645491191824) (lf 12482723845) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1026937276495052932) (lf 122610245099679)) (node (node (lf 120407060603027) (lf 3162383) (lf 120407060603027) (lf 120407060603027)) (node (lf 101717107957911) (lf 12482723857) (lf 101717107957911) (lf 101717107957911)) (lf 7315628109) (lf 57731273482279)) (node (node (lf 2886000675) (lf 3506487) (lf 2886000675) (lf 2886000675)) (node (lf 102816351084699) (lf 117659958689846) (lf 102816351084699) (lf 102816351084699)) (lf 8043744303020015894674) (lf 130307900334251))) (node (node (node (lf 9887797121271134814212) (lf 62129722499121) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3020251173) (lf 3342701) (lf 3020251173) (lf 3020251173)) (lf 106115691421873) (lf 8191345281055680184474)) (node (node (lf 99516339626131) (lf 8389369917) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959840787) (lf 16107044869) (lf 3959840787) (lf 3959840787)) (lf 963883583311200390) (lf 122060287901856)) (node (node (lf 4093911069) (lf 3424537) (lf 4093911069) (lf 4093911069)) (node (lf 31339772813337) (lf 16107044881) (lf 31339772813337) (lf 31339772813337)) (lf 6376005711) (lf 128108608413863)) (node (node (lf 29140078370853) (lf 3457347) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738221977645) (lf 136351925076026) (lf 35738221977645) (lf 35738221977645)) (lf 990910679573217476) (lf 59930565189677))) (node (node (node (lf 1302673) (lf 1085498367919390896) (lf 1302673) (lf 1302673)) (node (lf 12684992677) (lf 3506553) (lf 12684992677) (lf 12684992677)) (lf 4765294659) (lf 14832853205)) (node (node (lf 47832447049751) (lf 1024065) (lf 47832447049751) (lf 47832447049751)) (node (lf 29140480991253) (lf 12214255623) (lf 29140480991253) (lf 29140480991253)) (lf 1663051) (lf 15369789603)) (node (node (lf 1302559) (lf 3309861) (lf 1302559) (lf 1302559)) (node (lf 66524816023577) (lf 15704342552) (lf 66524816023577) (lf 66524816023577)) (lf 14966972615) (lf 66527500754985)) (node (node (lf 30239321546787) (lf 3539279) (lf 30239321546787) (lf 30239321546787)) (node (lf 106115557138605) (lf 131955623329876) (lf 106115557138605) (lf 106115557138605)) (lf 135804653084887) (lf 139104127639781)))) (node (node (node (node (lf 1597575) (lf 7584211051) (lf 1597575) (lf 1597575)) (node (lf 89462576903014139050622984) (lf 3490139) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 4228341815) (lf 138553766936676) (lf 4228341815) (lf 4228341815)) (lf 5973385241)) (node (node (lf 1812111379) (lf 16577781975) (lf 1812111379) (lf 1812111379)) (node (lf 11745452199) (lf 1089543) (lf 11745452199) (lf 11745452199)) (lf 55531042021443) (lf 52232909938719)) (node (node (lf 84628054252200188107194376) (lf 3416479) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 31339772796951) (lf 16643981319) (lf 31339772796951) (lf 31339772796951)) (lf 1053962173263995074) (lf 125909316706469)) (node (node (lf 14966841503) (lf 3260721) (lf 14966841503) (lf 14966841503)) (node (lf 94905178124558541550665754) (lf 116560312827956) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 5839151123) (lf 61030211084363))) (node (node (node (lf 581639) (lf 131407411994799) (lf 581639) (lf 581639)) (node (lf 102815948431523) (lf 3359079) (lf 102815948431523) (lf 102815948431523)) (lf 864796144030826654) (lf 104576584816600607743361050)) (node (node (lf 1220629) (lf 8389615707) (lf 1220629) (lf 1220629)) (node (lf 132504104607917) (lf 14227767301) (lf 132504104607917) (lf 132504104607917)) (lf 5839052867) (lf 14967087265)) (node (node (lf 120409073901723) (lf 3293455) (lf 120409073901723) (lf 120409073901723)) (node (lf 135802102669463) (lf 14227767313) (lf 135802102669463) (lf 135802102669463)) (lf 14832738507) (lf 13208364209916567371846)) (node (node (lf 11208532131) (lf 3440955) (lf 11208532131) (lf 11208532131)) (node (lf 846779546229620890) (lf 128655075131446) (lf 846779546229620890) (lf 846779546229620890)) (lf 46734814781461) (lf 129207851638955))) (node (node (node (lf 1286277) (lf 132507192107217) (lf 1286277) (lf 1286277)) (node (lf 4094042157) (lf 3482023) (lf 4094042157) (lf 4094042157)) (lf 106115691323553) (lf 999919527894007962)) (node (node (lf 810733704834072708) (lf 16980476124) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12148170899) (lf 16912449541) (lf 12148170899) (lf 12148170899)) (lf 7047012421) (lf 7181475939)) (node (node (lf 6241624093) (lf 3162395) (lf 6241624093) (lf 6241624093)) (node (lf 66524816023607) (lf 16912449553) (lf 66524816023607) (lf 66524816023607)) (lf 7449731147) (lf 9076843046387410583718)) (node (node (lf 88253503491431971867082756) (lf 3375433) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723570810909) (lf 119859653066816) (lf 68723570810909) (lf 68723570810909)) (lf 990910679573102740) (lf 62129722662989))) (node (node (node (lf 1433735) (lf 1007699) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 3375485) (lf 1433647) (lf 1433647)) (lf 6644392003) (lf 121510733455565)) (node (node (lf 100615985488019) (lf 8389599345) (lf 100615985488019) (lf 100615985488019)) (node (lf 11363446580124630417428) (lf 12885426183) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 58829979607107) (lf 15772442819)) (node (node (lf 6375612447) (lf 3260711) (lf 6375612447) (lf 6375612447)) (node (lf 136902151184567) (lf 12080021544) (lf 136902151184567) (lf 136902151184567)) (lf 1712209) (lf 62129454227497)) (node (node (lf 56628540153895) (lf 3342673) (lf 56628540153895) (lf 56628540153895)) (node (lf 139101174472861) (lf 125358687682646) (lf 139101174472861) (lf 139101174472861)) (lf 118211661586583) (lf 139104127639725)))) (node (node (node (node (lf 873787397950718084) (lf 61030076833871) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89464347826477860678582280) (lf 3342685) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 4228309023) (lf 138553901154406) (lf 4228309023) (lf 4228309023)) (lf 136903762043093)) (node (node (lf 3422773267) (lf 2039929) (lf 3422773267) (lf 3422773267)) (node (lf 16040452263) (lf 1187973) (lf 16040452263) (lf 16040452263)) (lf 55531042086981) (lf 6376054815)) (node (node (lf 50031738740763) (lf 3547567) (lf 50031738740763) (lf 50031738740763)) (node (lf 30239992635415) (lf 196625) (lf 30239992635415) (lf 30239992635415)) (lf 5167996997) (lf 130307497435301)) (node (node (lf 35736342732825) (lf 3424565) (lf 35736342732825) (lf 35736342732825)) (node (lf 105016045559979) (lf 126455917625396) (lf 105016045559979) (lf 105016045559979)) (lf 14698586323) (lf 59930564976683))) (node (node (node (lf 2751668233) (lf 1080995317645164718) (lf 2751668233) (lf 2751668233)) (node (lf 129204361715875) (lf 3506535) (lf 129204361715875) (lf 129204361715875)) (lf 35738356260897) (lf 121510733439179)) (node (node (lf 46732801122323) (lf 1007675) (lf 46732801122323) (lf 46732801122323)) (node (lf 3691421747) (lf 14630469637) (lf 3691421747) (lf 3691421747)) (lf 6912925767) (lf 14832836817)) (node (node (lf 981886983952629915) (lf 3227925) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9076653869361651925158) (lf 14630469649) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15906513101) (lf 13208364209366475784230)) (node (node (lf 11476983971) (lf 3195197) (lf 11476983971) (lf 11476983971)) (node (lf 35738222026797) (lf 105565599039546) (lf 35738222026797) (lf 35738222026797)) (lf 12544182333624451366932) (lf 1062978719843958954))) (node (node (node (lf 1679517) (lf 132507191877809) (lf 1679517) (lf 1679517)) (node (lf 7315365933) (lf 3473779) (lf 7315365933) (lf 7315365933)) (lf 106115288670369) (lf 51133398294557)) (node (node (lf 1237015) (lf 139104060407996) (lf 1237015) (lf 1237015)) (node (lf 12550824099) (lf 1105937) (lf 12550824099) (lf 12550824099)) (lf 5973254153) (lf 6913024067)) (node (node (lf 14832345243) (lf 3522847) (lf 14832345243) (lf 14832345243)) (node (lf 35737953542185) (lf 12214255640) (lf 35737953542185) (lf 35737953542185)) (lf 100949364644900102929465414) (lf 62129454243941)) (node (node (lf 125905692565667) (lf 3490121) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115557187757) (lf 131954281152576) (lf 106115557187757) (lf 106115557187757)) (lf 47834326425623) (lf 68726792429613))) (node (node (node (lf 1695919) (lf 679987) (lf 1695919) (lf 1695919)) (node (lf 7449485359) (lf 3473789) (lf 7449485359) (lf 7449485359)) (lf 14161584323) (lf 139103053766813)) (node (node (lf 963857191810515078) (lf 1729450434685173824) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 101716973740197) (lf 14362001415) (lf 101716973740197) (lf 101716973740197)) (lf 120410416455883) (lf 59930162520101)) (node (node (lf 6375596055) (lf 3457321) (lf 6375596055) (lf 6375596055)) (node (lf 136352328261814) (lf 14227767336) (lf 136352328261814) (lf 136352328261814)) (lf 14027448525) (lf 66528037642281)) (node (node (lf 88859811120685952352403462) (lf 3473749) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 9298023808194401697964) (lf 136353804124246) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 9076798002144061571222) (lf 139104396091597))))) (node (node (node (node (node (lf 548883) (lf 9298240007368016167084) (lf 548883) (lf 548883)) (node (lf 819750800901554310) (lf 3424599) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1564735) (lf 131956025983066) (lf 1564735) (lf 1564735)) (lf 5973401685)) (node (node (lf 401425) (lf 1859795) (lf 401425) (lf 401425)) (node (lf 7449468967) (lf 3473791) (lf 7449468967) (lf 7449468967)) (lf 14161633475) (lf 16980353181)) (node (node (lf 31338296188951) (lf 3227907) (lf 31338296188951) (lf 31338296188951)) (node (lf 103915996881045) (lf 15301927012) (lf 103915996881045) (lf 103915996881045)) (lf 120410416439491) (lf 13134550210374361710628)) (node (node (lf 12819112095) (lf 3244331) (lf 12819112095) (lf 12819112095)) (node (lf 33539064487963) (lf 15704342568) (lf 33539064487963) (lf 33539064487963)) (lf 1728595) (lf 136905372803303))) (node (node (node (lf 565253) (lf 7449927727) (lf 565253) (lf 565253)) (node (lf 58827831894059) (lf 3342691) (lf 58827831894059) (lf 58827831894059)) (node (lf 106115691372719) (lf 138554572243056) (lf 106115691372719) (lf 106115691372719)) (lf 52233044189211)) (node (node (lf 14161191059) (lf 136905708339416) (lf 14161191059) (lf 14161191059)) (node (lf 35737416622121) (lf 12080685108) (lf 35737416622121) (lf 35737416622121)) (lf 125908377247941) (lf 14967038159)) (node (node (lf 102815008792731) (lf 3260685) (lf 102815008792731) (lf 102815008792731)) (node (lf 11437260579666835849238) (lf 12080783412) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7315529805) (lf 1062977070777794724)) (node (node (lf 2617548835) (lf 3408183) (lf 2617548835) (lf 2617548835)) (node (lf 105015911276715) (lf 102266795671606) (lf 105015911276715) (lf 105015911276715)) (lf 14430134419) (lf 109412288176132714901618730))) (node (node (node (lf 368645) (lf 7584211025) (lf 368645) (lf 368645)) (node (lf 1053944579064422562) (lf 3457387) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 4362477601) (lf 122610245001371)) (node (node (lf 83417800140907063963435012) (lf 8389615725) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3691405347) (lf 15436128358) (lf 3691405347) (lf 3691405347)) (lf 127007486173379) (lf 999920078052524192)) (node (node (lf 4093878299) (lf 3277079) (lf 4093878299) (lf 4093878299)) (node (lf 1515577) (lf 15436226662) (lf 1515577) (lf 1515577)) (lf 1695823) (lf 131407277777063)) (node (node (lf 29139809902627) (lf 3440961) (lf 29139809902627) (lf 29139809902627)) (node (lf 68723570860085) (lf 126456320278586) (lf 68723570860085) (lf 68723570860085)) (lf 121510599237781) (lf 62129722712141))) (node (node (node (lf 647185) (lf 1085498367919587536) (lf 647185) (lf 647185)) (node (lf 11879686309) (lf 3408249) (lf 11879686309) (lf 11879686309)) (lf 869299194036617376) (lf 12839352759550854397980)) (node (node (lf 47830836387863) (lf 1720442135247568958) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339638579221) (lf 1105960) (lf 31339638579221) (lf 31339638579221)) (lf 12101532535097922191368) (lf 15504023779)) (node (node (lf 14832345237) (lf 3391779) (lf 14832345237) (lf 14832345237)) (node (lf 66524279119897) (lf 14630469656) (lf 66524279119897) (lf 66524279119897)) (lf 13893198023) (lf 7584161895)) (node (node (lf 1026919682161262724) (lf 3342667) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 139100906021045) (lf 125358553464916) (lf 139100906021045) (lf 139100906021045)) (lf 12617996332616565440534) (lf 139104396091627)))) (node (node (node (node (lf 1597573) (lf 9298240007367613317292) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 3359067) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362592311) (lf 128658162139236) (lf 4362592311) (lf 4362592311)) (lf 5973401625)) (node (node (lf 1712273) (lf 16712130791) (lf 1712273) (lf 1712273)) (node (lf 11879702695) (lf 3309953) (lf 11879702695) (lf 11879702695)) (lf 5704818755) (lf 1826911)) (node (node (lf 84628054252200188107210772) (lf 3293443) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 846776247694688404) (lf 15704580202) (lf 846776247694688404) (lf 846776247694688404)) (lf 981897982156300482) (lf 128108474425541)) (node (node (lf 14966579355) (lf 3178801) (lf 14966579355) (lf 14966579355)) (node (lf 32439015923739) (lf 100067638165556) (lf 32439015923739) (lf 32439015923739)) (lf 5704933395) (lf 136355549880550))) (node (node (node (lf 73735) (lf 132507192058063) (lf 73735) (lf 73735)) (node (lf 96218878664867) (lf 3457381) (lf 96218878664867) (lf 96218878664867)) (lf 864796144299327662) (lf 104576584825608357357961290)) (node (node (lf 12013756563) (lf 136904768684216) (lf 12013756563) (lf 12013756563)) (node (lf 106114751783085) (lf 12483338298) (lf 106114751783085) (lf 106114751783085)) (lf 8412670172895966150788) (lf 1004422578034032798)) (node (node (lf 120409073885339) (lf 3211535) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015777091735) (lf 12483436602) (lf 105015777091735) (lf 105015777091735)) (lf 100344827939109294114947140) (lf 61029942616103)) (node (node (lf 3422871587) (lf 3522871) (lf 3422871587) (lf 3422871587)) (node (lf 855787295844221098) (lf 119858981978166) (lf 855787295844221098) (lf 855787295844221098)) (lf 1744981) (lf 130307900137643))) (node (node (node (lf 1286289) (lf 7583965233) (lf 1286289) (lf 1286289)) (node (lf 4094009387) (lf 3285391) (lf 4094009387) (lf 4094009387)) (lf 106115691421857) (lf 999920078253867162)) (node (node (lf 117108525670547) (lf 68726792364093) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282405043) (lf 16107217008) (lf 12282405043) (lf 12282405043)) (lf 1035941177349128326) (lf 120960776274080)) (node (node (lf 6241394717) (lf 3473689) (lf 6241394717) (lf 6241394717)) (node (lf 66524279136309) (lf 16107315312) (lf 66524279136309) (lf 66524279136309)) (lf 7449747535) (lf 9076870068535266394310)) (node (node (lf 55528357437477) (lf 3195205) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738221977629) (lf 138550948364346) (lf 35738221977629) (lf 35738221977629)) (lf 990910679573217428) (lf 68726792478797))) (node (node (node (lf 1433745) (lf 1085498367650955440) (lf 1433745) (lf 1433745)) (node (lf 15906218149) (lf 3539321) (lf 15906218149) (lf 15906218149)) (lf 5033730115) (lf 14832853197)) (node (node (lf 84022336846697872777953286) (lf 991345) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93089501971846011145191444) (lf 12214919222) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 58829174317131) (lf 15772475619)) (node (node (lf 2214846491) (lf 3162407) (lf 2214846491) (lf 2214846491)) (node (lf 66524279021593) (lf 16107044888) (lf 66524279021593) (lf 66524279021593)) (lf 16040714439) (lf 7047274537)) (node (node (lf 56627600613411) (lf 3178833) (lf 56627600613411) (lf 56627600613411)) (node (lf 106115557138589) (lf 136353669906516) (lf 106115557138589) (lf 106115557138589)) (lf 122610110881943) (lf 130307900350669)))) (node (node (node (node (lf 1335443) (lf 62129856929871) (lf 1335443) (lf 1335443)) (node (lf 89464347826477860678582308) (lf 3539291) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 4228341807) (lf 128658296356966) (lf 4228341807) (lf 4228341807)) (lf 66526426865689)) (node (node (lf 3422724115) (lf 16577781943) (lf 3422724115) (lf 3422724115)) (node (lf 12819226795) (lf 139269) (lf 12819226795) (lf 12819226795)) (lf 5704884293) (lf 6376087631)) (node (node (lf 1269787) (lf 3449251) (lf 1269787) (lf 1269787)) (node (lf 34638441930775) (lf 16644104312) (lf 34638441930775) (lf 34638441930775)) (lf 1053962173398212802) (lf 130307766132933)) (node (node (lf 8191210140627843104918) (lf 3309873) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 94905178124558541550600218) (lf 117659824472116) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 6107586627) (lf 61030211084331))) (node (node (node (lf 1237127) (lf 1080995317913796814) (lf 1237127) (lf 1237127)) (node (lf 129204227498147) (lf 3408231) (lf 129204227498147) (lf 129204227498147)) (lf 860289795624386718) (lf 104576584825607806998102042)) (node (node (lf 29138736029715) (lf 8389615675) (lf 29138736029715) (lf 29138736029715)) (node (lf 864788446912544912) (lf 14228168788) (lf 864788446912544912) (lf 864788446912544912)) (lf 6912794691) (lf 14967054545)) (node (node (lf 120409073868947) (lf 3326223) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015642742935) (lf 14228267092) (lf 105015642742935) (lf 105015642742935)) (lf 15906480331) (lf 13208364209916567371814)) (node (node (lf 11476967587) (lf 3506491) (lf 11476967587) (lf 11476967587)) (node (lf 855786745484361882) (lf 131953610063926) (lf 855786745484361882) (lf 855786745484361882)) (lf 48933972254741) (lf 1071986469458690250))) (node (node (node (lf 1417349) (lf 132507192107185) (lf 1417349) (lf 1417349)) (node (lf 7315267629) (lf 3359091) (lf 7315267629) (lf 7315267629)) (lf 106115557171377) (lf 1810525)) (node (node (lf 954848892909928580) (lf 16980476092) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550856883) (lf 16912523388) (lf 12550856883) (lf 12550856883)) (lf 4765294601) (lf 6778806339)) (node (node (lf 10805813403) (lf 3195163) (lf 10805813403) (lf 10805813403)) (node (lf 31339772715033) (lf 16912621692) (lf 31339772715033) (lf 31339772715033)) (lf 6375989319) (lf 9076870068535266164902)) (node (node (lf 88255274378863047984037892) (lf 3408201) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 95507501207548606221221916) (lf 125357211287616) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 1761367) (lf 62129722662957))) (node (node (node (lf 1695879) (lf 1007667) (lf 1695879) (lf 1695879)) (node (lf 3288719403) (lf 3391869) (lf 3288719403) (lf 3288719403)) (lf 97322144410151951708749891) (lf 139103053766869)) (node (node (lf 118209782145171) (lf 8389599297) (lf 118209782145171) (lf 118209782145171)) (node (lf 11363464594523139899412) (lf 12886007872) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 12175256455500821782594) (lf 15772442787)) (node (node (lf 2080595991) (lf 3375401) (lf 2080595991) (lf 2080595991)) (node (lf 136902151184565) (lf 12214255656) (lf 136902151184565) (lf 136902151184565)) (lf 7583965263) (lf 8121032805)) (node (node (lf 56628540137507) (lf 3375445) (lf 56628540137507) (lf 56628540137507)) (node (lf 139100905971885) (lf 126458199326806) (lf 139100905971885) (lf 139100905971885)) (lf 122609976533143) (lf 139104396091621)))) (node (node (node (node (lf 1089541) (lf 61030076833839) (lf 1089541) (lf 1089541)) (node (lf 89464347826477860678565896) (lf 3277151) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 96111964126363120197550110) (lf 131957099724906) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 16711885015)) (node (node (lf 82814444134824463330082835) (lf 1693419987324829752) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16040583343) (lf 1089560) (lf 16040583343) (lf 16040583343)) (lf 97926681115943859833552900) (lf 12913148743045081579550)) (node (node (lf 50031738707987) (lf 3383707) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638307581975) (lf 1187864) (lf 34638307581975) (lf 34638307581975)) (lf 6241755211) (lf 1062977070778040516)) (node (node (lf 10625612834976808796176) (lf 3473717) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 105016045559963) (lf 128654940913716) (lf 105016045559963) (lf 105016045559963)) (lf 14295916739) (lf 61030076801067))) (node (node (node (lf 237585) (lf 1076488969238724782) (lf 237585) (lf 237585)) (node (lf 129205167055019) (lf 3539303) (lf 129205167055019) (lf 129205167055019)) (lf 35738356162593) (lf 121510733439131)) (node (node (lf 29139004497941) (lf 8255266907) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959857203) (lf 14630821978) (lf 3959857203) (lf 3959857203)) (lf 56630687883331) (lf 14832836769)) (node (node (lf 981886983818403986) (lf 3277077) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9076653869361651925142) (lf 14630920282) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14832738501) (lf 128108608643271)) (node (node (lf 12013854883) (lf 3277117) (lf 12013854883) (lf 12013854883)) (node (lf 35738222026781) (lf 116560715481146) (lf 35738222026781) (lf 35738222026781)) (lf 12544200348022960848916) (lf 1071985919098699946))) (node (node (node (lf 1679533) (lf 132507057856721) (lf 1679533) (lf 1679533)) (node (lf 11879686315) (lf 3506547) (lf 11879686315) (lf 11879686315)) (lf 7121298999747529801888) (lf 68725718605901)) (node (node (lf 17044108140563) (lf 909407) (lf 17044108140563) (lf 17044108140563)) (node (lf 12550824083) (lf 1187975) (lf 12550824083) (lf 12550824083)) (lf 7046995977) (lf 6913024035)) (node (node (lf 10805813397) (lf 3178785) (lf 10805813397) (lf 10805813397)) (node (lf 35737953542169) (lf 12482723864) (lf 35737953542169) (lf 35737953542169)) (lf 14027448523) (lf 66527500755045)) (node (node (lf 125906229436579) (lf 3539273) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115557187741) (lf 136352327729216) (lf 106115557187741) (lf 106115557187741)) (lf 12617996333166656897094) (lf 110016382146554406048989228))) (node (node (node (lf 927837191354318982) (lf 1666398938913718322) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3154468903) (lf 3359103) (lf 3154468903) (lf 3154468903)) (lf 15235326147) (lf 14832804045)) (node (node (lf 963870385950048390) (lf 3162371) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103915996995733) (lf 14362402902) (lf 103915996995733) (lf 103915996995733)) (lf 129206509478091) (lf 55531981545509)) (node (node (lf 6375858207) (lf 3506473) (lf 6375858207) (lf 6375858207)) (node (lf 136352328261812) (lf 14362001448) (lf 136352328261812) (lf 136352328261812)) (lf 132505178595533) (lf 7584161833)) (node (node (lf 100617059360931) (lf 3490133) (lf 100617059360931) (lf 100617059360931)) (node (lf 9298023808194401697948) (lf 138552827412566) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 9076770979996205891734) (lf 139104396091565))))))
set_option maxRecDepth 524288 in
private def p2460513 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x331e48f89b0998b224c663455b99822a944498547196e2ac42218cc3155a0afc6628ce710e621d448f8a03146a156a661c2d719860d12662c547196e2ac4221843f19822a9415f8ce715023312666c893008a00044b8890512ae048409188c319a532de4498a9915260dd41a18429084e01fa4e9c109020e00940108cb713a5330e54c8a93085a10ac03f4cb784f200140748109020e05dc54b8a9119b605dc65b844719a205dc0228a970002280c6748123199a255265bc2791985001610981eb0212041c0bb80dd008a0094010800115222ae40028aa901e622644a08943120224144ab81210246230c65b8ad119822a94672899b122a25e4669821e99cb0afc66fc02500460bd266ac3751155334e0f58cc1154a0afc65d8ce7123e3314663c407087e0d0c1ba8ab099770a8c0cc8cba998b0a8c0cc89b1072632ee1dc844315620dd42344cb7804a008465d89d3843e0e46669897c85df139c1c6897e800b2ae41098109020e05dc54b802700420014548831d063e07d40f88ac5198e0e4456882ef10e621d44e9891513ae33124e9c895004e0094011899b13f228ac17a85bd0e0e2a9455a8ac10c3a1e1465f88ad06ee2ac2177c2a315722b140cc8045152e009c0128023004200140008a9105de01ac4978931120a24244ab89d30242130c27389d513ae247c48a89b1133632dc1c942ef854606640128023197227544eb891f122a26c44cd8cd507260bbc5568aa5197e2ac41ed837708d133561518199004a008c65bc3b908862ac4234897586ee0bd4552472d8f0a229a1c8c177020e04240f881f5198e335454b8a9119b50e3e273838d923627721c4c7ed11ad084e0f5810702ee0374012802304fe32dc1c6838f07120e44109897503ea2aa466f875b0e5a1cbc3b68ad11126330455282ef1332247c52b8a7f19ba2ae447385db10fd337e5548177196e0e241c78109020e0374672455b8982177c2ad873492eb084c0bb827f196e0e441c4838f071a07ac084810701ba011454b80250046000c0008a91158a33c455481fd112e25c44b98975120a242448689571262251c091806b01e61a442c88ce50eb633d45688cc1154a0bbc4cc891f1406295c66f4cf58eb61de456086e70ea21d5440884b30bbe239c679ca0714d22a12672c0250046008410f897912fa245448c899b14d63392678cac50212041c0748ab9112a331c3ad878119ba2b42677cab119c30ddc4544cdd8c3e229a663ca97004e009401080051522087c4bf891b13ba331665c84e700d6130c4988a6313a5084e0bb827f196e0e441c4838f03d6042408380dd008e011454b800300022a441098cc50246331c5548cdd157216446708ce7123e280c52b8ce900d624bc4828985045a33b636d887e99d712f42734ce98b221a4426085de99cf0094011899914ca33961778aa51982227c5684ce386e23322670c27f1987000c54881fd198625ba66fc5df09661d54368887e99bb000454885d701e6330c4a04cd78cae18ba663c04502ee000413f8cc50246084c0848107152e2a4407481f5198e2b4466b8cdb80d6330c4964cd98b1616f266bc21319ab04240838cb913b6334e48c8a6b113d334648f8a65113d333e44f8c7798ee266a663cab9158a32dc1c88389071e011454b8a91198e01ac496890112be32fc0cf4cc7808e011454b80250046000c65c89d7122a266c1778aa5198e32fc1168983199b24044af819e9973009c0108cb8998f13cc44a8045152e32fc6638995121a25940cf4ccb8b162ad2664c3f108d1331e5588377008e2a5c0138021055a205c2bb84eb13aa247c520884b11521e8c3c286d5158132fe44a8cbe998b2554661c90119753306167889306e60d0265fc2ab159a187c65ec787114d32ee4af8045152e111c0cf4cb989ce152c2754cb7808e01140018001024208ac4ad8989949e262265ac2bf078e0bc2659c2bd069607d417a873919632664657ca81146932b629f80609957126c3834ca98da61c12653c4a70b920c3c1f783ed00c1329645f858b10fd31fe29a8c7e9947166c30e85fc994309dc1154c9f8e461c842a087fb00c1327639187210a8212a2645c56f1915326e12087be99331b543e187a4992f0a7c417807e992b20a43df4c9393f228ac2de8707016a07141874c91911e2232647c6d50f921e8a646ca811481322e14f807e991314dc643c26500c1321629b8652990728d4640ca8112ed31fe29b88d498fb222c1d1864e98f71bb44464c79945631de53c8a6698eb03b40758c6e98e70c8439b8c71935628ee52a8a3a98df07dc0fc8c35986a0022636c3b1032a193a635c1370c9d31a648c8a2e98cf03a41914c6583ea0c8262ecc5d1405318e48a899b05e53186377888c98bf24544fc85ba98bb247c4fb4c5b83c61c9262cc75b114d315e33d806098ab0fac61d4c538f721efc138853700c1314614d81c2989f24bc491c04d120a248a626c8130e6d312e47f800898931bd428687bc988f0024622c04d11fe29c44904c4394e223fa620ca8113491dc63b88704987b30f44964c3f93c230f653889ee98771fd43f9806098730b441ed83b0986f141c2454c3580d6240c539892e986724bc0354917922e29ea618ca5715022992617c47f08f61eda616c5a50b4e0072615cc2b1826306c3ae8c24985730ac6068765182130ae3af87711831) (ReplayFast.packedGroup 6 0x253c48c897d114e2a843ad8025004207d410f8ac505561e1c566400582ee045c06e81070212001462c80e91552111c558866b19eb33d42108d2299eb33d469182d707c20ec26aec0250042355e6a888a88e57224c1ba88a91532007c1f882cf19820c2423481b504ce0ae43c481e48cd72ac45548199008a2a5c000819f12be25844808905125a255450c81210246164433586930e562b446ae8ad5004a355c6a98cb51549357644980250046359455282bf1ab91cae6b081991ac6101c01280230e56359654c8a93084e10a403f801f07e20b3c1b8846906120d0413381b503ca0ae410487f70b021e0c64b88668cd72ac45548025004619ac56883751a96118c55283b91aae0be2335c66b1ac323a456a466b8b222ac45548049008a2a5c0128023152223146b28aa5057e358417a89991342247c48d8a03141e27fc6aa866b0d26105c31785df0aa201aa6b2c3f106e2118a6b0c5910d2635846b1c897158a34b45504d61804a008c697872b954a0afc17a89991336247c48a8a0314ae29fc53385df10fe239c44f84b30da21cac408875b0e9e2b126afc8f115a135766ab82f49ab70f9c1d84d5985ae0cfa223cc5901d22aa40028109020e045c012802311e22b442238ad51aa62a946ab83d105f1355e44980250042266c4d08915123625e44ff8d55156a18844538d518eb635426aac02700463532223c0250046111c6a98aa505ea0be415d82bf07722ab4643ca99003e321a6a9c893004e0094011802106e622ac45486210eb62ad42c485bd13f224544bc8d5184362a826a7c4a700c1111e2238aa09a9b16242de4447933624544bc80250042111c10a4d4b91260b3c1b9833e9a93267c10d8d47923225f26a2c87f13322a0452b4d438d56142c32a4d41822e34fe45888bb15aa2af42d186710d42193a69dc4a10b993476401806098b331642038ab90212041c0bb80dd008a009c0128023004200045488d3b112234f45588d3f155203cc1ba8d2f12860cfc55289050576222c17a89571336268409189151236275c4ff8cd9156a187445685ff0eb6347269fcab1080e00140838177022e011c0228a97004a008c01080010636105420d8aad024230e44aa8aa512020bd44c7899b122a25e4550821504361dfc1564d3d82ee01140008a91081a103c09080f312ae29cc4a14d3b800a04240838ad1154234e63c08d289a6f1a2446a4d2794f229da65fc8e719ee266262ccab91a4e2b440028109020e05dc06e804500022a4465f8aa901e6250c4828957024231645504d358c3a22aa62cc891004a008c010861f1a662a9415f82f5133624544bc8c59043534ce1b988aa9a63320453f4cd9804e008c66c4cef8c3e22aa65fc8911a622a945508d33158a33bc190887b10fa32fc55883771a6a1d6c4544d359122009c01280230042086c4bc891513f228ac2de8707156a2b0430e8785115932fe4488027004a008c0108cbf042a187c4bc897f122a246c4fc89dd0b7a2ad42cd85ff0966229c3ad84e699df22440128021134a247c4bb8215043632fc3ad8cee9a671dbc4488027004a008c010821b12ee25e448f8915134a28d44fc832110f621f439c85bd09662ad430e859b0bfd34c60128023057a0bd41908c41133134ae48a8a369a4f0014083817700022a4469380f3128224044af8d2a9a5f0b3c1b8833e9a57011454b8d2a9a5b1db46944d279542011454b80011a4e247c4d28321058a04844aa890112be34ae478819e9a53009401083918722086a693c025004225dc3c0821a9a4b1ab43014005800a2a82691c8bd1559346e2ce8d1a9a43224c4544d1f8a1a195268ec4b309cd346e336864e934724744d14d19912a1dac5624d1787e6018268aca7913360bd2689c5bd1a23246c4ff4d0f896617fa686c7071a1716f4684ca2f14aa27f2683c9ff1a0b28944d04d0393ae340653c89f899ff31a44cf4cfd8c3e33ee44888a699f3166c30d85fd0d4222ec55e4cf7950229fa666c6d31999336e6578a64999b009c012870718f2227a65bca6914a5156e25d873484271b4c383400583d60424083817701ba009c0128023042600143ad855b01d22aa43c08ad1112633045528cb7199a21d443b82f51342246c4ff8cda99eb22c456a4ccd8a8e07ac6608aa51126066408b8a99008a2a5c0128023003e00045488ccd155a048416b895706820d144828375080e24bc558806b050e33d453f891f13320be41dc83d115aa321e46c83b511ae1a1c2a18c8699eb239c347869311e623b455e8acd15aa19c4673c5810d9533366608aa5199a0afc4cc891f1362330c55883bb081a0e4a661c89313a532de6608aa51126009c0118cb719862ac455683bb199a0afc4cc89a1123e246c4d889ff081a0e4c43a8cdb8b7a2ad4669c621114d334654b8003152201ac0fe893112e7298c4b9455b800a156c55c49d386ea22a22adc78115a222443ad8cdc888b25d44544005842607ac084810702ee03740128023004200140748aa913a62b444498cc1154a156c10f8979122a266c6668aad05ae0d041ba8ab1088a0be2666ccc119ca2a92662c2bf05e9156e55481eb008a2a5c0018001152209e46628ccd03fa156c035892f120a255c09088c3024533160f58aa9198a09e46608aa5008a2a5c0018001152233340fe855b00d624bc482895702420afc65d8ce70726)) (q (ReplayFast.packedGroup 6 0x1655c80050c3e0d1c44888aa800b2ae430f8004821324645178708800b2ae4448810b01ba00940118005156235cc2228aa515520af4084831f05de2ad41c282f485df224401380250042166c2ff88a709661d6c55082ef043504264488d73154a111455482bd1ada04246518ab5070b268448d89ff0709001606e800302162ae462c8ab51122229c3ad8385004e008c01089f713f2247c48a8a0f1296275c08a84e709d6066425985750c0217fc367868f0d42161c32b80049ac711e42674d3f857a0bd21c2c027004635f2085c60f0c0a2a6400f8ab902160e145688617156a166c69f88bd116222ec45c8aad15aa2af45648677026e04bc2e780d5187633e61f388da870b0e140854981826e0eda085c10b1ae125d63fc8060923b0fc446c4843923a2602085cab9021618144488cf9156235cc552844515520af4421831f1aea25e448a899b12e911161ba84449087181444880dd021635cc55282bd108635b24bdca6912f5350667b8a2899f32ae430280dd18b2358a67acc830e7133364cc82f4800b18c455e400381ba045c0028003199a03a45548cf5156233e46af811719ea2ac41c38877004a008c01081151296253c48a8919133625f417a89c5154933e63078ccd95723504001438581ba0e12484c605114d0e1655c88910c2a33e455a4003800a05dc06e800301d22aa4307838512122b42109c027004a084a484cd15121125563fc8870921323c45588023004204544a5894f122a24644cd897d15421df45528ce5121223a44aa477d8efa225c562876d11de33344748acd15822b541f88c978fee235a3bec371059e2a645498025004234bc1a08427085207ac03f821b042a1d6c3b6877d05462b145668581192e21ba6abc7fd1add0e3e1c78a3c922f245c4fd438581ba001400180e91552183c1c28347070e2ac46ab8d509b071b4c39a4d579126037400f82cf1982352c69984271152355c56287850f0e080c56688eb15aa1cac1f886bf061223746acc26f03c9355e549801f0e52082400b81b506120c341f7862101ad354e36987389aa325145524ceb804e0084675438786d22a821c2c021004604544a7891912fa27145528909129624544cd8893004a0e1455883751a7a2ab41c382f49a7b10846ac49c5912600940108cc106e607ac6ab4385822e23b456a8385155a255c55283bb1211255e66081eb1aa50e1616b8c8707720f9c4848aa4820f35dc4bc4003800a05dc06e804500022a4455c8107062603cc4a08943120224144f789570242000c1c289c51a2b0dbc5504cc58ade21ba4e2c023004204544a5894f122a24644cd89db19ca2a944788ab111d223bc56a889915322a4c0248a97004e008400f82cf1a5e0dc41f88341084e10a4184807f036a151c3538c2d0af6180c25984e2870b18640014317998a2a92001c04502ee00045488107062603cc4a1890512ae048400280dd15a2000c20383851a962a9418b8909128b0d8c5504909804a008c010811505f20c744a54317820e2b440018ab90c0a11141ba8d3d1561000e568804502ee00045488107062603cc4a1890512ae048455c800500060c5c1a3861f088b22644554319853601fa18bc8990046008408a894b122a266c6728aa50c3e34ca001cad1008a05dc0008a91020e0c4c0798943120a255c0918121128a24244988985157222640028605021633543028ad1157222640238a9700062a445588d33154a339415f83bb1332266c48f8915136229fc4e28393089209dc035822d0d2e208447341079572001408b802300422aa40838ab106320c5c18f831b088a2b4430c8115129624544cd8407082a2ab4012802305ea30e455244459562009401180211122345408a894b129e245448c899b12fa35442224d1591222ac401280230c0a35cc5528d751a2a25e24aac047008a00040908955120235fe4dd83d89aeb00940108d5119f935ce1bb88aa863b29e44cd4319800a037401180211ae60c6418e8843022a252c4a889151236266c5368d74888b009401184449aeb35d46bf8ad09b031dac44f4d7f913e1e045504d7d8b7a33642c38abd1af71a842fe4d758c3e328e4488975804a008c4ba88aa908735c43028d630213224401380250046328c34788ab114e0ddc3ad8109154a2a8456681f5158a1e1456082f51332267c48f891914fe28bc47388430e1535ce00281171ae635d41ab8aa09af3275c6bbca79145535d60138023004204544a4894b123e24544d289f9064221f415e82c50b7a2a945568ab507b635d45688021004604544a4891f134a0c841628aad057623a46438ad49aeb18746b64d738c0a042c6b68d718c322b426b7c7ff00c135b60128021112222ac45383770eb62a9455082bd04360c846b5cc4112ed35a65368d67944a25426b0c8911945041e55c80dd020e2ae46b08d638c2a2ad26b0c6051abe31664488a931946166c45385ff0ada23b44798ad5159a1e1c34084cf08f21732335c81b0e79111e538895482131e1c56281f51541041e5548353000a03740118021022a25244a5891f122a26944fc8447020e042420384391552045c013802311e20c8456882bb10fa0af416288910b7a2a945568ab507ce0ed46518297032a10d2223c949123e26940838109022e103c19082bb057a0b145528d5b155904264768ad4820f23c456888910c3e) (ReplayFast.packedGroup 6 0x1b2a6d9c1d1195536c634788e69b5f162406185ba9b5b1ddc6d5c49b0e0536a66858702989724046254da7897a177a6d0cda114d936964748b569b4721c45a74da19a2216ea6cfc8e916a5367641f886c9b37030c1794d99913e0d1c2344d6d89361c0c68485b89a87168c6a1463d911a121c6b6863d11a9365e11282290c6218bc08d811f09ea13c46234d9599fe1c124f0ca7113c10ffe23d8533095d0ff61ff805b07f9364e0da8333061936462ce864e9b1f363468b87fd1a6d363646c88d70d16355a6c5c6d30daa306c4148c2092ab160c4aa4d89815603ea68bc3f51a2d361e29e85390e3d36162d1859b0d1935f641882010ea135d66ba8d7b8d0a200446a4d759a3a35ba6b8c1a30d0e1b226b7c8d511ae1a1c68b4d6d98fe143a50cc4cb143135962a180610d0e20326afc53f0951357644a85a5099235743a78603106220bc07c807e9abb006c264874f0eaa20c41034d598c3e2fd26a8c53f095d32ee65d877f0ee62e0a69cc83110dd34b6045808f1676187c3664d2997ea1d745fb4d2380a2014c047880d10e132ee65d8c1099d73364400880319d534663ad802b005a1dbc3bd8ac715863456373872299e333643ff87fd19d7315c0308ce587ea236266cc8d511ae0fcc62b4cd586c6334601e811499771dec5c44cb98ec21dec5c24ca3830a06442324c578cfa315a520c8d114ea247c5208a570f4618ac43f4c8787e20c2a62cc6a70d892a860b185431add2a461498866944729544ed4a19905e1d3a503cac90f922b024e2cd0114cd27061368060871f0e3c39a49bd9a0217024cac91f14fe239a4abc3471151243648f8a350e711df65408a2889c729a4503410b98ba177a084ca8114050086155821e800732bc514400180062b4468a800100062b4408580250046008444284e3154a23bc4748acd15aa042455a8d5513fa27fc48c891b145e268417a82f919ca21ec1dc8c86883f01ac20f8933149e2702271c00315a223bc4748acd09c62b52023c5750d95008600080e91552000c56880e7021603744868020808b15f42a240219562011c0228a97004a008c01088ef11d22b3456a877d154a042455a8d5513f227fc48a891b1296268408a82f919ca067c1ec8961128b29cc4de410982122b523bec023004234bc6b28199022a253c48c8aa112fa1df2084c4e3154a009c01280230d02236446a83b90f821fdc3f382f915822b244cf86d50211138e54c801f09c61a143438061126f1ffc489c3f711ad138e54c801f11b223541c3c3f907ee244a177c4bd0e690126374888c80030374085800315a22ae41c38049155223c45588367008a2a5c011802100022a441778915129604540b8894485df226401280231336339417a8aad057610841a28aa103d634e2024c00315a20d9c08580250046008415e82f51336268448a891b1296275c53389ff022a227c68c810b00062b4407280dd11e206640248045152e009c01188e915aa067c4b089051432138c1778ab489c7009c010859b0c361a042ff84e30d9d0e1e0018ad11a2a000c56883871552243455880dd154a2ae444c8d2f0216008c01088e9126e2b5408a81991ac92516079819f128229c44af490d8006357a1c3c10b00062b4455280e511e22ac41ad8ab9008e011454b8023004224dc08a88ef033e2594486899515420e1c3c08d2903e20ab46784937804e008c4a5891513f223bc4748acd15aa0fc449b8ab50b82195c46c49379532007c2cd861b0d02173c46e80d31aad244e3fe806089c712cc2ba84e28e570b441ed8308870f07d469642ef8b8233643344213944600160358913126d000e08580dd000a03a40738aa900060bbc552894515520bbc5528877004a008c17a82131342246c4ff8d5518b10bbe449837312ae0e1c1778ab08007000c6a880dd000a03a45548003068e224c1c38ab113ba007c6a58cc1059e22a421389c515aa0fc439583090d7e06d446e87191ab1271600280e91552000c1a3810b112627743108ab511521d6c6aa89f9122a275c4e249dd912622aa4d8c3c707290c5e51a8a8113a9000e01080230216037400280e91552000c073821319462ac41ba88931a7a2ab418b811513ba2a941ba88931a7a2ab415f88a90eb60094011802105ea26644cd891f122a26c44bc8d5d03d62a841a1821f080e32ec1ca49dd800a03a455480dd0216039c1098ca315620dd444988a90eb600840118d3d155a0c5c08a8199004a34bc660842703d61cac56a8aa1043625fc48d89dd138b33ac562878711d62b3218bc0250046252c4a789151232266c4be89c5062d328e01280230c422ad44ab8aa51aaa27f44ff8919123628bc4d082f905ea0ee41e883bb057621ec56a8c87955a2a640138025003e321c46b88d902ba1f042a180610e12200c5604c598c422ad2109caa9112631641098ca2888728044d182f8842706644498d33154a009c01280230042229c3ad8aa10426087c4bc897f122a246c4cd89f913ba0be427583d10aea2b5436786570d02170455a42138eb60094011844305560be4566899f0f0e1e2448c8ac5158228bc1094c599552224c62c8ca399aa2ac262cc021004604544a7891913b625f45548893004e0094453875b154232e4273821b043e0a9c25e8cd0888b22243dc400581ba2ae400288910c3e22ec55e83858b4635ea177cd3d1a45))) (q (q (ReplayFast.packedGroup 6 0x234045886f0d96204434788e70bc2101c18d80dd1bb3352c59549519bb217b45a586d50df6181402980510c422cdc2c4849b195628a4517891f123228d44fe89510b72202432b88d49bb32d2c2f686d516ae1f243828a29123e28d46ec8a769bef16242dc4df5821226626ebc5ab027135066a087049b3b2d2c30285ed1b3a375a6f9c375165537b644788a89b3b1b542c4849b0b7a27f448c8a2f0e1236746554ddd8b1216ea6ecc05300a21bec4068b4b0daa023c0468d2310da1e1c40882ef168d374e63c8704986321fc618889e92a31d6c3c389509ba3080c3ac4dcf84061d526e6cd090b81371e33888d89b771abc3654da38a2219526cec7c3169e1d6c6e64d998eee1c124a8cb47097a241640d873492031dec59145ed838a17b448a894b134e24045a989511666366459181d1164e2414168830907ce23b45ab4917922e2342482cb2303a22c9c58f8b3316462cbc6ce80b50c3e2cec037806d06d224146f980dd01d22cac4498433067d36760e2830d059e2cac1a88b1f1be6368a6ccc951166624045a985ed122a269c1a38d99164e0dcc5958b1f1b3a2cbc20482c5064603a46d1c61f167536764808b530bda24544a88b331b322c9c58f837316562c8c4528347129607141688d9d167603a448280b5061e1bec0468ddc9b3b240430f8b529b330744591495192022d4c4a88377164607445934951838a24045a98b2303a22c9c3958951011a022c037806d1152119c449843692a324045a98b2303a22c9c37d808d0116014c028846907e22d5c40689510f0e29de4758b4e93b70b141914951811e0234038806f12a236745a749518df621043c5492f86e60b3c18449018c0a17b448a8a67120236e2490c4bd0e7124066d289011645240e40d87369203023404581d10ef22c9c1f88d9891ff0dc423445ed96961b545158a5914ee2c8c0e88b271ba62d4c3bc8da3120617b41dc830311fe2ccc1b883f107b62cac5ab8b2f11661f246e8870311a2161c6f648ff9ba636ea2f6cb1f1ba62d4c30285ed16461de44818347113e29b448d895114ca247c4d28da30b5e074459381c914b207145a586d515b62a64490830f05760b3c6e78b2b0b2616540748325001224bc10888ff022624040a58dc69243374c5a986050bda2c8c3bc8903068e227c536891b12a229ac48c89db03a22c9c0e481cf14562d2c36a8adb1532020405a892f01d2038c59583711666311408a819d1bb2002447f8901124201343e58def89321c0a6ecc491096a139a622c03d164525f62c98c4a925f0d1c482c605007a0442481cdd316a617b4591877903a22c9c0e28605163e0dbc44f8a6514da247c48d89a512a2240c184831105760b3c05a8b2b01d20c9410881109207368c2f68dd316a62c8c53b8a5916960ee46ec890316ae22cc3e488d0920718143bc81c503a22c9c2eb8b1f06de227c536891b12a229ac48c89db12fa299448f89a503921b5456d8a99010201b456f83f107ce2ccc59788c11bde00f46f9830d016a034408a811101fa05c40748b2b188a12f425a84b9168e002444b8903068224140f5892f043a0a9c0354c45807a1de430284e709d2148c6224df385760b3c5958df181d210241914dd99646074459385ed1b46374c5a9877914b228ac5a586d50c0a195c6d283f107ce2ccc597836b1182227c536891b12a237bc6ec87030f8223526ecc65703a22c9c0e2848d0a52376405a8c45163d37be2ca82cd10fd3766186888b0ba531161b781d1164e07240e7860515b62a6404083f1166600f42488115001206746224da3969627e452c8b23039e07240e88b271ba617b45158b530ef22cdc6f486d50b12373c0e2860515b62a64040807100a6013c54e8b1f1bb2195c6d1830f1926035c24a80190122029c05180090a2223fc4808921009a19743298b3e9bb337a46ec85bb092a376a6d1cb4b14562c8c0e88b271ba62d4c6d18b571bcf0fc46dc4da3966e1b546d145ed9ba62d4c5158b4b0daa37bc59b85ed16ae368e3e48dac8bdb28ac6e98b2303a2073c0e48b3b1bce37bc59b8b2713f22c7c5918b530ef22d2c36a86fb0c0a023c046808b00de01b46d6849b0f821f0c6ec8b4f0cae1b2c46c8da310da17b42f782fb07e20f9c3c6843306fa1d1c1a24def8c362cea6f6c657091a174a6f3cde7163d37ae2c6858f188d379e5918dd316a628ac4fc8b4b0c361de40e88b270392073c0e28b371bd2379c56f8a9d016a376c186846b05a60b5400e4de98daa1f2c24e87029bcf1814047808b093617042de86570b161b2c3508b3e9bcb013c54e830906220b5406b4dd98daa1c0c2e085b90f9637926e9cb2314562d2c36a8dd90ef6374a6f2c58d1bb5378e0898de1934a2a044a44dd38e061f043e18dd3169d377e05a830c9b47023c04687c10f86368a6eec3e716ae348c47c8b4e9bb72b6c54c8081017203046234dd98936375e3108b369bab103c1914dd3811e0234038806f10e221b43c3883e9ba32304162887e9b9f0aec168887f11822cba65bccb712993736047808d0f8221c26e5c5e309ae04426e4ca731205313e627806a9b8f24ec0654dc581d20c926e1c2bd064537063d387a50a4213da6dfc0bf05e535360618d4c83572b6c54c808106420c9c0d582c901ca30d26dec1c50f8232a26ddc8f116a536e64788b329b6f24840264db58d1e) (ReplayFast.packedGroup 6 0x36746988b4f0ee637e4377874f0eb222941018b2303ca1edc3e088d30e1607446f28b269b3b18147008b2b011a022c40888e71bb2101c59380c31b3a20a45a788f319ea2cca701c7c31c7537fe07483531c02103c6fdce150645356e6718b5300a6013c310868d163e2cdc59f85910c0a01bc036865711761a4c7228b2719922ccc6fd8b2b086a03a41a98e01081e28145058a79144a28444d686310646045c15d82c51ab537ee6648b1f0bae01bc036865711260dcc16788a91bf602d4701830d07ce1c4444684331bfe352a722c0c31bba37ec4fb89f9150229e45018a7f129638042ef8b2b096612f44498b4711521b9c1ba874f16462ccc4088cd50882239a664c08d01160ddc6644e43802e006c2d64e4181d2030c15e8ddd064638fe62089f69c7b0afc1794ce3967e1a4c6714e3b8daa1c1218fc31f0e7524c6498806a9bb712f42f14ce3967e164467188ef11d22d3c5ab8681166e181432b8ddb14ce299453c8a8113f2280c2dc85df091a126c25e8b43168e1b9c3fb8e398f061c7a671c08d01160d1c6d288f1166611a41f88a2b164d0db61b6835b06ce2ccc5958ce3164d38de408886c9c5f1fdc4364e2b93520c8a6d1c019026e368a712c5911c0133d61ba846698870024621895e990321fc10d8c8114ad06ae67a81ab00e201b433686ae99eb06ac2cd8e2b16ae38bc59588e911d623b45a98b4f1666188444888a70f0e35cc455875b0f122c8c5a38b27068e2d0c0fa86d303a22c7c712803d0bfe086c2598cf49a6b224469a4e35907a1eda719c2d1076138be7158b571b3e22640d5861d1c5e22aa718c421165d38be7158b5706ea23b45994e2d9086087a715c681035538a64098e278db61cd2712c06d15be014c54e80fb0032028425585d09a1f03746874e23857a0bc2710c2d7075d383e05a8e0e9c3303441874e0f891a1742705c6f9111926960e88ca88efb1df44d24dcd83a21c1a6d0c7b1076d34c6047808d0f0e21ba695c7851079247e3e08702923732bc4fb4919838a18f606182f486ab07d439b41ab9c32246c59b868f0cae1ac43508b3f0b160d545a988911156229c31e8b4703562c9c48f8b23168e2d0c369875b03a2126c6558a2f123227f470585be985b0af451ac1f510fe1cdc6958a58923f1d6c3c48b23169e247c59583751c3d247e40c88bb0b1607d44798b33163e030c30a85bb13ee247c5078a3514fe18bc39b84ed1b4126a6542891594d226a20d5c347117634cc6b98b2b163e2ccc591840f03562d0c3c48b4f007a20647078d3111cd06ae0fa840f0eb622ec2c586d30936185401e85b913ee27e45408915134a283c51a89790c5e1cdc39c821b0aaa209c25b81aa94732a14425ca69147118f644888a70eb622ac0388adf153a1e1c3c28b4f16462d0c6e687c10f862d2c377884b0576223431e8c2d0f7a090459782bf058a2c9c6998b2a909722ac453875b0f0e2d3c5918785168637343e088d707720d1c425899b1c422c9a4cdc1d105e233fc655484b8f82229c3ad88ab068e1bf446b83b91c422c9c178899b122a25e4425821f007a2c7a710cd731c3d37366e68e1f91e62cca70ecd110b71373624d8377164e2c7c0e880c30c2a37343854e1b91de2d3a6d0c6d10da61b6c5a18b4b0fda235c3db83e110222cbc20a88e686ab2cdc70c891b0d422cfc2c588bb06aa2c9c34788f11b422cca2dbc87f14ae247c4cc8a2905ea16dc3834ddb811e023444f875b11de2d3c43887f70eee2d0a6d0c657011e02340458a2b163e185c0618c930b761d6c4fb891f14fe23bc5a7887110de234c4088465080e239a649c6170186368444f4a2b86ce2c7a1aac91b0d422cfc59b8e190cae22ec2c5868f011a022c037806d1c362cac1aa88f111de2ccc5a783f111ae119459187c10fee1f9c21b8b4316960b4458f86d50ef2185c44f8a6514ce247c48a8a0f14ae27e45158c930c5e32942dd8de90e0a11bc16381cf1bb50d56046808b068e0d546648b329c3736e4671c08d0116338a6adcd5b165d386648d8053009e1a84346491b80e201b435786b10ce2246c6cf8b569c2f014454e81b903c538565058a2513591be600b80190df1384e5028a7914b125463ad895098bb162425e849b0bbe31742dc491b966e246c58f88ab1676182c2c4868f0cae0234045807100de01b4442889316561abc700867114062d5c48f89f71bba030c7018b2711da2ccc23383db086d246e59d8b370d1e195c48d8b1e9bf716243c28b470c0e12f4085c10b1bb9246e48d8b27068e162430580c31bba27dc4fc891f122a280c4bc8e011656224c1ba8b331646229c6fd85de9c23074417c4dfb8eb612f45a387850f0e2d0c5a7803d03a2008248dc3470b1234cc1bb8b2b163e2c8c59980e90c1617845018a0b123e246c4bb89f7135a37ec453888f168e07d420783269bf700f47078dfb1685383e3ad87850f122d1c5a781f51c1b0aac10e4e0b81862c7a704c36f1c0934ce4498d329c0f04245324e058f02227a701c0b501860c2c5934e0181d217826ffc06d15be02b407e4dfd93ee03a448f8a030bc137d66fa82f29bf7126c2dc4df992a236742f68b4b0daa1814047808b1172188458f8b370186162424d8cab164e28a4517891f1232280c52b8a7f13fa21fc2dc86571bf22d3c40a8db51bb3178447380dd01d2101c6ec4df9811e)) (q (ReplayFast.packedGroup 6 0x396e3b38e5a99270d9c6494e5f802a397a6d1c5ab1b453bb63748eec870f1fdc1c34d9385b2364a691c08d1a4519ae36d866a9d430b647504e61912e39824d2c763134935f63798d7c81e300c407842ad810e0ab264ac6ef1929067e042819e8193008c06440cb8046032a0ecc02503b1075601281d483af00940eb40f3806203ca077c03101dd07ee01981fa83fb00cc0fe44c3806a130a24fc027093d15ee044857a818f008c0634c8f9166323a786c3770e55358e01d8d629abf00b46af4d51805a35426c4c0371b11133601d84cc89a300ec26844d38076134a267c03b099d12b601684ac8b0b023c2c240d58052035206cc02901b1035e01480d68573023415c42b7811a0ada0d2c08b034932861258ca0991700ec64540fb806e03ea07ec03701f9040601b810081ff00dc07f420d80720832103c039040d12a601684a881b700a406d41e9805607a2105c0390415083e01c820e841300e410444af805a12ba255c02d095512c601684b083cb00ac0f241e78056079a0f1c02b03c539ce2998e7287ff00b41ff4f0b8c223802784c05f08093c1e285864a9e0b132c3ac4ced8c461b1252cca7914b233b2781c6a70d993c063f388d69dff21a42b288709dfb142c37788330f6d3bee1a68c66948f29545234ef983d612cc3aa4a19912a286277bc7af0ca52676534899c9deb22544464ef38d262f92521ca7914853bc60ab84629ddf08c41504eed8fde1edc299871e9dd7063c1d84ee98b222f8a773c5830d952a8646b8aa111b13b963f487eb00c13b8e2658572925b24b40354ee189fe1eda76fc2650489389e25e8e2685130a2414383209dbb02fc1ea82f29db7054c1794ed9836e0eba494c04d144224a276bc6931dab16442ef4ed390f21c0a768c88b07613b3e36188709d9b21a429e886e9d9723ac5f64ec9857a03a41a683251c2a1792763c1a308c93b163698be69b9337240044445888a0eba761c27b04f20c82760c23f075d273e53989ce9d7f0f8446b4ebd8f862faa75dc1bf037a0eba75cc8890dd21bb412283ae9d6f03a45b14eb584c20eba759c1f70dbe1cda758c3850bfa169c09d4c3d987a01aa757c241075d17ee44185fa9cab0b7c72a4ead8b462232755c1a1026a065a752cea50e693aa64758bf09d4f16445f24ea590f2178a4bac3b7075e056c62948078ff625d2402c80500be201a705c0b11c153a8e162841507293a8610183449d3f017402d88088863167433b88d91b2210be325827102b631fc0304343886201e4217433b8686221419d4dcf8de6225c6e74e9d81d2183c2f14e9b8d161a240304e998d0a1a1c0304e9780ba017c1fd4e95861a0c240b280d6993b3274749c02d0e4535b63698d6c9d230d44162840906413a3e52c887e9d1b07d4639c6db18e5340e68184e69af335e42734e8b83ea27e439a431980720c62744c029005a1742743c7890e4d3a1615f82bd174d3a0e2cd861d0b9d329624d8ca50e0631a452e4e8183a239d44d24e7f8322180a73ec64f0ca2121c2884e7b8da61b5460b4e7982b6194a73bc107043524b6538892c9ceb33fc1784e7388f61442737c73500061c0a725c02902ca355a709c87f1c26177a1c3cac3070e2e6a722c029005a174a696c2bf05e131162dc8d090e0d29de72785de93f331c419049019cd6013c3368b571a5a24040d5808f0116195c59b86cd0c0a2c7c53b8b470b1212f44fc8b43011e023403780710f1221c443787e5107d27e624d87610b7227e453c89d7188a139a720c89305ae0d12501ca811406178a480cd2d03562404027867116ae39042eb806f00a22b7c0388e45105229da4fdca6913f53916377888f0e9e133400d85a90a1a1efc32a8243075a2232720c787169e39ac4758b5692032404725495185ae2232480cd2d12a21b9c48049519a5a25447358e411c8928b65348a2c9c8b014c0288e6b10162d3c447806f00e220ec3a78d2d0bae2b7c03884cd08f21c7c5a187731bf1390644788a916962d5c45986051a5a013c04686571a4619b459b8b1f1c8a0d1c47688e316660dd41bb8b2b1c822c9a722c5891c8a2c9c4768377166524065a189011bf125463c2895116852536534894c996707446594d2d9cde2d4c0d58d2c9ce31ed432a4dcd8da61d8c6e649d994d22762737ce6b1b4939b636d881b06a939ae338804e935f272c4d74e69896603743014e678f6a0eda732c0af0271398e40987349cc31b9c72e4e5f912a006426480fb0c053976167888c9cb71b4c3e98daa9cb320443dc4e578936170272ac0a90761394e25e8e518bbe1cd4727ca3b14113936170888c9be737cc2334cbd911e32f2698c08f011a20444368d310fce2d1c40d8b4a809f013c725c1ab1c93023c04586cc9c8f1e143a84e2f811e02347174e1b8ece0bba396c88f0e59379e16a888c9ab7143c3de4d058fee023c046878910e128be2cd85f8809f2cfc0d5804f00a6195c5178b3b1a5a186c5a98b370d1a2c7c2c5836d1ab6379c5a149ff93fe34141794de78b16386c1b6808f011a1fdc43888d70eb6324c6f2cde7164d37663fb8e1a9ab718143bb849b0b72338e4fc8a7914ff299c44f4a2f8c0a2cfc028804f153a014c32b859119c62d4c3108b370d1a2c7c6ad8b43093616e44fb89fd150229545018a0f14fe28bc45d86930bbe38043178c5d09662cac2768b471126) (ReplayFast.packedGroup 6 0x315a7fbc49b09cd3fd636c86d71b913fce2c6858f1b9103ce04d80f29fe312343914fef8dd21c827f6c1bd04853fae7e78c3b19b13fa64ff8ddc9fcf24d451487049fcb31a43824fe38406132c7e14fe18106021c10f4fdf89361dec2dc887919553f7613e8287042d124e2c684930b713f6e2dc86d1091a1c927ecc58712693f5e24d870a9fab304440a8c0e9fa72f6c40a8bdc9fa31b545fc4fcf8cfa33927e6c58d0dc224e27e5c6f7046e1ee27e4c5890bc13f1e15f83c5018a0bca7e2c18908c93f0e00a801100713f0601e821c9f731b9c3f28fb89f7f1ba43f887249f7b00f42754fbb8dce3ee63c187209f27074436989a5104e3e4a7dbc1d10e153ec61fa8d1718fe15043298fb10ba510be46c88d5085e193a7dace3b17d539e661d88d6886319dc46c88d504e2167472284311cf21fb4400806102b6059432985d31f6715a47394e798cee236446a82710b3a39142188e7902ca018463f86531f63028c78c4e7984e2167433b8e450ba61504255806108f639e27d7c6dd0dbe30d27d6c8290e9d3eae1b28f81857e3e027d4c2f50b6b21e42da87069f4f04444a98a3e9f4b071c0e68dea9f4733fc17a4fa18f0a34527cfc58d0b1e312a7cec77b19553e6e5eb878517b13e660618b589f2f03746b04f958b32241a7c9c707186614ac49147e18fc2013452641b3845206ca67dc61d19f53e465a28b09189d3e3e0e88e0f9aee0c743838e0f05e93e3605a85d09f171b847c4c59713d13e1e0f981ef18693e162ba886c9f071c8c38f826f03c53e061e181cd05e13dfe2cc8597023a30d27bec9b51426365c1c94f7b891a071468a4f79840e3dde00d81b519393dd636d8e529ee71e243904f71882a31927b7c41506453db62b784cc9ed71b9c3c2888f0e9d3da62cf84a509153d9e373871e9ecb106420b8c4e9ec72b4c5a98d6f18413d8636a89e8927f242c49f4f5f912622ac1ba8b609ebb0aec7adc0dd067d3d6608f8c469adf3d4c3458689187635ba59fcb3f002a00440098a0a9eaf26bc1904f55857e27a27a9c8d511b20fd461d4f5183d608727a7c2d904113d364f48a829e9713e448389e486c33d2c1b5836116e93d2e5bd836517253d267a4835906ca2e3a7a4cb75069e2dda56fc3bb15bd3d1e45e88bb17853d1616283209e8708cc3dd4f419e4612142ff4f3f848225d279ec0d307de0c2a79dc0e90bc93ce679c8b7706de2d7279cc35b06b22d6279bcbb50f922ec279ac36f007a087a799c80700c23cc625387249e5f0a6414e81c29e5b08043ac4f2b84823b943dc4f299dca1eda793c07d0ad23c963df8ad704853c8e01d80370bfd3c860c981009e3f183c70049038db6240a78ec07b0ada03ec2ff4f1b881a10545d44f19831e04e278bce7b1e2b1f243814f13949e2854788c6d50e052c6e58d8c1f0f923042749c02b1d253c3e015802906193a8637b82d311193a3e2cf86f511193a060c980fc9cbf1bc43a74d5d86160c4416981e498bb31745bb835316b131761b4835116b92c6e3e287d3181d2c5e5d88aeb171d2c4e5b380e9175d2c3e2e881670b992c2e16a85a111192c1e15c826b1607097c3dc4aff88f612845774afb80ba04e257bc02b00520c42579c03b00721d622eec5dd06492bbe3db8ad7101d2a4e0db8a9295d7074465a4ae7861a0c2c13681e495c7167428685050c7212ac2e64adf857e0d740e882f095bb14342454ad78f6e09943df4a9384c2078a540cc2f0dd2129c28787b694f3073c6544a738ec63a02538c6f11ab929a62d28e5e94c7181c62e401d959e0072530cabb14c1297e55b8a5e94bb2acc52e4a5b9556296a52bcad714ad29565698a54949f2b2c5274a27954e289a512ca9f144928865638a20942b2b0c50a4a1195462842507caaf141d282e55f8a0a93db225c75049eb953a27b24e1ca9b13d501fe00f89c2802b005403f4013802601fa008c01100fd0076589801c94c32bfc00e4a5f95f6007252ecaf70039296e577801c94af2c6c00e4a55962e0072527cb0f0039289e575801c944b2b8c00e4a219616007250acb0700392846573801c941f2bcc00e4a0b960600724f6cadf003927ae56e801c80eb01d400e407380e6007201dc03b003900e601c801c93872a4c00e407780ee007201bc037003901364e1804c8013270c004406b944201aa487ca21121d249e52789269223293c488490b949e242a483ca63120d25ae531896a927b298c49e49e394e6278a4c2ca731309260e538898292df29c44b7494194e2250249cca69127127a653c8e8e836729e40d949cd94f228424d9ca79136524d6540893492572a0449549cb9502283a0c0c9cb030126e64e589b892a7272c4a9409f944a027a4c6ca251429259e5128a0a88ef295423b428b94aa0a2a43fca6110fd257652f887e9273296c43f493594ae21fa499ca5d10fd1b9651386e48abb27b42ae492b93d61572297c9e90a5d11de4e684768517263414541b392ce06ca0c0c95d0301027e49c809e80d724d40354927926601aa026c92b00992496492804c9223249c026400992220022487c90f0011242e4858008920f241c0044c9b8dee326a6cec5891b3929064598a409b2f23046cb4ca58daa3292653c02d194d266e3bd899a9cdf1b4c7374d6d8ec235b26aec0151ab931d60188c7498df00cc6374aa181162a82705c0af1c15)))) (q (q (q (ReplayFast.packedGroup 6 0x2adc2c48889005a003c0068059001600ac83587230f0a1e243f6875b144200745658607097a1b6c40986931ca145ae55d8681156e1624005800f001a19c45058657110a0aec4448059005622a44558605144a45ac561906b0f0a234c3f68a2115ee2b2c51388bf0db643446d7516b910a22ac30288a90d2645a62c4849b0b7227f45118d4718d227dc084875b001e00340058a631c022b1c52d8787059e284400e8a27007a3ef41b181d11f6e213410f51638c0a003c006800b1c02369c2ef8a5b158e12cc8b1516783a228428b2c49b03a231128b1c88511120cac4528754a2c307d4508515f897a3a2a8aec73901ce3e1a8adc00f001a002c3c38a21201228428acc49d092a311a8abc6db1ca145562b48652a2a7003400583f107c20b828a8c88b0c3a3a228a7ca9d001e003400580e9064626b44b38e011f92164452f84311415426e30d909a9c77074c71d514d8fe21fbc030514b80ba016c40651498bc6451e7278738a28b12f43b7803d0e720c5e18b84e8887f07d407484bd0ede00f474e8a09141a351c4a989af043a044c21f8326a28712f4307803d1d3a418c2745141897e130461a513f87ee0fe40304cad91ae23541fb83f91959270646b88d50e4205a44e0443d93ee28046208953064610f4087513b87d20fac89d513d935e21fa89dce9b00c2150446a5139886219dc46c88d507d20fac2a08060a10716243059082a26f162430580c313fe16f289aca370e6d44ce0ae83b4a263182c6d7512f864644b663189a6a25722141d883b704c61012894c3b104c60eda115c27f035a08aa893ce33076a0a5c76f512387a20d740e89122a24b35dc5284e038daa42bc7015123945a2674382912190f60bc2571c59d218619b481e864f15c6194a866c68111aa236413890cd00c214f436286cf08b2447e0c481a4a19b05840b290cca23b126c2c5911ba15e1c0a7d6c6ef1f59446636c82c113d1445e1b9833c98df310449a832306421b7407080e518dd44561e3865b1a0f0bcc68385baa227062c07d51118de21bcc527510f8aae05fc619428586460a14192510d8b2612d42f1510b816e0b0c1794d4f8b9e17440b48d4e989b1b6c62651098e321c6c2a24f2591123c92883c013002a00da882c4a90e4d440e4148750a20300a401685d498b3160462c50ff8bfe43f62b68d62a1f718643078bfca1f318844ee50f785ea33fc50d50f590be1b3a879c4a71c7143c6044808309d5013e34086850ce2013c55b8d1717a138be038806f107e38ba7dac7c10fce3ed2877c69317e9333649a8ccca1db160c36750eb953e345a874c2b508c9439e2c58630a1cb028406a50e3856a21b284cc6a1213143863048fc8a1bf06a4126822ca1bb030c08850db822643664a98a0ca1af06b410b50d5939618ba869c5bd21a334444ae50cf86be366a866c6810baa1b3c36485630a721612865c58916f9432613883fa9fef18547fb50c79d06174433f90c588f212aa861c59d0cda173a860c7751c05084e109869ea17f12042b384cca17b1a1c46c50bb8d921b3c2b185849c07074470150b986c618f285bcd070b7942d64b0819ea167422c3f6890111a9425e31088aa9ea73d4c3439096a1631aa43538fc2a15f31a449950ad805e00cc58290ab83a2086a68ec8011a3942a67f081d11681429e8458c05159633aa852c15f0d9d428e5168704a143125c270508ba116392637487ed005600b439241ab8356392284fc029005a2adc34085d48357022c04781ab0d9d4276340909b8b36173a84cc6710b4610ba84bcf531cf20fcc74c508f8b160afc05e811f013d2afe6b8800b157e19c42d1908f0c9e068409c50958d022362849c0350062178a848c21f043609e4156508f8ce21a84364508d809a27d2807c2bf078a403a845c38907ea35d2844c1a108c9421e4938c33143e1a7c2c58923092e421632c85b8a067262c04d9032a107030c2de50818e6a21e42ef503f85b240fa13ec27d050e087283fc2cd072941f63c28720a0f707d47a250798dbe07bc39b507788f641d629984aaa0e7162c2dc5071896a419a837c59d0cee173a836c5330ca541ae2548724a0d30d8c6cd50678b26177a832cd630ba1418e08489d4a0c3223c4498bb2a0bf16242ef505d86c636fc7c08922a0b7159c2885045a08a192a82cc7e50e3d415e392905595261ef2829c5ab05b62232828c7830dce1fdc390504f98421b54609504d85b2412e37b888ca09300f42735047831e02ca822c18f0ca5410e1028758a0830374088503f83fe0cf281ec1590146035281dc1590ba540e65d78f7118053b6e15f8edaa06f1fb446d4edb878a3b6a81ac4b309d140ce116839aa063071c17a4dbf857e0f146df502f8832105c619502d8fba29e2815c2c51edd40a65938011002a004c513502782ee026c0914a1b8da61d8c38346678cce244450d502580262842811c01314a9408604985950bc11f663ee87d917ce2fb480fc7891985407640d8c1a93bb0dd44ee501b97de16742e750199342359c08850179a5a3e0480ac1c7188d404e2ca809b0bc1404625285cca01f031417b500d8b1e02f42dd500b947624ca804c6d31335401e3ee87db188d3ec633b88d511b216747d8842ea00b223c3ac50038daa2e7a800cba110322e727ffcb9f102a2e827fec0c102293fee32b83b911b13fe646c88d71006) (ReplayFast.packedGroup 6 0xaec3e087e7159622e48b687f7158545b61b281d10daa1c145148a3318d224d44d18a6b05ea16cc44f4e93801e0034005805714aa22243ad8e931586456e3bc8aa2a2a306540c783b295ef003c006800b00ae295457b8d0f07e23c764748a569a1f003c006800b00ae2954170c8f11565015e1708aa705a20b3c5578aab082a456c68782e1154e0b3c55582d1155e015c8a88ab7110a003c006800b115222ac3ad87890f0e18145088ac3144228941ab8f1ca2b70b84553800b001a003c85b8a5d00ae22148a9c61f1ae542de007800d001645a2687c0570c3e343a7fdc74f1f4b1d5441882069e3b00f424d8e378da607d47a289a7135635dc6a38a2314761c0c10e84eb0e6e1f0415185751c6d343e7d2875b05c22a9c1678aab05a22abc1bb8ab30812003c006800b1422289417d834700ae454455b88850576222c78e801d1ff62b1c3968ac30c2a00f424d88f914ae236432b86711416162c2dc89f713fa310451183231a1e139a7fdc2e1154e0ddc559800f001a002c50882ab1f4a1d6c1678aab05a22abc2048a25068e0aec0fa83211356351c7e04f1d85c22a9c1678057110a222c00787871e393e9644288a6919f1b5c36c8c4a85c322147d288a900ae454455b88891d262b0c4538605068e003c005800d144a030c1708a570936233c55182bb03a2346473a4fa5801e00340058ffb15861e2400e917100ae003c006800b1ff62b0c50890b70f1200743c28a2105c2295c444802b00b2454483587ed1596204c36d875b156e2a7c8ad8497221e185406182bb15362a5400f8aab22a607d446c87370cae28dc51e8d01063a359c2dd82f305ea33540a68fa4a2b7015c8a88ab7153e1854061800f001a002c7fd8ac30f1200743c28a2105c2295c444802b00b241ac3f68acb10261b6c508875b22b62aac8a981f511b21cdc32b89bd146d456e02b910f8c3e277285bc363153d3fee54f916d00ae454455b8a9f0c2a030c24d875b0016003400782e114ae0aec467884f1ceb126c65582f510f242da6e6c00f001a002c3c38a211b9a28424abc9ff0b81233e15d8a31146634444d182f31ff61702170c05722a22adc8878ac309360b844ab875b0576003c006800b1cea2a7c0618615142245ec0e888cf1f461c2a73ac05722a22adc8878ac309360b844ab875b0576003c006800b22b600743e98a1103a239d47db510fa2fa255c007800d00161e143c4801d221e015c442888b001e277478ecf1d0bfa17e46c4807b099d3c76442888b001e002c78e86a9099e36242ff517d8c3e015a8bdc49b0b8228044d18f6ea2c723ac00e4957910a255c8b1899f134231a4688917b154622247498ac300ae454455b849b110a003c006800b03a234647db8a1b0e0e1f043e987c9158e21e45678a4f0b7a20a430287b90ea222b414a832b040d45ee02b915122ce2ada8b1c05722a22adc8b1916781862a7a8b1c8891d262b0c15d8f6f85ea213e0e88aa280af0aec007800d00162aec8b18f6f156e16244278a27144a182c06180571586126c2de8a011346459c17a4057801a002c007884f144e3dbc55b8a2501862aec305805714ae16248b182bb111200b401587230f0a2884508803d097a45e483483c7141e0b5c55580e91d3a436686c8110a2f312f401e875b0186182c2c4899f1332268451181091a22359c2748da70b7633548bbc5750d1e195c0cc86caa033406417a517591d6295a8b9c78922b62b0a887c8f91565213e54f8f6f109e2ada7b7c88b0c423a22427c2bb15760b3c55580e922c60b44557884f06ee2acc2048323135a259c4d38d01135e003c006800b1422015c52b88b7110a1624305887f0bc612cc7b788a7221e2b0c3c2843f1441443e305910e9edf003c006800b14222aac8b18abb110a22244528e93158610fc36a8ac7149e1d3c3aa8835040d213e005800d001e015c52b82d1155e22dc1678aab22c62aec44282bb115222ac3ad86050c422adc2c48f6f13ee25dc8878ac30f0a1e245108a11003a00f40fa9143109e0872887c5890eb62a6c54a800f001a007c005849b22e62b1c3c38a11003a1f4c88d86d70db2443c38581cf0b7a37dc06080b90cc6311a7b7c2cf155603a41688aaf057631047b7510f8b1203a454d8a95003e28a45188c410212344419182851c023a742de910f017237228b9c6d3097a25748b5c9671d39458e005800d001e0b8455382cf155628941ab8aa285c345b454f40579576221415d888b001e003400591631c8a235446c8ab70772015c4548a2505c2296c1678a2722d645b61b18aa2a2d7030c3ad800f001a002c89b82f30936267c5618a3b0f0a1e243f68a21003a2b2c63ec4bd1c510b8644288ab0c0a23641dc82bb1116003c006800b062603a48a98ab306a60b8455382d1155e10248a783230d2622f434789a7141626cc32781171d450b86189915315660d4c1dc888b1c8a2adc15d800f001a002c1718df505c21a3c63e8693141537d62c4860b018637d47004dff8c1637fa02bd16311b245ac17d805700aa0b5c1ba83faa2d7458c46c82fb22a60de28b4c8f30039458e3408ab71576002c007800d0ce2282c8b5916d1586162432b88850c0e126c2dc89f7021245a44538a250d26458a8b4c65715761a0455b86070016003c0068671141645b4561869322d22a7a8b8c8f3156545be3498a62a2db)) (q (ReplayFast.packedGroup 6 0xd24007800d0016295c1e88c430c0a188455b80c30b1236be89b82f3133226840848d671b95310e02a8ab3001600340078a5707a20b8c555847115760af41a4802d0052375432b89ff14be17444418c4293ff030c30589ff1b5d375602a8ab307a22aac2388abb01d20af41a4802d0052175455b80c305e626646208dd49bfb003c006800b07720f4446c8a56988701541ad4ac78c2a395a238c61f11220154171835b86f222aa02acaab001e0034005802b06b611c45698f0d144e0af402a8a5707c2236432b91851b8e282c51288bb0b160164530861f158d01662c5860b1b5e1a4c6fe4055801a002c007802b06b611c45698f0d144e2aac02a8a5f11620af421c8a95005a00a4007800d003e002c8cb86210ba244048618a250b0e166c32b8a0b15761a4c0748a110c1e00f47008a05141a0c744e689e912a626bc76e86310c5e0444089909f064a11d404a819f03da310a02ac0550c2a2a7a02ac00d0016003c015835b08e22b4c7868a271162231455582bd200e2b0c512834d0186467434791a10f0a2844510803d03ea468c06e80e914c2187c4488055001e01642fe86011b0a133c2b086c4a34704446f08324a34316bc016800f001a002c0158d15193a33f451086d10dd22aec56585891422206c4f48d19226b07d489a519d805a003c006800b005628448ce8d1519fa288455d919f83ea12f4764519d801e0034005878922c5466e3918881114d459e2b38602a00f0034005800f00560d6c2388ad31e1a289c55582bd200e28cc4d18a11069607448b382f4a00f0034005800f00560d6c2388ad31e1a289c5558aa309360af454d8a95003e0d2c0e8877b195639d47db86d90dae031405e90069ceb07443bd8e7488e3003c006800b08e22a9c8c58f1ca31f081c3ac447186b62aac007800d001611c478e5161904224b28adc02d00561d6c3b6918e88e3003c006800b142211c456183e1001e003400588d721d71fdc8c14471869e0af41c08439001e0034005877903a223a452b83e108e226ec4778acf22b6227c5338d77063a0bd4178815107b2097471d8f01149d11c61a782bd001600340078a570ef2456c44f8a6721d611c28add0950c262ada238c1d1152a007c6bb831d1f6e1c1417a84710db2312c05b8a9ea1d7002c006800f14ae1f0446b50b3812a048284fc41d01ca0c8a380c95d10fe27a468889a314ce16f417a8701113d3f6601680290cee3c2e2ce85d29c8b030c30b8a9b003e324c2de81550a5226fe1ec8911137d2afe007800d0016371c46c8a0b0cae1a048758ab686b72aac5578fd9157e0d6a427c9af14de227a1adca9f001e00340058a5514ae1054162835b109e297c84f86810c36391455d85870b3a03a450583230d2626b44b38f0a909f002c006800f14ae29541ad918b144e1054162802b0c2e030c859832122b6213c56187f71f764584510515b801e0034005918314a942ce4d38d01063a0bcc1dc917d11b1213e42782f5063a299c8ad889e957f002c006800f1fb2295c55f8aaa9d1318742cd8e88957f0034005800f2316289c55788bd082a0b148cb9185157e2b1c30f919b1576289450580e90186371c19183b922592b1e006800b001e462c5139185232e28940618ac712ba24d4688899905e60ee446c861522f92b1e8c2800d0016003c8c58a27144a030c8ce8a4f21662b0c3698ac7197a284465d81d10c2a0bd467f8e74a33b1b5436d8ac30e5a2b1a8cdcaaf082a0b14007800d0016181430f8abb144a1a4c8a75199893644da55fd185001e003400585890b162984505861f0d422afa8c2c00f001a002c52f8621213d3f665578aab1fb22a9c474918515a53f66007800d00163f648b9c8e914a93f668cb83c7082a0b14007800d00163f6430f862115762adc51280e9018644ba7ecc8bd082a003c006800b22c6003c006800b142228948cb82c51fb2003c006800b1422465c17182c5005a33f44538abb110203a47c183231586269c18e8aea9fb30f1c0168029001e0034005878922e61e1c5618a5f14422bac2e886d31fb226628cbc34d153d4656186844b061d464e23784f6a32326bc192518d8b1646328c7cd15158d31d639a873b0dba31d2701c7751c0546360619114a30b015c014802b2309462e02b802900560fc418751898c0a184c84f51879e1e2a9a8c2c37706192bde1ed83ae80af003c006800b00ae295457b918391de00728c0c8130db628d28bfc293057145f6007800d0016195c3388a0b22f7162c2dd4ddd8c1237728b6c5230a4a37da875c58b19253a4e11f87b89a1f103c1904af79a1e003c006800b00ae295478e888b15ee391455b8e93001e0034005805714aa0aec48e88d5144e1f043fb87e715862b2c508877922d92bde749800f001a002c02b8a5515ee0aec32b88e914ae1a043388ab71416162c8bd8acb21d61f043fb8ac30daa24d45148daca1d7003c006800b00ae2954444802d00561c94875517b95ee003c006800b00ae295454e87e7211643ae46b8ac305f6289c5128a110ef2324a749c00f001a002c45c88b1117a293c52b8a0f0fce3afa57bc00f001a002c02b8a551e3a0034007800b15ee297c016802911161a042e94af79a1e3a4c007800d0016015c52a8af7144e2a7402c88e914ae28448bd88d711aa195c3388a0b0b16324c875517b801e0034005805714aa) (ReplayFast.packedGroup 6 0x27ac74c4abf82ba04ea55dc00b13d61a1c6ab9182956f1bbc44b8758956707941874aaf91e62972551c8950eb12a7e0058f529537069436543cd8bc6155c2f0401f995229e400f42e183e63f7439b405781ce17840ba810e80ab17846da810e8057073c00fc1c9188d003e0e582c105e90036074810e8017015c170800b156623c48c28ad280170034005800f00ae462c51382e114be28940158a5506ce007a015d0f900a9007e007800b001a28940158ac300ae462c513801f05c2297c7ec8a0b0b220f344778777113e2b3c5338681157e22ec46a83e10fce2abc56582bf1ec10b86007800d00162a6c52a82e1001e00340058a9b14aa00ac5618777003e126c2c48057079a462c5138a2506ce030c44f89c5938a16f254dca9f001a002c0078c43144e00ac561801f0b120f340618a11152b0d8c2054057801a002c0078a572362002c006800f14ae007c1e6802b158601544748ad321f20dd455b8057142228942c48a27079f0d8c014c0c30815007e007800d00162984006800b001e015400f801d11de2b4c30f89dd216e2aca00fcaa3001e002c006801f14ba28941e6802b15860f3c52a877906de23a40148a57113e186c8c58a67156e289c6bb80c31ce900a6007800b001a2974512836f00562b0c3bc83cd005223a452b889f231642745338a27156e35dc680831d03a2030c17a82f910f621f415f870504ba39121e7c00f0016003402a801f14ba289444c83cd0c3e0dd48a988af144e0d8c7b7401f801e0034005900700aa22640158ac3001e00340058a2511e22b4c30f91851a6622ac4538a2709360d1c0618dcd1422074400f43cd953e0f3430a8ab6879b0f345698e890c1e2aea1e6c00b001a003c8808f1c803f00ac5618a9b152a007c5188a331a22268c17a82f9079a21f416182c1079e37f432b91590b7d44063028681220146f637788351d2546ee4f891b9807a3ef421e84e6a36f062c07e51b590aa1b2a205c77b0936342c73a43cd879a074c17c4181823a102c0c042a98552073c10b51b38ec612f424d90489e2700f478951af877646a615f8a72a33b0f5405f82f8a2fb45f41045189851e119a8bec29d2339456e2c8915a9edf00ac561800d0016003c02b8a2700aa289487c8ab70936030c8be8a31146634444d185bd10fa3dba8c3c561099d45f6007800b001a289402b8a2700aa43e455b80c300562b0c3ad8aa31ceb074473a887b195545c624886d70e0d456e34985e0a29f16044334f13896e139a787c0dd080e0cfa02bc0571e1d398e2c489e89c9316242f14aab8c962a9e2b887b6809f030c8d3402b801e0034005802b14aa3c74007800d001600ac52a88ef159e1fdc508915b11aa235c8c488f114ba0ee4007800b001a2844553843915560f845138aaf144a227c15f8a67063a41a4027402b80aa003c006800b00560074724837522e13926007800d001600ac789914f1c92310c5138055112622a4455875b14222b2c007800d00160074510860510261b6c007800d0016461430f8a2501862aec1b1803d097a16247318e51146e28f43478d011ace0e348be8047822a13a40cc8046a29f003c006800b005600b68ba801c80570154016800f001a002c015901f1d0e2acc3fb90069f430a6c1044f13805a00ac7d04d19853a0822621c05500ae00a4015837306192aae02a8057005200ac1b8830c954f015c1a38365230d2a760d781a705e10156007800d0016015462149c78646213670a85e288e30b242c789e8887b152c2bd4387909a13aa155c48f188d015602a8ab31556103c007800d001611c4155861f14c10aae02a8ab3001e0034005843d154e015c014802b14220e1c00e82ab144a0c3c1dc84710c0a46a45558a9b152a007c0748a9d064626ac4d689151a8e359c4b389c70892066c47c8a57230a0f9c8a78d190b1200f48868e9d043a04442ab81ed03e202e461a4a9d80aa2acc007800d001610f45538387003a2aac1628a0f235e23e452b4387801e002c006843d154e015c014802b144a2844238830f0c0a46a402a8ab315562a7420791b314ae0f9c55782c5236a2aec074914f06461a4c4d39185141635dc68c867111aa1f041c387e70fee126c78951b58c3e11c28d9c055236323b45595177807a269c4d589ad1a02288c6b389671bee3ef408991771f9136d60cc8db488e310f4553805515662aac007800d001611c41628a0f200e46be02b8029005646b61f3830e88e301545598aab081e11c28cdc8b314b111c602a8ab3001e00340059007001e002c0068055156645a42388ad3230a10f45538057005200ac8d4830f07ce2abc007800b001a28445558cbd233634645108ac303ea1b4c19089a7135628ec48188bd149e27a43f3858b11aa19c450551ab8c1638028d4c43d154e015c1a38f0ea33700b401587892335469e2c5865b0b75469611f83b6a34324944b581d69eaf07d47ab519d852a1ee24b9c97303f5465e11f87bea02b0a7c21a500791da295a21ec43d153d395e0e690149bab1a6c25c85de9b9729940848a6b144612f46d384e10d1e15d4362443d801e0034005843d18872954238c05505c110f655582bd00aa2acc1a48471157603a462191851b5e11c455d8c43230a182c0618aab01d20af402a8ab3069237f421e917c9b5f162430580c31b5d310e5558471157603a415e80551566))) (q (q (ReplayFast.packedGroup 6 0x319a17dc50d0c95014e0298b5305f60db458f42fb85f6014c5a98dd924150bee73588d900a62d4c6f2805316a639ac46c83b9241606ac17d83e11b710bee3028b430eee227c533831d165e34b447785ed0fce2d3a029c1ab0c422cdc30f8b3b0b122c7c90587c1011e022c73586cb0d1e181403680710d5e371c17d8b43093601443f38b4f0ee62c9c381805316452c9e2c4806f00da28a451881091a22178470085bd01ba2cac0618b2719920f9c2198d4a80a70ee4037806d00e221ec02990290e1b0d8c89b40539992387a028cb4309361f04047808d00a2014c5a588090bda37e445c86d50e121d6c3b08a2910de2d1c67b81091b390bee59d870d00de01c468287ed169e20ec5a58815241e48445a38f6b111e133445485a908f2223439182fb1c2d48463b3920ca41f1d6c3c28b47241b1b6c8ed520b9cd62352904c30d01423a22242c485099d481e09b83b4a40b1f2438252038c1a394a900c5891ca547fe23f84aea3b31dcc8ec4d31826e194a691c68f0212369a515c47f09551c360d5870d0dd22d0c6918b5714562d4c48088d50fce2d3c3778b470eba1b445a78901011e022c40c86210c3e1b2c59b8b3b163e1a3c2c491da8e1b348c5ab8a2b16a6240446a88810da2023c045805100a62d2c6988b4f10121b9c3868b47114e204c8ff8b370c3e1b2c59d8b1f0d1e16243b391daa3ff28ac5a988811a462d5c48088d500a2014c69888090e1a334a8fecd77140938be23f8dfc9a63348c5ab8a2b16a634145a18d31197a2c8c3bd8df91b322cea698cd2316ae28ac5a98d311a0a2d0c047808d00de01c45a3883f10de1d6c6cc8b3b097a348c5ab8a2b16a6240446a87c1110e37e4737848d0936173459b4d998c3e06aa515cd2316ae23bc5a78a2b0dce1ba47174a2b91e22ccc4778b4f0356348c5ab806f00da01c45a18e6b11b2235448e83b907c21f043f39029165e17b451586d11b3128ae51989a3145634b2718cc791b5937ce4f489a718cd348e46286d1011e0234045806f00da01c445888e911d623b45a98b4f166624040d586cb0c42181430f868f166e2cec58f858923fa40a46918b47097a384c15e8e311be5348e37786e71a4538c615e82bf1c622caa8fec58911020ddc4548b230f121e1c5a18b471b4e418c8d94d238f0e348a8fdcebb040d40c616090308eaf22043ab51f9912e22328fbc70710f60bd28fac7ef09461edc2b7848aa3e710848f88159187147c61b8830a9b2b1dec0e88d9515bd47be3e187a28bbb21f42ee5075985e41d28f6cba71cda2f227d0c3411f420cfa8f5c01901ad47a612087bca3c30c34184816523c1479e168830923cb0f8c1f28060a3c70b4c376830d06121c8439181650a824786138806098a31bdc3d4826f18a225d28efc2dd05be296a8eec88507620edc0b4826300c1457665781092102177c2f2882510f2164c2ca915ca10332bc0849080a3b7183c72951d98f8636aa8eac59b23a9475e3768724a3ab18742e651d38b5616a452d51d18a8605a40304f958b2e3e528e7c1570275473641786a70ae5472e8e386871d32355c8e4c3e911ad471e46c88d507d6355a8e2c58b0c2630c28e1cc3b07f223628e0ca2d133a46fe8908706a363089c3d34def8fb637ba8c5c2b508c1461659580130022005452d51539122454a8c1c6eb0dda296a524c9b914914556336909aa29b23a44788be0a27f009c012870aa277013452687dea27316748aa8d90815b02b47405107963e004c00a80111449440615e8349064143ae4458883067a0d040c880fca19b029c06c50b782ca0352858d07b06420c8c0fa80e916d541ee5fb907b1781419e18680a71d1132b623690668017002c6565099801644e27fcc00b22753fae005913e9fc7002c8584fdd8016441a68ec00b1a393f66005914c9cf3002c73c4d6f801635ba7e1c00b2131270600589c09a9f002c6a74fb180164332217c00b085d3dbe0058ff89ec3002c7f54cd9801633627a9c00b1fc53d060058fc29e7f002c7d84f3380163cca795c00b1e553ca60058f3e80eb002c03a4f2380163ca2039c00b00e500de005803680ef002c03b4039801600e278ec00b1e4500ee005803a95e7002c5794ee580163d02550c00b15413a6e0058e9a900f002c4034e9980163a624bac00b12e933ae0058cea9d2b002c7724e8980163a526c6c00b1b1935960058d649aaf002c6ab4d8f8016363a6bac00b1ae9345e0058d1699e3002c6784c578016315a644c00b1911327e0058c9e98b7002c62d406180160182629c00b18a530ee0058c3a98ab002c62a49eb82d205741d942ff8d022364445868115a627ac6fe85d302ca0bfc06a4e458956174a6fec541095527ae005868115a6222c03b89eb0fee347440085851bfa173c722815f0d8d37f66fe862114a93916005807715a61fb4400851113d634743408885111601cc79185cf02b2194c3574dfda1d62b4a6dac00b110a222c6da4dcd8a66143a6dac61d1e45310e0ad813895a71a0446a4ac384c2090a55dc00b15762b0c1f8807511ae09ac15c4acf84ce0ae255dc3f111b2002c1f88abb13d62b3c73c8ac311ae34742a1880904de0c4434080d695770fc41bb8abb14a92b3e1f88acf08d20ddc52a891d15772aec46b4acf87e2058c46c4ac387e22b0c3ff88d695870fc456188d89597057c2324ac38016) (ReplayFast.packedGroup 6 0x14462b4ca780a2329a644c0511911327e0288c9e99170144645406180a20182629c05118a530ee0288c3a98ab014462a4abf876a0ebc0c68abea59701447a08011002a004c01d8752a5931b4c3af8702a58f014433c867500c14b163068ddaa40b1b5490252c382b604ea960c6eb0dda295295fc0511fd6235c95ec26f061d408e028801520454aee44385410a86174a790c5f71e414ae66578c41251e21ec19252b78d921b3429d8584a3cb01448f252b584e209bc188502580a20054812522b80a2225c1a0875524561d42959c15d24654ac677585fd0b36169c06b4eeb814203ea73bc1951dd535fe207841517c23c345e745599cee286a21dc34b03ea1d8c36981d10e0e28a45198caf1882210c4d18b230e720c8419282e1042e0bc417a855902f6095421d8151125a35fa957c29d040d4ab6028867f0d060182955c2db002e33041b980a115cd4aa64798be0a54f19d432952a5916222ec60552a38f7a1edc14c8242a54301440098011002a283a94fc7b70f761bdc94ec29704854a6e5e588c3180d4a66028867b0cfa3fac73c51c380a2470c46a529797b623c46105295a29a30a2949cbbd11e22f32948c05111d22a7c5d2528f83ea1dbc39c528d897a183c9138e4f9c9e1792823c889110e064c823528b8ace1204287528980361424122528780a2141403086730252193a942c2df05ba289a941c01901f948ce0c59232a39b132c2c091cca503057c0d2527f8f061d4293ec12f076949ee40d8b9ea4f307d40fb81d49307260c6db50b38c6a18bc0bc90b2a4ef1b5461852758d4e1aa4814527380a221a443382b50b063a6468b88dca4e30644059526f8f8215d44334dfb882a0b146fd526d882a0b14194526b8b0a1b12934c1a10d91499e4768ba4a4cb21a412f82b6a4c7014435d81a31d2a21b204ec09d0241340e01e8d02a4c3187c2fc523f893648fa92fc8ed172549761028750a4b7105492cc9e924af2a0c473525589da323a929c26d075d494625e924f903639ba628c0510a1a1414097813700c2314403a524d8936181c2c486d31b4e49145024f158daa3c52925c8eb17414926285850d0999491e24d86070b121b4c25e8761248a281451b8da711be1cd2922cd771a021c0c46485b8a487126c920c4bd247f1d84737523d88a61b3291dc5890c0e35b291ccb91058a2e3a91bc5350a2148d65e281d116f12c5e58b8b76a46702a409c4e5b97422e5472d8b9c9fbb01440088fdc9c53402c714523182ca1012917c3b7037a082202ac2bd0b1203a4061860b069a319c4d389ad1a02359c4b385bb0cae0152896d12d18cd48b60288013002a004452b522b8322322a914c29d1e8147d607c85fc9e8301447a051818ed2460221fc60f087d44562c591149e2f1bd48fa4b278b362c9a1b6c35306d937d615e8df49dcb1e4c78b4e3b8f9a38ea41cc8811dc91d5e028815900c11d4e3ab8752906f20dc03e88389ceb1dec73a402b804a00aa21fc351087d450601a9140a22b0afc88a4f8780663e1a901c76b240548464099210a3eb13ec8fa51b38c1646ca8c6c2bf2319451630791449beb0d346fa408b88fe022a7c8cac51f2147be36a91eea35f0d748d750f38ff243ca53cc76314f13e2e45f8f8a9e4f15c47934f358f023cd2482c6db12093b964438ee4a05b1d8c81652278ece31f28ecc6d523b13cb63798f2c9d4722f475151e98dee47a284ec61b213903ce0bb80f29ed31bac7b44fed852a3fb2480c567120138be3898e2e958706dc56151138152444a888c6ef22214896028801300220054510522380a2004c008801514b946de05491b6a4430144008801500262bca18cc05106313d060098f40a43f254c500521d87c2236290dca67063a34b290cc4151e89485e1b988a8a42b005c0ef8e889c470d24711521385ba2232907c03d06d2087a905c1b50ea9445e54983aea20306d47d04f4f802e03526a4c03d1a9218f277dc2cf1d12482400b8fa09da7006409c4ea58f123382735c0c3069a0bca70fc40f2201385e0df82068bbb17747004df9a32228fa6f2c1b703c9376605a83109b7309043dc4d9f9a0235dc6cf49db8812276a6d5c017036a3a226cfced30b7135ae15e832496af006c2664b4f864a35ac10d4b47857a3bea5a1cd7301a92cde2558b3380320352597c9dd01f52cae4b881fc96471b4c39b4b1f859e445a57fc5a3011d2b6e0da81e492a31f5c6db49018902133a0d5c7e711a9023e44c8950811b16443498da68117129457f4081897a3a92038c83d0f71014e00b813880a3014459b805316ae06ac3108d9e80df198c24b85b880db0cfc7a7833a80a3014c5ab8d9f03562cbc2c48b1f0c16014c5ab808f011a022c037807112021b2c34788eb11da2d3c599808110e221bc3e08051168e20fc6d387e5140a2d0c6bb86d30ec236aa028c08d011e21bc43885890c1601bc0368071111e20a4028901f11522cac591834706ee03a4700803d20522834061895302212a663c288a881031d6c5978b1f0c162b6c0408a990f121e1c5a18b23168e46cc25e915d13a9369621a81bd076d36762d4888c9b330d4c06183d1057a44b41b64d0581860be2664c0e70d3a1782635c5ab18d52d4e0ef830e96771dfc010c03d06d20082597cb3b165e36645a94b4b838a086a597c0531b492c9e44585a70bdb035c187436d881e)) (q (ReplayFast.packedGroup 6 0x5c009831902720a5c329888b03854a564758bca8e97056409c433986724a543a586a30b3a01ec03e84370dda4ecc21993b721f21e3a9dbc07d00f610cc2c086cb0c9611549dac56b10d94ece16c91f88e9701ec19c92950b3a006c00b84ab00ba14cc09c874a93630afc4d8538b973a2e5c9138b9ea52b006c9c59294a763168c44c85f8a75f1b6c39b53ad97da16245fd53aba5fe4ea61b88308a74f2f042c48bbe8c9b006c00b85a30c9a04e402e84a8a52b01ec19c801b002e12a402e81390d4619423a5c6a30c990ce603e82dd0e964a5489c859d07564e9c376871b0f060ce29d3d2950b3a006c255853327094e9673d8a2d10961c1c9cf53a3945a212c9cf93a19cf64e6a9cfcc0f17ea30349cec4bd12094e6e3838ee5173e07445c35399916222e4611538f88a221b29c4d0e30e99407680e8c20a5c3303c40d8c0ca52b1d2c00d92950f1212b294ac6a30e964e0c00d84a90a661e0c38d86ed05ba01f497086510756070c10684210e9b4d4c94a474b85ba01f43a5874d227216741d5939727121bb438d938f11194e26351874d0b3a006c9c4864a8877305458c8b55183a2e345dd8ba5057a10ea9cbc6f319214e56475939397f6306460f939122af206c8ab5211984e2ffc6118c1d24222dca9c8c4bd18314e3e449938d841a070a73dce7b181e1b6c60643398386083419c888ca70f23b45ee474b85ba4e1c376871b0e9a44e42ce83ab111a070c3a5878e8e9b1a8c9c3938d0e361bb416e801b09521d3429991e90ca220dc1d5874703854e3600d85a30c964e2e27e84a8a70f006c9c3938989fa12aa9c3d3830b3a4e16351864aa707006c2565381984e23bc61452e1a70213f497053818ca20e7c46d474d8e361bb416e801b095214cc29c86510ae60eac268874d03854dfe29c84a8a6fb0d1c1a7834123094dee44a85fe9f5f04bc0b283b498df31bc49a841b1f5d4de68b1922ca6ef0b443dc87e91d2a49f68f2927ca6eb06440c583b6a6e70a6c21a53718f864dbe36a911aa6db307432d8c02a6d712f42c484e1071a25729b4c05d00be100a9b3c1d106ba086a209c2df076d0bee2d482fa882310442098c32a17b290c51b4d75a17a35d29b2c3671b014d8e44386e726c317fc2fe856d0909207e0f9881f0e6d4d7e29c853f0d9d38a636d8e28a6bb109c233535b8f0e37b28d6c2d12359177650289a70bb94d662ce91391ce6194a9abc6770b3a3dbc46a87ed1a3a056c0b291390ca639cc2e9535591023c8c74a9074a6a723a49a8c8ed17bd4d3e6fb85b90b162fca9a6c5a30b4e05746c2813f0a8614d48f4534b8e6a336c44f53499ac617e29a3c2cd12694d1644682d305aa00ea9a1c88906193d6608d8f58a6830a6c103533f8de61bc452d533d80720d1299dc5d1161e035299ccff10b7944560618bbd222a2f8299bc4c900754cd69148754a647132c214842726454cce2648758a6631b3c3538584a65f10841d8532d8b0a1b3a995c95320820d12994cd1711b93ff62b88195053e004a0cec19d1ff94c9e07b85a70c054c962148319059e0dc42138fdd06814c8e009931aa64302e4015531f906a20cc7ee531d90de219c13582b692d725ac492531b8992132c008803aa63305840d25317802a00440098a60a62b08147a98602a627059c137854300c14c460b380d6887b139c21e84eaa61f018425385cca61b3a2406b930b80b607926b4cd6902214c262b084cca60f077c186530583c2478439252878d4a4a1a981c34f113d480e2c48e12a2db150c8b6846502c6018413283b3075e060c16f8671027545b62a1826b00c205744f583b1051a0b7415c87e7048945864119160a14345b4850460190361b6c90145fb8bf61802980c65b0c694bfe1f783ed00c14bee97d864ea5fb16746c892fb8c9604bc2828060a5f3221c3df8ad71fd94bde2d485ab14414bd6448861d145d447e367911f0d894bce46088bf17854bc668e871702ca1752976cd8d25da235c46a86891fd54bbe46c88d525db1ff47f552eb95be1b4c6a24f6d8ea23db43aa52e983be1c9211ec23d00254b9644581db07ee0c3a798c4cd0eb1170e2e183f707f23cc22e1c88b061e4b942e192e79a3a236a972c88b01a60c3a971c3df07ba0182970c8db25bf0fac1f48060a5bb13c46274f31910e018468e8f30a5b70df418452d988420cf296bc59b11d223bc4788bff17f6363c5e952d590364b4e34991daa5a312f470952cf905620b400852cda59a2e0c3b68c0ca59b1d7c3bc8b84a3a330543bc8b8c80a301448e851dd80a247728f0c05123c1479e02891e6a39701448e551c780a2471a8f1c05123c52a7e0288a9e80170144005509980a242627fcc0511ff13fae0288fea9fc701447f14d1d80a23472853c051214d3f660288fd89cf3014473c4d6f80a235ba845c05121153f0e0288fc2938301444e04d4f80a2353a7d8c0511f6110be028842e9edf01447b7443180a210c27b0c0511ec133660288cd89ea701447a94f3f80a23cfa799c0511e653cae0288f2a9e5301447944f2380a23c8a009c051002500460288010802b014400a4e9b80a23a6a403c051100d3a660288e9892eb01444ba4ceb80a233aa74ac0511d29392e0288e4a94e301445384d8d80a236326b2c0511ac9355e0288d569b1f01446c74d7580a235d268bc0511a2d33c60288cf098af) (q (ReplayFast.packedGroup 6 0x2bea2193f926e61c6c3878339080e1d6c9bc843700fa4f64739938f0f121e1405788851122192c329868f0e9646549ea88eb27e102be9cc8407015e513435093b8a89b1a3c6b986050d424f5447593ad272550766118bbb183a39b45c640afa7f210dc9ec80aea7734fc44758bcf18462eec5f88bff183a2e349dc8ba4a7e3307c5e58bfb176e30645c48ba127220afc36d881b27b70d2c74553b9857e4f6a9c7d3f926f210dc03e8e7306724f64148829f28864dcc38d848d271e221432586530e9646549dc538fa6f24fe421b8291053e4dcc19c848d283a4e3c9dcd3810d1e4e643ad87830d4221b42ba860117de2ff430393f0a71f0ce49b99379283a515c3c7868f27f24de421b807d1ce60ce49ec829f28864dcc38d93b9289a4e3c2ba86a1282a18064748c2317e22ffc60e85890c0150566108c1b17162ee45fe8b710db65052a26c3110e96194aa0ed3f9086e4f64a2853f197de2f346108c1b17fa2e8c15f86db26d547b65e391ed16f14de6a2193f90672109c9bc888311264faca2a864aa6f3510c21393f926e60ce49f8878928aa5074351801500224de2a0ec78504120dd43878651283a50241a0888b015d50762d1944d0c3e50729f8d3f127014fce41d9220a7e34dcca21945306721a8434784270f0608249f885870b5216ac97b8a6114aa180452753f1a8aa109c9fc93f305b6194c09c805d27e212a29f9c4270d4600549bf93f2a8a70ce4a2985a90b5645caa2bc78327015156299847b095150762fe941d2761514e9b9833928a31c3c057544fa4661942a26cfdd1ac6180aa25d4310c9541ee5d6907b16fd512697f830ea8872354a215447979a2e8c15f8394a88b09cc0305443a6e61d34a20c789278550fe25e9048a87b0b3c9048340a8734e9c5de8bc1174e2f1c5bc843f16bd4fee5f58be317562fa45b1928d17d94fe603d8e73276d4e9615f83bb072902be446864f0c9602bca1853738672101c246875b279616749e893fb26b204dc1cf812f11b650c4325868f26e6108c9cc93a50d46188400a922d0b9e2d0c5278a15111e3b949128a29103626529d2c6a327f14dce9e5859d27f60ce49ac81372862192c347839f11b604bc1d593d1080e1234a1c8435202a4dcc148807508f2128423f806104e61a843a69005278639ec0e293990eb621b42ba93a517fe2eec60e8b8d16e650560fa9144a74b4e944768a85282950ee40d88e6a87310ac3519437a45a50d64769222a867187478e54319ce611ec03b53fb91aa4f2c9e8859d27f64e04a0bc621282d50be3a59358a85b0b3c186542ba46a2e42a14c61b283d503e516884b0e064e7a93dd27b17394fee9e593d127f610dc14f940f05225044a1452518f924942a0dc8e9179e308c5dd8ba517fe3074162834f1036183425e941b05e526a66118bbb174a2ffc60e8b7310362d1c4d488e6a8531674a0bd3590e96173a9fdd41727964f4421390f927f6509e9e594258b3a41dc3255423897a39baa10c37115cd507e44c85fd145e3f74a0ec0f7098a00eaa0bd3c327964f44219940f0d1e0a4414f83432732101c246875b0d4250443a687871a66505c5e78c1518462f845d28bff183a2e345b98adf1036183c25e941ba1022662a0bd417283323b45eb5417a74228a467b88ed282b239c5ed941390362f62a08c6b710d9503e9e5940d8b3a01f4739864aa81711e42665409815203f2a03cc2310363072a02cbb1181e30345fa928d16d1500e0f38272a8031624728518f911e463a9ffc01100394ff62d5802ca7974f2c1ff93b7095a16a49c28014a7f71a8c00893f9a45a23a481153f78b5245ce8b98a56989b07d462653cba7960ffc19c829f08460a449ec8653073e23749e3886d27854fd61678c86a7c716a42d58076a7974f8c0c693ca95f700540088afb095d4fce7ee883f271e0d029f1d3e307fe19440ca84ad27e31a8c00a53ef857e4fb625e9202a7d71a8c00a801127d345cc91653e782b648ca9f2c8bd11722f229f1c07907fe0ce49ec93e1a796194a9efc5891c051d2e051874aa7bb26e443f53db8b1246029ecc5a90b5601d29ebc8ab08a61b3a9c0d38111d24f4e4758c24a79712b4258801915f54f1e29c84b0a7730a4414f92ff276714e4436538380ba017c200433986724e0c9e8801327664f1c9dc93caa78f1bb438d93c6a7974ecc19c938327a2004c9ac839f11b6108c148829f00364f2c9e153cd83b609ca9e5c86d0a7212aa9d9c33927064f440098297053e16749e586ed0e361ee49e68e7326b2192c9d9815b11b618849e953d5984630745ff8c2716e64a345dd519f98322e245db8b6f233e2fea9e9c31900260a5c37681c3110a0a7c00d85eb1e5a1a3c16c87b905221a8435b886d27aa23a49e953d5984a306c6108bb917fa2dc4946c0e925194f4e4778c268bd717ac26653d1832a06346c853cba7724f2a197c32f11554f3e0d18060a79b167400b85cf0e964d629e5c0792706006c00b84ab00ba04e49ac53bf96364efc60a53c985220a7c43653b98dee4eea9c1c33900364ee49c186ed0e364f1c0098135032a1944739850509514f1e16e829b278b08ec0e153c3a70e4f069548c26a70f23ac9c353bf98461f0c61353b986724ee29dec8b1117a2f3a9ddc29f052e1ee29dcc01b095a12a4376871b00ba14cc9d9d3b3276f06540c68650a767) (ReplayFast.packedGroup 6 0x1e441e4133826601caa53c6a1145d52964758bb6a947162488d5487a90e4e02a50c56b1ce5527e186830f27061164367549d977a103c5d3549b878e0e629f4c01327d152662ff80a11e39525e37b823d0f713f2e09481331f960182a4ac0610486033c03a54938c9652343294fcb9f9601ca91ccbff1b4e3072742ce852471521ea4394918b3a12b2a47c415175552360c7874aa90f521c6a8cd5111a9522e3c68897111a1d041a25487a8f212ac29c9486947328e447354898c1a2d92a43c6a30d4a1e343a69483290b004c9f5548390620acc436547f979e10545dd4f15a8fe105478a5481979e30a45dd8bff16e60b1420a8f39109e319a78acf15178951fea3f8bb09e2b3c545e4547f976a3cdc788547d978a10345eb5479a0ee12ac29f864aa8a32f3c2068be0a8672f242068bdaa81b07445d24d518cee3542852c011027141b63368d5087fb10245eb40af891a1d6c20380af0a7e0ff4a2894330b5211ec23c847f281a4294836871b094a1e243c29473106e5164a3c8015086a3afc78686a30caa15cc1d48575111a22448a188eb17e22e345dd8bff174a2dcc1a58607168e03a48bb514398322e245fd8bb7275a450c5b7547ba8f6206440a8c16a8f7306440d8c1ea8f3108ca3583e9278551de1bb830aa8eb1a8c2b953db857a4f6aa39c2d711262232a33c2d128cd51763c484aaa8a30ff4057906d28a251749c0546b852e0a44139545da0da1c6c1fe94330b525034852847908f602bc29f867300c251742d4865507560e7c139886528d5503623f847b0b521ef49dd8c2f075619540ca940ca8e322542fc546f85ae47e2a36c2390f7951ae13993c910b615cc00a50a5832a42927e8cfd117e951a688985faa8cf0b740f353d391121bdc9e9546597fe2e945dd8b4716e54dce1689372a8c74eec11c94618f721ef4285883ca8bf0dec234545198ae3c9e1f48f6e87fb02bc836870f07fa4eeca19801b095e3c9c0ca8014a7e318e43db8571107912be2d484ae9353223475082d500e512be00c850d095d0ff6836871b015e14fc203875b28a21a3c0ca943327ca517c3c487850d421a8c33986710d6200540308297052209cca3083fd084e4fc447589a8a8c334cc97f8342a8bf50cca2880af0ce24e040ca945d8d461acc9e48014a8b723c44778bdca8b319cc030545397e216245ff5451815e50cc00c85a908f612baa26c6071bed512e5f78bfd0c0e2fbc5e68c2117fa306c5d185891bee1b6c15f90d0a88b4eac3a6544382ce05a418753b980f64ee2a19c0af0cda50caa1fcbc101d22d7a9c5d38b1741489e6118bff183a489c61354339abe02ba9d5c2cf2755509e30b860916c950866718df6a8372fc41e08bd0a81b15c400a53f9859e50829fbc3c707822e4a9e9c0b300e50ce629f84b120ee12ac2ce86790caa006419c53d1a5fe0c2a836c0af0cda41b29e5c53f09554ee603e8436a53f1b443ac8e7a895f12bc32a50a580f606347398654a0db02bc81bc53f096139367f58e4c932b26545144f07858a446a695c6cd08a622aa257c15d0673063409c40af867202bc257906d0e1e1c6c9dd8f071a5612942ce93d1094e40dc9dc807727d61e243c28585107a1ee411c83a700c2012445090a50b9d40de2ce93bb18d64bf46c8807704720e7c1d487b904e6012442d874310793c1e81b83e907d60e7403085330f7934ae7838195095e02bc836870f27760ce4a2a929f0ae234ac9f54f07815e12bca2a8f06a6e74794187506d895e4f2c2ce937311b60fa41f5839f20da01829b9d3cb095e509c9b980af06721d6c9e893b90d1e16742039077253e194c40885710756005491688b10f7a4fac36888810dde48944738a8510960bbca199316a6e712bc057829f20ee4a7e3db87bb110e0eac3294f078c96194444383ab0f7912be05784af0e1e4eec94f93d1094e4dcc257929f094a0ce49e880af0e1e4eec7838433086e43e49f54f078b3a4eec6c8864b1e0e04e4285805b02b64a7446d87b914ae23a452a8d2b8f1234aa94fc0af095e1c3c9dd8339253e0654793801515f54dce9948432a53f02bc257870f06720bec57d4f078b563c1c0085075831a01cc2d5864e95f751549fb84a8895f4a7c19c80af095e4f44a129075003200442b88afaa0eb0ce405784af27a2167483b86530272017402d8a2b25452bee83a8afb09554a7e057829f20ea4dca8ffd3d3185112be1ff93b726e612bc9f1864b1e4e15c48ff8afb80be4a7a257c3ff15f6005432984af110e4fde02f92a2a6e70a7c7a1929e815f235419c93730e3602bca0693f927ee12942ce9359282a04dc9f5878900594fde19c93730e3602bca0693f927ee1e24a2a8d31005a16a400a86a328294fde19c93730e3602bca0693f927d631ac9fb9414a82f4faca0acc6b2895503603e829705224f647398d310ca601d41cf812f094651129dcc0110ad234c62d58d30815f23549fc80af0b3a505c9c09373015e129c2ce84a528864fe438d83390eb61e0c9dc8437053e0a4403a940d0d1e3864350941110da173c2ba86bb016a50541bd84690772506a70cd2ff05aa3862a06d3f9281a10da9dcd44327f20ce421393eb0672510c9b980af094e167432593591ce615ac2af9431025a4e3e8718060871f308460d8b8b17fa2dc436d881b097a00f41c75379970e305c5fc943f16d9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12343ad88d50f1e29545138039006e01d403f89c314ae01dc97b8a6126fa12f41a2889f23a6299c5358a65057a288c51d8109233613846d392c5149e15343db881118e91e3e326871b0f1d372e6e5940591aa515a6e5c71b0b56168c2ce888b1106161c1be864d091a1d6ca2a9501280a295452f8a27007200dc03a807725ee2984303937d1b96227aa02c64d0f1f1674a2a9501095214e42d1888b110e1e3ca838cec9d6b09041db437d8c9a02bc168943106fa14fc2e592c723ca3ad49b94cf9a80a3042557caaf00390df6a18837d0c42430c06980af0b3a193467c9077095651e4822805f0a721a8ca0b81e51e1a447aa0bc2d1002608ec1d783db223d33e6168870f0e36129c44688a323cd0df6a18859d282e19342e4950f28f212ac29c805f20ee41146988cf905a202bc30d8fcb291654449c0951503ca2b9c18783db06f95456351801329061d32a89cbd70f922f6aa88d4310c9a505c2e4878d2a1f1c6ca84c4a726e5505ea18859d0b9e0344069864d19f202bca0b950f2a2241dc2559479208a14e4a8686a32a12004c159911eaa2302bc326943119f216742e794170f21543e2ce85cf282e1e32a86c07527d5505e069859d05a2129c8f28061075e38cc11c8231046a04d4a0b54319abe50c2a83c6a32a0d542e441864aa86350c4256550985a21bcc009820104760a841db87430c8a2232a83c013278a3cbc147886caa0b004c0ff93c4aa0719141db5501826a53fe3528650a863193438d94310f123c3467c93c2a9fb4f6412253c5a78a004aa18c64d015e50c467c871b09520174698874d29f70b441ed85eca9f347a403b94f78f6e52bc41e543185a214cc1ff91e50e360ebc7199373026e1d5c11c823528613f2e7e580fca9eb1674a4985cea883081419e506d9ae64f0a326c64d28821884861935720da1674a66d077292552c6a438fa0a88312b49abd44126ae51046af88d4a88352c43369440a957206439d5441a962129c2ce864d0f0a1e2438794cd288252ac31094ef0b9d53c68cf88eb27a952ae310859d21f23a1455585cf016a52ac6c8868f0d42467c4758c1d171a2ffc5d28bbb29e22dca8cfcbfb17422dbc307919ea9e72dd41aa8b8ea9e307d401e834b01d2183c8d154ef8b3a524c9ac8e7300f61d2aa66d4b1094e193438d944106ee4bfc18883090b9222146b94e35a95e2aac71a5441a8821932a58c64d0f0a1e2438d870f015e41ac6af94b1299953b68bc83c720d1513ea2785fca99b14e402e94551abe1e143c4870f0eb63994a66888d0c962244449868f27aa4844a75c8eb275953363c48785106e1d6c2c385a30b561344a3a94d702725334328868f242348449fd88eb17f6531e3039392a90330345c28bd915be2e72a17c2cf06e650b444681bb15cd39964458653208a3992a08cd011bed1936326934b8cda357a70cce1928920b4c52a4e918bf212cc4824e8b85b601d26a8c1f51d212bee9fb94c71721193646a8d510eb62beca0893810f0619349a5942f29022f346108b8b18362ee45fe84bd10361b6c20a82c51d1653a61ab8b70a90323a4a449480a9cf03a4815534ba8aa4d2ca72c5a30d42192aa71c89f14d628eca4fc8e928394d2e3ad8afb273235449c087830c9a4d2c5e68c211716306c5f78bb917fa0b1473686db0b12402a9a5c4a90a7218043478cec8c9b35449c0878328222bec057934b285e1a84326544591323bea326c4a900ba515444c85a30c9a19449198e650c060d14267807d04114d2e6a8938115f6527c25387830e3612343ad944526960e3ca70d0fb16e14d2e4748c1d17fe2e345d28c2310361b6c3068365097a4d2aa44d0fb2911527e6a89381095214e4a2a878328222bec9cc871b0e1e02bca4f8ced0d1e18045e68c2118362fbc5fe8ba3057e537e36d94dd8b124b4630392d0a93f527c3a586510d461d34167837129b60acc43692291e5e521c19d54db9e823f7419d549f859e188ca4f54d98bfa52d62b684cea85f50bc8aa54958b5652ea054c0a9006d504657d807b1ce650442ce9044a82301ec73984a90a72535a692c5a31a494fa644190449f97064c7e550a5881e2ef27e5c18b0ca12bee6a8870f15f6129c9c0871b015e3f2c2ce8aab0e9a4b3c3dc9497214a36449f490e304c60ad435d8464a7d3090ca4a82b32822173a967c82d259e4fa2852d4b51e6608cc8524fcb9aa22bec25393810d4a36447e5818310b21b2a57dcd5127021c3ca2a84a915f61edc3de8539105608f4a6bc6a50ca2060c36554d582ae3992555c50b1555534e11994d1855e09ca553c50b154d52aea55874aa96351542548afb0f6e1ef4a57805d002e52c403d883ca99f056c73253858a164e12a66c0fd2975532e5fb8e0116d552ee4458883068a3d04a5d8038a993509c5fe8bef0c162dc2a13d42717c618445b1428187320e54140822ca93722dca4d54c787a22ef2a62d08114c93bc60ad8ef0a98728ec94754c1897a4a3aa5fcbc1175a2f4c204907aa97b369c5d954bb9116220c0ff8344a9730b1470954b791163cbc9ec4acb82ca2b2aa5ac05b025a01d4121496b92d60752a59c2c5177148869108f2d15e5521e05080369aa33544a4354b1827208f42b88650a95f1edc14c87bca2c70044916801322c552b65db8ba1069e0bca6a6cbff17e22e946a68b72a95701e441e8fcaa953) (ReplayFast.packedGroup 6 0xdf631086c886372d0c18d807f27d602bc1be4f1981ae2b9a1bec37d278e11ec2d48f1900f24f82a07ce7b281d3c669e3807d08f616a400c84a30b0a4f0c78c8652a3530ddc1844f199e3246a40ab88a50d9d2c7e4498b1eaa4b15c441d53c78d461a9400a4b4380fe11ec2d48653025e411418d847f01aa4fac05786a30d4200549e193df16864f1aa91cbed17f62edc6fa8b6ea78f4f0c9cc93c6a7bf0b441ed83772a394f1e9e393bf08fe12343ad878b111e223415d952311d6308c5f88b8d17fe30549ef8ba4aa47307c9d6936f18215486a908f11173d54867888fb7170d54761d7828d08c153d635c8462a7db2e1c5fc8b9f17d62db42c4860700514f1e38d84a315574b8c55580609687006431084a10b9e2d0c9d1c23100c14e6e1598464a3533bc478c431b91aa01fc23d86a527d61e242d4831b27c20df6310837c9ddf308c60e8bff28a2206c51c8e269c8323b45eb8bdb177a2f645bd8b930f924fdc8d4437d88f653d218dc07f08f611fc35286a3002a52bc35080af27d61e1c3c4868f0b52006c00c848d0eb6194c0978eef0d720df4258805f03ca0c6c326ce7b0b6716c46118bf1183a54745ff45b191da2f5c5e88bd3249a2f6218dc6bb07024e6434782b31e1a21b474088112452390473d843b27462a1447385b110fa16cc9cd864d145228c46578109071a0c6c9bcc6070c2a2d9218dd37927da21f418d45b397ea30348ed8b688b6339ec9e394f1273628a451889351a2219342c485b10b662b1c5b2464d8c9a2faaa78cbe70c2a2da29e3ce7b278e4e6c5148a31195e24d41c693790c9a16249f6cb7f17ee39b45d653c797ce2fd49f68c0c86fb0df400c84a10b9e2d0c0d24eef88f616a4329812f07021a9435180150d421e1c3c4847f091a3bbc9e386cf114251cc44682d1074610eca7894bd91da2f5c5e88bd3248e2f6218dcfc9063652f25a1d2e31686546644283ae9ddf1e1c23f801b0c421284a3986cf00c2082c43288591ddd4fae03f847b0b52192c03f847b0b5200649f595190ca6411462188dcaa3f1d6c25287830c0318046108c1b17de2ff436d951d90365002a8cd38127d601fc23d85a9003202bc32990451e32310c0ab94f10e99544605a9448aa0f07149d54dc5975637145b143fd87fa2f12821c897208553c63518465056600529f5d3eb11ba0f848e594d1a8b630944798bdea80312f43039400a8cf2e540e88b7ca7d701fc23d85a90ca604bc822801b015e4e043a693eb0566519ca4185390d764b8c23254678f1a006c38d84a300c21d349f592e315554ece1478272a71b47941d75251a8ce0eba6a7c3dd155708c4a684a279772103c5ef464d97e22f8c9288be887ff16246d343a183a22e2a1bec28d04620a649d9806081ab16a48228aab295e005203fc64d00fe0ffc46a80d518d6192ca8c837d282a39cc83b82dd272e08d403e871b27190df6326853328ba02bc9e18d4f07ba3aba06ac64d00fe0ffc46a83a11f6634c4347837d091a289c16e939701aa1a843c5870f28e653c206ac64d00fe0ffc1be88d507423ecc6988653025e1e2406a84aca9431a8c0094a278eb6293c52b88eb003a1e243c386a1142a28849288a60874302bc32694a107fe0df4a8883a1144e541aa88c789095a1884571538d8e1e4e32a87c70f111954365da8bf91bea2db29c6d4732719035606a93c58c42173a6a7c53328ba00b21d0c0af0c9a5284a839077015e1934a5083ff00fe0df4387878515564f14a2a83a10a66191c1db804925c608e4450912b02ca353aa02c83d0f0a41da513c64707620b7c01643ff944e01fc32680af2a1a0ffc97d940507ba1d321ffc0af0c9a01fc513950d29425444a87853307fe3fe4971874caa2302bc326807f144e543438788d5278a1d3429992e2aa1b3abc46e950d18d645caa86ceaf2a2234c4822950caa233abc32383b107660b7c11f807327d5541e698802ca94347a43238eb49ccf22243238e669d5f0b7475743a185be0e84038c07500e14f1632983a50f793ad616e8eb4944f4f143c693c50e1e1c6ca888a270c9a01fc16e888d015e52847d98653208a541c11a83af04d2539444d95052a37158c2b8886caa0f04bc16e80610a72541aa50c2dd0c96546473994a1046a157c1d7826910d95466325864f0a66545e0978060aa2b2ed42078bdaaa2301fc32694151f66543e698904500ea23549f5548b806e00e41a3834f0676296aa3cc135076d501603f864d25f60fa446d53c580fe5014326947920ee41141be84ad1a62522c255805f03d20b7435193c4a9230d2c01e80e9169d522e03a93eb1ff22372a18c56d0ae21d62a0bc2dd278b1bcc9e282010025484611a81c2944f23549c0407f8b3a12b42ce807f1b9616ac443864d0f125154a7c88d5110e01fc2ce871b20d614e42d18dcb09a251543c4888b0b0e19341be80af091a1d6c513883729ae51d4009950504760edc32286c50c0a484448d540d91d6307a48dd22712363532908d24b11d648445f68bfb16de2edc4718054a6fb0af48c052c591d63062513c5ab0b46222c4418587144e00e401b8a5725ee298400e8a4f068a12f445991d3057a38a26e5c785095901fe03f949098eb50345c649c380ea01dc03993f280ff501403f478f902a309a03fc64d0b3a372ca2a85a32a0218142d5888b1106161c443837d015e)) (q (ReplayFast.packedGroup 6 0x11e02387e50ff61fe4403886110be04bc3a692e32a6a4cbca9982d11872457c73b842329414cbe16b932eaa674b8c0979533032a108ca9e859d258e194c89c80150a2154f6347875b0d421802a9ac12f2a6a516432785a319d954d69638d90aa570af4a608b74aa53162421f5517897a2ffa023c04729f719c446a54e3885a10ac009520785be481aa42c5a92813143424587b70ade53da023c04727014bf62d4864f0c9604bc2808060a42304dc635912928b147761ee8ebb2421011e8ee80470dd2517c74986a52909477602386e91d26517c48d875b29c6408c09a92fd05a21c940f081df23ba168c9438654a5fb1ba4a2f8e9320461c9409a86e9038a2a4c62487bd29f614140f195171d6a4bf42169408aa2f2a4ca7d81e300c20b740b483b4a9f709b40ee83b505be2952811c0112045538e02386e91236538c39281e103be23a4a2c8c6b05f6295a8eed1dd0b5216ac03951dd826a012497d86551136141421691dca9c7011c3748e9328be1d344749291245a04d421281a11a36065c5f880dd0c2635a28efc2d723bd3a4e4168e929d834eec76054598cde5162929d25303c5517e285882b0f6d263e81e83b6808f011c347939912361d6c4c7945f29c6306c6108bfd1036389c51d8a8711ce1d3430084070cda1a8c35283db0b3a30e42e681370d724e6c81154e38d1e1d3430088e90cda1a8c35283db0b3a173491686b9298b108c9cd545f931e011c347939912361d6c300859d28be306c5c58c2918422e8c5fe881b0db612f47138a37063a290c33685cd0ba6181405a8e51207a2dc443e865306c60bcc27688cb0f45517e3ad868f0c02246ca2f88e9183a308c5c68ba517fe206c1b284bd298a227aa2fc59d0c0a515e33685cc9ca7181c729498f8d42011a09cc92d131e0ab2023c1390b3a246c3368d1b18d6192c2e685d30c0a186c81e92c1016a1d6c4748c1d18462e345ff8b73103612f41b7803d1c4e28f46b3838d008d4b06960872503c2077c3ab850114a9512e40d8e50a2e7141c00a515f9c660ed414b82448273246c3ad915f18d61d348b98ced0b061604a258e7d025e0184a2b8138a2e7457c635891b0eb6168ca72864f120204bc09a91730c064d2c57f91129ad323a45f88c1d171a2dcc1b2803d26ca030c6b451739202220444c872501f607142fd860528be07840ef80610a0245caa2fd4091e92538aa2bc1e129f5512e971888328ae545c327540998362fbc5c58ba317722dc49abc34b057a07d46a4516784da10128afc91b0eb619bc33980610e9a4b8c8b3945702720784a7d9357026e30e209cc74d0272101c210860111be457c5d193db91d22e928afd3db11d23d2460e8c23171a2eec5ff86db057a457a9edcc1b171630845fe8bb90db612f49ed5357a7c21c941d588870dd61954288856b0b02438a8b3c66f0ce6018448d85a322ce168c33792e30ce60184440888511321c940ee81e11526512ca9a83b5084604dc32093572a5504e615a92e32a6a119416b81a122520ebca04823504c204e41a254579102221444d87250842078488b5167a8ae0b440f0944929f604dc6d180a122ce1952a2bc5a30cde19cc030944b0bf20e144808655026e4d2c57f888d075254d2a25c66f0ce6018415a92e327121afc210945ea6af122c2628b42a6971bac3768036a393306c4828c20a06f0ddc573491b815e246c03f853f0cda54a25a1c5a9002a04d432a491b80fe19c49a5891b206e01fa48dd457015d0c6e8e48c56815f4d2c03f853f096201fc33880ae848f2244301413996860822057c07f0a7e0c6c9a5891b26ae16a423d82472a4e0064057865502ba04e4030807b03064f0c95b88a508c609a4233424780fe19c412353898ce61afc874d0e900c1450e5bf8bf717f22eb40fa93ae848f4e0448d935708f616a418d8655003201fc0ae813903064d2c29f806108f2006c38d80af0eb6091c6178c4910b6098c232874c848f19540ae8139030601e403d853f00c2195c24693e5048e20fc8a1874d056a119c139834725fe512ca64889f14ce34044748d4ca28714fc0ae8061246617ec35e93889e4f222c31f912892373c9c38d870f26960c6c03f853f091a54f48359455003216a423c94730caa057409a806128da54ec338815d106e1d6ca9f93c3155600542b98575228623ac5f8891b0c0e2ffaa9fc89124c154f603f86711e4e4e02a10c6c108c93c9e3c4934b063601fc29f9455095200642d4865502ba0184a9e8f27284154f638d953b81ae4dcaa10d34b00fe14fca2a831b095216a432a815d0e1e0184a368657015e12343ad874d056a4b8ca9a846115fe0d1ca64838f11d22fc4a108bfeaa732df40fa8baaaa6f23b45ed5535856a4b8ca99c37b08c154c62c09474aa5f4dcc1688261271954b636982eeaa5700ec01b85faa7c30ad49718272863701fc29f831b26964f84a94c78509614f8603f853f269612c418d807f0a7e4d2ca9380af0e1e1c6c835801b0c7219c435886730d461ad49e393c300c253dc41b93e0aa4f1e24258551f84c61ef29f5d2e30765393e71384bd1c9d4f8615789dd08ca082c13182a0863701fc338831aa7670a6414a8aa296870a549d9431ba70201fc29f934b09620c6c5a186a10d1e547a9a5c66d00fd2d0e18d847f00fe18e4a5793c686374d2c03fc07f0b5211ec46a831b0c95) (ReplayFast.packedGroup 6 0x49f6168927d00c151862c194609e531bdc16e8f28aa9347a4757850525c5551e16f9210898320942608734a79b08dc9e6554585a24794a4f502580224092aa1cfeb11b553ee41682b30846498c232549f87620ebc097949ea9eb1fa448d946095bb1bd456e54e983e6209c59154b1a5fe0b3c21091f3075e527e11c8060a8c31fa428294578cde151248fc03500661ce2057c75b091a247c0574de584c23792a04c49d0fb61c0a9a1c67125dd4c9e2a99192a60b0f8446e52cf83064b060ab81a49f2720947c9529183a248128e4cb8306aa2ec28d8c61b0b9945f606e8112a103184c30c8b62a0674c9419f4de780be4c12692cbc710362f22023c04719d6287ca684c4980f61a9473e4a5589da1e8a50fc7f729f5011e023938093c31ba4286940905f619540ae8fd88c032ce457e8212863f1c643f791e081031b7439a407fa2fa46c40ff946080d7183425e831f0101011e03f87e50dd2011c4fc875b00d61c940e281e103be4a8c282850d00c218045c58bcd14aa16ac16a812d019a223405989e1066a0c2c1f7874c93c3037460d8bb9058a07d45b8803d06ae2d3a300c9f900d601fc3f286e90e4a078402381df25461414030850d0c020b3c3a688e906e24bfc52b80cd06151a7e44c8e5c8c034a8c28686010d3e226c4f08a1f189228442d58de6989310543ad835903ea3d1447489af14de550a50fd2f71bce28824f0d1d31bce296a34fd2a30a1a141403085a311d251643508a57025a193a300c8e9179d01ae02393bd00fe1f9437489f90eb601ac60d8c2917162e8c5e683c70e9a1a7c3008a1f189240cc4f04c4997462f3415f945f136a2a14a238393022e08843dc881110b220b447390230d1e068468d86230d9918065d18bcd18522e2c3f286e911c623846248bfd1a4a1804819c36316e13496302860717de1674a2b4601897a42044cc860098931f9450fc8990b461ba4392888d152606e416d8c4914a9127e00289f5093d1a7e5e68ba3057e30a41e38b8b18362c5456893bd28be18945dc81f5082a0d2c7a289a71356245418e89b314762a1465a82f3288e0e4c0e38095044231243dc8811259e1cec473816d097a12ec25b869f1216287a4f0c99d0c0332d40e2872480d7011c9de807f0fca1ba4a2f879310821d6c3a6929111e223a456a8b1916aa30745e78b8d057e0d94aa0889f14ce29ac532831d136628ec62081091f0247243008bff097a01ac40888e111be20943dc92390bca41c411088790b2a0e6c39c81771f0d01ae25e8109210241e417780810e76238c34e869b0dba07cc03590331f0d18061b2889f14ce0c747c08c1d16aa2c6456a85a30d4222645b98dbf1a4a204441288270f6e1804286890102da180c99389e09a4b00f42eb8365113e29b46b38a6519ee29ac51d8a2316aa2c6456a86252582239c6928175042612ec0bec54d09d105d60be81749a4b226413a81f3245a1cec07c84b31a494b061b2889f14d628ec83c8a67063a36fc01e8f8114da359c51184170832180425d84e709d21cd429186dd20ba24944838961016e067c08a4601807a0d9444f8a6d1ace29ac6a3800500d624b44fa899712be1804156819f096e087466a80b71f0d47265dd947f18c946c60de917c9eaf0f1c15f839293c3525c01b438f86ca0dbc5ad407f808e01fc1c7874c82eb05d4089460186de00f444f8a6b1446127e27384e90a4615ea1c7c75b071e30a45c6849f06e23d5c60e8c2310362ffc7138a3b14d630a4306889f06de2dca24fcb8d179e3074a4f8bbb28fe28fc1ac81f5135e3d121c7c84113f21bec3ad88e923920dc47ab838f29c2306c610881b17fa389c51d8a87147a259c1b882cf27321a6c6ea88e70c02393c2c384071e7a19b406e833f100e174c2e694931102034496087250c9e0c1ca7a438f91d2538460d8c2110362ff47138a3b150e2f349cc849f071e273e34e88e6871f189460d8c2110362ff47138a3d071a28dc52184bd0db62e2c5a88b1516e20e3c01e84e90a4615ec4f789e1125a464c8d8449f91d2306c610881b17fa389c51e8967146e290c36d8bcd16a22c549cc88e3205e18044e785af0b3a19b42e985cd29261814276838f20e21e8c3e7849ea3932f345c58c2118362ee41628e6d03ea105451f89af29d20c827abc2cf0b46226472e86eb0dda1c44a5893429ad3278c81749f98e2e02ba03fc0470eb647244fc871700fd27e63ad804723924e644fc8f5718522f3c6118b8d174a0afc1b28d692a87227caa0c61916e535a660e86db1036299c53589e91476161c4828e2709662ffc44c86a10c0617e406e86050c3635a27abc8e91eae306c6108b8b17462f342ce85cd10360afc1e385d30c362dc405a8bfd06c6389c65882f2a393195c4fc866d27323d5c56a8b1916aa30746148bcf18462e345d28bf1057e206c36d83650c2638145338a6b14ca34044f48a3b19ee40342c68905103e41e46e484bb205e30cc473817d1ad13d5e4748c1b18422e2c5d18bcd17de206c1e382bf1eae252c51b91c91c4e12cc5fe85a311321a842fc860316e2181406e803d018654f61b181109eaf0c748348b7093f33a144fc8f49293e23a451f8c1d171a2eeca3f8f5693f33a1460d8c2117162e8c5dc8bcd069639b40fa841513f1011e0239380aa6b4b8c9975533a5f6194444587af076952861ee8265075d))) (q (q (ReplayFast.packedGroup 6 0x4954959d24724c323b45e9525597e2493e4768bd0a06f011c3c48e7b0eb60ca444885a324c212cc81b924f179e2e345f095a71775493ea0c8e7b24aa126c927525597922e1c5da95a717b5493e3e4924ea06f2f445df8bab2b4e2df2194c329206d462e24d93a0a06f2ffc5fc8be317ea576c24d914300063b92731c51b13de15ea6c9c01901f50ce602387890eb60e1419c8f5d1b262fdc5ff8bf917c62fd4aed87c909363b94a078a29148a32bc6479143120613b4449837503d60cec19e888b2565364e73d93991cc62f1c6068c1717d23074ae9849b0f921624303889306ea446c6d482bb057e02d419f833d173a364c81b4f5d8b3a19b468d862106fa56942e74e639cf64e64194889306ea398c5e78c2317e2501c71385890c0e12f451b85db1eaa03746a58ba49e2b0fb48c54e6386ea224c73d84bd1cc60bbc51b8a3d1aee259c78a85890c0e27a47ae85e29e2b0dd44498beb17ce48140e28efb28cd398e25e88931cf6576497085890c0e126c2ed80dd1a960cfc9d082bb215d176e8a485e303d6281419e82bb13d10ca673d939906524ec4a3f82ef146e28ec6bb8f150c02162424d85db12651806a478bbe8673011c1c293990f121d6c31284070672398c03d85472772495440893d117822dfc5fb8bff17f22f8c5fa87c909363b94a078a29136a2a1465788e729d2240c30081eb02f226c45cb8cc1255603f29e8c0470eb61e241c283391cc64ee41ba95d71cf64e649e8875b008e1e241c283391cc6495440895d727721894a128c2315aa2d545f88c151c4e1624303849b146e508c68087cb0f9a16e40a9c1530b79509602387890eb6577c73d95dc9cc739ec7318bf717fe2fe45f18bf52bb61f2424d8703145232bc8a1842708524c5a1c2c8910c3e168c1c285f912024aca731c4071cf6175c73183292ba5398e9cc8893084e10a499292a1245a004c00880152052297c50a8a4f057e162424d87c922350ce63c4866d06725092194ce7b27324ec41778329146e2f3c5f88e6317750ca61778a37147e28ec4d78a8711ce0ca42c4924713d2176e5d882c517890ca65df8bab2a720b1419485db12654ec6aec8d251036162425e8b872b9a2ed292ac0470f121d6c9dc858121f2541c9d88bff17f22f8c5fa87c90936503c5228bf717f21f24aed923f096649542b953b19126187c2d183852762159c95955db90362fe2a83d5d7008e1e249dc90f906ea39ec9cc875b2a0e4f465e38c0d182e2fa460e87c90b12181c24d911b1b520aec15f80b527a22e72a83d5d7008e1e249dc90f91cf61d6caed8bcf18462fc460a94071c4e162451b8f551aee2e94a838caaabb7575c02393b921f21e2473d875b2bb65774aefc5d706ea224c73d8be7181e2f149cf84bd0b12181c51b8a3d23363d544b382bb1736178c9d580dd2203440466055dda1f20bbc9238a3717d635dc90281c52756519aaedc047277243e43c495d9248e4b82aecc81b17d5575e03d805d0cde13f46eb55a9979e2e345f095a91775574e73d9399178e305cae98c1c9bbb099c136846499c718246718ddcabab200433d88d482a7054c33455d3981a2fa45fb8bb30f92126c16294a2aba312f471455cf86962e8aae6c2c52b97402c94752b38c964acc32a55c9922a319a897c0eb017a44baae3c9b50729571640181dd0e49570e0f08724ab8315ac28855bf978e2f2c5e48c7d178156f65fa8bfb23de2fdc4098bfaab77056c03055b98da62f62adbcb9b0da62e72adac56f0ad6122c03b55b3a8b2193aad8d459250e192aad7c50b15ad398e1628e62ab3f4eb4acf8bb6ab5b01742a18dd6ab572fc45ff9131174956a625e95a79aa231c494755a583061d2aad1c5350ca9568681483c725413d5e45b8f56a84b3644785818d0e950ce619c9424a8bf3a54a2f5571918255c2acfc2c513d156761b28aeaab372fc43048bfe968b55645a255998026005450a4a798f9a29e2acbcc0d17ce0ffc5fa559597d254b45f15593858a0e52ac8c1a30d95035637a850d01a939c644381371ce2481aac7c7b911120edaac6c88506152b762d48adc9e7f487479f558b8cee167446c88d507ce3fac2a0853729263c2aac4cc3b0cfa315446c5587a07a4d62ac2c239240d4a6614a81bd041d3d5645e8f549def04bc77b927c943b4a648e14669809a287433455838482070aac0c15f02c20c2a754cea917d955fe5fd88eb17fd55f672588d48133026406453479f3e4d1c625557b8fd249c2abcc2dd076955de20c88e6aaa3217caa88d569f8b06547e25575857a22e436981d1069639b47d48a36aae70a5c1d85571857e24d2ab7c3dd25c65164773556d89fa55b42a25263856620b49314dd78c96375c328556d90a615caab5c9af064d55a633b8d8d035623546ab8e4b02b64d647854ccf999e34b2ab3c589175555963ff83f311b9558e74a882d1e855586971842308c9011e023878c9f5335dc18e8fa913d1557e00b80d6937b4d9406189bd14cd55762ce85ccaab72f0415f8b96aab302240418b39097a13a2a4fd2e3293d53d66f7887900dd0bb617685bc9ad3160ca7a44f79ad213da6f5c5c10b7203146f5555780ee14426ecc1c51bb1555637a850d15ad554e09794592a6655460b086caa4e314148f4521185be48449388010aa9f49f428287bcaa9b1bd4286945f1d262d0aaa5c12f0ca9) (ReplayFast.packedGroup 6 0x2fdc5ce8b8516d6586e2c495eb8c160f3a9fbd41907fa37141b995a7068e4fdc92f4dc5a87239bca0c8dc524c15776438886f0fd620faad3cbe917ce493c1ba83771d0a1d84a48838517c50ff612388af0c3e0ff45e38bc516be2f049d386d3097a1d844768bbd19862f1c3028ba716f24ace07481f522910ff612383fd19863482937c7612bad402e369900a9bcf1d84af58be29a4322bc30f8de71a421d84aee4de7970a2fa46068bb30ef6105424d95a69a432f9c6ac8bb116d22e0c2c48415138f12f46f343fd848e348473788af0c0a49bc5f38bd71ab22ec45b4858901d20b141fe8353097a271a937c8af0c3e4acc9274d21848e3482805c589201649ba9fbc2bf27ee23b45e9919916c158661a4834d16c1585e162913d1aa14dae16289e9134e0db2875c26d00c13a2616785ab0b5243ac9dc8e88a4df1624369893318d2126c3b0952d26d61c0c408926eac2b028c0ac80d6ac271d8c902561196c2030c563560f8da6126c86855758ec655d2b06c5430a7621c2b05c3c7133558261f781672b19581e3b78b82ac0b288c275523b973a2e545cd923b172d57eeafd8c18abcf2e6c3e18b9e9c5309bc46b4247848e38a43388dc72baa23543f68d1d2b5b056c0b08e7d0ca2157c36555519ede57547f54e29848e38a43388dc711aa554413894251d2e0fec404948582b6058432886cb0a161612a12cdc70ce23f3c68b8c7f0a7a535c6eb50d1a1a216e295ac49b18893a2e3388dc711aa3fac29b853d29ae56b2714c24726861e2a4fcccd906ee3f3c1f8891d18ae09bc95a8309014a035a123c247183a0ce496249a986960d8c5ae4247848e0e140234247808e50944fc93ff008e509412383390eb63a2c5e78c2717e22e345ff8ba5057e12f49de8589278638a4611807f13522eea03fcba5171a27e4449837516e601fcaf387f11fb20ee4a424e8b8672091c74554ed8db6580a745d24b11d63a2aa42c1a308c611a421382b89d172f2c5fd8bed171253b45b7407f8dd21c94a42807f15261ef43dc850b107a109c81f8e8b0679580e80582eeac0313442b955ffabbe55fc4758ea9272248faafec49b223557ee5fd8bed24763042afccad516aa309c60a8bff02a657de40c8c26a95301eca544e5b9cb62e6aafac543101d57be15782a0848f509412389f927fe011aaf4c91b27ff167433692278c42173289ac4bd0b12379e0fa956a93c3004c9ff4247abd2091a18fd2ff2b02118a18bc3170e69091e1238047284a27e419c89e117e22ffc91385890c0e12f451e8de712ce178c06e831f17763a745b9431f86e60b3c18f49e1848e4e64023942506721d6c4f0947b11d644d26f3c8811106221445188a11bce516432592158d8a157c2988584a26b2f2c60f86db22692786475947b059e0dcc4498bfb183e2fb49d693910c0e389c51e89670bc6037418fd2151f41091e023942513f20ce418f82472bde2fc45ff8b8d1776162425e89a983ea51fcab58b72848f1ba444885a313c226a444693451b12091aaf7c339284a011c18f88eb2bdd57ce1bb95f185a64852af7cbcb17f64eb45c49391176e2dbc0fa84152ad557b608080b2863f1ba44fc889306e60b3c72e831f0b5616a4392807f03be00dc66055e98672011c8a993c2a847099c134830e82a7162424d86072a5a508c51b87d70faa054aaefc8eb182156665e58bfb275a4e445b78bb7116e3a74acf8a049e0f126c783542586721e2a89acb89176e567c89a4f5d80225662386c1c5016a50b219cc0471eba509460e804706720e145e38b9d078e0afc0238789181a2fa424d8b8517ee1c345b54339808e1e24a128c0d17d2126c19c8b85178e1d6c1c293d117661054ad3cbc7058a2fdc3038b6b06ae03a48bb90b0a84b011c7ae80470f12509460a86d3179e0ce49de875b17e235a41c28bff0b12181cad393d12bbe56a2ad3cba518ea0afcad35425808e3d7402383390f120e14476942517ae2f449238bd2a84b011c1c28d690f1257a45f38bc517062fd42c495ed284a2e6c5b494ed857e53b2af6c78917ea12f45c18bb1082a07d4ab58b68abd3011c1c295e91782491c5df55e99ad21e243ad95e9284a575e36995d72bd712f492395a5156a2cd457c8b7d172a2d8c1b18aeb133e266451d915d11be54b2af4c75b2bbb57746e2c6d3097a491c5be8bab2a722d8c162928f06ae31c46e255e7a2f241a2ab5ce9d01d20d5cab58a0cabcb266456f55e396fe2f4c5cb835d057e266aaf0c96712b94f4644983731c8216ac2d493d11df5577e1bb92ff1bb157765bf8be3175a2d9424d86151c6d52465be8bab2a722e54a33949116c5575e5bf8be316ca2e5c15f83c72b9b0d8c4cd55a7926a28a465555a58c0e183c5b15507893638da6ecc49b291e0aec49a8a2913ee32ac6ec85bca91f126c1858309016a0714686542586ee224c72093ab0b5616a49e8d0eb277306d401c50cba1962dfa720c3731d420b3ca17888d1f421bd4a434e37807a10541ab8e368673011c19c859d0cda188436285cd10be246a19cc3391c8240de60e8e6f91da2f62720c0470f120ce473d875b0c4a40dc4498e6f0c3e34cc455834724aa39045e78c15171a2f845d293b1857e4e861dd899a9cdf39ec92a93a117fe308c56a8b55182a162430384bd280e126c73787350f961f3451b81539a02054c6fb53a1a832)) (q (ReplayFast.packedGroup 6 0x28141ff564197ae433c5b4563f98460f1ca864e0b99d63d8473d4c438ca6382c6215639802200540098a5eabc70eecaf1562b87760afc8678adf16b13e161518f84a3ff1e24b1551a18b2612fc70942478c4a091c1c28c1b2c72468436986db1826429c9c086d30db6308460982e32c414686b1c838523fe304c675838518524e041c291ff1826091c1719621070a2fbc5e682bf17fa162445b8939148a24d44cc89f723fe306c5a88ad11842206c5b883c7116e0afc061913120d20bdc46486630cca1e941268229234147feb1c8385179a091ca1291feac7b291c4995425a84a33628ffc2bf183630a445b91ff17de402c5fe563b8fda2352b1cd639070a2f7c5fe8bef048e58ec6098a1f2c7958ee5e68c1b2c7658f64798c24ac770afc45e900aac730e143a6555392b6409aa96c0c50b753e4e3b18f92803f1d8c00f536b917a4daa035c76b00d526f630989bca85f224ca17524d8ec24932744c5a31d11234e4698ebea7a71d84a964c4d8ed23132980c6f527a547ce2c593009ba3225c6e8517787ca47ca6bdc9371d324bba6bacd751af6345a89fc60b22ed054e3b98152803f44fc00f4f7d917e3df2a48c7612921393696f8e4c9def3bdc0305211826e4842a95c87b2a55547602d9552a89f168ca2750a18c0e42826a4c3631a9115663b185589f6318847d84139810e04e2a02c56b280950a6211951ca2bf0b448af51dd85ba47729c4c66f2711507e2cd941ea62b166ca145163802a458a6ffc5891bfd45b644c931491a7234c8b64c518f5e314295fc05f257d4ae60fa92b89e271dbc789512785a2449a9efc42327bd53a63b194e8a7c3017c9f0552f80be54baa77c5cb29dd41d60ca9074a7a7221c9e954958b525252a82c2d92a090f3e30a83ce9c0b184c70252f191a64bc240fc6db103d4d9630c9364a60322d4980556380b6558a1ffc60707fd510644b9440ac5f1ffc871549b857e526aa53c61b294d12be25782fa936322dc4d8536391024d8a6e8c6f31ba157163af889ea54f1674953503186ca40c28f9c2cf23e53d4e1028f529e571bdc79555a78872569aaaec6ed2b89535633b955ca64f147499354b7910e52da9fac37127e9522644e94888bd715b42f5530785a64c1a944c07d2511464e28e9192a1e71b9c87954cf8746533a942c18329a9473e16892848be7060c8e740ad8be602b26e6c47b1b9901461388050a90b1fb47f74e7d8fee23521c2c3851cfa58bc7b086711d16371c46a8e97290a30eab1bc6e90fda1c7c6f8cdf10e4158d644385a91939532ea658bb2ac672f8c5e88b631b8a2eaab18c537101158be1c295ad8ce23a2c6e388d504e2509474b95ad07f539f61c28e7d0ce206aa73ec38519e24d0c3388dc711aa3a5c6ab816102b61b2c2c08e7cac573dbc3fb962b11aa1bac62b826d04d23a1c9bf8870ac5b0bccab88998ac5757543fb89c0ac53303c4cd8b869d6f3adc5f14385848e33f41c255b398e21cea930c76f0ece2e226edc2291b810e161c2824724c2376c1bb8ce11102220c44295b325fe19bc32594552c4b14dc38f55b386120c2c0f096152b65530e5df8be917c62d8c5d5860116fa54e407484bd24da55ac4d58879298525f62ca897ca3c7077c8f1512d8a7e1c7a6edd261048e330c1c286251d0a376c5e78ad516aa2fc45ff8ba517762dcc305834d01d251fc815912d134e0f0c1e28d012262353429486689bb7376cb12962791d62feab12cddb252a492c7658e85078e23ac5db962716dd376e1238e852c42376c5f18bc1175a2e5c5b28415078e030c1a682f31332310483d4ddb9d0a58945e38bbf274e2e9c5e48ddb16bd589674294392c4a2e745d98b6b078e589e20a912cac4b50e42c488b11d0a58945c78b9f16b6376e8cd860b01d228146ed56258b120f1cb128b5d176a1b6c43f89a320d22ddab12c3c70b1210548968b6d0db6466c51b84bd251e2d62896c0c3069a44b2a1cc8b11d0a2fa455a8b3515f22e545d5860117d657645b183c7168e0d344d38915063a26cc8cd8a85221632d47ab859311ce06a4113869b0d3a30d2930c24724c22fc45ff858928722f845ff8c1d242e588e5dd8b73087e2e32a1cd3c324c22f845e78ba507760afc5f88bff0b1230741c28247171a2dcc834962113324e6461186db126949869308247242e50e489ad2171e3623b45ec8bd117a62ea45b0913516f5498693093c2a5831b2c9608650a4c30e14123962124c239bc45888ed177a2f445c98bdb16f616243b782bf0db6206cb0156218dd21f94b05c71f0e42515482a55eb91062204327865528b251543fd871eab4f58641a98b5aab331ba43f2871f0e4251540f081df25453fc60ef8c9c9be351546d7d4af15861ef21fec1c51fe10e161c283fd182a2fc460e8bcf048e18945ff8daf277a1d84afc900b058a330c5dd4daf87fa2fc45e78247277a4f0c5ff8c15183a402c16282bf1776485c5d243fd848e33f41fe95df1b5e0ff49624daf9b5e091c66186d307fa37c29fbcaeb1711485e44992169be323acacc4dc5858a0d4c6f84dafa7860ff612383fd068e569c6e2837506ee33f474293f7178a2ec45fa8b9b16d203a41e38daea7ef3a14b0e95eb0da64fdc5cb960b16fd4fde45b900b8c0e402a6e2c24719fa0ff4ad38dc506e64fdc5e295eb97824e9c5c88b792bd62d7ab0fcc0d2c3b) (ReplayFast.packedGroup 6 0x1012642c27119095626ac4831aabab00dc01c8340aba71ba471a959f0ca5572644188a8ab7b37941d7548f8da61d84a4755a9982a126c21d52718a164f8c3294f17a4e23c5aacfc12f1fb13c5e37487ef0a0a3c5c9f194f6a4e31fbc938557b8dd2224c21082d706ea36748298d3d067a00dc75d954907be3f62a6fc2c9120d4dde16886f7048256649bb882b002604d41da957b23c939c609b88871ce2537c32a410b8b12042aaccc82d047e4ddaaa5cde503ca09b490354df8a0a4792642c80f2bea32129fdc6e905a2077cac153f180b6078464f534385a247948f3830b03c258548af4f178dd21fbc28294af29ee38d49f88f170caa04dca7c526f8fde49f2933c72512361c82931d1290489497e44982d70679020625f8080a49b1e2482c524babaa4b7a8c4c035006200cc8a4431b8636235289ad24b174940de2868b42a003224c16b922f0689367637a8d9c9f9f142caa5945e9a4314341208072863f0e1435286a30e620ddc3c488af2b321ae435b831f0566119c14f886e863f20fc21b831e86530e1435286a30e6227e434783291a423d6e9628c1c9a4327e4abf8c43082a0b1475488bd0b1234847e7860724dd348660a95f70da64962621d4a517750ca64fc83850d4a1a8c39883770652489460e8eef2ba61d6c6904329870a1a9435187310652310a398c377112627741679325067a1ae48c494da86530e1435189f906ee1a943988bf5262e1d841948eef856620b4931846925fe35a47664731870a27e445e868f0b120ffc3038a05141a138c68089af150a355477782c5082a27a447386d30dba1b7c3988825104e2d04582926d01da03ac61a4eef977649345d84c4386ee58e415994c31126277499286b908cd054e23988bd02a633ac5d2924b08e62e545cb8b9d070a1a3c80f8f5b1d0a537c5cf4153870a2e545cb8b9d164a2a94239868f0c4a2e6c6218ba1200223ac0a94c4397362e545cb8b9d19e249345d2447398862e442398bbc9a530d44687447388e64d0c65f4c43a4be310caa890371a521b6c9e187892b3244d46114d29a7861e2490b913507f5310e92f8c4317b223b460e934311e63062621d25f070a1a3c9338d29268619c48e18e7b27ca51ec6218eef2c8d310e33888d91fd631fc8e183850d4a224c1b98e8918853bbe2c48f1b11ce2a0cacf8f1b11ce2a1449c82c511e62ea2694d645117a34a493383850d1e4fec90b875b27a216c477753fb8b124fec5f08bbb058a27a44d38d5117194fee476924d17ad499e5e89255268650e292fcb93070a103445e8b970d1e497c9338671143e176c9fd88e7150a212c9c55267a4ce2e4a92fcb95173a2e6c92f8ba50ce223543e093fb248553764798ba0a7f749ec0d59000a0b31ba482c431f8f120ddc6708867110a1fe418f8806a3ff2da45d88e0b9c0238546e24de7858a578470043fbab522ffa123c2b30fca20b4434407f848e0b8c1fd807f178e1b4c36d8bc51792176c5e78f5b2529176e338963a80ff1a8c352868f0bb6382c03f8c1d078e4b149128bf717d21a3c1598b6b1bea2ecc1ba901f084e39ec931846680ff382c43d887305c61b4c36d8de723fe3f3c9fd8bff184657dc1ff84e3150a239ca3f807f19854fee1e388eb2c4e0ffc502831d27df2e248348b6e9f9f1b4c7e751ff85c647fc80f87892c4258fa8ffcc1517ea2da41e383ff140a0c748348b829f9f577c60a45db8bb619c446a91ff1f9e3064968c8f317b13f3e36d92d10da63f3a8ffd1ff035639ea968c7ed183e23cc5ed4fcf97ae23cc60845db8bb640da70dc8ed1839176e17186d30db64f0c2ed87892c42386a7adc7892c41386ea9b8c229a531b4c2edd41918290fee1fd8be917ee2f1c2c482bf117a24d451489990bb634a460e8ceb1ec233c46068c1723b23062694cbe917ee16245e388bd057e24d44cc83c716d641a45c245db85c62f6447988ed183230748ff948087f7091c35186a50d1e0fec5e08bbf1a52176c6758f6119b22f1469287c12485176e5df92a1274e2f0417193bd097a181c90182bb1d0a224c1ba8427067e03742ed876f16f134a65df84f70ce223541ff8a09147634a45e588191c3534a63e08bbf23fe1f9c5e28d25248532fe4798bca89ef2ef4239c8ed179d0fee12386a30d4a1a3c31282bf197e19c446a88d90f8209c41fd8ceb1ec233c47e78d1727ca58c428c8e651eb6537459c8afd17f62fd469495db17f2476424d923f1452446c23984bb19ee323447384f72b793d6e9f28be32c722fb45f395d917d61d74968860527f6393c4498375084e3d6a968c9dd175618044738b63150a0d34ae443fb8ce2235446c827105c63a5c1fd816125a2575c2c286cf0c0a591c45e93eeac8f2f4c4798bfaac87229c457889306f1575e5e8943991e62fb2968c67111aa1f0415f91ff0fce4f9496894dd17a62fd4aed840d09361d84a07c8e7281e2a12968cbd117ce46bc5be4cbf857e091c34782e32c86379c65f8bff0b1222f49684cbf85c61a3cb218de7057e22dc65f94dd2c4d49be2c48e1311d64e4265fc8b705c6590c6f382bf197e1d6c3c4926f29ba2fd2937c2e32bad32fe45b83c7057e0b8c93794dd16ca2fd480f9621175a576c20a8cbf1cd549be171926e9bcf2f8c5f888eb17da379c5f3901f0f125884a1c5643a4aa590cb22cbd311da2ffab21c5891eaa)))) (q (q (q (ReplayFast.packedGroup 6 0x11cc0a98377070a1a94351868f19d657c4b2994c3086e4f54b1385890c0e4e5221bc6e90afa10dc37f8291277611a40d18fd88dff1ba4231846103460a4c1468fd90f7115f637492ff07da14143f792a282a7054c5c8407180e21a8c352857d0dfe1ad4337867128b2458c157c2af2ac11bfe03886a30d4a15f462d84d30d1e189490e8f1722c63aa4621842327be57e4458957f0b1255ec8d58a051aee340418e8e5b21060af40618df5069a12344f482f507721bfc67c823f15ba3abc9038a149e2f15f490e80710d461a9462d868f1e2e45d49ef90bd200145d635286a30d1e4f1c0088013262e48948c29107003a4a3452750bd91d6467a78bc57d1e2e4b8c85e82d11e1a0ddc9ef81e1159e0c2c030916b82be11a285ec57d00e242f478b92e30dd21a943518883110a574ca4f94550c8e108c1da801304725a3285ec57d243a1ba403886a30d4a316c347919f217a190c286888d24260b7c8ba50bd9e2e4b8c37486a31a62574ca7b80d90c8a3f64793c1a302d5316e4ee842106ea1ae4233925f051e536a2bec57d0ce24f0a508c6e904723f643de457d80e21a3c508857d2ca6575ca3d8e7b2c8e181c2c4939324024b42510c87711722facb148b9e942356249e1457d8afa4f0a450c9991c45204e28891292d0115f692588d880e3189418d80710afa3aa49df95f91026195cacf48138c4a0c6c2be8ea92bf201c49cc968b1142220c449864f18865854b29881307b60ddcac648a18c4a0c6c2be8ea92bf201c49cc968b2ca61e2c6618ce11886204eabf85891cf64efc4098c0d173a0af4afe4813a8f64efcaff457d80e25a2c18d857d114219bc50888931025228644188810c9e192c0979455106e228490a4837ad121c7c29b80608afb01c4b45831b0afa19bc41b8421102628461bb95f1268520de2be94590ce619bc18d80712a8e3c9cada933d10274004a75916a9017559c5d6457dad16594c038831b18d615f421284210846202c2c391d32be645aa405cc6b2426192c8b9802c8afb31acb45965300e220dc18d93990afa202c909864b18b613b436886eb2306293c52b801d1442284440987c51cda42f43d1480b98d603fc75596530b0e222c8e9880b2c2a45ac1bb9306a2d74e6480094a5258a51ecb2992f727162d6c5cb8a3d097a45aa97bc2bd11d62feca768c1ea0032eec5d282bd2001474e2d4858725ee474c5278a5f14c2284451286db097a181c9594c5b98d6484c446864f0c96505410582d1026a04bc1d68c5b00c2555caf7917298b7017c29b8c5aa0034e6460e8c271846501c36d90008afb31ac16b8375267a15f492f8d3d0b5201cc0de937480e35a2c18d807129f2189475495f90cae19bca2c92e32b0a5524a3188870dee4d2aa31d4630f82567e47595faaa935164ac28eaf1e4e4d2aa7cc625063601c475495f92d1631ac17d802d05ba1bdcb3e8c432a92101c212842322c6142ca7c865119361f041cf88110aca1b2c22996152af60c2cabf80551736490c5ce554998d60bec01682410dee0b743128ea92bf255244ba87c1102257fc9624e6b857a39aaabdc8eb16dd01c6b4586e91e2e5a3c17d84a92b3e142c2c286cb0d8a01c40d188a12d120182038d68f2b3e142c78b957b00e2161c445949f080e10942119317230a489481289c7220d567e17d8c6b0dd253e4acf8650ad1f3c5c374867328b23f6411c946328da19049f5568b86364f0aadac1e12a7551d6a2c92faa69700b437a850d05f619bc2588aef15ba56d4269500197fe2fc42c487672c05202e3289129076e515411d81b70026475c27e880a8afb16a4268888b18d64004097864926965a2ca3a857d00c212a411a81dd075e09c48eb568ba36e52ea9a5c5a927c65a2a800c88b18d644a41db94fd047603f4800533da4260b5ca3986eb26964cf2b46c7af18b55a2e01b94ba80e30bec63586e9270a193c97d921300920eb43f88070ad131c8c137871eabf3307460a87612bf23072b11cbff2c463072b43d037026a551c75a8072a06f01e403d9036ad0b07841875625826a54043278c4928aa221cb125683826a01e416b842d20020edc89495470762516497e8fcb00e634840de8c49163e5a0602e8404863719c46e3831b243a0fac96f853d18fe1b2ca8081a4acff07447d446f995ce223437c930cacfb1e2c6614b07ac724a848c29025220e4894a838f5c886f10dc583567b80ba016c4075679abb22fa2b3bc2df026e0044059964dac9a55cab3acac9161a2d24627567395822c145a08c4eace300ec01b8602960f20f45838460acdf0d3431e48d391a64872b2fcc1d182a1b4cb2f4f2185a217b409795729ce3168c168888d209600ec09b8e710d5a3c8400880b3060655ca909c6ed242555ceab983b4acdb14ecb35c87110ce0a4c15b56698ede39b2b33c31b238e19f46ab566590fa0f3aad4d5a917e1598e3e48b9eacc303e47ee565f8ec232aa825c2dd2095597660a8c230ec232ac001c003120559262d185f90bfa2404b24565b97ae2ec46a88b82a14b0c8c81590a4acb325a40eb565797a2370c5ca565599820c646a55653a4c230643bf8b84a46f195491b864ea2fb45f430155e7abce2e826e1c3491b8559465d88bb50f862edab27c03d0186468ab26c16501b5592e0fa8d48ac93444c32a563f84da07a2b1dc5a30bf2240432555df84e2) (ReplayFast.packedGroup 6 0x55bc22c80512a1622a237cc7892c4220fc2c086a30ad616cc4aa8eff25c63b1c40345b3856a5164365864b08ba57222d8c0712396104c21b85b10eb6193437c939908fe551c07f8eab200213443e0886122963b7c2d992e3075e118415d82dd068e01dc8b9953109661bfc54dcbe317d252445f346ff9cf61bfc5fa8c0d25c245d237fd61d27da206c91f45b380be19bc2d944d18b02438c48d945925fa1b2c26881a32ada018237ccd69293e2224445847f1f9e5a1c800464d91260b5c1ba8d3d067a46dc91745b1886e472c661847f2a8e16c407f8eab200216044378867056a516440685b3a5fa13f48e945b188fe5a1c80085812306219a23fc6a30d4a400221bd01f0f12588421b858325c616c4434847f056a2a4c0f182dd075d16c62c192e30ff6201c4319459034604bc565816a88ff1e24743847f0e4110de4378867056a1fe4403945925c6068c097816b0d96312406c8eeb219a1a8cb3b441380e2472c37f8c8900f2458c1688413105a0a6414f82931cf60ebc8f285830cde2a6c34784370eb616ca21bc8710f82492c690441380e21bfc8b186f91912472c2098291052e10dc3ad864d1b32160c42f91e524fa51ac0e28f191cf650649278cab145232bc2d888ed11be2f641778bd29e3339ec5f88c1d17762e340fa965c9b3301c48e58c8922c61bfc2098297052210dc326875b27921f048a58d211b321a3c2d84d99852e0b446cc92072ae617b41379459259e1b2a6ccd1e5073e014429b86509a43501c85e464dab324ddc6b486f523ca481c03a44379d9a21a48f2927d240e016c78c441380fa134c21b91e50b06366434784130eb62b743264413886e47942c18412886f0b4471983af025e04dc6f285ec882701f426980791082348443788670d1e0a3415884132296516488f8605249610da932d6071819492e47685b117b2459e3b78b7a9e432214440823f12e92b7611f8d690826549cac7813715b9104e3f48e95096204bc2098adc9d1328b4425918b273d366603c8a9b28b208c4158886d0542014475d83af05ae082a56ecf2915ba01d2690c07910de0a4415894591535322637f80712396459c6cc916305a21be464488591a4210d4aa38a9b0cde19cc8f295bd2a753486429891b10b201ec78b84d3107e061c9bb8d6915ba1b2c8f280732b0a5162644c0710dfe458c37c91cb22ce366464485830b02217ca1b91e505a204d469083b50ce651646f282391b4617b2644c2d11d12322421a95471e422a6c436866f0ce6516478cc26f2a753226168807b1912061c36586cd0cde19cca2c88a51b4654ec0ed8f18991304d41688f211c6644a41db886d07ca516464495009d134ddc6b4918323ca5514436954d086a0adcac280728df30b4444993d106e63a2477d947303761be2690c13518d65404624864f1a42221c3dc5215a8321f24a9b4edf9dbe322400d801323a71344a985183aa3a3a528bac5892c05459e35186a5286d366637f80712396458c90b8d99086a01ec09a9167107e40dc9bb84ad20ea01cca30945923ca56128b3c2d1263a160c8f283b524ca0994a2c9533101936660389163242e0b4437f91cb2a8e3c848b38f171b32160477f882b1536452ca2c80d72a5d459e1688ecd10d24794aa2880d229609bc2f6516380e2472c37f94bd22af2ffc5f88c15174a2e34b0d8b72a2572f445ec8bd324862f5a85ecbff17e230749218c14a003441c8128f5d262e58e4b0d90289e430adc12f8269075d3c5e03d9687107d3b46a2c92fc99f3160c35e8c48952323b45b0473193f22eea37fc0710f121bfc39886a30d4a366467c8a91202a0a4414b895510d21fec93e4a919da204bcb0a88072a5e01842c18a9112a93b461688e33076e4794146895499f31a943c483792c8622a435b8cf9202a396e148886e9beb006c7c14cf9910a22048e58cf9025e327c8b3911699f32214441888122560edc339823b0ca651547c149f991da2ea2398c6ff00e21e2439889f900fa160421a9547153619bc3399459100e56d477f837904be09a4a8c88a895371b2c96781a50c9e058476849f980e21cc44fc86ff19f2366454d866f0ce651646d195b4953731ac54d8f2103be07846fa4e5598d608ec1188df5a5fa01d254dd1e507ca160c54d4d99a4464c5cb1c9225230a441ca94902499f31e248e5837919f2590c454888111062214af5812f100e327c38f9167152651541d7864b0d7a4f2267cd223245a4c5cb1c9185220e366481449f9a49a1f94a2a954d1abe12a42c192c08e631e2403d8079026a57ac45387312c4a20fc33986bd100e219a398d24d206e5a1ca2a8d5f276d1bfe03887892396224c90b88a72c42181437f868f0d461a94358854d0856204c99e87311caa59da409c0ad29291cc616b889328e64cf43758137102634c22a6c54d2c711bfe038878923965a0c37f807d0b024c742b592c10cde19cca2c880710e2099c7438c9f08ff11fc25446ff80e2472cb4187891126229c30292172c42210437f842b286a10da37fc8932a8e4cf407e94948a9b00540088013262e48948128a4f0b1212f43b79156886f2ffc5f88c1d16aa2c646119407245a2e345b98589097a1b6c13a876f007a241418b8e51147a153434e838d093d01c644e807100fe0e1423986a30d4a054c3988437065227e45e5857d91d62f3a21bc89d00fe)) (q (ReplayFast.packedGroup 6 0x366478681b703b649f26ccd15711d6353a6b4cb9b17ea2ec45a38b689a9f33e45d0463f85ba19bca2c863f25c645ca256c2dd00360e144478add115206d40de9635095a20146a7844b08a209cc1da9459025e01140304d4f95ba06d457f91dd28b23b7a022c4fd0089217e42f807e99f32fb49d68c3798222dbc1e78b88968735a45f644b1899654fa03fc38500e22bbc03e831b111e4f8cb45807f0f0a201448d8c37138604dcaa38655084215ac8b1407fa7c601f41c2888f15ba2bfc32586550cde04dc9718077098e122c258807f28e647ea577d18b0a1620ccad793e328b2192a038c385111e01c43c38aef1686006c16e8d7d002604d491b85a31152229c67c84cd0eaa373c0de83b5076e112c0c383790d9619bc8f24b43870a223c038878715de43346d180391da23c5c6cc8b430902353a6ccc787111e0ac45798d389a9f0e1444780710f0e43343a787551062223416b8e1695e71af44534aef8f0e223c4148fad0e8a51d476885a309991d1611c87eb0f7101c61c280710e8a006c57785a32d16353c3c284cd1b32004ca0b93df2c7e2bca6ccc2dd0036005c03c8425107634926a7c88f099a3a1a579c2dd036a06dc80290bd075d2bbe3a2885f85ba4e5c1c2474580e20e144479143063601c41c287450f0a20144478eef1b46079c4e1968b1da2017c6a783dd27e604d4a9a888f1b46270c3c28eef03ce0c6c40286550c9e1204a2c8d99046251ac1d9474580e20c6c1c2888f219a3a1c7778da300763c5c23c848128b22d0cb4488052d16079c6a74071870a223c038801700363c642d184cd0e8a004c41a92208e8b0e14038831b0e8a5a1c72d4745884a4f0a038c31b00e216a49fe4071870a01c43c2831b111e217ca3a8eef1d122bcc57788350e8a54fc8004af398d65614008805123792bbe579850d15dd3a26a3a805b070a3bbc03c903700e6036c908407186360e1444790cd10be51d47448071084a5a2a744cc8b2a8e3a2401c87f10a1a005441a8aee9b4704dc6d18c6a9e130174784518b8a1620cc64d51838ad6159c6e8517585ba19ec62b92df22e708d41da51638ace463a6d1d5a31b45450e2d485ab138543362d485ab0071322e690831919161d4285ec29f10753f3e2d4958913853d362d582df11193c6616e9396807300e401d87549e2f192c32781351a42120401d4c37898e30da777c2d119213b7e56e8ebb25c615142b285610e9d3b3e00a80132ce13aae5cd82bd176128864398a209d13551cb4391bd002a004c01d8e549d0f1d543a7829d1075396e79488350025395699a92209b3320ec8c74d69902a2faa692c88f200a48840de94789a431d54914874e95371b9c2668a9b19392bfe2b585670e9d2b763a8856f0ea92a6e9dc875480ff195409b83a900fe22324c0c8ed282654da42fc05f0cde4bea1c2c00311221a8430f838513ba59221c2c0030d420e1418d93c311221a8430f96490d42168ca9f89010caa187c57f8485259e160436646ffaaf62dca37cd0151cb610d2268c6db0f4911ceab9920705ba01d2209c2bd1e990ca65d488f3176d0c7e5e98ba916c2054e2c491aa80ff1bac376807680e31a94b43405585be2602001c89d00e2000c03f838508e6054c34786a30d4a0ddc18f832917822f1c5df92a1178a181c3b086d31dde3494900400380e2104c00182d11e1a0f6c1bb830b00aa10deb0a83a59bca0ed202ac3db1e1a3a940ef81e111065854a2c915f0ca651549264003882601c48e583810006101c2128421084610dcad4900108fe2a6c2c080551056460c26885b080ab19349cc83a524f636645fc8bb500aa2db221bc789086e160435185b10ad616cc77f87fb100e51640d191b4886f10dcb1c45b18b021a8c43782b508aa51643654437a20e4c5c9129029230a4094074860b01860d3401e82bd03ea468a001c0712396104c2d8807d00f210dc8ab86f91536000c408882d27320e94326ccb924c90e9673d8d692c3a462c5148caf05de450a001c071082616c421b807d00f2472c37c8a9b22ae134c159864d0eb62b749cc86ff0f82217c1d28461068e31246cc80031a4207ac11082a09b334b8440d961c874b1f041dc92e307ba014429b83a5054207ac72a868f00064b84743927a800739ec6cc8d692c3a000c8c54d6997ea16246b44e558d8a192c30285871caa4b8493d88df1d0f587440d950c9cab39ec6cc8d692c3a126c9228a37120535a65fa8c0d173635a45d84d99982e2fe49218c0e874b08ec1d294fd0ca51bfe159886d0b064b8cab081a30d761b040308e551d0d1be6449837518b634f4aa380fc8c9b0acc766886f25c6558436186bb0d82229c72a9518886f0acc3c4843712aa0a649719561075e068c44288071d9e229a2d8c0712396104c1c085b110221be432695a908fe3c5c80085810ad620ac9cc86ff0eb6214c42d891b28ae4b8c232846103460d1c0308c491d0e08846908a9b97562e5415e8a9a9a4339ec6908a451b321e92743d25127c1366673d8f370f922fd46068b9b0b1235a615e96028dff01c48e585b108261be4326847f1e2e400441593991cf615ac2c083812b5220442d98eff0f821bfc2308347189235a452287a504420ebc44588850c964e244534d699cf6212c6448cb92b2a348673d884b191232e47444c8997ea30345d894c1170531269f68c0e8dff) (ReplayFast.packedGroup 6 0x16245f9546b86ce0b0c05b82f4a8c707146d786d10e0d516e2b285710d9945368a68d7b28b5025e04b8151188d51861f888d6a8af235c46a94378d0a3faa822c26f00c13cc644786e70f0a2b7479841bf837e2214445888915ba1d4441a87a9208a004aa18c6e91fb21c940f081df2546504e29a8060a7fb059468e53ed8dce3bd29efc17302e20c8a79fc6711e7d4f665e9860917a14b069608beea7ab2ea45bd8b6106ae4f465d48bd716c20b149a553b98daa3c1a581c7eb160621a29cfc26b04e211924f0c01513c1293e00a80110026293a9cac79b07254d163739344a7271b545eb53778eb61d4a9bad4430bd94dbe24084cca6972f4c5ed8c670daa44f2426cbe3177e2eac75b884d2c654d0e4b385e2a67f1fec435533d8dce1e0c3a75335acae2eaa767c0111d9d4c360de8206a60f07d410e52f7924a36dc48392f701d60a12091cc4b120e36dc4ac82250786048c1cc52fd8de62b9a97dc1df2199098613082449c9300d40188e4915f94bde4968c4b01d60f32950d3170022005400992a11eba40a42c49207149d4b469468bc8a583126c609527f8dce49fa95ed1d917ad4a368ec8bc4a4fb31c462643bd877a248a932c8c10daa384a798c6e71e61498e3c286e71a414946230846725c64bfc13881610805492e5de9571172548beaf18b96a4232d647058b76a40f1b54ab850bd91b242f446a4c7d97c62fb463e8be8a403269c6b551fd964a42a459051d7acb62f128e9c051257946ae60a8d831839468605282fea31f077c8eb518b984e2e841e38bcaa19343245e3517d98461b5460a51758de21bcc03a5173978a4f4c5e04fbf83c23efa8b1c6dd2341136e25984db22f9077637681dd0e41450e68e806111b609b43905111982e2fe4a608b86a1932e741e38c1ca17b3a7c8644ff99ff2236284cd1130c0540de37886f300e51c5e38b891aa00f0b7417f4fcf9842304c3e48c289e9b246c84c88049e5b0b449b983e304c20ed278bc4811cbd3bbe266874e9dbf1bc44464e8985b24e5a72dc741068138be1ae8b5898f70b6463d45dd94f6349c27185dd1e75385e83b87bb20ee38bc3df4dcb990a21f421f4da597b22d845e98b7b190a2ea21fdc3fb1839368ea408bc69b334264a6a4d318b3a19dcac588d9213242dc2e94d25990a12f443c8e9c990b12f40fa835701d237e49474c5b85aa3242530c4cd1a41297664e8f8303c6017c2544a259b8a2dca47ccbbd179623e45e746f995fe12046904645a61a2b9a239cbbf274e2f145e4849b26dd0c7e18f8bd080ab20d43df4045870a00b402286f10de61bbc02a8135032a0c6a02ac055070a19143c380450dce1bc401686a10d46485c23f84cd106208143a94055870a19143c380450dce00b444786a100aa3384239847e80ab0e14447802d0c8a1e1c03f86a30df228940088055051a34e2512c645070a0114b3386f30de2401c52e46458c8a0e1402286e70de62224443802d0d1e1a843518c5b0202289409b954b002202cc786964c944b1b9c37986f122224cfc00e8a6114be28545128589235647f48ec4aaf886a16ca322c02d0d460e1402288890c8a04dc0089573278619c496f864798fe34c2322c6f30de22aba022c0450d4a00b218dc07900e60b7c2d94045870a223c01680450f0e0c6c01c44ad9afa004a18dc85f08e6004c18d447390620acc69c8ecd0d76558212fc25f0489011601686a5007200b402284730c8a168c2d4888b070a223c35184ad0c8e1e149ec90011e1a0f6c1d24473805a00e402283851dde3d8444786a10d4612b43c28473200112b63518c8b1a42396c35184ad0635011601c802d070a223c02288d3243a1084211863b27e654948ba856d231d01160168385111e011444585a90b56168c32289c30d46191a022c385005a1a8477780450f0a3662022c02d070a223c42f93f3191601c4022888b2a0501161c28f19070a223c016885f19164fcc03880550526348401c803b0902011423286b9114d01161c2888f00724b8c33786530746223201cc02d070a223c022878710be00e46be86a500252bbe3e08fba90df2f842078bba80730e1401680450d4a223c3c3885f191621bc01c801100e20152437c88f0f0e217c00a8831052601fc437485f8ada15c43a74045805a0e1444780451e9a217c00d82dd272e3ab4322864700f2065475a883b099a349242fc385111e4f0c7a68fcf278600b43529589070a223c7a6888d138619c46e392df299e14043294647911e004c11d83b7053e18fe2668f2c88e746f441a823f0f7e191c2868c8508e516ce93183b6895b20d411f87bf00aa143401d431b8d4a4f1c008803885270a4c147875080ff1adc4534071852a0a643a84045805a0e14447807d2862011444694731c2d011603e807b11164f8c32282031b4900b61c2888f008a221c37886f30dde1b9c0168787114e187c0388ce100fe368c03a8073200101fe03b882f0b62551a038c31b0dde1bcc378888700e2368c03a8073286a295a038c78700fa20bc2c0931c805b0c6c1c280450dde1b9c37986f11112221cb4580711b4600b2038c38500f612c403b81372a8e31acaa584210ce63c3406d95ec808b0e144478071008a1e1c417858115fe21bc433826b28b21b2c32885b3259d01161c2807115de0c6c03f801b10be168cb4584ad0f0a372c402863f008a))) (q (q (ReplayFast.packedGroup 6 0x4abe16782d31b124cdca8c520b911e1b9c7b5913fa55e1d52748ca3b1d2140de43e836705e53c1e36286cd1ddf058c0d24d7fa5ae173a679c681213a42dc46e4aaf80a205a437a87250a7e11eca8f8060800f22d4003809523e6439c2a984f8944b173446a88d90a82345a38bc71727fd213631090c28bdb089c1c943bd877e0ef22d6cf1708022bfc77744018de640dc8ba807725950f0657380a10c890e9616891c707ce235c6ab944302ba0e92016cd7b00590db65fa8b7f175a3f443bd8f0680731a4c82f402d911e1e1c90b802d00361bc47fd8481007220a43a8820700e21efa01ccfa50f0e223c453862111520d1c90b8cdd19c24e6420080450e6200e4a29924f274e52741e040398f0e223c453862119c2485c016801b0de23fec2598401008a181466e884d1f4a418ca4e8343273235fc2638481003203fc4548347155e20c451280152b6a045c09485ad077200e42f68bc516be2f04a1f8bbd16f20aec1b6849b0ef644fa557d49d1ff612cc3a881eb0782552a200c88f0f0e337490b93991f4a229c310802d00361bc47fd84b311520d1c3028ce11d4e418c2008fa50f0e223c66e9217114e1884016801b0de23fec2598ea7273235fc235801911520d1c6708731155e20443a881eb040e0a4c7668869101a452c138953b0bda527415d913d2b512abe3028ea720c64e64557920b1ab22f5c600934b081e33ca905d39924162814b22934b9d3a417c3498b66a417126c6bb8d0108e201bc9a786650cb62c0459e8b812b3e00ac384506396e62e345dd8bf117fe3054ac7803d1d3a1dec83184e69aff00b44478787242e006c3788ffb090655b44544aaf97a2103c9c14a25a2fa10062008bb10daa2ed2200c87b144a23b42004a25aa2a103c9c9440196c24d2c5eb43c191da35fa01cc3c11afd00b63c3888f19ba3384200802d00721bcc9054039911e1e1c7d2921719c233744538401005a2abc40888a9060a0bf41808de5038a3eb41a386210c0a07947fd805f284609bc36888872b8221c46bd807f0d7a4e643258ea7246e4954512938300722f145bc8bcf0ef6126c622865b178549561da83af031a405291bc407075e5272557c74f0ea61bcc1038adb051e09bc4344401899a4c2403e9548805b1e1c44788a70c42181490b8cdd1f4a33847d6802d1ff6221c4448d7b080201147539399246e2044417883124aa16cc5578407032201cc05980b527064e34acc89f727a333dcac4538dab3e562a9c1cbab17c63adc5f2915b19e733ccac45255ac2a4b3c187956f00a246d40c786aea46f1d4c103828f05360a54766938c880335ec4478787242e00b47fd88890da23eb44548347114e18843028cdd1f4a338451283b9061e02d4200941b007352749f28d7f07822eec5ff8589007135fe5e9858927a110065e28bbf16f22f3c5e493a70f921002512c787111e338427b8fa5111e1e1c66e88a70c423eb490b8ce10e6222a41a38a25022e3fec44386d1007235fc3a9820700fa0a3c69c807f246e3a9e753947517c535fe417883124aa1624a3a93170d4a48da01cd49d27ca4f54162887f135e00e4b224a258e625274ac981eb0eaa1b442d6d3e52b7a269cb2284f72c663a8c162858927b900e64768a24805b1e1c4478fad11520d1c4538621242e3374670801705a61bcc07f874f0eaa20bc91481eb007235fc2d686a5005a0d0cad1830f07724e0ca3c95b5022e5724a4ecf1b293957263989593a73256a44d389b32b2613daadec9b31d4613daadac6a50ca21afc0cb4f379e6e2eeaad4cf45287e0c9aad1d61501ae057c0cb45ad8f0e223c4538621002e0b4c66e85ad272d5626ac488e6ab3f300460587c918092c4e5898bf2ab33469c2de958f89363052ac5cbf31d4e1772ac4c6932c8917766008be5170217746025585893636a2ab7c30f26e60f8cab74d7f9afe0c3c1fb8feb2adf160cb354d7f8606035c0b388dc80731e1c44788a9068e229c3108605242e33747d28ce11af600e22eec6d50803126c3bd8da880731f0437982d3002e4e648a585ed077209c420080392c8a17745b98b8d17762fc46bf956e8bbb23b45b08ba917aa2f4432d86930bba2342ab7cc150ef603a424d913f064d3e963c3888f0dce3e9400d81df114e188464e5549905e4c72753d4751d4d3e963739549111e1e1c90b8fa5090622a423c8d152adb0bf464855679816555e4768bd4aa9b2f8432d8bd0aa972d7c5e08b79274e55aaaa4c6e70f0e223ca9992171f4a4c242669547040e2b72aa3c2931a713e963738fa5267954de447933d105e498aa99c7872a63223c66e55298d52187c2fe5527a34e549690f8114aa3b43fc6b1807b1dd548c68949231076154660c985f8aa17542c77554b58c3a4ceca5a90feaa1b22e445d8c04a1ff18742cd889121fe3582a5ac61d0b3652d4a85c07b0326358c97a54b59dd603ec2e780190d1212aa99dc59b1122174499d80a1003225466b094b50bfd1f563ea89508feb23643fa8e98aa07030c30a85bcaa0307d46b554fd83c20182a7cc1b51ed9401e16f9006a9db071417c54eb896e12ec61a4103857a28a45198c411086268c6b5821b02060bd2a6dc34f057a53563bb91c4a99f235c46a83e91d31530637189e8a97b3e5449854a5816a2b9a386c70d0b79525625484cd0b92426aa48c48128f32bfc28854758b16) (ReplayFast.packedGroup 6 0x3fec52786db120a3d542ec8407260623bc1a289e105fe33c452f858b167d17662c3881b003a408c47385d90d1e4c5c9818ece9ff735bc8458a5f142a1b4cb3f4fdb86b207d490c4f5d8842477c1a24a59917e296279fc7ed0dd2415a035ca65188207d41ac8a6b14761db439b887b064204240354a0b9a023f6c4f447f58fea533a4e2d3650186271241cce072b89153600e88e920450076a8a8015002600442a6801d10724c5c78e922511e623ac40c922314ae2a7c52786db0ece0bbc51e8967011a282c79f83848feb31543fa4f4d92ce178278ec013002a004401d888f24c6153400e88f311d6488c52b8a9f27e6221c4448f1d14b60dd4aea4f1da04a00540098011142a2aec814854d003a2a7c52790c11466268c0e88839057a0d2c17a9001016a1884a8c409f857e164408f80e3016e442c04f89a09b970afc9754a7794ee1cea583cae31e9920e630f8015112200440098f1d0b462cfc2c3854d003a22ec41c922322a627748149185057a40944758a571aea2a7c50a8e03149d20e600a8011002645a42a6d107002600540088b071072153498b443f9b9621e421f4839912255222a6cb070a9a488c9ea91852a2a005400980111072295cab48b3f0b221a4c7059422960f004c00a801114be2c1c3c38385167e162c7ae8a15244a1b4c9ea9185204a153491188bb286a295c7fd8657238e585c5074ffb9176162ca8a801500260044b0782c528452c1e00a801300223d7450a8a5f0a9a488c9ea9185007640941a88b0714160e14022802d111e3fec50790291d0a1b449d04b07802600540088a5f0b163d7450a90250ef64f54a8a91bf14ae472c8e79029005a2c1a8e7c015002600447ae8a152ade297a8dfc013002a004452f858b1eba2854812877b0a9a488c9ea918506a2126ca8a865b0b7227f45008c691346473c81481d107a246fa8e7c9fd144627dc6578015002600447ae8a15204a1dec52f849b0a9a4f548c29515005a489488381f516463ef4408857526393d7600980150022153491193d5230a00eca9b8789244a40947ae924d149e1b6c8838dcb19fa4c5a7aec0150a9a1e2425485390a82017cb354839a86a153600a8013002240949ea91852a2a1534814837726b620e43ad8789142a3d7498b88912a922c1c8e786449ebb4894369875b03ea12f46a98a3d12ce441c642887d1d3920e62a6902906ee4d6c912902519c222bc4408891262e20e4540c621070920e625e876f27aa46140fa9515167e02345048a3b1aa639b439d8f5d149e20443f2924d0f6e2a04a2a454d85c654540098015002200ec41c922d008a2cfcaa593170d26562c7ae95370f1215343748a5cab170b8c37d9000aa97004c00a8011245a297c41c8045167e162c812954b142a55be1e79106aa971e2467e522da04a48b44478891244a4c5c9ea9185220e4a860fa834b057a03a46928e151ad548b681293d5230a0af400a80130022552498b91070c42229c65e8789244a28543698c8490734f548c2902506960af41719515002600540088a0f082a20e49509549262e441c5a380e9134e26b418e896722b6282c678922d2b420bcc05a884ca5434f548c280150022004c507841506960af4440888f1b1e489491681f50642269c4d5831d147632d457581c51eba1e24390876f0fca39b45274839802a00440098a0f27aa461420a902506960af4a8a8839111e22449128385262e07d459f8321135a259c0464839802600540088a5f141e4f548c2902506960af4171803b2a9654dc3c38fad142a074488388390c7a4a844cc554b802600540088a5f27aa461420a902506960af41719225070a07d459f83210b16269c7aa86d10da63d743c48a5ca7ab3f7400a80131e820044660889320524f541ba901f1a7a575450a8a0f0576330c3ad8787204a22f491281d10da643e452f8cab070a28a459f858b12694f5644992232a9655bc8e593d4aadf488c00a801300223f747a08433068a0bfc9ea55498c3a5522aa5c013002a004452f8fdd1e82330481491070186488c1af954b262e20e41c28013002a004452f8b3f0b1640947ee8f41198240a4449951508163d74ab6c78919b920e60098015002200ec7ee8f410f0e187c41c554b8026005400891071fba3d0466090290076175caa595372001552e2eb8013002a004452f9225070a2cfc349954b0186545425e810aaa970e1459f8013002a004452f95150cae196c52b81ab0a995456a8a9106aa771a040d555158022004c00a86052a2a54ecaa5860f262d552e44895498b363c72a9dc013002a004452f8615220d547e1dd9008aa331a042e75515a04618648834839907222543aa548ba07a506e1bb88aea607004400a801300763d0447788f111d227849118a572836472c6bd8a9f19e235d452f8a0f1e8e40a45278b3f142a162c15f86d513d2299ca4588111036489444a88970ea64c5c8c2875b0c124c0aa45c8ef13c2004c00a801111d2295c6bd88f12446506c6788b3f14be162c81491cb141e0afc7a38a9f149e35d450a86d513d2299c49c8a8529b6296c44c8897262e489430486932b8a239c203948aa847472c507541b802a004c00888ef11d227846c78a56a7bb164c37089e8a7ab23b491653938ada59229c6c1690d194e0e29c853f0d954d2e6ab80d3213917de44a85f703263482965c0c10b75)) (q (ReplayFast.packedGroup 6 0x5854889813b0b3618742ff9025272552262d385a500e534161e88d04a8bf221c8f283030b9e14fc2e851a588564692a25d2df0d12471a219c07b00fa10caa1bd1c3286e121aa1ac3b5075e063421a54239c864e5a9f9c67907094f561d894a102ba01829d0c621259e173c8089375819e01ca9a8c3e1075d4cd615e966e98d70bec63580729f93182c86c8fc8a63b224c16783731f4201e40c88209163d0aae2c58615234e16e403780c101720aaa68fc5a91a3d4c5e12095789f131b747c4530f889e4c62981d35118514c065b7861117f54bae0088201047a20d415045f78de21324a3886a726f617dca38529ba91253828dfd08125362dc48df859b21f546fe94d8b71210218148df90faa59f4ab4987529ba102181494d91bf29114afe390871f03c2129c03052af81a64a7634185cea37f225437393ed161646fa94dc59b291149d640a8b6ca4c72dbc30b8beca45f09bc0f251bfa55e46fa833c88b20cd42068408b710c2a2fba916d337099600441ed8425026238ca8b7c6ef0a6e4a2c8b75225984e301c5f6929b122f469c32d8916a44710941d751ff906620d400851dfa53a0a5c8ebc4250021473e4778c10a37f225444582d3266e17fa8d6c5ab0b5201ca73fc1951cfd270e44482d305aa270a8c2c8ef17f545ce4778c0680eb2054612407380e601d24afc88f19c101de4af819e80eb01dc03a8010a2df1ea43a751698a82174a883c7e90b06219a881d2e3084a119287bc3f1090d4296061861503a20d2c15e863d19fe39d2418c831105e004282bc6230d913f8e7f18602a08f1a4c60549cfa05e273c61950298c3617e2812cd430a161aac2d1864b02ba20cc3778efd15ae517c61d95f490e71bbc881414990e614a41ca8393029206c400489071b4e249411286e488eb22d44da8a1314f60e541c9862f11a206c423a852104a23d62811c8f316dd40065b28b7f17c60f3c5fa45dfab4a177a7fdc6ef1e4538963088e249fe72f041628bac9fbb03a46338f419c2a456a777ceef0d893be60da82069d9f0c1c46e4ebd92ce456a72ace6d18e23f6a236cdc91fe611b42de4e53806200cc6b58aec9c9b074434095190b9a02d424690f69ab7162c3498e5287d7533c68e868707d6236264bc69328952cfe3498e1295e71dfc6a38a231c1a3be42734abf8dd21fb4527c8d50e3e228e29f89c08ebb2edc5d8875d1765121e46c86871cf10e1e17183bb05e22cfcb159466827f53745c940db8fea06ac6bd87e70d0a1a1c74c867111ae09b4134826309122044414882d105600441c3813f173a2e4445e80db10b22afca42889311222e6c3b08e852c062e5a06dcd7b0fea2e4454f8b93035619c45cc8681172a1f9c342868711ae3a641348263091220a45ce882b105a195caee88a50f122e6c06d916f245d036e0088a9f24ea1b34967818501b64c045278d5a870f19c434085871d4e224430f86a92a522afc0c286cc827f1f9c0d586850d0e19c446b8e9904d2098c244882b105a20a43408d7b0fea04fc74282bf11262efc5af8b79157e57743c4832d879e2f1209fc7e703561a14343867111ae3a641348263091220ac4168011105209b43408d7b068e1fd454f832d1102224c44888a30f7a52741a18871290a3d1c28786b30d8227a400c89a7027e065c06e90a5266a2ec45d9900b17590cb63f381ab0d0a1a1c33888d71d3209a41318489105620b4008882910220ee434086571af61fd454f8abf2bba1d6c45283870f121ef428780190036121c726888d065a54a47a389e910fe24d451b89a313ee368c8b98af3167f59045f34af3ab2a58acb0843878fce06ac34286870ce2235c74c826904c61224415882d157e00443408d7b01b61bd437b8387153e411c36692cf030a4c0255fc85915e512263dd8c5310da12242c0850e9577245449c86d323ad297e5fa8bd723fe2f1252dc5410b99295e03e8434886f10dc1854a4f912216942fe4a158b9a173c2a08756941f0f9c46c8a15141e19de33b8044942b0f9c46b88d90a860c7c1688017142a39e4030912701464afa50ac05b02ce2aca507c3e711ae23642a1831f05a22afc1328e9b00c24dd40b381b715650e96168813b2ae610d4719438780ee01d4039801c863f0b441f388d711b20e2468e880302ba510c0ef915e85ff0ddc5b08bd10c2a2dec01e837317520d1c18f8bd3140a282450680e91aee351c5118953022202d417f83e705a246b40e2838717ba325c1d243878efe087c10d81eb03ea2f645078bd709360e1c7eb4a0f911e1e14373888d13c33db4241875485ff0c7c50689af16c22ea45e980e920562ef201dcebd17cd0046812801d20465454009801500224c0c47788e911e2278452b9223157640a41b2803b149e283c50a877903a21b5444f8a671aee32ac6c78a5e8077007481188ef13c24c0c17f922500260054008803b0dde20a49104a0f85fe48943738013002a004401d8e550f064fca4dfc7792521176617a82f102a209744df42ff803a408c17f88f12445153601e849e85ff0bfc00980150022153454f8a5685ff0054008801305fe283c00e9023204a1db4a8a854d14ae2aec8148365113e29ac51d8fdd1e82293c7368a5b26063d7217fc01d204640943b6951500220054009854d14ae2aec8148365113e29946208cf714d628ec5338fdd1e8222f47ed82bf14b6) (q (ReplayFast.packedGroup 6 0x266c6ca8bbea8fb2e646528b94a8671b54aad95a30ef6562c5928ae9154a2e545c88b5b298e126c16582cd0e0628a467b810911ce33246ea9071104630d207ad575201622a41a388a71576355c6b288d907ea0ee497791c70fce55e4203949d286651f436a861f10263a9cad095a32b2a103407a8b90ab472de415f8b74ab4356848cccb5916fa2dfc8cc8b74ab4356542068b9113362efaacacb6117260f3c5e84813a016229c30f95751576355c6b288d902b64bbc8e387fd0fce55e4ad686a5070a11fc03f86a31026551c32986f10a2155d68058cd2a78b2e1c9ce8b7ea0172aec6ab8d6511b2392c1fa92ef238e1f9c3e0957911064f144498e85111e39ec9f28891000655d4753887f13d224cc4d18a3718d2368c3268c890e0a402ca3340b3816601ca6b2d57915761f9c3ff8d64aaeb2e5c5f18b7f17ea2fdc5d6957517f1400e8018b9aab170afc07acbbf079e2d7a01bc0f5006d4bce9798bc911863012988d311180552fe4478b9d057a4182a1dc41528752aee46a86852b162244449888f11aa235c0b4957900c23fac68b92df04d25274742887110d2204434086710d7a3a9c45783471e8e2aec54288e721de564c369887f13d226bc51b93d3297d564e5fb8693180543be8778c0095773a144ce8abb1b45562e46a88d702d2229cac5806104d21af4438558b9152017cb06853b08ae59aaabcc7890fee55e4ac588811152235446b816904d2115cb368060ab171fdc3c48a4e9147228c46a55798fee1e2443895790fee1e244388881114e1af446a55799b0e2702147c29d051e21a2a90d1d91729428e8518a52a5634d7c862526ba56e01740b1926a932b2e244ca8d7191d62e324cacb890c3e265403d84cb0d4e12c42fd85a7165e23cc5bd49959712187c44a88ab0e5a32ec5c188f316f6454c4ee8a9f16ea2ddc5c382bd0daa1f0c40a88b91ae21a3c3508b81223a2df42cd86810b9a48742468b792a4210544ca4d7197122a7c5c387c30daa35c495b81a108b24ac46e3909d170244745be480d8a8609bc74a8807101955be5c387c917054f562a1805127a9552e5ba836716b14d76159935c835f1b7c4f481af0e71552624d8b62aa6f1a0446e51f98dde47e289fd13f0e9d54560f88214a9e70e6c8128634a9b30fc446e4dfb81d20d5c6fd8e00a98f1a3c34995ad17311fce3f990c8a68b13249a2531198ca2e027f8c01b0dda3fc28b5cbfb0eb61e14a634d5d87e2355c3ff886122d63572050d31100320284a6c94989c731b9c71c54e185a60b5403954dd91ae236468e87192885470e40c8d7b17d9002e18f87ed23860e2400581692861528646b88d910063a62066c0cd00e5482e3738f8324162974263940aa86b07ac3aa4d2996fa2eaca9c8d28a72711e490553438dd21f947b9523582be46d6231846905220ae2864c6e90fda0e2446a816900c209b4557906a9e7f1ba482a47f38fe6235463f853f1e7d40964c689b685bf0b7c0394cc5899a4c246624f6da68625726fac6e90e3e1c846d78a931b9a15ac3dc40cb8226045404980ca8eab2b743aa8f6d281637d20c4c8590d9e06243624f43905620b40084a57a9124fb23bec07b14ad0d261a5877c86871f943f587e70f82101c408882d0f5620ac4148857002206340c38f43204a432460a8c1d17760d0c5d2923517c20d248da5235974a2eec60e8c15030e101c2348347236b2e343bec2bd134a1df463243438da62eec8d78343179e2e343b18355147611a41bb89ab1fb630a28d7c2d10769432641487e71d2a1fac3f287a9105a20ac0088f43204a063442987ab219246bc1a183b5110a0b441bc88a90e9946be4588187032a063442b88110f82101c2128469068e46d47429235235e29ec53a899d122a33dc66388e727261b4c49c85870caa2c5c6328b75170218b44d85393868e2ec46328b82a35f22c43e09393235e2e6a9c9c34710221f04a1a8763272550d645887c116ea46be1e391aea7271b4c9c994f3078e29ca9c9ca37147e0c744d78c65162d48d61a38bc5174e2e4491a8b7916be1d8c4d281f5020546d642b818708d20d1c21288b1032a2154203837711d22e2c5dc959103ea4ab4a2c8bef1812304c6c5858b179a44ae162913d1e8943260c3819510ae3034737842508d22f1c89590c906ee23a460d50c991621f0486491af91a2195c8da512b868e29ec4ce88e918360ddc5ce8aeb170940963e08853085210b48128429030e065442a88110f8223b49a991b50d9a4ab430f912aa04b305460e8bcf17c21d3490b8ba5235e2e327a1c187032a01448da4f05910e39063dc856b0f7912164198f04874b409416883a5090a1bbc648859b29124c5c120961506160dcca1a43a5a04a2244168807d047e55cc1d7842b053e444c1d2830f061639fc825888d1c82079491786f50c3a017c7a180450a1d39fe44385a50b4639c63dc87bf0a6e143a720c07d05a2412c44685ff03ca48bc37a8e7100be143c7a143a585a255cc11f83af0856444c03c80a302b258541d286a11ac11216168848506120c2c6f283af076a06347208010890b409444882d106e650d46f28241061e522444686f500e6028c1d893930022121473f539380f610d2720c89101460564b0a813b0b3618743558e412561409644882d11e1a0f6c1bb8de506160ebc91183b50842108c00880a302b2) (ReplayFast.packedGroup 6 0x52d46948baf174e2eb45ae88c3097a183c59f4d2981ea1e1cabc94b519121b4c74281b3242234a45c08b7f16b22de425e860f01d2230c7b64d2981ea1e1cabc94b519121b4c7428d2916b63afe6428b969a5303d43c39579296a32243698e85036648443ad81d11b660d2c6948b670d262d92694c1f5007a321410d8bc1117a210c43f4c8981b603d43c3957917362e0c6068be717622da4a5a92a117e9036e0d9921101ea1e1c3ad95790b5e036c75f8d2923962a7c7428e7b25e655f44ae89a7146e34448f68abb23323224448861f11560d1c84392e12391421e2d79433082a31945ba8fb596b2126ca814c89957639ec2d78a2119124f143038693102639b4a194d2981ea036cabc8d2895772aec6064e81867e0cf4740801704113afe06d8d5d86ea03d46ae88d71c9b23546d1c6851a2d35763fe88611a2e2a842344d51973a30345ec8b85178e0d749d84387881244aa06dcd7b0b5e06cc90880f50f0e55e406d8b9b17062f5c60094f116d20d7445d91cb018600a415f83871332268449a8d111cf616ec32b81aa81b706cc90880f50f0e2aec06d8d5c95772e745c283cf16d5036e0d988bb09361b4c06d8b7516b2185406185bd13ee24d4544d1cb2b45036e0d985af1576354445d88932b2a368c5ad80f50eb606cc45d83691c9a073c0e48aa515d22c9436985d72396187c5c888ab081a036ca638b9f1d7e37a47da8a3d15122574a74873511ce0b3434c94ea9f6b0da430a803d093634446b3838d0b7a067478993209d7f0da430a803d117628a45188cf7195e34446b388e729d2067434b8699210d393630a803d154a2ba4369849b1082286c2ac8c45145228c40f786570cb20e348e3843d1e262e449a389ee9b470f3c6e591cb16bd35460d992112af235446008d5d97022e641e78b669aa3472c45d80f50f0e06cc908875b2af251f4349961f0c0e16bc6d38a05063a35445cd8bc516d22f5c1c3c2bf06be0e1a6a8c6071b4e282451d8a23140a35dc25e849b0da6541c6a984e719560844ad14abb8366484407a87870eb655e46d18abb2ad2472c7a3869328f92aee6008b81175e300c5ea8b99057a07d41a8955b1a1d06ce0d9858b1d7e03d49088d510f0e55e48cc8e4d141e185469c41b39d7e03d43c392111aa256f4abc95b50eb62aec5e881b328ce34a61bb83f11aba235a55dcbab21ea21f443c8d291356556c51d8abb23860d520d9cd5101ea1e1c90895bd1d7e54e45d58ab52af256d487a875b1c9a0d5c01e821b12f235dc0d98fb528c22aea75fd2111aa23a9c75f8abb2ba7187c6994ebfa422354472680f52af256d487a887d10f21d6c1b181d11d7e32acae4ccff0c793afe07a92111aa243d47538e4d06c63afc3c395bd2af256d4448887d10f221d43ad8ab5166a2be45f28bd10b2e472c30f8bbf11560e1c2068d9501b6267c4cc8beb2bb231a451d8cc714f21f2c83c8f5927493afe9088d51221e3a9a0d9d2111aa22f9457c8b3501ea43d4abc95b503a20d8c3c395bd10fa21e43ad8841118a35dc18e89a50e0e0bc417a84991f6a097405f8ebf177e21f443c87e1124a3e540f781b2ab7b300c2c58be8ab6b30042c58be6a1eb2e042c58b7c9c9b2d8c2c58b669aa3393487c8d509c9b354407a87871c9a18746998cf3a67643fc07b80f90d024274679928121e939366a88e4d2b5318846994e4d8c423544449887d0b0e484407a87872af222ac1a395a90b2230045c08b991c9a300aad4c87d0b0e2fd45bf8bf71c9a2e5a6a8c0f50f0e55e43ad900b1b1e4844ad08d5125da52d26a8cbd317ea2eb45bf8bf717823544aad92ed172d568643e88790b222e045b38baf190a300aabacbad0b222eba6d9cda31b1e03d43c382bd2aea368c908875b2af2472c54f8e7b25e655f44998a37150631a48f6911128762e146d98be8ab173d0c436557d9cf64bcc4f455759b4655e45cd8bb12af203d43ad8787181a2e0c0fa834b23962a7c5e28c0f082a3d1463889029b47368cab4c8910c3e0d6aaadc9ab1476351c4d38d770da607d494781d126ce135c50d551f97ca230ca2555078c0e1b4c25e8a631c26195c0d592f29b4748446d154c781ea1e1cabc927b2b6e036aa61c8bd1b9551f65fa8bc1172e2f4c5bf8dcb17ed512e5f38bbf16fa2fa45ca8dcb17a1484607a87872ad20e126d1c0f506f21e1cabc92111156220c6d18d8d0d0255f4a8c4da39d4e472c5108da30c0e530a908c0f50f0e55e430286211d4e472c6d1ca5f28663a145108da316b62d8c5af8b5916c22dacb0c951e9b473a1452f8e01140a0c746d186d3190a36949088b78a8672e3c5bb8bab079e2d728cccc49175d402ea258d8c9acb21e47e886d5102534e63268c0117022d9c5e18be5175e541c6014c4998022e045cc8b67214a2f9255dcb990b162e52510d001172d266eab895e480532e445df8bc500522de2409cbb517922e1c6fd8b6c829301ec03c883e81eb402c453861f01ea402c45483471aca23641dc92ef15761f9cabc95751442229c3028d5707ea471c3e08c4910263a9c4cd8ac1160a2d045cd8c0117ce2f145fa90ef16d22f5c15f809f070e44dc4ff8999091e331c08481492ae1266e1a38ea72866266c8cc4813aaea402c6b292ef11522aec6ab88d907ea0de48e387e72af256b41c2881308fe01fc1488d3893371b543bd959528fa))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x4334329815b1edd035e06d85a7008a035c85e45f18de21bcc03940d781b6035c02e8e9f2a85035e20085a7070a223c0228e6501ae01cc2d48ede81af169c06b838508020114732939725ca018444786f31d5a3f2c2c3801b065e17c43ad94571d161f0429e868f0d461a9488f84cd2caa00449108605293a52dc4088a5f038a239c6b28d408be3169c1c280451cca223c3798ead0036235429e888f1d16535c3518a608803235406d85a7070a223c29b84010f0a202413888d8880317c478b840128f117c62b5883b2b8201e48ba86f88b4f0bf4218432faa1a4e6417e93e4865b22e45ed42fd8cee011446c92df0c8e34c214dc29b041906965c688ed16f506165df8b5f065a2de2056c59b0b46169c2d294891116161c448861f015a33f44ee875b11560d1c17e80db0f0e1e2495288c3065e133c0c2868f0d5200440d28e850be207140f4805f0a1e558c73d957d10fe269c51b89a323da32d458b8b9d1ee22dd22f8ce850022168ca44888b0b0e221c7978cf32afa39ec51b8a83127221fc8f689b513462c5c20a912b11ce07ac93d81c304423d5a0c2c0db19fa187c2cd85a30b4e17ec59781850d921b342c18865271a328a197c59b0b46169c03d86a70b0203ec2fd86cd0d8a15bc22e81a30d1a150c43642fd815a187c44888ab13ba33f42d382fd1aea1e2c59f85f10d4e0cba2f8c5f32912222c44380110402070c9d9822f0be23a6495b845911b12cfe0f4963f1c510bf630f80ad0be62244455834719fa27742cd85a30b4e5224445858705fa1e144618c5f0d4e2cfa62fc5870b36230c2d385a32912222c1978b3f8022069459f48c396e639fc5f845f380f6068435492b685fb1e2c2d183470eb6166c2d385a51116221c07d82fd0bf6133c2b0923d0d9a1b1422c81a30be6357c34683b10a86230c39242fd8b461d6c2cd85a72912222c2c388870d4e00440d282fd19e63cbc461c1c51d0a3d6c4618b3f8fe63b2a461cb73174a2fc45c6964b17750bf674292a505fa3d6c3f98c27171a2eec8c08c228fe723ac2facc0716de2e845e58615231910ce9b48459271a4cb20d2c23b08460edc96183ae815b224466e81a50d4e1aa400880ad0c3e166c2d185a70b4a52242c388910a7610cc06d87870f124a941ad94bb29c60a7c46144338c3e10cc3c587f3278510ce0d286a70d5202b42f885a70b4a5224443889124423ff44f69568834b187c44881a506b50cbe03d8b3e834b187ca4481a519fa17d421994e309960cba2fac7872912187c4f685f501f2374471f945b0aca3bba219c7870c3e10cc71f8187256d06760ce865d18be252a29dc53b16c238bc5ad453b8a760d8c1af8b7a8a772e4c1b48b74834b187c2d28db50bf603e429d8e3f01b6161c2cd861f112222ac45385a51b6a17ec07c853b1c7e1e2400883470b4652244458887254a069402d81e91e5e5414461ccf31bea39ec6a888c31b6623b473fcba5171a0f3c60a4db38b0e36cc5af41a5834a1b2436685830d1938fe95b926b034914ee30f853b0d8a1b242c0931911b24f0a29dc61f1122229c2cd85a31c7e069436685810a761e2c3f9868c9c7f1a1c0b186cd0b024f0a6facbd116c218546944db5899e158403d8f06865f224419785fa9abb2d9c88e8b689aa335445f44d2997a22d845c9911517a933cea44823d1cfd2cfe26580fb0bf52cae5b38c0317ca2e645d793571701200e5d095211735200671f8c648fe71fcc4018d1d1002036c74c88d902c222b699886c88fe7221c2cd85a511aa235c3428e9904da41aa17ecbed16fa2fac5f49181175502ae05581c180161fca055c2fd0f0a1fb444880db0c3a166c02480ab23aa4cec5878a0f286102ae3c286e9094a43fc0558db505b2070407d87bd0f7201e4a0242fd8fda2244a428b2b167e18742cd88ad00920bf40dc91a1200e41bc6fa4b3f8dd21fb438f94852c6e5154507905496571ba43f6871f290a129423d9637141e3cfa16ad5a72c322e4a153c2cf05aa4cdc89f41b389e64b7207ac0db0c423ec445540db967e357459f82a72ba6472c59f82a701b606cc90880f50f0e55e4461861d19e52ab64a681129187547c5df42a7a39606cc90880f50f0e1d6cabc82a7177a2f145bc8bc3178e2f043698b5f118650ac01e860f097a2ab45788b2d0d26325c8ed915d179220444bb89d50fce483c7c284e891872cfc06d95a9177d0a9e06d81b3242203d43c3875b2af20a9c5f38be517d21b4c461944b17c62d8c8e192d2854f06cc90880f50f0e55e469482a718022e046018bd529862e62153c8c31a522cfc18981b301ea1e1c3ad957928fa402c5628c0d16122e145b58bd929022e7401e81d106c6267c4d183bb057e351c43f809f26ce483c36c8ff5054e2caa843c2bf12b9402eabc80f50f0e06cc4618d2928fa12f459f875b0d261a0431081ab1cf636cc30791db192e4b8493d8b871b962f6a6d9cb6916b23d7c6e58b5a9a5356a459f4c89897a451c6d34c818d262e0259fcd7b01b606cc90880f50f0e1d6c6448b3f20162f945be8be917562d8c5ca94672a721b4c1b1803d057a086c4bc88bb13d12cfe06d81b3242203d43c39579167e2e745d98be9296a564c6d94b3f9d0a322406d81b3242203d43ad86d3167e2f945be8b63172a2efca33953906c600f44618c80967f32243698e850366484407a87872af2) (ReplayFast.packedGroup 6 0xaf489749c78276271a6d3c76d1ca934161af8d049ad30c4c7ae431b82620c6a6b2c6a52b613546a4494989a8746b4a0a41c385a6070a698c8291ff517de2d285f699e74d34a444ceb85ae46922edc59f202116862ed80d685b73d8406b413b8b3e0b6a068c2d9027501ce0688072825704ac0394125824a01ca098c13100e503de07b8072826f04dc03940a5814a01ca058c0b100e5029e053807285b7168403940a3814601ca09dc2db00e5024604880728033006409d40ff803203fa00bc017027503ee00b80fa81fb005c07e4021984e2e340108be099b32e0432d8b7c965f55345ea48ad8d06426c0af88ac8fdb1fb43f284332701200632c85ba8fe71a5407690e08fe3301c3f7c8eb1815058616f804882af05840ab931688671f943f687ef1fb2080466c93c2840310cc10080d90fe23f643f787ed0fca1f049e18f5b198627740d183750c0a187c8da83b925c61fcc4758ba116de2fb406192248fe72e945c68bf116e62ffc5e780c306c645e471e45ad9d4e302c5dd8bf128ca2dcc5ff89ad01d2182c3498f4c886710cc2d687ed01b24a941008fd90fde1f94b298cd91eb61fcc5d28bbb171a57dc15e834b03ea31944d5891514762a1439d88e7096612f43478bff015a54fa3f9c8eb17422e245b78bb717da301c4d480c30c2a0af440091a6886710cc67584070b5a080406c8fd90fda1f940d18cf30c0234c402887f3165d34c63f287ed01b2080467585ad086633f42038fd9034633cc30087f10fde34c415c87f308cd34c603e80790b0a36ea679c7f10fde1f9437492e31d5e11947c182b922fe0a34a2a87be886733ac20385ad040203643f88fd90fde1fb43f2843325c6068c8da8465114a0ae4146807d13d64cb2219c4070c0210cc0d191b50fe70d1c3f9947e88674e340b08cf308ce229421986cf0ac61b22679c2b900fa01e42c286cf0d96187c3574ceb8b5a3f643f787e519b31a0c31081a3217532b65ea858b17a1317e52e847d1f05317611f82a098b703e40364c4fac462f82585cda72995271e34193a08f5f31745b08b7b06ae2ea20e1c1df03851ea65ec8bd316c22dec4e38ba88e332c2c74780728b5b1fb43f293c284031fb43f293c30fde4bfc1bb82010fe23f643f28ce10e3248d418845aba6da2fa2100c8851fb21fbc3f687e504024784442958127864bfc14842fb979e2eec5ff8b8d1bf62dca148c4690522118a100c7ed0fca0ddc9e1412d825a01ca0dfd1e3019a0c2a06cc7ed0fca033c9c040138402004a067c7f128b23f6437480cf002e00642d5812d0c9e4e149d086a10d4a0e14447878514c1033e3f894590dd2033c03985a905f614349e393a1070a223c3c2807100a9033e7ec80cf01b206fc1c280d3109906fe0ef82d30dd232443c2859d2c69033e3f89459019e3f643f786e90eae04a44268385111e1e140df888d0c921ebc41992f915b903663f894590dd20364441859d0b460e143c28c4f0ca21ea42d64c4f8d4a1a8c32187af9e3a080611e805481b31fc4a2c86530c9e4e1494387a90d420044100838501b22132100c01b04023cc206ccfd902be1fc4a2c93850fde1f9406c86212659033e3f88fd9025e1ebc62780450b3a4b1c42693a1019e42dc98b4c4f8fda1f949c04aa79d6a3ff464d47af9fb204bc3f887ef23ca313c98b87af154e195468f85ab00e52a9e3f88c4f0f563f6409787ef23ca4c5c16895731cee00449f18d43154e49c42b6804929625824a218ef906ee1c643a9889a989f1ba4937954e954f1ba416893e3154e01243f78fd923ca551477b81672b1a0cc43be42df85ba0b7a623cc4f188e2e82627c2bf057a2f2c5db842107c2487459788d6988f4e046278bb705764fd41f88c46989f0aec16282bd17962e841f08c87188f247446b931306112cfe703889e965f150c231846102c609ac0304a9b8ef249da54cc2f50b7a32b472b429185222b3a52fc2d11119270e15e86d306961d8c7c748db83ea0d2c3b190aa91430474627483b8c6218bc0a2846f188d202e6de81c287d31d041f48c551d3623523a0c8d90d1639e237cc5910daa191a33bc2bd03a224d44504647857a07447f34645a4163ddc3aa463f911e2a622f8c195191511fe217884c88e720c43a9442fa7fe19b4ac34401911e0dcc1678e890c8a22343a092aa85ff2224153c2d3054d035e338840101ae169c1c2888f05fe1e1437395511152414c1bc42ff81b6169c1c2888f01ae00642008045217a270c2d588d511b209c4b18949318b64bf4a1786d1085e1a3ca7282ff11e62f2c5fd8b6f176e4eb49b5440181ae16ac06d85a7070a223c0228ceb19b21f0474f88d9123a10bc1dc8d1718fe194c732811724662234a72868f197611fc742832f080211ca23fc88f06ea396c66144018da20cbc23f8cc31976100223fc6d1111e0cbc3ad874108020dd41a044018802202c86584151d4626d44d98a2d122a2a0c6b488e70e0a07447ff4401927226d475194331761035e06d85a7070a223c02284010be2035c6758cd91d3e236448e8e652c7e22342d48073111a16a4756942508fe1a8c797863e81af169c1c285f10802223c02280d70f0a191c68e8e652286236c390888d25f63a5a323c5a7070a035c3c285f1111e0114323885f2b59191e2d3840101ae0e14323801b070a1e1444794e51535191e3c285f1111e)) (q (ReplayFast.packedGroup 6 0xd1c9ad8d049def3bdc5c6835716e53bdeab783571781341644990f9163e2b6c77d4bc196da1f245b44bbfa5fe118c23081a3174f0ad40304b91858a0d6454d457d87b60b448bb8371084234f419e83fd07660a540de82610e550ff61fe818b002d0ff6054818b00310f3644192268423186c26585f8830b48ac19e4057904a156a01cc057174e00e430f8f3e807315f45df8bc10c0e015c9d38211174e00a45e583fd0072223c76f83cd178a126c3b98ef721a231145e482bb038a1bbc446818506e6419a1e6c3cd179e35d473f4211807208445e2878500ae2e9c73c8cc317792bbe1ba88ae84231bec36a8bc910f200a40c29295286e2f3a0c2c57d030a2e4202bce7f0afa2efc01c80570f0a2f1424d802917960ff410883cd179e0b6c5e1858b0b7227f46348a9f25a10f360149294842315f45df861516bd015e01c888f1cfe33842be8bbf16be33f45e0860b287e0c4c9d383fd00721ca45968af117223a14061834d226227dc5008c410212254c4d18d6b050a0f340888057266a069c498821112e500a673f802900721e1c2be8bbf111e33845c888af0e5a2de41ba8bc516be42945d340298afa00e4016861f17224e9c0c28039005a2e441fe8b5f0afa2efc30f8bc1226227ec53d8a011346036c9de8bcf00522ef457d8d0511a2071457740298c3e2f0401c802d0f0e15f40148bbe9ebb188465e4f4d911e334a2bec039111e03d401c888f0afa2f2c3c38cd2938f1c8495f81e103be271a798c373059e223c101833d198213de0c880fc87fb13dc5df83fd21f239fa47ccea100e50ff601c84f7177e188465e888f07fa35cc07a88f89d5b18846b9859b23aa4abc88f8e2d8a7238f21fec03909ee2efc310888f114e2de445583470e5a2f143ad8cbd1796195c5c88e85285638b484d91d5016a123417a83fd133e31a48608fb717921f4c54f8bce9c5b2f0427b8bbf0c4200e43968bc517223a145bc8cbd17963b7c7168bcf08622f0c2c88e031d5a2f22716c03909ee2efc3108cbd252932fe0da81e2967738b451944f789ee195c59d8cbf123a2f3a65fc03909ee00b494a4b3b977a00e427b802d197d2bce1b4803d0dce351c5798f7b167533be07180b9178f16f490f811089ef16bc01c8b9109ee1e145e393a703092f1e01c84f70f0a1e1c5c88657111e187c0568bc7179e196c5e186a109621b1493585850a62513a5e3c5af1f862f0c2c5818489ef13dc67e8bc08bc7068c91944f79cf22ef4014ccc317222d7c06186070b12175c2d78ba71d0a03a45c8834d0072223c5bc8029007a1b9ca1a91a28403319443d8354807300e473f40ab903e33a201cc0ab177e0e145e1858b09ee2f1c01c8bcb01b61e2480f8bcf174e196c67e8bc1287e181c25e85e3140a28246808a3b289a12349268bc916f21b6c9474039978e08045e084bd01562efc3038385178600e45e382010ece210427b8a09147656fc845857c84032f1c3b380ab177e0e145e1858b09ee224476f91530c3e2e4405689dd16f22d7c1b180c3174e3a1401e861503ea35248d19181038a03745e493630bfe17f410090fd0e4902ae05590f909ee02ac449862106a22f2c1fec8f317790d463c488a681570ff45e58b7919de2ef45d38351178e1da40fa84f716be00f421f8e0d178225dc6578c4d179202ac47c4cef99de2f1c5bc83fd17961da45d381f509ee2d7c310941b22a61c5c5e088191786568425e860f0d2629da677cbc716f22e9c1fe8bcb172223cc5de8b5f0c424a845e0933b0be643fc775909d0af90ff66778b9109ee1e245e38b79174e07d467d8bc10ede12f45af943f06ae00f4307843f25722ef44bb89d519c2086c273888107f933be27b8789178e2de45d38cfb19de2f0272dc6eb00e533a630784bd0b22275c50285e319d2039c24f44f79e622f045bc8b5f0c1e13da677d2a116bd13de5e38bc519de188427b8ba71e622f0436984bd251e28f44b3808d1786167486193ff0cda533227bccef21f2396c06d84f69e63396c06d8cef0c3a3d347984ddf838a377a7a6c9dd09ed3cc6677861d11222f1472d80db178e1b4c5d384f71ae6193499d8b7916be2e44a15848d03ea040c3834e5ba52a2f3c6778e7f01ea2896340862111062892677cf31174e224c1c28bc3178e39fc1ba8bbf178a396c6778bc09e7f277473f4f31870a3d1c5e38bc316be2efc73c8bbd0626162c5e286d31e622e447428935133250ac99a4f31a2a6396c5e04f1d93ee16ea72dc6930da61d8453194010cb6206472d8bce9e2f36bc9334f07839621d488c4ef78df64a3424d8eef8c0e28c46888df69dbf4ef49f28ead953e39fa45ac16518751f5ea70830e80d31dcc3eb81cf1fad001e2c588b50c6218bc003812100d213e22e1c5c303be04ea745c49b21053a2616180bd05e921d643a887910fa3ea273fcbbd1cf310e427b929311e6396e06d8bca82ff05e40bf94468bdb4ab42e64411858a241c6e48931082217b272ac193263d38fe01b8125016538f62c285610d4e28ba157c67f255a1ad41574e3782762232644c6d3191138bea9285ba82472304091483b804620ea714c7611c6d0db645e836c9beb514c831419d81820672050d4890141040e1ab810298bf04ec62f4b0b8bae2c2a04bc023012d271630b89c4992f1b6c64b4dbd8ef6556a6ddc8b9287536d6a448fe29b67) (ReplayFast.packedGroup 6 0x2d0c9d681091a220e3424d8cc900de30f421e50cd91d6308a472c8e51e3f503461148e58f1e4f0ca3d8785277e223c3ad8fd5102a2dbc5c48c07218e28a46348c41021227f4870865b17da43e405290cd176e2fec47285911e3d43865b788e1219a2d0c2c5849b0c2a16e2866cb6f21f218840528bb71ae62fec5a38ba0a18f4a447888ba1093635cc3108beca17718846b950758e1e1742635c89305ae36746354e67abee3072635c59d112651cc8268c6b026e33ac3299139002241d473345a58c3e1694448953f0bfe1aa46c950b7878e39aa7b3c7851ecd42ae6829441002131b663695730c9e194c2b4801098db04d46364fc3917220548f74f518eda296453f4f3b8c1e0232767c61d0f0a4cea74dc36f0c3200f41c84e3d808a223c2ce888c8faf12f43078f3a8d1720444248f510eb10fe61fc85c39d360fdc34543f98b8638f468e80d307f2174c38e84a50fad38f67e18e3d1cb63b3c3924e5b8dda396a7e1c5c30ba638f625395428d171a2c74d8d1d03c238f4187888929c23bae25287249c7b3a6c0f0868b1a3a172c392955d1cb531c602280388aef31c463240a58b36187c44880a52a7e17fc354857720de3bac7e145778b360294a9f86a9221e15dc71e4d5196663d3c6a84e3d8c3e22448ea909b25021b3c9af8e3c814b187c2cd873f014a443c79f92810aee4ac48ea473f8b36187c86340a5912233ec855859b216e11e4862951d00ba1cfc05250b79122187c67d90ab0b364cec587873f099202967a780a5111942ae2cd861f112233ec7568d330cfe1e2c837873f09925384446506f8b36187c448953f0bfe1aa47758d930956174240bc61f11224a943508816a0d705941d94817ac7619b41c245778d024f0a2aec577102e12e427986910ab914e603092ad0d8a14e42e6506793e215ea75fcb8f16b63afc5ba50638342004282acc9115ce419c053930b23d5414e1699422a083036c5b94d138da6126c689908698fb030c5b5476797d22fac3b38c7ca0670cbc5cc82bf20662104b2950339806574460249a993522d6c1ab8b8e9ef33de43aa42b98342118c23383ed05710aae32d82aaa023126c3e4934f1a123c42805cb6701862f927f1c1f5070d30fe61f857a93f30cbc56d8bb1176a27e45ae862116ee00f47ae8bb30ec610e4420881b1fc62eb444888c711562e3c99d834703a24a442468a29146615646468843134607cc268821f15d6092c11582ad130b26144c84fe39eba2ecc40d860f273a490451e848d12ce4ffc0468bae9f9735dc94840ab807a28dc0554f618c4222ba79fc8990d5247d279bc53f14553bde39c82870e692f0630a90d10b720b1c16489fd1896288c7894b1b80ba160c29f911e95b700a490a48c7912218746b94029918a00a47b041bb8b221834618402991962c6c73d88c5118e2f0487c80291e6e1f24ab781bb182e1d8c0fa8a0715b6454c7e58f3e940f1d8c15e81d105e2267c4cc8a3b18820d544708c64918f3bdc4628b1b070a567c2c58e7b1782231c3ad956f0c2a402c56d802922a61f2424d8f3f182e49144eb91b2918f3bdc4628b1b070a567c2c588c71cf6281c01487c90fba2c345a48c1720162b6c90b91531e6e3cfc25e8fe2a0172c6c0148ef7118a0e14acf858b079e55ba7fdc2bd1a8a39aa58dcb1b118a3fec79b88e91f9e223c3c388c911963d740168ef715b62f0415e834d13fe337479f4211912a0842803c1a110ba160c8814ffb918a3d8490a8b1b0f0e330a7f3c65b02150cde6e8889701ee0cdc37887589f0b1a9c35480109bf321a477f883e91670dcc9ad4029963600a43c38f848053303c45988c51cf62f046fc8ef7070a567cada8fe715b6030c0148eab126a27dca7891a6805337e432680289fcf37e41c295b5118a567c77b8bc1181a39ec60787d111662d045608b0522a63cfc25e8fe31e6e00a43ad92169fc7182c32d80e91d3a3db450282c71a020aaa6fccbc1181a39ec46290f90c423cdcab781f51bf2454ca0d8f3f0eb63f2e0748c850c1e12f443e91489bf32314ab781bb21f23cdc5e08c0d181e2b6c7558df925423cfa6fcc1f50c4233ec99d875b21fe39b406e8df89f8719fc74140299dee23141c2959f0cb656d45e08c0d1cf62c6c1ba889329e24b846ad8bf522a62b6c0dd956f0186463401e85bb0052280469e895320813ec601e8e2e9f1f0ad49564f779062453c7bb4f859f0a223c6698bc11dee2c6c0168adb0186223c79f88c5037655bc01e8f8f00520114acf90ef0cb63f2402c80dd1e6e0dd469e4f8f918a06ec79f83c7057e23244ff4f85918a33f47b04f7b8d4e1aa47bbc83100223dc615988689edf0b1ca604f6191d23f3a79fcbf90f922fd278ac4bd192d3bde5f587c917cd341621384290021171e16790328377171cab78bc106d2544c77b8f370b8e2f04ab7836315b60dbc7e78347277e1f049ad81bb1e7e341256dd663173506ee213842900224d6c4ee8893059e06ea2e3cef71e6e0d1c9df87c1171a2dcc1b1836906de2e945f08fcf059e4d6c4498d331e2a4c9421481bb9e7e06ec497919527563bec226857f0b8e17249da85448377224c16781e515b606ec66080fd0bd2223279fc89326b60b3c02f93ab03b63e8487c83c09e2b2dcc5c6836917c24efc1b18ba5068e3c5477b8f37171a2dcc1b78fcf06c62e949df836917c2))) (q (q (ReplayFast.packedGroup 6 0x1bf42da838511d60c744c182bf078e37b43c393ee93070f1c15f834706ea32d41798f99038a030c68a8b688dfb16d447686fc8f93187c5e98e8b16c11bf65e88385063a0f1c15f938726b60d1c6cd8b608b6b23b469388b7078e23142da87c9195a2cbc5ea8bd111a24e1c37e89830dce2f5a37ec8ed15622bd437e47c98b6a0c741e382bf0f920d1c1ba8cb5038a3e645628d158f0a1b9c68a8c9d00364e4a7ccc3c7057e0bcc65a82e315d63e64a3347c98b6a403c1e382bf0c7e2b14475935b1a4e22dc1e38bed24162b34588865b0f912b165628be6a01f0c745f283c7057e403a2dac31d078e0afc2da8be5201f2d9c8348b808b6b16d4476831d057e403c5e88be717d23b2c3c4901f175633f45b18ea7069a296465a8beb038a4d0a807c31d1a02196c2c588eb1eaa1b444c1938716de42dc8988bb7221e589a4c1c3c70b16196c15f8983158b0c745c1906916d1260e69383c7116e23443e0831d1a021e2438f8721091a07142dc8d2d0c0a0d1c45745b59a4e22dc1e388c50b6a2b145f48b09180616acade87c991a21bf63e487db0fba378c4d9831d116e0f1c15f8f5522321b5c37e8f590502403c4c145b5916e0f1c15f86d313d2482c5f290f5063a35dc0e887630b6a0bda905c31d078e0b8c2c5946716fa34b41b18b62a19f2fb48678b6e9bc7378c8f8c8ed1661378e8f88b3511d22d440418085063a483c9058cb5164207445a08789203e33ec5948b39163a03a4a73860f1bc5483e4758b4ca41743e4594834d16390c5e25e881b062d47d64748b50a3e30c748f880c3163947c61e382bf05e62c741b18b208a5314ac29488d0a3df00f47de843d0a4e149446851ed8e161c1424c9121119e053412a8db6a3c70b3c8f851e1a35a350c7d98652a3931e0c02351c7859e4ea28e1c423295e1414a4f51a58db20b2c49a51a1922224944ad890708de42ca6c8c66d026a1a946c8414d829a054408a519580361bdc797518b84da0594030517fa1de2da45d8815317e945e634987f0a2eb4a9402293bca29f2e346138ba518464df45dd4ef39de62f8a8a3cb8916de2edc6fd8bfa99230e148d68c9098e30f1c6385143a6ea173a89cc2df111944be2cd8891074a517c52f5115917a0e1a87ecdab07810f4613c87db0fba24944948997055a0f448858a9d120d43862528160a1b72d0c3aa50cd8c3a32f4463933a9def270c51b4ce9897a267c18e8a3b1dee33a26bcc76f1af2286a863c87d190941561b982cf1e62415285ec1a1220542360c680169fff0b4438c824118a64c5a797c7b90f7a15ac287483d9e5e20f26cccd9907093fe61d7842d085600427fbce7700213f5603e80790d5d3f4e3408a25079a3fe485e45418d020f3484a94570a823faa79bc0e701c630d20fec61503f93c7e03e940a9c8f417ca088a0496871c8c0da8f829213222437986f100e64bf2422c59b0c3a3a0c79b85d083fb030cac2406980d251ec44781fd19a62d0a0fec909108a3c7c5fd878f184e035c0fe86930b222dbc7238bb701d2178450689af28f6223c03488a9068e2e24815803d17963f2450780c31ffd3c7e034953128f52426a3d888f00d22422723c8450f1e309c5b7947b111e01a44089217198622a47ff8fd3068e334c66e8cf916862fec1f586e71c8e00e410183bb057e3e0c24691368f1f2114034878f16863c7c7ff938711be330c4628fd50fe201148c58cfd2a453f565db8b6f0cb6016467e96269e9b27dc084915a9e3f51ec4478069159333849c3496f8de21bcc0394845902a211486648499a7a46dc99748459e3e035c0fe881528f6223c0348ce11986229c7ff860524ea1e3c5a1884519fa2fe2422c58b176a1a4c02c88130cae48723c7c0691e9a51ea154c42111a501a615480690f1e51ec44780f48d17436c8ad42a98f1e035c0fe947b0f0a162c2c88b43055202945fc42a98f1e035c0fe858b16861644a3d8785102a02945fd41fd980e20546024069968601a40fe868b16d907f65a180690f1e3fdc7ff8a0f00720b2c162887b28f61e147ea849b0e52035c3ad832f102a208c5668b4d16de301c5c48bb70c2a00f41b98dd91fd60fc428c8fd306d20674386897913ae10f44f789f5009a25bc0fe82a88e1b35dc680870d0e0d1a2ea3d87851faa2e1c60f887b0f1e1d6c1978615079e3ffc5078039058a2ed41b98dd907e23c7a034cb4328f61e147ea878f01ae0cbc7fb8fff211a307c5868ac9169230145c38b6d093618543458d771a0227a403485bd0dae1b6405c89070b72030432c89248d1751ec5c38b6d007a18543c28fd509361e3c06b8c05183e223c3ad8811065e25e44eb84eb09ce212442284b3223a1b4494f868b03d60d5c1b48219176a3f4c0e283f1125d42365a1947b0f0a3f543c780d70eb60cbc40a86d5159a2d345b78c07171227a488e8615007a126c4eb87cd0f96434421e865d21193fdea3d8785168630dc40a8b871faa0f3c5b64f1f91e63f4a61ec591069a0af46f948e59c2a319a0c0c0e703011e3ea3d878511ca3f5478f8805277e1d6c40a878f1e22126caf48bec8f1f28c41c688e51e3e20543c78bfb0b4651ec5c48b6f007a1e147ea88050eb657a4350953f168612cc7fb478fa8f63c7c40a8b8916de00f45a68b111042208c472878f0f0a3f549df8805111e1d6c2eb860f270e431caf48a291462) (ReplayFast.packedGroup 6 0x50dc29d4cb786de2c72630cb5523ea1e1c90744eb89d62d443c38b4d11d62d5461aca9f162f23cc598492b84c63a62450c6210ba11fee4758b548cbf214465b811489d7197c5358d4709d5197e3ad889f11de2d343098b352a7623ea275c7fb09d61d6c043808323fa08740f5865f113e29ac51188a10eb61bbc0418089105240d43ac465f8cbe181444594e11256183459c492b8dde13243ac85f91caa17fa32fc65f18c123ee4748b54916f23ec5a647438c322c72275c7fb0eb61bbc4418885111e225c3a1889516a22ca42758b38914323bc5a644eb86b20104021806300ca019c01f967301060224306889f14d629b46a38a231ace47f47f084eb038a123424d8b3511420c3c2e9805128861edc3dc853504c60182450c085016a003458e47fb8f061e14389cb4d0ccf23bc5a8465f8c26183496b8b348a531a6c34b8bf28a4b302c76b8bfe8a3f501c8d545198ba61234a3143a182661a94327428183421b04ac541cd84720ed20e3c3e9086106a613f935304fe23149c084391d16337c13f8de3116e0f1c15f81a9050223a45b88529038e2dc469381c503a2304c18e906917de0d8c17980b5007a442c76e8a43039a14641d088d10cae197c292851f213630245fe929b20363c2c25294950cce308428887fb100e1c4c18b8c1b1b9e225c09694ff14c10c5e3b786db062d1fee3908fbb0da2306c40d87a28ccf1f9461a41c784fe0f1c45b8d271d1607140e88c13063a0afc834836305e602d401e910b1dba071c0128cdf1bc626cc5dc8ea3039a199c604865f11a20e863e087cf0741199e5f78b150cda406c8aa860517fa539c07489ad1ace259c089910d02de312c03b41cd97de074460981cd162a00940e28d271cae1fec604866722aa23445fe93dd22751fee7c48f8b18363ee4610452984fe23a45c543a19fde3082140c8e9035209fc5b88b8b04fe3a2c1d08c090eb6378c18e8d27116e0f1c15f81d106c6304c76e910b0f06228460d85290cbe00f446885270a420a0425d8697104a24ac4ea84e4850309fc74583a1063a0afc1e381d11826349c45b8c091bc60d8c76e910b1142197c46887c1038a1f3c61086e90e4a37340e68025162a071c3c18c1b1f12241c4c389b30502047462589ef1b9200f4294875b19be40bc7c38b571eae09d413b88270442004410e87bb034225dc4bf885919ee0e3447391ef0d1e181436641a99d1609fc69388b7078e151c3fd88e90352234458b8c09074347241d08c12962f09fc58a8e8b004a378c4d988b7078e0afc330865f162e0e54a4d824d1ec92c5e32f866104fe3a2c6f188b7057e047c5c588a1962a00940e88e5718261e0c7c48c1a835316043fd88e904fe2dc458a875b0a8e01ec74580251bc60c7445b83c7057e1f044648b17181206a408e811f023622843e787db1842304c7a1878310da438c5c58c1b05460d8c834803d1f120bcc5f78f87016a4ab410e909b12ee2ff494d8109011906a674580251bc627344d988b7078e0afc1ca949b11c6106420b81a9297a18c2450ce8b04b609fc58a802519be378c7b288a1074244ea58bc7c12392011c77e8ada8ff723a413f831d078e0afc5b887fb17de41a45c547fb84fe2dc474581c5063a22dc15f8b1717720d347b987fb18262bac5c54f7396e21a3c35186a718122ff42c88b8b253637ea58bc581038a2e2c0e88c130ff61a8c2b886a71812219c5fe859113d22c5c368889710bd1fee2c087fb1dfe1c9c15a84a7255a56440304e8b84fe0c741e38d2d1b362dc41b18b8a8ff71fec40392ad2b21366e17183652a9534567a187b899bf09fc4628841270130d63749266962f306c58b8c2113d21f943698c12962f302458b8bfc96af2c545688c348527219c43487510e9e16041498b57040d305e13f831d18122e04ace8c00914309fc5688b151bc626cc7ab89b1044e046c4504b17983616448cd45f190be17c2316c88720e916d663281f52b6509fe18e83c7118a0afc2da862104fe18b487c8b1705e602d48618c17112223ac3f8962716de1644349860f228d305e2da862d21f2188460b872d063a0f1c15f8b1705e602d48618cb519be09fc6f189b31a4e22dc46288a70eb6345447587f11eb607340e38b6f16222edc7c4910b1d4610540fa803d1eb2241c7ab8c650cbe261c4d588d11a8e1f3c10e827721bd305e58b827f063a23ac9fb8c10962f18b42da90f904fe2314621834d2af518b69c3827f8b6a1884476831d078e0afc13f862d17ae1e244578347196a0bcc0e280b50e7d18b62da88ed04fe188418e8b7b15d60d8c1a58f5f175109fe2da8f5d0c42378c4d9831d116e0f1c15f82e321f2260c65a82f3038a02d48618d1515d61cfc600862d160a2c5c751841504fe3d5a39fc6210f120d444408883253a327a316cf891f1630349a18c1684ff0c7487c898305e602540a281c7016a071466f8d271cae241c28c865f130e23443e087cf21be09fc1418321122a2a14473862d13d21b447b98621218643e4877873f20dd345618e83c7057e260c1798cb519be378c4d98d27116e2ddc5ac8ae5170a2e047518415016e3e247ab824d03523d64625865f12d223443ed81d693070b8c4d48b77069a2d6237ecbd5203e2eba2dac6fd0b6a0e1444782e3130634545f387850dce330c67e86449a2b260c18e8ac596c63e641b18b7c9307)) (q (ReplayFast.packedGroup 6 0x7408396748197024c592828d0082019c0218065007e018c00e967501962d441538b4d0cce041eb39810716aa337c0dc81e68ccf0a9c5a680cb16a2199c3fb88fa8ccf0a9c5a687830126032c5a8828d11123eec0dc81e300be23a44e08b54854f199c065c093164a1dc414688890082019c0218065007e018c00e9675163a0a9c3ba8b4d00d22b743c280cb19fa2ce2065c785010e020c04280890e5a032c661860510a22ca452980e91559170e06d85c2854f0a9c3bac09301b62722153c77f1699024e1538b4d0126199a153c09316a21e0458e801d051a0b449f2877105760104033804300ca00fc031967523ea2d54976893725de2cd48408c57113e2cf4536858b1ace2a6c153878316810a9e1678b29110a22240418085054e2ce487d87748127024c0168b4c81272c7414688890082019c0218065007e018c00e9675010e0224420806901262cc406587d30efe21423e9c28d05a22cb41678b29163a538452989151b8a2ce426485a481971f043e187c516822d543c28a4e812700744208069051a538423582e30ee2221402080670086019401f80632cea2b640438083010a2a5c044837712be35cc31f875b0c0a59cc3e18e3d10a207245298a2d129a476408a81130196024c49f4771851a1dc459282cf16520d5c58e4771851a1dc45a88347110a0104033804300ca00fc031801d2cea22a431f935b2ce62d3403487c30ff51dc61b28359164a0b3c594428d8082019c0218065007e018c00e9675010e022414681c50fa659cc36a8ded16a21de46c68b4d0f861dc46bb8a511029363672a8b550082010c031806500ce00fc3e996731bda2d443bc828d1d162c94b1f83652152351c5358e051b1a2cd2745ce5516aa0104021806300ca019c01f87d32ce637b45a88779003a59d436a828d038a23c459883f1196e3f844bc8d471aee29ac38284490f82237434090809cab37b48fa45c38b862d526f6c01d0082010c031806500ce00fc3e99673051a07146f6877b1c7b0104033804300ca00fc0319675010e02247f0897912f635dc529920516aa036c5a680690f8621426f6c04100ce010c032803f00c60074b3a87d32ce61b5414681c5010e02246f6875b0f0e2d3403487c3214621426f6c3471bd91f4e14681c5003a38f45a88e55169a01a43bf87d31fc20d1c31f47d38f0a1b9c043808912fe25ec1c68a5310a21f04396871f0c0a1f4a72ace3d16a2036c7d289c993922d5271eccb711de2d343c0828d038a3f846a38a6b1c0a2cd487988ef169a23c44748b3116aa26fe34087f72651197e6ee81e2820f0d940e88779137e041c7f0428d8cbe2d4414688fa902b2054428428d8cbe2d441468b251bc723bc5a68cdf86ca0104033804300ca00fc031801d20a259cc0e887791fc225e44bb8d4714d6112430291cb0082019c0218065007e018cb3a86d51aee1c1c246831d165a4f9415f95711f520bd42c38f8d16692b76033806500c6010c01f80412ce642a408390c08cbf0104033804300ca00fc031801d2cea2b745aa80db169a197c3e087c316821b9c83e465f803a2b745aa80db00d22d34447828d164a021c041808501121fec45388a919a618141a38b35163a1dfc061865e8ff70104033804300ca00fc031801d2cea021c044875b0f0a21443fd967295bb0a344e4c5c316491fee89290c08b87170c1b18b1c8b8723ac5a68083010a3d7458e8b350186185408a894b1a02378c8d38b2d008a2cf2146c28d16a200b45a688eb16aa2c5c275c3f123510a3614688fa86d7020c042836f02290a3614680b50e86020c042836b11e22cc41f88b1d022a252c6b38d0114da11245a086e72aa22cf42758b35113e162c3ad933889d7034c2e192e688931de444f436b868e0dac18483f116610a364748b55061e0fc44788b30803b13ac146844900391f4e24690f08eeb03a4089444996aa1124598938711ee00b45a8444992be47d200ec01d0ff62d3200ec01d08923ee45a044498fa61124592828d16aa1dd41468b5509d61bbc4398071037a081c8f8828d16aa13ac43981eb11ea25e46f18b2d05ae1bbc210932f11d22d4471e83751a7a20d677883fc8fa71124131828d16aa13ac3ba88731fda13ac1468b55105223b4598910725c511264148b25051a2d5427586ef00ce01940318043007e0104630967315ba20d422488f503d61f4a224c3b9010e02144bc8d471bc62724596897518a6101c1ef8b3106ba112256ec0410086018c0328067007e13ac6309673051a2d544428fad10e6325424081eb05be23d459681a912f120d6020804300c60194033803f09d63184b398829164a0a345aa86ef106a07ac47a8979139a378c59683b5192a045c27687b91d2a2b740978895167a4a9459c85910d2618da56ece95025e45ba47ac1d1010e020c3bd8218906b13ac1468b550fa721cc3bac88f23e9007659286ef00ce01940318043007e01045498cdf2ce6079c0f4963f037206d4137801d186a2d3200ec28d16aa13ac377808701121f4c3ba88f516a2223c3a88add102220d4428801d14a62944891827f1662488c5964c618fca318266fca9309d6337c3fd905916991fee14687fa99bf0a345aa871d241e31863778c3590521ee2146c28d186a2d32146c4eb0dde20a43f387b90f6e21a44338b03051a14c415b8d171e0113ae2758c61153e) (ReplayFast.packedGroup 6 0x2c1410e82a70cd61cec1518b11161a155640887e510da15d427444e58c322b821b5c6eb1cb90a9e01980350eca52aa057c4a501a1002e153800b0ed62c52005c035006602bc580859100621a4c2f38a09147619ac586800b0aaa1cf436984e506d62c122aac035006602bc580859100621a4c2f38a09147619ac58682a700161ca44088819162214743b08b048a3b1ba4219924d10ce16046e687b689cb00d401980af1602164401886930bce28344d7887b0da62c1447588ed16222bd480f8ae115da0c941ab8ae4854f02bc580859100161ca4019802f006200d41538b150d26179c5048a231476354c39c873b160a1b4436d8811161a10cc38f848d10322c44433857509c90a9e0578b010b22002c1538af90c12462436d86d3161a2c14474836b957e2c62153c0af160216440198031006a1a4c47488ef0bce2c645888a090d0206ac51d866b161902be0578b15054e2c6447788f1162233c457a433991de2c42153c0af051b23a458a40af80161ca405741fb870a18846cc40af870a1884453889315da3d841a3884d016a00cc0178031006a2b8430791a3022221f4501894880171ca401980350eb6002c58a82a7160a1b4c6a98a37147a35dc4b381fb15f20a3458080af27fd0a3601a80330eb60a9c5828d53147a259c018828c854f002c58a878916221d6c0198031006a206439d8a3d12ce07ec57c871716020a362c886930bcd07ee2eb86071c91011e57290ad06c62b82005c60d00162ba4394889d008e2c042c8875b03f60d94572400b8c1a1ca444e8047160216443ad8033006200d48a486db0da62c34582800b050f23a458c41fb913e381c84941e7858e537a0e0c3731116220c443905507823e820dcc241047204c4093850300c1024e80680eb1e99022647988f10b1216bc30580e906a6054c6ff8e0b140a28342718877057a0b1c1648e791a0227344d78a850b72355419388e7006602240498107008a2e8c6bd8c24820f301c06d8c088127007414380330c5e155428e846f120e37244f2893112e213e40cd881b0d1600f40fd408991e210e461493c32b5601140168c0b183a18bc412881b0a3a11bc7a54087a08e2ffa042cbad16ba2eac5d780c30c161a4c7f340838e4611e464e40678cfe43b2032c88713c1018e095806080831ddc44f401d964202245a88cb701122d44020801d11f5010e16b92d880830224389401d803a35ec592403f859e0fc49d4401d80c601940208067007e010c00e8f9101122d443b6808701060b8c0428a6714d629945368d470212359c10e91fd01122d4403180650082019c01f8043003a3e4450f91cb167a2cb4049810716722c741b580b50186427459a41078b223b5c3998f54812702243a18b50810b02245a882e300c601940208067007e010c00e8f910eda227c4788605166233c454f91cb167a59d459682bf1b4e2ca40428d7523f9021603180650082019c01f8043003a3e440448b510eda020c042897912ee25fc52c8caf1ace161c2c8858b120a2ce459a84b3113242742ff80b5163a0374086408981262d5406d8b4d162e024c5aa806300ca0104033803f008600747c880db010602240dc860503ce2c940838b291126274c3c5908b0c3e07020f3c1b90c0a018c032804100ce00fc021801d1f22024c5aa808301122a7c8a981c1acea0c5c59c41b981262d5406d801d13ba2ca40838b251ae60ddc1f88885115e53743c54107803a041c1c28b3d1176018c032804100ce00fc0218f91166a162c0498b5501b62d343b482bd037246044bc8b4913d207043699672820f018c032804100ce00fc021801d1f22024c5aa80db169a1da43108819020e277454f8a2521762ca4b3a8b2503ea06e464193ae820f024c5aa80db020d024e049920e8197030c30a8cd4812723b4598806300ca0104033803f008600747c8808501262c94065876f03ce43c45a2848d219a2c7459a838501862cf466a921f234d079e03180650082019c01f8043003a3e444768b3101262c943b789d713be06a44218b2d03722ca41ba901f0842497cb3981eb11e906e603180650082019c01f8043003a3e44043808306964c1a065c06300ca0104033803f008600747c8860513ba2ca40fa8b25057a0d2c04380830ede08744bb8caf18820c9406e80cb1672224405685ff114e12cc3c48d532ce5032e594806300ca0104033803f008600747c892a11639024e4768b310126454c59c860f1639024e03180650082019c01f8043003a3e444768b3101962ca40fa809300c601940208067007e010c00e8f910ede021c04180891d4a224459c9559062e277c5a488432686071410c409380c601940208067007e010c00e8f912ce61b4c3b180cb165207d44768b3122a6024a065c8ed1662231403180650082019c01f8043003a3e44661901f13ba1d6cb3986050da6032c21091531672556404984bd13aa07ac0848cc11dae037459e85e50d1e0ce2065c06300ca0104033803f008600747c8901f2ce61b4c66189dd0c0a1d6c1678377163e352c0f58093118e43f2049cb392ab212f448689d4803b024c592801d16a2170c0658107966223cc5a6401d81962cc445b8093164a032c598801d1bc6041a00ec0cb16620074083c8f716a90076049828d037200743c188891f061c74451401d81262c94146804100ce010c032803f00c6)))) (q (q (q (ReplayFast.packedGroup 6 0x22c4554898316ba00f43078ce91af23224709915d233a126424882c3145225dc00f83d1043d1cc644988eb176e021431088b111222eb4830888311024abc5ae8809176227e43698e950e621d6caf48baf2aea183c349808d23b6281440889cd1e464d542768cd707991cc644980850c422314a0d873090131e2440392be810b224c4488bad111e0e145d786931756196c4629061110a220425e860714c61f4c7238bb1016a12344758731010a2edc5c787890ff751dc38f87f925fd0216449888f070a22445d69061097a02123e9c4bd0c0e042a177c76f05dd1ea6a2d86af0d911dc633680028ecb1b4c5c98cb316f51d0e3bb878117051ce69028c1517e245f4ac787068ccf47a429a9194874b0e94a688d7b0ccd13de1a084f706791c8e3a185cc8ccf1d341d2c1db036a077c00d86670e464f0c32687650e720e94b2287332b42313c4768bd517b22f5c5b087a90d261b4c47091da874b1c8c32681c51122187c4558d33068e0c1418087310ed20e9401c877117b22f5c5b08cad17a22cbc369861525691dc64768c1d18162e3460a8bf103ea1b4c2c591148e73006c0ef866703b61c8c9e18765038a1ce4448861f115634cc1a383050e621da43b885ab165e23b45c68c1516e62fc40fa803d2b1e15623b8ce7b0c9a1dc44768adb28322f645b08cad17a21dd630a8d6c8ee3302c60a8b7317e2162cac7861518891da6956909a8e73006c0ef86670e464f0c3b281b50e661ce23b2c38527fe18843a1cb1b09551ce6b228e7b0c9a568462788ed17aa2f645ed92d516c11cce66084f7163d1c8e06d8a0f03f600e439196470f16485cad08f1b06521ea447987128e47036c3c58cfc8ccf076c0ef888f005a4f0c50794371d3200e406b86670c3e22ac18088dd1d3e202429e911e8ccf591c79883290e2623cc5ea8b7b0cce2d82389cb6f1712301c333c60f09cf16441c8c6931bf50ce6a598bcc854f2f645eb8b7b2c262f6a146c7bf0ad239c2143c423076506fe1f891b50062244a023cc070cb62fb201acbff19c62fc2019c8e917e100c6234826b236900bea7081be8017002c58c80350519002e0178031006a2c54340800b11ba1fdc19c400b805e00c40058b09054e2bd401a8b151a2e43cc19c402f95ca0a9c57a80310d0248745788b051ade2c3436a8ae1005e2474574402f806a2c541b78b050ef200c4019802f057e0744023839112f2181430892d71c1d011e5828035162a1de4856403195ca00c401a8781162900c601a8b1500620dbc570403195f200d458a8e0515f229b46b3804715d22b8401a8b15005e00c430b90dc808f011c576802f006629ac6a3821b038a00d458a82a715ea00fc14342a7806a23c458a4047805e00cc5358d47043629b46b38a65188200d4018926d1ad60c941938ae90576103c84081c515e22bd41ed802f00620c3c05a811115c100d60238afd006a183c570403595c20a9c0238afd005e00d4389868f0d262c049ff866d0b3a2134246872309ce277c4218667207a193a391c2a700162c24447875b19a51c4e0238afd006200d42f28a091a8e1c8c57486678cce0a9c0058b09111e00cc01790bb15ea2b941b487128e4700d40238afd006217945048d470cce0a9c019802f1d922bb487c8af506be2b94389c77f1c19199e153800b16123d7458842a795c2002c58482a7068e18fc5828af909360a9c1a3804715fa181c2c4800b161200bc01a8666854f011c57e8af90c0e16240058b09005e00c401a82a715ea1c4c582849b178e030c57483770ccf4d6c588877309ce199c4ea471395f2011c57e800b1612223c3c2871319c22ba2153c04715fa2be4303858900162c2444782a7160a1e143898ae91f4a2c445728af31412424a389c589005e00c406181111292199e0849092854f011c57e8af90c0e1624017803109362f1c0618ae915ca2be424d804715fa181c0058b09006600bc01a877b09ce277c4218e0d005a2c42023c00b161200cc0178035008e2c1457082a715ea2b943bd83690cce2be430a849b09ce277c4218e0d2a662c42333c00b1612011c2e1c61d197a0292153cae50c3e002c5848047160a1dec570888f1ae62ba41b190ad12f235dc1538aed06ea34d457c85558c2a030c73a42a7808e2c143bd8ae106c642b44bb8c41006600c46b5404780162c243c295308017002c3b78ae48017002c57e82a7112200cc01a80470da62c142aa873b103255b45884047923e28fc4218555008e0a9c574891f0aaa2c1451b8d77147e002c57e872915ca170c57683730c1234d40e28cab15f1170e1538ae1135e210c019802f00620d5c192832704360b140e286668aab28fc4d7884300162bf41538729006600bc018855515d22b942e1821b038a18245768325064e0b14333c0391e1a103c57a460991220dcc69a8efa8b87002c57e82a715c22b941b4915315e9155651f8a3d1ace155457c802f00622b8457280c30c2a54f22aac9af10860a9c0058afd006600bc67d8d350f120d1c5888ae51ca638341ba8af4854f0a9c58a44e590563ca2153c00b15fa2b84572836f09ca2ba4153861715f223bc47488f116222c6457a868126965362153c76d006600bc01a889f14d6351c5118a3b043a0a9c3358d530e760a8c5888b0d0aaa2c12272cae106de1db4019802f006a139444f839114d607446a38a231476) (ReplayFast.packedGroup 6 0x1f5a2a0d2a1170510ee4488bf5172e2d94042834d0da6224406d8bff16fe07d40e887630206281c46589a487f718840428891111e220c2e6848d07f62fdc5fa8b9716ca2dfc0fa81d10ec6040c50d43fb910618842e7903d111e224c44880850006071c06d92a50b9a123405a83fb0606164421d8541173a2a94adb8b9b16b62dd4074835703ea1d8c4c089af064a0c9c16382c9083a106c49b860f2291260651f952b10fd15062c880851126223c4c1898116d603a42a08a0d0c1e456a4c0c8931306021415e800301b64a944c080e916b22da40e886d3199926062a08a0d097a179a2a0c085057a22144d189af05e60c8c81583b9080e0ec401c43038c42000c04288911126223c4418c0118062e644c18b13170207d4181443b8d1e1a4c36486c517aa068c2c18b3687f710e406d88ed183a3054369843b07020fea0e3c1c70a824f0a45ac883255a296c03045419302188444195190a821a0446a88d9116a3f4a4c0c62111062604a8c868129424ff446a4981a786071e4478a25038e0ddc7ad888f1122000c1949653010a1d5c3b2cbff16e64a845d247578fe23d6c0fd8328838f1884457875b144a000c0428891111e071c3f88f5b03ea07ec5ff80871cce545c5b985910c1e29da0fdc1f52c4e23ac349859116de4e44307956b11c229da0eeca391645071e5128328819f45e4abf40039122223c00181dd038e033c0fd83299ae22e220fdc1dd019e22444478003065207740678891111e000c0e38f5b24c24f0c310884d010a224c457948b28360d1c68d8ae30d1e10cc8cf81fb11d62064742947f2a2e16d2194c7170f150c0e4e1920083bb2244447877103b9079e0748357064d077606b832f1122223c00180851126221444181dd06524f0cb22884d27fe188405a94ef091a4d641c0813520ee1934325868f0d4600440f38b1b0eae08c4158830323ca48dc3e0940f060b2604a034303923622bc182830304e5079e326843b11da50645ec84bd0ec9002e00581e6803b00745ab4aa9803a44ea54cc01d001647b254bc00b003a4682529c01d001633a2528c00b003a3cda055c00b003a02aa527c00b17811046005801d082106ce00e800b0365107e005801d083d20ee005801d1075287e005801d153111b6005846c877b00741de47d5803a1f524e7c01d0016273a50ac01d0016395a501c00b003a53aa23ac00b003a11d2155c00b003a0aaa04bc00b003a025a4f0c00b003a45622ecc01d0bb11536005801d0a99048e00e800b024525ae00e896a93bf002c00e92f692fb002c4be47e1803a1f824e9c00b268d19a600e86688273002c09c4213803a002c109449f803a002c24f49c9803a002c6f549c7801600747ac48cf8016233a4bfc00b003a45824b8c00b003a31ba4a6c00b1f2924fe00e800b22b900ae005801d005524de00e91409263002c7cf492d803a4172494c00b1fe9249e00e800b202d249600e800b1f25248e005801d205d247e00e800b1ec9243e005890e8013002c004490b8016242a488c00b1b91243600e800b1ef9241e005801d1efd23ee005890691ef002c62548f58016007461948c78016007449848b7803a002c496400580160074002485180160074493483d803a244240ac01d1251013600e804c8ebb00744924731803a248a2d3c01d1b6d11fe00e8f868743002c00e8d9686532244447800311060ca42e685cf26b20e8448d948a87432244447800311060ca42e685cf29de4d6450a826f1e1a40f2194c891111e188400141dd81ae22444478003109a4ffc310871726b2522c0ee8159100e4f0a0eec1591106176c96781dd014507ee44788910ee2220c9c280031b22004411f80cf109a07ec442888101aa38d49dd8ec123861ee42829231231620f405140cf9122223c001862127fe1dc44408329019e1c5c2ed84a72686271c54983a086532244447800327fe1dc4441862111022b8c83b92af27d23d0c79140859122224c447808517760ca42d380028653418444980851776036c5db881911222eb44478baf0652289454f8d750d261d7473d94011755021644988eb176e02144588891175a4184447888511061884398881510a2201c2198683176a2d7423f84bd0c1e173c36d8baf2aea05940af86930d921b3c7098fd50b023fdc7424851902a1cc444988eb176e02143108891110a220c4fc8e950fd61a0c58785cf02ca057c36486cf0b0221546fe8ae30d5e385c00d8fd51cee090a40ac85111261cc45c788eb176e02144488bad20c2220425e88150e3e1c8424684a7094a2a4c5bb876f07422ed440d8e27146e28f413f838d00721ea4433857509c2183c5ae47a991021c7c25384a507421c843108891111e22144418149116e4ab496785cf1f5e057c3d448b79126223c442826d04ce49541d784231bf10e86448888f1106220479787b90ee23d0c1d081dd1ac92056449885111d62edc042888113f222dc40a91071606018240ad06111262ec43b0808511d62edc4fc8891175a12f43988b8f10223d0c6c18a37035200e46c88814916f188444888851106220402e805b0d062c3c2e784ab20ee05940ac815f0036035461792a307621ea40ca86c890a3224c3988b8f11d62edc0428891175a41843ad87892bd22ec440acbaf003f55d400f43d191024d543a292ad0799007e00e800b0d2612f43698b7703a2)) (q (ReplayFast.packedGroup 6 0x94c00381a5254a103c3d489a9062a0c940fa8ea70a522d943038541097a10fc3c48a7710221472294c08503ea22440018ea71126223c06183fb200218546a485bb038a27dc9a18caf10190c963d496530ead0c560fa8ea70a52260455c8bf3172e2d9432d8699057a1854061803d234616ec070897113ed001e0d28b7d00062e040fd8b7511222dfc3498085057a094c00192a51122069475384bd0c0e0ffc9019163140a1b6c36f8b8d0c0e34046aa89cd0d26196c0d491a700de024c06280091216279c4ad800684a707ec00181a5010a22444478b9d18062fa45fb85ab00b22daa0fdc0891122000c0d28ea7010a224c4478885081e25ac12986071616281468081fb180630745c28b6b234e37ec05a803907b651da0fdc3150ede0694044888f0c9a1d6c20782530c0e22440018ea712d6224c5858a051a0207ec442888117022e3466c91a70b7202d424687fa862b069420782530c0e22440018ea712d6223c4498b0b141228ec5028d0103f60c545c68cd9278a298c2dc872f17050c560d28089081e094c303889100063a9c4b5888f11262c2c5028d011aaa28344d78a09147607ec0428e6d064a2d9c5b98b6d0cb60c542dc872f891a4932192c1f501d20d5c0f38325083a106c43d82c7059224dc8a4425392d607ec0d2840f00064a944488ea7010a223c55c8bf317ee2d945ff8b7f0cb618541ab803d0ede07d412995db116a071410d89791aee34042dc8fdf091a1cba129c76f0cb602244488003034a3a9c042825314262a1431888e7022e101c20a8c39007125ae0d2840f000622447538085111e564c043898116ca2dfc30a876f12d526063498c8112f70fec5b3496b9122000c447959301120ddc042888517e62d945bf8357007a07d447188df040227dc4bb91a71bbe086a100ccaf1882080245ac0891122000c0d28ea711264d0c7868bf51fe6583a397d24d17e9094e0fa803d06ae27ec4bd884b043608747598253055507ee448957f111e224400181a50652594c75380851eb61fc40fd83fb16e5103e44781a517d222440018ea70bce021218fc8f3020d0c0e47b85a68113224400181a51d4e0214447808917ee564c5f48bd916d6181c6ff8e0b297e00e45078e1a811306941818891010a000c75385e71126223c5bd8b7f17022d642078c810c0e1f5c70582e311da00e4044831f2c450c0e4488085034a000c753830307f62d844798b6f11da41022f3cb7d16c62f8c1fdc76f07f502261a980e9081e22ec349915b1bfe281450684e311da23cc43d82c71aee34044d78a850112355419388e70cb2197439783d10877304406d8c1487a3126c655870304b625aa181d64701b659120e3c8b70b4d06961e88303038e06943c486212c850f461e88303000602144488893111e179c3eb81f508762e5c5ad95a1097a55aa21dc891010a000c0d2830307a2224c0e380db0f52179c3eb87891ec20d1c952888f057a31944d389ab04fe28ec01c843b10191f5e5bf8c8116ea2d645a38e150fad1ea63b28b8c8bcf223c448808500060c0c1e88893038e105401c843b0e7e036c95285e7141a28fc3d4880d887e2dfcb348bf88f532e5c5cc8f3b16b51cfe43d887d057a2e5c5cc8b5b16ea49ec34987378ede476a2f3c085082a00e421d889307a20c0c44885e7173e1b6c75f45e79086071c0428415007210ec203889307a206943c48f61068e000c06d92a51122223c440843f16ca2dfc01e81f50ede086c10e81c505461cfc5658c9e887f568425e843f2542572c36d8b6c887f12f45ac8b8701d2183c36d8f6c88770c0c0e381a50f12000c447851d08664d0c54987a887a30c0c0e381a50f123d841a3800301b618840428891111e221460e8bf71806564c2c894bf1cde2dac5c280e90c1e00f48ad868b1bf628340cc803912a626bc03392e30222319c05a8407222e1cfa181c1a5038e18844418881255e20220d2c1c701b6223c0d28c1d1cde223c18181a5170a02145b5835711222fdc07480031806221421d9477016a183c01e83cda1b2456a0d2c1c7060622140d2837708760c246f281c5010a0f440fa862128361d6c44192af01b62244440831517ea2ffc5b286d3007a0d5c10d855912f225dc2468d77195e0f349028737101a39645fc443b8c42220c95781c70006224497f83ed00ce14e445a81a108b6546c3574315810a07d41bb8003254a224c44795a1097a0fec5b38b690d261b4c6a995cb191228dc51e8a3f058a35dc4b388430072179c3958315038a286c26e821a87f712f40fa80e90c1e0d5c74e9149141a21ec8c843d1838e0c0c31081a528361d6c44192af0006036c95280851122224c4478b7f170232045c18b592b421b4c30784bd23b652e464b881100720f445c341a5838e036c0d2808511220fec5fa8bd7087e2da21fdc085111e071c449800301b622441fd81c701b62244b2243fb8da6568425e8c4f251e28f44b38e9d15210c0e1fd86830cfe4ab40e380db00064a9431080851122223c4418303183a2fdc6068c032b2652fc5ce8b6b11da1644074834d17b20ad45c281d10c1e00f48ad8dfb0d1640645028039033202d44f491030ba239ec7a193548607071c06d8003254a0214447843b06061a4c2c8864d0a8256dc5ad8b75097a183c9594541857a15045b48b59097a1b4cae54541857a150436989e9140a) (ReplayFast.packedGroup 6 0xc42088f30fe22f542438c050daa22948a98d7321760ddc3028be51d4e3762452c31f090e30142ee8039160a2e0437e8c0117320afc8608e031466161c4d188a50c42187c75348a597021bf460081d1000622ac1a382f5016a5464805431f914a1fc437e8c01063e000c58090bb17ca126c6b9860522a63a9c5f98ce10eb62d9c1bb85dd170200b46018d390da646cc38689d696032294605831f0bba00e45c086fd18022e6460b82bf134e23ac6038b01133e31a45b38363161215545f24b098bba00e45c090f91eba40e2580c8a51816177401c8b810dfa30040e887ef1969229618f83b90bba00e45c086fd1802227408383f1153e2e6460281d1218228cc4d18d2d0fdf0d8c5b3431f863e559a2f6c373000600b4ad48efa8bbb2c24605955716121fc42f683df25c60ee43f78b990bba2e0437e8c0100062c0445284571626441c795878718062c54159820900862eba58ac6d3140f0d2c5034b1397021bf4600800310b6334c4578b6717ca187ca3a83ce914b1fa42c18b0d17021bf46008b9903a221b458a88711e86068467a8467114a019c5954b01a5c61fa42128423089a3d0c58e45ed8fde2e645c086fd18022c4c58b8baf16021f042f684070692300c7ae8c488bdb2c246058b172aae2c4c2ee8b011d2a068ca6287eb000647ec23282a310c217b44398c0296032c2460587ef2aae2c4c2ee86fd16322c845808423047e1112590cb091816555c58985dd1e8620a421281a11806119415185ec96031bf42ee87ef16262c246058b172aae2c6458e82a30bda300c7ae8b008bdb1fbc5cc8b81162e2ebc1a582bd161a1bf460081d1160a1b4c0fa821712f235dc7d489e914362f942c3848d0c4217b258ec86d0b02160c85e80109633017c15a8239232a500a58bcb09181620d4aab4b158f0e20a4434483580060dd469e8421106a4cba589cb090fe11fbe37e8b091816555c21bc2d100060ddc1ed8f0d217610da2eecb090dfa000cacf87ef17320b445898bd506ee0f6c85d91531ae60c2c7538605016a1772589cb0911da302a3f7cb09180a302caab86fd18022c246058b810fde301c58692911466268c5148caf00062c446018e6d12062ebc0f5837500852c465c086fd180207447ae8be516ce0d8cb32863c961b2e0437e877b18011fbe3f78b0997021bf46008003113a041c50780f50fea2e645f28c0503a2430451989a311e62f544698421175e4cd45b34b05865e4a943fa8f4696031bf48cc44f7a3aa13dc74144c5890213124afca9324a50c7e5ea889d063d1bf637e8bd5113a257c18f8c0a92bf1bf4aab481991ee094a37ec0031602301c3c48b6719c22e6421c86fd12be300c5c0889d10324a8467d8bf29603000c44e881921762e64420895f18062e045808baf057a0d2c5828039082a2c22582cb9900062e045b3836312be300c5808baf03ea227440c92a10c422fcc99d80ad21fe129406e81611ad649f46024b01913a43e440ccc091032300c4afc7850c7e1cb44af8cc3068e18145804819981220648a980031d4a0ddcaf88b670e522e047538bf307f62ebc167931d1f424a0ca438c870fe120665cc8c0900062e043b7872917ca10e45b3900b06c600f430a8b051d4e2fcc25e92a1175e1bf41ba8c0710322c340218d3d03d603747d3873a961b301c01c9033153e1fc2582cb9918122e045b38363160a2e6401c82bf1702443c67e8baf0f1210546038b098aee429c3f84b0598120fac67e87890fe1131626294f696032e645d782bd16ce1e143738b810006334c67e900b16261d5401e81eb23452bde1688af695fb1b9ca7c87208e8f0d5c632414b9fda1eec3a38d1880ef052c03b4af98ffa23720d9c227044a06ca57ad28300e52bce20a857689ef542c87f402180422dca16cc2d909ed2bc606880f71f412bb629f90c520dd2ba600186e908661edc44694f7295236242b785fe95cb000c16882411c6d2b8600180f48aef15dc6264add80061a043108cd329424bc446a4ad985a61bcc4464abf80e6173a55cc6ef10661efa556c07d00f22982548c229138d1dfe3bf8b7a94ef1dcc5b74a39912e04ec2cd820300c92896001862106a1270e3b78bf68eff1dfc5ee49818006229a4bdc0d1066602ca4b5c05b267e099c64f45498aa21524274495b927a1d7249bc8970ea122d6a7e93aa912712cc517489181a6396cae18060911f221c974813a901b037481547fb943220c492e80108f53129c2a24767832636223abc6f70f791cbe30d8bfe8b5704dc8f0407580d201d22a0cc1d2a2e147a294d1e52ae501d603a8c20881f1674252816126b10fce8d681370ca50c5619c893484a71f443e785a6846f3d245c595cf177107ee9268c22834b08dc030408991f6231a042cb970b222e62003cec517d1000e4478089000e35d454f8e7b065e036c4488003034a3a9c0428893110a07ec32b8e9907e6235c3e0826f2bf613ac91d82bd12ba24cc688896714761d9c8bf82530936030c2df42539aba1dcc8bf41fb911e02240038d75153e39ec06d8069065e224400181a51d4e021444988d911aa487448e83b90f8200e4742957d082a21fc92c8a371346564c77990ef27161d847358d5c800f224400181a51d4e02140fd8253000e103c3d4843f057a1dbc18a865b12f62fca21fcb9707f62d6a18ac88f11262244042800303f6))) (q (q (ReplayFast.packedGroup 6 0x1dec1ae8c230e7228cc4d190b916e50d760fd8c1503ba2e343bd835318ea011401c8ba5057e0e145f8958f22ea1bbc2718be128a20d741dd8adf2382267c4da8c69072623cc7db8221184e1f0461a44e383f6077417d8353221e455a1a9c1dd070a0bec4598c2706a6454c954435383ba0e1417d88b3184e0dcc16781fb17e2563c60a8bff28a6181c7988ae7016a16f44fe8c6923b2308c3778c9085f707ec60a8b8d0ef60d4c3028bbb03ba2fc4ac78b7306ae00f48528ba50c3e2ffca298df501d20fec67784b5178e3074060802d09c6041c043915b05f628145048d011a8e513432c802b086e0082271c1dd17e22dcc5dd8b8d06ae0d4c30f94530c0a07ecac7803d17fe03a45e380c107f630746778c15214a2e948ba8ad5008a252401c947f05f610e4162902b1be61a744d689291ace25840cf811287a33054611917d215e1ce21a9cbbb03f607745f8958f182a2dcc30a84e317c221bc1a98817183a0e143698761020e162c1e882c9171a00f40fa85590e6e067401586590b7235b44fe85272c091cde78984b713aa32bc94743d183f607745f8958f0c2a2a641c281070b16305460e87610da60d4c8ba8ad50e6e27a4b0789350182269c32c8a291a1e1d1c0fb83d0953307745f880c3057a1cda40bcbbb16e6138c40b8ba5129300b49e1481797762dcc0ee8bf103f630543b2d0a517191cde0ee917517e207ec60a8c1d070a1b4c083858b21a5138e0fd8c1503ba2fc40018d73171a42945d241dd8eca077440b8a9883bb07ec54c861d12921cdc3b284f7161219fc83784b3000622ac4378c1d182a1d845dd86d316e62e341ab81f515d2138c1628bcf225e4a3ca038a3f03ba26bc3478f97064d2c2657690cc95d325245dd8765183a07d45b98357153213dc0fd8c150da62f84687867f135641bc51d84b3251d2a664a48bbb03f630543b28c1d0da62dcc5ff8b8d218e0fea4a4c1fb182a1d9460e86d30e6e21045b98ad5129256a45d28c7519722e3401e8a9917fe545c3078d79091a124424c93ff020e021c2c8893f1c26476c4ea82c105862094274891120cd2a6639b8b8d03f630543b290f917c256a463a8ba50c4230742cd933b091a2c6c50d8a2b1466268c56f9473179d2526001832f277a4a9416b8c6b1b2216746ce93f3258e3d0c8268e95047204dc3dd8ceb0a1600423b8c97f0b4d1d967ae873796e607ec60a8ad50006309c9e1862121f242ec66988ab17762e943ad8347057a2e3463a873717fe03a401e860f203202d405b80bf109a041c952859122b628145048a0d1aee0c744f48d4712a6233c10f87d515311cde0fd80a48b5b01344fa45258da63bdc1aa451da55a1752271cbe1171a2eec60e81f503f630545d28dbd1c3d11063be8e7083f71d942718765278625245ff8bf10c0e07ec37387850eca2f84001802d174a2dcc28e8b8d0eaa2d0c2468d4d1402254c22080ca8a3b07ec31f834716e600b45d28bf10dce1e143b28be112922ffc001851d008a00e41dd82bf226e123486d451d83f600b44a48bff17e2181c8ba86e70f0a1d9400181070b5a1d541018b4314ba123423c8d4d1ed627dc40893d083f71d945f0894903f61dc451294532c4507ee3b281fb09c728949e141fb8e6e1d940fd9451277a252460e951717fe2fc41c28607020e149427193c3150a1e2428e88112b111cde60e894917fe308ca0386db0ee22894a29838516e62e3404387368ee31d949e141fb8eca000c0fd8605161107ee4a48bff0ee2041c2c88c1d2a2e1d942928a05278634043c48a25171a485c3b78d4d1e2a07ea3b8c003070a4ffc3b8859d094a31ac63d85aa8ecb2ba460e89491622000c3b28789162e2fc487c90bb064a2eea58bcae90eca1e247338c1d171a1dbc4a4951716224a940438bff07fe28242718a3b150a239c39d840703d607d45dd8375163e0cec5b98ba5007a030c1b180dd1f911d960018b8d15d230744a48ce119861d945dd4ae992922ffc00187850dce2c5c5dd8b8d19a633845f88ba50eaa26a45b995a5057a2ba258bc78519852c46588871780061c5c6694b1192922ffc0018bf1070a011430387850dce33845c688a919862e943aa8b73068e2eec7428ae983d603a4b274949800655b430f872d0c3e000c8368b73171a00f460e8b1117e2185430f8ba506c6030c57480dd0222252462093c313ba54045dd4ae980062c445f8861f070a041c2c580ad183a45d42ff890127862774574914e9627185468185bc9623000c30e93c322a6334c87c8ecf0f0a17cc38790ff1b1203ec71b4b0d8d32239a0fdc48d03f52c261a893c2960b143c3dd4295852a4c320dac1b504112c06375847b0e3d0b4e1698b528ff31fe489648a581b23c5a44ec49b1a163f5a257d4e1095e347c9428462901702f406283028fe3222c44393d3097a20446a987b903d6202a2eec8870b9d083e1079299105a1ee218fc815132d041e586889d0fe2041c60595570fe2301c18f8b050dfa300400188a517ca17745cc91531ae60ddc0168ea70c0a300c3698dd88bbb1fc44528be5180e2e0437e8c010bba300c588899f16ce31a43f7c3630aa917762ee8039113a1fc40838c0b078e0afc5c086fd180222945f287ef2011229644e81071816301c2ee803917021bf460080031eba42ec87c8c0317322ebc1e38b148fe30c7c58286fd1802) (ReplayFast.packedGroup 6 0xc2043c2fd000603d404f80871d4d027e17e8107299e1f043fa832f000603d41f58a0f01b6029404f8ba1173e2e6c3b98ca4813f283c1f5800301ea1fd419780a505fa041ca6787c1013e036c65d82da813f0bf408383eb013e021c5fa42db994a06fe5b683cf170d02965f38bd106d22e5204fcbd716d2487432b8058810f036c3fa8069065e0fac507800319ba187c056878b11563c641bc88d30be6101c211931b074900ee01080db000600e445e809f153e0b6c0348107007606fc1a98cdd0c3e443c056875b11563a141a38d7517362da45608bb1014a2e0c20a8be729e256d401e83a501860f4425980dd01c22c4c2fe848f092e1a3c4738a85010e267450a933487a30c8c6f08110874b187c001953f0bfe1a3c06e8e2b11cd0d4e0108039013e00ec0df82db020e2a7c06d800306a621f42c88ea717ea334c87c878507490d4e0108039013e00ec0df82db020e0d4c6ba8b9b16d22fd45d8834d29ce03a43078f40874b2e5c5fc8bfb175a2dfc5fb898315e50e46001878519a619121a9c0210072027c01d8d7521f200844ee8605037e0b6c08380db153e01a445e8b9b16d210ec5608bf521de303c5f382bf01862e0c01e83631f92038c1a982f51f023f1c1e886e1142a19643e384f121aa14ba1a9c8bd133226844d18cf7021255c4688855d11ce177c371846d124506fe16d8107153e036c00190bb1ae633848a983770c0a1d6c75381bf17ea303c1a98f15007e0e4460641bf86ee000c6b980db037e1afc0d18d1d29b10d4e3028bb116d22fd48778dfb170500ee16d8107153e00e406d80030df600ec85d8d7319c2454c1bb83f10c0a1d6c75383a506a60aec16284eb190e2eacb2881c5016a22721d2c00322a633846b983770df6036c01f878b072306fc79886bf245e53621a9c75b0c0a1bec01c88bd06a63f446ec8be286a71d6c30280db00d200e445e86931026451c36a87c313d224cc92c82fb1506291c30080270716552201dc00301ea00ea17dc6fb117a446c92c84152ca100ee37d82db020e036c54f8069007222f417d8bed172a2fac01d8773057e1b541b48ea7221e1804a338705145233dc1a988e686d32a7c5f580db17da380c5be42fb85b6041c54f88bd01b6162c17d8b5b16da2dbcaa48a77057e4dc217dc2db020e162c37d80db153e01a445e800319760da466e910f0f1650cc17d90a513290da637d8cbb0b1622f46a782fb057e0f3c5c387c319490bee30a858b0df62a945cf90032bce200c652958514520b3406083a4813f00e45b0809f0b42035c2188dc717ae28745e883b91726030c15f853b16f60bcc67f8554813f2d8401c80db020e027ca1b8bdb06d22f5c1fc877f16f632b45e886150ab21ebc5d4949d05f61e1467e839117a5156669992170c3e3e6c78a8bd2871722f43d187a509e613d42788227045208941c5893513ee1504398865d2595150645e892311ea1a6492c438b917a0b341c5891111ce1a6447a452f8cb2125c2bc84f10a5d0e9664689350f461e9416584f509e20e921b4d43717b6036c034810716c22ac45ee88bd0df61dcc3e186d506d232b45e892bd0c2a561451480b9018232347e18c9909ea13c411483a5844a0c0a1b4d43717b61b5437d80db16c222f4052862117a634cc2c886930c1e379c5d4409f820e2d8406d8bdd00062e4c1b4806917b6027c2a087730f861b5427183a48a8352845eb43d18d260afc45e9571240649644fb84b91002247a04fcb6107720f445eb809f15ba2f4204fcbd700722e4c15f8ab1117a162c30a8527133233dc084924b0db61b843718bd91f3618fc67e834717a6027c3498dd51222248c4734527a0d22dea1e8cb9316c2036c5ee87730f861b541e884e38b1607f21e8c003074b03d45e8436997262d842438e9715c243246568bd117ae0f3c5bd435d91f6261a1a9cc8d126a18ac7e142fb97b62f745d48bd916f60b142bb41fb82620ec20eec49d0cb237da043ca83139a2a144fd865d0b760514318402183ba2fc41a981070b1607ec46181dd17e22dcc30a8353020e162c17d81fb2b1e305456a8373074a22cc6138cbb171a00f404381c506ba443c5f0802106d206744bc8d771a021c347eb91710b7a1b643ea80b911ed0d7617d835d074a07ec37781dd20a9021e17d82cf074a2e340fd88b3197607741a98107184e0dcc5f88b730c2a162cac79175000624bca16943d241202d40b2955f040a352c2de8b13080e27dc4fe84b319ee288c6da8fbd010e211c47343a586a6041c0ee8bf116e6185460e82fb03f630543b083732b1e162c369870d140a0234ae98bfe86bb07745f88353020e162c17d81fb182a000c1ae8bcf05ae0f4460e8b73118618541b9857d291e3bec1f183a503c90f460ee8bf106a6041c2c581fb11860d745e7835305f6000c2be88b327810d765c682fb03f630543bd835d038a31d41678373061a02d41e88bff0c1207ec8be81dd17e20d4c083858b05f6563c60a88b3277e2dcc30a8da887a307ec8be8c2303ba2fc41a981070b160bec60a86071e2a561460e88b3277d0d760fd8c150ef60d4c61181dd17e2041c2c582fb2b1e1ce45148a31195e34441ae82bb057e2e941b995d317fe15043039053294a16f21aec1fb182a1dec0ee8bf106a6041c2c5917507a10d4e0ee8bf103f63054022803906a62e9415f8b8d18ea)) (q (ReplayFast.packedGroup 6 0x2945cb8bf716fe2fe45d695db0db6270c61640a5a8ea1a4c5858a051412340451d91a701ae029463e8b9c814b12f405240d7973e030c5b640a5920a29643b7873f16ed01fe2d7838528ea589c9bc807e808f1e1402381fc80ff23ac0098c1f0b5e0e1496296532722325c083401391d623142d7917500061e4c00980a5020e162c32d807f01ae08349bc82fd1d4a2dbc56692c50652594cb13803d27221a4c046893f0216391c5028a0913aa02e424b848f139a28ec31781af0a9213e447d89e485fb08349bc801311da01fc2d780a5020e196c46293872c8a2f649268693097a1234723420d81ae004c001861f22a60d449c340d780fe16bc00980a5020e23ac17e878917424e1c5b792c50186185406b91a713ee04240469627015a443c10642fd802601fc21985af0dd2582a03fc5af0026029447688c50f0a18fc39683470c0a187c02381fd1a521e14374800306f21d5416b80490406317a023c003005a2b22009c79311d623142d79175000601fc15c8d7322a63384302875b05f600b43778b6f18220ca40099627275a126c08380470d264d3c72389f713fa12d425c89cb144618bc7de851b187e13e217dc2b922a6000c6b983770b5e0e1408394750cb60bec5b48c0d1706356487783fb0fa62ec405a82cf27f236ac16c42fb8572000c670878b05b716bc1c281070cb6454ca3a80031ae618141bb849b269e27dc4fe810918d20bec92382db16fd0bee083800317ee564c8ad8b0b01ba17b4167910085b7126c0018ce10eb635cc302915306ee23142d79175248e1b4cb078a1b1bb207141ed85ed1fe50ae647688eb118a16bc8ba938715622f5c5bd8b6105f600b424d877b007a0e145ec8cad165e1b4c6228d6d21a249140e287db13ae17b421e8f13175204fe00589f280ff16bc46288eb052201fc1c281070cb6162c32688ed22ea2aec09f8aa517262e6cadb8b5b16ea491c24d8615007a28846b69245221e1f6c4eb9433087a293c4f7413f918a23ac148807f0b5e0e14083858b1576196c4769175000604fca788b691706030c01e83632b3246344fb8a01007204244a9808d022228846ac80dd015a0b6c2ff85fd2a5224043538f43232e004209fc6d30b5e0e14083858b09360ae45b08b5903a2286c514893505760afc15e813f00710ae624d86d30b5e0e14083858b01860f3c30a8d1316f6434401c82bb057a04fe09f943285232e845b78c11065230dc061861503a20d8c43e8fa31ce901fe03f935a813f2bfc9b7407f91d6231404f837500fe2e845b78c11176e4294194407f813e0dd437785af00062314414878710e6441c3a7829500fe4a2c64a407f90521bbc1ba804500fd027e47685af00064e1c5c98bd716f61e1c43981d10ef607acaca8b6110fa3522009c385008a000c6b983770026027c14881a30d7212bca3b955f1921004e1f692ff07de51642828e65111a004c6eb8079276e0ae204fc3110612027ca7042fb8c2a2d8216dc88726c10b5601685ed059e06d4660873307810aa60b386ce81b31a9c258400f945a27ec4ce80d91f6a074414d80c306c616fc00782f91d1246741e989e08537074406c85af2a921dec7db85bf195645c43ee87db0db2202a149c49b0ef63c4203fc0030f0e32f430f829b26b61d3c3a8829322960aa400d8481040e01e4aa38ed300fe1af432842a98c3e17ac2669309198a16c422b845d27121b2a14dc6ef105221cc7d68b031fda492464a428380060d6a106c0030c3e0d443748433227213142d2420b8dce1e14001864483fb1b9c3c28cfd19860e4202ccbb100b22da20d8c1d126690676105820d05360a74794413f80060dd42108835067e0cf41ef83fd1d6a33ac10440d9804e008c2df40d7974217d41b18b88814b0e14373804501b22294a2a8f66813f47ac02d9234810f2d8c5b486d31ab900ee5998dfc806300c4479803a802746b437786a30d4a190c009403b810e00c401d8039081a22f401080db00062b345b78ba1286e01a406b8c1f020e027c5f6858b0c2a029466e861f0eb622ac6998347176e2e2401e819d027e10ec3c28c190db63f8a09fc2c50b1622f424d86d5194a0bec89587cd0f961a5c0f887310a81029606d8b6f0c2a035c083858b183e01a420688bd17f61a4c70588e7176e2a0c1b992170eb645ac608849b0daa1c3204fd43701ae036c00186810c423ab46998bfb0e262eda043c03b007200c401080db013e1bec2d086fd11e62b745b7835f159a0eec15f840d117a2fb486780870b16030c30a89991342341c67b8cc71a224e941c985bd023a047c31381b1091e239c488800905061e7c47a88250dc9027e01888f3006200ec01c83bb057e008406d8c1116de0d7c5708bed219e267c63485551711021e5f690cf0b16351201dc021141e00c421c80db010e00ec09f408781b6000c07a9438807700841f5803b0062021c479843a810f0bf4083858b299e1f043fa80db20460f3c0fe86d5170d00ee06d8cba8063008406d80030076283c3fa94cf05fa0fac07a87c1020e00c41548bdd16c22e4c5ed8bd70ee6021c5e8403185fa041ca6787c10fea0fac00180f5141e036c04f803110fa0af47558b9316b62e7c5ca88030936487430a8a310cae387204fcbb7176a2e3c5d88b5d17561dcc043c6d509c500c6a678a0f01b6000c043834705aa22ac1f0921d0d7e) (q (ReplayFast.packedGroup 6 0x2b8c5d78291003e2eb2148cb0909ed09fe13d8bbb036223ac5128bb684f7231401841c183822edc10ac8eb0061083616180e3016e40620e0c0db1776003c7ae8baa837f03645d441b1975606be007803082f702d42ea4173859e47e2086cccb1299042e30987c10fce1fdc6028c010eee1b54718889e81cf0dbc7e040d991da00c206bc2b5220502b615e8284814b13c432c862e810f0dc42c185811a0a2efa03fd62f1d3101669c3807f11da2f6455880130c4222c40018841144a2f5c4558f5f16f619340e88347007a021c052805917b60a9c40d8a2919ee32bc47393d3120a1a3c4498bd280b3188400188ab068e07443698a2511620b8c5718059020e00e413f82bf15d625e451b89990436015ca748cc7126a07bc48389b0814b00f43698ab10b0e166c2ce813b17a6041c34984bd0c1e294c64b8ed7127e2bac5ed8a09145200e41208a3b0fe1021e5bd86211ebe00f400188ab068e28945eb86d31082101c04385870b36167409d8bd3020e1a4c25e860f14a6476c64b8aeb10222f6c7948038810f02944708086814b2dec3108f5f007a000c4558347144a2f5c0e886d310820b8c56d87dd00b200e413f8417083225e451b821f00ae04e2043cb7b0c423d7c01e800311560d1c5128bd703a21b4c1898ab111620b8c4d28a29146228cc6578c8d1ace210c4d193d300ae41e439a94e9043e2bac8ce8bd3096612dc20f8039294e05ec0b98059020e04345ed80b7191e134447b84f10496169a03fc8ed17b2004c31088b117522dec9c38a2517ae19343698b1511960d2432388e10b0e149202cc00305ae3a3c02c862128e61c8c33f8683255a28ac74a82390ba240f41db83b5085a09a47a1848880b319b49ff884d0b3a31aca6640478c42000c33693ff0b3a103c2ed9213026d004e927800f918a16bc8ba88ed0026011c56d800f17ae2f6c36a849b16f60ae4149877b172628c46348d1114fa01fc1c2805880ff003c476804705722e4c5eb801317b62b6c5bd8293146234443e48c6914fa28cc4d1877b09361b549c388c50b5e45d43c388af068e2bac01c804500b3041c6568b2f223a16fc17588d0801f02b402388eb0b5e035c00780590b124eb46ac8b97005a0b6a02cc00f01ae18140568013008e2b6c47588c50b5e45d40018059020e196c03f808706ee33843ad80a5202230445c18b6917622fd49ad83fb18190296023801311d6307c9ad82fa810f2e6c5cf8b750ef6404203fc1070cb6003c0568013008e2b6c47585af118a330c03f82910f0e48ea03fccc306ea02b402385af00060b3c043807f05aa01f4213903f0782171a043cf310382100202cc5af070a01641ba8cc326b61d6c6088d4f183e126c36a82cf1e6252946d440598b5e011401c838506da01640168c111976307c9dc8bb680b3400c5ba8b5b171e3a144d484151be5003e06b80ad0026011c56d88eb118a16bc8ba82e319f20364510800f0cb623340838385008a1e1c9ad803919860d1c13f810b134e2da4a738bb0801f16bc05680d7008e0b8c06c8a2111d633e4302801315b623148ba800f14f623441e38039008a041c3498059057a0ba417580a52b320dd466189f713fa4d6c3ad810918d22aec654959680b316bc46291750026011c56d80ad01ae0b8c06c800f14f623441e38039008a041c4758cf90c0a01641ba8cc326b61d6c73d8087157501662d782e314422b6c02c869305c606fc07390d109aa480a06cc0470b5e21f47538c7101b1042e15f85af037e421c49a8d11145226647da81d120d2552438440d98b5e21e42c490cb1ab257345b2400f93f616bc510800f22622da206bc0ad0026011c56d88c50b5e45d40018d7301b2041c32d80d71cf6193491d89dd035d035e46288eb008e000c6b980d681b323144758047000635cc14885af197a0e12056c04711d616bc462861f22a602b41c280d7997a0a42056d1530c3e004c0238adb11d6041c2c5865b015a2e845cd8cbd15761dd45ad40ad820e196c2c59153015a187c009804715b623ac46285af22ea035c06c82910f0e22bc5778347041a042ca1982bd126a28a44fb89991f6a06c414d410b8b1616bc085420d918a23ac02391530522196c2c580ad002616bc001887b037e2e0ca788b69007a030c8c68e2f2b32341c01c819914020ee4a6289530022044406e9528837f1b540df41af8b1616bc073810ba9e22da475580c3126a27dcacc40e78b1616bca1982bd2239035e73d81070b16454c2d791750c9a2aec04382bd221e0296a198eaa810f162c2d78087126a030c51489f72b3253c44d28fb4808f004c47585af00062314023861f06a222ac453872d270e1e3c60f92c506ea0ddc3ad83850db62edc5d08329020e0d5415e858b14b228da023c01311da23142d791750006011c9c38ab117b659143c485890c0e22a45b08347014a1b9c0168b9301862dec1bc8755007a0c4c0f58b430406123452e9083178e33bc235847913ee27f450080e71ed633dc08489cb1a8e254c4088dd519aa035c1c08045020e2cbc34995890c5e439c20f84f1028609ec50a821481af011c4769387118a004c5ed964500062d84052802d17261e243738755168612348418a01134600e457d82bf0a4d029630385890b5e0e145ec810722ce3c52023c013118a16bc8ba8003008e0e14083947500fe0d44752901f0c0a) (ReplayFast.packedGroup 6 0x111431082df1d2a022c2e8415d81663ca409d80030ba6438470b40cf81660184a9784d481670dd400180b307520eac0c68e8f02ba04ec09b80a3025601240679015052e0a3461d86890efa2c1214bce170ba50a36067837501660eac00183a91d1e057409d8137014604ac0c6901527863a543dd877d0a1e373429a85d2819f000c05983a902ba38dc3688e8f026e041c09d8049025602a405183ab073e101c1ba801f1ade0ff4a3b92a5019e21141468e951c2e2c643dd94130ba50a3601091352afe0af42c8887f11d626bc5a38b6e819f35bc9528107080e204417e882b1ac2033cabf913511ce1644209415d800602cc1d48e8f0756412c37b859d211a017479782971ade0ff40ae8343106610ccb3d415d8006412c14b859d016642341d483fd02ba055c37b8e8f0756326c146855f09d50a5e05983ab0006412c2ce83a91d1e1bdc0c68375202a1102059c003052e02cc82586f704824c5c1d3839d232a47a421893bb1e0a14c47fe8011030e13aa1cec29701664c5c1d382410dee0e741ef92e3089e314c29e8ffd0d950e76059931718aa0e74aef81571e120a5c1d382410dee006c1ba877d0a1e39c455383430b0a13aa1d3c24100a2199a0b0cb330ba1040602c8b92816702cc1ba839d050502ce00181010166112c84b410187fa000c74786f50a120e9c3df82fd0aca188469540b386ea007c14b8d6f084a0ff409d839d00060b7c0b09139076a1b4437782390f5a1ed43d883e50166211408043e5a54a041c2039375290e01841f28563255a000c2a285c927ad0f966b083e5226a1bfc61e957e87cb15fcb00439d80060b44747839d07b651dc98b80a711f10e7614b8a0f00060dd41ce888702762b9498b91e507ca3ffc7fe9015030e138c33391e90a6213ae31086c689c73a549e1439d80060b4474783752096297c1fc88f901660644271901509d608e41ce8ab289d746bc3dd92bb23c9138e3da91af23ca14d429985d2852f0dd4001859d1b22412c271843509aa0a5c8d791e50a0a4a9a271c59d07fa49c42858675258e1954971823905fa0ed444495ae89ab0dd4141c621050510160b4840486eb0dd401844c5888e169a16ac6f705a912c616b91f886eb23b41ba90f90c4223146998b9300b212be7ae93c286eb09ec01088ed000609ec010800f17a20dd469e8043008a12c426284af236e33ac10484cda6b63b2a262c27b098a0082258c27b004212c4262c00f11da443c5e844b184f600840078beb008a041c7538be311da23ac5e88bed198627743ad87870c0a3c545f444af9c864132244cee100c111b615f811d1272571a17cc023004a0be2235c03917990c0e27a84f1060510ee16783411b563e82218c6f71b710c6e44b82d7011e47e437986f1063603dc8b68344883f396c38a9508881f1bac7754401858623ea1fcc2d100910e961ed82d115650da60c1846486cb0dc4167833c869352241208f0485b73abc75a818f02b6005a085c61919a1041e0858bd5020e23c4604410b874a042c16d834910aa215c3fe8d571a2e1a1c0d184650d960bf614f8195832a15c400842db85fa2e640838c0906ca30043bb82db18160fe460186d306d22e040e884010d022f946558c791c09100617e8b9906ca30045c081d107f2041c3c682db18160da4604877711ba4ca41dc83e10b062f0c4388d2d08b60c748768a670c0a227a1b4c2fd1732041c1b48c0887f30bf45cc810718120da40858829180a20c40d0950d06ca0b6c6058107181230043bb82fd17320fe446e932907720f848768bc30c0a2e0444f81d124350fe60838c090eee2af432b86811d322f9412486130936227c5338d771a023c1c6f489c886db3b9c994436585b635d4605410b82160d2616d8c0a8217042c6ba8c008217042c1a48c0703720d941fc836d0d76218c23243f986ca0d24603810b020e302417e8b9900fe23743e087e71aae30140d186d508c61b3c1a3860517020e46224877903a2374a1b2c349180e041c60482fd17320ee41f08d1717861a142c187fd10ce21b43ad845b17021b3c1b281d10c0a333a0dcc1b91a2e1a142c187fd0d96116c43641b983720db46ab88631d8d0db62c1927326522194a1041b980fe2374ac88d5680c708fc11c81b9002213fc94480628217041c60482fd1732042c1b4c3651701042e0838c0906d20e440858349180e21b43fb87fd1aae300468b81a306da2e02085c407020e30241fc8d05175e042c68b858322e5042e1a48c071b1e2f9417e8b99057a041c604810b0c2649cc46e875b0cae227c5338a651aee34046209311020e3024309878318022e040e88fde87fb108c8eb43f9820e30242c0917287230e440838c09074a2194431927306d10e461c883a58692301a1c8c455089a041c6048b8106da30041b4807f0fee23721b6c10718120bf45cc81d10ef223a4605807f11ba1b3c3e087e70c0a301422486d51ba50da64748c0a85fb041c60488e905f90d7e3ed873086b758549974353a7be067a17ec2fd0693041c4778c0885fb302c6bd8c0685f704ec69d827e85d7195c2a242dd9216259216dc10711d2302216ac2dd2b050ae6418927e854f109c232429b80ba186c456427f82762afa0e0d1dd00c106fe3b58e268363538438c401f806206fc00181c1176609fc4628c43036218844fc8bb111d62ddc3b190bb171e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6a45028107035e02b40468605134e0afc022800321f222ac00f8347082a42c43eb40ad802600e401881a9134e01145f190f916ca007c20a834d20f5028e00988bd00710226a38876726f501a63d281b30f45016608e8396808b004c01c80030062231400780d927862f447ae8a250c4201645ec8bd716f622ac5c986d3068e0dcc00f949d058a31946d289ab09ee28ec33f928f096641ba016c1ff1f0900a61a582bd1ad6427c05681ed0111004e03482e3002601143108029085e430a014c003005200c4034804519a61d6c1ba802d00260cbc00f810701462fdc5c28591016639ec56d8647181902ce01480a3000600c40228cd3118a1e247ad40a3820e000c0188069008a334c3ad8621005a004c1ba801f0146161c2c88b7f2bb614945fa87892c4d028e001802900d20114669875b06ea007c15e802d00260cbc0518e7b126628ec8888e6d2789028e0018029006201a40228cd3118a0dd400f82e3005a1e2419240458062003c0148375003e00b4022406980520dd40168013003e01a40518b9f173a1b6c75f8b7510fa10fa051c031001e00a41ba802d003e000c85d8045808a3a9c2f38be880d303640148375005a004c00f8bd317b62f6436d8b7b16c2369443e83fa808f06dc130402d808e036c010800f005a00a4059806917d22df45f38763014501a6059804701b60084476802d19f601a43ad80a317ad02ce02380db0042003c0148013060a01a4b3c40a3808e036c01088ed001e00a40098375003e028c5f58be916fa2f447369153146e3f2c5ca40a3808e036c01088ed002600b456d8841005239ec1978375003e0e0469a834700d22f6c5ec8b7b1cda07d451b8a3f16c235dc5218843007a1c1453c87a5043a072413b82ad130a3282034c047005a00a41ba8290808f011c9c38030808f187c13d8021001e3aa40168013004201a40148375003e000c2cd8cd3217644d43ad8f5b065223ac2928c10805b00b400180310c3e003c1a88eca805b1874016859b094a174458786eb00062ccc507880921764f0a016c02906ea011c01680fb00f6064c26792f4805b18742cd802c808f166c02394870c3a174416f80032a1e33ea023c61d0b3600a4016c00312a100a601680470f82028c014878500060dd47b384a519f61b9c57e8755155a081a051c0a3008e1f040098adb11ae0082051c0470f8200a400980a315b6008469b92de8147011c3e0802d0052000c37387851ece1c8425384a5231609b40f192e325be2bf42028e82808f00a47ae800301ea00b402381fd2785011e0238107002600a47ae800301ea00c4016832f06ea007c2e180a30eb623acb138329183e2e8437c8c10814700a43108980808f00a47ae800301ea004c2ce866d27fe011c78c8d430b56201435186f108f2246c743402d8052000c85d8a0f095d00a60d78031249e00a4a99802c8093264c848402d842a2fb2014c029141e00b4765802080530dd400f80451d4e2df40098beb065e2e5415e820b17ce1b543bd8e030c8e2fb401480db0041004e1ba80030092011405986e902061e14051801319c233f47bc40138092004c0184103809200c40078be9016601141ba801f1d9600c400780030f12337475385e6816700c40078049008a0dd40818be901663b2a0acc3fd211102ce377800310521e1c883874f01661d42081c031001e01249278031001e01245f38b7d0ec60dd4a9c8ab5003e10dc5ca9467057a0d2c58a8b6307aa0f4c01e810311b62d3c4bb80e5195e249459140b3852a4a2c3df40a38dde08fc8de916f00a9022e14a934107650126059804902763ad42ce8eaf02b6005c0c183a705b60df2024c04901660dd4001904b0116056416f913901461ec41d7815d255a0f74a97828282bb000c82581590116028c0ae913882b3022c05980031d1e1bd41d681590f7a11ec0af89eb2075057e04580031d1e0eb437a81590f7a11ec168862102c1056604580031d1e0e8c1d680b302b227ac2a18c3b1d2a0184135815f278621341b4801882bf02cc04580031d1e0eb40ac89eb02bd05660018e8f05a2022c0b385d302b22cca0b3c4a1094a062431085cf0006059a0c4c0490116016c0938f4307d2203a045c003009202cc1ba82971d1e0b4404587ab076609c40288c550312128425293eb101e214c1bc88a88313174c0b28b328117000c0598049052e3a3c04581891142128414680608313000c0598049052e022c0b3ce8f02bf0b44599408b8166012402e834302ca059c0af83b3047e022c2e4839d00224cb4001818919a50e762b885650d8d0d0e310929c852f0b7c6d09138851b222416f847b28d904062a18a5a819f1edc6178503161e0182045c621161d012602482df011611e40598f2902760d0c913408b819e08fc045804905a222240598f2906ea0fa40108207200a23b4080408b819e012416f82d101663ca411c813b1ade000c31092ad19a617342e78b33011630bc4308aca8093000c0598f2902763a3c71b8049051a0ec41a1862104fe17345158ae11e120a5c9af4343819e08e495642fd8b2257842f0429780061164455428d819e08e4956800301663ca471b8e8f0146057631085dc819f02cc7948003019e057474780a3076d057606780b305a20b7c599903d20d5033e0ae80cf0a8614d43dd40cf816605744f58f290276033c6b792e3075e) (ReplayFast.packedGroup 6 0xb2c4e345e783f606bc3e180fa866f0cdc301455b83f61f140d743198db620742ad409d939a22fc7b78a5905920c0c04e42b986320ae22f0c2bf2c59061644b86f3040606122efc589143d02ce43c80b288eb21ec23a40cf8dea033a298c7930a61027643e809c8337162cacc418183360602271c60b09c501162188044814b22fc05242ff910a0bfa219c89508650846353821087cb22541f245dd80b628422e3c6250d5d170e312868c802f189400b40198c4a006228ac6250a29144e31285128a1f189428745178c4a145a09ec6250279041e32981068b63192c08345ab8c9e041a099c133020d04de09b8106825b04b408345a98c72041a283c507020d169633a81068b4719e408345a18cfa041a2cfc641020d04a60948106825f04bc0834135826a041a2cec649020d140628081068b0b19ec083457f8d5a041a2bec6a5020d15e635181068aef1a8408345638ce6041a2afc671020d157633781068ab319b4083450b8a16041a2aac6ab020d13f627e81068a1b143408345058a0a041a2a1d1ad020d15062d181068a7b1674083453b8de2225400d84c9227d02ce43d80b289b7008c54b4123857e048a055c76f01551046460841089b3136426d42f985f2249a034c8bf00d1033e2cf80ce8a631bec39c452f8dce1d5204ec8770139149e00d8afc8a4b1dec8b24503a95a06ba0c0c695030113de2c88f14806b00d40ca44eb91822e42271c58f19dd135645e89ce899b22549a240a58b160292073c78101cd042e1b7810a895f226457844a18046202a242c8970ff511ee0688e3e80030004528444b8f023a6a220c025142910fe01389e0886f017c79644359f0a4c52219c6f1266501964418064885f0b5c7fc42118b360842209c6191c1110161b885c687e71b9c48443e9912e49721f2c6ef09090156377805483871bb40e143ada7b207f21d5d59b03290ea68e88194874f11e49bf4187830e4c3a1d1d54b04150e7e3288106873b19540834385a30e180a1bdc88911321bcc10286f106f50dfe37586ed01ed0df6068837b81ee0d12001c00326a50de6001901c846f000c11b431580060c5219cc00306710076001801c86ef000ca6843758006413a0bfc00302fd0dce0018c4686d3000c98143518006415a1a5c00325350d0e0019080865f000c8df432980064b02192c0031f9d0c160018a2685b7000c676429780063862148c003288d0a3600194c88507000c96d427b80061d3213bc003252d09ae0018f6284c3000c6c5421580060dfa105c003171507fe0018ad083fb000c5ef41fb800630820dbc00306f506ce0018bb8835f000c6124195800630a20c4c00317f9059e001862282c3000c5f7415f80062e8a0aec00316e10436001889a8207000c60d40fb8006304a07ac0030f21036e001878c81b3000c615409d8c5e18d40bc809c81ab04ec039827f2796174204fc09f0e9d02ce36b86d913bd02b608d85a6814723ec4c9406385860c0a00ac0152731012616f81fa808b1ee403187b6802b4a949de8015026a012416f813704821bdc02287bf12ea10c4628850b07fa538c21a404580064ef4022801480934ef400a81350092000c37a93811da201467a187448093000c9de8015025e18ec06a8e95270100569de804900a2347c286801480a301242d4850d28b2194a024d3bd05be01241da9317047246b4a2c8c6c8093000c9de80490e9a4b8c2828c9b0cde0fca024c003277a0b7c024850b0f660edc1fe874c80934ef402486550ca246b4120875700a24c5a024d3bd05be0124553945907e5012611c9129076a0a7c13887bd110e065432a4015aaaa15c437a823928da09c41d99151053e0052022c1351e864e0201cc003270100c674a8866804322ec31b401f8c2e16e42dd80c113c1004e0018ad1179a308408f811b0605003e162913d13b5001e0018bfd21f63802001c003008a001c85d8045000e0ddc00980390062454c0078be316c62df4010801f0c020b1475b8357064626b44b38d25099a2fa2010c031001e001c0228377099a008400382cf0062003c022800319c20ddc21d83c10f123b2a010c007059e01148a983771b561cca003c0310092003c7658007008a07f402480db0042003c003878716c62df401e8b9506c6004c01c81a912f2000c5f39467158a1dec10d899f03d631a4439873917d501260038f5d009102164d394e680930214001804919a6188458393fe810b02147ae8006810b01140428013007200c487c9627003e23ac38940858092170c0034049800e07f40224007800e0e140248a25000e0e14051866d0109028e5408006810b001c1c2859d0026173ca6685cc8093001c1c280030e2e1e2c6694007810a06bc00380ad17d1001e30f81af000602b410a8bed06a219340d78b63002600e40188b95035225e41e382bf008a041c21c80a300062fb41a8800717ce2df45629467007a0d8c58a8999043629cc00f893503de1f640868048815b00c430f8045002600e469a8cfb21f213dc1a3933b003e3a1433f8aed094a43fc20a945d01ba0c8c47589a703522e82042c1af020e01140098039015a2e5c5ca8b9d010a1a4c87c8b5b003e183c20a8dfb0fad02b601881af020e011400980390352281405685910d2602cc5f490f916d6183c58540b3820e06bc0568013007200c40d48a05011a569400980390062)) (q (ReplayFast.packedGroup 6 0x26d448a884b0ba2180c128815f099a05740818747041517460b08589031215dc2c388810ba215742d894550416189438f45d180c209b42e8460b8aee11ac20a819503f60e742d5855d02d24bfc12e840302be09b40d489a7146e0d3444085d1993e1206312820a869b180c06e815d069a0c8a12ec48120b509462358117136226d44ce90b702b904161b48085067211ac9f2802f02c206cc0fd87c1020a03ec1ba861d082a162c43f89b90f9a1f2c4628841087207fc128839b0726051c3988a8d11f90946462884108721e5c1284105820a0572128d2590d321a5c2e8410588d606cc1b484150f820214462861d0df6210419c93e5005e05840fd81ff020a046c124825d04a23a641c994d9136a057c4ce8e6a820b1f041b480850c1611ac0d98415005e0584462861d0b16210421c833927ca07ec296852b04160d5c3078a8513f624542df85b9020a0c8a307c357082a162c0ff88e70d321a5c47e8a8b151e22dc0f88f452256269c37086e31a02243c05c85be8c1720441bc878324e5174611388b7151623f208dc58b0c4e197408d85c5136a284c1cd879d0c6902161b480850bcd173e37184a08b8b162c7e689390dc61e6c3cc89c729e514764da8a850a390da61bb827b0f820da42af88d48813096c6dd851d0d2e1f2c45b965886d300bc0b0858b08d607f41b4815f077606cc204833927ca07ec10585c50b9e040c82881c51c46266466393952ae1173e36d96168b8b082c0b0858b08d607f41dd93e5036603ec1ba86768a3b0e541c9811d02361e5c11385a711ce1a5c45b436986ee35ec13d402f8f8200bc5698368873323b40fe418d891a38e2017c63f005e02162ad8d75032900be31f87c1005e02140c6805d00be160c33f92cf0d8a15142ed853d0ad2145a0c6c08503f61f0431f802f1c72040c36d81b3137e06543e7818d25c60ce41cc840f0e4a1c9c376862d290e05741059363190a06221ccc26d231614720c6c1b302ba38e408181fb031a06242cd85d1161e02d444890e502be4d8c15e834d0e4a1c7c0e2875b04160bd46588e6c831b38e4307818d042d02163e0863f005e38e40d981fb0c0a186c0c4815d010a54dc0ca87cf042e0e640c6d537032a161c43e85910b2616542ac85d3016a0634448815e831b03a41a6818d1342359c088803d0415063676e82f50882082a042c15d0c36062404285910c3a06540c6839990fa21e40ae861b031243cc0818297990a082a042c15d0c36062404290f3042f040c1fd820a810b057430d8189137e4b8c97f8085032900be31f81b303f61f0425389bf032a1f443e782170c3606240ae802f031b4b8c97f808588d6057c0d4834d010900be0d9815d0c3606242e484a7094a00bc7dd82970206057c950820a805f057430d81890b8a172430284a7036607fc38d818d056a082c0308357007a05040d1816b0e6225840a0871b036603a421c802f1eee05b4094819f0d15063607486051dfe21a44388e730d6e1b0c232846907fa0a7c1a3846b0022539c0c689ad1d7a0e7a10bc63f0f820e6425389bf0b9e040c00a84a5036607ec1bc802f04161dbc0fa8e6d147e28ec4d78a87042e1c3c305864300c209cc32085cb052e057c11b82bd18ca19262038645836e1182320c641034205741ab921908d608c458e801110b2546c362464383461a0c320c4650d92101c6d8460b856a21949568f3303461b3a10bc4a7094a1c8444386ed042e0ad4956914300c1085e4348df9053e0a642328273279d00be38a871b038a040c25384a5036607ec105876f03ea39b451f8843005e21a46fc829f08ca11840d192bf036d00be15182b5042e01841a3802f046d173e25286e70f063eec7bb81a10b9e1a0c95692bf056a06dc23445cf9eee068403c86c90d9e3f147bd885d26123be43a9439983f618fc25389bf032a1f3c3e88015036607fc3e083b925c611ac19c85cf0c1621e437086e30f361e644e38399136e263446486348b9f129c4df819525fe057c971846b03522a0c0fd853d0ab2173c8c58fbb020636ec34786c50b0240f4739839e8c17129c4df819525fe057c971846b035228dc4d38339077206cc0ff860b0d1e1a4c0c4859b0c8203742fe85fb112a12cc081928f041519060d982372055182e20a87cf0fa21824464860a8c7f1f0456983248c67225489f8d2101f2101229ac39d0b5614d4a3c407185be004425680710c6515fe29d8a710afe121231dc005003a279c6ed4639882a3a322b0d0f30f0618dc2b092e31f7618e4212842310623be4239930910cd18e63c1863705be3eec76c863705be1b9c4af83b102564afa2b0d2e31f761e0c3738421112e2ab42938047076604c4095883114c2018499e856112d518de37584a50e3d168629e946e8b0b16842c24633826e0eda313c04d149a1f8a312c75b0f0618921b5ce6111320dac257425f88420ebc021942908c23aec12f45858b0a0182312ce6d0205188e1138229003918862bf85550021187e0e8920714523e7230ec8d711aa161468b461586c60572305c8b910421e5c2f9902507320e4c08d891e8c1322e447392591506165c4d9839515220e4a300c33924b517d62d8948d020d17b61c9839b077a17b22f9c8b91042208c3ca8633023a046c0e345ed823a23d202cc8b90f2e01644bf45eb917e27342f584f50c5d17ae4e689e921ce) (ReplayFast.packedGroup 6 0x13c07e8d3c83174b8c21082d70162115c69e8e810326035e3c18f768163160c4aa886d2a361e0c41f4085a5c6160c1ee842105ae02a41228085037a0b641a2845901fa064c36540a985660a64436408587ba09147c281bd0d961164021401780061f049828325005e06540a2842105ae05740fd932f075e005c15a82b315263ae41228ebb0152097c1a2845d031646dc0088f8519cd005e0af842108ca068c0d0801700322a4c0588085110202a644b88990e42040c0c4875b0db61644969408588421184105834708ca06840d18199009e0214436858300c208c41d982a1003207ac19986bb10d215d43c181030db645141c28188810b01f416b922905320d141d980190151013e1059305032a108416b8b1d002220bc2b285711dfe040c10486c50eb60d1430280dd09ee00f40c481130c36252c0b08d01009d00be210837107b61cac23081e103be0acc1228af680071f040d9802f010a000c0c682511aea06542ad8145035a0f6c12980d70aba158c5d3822a81af057412984471eee082c08181f503f61dbc9d78a3d147e359c421821d0546255406b425384160f6c16881fb0eb61e0c2408103147e07d4421825300ba017c0ae803d06ae086c0e2830f2c2a557c8af421d807a0d5c10e42538f06094c0fd8481147a359c06b82b50566018422381a306d2004206bc20b05a2035c0ae83430332068c01e835700c204540f0951084a70b442ae856300c20ad40f09449155658548f5955f163a57042a1883f2a360e720d6c18d010a000c1288d75032a156c0a281b303f61f040af82bd046e06b42ae856325c6018415a822b0eb61e0c081820b03ea1924639422b9dfe21c41fe9420835b06cc0af8003031a02141288d75032a05140fd87d10ab622e41c0802f02c207fc3e0822b080e094c0ae8e6b133e28ec52384470a66068c2408f7702061b6c7fd85870b1206242bb85ab0b6206b4889866b0966180c4409455106d14ce223836900220acc239c1b708cd111e09a857d034216ac2a0835086d316042bc86ca84a706cc115841d0836101c0af818d04a235d40ca855b03f607fc1dc83d504a622dc2a38368873704d42be83b1111616aa1b4c323002206841aec1b708c50c8e1598644845702140c68251000635d40ca855b046e06cc0af814503f600bc0b088cb057a35d40ca87d10f8208ac735815c86431b842e7422b91720e040ff899f1332291c67b8c4111ce0c84191868f01ba06b449a86db02061e0c7bb8135034210940cb41ad8b0e21e42c7858d0b6213b43d3822b035a0d72128c18d000602143e083250abe4c120c6c085031a0c948e585e6831b02141cc83eb032902763c18472800702140018195013a0fac2f3409d810a000c8e58194808f53140084003805e05842c58085070206cc0fd81ff0f822b6c2ad87d10cb6082c001804704a6111c0c6825103423ddc04e425183f606cc01781610b161f4445f82511a023dbc0ae816103fe0aaa128c047000610e40fd87cf03fe1f4439889610ab606cc0178085070205842c58adb0cb6082c1298447031a1f040a282511eee05b40cf8425117e252c5028a8306d2062429d8f7b02ba0d0c1ab803d0196044c0af80dd1fe20e56098819686d3162c349860711ce375420d88b684a307ec0d983810b16196c10581ff013b040c0fa809d146e1dbc481418d83fe1e0c3128103013a28da023c003028a00bc0b081fb0fa206cc02381fb02061b6c105858b117e07fc3b78a351cda0b1c51b8d01055605720bcc15d02c20d0c7d840d7aac2440c6fc8b1d00222164a8d86ca808f05042ad800315b602143e087831eee068402380d700c1011e001855b15b61f0404287831eee10940d080791f7638e402384a327060b7c0c783b6828b156c56d81fb03fe1f0440883790f063ddc434886702da0ad42c1897f00c205041294105a262057a042c1fb020a06543e787d1067211ac9f2802f02c206cc0ff8415010a196c2e288cb0a3902160828195064a02141b4833908d64f9401781b303f609440bc81450dc21b8c3cd86e70f821e0c7bb857d03421f3c3e88161072a26d446489fb031a02d4250815f27e21c7c9c192ff00c2158c094816a831b05840c685be828b21fc4dc8145072b10544658392828b21fc4dc893513ee05840ff822911962324751834321a216ec2478145012a20620bcc25108d606cc20a81fb020a06543e787d106724f94017810306f21b6c8cd9259126a21fc46588c9146e2a0c4fb89b91d460e4c0bc8227072a175c10985570e7a07d4105439582c207fc0c4869b09aa1cc40a286070b750976094839e84a300bc0b08589031215dc43c858708d606cc20a8105032a0c94042836906724f940fd81ff0f820e541288881112a040c1bc860b0b6216ac27681170a6609740a08253126208a41cd8a490f4d097612e846a8a6714cc38f815d0eb6082c1ab863884bb105412e81fa8c1710542ae856304bb0184105825d0e8e057212ec9a7135606a451d815f0c4a4fc2128c589031215dc2c38251073a16ac2ae856300c2097415a86030bf2328c35e8d932b82438a128c589031215dc2c383390366094402e85630b62174612e909884a311ac20a81fb04a248cc0af8603099a040c1bc820b02ba0d5c3b78638872b05842c481890aee161c2358415032a4f940fd83b90c16045c0ad9233072a))) (q (q (ReplayFast.packedGroup 6 0x197c8824149846a000c3e08149030f109c2268df8829308d4001819311321f040a4886710d21604159845718b600420a4c7c1000616bc0c981b904120b8c105837903f622e4081823511320ee40a4818705660a744aa818b02ba4ca423580c306c6065415f82f30ede06a44cc81bd1506331c0bf9576830f06e40c9808500061f040088017030d08d60dc8193077216bc04280030f821d6c3c1820b02ba005c1a1803d27ca11ac0c38d0504120afc061836320d226846b3822b819604440b881bd84160afc834899f148e28ec0fd81030db606f42c5858f0b1a0c6440f83790c75082644c815f06e2021ca228365031a06d20c3c46b02ba07ec08186db041622641dc807d0b02564436586c5030e116422d806d10da48cc1bf85e90ad60e7c2c581bd1cba057a0dec0c306c617820dcc0850f820c9468b836d0b0606840c3845b037221c441880da832716bc04281930b020b6c3e0819300f606f40c4816900fe040c1bc8209024b3bfc15a820b024a0182104c5890eb6082c1778d5b146e157497192ff08d63d540af407f8b021f04417807f10ce1e0c19241bd83f60dd436d80d70205064e2d7808503f61f0405b86d106ea1b6c0818193035b05a43c18fbb0ff243aa0c9c7831eee05060d08350816f06240a08589016d05060c48085000607ec3e081610282064c1f8808725fe0c941a5867f21e6129c365820b0206223c0d0876f0ba613dc3a585aa832705840a0846b0f8206240af81930d024ab4192813d04da3eea0c9c15f02c2050423587c1000606240c99329064a04f43c188971f76149c13681e283272b4c9b44141a5c619fc00b413d86f2040c0ca81a9146e0bbc10540b78b5e062404280030f8202dc0af83f1010e4bfc1928195028a0b6c14681fb0aba14fc3498e39009e255443382b3107d02de2d78189077207ec3e080b708d64b8c1f08325032a0514105815d051a005c06183630cae157429f91310d26280402789a329da1c9a092c76f1ab6157205bc3b903f60afcab8899902ba41a4105408580061f0404283251c9a237474c86b50d6601fc15a85710163341423240859aea000c0ca80850eb61e0c08180b104161f0405b8899024a18141a1859b02821acc0c6813c8283000c2ed85cd01a2543a092c195010a1d6c3c18103041602c405b85770006057434787c10282063404386b302be0d8c092414180060654042875b0f06040c10580b1016e22642bb84270566057401e868f0f820d940af8363024a195c35a846502d204f40b085c30186162c2dd936914020b5c995413d8d6a2264213859b255a37742078c7b06f904960af8003113205140ae81fb0db61f3c3e881ff002e11ac1e381a9057e463451b860902c2241418c861b0b3612cc48f909b0bfe050487240b7828a000c213815d007a01e403e81fb0db61a3c3e081890b8e0d2c1779401062e393c51b81610aea03742ac818d002e0cec23583710352057a058c1fb1f0a06240588011015615e2058c0ab0af9021600181fb0f820214081881b00061f0405b8d0503f6065404281030db61f3c3e880150d1e07fc0588011056621c40ae80870d661aec0af801726ba1194235820b068e0ee40d4876f146e2a0c9d782ef120a0c644738189096e106448f857708fe02fc2cc85e0816f16042b88866816307ec081857d0d5206b2055c34b09ed02163738f77112e17c40d081931a5e27b432f8720809f1d6c3c18f75020500be46e819508d64f940fd81ff005e101c68285812b221b2c36288b500c2066422a860502be438c77f81a9105e1d6c4a58a371506040c9d789050416239c83c81f306c600f466a8175016e280a017c46b03f600bc027839f00a6004428881a108ca1b2c4328b0080a716042b59591271d013e46e8195009e00442c095910d8a22d4030860502be0ad487181a908c220bc51b83470206463410586db05de058430d8188809f21040d0846508c61b2c0cb820b06e2217419a80f90666057c93f8189035202ac081402f88d600bc0278011027a1604ac8404f91ba06540d0846508c61b2c36482b5068e0dc4432860500c2057c8c681a902c2281430d863703124c24092808d1b9e040a017c02f034204a4874402f80221604ac8806100a63b4c87185432b8216c200bc00303f61f0416b8421260a0c940ca87d10f9e051400b808507364cbc1d7812f005e018415a8231046a2c7400885430ae215ac2d8402f88420b5c04283af265e0e6c017815f260a065421c81fb00be160c054820b048a00440278ebb0af213f41a286c50b6217a48db4085805e057c982819508420b5c21c81fb25c6160c105804f010a0edc09a80b1236e15dc2a0818b0b62063427e80108163160c19f834508ae11640c680b10d95013e0ae8363108207fc44088971132040c0c4834b0db612f43b7803d05de28dc51e8a3f063a0e344219049091a1c940e2919d063e424200bc7c1260a06540018145064a07ec00b804f112e226408181ad83120d2c27b876f0415013e9718583260a00bc0af819502ba082c1b1804f031606347c286cb0d8a0664302861b02c200f40619526831b0acc14e886c83174b8c2c1842105ae010c1a2845921da17bc365404fa5c6160c0ae81fb03121644349804f0566520c4aa81030eb64832027c02f02be0574105836325c6160c0fd818b0d9606640d0845908b6) (ReplayFast.packedGroup 6 0x23142af8e9907d622fc124846b0d2610346bd815f07760afc08d8129014a1e6c50b89b90725016603f8161000a06242c48657002e07f400181fb03fe0c9407d83750abe3a643e587cd117e1a4c09491cb08d610342f582bf059a0b2c54188e70f2e208c41085f31426285c4fd89b9018e0e5c02c80ac818f16241df83bd0eba10fc47a893d0b7e06040634129917e24e450986310c5e045c3ca9259080e103423582d72251001603f81610cae005c0fe81fb03fe1f04002832501f6157c3e587cd117e472c6bd88d708d6057c1dc840d057e171428e41058ef64122002c07f00061f040428005020a1e0c71c8a711abd041600880f91d3220fc082886d0d7a3cfc2fd8483099d041613494a0800b000c00b855f03f622fc03c804302060de436d80790086040c13a86851d32157c32b81fd07d611ac206824902c2162c46286fb108207fc1a180b711ce1a5c34c8005149a1f8c290852b21a216e416682cb13fa280c23b801c816f05845428a8313f624e47aa85bb0576057c05a80b19fd65a12055c1c30429021600b827a80871b9c021407f802e013e340827a80871e0c242401780061f04042804302c2005c3408325032a01fc0558145009d02ae341867f116a1a0444c8d850c3617f40178f3f21ca035c832404f80fe010c0b08017255a0ad40018681064a1a0c2ac81fb0f8206241a585910d26013c058826d016e1b4464f407f8086058400b92ad056a000c2ac808503f61f042c0807f1dfe438c081875b0ade00bc0558188805f19fc34186811132361481440178086058404280030f82057400b81050252109c682844f08aa1604a9b886d064a20442b587a9005d04a602181610f822b4c08281a10086058404280030f820c9406b81291132186c51786c50bb616042674129825207ec3e08325020a068406b81030db6005c23580030312052400882b308c204f41b8815e8293062409481fb0f820c9408281a101ae040c36d804302c2005c235800300fa04f40af8371238e478c0da81df15ea0cea094c1fb0f820c9408281a101ae040c36d804302c2021422d81290d8a21c443686050c361d6c0c480b70ad613dc29e85b0825307ec3e08325020a068406b81030db6010c0b080850006160436180b70bb622642678a2e820b010c0b08085002e000c0fd87c10d961b241b680870b02186c19281951a0a051408280b70db6040c44b87831f76149c32f41058d961604682858302ba1194159802e8087021400187c10b5e010c08288dd032a052436586c9010e160c2c0860502be34142328463056a0acc1a380610022057400b835108d603e48c68129032d052602187c1020a237419285af010a000c0d181a102ba005c23580d7030e109c682845508a637e42c0886d0eb615ac1a1814902be0b3c18491091169061e2d7818702be021c10482da830f05740cc88dd032a06a44a581758196082a082c043020a2a840ba41799af6057a0bac1051d320ad42af858b0006195c021808503f6119447f84211a0a057c235858100fe057436681030186181436d95711e3902c64388eff0d8202c2082c657008616bc04280030f8200541928195020a01fc3c18f771a0a06842328463056a0d1c1b8816902ba057c0ba8189051a1a4c898918d13ee11ac4e582d721ce045c1d8417583421e0c07c8a7113da357c32f8726820b06541928043010a000c3e0810502ea05e44388df90d820a9a0bcc1750206195c2d782a3056a082c0b4876f02ba0d0c0bc815f06e23fc40c341758cae16bc3ad815d068605d415182b502d205e40af8371059e0c240ef8187a9120daa0bcc58b041600f40fd81030db6065400a80c306c605242358421234e38bc4fb89fd033224d46a38463043e0ba411a41758416057401e85af06861d6c44c81030cae07ec09280c306c60524235842108ca066435f8179022a161c748894e8293082c1b180c3007a065400a81a9078e252c11541259132057c1b882cf11fe0c240ef91e30d7e0282082c1fb02061b6c32b81890c0e0524092875b041605d4408885b05de28dc6808105084211ac27b81a90aba158c45a815e820b11840ae8371020905d687184f702d315742b180608293160c2c086c11a0a119410582b50ede052403041258206062430381fb0db621c443382b31022082c3b7883f024a052627b85628087021400187c1032605246d18325035a082c1bc81031b4600540ca83b90b5e1dbc0ae8343007a010c1ee83ed08d6057c0d481bd06c6252c541841902ea239a021c5af030e05a41a1815d0206082c3b783791b46065432b8899077207ec030855d037208d477d815f0806030c02191a703d627dc65793ae846b162c01e876f03fe0d1c1b8815f0186469c6838e2f13ee280416182c1195e254c40f8905022205c450141b98b5e0d0c0ae819511320ee40e28711037208d41a3837102be030c22191a6846b162c0308583113216bc11a8421089e100c366843b0bd2397211ac20b02ba00f42d783430412119c0618363033238ba0dcc2b308ae11340da83650086100a0c3c1691b4622640c3820905c606e403084030a7e583416b872708ae32fc19e41b99b4605a402f82b504da36144388eff0e4e1af49a441ad9b460c943e086e7035905260018193113216bc04287c1037208d40a486e7090a10a40d080f90d9634bc4f68a710b06)) (q (ReplayFast.packedGroup 6 0x98c5d88bab176a1b54a6a4263a7ca09dc4788bd117ae2e4c36a94da816722546bd855f0a8215dc1da85ab0ba23a5c57c408586ee02143f38d7b0166472c374838911aa3a5c74c855f04c607761368e410f7a2abc28740b386ee02146bd84011d0a527411b815b11e239fc1df8ab117a22f5c5e983ad17522e4c05995b9080502ce1bb87e710521bbc3dc8221065a01042c48a6714ca340418e89b313d2310408481dd1f8e0e4c3f983c301650cb62af81aa810b10ac1bb832d23964f94a4e87f702b623c413b8e7f17a22f4c5d48bd90db60b142c4808510364964349855e88570ddc196840d8fee1e0c37388a31c71100e0ad88f11cfe2f445eb8bd3075a2ea45ec82c50b1235ec3af89e9046e29fa200d1cb06ed0fde09a857d0b550cb60ad836b284e08dc478827717a20cb45eb8bd317522e4c2c487770daa0af461843f591761a5c2a8862e87e315042bb85f883770f9c1688e990376474a176cd771a0227a41768caa87d712843348fe887c315f400843bf917a3b7a1dec58b093a42121dac5770abe0e162a085b08377557cb0a9126818f150c063415b82b654ec1bb415b86ee1a0473e836b06ee472c0ad81fd02be03ec001846b06ea3654105415b95a60dac1bb8d5711e20d845eb8bdb0eee1b541b58b9323962ef415f93e50d0242541c2815b213a06ec5e9439b858210021cbc5670a1d0c6e08b8eb4811f023c3798899011e0c6c378842b085a03dc98d860284cf1414083816584ce04d47a1403b807630ec0b28740870b1a0446c8e4b15a50df6373946e86db174c83b810680773a7c01d415b8a7a05940ad8335866a174a1b5cd7b06ed0cfe25c86911da90cf644a8ad88677460c55c4335820e3ecc2d541938a0e064a199ce8f11f20c3a18fc50100e5085634d8214862f0de49e9810285b3080c16c413d803a1dbc83c41258366180423540b785d2004e3c980030cae157c34081610b16004c07d820b06520a4c5188d11068616e2009c01302063a643ff86850dce1e0c4e040a18526082a009c729016e07f440d86db0abe1a040b0858b1d32092432b88b90f26000c0ff8125127226d452287a309a213d48e5846b081a028411486990025049674c87ff299e3a6423582bf1226057a05bc8b90206206c3c980030db607fc0ae813d0cae157c34086851d32368c0b08343056a162c6b680fb239611ac10580b70ede0e2c6ad8a45031224e419c82bf024904f6ab2813d05760c5c6ab87fd07ea068c18f815f243a0ce447f808706e20accac88f3d1f0a0a9a18fc2bf01550c5ea6c930502be0afc235413d9aea03ec3b088b910361e4c00186db05d2363c0b08329223a490c7888189145215dc6468a5502790ba607d87611172206c3c980030db6580c88d8189091a0ca42cd91b08597235446c82710b6216ac63f95ba856f142c2d840fd80360b7c2108897040603f41a242b1800607ec07d816106523bbc14941578b02006c16f8f2b193609040ab83df0ad244cc36542a980363cac64d805d0a1d004e23581fb00061e9411387a303fe01a42798013077e41fc00e42a780c20c2c0b382a8853b15740b492ff056a1fac1408468853336bc2fa831084eb14143de4269808a30e20dec3db037a46f41fe8011026a38ca133c12f04a63cac09b42538a1a1bd43db42138aa6089c109420991121bd409b83b4831f06f428292a3020e16c40c7820884a308e4a3683fd0b3e4faa11ec50b07f906d628585dd23d206d211ad1bd0dde10c43db850b0a1a14141fe801125c601220dec6ef106606f2115c7b70e8a1414030421589721792104c011047a01520e1c0ed01d600720dec50b0f6d06e63738a18836b05a42a181ad8a16064e2bc85b0830f0f741ef92ce83030ff41d8417980e64abc0e1822f259d052647d89f2828b157c6ba8084827b161c2c585b08253195c8bd855e82372264a20811a805b22642ff83450bf600b4a4440038006156c0ca85e71aea0dda08dd661067d031e09b85aa810b235413d400380060212058c0d1111902b60088831208501fe1058005933607f2001c7c111aa005c00187c10cae00142c080850d02157c74c86850d0e05842c580ad105e01fc43680fb06ea09a4133820b01620624303852502f102c644b81610b1601f47c28ee30996460c28a94890866180c0ae91eb06660f3c188815e815b02142af868102c2162c74c81fb117200142c085470cae005c0fe87c102060de436d80ad0d32472c235840d01620ee41fb826902be21c415f8f550eb624e451b89b50e6a4e941c984b7023e188a058c7c111ae0212056c6db049207fc05080aba39611aa050c58b117210344738a83139a02942f5407f80fa20bc373878310d625ac15b404f8d260ffa002c017009e001435986b10d1e195c00b81fd000607ec0ff87c102c202b42bb88991f0a1aa445f858b2792021474c868504920ac4436881110620a6414e81030db604a415d833d014203ec3e5807e814302ac10a80a1016102b60fd8003002e07f4002868f018e22fc0b081890b12195c0ff85c702da021474c80ad049203ec1ba87cb0252472c235840d059a0b2c2f58a051506239c1468823104241c400e40c78abe031a03fd1cb08d610342f5925680b3017c02d85c2800b01fc0028059015a0212063c8ed032902b637d81610312162432b801703fa210400181fb03fe) (q (ReplayFast.packedGroup 6 0x9de477930084df09bc1a5423784ee008c11b829b91de498a11bc29b00461814340859b213a173405a848d03ba23bc11b8cbb18222edc60f8b8917421b540e8870719fe34fa14dc8ef2602008a0aac69322b63c3c473412982e224b485a4023800a35d401140d9869e1a4c20a82bd14ce299468089b3139a3dbc9ee8cf7188204240e380a511ce1fcc07589df10420f0c2084023800a2a7c8e788ef0046036460f86d511722fb456688c502522e846cd82c30b162dbc65d80c3113e299c6bb8d01063a37a471d8ac701ea40da094c00505964fd401f83710b1602d40e28373126a32ec51489f70e0a04a43e094d881eb0554334402391de03645668bed18222edc60f88b901ea08dc5d082bd0536163465d889f0936299c6bb8d01063a3c1c6f48e3b12622724250802302aa140a14dc29b182103d606c8bed0596162c00780f51795003e002800f24390b2e002855f12390b0e5f68ba1183e0a6e45c86d51976227c24d82ed14cd09de54f80048377162c77440eb81d6456a007c687000a43dc0dd800e81eb13ac5c440d9800a35d406c40e3807a042c088819f01c60b7206cc0d90d0203d484e8899007609bc138c61b0b36173414d8e2d0d8a1a9c6b18d5084df186c84e859b0d020014a6c803f01a60404822403b800a0844682861b0b363cfc008820511320d9434085cd213a00ec46a40f591de03d40ad8bfb174216440028681243a2f2c15f8d6f27ca307c60886d5126a299465d82259b36227a07ac0d902b600146b7868129b200fc137874301ea23bc60f8bfb09ee306207ac2cf000a0dc401f80f5030a079206cc681000a03642cd861b0b9a0894253829b1a3a4ca2112c0d9044a23bc5d080050d02487474282370b36186c2e6909d016a32ec01d889f11ba299c1dc8c62844b1a0406c859b0c36173424680051ade53643e08f3911de32ec6088c1f17121b543818c7908910366136822502b600146b78681243a4f9406c8e7b03ba08dc742889f14ce27a42c89184844b0894136cd750009098e4728e00844b056c0028681243a35bc0ee88ef1d0a08dc9f28c11183e2edc5e58bfb17421b5420a86930b224994ab8912b24b212cc53281eb10224ddc44f41dd800a1a0448e415b800a1a0490e8d6f0a7a18746ba909504e258c468b85f522d102deb1e87a48143162c68085bb0b7240344e688bf0142124c26d40a1917e162c68089cd201a16ec47d830312b242ca042cb3b0e09009e414802680ff07ac013c89524fd009636a87cd039e1c12011cde903b9004e0138023004a47dc552400f87ce235a002c15b06ee003c04281fd02c200143f380b71af603ec0af82630206100423583bf002601fc2c58dcb041501fe44c855f076a15dc2a088dd120216ac9f38602802735ec0af846b02061b4c0c485891eaa2814027832c800b02141bb81fb0026056c0b0807f0b16472c2358d7b02be082c00280a080ff0ddc8e5807e814339f407d407f810a11ac1bb81fb002609b4042837703f6004c73e80fb06ea35ec0af815b02c206242c4807e800b1b540024085810a184c1bb80a1010a02dc6bd822523960efc4788bd717b22ef45c983610ebe1b4cae282bf14ce3ea40e88b7a844b0ddc13180a0816f1f9c05b41f99bd238ec7e389310b4d05160e888bf0b161b5444f8a9b14ce0b041618d771a0238ec38381c7087d02860ad88f117a2184c47883770142472c3fb814502b62f442c5840d17b22f6c36d8d7b249629941b08d8083bb38ec2d341c78b161974a9641ab8af220fa08fc0c10b5902861bb80a12396056c1b588f117a22f6c5eb83610b161b549258a65008102862af826d239635ec9f2815b06c223c45bd8bd117b62f5c5c98bbd17a60eb415f8589153502160ad88f117a1003e1bb8085060a02843f3800f016f23540d5855e801f06cc6bd815f057a08dc3c9815b02c207f407d826302061b4c8e5846b077e0eec196858b210e24e443f8387001e3fec2368967136a268c0fc82910726013c696811f01e2437c4c48946816715f468a40a1810a0ddc0fd80131cfa02140fd815b02c20ddc050810308020ce4059818904ee162c05b40b38672004c2c482e88143021407d837503f60c140ad816103fa0ddc39484010672071c0c480b306ea07ec45c81610b1624d451480fb000602820e3c33908d622e40d9858913d224d443f895d134e26644dc898d038e35ec0af82370776370c70f8fc715be4e941c98a9d204e089c4b98958838f162419c846b117207fc3498125014a208441185ed044a1e841d080210cba04743b8408586ee02140e38277059606ae6bd87e723961ba41c488d503563a5c0ee8e9885970ddc04282cb04ee22ec6bd815b11e22f445eb8ba917b22e4c36994da85970ddc0e382638fce20a437787b9035706ac4958486838f0b2c1bb81c70f5e0214131827708024f94a4e815b11e22ac45e88bdb177a2f642c58d7b29420b146d3881b0db629649258b93077221fc49c912b150626647e3846d05e22a744dc8a4503f2102403441c7838e0b2e4788ba8838f098c73d808504ee10049f2949d02b60dac11b8e8511e22ac45e88bdb17ae2ef45c98bd90b1655c440d875f225628a44cc92591c7637a40fc8fc70d2e1a640e342778abe09b62a085770595098e200808504c60dda020c6130081098e20680b327ca056c6bd82371d0a) (ReplayFast.packedGroup 6 0x1421c88290dde16bc5ff860d0892299c5358a651aee0c746a3810922e204e45e78745255a095c43d912105ea0ee405a80c9011e3a540978f26819300140a8860d10f2375436c8ad50d26456c81088cf127626ec06483d91e6a0a9400042578c1a1124532810914d6351c5338d7707221c1c04c87c104ae023c10f84d71dad04e60028bff0c1a1124532810914d6351c533831d087221047d5809910f22dcc3068dd508963cd46648279027102662248a671aee0e44383852b013109c6474826b800a45f46118005174a09ec01c803f171a31d41d4826b2a820e42135c005171a1f2c3e68099017f104c5b94099800a2b5421c884114ce29ac5328a6d063a351c6b380992a8202fa11ac6931c4908963e0808f15b50776047826d0fd23a54211823f0605074e0028ad508720e6c4c98b73007a3cd412b909083971b1436484c90b06068c25590e50ba902fe00280bf16e6384401e814c828b01240084095a9f63e12025c00f009614ac29685210e0e47dc43c86d90dae42cc31a8959012a23ea05fc005017e2dca04cc00f063a35dc2d787e1102a1d7436a8997212245c401e839b0bb2026449a40bb834602ea099c2b3002103d60998196807f001401f8038811f20a411a403f868600fa020c3af27d622146c48eb0807f03d407d803f020605840af832904d60104047815c8083001408187610da606540ff88410082163c2c68225028a072c47d827103a60774331875c84e30f543328956828b3e8c6554041801e1d8436981452c1e06bc49a911b0082275c51b866314521f7405e80571956072c026426b8ec21b4c0b0826b10fa0b941738d0c84d7058443e826b0816082a135c161044b030c0ae41e9801e245a0eec58f126210fc2d385c11a1250220d7c3d50cca0314683404d809a169c4fa88f70af6124425b84e081eb03d4019c005006503d600280f5004505960978e9502c9056e1dc811e81eb005401f88e9000a4b34ac78613044a001460e86d30c26299c6bb831d028a597c6d681d316e600142c58ad5018626f481b852d01e9051600782ec81bf15dc2a085fc8083003c869403f807e05740b0815f0082023e1b1820a8083057c07d820b03a20f3c3f7887d2b9100fe0028033000a008c00a803f11d200145dd876516e500fe002803f06860054019804105861d0c44f8a6701be00140478bc503523052047cd77011e06a4a158b7916be21d41e740df90521bbc2588745291207a410182d4811f00145b987ef17190106002802311d2003c0028ad518462dccac7836701861ddc020814514ce2f3c68085bd0336161c2bb808e81770f7c18240b7800a09ea01fc03f02be05840c4858902ba030c07d828d152a082a03ac135088e44a40b4403f800a23a48ab402391d2305200ac00527b5003e00a8005800a35d400740138f02037a007c01303ba008c0ad8013286e01d465d82cb03f622fc1ba800301f607fc007816108d6162c01f8339024a24d449c911b016e1a6434b89f7148a1254114822700d20d0c00e865d017616ea01fc0130596008c0b0858b02b6003c2358005286e01d465d837503f6000c07d81ff007e07143828d411452057464683430715056e6bd80128047004c6bd80228027001400986811ade48749f282710416057c07d826b08d6074415f82bb035e056c8608e03145228cc2c88cf7191a268c0c4909b00ea3f0c05a8c990c560bdc1c188e68577363c0024271800a004c6c780228027001454f8013004603ec0b0815f19760dd401181af041607ec8608a29191a000c45c80751f863264276822104e216242c583b5031109c610590c11452380c3239571057606cc138846a8027001454f801283f3160468240ab85021192009c01301f60dd4196816102be07ec2c5820b0c3e02aa009c0130659051636a889f14ce35dc18e8f0703f23d5208fc3fd00220684231409983a21b546bb831d004a1c1c69682f509320f144ad8098802722ec161801317062e1c5ba8b7d16b21b542c5861701862a2438040138586472c0098c0f17d62e7c5e48b6d0ef2185c0e882bf113e31dc31e4013a3960b0c45d801316c62d6c5b48b5f057e0512009d1cb0586001421c801315822e6c5f38bc50e86037e15f80c30c2e162c649889f0cba19645338a6d063a3e2c6b382f5125a11044b0908f01be067c065401390821de416183430892299c5358d771a020c74511802500260dac5ca858b1bd2126c01e843d023e16f21b5c7790892299c6bb802514d6351c18e86d5000a10e40e883870e0e36fc24c836a870f1de42248a671aee00945358d47063a1b540028439118a0744383870508963cd424c849104f20ab42ec839b132505162c581d10ef21b542db814486ef1dbc27b43738db61db47a8889f0b32165c5358a65147633dc83c8735103e0c644888a0312462c321b5c815007a265c84842fd91760bf21b0c0fb02c20ca4a5142fd8d260bf21a7c1a10852119a196c0050c3a1ffc6ab858519c90c161fe8464860704bc9f542e9a3d612ba16ec4a502590ade371812285370d9c86e42779a0a046a128c6e904a2142c2ee4271800a10849a8426d8a821884136426f8b3625bc77a426d856e16ac09a8010846f15042d885ab120251a2044c88d0992022201dc9290e05008e1368023053608dc011826f0d0209dc84e8899007609c2161c38f0745))))) (q (q (q (ReplayFast.packedGroup 6 0x26c0c48591004606540af81a9140a25e407d820b03a2022c36c86d703dd026e011815f01f6065401f859b0c36084404d846b07fa082c0e880ad03660af4055800303f60dd49488a3313460bc41dc815d036e00f423082a3010902ae2cd861b042202b41fe80c9015646f47c28118815b0ff444a8f3f106200441bd82b32086081415084c91ad208ec07b409b807e084430d859b0bae008c0af80fb032a07fc15f81a9078e25e44d3820b03a22bac4cf899918d2331c902917103f602b40d9841520564864751828d013607b40f8811d1222243c4a1898b01e208b401e824b043d02b637788951e7e3414056801109923d4c15980d1068a4bac07b407d804600e40af80fb032a00fc081807d000607ec1bc820b03a24a445148a33195e32344d18903120a39b42018cb503d612cc0d9822108d6054418b818882a3108430d8899145e3e14157818b01f9010613283dd273e1ad4020411998b21b2436281a30342160c00892e300c208c402040fd876640f484d407d804603ec081803900520654475815f007e01f41058189097a164434981d10da606540ff815d069600f48ed893f06be294c106882514522754160919d205a37bc026408b857e2bac4d1836a80fb186c03e846b0192036c04781a10d52109405586c880fb186c2cd820b01f6040c3698195057e0f1c5038a7303661f0479f8098809701f44158b1c8053008c0af80fb032a07fc01f804b000607ec1ba808b0312046410581d1252228a45198c410212210c4d18cb508d603f40d984450b2616540ae834b01d2085401440fd8ab214f41fb889708420b5c07e815d007a086c0f58345236e0edc08395350b66160c29b80a88233008c04581890096000c0af80fb0206082c4d28a29195e0c5a045c03f02a208da025c03f0ab214f4011815f01f6065404581cb08d606a44bc8a050096040c08c820b03a22bac4cf8c690e0a45c443c86d903df06240ae834b007a3754664821b043e083413c801c823320a437781ad01f606543e087b90f6e082c11090bf15d626646638f572936105408b81b30b5615f4056404b804606540af846b078e0afc07d804b14e6082a025c02301f61b4c0ca815f08d606a451b8189098225e415f88eb087207fc10581d115d60b844cc8cc706ce164c2ca804b023224440f78920823306540af846b078e248c47a81190521012e5758999198e07443ed87dd035225e4025891f0b4e26447ab897d055a435a1c3c4211c410dce7f2838680ab1bbc29e855907ee06b48ff801107fa3c8411f80548397156411e40aba55a0ad41ee80aa82a3225401f861b0ab215dc1f881cb01bd022e30d859b0ab208dc2bb81510d9222542d585e30bf9015602a850d227101263778895265e022c3ac83e508664c6c1fe8048801f003c1b94361801e0d820aac00f02a9036600780d8824b003c5054059801e0492002c00500b1120e007863a88ff00142e14477801e3dba238c00f14690c56007831488db0014397445d801e469222cc0052a2d115e002851e806b001401a444f800a14c2226c00f1be505fe007817e888f003c41d4445801e191a221c00f15351106007912a833700140cd4435801e583a215c0052b1d10460029452881b003c9ee440b800a4942204c00522f9100e00784d088030014b2f4325800a0c921f3c00f21a10f660079602879f003c4e943ab800a0eaa1e2c00f1b810efe00294068073001401c4291801e0a421ddc00524710ed6002941c875b0014a3f43a9801e25c21d0c00519e50e4e00791c48723003c238438b801e439a1c4c00f1f990e1e00789328707003c49c436b801e21fa1b3c00f12690d8e00789e886bf003c709432d800a2b52182c00f0c610c0e007862e85ef001461142ed801e239a173c00517750656002819485cb00145d242cb800a2dca161c00517e10aee0028c1c854b00145ff428d801e0e4a13dc005182909c600787a484d7003c3d14267801e234212bc005171907760028bce82a3166c0ee816507fa15540a8404b8fba0d7a011c0050096008a11ec53d02ca077411e8106846f156430d80bf0aee1b2436281a30b02358c2678b330ba907760e9816525c64fac1d8823905be018428685a3020d074e2d287e904cd05ee0b283b12ae60ff431081518a160e7209cc621073904be4368b1d0b0608fc97184448193186c74a868303460f7c04a86c8817f186c2ac857707e2226411b409981b6023e7a1886710d21604099404b91d20014025803f174a307463a803904f623c4477826b017e023c06480050c36166c5e78b8d183a2b546bb831d134a286c3e0852b0bb20af45dd8f3f1e8610c421a80db1ee1023e0028c1d17fe023c5338098811f00145ff8c1d11de02fc4788b8d15aa35dc18e89a5143614ac2ec887d0c1a57145358a651476042404788df247102fe0028793171a02fc064ca67000a4d945b940bf800a2b546bb831d134a286c7d58d2d0a560f143f040a394d6104a04cc60d2b89023e36982ee8097001401188e9000a09c401f8ba518ea00141d48b8d0dde00e413d88411052023c30d8099179e1d1495681dd017e299c5358d77063a27346a3917100961c147db887b091a05ec17a404b800a10e456a81d30096176204cc0052a82001421c884115aa11245338a6b1aee0c746a391711f56026436c8b73007a51ac0519090811f) (ReplayFast.packedGroup 6 0xbcc0fe8999006a02a40d08cc70d9606cc7518583082a045c1a69491073d027e2a08f3f01be20340d9409b91da05040fe407f80e211ac01180330f0601fc2b188071eee02da03fc033106201c40ca815f0352269c01187830dce057403f81b307d2026c008407fa9ce486403f8188813706540af81a9134e008c3c186e70b0228642bc818929ce06cc44b8937013e1d3c101839f098e04b44b581e3193d01c601180330136014c05b40658f06220c2a1853d1afa1b9c441854300ca080c7bc405380e2014c07181a10afa109409a8075032e0b7c16b80fe81c71e0c41880f10346038a078c783106202ac071c80710ce21a42c18ba68157158c1ef804786d2011a029d0f30a7a1564029837d25c60fdc1fe8323002101c63c186e7112a15dc2a08a190afe01c409a83f70a6a158c41487e5045501c63c186e7057201c204dc015006602dc0118439006a026c474832d054a077417b80ab058610441d582cb04ae030c15f84130f02299c5328a6d19260c7420681091ace3b6c8188cc901c502ae16580ab0826095a055c0230596156429e82a50f061b9c5358a651a8e3104a7382e7112e14bc12b81eb0406112c0738f83038a0a8c2528c9f03464dd4096897b01e1026e01188e903ba02a41d6802301520b9c3c1809b05860d0c0558e0504ad02ae2a08577112a21045358a65144633dc620902b243203740f5860324fe12cc408883104ae0b2c176816d0f0200f40f8817d093d02a63c186e7143215dc0218d050afe068407c89ed01e9026e2bb88950ab2186c84d85f701be1b24a4381a31e9d00d63c18c610fca091c5618fba806702dc054803302c2040c0af80350046026c0fd801706f21b6c10580ab0312162425e860705de1dbc7288a3707b21a3c52182bd080606cc110838707ba4b8c0b381690b061b12055c09b002e07ec0b085770a820d0c0ae876f018600f4055894b146e0444736890301ba06cc0f582d7084222641a240ab81861b6c680831d1486100c135822109da16c432b856302d216ec40393e110fa2462019c015016e00cc47482ba8067008c01a809b015202ac01988e90166336c079410fab22201a04dc6e90fca05940da83fd01363ad47a1854307ee15741288168815700d405480230aee150401980ab068623a417b82cb04ae4d9401e876d14d629b451d8d67076a241414d88991cd102ae2a085770dd21f940b280ab2a6a15742d540f38ed6184c44f4035815200d423580b701e605840c4819502be06a4502810307fe1a3c4a583c7057e05740b389ff0cae1b240cc817481e706540af846b03522a0c1e382bf02c2040c2eb80f303f6005c1bc86db021e0bb40ae80c305e6267c4cc8a47198e09c4135817f0425043e0ca83c7057e07fc20b841902ba030c17985e1133e26644ce858d0b1e291c6638a7b090609c4135826709de08a4332812281e705842a085770bae008c0af846b032a06a451b894b078e0afc08181ff0df621043c986e90fca0d0c0a2815d01860bcc4cc89a1133a331c6888a7b05223d5c08b82210b561ee432b81691022341c2e08267049221e42c6849715521f7c0a18a4b022a043c4a083cf09be3acc07941458fca06540d48a37078e0afc081841711c2105420c81b301ee057432b80c31a0e082c43c858d0b1e1dbc02b813c823306cc20a8c65041500d60548119284e23a419682e505760b0c152841103ba11643b5889f14ce29ac5328d01063a26cc7aa8a23021242847e386dd0dbe0ffc4718145078619a42508034828b3f1c15f832d1a5a0fac126828c823302dc0a2801481ef22642a08577035a16c4480850d0c0603e408c80f6828b10e42a08577015223a419682bb058607743b58613113e299c5358a6514da0c745118c411ace3f1c12b8fab1fb60b9c44c82cb019600f414d80dd02e2180c0cf84b312c2412424b873082731f943748df120b102a605480b681670aec15283bf037e0bda054c023046e02a409c846b032a057c0818189035212f44eb8a3704161dbc48281fb0fca1ba410585590a7a05741a59049091a174c392903d152602cc2d54139804602a411b884111d20cb417282bb054a077422c876b0c1a227c5338a6b14ca0c7451182571f560b2c01e893f1b7e4124274869b0a4616b42bd40a9846e156429e83f700a6004415980bb07fa201c054810d242606dc2338461030e4b8c36186b9094e151428080c68153014c2ac853d07ee004415980bb08420b5c40381390b06129c054898f0ba504e69718061046210ba029c5590a7a16042bc95910b62201c27e805282333d0ca4b40f186d2341423340d18fca023a056cc6115263ee2055c54102ca02ac1ef92e304561414416813881571504055808b05661882055c54102ca022c98b85550c42083c1fe882d18b9026e0b28eb50f721edc1158253047e142c1ef8144811705941ce850d0a160b7c0c0407d8b460182014c5a30b4a0182011c029004603ec03bc77b041500a601480b6807f1d1424440298046057c07d8439007200a403e809b007e06cc10581d1057a06242c8869303fe05741a5803d01d2098c10682fd0d16406420e88cf00ed00fe0118039005201f4045846b013606242c8869302be00fc210820b015620a4794813b096102ae1a580fb03a206240ca800303f60dd49488373145228cc1608109108641c40f7408b8046)) (q (ReplayFast.packedGroup 6 0xb9a007c0b7004600143c181b90066003c016807903421aa4009816102ba0d0c0ca815f0cb64634061846b234e0ff44fd8a71015a29ec0178003036e056c13340138066001400a8023005a1aa40d08079001e1e0c0dc801307fa29c40568517005e06dc08f83df25c6160c9c18051100e0baa028c8e90586095c165858b0f02324a017c0f913da0e52009c023001e10e401a88e9065a077416182f70596004c12b402d801e1e0c0dc88950dce004469084ad2a8e0e9c7c1400f8f0606e444a86e721e6003c41880110086322c3a882b3051e06dc205400f8c36166c44a87830dce068435486c90bfa4ab405481911bb9001605b8033005a00140c485910d26040c0078023108212f40ae834b011a281450489cd1a8e288c51d802f02da1094105876f07f600f427b904900a606cc0fd848d0a920b5c37487e50e4a008418d895e805f040c0c4834b011a2824511815d097a1644105876f07f613dc82481b303f6123416b84210dd21f94038872509ca257a002c02d0206057c0ca800f0066008c420802f02c2196c0ae83430186469c4fb89fd140232bc4e58d471446254c03186e90fca3a4c0288f8502da0684212807f0d96082c002876f007a044406e8197022e049c1d0838b23e6018434b84ed2706014c8f484b3091604c2031c195234e27dc646858b020607fc0fd800306f21b6c0f4836704d60f4c1ea82c100c501464e5858b03fe065437487e500e23d0c2a3803f02ae01143db820b07be4cbc2768509019606cc8f9809102de0af41d4402f804600cc007802d0206057c0ff81950b36186c033818700a207ec00183790db6027c32b8683255a02f440382b50eb6019435a80b1146e120439a802f036502c612486db1a4e0c745218267080609ac1ea822109e213d4139875d0736071438d8f8d05e9027e30d859b030e019c62c85cd00220ff425382b301764e8c07e402d805a02da036c079113203e4216806c80a3186c2cd87e51e8601442188769259e033c9ba40518dd20142029c54d007a07cc13e873a805b0054019809f0872003c01980230df600b40b6806711d20b2c19682bb04ae0b0c9b280c30ed6162c5338a6d1926271418e8d670cba123c8188053019501fe21281a10b06401c971804508c654d40db40678d52068430d80670d923e3c881402d8872003c01980230df623a419682bb005a0b0c2c580f30c26299c5368d01063a359c0e382cb018627142478257019600f4818829b02e2014e0cf807f0736258a016c2bb0ed6175c96b846d030e00b402992ad05ee0ad4165806526ca1ad45358a3b076a2414017c4b3005d01c67a1801107fa0acc05d8807025d01962348465084206da016c5d725ae186c0c38c590bb635fc00883fd05be133c15984610176439401681b680a7186c37487e5012a03440388f431d261b144328b1c801f014c235819502be06a45028103001e00cc05881950352269c15f80c50206166c30d8f3f0231014e05b8015001e10e40b6803300461bec02982bf00ca23a419682bb0586162c3b580f30c260e4c53386df1a02071c165807f81e629b46b38a67063a030c4e2863d05e6125c12c8731102a25844b6819f0196075a032c8e9057601fc152846d25ae3cfc17382571fb60b2c4d78a6f26c9003e007846b016e00cc0af8065018b05840ca815d06864632032c03302be06540d48a0502060194058c18906960232032c0230066057c0ca81a9150628dc1e382bf0206019432b80bd0eb6082c03881fb00060de436d881f063224145208267096e0bb453d84190706166409e40718d06201c95686e91e86438c2c0801104661ee2032c61b0b3606541e382bf0206426c2e685db18b202d4253850f05e601944cf8999133a07ec0018379148e29ec36d957104d618a4133400f806601c432b88e905ca0aec0ee82bf0ed601fc152800f0586162c07986130726299c36e86df1a020c742dc85bb092e12847d58256801f008c019807111d20b9405b92ad0d06201c0ee82bf05760cb405e825701620ee416593650c3229946208fdb05ce03141df800f05ed031615a8f430502438c0fc84648163095c30d859b03ba0afc165936514ce299418e8c411a5a0bcc7ed81c5016a0b9c207862d113202c205ed2ad056a1a0c40380d10c6e21c44348eff1bf21b0435984cf053e00bc23940a98d06327a038c03300e2027e474809b85760a9403fc76b0c1a2cfc0464071816e005421c8033004623a419682bb03ba01c4161858b01e6184c5338a6d1a020c746b381c704ae0b2c06189c5007a042c24b8129053501c615d82bf065a166c30d85cd0bb63164253850f00ca0efc17b82cb0c32003c12b406580221ba43f294ae80a723a40ee4033804600cc038819500ca014c1cc406580e2057c0ca802300661e0c23582bf078e01fc0b680650cae15642b18161100e026c0c486071fd2162405e80c5016e065423583c7057e07fc01a801703f6099c53d8a7513f60e241c18cc700de0ada04dc169032a06a44d38895013e1af44768871056a07f2032c07f0afa01c40ca803302ba02a404d803300e206540af846b0352269c0ae807f01520624a7381b3004602dc44b80650afa1e0c37381a1085214bc36482031f06197c25285c908f6327a054c57d032a057c23581a9134e0f1c15f80230f061b9c44a8541013e186c0b080c311da) (ReplayFast.packedGroup 6 0x1437780cb0f72094c6f294e12892034c0d28072819f05cc00240cb8a7a1bbc02f85a5031d031644b82d88187001437393f0817b05a42be825c817706842be8350806f00dc20240b3800a1b9c0dc863281630f2c1334021804202da056c0050fca1ba412987b729c222342a19455231d008601c88e903ba0aec12b80b3058602c447480ad004202cc04e809a816723a40108257015a0aec03f80a9054a0b2c17380af8b220fea056c03911d2077415d802104ae02bc16180ad01630b9c7ed89af14de03ca056c005004223a40ee80af05860aec04380a5012222d4a1382a5082202b2057c0050576095c29e80a105ce369c17b804900fe043475040ad81e615745328d2305b50176002850d0531016e002805d00b6068c1f782a6815300141678371010e3cf440388b5094e19fc447918f0ba6151472d807309f61c94682830708c611840d08132802700142ac8013015a201c024801b231e077c37694e1094e3ccc65392ff056a09cc11780a90b0200442be92688153438c0d586c48093001429e8559015a02a440380490ba6396c0574049800a129c252871b009102be00285590a7a1c942e9889100e6160c2809108815b00142ac853d03460fbc069816b0ba60b4c16e40a9800a201c95f863711121bb472d827f0ba61c546534013800a156429e86e91d4206b40d884d300250296002837100ba068c2b18bbf06d23412050c005010e0dc4167853d1e7a156440388b5094e463c2a2831f0ba5020e00280831169027e00287e525fe01840f082b51f7e534c9e68b2728aa12a423c8f8523d651244428f250c06328c7a1409d800a0b3c44c83712be210eca44837f1119024e2d5850d02590246002857711320dc4043843b1df657c425781e102d2564445a92330a020e7a046c0050036077c16994e1288658542d5408380be1ba47ec850525450206002805f0a821ba428294af2546188400d918f1abe16c203fc0050b36186c95792cf00be22d41f681e1100e0ad4207827329c24a64a24817911223e142e58c5920c61b2203cc69f00090126a7080732891008605b804911d20aec0ee827b054a1d7c010807185ce01361658611109e539a010c00511d209ec15d875f0da6012415281dd065a0dc402682c308220eac44f8a6714d6299468089cd14860d8c51d8cf70212117416684c10072021c038800911f624444f3892300f21a4c1de82ed104e206c46384f9023a008203cc00505760a9436984c1065a244400489e70756104403c829d00ca0eea03cc3bf05ee135411383c480e312fc04088df20bd0136474827b05761d7c02482a500720b2c308889f14ce29ac6bb8a3b01360aec3af804d0165019634782da809b001429e8559035a34141b882cf1e7a3a545df80050a7a169428285f50a320c32024c049009a23a415d81dd058603cc01182e7058a09ec15d86d305860cb45338a651aee0d8c620921903ee24c44b484011b5a096c93c405783923c4c0a491b8809b012447482bb03ba09ec161875f016e00e447782cb0c2e227c5338d77009a10ac964404d94d628ec5118a671a0235dc53282cb04f60aec369832d00ca162c1de845d06c60b340cd840100ae030412d804c80cb008c3e082cb04f60aec369832d0856100412d8053077e115c17b8b23096e1f2c0d383cf12d227bc8dc81d480a700141b8805280c7158c74a4053853a03da024c8e90576077413d825700920b9c7ed89af14de5714028c6190595012605b8039006700142cd861b255e3cfc0198d05084e1a9c62c941f0a7219fc0ed93aa8067001404383711132166c30d92af06ca2efc02f81010a7206347c2402f8b36186c2ac85cd007231646b180be805b0014167904d1d1e01cc9fc402385c6001200bc049047e0a1a00ac6e70b4100160028038802714347b4400f87ee06b40084005800a0e8c1c7861502bd001605b802d07020054019800f002606ec0028023015a00bc0ca81ff02be05840c481b3002e07ec15e865b0d26181c0d7809300a2269c5028a8322b6375483880ed00a61b8c0e1828908360bb2029c65b07060f9c5098a7b092e0c14133812107a61312028c65b1a4e11dc05083d304cd00be0dd88e9065a0b9415283ab05860b9c12b82f7057a1a4c3c08e050726299c5358a650dc21b8c680831d139a310408481c7014a1fcc0758dd50bbe0c8448888f5051207c420d8ec304460a2a016c0b70046001401a80150066003c0098e85037600b40ca81ff02be082c2358161031206cc0fd83c7082a196c3038693121a36cc0d789fb133a0e2403782f8805b06eca1388e9065a0b940ee82a50586095c17382f701b2381200ac0b70026003c0118005002a10a40d088970f061b9c29782030cbe3e0c7dd8c9d010611f472f888d10ae0cac1a74015912e1e0c373883107d24cf40b38011098e15b498486c50d9a219c0b18806802702dc002802321e6004c0d08015005a1094971835c802b1e0c00a401380460014879800f0f061b9c01980d1069600b49718561100e1a0c0d194c500ca004443195910d1e15b442f809d110a225c14a83af080e004c0af815d031206cc2c882bd04c5004e00988e905ca0af4173402d80460014007803306961e0c00a802d04160574235818909ce06ca016ce85069623a41d68012802b1b9c44b8a3918f622340578f82802723a415282cb1fba))) (q (q (ReplayFast.packedGroup 6 0x2fc173844901d229b46b3855907ee00f40898199008d00be05b802f11d201f4165825700d60ed451d80a280d702fc019809a805f02dc474807d077e000415d827b059600bc152861104ae02fc0e5844900d60b9a03ec8e905960004083807d011603e409a82e7014e0a943088b3f0469022e05b88e9057601f4000827b059602fc0e582e701320a941a58839046901f6000807d018e14f411e80ff025e022c2d185a91a6101d6212807482ab1d140aa819b01a63a520abc157055101c6083957300e216aa087c001265e0e1c08f96151bca043a0dac0ff0a86090498b8eaf0b3a2ae41fe41a7800203fc44b811f10910016002800081f3000408381350dde225c0d382410406031419d82d501f210ba064c53d112e03640c6818f0de204dc19a40c781920002022c001112a150401485770b5629a488980c70c06132c1fe80110476061a00bc6ef01fe011421880168053047c02140058b36225408381c3000a06bc3788137005105563a281b108620ff40cd80d3007d04d637788950b3606340d3412f8a7a041c07f81cb021a070c0da8de5037d0326083853d03a6059409781550762379409a811b066206d203ec59b020e074c0b2812f2ae60554136823900f9026606480670131072e07f83871bca05fa0e3c423047e061a09ec5a50b4604f407b806080530524014853d06d9070e083853d111906fe37b8208800b09bc00241bd854e00120ddd18f000906e60de8004836f0a7400241b5866600120d8c269000906be19e80048357453400240d581aa00120d4c1b10009069e38c8004834b107c002419f85f600120cdc3a50009065e1fc8004810f021c00241919f7e00120c7c96f0009063656c8004831722d4002418795ee00120c2d1e300090606169800482ff471c002417d987200120bdce5b000905e65df800482eb0fcc002417385fe00120b8d1e7000905b6957800482c748b4002415fa57e00120adcff1000905568d7800482a30f040024149886e00120a2d6090009050e9fd800482835634002413da6e6001209ac283000904ce97f8004826357c4002412fa3ca0012096d177000904a679e800482473a8400241218e56001208fc3710009034e0698004823b0b3c002411b86120012011c02307ad046601181d8822b0c3c002410f86220012083c2d1000904061f1800481ff0f6c00240f98602001207bc1e1000903ae0ed800481c3077c00240d182d20014168816501a2150c083800f0a0a14a206fc57707090346002816504824c5c37b91e50fd209d2066c0050a820f6c168817a819720cc2858ad680f7166c30d92ce808700141678033019601ec41784cb0d4e010c6e89489078203aa065c005059e09da000c00111d202fe165836f04ad02ce7a18e9510d9029e173835904ad020e00280a5059e0acc15a807102d201841a880bb08b6004427e839f2c2a0c2a038c57907c101762a0861b0ab202fc62c8d630b9901360028543059e1f9437480831cba0fbcb04830b00ba033201bc0051d2a14146d785f52859009e00288992cc21012010c28527be03e2000c8e903ba009c00082e704ae1e0402682a480030014010803911d2077405b802700021e0c3738897059e021c1b880a9030a016c4038e5d1c7200dc23e80a723c50006152827b0eee01c400282a50c1a09ec3bb889f14ca042467b8a6b1a8e225c167837104ae02cc0aa85910d260cfc8ad845d20e20b2c01e827d000102ce002825706e20b3c44b82a50c1a09ec3bb889f14da359c5338d010166156416580c5007a2b9c05a810b01fe0442059c2a50586034421586571bed009e00288e9016e00e40ee802101960b9c1d680df0f06009c0dc853b016604547f880f68167001412b87810f06030c3738051009215dc0b48ff1193a0b2c44f80b3038a00f453584b31a8e288c274821f0aea0a8c087887081bf01441628841065a09ec3bb889f14ce29ac5328d01144633dc62092192056037406f825703e20b2c84f80e1007a0404161842b0b160ef41b191b9125227c2080c8950bae4b5c30d85fd26f61a3c25982ed09d2153c24f40df84f622542eb85770a82037c301846d09660b0c165842b020a095a065c005059e00cc1b882c304ae1e047028a6714d635dc6808a2301961e0c0dc82768197095c019834305960b0c13d842b020a12cc065819b077a030408040cb800a225406583f10aba05a435f92ff056a23fa067c53d019d045600290f30f06166c0dc93ed099a144c7b494e0820310ac13d8841065a0b2c05c8257237227bc4f888cf00761cc412d8f9c81ff03740cc8369080903f641e955281f321444b28352817b1e0c373871f28aa02f207bc0050f061b9ca4484cd0c6503d60028371006e10a423140f18196034201bc005112e1e0c373871f25fe361c2518867105e00dc41840bd8f061b9c38f80c301ae15f40d080bd27060182076c32f0009012600290f325fe1e0c061806101a60b4c02440278f06030c4148c611f7241647f68ac3004e3c7c3a940b18cc202c2075c00506e20b3c44a83411a5e180c2148f5281b3001444b8e5c81a300141678371010e0b6c2be85792155032e00285770a820b3c1b880870d96068441880cb02362efc27e91cc81972254991833680370014414853d00e61fa474a87eb25fe034c2d181ad0ba639140d18e170036090c8ef939a80e7) (ReplayFast.packedGroup 6 0x284086801280630004004820b08d600b40c48103006200cc4088f43006e15f409c81b306721dbc25e8859082a16d416d8347036d00ce0188009005a02b4086811f02620132018c0090fca1ba401680a10a7a043409181a9094a14340c892a2805b02dc00080090206082c02e876f005a041c066805f03f6000c1bc81b302ba01d436d8e6d03ea0d5c01e8015146e28fc4038a43108609c4135821b044213b40e293e100d500b600081030012082c3b7805d08d602440d9833903ea105401681fb06f201f4639402d8aee15043f280810266027c2b1808d0126037a004c0b70002040c0048031005a000401381890d26058432d8a6301f500b60138001001200c40b0858b0cb6040c07d802d0066000c02940338002009c01480db065205842c5865b020603ec10587630da6210401981b302ba0d0c0298079256a41cc3ed82c900ae27f2019c11f025a01b474a808e806300040818009005a082c0ae803303121644349803100830fec0d940338002009c08180fb04161d8c07f81070da60264019861b00ce166c0fd800306f206cc0b68e6d146e35dc52196131dca09c40e2848d0442046c2e692ad0cfe4f8402083fd08a6160478140538002014c0b0402d80020024016807b08d501f61ab815c80f700040138029020603ec105876302c2162c32d86d310820ca41a1815d00f24ad48398d6d059a27f43ed80579446015a03cc00102c20d0c21a4053868635b2016c00108d6002408180fb0da6057401681890b221a4c105803103660ce420a8357089900c6000810301f6082c3b1818902ba1b4c08e811f010e04a406d91db102200c41bc402d80020574235810301f61b4c019861b0b3606cc19c816d082a082c3b181f50e8e26ac6a38a3b1cda0d540fd88111d2a036c10e82a310d1002600080270052040c07d86d3005a0584029800d03f6000c1bc805f0366082c3b18e6d146e28ec6bb8a4307222a1cb098ee504d609c40e48495044200240c389e7080e4c9c176406b82d2037a02fc00d01fe041c08f932f04be58540a04053800200b423580530366082c0008103000203ec0ae8329068638a2029c00108d600b40818841006e07ec001837904160004013802901f61d8c0ae81610da60ca41a1923f052612ec25b8a29146232bc646838d20f2323c7de83cf1cc500de08f8087014a06dc74a80530176020c059402d800203ec081805d02ba0624016800d03f6000c1bc820b03961d8c0d981f51cda28dc51f8a43135e100c0f38221080e061a016c00100ba00b419c81b30312057408180fb0da60a5a016c001004e11ac02e818902ba03ec081834b041632e401e802d03f6000c1bc8317248228dc51e8a3b14860e342018c8f044e15248c989e3150e1352016c11f014a156429e802d035a220468281790a7a169401b4029800207fa013c195000323a4000878104ad00663788136802b068c055400581a605ec403815e800300e447482cb002a0b0c30b8019014e227c5328109000a009c05b878305ce0b2c0008107005208d4152804b82b6295a013c039016e23a416580150586185c00c80a7113e29ac51d8d4705ce0aec002800101fe095c1da81f50fda071c07382a3163a012c0ac8f428033005401380b6802b02dc00a800500d600e400080ff020e1e0c87980510186018402f80d30ac2060408a871d02761a0c2e94015816e01ac00280f90002005408f8421003243cc0bc406b816e23a415d82cb000a000412b8039015201fc17382a5015e0092014c001020e01d40714019820e03fc44b811f084204b40c2817f005234f4a2080e1159e521c122845f0766060c00c405f81fe1e0c06190f300c2034c0c0810714ad01463738c610f061f94414829520b206e43db87531dda30bc1cb40478b4a14042d84045830a04c4174402f8b36186c0b6807a8053017c07b8170804f000407f835b0309009629e80a1021a070c0d2817b027a174a00fc1c70dd201e41a48026800b001405b400d81a204040174005807223a403582f700a20b2c00282c30c2e09ec0008107001a162c12b80bf0892110c5338a6b1aee34045118de9004a007c17388970052047c69e80c502a1007e47480050586162c42082cb0c2e09ec19682c70592007c32e843f0e6246ea006c84111d2102417b82cb000a0b0c30b827b065a00040838075008e0b9c0538257113e299c5358a6d1aee34041c88a231ace37a4012800d008a10ac2278657007a10f40e485b9126227ba006cd0105960b0c30b832d054a104423b801f0cd2053c060800c80d701ac01c400f8dde071c08381b50372003c9ea816901960ff2035c0510dde00040e380ff11d20b2c00282c30c2e09ec414802f008e055c12b80bf05ce081c2248a65021208d4152816315450146002804711d20aec01c8051000a0b0c05380f314d628ec1da4051800223a413d86d301fe001416182cb065a00bc2c5804705ce029c0798a6714d629941b1839114763104163825729d207d41aa8d5311c20c9c0728a02808f000407f810e805f041c0b281cd01a1001601c80b7000a00bc47482cb04ae02fc02382e7082601445328a6d0212359c0358235054901ae01e800101fe22542cd861b00ce084400894c50332044c08580dd016a17f4157909a808f072c0004005835623a4165802f000a0a94308853d000209ec07f81a704ae)) (q (ReplayFast.packedGroup 6 0x68c1a8815d01761a3c6fd80e308d5003e0068009000e1e0c002811d023e021c0ad805b100e035c0d080f4801b00240038783000a05cc025400b800e00240288034800f02dc0138001002600340078189036600140b0800b0cb6162c349832920e627dc084800702b9004e000800f031200143038160801f009c00080fb002200140b0800b0cb60024194907313fa31a400789fb14f6099c105877b0e061b5c13086d10e16073c5008953144627dc4e58c410bae10e400681b30b161ca40ae8357007a04140a684b307ea2a8c26181eb13a248644a28022802300141a1400f804e000400281610016196c2c580090f820c9437788290652003c0c486070d2641cc4fb89cb060613b43db400f804e000401488cb000a002419288290f820ca400680fb0fb61f740d981610016196c2c5801708d60ce41a1907307ce27dc36b86d9198e271c751400d816e009c0008029000a00340b0800b0cb6003c53d826714260ca408f83130b1603ec004804303121a4c303820b1c8e0c1418190730ef612d40a389f713fa04246348a2322b6404c3858177007600ac4a1851b1f7a03ba007c9fb004e000400281610016196c194834320e500360138001023e002444b800502c2002c32d858b0f820c9441483290086021c0c4886721c61a4c3038df71c8e27dc25981091396374455b915b060603742768d3d0295002e05b8001004e00a407d800502c20024420800b0366003c0c4815d068603a4194820b0ef60044006822503f60dd4158829306c2198c5148a3102120e34886813f237100460008029004e00140b081b306ae00f4271877b0b1221042358339082a539c22689a71356233c6bb8d01144627bca7a91b8801f000400581b3087203ec0028161001222542bb8541065205741a1820b06ae1dec01e800f03f6000c1498a29146231046888d67071a04147de84b30aea152c26c86030332037436581110cae03042dc887d0041003e000802700520024105877b036605741ab8005068615dc44a8161001e11ac0088013096604144eb89d51aee34044d98d9f188253d456387dd119640ac06080fd1d45004e00488290dde15042bb88950c061d6488982950b56018c3dc40118002009c0ae85410366195c46685ab022e444c7518603136a12cc4ec8104801700040028009023e029402180870312020c105834f01660ac432b80f0800b02dc0008009001643cc3c180c300c200140248133041606040c280ed027606cc01792ad034605740c485d302d6139c252812b08d5002e05b80270002002c083815d01f6002407f8011003e06241a586930b22004c0d980e91c0228145068d7712a6082c03b8357007a044405a8115038a48140fd86ef1052055c0aa401381fe002408f842102fe031423082b503c9004601380010012002c07f815d01f6015429e8559044a004c1ba83f700e206cc1058077106200541ab803d00322204008801b038a37940758085030e018415183fd0b063b3427e85790e9215ca00dc3f7002a002409094170af20da42d8845309fa0702008c53d0ab20fdc00a80ff00e2041c09b819307fa00441d794c50462018402386b9033d006629e81c3031a0062009c8970a7a033c0e1818d0192063c37885a50b4604dc0a48060801702dc000820b08d6057407d800900ee00f400981b3067210541ab801f03120d2c0748c6709ce0f444d3853d0016156400d80b51aee07ec2e9848d1e21007e0098009112a166c30d81af01aa1bc404440138012047c0218175018a04ec06c400b800200243e08325105201ca004c0b7000200940b080130206082c00f81fb001200cc0c44009800200a40138013003e000c1bc810303f61b6c004820b004a058432d858b005a0e0437d876f006206cc0fa84711cda0b1c1648a37147e34046938a431086099c138826b049e13c427a8097001623dc8d385bf130e25a426e8ca102320862018c0ff023e04b4022401f805a03fc01281070012007c0188f430342401c73b81670d9900c60e387e50dd203fc08387b70e8a06c458e83fd08aa11442c084ff0379007e0048013005a00943f286e901fe007c0ce81432912065c04a80311e8610940d0900702fa1194365812710b61fe423f4031838e06c458e83fd08aa11442c0803f028a1b2a016c0b7000200940b080130206082c0168189006207ec019c60706ed00c60138001002600b40c48693001200940b0865b0b16040c37487e50c0e013c25e8a051c8e27342468303032206ec27692a2805b00040138029002600940b0858b08d60024081802d03f6000c1bc86db013a0ce418a8059070629d434c8a45016201a2016c027000200241058013004a058432d858b08d6040c3f2802d013a06cc19c841503ea1dbc0ae8343007a0d5c3a38201134e25dc5a58124805b000401480270012082c009802502c2196c2c5846b020602740d98339082a07d446f815d06ae1d1c22089a7122a1b7c23a8d0107920aaa012c0b7000200240098103004a06242c88001041602a4020815c804b01fc0044013816e00040168189004a05842c4801300be06cc10b815c804b004c0168009004a02da009c0b7000200b40c48103041600c40fd83790db6004c0b08589006606cc19c876f08e100ce000802d031205842c480090416040c052808702ba062c2ae876f00ca476a009c009005a) (q (ReplayFast.packedGroup 2 0xc0fd81b3000a058400681890b12082c003865b0d26057401e815301d237ec1ab83cd0d162814504846b016a02e46808d27139a11dc6a3810701fe04546fb806f04ce0c141818447038a11bc0b784f304aa545400e40078002004400781b3000a058400681890b120024003820b0f06030c0b480bd100e) (ReplayFast.packedGroup 0 0x1c80b7004e0004008800f0016))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460513 : (runProg 6 (evenMask 217) (s2460513,get4 s2460513 0) p2460513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h36 h58 h59 h63 h64 h76 h84 h100 h112 h122 h125 h127
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2460513 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2796,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z937,Z3715,Z937,Z937⟩,⟨Z1531,Z4133,Z1531,Z1531⟩,Z2221⟩,⟨⟨Z315,(R u121 Z2936 121),Z315,Z315⟩,⟨(R u7 Z1124 7),Z3881,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u65 Z1679 65),(R u112 Z2367 112)⟩,⟨⟨(R Z525 u76 76),Z3318,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨Z1306,Z3961,Z1306,Z1306⟩,Z1883,Z2557⟩,⟨⟨Z709,Z3515,Z709,Z709⟩,⟨Z1428,(R Z4039 u84 84),Z1428,Z1428⟩,(R u112 Z2045 112),(R u36 Z2667 36)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u63 Z2820 63),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1004,Z3756,Z1004,Z1004⟩,⟨Z1561,Z4159,Z1561,Z1561⟩,(R u112 Z2261 112)⟩,⟨⟨(R u65 Z396 65),Z3086,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1158,(R Z3905 u84 84),Z1158,Z1158⟩,Z1724,(R u112 Z2409 112)⟩,⟨⟨(R Z601 u5 5),Z3372,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1344 u59 59),(R Z3981 u84 84),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u6 Z1915 6),(R Z2589 u122 122)⟩,⟨⟨(R u112 Z775 112),Z3569,(R u112 Z775 112),(R u112 Z775 112)⟩,⟨Z1459,Z4059,Z1459,Z1459⟩,(R u121 Z2100 121),Z2716⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2859,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1048,Z3801,Z1048,Z1048⟩,(R u64 Z1597 64),Z2311⟩,⟨⟨Z434,(R u57 Z3123 57),Z434,Z434⟩,⟨(R u57 Z1225 57),Z3925,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1763,(R u112 Z2476 112)⟩,⟨⟨Z633,Z3422,Z633,Z633⟩,⟨Z1372,Z4001,Z1372,Z1372⟩,(R u70 Z1950 70),Z2624⟩,⟨⟨(R u65 Z835 65),Z3610,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1485,Z4080,Z1485,Z1485⟩,(R Z2143 u58 58),Z2753⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2898,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1089 70),Z3841,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1635 u128 128),Z2339⟩,⟨⟨Z477,(R u64 (R u63 Z3220 63) 64),Z477,Z477⟩,⟨Z1263,(R Z3943 u76 76),Z1263,Z1263⟩,(R u36 Z1820 36),(R u57 Z2505 57)⟩,⟨⟨(R u70 Z673 70),Z3470,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1388,(R Z4019 u76 76),Z1388,Z1388⟩,(R u71 Z1991 71),(R u36 Z2650 36)⟩,⟨⟨Z889,Z3661,Z889,Z889⟩,⟨Z1511,Z4100,Z1511,Z1511⟩,(R Z2193 u59 59),Z2777⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2802,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z947 u84 84),Z3721,(R Z947 u84 84),(R Z947 u84 84)⟩,⟨Z1535,Z4137,Z1535,Z1535⟩,Z2226⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u121 Z2943 121),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1130 7),Z3885,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u65 Z1685 65),Z2372⟩,⟨⟨Z534,Z3322,Z534,Z534⟩,⟨(R Z1317 u122 122),Z3967,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1890,(R Z2566 u58 58)⟩,⟨⟨(R u71 Z721 71),Z3522,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1436,(R Z4044 u84 84),Z1436,Z1436⟩,(R u57 Z2067 57),Z2684⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2833,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1022,Z3775,Z1022,Z1022⟩,⟨Z1566,Z4165,Z1566,Z1566⟩,Z2281⟩,⟨⟨(R u65 Z405 65),(R (R Z3100 u122 122) u128 128),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1174,Z3909,Z1174,Z1174⟩,(R Z1741 u100 100),(R u112 Z2415 112)⟩,⟨⟨Z610,Z3378,Z610,Z610⟩,⟨(R Z1348 u59 59),Z3985,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u6 Z1923 6),Z2594⟩,⟨⟨(R u1 Z798 1),Z3575,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1466,Z4064,Z1466,Z1466⟩,(R u121 Z2107 121),Z2729⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2869,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1057,Z3809,Z1057,Z1057⟩,Z1608,Z2320⟩,⟨⟨Z443,(R u64 Z3172 64),Z443,Z443⟩,⟨(R u57 Z1232 57),Z3929,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1786,(R (R u112 Z2484 112) u128 128)⟩,⟨⟨(R u6 Z642 6),Z3432,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1376,Z4005,Z1376,Z1376⟩,(R u7 Z1962 7),Z2628⟩,⟨⟨Z849,Z3617,Z849,Z849⟩,⟨Z1490,Z4085,Z1490,Z1490⟩,Z2158,Z2758⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z2907 u128 128),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1097 70),Z3861,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1639 u128 128),(R Z2353 u48 48)⟩,⟨⟨Z484,(R u64 (R u63 Z3265 63) 64),Z484,Z484⟩,⟨Z1274,Z3947,Z1274,Z1274⟩,(R u36 Z1824 36),(R u121 Z2519 121)⟩,⟨⟨(R u70 Z679 70),Z3488,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1392,(R Z4025 u76 76),Z1392,Z1392⟩,(R u71 Z1999 71),Z2654⟩,⟨⟨(R Z897 u84 84),Z3671,(R Z897 u84 84),(R Z897 u84 84)⟩,⟨Z1516,Z4117,Z1516,Z1516⟩,Z2200,Z2782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2806,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z954,Z3735,Z954,Z954⟩,⟨Z1545,Z4149,Z1545,Z1545⟩,Z2233⟩,⟨⟨Z368,(R u121 Z3028 121),Z368,Z368⟩,⟨(R u71 Z1144 71),Z3895,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u36 Z1696 36),Z2393⟩,⟨⟨Z551,Z3327,Z551,Z551⟩,⟨(R Z1321 u122 122),Z3971,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z1901 u69 69),Z2571⟩,⟨⟨(R u71 Z729 71),Z3546,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1448,Z4049,Z1448,Z1448⟩,(R u57 Z2076 57),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2839,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,Z3782,Z1032,Z1032⟩,(R Z1583 u127 127),Z2299⟩,⟨⟨(R u65 Z412 65),(R u63 (R u57 Z3106 57) 63),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1193,Z3913,Z1193,Z1193⟩,(R Z1745 u100 100),(R u112 Z2462 112)⟩,⟨⟨Z618,Z3385,Z618,Z618⟩,⟨Z1355,Z3989,Z1355,Z1355⟩,(R u70 Z1935 70),Z2607⟩,⟨⟨(R u1 Z811 1),Z3589,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R Z1477 u125 125),Z4070,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2118,Z2739⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2882,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1067 6),Z3827,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1618,(R Z2326 u125 125)⟩,⟨⟨Z457,(R Z3183 u58 58),Z457,Z457⟩,⟨(R u121 Z1249 121),Z3933,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1796 u100 100),Z2488⟩,⟨⟨(R u6 Z650 6),Z3437,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1380,Z4009,Z1380,Z1380⟩,(R u7 Z1971 7),Z2642⟩,⟨⟨Z860,Z3644,Z860,Z860⟩,⟨Z1494,Z4091,Z1494,Z1494⟩,(R Z2167 u122 122),Z2762⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z2911 u128 128),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1103 70),Z3866,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1650 1),(R u112 Z2358 112)⟩,⟨⟨Z496,(R u64 (R u63 Z3271 63) 64),Z496,Z496⟩,⟨(R Z1291 u58 58),Z3951,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1860,(R u121 Z2528 121)⟩,⟨⟨(R u7 Z691 7),Z3500,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1402,(R Z4029 u76 76),Z1402,Z1402⟩,(R u71 Z2004 71),Z2658⟩,⟨⟨Z903,Z3690,Z903,Z903⟩,⟨Z1520,Z4121,Z1520,Z1520⟩,Z2207,Z2786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u63 Z2811 63),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z974,Z3743,Z974,Z974⟩,⟨(R u63 Z1550 63),Z4154,(R u63 Z1550 63),(R u63 Z1550 63)⟩,(R u36 Z2243 36)⟩,⟨⟨(R u1 Z377 1),(R u121 Z3041 121),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1152 71),Z3900,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u36 Z1705 36),(R u63 Z2398 63)⟩,⟨⟨Z583,Z3335,Z583,Z583⟩,⟨Z1330,Z3975,Z1330,Z1330⟩,Z1905,Z2580⟩,⟨⟨Z739,Z3563,Z739,Z739⟩,⟨Z1453,Z4054,Z1453,Z1453⟩,(R u57 Z2083 57),Z2706⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z2854 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1039,Z3787,Z1039,Z1039⟩,Z1587,Z2304⟩,⟨⟨Z425,(R u63 (R u57 Z3116 57) 63),Z425,Z425⟩,⟨(R Z1212 u84 84),Z3919,(R Z1212 u84 84),(R Z1212 u84 84)⟩,(R u36 Z1751 36),(R u112 Z2468 112)⟩,⟨⟨(R Z627 u69 69),Z3408,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1366,Z3995,Z1366,Z1366⟩,(R u70 Z1944 70),(R Z2618 u59 59)⟩,⟨⟨(R u65 Z826 65),Z3596,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1481,Z4074,Z1481,Z1481⟩,(R Z2138 u58 58),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2891,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1074 6),Z3835,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1625,Z2334⟩,⟨⟨(R Z471 u76 76),(R (R (R Z3207 u122 122) u125 125) u128 128),(R Z471 u76 76),(R Z471 u76 76)⟩,⟨(R u121 Z1257 121),Z3939,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u36 Z1804 36),(R u57 Z2497 57)⟩,⟨⟨(R u70 Z664 70),Z3445,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1384,(R (R Z4015 u76 76) u84 84),Z1384,Z1384⟩,(R u7 Z1977 7),Z2646⟩,⟨⟨Z870,Z3654,Z870,Z870⟩,⟨Z1505,Z4096,Z1505,Z1505⟩,Z2181,Z2768⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u57 Z2926 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1116 7),Z3875,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1670 65),Z2362⟩,⟨⟨Z519,(R u64 Z3279 64),Z519,Z519⟩,⟨(R Z1295 u58 58),Z3957,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1875 u5 5),Z2537⟩,⟨⟨(R u7 Z701 7),Z3509,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R (R Z1422 u76 76) u84 84),(R Z4034 u84 84),(R (R Z1422 u76 76) u84 84),(R (R Z1422 u76 76) u84 84)⟩,(R u36 Z2023 36),Z2662⟩,⟨⟨Z916,Z3708,Z916,Z916⟩,⟨Z1526,Z4127,Z1526,Z1526⟩,Z2217,Z2791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2797,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z939,Z3716,Z939,Z939⟩,⟨Z1532,Z4134,Z1532,Z1532⟩,Z2222⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u121 Z2937 121),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1126 7),Z3882,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u65 Z1681 65),(R u112 Z2368 112)⟩,⟨⟨Z529,Z3319,Z529,Z529⟩,⟨Z1307,Z3962,Z1307,Z1307⟩,Z1884,(R Z2562 u58 58)⟩,⟨⟨(R u71 Z714 71),Z3517,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1430,(R Z4041 u84 84),Z1430,Z1430⟩,(R u112 Z2051 112),Z2674⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u63 Z2821 63),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1008,Z3757,Z1008,Z1008⟩,⟨Z1562,Z4160,Z1562,Z1562⟩,(R (R Z2273 u76 76) u100 100)⟩,⟨⟨(R u65 Z399 65),Z3087,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1163,(R Z3906 u84 84),Z1163,Z1163⟩,Z1725,(R u112 Z2410 112)⟩,⟨⟨(R Z602 u5 5),Z3373,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1345 u59 59),(R Z3982 u84 84),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u6 Z1918 6),(R Z2591 u122 122)⟩,⟨⟨(R u112 Z781 112),Z3570,(R u112 Z781 112),(R u112 Z781 112)⟩,⟨Z1460,Z4060,Z1460,Z1460⟩,(R u121 Z2102 121),Z2721⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u64 Z2861 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1051 u69 69),Z3803,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1601,Z2313⟩,⟨⟨Z437,(R u57 Z3124 57),Z437,Z437⟩,⟨(R u57 Z1226 57),Z3926,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1772,(R u112 Z2479 112)⟩,⟨⟨(R u6 Z635 6),Z3424,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1373,Z4002,Z1373,Z1373⟩,(R u70 Z1951 70),Z2625⟩,⟨⟨Z840,Z3613,Z840,Z840⟩,⟨Z1486,Z4081,Z1486,Z1486⟩,Z2150,Z2754⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2901,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1091 70),Z3854,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1636 u128 128),Z2346⟩,⟨⟨Z478,(R u64 (R u63 Z3221 63) 64),Z478,Z478⟩,⟨Z1269,(R Z3944 u76 76),Z1269,Z1269⟩,(R u36 Z1821 36),(R u57 Z2506 57)⟩,⟨⟨(R u70 Z674 70),Z3471,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1389,(R Z4021 u76 76),Z1389,Z1389⟩,(R u71 Z1993 71),Z2651⟩,⟨⟨(R Z892 u84 84),Z3663,(R Z892 u84 84),(R Z892 u84 84)⟩,⟨Z1512,Z4113,Z1512,Z1512⟩,(R Z2194 u59 59),Z2779⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2803,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z948 u84 84),Z3722,(R Z948 u84 84),(R Z948 u84 84)⟩,⟨Z1537,Z4138,Z1537,Z1537⟩,Z2227⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u121 Z2944 121),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1132,Z3887,Z1132,Z1132⟩,Z1687,Z2374⟩,⟨⟨Z537,Z3323,Z537,Z537⟩,⟨(R Z1318 u122 122),Z3968,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1892,(R Z2567 u58 58)⟩,⟨⟨(R u71 Z723 71),Z3524,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1439,(R Z4045 u84 84),Z1439,Z1439⟩,(R u57 Z2070 57),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2835,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1025 u5 5),Z3776,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1571,Z2287⟩,⟨⟨(R u65 Z408 65),(R (R Z3101 u122 122) u128 128),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1181,Z3910,Z1181,Z1181⟩,(R Z1742 u100 100),Z2419⟩,⟨⟨Z612,Z3380,Z612,Z612⟩,⟨Z1350,Z3986,Z1350,Z1350⟩,(R u6 Z1924 6),Z2597⟩,⟨⟨(R u1 Z800 1),Z3577,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1468,Z4066,Z1468,Z1468⟩,(R u121 Z2109 121),Z2730⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u64 Z2874 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1060 6),Z3810,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1614,(R Z2323 u125 125)⟩,⟨⟨Z446,(R u64 Z3173 64),Z446,Z446⟩,⟨(R u57 Z1234 57),Z3930,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1789,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨(R u6 Z644 6),Z3433,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1377,Z4006,Z1377,Z1377⟩,(R u7 Z1965 7),Z2629⟩,⟨⟨Z854,Z3620,Z854,Z854⟩,⟨Z1491,Z4086,Z1491,Z1491⟩,Z2161,Z2759⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2908,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1099 70),Z3862,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1640,(R Z2355 u48 48)⟩,⟨⟨Z490,(R u64 (R u63 Z3266 63) 64),Z490,Z490⟩,⟨Z1275,Z3948,Z1275,Z1275⟩,(R u36 Z1825 36),(R u121 Z2522 121)⟩,⟨⟨Z682,Z3491,Z682,Z682⟩,⟨Z1393,(R Z4026 u76 76),Z1393,Z1393⟩,(R u71 Z2000 71),(R u36 Z2655 36)⟩,⟨⟨Z898,Z3680,Z898,Z898⟩,⟨Z1517,Z4118,Z1517,Z1517⟩,Z2201,Z2783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2807,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z958,Z3737,Z958,Z958⟩,⟨Z1546,Z4150,Z1546,Z1546⟩,(R u36 Z2237 36)⟩,⟨⟨(R u1 Z370 1),(R u121 Z3029 121),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1146 71),Z3896,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1698,(R u63 Z2394 63)⟩,⟨⟨Z552,Z3328,Z552,Z552⟩,⟨Z1322,Z3972,Z1322,Z1322⟩,(R Z1902 u69 69),Z2573⟩,⟨⟨(R u71 Z730 71),Z3547,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1450,Z4050,Z1450,Z1450⟩,(R u57 Z2078 57),Z2700⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2844,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1034,Z3783,Z1034,Z1034⟩,(R Z1584 u127 127),Z2300⟩,⟨⟨Z417,(R u57 Z3110 57),Z417,Z417⟩,⟨Z1198,Z3914,Z1198,Z1198⟩,Z1746,(R u112 Z2463 112)⟩,⟨⟨Z619,Z3386,Z619,Z619⟩,⟨Z1356,Z3990,Z1356,Z1356⟩,(R u70 Z1938 70),Z2610⟩,⟨⟨Z814,Z3591,Z814,Z814⟩,⟨(R Z1478 u125 125),Z4071,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2121,Z2742⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2886,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1069 6),Z3828,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1619,(R Z2327 u125 125)⟩,⟨⟨Z466,Z3204,Z466,Z466⟩,⟨(R u121 Z1251 121),Z3934,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1797 u100 100),(R u57 Z2490 57)⟩,⟨⟨(R u6 Z651 6),Z3439,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1381,Z4010,Z1381,Z1381⟩,(R u7 Z1973 7),Z2643⟩,⟨⟨Z863,Z3645,Z863,Z863⟩,⟨Z1499,Z4092,Z1499,Z1499⟩,(R Z2168 u122 122),Z2764⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u57 Z2923 57),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1105,Z3868,Z1105,Z1105⟩,(R u1 Z1655 1),(R u112 Z2359 112)⟩,⟨⟨Z500,(R u64 (R u63 Z3273 63) 64),Z500,Z500⟩,⟨(R Z1292 u58 58),Z3952,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1866,(R u121 Z2529 121)⟩,⟨⟨(R u7 Z694 7),Z3501,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1405,(R Z4030 u76 76),Z1405,Z1405⟩,Z2005,(R u36 Z2659 36)⟩,⟨⟨Z905,Z3691,Z905,Z905⟩,⟨Z1522,Z4123,Z1522,Z1522⟩,Z2209,Z2787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u63 Z2817 63),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z975,Z3746,Z975,Z975⟩,⟨(R u63 Z1552 63),Z4155,(R u63 Z1552 63),(R u63 Z1552 63)⟩,(R u112 Z2250 112)⟩,⟨⟨(R u1 Z379 1),(R Z3050 u127 127),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1153 71),Z3901,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u36 Z1707 36),(R u63 Z2399 63)⟩,⟨⟨Z590,Z3337,Z590,Z590⟩,⟨Z1334,Z3976,Z1334,Z1334⟩,(R u6 Z1909 6),Z2583⟩,⟨⟨Z745,Z3564,Z745,Z745⟩,⟨Z1454,Z4056,Z1454,Z1454⟩,(R u121 Z2093 121),Z2707⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2856 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1041,Z3789,Z1041,Z1041⟩,Z1589,Z2306⟩,⟨⟨Z428,(R u63 (R u57 Z3117 57) 63),Z428,Z428⟩,⟨Z1216,Z3920,Z1216,Z1216⟩,(R u36 Z1752 36),(R u112 Z2470 112)⟩,⟨⟨(R Z628 u69 69),Z3412,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1369,Z3996,Z1369,Z1369⟩,(R u70 Z1946 70),(R Z2619 u59 59)⟩,⟨⟨(R u65 Z828 65),Z3598,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1482,Z4075,Z1482,Z1482⟩,(R Z2140 u58 58),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2892,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1076 6),Z3837,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1627,Z2335⟩,⟨⟨(R Z473 u76 76),(R (R Z3209 u122 122) u125 125),(R Z473 u76 76),(R Z473 u76 76)⟩,⟨(R u121 Z1258 121),Z3940,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u36 Z1806 36),(R u57 Z2499 57)⟩,⟨⟨(R u70 Z667 70),Z3446,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1385,(R Z4016 u76 76),Z1385,Z1385⟩,(R u7 Z1978 7),Z2647⟩,⟨⟨Z876,Z3656,Z876,Z876⟩,⟨Z1508,Z4097,Z1508,Z1508⟩,Z2183,Z2770⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u57 Z2927 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1118 7),Z3876,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1673 65),Z2363⟩,⟨⟨(R Z521 u76 76),(R u64 Z3282 64),(R Z521 u76 76),(R Z521 u76 76)⟩,⟨Z1296,Z3958,Z1296,Z1296⟩,Z1879,Z2541⟩,⟨⟨(R u7 Z703 7),Z3510,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R (R Z1425 u76 76) u84 84),(R Z4035 u84 84),(R (R Z1425 u76 76) u84 84),(R (R Z1425 u76 76) u84 84)⟩,(R Z2035 u48 48),(R u36 Z2663 36)⟩,⟨⟨Z921,Z3710,Z921,Z921⟩,⟨Z1528,Z4128,Z1528,Z1528⟩,Z2218,Z2792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2800,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z942,Z3718,Z942,Z942⟩,⟨Z1533,Z4135,Z1533,Z1533⟩,Z2223⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u121 Z2938 121),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1127 7),Z3883,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u65 Z1682 65),(R u112 Z2369 112)⟩,⟨⟨Z531,Z3320,Z531,Z531⟩,⟨Z1309,Z3965,Z1309,Z1309⟩,Z1886,(R Z2563 u58 58)⟩,⟨⟨(R u71 Z717 71),Z3519,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1431,(R Z4042 u84 84),Z1431,Z1431⟩,(R Z2060 u100 100),Z2675⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u63 Z2823 63),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1013,Z3763,Z1013,Z1013⟩,⟨Z1563,Z4162,Z1563,Z1563⟩,Z2276⟩,⟨⟨(R u65 Z402 65),Z3098,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1164,Z3907,Z1164,Z1164⟩,Z1727,(R u112 Z2412 112)⟩,⟨⟨Z607,Z3375,Z607,Z607⟩,⟨(R Z1346 u59 59),Z3983,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u6 Z1920 6),(R Z2592 u122 122)⟩,⟨⟨(R Z786 u76 76),Z3572,(R Z786 u76 76),(R Z786 u76 76)⟩,⟨Z1462,Z4061,Z1462,Z1462⟩,(R u121 Z2104 121),Z2722⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2862,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z1053 u69 69),Z3805,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u64 Z1603 64),Z2315⟩,⟨⟨Z440,Z3158,Z440,Z440⟩,⟨(R u57 Z1229 57),Z3927,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1783,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨(R u6 Z638 6),Z3425,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1374,Z4003,Z1374,Z1374⟩,Z1952,Z2626⟩,⟨⟨Z845,Z3615,Z845,Z845⟩,⟨Z1487,Z4083,Z1487,Z1487⟩,Z2154,Z2755⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2904,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1093 70),Z3858,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1637 u128 128),Z2348⟩,⟨⟨Z480,(R u63 Z3231 63),Z480,Z480⟩,⟨Z1271,(R Z3945 u84 84),Z1271,Z1271⟩,(R u36 Z1822 36),Z2511⟩,⟨⟨(R u70 Z676 70),Z3472,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1390,(R Z4022 u76 76),Z1390,Z1390⟩,(R u71 Z1994 71),Z2652⟩,⟨⟨(R Z894 u84 84),Z3665,(R Z894 u84 84),(R Z894 u84 84)⟩,⟨Z1513,Z4114,Z1513,Z1513⟩,(R Z2195 u59 59),Z2780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2804,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z949 u84 84),Z3724,(R Z949 u84 84),(R Z949 u84 84)⟩,⟨(R u63 Z1538 63),Z4147,(R u63 Z1538 63),(R u63 Z1538 63)⟩,(R u36 Z2231 36)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1139 71),Z3888,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1693,Z2380⟩,⟨⟨Z548,Z3324,Z548,Z548⟩,⟨(R Z1319 u122 122),Z3969,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1895,Z2568⟩,⟨⟨(R u71 Z726 71),Z3540,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1442,(R Z4046 u84 84),Z1442,Z1442⟩,(R u57 Z2072 57),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2836,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1027 u5 5),Z3778,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1572,Z2289⟩,⟨⟨(R u65 Z409 65),(R Z3102 u122 122),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1187,Z3911,Z1187,Z1187⟩,(R Z1743 u100 100),Z2421⟩,⟨⟨Z613,Z3382,Z613,Z613⟩,⟨Z1351,Z3987,Z1351,Z1351⟩,(R u6 Z1925 6),Z2598⟩,⟨⟨(R u1 Z804 1),Z3578,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1471,Z4067,Z1471,Z1471⟩,Z2112,Z2733⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2875,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1063 6),Z3817,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1615,Z2324⟩,⟨⟨Z453,(R u64 Z3174 64),Z453,Z453⟩,⟨(R u57 Z1235 57),Z3931,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1794 u100 100),(R (R u112 Z2486 112) u128 128)⟩,⟨⟨(R u6 Z647 6),Z3434,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1378,Z4007,Z1378,Z1378⟩,(R u7 Z1967 7),Z2630⟩,⟨⟨Z856,Z3627,Z856,Z856⟩,⟨Z1492,Z4087,Z1492,Z1492⟩,(R Z2164 u122 122),Z2760⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z2909 u128 128),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1100 70),Z3863,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1644 1),(R u112 Z2356 112)⟩,⟨⟨Z493,(R u64 (R u63 Z3268 63) 64),Z493,Z493⟩,⟨Z1277,Z3949,Z1277,Z1277⟩,Z1852,(R u121 Z2523 121)⟩,⟨⟨Z686,Z3495,Z686,Z686⟩,⟨Z1394,(R Z4027 u76 76),Z1394,Z1394⟩,(R u71 Z2002 71),Z2656⟩,⟨⟨Z900,Z3688,Z900,Z900⟩,⟨Z1518,Z4119,Z1518,Z1518⟩,Z2202,Z2784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u63 Z2808 63),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z972,Z3739,Z972,Z972⟩,⟨(R u63 Z1547 63),Z4151,(R u63 Z1547 63),(R u63 Z1547 63)⟩,(R u36 Z2238 36)⟩,⟨⟨(R u1 Z373 1),(R u121 Z3039 121),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1148 71),Z3897,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1701,Z2395⟩,⟨⟨Z553,Z3331,Z553,Z553⟩,⟨Z1325,Z3973,Z1325,Z1325⟩,(R Z1903 u69 69),Z2577⟩,⟨⟨(R u71 Z732 71),Z3548,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1451,Z4052,Z1451,Z1451⟩,(R u57 Z2080 57),Z2703⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2845,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1035,Z3784,Z1035,Z1035⟩,(R Z1585 u127 127),Z2301⟩,⟨⟨Z421,(R u57 Z3111 57),Z421,Z421⟩,⟨Z1204,Z3917,Z1204,Z1204⟩,(R u36 Z1748 36),(R u112 Z2465 112)⟩,⟨⟨Z622,Z3388,Z622,Z622⟩,⟨Z1358,Z3993,Z1358,Z1358⟩,(R u70 Z1940 70),(R Z2615 u59 59)⟩,⟨⟨(R u65 Z821 65),Z3593,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1479 u125 125),Z4072,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2126,Z2745⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2888,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1071 6),Z3830,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1621,(R Z2328 u125 125)⟩,⟨⟨(R Z468 u76 76),(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R u121 Z1252 121),Z3935,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u36 Z1802 36),(R u57 Z2493 57)⟩,⟨⟨(R u6 Z653 6),Z3441,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1382,Z4011,Z1382,Z1382⟩,(R u7 Z1974 7),Z2644⟩,⟨⟨Z866,Z3652,Z866,Z866⟩,⟨Z1500,Z4093,Z1500,Z1500⟩,(R Z2169 u122 122),Z2765⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u57 Z2924 57),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1110,Z3873,Z1110,Z1110⟩,(R u1 Z1659 1),Z2360⟩,⟨⟨Z512,(R u64 Z3275 64),Z512,Z512⟩,⟨(R Z1293 u58 58),Z3953,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1869,(R u121 Z2531 121)⟩,⟨⟨(R u7 Z695 7),Z3503,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1408,(R Z4032 u84 84),Z1408,Z1408⟩,Z2011,Z2660⟩,⟨⟨Z907,Z3696,Z907,Z907⟩,⟨Z1523,Z4125,Z1523,Z1523⟩,Z2211,Z2788⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2818,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z976,Z3749,Z976,Z976⟩,⟨(R u63 Z1553 63),Z4156,(R u63 Z1553 63),(R u63 Z1553 63)⟩,Z2252⟩,⟨⟨(R u1 Z385 1),Z3052,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1155 71),Z3902,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1710,(R u63 Z2401 63)⟩,⟨⟨Z596,Z3339,Z596,Z596⟩,⟨Z1336,(R Z3979 u76 76),Z1336,Z1336⟩,(R u6 Z1912 6),Z2586⟩,⟨⟨Z751,Z3566,Z751,Z751⟩,⟨Z1456,Z4057,Z1456,Z1456⟩,(R u121 Z2096 121),Z2710⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z2857 u127 127),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1043,Z3791,Z1043,Z1043⟩,Z1590,Z2307⟩,⟨⟨Z431,(R u63 (R u57 Z3118 57) 63),Z431,Z431⟩,⟨(R u57 Z1220 57),Z3921,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u36 Z1754 36),(R u112 Z2472 112)⟩,⟨⟨(R Z630 u69 69),Z3415,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1370,Z3997,Z1370,Z1370⟩,(R u70 Z1947 70),(R Z2620 u59 59)⟩,⟨⟨(R u65 Z830 65),Z3599,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1483,Z4077,Z1483,Z1483⟩,(R Z2141 u58 58),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2895,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1077 6),Z3839,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1630,Z2336⟩,⟨⟨Z474,(R (R Z3210 u122 122) u128 128),Z474,Z474⟩,⟨(R u121 Z1260 121),Z3941,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u36 Z1814 36),(R u57 Z2502 57)⟩,⟨⟨(R u70 Z668 70),Z3467,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1386,(R Z4017 u76 76),Z1386,Z1386⟩,Z1979,Z2648⟩,⟨⟨Z878,Z3658,Z878,Z878⟩,⟨Z1509,Z4098,Z1509,Z1509⟩,Z2185,Z2771⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u57 Z2928 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1120 7),Z3877,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1675 65),Z2365⟩,⟨⟨(R Z522 u76 76),(R u64 (R Z3290 u48 48) 64),(R Z522 u76 76),(R Z522 u76 76)⟩,⟨Z1297,Z3959,Z1297,Z1297⟩,Z1880,Z2548⟩,⟨⟨(R u7 Z704 7),Z3512,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R (R Z1426 u76 76) u84 84),(R Z4037 u84 84),(R (R Z1426 u76 76) u84 84),(R (R Z1426 u76 76) u84 84)⟩,(R u112 Z2039 112),Z2665⟩,⟨⟨Z924,Z3712,Z924,Z924⟩,⟨Z1529,Z4129,Z1529,Z1529⟩,Z2219,Z2793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2801,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z945 u84 84),Z3719,(R Z945 u84 84),(R Z945 u84 84)⟩,⟨Z1534,Z4136,Z1534,Z1534⟩,(R u36 Z2225 36)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u121 Z2942 121),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1129 7),Z3884,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u65 Z1684 65),(R u112 Z2371 112)⟩,⟨⟨Z533,Z3321,Z533,Z533⟩,⟨Z1312,Z3966,Z1312,Z1312⟩,Z1889,(R Z2565 u58 58)⟩,⟨⟨(R u71 Z720 71),Z3521,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1434,(R Z4043 u84 84),Z1434,Z1434⟩,Z2064,Z2678⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u63 Z2824 63),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1019,Z3774,Z1019,Z1019⟩,⟨Z1565,Z4163,Z1565,Z1565⟩,Z2280⟩,⟨⟨(R u65 Z403 65),(R (R Z3099 u122 122) u128 128),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1168,Z3908,Z1168,Z1168⟩,Z1736,(R u112 Z2413 112)⟩,⟨⟨Z609,Z3376,Z609,Z609⟩,⟨(R Z1347 u59 59),Z3984,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1921 6),(R Z2593 u122 122)⟩,⟨⟨(R u1 Z795 1),Z3574,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1465,Z4063,Z1465,Z1465⟩,(R u121 Z2106 121),Z2726⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u64 Z2867 64),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z1056 u69 69),Z3806,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u64 Z1607 64),Z2317⟩,⟨⟨Z442,(R u64 Z3160 64),Z442,Z442⟩,⟨(R u57 Z1231 57),Z3928,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1784,(R u112 Z2483 112)⟩,⟨⟨(R u6 Z641 6),Z3427,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1375,Z4004,Z1375,Z1375⟩,Z1958,Z2627⟩,⟨⟨Z847,Z3616,Z847,Z847⟩,⟨Z1488,Z4084,Z1488,Z1488⟩,Z2156,Z2756⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z2906 u128 128),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1095 70),Z3859,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1638 u128 128),(R Z2351 u48 48)⟩,⟨⟨Z481,(R u63 (R Z3237 u59 59) 63),Z481,Z481⟩,⟨Z1272,(R Z3946 u84 84),Z1272,Z1272⟩,(R u36 Z1823 36),(R u121 Z2516 121)⟩,⟨⟨(R u70 Z677 70),Z3479,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1391,(R Z4023 u76 76),Z1391,Z1391⟩,(R u71 Z1997 71),(R u36 Z2653 36)⟩,⟨⟨(R Z895 u84 84),Z3670,(R Z895 u84 84),(R Z895 u84 84)⟩,⟨Z1514,Z4116,Z1514,Z1514⟩,(R Z2196 u59 59),Z2781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2805,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z950,Z3733,Z950,Z950⟩,⟨(R u63 Z1541 63),Z4148,(R u63 Z1541 63),(R u63 Z1541 63)⟩,(R u36 Z2232 36)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u121 Z3027 121),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1142 71),Z3891,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u36 Z1695 36),Z2382⟩,⟨⟨Z550,Z3325,Z550,Z550⟩,⟨(R Z1320 u122 122),Z3970,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R Z1900 u69 69),Z2570⟩,⟨⟨(R u71 Z727 71),Z3545,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1445,Z4048,Z1445,Z1445⟩,(R u57 Z2074 57),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2838,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1031,Z3780,Z1031,Z1031⟩,(R Z1582 u127 127),Z2297⟩,⟨⟨(R u65 Z411 65),(R (R Z3104 u122 122) u128 128),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1191,Z3912,Z1191,Z1191⟩,Z1744,(R Z2434 u127 127)⟩,⟨⟨Z616,Z3384,Z616,Z616⟩,⟨Z1354,Z3988,Z1354,Z1354⟩,Z1926,Z2601⟩,⟨⟨(R u1 Z806 1),Z3579,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R Z1476 u125 125),Z4068,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2117,Z2736⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u64 Z2879 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1065 6),Z3823,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1616,(R Z2325 u125 125)⟩,⟨⟨Z454,Z3178,Z454,Z454⟩,⟨(R u121 Z1246 121),Z3932,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R Z1795 u100 100),(R (R u112 Z2487 112) u128 128)⟩,⟨⟨(R u6 Z648 6),Z3436,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1379,Z4008,Z1379,Z1379⟩,(R u7 Z1968 7),Z2641⟩,⟨⟨Z858,Z3633,Z858,Z858⟩,⟨Z1493,Z4088,Z1493,Z1493⟩,(R Z2166 u122 122),Z2761⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z2910 u128 128),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1102 70),Z3864,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1647 1),(R u112 Z2357 112)⟩,⟨⟨Z495,(R u64 (R u63 Z3269 63) 64),Z495,Z495⟩,⟨Z1290,Z3950,Z1290,Z1290⟩,Z1855,(R u121 Z2525 121)⟩,⟨⟨(R u7 Z688 7),Z3498,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1395,(R Z4028 u76 76),Z1395,Z1395⟩,(R u71 Z2003 71),(R u36 Z2657 36)⟩,⟨⟨Z902,Z3689,Z902,Z902⟩,⟨Z1519,Z4120,Z1519,Z1519⟩,Z2203,Z2785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2809,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z973,Z3741,Z973,Z973⟩,⟨(R u63 Z1549 63),Z4153,(R u63 Z1549 63),(R u63 Z1549 63)⟩,Z2239⟩,⟨⟨(R u1 Z376 1),(R u121 Z3040 121),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1150 71),Z3899,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u36 Z1704 36),(R u63 Z2396 63)⟩,⟨⟨Z580,Z3333,Z580,Z580⟩,⟨Z1328,Z3974,Z1328,Z1328⟩,(R Z1904 u69 69),Z2579⟩,⟨⟨Z735,Z3550,Z735,Z735⟩,⟨Z1452,Z4053,Z1452,Z1452⟩,(R u57 Z2081 57),Z2704⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2853 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1037,Z3786,Z1037,Z1037⟩,(R Z1586 u127 127),Z2302⟩,⟨⟨Z424,(R u57 Z3112 57),Z424,Z424⟩,⟨(R Z1210 u84 84),Z3918,(R Z1210 u84 84),(R Z1210 u84 84)⟩,(R u36 Z1749 36),(R u112 Z2466 112)⟩,⟨⟨Z625,Z3390,Z625,Z625⟩,⟨Z1365,Z3994,Z1365,Z1365⟩,(R u70 Z1941 70),(R Z2616 u59 59)⟩,⟨⟨(R u65 Z824 65),Z3595,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R Z1480 u125 125),Z4073,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2132,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2889,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1073 6),Z3833,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1624,Z2329⟩,⟨⟨(R Z469 u76 76),(R (R (R Z3206 u122 122) u125 125) u128 128),(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R u121 Z1255 121),Z3936,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u36 Z1803 36),(R u57 Z2496 57)⟩,⟨⟨(R u70 Z661 70),Z3443,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1383,Z4012,Z1383,Z1383⟩,(R u7 Z1976 7),Z2645⟩,⟨⟨Z868,Z3653,Z868,Z868⟩,⟨Z1502,Z4095,Z1502,Z1502⟩,Z2170,Z2766⟩⟩,⟨⟨⟨(R u71 Z310 71),(R u57 Z2925 57),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1113 7),Z3874,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1661,Z2361⟩,⟨⟨Z516,(R u64 Z3277 64),Z516,Z516⟩,⟨(R Z1294 u58 58),Z3954,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1874 u5 5),(R u121 Z2532 121)⟩,⟨⟨(R u7 Z697 7),Z3508,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1414,(R Z4033 u84 84),Z1414,Z1414⟩,(R u36 Z2017 36),(R u36 Z2661 36)⟩,⟨⟨Z913,Z3707,Z913,Z913⟩,⟨Z1525,Z4126,Z1525,Z1525⟩,Z2214,Z2790⟩⟩⟩,⟨⟨⟨⟨Z35,Z2819,Z35,Z35⟩,⟨Z977,Z3754,Z977,Z977⟩,⟨Z1555,Z4158,Z1555,Z1555⟩,(R u112 Z2255 112)⟩,⟨⟨Z391,(R (R Z3076 u58 58) u59 59),Z391,Z391⟩,⟨(R u71 Z1156 71),(R Z3904 u76 76),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1718,(R Z2404 u48 48)⟩,⟨⟨Z599,Z3341,Z599,Z599⟩,⟨Z1339,(R Z3980 u76 76),Z1339,Z1339⟩,(R u6 Z1914 6),(R Z2588 u122 122)⟩,⟨⟨(R Z763 u48 48),Z3568,(R Z763 u48 48),(R Z763 u48 48)⟩,⟨Z1457,Z4058,Z1457,Z1457⟩,(R u121 Z2098 121),Z2713⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z2858 u127 127),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1045,Z3792,Z1045,Z1045⟩,Z1595,Z2309⟩,⟨⟨Z433,(R u57 Z3122 57),Z433,Z433⟩,⟨(R u57 Z1223 57),Z3922,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1760,(R u112 Z2474 112)⟩,⟨⟨(R Z631 u69 69),Z3417,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1371,Z3998,Z1371,Z1371⟩,(R u70 Z1949 70),Z2623⟩,⟨⟨(R u65 Z832 65),Z3602,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1484,Z4079,Z1484,Z1484⟩,(R Z2142 u58 58),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2897,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1086 70),Z3840,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1634,Z2337⟩,⟨⟨Z475,(R u64 (R u63 Z3219 63) 64),Z475,Z475⟩,⟨(R u121 Z1261 121),Z3942,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u36 Z1815 36),(R u57 Z2503 57)⟩,⟨⟨(R u70 Z670 70),Z3469,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1387,(R Z4018 u76 76),Z1387,Z1387⟩,(R u71 Z1988 71),Z2649⟩,⟨⟨Z880,Z3660,Z880,Z880⟩,⟨Z1510,Z4099,Z1510,Z1510⟩,(R Z2191 u59 59),Z2776⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1122 7),Z3880,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1676 65),(R u112 Z2366 112)⟩,⟨⟨(R Z524 u76 76),Z3317,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨Z1301,Z3960,Z1301,Z1301⟩,Z1881,Z2551⟩,⟨⟨(R u7 Z706 7),Z3514,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R (R Z1427 u76 76) u84 84),(R Z4038 u84 84),(R (R Z1427 u76 76) u84 84),(R (R Z1427 u76 76) u84 84)⟩,Z2040,(R u36 Z2666 36)⟩,⟨⟨Z935,Z3713,Z935,Z935⟩,⟨Z1530,Z4130,Z1530,Z1530⟩,Z2220,Z2794⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460513 ok2460513)
