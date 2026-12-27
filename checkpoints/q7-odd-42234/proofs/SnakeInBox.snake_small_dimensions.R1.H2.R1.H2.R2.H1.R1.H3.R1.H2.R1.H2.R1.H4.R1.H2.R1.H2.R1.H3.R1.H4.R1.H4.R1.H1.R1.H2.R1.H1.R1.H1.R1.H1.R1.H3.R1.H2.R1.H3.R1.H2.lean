import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2458733 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3162419) (lf 155655) (lf 155655)) (node (lf 8412490009117514285188) (lf 123157382692916) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 58829174300739) (lf 13134568226422339960868)) (node (node (lf 1695889) (lf 3342685) (lf 1695889) (lf 1695889)) (node (lf 4094042157) (lf 136354743648356) (lf 4094042157) (lf 4094042157)) (lf 15101206729) (lf 61030211084363)) (node (node (lf 118209782161559) (lf 1187845) (lf 118209782161559) (lf 118209782161559)) (lf 136901614280857) (lf 136903762026649) (lf 1153052362329948336)) (node (node (lf 12684894365) (lf 16912539772) (lf 12684894365) (lf 12684894365)) (lf 125908377215173) (lf 6510338135) (lf 3482023))) (node (node (node (lf 873787397950718084) (lf 3506497) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875298467) (lf 16912924796) (lf 127005875298467) (lf 127005875298467)) (lf 7315497035) (lf 13208337187768711561254)) (node (node (lf 1712273) (lf 3359079) (lf 1712273) (lf 1712273)) (lf 11879702695) (lf 1531274456545771540) (lf 13429720636300764741676)) (node (node (lf 1261021641035644936) (lf 14228168788) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 11658900734476825231388) (lf 12765561280206010400794) (lf 141303956054201)) (node (node (lf 6509830173) (lf 14362484822) (lf 6509830173) (lf 6509830173)) (lf 56630687948871) (lf 1008928926708908190) (lf 3260687))) (node (node (node (lf 1368199) (lf 3408201) (lf 1368199) (lf 1368199)) (node (lf 97318121824421) (lf 126457259802696) (lf 97318121824421) (lf 97318121824421)) (lf 8707854109071898132676) (lf 57731273498665)) (node (node (lf 46730922074131) (lf 3211631) (lf 46730922074131) (lf 46730922074131)) (lf 1482805) (lf 47834326425623) (lf 9298226494919463764140)) (node (node (lf 7969822190145161560200) (lf 16912523388) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1597507) (lf 53332555767837) (lf 68726792364093)) (node (node (lf 2886000675) (lf 98966247473176) (lf 2886000675) (lf 2886000675)) (lf 8486466157489704943750) (lf 141302345474257) (lf 3522841))) (node (node (node (lf 630829) (lf 3490133) (lf 630829) (lf 630829)) (node (lf 1400875) (lf 128657222615126) (lf 1400875) (lf 1400875)) (lf 14966972619) (lf 136904835915977)) (node (node (lf 117108525703317) (lf 3473785) (lf 117108525703317) (lf 117108525703317)) (lf 103366241058964) (lf 122060220711062) (lf 16040960209)) (node (node (lf 2214830107) (lf 14227767303) (lf 2214830107) (lf 2214830107)) (lf 55531042021443) (lf 139103322218709) (lf 141304224751841)) (node (node (lf 55528894341157) (lf 109962437656616) (lf 55528894341157) (lf 55528894341157)) (lf 114912455614661) (lf 6913024035) (lf 3211559)))) (node (node (node (node (lf 548883) (lf 3309875) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 136351522422836) (lf 1368103) (lf 1368103)) (lf 12175328513094859710530) (lf 129757943210180)) (node (node (lf 1433759) (lf 3375457) (lf 1433759) (lf 1433759)) (node (lf 7315365933) (lf 138553901154406) (lf 7315365933) (lf 7315365933)) (lf 5704933443) (lf 13355938164705535475754)) (node (node (lf 118209782210711) (lf 10201636888) (lf 118209782210711) (lf 118209782210711)) (lf 1116994424628740248) (lf 136903761928345) (lf 811059)) (node (node (lf 14832607389) (lf 11275477032) (lf 14832607389) (lf 14832607389)) (lf 8412670170696942895236) (lf 6376087631) (lf 3178761))) (node (node (node (lf 303109) (lf 3490115) (lf 303109) (lf 303109)) (node (lf 8486322021408760414342) (lf 14631256154) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 6241755205) (lf 131407277777063)) (node (node (lf 3422724115) (lf 3506535) (lf 3422724115) (lf 3422724115)) (lf 16040452263) (lf 121510599237829) (lf 16980484331)) (node (node (lf 101715094462613) (lf 14630821978) (lf 101715094462613) (lf 101715094462613)) (lf 139100905971885) (lf 1810525) (lf 140754200232120)) (node (node (lf 123705863954589) (lf 15033573472) (lf 123705863954589) (lf 123705863954589)) (lf 113812943986883) (lf 53332690051153) (lf 3195157))) (node (node (node (lf 79791760533807327459983364) (lf 3539273) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101716168335497) (lf 117661971955796) (lf 101716168335497) (lf 101716168335497)) (lf 6376005711) (lf 66527500738633)) (node (node (lf 46732801155093) (lf 3482023) (lf 46732801155093) (lf 46732801155093)) (lf 1387141674136125476) (lf 1540282755446358038) (lf 7449960527)) (node (node (lf 87421711769747) (lf 10200743943) (lf 87421711769747) (lf 87421711769747)) (lf 5570617411) (lf 68725718556701) (lf 1711436585126035516)) (node (node (lf 87650737709102135901454371) (lf 116558433779736) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 40136939708425) (lf 9445746397716005191888) (lf 3277083))) (node (node (node (lf 1679505) (lf 3424599) (lf 1679505) (lf 1679505)) (node (lf 102816082649251) (lf 125358956118106) (lf 102816082649251) (lf 102816082649251)) (lf 16040845519) (lf 15638241481)) (node (node (lf 7822122132367603810436) (lf 3219847) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12349530262) (lf 119311441764505) (lf 17248936145)) (node (node (lf 2214830101) (lf 14630469639) (lf 2214830101) (lf 2214830101)) (lf 55531042086981) (lf 139103053717709) (lf 3162371)) (node (node (lf 88255274414894044227608580) (lf 123156577386536) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 119311039013063) (lf 57731139264549) (lf 3408169)))) (node (node (node (node (lf 1335429) (lf 3473717) (lf 1335429) (lf 1335429)) (node (lf 96218610196643) (lf 14228570196) (lf 96218610196643) (lf 96218610196643)) (lf 120410416439491) (lf 1062977070777794724)) (node (node (lf 1187857) (lf 3514795) (lf 1187857) (lf 1187857)) (lf 11879686309) (lf 5839151123) (lf 1941613)) (node (node (lf 7896026205551489900678) (lf 12080685108) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1548349) (lf 9150593986187843141784) (lf 25233924200)) (node (node (lf 14966595743) (lf 1491089) (lf 14966595743) (lf 14966595743)) (lf 47833655337027) (lf 123710025195727) (lf 3195149))) (node (node (node (lf 1351813) (lf 3260741) (lf 1351813) (lf 1351813)) (node (lf 22542605918217) (lf 15704997994) (lf 22542605918217) (lf 22542605918217)) (lf 13758980293) (lf 130857454854310)) (node (node (lf 5570224147) (lf 3391851) (lf 5570224147) (lf 5570224147)) (lf 1369121227708629008) (lf 120960776315076) (lf 130307900350637)) (node (node (lf 119309428007063) (lf 15301910628) (lf 119309428007063) (lf 119309428007063)) (lf 1135011022429913244) (lf 53332555816989) (lf 2072811)) (node (node (lf 1008894837821505680) (lf 15436226662) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 127007486189767) (lf 12986944728738600452128) (lf 3211543))) (node (node (node (lf 7379382255801213173892) (lf 3178833) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104984289445) (lf 126458065109076) (lf 128104984289445) (lf 128104984289445)) (lf 7449731147) (lf 13282196222757367775272)) (node (node (lf 83418980840616371454885892) (lf 3473779) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 103916265447589) (lf 122610110881991) (lf 16040943823)) (node (node (lf 120407060603027) (lf 12080021511) (lf 120407060603027) (lf 120407060603027)) (lf 13624713411) (lf 123709890978005) (lf 16980484317)) (node (node (lf 93469629776035) (lf 125354526933016) (lf 93469629776035) (lf 93469629776035)) (lf 57729259970569) (lf 9445746397715736690848) (lf 3211553))) (node (node (node (lf 1679517) (lf 3359067) (lf 1679517) (lf 1679517)) (node (lf 1053937981860438178) (lf 138553095848026) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 53331750395977) (lf 128108474212521)) (node (node (lf 47830433718291) (lf 3441021) (lf 47830433718291) (lf 47830433718291)) (lf 101717107974313) (lf 136903762043081) (lf 15906709713)) (node (node (lf 6241361941) (lf 15301640199) (lf 6241361941) (lf 6241361941)) (lf 112713432342723) (lf 9298167940976811344028) (lf 3227907)) (node (node (lf 99517413499043) (lf 136350717116456) (lf 99517413499043) (lf 99517413499043)) (lf 8560262142083443769540) (lf 59930430971973) (lf 3522857)))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 127005338443943) (lf 15302312036) (lf 127005338443943) (lf 127005338443943)) (lf 1053962173263995074) (lf 61029808136231)) (node (node (lf 663569) (lf 3424613) (lf 663569) (lf 663569)) (lf 15906218149) (lf 51132995625029) (lf 68726792478797)) (node (node (lf 18143619768329) (lf 1523845) (lf 18143619768329) (lf 18143619768329)) (lf 8389107757) (lf 52232909905995) (lf 25233924200)) (node (node (lf 999887088878043286) (lf 13422960712) (lf 999887088878043286) (lf 999887088878043286)) (lf 56630687899719) (lf 122610245099727) (lf 3326221))) (node (node (node (lf 319495) (lf 3227975) (lf 319495) (lf 319495)) (node (lf 10920940892388331929636) (lf 117661166649416) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 15906513101) (lf 130857387475110)) (node (node (lf 10403111059) (lf 3195245) (lf 10403111059) (lf 10403111059)) (lf 797232803100295312) (lf 120960574849172) (lf 16980484301)) (node (node (lf 7969714099905612644488) (lf 15704563818) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 499745) (lf 68725718605901) (lf 1925307)) (node (node (lf 2617548835) (lf 16644186232) (lf 2617548835) (lf 2617548835)) (lf 127008023044291) (lf 141302345490653) (lf 3408153))) (node (node (node (lf 630801) (lf 3375445) (lf 630801) (lf 630801)) (node (lf 8560081976655523119240) (lf 119861129461846) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 14027448519) (lf 128108608659625)) (node (node (lf 99516339626131) (lf 3375481) (lf 99516339626131) (lf 99516339626131)) (lf 846777897163456660) (lf 122060287959238) (lf 131407411994831)) (node (node (lf 837756402579759250) (lf 1523719) (lf 837756402579759250) (lf 837756402579759250)) (lf 46734143692867) (lf 121510733455565) (lf 1153060608667254972)) (node (node (lf 55528894275619) (lf 138548666662936) (lf 55528894275619) (lf 55528894275619)) (lf 99135754491495030974873608) (lf 6778806339) (lf 3195173))) (node (node (node (lf 647175) (lf 3178845) (lf 647175) (lf 647175)) (node (lf 1417261) (lf 136354475212896) (lf 1417261) (lf 1417261)) (lf 15101206735) (lf 136904835670185)) (node (node (lf 100615582834835) (lf 3383707) (lf 100615582834835) (lf 100615582834835)) (lf 136901614297257) (lf 136904298930389) (lf 15638077617)) (node (node (lf 10537361557) (lf 15704580202) (lf 10537361557) (lf 10537361557)) (lf 125907840311491) (lf 1826911) (lf 3326211)) (node (node (lf 125905692598437) (lf 109963242962996) (lf 125905692598437) (lf 125905692598437)) (lf 8560262142083443769480) (lf 13134568226422340206660) (lf 3326251))))) (node (node (node (node (node (lf 286727) (lf 3195187) (lf 286727) (lf 286727)) (node (lf 8412526037914533249156) (lf 125356405981236) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 58829979639883) (lf 130307766132933)) (node (node (lf 1302663) (lf 3277151) (lf 1302663) (lf 1302663)) (node (lf 7315267629) (lf 138553766936676) (lf 7315267629) (lf 7315267629)) (lf 8265082710607389065360) (lf 59930565173323)) (node (node (lf 100615985488019) (lf 1089553) (lf 100615985488019) (lf 100615985488019)) (lf 136901614182553) (lf 136904298930377) (lf 1153052362061512880)) (node (node (lf 14832378013) (lf 10200743953) (lf 14832378013) (lf 14832378013)) (lf 125908377247941) (lf 6510338127) (lf 3514795))) (node (node (node (lf 1089541) (lf 3522881) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 13423296584) (lf 127005875364007) (lf 127005875364007)) (lf 5436448837) (lf 13208364209916567142438)) (node (node (lf 1204243) (lf 3408231) (lf 1204243) (lf 1204243)) (lf 16040468655) (lf 1531270608053633044) (lf 13429788191944845393964)) (node (node (lf 1261025489527685128) (lf 14362001413) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 103916399665325) (lf 12765570287405265141786) (lf 136904835801273)) (node (node (lf 6509830169) (lf 14630469649) (lf 6509830169) (lf 6509830169)) (lf 98530627489893313900199942) (lf 1008928926440472734) (lf 3293455))) (node (node (node (lf 1630343) (lf 3424585) (lf 1630343) (lf 1630343)) (node (lf 101716168335525) (lf 128656283091016) (lf 101716168335525) (lf 101716168335525)) (lf 1695823) (lf 66527500755017)) (node (node (lf 46732801122323) (lf 3285391) (lf 46732801122323) (lf 46732801122323)) (lf 33538661834789) (lf 52232641372183) (lf 1957999)) (node (node (lf 1269787) (lf 139271) (lf 1269787) (lf 1269787)) (lf 4765294659) (lf 68725987057741) (lf 208915598770268)) (node (node (lf 3422871587) (lf 12215058456) (lf 3422871587) (lf 3422871587)) (lf 1646665) (lf 141302345474209) (lf 3162395))) (node (node (node (lf 9887797121271134814212) (lf 3539285) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 163830185680930) (lf 136353804124246) (lf 163830185680930) (lf 163830185680930)) (lf 16040714443) (lf 136904835915945)) (node (node (lf 117110136316053) (lf 3506553) (lf 117110136316053) (lf 117110136316053)) (lf 846777897163456660) (lf 123709622509781) (lf 16040960177)) (node (node (lf 1946378261) (lf 14228185172) (lf 1946378261) (lf 1946378261)) (lf 46734412161093) (lf 123709890928797) (lf 17249050849)) (node (node (lf 88253503491431971867082756) (lf 116559507521576) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 119310502125765) (lf 7181459523) (lf 3227943)))) (node (node (node (node (lf 548899) (lf 3375413) (lf 548899) (lf 548899)) (node (lf 56627600613411) (lf 138550545711156) (lf 56627600613411) (lf 56627600613411)) (lf 12175328519692063703115) (lf 129757943210148)) (node (node (lf 1695903) (lf 3408225) (lf 1695903) (lf 1695903)) (node (lf 11879686315) (lf 136355146301546) (lf 11879686315) (lf 11879686315)) (lf 5704933395) (lf 13355929156955920744490)) (node (node (lf 6715326495144419672198) (lf 11274616837) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1116994424628641944) (lf 8265118743802991411352) (lf 679987)) (node (node (lf 8117414157133615939732) (lf 12080021521) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8412670172895966150788) (lf 6376054863) (lf 3211529))) (node (node (node (lf 565253) (lf 3178821) (lf 565253) (lf 565253)) (node (lf 8486322024707295297670) (lf 15033909344) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 7315497029) (lf 128108608413863)) (node (node (lf 5570207763) (lf 3539303) (lf 5570207763) (lf 5570207763)) (lf 1071953480082866342) (lf 121510599237781) (lf 15906726093)) (node (node (lf 119307280507029) (lf 15033171973) (lf 119307280507029) (lf 119307280507029)) (lf 139100905971869) (lf 53332555817045) (lf 136904768684216)) (node (node (lf 123705863954585) (lf 15301640209) (lf 123705863954585) (lf 123705863954585)) (lf 118210990497987) (lf 53332555735073) (lf 3227925))) (node (node (node (lf 79791760605864921497911300) (lf 3162443) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128105521160359) (lf 119860995244116) (lf 128105521160359) (lf 128105521160359)) (lf 7449747535) (lf 66527500738601)) (node (node (lf 46732801187861) (lf 3359091) (lf 46732801187861) (lf 46732801187861)) (lf 1387141674136125460) (lf 1540278906820018198) (lf 7449927759)) (node (node (lf 102815008792731) (lf 10201653272) (lf 102815008792731) (lf 102815008792731)) (lf 6644359235) (lf 105180088500219139439820828) (lf 1711436585126035516)) (node (node (lf 11208532131) (lf 117657945423896) (lf 11208532131) (lf 11208532131)) (lf 57729796874311) (lf 8302034753247350751392) (lf 3490077))) (node (node (node (lf 1286277) (lf 3473751) (lf 1286277) (lf 1286277)) (node (lf 129204361715875) (lf 126458467762266) (lf 129204361715875) (lf 129204361715875)) (lf 8781650092566125297862) (lf 15638241449)) (node (node (lf 7822230220957683957892) (lf 3375485) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 101167352037526) (lf 123709622509769) (lf 17248936113)) (node (node (lf 4093911069) (lf 14630838362) (lf 4093911069) (lf 4093911069)) (lf 97926090784102505085681668) (lf 139103053717661) (lf 3187075)) (node (node (lf 95119098552483) (lf 125355600674856) (lf 95119098552483) (lf 95119098552483)) (lf 119311039013061) (lf 59930162520133) (lf 3424553)))) (node (node (node (node (lf 1597573) (lf 3506485) (lf 1597573) (lf 1597573)) (node (lf 100616656707747) (lf 14362787926) (lf 100616656707747) (lf 100616656707747)) (lf 981897982156300482) (lf 1892455)) (node (node (lf 139273) (lf 3539297) (lf 139273) (lf 139273)) (lf 12685025453) (lf 6107586627) (lf 68726792478821)) (node (node (lf 7896026205551422750854) (lf 1490949) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4094074925) (lf 9150593986187708924056) (lf 25233924200)) (node (node (lf 10671579287) (lf 1523729) (lf 10671579287) (lf 10671579287)) (lf 56629748359235) (lf 123710025195679) (lf 3244301))) (node (node (node (lf 1613957) (lf 3342661) (lf 1613957) (lf 1613957)) (node (lf 26940786663433) (lf 16644522104) (lf 26940786663433) (lf 26940786663433)) (lf 14832738507) (lf 1071984270166769830)) (node (node (lf 3422773267) (lf 3441003) (lf 3422773267) (lf 3422773267)) (lf 11879702701) (lf 990910679573102740) (lf 16980484325)) (node (node (lf 101715631349909) (lf 15435874309) (lf 101715631349909) (lf 101715631349909)) (lf 1135011022429847708) (lf 51133398294605) (lf 2072795)) (node (node (lf 1008894837821472912) (lf 15704342545) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 127008023060679) (lf 1585320401457250336) (lf 3227927))) (node (node (node (lf 7379454313395251101828) (lf 3211601) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716705222793) (lf 128657088397396) (lf 101716705222793) (lf 101716705222793)) (lf 6375989319) (lf 15638257893)) (node (node (lf 86321931657363) (lf 3506547) (lf 86321931657363) (lf 86321931657363)) (lf 103916265447573) (lf 122610110881943) (lf 16040943791)) (node (node (lf 102815008776339) (lf 12080701492) (lf 102815008776339) (lf 102815008776339)) (lf 13624729795) (lf 123709890977997) (lf 16980484285)) (node (node (lf 1351717) (lf 126454038577176) (lf 1351717) (lf 1351717)) (lf 57729796874249) (lf 9445746396616225063072) (lf 3277089))) (node (node (node (lf 1679533) (lf 3391835) (lf 1679533) (lf 1679533)) (node (lf 1053944579064430763) (lf 125359358771296) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12396576851988690042896) (lf 16712016073)) (node (node (lf 1252013892092182534) (lf 3473789) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 101717107974297) (lf 119311441666201) (lf 17248919761)) (node (node (lf 6241624093) (lf 15435874311) (lf 6241624093) (lf 6241624093)) (lf 117111478853827) (lf 9298167940976811278492) (lf 3252619)) (node (node (lf 125905692565667) (lf 138549740404776) (lf 125905692565667) (lf 125905692565667)) (lf 7969930299079227113608) (lf 59930430971941) (lf 3162411)))) (node (node (node (node (lf 1335443) (lf 3408193) (lf 1335443) (lf 1335443)) (node (lf 127005875314855) (lf 15436529766) (lf 127005875314855) (lf 127005875314855)) (lf 1053962173398212802) (lf 13208364209916567371846)) (node (node (lf 1187977) (lf 3457381) (lf 1187977) (lf 1187977)) (lf 15906349229) (lf 46734814781461) (lf 68726792478765)) (node (node (lf 18143619751945) (lf 13422362629) (lf 18143619751945) (lf 18143619751945)) (lf 8389107741) (lf 52232909840411) (lf 25233924200)) (node (node (lf 1318945) (lf 14227767313) (lf 1318945) (lf 1318945)) (lf 47834057990211) (lf 122610245099679) (lf 3162383))) (node (node (node (lf 581639) (lf 3260743) (lf 581639) (lf 581639)) (node (lf 10920940888539839889416) (lf 119860189937736) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 14832738501) (lf 1908841)) (node (node (lf 84672462880915) (lf 3244397) (lf 84672462880915) (lf 84672462880915)) (lf 3557187619) (lf 990910679573102740) (lf 16980484269)) (node (node (lf 7969822190145161576596) (lf 16643981317) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 401441) (lf 68725718605853) (lf 1794235)) (node (node (lf 2885984291) (lf 16912449553) (lf 2885984291) (lf 2885984291)) (lf 127008023109831) (lf 141302345490641) (lf 3424537))) (node (node (node (lf 237573) (lf 3391829) (lf 237573) (lf 237573)) (node (lf 8560118005452542083208) (lf 123159664394326) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 14966989007) (lf 16712016103)) (node (node (lf 117108525670547) (lf 3408249) (lf 117108525670547) (lf 117108525670547)) (lf 103366442524836) (lf 122060287959190) (lf 131407411994799)) (node (node (lf 981871590655615122) (lf 1523847) (lf 981871590655615122) (lf 981871590655615122)) (lf 55530236715075) (lf 139103053766869) (lf 909407)) (node (node (lf 29140078370853) (lf 98967321215016) (lf 29140078370853) (lf 29140078370853)) (lf 12101532526851584983048) (lf 6778806307) (lf 3227941))) (node (node (node (lf 148439304372230) (lf 3195229) (lf 148439304372230) (lf 148439304372230)) (node (lf 3288703019) (lf 138553498501216) (lf 3288703019) (lf 3288703019)) (lf 123709085556937) (lf 9150634525732254580904)) (node (node (lf 118207768879251) (lf 57349) (lf 118207768879251) (lf 118207768879251)) (lf 136901614297241) (lf 123709622493337) (lf 1153052362330144976)) (node (node (lf 12684861595) (lf 16643981319) (lf 12684861595) (lf 12684861595)) (lf 125908377182403) (lf 53332690034775) (lf 3350935)) (node (node (lf 125906229469349) (lf 116560312827956) (lf 125906229469349) (lf 125906229469349)) (lf 8560262142083443753096) (lf 13134568226422340206628) (lf 3178801))))) (node (node (node (node (node (lf 548871) (lf 3227955) (lf 548871) (lf 548871)) (node (lf 8412526040113556504708) (lf 126455917625396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 58829979607107) (lf 128108474179749)) (node (node (lf 1433735) (lf 3318163) (lf 1433735) (lf 1433735)) (node (lf 4094009381) (lf 128658296356966) (lf 4094009381) (lf 4094009381)) (lf 5839167571) (lf 61030076801099)) (node (node (lf 118208171532435) (lf 1187973) (lf 118208171532435) (lf 118208171532435)) (lf 833265998702641304) (lf 123709622395033) (lf 1153051262549885104)) (node (node (lf 12684861589) (lf 10201735192) (lf 12684861589) (lf 12684861589)) (lf 7822338331541218279556) (lf 52232909938767) (lf 3547567))) (node (node (node (lf 73733) (lf 3547567) (lf 73733) (lf 73733)) (node (lf 6715398561535624495238) (lf 14228602964) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 6241787981) (lf 13208364209366475784230)) (node (node (lf 1543675923) (lf 3424615) (lf 1543675923) (lf 1543675923)) (lf 11745452199) (lf 12544200348022960848916) (lf 13429788191944442740780)) (node (node (lf 1261025489527668744) (lf 14362386518) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 103916399665309) (lf 14967087323) (lf 140754200363224)) (node (node (lf 10625756950164750401552) (lf 14630920282) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 98531217785703672605851654) (lf 1004422578034032798) (lf 3326223))) (node (node (node (lf 40134926082057) (lf 3457353) (lf 40134926082057) (lf 40134926082057)) (node (lf 92919941079177) (lf 136352864600136) (lf 92919941079177) (lf 92919941079177)) (lf 5436465227) (lf 66527500754985)) (node (node (lf 29139004497941) (lf 3309935) (lf 29139004497941) (lf 29139004497941)) (lf 33538661834773) (lf 1540282755446358086) (lf 7449960551)) (node (node (lf 50029725442067) (lf 1187847) (lf 50029725442067) (lf 50029725442067)) (lf 5033730115) (lf 68725987057693) (lf 208915598770236)) (node (node (lf 6644097059) (lf 12483493912) (lf 6644097059) (lf 6644097059)) (lf 44535120453701) (lf 141302345441489) (lf 3195163))) (node (node (node (lf 1286289) (lf 3359063) (lf 1286289) (lf 1286289)) (node (lf 102816082665643) (lf 138552827412566) (lf 102816082665643) (lf 102816082665643)) (lf 14966972615) (lf 128108608430249)) (node (node (lf 117110136348821) (lf 3539321) (lf 117110136348821) (lf 117110136348821)) (lf 101717107859607) (lf 119311441764553) (lf 17248936169)) (node (node (lf 4093878299) (lf 14362001415) (lf 4093878299) (lf 4093878299)) (lf 55530505183301) (lf 139103322218701) (lf 17249018081)) (node (node (lf 88255274378863047984037892) (lf 117659019165736) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 128106595147973) (lf 7181459491) (lf 3309863)))) (node (node (node (node (lf 9518817198302440767492) (lf 3391797) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1324080283297005574) (lf 1523894) (lf 1324080283297005574) (lf 1324080283297005574)) (lf 120410416455883) (lf 127558718357668)) (node (node (lf 1695919) (lf 3440993) (lf 1695919) (lf 1695919)) (node (lf 11611234469) (lf 138554169589866) (lf 11611234469) (lf 11611234469)) (lf 6107619411) (lf 13355938164155175485482)) (node (node (lf 7895918115861830975622) (lf 11275378728) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1116994424494424216) (lf 9150593986187843240088) (lf 203416228479026)) (node (node (lf 10805829787) (lf 12080783412) (lf 10805829787) (lf 10805829787)) (lf 8412670172896167501956) (lf 12913153249393756520526) (lf 3227913))) (node (node (node (lf 1122437) (lf 3195205) (lf 1122437) (lf 1122437)) (node (lf 1384489) (lf 15302344804) (lf 1384489) (lf 1384489)) (lf 7315628109) (lf 131407143297191)) (node (node (lf 1812127763) (lf 3178857) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 119311307415701) (lf 15906726061)) (node (node (lf 101715631349911) (lf 15033475168) (lf 101715631349911) (lf 101715631349911)) (lf 851282596235411612) (lf 53332555817037) (lf 1153058409375531192)) (node (node (lf 123705863938201) (lf 15302008932) (lf 123705863938201) (lf 123705863938201)) (lf 127007083520195) (lf 1585320401457348688) (lf 3277077))) (node (node (node (lf 110512261243017) (lf 3195211) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716705222821) (lf 123159530176596) (lf 101716705222821) (lf 101716705222821)) (lf 5302214727) (lf 57731139051561)) (node (node (lf 83417800140907063963435012) (lf 3391859) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1387137825643986964) (lf 1540282755446259734) (lf 1648378493627318350)) (node (node (lf 120407194837147) (lf 11274616839) (lf 120407194837147) (lf 120407194837147)) (lf 97322144410151951708749891) (lf 105181121531399715726917660) (lf 1711436585126035516)) (node (node (lf 11476967587) (lf 119856968712216) (lf 11476967587) (lf 11476967587)) (lf 57729796874309) (lf 9445746397716005191840) (lf 3522845))) (node (node (node (lf 1417349) (lf 3490135) (lf 1417349) (lf 1417349)) (node (lf 129205167022243) (lf 128657491050586) (lf 129205167022243) (lf 129205167022243)) (lf 1712209) (lf 136904835899593)) (node (node (lf 7822230220957885309060) (lf 3391869) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 101167352037526) (lf 136904298930391) (lf 16040730801)) (node (node (lf 6241394717) (lf 15033171975) (lf 6241394717) (lf 6241394717)) (lf 97926681079912863791333380) (lf 9298167940976811344076) (lf 3195139)) (node (node (lf 99517145063587) (lf 126455112319016) (lf 99517145063587) (lf 99517145063587)) (lf 128107132035269) (lf 59930162520101) (lf 3457321)))) (node (node (node (node (lf 1204359) (lf 3522869) (lf 1204359) (lf 1204359)) (node (lf 127004935774371) (lf 14631223386) (lf 127004935774371) (lf 127004935774371)) (lf 1053955576194228418) (lf 61029942616135)) (node (node (lf 270353) (lf 3375461) (lf 270353) (lf 270353)) (lf 15906250925) (lf 6107586579) (lf 59930565189709)) (node (node (lf 1253401) (lf 1491077) (lf 1253401) (lf 1253401)) (lf 4094074909) (lf 1794139) (lf 3080313)) (node (node (lf 14966579355) (lf 1523857) (lf 14966579355) (lf 14966579355)) (lf 47834058006599) (lf 123710025162959) (lf 3260685))) (node (node (node (lf 73735) (lf 3162439) (lf 73735) (lf 73735)) (node (lf 26940786647049) (lf 16912957564) (lf 26940786647049) (lf 26940786647049)) (lf 14027432133) (lf 127558852591782)) (node (node (lf 10134659219) (lf 3457387) (lf 10134659219) (lf 10134659219)) (lf 11879702697) (lf 120960776315028) (lf 15906676941)) (node (node (lf 119309428007061) (lf 15436128358) (lf 119309428007061) (lf 119309428007061)) (lf 1135011022027194524) (lf 68725718605909) (lf 2072763)) (node (node (lf 1008894837687255184) (lf 15704662122) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 118211393151171) (lf 1585320401323032608) (lf 3277079))) (node (node (node (lf 237585) (lf 3260753) (lf 237585) (lf 237585)) (node (lf 6789194545579406164104) (lf 136353669906516) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 7449731143) (lf 136904835916005)) (node (node (lf 99516071190675) (lf 3539315) (lf 99516071190675) (lf 99516071190675)) (lf 101716973625493) (lf 119311441649815) (lf 16040911055)) (node (node (lf 120407194820755) (lf 1490951) (lf 120407194820755) (lf 120407194820755)) (lf 111063963566275) (lf 139103322218715) (lf 16980353213)) (node (node (lf 29139809902627) (lf 128653061865496) (lf 29139809902627) (lf 29139809902627)) (lf 12101532530700077023300) (lf 6913040483) (lf 3326241))) (node (node (node (lf 918828892453732484) (lf 3440987) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053944578930204834) (lf 126458870415456) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 12396644407632502292496) (lf 16712016041)) (node (node (lf 1252047976952643590) (lf 3506557) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 136901614297269) (lf 136903762043033) (lf 17248886993)) (node (node (lf 85837127663781805736280084) (lf 15436144742) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 125907571876035) (lf 9298154428528259072156) (lf 3260675)) (node (node (lf 125906229436579) (lf 12215287860) (lf 125906229436579) (lf 125906229436579)) (lf 8560226109437932765320) (lf 57731139018789) (lf 3195179)))) (node (node (node (node (lf 1597587) (lf 3440961) (lf 1597587) (lf 1597587)) (node (lf 100617059360931) (lf 15704965226) (lf 100617059360931) (lf 100617059360931)) (lf 1679437) (lf 13208364209916567371814)) (node (node (lf 1319057) (lf 3506533) (lf 1319057) (lf 1319057)) (lf 8707709976289488486564) (lf 51132995510293) (lf 68726792429645)) (node (node (lf 10330320810210796666888) (lf 13422862408) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 68723570810925) (lf 12765570287955625001034) (lf 141303956185305)) (node (node (lf 2214830105) (lf 14228267092) (lf 2214830105) (lf 2214830105)) (lf 56630151012419) (lf 1008928926708973774) (lf 3211535))) (node (node (node (lf 1122439) (lf 3342663) (lf 1122439) (lf 1122439)) (node (lf 10920940892388331929608) (lf 123158724870216) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 15906480325) (lf 66527500755045)) (node (node (lf 1220629) (lf 3309933) (lf 1220629) (lf 1220629)) (lf 3557187603) (lf 1761367) (lf 139104127590605)) (node (node (lf 7969822186296669536392) (lf 16644087928) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4094042145) (lf 53332555767885) (lf 138554170359994)) (node (node (lf 3422855203) (lf 16912621692) (lf 3422855203) (lf 3422855203)) (lf 7896134315035445444742) (lf 123709890961617) (lf 3473689))) (node (node (node (lf 368669) (lf 3424597) (lf 368669) (lf 368669)) (node (lf 8560118009301034123400) (lf 125358687682646) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 16040730831) (lf 15638257865)) (node (node (lf 117110136283283) (lf 3424633) (lf 117110136283283) (lf 117110136283283)) (lf 103366442524820) (lf 118761685827734) (lf 1076488969238724782)) (node (node (lf 981886983818403986) (lf 13422362631) (lf 981886983818403986) (lf 981886983818403986)) (lf 46734412128323) (lf 121510733455517) (lf 901214)) (node (node (lf 55528357437477) (lf 12215189544) (lf 55528357437477) (lf 55528357437477)) (lf 12101532530700077023240) (lf 7181492323) (lf 3309861))) (node (node (node (lf 1302673) (lf 3244381) (lf 1302673) (lf 1302673)) (node (lf 7315234859) (lf 126459138850916) (lf 7315234859) (lf 7315234859)) (lf 14027432137) (lf 1925227)) (node (node (lf 100615985504407) (lf 1089543) (lf 100615985504407) (lf 100615985504407)) (lf 101716973658265) (lf 136903762026697) (lf 1153052362330144944)) (node (node (lf 14832345243) (lf 16644104312) (lf 14832345243) (lf 14832345243)) (lf 117111747322053) (lf 6510338139) (lf 3416479)) (node (node (lf 125906229502117) (lf 117659824472116) (lf 125906229502117) (lf 125906229502117)) (lf 1663051) (lf 13134550210374361710628) (lf 3211569))))) (node (node (node (node (node (lf 286739) (lf 3277107) (lf 286739) (lf 286739)) (node (lf 8412526040113757855876) (lf 128654940913716) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12175256455500821782594) (lf 130307497435301)) (node (node (lf 1695879) (lf 3342687) (lf 1695879) (lf 1695879)) (node (lf 7315234853) (lf 136354877866086) (lf 7315234853) (lf 7315234853)) (lf 6107603027) (lf 13355938164705535475786)) (node (node (lf 118209782145171) (lf 10200743941) (lf 118209782145171) (lf 118209782145171)) (lf 1116994424628740264) (lf 136904298930329) (lf 811091)) (node (node (lf 14832345237) (lf 11274616849) (lf 14832345237) (lf 14832345237)) (lf 8412634141899923931268) (lf 6376087639) (lf 3383707))) (node (node (node (lf 172037) (lf 3359043) (lf 172037) (lf 172037)) (node (lf 8486285992611741450374) (lf 14362820694) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7315529805) (lf 131407277777095)) (node (node (lf 1812111379) (lf 3457383) (lf 1812111379) (lf 1812111379)) (lf 16040452267) (lf 1531274456545656852) (lf 15906726117)) (node (node (lf 88520954929301) (lf 14630469637) (lf 88520954929301) (lf 88520954929301)) (lf 139100906021045) (lf 999920078253801626) (lf 140754200363192)) (node (node (lf 88521357631641) (lf 15033171985) (lf 88521357631641) (lf 88521357631641)) (lf 98531217821735768159698950) (lf 1843297) (lf 3178773))) (node (node (node (lf 79790579942186610048679940) (lf 3490121) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104447402149) (lf 138551887888456) (lf 128104447402149) (lf 128104447402149)) (lf 5436465223) (lf 57731273269289)) (node (node (lf 46731190542357) (lf 3342703) (lf 46731190542357) (lf 46731190542357)) (lf 29140480991253) (lf 12617996332616565440534) (lf 61030076833871)) (node (node (lf 155033018785810) (lf 1187975) (lf 155033018785810) (lf 155033018785810)) (lf 5033746499) (lf 68725718556749) (lf 208915598639164)) (node (node (lf 3422904355) (lf 109961363914776) (lf 3422904355) (lf 3422904355)) (lf 57729259987013) (lf 123709622460577) (lf 3244315))) (node (node (node (lf 1417361) (lf 3408215) (lf 1417361) (lf 1417361)) (node (lf 102815948431523) (lf 123159932829786) (lf 102815948431523) (lf 102815948431523)) (lf 16040714439) (lf 16712016101)) (node (node (lf 6641530511650192507012) (lf 3187075) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12349530278) (lf 136903762043093) (lf 16040927441)) (node (node (lf 6241361947) (lf 14362402902) (lf 6241361947) (lf 6241361947)) (lf 55531042054213) (lf 139103322218653) (lf 141304157634784)) (node (node (lf 88255274414894044026257412) (lf 119858042454056) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 110514274869385) (lf 1876069) (lf 3375401)))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 1204357) (lf 1204357)) (node (lf 1324114368157466630) (lf 13423263816) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 120410282221763) (lf 129757741613220)) (node (node (lf 927837191354318982) (lf 3490145) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12684992683) (lf 138555109113976) (lf 12684992683) (lf 12684992683)) (lf 5839151171) (lf 1071986469458493610)) (node (node (lf 7896026202252887867526) (lf 12080021509) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 103366643761306) (lf 9150562459341049888920) (lf 2039929)) (node (node (lf 10805829783) (lf 1490961) (lf 10805829783) (lf 10805829783)) (lf 1630279) (lf 123710025195735) (lf 3178765))) (node (node (node (lf 1220741) (lf 3227973) (lf 1220741) (lf 1220741)) (node (lf 26940786663461) (lf 15436562534) (lf 26940786663461) (lf 26940786663461)) (lf 14027432139) (lf 130857454854342)) (node (node (lf 3422740499) (lf 3359083) (lf 3422740499) (lf 3422740499)) (lf 3288703017) (lf 121510330671253) (lf 130307900350669)) (node (node (lf 119307817394327) (lf 15301640197) (lf 119307817394327) (lf 119307817394327)) (lf 1135011022429913260) (lf 68725987057755) (lf 1153058409375531192)) (node (node (lf 725166411895472272) (lf 15435874321) (lf 725166411895472272) (lf 725166411895472272)) (lf 118211393167559) (lf 1585320401457348640) (lf 3162391))) (node (node (node (lf 6198790635083801870468) (lf 3342667) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318121808009) (lf 125358553464916) (lf 97318121808009) (lf 97318121808009)) (lf 6375989323) (lf 66527500509225)) (node (node (lf 83418980732527781374738436) (lf 3424627) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1387141674136010772) (lf 12617996332616565440534) (lf 16040943847)) (node (node (lf 102814874558611) (lf 11275395112) (lf 102814874558611) (lf 102814874558611)) (lf 13356277955) (lf 105181121531399715324264476) (lf 17249050845)) (node (node (lf 11476983971) (lf 123155503644696) (lf 11476983971) (lf 11476983971)) (lf 44535120437257) (lf 9445746397716005126304) (lf 3178785))) (node (node (node (lf 1417373) (lf 3539287) (lf 1417373) (lf 1417373)) (node (lf 837765199746654370) (lf 136354072559706) (lf 837765199746654370) (lf 837765199746654370)) (lf 53331750412361) (lf 136904835899561)) (node (node (lf 1237015) (lf 3416479) (lf 1237015) (lf 1237015)) (lf 12282282134) (lf 123709622509721) (lf 17248919785)) (node (node (lf 4093878293) (lf 15033491552) (lf 4093878293) (lf 4093878293)) (lf 97926681115943859833552900) (lf 8265136760400524181660) (lf 3219847)) (node (node (lf 125905424130211) (lf 128654135607336) (lf 125905424130211) (lf 125905424130211)) (lf 128107668906181) (lf 55531981545509) (lf 3506473)))) (node (node (node (node (lf 1335431) (lf 3277117) (lf 1335431) (lf 1335431)) (node (lf 100617059377319) (lf 15033876576) (lf 100617059377319) (lf 100617059377319)) (lf 1053962173398221003) (lf 61029808365639)) (node (node (lf 401425) (lf 3391845) (lf 401425) (lf 401425)) (lf 12684992677) (lf 1744981) (lf 59930565189677)) (node (node (lf 13745439023113) (lf 1523717) (lf 13745439023113) (lf 13745439023113)) (lf 8389107765) (lf 52233044189259) (lf 25233924200)) (node (node (lf 14966579351) (lf 13422362641) (lf 14966579351) (lf 14966579351)) (lf 56630151028807) (lf 123710025162911) (lf 3293453))) (node (node (node (lf 188423) (lf 3211591) (lf 188423) (lf 188423)) (node (lf 10920688686960707141640) (lf 116561655005256) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 14832771277) (lf 1071984270166769830)) (node (node (lf 10403094675) (lf 3178861) (lf 10403094675) (lf 10403094675)) (lf 11879686313) (lf 118761551593620) (lf 15906676909)) (node (node (lf 6789122479188201341064) (lf 15704342533) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 499761) (lf 51133398294557) (lf 1925339)) (node (node (lf 1335331) (lf 16643981329) (lf 1335331) (lf 1335331)) (lf 127007486173379) (lf 123710025212113) (lf 3375385))) (node (node (node (lf 368657) (lf 3342673) (lf 368657) (lf 368657)) (node (lf 8560118009301034123428) (lf 138552693194836) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 7449862223) (lf 128108608659657)) (node (node (lf 117108257235091) (lf 3252619) (lf 117108257235091) (lf 117108257235091)) (lf 103915996881045) (lf 122609976533143) (lf 16040911023)) (node (node (lf 120409073901723) (lf 1491079) (lf 120409073901723) (lf 120409073901723)) (lf 1613893) (lf 123709890977949) (lf 141304224653533)) (node (node (lf 55528088969251) (lf 136349643374616) (lf 55528088969251) (lf 55528088969251)) (lf 12101424440460528091144) (lf 7181475939) (lf 3424547))) (node (node (node (lf 647185) (lf 3490139) (lf 647185) (lf 647185)) (node (lf 1053944579064422562) (lf 128657893703776) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 14027448521) (lf 15638012073)) (node (node (lf 87421443301523) (lf 3539325) (lf 87421443301523) (lf 87421443301523)) (lf 101717107875993) (lf 123709622493385) (lf 17248886961)) (node (node (lf 10805813403) (lf 15704342535) (lf 10805813403) (lf 10805813403)) (lf 117111747289283) (lf 9298167940976408625308) (lf 3285391)) (node (node (lf 99517413531813) (lf 12483723316) (lf 99517413531813) (lf 99517413531813)) (lf 8560262138234951729288) (lf 59930162274341) (lf 3309867)))) (node (node (node (node (lf 1597603) (lf 3473729) (lf 1597603) (lf 1597603)) (node (lf 127005338427555) (lf 16644489336) (lf 127005338427555) (lf 127005338427555)) (lf 5167996997) (lf 108202919607636519910162470)) (node (node (lf 1450129) (lf 3539301) (lf 1450129) (lf 1450129)) (lf 11879702699) (lf 1531274456545771588) (lf 68726792429613)) (node (node (lf 1261025489527685140) (lf 14227767301) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 68723570810909) (lf 12765570287955625000986) (lf 141303956185273)) (node (node (lf 53328528777241) (lf 14362001425) (lf 53328528777241) (lf 53328528777241)) (lf 56630687883331) (lf 1008928926708973726) (lf 3244303))) (node (node (node (lf 1237127) (lf 3375433) (lf 1237127) (lf 1237127)) (node (lf 10920940892388331913224) (lf 125357748158536) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 15906611405) (lf 57731273498697)) (node (node (lf 29138736029715) (lf 3342701) (lf 29138736029715) (lf 29138736029715)) (lf 1378130076700524562) (lf 52232641470535) (lf 139104127590573)) (node (node (lf 7969822190145161576584) (lf 16912449541) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 175925887369248) (lf 68725987057749) (lf 2072701)) (node (node (lf 6644080675) (lf 92369177608216) (lf 6644080675) (lf 6644080675)) (lf 8486430125394151096454) (lf 141302345474265) (lf 3490073))) (node (node (node (lf 630813) (lf 3473749) (lf 630813) (lf 630813)) (node (lf 8560118009301034107016) (lf 126458199326806) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13893198023) (lf 15638257833)) (node (node (lf 99516339658901) (lf 3449251) (lf 99516339658901) (lf 99516339658901)) (lf 101167217803412) (lf 999917878962077846) (lf 17248936173)) (node (node (lf 1286173) (lf 13422878792) (lf 1286173) (lf 1286173)) (lf 55530505150531) (lf 123709890928845) (lf 17249050873)) (node (node (lf 55528894308389) (lf 12483625000) (lf 55528894308389) (lf 55528894308389)) (lf 12101532530700077006856) (lf 6913024067) (lf 3162407))) (node (node (node (lf 1433745) (lf 3277149) (lf 1433745) (lf 1433745)) (node (lf 3288703013) (lf 128658162139236) (lf 3288703013) (lf 3288703013)) (lf 15101206733) (lf 61030211084387)) (node (node (lf 118208171548823) (lf 139269) (lf 118208171548823) (lf 118208171548823)) (lf 136901614280873) (lf 119311307448473) (lf 1071986469257216176)) (node (node (lf 10805813397) (lf 16912449543) (lf 10805813397) (lf 10805813397)) (lf 125907840344261) (lf 53332690001999) (lf 3449251)) (node (node (lf 6641602578041397330052) (lf 119858847760436) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 58829979623499) (lf 13134568224772871192612) (lf 3309873))))))
set_option maxRecDepth 524288 in
private def p2458733 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x313618b8746989703241654c4986ce17e4623ca9f113131161b385f9168a127a621c07b0d9a1e8c44288c49577040455d484b91ce212a198c35108620e2a197c33100de0cba620c1cb05ca0b7a61fc21b04b930f621c84350c1130ee36b821f0c61304e1dd8c12987310ec1c24c37877230d431784e10dae1b54084808e986b007c1dc862f0c6a1b5c1124c3389e2140c52d4c3188760e2a617c6d70e0530b604e80a1134226a427685d0985718ec0188033123a19343068930985301140924c27984e290432689ec984f18fc32089e0984b1ccc2be8a6e915f1d2c4758787115e232c34385190e19308e1d8862e97b713a426e480d970e2f6c4878029004e203438a4c21876613725e1c65f0e09203646d877d101a2f0a60fc48107f1307638282a30df5306e10982ea9833086c1754c1797121c4260ac8c91089304e36a862e98231a443044c0f8af616ba606c9370d2624ba605cb3f11b5301e43087130f06238a5edcc0701de2f6a604c0ef05d1301e3f6890705e6244a601c381096d3006180872897ef0c043934b0b9616186a5c2cb8512452fd610482ea97e31e1c43284c4979313d43954bbb97e618825c3c93b170e1fb44838bc912463004393872917ee14045dd4bc98fda241c27a8c030e512e1e49d8b8717ea243c3f6890717e214045e44bf198062fd4487872b0ebe2fc2602c6730e55300e3f6890718030bec4894bc9923e1d7c49f83170a7e2f225f8c029004e24fc18b8bf116760b3a5e4c029004e2f225ffc31716512ff646f886897f72b042624bf991f221925fbc85f0f02226c5f84bf581de2df44894bf395da22525f8c63b0cb6199c592c933164a24ba5f7c1fb17db19ac3054beb8732186a5f4c1fb0cd61a9c3054ba388922e8a5bac02b004e2dd2443c8870f4b01ec3bd87a497cf228447c883e97872f0c1674be58e420ba25f1c1a302492f8642d88ef11152f7e38584a297bb0d3c1df4bdb85d2244a5ecc6cb0eb92f5e1c784e097ab0bd43954bd38d6a01d25e8c8e504761fc63c287f0979f1a9c37f47eb91be1faa5e6c2f9179719d43954bc9859e2ece5e28746975b2d1c57547ed8fda2eb45d9893a964b00ac0148b24978f0e043044aad8d722ab25d6c7ed122603bc5be8bad121d2f1654e880e975b2eb45e1c317163f2c7c48b4b0b961622a25e0ca9d10b92efe2ea861a977b17543104bbb970a247a5dcc21b0c612ede5cb87e8976b0ecc3174bb3804e00945d8c125175f1efc3c188e30e292eb60148027004a04941678bab97421ee25d4c77f11192e9e17a8728974b160c2d98ba388961d725d0c8ef10192e7e3218716973b163c26d4b9b8cea1c9a5ccc841172f23bc44b4b9591c62e4e44887be972319cc3924b8f869e12c25c6c6c50c492e2e1be84b097131dfc46e47c391ce1f0a5b5c67916792c5e47487c48fdb244c58b80ef06760ce40148027004a1fb438a893b16fa243c167880d0efa1fa411b890b05f20ba23f6c029004e009446d88e10efa1e0440687ed059e08dc4878b6b12152e1e3b2892a970b00ac0138b7e9707199c3924b81870601d25bfc48509452df617a82e896f71e043f64b7986ee12c25bbc6bf00e92dd629f84a696e71d1c5b8c8db16df23bc4764b6d8efa23b43a34b6b85e20ba25b4c4e70e552d9e273872896cb0bd45b24aff8056009c57f4b658eca1ca25b1c65b0e492d86278872496bf19d459e4afb95f608ea590cb210fd92d762cd84e096b707ec16d4b5996a620325abc2f905d520563c2881496ab216c5a9c77d16a3236c38a4b4f91b623bc40682cc969b0bc41754b4b8f0621825a4c38f09b92d1e2518b459136232442f4b4390c22d064488812967f23bc42d4b3d85fe1caa59dcac510212ce62768af0966f1acc3054b358bba2cce362861a9663186c597caed11b12cb62fe8b2b959e1c5a594c52f0e8d2c9e1cb861a964b17542fe4b23908a2c8646488e0963f1cd449f4b1d91b21c5258dc8d70fc52c6610482ee962f082407782ef12252c5626284550eb91dbe3b787c5028d2c4e014802705992c461d98afc95f72bec3f64b0f87020fea586c6550e492c2e1ed88478f06211a584c4fd0e492c1e1d084c508ae186a582c3b30c6920e646b8838960717743864b01871e186a57fc48709452bf627284dc95f71e04470871695f31e1c46c8716959b2b344064aef805600945774af785ea0baa57ac4ed15e7196c578c7650e492bbe1ed844707bd2bb647c88a095d70d9c2fe4ae98baa17ea573c4870e192b9627384da95c7212c473882a95c31834305843d0d6e01d256fc60d0c1610f41c24add842a198c31a4adb90b6225c25185fd017a074c1704ad98bae1a4c3434ad78bae1a4c554868715ab23ac569c8f9115d2b462eb868c959f225c566c8ef11b52b2e4e780c914012b2646488a695472a8c0064ac7817a1282562c78111352b0e1b3849e95832af44324abf8efa216c2504abd8f0e2162557c00d03c22aba55dc4f309b92ae63ce8ab780c61dbc3c84ab58ed6030c559c76900192ac60068aaf80c61da4473878e95572aac3cd4aad8d7601d2555c8e710a12aa618b8744954f0ecc26c4aa586ce28f2551c07b0eda23a43ce4aa18f3a01ea54fc743153b1dfc4784a9b919623e446c4a998202137254bc3b3152b086c31a4a9381c612da548c02f016e05e40ac807d00e9) (q (ReplayFast.packedGroup 6 0x2a76090811f008a068c4cc85031351225e0ef8c71131121162438ae709462af44654817813e026c33a825e8f1f2a7444c478385ea0b6a3b9c09f01360be412f476b96a60c823b4c63d0e210f2629484b8864326d447683c913120c840ef898d06221ebc64d43218792262456d81df131a074c190898501c60b82190c3c91312077c4c681d305c2320c4dc877307922624325871711c61e0c3df88e10f02211456d81d703ba225c4da85d7128a240404880bd191a03c41908125034606744d484f713321ddc00687690ed61e3c031869510030d942fc477786b60e441ed4321879226240ef8773136a320c4dc8adb0c961c5c47187830f7e02f464680f111ba1dfc44681d703ba23b446688970bae25144808091008a04644cc84f71352324c4008321137a323c386878f091e2aca190c90101221cfc2c085af0b6605cc21280630f2a1ddc40b8320900326d44808091132a0afc400876b0f1e323c64ac7351379323e2eb8693063617e43a1842900c53236090811f008a266427b81a31351321639985a495b7320c4dc87730792262432581df131a225c42d81d3136a0194482899d090a325c64a89a915b6323416f82db06ce02f41888999094214144c280e901461c5c46e88e30efe1e0c40e87bf191d2b6e4da885b11da0f244c481dd03ae077c4c68c830ee6225c4dc864b133a325c64a85d7090a074c4a28901012201944828ca5137a32744c28c85194e0b8456d80e906c2028c00687690ed61e3c0318537193d321664b8c8509420d846444ca7936a074c42d889711da0f244c481dd03ae077c4c68c831372192c3b98c95194a326e64d89bc991f075c0ee8945120202441b0849d001a1da43b5878f00c606746474ca59352267464b84850bae2514480809100ca241434985f918ba0d844cc8505130a3224250854900c61e3c3b58769001a028c07482e106221eba64ac99d090a12f40e985a70a1a325425080bd193a0b7a64ac53f137a327464d82da8ee70f244c481df131a268464a8773193b0bcc4c847739342320c4dc83c91312077c4768897136a175c3b9899d193a26f43498c5d133213ac4d48ca18a7e1d0a64ec897079226240ef81dd03ae320c4d08c950ee626744c289b90c96263442d89b50bae01944828c9d017a0b4c07480a3194226a4275899918ba0d9c3488c850a52328e3b187589943325c4a28901012232841b0800d0ed21dac3c780630a8212842438c9e994332142958c9f8e66269264ec3c91312074c0ef898d05c2326e19389948ee726144d089891372192c24b84e509c626644d4871711ba238c3bf8783111a1efc3b947af8d261d123b9c045128a240404881a3024a048c05280f50f5e1ecc3b587730f4e1e7c068807b02e211bc2da4c95879226240ef898d11da074c4da8c95137a1a4c3a2831105b532561e48989190626e432581df131a075c0ee889710b6074c4da89451202024464a898509e613a42778999133a26a41b38c9705be02f425384a30a823266244848b156132561e48989190626e432581df131a216c0e98c9509c626a416d8c8b0622324a64ac1df131a074c4ce82db0622322c64a4c978bae1a541b485f8992b192c050809d192626a43b184eb13320d9c25384a30a52121c2e7858f1349324e0d1871b11ba238c3bf8783103a1efc647c33f046a0492642c5d70bf2129c24f86951925320e1e4898903be263444b885b03a626d42eb8c85190e323c4d084f1133219346414c9389123222647cc8d133a13f44cc864d191d324632d875f0e4d323e4da85d7190717e434886931905323624284a3191702f416f4c538142027c6294c89928a240404880c1018e2ac2642c5f7079226240ef898d11da074c6428c8785ea2642642c5e700d2019c64286c10ea60b6a641cc831379321616d831119061d144de4c838142027c040807f0ebe1c14640c7010cb61b721e4c3c91362074c04f809b0cbe096463dc21b132131de0ce80c5023d1db6474876c96ff068c19f4ab983421fe655c807a8ef71fe4203877b109d1f8e36086fe84ff0a1413f833e8793216c0e989b50bae2dfc1e48c770e4226e438888d90f0e228463d898d03b21b141168945013e026c048861d0c36082412c867713320e5c03d879f0ee61f8c1064c7f8d1a1a24210840698fb1a4c5544c7b936a31dc63cc2f1132131de2eb809f0136095412f82090e3a26e438888d90f0e2284639c6c50c3931be17f825e8793184c42d80a1013e020403f8b7f07921a446374b7f83a6027c04d863b0c7a18fc2fa825f1372266417f84fd09e214244c6899d1342261430fc0c916fd0f2644b89b50bae17e44da85d703a60d5c30f899906ce267463989b90e2e238c3c187bf11ba1dfc44688d90f0e2284362861b071e0e641e283c91342138c27489a9130a068c2d981230af203bc2704c758346048a639c09f013619d412f8c7185f2264230fc6130142027c04d808100fe251c33b870304b20fd412f86c304120e3c30f88a10f0e236438b89b905f213c4115801f078131be36e870098db19943174c6b84360bba634c78f00c5319e2fa84a298cb0c5c631cc4f0e8d2a7e54f88dc98c3121462fc0c9094131763248c5b86ce17e262ccb470bf1315e1c7835707e92ace3b58ab298ab0e642624c5198a2238a629c6910e0931465a584a0989f23c43bf88dd0e29) (ReplayFast.packedGroup 6 0x15dc03280690a521c642d385bf0eaa268461684e309d626e44ce85751332121c3e289ad0ea232025a0c1fb0cb21832430c86116820b2a653c357093d1d46050809f00fe020439887510dba194c3824c818d66028404f87008f8b19241b38787980e127a3aac719134a01940348529091a1f144dc84f90a0e140c4ce8575130a26643aa89ad06ce127c42c88f910ca161c65889b1198e0f46640898d01921b3c1e847558f8a26e403480650e3213e42ba85031332141c4c2899d134a12342df85290b0e342c4c68991130a14a417a8727194e1d543c34d0b8192323c653885911f22194262838f073226c4684cc7b0c5d1f164d285870f89321e2eb85fa8f3f1e7c03d4a9f953e1c42598c3990995216e59887108f8b1c644d2848d0b7e251404885290e2a236c46c88ef11f2216c43988650a3e1d7426284c908aa02b403d879d11d21f14684899d0ac2321c4de4d09991e340e0b18146914f194c3044719934a019403489a90ade15cc4538501137213a44d081151a0614a4246857b0eba1b0c4a280910eae18ec38c88db11b223bc47c887310ca147428f84c5089a02b4680c07b0f42230c3da80f2953b131438d83cb0b59229e4d480a1013e34044dc84fd09ce26644d0848d0af61d7c453865b0ea21c12453c75f0142027c4d88399098a21ac46488a718f61d5c38086670d5226b44da85d5153934064c289a90afa341446f88dd1a01341e33589889a0b14a44468cba9a0715f42748501134226e424684c910ca23e446c8d018eba1b0c675875699ff1b0c3804cfd834616bc5d4871a911f22444474cfb87e6266256acad50d11189e1bd86090c4e0d5267cc09d01360c042808b5699ef0e3c07784cc99eb33b42d74cf381de1322678c8db0efb1df44768c4c99df313c3a14ced97f22222675c63b0e2d32b632e8669136217544d64577995a15dc4c84c878142027c643863b0e26236c3be88ed0eba1d0c36186910e01321e050809f190d339603e8947025202d40854b5781c605022bbcb570aee335e38a89b896af335c4de85770af214a4050809f11b61df4476875d0e861b0c34887010b721d9a3bfc0a1013618ec3248b568aef335c4de85770af214a42738cd9130a339439587290b7226a433a86731312266402281a30b5e222c446877d0efe23b43dd874702460c5c674c0ef19cf2df44c64ce58aee139c66b89bd0af214a4040807d05ea0be44c68989062e1d1c478877f11321d743618ce50eca14942d04ce58142027c392863b0cb61c0433389b10d2233344d64ce38fe208fa670c31719bf16bc66ec74719b72dbc4454cd9813a026c08082fb027d335e2bb808100fa156c2b085a099ab177430d4cd3817a333a5edc10117b5334619c85ae860f0c1c071830a999f0d5c25b4ccd83be2ba2665c1df0bf9332627a8c008eaf028404f87030eae1bfa663c0a1013e1d7c32d8702998b1a442fc4cc3893e2bb442c4cc18142026c65fc3b30cc213c41fc4cbd89e21caa65dc1a30b5d32e606482cc914b237c4524cb78192314438b457796a615da65ac101027d15de656806900ca15dc2c785749967219c47788cc996312141cc8ac186ce1314560849e995f028404d8081128e01a448283c107160fd2656c08100fa14942d24cab83461c542d78ba997522372654c3110e8d329e242866d0caa26644d8839917f72fec6474ca583be0b3a5abc3fb1331226e5fc88d8912f193c38b4787817a032416e898c8f032d5c19089b50bae225c4d485070a0613e44c28999133a0324242836715d6263444a889b0f0e1e04432885f093e14a4050809d0eca173c2bc8c81899203bc5be8990912f32042f380a1013e160444b80a1013e01a4033875f0eba1b0464fc6c30dfd320619089b50bae19cc64089990bf622543c388a11539314e242849e96af2d5c3398c5298af027c04d82f9187d314e5ab85031352160427e899d090a0c844da85d70142026c6298c9f10b2217c3c3878110ca226c2628c570bfd327e27e899d0a0626a42c080a1013e323c29f89bd0ebe321e3818c7b8d861d725abc99916ae18ec31f864d136226246388c7a96af26644da8321193e267427c89a90bae179c050809f00d2019c2c08c810bf622543c388a1153a1d7436186ff0e061d7c36043d1936a0c8464f899d07a213e44d48321136a175c5ab8581190217ec44a878710ca321c2644c81936a028404f808100fe1a44629871d19012d5e050809f0e421c8c44b43d1936a0c8464f899d09f226a428089850bae18ec31f864d136226242c08c5316ae1e1c3db889507a217fa63dc09f013631ec12e4b5790ca1324077899104362d5a629c69318a5327e2eb848506ce128c42f8781113617fc57586930c76314e4de875f18a5326e3248b2b15d5324e17f8726991f12142504a9b8e1a2a6c38b4c8d844218e25f1c2210c690f461e88be2990716942e74b538e6a2652599cb59059d208e59585fa8f0b1e144114a9d953a196c4d84a9d8c760e6459948978e06205e361876b8b021d72190c9b503a60c843be87b90ed626e444b88171312077c4c6899505be0b6c05e8311064e2d4c4de89a10d26320c4c28a9d190f03bc1748990990714042838509133a26a44cc848506ce14fc2518bc10e952d4e27684f109ea26a44cc898515cf068c6144adb83a60b7a44bc76b1372225c55ecc871319))) (q (ReplayFast.packedGroup 6 0x11d604c847488e70264239404b804a012a066c027019933663368cbc8873028421c4c5789ea33625e7c653179d2f760218bdc987300cc61c4c318cc6315a1e0c03318610efe02183c0877b010c1de438980860efa029c033071100f601e80528907028424140e7805e039a074c02f01d103ae01780ea8573027c15c41af813a06ba0d9c09d0365013e01e804e836b02740da4051807a01426d3c27b04c5042e01f810a821b00fc0864111807e0442087c03f021d08960208224822700fc089438580660e12076c02f01d9081e0188206836302740d84229808208a2115c0410455089e0208226871700cc1c5438780660e1a1c6c033071908160188204840300c410042038062080a0ffc03103fd35fe0178d7e9a5f10c4697433180660cc26d2c66f0e552c0e0398334919b23bc4668b029b471bf422e8704982f192460b48c9809a0fe245ac8c9116936866cb8714848b09141fa4d9f989e1eba6cec4eb09b1363e0268140901f237c40748b18b0e292a3cec8ef11611e466c986c900f61e7447487911b1e1a6c34c80629b3709941554d9986fe18426cbc8ed11b51ab62468a488d571aac35680749b2b05c43a3479b8f3601ea66ac39919a90dbe1ee83df06860dba6c9c5451b230c7c3a34d8f8e8a1d0c18f831d0a86018a6c6c0c5063e0b2a3cbc063110a1e5a6c5c5871b1312342624d878a5e292a6c2cb6f10cd360e2ea8a4e8edb1db4006482f91ae20ba6c0c853105b23a44164d7f816e05e40754d7d8d860e3c3174d7b8a5e1d0a6bcc04d07f535de00d80b9061e35d639c827091db23bc47687449ae71424395472d8cf213c43964d718d8a1d726b7c47315572aac03d4d6d8cf21caa6b5c38f08da0fca6b4c66f0e4d359e2468a4a9acb0dfc3044bd38d6e2f4a41ac8e71069358e2fd86010bb20daa6b0c21b05cd357e11082ee9abb0ec431a4d5b8c860e64388889b09991f16478888d0a8a1f143a34d598242047c0d189e9008a28f26abc3bd08b2119c37f4d55861e1ce46a9c2a704e1159e2b5856900e915962b2856700e935462958d4f8afa32aa6a6c07100e60cb26a5c63d0e262cbc3104d4985be0b6c0c280e895bf2b7c019860c887310e42414c458baa31126a3c67519253516466870c9a870f142d64d4183de182a585c04516152e665cc83da9a7f00bc01984b69a7b121c5614d3b89e22e4269cc1df1a6f0d9c6944d358cce1842699c4e7096934c62ea85d715091e6e473879a9a5f0d4420a4d2d94de13f451d4bf38c362fcc2fc4cb38e1a32cc2624d2b805e00cc25c4d29893e2d142fe4d278d8a1daa692c67315f1348e349874299f7028404d838f073233ea68bc6cf0c5d2f3e050809f0d9e2f3a689c4fd1a2d217646f885c9133237c44c47bb91be1eea685c6670e55332e2ea86411995210e46f88429a0b139455348dd8eae02b2432c0a1013e1a4438087050d9e194c4da869313591f160b585ae8f7f1b143bfc73713691d5e39d89948e9f1ccc0564719803a0ee408584e08adf068c2da40ad8aee028404e806500d21c64056856f1a1615d2056c7bf135a344c4dc87c50ac226a438c89a50aee2414034874f015a15f44d084d909b60ee41d983870efe1c4446e88df1a0a2614080899082c3077c16640ad9a2626e43e28561135226944a280910a5212342bd87570c761d7438888db11ba236447788df11f221cc44688650a3a147c2d784c908a202b40b08d2180f61dbc3ce47578f8a15844d489a50af631ec3ab4d1f87323476262861b1a332b244354af98142026c4a3808107f20fec1b983c091432be4450474f9a321d3c3e24d1993621f142b089a9134a15f43ae8d158142027c36186c50e021aa44da4d138f8a15844d489a50afa344c3ae80a1013e1b0c3808cc70d5226c436289b49a271d7c3e2c57701421c6404e806500d215cc2e8876513721f1431d80a10e3226944de87bf135a026c29486490c7a26644d883f9071e0ecc4d08587091a3204434c74311e2237c43484c49903028404f86910d261bfc36789b48f8b15dc0508719013a019403485730ba21f146404c79842a18c23e2c7bf135a26f4294871311b623bc47687430d2634644ca47bf8e321f1403280690ae615d44de8d150aee14a468e89b918f226c468887bf131a33c438947bf8a5215dc3df4d118c76190c68847bf98f226c44dc89bd128e020426c84db01de1efc68983be8f7f0d3c1d584b7133202f40718643130a1c4c46d88e311de224447687bf0e86048434880451a0e182263cc9b9137a136426d83b307722664632898d0ca626f44dc807f00ce24144a38c791312193c38988db11de23b43a18747132a1a4418887390c1607d4010827101720c3a63cc09f013607ec63c825e9a3b028404e87650ba1346e32a86309a2b15dc0508719013a019403487c50ae61744640806500d21f1438c8575134a268424685871a2626643ae86c3132a346c46f886911ba345268dc7c5137a26944d0848d0b0e14a443a88f10a3a1d0c3408d198e7226d268bc66d161d345638884c50c76190c1c7862f1361344e3348b0e9a232c3c4cc4c818eca26e23e2c74f0f8a3202587c0a101362c3a687c38f09891f163618719134a15dc050809d1a161f12686c669178d342e3b185d0985b1acc050809f0ebe199c38247c593521d562be875c8ea30e3c26c4719934a) (q (ReplayFast.packedGroup 6 0x1842747c10102793a361c084b09d1707545584e8986f612c2743c4f51c213a1624580c309412c562c58b149d0711542624e818b162f62729c5831ca539ce3cd8e73154139fe1b487f89cfb175c5034e7b818e049273cc36707b539de32e8bb49ceb031c0608e7398d20d743b64e718bb617643b64e6f8b023912736c6c514ed39ae7168c5f1cd31224245876c8b57204c5c98b4b1022305456280c9008a0d9c72c8c290b560f7a733c1cf04dd399606580c318d21e4c559878d0416012411d4e498a123922731c4f51bad398672f822109c2166471f4c2189e6308272fc221077638fa72ec3670945396e0498097047d39661b3864d093e1c1c5754e558e2a236c59f8e549caf1c5446d8b3f18a2129c712836918d139563cd879f154231a4716835d0ee2122c0618c5086bb12241ae849e9ca72e8c2d64e519322261462b89a09c9f0d9c3004e4d89e2373a725c367094d392633687249c8f14246e74e45890a1322706c5411c19390e24288049c83032c1654e3f803200540204e018c1a18240e58e009c7b1a9c71c4e3b808a0f7a71cc6530c1538de2eb86950d11376e2eb8dda9c6b077c3004abb87662aea719c85108e5314662887149c6314cc6de4e2f884616d2716c5410a7a2ada715c2cd09371c1c24d85fc9c5330543de4e2796760b32712c48909162aca711c53d1c092b0e243852b1585388624a87709c3f1a8c03188be9c3b139c5b14e1b89ce1c9270cc9af12e61fe270bc64f147d38560228c749c2713a4708c10109b5383e1058aa29c1b06842d74e0b88da1c02704c6c50ea9381e634852d8a5a381623885ac9c0718343048e01853207fa6ffcc3d090537f608082e89bf7076c164420f847e08f40dc820e9707139c5c14df9898a37de6be875c9beb2f8424f4bf197e223626f9c35703a618326f8cc7b1bc937be1128ded803e072c56f4deb819214ac2504de98cce182a6f3c4670779379632a862e9bc71c545374de186f60d526efc6530c5d377622c84829bb717ec5508695156d37662808dd785f61ca26eac7ab0f25374e32d8726918b23143664dd189fa373e33087249b9b026404a85b29b97196c31748558f9221542394dc994e629742bd8a68934b269400c8015002e20626e3c36d001a20ca6e1c34b088e128424f80c3078a108c6e14dc585f61c9a6e1c36d105620d455985e1074937063988a76889b00ec22683a5001a20f26dfc53d1b7b0da424f4dbb891a13226dccdb714ce161c52d4db78afa160452c4c25984a29e26dac45b08ca0fe26d9cb710f5d36c650e8693143136be022823e9b5b020403e85a09b572f4c03a83830c1d36a615382a903a1351632e862e98e7010c01f84dc9303068c2d8497d88ca0efa4bcc5dd18e525d6698896f8d2617e24b5c5d70bf1259e04485a28b3f00c401782de8b3b167c045859c92c7021c04185a292bf065c086495b86e60fca01ec09b0079255e25b81870961254e08382e891a3206429788d09283006c4a0494f80e205624a5c043008218e2473c1cd11cd251e4e082fb13e9250606e892985be0b74482c297040123e627e88ef8cc21caa474c66d0e55239e14681fe91bf07745744021924a008246bc92111bd235648a88d691a7250446a48d1925a234a467c93d11a1232e49c88ce9187247446548b99222230a448c9091171221649a889090f724344424877923221ea40cc92910ed023e4828818807b00b401e404f805a013a028c02d00a101260498048808f024c023404b8126012a024c0350091011e01a8046809700d402540198032023a00bc017011d005600a808e8043259c01048df92c6008246bc957004123564c0802091a725bc01048d192fa0082467c9790041232e4af80209187254c01048b992960082448c975004122164a7802090f7256c010487792d6008240cc9470041021604280208107020c010404380860082020c0410041021e0438020807f00fc01040639032018a006c81900191f5640c87d480f7221403d479591861e523bcc8c30ef11dd6461877490ab230c42a483b918620ea418c8c310611e8e46b87a28ee3235c3b847db91ae1f6a3d9c8d70f651eae46b87aa8f1b235c3c647cb91d21f2a439c8e9117121c6474887a909b23a442647f591d21fd23ecc8e90fb11ea647487a88fe7239c3f947df91ce1f7a402c8df1009072646f81c890db23bc6a2482991de21ca401c8f910051f3647c87cc904b23e44384175904a05d23e0c8250f810d36448834c8f3322443cc4827912221da404c89110d91c3646a870c900f234c3864805919e1c32401c8cb0e191f5e468870c869b20a41a647cd904e0d3215fc807057d1f2e40182be8f47201415f47a190120afa0e4c7d7039105d63e681748f331f2c0ba407b8f4601ea3cac7a100f5018e3cc80628f271e4c03147798f2a018a006c77900191dd63ba800c8ee31dc400643d1890a0f425f9c5d517e5311631f8c44986f006461b4c35803230d26abc0431aad1c6600c87189a9717546a54d2589fa34925c6c5dd171933363208ccc8563025c15841a5812a0692067c027019d034601380d083cf00a40f341e38052078a0f4c02903d1079601481e481eb00dc07a40f3806e03ca106c0390419083e01c820e874700ec1d143a780760e9a1d2c03b07490db6015836c86d700ac1b54049804a0122023c025008d) (ReplayFast.packedGroup 6 0x1124239504d86b22ac27e3c3671f8e3172825c39908e541263488da0a08f00bc018832705c1411648188fd0046188430e845515422adc1b48eab0bf2075c2168e69093d410e01980310cce1832820c5350e8d40fe469903d8ebe2d8a81dc4870a6a12826fdc3131bf540e627484b6a06f14fc6264f099e12011a81ac4e91a7d40ce229861aa06314fc6784e8b83b63a2a720c3151c8140be2c58395098940b63b188d2a0571fec1584ec1920623f40118c530c023b042fe5029831e044a813c6630e554096019802f09c612ca811c48718a1408618b8b58a03f154425c4ef5862e3bd280ecfe5125915fe2bf8e98a0371ca4392867506092186064886118c140660098011001e405e18b901311a53bce77982caa02b23c462650138e6a21da2d5c0c90b554046339872e9e6b077c3268f349de33bc43a2500f84e2403636b82a50c61402e364879aa013194c3065007806600c431d860ca00b20ac3c4804901920daa801c69d1c6a400621487429fff029c0a34ffd8e2a3fee44d84ca8e1b00cc016848109d60fea1e7c125079e11ca2fac8070e1a21b45a5881511b6128c16685f50e2d3fe6019802f1fc53fde59f8487094617bc4364f2d801e004c00888d709f63cb27fac4e71a7d3e660098011001e13b42838503124a224448e83671f313fce46d8cea9fe30d142034fef8a5234aa7f6c04b02413fae40188d89fd305cc0b78c8e9fcf078418982c89fcb004c008800f0a5214fc69588d69fc7156c25c45eb96de17ac3a14fe1893a0b327efc6cf1ced17ae59f886d0bd6127a7eec715119d3f6e36a86309fb312041fd4fd78c96077c4114fd581de066c09b4fd38c5e3f4631a86d704493f3e0a0813d01fe06c27e6c5d90bb62aca2d5c1df0b560b3279ac36715d60b343838f349997004c008800f0cb619d44428ccb10f53f2e43084a69f930c0c3944e8f805e00b47474fc78e0e128a7e2c86f02413f0e27c8d3e9f83140c5c84fbf828204f40c781b09f7b068c6308fbb97c216ba7dcce0f0c413ede32d89349f6b032c7d9c36906c22ac27d8c80311d53ebe39988189f5b1a7c18c874c990f138c25a46b183c2321a357c6b10d5e01d27d5c0e305b93ea6038806f0d813e9e18882e09f4b132c7d1cd190c413e861cc8647008a18845f3cbe707b93e7e33983fa9f3b0e7c1d08aa286570ca419580749bd7121c6f54f9b91e21d127ccc485019221842514f97869e0efa7cac1c104c53e4e0fd860a9f230c5c0ef8f8f9132203c7c6c5fb1f171c241644f89832206ba7c3c41f06d51f5e3eb85f89f0b176c7c1c2bb10093e0618b82cf1eda2abe0ec8aae9eff08241734f7d863a3dee34f87449ef3176c15d886c9eef0bd41734f7580762adc7b84b4385962d0c2504f738326042a7b8c45315413dbe10d82f904b53db605f82bd05953dae18b880f11320b3c16480c5017e1c2415d85fb0bfa1a7434f835b15612e0625a84b703122e027b4c64b0e253bee1be8efa9ecf005c00c803e9ecb16245ec4f638d9e18c27b0c02f006612ea7afc4dd1ebb11945ee4f5b86ae12c27acc383114d3d5e04c809307be265a7aac5890eb93d4e1ab8efc9ea3161c52e4cff99fe1d727a7c4870a3d3d3605a80e696b303245ac4acd959a0b2a7a5c48509923d2644d87149e8f03240904f45824621be3e0886e9e8723ac7a0c8250a393cfe2518f3d9696201a79dc48513c53ce61f2834f070d3cde2a884b49cbb032472e4887910e163279acb4309453cce2cb85951c7d1f5e56287d69e6300d401c89711e5f077c11d4b77819230a235ec6bd16ed3ca672d81df135515de2bb8f289e5b00bc01989210ac212ea2bbc09d014215dc2e94f2b8ac212d2794c09d01421742793c03b006e132a792c06310ad2ad655a8c689e4713dc2a88e8c954f13ac5534f218c361c1c2624f1f8cb61caa78ec88d0f8a38146344f1b8d361d1278cc4f31c213c5e2f0820b0c393c562588f1386a210c41c34f118cae2f1a787ccdb0b613c3666d85b49e170e641ea4f098f1a1e4a783c1a3019d3c16243849e9e070e447774f01834205c42d74eff87023bea77ec0bd09713bee27284b09df313a425a4ef78a1223a277ac53f18963bce5e28c4c9de32f141654eef891e131276fcae51a6602d476f4eed8d3e2ada775c48509893ba63308bb49dcf040c17448ef8a1223ba772c4f1154d3b8e41288889dc313f47464edf89ce34cc2588ec701ce0d3c29380710e6e3b7622f84149db70e043348ed98d4e182276bc38f17b52cde3298b369dab2a2c2eb8a809da703cc2674ed1808a0f6a767c19501753b163648ec49d9b16cc21285ae9d6f193c0228eb69d97088c31c4ec9843a0b9a763c179016e039a762c1df0c96376a761c65717693b062ed85d9085a2ac275fc38f07b93af60ea82cc9d771eec4464ba997521c5275cc46f072a0f7275bcba308aa0f7275ac69f11bd3ace4c680150032005c45c4d878a7e361a758c18302813abe204884f00c6250c0064ead8afe2a82755c5d50c8217f25d5cbab02493aa62a5877910fd2d665ac82ca9d4f14043944e97943e3a5c4eb4ea58e2a25ea6eacdd5019d3a8e44785ae9c0b150c7024ea1899a131405880f29d3f1e3c3a24e9d814a12442644e9b8d8a2a1a74cc46f0b653a5e2bc85811c26298a74ac4e70a02272a749c027004a1fb40904e918702)))) (q (q (ReplayFast.packedGroup 6 0x204c49290071262190484143bf80d600cc016801307f60fcc38f83bf12fa022c82c5083806600b47858f9e9a5715446954e65a0fe332e21583611cca0b6466550819632187283fd0071262077c5cb8ba1199a3aac16782cd05120c5483b481390261cec48c4813902624627ccc0451f3140660649019059d3ede18d853b0e8d204e0078013002204bc48a802f0062204c7db891105ea411c46788d320cf3e9c6d04fb780260044007887b200e24c47db8b3b1999204e007801300222064803893110f61904097891520ce22e47db881317422d2c46d871b127a0bec7fa88911242032481d907aa0cf003c0098011200e24c482388d30d26419a7dbc0130022003c43d812f200e24c448a82c103be3edc17d8ff51122248406482cf062e41ee39a88d2a0ef401c4988903004610ac835c36105b231a27dbd0071262004c008800f119e175445c887b1fae3edc803893100260044007869310ee419e39c88caa0c30424177500581e23e7255ac31f018a0b3a468c5350f0d2216246906a8e1b077c79a870915d5167e23682ad0dfd0d761ad85d90bf90b6647e8023057a0aec559412f92320d7401780130022003c018900505b222e40978021110a230c386892d00260044007859f119e2344490891520ee0ba44718b9320c122161ae80130022003c2cf88cf11a224848038931122a00b4018864906ce1c6c46d8b97167e2e8455a890d04b6086c44285d518ba2bac0ec81e11f0203248338908825f4014008800f002600c401782d911720d742cf88cf200e24c44688921122a00b4242871511b623645cb8b3f17422fe4097891d0c922ad4486825b043622141cc907a825f234449080130022003c2cf88cf0e2a23645fc848506ba2454097838f1812132a097c4bd124200cc017802d07ea0fdc240850d025e24b409b907d81de39ba83dd007126224542658d4b20f303bc5fa506f8412096a785d007126211b4240891d06ce3c2a802c735200941ae2c384c8a0c324540098011001e03bc080904311214016017803100da01ac16f83349d1f2e8c23a435d805e00c483080130022003c2cf88cf0c761c6c4708c1516f6236c5d08b3f172e401c49888d1124223f40118e8f121a19dc32f891d110a0d9c2ea85f915d60a1c0ec8f81018603240659005084e10b41ae83df156640463c48046a00b240c47e8023156e31a43c58ab3008e3e661c983da9f032e8459f890311fa008c25184a70e1638942168e4118d13a3e31d90071262240c47e80130022008c00781df156a230c32e8885199a3aac1b4836119960af415d8ab30ee239941678313062a1e4a732d00712620d841b481df120623f401180c9200a3994141823e9997401c49881df120623f401182cd1bf603247324ab5a00e24c40ef890311fa008c1b38aeb1cb238d438387090bb6176421684a31c8237ec55a459fa00e24c4468892100260044007859f11723a3c4968f8111a61d8439487270a0e140c2768891123a24940648367090a128c42f8ac519953e06747892d0eca3a3c49680130022003c7c088c30a0640427c0c8d112423a3c4968011001e004c2cf88b9062e401c498890311fa008c1b387291f32141c276870b1122249406484a310b2217c431885d17f2305440a88f1205e0b3c6268aa91efa17cc2a3854900c63e0442b839108ea0f52809c53f18a63f5642e90149deb14fc77a4e8f8022003c0098e8f1f6f234c0098011001e404a747c011001e004c2cf88b911a2248429f8c4d11e223d442e8bfd111e3edc0108e8f11223bd677a870b18bd3ede017802d0b02318473785af1faa2422468c0130022003c2cf88b911a23fd4835892511223edc3b2892d034616043af88d3203a33827dbc013001e004483588910b3e22e4394872709f213f448e8ff5124a24b42c081a30c76401c498890311fa004c0088023001e19d432d887b110a077c0228fef0b5e22343dd87eb10863edc091823b0eee3ae40588e0e9f6f2ff462a8fb691a3004c007801111a2234c0098011001e233c38a88db16de004400780130b3e22e47f78c4c91a32344019802f0ac212e2468c013001e004446888ce87930f246554cfd8afa33f2468c00f002600442cf906f125a22440d1907711c6223c46888d31ff234ac40c852920e715f42d748d191b62dbc008800f002622e483988d1189941de8038931122a1c6c3b4864b126a35844865073862e401c49880130022003c46d8b6f20e541d62948c4ca0df401c4988011001e004c2cf88b9005e00b483784fb09d224b4492871511b623645b78bf9025e04dc077907110323fe4469831720e71ebc39b88caa0e312342bd84c8825f245409782e8a0df004400780130b3e22e424b806b005e00b40a0813d1ec2063c29481b10e2a3cb446d877d11a541b662688d2a0d72454035802f005a37642808141027a3d840c785c303613a3e48a84f51d1d41a633a825aa0cf401c498863f0baa245417482e701de04041048925090a0e647d250658a7e314a831c915005a00c47b7c6631edd418616f8910a0bf1214265505d820213bc5ce505b989e2aa282cc1af0ba1410e0d180c9023d401e80390431279415e3a28b6f1035401e0098011001e401c019802f0062183c34886b311a61c4c46d8b6f0e8a2aa418882e11221415617882dea0a7070c0dc82c8a0a3111c23a504f8b6a) (q (ReplayFast.packedGroup 6 0xf241b4836706c22adc4618b070f161994010804b076604941fb81a309d624b21e4cb3f172e245410d9007126200cc01680130022003c01884a31f021c1c24285f918ba008431d88c3076609641fa86ed0c6d0efe0979007126224540098011001e0efc11682f905ee0bc4467889111721da446d88e3167e2e845c983c9124203244be82d9059a003c0098011122a04bc1df82f111720be446782f711220f244909007126208b43b488db167e238c5c98ba1019225f416c8e4120422e5c31e85d5120623f401181d91cae332c7c085f89997401c498890300460da41b38ab70ef21e2c43f804b024a068c7fb854c85b3032480389311206008c38584a306d20d9c1b082d90f1231a4025819d02492c1e48188fd004631a455b8ab30f1603c47f6497d86260784167481387321436246857b09890f2600780130022143440c812f122a0efc17b8891079224b417c88cf1fde353a286c3c9125a401c49880130022003c48a812f077e0be4467876911b62dbc17888b91ff2234c7f28c4c8793401c49880130022003c48a812f077e0be4467876911b22fe44708ac911b62e845b7863d05e222e417b8891045a175448188fd00460f248128f61124a13dc48e83991a960fcc40c8ff911a60c5c7b69053041a1f843f2876d091e2c1c03d43f3891a161c62a43c98026004400785290ac241b21dfc813124a004c008800f10f6401c4988033005a0efc49683c9092e121469583f3119e1da446d88e111b2238c5cb8c1517f2223c66588910a1a068c84188c312fa13146b585b292fb204c49283bf0b0224b21f9c813124a0f2424283bf125a004c008800f10f604bc48a82f505f622e444880c9034641fc3dc8867111630a44618581025e00cc01684c50b660e3c23683f30e460fd21e4c3bf125a204c49290071262004c008800f10f619040978915006600bc46b83c905ea0bec45c8891097234fc0ef81a30a5213f448e839912fa234c7fc8819091a15ec67a84c492fb004c0078011122a04bc17d889105ea22e48038931120623f40118f6b20290f2600780130022235c1df892d1026249443d812f200e24c448a89030046233c3b488db11b22e5c5b78ba117f20f2440c8ff911a625f408a82f31172077c66683170d3a1a7c16782c91b260af46ea497d8026004400788cf11223f9449ec58119550f260098011001e233c4968033005e12342bd8c55118634fc27f83c911210efe09790071262004c008800f12fa20641df88d71f86233c3b488db16de24f445c830d1e5a13ec46990751ec124f60098011001e00cc017803105c212e418885290ac21d1c46943bfa00e24c40098011001e21ec320812f122a34ac1df889f158a2054470871b127a0bd417d88b91122077c80c4d2ba00e24c4320812f122a004c008800f0fd22dec470871b127a0bd417d88b91122032483f43bfa00e24c44098925091a004c008800f10f619042ea812f122a240c47e8023199622441df81df03ba075c48882f5119e1da446d88e111b2238c59f8ac917f22e4c5838d2b1a96399464785370a661fe2732c90311fa008c0608f9c9a57401c49881d703ba240c47e802304622a843cd9085018e39d42998ab6877f004c00780111996401c498881310f619042ea8613025e2bac4618d2b127a140c24083be9a57401c49880130022003c43d8eab06c20da432085d5199622444098925091a240c47e80230ed2236c47088d9167e2b245fc8b071cca42246958c8f154214dc55b4e659026249480389310ed223645fc848d00260044007887b0c8217544708ac9160e240c47e80231c1e03c44424d2b8182031c11d8e7f0471332e803893100260044007887b0c821754097891505f60bcc46788b90ed23f5c0ef88db1d562bac5d08e6492fb401c49880130022003c43d86410baa04bc48a8d2b124225f417d82f3119e22e43b48fd703be236c4708b97174241fc5bd8eab15d6332a4bec813124a121480389310a2a169c0098011001e21ec32085d5025e2454448897d05ea233c3b488db11c223645cb8b3f16f630545648bf9160e421c776861d0d863b04078900503ae2ba411d82390d22045c1568e7f191e1524785902d0e013b06803893100260044007887b0c8204bc48a897d05ea233c3b488e116f6169c28a88911dda422440989250baa2b24843848511b22fe458388e31726236c59f8b971d8206748225089855e077411c4ec190262494803893100260044007887b0c82240c47e8023023e048c06380c11cfe08e40eb8f9c9cff401c498890311fa008c15782351cfe3b02776d0871026249424290071262004c008800f10f619042ea876911c22b2446c8bf9160e238c5c98b7b11b62cfc5cb820b200a121480389310c82240c47e802315423e7443880c1191e128c842811f06d208c40ce854d1dda2ba2802c90311fa008c80250879026249424290071262004c008800f10f619042ea876911c22b2446c8bf9160e236c5cb88e3120623f401184cb1a96186c0788e0f15420d841a6884d0bf21084340840aa10b401c498848509460d8432085d5120623f40118121024a03c40ce8e0f04760774822497d8026003c00888911026249443d812f200e24c445c830d019241fc42090831186140c4be50838c820e6482cc3671da125f60098011001e21ec45c8891019241fc420812f061a) (ReplayFast.packedGroup 6 0x237467d89ad1362028404f809b07f20fec1c783570e2a236c46c8b9717f21314266870701de1d74361899105de086c4c4864b0bf2341e34886fe99f7028404e85790b02172c4d44b0f8e9e26c4050809b0cae2c3c1fc83fb133a0e3c1ab8f49193b1214050809d098a15e42c089a90b9614a457ccb55093d1d3e25e80a1013639d47358ec111c223645648bf90e9e32744cc8af9133a1214262838f0cd20fe264ecbf9128a028404f809112020e6462a8d490e0e124424786c30d8a1b2c31089b50d4e383c68386fe8e9f26b467d8e5f0a521d3c4d48c9d13792be630984bd0cd22be2760c4bd1cea1c42735c4bd1cd639d630980a10136020431d86431cae2662735c581135201f403f80810b0e269404e85790142172c2a8899d090a15544de85290b16251404889010e221e1c46d8b3f16de12843a1874702de10ac14487f899f7397c4d48581135a397c4d4876911b22fe446d8b3f172e18f473a898519f617547ad85fd1cd6184c25e81d903be26247608399133219dc57c4ec197f225140488901098a3524248848f0d962a8a73ac9ad0ed223645fc88db167e26a467d8f5b0ed2236c5cb8b890c7a17544a2809100fe01f448080810bf217f41438e75134a1ccc4de87c50d3a39fe74087f89ceb1da446c8bf911b617544a2809112021234442886d098a03c40de8f9c99f701fc03e8081133a12142628cfb06ae127c29f852b137a1ccc4d24c9d8b02251404889010ed2236c5c48b6f0f8a1d0c740869f0d3a1fe249ecc9d130a12d429480ad0aa224f44d44c9d813a026c64e81409cd72634732c0e3096939862fe87090599397e46e84bd0142027403e80810b961d5c2d24e5787f23e5c1fd4e3f830e30e400e80e89b9f0b7c16d81851b9d388616d8dd586460c9403a4dd385be0b6c305860d030a10f46e7c29b00e936ae2c0875d098a11541d24d6b95da2fe46a484c50d961c1c24784911f7135265768bf91e4134fe27384b09a5710fc0c480748927124c7104d218a4e1cec0c6817702b1332e36a859508d531ce414851d1e9e114405381631a4130ae2be871111c61e1c447836906ce394c6b785ac82cf148c28e81671a41302e3ac84b90c0e0b825e9c899101e3e2c2fe4b9b890213dc2e44b8189c613625a3c65f160f086431848018d3a2002570cdd3143523564c88017002a006446a4aaf8aa2321a556c02b005218024b1c6310c5e0eb411080429297018c45f86a0927317b47c5493586ce3162195c3431ddd003e007832a9263003c799492d801e3d9a35ec00f0d791abe00786ae924b003c5c04921801e397a48ec00f1c7d24660078e60922b003c6d54085801e0212488c00f12c5020e0078082807f003c01f4087801e021a020c00f008124260078c728087003c0214903801e252a2b3c00f0acd23f60078bd28acb003c2b246ab801e1aaa46bc00f1a91234e0078aac8f17003c5704075801e01d2025c0c9034604bc4be81251cd61e2c02548cf8b0e1d72465c4310825230e0bd815884df0a3413748b985ba0b8417f820090f716042d6474d862e1d3243bc36906c22aba40cc4810cba0fd224dcae911be126a31bc1dd0937075c558412f83b20aec166406b8a06373a018cc0b094500be17c8b9a80471214010c0c91219004e17c80118cea1cba007d0071262245448188fd00260044011800f025e008448482fb05e60bdc46788b910f6077c325871b11b62e5c414802f1272175c7eb86930d2e234c01888d71e5a3fe481a892d103236e44928755091a1a04291851d02ce3b12018cb97200e24c42fe86370936032c83b886c805f003c00980110e7221da010c021122200bc8238918805f0084488802f00623e9c03543c990a601b60228e3b20a20f6a035c0130022003c469812f122a008448882f5119e401c49882f110f6192c38d88db16de1ebc465806d00d600bc01882e10e720cca1dfc69f005b0c643a24021802600440078877001e004400981150042235c016907a85b31b842e7402d85820efc49a812f005a0b644788aa885b304bc1df8935058200b40098011001e2e247ee90071262004c008800f20c621ec7c88c2b09fa34fa016d007126224540098011001e1a4434988cb0d9e00b4019c65f177100b6367891500da004c1868ff50cb6345c318822305721bfc6ab83e91a7d0086064900712620b0408a83bf126a04bc019802d0026004400782d9062625f45d0881b11b60f2443d830d055e00845bf890d125a230c28186611fb10b6606490071262004c008800f05b2077c48e8863102a405c167491d877e24d406482d9025e0b0408a822d061a008449084a2921b19341b38b470e190086803893103be004c008800f0e1612141668021102224345628f3512392486803893105b204bc1608115045a0c341df8935002600440078367118624344928c611242140c496901d0a563ebc4694921a00e24c416c83bf126a04bc1608115045a0c34009800f00220d9c4618661006600b41fd8481125a3bd481f490d8cc200cc01683b309e20fda448c5030e4918de80389311206008c59f8ba1059a0b3c385831509460da483542d9877e24d4097891500260044007890d05f2233c1e488db11c62e4c16c43c9802600440078915025e0be47ee42d9921a03248038931120600cc01680130022008c0078b3f17420b641668e4103b2))) (q (q (ReplayFast.packedGroup 6 0x1fc03e890101021b0c39d8739134a26d436286c913621d944dc8c830e2a368446d831b06322dbc3a18539156e3202641c0a1013e1a4434986ff0ca626b23abc1711d5115de3ab81c5133a15dc271807d0102028404e8c83015b07144ce855101590cd62428786838b0c844de81c5066a13bc28289a11332121465688db16de3a0c59f874f1ae93a0e18d8d7f8a921d1a6baccad038a0cd427789a1090a236458a894501221e6c6ba4cad995a335a6bac1c5195a26e419089bd022a169c04889010f9e31a40d283190e2a368447282830f0a0cfa3a7c54706c6127a19accad13720c844de81c5092e027404d807f00fa019c0328081022e268446e8f5b134a14d4243874f13220404179899502720cd46bf80eb061e006c6ba474f813a026c3a78140995b071428387650aed2c3e17d872a8f4317ac1b641c5961e15dc0e28485130a12f424b89450142027c04e809111ba173c2bc875d0d861c0438186910c763a0c4dc850f19ae197465686770cd2236c46c89b1131226b45cb886d17f22c544118ccd0992075c03d80f10f413a0e31d81c5130a251404889010a06199c33a865b133226b44c489b119ff420c1cc8c899ad620fa642c0c9059d115e22b8e82962b2fe458a4b0f864226f403e807f01022c3c29a8e5e990325140488aa0985b07d41704b0f838a12144c284bd064226f424b809112021d944dc81170e2a143c62888db018e2cfc5b7849f0e8e1d0c1ab842b05121a4455b8b0f13621974640860913592c3e4a280911d022a820e2c9a1038a26e43b28b0e931b304424f477f978240ea0e2c985038a26b44d08321137a2514048807f00fa02043bf85790b1e269429a84870e2a314446d8c730eb91dfe46e89a1064226f4050809d00fe01f404085cb09d6266432483670e36236c5cb8b3f16de26343bf89a50a6a3c123bfc321137a1a4c3bf498d86ce192462e8fc70e8a1d0c30085d90bb6151c1428c88838b261446e89a1064226f44a280a1013a024403f807d120202040e284eb0b9615e42c789a50a6a121c38a8c5111b6031c59f8b6f1052127c82087430a3a1d7420f8c84838b26644c2807d00fe02046168e5f064226f424385350e2a314446d88e111b2032459f8b6f16f6263424f90410e860d5c1b18359051218243078c890c76074c0fd8989008a08ec0e281c31005321614484510ff130b63488321137a01fc03e80810e2a236c4ca8b6f0e8614d41e8c73b13490c863b183d1137233fc3488577185a26b464289a109c613ac4ce899906ce192438b88db172e0c82642c0a1013a3d9c2e7808100fa12f464243218c021aa41904c2d8d6633fa3c0c65915290f462bb84f9133a13b44d08507130a140c4cc8cff014202747b385cf0af230b435489ad06ce1a44050809f136a0c843c085d70bfe18ec31f88950e0626c45fc83d099ff3d9c050809d0b9e15e404f8cfe9eb7028404e8f5b0b953d9e2aa80ac9ec32ee44c44f5b8b1e045c4d04f358eba402c6344f3385be02d446b4bdf96b203245ef4f2d85de092c1744f258142026c1c083f49e431a4c2fd4f0b965e1c52777c69d0e853bb629c87429b2b2e845b7831f1b2a0b3a762c51d0d021d7275ecf2508e539ae29a87428fc7028404f806700d2331c3f14cfb97f2315264ec53f18912c3e2768576927b0d9c29a8d288e9f02f462844c38d22416a260c09f0136086c17b825c822f1d3c4d884c30ca6045a1c8c09d01360bcc09f416185763af208bce6b0722130424784910e161c1c3a789b1098618ec4d6871111b2237467d8b0f11b62e5c4cc8b3f11c22dec60a8bf9022e26743ae8ba100fe01f40408991127a3acc64e844b07aa0d5c32f84b3131202f40b04c9d928a02444808aa10eda07642fe8357025e02f425943918e9e26c4261863b135a1c4446c88dd19f62c3c46d89991cd62fe43ae86c317422514048807f00fa2404040902f098a1e7c1c78391132224f431c8eb304363de44c4877103be029415e82cc927b1d3c4d884c30c7626b438888d9161e236c4cc8e6b167e23845bd8c1517f2045c4ce88e3172603bc17782e90412086c1798989130a24f4022823d017a0cec092411781de027404d848506ce40bc24f84a3017a05c409c8985022e26441ef8425128a024448082ef1542082410d8ab7171f42244c447758eea0afa261cb0f13321d3c4d88e6b0e2a23645fc88e1182a2dec46d8b3f097a020426189ad11ba192467d8c9d133a1d74361862f171e0ef264ec0ef128a027404d8091120212141b384c5093e128c1c78391017a05c474e8139130a045c4c883df084a18d4104821b131218dc11d44c3961e26643a789b10e2a23645fc88db16de2514048890116a626f42618cfb0eba1b0c64e86911b421d0c0b98ec5133a12142a3902f15420c6455b4ec59d1212f40408ec1877a18ba64ec0a1013e1bfa261cb53137a1c5446d8b6f0142027c29487430d22130c64f875c89872d4c4de8e6b0e2a236446d8b6f0a521d0c34880ad17f2160426189a90aa2267464e83570c1139ae735899d0e2a121446c8bf90992237467d4c1186ae30443a14e6b9cd6028404f8ec10a5202b42a8855b135226f42c0871511b61d745b786c31a0e1d0a760ce6b0e9e26c467d8f491ceb37dc2664e6b8c7601fc03e80810e2223645fc88851cbf1d5c4d24b0f8e9e26c432e874f161e) (ReplayFast.packedGroup 6 0x26a40d1809d135a195430681d31a26266402288dd0c62082411d84b90fde02f45c98124812302b44d48581128a02444808841107e2dbc5fc876b099a2644077879119cd2e3e27389a1013a26b46898999195a261446e80ad1352068c1cc8045128a02444808581171d32be04e89ad195e342a660c6550e5532be6568abd957a261405689a9034602744d68d131332262402288dd155223c43dd8125017a12d2656c09d135a1404333872b05f6264264ec5d5193932565548eb298af365c3884be5862e3e447cd4bbb803603aa54bcb9717423e32434c8f30e891f8e158833e8f7f251404889010e160af415d8b1515451dce5cb85f8838b0074073409d815a26a4050809f13223ee436181c5013a268454b87bf18620be44d885d5195a26f433a86ff0ee61a440e985fb0e562b1427388f3194226723dfc1c5132202744d08c5711ba3ee42f3806513121f8c69984e70f7e039c17a88691e3e26c2434c2f50d8a32b44da87391eb51efe46e8d3f015a01f40408069003a041c1c38ae5198216843df89b08fc702744d081c50bce028404d8069133a1f8c4cc84f10ce63e7c1fc834f07151f8e05689a9038a3ee443489b1195a26f429f86c5136a17544c8809d1ca2268454b86c30142027c022836718921f8c34883db0e021bfc1c7871d015a01f404084d90e6e1682434c991038a027472889a1152e3ee43618ee9133201141b387e307b60e3c6e547e3815a26a44c881c5013a39440d188490f82049409180c919d102767dc81c50d8602b44d480a1013e02744c287e313322eec4c48869133a2f944d8865b198e18bc37f89bd071e1a441c84be58c9a02b44d48581128a02444808cfe97771f8c4cc81c51f721b0c4c880a1013e026c61882f91362175431f83990cea1dcc37f825d03a61a441048bbb0bf521a60e287e3133202b44d4809d130a068c2c084bd13223ee446e86c3128a02444808989008a193443489b107322e3e6b587b7107e04947a983da90d32374050809f00fa020432d87030c5e0ef41a7801d021a2f9425847e3897a07147dc86c310d234942f38661132a1ce43f14869815a26a404e89850b0226440e2807f00fa02044ce886905ea3acc7de89950a7e3252555c5af19b61d0a434c99d015a26a404e8985034612f44c88fb9038a1b0c2f38aab0cc221a43f14aab80fa19cc657801d021a0ba2434c485015a26a42c086610c5e0e3c2628bfd111a16bc29f8731137902764c88fb9038a1b0c17d809d136202b44d480a1013e196c66386ff0c5e26f4348838f0722267430cc5011e3d0e462c084850a7e21a204ec991038a0bec05689a90b0212f47dc80a1013602043098cad137a02744ce853f1962266428486731f3e3e5c1fc409d8c2612f404e809b00fe01f4040850119f234943958141027e3acc4cc8675017a03bc18b8399131213340ef886717420b3a0e2c0ad135226e47b089b10c7a1c44471888f11b22fe44708b7b1f721b0c36289b5038a1b2c4a28091072226842c08117155618642d98b8f022a14441e18d6e971f02b44d48391134216044dc8f61136218f438888e3111e3ee436586c30d8a26d40e288e116f623645fc8117155618642d9894501221e7c3d287b310ae412c75046198c7a02b44d48945012224040d081a30f3e1e6c3d98c691d4218641cc89990cee2e3a555c63d0e22238c44788d917f202b44d4894501223b340d189850f3e1ecc7508399133213fc4ce84850a7a0f3e1b48786872302b44d489b91ec226c431e871111c6223c46d8b970baa0e444c281a31ece17e41e784291c5d0f3e7dc875b015a26a44dc8f61136218f438888e50f0a0e444c281a311b62e5c7b38ae904fe3ee43658945012224043fc8f611362175405689a9137218f438888db172e3d9c2fc8391130a238c4478b931f721b2c4a280911556068c2d98f01079d3d9e05689a913723d844d8863d0e22238c4478391130a068c47287851f721b2c36286c3128a028404f80910d22320438087670e7e388c351879b116d388e1418289067d320621684270b690e467dc8f6113621b144dc899102020e4405689a913723d844d8863d0e22238c44788db172e3ee436585d50122240427984e91332267464d8c5d050e1d6c6408e0d1c462ada1c8c63d0e22236c5d08b970baa027404d809100fe01f44808081027204fc1c880bd05ee3acc4be898903be3f5c75582cf08560c5418b8e1e9ec326e44c88fb90d863d8438888db16de3d9a74cc5831d313d9e7b389949fbb175c4114f618c76192c7b04a978c76179c0338fdd152e26e47f289b10c82262417c8773064208127f2ca97137230c466089890c9a266254bc63b0c9618f4324898913622a5c4cc4fdd8c76027c04d8fdd1372192c31e898913620bc461f4fdd8c760bd439584f1133218fc32689b1186226227ecc85d20753f0e2ea861c9f73265405689a900fe01f4040873b0eaa26927b3c7351ece26f27d7c6930bae1ebc2fd8f818622074c16d4f67815a26a403f807d01021ce439d89b5134a14bc6914f5b80ce019419982db1aeb0b9c68ac1cb040132b63af8d148aef1cdc4d24321813e026c12f81cb04b9071605680a1013e1c0c37f86a90ecd02b64ca8321015a07144ce80a1013a15dc4d084e30b96320e2bc875c8aef0c8403f807d01021d742c383d0864315dc19089bd0122)) (q (ReplayFast.packedGroup 6 0x156403a4fb183023eaa790c5d71e413e7617b8dfc9f2f0a641704f8d8eda2adc15d8dfa9f0f1a4c56e4dcf80ca07ec7c9860d087a373a7b9c7651a7537560328dd49ee30a5c7b3c18906653d8614d829905c53d6e3d487d09eb316b47808ebc9ea714fc69142d98dbe0b62792c4db1dd302d4085446f872e11bc1ee4eb5896a12e427b83869d6701942af856300e9399e3d487b09cbf01941c08e8d0c1218344ab843f053201d268ccd190999394622f835308252c163328b049c5f041c1774da983de36a270cc01d021930ae31e852b090e30aa05cc1930171383e2e686f30b95332e1dd8479199537c60bf81ae9b8719241b383d49b5b195c3184d978c7a28126c3c3af09b135be33b83f89a4b1b145034d139ffe1482688c2b30e0134262eb8a9a99ff0414041425380ca094c02740f781ee020a67cc28b057133a610a825a99cf13b426c4ce5844618c266dc39919af1b145f94c43904a1d7428e8451188525be2eb896e998f19cc28183f0995f15ec2d64cad9f621d0a64eca2d03be277a05cc0b902b132560328015125931c66c38a4d0a6a299a637c0ff09b531260d18fbb18bd30c610b82e6984706c40d9817f009a04f25e7c9bd09892dce1ab83f696a70aa44324b478212136a432c06510c92b7631f8adc92eb18fc64e46b18cfa25d22b8c6970d6115b62b680710ae12b762ea8c488e1b193438645ab8c9a16aa31bc0290c6d21de0148876937b00ec7ce49b98072383a4d8c9331c3126b635a8f5891bf190446f444d868e11324d4c64f1b5d26863208eb4933b1b5c5a3499980763dc24cac4e31e5526461a28f8693130a94733426f839a09ba4a2c0b91ee5240e6118902923b0ec46a2490380ca005400c8017120524064f8821b150d219600b891c8aef2dcc38d40ad94ae39bc53240a18f82218a04fc2fb1ded02761ab861081370c4405e82dc8103006c0fa88d680ff1eec3f5812320f208ea032c0651372026c04f80a1013a26b433386ff0d863ee203ec0bd094d019605689a916a626f438780650136028404f807f00fa02043b3870110ca1b0c36e87550aed23762be852f0b591efe59f8c528b470b2416782bd019d13060e5863487a3040417982ea8643006c073409b813a26b434886b30135045e79982e8813701944de408f8a7e33ba032c5a311e22e2466b85a311e22ff43dd808f00ca26744c8809b134202b44d4907d16f9026e4c882f5022e262404e89ad015a26a425e8cd91ca226640d18045024602460778b7c811f023c040807f00fa3acc032899d015a26a429f885d0121023e040807f00fa3acc032899d015a26a429f808f012323c43a6408f932a020403f807d1d662ff40478065133a02b44d4853f1342314c242809d128a240439d8db70e860e4419588eb11ea1efc401888f1b8621ea047c995010201fc03e8eb300ca267404780c920760f42047c4bd011e39444dc408f810201fc03e8eb3015a26a4032899d0a7e1c54033c8db16de1d32032c0ad135202744d684c11372344c4cc80670cde237404889b100ca34cc4d0839909720dec2c08c710642023c04d80ef099a2b74433477d8efa219a032c4c11372019c032809d135a08ae3378a9c80cb019c26089b9022e019407380b518e2026e00d807f00ce13044dc809d135a19bc048809f01360974174822a95bb2dbc2d1c7430b46265208bc09d135a19bc04f809b022d2af62c18bd88983313c040807f00fa130464a49b581c6269617e82de930b14a43a144c1813a26b405689a9098202444d88d110e22236c5b7807f00fa02043a1852f1cbd130604e89ad00ce07ec26084ad20cd130604e89ad00ce07ec335860c812302444ca411783f631ba048c0ad0122019c04e89ad0cb226144d289a1136a26e408b8511098226424dac09d135a020446e89b509720dec04783bd15b926d604e89ad00ca26d428084ad1682039a4dac09d135a19640328cc1167a0c0c07349a580ce02744d68659015a26a403f807d0102237439d89a51b5a14bc67789b9186226d24c2c0ad135201fc03e8081130a237439d89a51b5a14bc55e8cef13712af669980b515c9261600e80ad1352024404e89ad00fe01f404089a1077a16042d1873b134a12344c28df113712a762808a9186061caa4c2c0ad135226842c089990e8623c447a8bfd1712223c54e45a3815a26a403f807d010214bc1e8409180ce02744d6807f00fa0204689838113722d0482d8eb280d32dbc5544067813a26b405689a900fe01f404080691312024431d898513622af44dc864f13320e0479283b3179e0eb420a871511b62dbc3a185290a5e12e44d280ad00fa019c04080690e76168c5488526957b26240488985136218ec04e89ad132232b466082fb157932b605689a9013a26b468980810a02139c4d08581195a088465783bd1a1132be04e89ad00fa00741bd810d16fa380a656c4e70a0202744d68d1300fa020431a83bd003a007c1bd810d15ee380a5c7cc7b0c6126d669984e70e5633945724985813a26b432286471372344c4cc4091812226e44ca80ad135201fc03e80810e7626942978a9e8fdf194c3184091931202744d680ad135232bc27389a1171e26c432a8091071e205c3174091931232bc5c789b1013a26b427389a11a2626646568985008a2f3c4da809107b60d5c4d08cad130a02b44d48817015a) (ReplayFast.packedGroup 6 0x149c690846b031a006c00a822904ea0aaa8a5d14f06ae18ec789838700a6149c0388435220a02e48a59159095a13ec8ad865f14661c4446d88e1172e2b2487491531469456e18582dd22b6236c8a0515b972e28b45188c9d0bae17f28acc5270b96063488c514b89c62e72125c63b06ae092c1f783ed0cba19dc2e58d3114664564865871311b62e5c5168c9d0bf9432e25a80dd1cca34848a590caa2b3092c32e863b07160cc4038852701720bbc104871311c228c4564915792f228ba125cf13070e149c038843501720bbc174824b0cf6357c3158629044601042358155002944ee89d8a0ca2a734c46d885f8a28f074c5188a3321a628b289dd147227601c4218843b0a4e02e47965147a2a618ec8ab83ef0cba28cc7ee91470a521c4446d8b6f227e28d28a3ca33228e12d473280e501ba1c4451a835722b634bc045810d22b1456e29380b922b30bbc10488db11c22e5c5648a310d6225e453e514786ae0e2c19880710a4e02e41778209228e2a0c5448a8f151a1b1445051579e260e1c33d807100e610d421d852701720bbc314822321c1454e8a98a0ca2ab0c2c16e5153a1da0e1c0388f130876149c05c8f2d1e260e1c33d80710876149c05c84e10c560bba8a8c1df1415453e2a883c0a29b2a2c7b489eea297022c6975149a28a43aa8a3ca31228e2a045278a5d21aa0cd28a3c6b1228b2b148a1c8e122831c44519513f945a348c518513d8ce60e32895c667225544ee3358677070d44e6530858114ed44de3b58a26a26b295c2428a64a2671b0c31c5123a24613820c4c18703120b82898c669187144be51290f10f0d44b617982de9fbb28c45168a35146632743498fdca25719cc1c351299baa0b82893cd3309ce02d426e4b0b9516291454389f114c6275c2ee86c507322c2a88eca4313de2a14530911d13a9449621883510709448e0808107007e144c1a784d8a24302e4293511f81b202ea88ec3991da1446e79982ea920f3a4c4834fed80763fb459a8972993b32744fb43b589c60ed288cd1190a4d34966928a0499b72a045458a8f148a298c543869319b5446687d84b4a22f166400c801512110ed626d84d9192a041c1da8042a22b197431c9113869e0ef2888ca8d0d8a2a22887d10b0e021c743b3510d85fa0b72885c3ed086a120a884c2b90e0143ee05b90fa929f014c1c6801d129d441e69085caa20b01c40398332a2070c5c501510189a20ef287fc8991e4143f613481d0a1f705e40ac4edf9dbe40fa87cca8d21ef35c454450f580621c42075c13d027e05fc075461d8bba1872879ca530bba2942878ca27090a2892877c01f0036149c0ac8071070a43b61f783e509b1435686a8a4ea1d734c487250e994fe297453e8a3f21cf0e6459a50e58bfa1ac450381df13dd3a6e74d8a8aa1c729fc3628a7ca1c30ae43b38700a1bf0bfc16d50dd94ca160453d50d7a1ae297286dca750b02297a698cd3114fe177453e50d994c6160453c50d78b0229ca86ac53f14e5434e2eb8b2ca1a30fac867c4350709433601f804105dd10962128ea8a197154427b84811e6e37c42e548a18c7a22847e150c9886a10ec2e950c78e021bec14f828b0cd60ae2217cc53093e121c52c437186e20fd42178354a18b07b467450c38cd6373a860c4f7216d42a61ab90a8a17f19640f78adea17b13a473250bb89d240e407184b50876159c00781f705c53c260d081a31e1140e60719038a173196431850838766420a85bc6571cbd42d600a82231c5d42ce08084ef09b542c63e18146a15f13946c350ad8ffe1f8a855c4b712ae039a854c5290961429e10d8b04a14b03f417650a38772010a850c2f7007a04e284fcb530c69427631c86d50dae005a4adc3b90c71116e68284e508b6256a73dc19d1cf5426e08384e0a1331b5436b8c94852b1c0c37d82950571425e5bd8c15047a0f74156846d0e051f6e3ed8792a12b0bc46b0509387720eec00a8042a1230bc460c508f814a03d2846c52f19bd41461ed905107bd422e1788c30a11301d41c184b091af235c074806f0401421e5b78d7a972b011438d8b9502412bee0228afaa10b18c41118902a1071994319507f88b20ef283ec2b91aad41ee27d8eb3096941e61d784dea0ef1b4c836c2b50dfd3fee2428ffb0e2141ae2c0853f189e1d1c38a88e3111e3342833c5350a41418e37b86ef0539412e243852b18a1411e6998d3f030a10f403a504585f60be4027503f89ce136281ac67909fa0be43954f898ba63e242e44df58a560d9c6fa8caea05b0a3c139502584460b9a80ec1ef0c19379e3188de70c69406629d87f884d709ac00b50178dea173280ac6571205401e1ff87f8860f0b6c18382e095ab175c3d7869315a940162c38d1e9ff33fe44f5864514f93fe631e864b13d934ae541864b13e501960328d2a9c4301947104dd380ca374a007c065001d24c60328930925b019449646bd80ca1af2357c0650d5d2496032892492430194490491980ca246248ac0651229005e0328016802b019400a401980ca00622b3c0650acd23f603288fc8acb01942b246ab80ca1aaa61bc065186d234e03288d28f1701943c5404f80ca013a028c06500a101d603280749fef12147f587149feb18f40f08ae905120b226aec65d1ab93fbe2ea863d0bf132d617b8cb49fdb25dc4b88fe58d4e1a3a7dcc0650aba))))) (q (q (q (ReplayFast.packedGroup 6 0x7c39b873b069e0d5c31d8159011205348b8827716ba2abc32f829d071a143c0399105040204d45168a330e22236c5cb910f14610a761ab863b06ee01d414e83111e5a2a3c5458a810d2630e62eb8c390f5d3cb638888db172e28c4516896f14690a7631d914705392abe8b8873306ae3cb2461d0170b95056629387330e760d5c31d88c321f605644a78aaf00de41ec0738f2d0cbe08048ad82e1061a0ba2796c63b0cf628cc4418f2d0e22236c4708b971592454c87446f980a60d4489887370e76149c00e834f0c761814329866b0df2138426c917109de230c87d810b05c20c348a182e68df3014c39b873b06ea194c37c5151811245c411385cf85de283214ec29d20c6173a37cc63b14661c6c4708ac9144628c488c8a2f19aa289a2e7c6f90b9d44c63999130a29f29542428a62a2631cec39b91310c7645161ab913b945a28d451885d70d2645142fc51318af2194c8ab512b93f6077c4f151278eba1b1450d5121890a315288ecd7113dd443e869896b0d26438287ec133043e005a877c26703a143868a889f2a1031b1468f4fdd8346274a029c73b00a504d6170813505b5220e5478a8914ca2a3452387110bba220a789c6b10f1e1eba38fca811fba293a099d0fd002d014e39981290cb6014a073d1710219014e099812900a62cbc339912b1e2601c421d871f01ce139c86640e7896a433484085990712137489380e702022832866c7371615259e04689668e3f44ac33a8073220a1c7c256872305b91c7e38f8ba714191c7e38f82db1a2a3ddc50641338252014c27c8f37165e453c895876500e210d42e9872902663e2284dcd15220a0b6a840d12109b530e63c785f880a704a4597867300a52cbe3338128922b457453245a9a2762a22114c2e105b60c040744129845204a42d4855b226116a609482290c0a18ec3348c39095e16a4519486589b20e3c59a45a98a5216a43888a3511b62dbc2c645a98a520b84188871311b62dbc3a38a348b1b31344fb428f862e27da139c0fd192904a6399812882ab35c45184129941a08a4329866b0cd2055439b83570c7604a42c690e104e628cc5188a2313be28d45158a2f13ee1b1438a875d11b623842bc8b6f182a384c4e28e3b0b523132139ca330c761cdc11486690ca619ac09481550b1a4384388865311c22b245188a2f0c0a18ec3628b3512f21d741c782090af21364270909b095a00fc14781d104e60a9c046829f221d16368bb838500e244948778527017213841778389011a089a094c2290ca6055439b9081161628cc31d83570cd2194c3358515165e169c33586530cd20d5c31d8515065e163430284fb096a038406b8915219a04a410e81cf10ca418c23c85910b9104a6173812905dd2cbe2d38a3322f61632441c6c5165e2faa2c6c71111c230545648f57223a28bc59a86c50076288c1cb875d0f2a0e64441858ca2f713ec732517982da0cfa840c2290cd2194c39b838500e2449431d8a330e262384564908122ef15e48abc75d2233446451850818c76149c05c8a31145e1b142ee9080a2331b14517510b88ca0e22883cb231c7543862c784e3223234bc22f84d8a1b70c4405e82e09fdb455c51846f58af2149a0aac2290cd6194c39b808b1a5e45c4334838916ba18ec30281550dea2832585ca31145628bc6938a268deb0224329866b011634bc8b882ef044e006c0e782090dba19a42f383570c761bd488590e104f228cc38d88e1171230545648f571fda28c489b8979201624cc5448a4114ea436c78e46f58ca619ac334863b0b26348488386f516161732883c5930c76441c585c4fb16161c6c4708c151592455c88e4155811634bc1c2843502a945d651a9173945614fc5124155811201cc139808b0dba43842c9852702aa020c0e89143841228c451789791592450a8b8c1970326149a8b7c59322de149a89bd137145545be0c685cea2db038483d516b945645a62c08a26a2cf0bc416d5165a0f60c2a589cb13121d458e5078c551435458606490f4a2bf37344d3515d94b614fc52447db8fb6078a8acd0f502e21e1a566cacd0e25452e05a803ea2930c2c494513b8a7e29d288aca6514ae282c30f89d8a16b07ac0e8509d82aa020a488c1f705b5242624287d68dcb118c697428f83e2074414782e084531cdc114446b89ba02d4484427594ca2a2462a8a4684531ccc31d8229122208a42358357070e01cc13a863b0dc909d62c785910b26427433d85791e5a325415a821705ce0bdc4af801b04ea0aae63d82aaa13b4274496c015125a2194177509d8dae088c88a446b845218ec23589118cba24427eec71121ea236c2428b9714ba29943588a60922315e41ab8fdd146511ae1ab863b070e014c038846b0cbe1b9431d857920523cb47ce85792052134c2928911096940a666d8fdd8e22236c5cb875d21c644443588a30922316642cd838909ba041c496908b01cd11ae31d83570cf611ac372ca35228a092a235c05308d612b437285111fba0bcc89686f785ce072c49446e58b32166c26990b505de357c020446b8a4a12d42358fdd1cca03744af8d5f122111ae2cc859b216a24241108d5f09ae42721f6c141128240a409e424b943228746d8896a845344ec8a783570c76092c8a583ef07ca0fb432e86770b96172451a86e50dee08a48659149145908a61c5833100e6) (q (ReplayFast.packedGroup 6 0x180e16384a2825b04b43014c998ae21e3c7be440f894e127c0658c98825b103c0968677045a18ec28a87371a6238dc4d5897114fa438c51f915d14fd38de39b840f1a6204b433b822d0c76145471b897f13762a245468a472222457638888db11c21e745648979166a114c4cc83930f3e213458d8c7f0382083271bc7370c7638dc38849118646244271bc63b0e7628c451788db172e1a4c55689931c6d456e829820ca2a71a4c5185151830e01d28a3ccbb13ad04b60968602a28b1e3c554514391e2432a1d0c6cb0742186a8a0c4730b5944f634e83490f1e328289dc9a10f1e0efa89cc8e3111e236c5cb81a3190216d42118feea263160c5508ab70a8a0c6c3a3512f885a17e2800cb6f172e1a748008feea24f00ec01c8620825b1cdc0964eef88561d0a6bfc31f1afd33162a18eee80a718ec1ab8cc500a5432e74187f8825b04b47f9c73b14613cd62a48fe90e8d0d261b4869d0bf104b6207863b025a27b453e83491fe6432c4998973135e2e5c5b78f210d62348c3d781dd085205cc79a434994fa34c431d85150e22236c1a490cb8e662a221a4c693126626bc5cb8b6f0f3a3c843588d230f5e0a140eb842902e61e5c03187f7109e0d2438fc2630d150d262278ff0825b04b4207867b0c761b1438f83490eba432c891c73513bd432e4c3890b13e61c4471bc8db11c22e5c5b78ac91e421ac469187af166a0a1421481731ee90d2669883c3069112fe5cb8b6f1f5d0d2638988e115922cd446d86c51142082c3ae82c10a2a43dc229879d007226643cf87f510720d2443690cb00c2098c71b434988a612fc1a483a2a1ef1cec4c950cb909a1fd487b471f881e1c7c63ec73514591c7e20789eb0d8a04b4698867b0c761c7c389875d11c215e45648c7d21ae120427b85510b96432c258471f85820f0c5278971135624bc3628d310e261d7446d88e1167e2b2459a8f1708a626644168e690f3e21b441c87cb149e2a0c00480a9074612f4647871f0a8e0db2887c735145d06360c68177035d04b6399812ca1ef1f2c00484070d0e1a3434b8f94a1db3e543464fed90660daa796c551173531f63ae861b071e15e47f6477b83be3c82096c40f1a6218ec28a871b11b623845cb879d159204b44dd8a8915062a344f990f72222282c4bc8b3521c215c47eb8453133217f434a87f5109a0d0c7ca840715a104b631d840f0e36236c5d08b6f172e34c433d8f2d025a26cc4bb893714fe2a1450389ef110643947be9003062e077c2948357059e02f40b884b3156e13945508e8114c104b679685150c76103c3bd871b11c22b2446d8b6f0cf631f43628979166a1d74104838f0af23fb439d913f226e14a40964fed89ca1362796c40f0c761c6c46d8b6f172e2e84796873b145a32747904f2d9a6229fc50389ef14a6220c872831703be12741674c7d940a31f453e477b8e36238456488db0f3a2dbc5cb8d311432348450e8a1b14424394790875b0d2625e459a8d230f5e0d0c214828503722b6434484530ef6098a37ac6c511e222947bf861c881f1cec2078a328c071cec519440f9e5a1cec301863b0cd619a4506840f0c1e1adc47e8d1d1fd9103e0fe81f50e761cdc7f68fb91a3a12e403a82d505d202e48a5840f0dea455a7f6cfed0e761cdc88c4fed8e761cdc5178a3113be288c44b875d11c215e460a8ac91fda2cd466a8209071e289c1e884d921da144a796c66b0e761cdc31d86691e5903e607c803e8bbf177c30d4d1d81ca3472814c7a510ae40a2566c317159943b64c98959097a14542d3905d138a01144438ba3072e0f72814c3db07ba108c23a501782e205b46144fdd8aa245ea301c60300a53cb64fb8711141a238456488db122e264c5118a2f13be28c47f686c5166a1d7466a838f08a60e4c2bc8a2713720af427088cd01de04040558b9513893c6e3ce86869b37291c1cc8a649a43449c50e4d1d9f7212e268cc69b0059336e18e8f1a929f12c425c80e30a2109de0fe912882b31b1468e4131872626e2096c2e705de0c34098812d118504d6029865b02b2253c2ad8053087604d413b494f80a60d5c31d87370e76194c89d42778cba0e3209ac65300a7014c0ac843b129e056421d8053026a09dc1c690ed0a520d5c31d873b19b52cbe18b8a08826b04d40ac843b00a6253a09ac73300a61cec597860504ee056429483570c76336c1a7801d09b2346409a8a349a3323c45c49140826b14a42c68ca903120b8409a80e899b744bc5194aaf8566366a441cc4d140d014e02981590aa209dc21d86671e7240fc39b873b161512a617a8a0c825317545f5405382b212a413b843b0252014c79c84d8825305642a8855b0a520d5c31d80530e6e1cec094837319b6220c38888db11c22dbc564874321d21a4c89c902880a70dec029494f8cce44f2292ccd507323462287cfdd0b5d09de292815980a6056413b8351003e1cec29386670ce619d432d850f22a2253a37cc76522dd143e1a8873b003a34841a7903f0a1e196c866450f89f2230a1f7ca170a7e284213bc73702b21cec2bc865b22ad056602991310e661cdc39d83570c76056413b8669227509de39b873b04ee18ec3999144853b0bc416e42778e661cec31d837b069e007c1ab8a3322ea2834891912e82b3014c00e83512262348446183ef2262014c00e83511a42230c39986f90a4e) (ReplayFast.packedGroup 6 0x3252907c53f13ea47044e1520d8c7e2baa8e0d1c118991e3e3c785fea41731344fa520986022f22903c2f91ad143362cc859b002e4332902c1f90c15306e0808c1aa40700fc02082eaa403175431f871ca3ff217463050df83f6437a8fec641236947ee0818b7c97f712145fd4d658d6a35928fcc06f03fa1e2a8f0c66f23c147de6ea8e2105ba07f406f8074a3eb160429f8485189a3ef447888f510ba2ff44478e851e4e39bc6e68d008bbf0e7c2ef51f38f1231a402481db047d47c63338ed89e1b32ec4e0474d9e1a1d320cfc19f0b5d21be821886f1c893e9601d803700723e92548c5090cf22a428f7c39f06d547b617d8d7291d3140c47451eb8e6e455a8f4c53f167e2dbc6089064995321742504ac7967e2dbc4368ca9158d35ce3398d72983b1d9433984811839479e381843988721bf28dbcbc10e85445e1818d689c170ab470548c98a0a1204464454181961504250510181961282639c48718e53d660138f588937190424d50cd8b36445a784c0951e112bee3278afa825318fc09450bb85fa42ea833c48720cd3a1e0328e86a17f37343fc4f599b9a3d626edc6c91bb5126e556849a9beb12146fa4d63955a358a784c0251e112e563278b949f33191c7cc50a1803e42fa22dc3af08b5411e850813a995f14ac6574919844624627f8c2f31bf93a1e14d9046998f120466349218446248271fc4652201107e20f8ff0919712bc71f435186a2232a032c29b00c9336604a8097067d2f3e0648c508de31ccc37846f58e0a368c24146f1a36e433459c86f509521bc237aca35219a283474391e714491bc651a8a2b236e2f3c866872b09ea33648f48737144a245c4c98a2f12b227145188a23034628346e786f113be074c323804500fe1bd44468ca11d321a6434d90caa3d343348db872b09ea289451a91e7945614fc2c688f110ba27dc77a89c4a3cb07d46e951e3887618228ecc50723b147860fd82ff1ba5477e28383010e5d37ce064885d101e187c6f982cea3bb141c58750cda19a169c8db8765112228346e2802f0e6e289c517899312b2288c51889c513be0e6432391db808a3a0459a88a9108e40a28ecc3030e5d475e35b860891231d9444851d585221c128e9c1fb134947460fa8adea39f027c5064ef786023bda8e6c3031ded472e17a8726a34f0e3c23683f0979f2f3c3b291b7234e13b439251a7979e469c5128765236e283417a82f905f628b487889f713be27140108891144547164528f6b177a41be0e9906ea34f2f3c8db8f878eca1c9a66bca4f15b2294a5e7ca2b146a2f3c66b84a9144a14fc8e289f6979f335c5178a2b146a12a4512853f179e27da66bca2b145e46dc66b872b09e21cdc51a8a2d144a14fc5118f871461441605b82dd05be44148d351c9852e01d266bc73719ad02de05b817901d1471e27a8a90958f1c2c56382dc979f289448b8993144e28d48788a2d0b021634478885d17fa3e147428bcea38b289451a858d11e2217477a89c51d0e28328e1c58d23832f0477a51bf8e6e28c28dec5d506ce3cf28ddc43f086e1c128dcc64713d53cf679e849ea36f1ccc1254f3b8aa213e42584be797ce186a378c2f50de1375e8a5892899170a4414982e0975b074c645424b8e6e092a1f6c0e3060214041f649858a0e375a38ec36705ba0b6c05e81d317591bbe0e580408d633cec4f2424b945e28d412586ef026a04b43b2871d0cce18ec35884b10a52261466bd1b71461261681f838f227e23c44528b351461092e5178a35146218ec096824b0cce335c5168985236f1b1489b51b5897e228c4bc91ad84123dda4c2d03f071e28c434986c5166a2fcc451835716de261469f50eba1ae35c266bc24b0d6228d2378ce87022d1ac609686670ce6289431d8a2d144628c41b386930d622b144798ca11455092e096824b0aa213e42e484b10de204d2125ca2f025a199c33a86730c7614541258cd709da339c5d3838f144a28d469891ad145a43ac51151ad912a2bb488c861a99af169c6988a2519ae2994546893f1376291c5418485073244441b38bf30c361a5434b88a3167e46b46294cd7944628b45128a31144e0d9c358889515da439a125c12d0cce19cc31d824b19ce0e3c5128a35144628b451883670d26335a125c24b142543ae1b390ea82170074085424b9a6244645118a3517d6228c5cb824b144a0d9c50c51ada35a128a8d9c6c514c146c63628a42a35f1b145294c07980e323a8d6c1712321390e7218a62a35707f430751a994ee068c4ea505583f641528d3c29702f601d2897c429225d469650185d51409468e0fb9166a0c70c8c83149af935e46868ae89969ea7292452d8f5314c9467e34b88dea33b28fc53e8a4f224229728cdca2f144e288c8788c54a33345d489f51979512448452b4d1d80de34728cac5af1455464e07d803e9c831c2c7204d8f8a0a0bf406f81ad1b1d3d867b08fb8a323018c440854c84db09b40e8518f82fe060416e40ab8156033a8c6c48b019912ce62685290965462e27f8e64a0c7099c0f89062a31312145084b4982022d22715cb97174238ac436412d8e6604b28c3c7f5109a3e5463f5185858e43d28c1c099012a16d2096c12d0e6e1cec8ab518182da1f8a8bfc2850e8945f63488aa8a2df1e6c78e515d8132024c4cf839907b942b640087070e9d38de03d816d2159))) (q (ReplayFast.packedGroup 6 0x472c0da87270e4a2fdc08291f90a16359403a83e307620fa430682d104e2005414a86c30dca35dc89b4271a47630ba0dacfd11bbd06c6180924303624972088c765020a196c02191e123f2044404481b502921b9408182250c621b0c36782711f2644da0dac1110112022c082865b008647848fc88fd00ea18241bf83bd0c6a47ec1124111820a196c02191e123f204dc0da811111fa01d4304837f2226355c26ac08d057106d63188fdb0dae005209bcddf0daa4a42088c65b00860364038875f020a4784316813705ea0c041128111011a403405d814f02a2104c7f2873c826f18b406c80710ebe478432d91f919820b746ea817b1ece02ec09b8ef7120640940884137877a38fc046845f0a4e0ae439e86a71aad041632d80431826041409b8463002a2d4c1d9923b201a06d447e80d91672479c767872109aa0b740bd80ba9d9f196c59c80d9124248247678945141a3e4e192830e9d9f02ec26d81510b4106d637f86fd0eca37fa09bd1e1011204da082c65b008618c431a86d72126041426886e511fa06d2372c149223d13462cb84ed09b506d632d86090766304c90491e123f237fc90a875f036a3b3c78f41b5820a139c39084d1070a01c40da819902a64412313c1a320e504de0828b7d04490066367865b0c121b9436b86d51f2647e41a7837506f2006431a803d00ea08945ea82f5231e04dc313810916f904de07e8136a407377c36a865b0c6a2d4c9778d1723f24bb450b82f52396088436f86090dca480c1ba83790c4e00f403a81a781fa069c09bc0df026d480e17a91fb2405189e31383750a154bbe6a386df1f254bb6392876524cf2f5450b4ecf9c72304c0fa82d500863b3c231801507661b5c91d92669d9f041476784daa5d7285c2be8a149dd34b9c77452e98a5234fa7afc4e71ebe2b92973c08b032e4b965ee903ea5c712dc85580b5003a2b9488584dc9527140454952e19f162baa96fc18f03654b7627c8af0a5b71d7c15186f50e4e0a4412682b8a5b3007c96bc1cb1bcd4b563598d0ca5a7074c16752d198520abc0628ab6a59f0e4c1cb8aa2833f14c40cf52cd86860e8a965cc7114e229ec2958a56a593280c5348a73090e14ac62450798b2a41e2963cab3062a31a22f1cfcd0bc61a822f2cf7905761a842f2886c96e70e3c5b952c585f614044da872b048e0b9a961c12b1eee310449452c1975a128a95fc3e3070a0ef42568c86a57b117c20a4d018f4a20f42428e45098a340400483a4a5770eb41ba83f49a0f3f0c57486c31a0d303e52b8a6514e214ac60752b98baa208a95ad2b7256a128295bc487090a296295acc710a5629c2959c1ed0426096a1b8c3ad06e102fe15e80bf05994ac65cb8f2103b215c45b785d71a461ebc89782c3063e21b43c984931d514ab6054816f15613ec61c089568283039418085011f620502151d2af0c12023415192ad0df54abe3048da30e0a4ab61f58dfe9e13217c59f8c1511160f7c78485b4a43b136c07f921c90ef21dc25152ab85821632430c3170a6a2182954c76317354a5694a8a54a54f07f430552a58cb23e4a951c3570c761842950c6450e2d4a7e00c9248a53b1adc37f529b97ba182290ec01524394a660e78224851b0a3413850b9843642e2930c0fd24c1417e01d803720be25927fdc03b006e3fec4b2529786ce43d294aca4506ce2a02552ca4d154a29ca949c78b03f201d2948c65508c54a3e01b8d00a51b14fc2c6528b94ea190c51e5289a4b22904943c64914f94a1629f8caa9b3f29545298a4f1b3e295a941ca23193a175c64d42198cca0862940ca75149a28f48908a5aa4ff29346478a5aa4fb0ab419f527b9ff21c4a93cc2910dfd49de4c58f29130d49d60268e56a4e728ac5bf89c49f2f01947cb527195062efc544501d8ce240728ebc65723ad2b8e4c88ae3083d108e21484230b5949be54685d7150549b61d68354a4d7013c1fa5269853e09ba094ca5b025229ca933cdff0dfd499692c86430c8a1a9c7c989e0a4c70a7c37f526185e60ba292fc2b703ee097a92ec03d026d496e0f9860aa4b318f43218a3ea4af1da45678feea4ab0bf46e7525396460f7a928ca8314163f5c4f9524f95162a043498a8ea49b192432589e0a4970eb41f84219843218ca7b0c3530c5d3b9e77380829527035c25b41358a02399407183011ec214041808a93026a1caa676c4fd16d52c2667685b2960f19b458446db8db62c1a924c3bd08c5491e56f8e0303fe01cc1c252458ec21c9246bc8d71251490e18088ee8363463c0d840179876005a920c6911c7148fe23284690c5d48f62839226a4770a8c1508630a4730eec67352378b7a1c9291ac62d0dfd2c0e0388b02808701040218634a43b006400b921ca4670be46b05231949e297486b8eea88c718d45a9862e88bf118c22f862ea36346c452051d98eca19d48ec522f8a061d945c8522d8bba1a228dccc27147e46e453e402394ca295c5418a47141627cc01189d8a4570a4c3825229803e380a8c4d1891425489e1818da4a44b46bc528522391462cd2910c93712ee26cc3fc521f925e25c44d587f8a43b010c01f84e0a4370bec6fe5219856a085c12e51958a7e27140d19194a41b2a2454185d524191bc639d86f10af247aa90bc675238d2db61888b6ca42b1c1437d82a30571470629f91c0a4271a4c50352118212) (q (ReplayFast.packedGroup 6 0x5400c80411e3e324430c88f909ce039c2258db9117216bc0d189d113b2271c4e689bf0c9a12344a088f112df0ce43a349418b5e22645fe84c5071e350c68b896f235122e644687bb17fa3ddc5be822101de24a444280bd1171134e0d180450b5e130644687bb00fe2eb4092444b942e28545098db9091a112c5fe8df888972234095c5af0346270a073cf1f0c32196c00a812b0896007c4a084e7125212ac39d80e71419112e47c84e71282010c6f382210ad904ae78f84e711f2196c0958f6108be3b02095cf1f00321b0c6b340418032005432d852908962f5417a812b0c32139c260894109a61cec07380410d86139c89b40418c6218bc11083530081039e0738b7c89a7112c17a80150256130432d8bd509ce23e430c8c91003236e426982f51eee2df411080ef125202f46ac87b717f239d26acc8b9123214bc6ac89d8923335644e748b99ab22732269ca5b14ca14bc52c44c1a466112a095c44b0cb60054260923317aa134c0958b7c89a7490c5ea84f505ea0b7c96c89288983006422582f519224b2c32d8bd5002a358445c84c109a6166c48c82ea9173196c00c852908960bd464892cb0e7644146b080150a4e1cdc45c82eb0442235c00e92bd00e6426a45cc2f5002a02d41108f76816b24a405a88d689830bd47bb8b7d0442375c00e895e8897112c17f8c91144222e42604d6789ce1cec89b4753803e379a225c0190a52112c3a98a211172285a66bc56d1b7122e6297856d14291d4e00a865b192240f43af84fd11720ca41698753001e485421a84b891731d7c3ac86bb11a61ae407284b91172007c1c3444b8982112c3998735142214ac5144c598536112e22584c10ada288432d920913860064965801503464bac50685af11162dbc3a18739022130e65268aa5093d2d06691893d8e7229da225c019142e284c00a8a0d0e7600646dc8735127a2554489898f1422286451089c3142a490c507876b06ce37d422590650f36217478e88f1077d258e5278d2314a524f6506873b002a1cd400c92cb039e36e426086f99426068c2d7888911162dbc446885d14322554489898f1422288458a8dbf1f5a432a260c019142d0cce52d84851499006632d87652396006414dc735141908a62c38eea8033196c3b291cb0032041639c8a0c8033196c3b291cb0ada006205bc6910e89006632d87652396005408280150eca196c59c91cb19261c9428184f9039e00645088a1913ba283c08880b70c9a0d9c86d8c588033006432d87652396324c00f8b390e4e1c9427c8503002a074c16882d50402322c14c86fd0e0a1b3c2de8759141a1cec0828a21039e284450c89dd141e2854326893c820b28642eb8a1c8033196c3b287250a06324c59c81050032130432d87652396324c59c87250a063f4c082c3bd20fe023408240198cb61d9464991cb00323f4a0e7cd67256e292205bca11143228744ee8a0f1442044432683671871006632d8d170eca472c3178635039e00642b680b6834f28b451a87af146104466d88a2081d305fc0cc40b78cb61d9439284f923be324c393801b02221cf40d380b71f2603a20daca6914e21a4c53641b3a076128c0d8ca4706ce2a0a0d3c2e122520c8c0d3411182220b84194800f034f11fc90a411185a603a40c3875880331b0c32d87650e4a13e42818c9323962ce400a869100321cd439986b9001e0b8405e8a11256e28b451189df1462175c1b3864d18b10066348801b1f5208a4188829b06661cec510874511e223cc42e88b50eba28542c3801914ba292451c8367085d006629a851719ad005632d8015003e07d471c80191bbe1b7c39281110a0613e456f41118032377c32d801523ca0bd400f81f51c721b7c0d887250d4e1b0c35a92bd0f160c040c4860d2406069c08880b70eba15e42938db68363386c69d8ade834f12b4088d1291419006600c865b002a07d430691e11876007c39283e315be386c83f83bd020b1b5414a4019802a07d471c865b23ca0bd43c58c3b003e1c8436f87ef039e062400c80e50969006656f9015141a052c7c940158cb6005400e81110eca1be40828bd505ea48cc00c8de50fde258c1dc834f076e088c285803d0c124a7c0d388fc803304443b280150dbe0062082c015036a0ee400a81b5069e2d04088865b0c121b7c3f78225011223f4306875f071e1be43b281b11e3e0c0416882d5036604142b6c73b141904162b6818b028604120dac65b1bbe4bbc0da41b182221d9432d8015185e1be4285801d1682182447e86df01be1fbc1128089022606c26b3d2b71acd30be1ba83ad168206d237cc111002a196c8fc89ad06f601d4304895701ca1c84372c4b900ca0b72088c0150cb6472c6498725186a06d41a783ad076e182447e811109f234746ff8271052a1b0c6dc875c8b8f272c65d8a5a8223005432d8c93239606d4393834f0c1a182447e86b305a247c41db8353075a1c9461a8bf723f2142c08886310dae1b8494f86e50b8e2852372c5570df1171e28a873d02963552088c0150cb6324c8e581b5075a2fdc3928c350a161c9c1a7860d0c1223f435982d105aa0e3c11282710b7a171c0c58143141a1cec082ca13142a161c24684c510ce20a428f8a110a6a288200ac65b23c2041408891cb0e4a06d437284fd0a060052372d07f077a09c41128fda802b196c02191e10222) (ReplayFast.packedGroup 6 0x495626e8d6709b142267599088a48b165c26d9243831e172a91bc60b0c1207f41c18074a40703942b184b4a3f748fc23151df8cb2373a8cac57d1499144e539857d14d1021e556892e810b138426d83b30a25020e0418087010a23528c7c53518c9447e10d865f1ec544162838af2a1371b5c84d50db92621382855c58714e1426e36a88d4a133272c4f28a391492008452e509381ca01d283fc4f71d1903ee60984d909b603ec07f801721453b1646d88291d8924b6282804d1259419e1c48bdd003a42aa81ec6b317dd40560e582249e57038c27d8f2a9fd7121c6564cb58ce24952611c04d1c22040465a819118453f9632487109fa71a0c28e4fd1890e40120acc58702b12b0618b82c109f228442b68ac1142a217447890409f9f27bc17c8a1c8ec313b492246e78ec21b9c91b4fa9887a12c27cdc367138d3d9e5f084a09ec30bd416e4f53815e2e5278ec64b0ef53bde2a38ecf8d321d0a760c423093d3a5602290289ceb0aec15e8aa2983f13dc60f4e458cb218d271fc52108421d0a43cc879085a31a42a58287190938be246858702ce13141a384089bff0a2c12c4d6f8bba3faa018cb9f019200c2496c4811add235649688d49bf30e143044df78cb6345a6fac5030ce6307a6ebc2ff012136a639d8a349b4b1ce45464d7791a603944ca4aaba3ce2aac14a443981fe03ec00b803e84e309c491d86d70871359e26b819708c5356691f8463032e1372639cc730eb9350e188904098b3024417a8c5899bb139c180814101c63f3a64ac3011bf931067e88de49867308473b80ff21312eb638582ca80871e041dc821b0cb23f6c85c8e2f0086357c6d492108ba3395c0458db5030717242e88183035d20ce23383f88f430be46d245e588061b1c34345e396de2cfc24390410e86127c144816f085631a43bc80630f5a20cc45f8bad0f42033416285e50bc621b23d0c00901521e825d6cb3f090e127c215882906ce0d6435085e5019a02a4053886d0d06419a2f2cb3f093e10ac74285e515652db600480a720ce3d3c227840896833e3c7cd4adb89f23cda560c9c313ea28440648a0d20761cec50a4aab890601cc15c4aa580de15ca4a0c09105ea006450b80150082024417a80e70e760c0400c873913864bac6d881a315551be68d485ae81cf12a4048c01901ce1be451580910afa28a2048cc910df228d400a80910cb6010437c89410e6e44fc478885d1e3e48242788a25144628b472580bd141a2df46b08f77188202d24a0c01901ce1be45158581144e1be6073809119223c7c0208019002a1cec6dc84f10e721be453d894114991be637c89630e8623c444c885d0afa292c51d8a6914da392c1b385d7017a2b6c2ff49638afa29c237cc57d0369039e00a8c910122196c020801901ce1be45268a57149248244e481a30b5e222c5b78963120b1ce451246f981ce0054648865b1e3e010400c86f9120a30cc515894180320054539809100821cec39c8a6714ee121c6918bc11871241632d80150032010478f8c9101ce1be44828b3f10ba222c47885af0b5a1d0c2138941144e48248ca49418cb6005400c80411e3e324404880e70df22174478874705122cfc445915f10b2209439d894124121ce40da91a9090e14742018d2312e224bc865494190ba23c452e8f530e722982482c65b002a00640208f1f1922024407386f9120a2974513873b085e4ad41b380bd14720b74921831119ba171a482c65b002a00640208f1f1922024407386f9241213c448289410e762b041b389d1154a29a2560c9c714762a960d1903b0b5e02f44458b6d05b92506516836714452416904849f094e121c05e8905141a2df46b08f7712a6310446b49058e760b7416f8a150646358422582008df329ec532920909e227640d881a30b5e223442e849f090e0f2e51a812b8e7629c2073c0151922024432d8041003212f40739243025629ec52b8a83226a291c0d88c5310b2217c59f8bf9104a2b144458eeb0b5a28d41c783cb0e76345c538926f151a1d7428e86810bf104ae00a801900823c7c04880e7248604ac08a86130df223c447a885d17fa223c729915f117228445be8d61258522e625e8eeb20ca417c6a18d008df3196c00a80410122039c92186f9227e345c1c788b88f7f1efc43348b9897a28b45118a2521e22b0237cc65b00820054048874706220b7405e873912c637dc5fd412b897a24ac4b689a714e629341998aa518a628ac42c885d0e76209458a88f114ce14743a18fad0842432a073c4bd002a3244048865b00820064073812b142e2934515844b0df223c442e8bfd24fe391405e80ef212224a237cc019002a29cc0208b40825700540208c91012212f409591890df2270a095c0150122112c84a812a8983357464a444b84420b9a095c0b516f9039e25e89d914f6288452b81a30b5e223442e8bfd191e02b477580bd01de0e3c16f82dd21222f8c48240918032024450b8f1f09ce00640738db90b021cec51340e78122324451080410c3202440958041002a222c5b78a0d1432348c39c8a1c812348cc78f84e711f2186432d8c910082006400a80e7089613044f48a7314f6296c51e8a670c9a28ac0488867097e24f2048c0911109130632d80150032010478f861911f2139c073844b1b7222e452e89e51d2a28e42e380450346193426048b98cb6)))) (q (q (ReplayFast.packedGroup 6 0x1dfc6264b0581921dfa55fca25263e2712354c9d914ae1aa4523475f9cf614dc55f87b88d53282c4f98021150511661c484590116060a289c0bd20a908c610a8b048207100c803406b853608c43af851300d61cd45d384e7144901ae39a875f0536144c7318231020619cc32d867500d6289427392e30e62419c8bb903e8a271cd414d82310a261ccc081865b0cea18ec035875f1a2a28b44ef8a29145e289451385d51bb2271472e8c9d008a0e6448b89591326161c0ac8d1f1ad628c436187e7107e1aa46d78e0b07b939763af829b04622894081865b145e01ac51685d5144e144c399863b174e13e43988db92232347a6e0c3991f46315268ac1030ce6288a67dca130b0e285263ece5d137d257e17482e712be006c1134231820619cc1188735144508c63998735145233ec1188c7d0536125c28981030cb619d431d806b05ea045c3988d310e3a0ca468a8f7699f708c463e87350a261ccc08186730cb618ec3af8cc919f61d7c600c507180133ee6dc8cfb14ea296c2ea839902b2370267dc4970a5634f442c8bf9233531f60358c7c96772b248744231892e144c08186730cea01ac3af829b0462398c59d89d10e6a4c8259dc1030cea448c289875f053608c47318b3b0e6a27da59dc0210e6a2712118c29b0a261ccc081865b0cea01ac3af823114d229644f38a6b13fe0d9c01081df139a3aac4c288951b7233ea118c7350206196c28986750c7601ac5138587145a28bc62a886b159230544338b9707320d9c2ea8bbd07b62bac11889de91af161c51345138e66144c98e84871429144e08187330a2601ac33a81cf0ebe398c59d932305ea045c4a988d703963dda59dc7330a261d7c0e78e6325a2040c339931b00d64c5c33a93030e161c1c31d81df263a2bac59d8cb8a63b144c39a8a24a32b4654525531b9476121c51b531794d2121c527530393ce121c4f152d19392121c4e645138536144c273875f00d6040c33a865b0ce637645d392e30e6a419c26c8579212f1cc48ab5067a0ce3ce4046846708b201cc35c91088a271cd439985128953284c2468a1482071d7c39a931b0ebe1c94081850109f213f4273806b095116ae9688aa089531cc439a87331b72144c2548a2c8a27289c2468a288953289c4ef89c51446434402291570eba1b0c84b41038ebe1c9c39a810305f62832081c75f0e4e1cd4254875f0e4a4c7427693030e621cd4399806b2636040c38593230a2629a45338a3b13ce27342d58a4a8a27121c51241038a264abc51293171476279c08189fea62f4c5c4f48a3d139e0084500531793be288c2be852b0c9a0d9c24f8d29167e077c445931713814c8e4ff848713f54c763af931d005e0a6a98ed31d0e66073c981873500d64c8c4e089d1137e040c4e35099a13227f2991c06b0e6a4c0c39981cf263a4c8284bc6310c5e08241c784c5212e21aa990c9f7144a4c7e51689df0042288a98ec75f0e4e0bd414d53038ebe1c9c39a84a90ebe3f0439284f10e6a1ccc981531b805e2832981cdb913ee28945138a2b145227142958fbca593022c04486dca55f175c51850d193be19345114f5193de278487389e4817702ec0414e7d9cfa280a289c5132592293a081ca250042271201fc103007d368e17f82dc8b9f297c2c38a6a87d73d44534406b8cce1d7c39283eb00d6199c359860b0ebe1c9c126c24d05450fae03586670d66182c14886090ebe13e49818727049a07fc90a801f21a101ae35986670ebe1c1437e806b01120aa430487350e4a4abc59c84f90a0e434400e810d0b9d01ae359875f0cce368c37e87050e62182498187250dba0fac95784f90b7a01aa98cc2a905421bf2151d2af0546182a98bccbb14014c56278866107663b942349254a627113c131807b0fed35963348d64a6232dbc41487470a3e0c440a1830ea61f27bc34989eaa61b0dec307530b8bc221b40e18620a58f04bc4be92c7059d3e6e7cd89c8994715846515307871e4c1a758c0df1d61474600f91d0a6130de403a53078d86379296dc66f192501ae3af86670e4e1c9435986090c161cd43ac8d4d25b60e14035834f04863912151c2a3260b0a4415c5303a07a1acc3af86670e4a47e486792af05460ae2648c0df1921433e3b18565242a1d6423f800e99230bcc16e48bf917e1a9206cc0d901051afe35f92a6987b30f490a46e787c2433a035c65b0d66182c30491050ebe01ac59c801919220c143698221248e07fc1a782970522377c3ac86e70e09391e7018727060a391c6209247076e444a6f4c6a71bd14c060e9807ea5ff0c0c30c526988ca065c46a50a585ee4292914c79b238b1fec3f14fdb8c7e4712377c123024a029406843518df61bf423c835124d21a3a369cfdb0c6a379c88992288c53007c00d86ef0c52182a368c6d10da6235297ec97d059a04bc16782bd062a3eca97dc18f05dd3d0e7a1874286bf1db41af8ab6990b0c5c64252f98a020c04071813c81372234445885d16de06cc04d9040a5ef226442e880515d60b1c25252f5890e3122964d2c913a13eee06481a31f76129a979c9ff14ce31244e652f18cf22d8206dc0db01054bbe3bf8e6aa5db02241138f76a09b121c81d849f0e9e031c060904ca16b14bc7a18d7aa03b1cdc728868e9bff0e0480e41eb83d637fc85a52c3875a4a7e1b983f0a4ff0ee492ec4d90b2a) (q (ReplayFast.packedGroup 6 0x3dce516913b0c8208b448b899312b227dc64e828f17ca1a7473f880f17a6334e66982ce9cff23c46c98e7e9d7b01ac51a8a2d122e264c4ac8ba71bb200bc39289f7193a27144ef863b0ce62f9489d8a230d3a1a4c7b58a3111e231347408aa1156e14ec39b8a28960301ac51a8a2f160a28b448b899312b2139c5808a29141a3af43b28f73174e37640178a23237227dc64e89c513be3dac5f2913b11e21a746268f6520313af62738ebd22c32f344ef4ebd946a28ac297857d145a190489d8bf305ea486c60289c509a6288a5f9c22d146a28ac2978a2d132625644fb8c9d051e16345f28bb311e223ac34e870b057a0aec4078bd3104a37b41674b01941a2c142738bcd160a139c516806b146a28bc4ef86410e6e28c488c8693160234fc1ab8bf3071e13642bc8d7096031a4c2ea85290e861d744788579114a2c0481f4b05944a1bc4514848722c227145828a2b0a5615f40d18c490b5e27dc446885d02a92c1650691610de228bc5148a25145a17545828a230c7e3af451384ed06ce121c0358765146a2e9c29a858d13ee4bdc4784b05938a140c0358765146a2e9c29a858d160a27da7ecc0c91fb145868b084f5141a0bec6b991eda42e03aa8b0ca2f0de228945148a2d144e3af451191ed14193d663b2872e9d7b161c65885351b0301ac51a4d0f8a021caa5b6c5011795096e51188f117123f9451985e704b62db4514425b84b6331e88f8a0c96db23c45c48fe5146623d4447885d0a5e34f451292ff0c4e27124c6c1d9266a3de21e7d12f079d215651189c50c920d9c8b0444587a242cc10b89308847125c0358a3512821bc42118a2882ab121c295849f06ae01ac51a8941145e108c5118367145a47c40aa44238b4e121c0358a35078628ac297891713262504517842310b22cfc42e8825111623c43e2851d0b5a1d1c3a18421088a0a2475e442380d628d42438a2b0a5e127c33983c310aa263447588f5104a223c28e85ad08460d14222836d1b0211ca4c6ca2d146a121c515852f131921560358a35090e28ac297903b092e0f0c48b89931b7e21546918e831f5a31a43e1884b16da20a44458f651eb12db6243851f16da051a42aca250a6a121c47888eb11ea21745fe8825111e40ec24f835706ce0da451193430a3e14740538163198e28ac2d68147088a2152663cf73198e343c51353438afa28ac7b988d6959f19247f28acf12d54d062a4933f818e3142777c71511b62dbc2a38eef15f14cf677b90ca9c6f38dc99d51c582da471299dd0010ff14ce62bc84d7226744cc3ae45e3967e178c81d4c2385ee13cc6115337857a030c16653358e0e1c2c71553339ce217ec2fc81d906bd1abe3579236a663182c91b81fd01ca12d42b58fb90e794cbe2728e5ea65b0ecc275925ca65700fc95ac14901754ab627d84b51d12035a954c5d51b8137b60138dec8ebf031c3af5199892e4ad2617c73f2331179601392ac82b317740ac415d803e30ba0adc5dd0bc903762b092a881070374041414f829e020a0a4c1490105054e0a98082820f041c04140d381a6020a06bc0d70105035606a80828147028c041401d803a056a00dc01b02b9043600d810c821f006c087532993e62bec5235327890e14cc1b18786a64b03842b1838109754c8e4fe8a5913960324977532194e229ec2bd8a64a63f02f481d52f9817a03bc09e524b94f6068c4ec51c983ea0742896c587142541e629f8c5e82a305440414d09a3ca036416e4bf1890a2fc438a4cdd890a2c525abc547062e23943c288db17422e248a1879b1c461f3c43c81a495f3121457c4a9386ea492a36cc8d50db2240a4a9c4eb20f10fb63258d0882d705ac0b985ae81d7040417d803d12a63254075411381c60c0401e814102262a4c1f683831f56472416f4a9399ba3322089d2f9060214045ab818f152640e4089511781c644b2724c5430e85391e7da82ce9bdb147c28e8163068a2ac25fbc6551b8a2c3488b86551c9214045fb8e471bda1b4a98ec5090cc21cba98dc6612245337618084f51cca33742e18b5697672ecc16450a385f613d47088a9912a6428c26b8d5e9edf074c7b751b181c63efa602c4fd18093f3e30990e30de23f3c27384fd236646c431f8bf49f9f08b45e586c51f9d4c5e7368a74a62b13e4981c67515e12fd661f91b100d6438c8888d310d8a1b2c5fa93151a492fd661f91b107321b2c362806b21c64444698822d17ea0efc50e9303235a1882981c581114a1f149815315873208b45fa8d931efa4c0e49b89b312ee16048b78899100248825fac58111e22ff445284cd0c4203bc50e8fcf17e94b4653b876b14c1466e2738b5e9d3f35c459a8579071e40fa61fcdd704b5097674f860084b7401c97f902709fa0144273866304b61d4c12e856c84f7426c319425d8cc60be461f425ba04e401c97f8209043613e427e84e700d6466c0e4ca210222244c4aa898f143a270c50b89f51432283c5098cd70bae1b240d18aa9062e23c447a88f7101e2ff444787851eda3c0c70285af067e402c3cf854518d21dc40f0827b05760722102c25d04b61d4c15b8204a33713e42738cd70eb945de23b83f8a04f409c17c856ca2474c545da50078e761bc49198a0c987f3dbc8038c3ea0cf0be410d8f6f187e1d4c803c29104093e8e2818af29cbb0be48134e0b877218ba68acc710eff) (ReplayFast.packedGroup 6 0x290c3498a3e9b9337248ce4ebd94ae33246008a6526424b2c658414181c614046ec81410eca3efa71bd213140536064ea869313a1338e27183bb09b12ae62d685af084e2ae2647c43b070d2afe5ec86cb206523be47287851c6e236a45cc3670c921c1c5968c5d03be07840ec8e250f1231a42168427094e0f7c06480468f1f1c445b88d7e8b5713bc54c456f8d962c9a238c3172081096e2f78fe08457323c24f8e851f69055617d88ee8207032468a40e78206271407381550cb62c3c506410381ce0554579810281cf039c28489c50a06040a073c06b146a05540738a250456184c4c9825b022a141c27a8a2b144e43c475e88f111d623d442e8bfd111e2c542c088b884b701ac51a80e7144a08ac0aa89c500a2096c00c84ed13ee289c8788c6110c620542388abf190a3dbc506447182aa096c00c89f7045627140738a2509da289c630885d11e2218c40a806b146a0a3c642874b03a6490212dc9c5020728ac0358a3501ce289411581551282470c4fb40e78456055448b899312b2039c4fb8ce3138a096c4ef806b146a0a3c45e8a2b03464aac47888f511ee1eec447878524e6040c27e84708207096c4ef8ce3138a039c4fb8155117a28ac0358a35051e08ac95588f70f0a49cc47a888f11e21eec0d1804f0206245c4c989590f1e11c6511856f1d3211c42d5478f96c60e0478886f31f3d096e035815519c6271407389f7045628d412d8a2b03464aac47a888f0f1e139c8b485ae8f1f3974506425b917a0552081c155117a039c0358a35020627dc115815514564aac12d90351419096e51a825b1459040e76f81031452039c64e8ce3145a27144fb881500d628d46c0828f11e20b3c05e90cd09fa12dc1ab87370f1d433648b899312b24332081c0e7193a338c4ef89f7145a27140aa89171326256476f88150f0a01ac51a8d81051e2ad447888eb05921c2c0818dd1219b288c8688f6a82072094671822b02aa184c48b899312b21d949398a2b055e15f428e810318853b7e47b8ebd80d6360607389f704564aac51a4ce382aa28345cec2fb0c31039e073815495e30bd4048432f92420bba115c1550456289419788bd89f22bca197ca0d145601ac51a852f14520554020865b04562894294832f09ce428c76f859b219a426c672432f845628940aa8a2b00d628d42a18545008227dc29489171326256491989df065e12e425880bd0a0213f44e28a23034630a43dc87bb16de20744468e991d790cbe0aa865b045628942948041145601ac51a852f145248cc39b832f06ae1e3c77086d3044222f41bd8501095a2bc40a8818b25be02ea578c37b07063b8432d923311fa1e2c03a82a305221c846ab8ee7026d22f60aa822b144a196c2948a2b00d628d4770804124661b4c1108a2313ee277c14784b50e5602f417d89c503463a2461480db0f721e2c5d092d28f1f28c451a828f145a4abc0d38c9d0d261e3a3b0c1cb03fd08ae24b822b0b4e01ac8ba442399c6227a115c1551456006411540a189460284090422b82aa196c51581550456289c276876124fe28d429a8a290b1e2e7491c8a0d02aa092e0838109002d08ae5788507049636044e289f700a2288c24289171326256429a85490a8e28a4506822b11e22aa421190cb0f2e31a42c58b15117a1d7442c900b0c3e0d9c350442399b646fa115c9f702aa203c1158f6f1909092e7d18154845727dc42e880f0c3e32141ab81d30c1a32720aac24b02aa473c11586f1145228940358a350a6a05549a18487138a45845158c49084627da8b0d22f02a903ae27a80ea8a27144c2504155941a08ac3788a29144a092c0358667146a14d40aa8a2b0eca2ce48ee91cb144e27144fb8fd518c1055611586f1145228940358a350a6a45bc2be8155167e217444588f122c216ba8b7ca23045628942d386f1145201ac51a85350496199c5068a2f13ee163468a88f101922ff44e2881305f62f2451351618672410280cc69105453e662768b069ee703bc267422b849608ac644c4f9160f199c578422b941a092c583822b0cce2f542808f7284572c1c5118a2b00d628d4115850109ce271480c8a26845701ac51a828f13ee092c333822b13be28bc5838a230c8e28ac50689171326256439582fb138a01140d18c89036e406451392e31ebe0d5c07781230f721ef45d08c151eda11bc7cc8aa2a033068c5178cf50b0247ac5144c89944608ac4ef8045145e191c506824b122e264c4ac8e0306ae0dec7ed8a270732160464483da9fb7041c7af4b07941a08ac125809f09fa2c1c1c0866d009e0fec3798bc68457283412587a1206a08ac7b9c9c509f228ac2738a270b0228bc5118d7114621cc451a87371452068c67a4ebd9552388c3fc4cf58a5e2c162bd8cf510252ac632085d5172e20041ae8b971742268455a8f6d1561092e1258a0c96032ff445284c5099a2ef405889b884972c04513806b146a28bc5828a2d122e264c4ac824b09f2140427e8a2b138a288c02885810c7e0e645ec8bf317fa229426284cd1e062ef405880ef041226e457b89df13ee19d417c8fda97e723c41df89678b0245ba125d1611602289c5178b051d7a1d94515858100d628d451686412276092c514848d17e60bd46028a2312bf3dfc954424b845a28bc5828b01144e3af43b28a2b00d628d47b9813505ea2f54125896712bd))) (q (q (ReplayFast.packedGroup 6 0x147c05790b118d1134634d8d711eea2cd2208c62b1fc10fae29d8d908323016c6f641698a5215da02dc05b1b6104666c98e368163121c1b388d080b705a4788873f0162069c98783eb249e016c71b8119112e23644708c150322193c31584111fc20c6c2bb419197f21cfc1ca84d1032118ae34e869914fd104644b88d911c62e4c4708c1511b62dbc08c873f085a10440da84d11fc23a0c0b681711dbe3f746148d8089a3193c1ca8cdd17460f7476f80451fba360202dc89711b22fe44708c1516f6236c5d08b6f0232169c3278c4d1e5210b4208805b19ba40bc577870b159a37ec3ab405b912e236c5b78c4d085a193c4708b7b1e523cc418b88e50f0a30543cd8fe11056214402d8e831b2a05b474781df067e08d41b74411885a123429d8b151fc10fae073865b07d605a4788862f071e2bc471b873f0e7606d42c384c71ede22f48ee8edf1b02032429a8bfa84971df407341a787d600ca0b4c411077205a408482ef04364c3c3158d5f05d202241dd838f07d602c41e1873f034e428c57884d11b0238dc7b78aab03461c84073873b09b606d42bc852f19c1069e08482ef04121a4439f924f112e236c4708b6f16f630541258d811fe238dc18b81a702a602ec39d80d7036a410476f424b8c9e011411e859f07b905a6208838f01621cfc49082ef01de092c080863b0cb6197c6c0924f261e011444b8b9511c2238c60a8b9307ba048c2138ba302d23f82208c3eb123a3dbc20884e11d96305e2ca859711a910461f58b5d261e02c439f891d1ede2bd4927889711c62e4c4708b7b11b62dbc64685ab1b02193c02280ef0212041c09186391d96082449888d5047a0ed4665833d1dbe104482081b4923b0fac39f891d1b96493a48ec3eb123a2d7632f821b0c65247605883eb0e7e4c3c44b88e317122e4c447891d09c23b2c2bc8ea70f8a1d7470281b50a5e305c7f0491d81de040470a8d8087d72d7484d83eb1e2224747b78597183f04242704b5da1360fac7888109183d247639f909b07d63c4408486c30eaa06d460f8b5c87d71cfc25e86c307d61a4c4678ff3036906466c581b4816328fc05880f38daa2472058ca3f21a23c448b7865d01620eb431786c3032246fc6fa80f3009d064639f83ad0cba18bc92790d11e221b0c4678715036a1cec0c840b1947e02c439f90d701ce493c0c88714a1af19748688f110e7e1cec31781b506631b0c467419191b62dbc89f87410e7e069a058ca3f066245bc32e8691071e064405884811abe0bbc111862d11aa1bfc15c828b05262034864c153061d20368a98a2c81e71d9417d931c81630cc48688f1122de4c3c0aa8f6f022a1cfc927871511b623645c48ba117f23ed45f887c5099a131401b80b1101a03cc24782e90f620bcc3d4876d1c6e033c0b04191871e28fc8688f110e7e45bc98781911ede4324927871511b2238c5c48bf91726223c4838fb517e21f1426684c521ae457c01b80b10e0e123c34f869d0c9618dc0318fed165943268688f111ede1cfc5788e3701ce3ed4263877d8e7606d2263c48d0a5e1df42624191a2de013c348873f0902131c8b8924f183a140c3b288bd11aa3e7c0c890c9071545c62bc838f06624344788873f0e2a23645fc84c5091a0bbc0da82230b262352263c48122de013c6c0838f06624344788873f0cba1a44263924f22e21bfc8ce8edf1abe0ba4177830d0446020c64582b8a33b12145f893410b163bbc7f051718662307e31682ee898f12042818765117a4672198d0d11e221cfc8b7865d0d220cc41c783b1075a45c40278c1f249e2bc471b84c7183a140c2408765117a49a48cecf9f07821722263c0ef1e221cfc7b780e70e7606d42bd848d0a5e1df42634c1f81de1c547fe88d917f213342bc8c1f1f6945c607e801701f1307e240865d0e7e12142468edf036a13dc2a885cb031e005c8a58f36866343448b7865d233a03f4027862f0d861cfc788865d237e37d460f8819249e3b7c198835715f2233c2949171036946fe7da875ca33b426c6a250d18cba0ecc5f1919d021243428cec73f07662aec6c08b1109c2137476f857909d613c47b79285249d45be8b790a71e2145be019873f0d86358417c924f05e238dc17b8d810e2a3194471842d17261d742c58c6b1fc203bc63b43eb8eba0fac39d8a2ca2d349649434ea78b36166446a4ded94fa1a4c5424dc9967e4132312ca190c4a0bec75386f121c61d742bc8e1107d5201e29a85e28c4b29f46988a7f0d321a6c4d589710e7e141c27a85010a123dbc86a8f111dbe1bc451f8581090a0e640da8dc9100e2fec433886b01522cfc4148ac920ca14746f68681038618928b0c6810a393a9e30c8ea70eca438c7b78a190ed6486c52e50d794fe1a6434d89ab125e1f1463489ab12e229fc805876aa1a3426c705810684970ee41dd824aa0670bdc81950cd89ba136407f91fa88730ee41dd8438a067040460c4c178d92394c53f8c17111904667da8f6f0e2a238c5c4888f0f8a381408c8e531fc13dbe7b78a7282333ed438a842d11c6223c8af88d90eba2fe44708c150a8a3f843648b15174a0e5449b8a7f0922133434f86490f263ae43d9811901e53f867df8a7f0d3e48827dfc69b0d26487a7dac4bd0b02435c7b7c69314ed3c46530869314b9201e0e78f3d100e0d9c4048dc89dbf294c3498a4e947f) (ReplayFast.packedGroup 6 0x26c51f873f0822493c27e8f6f023216bc297824a8233064404d8a3f0e7e1044927867300b618ac4458b6f1a422af47f08bd502311b7639f8411249e026c51f84fd1721094e08a809b147e1cfc208924f0ce6016c348877d09e220343b28481183a1cbc38286fb04a620cc36e480d813628fc39f8411249e1df4278805b092e1bc40da86731ede040c2be8e3717aa34823bec73f0822493c02d84970de206d424385351a623c442c3877d0eca3dbc08181a31c6e16bc088888b05ea2b1a3bec73f0822493c02d84970de206d408a809b147e19cc348877d020638dc8e581108efb19cc24085030e0a1cbc2e8c2530ba11c8619f82ad0e01189617e91b088231c3c0c8805b1a621cfc38a88db11c22dbc56486250c7604b455f81b51f6e1042312c71511c22b240c8805b1a6218947fc8721157e1042390c73f0e2a236c5b7831b0e8e14ec0da873b101918960c8871511c22b2446d879d00b634c4606862b0c4a18f453f89ab21c61a6c6b8872118d23f847ba87f3089e43b45c647218322189431e871511b62dbc516873f06361d1c29d877c8c4b08b40c8871511ca1e144708ac900b634c43159127157e18947f08d8100ba015418d819d24511896312822d0e4238dc38a88e11592016c6988191157e026c51f862b1b62134c7f08f6f0e830c6c2a285768e431c544708ac900b634c40c88abf224e23943c288db16de18ac18b8c4d19b23f843cd805d2389189639f82f70221134e02692b30902141446483fb069e035407c813c88b30eac94f438d8b2a42ba09ac597168d026e39f83c300b6026c9279169026a1c42155c741093d04d60c8873f0136493c1e1805b22d234c44708ac90ade449c46d8b6f026a12f43158fe100aa0c6c74187471dbe14ec2a281b51ede221c2c784e31a4238441558d80826b1cfc09a83c300b6026c9279169032234c4606862b1e221c441cc8fa511b6238446c8a9b1d0230545648bf922ba4c2c8748b351662362c55080af109a1db4205835b0f9904d602d8d3103221cfc04d924f078645a438888e11592236c5b7862b0ade04d43a3831b1fc104d639f809b249e0f0c02d9169071a1c842a286930d3e04d21c6c73f0136493c0c883c300b645a469884590e222384564856f071a06d43a08db1224e23943c284bd1ede41746c082ab19b2221a22cc3c300b61cfc04d924f22d206446988c0d1e221c441cc848f0922236c4708b6f182a2b248ae912717d61884871856f0d3e26e499d831b11de1d1a1c6c62b0a763f82155c73f0136493c3a083c300b645a438988e50f0a3364698819111c22b2489388e3172630342b7875d0d8a438c34f8135202e23ba132c2f31f5504d60c883c300b61cfc04d924f22d234c438d88e1159215bc89388db181a26cc99d8a7e81371cfc08881351e220f0c02d809b0c4a09947088f5d1531099604d81351e220f0c31284490322016c315873f1b02134c7b787650efe0e347af84590e5204242bc859505ca235439e8bd904ca057c7f0426580ea0acc13282aa8eff01c423f843b1f11116681f834f08b1134e04d84d31c6e1cfc22481b50a5e068c626877791ea223c839409b8e7e11240da81351e220f0c27384f509da3b7c6c08f6f18e2121c0d181031c6e0bd404d90728c4b04d4788921b09a638dc39f8449036a04d478883c300b636049718edf019214d43bf44d38e7e11240da81351e220f0c02d82f5174e2d7c3b2930f23723dbc64a857d0a5e134c6c044c789ce1cac5ea82fb25c5112639d80e6826b1cfc088819107320f0c02d8d310e7e112471b82f5098e3dbc09a81b5091a14342978cf510ce068c5638d811dbe0504962803c826b131c7b78581089238dc0c8839900b6303437881351b0235c44bb89b314fe1a7c31f876b17b23f3c4b3930f10862c040228776898f112471b84bd0786016c315873f0eca30040178ba71b024c3c8dc84f9008a3b7c37881cf036a1d7c26385851fc1131e29a805b1a6206447d28c0d196244846e08a7f1356219c105869b1b91112622484c70eae3dba263c191098e18fc6938a7e898f11240c88399097a0f0c39f86250d2624747b792d11f6a2fd426381b4923b11243abc765005d1896224891d005d11260c883c300b64c3c8dc84490072082c3128d810eae29fc4d58ab115df0e648ed4ab180b6438c3b5491d80b61d9487191be8eaf011418b81910732016c6988c0d0c561a44349869f03be26cc7b58ab10fd22104451823f07ba2fac156846d0d861c043b28e7f1edd18969878191089200e402d8317097a3034312869303be26cc3ab8dd90eca24747b78bd917e6203c5fe82c90e1631523abc05b078646e49878d310e7e3b7c37881cf1a7214d40da444980b60f0c8dc82c103220e64698862111462e5c3ab891d089236046ec86251dbe0d9c872444980b60f0c8dc930f03220e64698862111561fc479882c124ee22a442388a316de18ac0228fa11e5e112453f8fbf1b263a5248ec7651f6923463b289848eaf016c1e191b9261e06441cc8d310c4222ac3f88f31058249dc454880911462e845b78317181a18ac6e08f030e16124416482cb1d1605c4626472194fe1a6c4d5871111c22b2446d879d0322016c698856f21c625e459a8d710eaa0e4c8c3899882d715ec29788db11b2238c5b78bf9111e1d1c1448829091a13240b5918310da)) (q (ReplayFast.packedGroup 6 0xc4466c46bd817a024c04a871511c2238c60a8b93024a260c06f86bd0c1e182c1ab863b0cae3d5a6d9c71511ca1e147d38cd899d736cc3884b2186ae3d5a319c9a722be460c2c088ef133d080e67587311376080c4db863313561a9c76c8e3906ae074c40f864f132e3f7c686899f13362be429a87371345207e59087128c67025c10189b70126192c6758ebf1ed1081e4a089ba84071cc44dd89410406081c71e89aa840f262c39889bb19d63d8c1048207062e2dec40f8cd8840f077c04b8093046d080e675822d11ce39441018207039601cc14c86cf203a18ca218c6a708623b62728c22d11ce33ac76c8ceb0c0e10c636787370d1e10c47288d1696432c8472d4ebf91c22dec11e82091ec533ae675865b136d33ae31d8097012633ac4708b7b182a08f4104863b01260264367865d0c723afc4cb4f2992d2233c4b24f1f8b16162452c4f1194e2362c5324edfa22249c2753cf1704162ef422a83a29cff413c2d74b8b80ea3acc5c54cf59b7233d2723c8fd0d6e45b271bd107112d381e1ab84ba9beb13ec277914e9bdf041c05d4c6f89de31ba551c97b12762a8a6f6c381097137663b2920696472c8c4d74dcb91c230547ab4dc98c9e0f6a6e0c53b0aed36c668984a4987f1cdc61f4d9183f60c448b3407d86ae01f2605c7591816039435e4d818ef21e4c3e48771068a344a69dc10105de088c69d88d484e7409413982e89a7713bc09a44d18d32134267dc297030a01d267cccfb0eb9311e34e8c47069111ee23d837f07f522c64588a4899eb314c1ab85ad234e3baa5b0c66d16c1338667f92b499a70e3c1fb4ccb83be0c5c6268be5176623c434f82bd0576203c7238bd29843222c65d4c1d8cce23f491b4c0d857201cc80e4c0583e601d25fac0e310192e6605e8f6097231ce40734b63998200541824b4988fe2d225afc64717323aaa5a4c55f1f112d1e04680890b492c3e2818b06905b03c4551436d905a0db23dfc7bf1dd52c0627e90b695df0bec6874ae597f22212570c38f1b1528fe4468a3e95633d144424a3f8afa0abc419819f1c0d259e5cb8b3f258217f2492c2f523f9247632a860891df139c276844918e123261b085fc915b036405d4211811a084409948338f36402c7aa480d85be07f449282dc8efb2c441d983f905ca1ba4319474da01a33e437f472b9c06183430481cb0dbe346a2b5c5670652159c0fe82e10ace07f42b586bd095e183a394d2cb0e8d1c7e61084f307663b0c32b80ff09b211a484f46dd84e22aaa315c1c5064211aa237cc1b0889042e085838887a7214c23a421f8da60f4c0468089043e4924948834f1c050f4e6f786d284a714d482641c986ce1a4c2178b4512d5050657890668263286450e85d70232026c0a0813103920c144ee8253142e250450d846f141e13f41e9862a88df285c237862b91463a7c6938a1288df285c2eb8955131e2e5c5b7862b0bf220043a18a1319ae0d6c2a2849b09224202129c9dd009e22f450d85d71386094c3398a0f08de194631588a31d3d18ae5cb8b6f0bf21d0c1ab92e888df286c2d38955131e2bbc50943d3972e2dbc2fc90a90e85094e45e8a1b0eca175c4aa898f1c36284c362913b04a6228c5cb879d1e421a1c9168d7103ae4c4a129c6c5166a33541c78df5141d072609881410232270c4aa8913143a286404d822d0cea0bfc4fa81c925ba285a0e4c3170bae068c64c8aa911e223cc47b8899101e3e3c45a87850bf23db40ec87e30ff61fcc55983450e3d04c60a08a190232026c09886750392081450b872b09ce094c50942058eca13e439741c98136046450c8141026219d439f88bd1e3e024447c8c3f09ce01446dc81c9040904c64e189dd17ca04c404889f48263286c50e8c05141e0114489898f17ca27d41e98a1309ce1ca43b28a17034612fc3dc88411146048c092846f12f22cd4052813087a7286c5078a1d073212fc91142539436092e6938a1c828328640a0824b13ba19343208a0f11f2286a125c1410c76092c27e872a8497050431d8a1902321cfc50780510c7e2b8450d872b0eca0244273820519ae072610481c90eb9050650c81191386026c0a082ff13ea092c507863f143622f461f8a17142a068c2978d7b0e9a23c447a83d30f76223c09185af01de15e45728cd68497046450c814109fa092c69d8b63142634842bc858719ae3cb450a424b85fe27d41e18a1d0eca28341258d710e764baa125c22d12aa263c50e8a190e1e286c3289027115a2854805879b08062b5a0a0c30513ba19044a08a1a8233026c08a85010232286450e85d70282092c1298303060227744a383171552077c4788899101e186666985fe84a7186450d8a910c822772125cd73022a0c0c18089dd17ca251a0a0c1191432045404d8a0f02820c0c18089dd128e19345f241418232283c50c8a1d0136186450d863f04961d9450b86c50ed6284c90b81408497046450c8a0f0c32286c31f850101363f240a0c11313ba2f944fa41198a020bec6ec86190e5635cc3b28675007a050408c8d2514021dac90d89fc8233140417d872b0c76026c55488f1114a046453f8a7d21d22d2459a4119955223c4452850105f61cac31d8be513da486c7a8409b8e7e026c51f8411249e04646c085090ce62c3c08841198e7e104492782531dbe1b743b28f6f034604642be824a8233) (ReplayFast.packedGroup 6 0x18fc04b80990a563c2469e4203810226dc04b89872466263a0f1c4e51f6102962b584b90706003c1704081931e02044c5871511ca1e1411b84c31375020604b898705e2020410189a70e2a025404c88e3111e16cc7f88581133d020604b8987012602544c1884313060b04049809500aa02044cb881b0c9224c425e871711c62e4c09281230dde029473380f48103260c04b898705e2024c03b8059012a015402b83c30102207c4d887690c7a091c46d88e111c6267c5cb8ac91726049409180a503c5091e16080970126016404a80550ed218f42ea88db11c2238c5cb8ac91726049437780bd0f4e1eb416f87df1062074c2fe836b00160e7c1068bbc810302044d38983012e261c049807700b2025402a80570e2a236c47088e3172e2b245c9888f024a048c06080ef212226c431e81e3133e16046e641e380ae01dc02a8059012e261c077909113620b044a188ff097a03d45a687b10f6a08243ec8e7110762ef41d1800b0686078c2fe408180ee016402a8057102e266c4108081243e24c44cb84eb048e04243c185951b0d24c6049809906ce192492987168103208440b8983012e261c178809300ee016404a805500ae07ec021905501023ccc88d89b1017a085c498812509b62e4c27588e3173e265a410c983012e261c04980951042210e4d59055017a2ec2410c81b1306024c04a824701de0b8e5d78122848f260c04b898705e2024c03b8059012a015402b909113621da431e88db11c2238c5cb8ac91726049405e882105c6074c5a682090482091c2408d0690431da447287851ca1205e4c18097130e0bc4049807700b2025402a8057102e206c27b846f243e208484889b10ed218f42ea88db11c62e5c5c98125017a0b7c0e98ccf0bf9208602b805900ee015404b898708de487c049809501de207c09189b11726238c3b4446f85e211ba40fc097212a261a40dc983012e261c84a8997012e261c049807700b2025402a80571362190c4d78849182a1f0447081250ed202f482a89aa902f024c03b8059012a015404c805709c604d43c18595071a136426d8ce3132e0e3c07789b10c860f7471481228f07025c4c3908b11a91af61888b5a88df19c46e74203812e261c237811d0d7a080c4d58dcf012e261c31d865916461c4235ec097130e19dc04b84d3130d080e4cd89970c921c441b38dca823b038c4da81f720f5025e02b807700aa016410189b1023a26dc32280970126025438988e111c62dec5c9823d0412263c3c186bd13051e0e02b807700aa016410189b1012e024c08e89b70c8a130c4dd871311c22dec11e898f041223943c2823713160bcc17346bd824618ce07782ee89871cd44c9411d823a36ca11bc31719b1047611b898b040608b408e8cd90622264c4c781798f063d847bb8b7d0396089c976914b054a0c3c39d81790039047611b898b00ae01dc02a8059040626c440e8821111e047431d8647132e48bc3198bd5131d0f4617a8dd2823b210c3f587bb1316015c03b805500b2080c4d880970126025472d823d03a608244c782f515ee0b7c07780bd023a260c6b983d1234108de02b807700aa016410189b1045a0b0418b8cd9103a1fac11b921f0c8249da11bc4c313660c5c66c881b16de20743f5873f00ae01dc02a8059040626c46f481d31cb6191c4cb82371899130e18b8cd910362dbc40e88430fd61cfc02b807700aa016410189b119d61a447df8c4d046e265c3238e5b03a62c8469a42378a5248bc77086f12595081e1b984b0840708dc10189b7040e074c02b805900ee015475f921e8407080c02b805900ee015411b922100d626ec7df806b13762504675898a846f1af44db865500d600544dd898b046e441445e8b391306266c4cf83171be6207466c42378d7a26dc10381d3002a262c2618817002a262c03589bb0caa265c11680970126025411b82091a361b4c31a838f103e18cc27384f5111a266c4c187bb16ed207e00a898b00d626ec32a809301321c9436f8609062e0d5c66c881d10860f5a40bc9a700d626ec3f48b6f13261cec5ff89a28d7b130c4cb864f040e074c40f44c3898608b410386bd0cae18d46a286c321361b5c0e59015102e267c3ae858721ee268a40bc10921b62aec57e8c8301091af632b8fa31bca269c40b9123133d130e1d9899f075a195c103822d098626dc7d18015134e2c0440b86311c02072c30386e724f207fa261c4c307661af44cf4ba981de02ea35ed0b709ee269c2c08ba91b99130e4cd83b3133e12141c7820703a6025c049871511c223645bd8bf9046e132c10480ef05de263a103c05700ee016402a82032442081c4c586bd136e3cb44dd8bb7098626aa5dbc1df0c963c745db8e5a89871af44db820713163cb44dd84c31c713cb6103898b0d7a26dc02b807700b2015459b921f03be3afe3258e5b16f623847b446bd8d7a36ce03589ba8d7b080c103898b00ae01dc02c805524421af4675c31720ae336235ec07700b201543488fbf0caa182a103c6bd136e01ac10346bd80ae016403b80551e5a487c32582030d7a26ec6d992211ed233ac471831117260b6c05e8093012a049475f89829e5b36cc05e8093012a194c38a88e317261e2c09280df13051af66d980bd00ae01dc02c80550126025435e921f1ed2238c4728b930f0a04944c18e5105b63afe179898e9ca3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25cc02089710006121401a8037019204843db8bf91e4d0106002896512c212140008973006a00dc1b380a1019225440208dd7129901064b08367000a25940008973006a00ec32683db10822cfc0208c52800b00044b98035006e00ec002897100a639344ae819112920b7c4a6864d07b225841b383db10921f0463a8af512d90f66000897300a6387216fc00112e648cc4aa4191800225cc851895480a701ac3b2896d00a6139c27a894912fe25840008973128247044a84053800a25fc0008973128225440298969032230fc4a64191800a25c400089730322193498d895c832300144b8800112e625044a8805312d22f9439b819080a71d944b6800512e200044b98039006a14bc2be8c4d11e223d44aa87eb111e428c72e8949009e25344c08f2f08da193465f895c800b0b7c029800512aa0bd44a8800112e6428c4a48035006e31d43dc8b6f00d625fc181cc4d0a5e0c0c07342df800a255417a8951000225cc85189490caa00dc5868e1b09da25844b690430f722cfc77a82de800b00144b4824d8e762562002c00112e63304276896d0caa2f244a48b6912c200d401b800510c61f041018f4712a1080e000801512e5001600089731bd6000e00a89508003000c002800112ca080c12689710c7e19044ae92f1129909360008965000600141018b6112ba191c4a6920712a9080e00089650006001401c803b040617742ea897712e21a9c2e886230d86199c6f48b390dfa1c9c1268724840700e401a912711561fc42e889710e06080c89385d112e222a44238003000a00044b2803500760f645b3872d12c239e44ae47038006254489385d112e2228c5cb8005000225944aa82f5174e1c0c5b384f103a62584575895c8ba322ac3f8800112ca000c0028039006a17444a892db129a08ec0e989550e07332417a8b67022d17464548b930ba225844aa8003000a00044b28035006e398c7a389488ba3000c002800117062592171c035006e068c17145b18b2a42ca267c2f71835130e35a8d9888bb13946014005800a000e4bd80390076000c4bb8f0b17190f6617c8954800b1d944b683d90d8a00121ecc75d01ce15f4181c73b12d10b7e035897e80a71d944b6400592ee000e39c895880030b7c4b4848d006e00ec2c384cf1012238c752803b00720b7c4b4848d006e161c267886b15922e34433882916de01e40028003000223ec029896d00d625fc297851d0a3e0c0c6bd87470d3e1a740b28eae86070b7c4b4848d006e00ec2c384cf10d62b24029896d00d625fc01c8b8d10ce20a45b788fb0985014e16f84bd1e5200ec01c82df12d2123401b8587099e21ac5648b8d12ee0c0c02984bd0c261b0c3b2835112e218fc320895d129a140c24091d90e5e174438143518eca1a9c8f88de90e720d42181c2df12d212340298039006a00dc47d803b060625ec22e897f0b0e133c433886b16de20a460a8ac9177a188431189710bba1b0c4bb86a70c120d5c261896d0eca1bec236848107b22572261c0110a5e35ec3a3851d0a3e0a24210816512951176181806b12f50c0e16f8969091a026216fc2df12f60c0c1ebc96d007600dc2c08f4909990c0e16f897b006e00ec1eb895d060625842428ffc87af00e401b803b0c861c4447088d915922fe4310870716610c0e16f897b007200ec7918d4b12e10b7e029861305be4b7437842df807200ec16f886b15922e3439b897685bf25b4096c581006e00ec26640538c2600e401b803b0c7604b44bd82df12e217545de88a311522e5c404824712c20c0c4b480531e7625b42c084cc860700ec01c863b05be25c45de88a9101200dc2468587099d0b7e096866712f5091e25e905e84073cbc4a6412d8c261c3c0968969091a18ec04cc71711363c9a04bc65707662ed41f8845d24a902569798a4a812701ac5374081a156299203bc56d19f10166306834f15bd015e2a38dbc80ab004401280350ff1004604b8987010226dc101830313461bc426184f90022265c33c82de80230c0c4d18081136e080c37884c31e760d5c56d80bd048e00444cf805700ee015402c89b10126025404c839907ae21243e081248987080c008899f00ae01dc02a80591362269c2c08d7113661ce44c94303848e130c4dd8011133e015c03b805500b2080c4d88081136e025c4c380950132145418189a70b0214bc2d8898f111a222c582885d16de265c81a899b0e8e37ac8cc83111732262a181c247098626ec02b807700aa016410189b10022267c04089b7012e261c2c3830309f2140c4cd89970a6a0e646588bfb135603248f0898a86070b7c04089b7012e19d44c342df810226dc04b8987131e0be47ac4247810226dc04b89871306091c8ec89a6848f00444cf8081136e080c4c182470de2268c2c3899b098626ec29a805700ee015402c89b1012e261c04a8099195e2c14446899710ba2ff433c8509009a41945b98eea848f02044db8097130e08de1818b6c8023025c4c38081136e004417c898e802302044db8097130e004433a8b68802300444d38203010226dc04b898713361bc44d1852b23062234445806b10ba2dbc4dd903b2082313405e83111b46262a008c01101021d944db4011810226dc02b807700aa01641018097130e1cb46b48b67132e487c4cd86f1134608dc4d384ed002108de1b3805700ee015402c82031362) (q (ReplayFast.packedGroup 6 0x23ee00880012561230600080111d291f6e00887da9157004494748a98002371a443c0111c3d212600891f2908700448c8404b80020044025483b800200448a14831800242fa413c0110002221a410c0010022432a40fc011000244c240dc011000240a2207c0110002103a40bc0011f992026000801120151fe6000801118851fae00880011f191f7e00880011855059e000801102cd124e00084928f8300440008d6a8c6f0004008863689370044000849a8f4b00444cc479f802226f23cdc0111ee91e5e0008e688f2b00047124793802238b23c8c0110002376a3c1c0011ce11de600080111ca91dd60088ea88ee300040088e728edb00040088eac801b0004006472d80021db2393c0010ee11c0e0008ab28c4700040088aa08ba30004008879e899b0044000879a8883000400887a488670004008879480f70004008807a87b700443bc43d980221e5a031c01100c50f5e00887928607004455b42e3802231a216fc0111371093600880010f21091e1be8440847b00440008e810b0e14d44678d710f4a213c11e8bfb1dd631cc433423d802200042ea85870a6a18541cf8c4708123d0c28e869f104e23d4865420387322fea0c8d1730e85062e00087748293493470b89ea80b7016c677413b9e422a0c52b926f036217f2096c68f08664072093c65d26590286282926a81333acc8498eb4807700ec258407994e22a0c52b8487036234a2029ceb3190d00ee3bf8386807301ac51040379466289c5f88a24806b03548c9813a800b29946038a568007036c0a4818a80032554002800312f600d401b803b00a6253401c896500f225b42718099129200044ae864f172a1c6c05e88e1182a333c6e44001800a138c09a800112e60ecc682838d0af223541119132813300142718135000225cc5ed8101065d01e6001897b00f20b8c4a44079800625ec01c896500a625340008973006a00ec03c8abb12ba225c0c8812c8073000c4bd83d7000625ec029894d000a00d401b803b007225c403c8f690c96252447088e3013230545c9848d024225a405e85511e6e12e427b83571b92257201cc0050142252401c895d09ee049a01cc00112e6000c4bd8039006a00ec44b8afb032323840e98c151b920d5c80440a1800a00044b9800312f600d401d84fb0142257444b812d11c2074c60a8dc906ae194c4ab878a8143001427d80a0825b000c4bd8039006a193c5e88896824f0014050c001216e25ca03cc005000625ec01c803512e23da432588e116f63cc411d895103a6445a029c05300f212f4000897321721b0c1268f2880f300044b9804312c9014e0008973000a0284029896517b62524093909512a1014e001897b12e2014c4ae8649000225cc096894905ee01e460c412d807625c4029895d000625ec324871111b22fe46c58969000a04b44b68551006e00d44708c1507b60d5c4718b931dfa0482050c971000225cc050909112a2049c4a482f71831049e001897b12e2014c4ae86490e26238c5c988d917f2238460a88db16de00140008973006a00dc01d82e312da0f6c0908357017a049c4b28d8b12d23f8c4bf8aa9223e069a093c00509c6265425d907512fd0286001897b00a62574324800112e600d401b803b00f22524171871b12da238446c88e3182a2fe45c983db02420d5c05e80a1077604244ce88d48143001401d89651b16407c4b44079800a000c4bd8035006e00ec08089650e22238446c8c1517f20f6c1ee812d099a362c1ab846d12da15e44b484fb0aa2172c09384ba80a700044b9805300f20ec4050894905ee09ca050c965000625ec0028035006e00ec171896d0e2a13dc46c88e317f22e4c6c5812112d202f479b4079800225cc3328a9480a700048538972800b000c4bd800112e600d401b896100a6253405089490e2a238446c88e3182a2fe45c9905f024201e405e895112aa086c82a909112e20424002895d2136420a050c0a100a625344b0800112e623645fc905f20662552002c00312f600d401d80048143000c7524053800625ec58e80a1000625ec029864b12e2193c4ae8961000225cc5fc871f20bd0286001897b00a618ec327895d045a258400089731292013c171871512da23642408bf920be0ecc27583f880a72584001897b1ff6000c4bd871712c200044b98039006a236c47088e316de2dec5c9823b03a6255402989511e6201e44a48b3712fe40dc238896d20ba25a203cc035006e3d1a029c955006a00e44708b7b047a238c5c980371fe2252419d8122808319941d984f3219900163248e78800701044b6800317f20014096896480072554001895d245e014c000897312da01e462c895080f3014c4b087b7000625740008973006e410c0aa894880a71edc0008973000625743308035006e2bbc4a4804118ea25b2020c003245e2572001c011000a2594001800112e622f44b6806b12fe01e401b88fb00761604266886717fa2dbc4468e050ed601044b889410f8a25447be8ab7062e23043d786cc80832dbc035897f000225cc00a830312a1000e0028965006a00ec4b08003129201044b8836700a625b4123886b182a0f6c32691d91299014e4b0804112e20d9c0028965006e01ac4bf906510b22fe4737404184062544001894912c200144b2800112e601e45fb806b0eca25fc8fa896c800700144b289610002) (ReplayFast.packedGroup 6 0xb9c31f839917b208244b688a517792a762738bcd1429081698a8a668247048c0178a14824708144ff8123149601ac33a876514e2299c62688f5111e2a744e681a3142a0be45b48db90b5d2b763878a3b1a5a35b2337c4e71a7e255c2b942058246292c8cd8123149633b451d82ff00d229a452c8675040a375c6878a671b7229ac4e681a30c7e0e642d78a15111a22948d68bbc8a130c6c1814123985629c43378a670246273433a8add14d6375c4ff8c4d11e223d442e8bfd111e2dac51d850900822d9a5b5cc2b14e22b745358dd713fe3134478885d024627340348a6906ce10bc8518a1495bb19d46158a710cde048c4e6806914d2249c2ea8b6b14762b7431f869f0d3a2db44ff920914b236e46584b6d86ce3134478889910ba2bac0ec840e96d7048c54889cc96cf33d452c466f824647644e64123824630ac5384123824627fc3378dd714d519be09189ff0cde28ec5b584f10a0636e424b81cf14ce0bfc0348a690baa2b1c610466f824627fc0348a69124e351c6eb876514d6299c2ea8add0c7e44f434f866f111a222c4528b6f0f6f2afc410466f95ba1a7c31f85d5227a068c1b38cbb1d3219bc25380c7130d19be42e88f1103d048e3878c1b00ff03247ea84a10e160c5c7794069988630ac53880690cce1d945338a1505f62bbc5e48a4b05d229640778e6f23d2219a034cc430eca19bc4f389cd185629c46218a670346199c03f8069002a2c044ff872b147628541bd8045026e1a4435388fd0dbe2aa439e863111e208843dd80db029e2ea409141378cce2c0400a8e3911ce2ffc39e81370c1608848308ab8826f005471c88e703fe0a5c14890c90cce04dc55c8d5680d301fc4e68c2b0cde1edc53580e714e2279c4ff873914da199c53380690d222aa447888a51a4e296474f932f0c8e28ea034ca6b14ce30ac53887b713fe19bc4f380e7142a1ce453686c50cce249c686860914760e0c1bd80450ed629647ed8b6d1ebe496c5b380ef00ea110c63a815f099a1ee44d580688f6f199c53381a30cde285453589e70e1e249c17a8bd516d20ba46968a591b7203bc02286470732048c3e087b680ff30ac33389cd14ce29c452591c113fe039c62c8a6b00fe285417a8cbd1b721ce46b88a6c80ff19bc4f389cd14ce30ac0d18a4b14e247044ff8c5914d632fc0e980e7124e28ec0228647142a0bd4174807f01de23c409187391d0632843de8a6d19832b242684cbf8cce0f4450a466f997e3304525866f185629c46649227238e141c52c81cf14ce4b2c62688eb162a47d2664ccc1149630ac5388c43139a47043b28a66998319bc50a82f90f422da427c8db914521ce45368d611ae229aa65fd1e113fd32be0d18cde98871c3c60d8c43142931ce0ed82e29887481c4f389270cce37148e589cd13fe0c5c6218a67245e322459c8a3b1496073c52c804501ce31cc478885d0f76203c30f874f1cf63db4642835912b131ce52589ff124e2aa47418c691356315478f84cc98d31ce45364c55935620243ae4c438cce1c944f3870f124e169c8e08a4b1a5a386c52c8db90afe4064554457f862e068c66f85450a8623c447a880f17fa223c7b68f030afe30fe3f5862298571c3c0494c1b812629c2603c5d116360832601c1ab01ee04e2305d2d70c152ffe329843097ef39dc6828b110cba1b546b34bf39aee328a0acc39902b12f4635c8758976f068c63a908f02492ed627e866d1cbd2ec66ee8294975f15e42938db897333ba47af462b90721742197c4651e4909a646a8ec7065e036c0c28269061d0cbe3158f4d065e0e225c1c4f916c92dde08382e896e7020c9768e1896db4b9c7af4b318376079a204cb3108112d9e2d092e496b713347194aa580e62a925abc08309692d36046808924910eee1828b6884f70eec13d42d785ae12e2598c84d0c452c8e1dc8de089ab038c8e94483a42a1bd426a848295430e0c5504b21947a191c53a4b1d9386283c70a89dc8ea708543a942e585ca02ea586c06f253a0a443c5480d81c60bcc274880c95f70e3c6ef4af785e2373a57ac2f121852b6e07291ab00e92ae6609909b19ca235255bc6691d210a6614c801f04012ace27f84ba954729942718a7a898707ec17884c31c412a8635a8610926f24cc3628936952b10a44de4a3f850a26f60b98774937714a44dccc4f136526de7fc8a9e9367026c3a149b1951e1ebc54049afa65624824d5c69b0d320b8a4d3d19309b5268e1df8e8305c5267e8f88a8c8bc7178c433499b8e4e17424ccca6b18aa28ea4cbc9fd091a27fa4c9cd8314a1263e38182e29317228c5b78820930f133417149839f8a2212102c67505fe0812008c0111545252e008894a800300040088d809173000400888b8884b0044212480780020044403482d8002004441644d1802213424bfc00100222ae2419c001002220ca4bdc0110002332a115c011000208aa4bbc011000228fa4b9c01100022d5a4b8c01100024cca4b6c01100022fca4b4c01100024cea2f1c0010022178a4b2c00100224cf24b0c00100224c4a1afc01100020d7a4aec01100024b1a4acc01100023a2a4aac00100224b3a4a8c01100024bf2129c0010022094a2f2c001002217924a6c001002231ca4a4c011000239d24a1c011000238ba498c0010022340247fc00100223eca43bc011000221da43cc01110f1))) (q (ReplayFast.packedGroup 6 0x4ac27e8497001a0f0c51a875d108e018402f87911b49211e3ae87d30b6622344078dfb05920c541eb8791105e221c6b147d397462d6a195c8170bf900361e187090e161f4c2fe85fb06ae10ac7cf800d08da2c2419547d3912a227458a888f0b663b345ad412b8cda276445e8a6521ba28845788a0b146a492c49f8a47025603c444887d30e160aec423889517f22c54781882c908f19b44ec804514422bc45058097150622f451a822d21c2492c49f835d0bfa1c9c1b28739151a15c41eb80c5175625723e9ca2115e2282c33689d9117a29ec532924b21ba291c49f88470fa5224604b873924dd211e022889d113e2e4c423888f102a30a475c8ecd1e0237ec4c347d38cda276445e8a212496025c578822d150643845058a3521ba291c49f8739151a15c43e98c29018a1e443ae47d38f721ef45d08b7b05920cdc6d7412b808a2ac409547a188661f4a336ca350e7619b451082fb15de37f40348a890c76025c5418a6501021234339895f148d19b65ce8a20822719cc08944c78e7228d204bc66d1912025c2638a650f4219543368019146a2884919873b0da601a41108e0111d2491a3d0ca35098e1cec0408a891ae22a3433687a10de21d74361866706a11e86644866c8e571ce46b88a8c8cdb1124395924b098e299404b8a4714f6437403487a1160a16bc3368a888f4301a4395924b098e28844ec8a65012e291c33385290f422bdc17a89f305d201140778ab08f4301a4448872b2496131c51089d914ca025c5238667146a1e844cf92330da627cc1108e01008a12b41bd8ab1026e03bc47e89af829e02ea4cfc4c714ca29ec51a8a891a4e36923d0c069098e299451a848d1122288404b8a470cce1e844f9899f15121ce432381591519267e74487a10da604dc25a822101b623f2448c4c70e5628844ec866721ba29ec532809714ae142c5ea899e8e57131c53280970cce28846e28aef11223164919872b0da628d4110873b248e01a4474c34f06623792448c4c7226a295c5328097148e29ec86e8a890de2465c74080692596219c5fe820310522234311851f162e3c047ff466d911a2ff46c58513a60e233a263c4490cce2ce433689d9098e00545058a7b0126258c2898a5725964bd2289c4c70cce304c28984e71442495455c83b9021204dc6af82ef11fa036c4d7466d898e428c51044c78cce131c5e482fb1441131e4ec86671672492c5108da90cce2ce453d8097148e144c4f98a890c8e19b42638f5f01de385451a87bd0e722b2474f8a8c8cdb199c59c8a7b12c6024c28989f3012e291c0228a572596121c65d8c49111a282c1e882f52601144e3338b3914f6485c4ec866d14420be45b48a570de201fc9658963090e32ec624888d14162174289466d8086288204bc8910cda32f459c8a7b1442027c17a89d914162ed452b809706ae23a496589631f7523a633691230de1025e5da889109e219b459c8a7b012e47c4378911112c61d72448ca2111222c0447482f51416027c4ec8a6514ae48bc53d90dd1f7a36a496548e99122027c4ec8a6511f223a452b8a7b21ba00544cfca0b1f7a112496548918cda2244510809f1512299453d924b188613f43788a57181e3084446885d18a6349c1ab899e9887437453d8a21013e2764532866d17aa282c72f86f114ae30847de4c2b91fa3432610c5291dc24b2a60dc2a52531089e0e58226975327cc870823a97331ad48f14b6d8fea188a5b5c4491b712d9e06180cb131d04a651e812914e92d3e07088d295bb14a405e8e06801b1c2415d82bd0bfa00347f6497383be2d3c7b449258cee11f41fd4177827205dc05d4625809a0bf4758862491df1ecc2e843b1876245da259c317059e3e2c05e85fd06ae12ca3bdc57d0af236dc52589cd1c26285230cc06914de1c5446d8b6f14521864331cef718d118660348a6f0e2a236c5b7892710420c646d0869b18d1134e18c8e231b41081638a88d911b62dbc7418485162a31944b98aa882473bbc41040958cee134a034c06901cd024617a87651706300408b40698e7201a44ff8a6d185629c40498a67012200645354069985601a40da8a6d14e2024c533812313ce29a404a91450ef5025609189e700d229a4326864114763e8c535409381ce1c3c0498a7100d229a403f8a4b0246279c04a89ff03be0c5c39c8a6d036a175c3d78be511e2193444c880f1a5a186204ac70f012629c44a08a6b18d2024609189e700d229a44928a1480ff28542d38497012a30ac5388205139a4b2c03f89ff01ce0bd404882f50246279c0348a6914d619048da8c68840b048c17d8bc90ce603aa04ac5a70e1e29646dc80951476024c0348a6906ce125c2d38a71259632c48098a6b18b227fa04aca59012a29ac693815594da050639c8a28812b05542d384970e1e024c6dc81cf2596316404a41238e1e024c56e8a6b0cc6081409192cb14e201a48ec8b6711de140c028814114292d9e56e8a6b1cba285256ec20502464b2c53886750eca2b7452c88ef16cd2b76102812325961d9433a8add1476140c5b3c72f05f2285256ec2051496121409192cb14e201a453491d9139a1d9433a8c9313fe03242ea8547124e0d9c31f89350c3e3a0434f8a9d90ba20ea4b6cd3f173234ca102c20514d648cc50a4205953a29640348a69040a169c493806b14e236e450a82f915ba) (q (ReplayFast.packedGroup 6 0x201a04bc001012e125c37880690afa0f4e50683d18e723482199c739013508a65b7813b8e7226ca095c3912645025e3308097000204ac09d8b6b142628348f4873b10ce01a43ae8d7d045104ee3308b6107663b0c62086350dbe18a2095d31b0cc20f0c0008b6b0c26125c29f870f18b2284c50c8a0d090a1cec0348079045241c41c78b871a2e026c4d990b513ea4bbc47880c31f0a113204bc12b1522025a095c49702561bc462c89f4825727d4034812b0cf2125c62c8b3d09e2286c2438913143208f4509412b8002125c29f91cd012e04ac034857d138627d40d182ff0d7a337a095c6f1002a27d204bc2c1241e00060008497012e04ac98d86f08257000404b84f10ce6285c5e689e9197a0bd450082fb1596273c8228725092e01a4638848708e223c442e880f094a32141ab81d303be3e7c53986f30c21025e04b8a7502062e44736410396d61d7204bc44900d2125c1998b6b14b631645008103012d045e4338eea8003000450081171596112424b8d1500d1045e08a8497022e13d48f68a16822f0004500849714b62dac1998449012f24ac24b80691a2a201c3ae80c310ce115c45588848003045c00a8117092e1bc40348667090e31c453a8a3d1256025c4e78a1705ea04ac59f8b6f10522b1c3a7903b093e1d0c74187470bc20304144800082570bd424b86f100d204ac4e78a7523a228f43dc87e91eca47844f482e901de246402280c105ea29d44958b2107a22ddc0e9834105be08ea095c50b24cd025e24b86f118e201a449581152412178c04b4117892e045c3788a7500d231c45398a3d0c7e17546238487092e24ac61c885d11e23d9426689a2822f125c62c409796d64a02040c06b0019018663e89e0801b01840408fa3001a025c04080610af23b9486e400d81020184006931b2269025e0308097001a02043098a570256299451a873b00d24b2c08b412b812e0f4c4ec4117878601e446784571261025e53d800d010231645058a57089201a4965896325e90206030922f001a1bc453d8963025501e64338b3f129a1282030ca2100f201842248a47001a295c04b8a8318b22a2475e876514f64b2c64a89631962299203cca2100c20bec04b8a8300f200f48708dfd0276112404b800d14ae06c45238a8314ca020408b92cb19621efc544838f1bed045e523800d14ae288403082fb089201a404b81b10a0e1d9408b872f0cb6483208bc487112a1e4444e4079944248cc54480610892291c0068a57012e2a0c8ec8a7b2596258c658921714c901860068a57089201a42438a21012e06c45238a83127e2764028807914161aa406484a310b2217c5768ac524662a24030920d0c7e0aec15e81d3022e08244aa8bbc822f0be4834407994422bc42248069148e003452b8a891442025c541863f05ea06c424385d512ce219c1f98a65022e074c03c866d259504ee0068a57089201a42438a21012e291c5418a350efe04ec54487a10d520bd49008117064635d23d0c00d14ae025c937844900d22a0c523877f13e6193409d8a8922223f4453283d3a436288209dc77f001a295c2248069090e288404b83d30d5204ec8518a648277291c0068a5714420bec04b8a830efe27cc326803d24de2a342248069090e06c450590e11a7204ec9658895113a141c3c8cbf91696221497c84a28eff28849198a2105f2025c937844900d2291c0068a5715062a24888863f1fa229946fe8a47012e2a0c544863f22221dfc5058a2105f2003452b844900d2121c0d889d900a20324251885910be19d45768ac51f8641bc906477f94420be404b926f001a295c2248069090e06c45238a8307a62a24888863f12ce228c7bf8fc28e57295c9658d3c8cdb13b45b243d395e228821b2c7a1034901860068a57012e2a0c54486f10baa2114034400d9442025c541800d1512175433689d9127e1cac53d876517063f040178a0b21c2291c61389f3008a01845328d9b16be0d5c1ad83651e7601a4040848d0f8232cc68f883f05760af436583dd0e5a0f4a030c72b14f61d9404b800d1f822e0c27c866d0e4a2a24971877f1e7213642bc80608e5700345448a350e5628d439d896282572a24030cd71098e2a32006c66d13b2025c541865b117a29ec09589f3009e00343268a4709fa23e46e88a2124960bd43be8a0b21c2437403080bd096a1e442948ea311391e46336812b009e025c54189f3001a1934523865b09fa28846e889d9117a29ec92588f90efa0bd450590e121ba28d403080bd096e0d5c062893f112212d429485ff0b5e224c39c8785151a1d7471186950737202417140618c9a299452380611d9a22344078bfd059a1d7438586c3098a0c861c78d4480c32994030811f01e2049451a8a65127e1f4c2d9888d101e2ff439d82cf12fa2574788831507360152030c7bb111a0182095d2331441003645e865b0cda276404b8a83127e08b40278a2115e2492c50590e1146a00342738e1b16d222443be8a4702560d742fe835706ca12dc4ab80bd038a0c8461480a30f722e844ae412b8cda276445e8a7b14420034273865b16d208b40278e1b0efa291c0228af1012e2a0c44e889f17261fc470a8ba901de2c62006c66d117a29ec92590dd02560f0c006889d111e01862d98ecd0fa5003649f8097150619b445e8a7b045a013c510924b15e2282c87090dd14ca) (ReplayFast.packedGroup 6 0x32bc4e942cb8eba4c5c18b91a919bd08f688e89ec843f004c3ae80e700d21ce498b81798eba0c5c000893702f20724101c1a119bd072631187a9189a23d444788f1101e0c5c0b2800705760b2c65d80ce82f32af43648a8482cb31344758825062e188c2e88b170926147c2f18ef3057a051a09fc013179a04fc2b692ea827f0f44073410b83f23a42017c5431d9d004e5c8801309f24c0c017810b01362aa447888a51132004c91791b9027e33344f78e9f1ea104fe53f8e9f21d100be085809b155223c453e802f13da3e4491791b8805f004c27c82c10eca47640178202821732240094061862e23c4626874500ee14ec4d5401380021bc4528801314220184333800113c6292c2d391dd13922ce49178a49146e3a041f983990c8e011404fc86b182a206a030c765160e47640178ac08027000452886f1149e0184508822d0eca1754009850309da28dc52481cf116218fc7408399255232cc0e18c0680c3000452786f11496018429c853b14a2247c4f1913b01230b8c03bcf65099901860008a510de2292c18b891f05823134478889917fa3d9403b8765245e28dc31f80610122004c8958bb306ba2522048c001142101de0008a4f00ee2c3c51b40778002293c62688f117fa29443788a4b160e018627683f31491015650380c913a90006030849700021d9400c86f100d20154583866709da472c03b86c306a234842c391b30b9d015602a800100c21d946a380190216027c04882271eed027e0008061003213b424b86f100d214d424387651a8e027c09f410b813e018400087651a8e00648dc8ba7021622640b280e70e7234c450c8c5b141d0596082809a821701840008019092e1bc4034853511e22e444d940b591aa16540c1405581120234030800100321d94600809f00aa13b45d383d30af2339c08584da80ab022400080610eca30046a3849702f2015417a8b7d021a02d202ac09f000201843b28c01092e00643788b47011201a46a3816500aa08f4236818280ab00040308019013e1d946a391b9092e1bc40348535039223c482080770512286434e821f06ce10bc42f8c1507aa0f7c741845500a908f600080610032027c3b28d472372125c37880690e460724478904106222864243821f0e3a175450d421f890e246c520823d147107260348535090e027c42e849f14320d9c5074179892e018400080190de201a429a84870eca351c04f91cb027f2e4409f41658a6a121c24b8e6b25de23c444c885d093e28647cd836106d20d9c06080c713c2126c520413fa372026c5078a19188a072454240fd835603f409f4061813e1cfc0b2821f089201a4243853509e201844e880c91faa06ca030c4f1089201a429a848702f200043b2802f043e027c28388f111322174407806103be142464289c68a13077c72c450788e201a2278c44900d214d4243817900021d94017821f02ca027c2d3890f140627e44e089db06ce1934022849f10be217460a88f11c7639ac82084270d3e4144284885284530d9c326896a843f05e4468800082f3000410f876502f200043b289f502ca027c24b8507220a3f2437891b91436286403485d5090e14d418b8747141e23c41b392f682f3406c27681790e6e01a210fc9f50002087c28381650136027c3b291051f9246e450c8be513b9087e24b8001043e05e403486f1200e0c1432d8f86843f000427682038eca406a0b2c0011f32080c22480690a6a121c04f84970452087c278858722c6219c5b78829208205943a144f18406284a114c001247a05e2101c66700022ce400091dd1bb211240348535090e027c11489f913b627f44e080450ebe080c060833910b223ac6088c528673161c4128b150c461dbc28f42038b0e080c5fd8513140908a6034809f0a6a121c23888f110ba2ff462f8535090e272c4e3902f110a3a14455421f8caa087a0bcc9f5138614d423888f123fe284a04fd22f0001025e0158027094901fe31b85fa800301fc000844900d2039c04b8179058215f429f8229111616bc72983390ba241043d5809e845314fc114417995e20b0429f857d01ce05e4188904111ea027c44787a71ca613320bcd0df02f1027e24388f111d623d442e8825111e128428f8cbb1c1a029c0664097800214fc22480690afa121c24b809f012e15f407383918eba04ae39c8d24813f000422480690722027c309807f000214fc22480690afa121c501812b1976222c4448b6f1a461fe2095c57d090e27044a38dfd05d227f407780791cdd027e03f8001089201a42be923318f6196c03f8001092e377c3f7838f044238041a786e7248e2c3473b809f03fe38e4348812a872315f4243853f092e025e62688eb0eba209428e851f08a2188c58b85e31a2901fe000807f000215f424384f10a7e142c04b849f06ae47c469040978002025c278850b0afa121c24b853f0caa1d743618de50c620e3c02c81cb07221a44653891c872315f43ae84870a7e35ec85a839111e223ac22885e10c45178e0538d028bc31b0c309857d090e125c4898a0f1426382c24f87f901460d6462c86850e5a3e0c4fa450b8afa121c29f885910ba209447887430e8e0596144851f02ca1474210875d0d0211440738739244113c604b800109e201fe224807e89eb2c5c31144f18a7e15f450c8a0f1a7a2cfc42e888b11e225bc2d7444d8192)))) (q (q (ReplayFast.packedGroup 6 0x1a453789cd0e2a236c5b78b3f092e074c0df81bb062e2aa451d8bdf0d2219a404e41bf8bce0c1425e806914de273438a88db16de3a0c4708ac9182a1e7449381e9050a0b8c1ec8a290fba079c59881bf0e72186453688090eba113c34641e98bce2dbc2d381d300d229bc49387471b421a441438e3905c60c0c1ec894b14d620d442987dd0bba07a40f38645001606f40dc8f170c4221b4363849900da0e8a155c927050e0f6c3d6830310a60b8c425806914de17dc2f985e70e7e06d42f686930e2a238460a88db167e1f6c3ca849f0556128c436853f01520bec17f870314b201b451d8fdf14d60f441ce861887a3238456488d90f9a2efc228840a85f701a45378da1050e249c17d82e2877701a46f1430580d229bc62786631451019e2a38af90e2a10ac03342ab8bee0aaa17fc4a322b2033216ac71511b22c547778986848b295c6328a5480cb195c5e386a700c9043e807830e80cb195c5e3810f11fa01941c086b3135a37fc8eb900f05aa09141d680db1bda157439e4245821e195c1c0860d178e377c72286e104890b5639d82c324da053c18742c388be105a032c18500ca37b2087c6571cbe13fc27e90c1265e0e0430681d3178e1a4435988fd0d4e0b0c17f81f5039a072c0878d5d05aa1cec00b859d02960c3c0c0819885ab45ac16a42ff8586195c5e388fd1cbe13fc27e83811c06039425c806522a90b0e32b8bc70d4e23f4359838123ae0b0c17f8e0301ca347425c873d02fa403c7c942ff8cae397c27f84fd070218340fa830c85ab28cc4fb8a351462289c515891707a10b0e173838123ae195c3068bc7043608843b08e5f09fe013c37280e501060dc403a424b83de196467442378d9e1bfa0b5c197248504fe3218cd48263236c4148b6f0a5e35ec7e9816a8227301c5de41118a720b0a01cc3030f622eda00ac039002a14045c88130802b140400a8a1b0226277408889c312262ed45078647027e284c1cc8237142e335c3e0883f1da20d5c8f8824a846f3224280413f8cce1404088811316d20c14280801502222ed409f8f5f01de25b446582371f2e4a9a11bc5290222044c2808bb513863acc7dc8a1725d6068c58e8ebb0b5d04fe5b484e725c612dc16a860c802b0054089811100d6196c510800112820eec5084015827e285c66b80e70e762854254823718f6005211bc06b144214bc4a080011422184c098867d0ff223ac905401580d628840008a11117a196c0898015160226b46f287ef1bba2c343b08e390d2201ac51080011422044c0888b6309ce284c45e8cd71602283c00a806b0226277408889f51442000450888bd142e270c489857f1551044e11b8a17022604444e1806b1bae28844fa83170346283439d8a1525d6423211bc113027f020400088bd1421044e2808113262a285a089c06b02262884297856d00d1044e280806b1442044c27385030226466c28041138222270c0d1811300d628842d3850119ae284c2d7888d11162ff45b7916319da482a089c06b1442169c280811316d6139c09f8bcb05fe27d2089c113046e284a281c13f13e908de28081111386068c0358a2119be0c5c8cd89f4822712f42b684a88223044c08889f4822708dc28081130cea08da088c2370cea08dc33389dd046e18ec50c806b14422f945c881108a0328440008038846f15b411b4301989a2f14281423780d628840008a11046e27742808a151226343c39283010eca27d450b92eb0a5e482c47888eb101e2094281850703be2862283c1d503a601ac51089131bd228743c5815f02cb1d7436481648a070c5c5d982cf0e160aec28f851d0eba058c2288164883f2c5c2f143638d662cdc32981fd219d0b0e43a88f11c7d06ee52580c900d229bc59f81bb0942128c1ac82c30e124082161ca4b0a922cfc83c8ba116de249c43681bd05860af438188790e8906ee3ce8ba1124e292c0348a6f0192140c53487070e1612242458bad1b1a0b3418e841f06c606ec4ac866b13cd107e59f85068377074c493835706c618441eb80630d221a9c393884f14da06ec344868b08a2107a283c06914de292c06484a30e164082281c64906ce1c5c46d8b3f0946392c2a486490e2e236c4708b97182a22e2217c4eb085d10c621886cf0e9913c618d9178893727ec7f88a48804b0094014823e885f0ecc32e8be324fe041c26e43d387a610bc54343d3845a3fe42788a7d145e0f4c39a8a8887a710b47b488d917f2236c5d08b9703be14a449983170d3e0b247c582cf0e160aec15e85fd017a05c447f835706be0f5c52884bb0e4e0d6c1a18a4107a6139453a8a5f0eda1312217c06b1512126c53a852f085e01a2278ca7d03be13c47c788f10a0e2e8446d87450e36140a283c1df1f163f5c5f28503950e01ac54444f1862e12ce8878a888937004c04043d389ee0f4c53e81df0e26236c5cb8b6f174212ca1e9c3d31a19124e334838109ee12041ef83fb03f2013a1e9c6910d6e4b541ef83d3089329ac217c73b145d0f7e27b8eb31d190f4e5448a75189e35ea1e8c71511b6238c6d0876b16de3654447831d0d9200bc418435181be1e2a17dc71511b2337426642cb87fe14cc28e417986ce2b3a049c75d2232004c98b81790a5e1cec04941798eba004c98b82cb02f201a2165c0131a420b2c37881190a020bec68542cb8eba4c5c18b82cb0d8a) (q (ReplayFast.packedGroup 6 0x38c88642d7857a1c9a102c2050b06188a102c8db16de09343ae41bb8a861a6454f41a783ea40220a0c9550c3502760348a150b4e29bc0a08a6d05ae12f4102871311c22b2404e8a3b085e29ac2ee8d7102c32afc413409d813a279c50a806914de1424102871311c22b2460a82d7028229b40b0861908862e8c364875d08a62cd41ee8a6b008a34ec4e6409d942a01a45378509040a1c4c46d816117420b5c0dd8a69034e19ac85989cd013a321457b89fe840b0b5c0dd8a69142a01a4537820514d610bc51d864f0086279a16bc14114da14240b0892714b20eec46d88d916de337468c8964840b18ec0dd8a690a1201a450a81610b4e29bc49386430c8a28ec4f382d714b2081451484c313fd0b5e0dd8a690a1201a450a8161034e29bc85989cd0e2a236c514809d1742130c64289fe854b13f4478426f8d4e1b3c3f78bff054a1ce41378e38837714240348a6f02c2249c38a88db11b22cfc5b781bb090a015c1df827399ba20820ddc06914de285428481610e2a238460a85a7124e29641828273139a0b5c535842f14760d9c32481bb0e0e175c87a8a6d0182447c3c183c913cd06ee0348a6f142a296416b8a6b085e28ec324850902c20c1438a88db16de3a0c5cb81bb0bce169c64d8c5d05fe0aac88f81d713cd0b5e2ea806914de18f42848161060a1c5446d8b6f11c22b2449383bf0f6d09ce50a81a7216506ee28483170bce01a450a8a6f02c2249c38a8c651b42236c2a485470d3e10445cb8ba105c606ec49c898d0f2a2a6c15e88ff21ea0b1c2fe41e5890213ac0c141b59baa0e0c16b860e82c3292c0348a6f142a05844f381b51476069c2d381e5139a384c17b8a590776238460a8d6114d6190c7408399099a404440d41e584e629a450a816113ce2bd44ff806914de28a439a8a71062e06d451d85a7124e1c546328da111b62384472842d16de2e8460a878503ca21e43ba854b099a336c711828710fa2e8c53682cf105e447c08d8a6b045f190c1b741e5862e01740ce8ab51b1a1f8c15d87fd0fb207920b0c27314d228540348a6f036a28ec525864f02c227fc21289cd0e36236c4718b6f17261404538822f0636405c3a3442589f60bcc5fa422f80d229bc0da8a3b0c9e1c4c4708c1511b62dbc50a816113fe09cc52585a7124e08bc3a3874306220c6413289cd008a10941eb8063105e215c747836e884b193c213842b1c6d08be0348a6f036a28ec327871311b62dbc50a8a4b0b4e249c117874506220c644de8265084a10a471b89cc845f193c38988e50f0a23845bd842d0eea152c71182af050e08ba0b0c06914de06d451d864f04e629a42d389270e2628a446d88e111ca1cd45b78b7b0f0a29c46268aa90d2210b40b087750a96076c71182af045f22044d487d50349058618b806914de193c38988e50f0a238456488db1742249c2788171159a0b3c0b08709057a074c1178e3914d625543104273945206d451d806914de192428485e704e5119617082dd03f64592139c73904e5042e338810a836b06d45358a4b09ee12042328a690cd20e041fd84a9073a279c746804d1d66124c35b8e90895319a41c08ed914da120427b83f1071e01a4537871311c22b2459a44658b4e01a40d38a4b01ba29c453781b514d618f42ea814100d229bc38988db16de2e5c2f3892714da26cc79087af225e28fa0daca4b034e01a45378065142a03745388465223e06d46278aa9212a27fa139c06914de29a42d3871311b62e5c5b783bf04e511960d38a4b01ba29c4034806514d2169c53789e7073a3da446d8b9716de0efc0a0827380d229bc534892714da10444d987af152a25aa0d3c06914de1c542bc84a90a0614240d3827314d6144c534865d090201a45a388db16de0efc50a856d149613dc9618d4508ca49a446a8d5f05de0ba4635819505ca15fe06b8083061915b60348a6f14b2249c95b82d59d060b52289c06914de29640328a4b15f62fc2139c5791ae20552103c20716ad069e284806914de140c52c8579124e28ec38a88db11c223645d08ac917f23c0c13989ff062e069c53589990c860e645ec87070922188416f850ba0a6301a0d3c50900d229bc51d871511b62dbc13989ff1552285425485130a16279c88f90b9034d144e2bc806914de14242818a590e2a236413989ff11b62dbc5548a290eba2fe425485130d9231a2289c6130ba211043d988c71d421b341c7867d1bbe1042139c57900d229bc284850314b228ec38a88d9142a1d745fc88e11592236c5b78b9709520bb4309909513ce193c28589cd05e609cc22184650882377c4638a691f5e1b32285c06914de193c2bc85090e2a184c3ae88e1182a2dec46d8b6f0952169c0228eb710361744220838f1636231c6ef820f0d9a29a419b87ae85db28ec0348a6f1e06249c53589991ab6190c1cc8bd90e0e1244077862104120b7c17682f113cd14262808a708a0f1bf42dd86fe8a07305c2bc875d142a28a439c8a6d0d8a29ac111933905dd140639a8a2889fb2e241dd44a98d86320a205c49110d90f4624086690df50bfe0348a6f0e26236c5cb8a6910022dbc4938a6d013626cc3d782ff1e410e760348a6f0c9e19143258a3b14d6019453442ff98ba28fa17dcb7916ad07a62ea8abf12d1079e27f8625231506fe8fc9214837701a4537864b0c7a279c88f8a6a813b) (ReplayFast.packedGroup 6 0x1d1c66f88f111d6068c42e8bfd162a128426483879d3a22aa19ac73907750bfe015892f1266247c491863d0669080e18d820285f3020c5ab8c8f096d0bd6000914682cb059485e42c38cee49d2146c09b003108960008a8f15162a045978f12843f34c493d88db0f3a1a244f78a7f1fae281a0eac001151e2a2c56a8a80839f0d5c3b940d381a602ea0e4c001151e299486e84c511361da20b2d03908760bfc4da90bb1baa3dc20a0c9f7146a31941dd41379e2a1a3a073c56b1815000600080e682332ca4081c737006903ae1c78be681270734146409196da098a040c60b0da62d34112406b8e7600d200ac0db19c1000600080148027306c187400d887e3ea2000c73b010202440068013006a000439c811900d6139c5e680930afa00d404d9087111614bc3ae90e30df200d42978d2311ea223c6b8850e812734c404d8a7314ee29d44f486410ca101ae5b5809b006a125c3ae93170a5e1d0c03588f111ea03bc081406b96d6026c5be82e905f2006447888eb11ea203c447875d00d64c5a048c739001a004c01a80010cce2bbc5da8091262e29dc53a809309ce2dac6b8409394ea17744e78a3d12562f545e68a0113d20c5c5908061101e22947b68f170281024601a857d0026024c57a80908127000404984e70cce2f5401a857d0a5e004c10f8390812700043338aef0026024c17a91e505d22dcc16e83251839024e00980350afa024604983908027003439f80350002004c032865515de48cc39c8af101222dac36982211c020dec09b86910d6e23f406d814f01d602ec29780ef021e0c443a488f111ea040e5fe888f110a171a075ca0114b6040c3618de5071e362c6c28aa88123000432a8739135a0b0c9198ab91646418409b82210d6e3a1c0a9810e80271ce401a800d06662bc439f801911ea223c475882511e2203c44c80010cb62bbc919849700262dac3ae806b140224ac53989e9139e296c53b831703be3db424686c90bae0c042ff8ab50c46059c29c83450fd501ae412852f1e1a14bc18b83c9060201ac4f58a5d14fe12340a2406b8a5e077c0ec89ef137e067c0b240199af61d1418b8a008027000432d84e70026426c36a90610c5a4952009c65b1c1600045779233009e139c70d8b690efa2ae4318822102a600641c38073002500660008d3f0cde2a94009cb03021d003600088bd000213e45838001002600345c18a02801b000427c93030bce1ce40008035117a34c4009809b170648bc5028a071a4a309c4fc865113fa265c80240018e720244035800d0e76006407584ed00021d945798ba7002627ea075c00d000200d496591950002294c075931b244a1d72075c001149a03ac4e481a319be0c5c0e440198e76024403583dd001a000452488b1039e00644fd41cf8e7600d4048806b001a073c00088b107ba07545248a530e7600d4035800d0a76000448f87651f82261451b89c907ee22144338b6f18aa2aa21fbc73b006a003429d8539012200044f1891f01e2315455488f111d6203c5fe8b151e0630fa0eac0011492278c48f87651f82261451b89c9003227ec62688f111d62ff44128b151e06132418081d5105900663b28fc1146e294c00c82f523960ba452892250c7603bc29243dd801a000445881cf14a6278c48f8035259629340a281c993f625047048a50828b3134475875d104a1b240e4851f0a3a0c043118145080a0754396409180d60be46b0800d00021d5c526873b25960f74527891f006a0be4528919507ee0ffc66287471f5a0c6c048440b9eca188a1ffc8f111ea2ff444785af03460ba44e480ef110a126a1fbc3170eba337c36581a103910f7600680011bb21cec8ca800d00021d74919873924490f260138029059d0eee0738a3282ab10141ff898e813b139425a40698b5a1314223897e806b055401a89ff0a0229c40348a6f013a299c4938205862e319438a8da10a8a150c34d830304090e763cf82bd08150db62158886860b08340e0800b18fd0bb61168645061a3dfc4bc42db8b5e394c19d84cd18e608e207ac31518ee3db407a4035813a299c01a89cd034601a453789270a0229c438a88db11c623945c48b6f111e1e145d282a589a6133415282ab8f8a3b3417142a5903e32047244035942a28a40348a6f05e600d44f382a523ee140453882ab04ca038c1ce8383062205a425c42ab80d229bc2808a71013a299c525906b1fe22962152ca290e6a00d44f3806914de29a47b488db16de2e5c32582f3145229c47d78c68806b0bcc08a82c100d229bc04e8a67054a07ec53485010e2a236c47088d916de2b245fc8035092e079c3bd8ff11ac20bb452c403594e2027401a42a585e60a944da82ab05b500d696580350e8d0aae514809d06220c9c3948a70836f0db431140cd8e0e17bc87a4035822a01a4537809d1496249c638871506320c6c46d8b3f16de1d0c34e83d70f5600d424f918d094d00d64ff811500d229bc04e8a670e2a236c5b787430556279c17e8319124e0c6c34e806310ae0f5c3d582e311c6223c59f873f06ae0d9c1b08a3b1cfe013433b819b060a06dc00380cd233213cc01a83ab07ed0c165b787430d3a1e542f585e518a10aae18c892706361a74031885707ae1e340348a6f013a299c38a88e3111e23845bd88db167e2e5c325830503ae0aaa182ce591cfe012419e823e85ff))) (q (q (ReplayFast.packedGroup 6 0x73671c865324b6073400b807502960c3a1cdc5dd12f20e84182428386f6182213ec659240903161dd82830a06135406241ef80d60eea062c4fd0e920ffc0a285030d22031421481ef087e16745d9851103a635c471c841083df1cfc279850304fa18a43b584a9101a13e2062c73f09e613f434c869b0e920ffc24b81450a06140434881a3018a0b0413e841103de0c6c264839b17de1422264cd0d09cd0e6e34d869907ae1eac02286470dde33043de427d80ca4a9413e41ef8a06140427c8af50a121d1c47a888f0b0103160d18501087e167466f8ef30b0603144c3414589fa051421481ef0a121dbc281850107761cd426484ed0d3616044458b6f0e8e207c18d839a8b03068c2da85af1ca61f4c2c0881f0ba2011447887b30f762eda3b8c0451cfd1dbe1dd85030e6a1004276427d9c7226b4329827c8e6f15f403544c98d320a0e39a84ec84731cdc24f41ef828a10a4385874907fe140c27e85010d221dfc34d86990cd607bc24d91c10a7e10fc0fd861106ae127c59f885d111623c4729882083df1d241ff869117de1d241ff877f077619ac11681450e1613f4348843f0b3a0aec15e84f917da07bc0fc823900ea0e0c30442398d321a6c2818429034614040af89ab07b21c0c3ff83410fc6036c0a7881d01762ff4077810709521894264414589f21d241ff823909360454385850309fa1404288876f0506203421f8f9d0a120eec035873509da14bc0a2476f8472126c3a483ff0d4b1a4468642838e7612a408a850309f208e424d85110e920ffc38584fd0a021a4427684f30d361a6410182e30ef623ac141843f189a13561dd84018a5e01aa141c4d504ca445c179831117ea1d1c15185290c0a15b213ec1fd090508e6281877109da08e4295872484731d243b884ed0ede0ffc28184fd0d221a94200827905060a1c13e870b0e1213f427c8f9d02023fc428482ef087e08243b082bb057a2cdc20886290f0621643f3849f254608e23c1caed15a62af45c6868d068e0042352c70b0a06109c215849f167e222c28785ac8803140c28084f91fe210fc15e82bb0e161c243528773116e15043f987031012133442c826308022b4c34647718ede1c2c28184fd0a021a6c29f878305760af462688f111ea217444785411ca61dc23c1c43f1fe213e23b7c76f0eff1cec276477d884e10b4215887b17c2314a3bdcb1509991dce03188be8edf1894254850309fa140410189ab09fa20243b5476d904a45823b3c623109a175c5688c7f00160d1c59a8b8d0c82301a1cdc39b0eb91d964ce8223061a0b9a2ccc59b0b3223523afc4870a563d9c65d47579976140a3a7c1a1130d1d262f3873d8b9e1cee39a83ba8e6f2f8465d46e58dca2762363ca6509da2fc452b44ff8e2a10fa249c5dd0d8e2c9a1efc3df09fe30aa1efc49307be1adc55b4131891a236c0988699210d1cce324929684f7197c10d827a8e5f13ac60b8d8711a91cae60b90b280f3161c03c471d8c821c72101c545040510c6329843084b71c2412d41b3890e06ca2d2c59519c5145628a85a48ae714542b947298a2a1cf22d0c5150b4115d628a85748037145400d401d8a2a007220cc5150831105e28a841688271454209441b8a2a106a01ad09d006905460a880348ab3156401a455d8aba00d20a6c14d0069055e0ab80348ab7156c01a459b8b3600d22c9c593006916462c880348b1f163c01a45578aae00d22aac5550069154e2a980348aa3154401a45998b3200d2206c40d00691c96399803480f3123403c4723879221e2012c02510911c760058ea688631a9c218460b803e182a387c4870ebd1be655689708de700ac4a84271811a09c21eec3dd07751bc628a872a82b312340ac4005800a13b2373c07116911b9699484ec8dc313a407d415d8cba0572369c34f257d1b3692884ec85ff0bfc28046cb89ee2e2a35ec66b25250b2e24382ca8d5318f495c4693804e2d9a261c66909851a163278e36814302841f846818fda20b204ac2f301290d7e015835e8cf700ac47f467980521f6a267c02b11510ed660b83b4876319741d842118112084222cc4e508b11116267844489ff13fc99246578cae2a4a33ac657257519ce31d92648ce315a477d466f8b2e31ba336c3c322d1199e94585028ccb34ac27644c1869e1b9a07ec04d0a0a03f42604663a13600ca260c21b009a1302293c527006913063328c1924321302330c643173e0e6446c8bf91a923a8436588ee8cb71ce44fb42eba166305c10b82ea8cab34341c084ff12ae23f2328c46716a60bba175c10105ee0baa2cfc1a30b66167c19f42ed820e0bba069d19301a5000600082ec8c53000474d457f800215fa232c00108c9091600082448c4b000486c4621800226c230cc0012291021600080848023000400845ef800237d201bc001006d17b60008ed48bcb000494a45e18002367a2e7c001249d16ee0008e428b3b0004597456d8002253a292c00122990c1e00083068a270004480451180023a5a287c00118490c2e000830a861b00041864509800227c2281c00114f11406000893a89fb0004545430980020c2227cc001143d13ce000876689db000454744e780022912262c0010a2112a60008a628937000452a443f80022822214c00113ad10460008a8687ff000454043f7800219ea1eeca2f1a9628b21c8c4850a7e) (ReplayFast.packedGroup 6 0x2e639485930a4e053405c82ee8a37130445340038506000a233c08b0212165c27086d30b9910ee32983e70112022c01982b90dfa1bfc24085c5026a155a1f3d09b0066339446a8479260a1bfa1e3c73b2482173a168c19305dd05ee39d85cf0d2238e439d85cf09f203ac06286910ca6229c0bd8c130d0604242cb813509c20b44369417b914e0a5c32983b5011634bc1e38379069e01d43c0863502f61d846ea87290b26149a1e3c297114e0ed404582a70ca60f1c2408d6519f601d40c0932b03ea2f8c6a0844b0da60f9c186816b02710f1e96c8385007e0b4658182d105d10ed6329909b0066377c672890322260edc83e42a78ca60f7c4d682831c720a5c67d807500a64b646f38b4d2656086c15c88d5213611e437f425391aa426c76541e589c62fdc258813511aa426c3418ab904463b2c4ad803b1e723fc46a640eb8e760314075847909f21a442e782530c5207942c885950cfd094e04686d50ca642e437f8b0d0571079627685cf01d6023404584f9018a13f42808691082218a40f282530aa23acc33f8b81076a0e3c92d863b0e522cd483188a500c210fa129c0c509fa13e407584110c5207942df82a709ce177427686990d36110c0468501093620ec42e8bfd114a07bc2438805078e12a421d82530e5610a221dc1c30ea22e321e3c58722410a9e27e84110bba18a427686990d36173c06280eb08f2110c27c85010d220f7c24d83bb107601ac29483bb093619a4221808d00de121c40282a709860ae437f846707f20fc4027837f05cf0bcc8fb42a789da10fc62682bd057623cc45a80910022101434641e58776079414fc4a9119e01aa0f2c08b08f20a7c1dd81e509ce0a9c03541e58116254c08081e4854f110c28084ed0d361a6424d883b0a5213344d5885d0a020a9c81d842901963fc421f42a7890e177442e88a5100a094c24f81c312f20f1c5c6429f8aa219fc70984e3030503ae062869101d616e42db829f0ac23acc2e782a7056715e40e242a78ca6475471c41c5838a13f214fc0c501d615e414f85970e7613e427e85cf0d0607166b8841080df01cc037857481d70714075829f8e7613b4254849b0a5213f40f78217890a140410b831b044f20cc4d542178b0e233c3a3876d11d503ae0e284f9018a1a4407585cf042e18a42b287630bda089c09a92c90b7a13ac37d8701056e0fda113d0b30822126c2aa84870ec60ffc29488d503ca139c31f91bd1a6e06f411385e51985089e20883ff09ce18fc2b282b30ec6186c7e1856f071e13642de870507ee08b460342178936155424385650ec60ffc294842f09ce179485982170852235484d849f0566217c38086fd182a11b431d865f1c76142210bc109085e139c24d8529216604d427084290b7a0e3c24f885f182a085c28482b71785085e3268ed082fb0ee41aa40eb8e7613e40e2849b0a52031427e869109da1a6c34c85b50aa605f446a86830822177431483bb044e040421480eb05ce10ec153829f0a3613641c782170c1e170437e451b8b7e16f4863443b8d321a6c280843b0a360e3c26c84eb09ce1cdc21f82f10a12191c022870f09a11cde7ec80608c1f177434c869b0936140434882170a360a9c931451b8bba1a6434d843b171a1d7434d858900f613343fb89ab1f2a0c6c74180c7033a23cc47a8799116a146c346443b890e228c4c585892621085e280863b0c363d944c540eb8bba126c280821705520a8428480eb0b7e170426c86ff071e18ec30d8d710b12262a075c2a1055210a41e887012632139c23685bd0c76011407584d8844f0bbc15482a109b616fc2de870082fb031434884f9038a16d42a985290112042439b817d0aea10ec20884ed09fa0bbc1748209044e1d1c47888a517ae2e32113c59d05e2089c307473789f204240e280c50e6e05f60d4817d03311cde32985b50aa62e642ba45b580e601bc2ba81ee838b13e406286910aa215842b18eb30b9e0f7c2da8e1309c62e0409a81c50d07194c55c41c587122f7498684b703fa07122dac3df0b6a19fe46784a88b6b1b0c3148557914e444c6ef45538aa6155c03a45ad87f2119c72b458181962d0a252c0a7094915ce0a6852686a70d4c76e450f8b1e136a274c357114d1356373800e879b147477185ae878b40e41bd84e92072399421d8573031205f40fa80d285b70b7417081fb061509065ed910b1c25051658686ff04821d82062c74909aa0b6c21f869107fe03140fe8e38818b1d240a284fd018a126c26a83c50d220ffc2c086530c120d5c28785ad0c4a0f322d6c6531826182427992150546130492a450f87fe1a44329860906ae0f142878725090e1a0c24f43cd89521214629873f10b10f16281853f0a561c9427642db89aa1d2427e8145018a16041dd849b05b6121c03542db8a061cdc28483c50a061cfc40587e7111221641ff86530a12126c280875d0d8619fc7618e0b0c62139c2da82090a821dbc79e85ad079a0b6a1e2c49b0a0612a431284850efa1cfc42c8889101615043b78c530b5a1d743e983c50cfe32ca3b7c5010a7e37ec3b9473f900619fc3ae46839e7a21643418f408b6b0ffc348841d1bf1160626a87490d2203142c0803309f116061ff92a5087e126c84d84f90a06086c02190a505de12a4312842901de21ba288c66b1a81135620884fd0a060eec264ce0900d5)) (q (ReplayFast.packedGroup 6 0xec0b3419f80120d1c0b341938baa0e720bdc07b1189037639a83bb0e6a288c007801b0e6a1c942ba8a2b0e2a236c4718b97111e27dc2968917145a192405c8731146102e63ae88330ae21b24171874f0a6216ba04eca730c9228f2046c19f05c500ee202872c80370a6c2b08763011a265427181350036027401d8df10d661a0c0c985cc803726542b0842f00360e345a780b88077023414d803b013b138c2b084b1132a1cd43b18a990b6203841a7838911a60794651403b8ac2023427184b1053604d44ca87350ec61cc401d8df1069e174c2e684790af2094c8ab408d8e6a1cc414d809d0e4a023414e86b319460a9c193408d8e4a13ec3b1856101ba12042e981ad0356234c28a8ca3011a11a40bd429d8e6a0eec04e87250ac213ec25883570539027639a87310536006c04e86b319460a9c392832791ae455a00dc7630ac213dc00d409d8e6a0eec04e83570e4a0a7600787350e620a6c4fb88d70eba288c5168a310d86192486981df13be00cc84b409d801e1cd42b084b9144e02f4392871511b22fe446d8ba1091a27142c38885162a288c5168f0313ee04bc340401b89023e242e9817f0969003e39d801b001e15a414e90bd0652027438a88d917f20bcc19387251456289c604907086533cac14e4321837a19e214ec7250642006c00783290ce2107419383110e761c5446d88d911c623944148bf9111e1e144e283710cfa0a721b8c67109aa2c2c361875b0cba28ac35c859e8653006c04e87250e620c8439d871511c62e4c48388e50f0a2e2419383110956288c518909514562714939897713bd0a7626a829d08aa362c5134321813a006c0078329064e1cec39887630e4a1ae423f86e709c61c5446c8bf9144e22146c58587119e03bc1c791570d8642447659108853b188c513884d110a03c44a140a5872a16146c4409d80360c9c506401b8e62006a04ccb2b0c01006e20c80a50036026496a809d0ab6159c19084e5096e0dcc170829d03e2041c57e84db01760ebc0ca85a0864302742ad8529014a006c04c873b0e2a23644718bf9111e13541b886c31b161cd419084aa813b006c052809d014a006c04c87250e6a12d425c83e30956351436184d5919e1d742be8a5a8133158427b84b48037029404c801b0e6a1c945fb84ab81a228aa04ccbf30037029439d80990536006c294855b0ace12bc25591a3009e1cd438a88d911c62fe44478b0b06e219746698d8a86e3296c2be85c68037026439a829b014a1c9458580e50cba03cc84a804f06e21354041801b04422ebc5c7437188360dc420b44618e161482052c0a50833099414d40a5814a158439d856b0ace0a6c8d181490e36238c5c9890704f2156c29487351456238c447857d1ca6288c296874f0b5d0a7617081f105390fde0be84170116118438c429d85c207dc30c40a58e621cec052871481a315f48ab40a58e4a1cec14d87350832026414e86b304ca0b0424b83f7017a029461684b90c0a0dec91b8ce10146057c34180d122ae1e9c2c484cc853b159438d856504ca238c5c98907053915960a4925905e242542b28a40853b23845bd8b8904ca0fdc05e829d09720b841ab81d30afe277c51889c5144625dc6d7457f94ee434c53943f791c62e4c2ba9157144642541fb45758afa28aa20cc7250e6a0a6c132873b0132131425a80e511a6099426284b501ca02f42b683570aea3a241c1933101061064329801b175e455a2baca31145a288c324871521a6238c0e98b9322ce0fde51589df15ce271204cc09905350bee2be8d208533038c1fb40e785f601d204cc7631946039c35d88d30d72039404c82e1053a0a622b2cd610cd90fde1be8ab284a31bec380825107ed0cbe045832e8aaf126c62284e68aab16c469d44d586e649b21edc3db10fd0f966ac84d884af14d48db81b284ab095412b867700a10f1e29a8fea856713bc159429189de305c14889a685a3364c2a28f0e8567305c90e429f8bf218042ed82850cf10a4e84480e100a50a46277927e84d312344678dab08ae18aa10bc55120fd07e63c0865922261822075cc0911090316812921105d1000e27c80c501d6000c39e81f90566090410b849a848342cc1ef84e3190e04d474484d91be20e2423c85ca842f13f427c80030822031439d81f9056607bc859842909da1a6434d85011ae2162441d84cd10ba26ac063903a8267163c2ca8c170b2e0f7c2718c8709623a245ee824108d60874394813303ea09a20fcc0030c520a7c1dd41bf97de120433481be8327165405c417b89021c0437d82930cee0ae205cc7630eb2138c4ca84b1030a02e45ee86cb09020f9491540b9932a0614271876309ba16ac26a8f4c80071cec2e783c70006194c14880730d22031427c83e70112024c0bd80eb0326022c32988a70da60d3c09a83bd090202e437f41938d22031427c873b0b9e194c1e383e7000607e40f984ed02f60224049821709fa064c1dd4217850600fc0a680bb0afe0ba20a6c03502a61ca2001c3c70d22031427c873b0b9e194c1f38089012605ec075843b114e05344d68075017206a45f18002829b1a4406284f90e76173c32983c707ce022c276817b0112024c21d88a71a5e03ac27e80b917c6064c39485930a4e053498480348327126c0358535061e085c0ca819309c212a205cc08b1a5e18b405c82d1061d) (ReplayFast.packedGroup 6 0x2dbc2cf88e31726241c46c8b3f14ca49bc89a911519ba0ca4436459f801e2a0c2c8c09b1551161600789d921c2445406486f28b07003c38a88e31726241c46c88db16de282c5018a0713f627f42b4c3bf19ba2592011c00f004605243c7871111c62e4c48388d911b62dbc59f85691efa015c84c877b05c515fe2b88575a6820aec15e867a8103194c0404571819217d22b5c6410c9a10445fb84e68a8315041b145698d62077c99a45658b061b243ae453d87fe126c2f289088817102c388453189ee0fea02aca7f148601547e3452d945a289462e8a228a3b27044ed905913f113a616b88da8957121c35644738c8628da233cb3f00762bfc1b142cd83b20b22066c693059a17a40664423884617ea22dc2f123bd102e29584098afa121c46d88d911c62cfc41487f9111e00dc24f851d1eca0d1420442cb8e2a23645088a190596285a1e6c6cf0fdd0e5619385d50c7a1c544708ac911b62e5c55f898d072a17443bc80d103c223221cac5d50c7a1c5446d8abd131a2a6c3cb862282ab1c740eb8c9a801f1cc4007873a806f14f4760400f8e6a1c940aa86b3006e003c51283950a561c5424388db167e127c27484aa853714ac2be840b162e2d442438b3f053508e63618afa82ab055439d417d8a06126c295848703461d7c3ab8239079a02f444583570bca0ff4414817d0cba0ecc7a78be3028637ba22acc332066139c114850888772e8459f8cb90192319a13fc69704fe17ea1e8c8e31726236c5d08b3f01921ccc0254363972e0d8c2b88b3f0bae26343ca886d057a19ec25182c721a507762eb869703b90a6e41484a10bc63d3a0aac7150e4a00dc1e8875d11b620a459f800f02aa29cc5278a7f0a56121c364829b0941055646c8725006e0f44007815514a629dc165c4870a561f7c3fc41558eba236c41488330d9221440aa82cb072a238c44788db167e14ac5619140817320cc428875d0d92238c44788db172e16cc76684730c9202e220fc86d0fa602bc2d981a3115507760ee85fa87a31c942be8395806e1cd45154363992e14b2196c7a500f61d9c3fa884d0fca3e548cf8304864f39042a042b58056009c0148e61121d0a6e7a7841f0c4500de01b873a837f23244a4418381923db443b8b32806f1cc401b4181857a19ec30185fc816b077c24385d70e2e0fb446d82bb057a2e5c59f85710bfa00ec33d40378ec600dc3598725053602d439a815503020c9c0df91570af228bc3218a2309020f4427590b32592060a0dfc327090e1c444708ac9146228bc4fb911912f208241ca82ef020200020c0c155053600dc05a87350d661d8c81e8725037e060431d84870e22236c4708b3f15922bfc8ab83270af242cc5188a2f2232277c51189c5119a2cd478b895501523d4a0c0d03d0d66116a0aac7350a6102d632987630d66229c392800f0e6a0d8c59b8a25090e0d5c1f3871511b62cfc24f85290eb2115414b832d0876060436188cf08ce289a01bc7350e4a00dc00780b5144a0ad40aa84528a4b297c7ce89d282ab34c438a88db167e2bfc5188a2d02aa28ba15ac71111b62e5c5928a310e22236c59f8b9713ee159451640b58e6a1c9401b829b0ec6003c5128327056a3fe49448445090213ac09a908b01690ad669891570af216248598a310b4e28bc362885b056a0e3c6ce42b58e2223845648c1511b62e5c2438a9b12f2070c4198a2d144627146038851079e14920aac6c50c7a121c38b88db11c22e5c59f879d10da2634564857100760ad415e897902aa1fcc7ca8ad08acf297431e8a5e8acb20cc15a456194ba438c46742b580760ad4296c57105c500ee2438537220100de14d800f0e6a1c9401b803b085e28942968a2d250628c2296d033145a121c296455b8d8600ca296c85513ed00ee14d8037085e1c9439a800f212a3fc40a4871711c2305446d8b3f0b4e28945188a2d14460ad44ef89c5106614b201bc29b006e1c9439a86130a62156c516803b13ed156e10d8a270b0e18cc7a54531801e289201bc29b0e6a28b4392800f0e6a425451284870b4e28c451389df0b0e192c7b483ed006e3d2c3ae88db11c202bc1c786c30d9220245cb8c151a8a22ac4288c97144614961b3806c8077121c01d8a610a4a161c46c8b1502f61d7201dc5d70076192c0ef8f691fae236c34b8695172e2e844c685fd06c21a4c379403b8bae121c4f2890b1fee161c38a82bd11b6236466e803b0c4514b61b3885100d90cc6198803288b71afc86744559a9a2f42229cd9714050d8e81e83628833101400843958e261d7446d88e10b12233456482bb180e25e21b9c58f09b10dc60d28e22868f10ac2168c52841b070c10642198766086460b8aa686530d844a442d7972e2cfc436860315d50ad62438e3083271d745d184531b85051629b933e80370d64068400f8e6a003c392801b0e6212aa068c2bb05ad003e007801b01a2019435989ad166e1cd43928653145615f43ae86c30c6218bc6ee814481bb0ad48f340d18e6a0eec00d80dd0e6a064c392857514561d7450686c3053a1cc406842a7871e044a14ecb111a0a0ecc55d8109191a31b42d08107009e116a0f2cfdf1409064e007801b0e6a03741e1871511b623645fc872513ee135448b8a2d14561d6c4148a270a1a123422b8f79033e064c134416782ce1b2434341ad822a0c3201dc8291ef2))))) (q (q (q (ReplayFast.packedGroup 6 0x32438a88db167e40ec2244229801e27640078a890ed2238456485d50c7a13ac25e83c3157e0c8433e8229001e1da44708ac90c7a236c4c68ba1167e2e5c2ea80c9127e15c41e784a3057a0d84068872d11761f8441b92cd177a08347eb8ca505121a8a190c00f15121da44708ac911b618f476f8a8d071e119c1b9405580aa0bac31e89d314be1c5424288db167e2dbc21d861f1efa15d2175c71111b62e5c592871111b62dbc7be8b3f0f1e263412b87070e12175402b85eb0a3a274a12bc71111b62dbc7be8b970f1e0d24171879515360af433d918516590156007893f13b244d45448a650c7a17543b4857111b6238459f8ac9222a0e8419440218022008450289f908a6469438888e1159215bc5018c9b001e282c4fc871111b62dbc1b392570d3a0a1c48788208043280c0088453140a00844fa800f09d6281422991a51406243c50580550202143c17585350e2626dc46d88e10d3e2dbc5648abf1d0625a205ac2570e21015605a8229001e27042758481140a114c8d28a0314160154116867715361c444708ac9157e236c8008b9726820c841ab83f1071e2ef49858c0686432cb47f78287064102d60078a03140a282c229871111b640045b791a5121e026c69289b30d521d143ae885b0a920a143cd4055801e27048d28a0b08a61c444708ac9140a2afc50188db172e243c4ed9341134225a2010c00f1416243c4fe87111d02236c59f8b6f1e6a25a434f917f0d51004602a849b087e0ffc0108011186602d427c4229890e040a05ac00f09ce13bc276850120660404284850f0c9a14d44bd401180aa126c21f83ff002202d427c911f0a12003c273864d09da14044bd8535020502d6007801100aa12a424d84ed00f3040c05a853500f1004602a85ed0006126c254843f07fe008400882290a1213e4195c21b214a198a114c00f09ce17b427e8003093612141ff84ed0c9a08a4486853d158a0b144344011802203f427c40118952142400781df090a13b455488f111d622644078f85162a17fc99b83610021015602a822b93f6241412d40678c96077c7b488db172e2dbc5d0898d1efa35fc801933705c619ec195405580aa0d1c0338021045630cc02a858302921c5c46d835d17422e5c61985830e72288c64e828f25c10d760078ba1167e2e5c5418a47036226341ae45838d9e197c36d8c7905210d7600789f321c21c3471a8aeb1cb20d747c5842d05121a4a1a3c739145908ae1158067068e01522bfca1309d33bbc66e883a868f463c081422b801e019c02a8a65226a28840078a83127e19f488f866513e6438438b88db11b22e5c59f8ba117f202d4523890d15d6393c0658939068e0a2444340b58d9e040c5708d4480cf003c505890f00aa008408a871511b6201c081405580420154033822b01690d8e38a891304af201c46d40b5801e2a3405a9033144102d60078a830cca27cc05a83ca80cf019c02a822b8136416a033c00f00aa00845328a8d24de44d40078a830b4e019c11581b1148e19242748fe48457003c51080fd85ee03f2033c00f150624fc33289f321c21c5c05a8fd707da236c34a869705762e5c59f8ba1045617f4421849d02e6329202ac71511b62e5c5b7806713fa003c5058a071406243c46d88d916de15a2011c649146d008601083350042000c27c80210852126c011842f087e032400784ed04ae07ba010c02100aa284212dc00f0b4101560108a19004601542bf802104b6270c064871511b62cfc81d810284b7003c7ef89d9148e03247f288db167e06cc0814055804228642bf80210046048c04d89130e2a368446d831d063e2e5c59f8b6f136639ac2a3858f05c62a9c12d8055138e19241b1457f804227d2033c00f1416026c0338e6b13f20e9e2c78aa68043003c01185a7085e0e9c010891f149e295c51b87150c9205e646d88fb120a294a010c42f02f2447c0a4871711b61ce45168c9d13be27145119335004105e6007842f02f22a0c04d8447a20636820bcc447013615fc4ea8179138d15fe04d87151b42236c471831d063e2e5c59f8b6f1726015477b89b3120e147612d82e2888f003c4ec8a4701923f9446d8a35167e06cc03543a7801e008c21784bd0c26169c5058a0313f627044fc864906ce1c4446d88e1172e2cfc60a90ad00ce447c36789db0a3a1a14036838f088e214431c8ecb191a20d486d83a70682041a033c00f1406282c04d8e7d18b9008e01184f9004628440118a190afe008c09189c30e2a236c5b78d7f17422cfc8c480668aff008c4fa425b8e2a236c5d08b3f019204bc3ca84a304b615fa091c00f1441008e007802309da0ffc21f849b085212a41dd812303071ce4001412381920c5c5548ef111e20aec15e885d101e318430f897d0a9219ea011c00f0e2a236c4718b9716de2e845c989070b06447c18681230046293c4e48a5713c644ac18b83bf155216443258ab5017e0b2434e8a3705760f5c1ae87268047160c011812280cf0c5c0c140238e2a236c5b78b3f1742447c2c28d7f061a19f44718b93120e164401189eb13a229745548c8500ce076c4a545918d9e19746a28f6319ca0eb41108ee70db1161600785851505048e007871511c62e4c48388db16de23645058a0313f627f41df8cdd0245160e00785830b22168652b83170bc1164638a88db16de1644007871511b6) (q (ReplayFast.packedGroup 6 0x16741ff804108aa13e2020c00f0a0613b4312839109510086115800f0022008454190d518ca280a010c0110042010438a88db16de015c02590370139015e007871511c2305446d8ba1167e2e5c49f8a47036229ec3248327131a22e43998dbf05ae1c242ec8fe70d25012e38a88db167e2e845b78f7d00962e5c15a81be80971c2402b4041801e282c4878a0113f214fc38a808f0c920d9c46d88e30d3e1a742bb8b3f111e129c729816f130d0086007802114ae004452689fb04b60914012c52f0205008600780110042009454190d518c90096008871511b62e845b78b3f004200940208f7d03022c4c02b81bf0c7a40dc53a4041801e1c5446d8ba1167e24fc544839514f5009600780110e2a236c5d08b6f167e00840128aa91efa026c7ef804100ae3fdc48a8c4c80831c5446d8b3f1fbe2e145b78d7f1efa2e2446c870b05760af433d849f094615fc81b8078804b003c30980110e2a238c5c988db17422cfc01083c3127e29ec0bc8025019a08b4020804b13b105e60078a7b127e1c54471888f11b62cfc46c83c30e121c2c6df8a2103ca3f7c55d817913b2192c1e841e5801e29ec5fc90dd14ca02b466e841e837f0c8438a4181801e1c5446d8b6f1afe3df459f87090e160aec15e81810cf618f42d4849e80af1c1c2ed8056819b003c53d871511b22fe446d90dd226a299405686c71ef221b466e834b0d0224c202bc5d900ae0332012c00f0e2a236c5d08b1311c22dec59f8a7b0cca27cc870898d12e60b247158cb9266a4cdc06585d91b7e205c01282810d2501e65658abb001e01e448a4179801e1c2c384871511b62e8459f8b97056a060453d8541151900860078a0b121e2804501808f0a7e1c5404d869f11b6238c5b7888f0e8e394c18d906b12d207944fe401180420ffc0088411093610fc0df84e70bca089400784110c7e175427685010b4e05e424584890452095c0ec8727054e0784194854707ad0a9e18f85491f95095e7138aea8453003c2d3850109da05e424384850952163c06484290bde384427c41798c7e175416b91bd0452200c3eb8f3f1082228c2a388950d3e030c2b78aeb03b205e2112c00f0c7e175424d870b05ae228c2b7884109da1404112893509461a7c34e8a9c844b003c15e82bb0e1618fc2ea849b09da14042d380cb058e0b1469b8bd30a8e23c47bd8178837f003c008802107fe10442ea849b087e13b40df82250d3e0c740f082c91022202c4078ac5100623c42ff84990e9508960df802100220ffc24d8225001e10443208509093610fc27682570b3a0a9c77882c3866a000a153c0c908523e7427c4257801e13b420885d50a0212a42dd84851d02200c42c8057107506fe0078021002210441ff849b044a1904284863b0902175421f84ed037e1a7c18e81e11efa23c444c880f0bfe0b3c1ab80c9085214146bc41bf801e008421f84f9057a0aec385801108220ffc24d82250c82142431d84ed0a0206fc33d859d04ae3e7421480c90946218c42e881511e20b3c2f9874484af003c28084ed07fe126c0df841109523a0415341bf85761c2c02f8d7f0a92032c0df8256854f003c15e82bb0e1614241ff849b09da140433d82a709462174478883b0a8e3132153c00f095213e43858481093613b428080bd019210a4282804d125a0b0c17b813d07f60e3c1d480ef0716132c20e8bfd1075089620883ff044a0a9a194c48b0f2a19ec17184a7168a0d22153c00f087e13b4153800f09da17541ae843f065214042ce835b091612241eb8727131a076445182c9157e203c41d435d8a8e311a1adc5d510da200c451889511d62afc1a4882086530c7c2a480cb1de506fe18f8549037e1282112c00f087e0ffc2768225054f1a7c18e81e11681089600783ff08221754276843f0e1606044518abf057a0aec280822506c20da433d8693107615246544225801e0eec39c822484af2f042074229863e15242c041bf90c6217440a88f1059e17dc3a54181972e2cfc5b7898d10da3df46bf818082f3018c17188570e0611d41ad839307a900860108a4f002229444fd800f14ae18f448f85a702f21c42023c53505fe02d2010c021008e1c5446d8b6f068e167a033c53500d501560e98c84808f169c008802100aa4a2403380470e22175494488db172e2c9412b4047926629041b38711008e236c38385db0bb22e5c59f8b6f0e6642b47be869280cf003c94485a7127e291c0d88a890baa011e3888c9b11b623840ef81d903c22e5c59f82d7182a1c2c45c879500be1e24428840f20a205cc5ac804680ab004402a822900ce18f432582a680cf00440108055045206fc008871311b623845c48b9716de2b245928f7d00ce0a9c2ea9001157e20ea153c4bd022a27b42928a1a837f003c544800f0baa18f438988db11c22e5c4c68ac9037e21b4243858f1e3228820dfc5d5157e06fa114c02100aa1414240801104520a9c31d8ff9009a24b416183fb0b5a36d41d4838b07821c5421e85cb11ca1bfc18b819b0f0a49f2190c8db04af263412b42a78e26236c46c8b89172e2dbc4c68b251efa0a9c2ea8256854f13a452f4229801e004454485d50c7a299489a805500421da446d88e1172e26344368ac9074206fe0df822d054e24b20dfc00f0baa24fc87081be80ab0084008822900a90bae31e8a1a845308a4175863d13a6) (ReplayFast.packedGroup 6 0x2e5c2ea80071416280410c874103d1001e007863d0e26238456485d5157e236c5d08b97037e29ec311805f000e29940c08d27091e12440b7872c80bf18f438988e11592175455f84cd0ff6188c43985d111ca1e1446d8ba1172e017402f831503421f8c0ef8ccd1d560b2435180d106862cd2003c63d0e26238456485d5157e188c3d488e50f0a236c5d08b97092e001c18981e11fea25f454b82bd1e0e388a003c63d0e26238456485d5157e188c3d488db17422e5c24b8303225e44e40558007019e04ba055c00f13b218f438988e11592175455f86230f52174447188db092e09b438580ab12e6003c5108ed7022509b60078303172e21b415e80d114421be41af8bdb08420e3c1a641bf84da18f438988db17420c7c2bb823103be06fa136c63d0e26236c5b785d5172e08644708269959207a212dc69d0a862a7a10fc00f15122afc2e88b1b0882213c5469111039338241828978830317544368f79057a003c49f8a650f3e07220b1c18102c600cc10f863d0e26236c5cb8b25045a08c631e871311c22b2446d85d5172e2dbc10c88e50f0a08a631e85d5157e07a403d831b0ffe46042bb421f83022d440198a05062e2dbc3d78a2f0e722a1210cc69f0e8a0a142fd4181801e00cc54485d50c7a058c11685a7002205e40c0416f801e175431e893f057607640978fe705922ba42fe816f06d906060078a890e26238456488db22222a3476f875d071e15e43d2884d0302299455184d883032afc2e88b1b0f3a233c1cd416382c60604019927b11b62dbc7fc8b97164a23943c288e1159208642ea8abf16de3df410f81df1b2a07a210fcb6f1efa31344b484cd205613c210cc9ed07a631320c0c65b0301082e03b82e303630c6c6e0418182c600cc2d38011092e060404d8d311ff249ec7eb88db121623ec4f74181813600cc7fc8a05140e276c692871311421d7410f88db04162e5c3ce88df12c22b620b1c00f00662a242ea90e113e6282c7fc85a70022125c93d86cd11b62384564816302f3003c2634163801e2a245cb8eab0856175455f893f22223b7c546875d1e2e467c1ce8163104d03ee2be848d0432143206ec65f043603ec84d827b01ba23520abc5510b960634293810308be34bc25840fb82ae04242cd92fb033101e60078a34806700cc03c80a702f2416a053c00f079500ce03c80a700661c5446d8b6f0b3e447c50c40338e2a00cc053807901f6236a0bdc8dd142d03ee5b780fa820b283c0108a1281f72aa404d911f020902e624688cf162a05ea019c0a700f200440d88715001e24fc46d88d911c62e4c1148a65006619245238c3303023f7c682924b14f62a342bc80b88067003c32f803314f61d5451086c30436382c63c82ec8067003c5d08b970cbe138c93f80330af2162407d84db13b203bc63b82310c461be415e8495017e028c43681d3042a49bc1368a3484632e845cb8313045508a60078bf9091a161c46786c31442086c5ae82ef071e3dca10cc19f04d106c6053807900221c54007821909e629ec1148649148e15f4309825b0eba06c451086c305020a745324229801e15f4348865f0e261d5447186c3111e1bec12d846d036228844c08d6105ee276210cc00f04321924523818114ca12342c38a21223e2a3434b871503623b1210cc00f0b4e197c309871311c2238c60a8b9304b606c41408a651546060452380330af2136407d84db071e27640778c77045210ac21383d48067003c3ae86c3006628820d8c42d0361060632f84f709024b0c118818104310a0646c848d0b0e3b143fc425b801e1a5c546911f144106c600788e50f0a08b4114831502da1f8c51087fb223e20cc54640a7801e029c54181b1088d095e02e81db055e37ec167833f057a06947ad80ce8363003c54183470135029e03c80a720b606c2115c27903c225f47598f8b017a381c2ff41b1801e029c36684c724dd029e03c80a7013606c4325873913bd06c634e869f0e26236c4728b9716de2e84414878507d60ad41ec830305c61ffc3e887c3062e31342978623088616243ae8451036227743f181a5022a3db41868147018a148c24689e48363077c65282c90bc61c2c29140a7801e01e40088497127e19944f990e10e2628d446d88e3172e2e84414888f014e06c41148163034206fc83940a780be10ac21684210bfa398438385db0bb2344c29087c7014e1c9a0d8c00f0d2e36920b1c00f0e26236c4148ba1172e24fc0d88229062a24e465282c90bfa02a40b1870b0576118428f83450b12266a114c00f127e221c112c83305c506c6007893f037e06c20f2c65d090214c20dfc17102e60b3a0d8c3db0a9d06065888cff213505e6081809a80f327d450180790c9619244ed89f902f201ac4fb4179801e282c88f8179051a23c45c484fe82f310bc4fe848d0b0e1c5446c8bf919e631aa03cc00f0e26236c5b78a03141601e454f8745051e01ac007817314160a3c1df890f0a720b8c4198739140d03360108809119d01e60078a0b0cb6026a02bc4810cba1d32025c1730bf644bc142877480432fe424688cf205e05ea008c00f0042004428184ed087e126c29f8c4d11e2217477a842911320cd427e800307fe012c2088975199a349c27c84e70a12308c254404b801e0084008850309da10fc24d853f189a23c442e8ef50852226419a84fd0006))) (q (ReplayFast.packedGroup 6 0x27ea053c007002201944d6802504da194c2be80a70eba048c361812ba17233945d88dde814f001c0088065004a09b4329861302f2304c13880a702562aaa053c57d0ca6059c05341798a5e1c5446d8b6f210e313414089fc82cf194c4d686bd18261ce44ce841711aa2c8c00a812b18f1029e506875d0d862ee2012c0a700d600944fb413393563bb4171412b8d861d5208ccbff11ce38f2008c011018902b629a8487196e201a008c011023202b40b78a4d1402019c63240ad800e004408c85e7025604cc259829b00d500de55e8b3f025e0a9c16380ad1dd644843ae80370c2e107a099c71511c6223c46d8b6f167e001c2f3853f011e2dd43a38e53051240c47418965099a252c3d3842b1902127c25381a3231904ae38a88e50f0a236c5d08b6f13f6060448f8a51048a2aa46c98abd062e08142a184cd12961e9c26982870346168a08cca2b0e2a236c5b78a25251a01e2085cb3f0a6a31844034011802203161dd85030e7218a43aa806a80230044062810b14ea28040b7892b13d24a845c4806b00c224f2085c011018a1c5439c810b0966132413d410b80d6236c5b7857d0a5e1d744418d25126e0932062c079051e245c5178a2b13be1914950857711b623842a2852f11da2b242688091820628c2008c011012228044fe89f702561daa048c011012205e406e40918122004438a88e11592236c5d08b6f021608b439c80c508023132085c28f14560464585409180221c5446d80070cd60e0476c809101bb12cc1538d7104f502465b786a5155100461368007002202444fc8a01140a2e7c32188db11c21e745648abd00f611043f2884f13ee281455e822d0e72281c69285dd03910246003826d002202440b784b302c6190c5cf88db11c21e745648079096608b439c827b0bba087a048c091141a285c39c82fb00d50246003826d00221c544708ac911b62e845b7822d004a1ce4062809107060dec06e86911af601aa06ec66b1a821bd408382b700ea036c4d740c594ea4c5c3338a77147a187424983170a150246335871511b62dbc8be8608804b245c515820518ca009451840118cd60e042728eff03c623f40858e9100ea249412791ba800f0244099800701ba10fc1ff877f0a0200442ce83bb09f203140b384a90a12077c32684e709ee01ac2c38739000617b455488f111d6226440788250bfe329456e830082cf001c1dd80dd0022031403584a90b0e1d7436181e081230374008800702660ffc208863f09ce13dc21f877f0b3a0cd400184fd0c5207545548ad711e22264407822b0eba113c04882bb059904ce00384f9000e1dfc1ff843f077604cc003801101ba1dfc1ff843f0b3a0eec16880c50952447c00184fd0bda2aa45a088f111e623ac0ec880f116a209419584291eda01ac2c3848d119e1b2420c8166818b138c2d28555026a031446a899d06190ac637485ca826714240c18be482270c3c7638c8681bb004400383ff022604cc3bf859d0a0610fc280849701ba1894254875d09f20eec3618183155223c447988f71132203c5fe88b50f0a1ce427e85ed0d92202431185d110561fd43d981e10a12077c32685ff0592264438582bb057a03443458da706862dfc76941e18c762ee206ec50304da0eec0f085790afa3414273864d01ba14220f0c3450ad61422099c50308222af431f85d50efe167421f849705862aa44788899066a13f43148e0915ae2b5457186230bfe1fd40f081d904c5044e13680070efe1674281843f07fe14041a386250952044c20884a90c4a140c3bf876b0d8613e41dd818317ca2aa4284851311e22d741778bfd19ed044e2ea8abd026613342e88be515522d043fd88f111ee07840ec82b1114a1e14089833f073e1e7c3a780d10922150c6564347800e140c13682d1087e0ffc3bf801107761ce40018be50a120d142bc857d1a0a037606e84f8868b1d742ad84f885a3001c3bf859d087e0ffc20883bb0e72000c27e86291682326456b8ad503b225846b841338d3a1a7c3488abd0eba13343a786230d860b8c09982d111ee11b43c2872082673df46628d930605003e007813280df003c037414d801e0532194c00f07890c9e00786e48643003c394431f801e1b1a0eac00f03a905060078140863b003c3784245801e091218ac00f0c410bde0078aa285db003c76f4005801e001216bc00f249506ce00781b2858f003c89a42c5801e49ba15ac00f21f10a9e00790dc853b003c8884275801e09d2146c00f22e90a160078664815b003c056427b801e2a32136c00f09e506fe0078a0a8343003c4ec4181801e295a0b7c00f14f5058e0078a46825f003c53240cf801e1b0205fc00f1505017e00789f28067003c5418d7b14e5001e019800700be033c516856100d501765b78c4d155210b44148ba111b223945fc87851d02188c266884d10e221cc3e786a100ba388c143854b034a02fc4a1405f801e001c541805f0b4e00cc53e8a03125e12f406790e31a6229fc04d859f11e623ac45a86871ae2113c2e88827080a14640688802819f001c1a340ab8e261d7454f88db0a2e3c6a02fc00714e600cc5018715068e003c5418a7d157a236c5b78d9314fe00bc66d921e800f058c019800714ea28145a8800f15122dbc6268401145d001e0b18033002218f438988db172e2c94007863d0e26238456488db16de) (q (ReplayFast.packedGroup 6 0x3494503875d166a02b62bc838f1701000606480150022001c0698001096629044f683170c9e15dc294853514a204fc50d400181a6032407080150022169c00380c3015a1c6c58f816300be048c46d88e111ca2cfc5bd8ac90f0a01dc3e7800103024c9c01d82e306260abc0ed833f13520692000c1ef0e72000413d40ad8186169c10e871311b623844718b6f174230545c983eb1eca08ac48380ad13c6078451b8245062e230429c8f6d0c460e4c3f5422b81861c4c46d8ba116de2e2439c8317189a0f242948061027e287210ec5a7022a08748c781e0843b13bc149827903de0c5c50786430e2615dc46d853917420f2410541ef89de0a4c7238bdb1c26040409f8651182e03d62db85b91a21034e06480150022001c07a81df01a6286a07ac0c9097a0054008800703de2c7c0b186430e26236c4718ba117263d9403b85d10f6608740d0812301a603d40c08487264e00c41718359062603445ac421d9f3a048a0f7c5a7000e179c05381ef0e2a236c47088e311ca2dbc5d08c1517261e147b289070256272451b8245062e2aa43218539099a082c415885109a60a1c23a82cf02360dba0f7c00709c6034c18b8a0f0cd6190c2bb8da10a521a4474484b50962350406d83830d79034e069813e814f001c08a8f9d014e0d8c50840a7814e034e2af85630d79032600a8011000e0f7c064890f037e28144fd8535090e034c4ed8645254215dc54f88db06320c6c59f882903c73d9410586230856108458b8db081a70054008800707be03244fd8487140a06fc48780e10e72281c06989c126821c5446d8b6f1cd601dc4d540d39f3a27d2064c01109d6001c1ef86690902038400a80d303be0324186804f07f20ebc1d588d503de048c008800707be284429a848703c62f3c38982058c8a26fa0f7cec916ed077e259819ba31e2942064c739045a0f7c1e185e7033606040d0827b0e2a121c06485dd11b6238446c8bcf10062cfc564853305760af42518f65099e301c1a18b8c83371ce411684eb033614d42438bcf13aa0c5c23888f1101e22940ef419b890219a41ef84eb03361c520efcf651ae217442bc8b1b09b20e3c8ad8b8c8337247c46d88e516de1e141f58c4d155201dc29485390d2226ac1718a531c4641dc0cd8c170b95034e00884eb000e0f7c334801503be12cc5288535090e11c44758a1b104a04044a988d509ba0bbc70883ab0552087415085790a0e147c47e814301a5077e00884eb01c2077c0918e110af21ce415a41df800e004400a81df022a13ac1ef80e10b4e07840f187130c8a277470885790e7208f20f1c53519e1078648f89e3062e1914950857711b6239429c8ba10f0a095c10541df87be3e74091871511b62dbc2388a108283248c0958a48821724cc528810b14bd04ae59f844d207503861dd812b002a004403c89f701c205040e484e3026a2832095c12b077507662b1878a836f28bc3218a2282f33a041cf81b6825701e40958529189e1632095c015025605e40e4417f940a27e40bf89fc83ab12cc097817f02c507265178a27144605fe1f9889b173d05e64fb8079025600540a080150022001c506813f89c612c41c18e89190e09042ca800f17ba104c09f4141945e245c5128a23173e190c05688da827f1a9c368868f04d611aa095c011002a038600383df00ab01e451285350281005603583bb00d627dc03c8055002200542d38007051e038409587151b42236c46c869116de2e845fc858d144e288c4e28e3903a6365416487230e1640bc266412b851e04fc00340e1825626b42a884fb1c8e12d471c92ad01c2301209fc0650257040c48b8a25144e04ac518405580f2004400a8007141a194c09f858f074e1a0c09a810909c6138438a8a250772236c5d089c500aa2b7a09fc4ef24ba10e4287401580d60052095ceef0e2a368446d88d90d362dbc1394015877604ac00a801100f227dc2d3828f145e245c5138a251dde1c540a08e811b42236c4728b890a9220ec1438ba10f0a134c64283648257005403c812b02060a3c51789171446289488c8a3102821c546d086430bba151c5c4869b10b60e5c41d412b93ee0a3c00a810302561c5446d88e116de28944768ac91afe245c51789df14621914268412b8022163c38a828f002213ac003866911b623b426d86910c1214445068375020d032e51792a113bd00560f7806b0029030e322864313c1017602e88da8083297c4bc8a60802b004400383df092e169c2f380410e2a27dc03c80150cfa236c517805d144d029e7238511255901060088551000e163c1208a0c803323f40bf8e0e802b23845648a2f1446289c88c813f1461004600380110ca600543bf8503003215f4020859d04da00943ae8c130d863b0c1a286dc8083005428180190afa001c0088653135a0194136875d0d8604ac27c40258082126a00cc1ef002b029c500816f004a00548c78a4c802b0094053816f14020c5c4958011000e019451e801513d20464327889714ee15dc46d853b16de20cc4d58018802b001c0088025014e280413680c3002a135436190b9142d00560328653135a1af40b7831718261ce4138841711aa2c8c00a90491a81030e51580a7804a029c2be8179037e060438a904b0a56236c47180cb018620a44478f4f1ca613d40a341798afa14bc38a8c6511b632ac0b3c90f100e) (ReplayFast.packedGroup 6 0x30a411a82330bfa47bc1ee4071800213dc103406180f228b451785d50c7a1c4c4708ac9157e236c5cb8b6f04322c94800806110422892030c079141a01c404080611ff21c4c7fc88db172e2c9451789df145a40044d0820a8103138c2a884b5010212c2030c06100f1022600081f703da3acc07340818b1e04d41b990fb0a4e040c697840d06a501c60388a0c80ef156477d407180f2018493d8ff911b6238c5c4888f00de2e5c5928b6f145e28ac51689c520020efc55e81a3103e1334155406f9fe20002030c22d00bb28bc48b8231145901561608000807f35ec3a18535149900c6153812f096619840b140158a5e2932008c8fd1b3201d2003c57b0261000600084f9000200fc00a8123142214d463289f4800300fc0188001002a0044003805d00c20cc4186804f00de12ac02a80710efe10fc273850909360114238853510c21c3c47582bd067101c638a88d917f203aa037c6530896120402986751dcd018625584a9025e27f44e58a490a6a2f3a02ec001007e00c400a811500ab001c02a877f087e126c2548471119e23c43618bfd15c2377a02ac613000e1c5446d88d917f2015402cc12f119e08e46c5405582ce2e845b7831702822aa41f583c9044e02e2029d09b210900fe01880070002184c00a8065007e0154029815f00ca194c47e82830101015601f8007000201944d680310c26005435e815f00a713e4489871511b623645b789f50246041466d8043906604ca01fc0070062000432980110086014c02a830d08960ba4701837b007d01560458065135a194c35e8bb9043607e42b181a905de065c16c4053800e000400880310086014c3b286530e7226b400a909b11aa18c485c8ddf08f208841db8b0d1c06403c03a83b5029e036c34880bb01de0c3c18880550efe12a43a28d851109015638a8da111b22b940974053800e000400a8053223e0c82029c1190641010e329806509f6391c1418e390c1603e41f380d70356411a018c00700020054008803100a60164021830d019213e4003801100020054018805300b2010c18680c913ea1c5446d88e31726241c091812b1421010e0038001008613e4003801100020054018805300b2194c2cb8aa700a20154021830904961c5446d8b6f00ba1a9c47e86b5035201bc371806104be181c1fb406f8296382c67f819880bb01440218309049601743678061077213844a2827d1aa60c3c091831120822842030ccff02a602ec07480ec80bb194c7058c7902a633fc05d80ed00e20e144534055800e004400080150062015202cc5970112194c61984ef035603fc14884df2142016401e81cb02721fbc5dd818705621732029c0070ca6304c84d88d508c6005c7618e0b133a48ec003865300a61ad41c28e0280a7001c01dc6530a361bfa018c653182626b403284e324fe00c40448597026a0acc26d80510612063c67f824b023200ec04981f31d66014c03a8321030a044a01dc6531c72076470740318ca6138c93f8c132136235400b899d02320c84018803b11fa1adc06d80528077194c806923b133a18c498c8e390dfe07fc14b85c1022500c63298c1311aa48ec84d8e470a0e1b82000c01501c200043bf843f0b3a1ce420885010efe13f400186290bba2aa447988b502b61a1c6b884050a2e174406888ae8037177446d8b6f0f3a1d0c34385171ae1000600a80110b4e001c2f38001003607540bf803b0e2a319446d85350062042a01dc317007624cc52f8a410e2a31946d088d90a7602e406689aa8077125c2d385e700630c5c38a8c651b42236c47088e311ca2e2401885390a762e8460a8b930f0a3a4c7b2807700c220ac42882e300ba11d41438e2314720b3c08d822e80630c5c46d88e516de2e843c283eb189a2aa41e480770a721f3c1b882e28037000400a8011000e179c1e183df003606fc50289fb13fa14d42c38eef15f205e45f8401b87be006c58f84b3025e06042c38e81063e1d741cf86170ba203447fb401b87be066c8c783df0b4e179c5248715119e1b1402e4001802a01bc0ed8001121e06fc50289f913f6190c29a9327034a15da000c1db002a077c0ed806f0002005400880a7163e058c0c08643090e4c9c38a88db167e2e8401d8f6500ee17441718313003606842778204803700c400d8c4a814f169c05380c30e26236c5b78471142207840d680c8814f022404580070cd6029c38a88db11c62dbc5c98907025628440848aa905d20bbc34882130486436c5ee861083b7000400884e3026a27d4008800109c604d450d80110002138c09a800700de00542f3821d0186048c38988db17122dbc5d083eb062e313455483c90a5214e403084b51296277405e81db059d0876008800109c604d403785970116048c003866b062e31946d085290d223a2425a85112536452c26f406f802a004400383df00de077c502406f8022000403784eb040b04d4091406f8022000403784eb026a27d20f7c42b0632252a037c011000e0f7c0008015062e01bc337830d0192284429a84870aee2f3c10240c982120ba2037c4eb07be19a4240806f026a284429a8487179e270a037c4eb0b2e06ac07f804d0b9601bc06440d38d222a7a064c47b22a204e2000c0e1002a0324000890f037e28144fc86430e26236c5b780d313f6410499381a58632082a069c71311c22b2450280110e72)))) (q (q (ReplayFast.packedGroup 6 0x174010802f0642008407080b700ba00bc09681311b420c4409b8063141a00040888c9111f9018e6d0871511b62dbc3a188e31726238460a8b7b00ba038401081310b4e241c0b98653144628944ef89c50632151c327806310ae01b41ab849d0c1a30a40e9833d1b5d0446000865323a2229c8928110826f000422d8a0c8263313c0c8412d8002008407080b700ba194c8e8802f02361a4495288a7224a040c50681118ca6046c2a98e39114e0f9c2c981110a4e01d41bc814c820709b461e8482816f02dc010805d005e0c8205dc26d090502de000805d00420384329811b005e26b403a80e50aba12e41bd871511b62dbc05881f5185a38e418880b68163054405d92bd0a4e48fc6b381972491020651b864f13c501861408a48805f194c08d8bff13120f32010c02101c200bc5a8809b172e28c451685d70a5900be07080b1005e008404d8713153e236c29d8b9716de021c3a28a31007320cc18c8132805f008404d80e1005e1c546d088db14622e5c5b789b30162021c51680010a52125c2eb896b00960d5c2d3856c805f0004010809b01c212f408181490e262a7c46d8529217a00bc040830b00c100be010809b01c2052454f871311b62dbc3a2817314622e5c04388e31726288c51689df138a28ac1df802f008a00e2081c00100ba425450640b194461924516402181c2040c058813102921c4c46c867d00ba184c5118021144d02c608180e1026205240968a23144a02c45164131998e0172096ca0d0002038402e911f1fe204c400086cf09c6169490181350d56094c1dc82f904d604b409b413181c2052408189c5145614bc67e412b946e008452440158a6a005208dd1f90001015e240865d0d9e08dc68b80572476303208cc0010902141465a82fd009a497c1fd843d019d03e600084810cba141417e804d125a43141d883ad01f20354601411380023acc14c8074821700040718c8b20f503860708a0c820b197463c807081f3426c83688d481cf0004240865d09ee4b0c3678c7900e2020c7598c8b1f2e08da070c00101ce120402e865d085e03d407080f9009e1c5446d8b3f16de042c21891f91aca19d402980f300ea105408884ab020a1d0c34888a706ae127c51241118aa6164c2b9410b80ba039c070871511b62dbc217810b14621c5446d8b3f019a23645b78a25144e15a4516410b81c203d4240865d0d9e345c6728103020a1d0c348823700ae3032082c535144903e6000805d01db1974930805281c303d427b80e101da013c1d8832101f1005e27b84810cba01c400b816b1abd03f627b848117363e242e981a90a2903e627b84810cba15440ab80710b26005a07ad095000103b600084810cba13dc9618f6300a60884038808326563acc3558c8b046d0386000806501fa0382075c71501d32dc401f40e7941a0004136805d0cba039c074871511b62dbc0c8869101d630bc22d88a723f248541f091370d86377a075c65d0d9e447c68b8ce50dfa1bec15c847d05164072074c0e704da017432e83b31fbe1c5446d8b6f185e06443c0869105460f92073c26d00ba01945fb871511b6238c5b78b93111e039c48380e9227e026c3a28a3102e628ac8b58a2d077e44dc2a186c9106103a6000865d0d9e447c7b18d1719ca08841d6829501060fa41f084b681cf000403281e701c3038c179844b1251036e8bd800081af060438b84871add032e0fd866b06a22692003c9d5000e272a048c00101c6445c132829720f501860008a2d097e28c202ec079141a28bc000809100ba2bd40308917223228c406589df0036191434d869904150246000805d17d202440308917144a032c4ef8535090e236c5c486450aee2a7c59f831906363d941058433022210ac3e484a5028d0246000805d0d4e018468686730e2623844718c1517263d9400084330f6a1a9c6868be90392277c51184bd101a27140228bb7103628ac1c784e3026a1364901813f0da2305c07a908880c3283451780610c8a18ec02e89df00ef2bdc000406181ae018438988db167e0334081871311c22b2446d879d16de2cfc03b85a700c202445188e810d8a177451285df08823bdc79a884f09a2101c34340d780ee169c02e84bd0206024432281b7000211bc4ef40918e2623845649157146217740b04077945e024403b8a0c81a72fbc0004077945e018402e80770c8a000414689df1b22318a03bc001020628bc0308ff10e26236c5b7819111c62e4c4708ac9120e28c45128e8309a1018600080610aa245ec02e821700ee034c57a8a0c81a7024c517871511c230542d389df138a288c51380c3808a0e64740881a80c328bc506800100ba2bd40308091a26e1b14048406180ba040c030863b265e030a030c05d0e26018446d88e10f3a2b2451886c50bba2cd44bc8abf1456288c0dd8393088201ec42787f718fe101c0e086870d36098a068c18102de382420540cd970a247a053ca49149a48943b540938186290432789ec80ef138c2c780810aa23a2425a84d9065e0e22030c00107023bfc22e807715b614a4069405d80f228b451780610baa18f438988db172e2dbc592821900ba289c87882d51449017600084970c7a1c4c2ea88e115922afc46d8b9716de086459288e50f0a238c5c9900100c2289c02e85d103d220bc18d85770a5215140b884f102da28ac8bd89c5024a) (q (ReplayFast.packedGroup 6 0x49841f3402b8002001400a865323f2054400980210062040c34886b505ce02dc54f401582a200840028015005601b40248739225a3482036ca11022a03e2024c00109de038c81c8293070609da015c001002a05440098005022a0bcc2128dfd00d900560008151002600840028079002a0ca439c8048802b045400a802a80f30004010811505ce1ad4037806d04ca0c440b481b480bb28dc52491af21e62faa024ccd71a4100c60658000802700040108005006214142408013004632d402e8048802700040118669196a046c32b8d651baa01d406f8c2d029e004c0008dd51aaa36b202eca1b0c8a277202dc9e30c8a2942024c151000a00840118655022a1c4c46d8b3f00920014010802302a219546198a110e26236c5b78e831cd6410414484870a6a2cfc04b882903c6286a018c021000a01ac0118655022a00c438a88db167e01260668047900e2842018c0010062001465a8655008e278c3228c3314a1011e0188021000a01ac32a80eb000232d402e871f006f27a43228a748063001432a802100d600540118115005700ac5084023800235941734005804600c402f80bf1ed2236c46c8b3f006e001401e8047024606045fc811502a206cc05e805b09de04bc66e8587070e2212023c163063a0542002c031006e02fc011805f050a011c09183c303023da446c8bf911c22dec46d8b3f172e0454026806f09660b1c09785d5162a13342e883cf10da1e24024800500f2221405788aa800b01540978181163e001462980a906c20b7c3d18095837a08ea03ccf690966188c43887f50b4e23943c288e11592236c3ce80210a9a1ce40b9816d04f60a7419f8f171b4e1d9a02dc00105e604f40778101110a04ba01bc031004600dc09140478002008401881231fe2013439c80dc806300c401180790292016c38988db16de00840a880f7027500c6000802300f2052438988db16de00c4010804722f50246000855122f5016e03c803100460544010809501221ce402d4091800202447f880b4812b000404885350a7614e404a891f13c6293c3098f6911b623645b783bf05c620cc7f8812a80f300c4011815101d2036c07680f700f233ba07bc535142103b67fc927b012a236c47089b7172e2b245928a190aee0a2418d81e91435036e00080230062141407180ed0002038c01884810a0a008432e810b2586036c759855f1f2e44a437f870503e2426c2e185b902a603dc0cc40ed804249ec46d8b6f008e12d2074c1510062008c010804d011e01bc05acff9022a025417f80b50e2215dc5278a5111b6238418c831b04d102567fc85350a72247c4f18a4f14a244ec105408f8002445c1328297064a044a03cc69100ae026a034c9e30c96293a026c0ed000100c60118021006205240a8804d066603a2026c151004600c40a480210e22236c5b7804d016e04ea026c0010292008413283110e72026c62b4031804600840a88031066603aa018c031078601343098c330e2a236c46c88e310522fe4447817b1746285c07d8a12809b00847fc927b11b623644718b9716de2fe44478b25009a13543ad8a17142635ec50c852f091a0efc034404d8002038c77c80478a5204ea018c001006e03b400a81151ff200ac018403780020bcc07186f7222d00c638888db172e2c944708ac916de278c5278a4d14a244ec12d815703d1008e0a88023017e00c401b81630c921c4446c8bf90246000408e8181090e1114195812f0b0e09d201bc03100460252018c00100460bf408a8037024635847f88030806f008c05f80370245008e0a88047009a000408e811500f2008c24385350e2a314446d8027100d01e608a8079011e03e629a802a811f000408e8a1080f3000408e8115088a0cac036404d808e054403c80010cee1204282804d07f60d5c07c811d027214d45aa8f0480f3000408e80f9045a045438888db11c223945cb8b6f15921e145928807149e29441df8228808f01e40238151025204c404e802300ba023a098c04702a201e409480210e720592094c00105fa3eac1888129013a14bc63141298aee02de2978a1680f3011c1368151022a0cac0b08079002a00ac0ad407980020584010832b222e099403c83111baa315c09887110aee1a44470852f04a22b243618128808f0544023800103ce285c05b809b01d502de2be867d059500ae243802a808f00040a881e7002a0f0c11681150656308c0a382ff008e201c2b38867095613542c38457016e24c204ac001012a048a01bc00102de079c0c0832b184612cc3b488db11b2238c5fc888f006d008e0118a4e82cf11fc2e541658e22236c5b783ef1365058600082fd1ac24a220add2890e22236c5cb8b2511c22b245b78a4f146e29344c98a51077e33142b7896902af207c101415180d600820a3c91f0283293c1188a508273294431e8a4e80571e1c01580b481d303a438841378002315c7c088228233138c84440f98002197c6c780f90d560462098c001086e10d42b6412d915a000207fc0ff0872426c31740e18002047427b82072406084c0f686cb056e095205bc63d0c2a48c203cc165000101b638888db11b22cfc5fc80cd016a294452483f3146d00be000802f0ca6046c4d6807501ca157425c837b016208846168c3b205a4722031c3b30b36307a010c02100f10176243857d0a561c5476284088043) (ReplayFast.packedGroup 6 0x29d400dc8e11592134400d408d8a5e353a043c9d313aa38244e74067826a04a409f88fd0232157c01d80e3119605b201cc177097100ce24381448017002c05f8033030200140d0871511b62e5c0b0827b192e2c7c04c805f03ba021c17180c70072121c0334087810e0234005803303021c540b0827b11c2305405f8809099a1d742c58193024604bc21781628073001404c804f0016017c043808d02c20b14019818103421c54472878511c62e4c46d8b3f017e39ec0ce80c7008a047c0b180ef0cba0e9c240812f058e00e48ac82ad046a048c1ab882310321a4491a82ee813302340058054811b002c0198181000a068438a816104f602fc46d8b97192e0b144708ac90f3a2c7c25982ed053a25e455f8d710f4a1fd404681dd1e2e1e6c7ca8797018e1d9c568851718a1023600580330e2a058416288e1159212cc55f827b1ae201ec3f282ed0f4a21344bc829d11b61e7410680d70609021e0058033030200140d0871502c209ec05f88db172e325c16288e50f0a238c4478b93163e05bc16b80870aca09fc02a805f099a188c42882e30f261dc473d4087801602fc0b0827b058a00140d0803303021c54472878511b62e5c16b827f02de15946a888e115921e74259829d1a4e01ec220821f0ece1fdc41e815504c5019e29b8c50807306747f4833e8067001400581510066184c0b0827b017e1c4c46d88d910522fe402a805f007204bc24685871b7636241f68b150c46048c07780af0882067c17780d1107a0e9410481d707860c9a01cc00b02c209ec0a8871311b62e5c05f803300aa017c0ee803902461694271802117ee04d4033909b11aa3acc1118aae8073002c00281a10e26238c4478b1f02de0b5c01c857d1d9a2024046405581ea048a019c1610066002c14e87130eba1d5447085790b0e2b2409782f70ea20bb201cc00b0eaa05ba019c00b09660584162827b017e0a74389875d1142236c4708b970f3a2b241768abf065900a605e80788017058404d800b0e22315c46d8b9716de021c4d9817302a214e429a8319044a294a005c1610136002c3098713153e236c46c8b9716de021c3a2817302a214e402a80390066058404d8029153e054429c871311b62dbc3a2817306222e5c04385290016138c258835700ce037c0e983190c020b8c4198a7e80cf138c09485a5000a04d41298ab9035e0ee449088c302ba4ce46af40398066058404d800500521c4c46d8b6f0e8a0c4454f8529009e002c27b81e507620d5c00b80df1432074c04c403382c2026c0148a9f02a214bc38988db16de1d140b98b97010e00cc4f48a7703ba010a014c1610136002c309800502a200a401c805100821c4446d88d918ae2e5c5b78087136614ec29c80558632012e171883301722982020c65f09c649fc094815d0112085463c8c3b03d6096460b8eb30dd61bb42e4403980421c4c54f88db0a522dbc0388745002a0854188807921de02dc365402982a2058404d871118ae236c5cb8b6f010e26cc6bd853b007229da005c15102c234c404d800b01561c5c4db8da11046236c47085390a760c640148ac905c607a44198a8480170584005822d00421c4446d8b9716de2c944d980670281002e0bf8179045a058409b8d31092e1c4c54f88db11c223645cb8b6f15922c943a28173143244bc10c85fb01f606e40de88030016169c025848d0081002e38988db172e2c945b78a9f1a62285c2a18a19153e1d140b98497000a086402a85fb02f60f5c07d84c5105e002c1e1836a826f0584698817f02f2008400980e9030a03843888137167623820c2cd31026e29f48758a7e82ff05e40b08d3102a202ac0bf8a9f02f614bc2718a1682ff004c09b40ab9a6229fc87180aa82f72a7c389852911b6073c25840e19d6603820bcc09b02c31ce40104049809205820bbc5590aba038c01d80748003116c000405580aa0a7a0b6cadb000105a616d800082cb0b9c0004161865200020aec2f90001056e5f4800082af069c0004153898600020a7cd090001051e02a818a827b099400041318d5e000206cc0d90001020e04180008257445c0004129a406000208ec0550ddd045691b800082274744000410ba54a0002080cf93000103fe0ae800081f7015433c40f99916000207bcf97000103b625f800081d3244400040e583120002071d1290001037e183800081bb375400040db9c42000206ad1e50001034602a87ca819b01543d140cb80aa0afa05bc0e5000102d6071800081530b4c000407985c20002036c2dd0001011e1918000807b0c94000403b83fa0002018c1f1000100ae0fa8000804707ec000401583da0002009c2f100010016010800500260054011806d0245008e0a8801300460754009806f02450056000801300420014018805f02a2005425986530236008c08186b505ce048a011c013000a00840118122802b00040b7864501a219541948163025e1c6c44d8812802700040098021000a00c401e8115002a18ec049802b00da01e48e8803b0e2a236c59f80cd008e01aa015c001000a00840188013002a18ec08d81030d221ad403582e7016e33ba00ac021000a04540a88015005601b403c80f9142100ee00086530062304c2778c35052203fc92a80d50dae48ec0bb88fd007501e6000806d0ca647e407189ad1baa1192036c0010ca60bcc1738dd30d6a))) (q (q (ReplayFast.packedGroup 6 0x2438a88d917f201640914009800a001c004802100ca02ac0b1864f00bd002e00280070012015414240058032002c0028015001a1c5446d8b3f16de01740a8400b8022002c04080088033002431d800d000e046c6b280750042037400a800b000a0c2c07f814e802b003400380110c26008404b806b0e2a236c59f8b6f002a01ec00c87430d22229c1ab8f0500c10066002800d0e2a238c5c9890711b62dbc59f80110bce14ec0164015802a00340088021001601ac004863b023603ac3488102802b003400380110042025c38a88db16de01ac004863b0236359402980f301ba01d40a5810f00562f8c0ab81cd1abe03941f083e30d2205ac01f4011800a0084003800d0e2a238c5c9890711b62dbc46c806b02c20232006c00b001205840068069137214d40a8400d801600240a48005009e001c31d802100220c2c00684f709020794961837d01ba036c03680b7010600c43654011801600140b080090292013c003800d09ee0ec44dd8016801b05440058161001226e42978a730c9627a2005c0210016001c08586910002008c35a80e3017a02ac50892ef02a1002e0058151001a026c38a89b91b42236c29a853b06322dbc48f804314a50036003800b223e006c508400b801605844dc400b82a2001c3098009000a14ec29785390016014404e804102c2026c38a8da111b2238c18c8b93120e012a005c52f0a52001c004863b000a00845fb80f50016285c27b848100e204149618015042a1b5420d90ef01fa1b7c123809900e9002e00380f501ce285a003c00b0012008400384b30c8a190c02f816302a6048a003c0070016179c004800d00b60544243853502c21c546288c6311b6009c18d8b3f16de00b2006c007001600140a8800d0022121c29a80190e2a314446d80bd16de350c0b44019801218ec03b800a802300242398a50801b05440058023002201e405e800d2046002c0108153000e2842006c00b0042008c008807902a600340a8815b000e002431d85290a6a48944678a4909d600dc6a08211182e006201bc00b0046002431d80110c1a0dd41bf807901b21af2008c0090c760084023803d00210036003800b0046002431d871511b62cfc5b78a11001a1d1c188807900fa1832006c3ef000f003400580090c76001401080ab01264cbc1c083df006e1c544718b93120e00cc01c852f0afa32ac0034033816e23f408a400d8016002431d8005004204c401e80b702d201dc76d809280170024006800b0272008438a88db16de006c04d8e6b00d5006e002871511c62e4c48388db16de2cfc00480210cfa01ac29a88071e0a41047358033085617c4144894a801b002405f863d0965002e004800b05d62862005c00b02c200249448ff90042004c07480e1010e01aa005c16100124a247fc863b00421394005800d090204a422c86cb011201cc07480e30106099c0e88211071a092446a83fb095e4912006c0090e2a236c5b78a190c7a24cc53a8d21198a0efc40f400b89ca002431d80210026032407480e1186223541368477215e11a437d800d019d002600d81230012006c033800b0e2e23645fc8059800a06840c08021012e01ac6a8816f00b201ee329811b00021a0c21781090192165c08982ef186e053417280a9021d002600d84b300ce060400281a10e2a238456488db02c209ec14e85dd12f22cd455f807b088217443f2883d02a2121c46788cd038603341068009018202bc5ca83a280cf002c03380a30036019c0b0827b000a002c000871b004201ac41987a711c62e4c4708b7b00ca058c0d0805f008a125c32989ad0236037403a815f016e047403c81d3067608fa033c151003612cc005816104f60a742ee806707be058c38d815911c204bc564861b015a1d72033c01b1c1205ba00dc01b02a20584002871311c62e4c005890711b62dbc59f85e7036200b6016806714a5006e0a88161000a1c4c4718b930016006c48388db16de2364046c653023626b403a815f0c260234016c833026626ac016408d800a275405c808d14c2035c53b40a3800a008432980ab135a046c18580dd00ea02dc03640978002194c36784311db2130431740678a6a410473581ef1e09006e00d802100d61c4c46d8b6f167e002c2f38535090e4104735809705123a0c782842b044a252a02ed04106224c7c0b4401b8e26238456488db0f3a002c002802102c2019c00d8a51123e292491290f314a6284402e8979166a3a0405388cf0bbe19a40a98209071e1204220804f13c60fd442782df06ea31fc05182610056074200dc021001602ac03381610e26238c5c988d917f22384564800502a2021c2d383df01a2241c0d8801b13da297c52080a5008a034a00dc8e115923d4406186c50035021e00284d5010e023498b40d38e26238c5c988e116f6236c5b7807b08661f943d6820f066e0cec3a3812502e20472061c8e1182a290c0618a6081a3274c4ea89cb21ce271a033c00b000a00840338a1101560c2c06980d101af138c094811881a701cc01d80da81a3285c50d80050e26238c5c9890711ca1e1444788db16de2e244e18abd03460a92055c0230cd6034c55088fd013302dc071406782c21c4c010806714a2247c9128a5300d606c400d406780160014010806b01320f7c27180668133001438988e31726241c38980050362021c0468a77262e) (ReplayFast.packedGroup 5 0xcc4284864d08520114007801b001212e41ab837701c6074c211833704b9002600283ff002a006400b84a90026139c005800d06621424326873909fa003c001801b068210a4022848d0b0e169c05e80b70042260c07780f10012050c0c6801d032a008c01384ad069e172c46185cd0dd218ba011c005000e000c7a18539004500260028009068217b400184fd07fe1934246858705de0c3c10482610052009c1ab896b0fae227c0a387f1012900a600280070bda000c27e83ff1e861a2c29d8539116618dc87f40278b0e0ff42018355071e027c6c44023800a001c2f6800307fe148c7a188750a76226403f4021800e02a417480ed01de219c442401b810600141ff84b91d6a0d5c039896b04022b1403c88f306220c5200bc0130016003c00a800d0b4a138c09a8129213623540d782231d9633944ad82ef09ae057446190fd00623aca009c0050032003c006800b0cba03d45fb848109ee013c25483b107f6161c00b8eb3095e1d7407c80f7193d004600388990f763c8409081d30051003e00280070a06003421480150346060c0358d7b0a5e1dda006c00507fe0034284800f002a13e4002800709f602d4047813d0256139c18880dd03a619342af87390976000c1ab825c801f001427c8005000e140c00c852f002a003428483ff001604ac02681d309ce04ec39c864d11e243fc27e400d800a002c07a84f88017001400c8015001612a42c387390389002e00280070032002c24d8411004613f400186290bba1d7473583c70b1223c447984f910ba22d403784330d1210a40e380cb018240ea005c0050032008c314867f000a002c00c80230c521d5428183df002a02ac02480d700e6011c35b803b01c6037c0b688cb001e0902005c005001612a400c8587004d002e002841107fe12f4010842900320034284800b0936001c2ea8641090e14d47b2835d0012001c89d85d51042188c2e888f111ee0c0c41c885d114a201418d819d018e05d472580b30e3a0332005c007000a0ffc208800d0a1244ec320801900360054271800508221ce427e8011000a001c27e84111366002c4788579114a2192008c007001214ec29c83030c4616246b8400d800a006400d8021002a104400684f909c604a40448013026a03a461880db035e3acc60b8166801b0014116800d09f213ac009813518621cba006c005000e126c29a848707fe175427385e50022003431f8f051a6e1a7c34e885d037a23c474180fa804f002c011c73900290086002806f09f1006e00280c4803301ac00ac005077500460028556801b001424d91bd09cd002e00281c48013001428040078efe001600280070016)) (q (ReplayFast.packedGroup 4 0x42403780848023001c002800b001e194c00483350006126c281853f0e8623d4447800d18260ecc23184f91576018c3138428801f001427c8007000a002424d80190a6a003c00885e5236e3c12008c00f00320044009c007000a12a400580f50cba002424d85350e8623c447a885d17fa223c62983570026120457080a0802700240064011800a002c07a865d0032002455d842f076610a45f1817d0af2021461b8106801f001419a873c801b001c002849b0a0614fc3128cd10049002600284f9001a002400586530236003c75980d7135a01d4019806509720dec6f3822126560ed4353860701c60c82006c0090016194c08d800f1d66035c4d6807500660194048800d002212e41bd80b101aa1d4c185400f800a003c27c4011801609bc004400f800e001428180090016194c08d89ad00ca000405d86910d4e0034297857d0642421c0b2888b05e90036005800900ca01ac0174009800a13e40028019001a002c00980170952002400f8d5f021a233c04586c3077a3232004c005000e0ffc00984e70016006400b84a9001a0cc4284864d085201142468587001e005439c84fd000617b400485291d661d743a18f43008e1b244788405113200442fd81d70d0100260028007002a002c39c85ed000613f41ff801309ce006400b84a9001a) (ReplayFast.packedGroup 3 0xa001c007800b0ca6046c004849b000212a424280190a6a161c1dd80030226233c27c86c3012e403c6ef9311071e045a001c005003200040068003002613e2006c00d001e002c353815b00ad000600284f90012002c00786530022044c0068001012e01ec34181090b2e0c8461b8111006a04b447e4011801a049c005400d800e001400483350006126c281853f0e8623d4447800f0016194c08d826d001a304c008811304e2403c46a84f9000200540818599032a23f40808320802b001c002800b001e194c00483350006126c281853f0e8623d4447800d182609b4008827111aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458733 : (runProg 6 (evenMask 217) (s2458733,get4 s2458733 0) p2458733).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h31 h32 h44 h58 h59 h61 h63 h64 h120 h122 h125 h191
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u95 := (R u31 Z1534 31)
  have u29 := (R u63 (R u32 (R u31 Z1538 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1541 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1543 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1544 31) 32) 63)
  have u96 := (R u32 Z1587 32)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458733 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3553,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z894,Z4055,Z894,Z894⟩,Z1864,(R Z2567 u58 58)⟩,⟨⟨(R u71 Z303 71),Z3749,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1071 6),Z4150,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u120 Z2054 120),Z2703⟩,⟨⟨Z510,Z3900,Z510,Z510⟩,Z1417,Z2265,(R u120 Z2909 120)⟩,⟨⟨(R u70 Z673 70),Z3976,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1733,(R u63 Z2388 63),Z3335⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3618,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z939,(R Z4075 u27 27),Z939,Z939⟩,(R u6 Z1915 6),(R Z2618 u59 59)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3784,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1142 71),(R (R Z2140 u44 44) u58 58),(R Z2776 u56 56)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3918,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R Z1506 u29 29),(R Z2301 u61 61),Z3097⟩,⟨⟨(R u32 Z755 32),Z3996,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1763,(R Z2432 u127 127),Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3653,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z978,Z4107,Z978,Z978⟩,Z1952,Z2651⟩,⟨⟨Z425,Z3820,Z425,Z425⟩,Z1269,Z2185,Z2804⟩,⟨⟨Z579,Z3936,Z579,Z579⟩,Z1640,Z2342,Z3178⟩,⟨⟨(R u1 Z804 1),Z4016,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1798,Z2475,Z3439⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3713,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1004,Z4127,Z1004,Z1004⟩,(R u71 Z1999 71),Z2681⟩,⟨⟨Z460,Z3862,Z460,Z460⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2222 u105 105) u123 123),(R u120 Z2888 120)⟩,⟨⟨(R u6 Z635 6),Z3957,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1701,Z2367,Z3302⟩,⟨⟨Z863,Z4036,Z863,Z863⟩,Z1826,(R u57 Z2503 57),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3560,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z898,Z4060,Z898,Z898⟩,(R Z1875 u5 5),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 Z311 71),Z3758,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1077 6),Z4156,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u57 Z2072 57),(R Z2722 u61 61)⟩,⟨⟨Z519,Z3904,Z519,Z519⟩,(R Z1424 u96 96),Z2269,(R u57 Z2927 57)⟩,⟨⟨(R u70 Z679 70),Z3982,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1743,(R u63 Z2396 63),Z3351⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3629,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z948,(R Z4081 u29 29),Z948,Z948⟩,(R u6 Z1923 6),Z2627⟩,⟨⟨(R u1 Z376 1),Z3791,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1155 71),Z2154,(R u120 Z2781 120)⟩,⟨⟨Z556,Z3922,Z556,Z556⟩,Z1525,Z2329,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z769,Z4000,Z769,Z769⟩,Z1773,Z2437,Z3413⟩⟩,⟨⟨⟨Z163,Z3660,Z163,Z163⟩,⟨Z985,Z4113,Z985,Z985⟩,(R u7 Z1967 7),Z2661⟩,⟨⟨Z437,Z3830,Z437,Z437⟩,(R (R Z1291 u28 28) u58 58),(R (R Z2193 u44 44) u59 59),(R u63 Z2820 63)⟩,⟨⟨Z607,Z3943,Z607,Z607⟩,(R u1 Z1655 1),Z2348,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z814,Z4021,Z814,Z814⟩,Z1803,Z2482,Z3446⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3719,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1041,Z4133,Z1041,Z1041⟩,(R u71 Z2004 71),(R u120 Z2685 120)⟩,⟨⟨Z469,Z3868,Z469,Z469⟩,(R (R (R Z1371 u89 89) u95 95) u123 123),Z2253,(R u120 Z2893 120)⟩,⟨⟨(R u6 Z644 6),Z3961,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1710,Z2372,Z3317⟩,⟨⟨Z871,Z4040,Z871,Z871⟩,Z1830,Z2545,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3568,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z925,(R Z4066 u27 27),Z925,Z925⟩,Z1889,(R Z2593 u122 122)⟩,⟨⟨Z315,Z3763,Z315,Z315⟩,(R u70 Z1095 70),(R u57 Z2080 57),Z2753⟩,⟨⟨Z525,Z3908,Z525,Z525⟩,Z1481,Z2274,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z721 71),(R Z3986 u27 27),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1748,Z2410,Z3373⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3637,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z954,(R Z4085 u29 29),Z954,Z954⟩,(R u70 Z1938 70),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u1 Z383 1),Z3803,(R u1 Z383 1),(R u1 Z383 1)⟩,(R (R Z1186 u23 23) u56 56),(R (R Z2164 u105 105) u122 122),Z2786⟩,⟨⟨Z563,Z3926,Z563,Z563⟩,(R Z1530 u96 96),Z2333,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R Z789 u96 96),Z4004,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1778,(R Z2459 u64 64),Z3424⟩⟩,⟨⟨⟨Z189,Z3689,Z189,Z189⟩,⟨Z990,Z4117,Z990,Z990⟩,(R u7 Z1974 7),(R Z2672 u56 56)⟩,⟨⟨Z446,Z3839,Z446,Z446⟩,Z1306,Z2201,(R u120 Z2835 120)⟩,⟨⟨Z613,Z3947,Z613,Z613⟩,(R u65 Z1673 65),Z2356,(R u125 Z3192 125)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4025,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1815,Z2486,Z3470⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3733,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1053 u69 69),Z4138,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z2022,Z2689⟩,⟨⟨Z478,Z3876,Z478,Z478⟩,Z1403,Z2257,(R u120 Z2897 120)⟩,⟨⟨(R u6 Z651 6),Z3965,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1720,Z2378,Z3321⟩,⟨⟨Z876,Z4045,Z876,Z876⟩,Z1846,Z2553,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z931,(R Z4070 u27 27),Z931,Z931⟩,(R Z1903 u69 69),Z2613⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3778,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1102 70),Z2122,Z2761⟩,⟨⟨Z532,(R Z3912 u29 29),Z532,Z532⟩,(R u32 Z1496 32),Z2287,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨(R Z735 u95 95),Z3992,(R Z735 u95 95),(R Z735 u95 95)⟩,Z1754,Z2419,Z3380⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3645,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z973 u28 28),Z4103,(R Z973 u28 28),(R Z973 u28 28)⟩,(R u70 Z1947 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u65 Z405 65),Z3811,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1210 u96 96),(R (R Z2168 u105 105) u122 122),(R u120 Z2793 120)⟩,⟨⟨Z575,Z3930,Z575,Z575⟩,(R u32 (R u31 Z1590 31) 32),Z2337,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R u1 Z795 1),Z4010,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1786,Z2464,Z3433⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3707,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1000,Z4123,Z1000,Z1000⟩,(R u71 Z1991 71),Z2677⟩,⟨⟨Z453,Z3858,Z453,Z453⟩,(R Z1316 u89 89),(R (R Z2217 u105 105) u123 123),Z2844⟩,⟨⟨(R Z627 u69 69),(R Z3951 u29 29),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1695,Z2360,(R Z3210 u122 122)⟩,⟨⟨Z854,Z4030,Z854,Z854⟩,Z1822,(R u57 Z2496 57),Z3489⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3742,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1057,Z4144,Z1057,Z1057⟩,(R u120 Z2045 120),Z2693⟩,⟨⟨Z503,Z3881,Z503,Z503⟩,Z1410,Z2261,(R u120 Z2904 120)⟩,⟨⟨(R u70 Z664 70),Z3970,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1725,Z2382,Z3327⟩,⟨⟨Z884,Z4051,Z884,Z884⟩,Z1850,(R Z2562 u58 58),Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3555,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z895,Z4056,Z895,Z895⟩,Z1866,Z2579⟩,⟨⟨(R u71 Z308 71),Z3754,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1073 6),Z4151,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z2059,Z2706⟩,⟨⟨Z512,Z3901,Z512,Z512⟩,Z1421,Z2266,(R u120 Z2910 120)⟩,⟨⟨(R u70 Z674 70),Z3979,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1736,(R u63 Z2390 63),Z3337⟩⟩,⟨⟨⟨Z35,Z3619,Z35,Z35⟩,⟨Z942,(R Z4078 u29 29),Z942,Z942⟩,(R u6 Z1918 6),(R Z2619 u59 59)⟩,⟨⟨Z368,Z3786,Z368,Z368⟩,(R u71 Z1146 71),(R (R Z2141 u44 44) u58 58),(R Z2777 u56 56)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3919,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1512,(R Z2302 u61 61),Z3098⟩,⟨⟨(R u32 Z758 32),Z3997,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1768,(R Z2433 u127 127),Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3654,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z979,Z4108,Z979,Z979⟩,Z1958,Z2655⟩,⟨⟨Z431,Z3823,Z431,Z431⟩,Z1274,Z2188,Z2806⟩,⟨⟨Z580,Z3939,Z580,Z580⟩,(R u1 Z1644 1),Z2343,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z806 1),(R Z4017 u27 27),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1799,Z2477,Z3441⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3715,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R (R (R Z1025 u5 5) u23 23) u29 29),Z4129,(R (R (R Z1025 u5 5) u23 23) u29 29),(R (R (R Z1025 u5 5) u23 23) u29 29)⟩,(R u71 Z2000 71),Z2682⟩,⟨⟨Z463,Z3863,Z463,Z463⟩,(R Z1321 u122 122),Z2250,(R u120 Z2889 120)⟩,⟨⟨(R u6 Z638 6),Z3958,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1704,Z2368,(R u120 Z3304 120)⟩,⟨⟨Z866,Z4037,Z866,Z866⟩,Z1827,(R u57 Z2505 57),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3563,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z902,Z4061,Z902,Z902⟩,(R Z1876 u5 5),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 Z312 71),Z3759,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1086 70),Z4159,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u57 Z2074 57),(R Z2725 u61 61)⟩,⟨⟨Z521,Z3905,Z521,Z521⟩,(R Z1426 u96 96),Z2271,(R u57 Z2928 57)⟩,⟨⟨Z682,Z3983,Z682,Z682⟩,Z1744,(R u63 Z2399 63),Z3352⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3632,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z950,(R Z4082 u29 29),Z950,Z950⟩,(R u6 Z1924 6),Z2630⟩,⟨⟨(R u1 Z377 1),Z3792,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1158 u95 95),Z2156,(R u120 Z2782 120)⟩,⟨⟨Z557,Z3923,Z557,Z557⟩,Z1526,Z2330,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z772,Z4001,Z772,Z772⟩,Z1774,Z2450,Z3415⟩⟩,⟨⟨⟨Z164,Z3661,Z164,Z164⟩,⟨Z986,Z4114,Z986,Z986⟩,(R u7 Z1968 7),Z2662⟩,⟨⟨Z440,Z3833,Z440,Z440⟩,(R (R Z1292 u28 28) u58 58),(R (R Z2194 u44 44) u59 59),(R u63 Z2823 63)⟩,⟨⟨Z609,Z3944,Z609,Z609⟩,(R u1 Z1656 1),Z2351,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u65 Z821 65),Z4022,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1805,Z2483,Z3456⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3721,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1043,Z4134,Z1043,Z1043⟩,Z2005,(R u120 Z2686 120)⟩,⟨⟨Z472,Z3873,Z472,Z472⟩,(R (R Z1372 u89 89) u123 123),Z2254,(R u120 Z2894 120)⟩,⟨⟨(R u6 Z647 6),Z3962,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1715,Z2374,Z3318⟩,⟨⟨Z872,Z4041,Z872,Z872⟩,Z1836,Z2547,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3569,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,(R Z4067 u27 27),Z926,Z926⟩,(R Z1900 u69 69),Z2594⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3764,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1097 70),(R u57 Z2081 57),Z2758⟩,⟨⟨Z526,(R Z3909 u27 27),Z526,Z526⟩,(R u32 Z1492 32),Z2275,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z723 71),(R Z3987 u29 29),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1749,Z2412,Z3375⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3641,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z957,(R Z4087 u29 29),Z957,Z957⟩,(R u70 Z1940 70),(R Z2643 u113 113)⟩,⟨⟨(R u1 Z385 1),Z3805,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u120 Z1193 120),(R Z2165 u105 105),(R u120 Z2790 120)⟩,⟨⟨Z565,Z3927,Z565,Z565⟩,(R Z1531 u96 96),Z2334,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R Z790 u96 96),Z4005,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1780,(R (R Z2460 u44 44) u64 64),Z3425⟩⟩,⟨⟨⟨Z190,Z3690,Z190,Z190⟩,⟨Z994,Z4118,Z994,Z994⟩,(R u7 Z1976 7),(R u120 Z2674 120)⟩,⟨⟨Z448,Z3840,Z448,Z448⟩,Z1307,Z2203,(R u120 Z2836 120)⟩,⟨⟨Z618,Z3948,Z618,Z618⟩,(R u65 Z1679 65),Z2357,(R u125 Z3193 125)⟩,⟨⟨Z845,Z4026,Z845,Z845⟩,Z1818,Z2487,Z3472⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3735,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1054 u69 69),Z4140,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z2034 u56 56),(R u120 Z2690 120)⟩,⟨⟨(R (R Z495 u15 15) u27 27),Z3877,(R (R Z495 u15 15) u27 27),(R (R Z495 u15 15) u27 27)⟩,Z1404,Z2258,(R u120 Z2899 120)⟩,⟨⟨(R u6 Z653 6),Z3967,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1721,Z2379,Z3322⟩,⟨⟨Z878,Z4046,Z878,Z878⟩,Z1847,Z2554,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3615,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z933,(R Z4071 u27 27),Z933,Z933⟩,(R Z1904 u69 69),(R Z2615 u59 59)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3780,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1103 70),Z2126,Z2762⟩,⟨⟨Z538,Z3915,Z538,Z538⟩,(R u32 Z1497 32),Z2291,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z739,Z3993,Z739,Z739⟩,Z1757,Z2421,Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3647,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z975 u28 28),Z4104,(R Z975 u28 28),(R Z975 u28 28)⟩,(R u70 Z1949 70),Z2647⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3813,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 Z1225 57),(R Z2169 u122 122),(R u120 Z2794 120)⟩,⟨⟨Z576,Z3933,Z576,Z576⟩,(R u32 (R u31 Z1595 31) 32),Z2339,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u1 Z798 1),Z4011,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1789,Z2469,Z3434⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3708,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1001,Z4124,Z1001,Z1001⟩,(R u71 Z1993 71),(R u120 Z2678 120)⟩,⟨⟨Z454,Z3859,Z454,Z454⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2219 u105 105) u123 123),Z2845⟩,⟨⟨(R Z628 u69 69),(R Z3952 u29 29),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1696,Z2361,(R u63 (R u31 Z3231 31) 63)⟩,⟨⟨Z856,Z4032,Z856,Z856⟩,(R Z1823 u44 44),(R u57 Z2497 57),Z3491⟩⟩,⟨⟨⟨(R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23),Z3743,(R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23),(R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23)⟩,⟨(R u6 Z1060 6),Z4145,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z2048,Z2697⟩,⟨⟨Z504,Z3895,Z504,Z504⟩,Z1411,Z2262,(R u120 Z2906 120)⟩,⟨⟨(R u70 Z667 70),Z3973,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1727,Z2383,Z3328⟩,⟨⟨Z886,Z4052,Z886,Z886⟩,Z1851,(R Z2563 u58 58),Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3557,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z896,Z4057,Z896,Z896⟩,Z1869,Z2583⟩,⟨⟨(R u71 Z309 71),Z3756,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1074 6),Z4153,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u57 Z2067 57),Z2712⟩,⟨⟨Z513,Z3902,Z513,Z513⟩,(R Z1422 u96 96),Z2267,(R u120 Z2911 120)⟩,⟨⟨(R u70 Z676 70),Z3980,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1741,Z2393,Z3339⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3620,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z945,(R Z4079 u29 29),Z945,Z945⟩,(R u6 Z1920 6),(R Z2620 u59 59)⟩,⟨⟨(R u1 Z370 1),Z3787,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1148 71),(R Z2142 u58 58),(R Z2779 u56 56)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3920,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1513,(R u125 Z2305 125),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z761 u15 15),Z3998,(R Z761 u15 15),(R Z761 u15 15)⟩,Z1769,(R Z2434 u127 127),Z3390⟩⟩,⟨⟨⟨Z161,Z3656,Z161,Z161⟩,⟨Z980,Z4110,Z980,Z980⟩,(R u7 Z1962 7),Z2656⟩,⟨⟨Z433,Z3824,Z433,Z433⟩,Z1275,(R (R Z2191 u44 44) u59 59),(R u63 Z2817 63)⟩,⟨⟨Z587,Z3940,Z587,Z587⟩,(R u1 Z1647 1),Z2345,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z808 1),(R Z4018 u29 29),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1800,Z2478,Z3443⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3716,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1032,Z4130,Z1032,Z1032⟩,(R u71 Z2002 71),Z2683⟩,⟨⟨Z466,Z3864,Z466,Z466⟩,Z1356,Z2251,(R u120 Z2890 120)⟩,⟨⟨(R u6 Z641 6),Z3959,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1705,Z2369,(R u120 Z3307 120)⟩,⟨⟨Z868,Z4038,Z868,Z868⟩,Z1828,(R u57 Z2506 57),Z3505⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3564,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z919 u23 23) u27 27),(R (R Z4063 u27 27) u29 29),(R (R Z919 u23 23) u27 27),(R (R Z919 u23 23) u27 27)⟩,Z1880,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 Z313 71),Z3760,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1089 70),Z4160,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u57 Z2076 57),(R Z2726 u61 61)⟩,⟨⟨Z522,Z3906,Z522,Z522⟩,(R Z1427 u96 96),Z2272,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z714 71),Z3984,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1745,(R Z2404 u15 15),Z3353⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3633,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z951,(R Z4083 u29 29),Z951,Z951⟩,(R u6 Z1925 6),Z2639⟩,⟨⟨(R u1 Z379 1),Z3793,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1163,Z2158,(R u120 Z2783 120)⟩,⟨⟨Z559,Z3924,Z559,Z559⟩,(R Z1528 u96 96),Z2331,(R Z3103 u123 123)⟩,⟨⟨Z778,Z4002,Z778,Z778⟩,Z1775,(R (R Z2456 u44 44) u64 64),Z3417⟩⟩,⟨⟨⟨Z187,Z3663,Z187,Z187⟩,⟨Z988,Z4115,Z988,Z988⟩,(R u7 Z1971 7),Z2663⟩,⟨⟨Z442,Z3835,Z442,Z442⟩,(R (R Z1293 u28 28) u58 58),(R (R Z2195 u44 44) u59 59),(R (R Z2829 u23 23) u56 56)⟩,⟨⟨Z610,Z3945,Z610,Z610⟩,Z1661,Z2353,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u65 Z824 65),Z4023,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1811,Z2484,Z3458⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3722,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1048,Z4135,Z1048,Z1048⟩,Z2011,Z2687⟩,⟨⟨Z473,Z3874,Z473,Z473⟩,(R (R Z1373 u95 95) u123 123),Z2255,(R u120 Z2895 120)⟩,⟨⟨(R u6 Z648 6),Z3963,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1716,Z2376,Z3319⟩,⟨⟨Z873,Z4042,Z873,Z873⟩,Z1837,Z2548,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3570,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z928,(R Z4068 u27 27),Z928,Z928⟩,(R Z1901 u69 69),Z2600⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3775,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1099 70),(R u57 Z2083 57),Z2759⟩,⟨⟨Z527,(R Z3910 u27 27),Z527,Z527⟩,(R u32 Z1493 32),Z2276,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z727 71),(R Z3988 u29 29),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1751,Z2413,Z3376⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3642,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z963,(R Z4088 u29 29),Z963,Z963⟩,(R u70 Z1944 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u65 Z396 65),Z3806,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u120 Z1196 120),(R (R Z2166 u105 105) u122 122),(R u120 Z2791 120)⟩,⟨⟨Z569,Z3928,Z569,Z569⟩,(R Z1533 u96 96),Z2335,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R Z791 u96 96),Z4006,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1783,(R (R Z2461 u44 44) u64 64),Z3427⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3692,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z998,Z4120,Z998,Z998⟩,(R u7 Z1977 7),Z2675⟩,⟨⟨Z450,Z3841,Z450,Z450⟩,Z1309,Z2205,(R u120 Z2838 120)⟩,⟨⟨Z619,(R Z3949 u27 27),Z619,Z619⟩,(R (R Z1687 u105 105) u113 113),Z2358,(R u125 Z3194 125)⟩,⟨⟨Z847,Z4027,Z847,Z847⟩,(R Z1820 u44 44),(R u57 Z2490 57),Z3475⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3737,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1055 u69 69),Z4141,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z2035 u56 56),(R u120 Z2691 120)⟩,⟨⟨(R (R Z500 u15 15) u27 27),Z3878,(R (R Z500 u15 15) u27 27),(R (R Z500 u15 15) u27 27)⟩,Z1405,Z2259,(R u120 Z2902 120)⟩,⟨⟨Z656,Z3968,Z656,Z656⟩,Z1722,Z2380,Z3323⟩,⟨⟨Z880,(R Z4048 u27 27),Z880,Z880⟩,Z1848,Z2557,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3616,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,(R Z4072 u27 27),Z935,Z935⟩,Z1905,(R Z2616 u59 59)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3782,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1105,Z2135,Z2770⟩,⟨⟨(R Z548 u28 28),Z3916,(R Z548 u28 28),(R Z548 u28 28)⟩,Z1499,(R Z2297 u61 61),Z3095⟩,⟨⟨(R u32 Z751 32),Z3994,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1758,(R Z2429 u127 127),Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3651,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z976 u28 28),Z4105,(R Z976 u28 28),(R Z976 u28 28)⟩,(R u70 Z1950 70),Z2649⟩,⟨⟨Z421,Z3816,Z421,Z421⟩,(R u57 Z1226 57),Z2170,Z2796⟩,⟨⟨Z577,Z3934,Z577,Z577⟩,(R u32 Z1601 32),Z2340,(R (R u125 Z3155 125) u127 127)⟩,⟨⟨(R u1 Z800 1),Z4012,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1794,Z2472,Z3436⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3710,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1002,Z4125,Z1002,Z1002⟩,(R u71 Z1994 71),(R u120 Z2679 120)⟩,⟨⟨Z457,Z3860,Z457,Z457⟩,(R (R Z1318 u89 89) u122 122),(R (R Z2220 u105 105) u123 123),(R Z2858 u127 127)⟩,⟨⟨(R Z631 u69 69),Z3955,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1698,Z2362,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z858,(R Z4033 u27 27),Z858,Z858⟩,(R Z1824 u44 44),(R u57 Z2499 57),Z3495⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3745,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1067 6),Z4147,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u120 Z2049 120),Z2700⟩,⟨⟨Z506,Z3897,Z506,Z506⟩,Z1415,Z2263,(R u120 Z2907 120)⟩,⟨⟨(R u70 Z668 70),Z3974,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1730,(R u63 Z2385 63),Z3331⟩,⟨⟨Z889,Z4053,Z889,Z889⟩,Z1852,(R Z2565 u58 58),Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3559,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,Z4058,Z897,Z897⟩,(R Z1874 u5 5),Z2586⟩,⟨⟨(R u71 Z310 71),Z3757,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1076 6),Z4155,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u57 Z2070 57),(R Z2721 u61 61)⟩,⟨⟨Z516,Z3903,Z516,Z516⟩,(R Z1423 u96 96),Z2268,(R u57 Z2926 57)⟩,⟨⟨(R u70 Z677 70),Z3981,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1742,(R u63 Z2394 63),Z3341⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3621,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z947,(R Z4080 u29 29),Z947,Z947⟩,(R u6 Z1921 6),Z2626⟩,⟨⟨(R u1 Z373 1),Z3789,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1152 71),(R (R Z2143 u44 44) u58 58),(R u120 Z2780 120)⟩,⟨⟨Z554,Z3921,Z554,Z554⟩,Z1514,(R Z2324 u105 105),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z766,Z3999,Z766,Z766⟩,Z1772,Z2435,Z3412⟩⟩,⟨⟨⟨Z162,Z3658,Z162,Z162⟩,⟨Z981,Z4111,Z981,Z981⟩,(R u7 Z1965 7),Z2657⟩,⟨⟨Z434,Z3825,Z434,Z434⟩,Z1277,(R Z2192 u44 44),Z2818⟩,⟨⟨(R (R (R Z601 u5 5) u15 15) u29 29),Z3942,(R (R (R Z601 u5 5) u15 15) u29 29),(R (R (R Z601 u5 5) u15 15) u29 29)⟩,(R u1 Z1653 1),Z2346,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z809 1),Z4020,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1802,Z2479,Z3445⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3718,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1035,Z4132,Z1035,Z1035⟩,(R u71 Z2003 71),(R u120 Z2684 120)⟩,⟨⟨Z468,Z3866,Z468,Z468⟩,(R (R (R Z1370 u89 89) u95 95) u123 123),Z2252,(R u120 Z2891 120)⟩,⟨⟨(R u6 Z642 6),Z3960,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1707,Z2371,(R (R Z3313 u96 96) u127 127)⟩,⟨⟨Z870,Z4039,Z870,Z870⟩,Z1829,Z2541,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z924 u23 23) u27 27),(R Z4065 u27 27),(R (R Z924 u23 23) u27 27),(R (R Z924 u23 23) u27 27)⟩,Z1883,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3762,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1091 70),Z4165,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u57 Z2078 57),(R Z2749 u113 113)⟩,⟨⟨Z524,Z3907,Z524,Z524⟩,(R (R Z1475 u89 89) u95 95),Z2273,Z3052⟩,⟨⟨(R u71 Z717 71),(R Z3985 u27 27),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1746,Z2409,Z3372⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3635,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z952,(R Z4084 u29 29),Z952,Z952⟩,(R u70 Z1935 70),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u1 Z382 1),Z3801,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u32 Z1174 32),Z2161,Z2785⟩,⟨⟨Z560,Z3925,Z560,Z560⟩,(R Z1529 u96 96),Z2332,(R Z3104 u122 122)⟩,⟨⟨(R Z786 u96 96),Z4003,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1777,(R (R Z2458 u44 44) u64 64),Z3422⟩⟩,⟨⟨⟨Z188,Z3670,Z188,Z188⟩,⟨Z989,Z4116,Z989,Z989⟩,(R u7 Z1973 7),Z2667⟩,⟨⟨Z443,Z3837,Z443,Z443⟩,(R (R Z1295 u28 28) u58 58),(R Z2196 u59 59),(R u120 Z2833 120)⟩,⟨⟨Z612,Z3946,Z612,Z612⟩,(R u65 Z1670 65),Z2355,(R u125 Z3187 125)⟩,⟨⟨(R u65 Z830 65),Z4024,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1812,Z2485,Z3469⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3724,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1051 u69 69),Z4137,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z2016,Z2688⟩,⟨⟨Z474,Z3875,Z474,Z474⟩,(R (R (R Z1374 u89 89) u95 95) u123 123),Z2256,(R u120 Z2896 120)⟩,⟨⟨(R u6 Z650 6),Z3964,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1718,Z2377,Z3320⟩,⟨⟨Z875,Z4043,Z875,Z875⟩,Z1839,Z2551,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3602,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z929,(R Z4069 u27 27),Z929,Z929⟩,(R Z1902 u69 69),Z2606⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3776,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1100 70),Z2117,Z2760⟩,⟨⟨Z529,(R Z3911 u29 29),Z529,Z529⟩,(R u32 Z1494 32),Z2278,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R u71 Z730 71),Z3991,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1752,Z2415,Z3378⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3644,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z972 u28 28),Z4102,(R Z972 u28 28),(R Z972 u28 28)⟩,(R u70 Z1946 70),(R Z2645 u123 123)⟩,⟨⟨(R u65 Z399 65),Z3810,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u120 Z1202 120),(R (R Z2167 u105 105) u122 122),(R u120 Z2792 120)⟩,⟨⟨Z574,Z3929,Z574,Z574⟩,(R u32 (R u31 Z1589 31) 32),Z2336,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z792,Z4009,Z792,Z792⟩,Z1784,Z2463,Z3432⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3696,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z999,Z4121,Z999,Z999⟩,(R u7 Z1978 7),Z2676⟩,⟨⟨Z451,Z3854,Z451,Z451⟩,Z1312,Z2214,(R u120 Z2839 120)⟩,⟨⟨Z622,(R Z3950 u27 27),Z622,Z622⟩,Z1693,Z2359,Z3198⟩,⟨⟨Z849,Z4029,Z849,Z849⟩,(R Z1821 u44 44),(R u57 Z2493 57),Z3481⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3739,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1056 u69 69),Z4142,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u120 Z2043 120),(R u120 Z2692 120)⟩,⟨⟨Z501,Z3879,Z501,Z501⟩,Z1409,Z2260,(R u120 Z2903 120)⟩,⟨⟨(R u70 Z661 70),Z3969,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1724,Z2381,Z3324⟩,⟨⟨Z882,(R Z4049 u29 29),Z882,Z882⟩,Z1849,Z2560,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3617,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z937,(R Z4074 u27 27),Z937,Z937⟩,(R u6 Z1912 6),Z2617⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3783,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1139 71),(R (R Z2138 u44 44) u58 58),Z2771⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3917,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1500,(R Z2299 u61 61),Z3096⟩,⟨⟨Z752,Z3995,Z752,Z752⟩,Z1760,(R Z2431 u127 127),Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3652,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z977 u28 28),Z4106,(R Z977 u28 28),(R Z977 u28 28)⟩,(R u70 Z1951 70),Z2650⟩,⟨⟨Z424,Z3817,Z424,Z424⟩,(R (R Z1237 u27 27) u29 29),Z2181,Z2797⟩,⟨⟨Z578,Z3935,Z578,Z578⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2341,Z3158⟩,⟨⟨(R u1 Z802 1),Z4015,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1795,Z2473,Z3437⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3712,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1003,Z4126,Z1003,Z1003⟩,(R u71 Z1997 71),(R u120 Z2680 120)⟩,⟨⟨Z459,Z3861,Z459,Z459⟩,(R (R Z1319 u89 89) u122 122),(R Z2221 u123 123),(R u120 Z2887 120)⟩,⟨⟨Z633,Z3956,Z633,Z633⟩,Z1699,Z2366,(R u120 Z3301 120)⟩,⟨⟨Z860,(R Z4034 u29 29),Z860,Z860⟩,(R Z1825 u44 44),(R u57 Z2502 57),Z3498⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3746,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1069 6),Z4148,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u120 Z2051 120),Z2701⟩,⟨⟨Z507,Z3899,Z507,Z507⟩,Z1416,Z2264,(R u120 Z2908 120)⟩,⟨⟨(R u70 Z670 70),Z3975,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1731,Z2387,Z3333⟩,⟨⟨Z892,Z4054,Z892,Z892⟩,Z1860,(R Z2566 u58 58),Z3550⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458733 ok2458733)
