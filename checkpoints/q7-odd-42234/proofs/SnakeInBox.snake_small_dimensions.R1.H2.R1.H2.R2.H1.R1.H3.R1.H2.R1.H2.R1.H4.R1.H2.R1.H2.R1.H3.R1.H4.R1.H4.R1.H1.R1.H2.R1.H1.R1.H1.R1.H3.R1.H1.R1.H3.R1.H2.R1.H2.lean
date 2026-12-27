import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2458782 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 69826438225983) (lf 155653) (lf 155653)) (node (lf 99517145063587) (lf 1105937) (lf 99517145063587) (lf 99517145063587)) (lf 33539064504365) (lf 139103053717661)) (node (node (lf 1302673) (lf 3211543) (lf 1302673) (lf 1302673)) (node (lf 8560118005452542083208) (lf 119856968712216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6644342851) (lf 1044961022799544484)) (node (node (lf 100615582834835) (lf 3547567) (lf 100615582834835) (lf 100615582834835)) (node (lf 8781505959783715651750) (lf 125358956118106) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129207314800843) (lf 13355938164705535475786)) (node (node (lf 14832345237) (lf 3391859) (lf 14832345237) (lf 14832345237)) (lf 9076653869361651925142) (lf 120960574963860) (lf 140203773485231))) (node (node (node (lf 1089541) (lf 70927023841401) (lf 1089541) (lf 1089541)) (node (lf 56627600613411) (lf 14630469639) (lf 56627600613411) (lf 56627600613411)) (lf 139100906021021) (lf 140202699612367)) (node (node (lf 1204243) (lf 3227941) (lf 1204243) (lf 1204243)) (node (lf 129205167055019) (lf 136350717116456) (lf 129205167055019) (lf 129205167055019)) (lf 11953940561512599404548) (lf 127008828350631)) (node (node (lf 101715094462601) (lf 3375445) (lf 101715094462601) (lf 101715094462601)) (node (lf 3691405331) (lf 138554169589866) (lf 3691405331) (lf 3691405331)) (lf 15906611405) (lf 59930565189677)) (node (node (lf 10805829783) (lf 3391869) (lf 10805829783) (lf 10805829783)) (lf 8120639541) (lf 8120868889) (lf 140753462198448))) (node (node (node (lf 1368199) (lf 3219847) (lf 1368199) (lf 1368199)) (node (lf 100617059360931) (lf 11274616849) (lf 100617059360931) (lf 100617059360931)) (lf 8523341855) (lf 6778806307)) (node (node (lf 14161240211) (lf 3178801) (lf 14161240211) (lf 14161240211)) (node (lf 11879686315) (lf 12214517814) (lf 11879686315) (lf 11879686315)) (lf 12027664488512300269574) (lf 1621361843598311464)) (node (node (lf 10404368998033204142098) (lf 3342685) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33538661834789) (lf 1728595) (lf 139104127639725)) (node (node (lf 10805813401) (lf 1106053) (lf 10805813401) (lf 10805813401)) (lf 136901614182553) (lf 122610245066907) (lf 16712130743))) (node (node (node (lf 1679505) (lf 3195149) (lf 1679505) (lf 1679505)) (node (lf 57727649128485) (lf 15435874321) (lf 57727649128485) (lf 57727649128485)) (lf 1144019321196298414) (lf 1876069)) (node (node (lf 99516339658901) (lf 3359031) (lf 99516339658901) (lf 99516339658901)) (node (lf 3154468903) (lf 139650460008506) (lf 3154468903) (lf 3154468903)) (lf 1663051) (lf 136904835899561)) (node (node (lf 6241361947) (lf 3211625) (lf 6241361947) (lf 6241361947)) (lf 34638307680295) (lf 1744981) (lf 69826438291503)) (node (node (lf 12013854883) (lf 704517) (lf 12013854883) (lf 12013854883)) (lf 105016045559963) (lf 12839492372788570325020) (lf 140754200363192)))) (node (node (node (node (lf 548899) (lf 14093889002892771967038) (lf 548899) (lf 548899)) (node (lf 125906229436579) (lf 11274616839) (lf 125906229436579) (lf 125906229436579)) (lf 68723570860061) (lf 69825364451415)) (node (node (lf 1433735) (lf 3195163) (lf 1433735) (lf 1433735)) (node (lf 58827831877675) (lf 136349643374616) (lf 58827831877675) (lf 58827831877675)) (lf 13356277955) (lf 61029942616163)) (node (node (lf 819742003801809030) (lf 3490115) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 11215841098488869093392) (lf 138553095848026) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1053962173398212802) (lf 130307900137643)) (node (node (lf 2214846491) (lf 3539315) (lf 2214846491) (lf 2214846491)) (lf 1515577) (lf 6376054867) (lf 16040960233))) (node (node (node (lf 565253) (lf 17249067261) (lf 565253) (lf 565253)) (node (lf 56628003266595) (lf 15435874311) (lf 56628003266595) (lf 56628003266595)) (lf 1135011022429913260) (lf 17248805025)) (node (node (lf 5570207763) (lf 3227943) (lf 5570207763) (lf 5570207763)) (node (lf 1053944579064430763) (lf 102266661453876) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 117111747289283) (lf 9076870068535266394310)) (node (node (lf 101715631349897) (lf 3359063) (lf 101715631349897) (lf 101715631349897)) (node (lf 12282405043) (lf 139654889193596) (lf 12282405043) (lf 12282405043)) (lf 6375989323) (lf 68726792429613)) (node (node (lf 12819095707) (lf 3506557) (lf 12819095707) (lf 12819095707)) (lf 8120639529) (lf 51133398278219) (lf 811059))) (node (node (node (lf 9740061023700435124228) (lf 3326211) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 6715398561535624495238) (lf 12214255633) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823216705583) (lf 7181459523)) (node (node (lf 46732801122323) (lf 3309873) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686309) (lf 128655075131446) (lf 11879686309) (lf 11879686309)) (lf 15503843527) (lf 15638257893)) (node (node (lf 102814874558611) (lf 3514795) (lf 102814874558611) (lf 102814874558611)) (lf 11363464596172608782356) (lf 5704933395) (lf 16980484301)) (node (node (lf 2885984291) (lf 10200743941) (lf 2885984291) (lf 2885984291)) (lf 1116994424628641944) (lf 999920078253801626) (lf 1144050661371723958))) (node (node (node (lf 1679517) (lf 3326221) (lf 1679517) (lf 1679517)) (node (lf 89464347826477860678565896) (lf 16643981329) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 4228358193) (lf 59930430971941)) (node (node (lf 6641530511650192507012) (lf 3506487) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468967) (lf 126458065109076) (lf 7449468967) (lf 7449468967)) (lf 58829979639883) (lf 1908905)) (node (node (lf 4093878293) (lf 3441003) (lf 4093878293) (lf 4093878293)) (lf 11437233557518980268054) (lf 51132995624981) (lf 17114718443)) (node (node (lf 8338730055520019054755) (lf 15301640197) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 105015911211163) (lf 14832853149) (lf 1711438235534458972)))) (node (node (node (node (lf 1597573) (lf 141304358756543) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 12214255623) (lf 125906229502117) (lf 125906229502117)) (lf 8389107757) (lf 69825364418639)) (node (node (lf 1695919) (lf 3522845) (lf 1695919) (lf 1695919)) (node (lf 10994736874783114616866) (lf 100066832859176) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13624729795) (lf 61029808365607)) (node (node (lf 18143619768329) (lf 3342661) (lf 18143619768329) (lf 18143619768329)) (node (lf 797232803100295312) (lf 136354743648356) (lf 797232803100295312) (lf 797232803100295312)) (lf 6241755205) (lf 1071986469458690250)) (node (node (lf 2080595991) (lf 3424633) (lf 2080595991) (lf 2080595991)) (lf 66524279136309) (lf 52232641470535) (lf 16040927409))) (node (node (node (lf 1613957) (lf 2105599) (lf 1613957) (lf 1613957)) (node (lf 88859811084653856798556166) (lf 16643981319) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1564735) (lf 140752388325536)) (node (node (lf 5570256915) (lf 3457321) (lf 5570256915) (lf 5570256915)) (node (lf 7315234859) (lf 125356405981236) (lf 7315234859) (lf 7315234859)) (lf 15369609413) (lf 9076870068535266164902)) (node (node (lf 828750302635278472) (lf 3490135) (lf 828750302635278472) (lf 828750302635278472)) (lf 12550856883) (lf 7449862223) (lf 15906726117)) (node (node (lf 14966841503) (lf 3408255) (lf 14966841503) (lf 14966841503)) (lf 101717107974297) (lf 12765570287955625001034) (lf 2023635))) (node (node (node (lf 368657) (lf 3482023) (lf 368657) (lf 368657)) (node (lf 8486322024707295297670) (lf 14227767313) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 105015911309487) (lf 15369789635)) (node (node (lf 83417800140907063963435012) (lf 3277107) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906218149) (lf 116560715481146) (lf 15906218149) (lf 15906218149)) (lf 13356277897) (lf 15638257833)) (node (node (lf 120407194820755) (lf 3457381) (lf 120407194820755) (lf 120407194820755)) (lf 103916265447589) (lf 6107586627) (lf 9298226494919463764140)) (node (node (lf 3422871587) (lf 12080021509) (lf 3422871587) (lf 3422871587)) (lf 34638710399019) (lf 51133398294605) (lf 1693423836756508728))) (node (node (node (lf 385041) (lf 3260687) (lf 385041) (lf 385041)) (node (lf 101716168335497) (lf 17046683665) (lf 101716168335497) (lf 101716168335497)) (lf 11806492702015303909408) (lf 13134550210374361710628)) (node (node (lf 47830836387863) (lf 3440955) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819243183) (lf 139652204838996) (lf 12819243183) (lf 12819243183)) (lf 12175328519692063703115) (lf 61030211084363)) (node (node (lf 10805813403) (lf 3309933) (lf 10805813403) (lf 10805813403)) (lf 105015777091735) (lf 5704818709) (lf 16040911055)) (node (node (lf 55528894275619) (lf 15704342533) (lf 55528894275619) (lf 55528894275619)) (lf 855787295844155546) (lf 139103053766861) (lf 14020102025498287898684)))) (node (node (node (node (lf 1335443) (lf 1153061708849987774) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 14227767303) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 103916399665325) (lf 17114587355)) (node (node (lf 401425) (lf 3211553) (lf 401425) (lf 401425)) (node (lf 129204227498147) (lf 119858042454056) (lf 129204227498147) (lf 129204227498147)) (lf 55530505150531) (lf 13208337187768711561254)) (node (node (lf 3825410069) (lf 3162443) (lf 3825410069) (lf 3825410069)) (node (lf 3557187619) (lf 136354877866086) (lf 3557187619) (lf 3557187619)) (lf 14832738507) (lf 1071985919098699946)) (node (node (lf 6375596055) (lf 3539321) (lf 6375596055) (lf 6375596055)) (lf 66524279136297) (lf 12617996332616565440534) (lf 17248886961))) (node (node (node (lf 319495) (lf 2105593) (lf 319495) (lf 319495)) (node (lf 127004935774371) (lf 17046683655) (lf 127004935774371) (lf 127004935774371)) (lf 4228309039) (lf 1859683)) (node (node (lf 10403111059) (lf 3260715) (lf 10403111059) (lf 10403111059)) (node (lf 4094009381) (lf 138550545711156) (lf 4094009381) (lf 4094009381)) (lf 1630279) (lf 57731273498665)) (node (node (lf 50029859659795) (lf 3440987) (lf 50029859659795) (lf 50029859659795)) (lf 12550824083) (lf 14966972615) (lf 139104127639781)) (node (node (lf 2214830105) (lf 3539327) (lf 2214830105) (lf 2214830105)) (lf 136901614297241) (lf 12765570287405265141786) (lf 1728691))) (node (node (node (lf 630829) (lf 3178761) (lf 630829) (lf 630829)) (node (lf 57727112241189) (lf 14630469649) (lf 57727112241189) (lf 57727112241189)) (lf 140200551866527) (lf 15504007331)) (node (node (lf 117108257235091) (lf 3424565) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719403) (lf 126456320278586) (lf 3288719403) (lf 3288719403)) (lf 127556637982856) (lf 16712016101)) (node (node (lf 981871590655615122) (lf 3424615) (lf 981871590655615122) (lf 981871590655615122)) (lf 828761849185206420) (lf 14295916691) (lf 61030076833839)) (node (node (lf 11208532131) (lf 12482723845) (lf 11208532131) (lf 11208532131)) (lf 11584834534455803985946) (lf 68725718605853) (lf 140754200477928))) (node (node (node (lf 385055) (lf 3195157) (lf 385055) (lf 385055)) (node (lf 101716705222793) (lf 100065759117336) (lf 101716705222793) (lf 101716705222793)) (lf 1597507) (lf 128108474179749)) (node (node (lf 47832447049751) (lf 3375425) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040452267) (lf 15704342614) (lf 16040452267) (lf 16040452267)) (lf 129206375243971) (lf 59930564976683)) (node (node (lf 10805813397) (lf 3309935) (lf 10805813397) (lf 10805813397)) (lf 105015642742935) (lf 117112149942421) (lf 140203773485287)) (node (node (lf 55528894341157) (lf 16912449541) (lf 55528894341157) (lf 55528894341157)) (lf 4094124085) (lf 14832803997) (lf 140754468700348))))) (node (node (node (node (node (lf 286725) (lf 1720445434923434078) (lf 286725) (lf 286725)) (node (lf 125905424130211) (lf 1187975) (lf 125905424130211) (lf 125905424130211)) (lf 33539064504349) (lf 9298154428528259072156)) (node (node (lf 1433745) (lf 3277079) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123400) (lf 125354526933016) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5033746499) (lf 1062975421309026468)) (node (node (lf 100615985504407) (lf 3391811) (lf 100615985504407) (lf 100615985504407)) (node (lf 1450033) (lf 126458467762266) (lf 1450033) (lf 1450033)) (lf 129207314768067) (lf 13355938164705535475754)) (node (node (lf 14832607389) (lf 3424627) (lf 14832607389) (lf 14832607389)) (lf 9076626847213796245654) (lf 117112082825364) (lf 140203773452495))) (node (node (node (lf 73733) (lf 8658083965) (lf 73733) (lf 73733)) (node (lf 30239724216359) (lf 14630838362) (lf 30239724216359) (lf 30239724216359)) (lf 139100905971885) (lf 140202699612319)) (node (node (lf 1543675923) (lf 3260709) (lf 1543675923) (lf 1543675923)) (node (lf 129205167022243) (lf 138549740404776) (lf 129205167022243) (lf 129205167022243)) (lf 13758931139) (lf 135805726941383)) (node (node (lf 88520954912905) (lf 3391829) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959840803) (lf 139653681234026) (lf 3959840803) (lf 3959840803)) (lf 1062970472097464516) (lf 68726792478797)) (node (node (lf 12819112095) (lf 3416479) (lf 12819112095) (lf 12819112095)) (lf 66524279119913) (lf 189121772027928) (lf 140753462165680))) (node (node (node (lf 1630343) (lf 3227907) (lf 1630343) (lf 1630343)) (node (lf 127005338427555) (lf 11275477032) (lf 127005338427555) (lf 127005338427555)) (lf 34638576148527) (lf 7181492323)) (node (node (lf 7748434236364146507923) (lf 3211569) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11611234469) (lf 119858981978166) (lf 11611234469) (lf 11611234469)) (lf 12027736546106338197510) (lf 1621361843598295080)) (node (node (lf 87421711769747) (lf 3277151) (lf 87421711769747) (lf 87421711769747)) (lf 33538661834773) (lf 5839167571) (lf 16980484325)) (node (node (lf 725166411895472272) (lf 1187845) (lf 725166411895472272) (lf 725166411895472272)) (lf 833265998702641304) (lf 122610245001371) (lf 17114783975))) (node (node (node (lf 1286277) (lf 3244301) (lf 1286277) (lf 1286277)) (node (lf 89464347826477860678582308) (lf 15436226662) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1144019321196298398) (lf 59930430972003)) (node (node (lf 117108525703317) (lf 3408183) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243499) (lf 14227783764) (lf 4228243499) (lf 4228243499)) (lf 58829979623499) (lf 15638241449)) (node (node (lf 2214830101) (lf 3228009) (lf 2214830101) (lf 2214830101)) (lf 30239992635415) (lf 6241820755) (lf 13503516619794991923246)) (node (node (lf 15235080355) (lf 1089622) (lf 15235080355) (lf 15235080355)) (lf 103916399648939) (lf 14832853205) (lf 2072701)))) (node (node (node (node (lf 9518817198302440767492) (lf 1720444884026638398) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413531813) (lf 11275395112) (lf 99517413531813) (lf 99517413531813)) (lf 4094074925) (lf 52232909938719)) (node (node (lf 1695879) (lf 3244315) (lf 1695879) (lf 1695879)) (node (lf 58827831894059) (lf 138548666662936) (lf 58827831894059) (lf 58827831894059)) (lf 13624713411) (lf 57731273482279)) (node (node (lf 819742003734659206) (lf 3178821) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11879702701) (lf 139652607492186) (lf 11879702701) (lf 11879702701)) (lf 5167996997) (lf 131407411962059)) (node (node (lf 2214846487) (lf 3252619) (lf 2214846487) (lf 2214846487)) (lf 3825655861) (lf 6376054855) (lf 17248936173))) (node (node (node (lf 1122437) (lf 17249067261) (lf 1122437) (lf 1122437)) (node (lf 56628540137507) (lf 15436144742) (lf 56628540137507) (lf 56628540137507)) (lf 1135011022429913244) (lf 17248788641)) (node (node (lf 1812127763) (lf 3309863) (lf 1812127763) (lf 1812127763)) (node (lf 1053944579064422562) (lf 116560312827956) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125907840311491) (lf 9076870068535266394278)) (node (node (lf 720660063086346376) (lf 3408215) (lf 720660063086346376) (lf 720660063086346376)) (lf 12550840499) (lf 7449731147) (lf 13429720636300764741676)) (node (node (lf 14966579355) (lf 3539325) (lf 14966579355) (lf 14966579355)) (lf 8120639513) (lf 51133398278171) (lf 679987))) (node (node (node (lf 11342651529) (lf 3350935) (lf 11342651529) (lf 11342651529)) (node (lf 8486285992611741450374) (lf 12215001142) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 69823216705567) (lf 7181459491)) (node (node (lf 29139004497941) (lf 3162419) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685025453) (lf 136351656640566) (lf 12685025453) (lf 12685025453)) (lf 127007486173379) (lf 128108608659625)) (node (node (lf 120407060603027) (lf 3375461) (lf 120407060603027) (lf 120407060603027)) (lf 11363446580124630417428) (lf 6107619411) (lf 16980484269)) (node (node (lf 3422855203) (lf 10201636888) (lf 3422855203) (lf 3422855203)) (lf 1116994424494424216) (lf 990912328639266970) (lf 2039929))) (node (node (node (lf 1679533) (lf 3162383) (lf 1679533) (lf 1679533)) (node (lf 101716168335525) (lf 16644186232) (lf 101716168335525) (lf 101716168335525)) (lf 8657559613) (lf 59930162274341)) (node (node (lf 7822122132367603810436) (lf 3522871) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449600047) (lf 128657088397396) (lf 7449600047) (lf 7449600047)) (lf 58829979607107) (lf 16712016041)) (node (node (lf 6241361941) (lf 3457387) (lf 6241361941) (lf 6241361941)) (lf 11437260579666835849238) (lf 46734814781461) (lf 16040943823)) (node (node (lf 1351717) (lf 15301910628) (lf 1351717) (lf 1351717)) (lf 7010609527555859234970) (lf 121510733455565) (lf 1711438235534458940)))) (node (node (node (node (lf 1204359) (lf 140204310388927) (lf 1204359) (lf 1204359)) (node (lf 6641602578041397330052) (lf 12214919222) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8389107741) (lf 69825364418591)) (node (node (lf 927837191354318982) (lf 3490079) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082665643) (lf 102265856147496) (lf 102816082665643) (lf 102816082665643)) (lf 15235342531) (lf 61029808136231)) (node (node (lf 2214797335) (lf 3211591) (lf 2214797335) (lf 2214797335)) (node (lf 1466419) (lf 138553766936676) (lf 1466419) (lf 1466419)) (lf 7315497029) (lf 1071986469458690218)) (node (node (lf 4228112411) (lf 3449251) (lf 4228112411) (lf 4228112411)) (lf 3825655849) (lf 52232641470487) (lf 17248936113))) (node (node (node (lf 1105927) (lf 17249050873) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 16644104312) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 4228341815) (lf 140752388325536)) (node (node (lf 10134659219) (lf 3522857) (lf 10134659219) (lf 10134659219)) (node (lf 3288703013) (lf 126455917625396) (lf 3288703013) (lf 3288703013)) (lf 15369674949) (lf 9076870067985174806694)) (node (node (lf 828750302635262088) (lf 3178841) (lf 828750302635262088) (lf 828750302635262088)) (lf 12282388643) (lf 13893198023) (lf 16980484331)) (node (node (lf 8191210140627843104918) (lf 3441023) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614297269) (lf 12765570287955625000986) (lf 2023603))) (node (node (node (lf 630801) (lf 3514795) (lf 630801) (lf 630801)) (node (lf 1384489) (lf 14228267092) (lf 1384489) (lf 1384489)) (lf 105015911309471) (lf 15369789603)) (node (node (lf 83418980732527781374738436) (lf 3309875) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906349229) (lf 12482953274) (lf 15906349229) (lf 15906349229)) (lf 15637979273) (lf 16712016103)) (node (node (lf 120409073901723) (lf 3539301) (lf 120409073901723) (lf 120409073901723)) (lf 103916265447573) (lf 6107586579) (lf 1957999)) (node (node (lf 6644097059) (lf 12080685108) (lf 6644097059) (lf 6644097059)) (lf 34638576115739) (lf 68725718605909) (lf 141303956300009))) (node (node (node (lf 647185) (lf 3293455) (lf 647185) (lf 647185)) (node (lf 101716705222821) (lf 17046839422) (lf 101716705222821) (lf 101716705222821)) (lf 11806492702015303843872) (lf 13134568224772871192612)) (node (node (lf 47832447000599) (lf 3506491) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040468655) (lf 14630469718) (lf 16040468655) (lf 16040468655)) (lf 120410416455883) (lf 61030211084331)) (node (node (lf 10537361557) (lf 3342701) (lf 10537361557) (lf 10537361557)) (lf 135802505339063) (lf 51132995510293) (lf 16040911023)) (node (node (lf 29140078370853) (lf 15704563818) (lf 29140078370853) (lf 29140078370853)) (lf 846779546229620890) (lf 139103053766813) (lf 141304224653501)))) (node (node (node (node (lf 1597587) (lf 1153061708313116862) (lf 1597587) (lf 1597587)) (node (lf 8412526040113757855876) (lf 14228185172) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 103916399665309) (lf 14967070879)) (node (node (lf 1187977) (lf 3277089) (lf 1187977) (lf 1187977)) (node (lf 129205167038635) (lf 125355600674856) (lf 129205167038635) (lf 129205167038635)) (lf 55531042021443) (lf 13208364209916567142438)) (node (node (lf 84626873552489231146975240) (lf 3195211) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3557187603) (lf 138553901154406) (lf 3557187603) (lf 3557187603)) (lf 15906480331) (lf 1941613)) (node (node (lf 6375858207) (lf 3187075) (lf 6375858207) (lf 6375858207)) (lf 66524279136281) (lf 8120885333) (lf 140753462198504))) (node (node (node (lf 581639) (lf 3162371) (lf 581639) (lf 581639)) (node (lf 100617059377319) (lf 17046757502) (lf 100617059377319) (lf 100617059377319)) (lf 4228309023) (lf 6913040483)) (node (node (lf 12013723795) (lf 3309867) (lf 12013723795) (lf 12013723795)) (node (lf 7315234853) (lf 139650057355316) (lf 7315234853) (lf 7315234853)) (lf 56630151012419) (lf 66527500754985)) (node (node (lf 50031738740763) (lf 3490139) (lf 50031738740763) (lf 50031738740763)) (lf 1482805) (lf 16040714439) (lf 130307900350669)) (node (node (lf 10625473221738958618640) (lf 57349) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 101716973658265) (lf 122610379350219) (lf 135255098540210))) (node (node (node (lf 9887797121271134814212) (lf 3211529) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663433) (lf 14630920282) (lf 26940786663433) (lf 26940786663433)) (lf 140200551833775) (lf 15772442819)) (node (node (lf 99516339626131) (lf 3473717) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719399) (lf 128655343566906) (lf 3288719399) (lf 3288719399)) (lf 127556637982856) (lf 1908965)) (node (node (lf 1286173) (lf 3457383) (lf 1286173) (lf 1286173)) (lf 846776247694688404) (lf 14698569923) (lf 69826438324303)) (node (node (lf 11476967587) (lf 12483338298) (lf 11476967587) (lf 11476967587)) (lf 11584825526706189451290) (lf 68725718556749) (lf 1153058410315186360))) (node (node (node (lf 647199) (lf 3227925) (lf 647199) (lf 647199)) (node (lf 128105521225897) (lf 102264782405656) (lf 128105521225897) (lf 128105521225897)) (lf 4765294659) (lf 130307497435301)) (node (node (lf 84022336846697872777953286) (lf 3408193) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819226791) (lf 16643981398) (lf 12819226791) (lf 12819226791)) (lf 129207314784459) (lf 61030076801099)) (node (node (lf 12684894365) (lf 3342703) (lf 12684894365) (lf 12684894365)) (lf 135802505322663) (lf 121510330671253) (lf 131407411994831)) (node (node (lf 88253503491431971867082756) (lf 16912523388) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4094124077) (lf 16980353229) (lf 1153060608667254972))))) (node (node (node (node (node (lf 286739) (lf 1720445434923434046) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 10200743943) (lf 99517413499043) (lf 99517413499043)) (lf 68723570860085) (lf 1826911)) (node (node (lf 1695889) (lf 3490073) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034107016) (lf 126454038577176) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5570617411) (lf 1062977070777794724)) (node (node (lf 100615985488019) (lf 3424579) (lf 100615985488019) (lf 100615985488019)) (node (lf 3288719401) (lf 128657491050586) (lf 3288719401) (lf 3288719401)) (lf 981897982156300482) (lf 13355929156955920744490)) (node (node (lf 8117414157133615939732) (lf 3473779) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9076653869361651826838) (lf 990909030104334484) (lf 140203773452463))) (node (node (node (lf 172037) (lf 8658083961) (lf 172037) (lf 172037)) (node (lf 56628003282983) (lf 15301640199) (lf 56628003282983) (lf 56628003282983)) (lf 139100905971869) (lf 1144036915530023070)) (node (node (lf 1812111379) (lf 3309861) (lf 1812111379) (lf 1812111379)) (node (lf 837765199746654370) (lf 139649252048936) (lf 837765199746654370) (lf 837765199746654370)) (lf 14295802051) (lf 131407143297191)) (node (node (lf 101715631349909) (lf 3424597) (lf 101715631349909) (lf 101715631349909)) (node (lf 3959840787) (lf 138555109113976) (lf 3959840787) (lf 3959840787)) (lf 1695823) (lf 68726792478765)) (node (node (lf 14966595743) (lf 3441021) (lf 14966595743) (lf 14966595743)) (lf 66524279119897) (lf 1794139) (lf 140753327947952))) (node (node (node (lf 1122313) (lf 3260675) (lf 1122313) (lf 1122313)) (node (lf 127005875298467) (lf 12080021521) (lf 127005875298467) (lf 127005875298467)) (lf 34638576148511) (lf 6913024067)) (node (node (lf 1220629) (lf 3244337) (lf 1220629) (lf 1220629)) (node (lf 12684992683) (lf 125356540198966) (lf 12684992683) (lf 12684992683)) (lf 13893165251) (lf 15638257893)) (node (node (lf 102815008792731) (lf 3318163) (lf 102815008792731) (lf 102815008792731)) (lf 29140480991253) (lf 6107603027) (lf 15906676941)) (node (node (lf 1335331) (lf 1089553) (lf 1335331) (lf 1335331)) (lf 1116994424628740264) (lf 999920078253867210) (lf 17114783927))) (node (node (node (lf 1417349) (lf 3260685) (lf 1417349) (lf 1417349)) (node (lf 89464347826474012186542088) (lf 15704342545) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1144019321196232862) (lf 57731139264549)) (node (node (lf 117110136316053) (lf 3424567) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468971) (lf 119860995244116) (lf 7449468971) (lf 7449468971)) (lf 50033081278531) (lf 2040041)) (node (node (lf 4093911069) (lf 3359083) (lf 4093911069) (lf 4093911069)) (lf 11437260579666835947558) (lf 5704933397) (lf 13503584176538449985582)) (node (node (lf 12013887651) (lf 14630469637) (lf 12013887651) (lf 12013887651)) (lf 103916399648923) (lf 14832853197) (lf 70926889492573)))) (node (node (node (node (lf 1204357) (lf 141304358953183) (lf 1204357) (lf 1204357)) (node (lf 125905692598437) (lf 12080021511) (lf 125905692598437) (lf 125905692598437)) (lf 4094074909) (lf 69825364451407)) (node (node (lf 1433759) (lf 3277083) (lf 1433759) (lf 1433759)) (node (lf 58827831861283) (lf 139648178307096) (lf 58827831861283) (lf 58827831861283)) (lf 14161584323) (lf 61029942616103)) (node (node (lf 1253401) (lf 3195205) (lf 1253401) (lf 1253401)) (node (lf 11879702697) (lf 126459138850916) (lf 11879702697) (lf 11879702697)) (lf 6241755211) (lf 131407411765419)) (node (node (lf 4228128799) (lf 3375481) (lf 4228128799) (lf 4228128799)) (lf 31339772813353) (lf 6376054807) (lf 16040960177))) (node (node (node (lf 1220741) (lf 17249067257) (lf 1220741) (lf 1220741)) (node (lf 56628540203047) (lf 15704342535) (lf 56628540203047) (lf 56628540203047)) (lf 1135011022429847708) (lf 17181688028)) (node (node (lf 3422740499) (lf 3375401) (lf 3422740499) (lf 3422740499)) (node (lf 1417261) (lf 12080300084) (lf 1417261) (lf 1417261)) (lf 125908377182403) (lf 8781695141208057757862)) (node (node (lf 828750302635278484) (lf 3424599) (lf 828750302635278484) (lf 828750302635278484)) (lf 12148170915) (lf 6375989319) (lf 13429788191944845393964)) (node (node (lf 12819095703) (lf 3359103) (lf 12819095703) (lf 12819095703)) (lf 66524279021593) (lf 52232909905995) (lf 203416228479026))) (node (node (node (lf 6198790635083801870468) (lf 3416479) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322021408760414342) (lf 12482723857) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 69823216672815) (lf 15504023779)) (node (node (lf 46732801155093) (lf 3195187) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906250925) (lf 138550679928886) (lf 15906250925) (lf 15906250925)) (lf 1035941177349128326) (lf 16712016103)) (node (node (lf 120409073885339) (lf 3391845) (lf 120409073885339) (lf 120409073885339)) (lf 11363464594523139899412) (lf 5839151171) (lf 139104127590605)) (node (node (lf 6644080675) (lf 11274616837) (lf 6644080675) (lf 6644080675)) (lf 1531963) (lf 999919527894007962) (lf 8658034745))) (node (node (node (lf 918828892453732484) (lf 3211535) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716705222823) (lf 16912449553) (lf 101716705222823) (lf 101716705222823)) (lf 11806195463340117327904) (lf 13134568226422340206660)) (node (node (lf 7822230220957683957892) (lf 3359035) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702699) (lf 136353669906516) (lf 11879702699) (lf 11879702699)) (lf 12175256455500821782594) (lf 1925227)) (node (node (lf 6241624093) (lf 3178861) (lf 6241624093) (lf 6241624093)) (lf 11437260579116744491030) (lf 6241820741) (lf 16040943791)) (node (node (lf 29139809902627) (lf 15435874309) (lf 29139809902627) (lf 29139809902627)) (lf 855787295844221098) (lf 139103053766869) (lf 1711438235534327868)))) (node (node (node (node (lf 1335431) (lf 1153061708850118878) (lf 1335431) (lf 1335431)) (node (lf 8412490009117514285188) (lf 12482723847) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 68723570810925) (lf 12913148743045081579550)) (node (node (lf 139273) (lf 3522847) (lf 139273) (lf 139273)) (node (lf 129204361732267) (lf 116559507521576) (lf 129204361732267) (lf 129204361732267)) (lf 14161633475) (lf 13208364209916567371846)) (node (node (lf 18143619751945) (lf 3227975) (lf 18143619751945) (lf 18143619751945)) (node (lf 3691421747) (lf 139653278580836) (lf 3691421747) (lf 3691421747)) (lf 7315628109) (lf 1071986469458493610)) (node (node (lf 6375596059) (lf 3473785) (lf 6375596059) (lf 6375596059)) (lf 3825655833) (lf 47834326425623) (lf 17248919785))) (node (node (node (lf 73735) (lf 17249050873) (lf 73735) (lf 73735)) (node (lf 96218610196643) (lf 16912449543) (lf 96218610196643) (lf 96218610196643)) (lf 4228341791) (lf 17181687968)) (node (node (lf 10403094675) (lf 3162411) (lf 10403094675) (lf 10403094675)) (node (lf 4094042157) (lf 128654940913716) (lf 4094042157) (lf 4094042157)) (lf 125908377247941) (lf 1908841)) (node (node (lf 1269787) (lf 3359067) (lf 1269787) (lf 1269787)) (lf 12282388627) (lf 14966972619) (lf 15906726093)) (node (node (lf 1318945) (lf 3473791) (lf 1318945) (lf 1318945)) (lf 101717107875993) (lf 12765570287955624935450) (lf 1859795))) (node (node (node (lf 368669) (lf 3547567) (lf 368669) (lf 368669)) (node (lf 26940786663461) (lf 704529) (lf 26940786663461) (lf 26940786663461)) (lf 140200551866551) (lf 15772475619)) (node (node (lf 86321931657363) (lf 3375413) (lf 86321931657363) (lf 86321931657363)) (node (lf 8707709976289488486564) (lf 119859250413626) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15570878660) (lf 136904835915945)) (node (node (lf 120409073868947) (lf 3359079) (lf 120409073868947) (lf 120409073868947)) (lf 846777897163571364) (lf 14698586323) (lf 69826438324327)) (node (node (lf 3422904355) (lf 12214255621) (lf 3422904355) (lf 3422904355)) (lf 11584834534455804051498) (lf 51133398294557) (lf 141303956299961))) (node (node (node (lf 385031) (lf 3326223) (lf 385031) (lf 385031)) (node (lf 128104984289445) (lf 92369177608216) (lf 128104984289445) (lf 128104984289445)) (lf 11806492702015035408416) (lf 13134568226422339960868)) (node (node (lf 47830836371475) (lf 3522875) (lf 47830836371475) (lf 47830836371475)) (node (lf 11745452199) (lf 15301640278) (lf 11745452199) (lf 11745452199)) (lf 129206509478091) (lf 59930565173323)) (node (node (lf 12684861595) (lf 3162479) (lf 12684861595) (lf 12684861595)) (lf 101717107859607) (lf 12544200348022960848916) (lf 17114718415)) (node (node (lf 55528357437477) (lf 16643981317) (lf 55528357437477) (lf 55528357437477)) (lf 855786745484361882) (lf 14832804045) (lf 140754468831452)))) (node (node (node (node (lf 1597603) (lf 1148553160883421374) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 704519) (lf 1368103) (lf 1368103)) (lf 139100906021045) (lf 17114587343)) (node (node (lf 1319057) (lf 3178789) (lf 1319057) (lf 1319057)) (node (lf 102816082649251) (lf 126455112319016) (lf 102816082649251) (lf 102816082649251)) (lf 55531042086981) (lf 13208364209366475784230)) (node (node (lf 88520954929301) (lf 3293515) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959873587) (lf 139653412798566) (lf 3959873587) (lf 3959873587)) (lf 14832738501) (lf 68726792478821)) (node (node (lf 86441664369572614550798358) (lf 3219847) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 3825639465) (lf 5839167513) (lf 1153052362330144944))) (node (node (node (lf 1122439) (lf 3187075) (lf 1122439) (lf 1122439)) (node (lf 127005338443943) (lf 10200743953) (lf 127005338443943) (lf 127005338443943)) (lf 8523341879) (lf 7181475939)) (node (node (lf 14161207443) (lf 3326251) (lf 14161207443) (lf 14161207443)) (node (lf 7315365933) (lf 102266795671606) (lf 7315365933) (lf 7315365933)) (lf 56630687883331) (lf 66527500738601)) (node (node (lf 50031738707987) (lf 3539291) (lf 50031738707987) (lf 50031738707987)) (lf 33538930286643) (lf 16040845519) (lf 130307900350637)) (node (node (lf 10805829789) (lf 1105925) (lf 10805829789) (lf 10805829789)) (lf 136901614280873) (lf 122610379350171) (lf 17114800375))) (node (node (node (lf 1286289) (lf 3227913) (lf 1286289) (lf 1286289)) (node (lf 57727649128487) (lf 15301640209) (lf 57727649128487) (lf 57727649128487)) (lf 140200551833759) (lf 15772442787)) (node (node (lf 117108525670547) (lf 3506485) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228259887) (lf 136351925076026) (lf 4228259887) (lf 4228259887)) (lf 15570878600) (lf 15638241449)) (node (node (lf 2214830107) (lf 3506535) (lf 2214830107) (lf 2214830107)) (lf 846777897163456660) (lf 14698569875) (lf 69826438324271)) (node (node (lf 12013838499) (lf 14227767301) (lf 12013838499) (lf 12013838499)) (lf 11584834533905444192282) (lf 68725718556701) (lf 140754200477880))) (node (node (node (lf 647215) (lf 3277077) (lf 647215) (lf 647215)) (node (lf 8560118009301034123428) (lf 116558433779736) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5033730115) (lf 1062977070778040516)) (node (node (lf 84023517438318590189256710) (lf 3440961) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040452263) (lf 16912449622) (lf 16040452263) (lf 16040452263)) (lf 120410416439491) (lf 61030076801067)) (node (node (lf 14832378013) (lf 3482023) (lf 14832378013) (lf 14832378013)) (lf 7010591510958326464662) (lf 120960574963908) (lf 131407411994799)) (node (node (lf 88255274378863047984037892) (lf 17046683653) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4094124061) (lf 16980353181) (lf 139104060407996))))) (node (node (node (node (node (lf 548883) (lf 1720445434923302974) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 10201653272) (lf 125905692565667) (lf 125905692565667)) (lf 68723570860077) (lf 52232909938767)) (node (node (lf 1302663) (lf 3162395) (lf 1302663) (lf 1302663)) (node (lf 1400875) (lf 128653061865496) (lf 1400875) (lf 1400875)) (lf 97322144410151951708749891) (lf 1892455)) (node (node (lf 711652314142883974) (lf 3457347) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3288703017) (lf 136354072559706) (lf 3288703017) (lf 3288703017)) (lf 1053955576194228418) (lf 13355938164155175485482)) (node (node (lf 1302559) (lf 3506547) (lf 1302559) (lf 1302559)) (lf 9076653868811560468630) (lf 120960574849172) (lf 9372022478413690945710))) (node (node (node (lf 303109) (lf 8658067577) (lf 303109) (lf 303109)) (node (lf 56628540153895) (lf 15301927012) (lf 56628540153895) (lf 56628540153895)) (lf 851282596235411612) (lf 17248805085)) (node (node (lf 3422724115) (lf 3162407) (lf 3422724115) (lf 3422724115)) (node (lf 1053937981860438178) (lf 100067638165556) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15369543875) (lf 135805189808295)) (node (node (lf 101715094446217) (lf 3490133) (lf 101715094446217) (lf 101715094446217)) (node (lf 92484965266054652776169490) (lf 139654620758136) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 5302214727) (lf 68726792429645)) (node (node (lf 10671579287) (lf 3473789) (lf 10671579287) (lf 10671579287)) (lf 3825541145) (lf 52233044189259) (lf 811091))) (node (node (node (lf 9739988966106397196292) (lf 3293443) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005875364007) (lf 12080783412) (lf 127005875364007) (lf 127005875364007)) (lf 69823216705591) (lf 6913024035)) (node (node (lf 29138736029715) (lf 3260721) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218155) (lf 126456051843126) (lf 15906218155) (lf 15906218155)) (lf 15503777987) (lf 136904835916005)) (node (node (lf 120407194837147) (lf 3342687) (lf 120407194837147) (lf 120407194837147)) (lf 11363464596172608782372) (lf 5704933443) (lf 15906676909)) (node (node (lf 2617548835) (lf 1187973) (lf 2617548835) (lf 2617548835)) (lf 1116994424628740248) (lf 999920078253867162) (lf 16577781943))) (node (node (node (lf 1417373) (lf 3293453) (lf 1417373) (lf 1417373)) (node (lf 89464347826477860678582280) (lf 15704662122) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1144019320927797406) (lf 59930162520101)) (node (node (lf 117110136348821) (lf 3473719) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243495) (lf 125358553464916) (lf 4228243495) (lf 4228243495)) (lf 58829174300739) (lf 16712016041)) (node (node (lf 6241394717) (lf 3391851) (lf 6241394717) (lf 6241394717)) (lf 11437260579666835947542) (lf 51132995625029) (lf 16040943847)) (node (node (lf 15235113123) (lf 14630821978) (lf 15235113123) (lf 15235113123)) (lf 103916399583387) (lf 16980353243) (lf 68726792364093)))) (node (node (node (node (lf 1335429) (lf 141304358887647) (lf 1335429) (lf 1335429)) (node (lf 125906229469349) (lf 12080701492) (lf 125906229469349) (lf 125906229469349)) (lf 8389107765) (lf 69825364451359)) (node (node (lf 1695903) (lf 3440925) (lf 1695903) (lf 1695903)) (node (lf 10994520702001000833058) (lf 98967321215016) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15235326147) (lf 57731273252903)) (node (node (lf 18143619768341) (lf 3227973) (lf 18143619768341) (lf 18143619768341)) (node (lf 11879686313) (lf 128658162139236) (lf 11879686313) (lf 11879686313)) (lf 7315497035) (lf 129207851638955)) (node (node (lf 6375612447) (lf 3408249) (lf 6375612447) (lf 6375612447)) (lf 31339772813337) (lf 5839052823) (lf 17248936169))) (node (node (node (lf 1351813) (lf 17249067257) (lf 1351813) (lf 1351813)) (node (lf 88858040197222780681601030) (lf 15704580202) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1135011022027194524) (lf 14899970208)) (node (node (lf 3422773267) (lf 3408169) (lf 3422773267) (lf 3422773267)) (node (lf 3020251173) (lf 119858847760436) (lf 3020251173) (lf 3020251173)) (lf 14295867589) (lf 9076843046387410583718)) (node (node (lf 828746454143238280) (lf 3473751) (lf 828746454143238280) (lf 828746454143238280)) (lf 12148170899) (lf 7449731143) (lf 13429788191944442740780)) (node (node (lf 14966579351) (lf 3383707) (lf 14966579351) (lf 14966579351)) (lf 101717107974313) (lf 52232909905947) (lf 2023651))) (node (node (node (lf 237585) (lf 3449251) (lf 237585) (lf 237585)) (node (lf 8486322024707362447494) (lf 12483436602) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 69823216672799) (lf 15772459235)) (node (node (lf 46732801187861) (lf 3227955) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992677) (lf 139650191573046) (lf 12684992677) (lf 12684992677)) (lf 15637995717) (lf 1908967)) (node (node (lf 102815008776339) (lf 3424613) (lf 102815008776339) (lf 102815008776339)) (lf 11363464596172608667668) (lf 5839151123) (lf 139104127590573)) (node (node (lf 2886000675) (lf 11275378728) (lf 2886000675) (lf 2886000675)) (lf 34638710399027) (lf 1810525) (lf 8121032761))) (node (node (node (lf 253969) (lf 3244303) (lf 253969) (lf 253969)) (node (lf 97318121824393) (lf 16912621692) (lf 97318121824393) (lf 97318121824393)) (lf 11806492702015303909424) (lf 13134568226422340206628)) (node (node (lf 1237015) (lf 3391803) (lf 1237015) (lf 1237015)) (node (lf 11879702695) (lf 138552693194836) (lf 11879702695) (lf 11879702695)) (lf 12175328513094859710530) (lf 61030211084387)) (node (node (lf 85837127663781805736280084) (lf 3195245) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 105015777091751) (lf 6241820693) (lf 17114718439)) (node (node (lf 55528088969251) (lf 15436128358) (lf 55528088969251) (lf 55528088969251)) (lf 855787295844221082) (lf 121510733455517) (lf 1711436585126035516)))) (node (node (node (node (lf 1597575) (lf 1153061708850118846) (lf 1597575) (lf 1597575)) (node (lf 8412526037914533249156) (lf 12483354682) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 68723570810909) (lf 14967070927)) (node (node (lf 270353) (lf 3178785) (lf 270353) (lf 270353)) (node (lf 102815948431523) (lf 11274993704) (lf 102815948431523) (lf 102815948431523)) (lf 1613893) (lf 13208364209916567371814)) (node (node (lf 2214797333) (lf 3342663) (lf 2214797333) (lf 2214797333)) (node (lf 3959857203) (lf 128658296356966) (lf 3959857203) (lf 3959857203)) (lf 13758980293) (lf 1062978719843958954)) (node (node (lf 4228112407) (lf 3506553) (lf 4228112407) (lf 4228112407)) (lf 8120639543) (lf 52232641372183) (lf 17248919729))) (node (node (node (lf 188423) (lf 2105597) (lf 188423) (lf 188423)) (node (lf 100616656707747) (lf 16912539772) (lf 100616656707747) (lf 100616656707747)) (lf 8523341883) (lf 17181671584)) (node (node (lf 14161191059) (lf 3195179) (lf 14161191059) (lf 14161191059)) (node (lf 7315267629) (lf 136351522422836) (lf 7315267629) (lf 7315267629)) (lf 8412670172895966150788) (lf 66527500755045)) (node (node (lf 50031738724379) (lf 3391835) (lf 50031738724379) (lf 50031738724379)) (lf 12550824099) (lf 16040714443) (lf 15906726061)) (node (node (lf 2214846489) (lf 3506559) (lf 2214846489) (lf 2214846489)) (lf 136901614297257) (lf 12765561280206010400794) (lf 1859763))) (node (node (node (lf 630813) (lf 3383707) (lf 630813) (lf 630813)) (node (lf 31338833174565) (lf 1187926) (lf 31338833174565) (lf 31338833174565)) (lf 140200551866543) (lf 15504007363)) (node (node (lf 99516071190675) (lf 3391797) (lf 99516071190675) (lf 99516071190675)) (node (lf 1433647) (lf 125356808634426) (lf 1433647) (lf 1433647)) (lf 13289160840) (lf 15638257833)) (node (node (lf 837756402579759250) (lf 3408231) (lf 837756402579759250) (lf 837756402579759250)) (lf 846777897163571348) (lf 14295916739) (lf 61030076833871)) (node (node (lf 6644129827) (lf 12214902838) (lf 6644129827) (lf 6644129827)) (lf 11584834534455804051482) (lf 68725718605901) (lf 136905775456441))) (node (node (node (lf 647175) (lf 3178773) (lf 647175) (lf 647175)) (node (lf 128105521160357) (lf 98966247473176) (lf 128105521160357) (lf 128105521160357)) (lf 11806492700915523780640) (lf 128108474425541)) (node (node (lf 47832446984211) (lf 3350935) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819226795) (lf 15435874390) (lf 12819226795) (lf 12819226795)) (lf 120410282221763) (lf 59930565173291)) (node (node (lf 14832345243) (lf 3285391) (lf 14832345243) (lf 14832345243)) (lf 105015642841239) (lf 121510330785989) (lf 17114718383)) (node (node (lf 55528894308389) (lf 16644087928) (lf 55528894308389) (lf 55528894308389)) (lf 1548349) (lf 16980353237) (lf 140754468831420)))) (node (node (node (node (lf 873787397950718084) (lf 2105473) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239321546787) (lf 1106006) (lf 30239321546787) (lf 30239321546787)) (lf 139100906021037) (lf 17114587295)) (node (node (lf 1450129) (lf 3195173) (lf 1450129) (lf 1450129)) (node (lf 129204361715875) (lf 128654135607336) (lf 129204361715875) (lf 129204361715875)) (lf 11953868503918561476612) (lf 131407143526599)) (node (node (lf 101715094462613) (lf 3342667) (lf 101715094462613) (lf 101715094462613)) (node (lf 3691405347) (lf 136355146301546) (lf 3691405347) (lf 3691405347)) (lf 15906480325) (lf 59930565189709)) (node (node (lf 10805829787) (lf 3375485) (lf 10805829787) (lf 10805829787)) (lf 3825639449) (lf 8120885273) (lf 130857723297968))) (node (node (node (lf 1237127) (lf 3195139) (lf 1237127) (lf 1237127)) (node (lf 127005875314855) (lf 10201735192) (lf 127005875314855) (lf 127005875314855)) (lf 8523341871) (lf 6778806339)) (node (node (lf 12013756563) (lf 3457325) (lf 12013756563) (lf 12013756563)) (node (lf 90673421238059478307651620) (lf 116560447045686) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 56630687948871) (lf 1621353597059760168)) (node (node (lf 10404224882845128286226) (lf 3277149) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339638579237) (lf 1071978770998051014) (lf 139104127639757)) (node (node (lf 10805829785) (lf 1089543) (lf 10805829785) (lf 10805829785)) (lf 136901614280857) (lf 121510733373595) (lf 16712130791))) (node (node (node (lf 1417361) (lf 3178765) (lf 1417361) (lf 1417361)) (node (lf 57728185999399) (lf 15302008932) (lf 57728185999399) (lf 57728185999399)) (lf 860289795624386718) (lf 8634112179769926238370)) (node (node (lf 117110136283283) (lf 3522869) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449485359) (lf 138550948364346) (lf 7449485359) (lf 7449485359)) (lf 15570862216) (lf 16712016101)) (node (node (lf 1946378261) (lf 3178857) (lf 1946378261) (lf 1946378261)) (lf 1499191) (lf 981901281160872082) (lf 69826438291535)) (node (node (lf 11476983971) (lf 14228168788) (lf 11476983971) (lf 11476983971)) (lf 105016045559979) (lf 12839352759550854397980) (lf 136905708339384))) (node (node (node (lf 9961593105864873607174) (lf 3162391) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560081976655523119240) (lf 10201251864) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5570601027) (lf 1062977070778040484)) (node (node (lf 87421443301523) (lf 3522881) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040583343) (lf 17046683734) (lf 16040583343) (lf 16040583343)) (lf 129206509461699) (lf 61030076604459)) (node (node (lf 12684861589) (lf 3359091) (lf 12684861589) (lf 12684861589)) (lf 9076653869361651925158) (lf 990909030104334484) (lf 140203773485263)) (node (node (lf 95119098552483) (lf 17046741118) (lf 95119098552483) (lf 95119098552483)) (lf 8389107771) (lf 139103053717709) (lf 2089087))))))
set_option maxRecDepth 524288 in
private def p2458782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32662ce8a3e992f166c5354c958ea61e7a649cb730cdd324612286b2991f09143574c8d8bce1fe2645c9b911ff11c442ac85511fd32263aa8694990f0c741b34b37966e253a642c7550d2d320e3a986969903153441d4c7f81e631f6219836698f7209c63cc71d0fd531de1138698917b18f438f849d0cd920fe4ce883e90c3218403f484b917a13b4425891e98eb0c541b34c738e0e1c0c28784ec93871d544e14c7187f211c2637c3a1062e0fe41a34c6d8dae1aa242fc85f00b520f621883ec907720f441d4c6b881e209c3f64c69819a0d22633c07f0ec621cc4a2897898cb0a2414685b30b6204dc09e84eb09c62d2a631cbbf0cdd24664cd89188857122c28b84b6885310ac033842898c315542e34c5f8ff21fdc3008c2898bb08fc1414c5b8ee6090c3554c598a4201b42fe875098af147425b4c558ee61e8a5adc05f00c21d443d249658c9a1a022f9c5f316b516b63f7899f10ae25944bf87010b5a1eb2629c7750f45314626486a8989f1b3c3554c3f932a1f4246fc8df187e1f423a0c17d0a421d0260ec30d0f452fe63d282f30f352fde2cd89dc97df1b443554bd18ede1aaa5cdc9f10e3a27a24e4c2cf00d9270e21e880492a318e410e86aa90a30efc3ee47d393ea21443e986e507121f823e9c85113ea1f4c4a887c1071627524a8c951073a2fda4dec8d70fd125461c487de91af2eec4cf47d390a20e244fa8c1d1392274446b87b10f821efc3de87d3138627544fe89dd13c2150c40f8389183a272407789bd005200941c9858d139a30d44d6804b106a215c09889f9124218ac5cd857491af27d44288389189521464fa8c4f17de274460e89c9004e009446b8bd10f821efc4ea89ed062a0d2c46d885112a21f8435a8bb70dbe27a25e8cc1d13922fbc4e887dd11af009c01283b9078227544e683150696235c42688af17f21f643df87bd13da27f4113843d17a12fe601380230d6a2fe2627c83913e931363e08c4b8dca1f7a624cbbf069d30d621e880697ff264c4964929935e24a25f7cc1d139220e41df87dd0fc21f043df89d513da1bac5ff8bee97f32fe41324b9b8ba6279409886290b8a137426f848b0a6613324e1c7b3138600840728b9b06ae0b3c1ac4bef8d6a1b7c3698c3517dd311e62389ec986b27b461a89e8988f2edc4f44c458f5e310e10786dd0cfd310610786dd0c9e1cc433f4c3f90aa26624a3c94710eb01fc4258874987b10141eb4c3b9862200a61cc7b70e2530de3af8802983b30744f04c3598322eda619c74500d922ce42a88b298632eec4a54c2f876e1b9c3ef4c2d984e1fb25dbc029004e2eda615c4b30cf930a63a48740984f2cdc46c4c258c761a52611c63b0d31308611f86aa983f0cc422a83ee983b03cc4ea859f13ea306e41c87c1181530664a688ae982f1e0c40a4c1585f6024a609c3b30fb9304660788fa97df009c01186b50dd62fba607c9a311ad25364d1894c981b2d14456488592922212600cc010fa1302e37287d8981312cc3404c078eaa1a72602c5f5180712bc2be48e191c226bc47c484f909e2642443c99b110d30064c8899311f92ffe11389cc97fb06c42334bfb900e14c44024889933a22225fcc2270d9a27b25fbc6e713992fd65de880697e7215c4d6880697e310741f74bef84ca27325f6c61d16ed2fae36c87d897d312d40364be787fe1fb2458c85111612f963d688d5135e25fa5f1c4a90af92f863a7806c97bf1dbc40b4bdd8fda2f6e4c78bd9934626825ebcbbb11a92f5636687d897a720b43ec4bd1804e009418a834b06ca2f3e5a288d4979b21344ab4bb5976a22c25e4c55517912f2e1fc83d49793178c2e34bc790aa237a5e2c76f10292f0e4c789a311ae0d2a5e0c329075e0e0a493c853124d248e4d18922977f2d9446d4bbd931a2eee4d789ac97732e744c64bb78c7619c25dac97d132922a64c588a891db215c4764bb3804e00941a54bb18db62ebe25984de975b1ce43fb4915931624525d5c6430f592dc65b888d6975315144ee4ba790721f625d2c4bf0c861d5c34a4ba3911a22e64bb88b897430c5c2028346973f20843e84b9d935e25525cdc7b30f6216042c18357030614740364b998c7619ba5bec51916f92e5e340867f0a3e1d1c0364b858a762e125cac7850a76024a5c9c2a30e312e460f5835a971f20844024b8d8c7a1c743804b8b8c7a1c745c087011713267c5c3c9af12c92e1617f809297071ef441688149703103c41187ea96ff18f43834b7d8a361fd21f2c7b907ca171a5bdc82910312de63a587f696ef20a45bac77510292dce4a68b719346263a5b7c3650d2e2db6473895b92fa256a5b5c22b045a2cee59d800a96d320a440b4b6782aa171a5b2c85112a12d8e079836696c3089c1b24b5f87de1ecc40b4b5d909a235c1a44b5b8be201b25acc7130e320b4c28d806c96af20a43fb4b558e661ff25a9c21d03d607a2436c8290fe92186436884180b62104430483b9076002a5a8c65b0a061c5a5a7c65b0cba007a5a6c0cf1697002c02d883b1336217a5a4c365168f26345a2c9af11c11d063a5806c8e7f1d0439f806c9687140431085c496831edc3d98b32967f111c4024b3d881e1faa59dc07f107e26744364b3990da01fa59bc84f13492cd6247848b0e212cce11f86ae966303942c14b2f87522a42596c4b30af92cae1cb83a1154d) (ReplayFast.packedGroup 6 0x35ee1a388d9932623624b3c9a312cd35e63e188169aef0a4c1804d7589621a126b9c1ab07dd35c62a58ae28e831fdc3a087f89adf1cd439b806c9adb0a6c1f6486b90d601fa6b5c2c7054d35a620b87ec9acf0bac17483649acb05ac1a4486780b625144334d63830218ba6afcd5f14f9358631d8ae6907f20fc0054d5f8b3e2b8a61ccc3907d9243e4c5890e9abb0b7416d83649ab70a841f64d5987ee0fb26abc0c5069124364ce890c9aab1bac3f040ed816a05cc0764d53897213720f0c1e103be0fb26a8c04b09bd353e16183ec9a9b1d4c40e4d4b8456191c34b4d498eaa200a6a3c2a307d935162a58ae49a871cd43884d41896219f269fc3f507da05d45ac4c338e8e30ca69ec66f0cea18fc24f4d3b847e0dfa69cc31d088e0f5a69bc245070d118e2aa85ed0ff23184230c5c505a605d45be806c870b118c046846086fb0e143d9837c98431f1c6104d35889e34ce3098806991f19643e38c8e9a63114c5c24d2f96e20d1a2ffc6010bfe01b2696c5fb0bfa01b2695c06900d6109a694c1b108c92f4e3de8bd29a4f1adc3e88bb90d3134961ac835502fe03aa691c3ff15b534861c98d1f863a10cc1b24d1d93021eb268dc2030cfd30560208c149a331ddc22b88169a2f0c343bb87a29a2b00b401885829a271b643424d1188ba2062687c2cb084d343618b831515792efe0fb8bbf194d342e3de8afa9a13171c2e484950a0d341e31d863d162d21ae4cd886a977f2efc1a34d058916141a681c02d02fe30a2680c02d00621612676cced14d6295c67fc3d30bc633f62cd8a5292eb266c4ba4cfb862e0d1a67cc455070d33de38e87e899db02ec6764cf5813a18d2679c7670d5124964c9892499e31de440a46cd8d9a1efc5d3494f9326253a677c43d19d533b604e8cd499d70c54651838b19c933a636c87de969f020c02f89c714062d3a673c6430eaa327a672c9a511ca0d9a475c90111d5338e38783f4969f079c5a782a6817f02fc0ab4ce181020174198833502ad337e3268cdd86521eea66dc7530e250f4e05d809d00ba01841e98ccd0c0532ce4148bc4994b2ef440146fb8df6201a1e9c5f707a52f563df8bd4925b26b440143d38176027431a83d3021320e453583a102110f4e05d809d0c6a20e453583d30d6a02ec04e8635103e296c5378ca514be026c2e78cb30d6e15ec53184dd106212e45398a570c12152c4d087e9134a264c49685990b3e03bc0958a3e9343027c38d871d0f3e1d9c53343d38176027431a881f14b629bc2e78a57107229ac3e8898f134620c44d08a730fd21fb438d83f707a5336611c86aa99af2f6c3e84cd5907218d2669c64f0f7533464188634994b3344030805d0c061b6c6644ca3881e1fb24c8c431087a10dc65246fb977a1f421e9c6090a96263c4c8898d1346264c4d7893713661bec2d98807062604d421883d3194504260848a4699a302ec04e8ccc999f1b6c6154ccd906e18d2662c4371009157e00c801d0abd330e36d87a4998318f43374bc58f862f12437c86f00fd32fe362867c993b1d0c5ab4b8987ee0fca5adc0c50b05215e5c48702909b10143f64109872e0eac0848a4b147e04040728c9c8177189c6608cc3197e02ec2e788571496213453586e50f8a1f62426ca6f013e21343b48a67198a2d6a664c09b175d33166648cc4909b1f1404f87a3198a263c42689a10fda0ffc5278ccb88aa205a662c6b50fa20ea466548578b9e02ec65f8cc3198229bc04f885714d633143d187a1199a1c6c4c7884d13421fa2662ca6f0ed2299c6628ccd1993263c42689a119921fa2662c09f16b7026c5d78b5a90af29bc3de8ccf0ea61dbc3b48cc514c6299c42b8a4312ab1b9c3ec4857844e1f6435a86d90d2e297c4aa871d10ae267c3f44ccf813e1b943d14ccd8d6a1f441cc8ccb8dd2290a660ccc314de33044138a6a99931c7436d8a5e998f167c51f4cc58ede1da4531864314cd330665f87bd1981330e2fb80ba9983207c6054cbf8176021404085e30c4931de31d8c76997b2e744cf4cbb86560fba65cc09b0d6a1af426f84b314bd32de46b87ec996b235c4014cb3813632c635a84de995f0c541a34cad826a16ca654c0c5195132ae1e280e5079132a624b8582994f07dc5cc4ca5949e292c19883ee99470fbc5274ca18e3619b264fc2270d2d2f3611387ad0d2e2f344c04c9b86ca32664d988e5932623924d6c9b312b3264c4ac46fb926a25fc4d685b10f5a200c27086390df61d4c3888a66992f1d0c33f4109813a026c1c483ab026228fa05dca5314ae325c52b8a53013602ec04e810902623262084c0bb14ae294c04e809b010a280c02e89c70c4e04242ce8a3f025603b400d8c9b0fb21efc26684dc9937026c0428a0300c2271c36f84b70da6133426b485383ee0d3a084c3bf193102ee5298a57192e294c30286270212295c64c8a47013a026c02e89c7017604041dc80ed026502ee0778a5314ae150c04e809b0102280c03089c71496042c18a8019003602cc05c80bb02660e241e08a43193623a442989310b3212e426e86df096e135a64dc08300be0da41b38227086210f42198a6314e6293c3df881707ea1de41534109813a026c0408a031936327c5358c1302120efc0994c9f8b36295a64ec09d01360204501810702160ec40994c9b94ae020450180b30216325c609c7c11825)) (q (ReplayFast.packedGroup 6 0x17b42c0440187460c5c200456b86961e9c2b586709c232f3c4ed4e0f8d8e2592706c5470a9220ea705c55310851bee21b83a90df53826396805b12e5381e5308a2910c132a60fb894d181e19c4654834a9c0b1924701c551121138061128221167537fe3aa8ca5994a1f426fec3030f4537ee340867d05a2084a200c4011bf307cc1a3423384d2099c0e382329bef246442f4df591e224e463283d49be721544dc4df18db219fa6f7c87b111537b622383669bd7190c3aa89091362200a6f4c6c50d51379e3a18de58d8a19346154de38cde2ce438f88409bc3112c22488609bbf1edc1c04ddd863a128215fc1f507f60c1c14482be9bb704f45a54dd990f6218a6ebc9790ec5375639987f494b7296c00b8013002a24ea6e9c7bd1815374618b89089b93372409f42bf8e420afa6e7c3330495245e6c884a1921226c2005c03b0a4e128400589169b9b18ec4844dcb921218ec57b4bd7886e276c5eb88069b93222459c4dc787520e845474dc59b8a0e641d18aa69b8b2a3c1c88a9093b70fe44ed4dc3863a0d926e0c2950e2936fe29c84dc9b7b10cc1ff846e9b770a8c69f439b87362a441d68a7887370e6c1cc8a749b732b2438e8ac49b6f06ac0ac4db5962a1af45524db3986601b425a86829b630be417e81e88487090c3594daf854635bc3894dad9ade1c426d5c6db0cf936a604885350e3227041524da78d9e1aa26d2c539099932163218c849b2b36546d1c437100d36766ce8da196461c7458a4d9f8356055a6cecb231b262c526cdcd071b331c743364d9787fe31e26cacc351579364e31e866c9b23111c4034d8f95b22b1c18e844707a931de58a8aa5163a31dc5674d8b805e00b41ac4d378cba0cb43dd4d1d8f1e1e543884bbf8aae196c3dd4a3b835e041a51bc4af09ad28ce0d7810a945f195c3544a2b94562a441ca8a7494570e9c1c98a78944f2b145008aa694472a040798ac2943f160c0c0857c94370b043894a1780d2055a509c04300821aca507c63b1417089c4848699140f16541b449af83b626ba501ca7707722a9a500c1f7174127ee56283b91505279e1ac8357059e0852369c6d30fbd276e18b839d03ee0d1a4e0c711058e1c624d7c2c30425268e0fa8b98933b0c546c5499b8d722efa00fc9e3003d262e4ef898a9313275c4c4498793f6261a4c2c9f71309260e4ff898292ff27cc4bf497d93a625f24bbc9cb12ed25be4f7896e92c727ac4b14949939e25224a2c9db128924ee4f3893a93271f1c69b4093938e024a49bc9c7126d23de4e288f6807b00ac01e4033937e00ca026c02b0099008e04a8022809302540244023806a008a024c0350091024e4e08092802f005c0494015802a024a009c0130125007e50f801e9317286c00f49899426007a4c3ca37003d2616519801e930728ec00f497f945e007a4beca0f003d25de503801e92df28ac00f4963944e007a4a4ca0b003d251650b801e9277288c00f49379406007a47bca01003d0226044801e810f021c00f40438086007a020c041003d00f601e801e806700cc00f408b8116007a01fc03f003d016e47b805a801723dc005407f928a01fa423c945108d24764a2891c90cb25dc432484992ee2122422c9771089231e4bb88c6914725dc451488f9316223a421c98b108524d64c589629143262c450487b931621ea42ec98b10b9224e4ce8892926326744b7491b933a246a45bc99d116d227e4ce889e90f3267443c48919336224245ac99b1169229e4cd88a690ff266c43f48d19326234245fc993117d24264d18d1c9197268c4654907934624da477c9a311dd233e4d788ce920326bc49a419d920206720b7c90102dd23d648088f4912b252444a4871929221c2482c9491275240e4a48930890f25f424342bf92fa0afa3d6c9890f59234e4c387ac91a3260c3d648cf92fe1eb2466c9850f59121e48384869197240c24348bf920a121a44ac909090d0c9e468832691272334193489191960c9a447c8cf064d21ce4698326857f22fc15f419d912a0672438c893033905be448816e90d3223c0b7407f90e601fa432c87100fd016e434805a90c7218c02d484990ca016a005c8490015211e423800a908b211400548439086002a5c9c65d17252dae01c8b6a8e8302743a04d278c76349a4e1c8251385301e3218c069b130f046aa4bdf8f862f7a698c0431a6134de1998d369a771f1c6c44cdf8f8e34ea5f8c32b17e1329e3e38cde98b71ae46534b958cb2316a261c043172903f601b80fc8613026418441bb812e06ea069c02501a507ee01381fa83fb009c0fe40fb806e03ea118c039046108be01c822e846700e411944c180761302250c03b0985127e01484a0808f00a424f40238046011a024c0230091034601280d098af00c462b44cd80861332074c02d01d103ae01680ea8623027c18841c3813a070a026c03d00992e160218b84820f00fc083424f8082093a124c0410491042e01f810a843700bc10d424d80820932128c04104a1092e020824a896f00c425b4219805e086210ac02f0429085e0178216842700bc10940ed805a03b2682c5171a0910ae018842a9b1b1b843ef4d8b8f520c7c0fd866e9b130cc469d4bab80d610ba4c0c9a313022eaa6c3c6e90f49361629e87a29b07140432a877b0e21360602584dc9aff0e3c5b1496b92fa25aa6bec04b0265) (q (ReplayFast.packedGroup 6 0x23644d288dd110a1f5c3ea8a71147227f442e811b036a26a438d872710d126a620787d51e0e18da44ac1f903e203cc207863b062a29c451c89fd018a033406580c715e2160444a89a911d225747838ee506ce1c9c334843b10c621044218b390a9a12f434a852b0a62121c4978598912b03cc31d8a71147227f444a8f07134a3ac4585854b11a13c1e2e787ee912b240c31d872710c6217c421854d097a166444a85291df2231648488e28fcb2bfc0798b29081e094c58e863b092e0c541c48a71147227f41a388db11aa237460788d916ca2d1444288fb0ce63b941b3871b0e521c9c218843308762b843f2804910ba21a64208b390a4a2bfc2ce8af1094a1e94266827909b9217606581b902351f96207833b10b6217442088c502b6032c0dc83091e1611dc09a87e510d13aa658e863b0cc22b3c18a8a7114722a9411381f70d7239944a58953173a2d144598c770d2e0da413284bf1ace03e40798ea889b71f04567831506761efc58e87d70faa1ecc3d7838909b62ca478483c1154a089c783840f068e236c46a88b112b62d141b2843108662b847868b150c76266c35c871b04c61a5c1818f0f8ea61e72786c6811bf6081c4d783ed07ea3c0e0ba842e89b71f0456783150f7e2c743eb87d50f5e0e247818aa51e1a2b8426d871b0e862c541fc899a89b72a947838b1d159e089c18a87f70cfa0fdc58a83470d72236c458895b09b53c363ea8a7313fe3c343fb87f5083e34b2786cf03154a1f0456783150f7e2c741c48a7313fe1c6c78683f70842266c5f08b149e1b3c0c3d787d70f7e1f543e087b307123c343fc4f038f822b3c57f87d50f661ec41c483c11e053c3638d8acf06762c7453989ff154a089c7838f0d162a1ae462d894b12a62e7445984db98ee136c1324f0d8d022f844d7817707e53c1e0f581f71e193c0e18a833b14e627fc54680f31e063c3c5708f1111c60d9c2188f071e253c465468f03067629cc4ff8c0f06920fdc3fb87f91e223c4e2ce8af09e23160c2ff8e7d058e0fca787c31508660fe41b38b5d96ba238a786c68116293c263d88a8d1e062bfc3e08acf01e60c5419d838916523c2446a859d168a2bc41b38583143e10c473e8f0b08662b82785c7b307de0fd4162842e9e131f0456783150712103c1a444db8972011426d4f078b0615f473e85ff1e0b0fbc16283f49e070314066858315e13c0617081cf051d35ae65d83f305ee35aa77fc20f0cfd3bf6207839d03ee3bda77dc6390f6a3b4c3364ce5887a0c546728b809df30d9c772843b10d53bde4a788d91deb19bc779c7a9068d3bc60d281c29d5f3abc3364eef8c820c644684cf38caa33ca776c4150e521faa775c64106322422774c03b10823b9e296819b16713b961b382e706d13b8e063831b06912fa62c0858303062fa2770c6bd0fa13b7e302862c9dbb005400b803e97631b6c5d884b30056161c34285f918653b6e3068c3691bf0e8c46f4ed98ece1aaa76bc59f15e93b5601680310b0d3b4e24b857c9da312d465f4ecf8c1a200a766c7430fe93b2e2a285b29d932c24763c60915f93b164c787d09d8720dc3fc4ec18bee178c5844ebf9d7a0f525b8cb7106913af60e482af05213aee0e681fc9c97392c59c4eb982c2398275bc61115f53ad64cf89010b613ace47a89aa98d30e7c6344eb18aaa178c2c04947928e1852757cb6511993ab601a8039144a07dc1324be18e9a2f8267ace3703ee297205dc0bb19e93aae016803113be17dc2c340bb813a02ec31b4ea990d621640114e7f8bc639fa753c2df05d2099a752c2bb0fd53a8e1138dc29d43191c11086969c4b1ebc7124e7f8aaa2cb272bce7f0375075e0eb8e569d3f23641a44e4b83ee392c7234e9d8a2e172a74dcbd911c53a66613884c9d2f309c1a44e958f820ee46254e93818a399a748cbff0b311b4e3df86d29d1f367c2e54e8d8a66141a740ce810b893a2e398867c9d1321ec0694c978d8a193464b4e87963e18f45884e85850e0f52741c5b30a1a16e2740c1ab0b9539fe432889a9cfb05cc05a80e89cf71aec11387d1168e370a201c317080539e639c87fc8807100c6b24e778a2a210273ac2870e2539ce20387eb05620f52738c729134537b618e8dec9cdf1b6c33f4e6d948e004c00b801512f939ae25989649cd3235c40340ab832202ac0a04e678b9e1602732c63b0d7219c270ac3171c29398e44481409cc3177c424893e9cbf00544a44e5d802a26126eccdd901a5396e3aa8b189cb31f046744e578dee0a4272ac4b30d09394e5768e518aaa1602727c1ed16953936256857c9c9703241a64e498c7a2ad2723c6410c7e20fa722c5470a9220fa721c64f0cfd39060ef82a49c7f150c57f4e3d88662b3a71dcb650cdd38e61998335130538de04a809904d138d609a85c69c670b7c1748262890312044844ba382822e8c1484e318c7a2be2717cbd513dd38b63a189ea9c57151c32488d09c5330441a44e278cba389614c8712918f02940a0888d118e0c22711c3170806388606783489c3f005c00980409c3719343988e1a9c3b193470dc6c50cfd386631e871f0e05378e31e875d1bc5237e0fb86bd11be33ea70bc1f70ce938561a480c50b0111863fc87f508c2171a39fc73f0fed340629a8d0488c717b43fc87f505a6155468084631c2605fc0368b7d0b9602d46cf4e138aaa) (ReplayFast.packedGroup 6 0x3c9c238402b8022003c006802b003d3aa645482309c970bfc2334e2f93ae3c340318011001e003421884331032205c4a2861d0c3e18647ad4e2d8542115c1fa402b9ed200ac4ff8dd3905e374a015ce2d0022003c0068f3d13963da47b083c112923aa44ef854313ae0c541c5833b00ca018c21e8e2f130e10bc4118f57100a2fec69a8e4b00560d92725c9c5137e2ce44988823081e00844718bd9181e24245c087ed068e1bbc72582bb0bb61caa015c011001e003479e89cb1ec20f044a489d7044e087c4e289bf104610f47ab8bfb1a6a01fc4bc8b39100a103c18a838b005a00ac01083671ec603dc095883f036a11c447e8e2b0ec53d5e207843d062a0e2c4d989b91e1323644728855068e0d9412a8f6c9cd3208c2e986091cd2328a717c9d7087a0044007800d1e7a272c7b48f610782252475489df0a860c541c5802f106a2f544b7822706ca238c48486390c763c244f54e2d8022003c0068f3d13963da47b083c11292275c18a838b08720c14111836511c6239460788fd1ed627fc7b68987106a38bc49d85e71eae1fd41a381f71c5938be006800f0022275c1c584391e7a272c7b083c112920c54111836511ca26cc304880b0ec238ba7b6c40f104611ba7b5c9d708720e2c18a8011001e003479e89cb1ed23d841e0894904460d9447288fd060a0b5c016802b0f7a20bc7b5812b021628cc0d688189ed720bc3de8f0d00ca018c008800f001a06d40df846d01260fdc20783f90c3a261c4a28815191a1dfc0ac82a707e53da675489df0022003c006859b1309393e0f98e4e9c4310347104f67836a04aa638c38b086631c27b2c8c106113d8e4eb831507163c34008800f001a03bc08581a706ce06b421983ef12893d7e018802b0dd2137a754c011001e00342b08eab130e3b542f1893b0a963aa468a4f358cca1f42754cf3d13963d8476a85cf081e275c18a838b00620044007800d005e1ed479a89f71ebe0d1c1e0894903ee3aa27b0c02d0056003409781330342042a7afc0310022003c006802f11aa236446789a50fda1fbc40f871b0d062f544f5863b12dd3cd63da840f006200bc4138c6b134a236442788d1068e1f4435a86651e693d664038bfb128d3cf6008800f001a3d6479e89849ebb167c00f4f5b9b6e024c17c83f49eb3278c7ac859d1d553d66006800f0022261c0328063067610bc4eb89e301e604347868031005a3d642e7859d1316160c75887b11eb633ac2188433087a25144ff83ef105e36dc40c4f5b903e1f763ee87d90dce0f0a7acc9e3006200b42c3859d13bd3d5e008800f001a0fdc2078987106a1fe27aac7b118153d0e3728f429ea71a047a8c7af0fb13d3e74b87ea9e9b1dcc17a86aa9e971d6c4354f39806200bc35a86bb1e7120f6143883c889f113c1b38199100d3d263938e171e8f14443f44f45814a04fa7a1c0310056137a7a0c5550b0932c6018802b19613cfe23e84ec9e5f1ec47974f3d8b3e278a797cf2f13c53cee3d888149e7325944f74f378022003c00687af0f863cdc4b74f2f806200b4008800f001a166c7974f37806200bc35a86b71e6b1a044f54b6f844e2dbc7868389071a362c4e9416588ea05942374f3387c60a92798c6191031359e0fc840b068d11362268d6710093cbe2c1898a9e5b0a843894f17904e261c78b8eaa9e5725dc794c0f3003d3c9e0da80ef005a00ac089812b13953c6e21e83649e1b0044007800d0f723c3478d4c938d7a07dc64987d09e4b06ac1f84f238c3e024a790cee510293c36008800f001a3c3478fc9851e3b166c00f4f1b9a2a262a78cc8651286166c30a4f178b36278a78ac59f12ed3b963bb8ee49e271aa4357877304913c4631f864110753c363d9883918153c2e2ce89e29e1338b46f84f0385fe1164772c77501253aa64f586d90d01330624e849b16952726467899e924f14d42e548dd8352117a3f8c72908221fc244ac1f919811cf639e873b00d9217607283568faf01a403387508fab1b9426f44db897a12fc59d40498846109403640458f7e1f0457f87d70faa1ebc1c48a7313fe136c24b804500922a341e08ea9162a12c43a187e58fee1fd433f81831391012602284db0f7e2c743e08acf15fe1f541c480f3062a1f947898b150c7629cc4ff80491616152c42c8ae118be118e20f842108c5216621988c506cd118e2ff806d0a3e1fd2024c4630bda1fe43fa841f0842147c036404589b62bfc0228b1500922a343f2c59d09662bc2024c7af008a2c543eb80490e3619fc0f58b290f822b3c18a833b0f7e2c743d9838907822a944d78227081e0d1c46a8b4506ca10c42198ae107ea0fb41678f0280932bfc26d8045162a12cc5788543094e2ca424b87c1159e0c543df8b1d0fae1f543d78389081e1674546804910b207ac3f2834690b329cc4ff867f172e1cc4591864311a226943f785cf038218da3f2c8d9134a15bc3f7404987122bfc2ce8a8d0a860d2446e89270aea173c31b862d0252369426e40459652136c24b87c1159e0c543df8b1d15fe1f5c3ea87b1071229c451c8ea907822a3420780f30fca07e444a834911aa2d1442e8049008a216477c8525135321a426e404987121f043df8aff09b6125c754825300922172434c489099921763e08acf07121efc57f84db092e3aa41e08a8d01e60c54207834911aa2d141b3843b1dca)))) (q (q (ReplayFast.packedGroup 6 0x118a024c00d00913b760068edc97c300345f0473d801a1cf239fc00d0e7d1f9600687e497d300345f44461801a118270fc00d1c3d36ce0068db29b5f00346d74dbb801a36ea044c00d011136b60068dac810f0034043403f801a00fa045c00d011501060068040808700340214a13801a284a3a0c00d0e8117fe00685fe986700346194d2d801a34b269fc00d1a7d35be0068d6e9a4b00346924c5f801a317a62cc00d18b130a60068c288be700342f94b97801a2e5a036c00d00d92d660068b589e0718244014ee58a2e141276ac2c51e653aae0ba81569d3317dc717c8370fe9355616182a49a5f05dc0ac4d1587220c5469787d099f319543e386b293d719543e186b293a719543b386ac805b18ec049802d0766274a016cb99134600b24e9ce011672098c15b8840876708947198696812707d4016c1ef169500860068041007e0c4c18a8317131225143e28cf8802307c418c834a801f0edc6aa400d8022003c006801f0022003c0068f43130a00842cd8eab104e261a010c0210022003c006802d13a6024c1d983b11e562612049c02d0126274a016c02d073a3ca2016c011001e00340168f431e3d00b60168f28831f3a645d0402d801a0044007898b1daa00b44f58d15130a1af43e8898f17b2063a68ac00d0022003c4c588391a29383e32a877d1e59362e30486fa99ab069c0834c83834e05625d8c6d1184127fe20581f9069d063e008800f001a173c2fb818e93ef173c651419d827610d40ce49f3860e07d4131499b87f20c5c4cd49ef882617643f649e38c1e201a4efc611186d275e3aa8804938b0c0c3cf49bf8882218241ec609100d063e635898681273c346c540638b8a14f43884031831a063c403402f903a1e3c40c402d8022003c006802d137e2612016c06300421f04016881f00620044007800d005e344c36c87430d021f6c4c383b7104627fc4e2845b08ba3c8c790402d806200bc4df89f7005a1d0c689406585f6092a031c031005e383a016c09313fe00340078011130e26fc4fb802d12fa3c340328063006200bc68986d9085e1c6c398868112ca2e044f9863912de269c4cf875512d62eec6628703100a20f44a24093804226fc4fb87c100ca00c4017882d0db21f6c3408965076e271422d845d0622024c7728d85170500b60108f0d005a00bc1d98358939f1fac4e5cbd911f5271e18d8908938b1ebc0108f0d001e205c40c8ee50eee06bc1258386937f271c0168011001e003401789e30b362ec44c5485185ce214249dc1d1038e0d1a428c2db08dd0d860518b4a8057187440a40218056274c4eb8011001e00344e5831d128a3c2c4c380211046207c41389ff13ee1ef468c8f23102a3c0c40c40218056274c786802d005e0d6c1fb89d706c227fc21e800d001e00444e5831d128a3c2c4c38f5300421fb44d2899f1356213c5dd8855139e201c23889f70c0a06d466a40218056274c786802d005e0d6c1fb835913ae0d844ff843d001a003c0088f530b9e00844fb83bd077e20e45ea894912ee25bc113862d0c0a30d44f189b301e623941b54021801a003c008802b13a6275c4e5831d128a3c2c4c385cf1daa277c2ed85dd06c227fc21e8f53138a26fc01089cf131e26344cc8bd9177621543f5880517f6201c238846f05be063c15b886086c3003400780110056274c4eb89cb063a251478589870f523d4c03189ef0b9e3b544ef85d31276186479383f710a226144e789951332256c42a8f1708620d844188bdf1c5e206c4b78f37190521463de882f10a22064318845903853c5e30c8f169e4f00ac4e98f0d005a00bc1ad4f179ea611c40da88310c613c2e786802d005e10741ad4b6f81e60daa4f7c02b13a63c34016802f1e163d4c01589d313ae3c34016802f134a26ac472884f10aa273c4fb8b6f06b627bc1fb8f2706d53c2e3f683f706b532c62e187149397275c4e5843d13fe20c4008800f001a272c5b7898513ae10f44ff8f2f1c5d2dbe4eb843d13fe1ef44178e2e93973d4c01589d313ae3c340328063005a0044007800d005e272c40f835906b63c5c4fb83bd12923c2c4c3842d104627fc5ea8f3919621ef468c896f13d618ec5b7875317063c8e30e8f229e173c5c4fb8eab0056274c786802d005e0044006800f06b20efc78589769e2f3d4c4e58011001e003478b4f538056274c78683891b15272e01589d31e1a00b4008800f001a00bc4e588e311ce2394475894d1246256c47e8999139e27dc1ac835b077a0efc1fb894912ee11c42378305060e06dc0dc89ef107232c45ea896f1e7227ac31d8f531a2a262a7a9c9c5137e008434c86970a5e2ce4420849d1cca19b40f785151c8a045c2ba4f39806200bc36c8f529a2b3d5468a49cf9e1a00b4017802b13a60d64008800f001a1f4479c89cf07763cae7ae89769e533d7c4e749cb93ae0044007800d06ce3d9c47e884f1e56261401589d31e1a00b4008800f001a00bc1ac8f2913960eec4a487d11e731af479c89ea9e53275c008800f001a3ca2795c9d706ce00ac4e98f0d005a0044007800d005e0d641df8f2a9ed3174c3f64f6793ae0d9c01589d31e1a00b4017835b07ee3c9a4f7c02b13a6275c786802d0022003c006802f06b20ef44a482270d9a27ba7b1c0ef1ecd37e62058df89ec3102c1a382b3856611ba7adc2a107e93cf629686949e4f) (q (ReplayFast.packedGroup 6 0xc3c14150198dd2137280bc59f155940563aa8ab49f931ba47e450138606059244ec8a711394046113822b03f53d162db85b1032a3d12807c61d16e94036555900b8b362ab2804c1bf0c6926a64d4900780ba09e402640ff81fe021a802c7e911ae30d2801c2c106214006057813e9fff0a1c3814ffd998a235c5994ffb84720a027fcc2470d553fde2238ff592123fce4d8880a996b32d467b4ff183aa0a427f7c85f116a0a3a7f2cfe50ae9065e3098807032e16627f6cb331fd7235c6d14fe98eaa373a7f3cbbb1202201c40185b105d614ac6334fe58b3a03427f1c59d14ed366631e8d989fc3122462b4fdf8dca13527eecaa9063a2a9a63ec38b18f93f6e4e487e8944f289c5484fd987160e745484fd78172055a76ec05d00263b727eac4d10a453f4e11d837e9fa305fc217478188b61e027e7c77f10291e063c088169f9b017400a80170026261a7e5c1ad17093f2602582829f8f0bf470fc05d1c3d3f1638e876915f13dd6020803f070d283e35c8a0e94bf0e5452f4d9b8dda366a44ac72111291ab602e817300d90f4e1e986ac8127009c0494d8b904a362a26dc03b09b5380601c8e0099cb0e2c6724c938746324a703c9ed1c0d266e1ce899a9bf30e746fc4ed18e8a3b424d1c6b91345002e241800a9b5314f46d44c898c863222738c6b91ce13cbe3b98f2e9dcf00ec7734ed59046328a121c659048527ae32e8f748ef31de44f540458f7a01120ebc2b103ad390617a8e4083cb079476a4d5583b63552628c05d002a004c00b896e942731445094fc38992369a66ac0b919a9284e02e8013002e00545094fc1835e0e1a7dfcaa1047e2c6260ac05d1829387e00a8e1e9f7b1f041dc8ce89f77111c6e14fb9881e32be1c58cae9f6f07643404f4f880a3d3a7dac0cd071e0d227d9c0e507760d627d8c4050fd53ebe21e8f0c9f5b1b143554fab8d8e1efc3ef4fa983b608527d3c41d0ff93e9615187129f4703941ad4fa1818a15fa77ec40f1dfa3e7e4d287ea987f2d9461f4f9d846e0dfa643c433190d3e6e1dd80e51af93bd64a68c0f1de93e66238847705ba0c227cbc4a50af93e5618a83689f2719040e3866e9f231f0c3b78c4e9f1f21ac7c6c761171e0b9c7c14f8b929a19b26bfc3151afd3e262a188ce9f0f32dc40249a993521f527c2c2b7057a11da15ac2b506113e0e31d86969f031c7431e8c790cde0fdc0f583549eff076410a4e1387523b826e7c43d0c761ae411380850d2d33fe142828303b20862539c16708e129ae2078315069102ee209805f8bba1fb202ec05f14e602ec02e8a6a99fb125c2ba4ced872e0daa670c3811b9e0df2664c1df07e92d761ca80cd081e0c545ae8a5e998f03341a74b678aba2d9a65cc20906b52d3e4d98802817720e405d4b3387fe1faa537c41108dd298e0f58b9894bf10f45b14a578a061712529c6cb1665292e5de88048927124c2664a47856e11ba521c82b0ff128fe0aa83f294671c74337405d80ba295a4d0c3f7069d027e4e58470813b123c25b409b82aa172a042c9ad1009020e48488e316c502062a584a11079017e41880ba80bb027404080850ffe3dfc02f8a630b36167c5298a3f0176291c52f8ced00ba18bc35a87cf19721894521883714de2684041809b146602cc758409b813e026c11f83b50505020e04e809b01060204042813102560eec1da80c51cda292c18a840f1e9d291e3648cc8864f211419346b1826604c4059810a87a71ebc35841098f8e1eea02fc7ff013a0204042859b14a6017c52f8e7f0c4a0f4c317405f80be02ea02ec7ff010a020404e862f0c4a3dfc084859b0b3e294c51f855500ba291c49bc0e50b0101763ff80850102027431786250aaa263c607894d1efe027c04d83a100ba29bc709857d018a036424b84a5126e299c0f581f714861b5c11c827e94cf19c43d4834a8213027404d8083010202143e883890b36167c5298a3f02660394030c3a11cd9017e02f810919f9017e67f898d17763dfc3ff805f148e027404080850c5e181431288030ea61d545338687013602140308a4f89ba21a426f40618d0e198404d808500c21e5452784d7166a12dc2aa858101ca331a527c4cd09262646248871080bf017441b8a6e80bb0cec4c68bbb131e2f643ff809d0102017c02e80850fc6103c5c08ca318f210bc38d85cf14ce18bc3028625186a200c4038a4b0ea610c421b8991149e33842e183ed02aa2d3c38841099efe1adc3e8810901753dfe40f80ba9efb0cac1948f7b87fe2af27bcc41d06560fb2503c7ab140d3dde42a846e80cb0e0c03283809eeb0a8c38b4f6b86b20d540bf8f6a9ee70cac1aa8f718832106c0364f6f865a194c1ac83550cfe1a040bf851f1ed70b4c0364f67903a1ebc3894f5f8f660fbc1fa8183058a01b27aec3bd077e01327aac905136d3d4e32986829c1714840c1806c8aa315447054f4382e2056279ccf370bfa34b4614841f0fed37262dc85b1032605846e44f378ff21fd42108c289e67253c46c8ef30ce13cbe368823d0d553cae52580150026005c4c44f29900a2fec01882df16713c9e413882516513c8e01480270ce93c8602d89730e553c7e3338ef2924f15544938c60947702f451d4f17947e005400b801312ed3c3618a838b06c93c2e3dc87b106fe0e0c0d681069d472bdc7518ad288c70fdc23b400d801a) (ReplayFast.packedGroup 6 0x2bd42ac8557003e15543dc87b119061dfc83b806d16a60fb41f7829d028a00543ba861d10392d4e0158af519061ee42aa85590aae007c3bf907700da3f544c78c0f131a10c422a845908ae2b0400a877516a607ac1049063155a41d4657840f15f92d4e5a285590aae007c3dc87b10a821ed45a982a303be2be46a68aad062a233c3218fc59f5a2bda6a6c7b901ce0d6a5a9c3f303d205cc10e907a8eff00ac57a8c831faa26345a2898f181e15642ab801f0f721ed41fb8f71155a1dfc218845507be2b046578b531e191dfe0158af519063f544ca895b0ab2155c2aa87b90f621ed43bf818302f620c431b477f803e30cc036877f040e0b1457c867f1c3a07a41fa86b515ee08746db86431a9a1a5a641c5590aae007c2aa87b90f621ed4034806b1da236cc57b81eb03b2076c10490731f8a2ab41fb8d15158211541c38c8307e941ee1ad8f0d155941de03382971f8b0fb41f9845902b11dfe151871313d61dfc2824f8f8d92284a697c421083e01b2627c4e310c100ae0158aff0aaa2bcc6278fd5131a2eec4ca895b131e2f642ac87b90f6a3ce457e8f8f07ee34bc1f983ed035210c47a188070c0a18ba7c7ca55143a278463c87eb0fda2be438d87290e4e1764389885f0ea61d9c402880315ee066c30686b71f1d00ae0158afd1052356683a8c5f083e17fa015cc4f1faa263c5ec85590aae007c2aa87b900561dd43bb8fc5002a1fac22c8d5880571ee43d887b500562be438987351726141429a88311e7500ae63c83f707e60fb40d48457106200ac00a4c4f9faa263c4b385590aae007c3d88287053a0a8c57c863d189e2bfc83b8afd0e3a1c0c3a98831102e205422c861d002941de6278aff0ab2155c00f82970bfe41d64148f36a0e30d54655835a989f3f544c7896720e21ed43a985590aae007c0ef87b105462be43aa8c4f15ed41c62ac8557003e0a8c57c863d050e1c0c38e8afd1e7320dc79c4fd59e1615642ab801f0aaa1ee43d885410f6a41c435a907315ee41dc5608c090d561abc83d853b20fa2bd47708a971e5e1d9c00a8af90a1218f483f81e9050e0a5c7ea83ef1ae6067c83a4fd58ea60fdc42b8afd084230a42ff806d1faa420625784de90af18f463c871d10ad41fe0f581db04020fb455683f7062a233c46a8346a0fb41c435a907315ee1ed4604855720f6156400f87b90966379434081db07da0fd40ba8c32981341cc57b86b50ab2155c00f87b503b208e454b86bd181141ee2189077158241c48398af70d6a15642ab801f0f721ec43da86ab0d5e1d4c5c2845903522bfc40289b3136223644b3907b03d20a1c151829715f241f4604cc0915e941f62a0863d11a21c0c18a871b0e3a2ab457e85ff1f4d41ee0f581db07e60fdc6578aad0402082483cca970d7a2bd283bd07120e62bdc35a85590aae007c3d887b5048a323c3558d3120e21ad42ac8557003e41cc57b8c8f0f6a09143d886ab0a7615543dc899320ee076c1f683f502ea320a83bc7b90f6a07a46d882971dba06bc0d09075a07e18ba839c6b50ab2155c00f87b50d761adc54b8af504063022838c7d11e173c2c1cb8ac09e173c2c1d08aac9e170e242ac8557003e1ee43d8907307063c2c072905320e141ce11b907187522a5a837c8370bee18da633c80517f6319a523c2bd148d0ace15c82b2a0db0e4c18f821f1e3541ae3b5876d002541a6834865b0cba2522834c7110e2e0be43b58e5ea0cf03642c05065a0ca2a6c35d8b0ca0cb1adc35e8a9c9c172c4c35e8aa280bb01747054f5d80ba3d727afc05d1ebd3dae02e8f6a9ee701747b94f3980ba3ce279bc05d1e6d3dbe02e8f6e801b0174006404980ba01225f0c05d17c11cf602e873c8e7f017439f47e580ba1f925f4c05d17d1118602e84609b6701746d94daf80ba36ba6ddc05d1b7536b602e8dac802b017400a401380ba004a00bc05d002d17fe02e85fe986701746194d3180ba34c2696c05d1a5934fe02e8d3e9adf01746b74d0380ba340a62fc05d18bd316602e8c589853017461445f380ba17ca261c05d09852e5e02e8b96809b01740264b8580ba2e12036c05d00d92d6602e8b589a5f0fcc69783eca0c700640ed83f31a5f06a46974b498d76089c5a487d0a0c31adc0fc8b99057a0d1a82fc6cf0ee2417626483d2a0b72c2441e8b28a0b318ec35b866ca0af1ccc38a505580ba17bc2f5806ca0a71ee42ab855906b2080401f4a338c7a28ca828c39f1dc5413e168835a9cbb017400b8e5ca09b20fc42083191bf1412e02e820f1dfe1a0428f8f6aa0931ebc3d885209ee301747b85047859e060c216504585a60b441ae49cb93962cca43cc8791131397e02e80171cbd3f2e02e87c707061abc7e586aa9ae706c46b95043871a089c35c863b03ee19c44a58953168a22cc5e3836504c611a41a350418f661edc3578a2f05fa092281fc05d0bea17e4036503d8e2e1c4417c82a4a077017400a8013002e251281bc711206e1c5281cc7af10261c4281bc65d05ee0a9281ac825163d3c9e7938b24a067209456e503180ba1d0c6a087e48a4301742598b2d0cfa1a0450f852105a201b2817c53309221412816c01d09fe0a9a815c05d09f601b42f481470b8d3f5e0d38fd6a05307ac16a502782f2070a812c5d30fd1408e41e8aaca043166c555501f82e218ca80bd01714ed4076178879ea037))) (q (ReplayFast.packedGroup 6 0x43866838b9f131e26344a68bbb0ce2439c87050ed964e2a945918b29162a2aec38e8c929e4f43047934c31963e2c4458c8b2513ae30c46cd50eb96e63672874c6711862275a72dce5b163d439e58787551619439631090e3906218b286bc6db0c2e10ac86b878f0c5943868608804a1bf2c4c58d8aa3159a2ae4821c3152085341e6838b0f0c862c3286ec807186219b286dc5c907c21ff286cc3151691305e3e18c16a1af133c29f50d5884201b2869c5e31d62409c31750d196d60d92867c06d09f636b2866c1ad034e0fd2865cb1b0ba62c0a5dcc6b71f062ee43e84a578b362bfa222c55b14ad110e22184451671432611290c78eb21a5a84fc015213d2de62118b78a18b15544938d050b95430e3d0879b05da0b0436e8310a183209c4118b269ff708047fd50bf8dba412a85ec7bb065a0cbc02150bb8f6e0d6285cc20b06b942de32686cb0d55376e09b8ddaa16b1c6c3898db89f1f19347c750b382020f2a858c64d0d921482857ceb307ad2da63bb8b68a15b1b5c2638b40a14f0ed485350ab8c4e15f2854cbdb166541763c1905ca14f1174852c10306f92fbe3b78beea147103c2384a538c9a294a850c4e10b61427e00980171305427629e81b105fe005284dc7710ee63b7284cc7a30f360b3418850979142218a84acc330f3d424e281903c9fff3ffc1f64f779eee26aa848c329075e337a847c17b0385423600b8013002a007a845c329075e3f52844c827163538d65f383d70b9e38d2843c04d09b93f4e19483af1fa5421603684b50af9420e32c8657007d41fe3558247142541f681f8580a0f708241ac507797b62f9a839c24708b60dfa40ec455103940ae30d902aa0df1db444ec30d0f3d0b860e382e1055e22727a5c75d1e95418e07083569fab08fc3e383829f8b166c57a4f3580da3c2e3cc879505a939de73b85c69de315546308e778b8a053427d806c9b97103c428846f068e3d8412a889d846222740fe4361904610f4348864506c10ade207882311fa26944d98f6d08e22e0465182b71e52059c73b49c18f6a1c644e08e409b6f11bc6d9cc11068d35b620f8d6c948717dc5214d97875e0ca47b54d5987560e5c53c4c098c6e3bc43164361881e0e2c18a8805136626c44dc88d911ca2f6442a836506ce328c59e8f61069224ec0b5851506c12d4e1018680925b1d544968c848eff1fe43fa874900910aa64ed863b17c900ae7858b53133221544c68bbb131e2f643bf8aff104a0aa457e802b15a615545798a55143a27841ff843717ce2ccc238846f0bae176452388411e512d4e3bf8aff104a0aa457e802b15a61ec43da8f0b173e1ad48398c0915ee1aac3a98b5317a3267c5dd8cc496a71dfc57f82a915fa3c2c5cf87b10d6a41cc57b87b518121aac3b38af9104a00ac5698b531b2e2bd25a9d07315ee1ed435a85570efe2bfc41282a915fa00ac5698559003e3794259871b0d023ec41048aac8eff20c41548afd104e00ac56983ff0efe1c6c3f589a5109e3c2c1548afd104e1f443d887b50d6a41cc6048bd115ed1dfe1548afd104e00ac56983ff0aaa2bcc2ac8557003e071452a8a1d13c215043bf8af916a6173c3f6899f12023564302861d0c3e16cc2d88015027604f427484eb05ae2cea6acc7b50a8200ac56982a915fa209c2ac8557003e1dfc57c8b530aee0ffc2e787ed133e26944278d590f62206440a82ff08ba1dd400a4d5995820e5c18e87d1119e1ad431e867d15e92d4e3d88d591032205417f877516a600526acc61d0c3e0054641c777102e318e17887a096a7068c318477f8ed21ed479d87130c3a187c14fc29f00291ace2fb886c85530aa44128aff103e317c2fb886d185205ec83742a99d321d24614860105522ab40248ec285531acc57a8e990e662be431e874b0e3600ac56985590aae007c2a0831716a6302435e82a9152e2f943bf4b5395a60fe41d08af90c7a150464182a903d6318c63742a995a60fe418b87b90a821ed40f48287055236c417b8d4d15fe10dc5a988f107a935363d88b6899070c5c46f87d1152e263c11c8dca96a7213c46c8317074231bc79a88d08eff07ac1008c6f15591ace2ac8557003e1acc10385ff0efd1ace35987430f6a1ff42bb86828d671acc0c1877f8e8638ba359c7b517c21a0c2bb8e2e805700ac4128aff103e209c6ac8afc805715545798a55143a27843da8fd5131e26345ec8bbb00562bd43bf8aff0d660fdc5a9843107be20145fd88071e721d4c3078afd0fd61fb438d85150bb21c4c57c87250eba21825a9cfd5131e26345dd802b15ea1dfc57f86b307ee26544ad8bd90ab2155c00f8a5513c21ee43da8b5302b610840ba8afd07ea1fac3f682a303b61c6c28a8af90cfe387439286b50dba2bdc4208a970eaa321464489d7100608947734b539faa263c4c68bbb00562bd43bf86b307ee15545ec85590aae007c3dc8b5307ea3ce40ac8db715fa067c3f685cf0c5d2d4e3da8c828d672bfc2ac8557003e15543dc87b10f6a1acc5a983ed1907076c14b8db296a710c4402875316a60fcc0d481588d672bfc2ac8557003e1ee43d887b500ce1acc2188805100e1d4c302903f16a60fcc0b8862e96a70a8c0ef8af913ae3f12359c5590aae007c3dc87b10f6a0fb41f781e1053a0a8c0bb814502e22be400a862f0a7a181429c88030d661d5457b477f8056) (q (ReplayFast.packedGroup 6 0x201c4d9884f173e167c4bb893700c1285e30c8ef081733bc430290370aaa09dc05c82430862125c17f845705ee114487d8e0f142e2cd43db815509f60fcc8338f710b020374036841f18121b9440f86b50dd2437c8948b27156e2a845658f57186944a6880898d1776201c88dcaff1e2b167c5464ef1a06e43d42aa82770172090c2228b671de23184044808b05360f8400f86e50dd239743168f0b042e24dc78a50f9872e1f4281bc2770172090c21590f7013618a450b8b350a7a005c3728f1c966b1c4438a87b507d2172a50bc2ff166a0222314c5c50b921ed41f4871684ef1b6c13b8243017218a487a8465048602e431490f50c321bae2aa911b0b8d09de12180b90c5243d42aa82ff05ee0bc487d913f166a1ebc3db84fb0112419c2c0813301be037463090f904ee1bac10b8c09106a44a213bc5550b0238bc1c280b301be0bc417b82fb070644a413b83ca8c5310ac87b913f0c52285c2e28da90a7a027403590368c5310ac31480170b9612dc3da806b207944fe17f8dc1206d44f64d689d6a2772d9c88f85c4a273004c29a809b8aba026a78ec9851e3a262a89bc93b1b9544d65908acd1636339c55151158c2e427c00b8013222a3f32899c617002e004c898d08d0b36262a897c617002d3a8e5608ea3152d44b66e387d0a2572b7455b831707ad44a606f80dd08520b5403640b98db602e2893cad3224b167c53d5123862e0fe41eb512195e2437657f859b164d3946048845e817302e42aa8e51048643140aa911f0b8a0f843fe90f50d6a43748908467094a0222890c5550c32171286ec6050862125c22884550c2e427c00b8fcd12fe258c41190dca23f3414245808aa23b0ca41ac5015a02a2aca88dc1330b01437631e871d21b9446686281331d61445e5908755163543961dd83569ca302e486281a90266394205cce2f0171349610b82d48173090c05c90e50dca349288ac82113093496692842b21ee10c479384970d6a445430286170026397437489270752397a88ac42b16ce17142ad8a1713162614885c59b2119440e5b98d9a9a4b10ac87b8d25002e004c4c5908d0b361b9472e50e5817210ac121843105fe115c17b82f1222a172c2e2815507c2053404490e521fb20dc3fd50eb87420e2c56550e5892e128c03682d503d61b94367910a924f43f488388071366213c3e890e48173090c05c842b21ee11942158d250c52249a692c6210b8a285e2ad855d0115249e30c85c88c53005c0098a17096d02e605c82f105fe20dc3d040b98856090c88a85cb01721712099c0b5124d02e604684d305e20bfc24b87a10d9e1ba437286b50862204440f91050c0a0e1487590db22060ca4403862903d626cc42787d1071202e409889e7016a349205cc0b9020e249c09951158ab61574044511395de44462cd8afca20f367459450eba20a341c6e390ed0fa2263c4c6894d181e2eec40290e721e2427656f8ab913b62a8a747cfc515cd2fce2cd8aea86f701a4035842c84870dec12190f5002a43ac747909d17e53a3e32986791d1d2fce3728bf2a1c3103c5585029840a0b525f9d0eb048643141f087fd0aaa0dec68285c50c0a053487a801508a2115c17882f70862125c35a8f270d9e44145f989370d6a125c79384af0dd201b481490e097e73c9c5f9910716512fce6ac910121fa26345f98d9ca20f2fd488050eb86f6090c87a90eb002943d60d881a918c143ae84e8243011a155400c90f52189427632e90fa84871b6c1214e8f866e0bec14ec29d03d1090e747837b003a125c25b842b00d6133c12186cf0dca06c400a845105e2115c14e8c15066e42747d390eb220e07a2880cd590fa143ae3da87fd07c2172a84ec6e90d6a10c44f58f27220a42743028337220607ac0f487b50b960f8486d88071366213c87487d107120d5286dcb29162a43ac79a424393d60cdc21890db0b9217140a983e90f6a1ec400a8c1505fe115c0f4824303d61b94880510f95362c345878ac513ae26b467351018d6a1ba487fcf27220a341c880867112962d945dd8b9d132a3cd4403910d21fe162c5758c8915d144367098a969e6b384c5524e8f803a006479a87b50cee12dc21580691d1e171279ac6db1e6943ee17f82f70e253cd61bd84cf003a125c25b842b21ee01a479a8019002a055c17f85c90e2243ec2e587b104861b9471782f105fe07ac218910b8d6a442c40f87a0a217341c88291010c0a19c44a58bbb100e442652b8af0a20f1ba410d510598622c9a881cd070c0a1ad43d0881f220219c44a58b65177626544038aa51c262c9a880cae715ea2c5487fc59b186143f64a58b651776265440387d1164d43ee00c81570b92005487cc2f105fe20443d04f359e6a43de0d881a90b913cd600c8015182a055c17b85cb0f7207a2493c17302ad0dee79a855506f6023c00c892721eb055c0b98580987b0c5c61e50f38c861a5a86bcad30a862b4279ac6db06f6023c00c801d096e01a40ab842b0c2e17221bdc091066e435c493855507d23cd432986790dba1b140f487bb06f6093a79ac6e51e6943c668390ef8ce2366c55a81f7153d3cd630b8f34a1d337143e850e5963e2c446cc8b249e6b435c49383e10ffa43940a683e90aaa10c424b86b50b8a13cc280806d0d9e1ba4316881f1e6a07ac10290e19a0e43b46188dc721c22c4c59090e91635) (ReplayFast.packedGroup 6 0x89c690514b87fe103c554514382063b728a0c9a5109e43fe3e890e98752430e54b859b1529047e1bf811f070d42ce0b38476a0d7201c8b38755206d41361208e1e9c7b38f45705037886e2b620d3c1af034e172271fce3f15e13f7686187129faf038c83e40638a02018a751c3a11575390681d8da3213d364619483af06a9357e28086170b8934368a08caba286357a148c3db07ae0b8c1484c61976627425b9d04d16712dc65698ac108663a8a05fc6db017d28ae84b81fa944f0c745654a0796e21f42059c0b3007d1c3e38882f90e2d1c2e56c8d91158d08d611a81e88dd707fc0f444d38a6e341205fca07017e458c152c8371ba90a7e21e8abc817f281c05f87b50aaa315c25b842b00d61c4438b8d1d207a1dac686829e849b10141ed41518cba0a7c38940bfa2b21ba405f41479d0213ec08e861b18c104760a3815121fe01b2074c38706fe42cc01f40bfa2ba281c36784d3023a02fc1268e8108561c2c2c08cab0c36171c0b980b51fae067c09887c9229603a2126c0bf140e09342578b730b0109362158e80817f047450386cf22ba3c9c05f87530eda41ac3b580151cbe314472e8f2b12c60ea41138bb8817f281c367915d1e4e047473d84d300c21ad405f84af0b021bac8b986050a0245ec152865d0e1e40dc8b8824d00da0c2c18040bf9e4e39ec25b842b00d217142e591730e22181409a80bf1fae18e432e90e922420f1461d8d95025e26cc4d88a2b11a2289c86b411d940e018472084af0b0204745b9878f1a1b186c3164ce19b8e32925b9c61b22dd1bee5b98e64823b281c8ae8f270d9e3f740308e410b0245cc28084af0d6a1bac30286fb22f60a9421487af0cba1c3c686821700da3c2c16a863718120c2c08e812519c11bee793876d20d6427c72f903b0df63972152cf270e2645ec14f82a5052a45c47e642a580da0a9406e8088a2f73c9c07380df00da389c4c18949128a1bec4c251738b8a45542e54e41896e10ac034806b0b8a172c0d58d9f017e3f5c00c906b207a1c543d78e41070d45c60098e5f20763974736896307fe237a8b7c5c70dd61ab405a90ff9c4e021a874c4b7085601ac1bd85cb042a04cc1ad503780d212dc2c080e301ce03745158c3b12de25244a28985131210cc5a44fdd86520ccc19a897d130e25244b1894507fe237c4c24d0d80d212dc2c080e301ce03741e59184987734347ee4a0780c2125c35a915d187615043d887b90aaa157462b84b708561b3c3748e2f140d28ee3dc87b1070e0dfc1d88a3a940f341c03491830c0a45ec5038add16222c7c5928acb0e3a40da503cf27140e45cc8b890e907120dec73d8d9506aa26cc0f5894f22de43fa8bdc60521b6186c30b918522d20e24793917aa30b0e041bf803f04823b728c1c5c902ae067c3174c3b9876458c7175181888e2afa8aac1ab026530ee8ae86b522aa1b3c3748c3a940f341c58a8ae1164e2bfc59491071b422c745528acf063a252c11383991d5e2e745a28a070d3130ee7938c3aa2ff2bf488cc59f151530ee24b90db0c0a44645888b1f164a2c646cd8755187544668ac861b2232125c8ac861b0c2e436c68284b70b9601ac03486051b3e04cc00c821506f645f68bd838906ba371a86dcf2721b62c9a8b8c9270fa245c44c7894d22dd45ee49387d1131e26344a68bbb1006439c8b387551b362c6a8bcc39721d62a9a8b9c98f131a25345dd917322de201a8b8cadf088e2b328b7d16f088e45c28bbc593121145d658a8b231652441c59b8cf6a2e72b7c58d8b21159a1d5459f5171a2e22b5a8b7d16f158945c66cc8adaa2df2b246dc8d92a2ab45642e291550855289e4778c0f144e0ffc69c50d3886e2b5a833c9370b8a419c869516d886e2b7a8b5c755198945a67938add086e44128b3c43715b545960fb8ab8a2c717b462b51618026055a8aec619106218b48acc5e318ad39ee56f8b2515462b341cc84331cf545562e286eb20cf023c6824d23a2521fb467b8d228a7f185c29f40618dca01827abc32b22b1018603084a722a91e46562839115610186833806087c30cc4084427785361c5a030c2770bce018213bc0610a3a1b3c13b9155091612248ae86e90ab610c424b86b51eae17342f4815307d20f840368b510f2207ac87f47919e160b54631879122bf14fc00b4f57a2aa3d5c030515d88ae116400b862122b71dd429f4e319c622bd286ccb17153e43645645159866e085a8abc7170e2614043a98b8f213d455603085e322a902e619580b8a2ab01848a9c6db18ad45461f485cca29f06b476e4eb387fe3acc426514d87322d228a5c7bb1a6e0cbc04351498bd201b28a2caeb228a2bc28a3c35b06aa0ec4075514593ae2ba20c0c18103060d6a88ec3af223909de36d8276a28716842cd8a7ea2832bb457d859d151144fe1d8911c9d673acc1ea4e7b95be2b3458d8b251cf62a8a894cbe715ad43d6048846498c70bfc63150678bc6018213bc0610bc6018462b82771eaf06c47ab912ea06f0c747574f5785e20bfc31387a09de32bac74ec59b15f1285e5778afd0b362c9213bc42b00c2315c2ad801b0b9a05dc0d4815684871e4416a40618db6018205ccf7106b5018613b90370aaa01843fe841f08420f8474e806c80c3285c81b90f504ee3bc405c9139048610c435a84a5003e1b944c18987011618142aa8e5d222a))))) (q (q (q (ReplayFast.packedGroup 6 0xfb414982c1034e005a0f1c0330916156c2e58e81091e018c253814d0c0a018424b86b509461294374806d2242078c00e82170486005c149830b05a9090e30281a7058246641f683311861079e187806c834f14f43d04147852e46448bc87d1124e32944c6911f0eaa2eec08fcc35159102fe2cd8af080c7156c74080630e1e005a019c6e50066047c2e080bf00c2051c0d385c723120f9c0f38f26834f018405f85c1023e00cc0a3881f0486069c1f1809b0b963a0404483e70e2a1fd43b4911487c7207c215800d03cb186479341a780c202fc2e0811f0066051c40f87f503ca3c9a0a3c81f101a1fec0a38b671cee26144c3829b1042079c4c14147901a051c04d8e810112186488a4147901a207c2e183ef07e20ce4150870d010e2d7c88a40338dd21bec03080bf023e00cc12186db0d9e17040d386b5028d090e4f585c307c9051e1fb81470f5e1edc121809b130a25f4020803f1292258c1c381f71a2a2622121c7b70b86338a0a3c4970cee10ac12186770b8618141f183f505421c3433c814722711bee08f80bf00c2203437486fa901b0cdc6a346fb8066047c05f80610df61edc1f683ef1ae60a6c1508155029a261403684af22651bee36786db0066047c2e080bf034e018435a84970df6090e12186788df7181424b86fb0b860fbc19c86788df7026c740871120d226144be89830ea6461a1f1c33906620f8c4c289831b8a37fc38946778b960f9c38b41e58b8219dc03180bf0ed2188c121871302a202240f28cd3101a3f721f2c33712ed090e311833902aa38b489c40338dd200cc0d3811f017e170473b829b0b8e054c2e285010d9e018424b86b507ca0fb461c8f5704850f965b383e5059e19e432e8dbb1b62005233cc98512fa258c4b78949225a07dc37d41e78ed23d9a019c6dd017e047c2e08e77053619dc38986790486047c05f85c10b8a14042e381531cee0a6c33b87131f8e19e40d39189055a2d9c36786b507ca454c4c28987225a263c4c68bd9177625bc04488f70066069c4be89850cee1c4c3a986610dda1da44c19157087e3b545c0880303361454395896d10d6277c00f411f823e207c3fa811f22ba3c9a08fc6e903ce02fc2e0811f1a02172c0a686cf22ba1b6c0d386b50ffa181424b83f7083e01b4257912104822adc58f8aa116222d3c58c4241a25a263c4a68d0719c2090480a867103ee0df654e8755153d079e37481e6852f2c545918a3b1651079e8ae86db034e02fc2e0811f1a023a04367837d066e018435a829707da07844d781e70c2e0a7214bcd0721da181424b81e387ee09048cc8b1f14762c9208fc6cf22ba02fc1be83370db6341c2e081a700c2125c35a85c50b8e463c37484e10856054c0a6829707da0fdc20f82cf21da18bc0e19195232e44b48cc81e3043a454c3d7811ea33344b44c7894d1a0e090487791650ce1465e55b8b1f164a2c4458c87551715078e68390ed131e26544a6895b03c6321434c858b15f1078e58d90f11619047e3dd858103c6047a8cad10f21be28ec8c2515d8db645728c8cb1f164a28ec588518f8b8a171c28b814d00d944ee21e8ac886fb1b3c2e080bf034e018435a913b0c0a340404d8e81130a25f4044896f12fe0df430c89830eaa329440f87f522290df601f804107120e441be8988a313170405f8e77083e1ff28c3c3a31949461658f8b0f156a2a7c56481f71a29454e14b81e88b831b9405f8f390b812d3e0fb839d0eaa3ccc5a745c180c202fc36d8555096e01ac0d386e9043601a4267842b0b82454a8b2d1651545454e2aa855d1e39447e21e8ac68b8310bc8c787b90f6a0fbc0f085c1053a18b43c7853e9a9f259c381497785460fd20d3c0bf00c20cac0d389770a3a15ec82a8f711a9e02e2887cac5087a443a4bbc6e512ed37fe3a98ca492ef069c05f8fa700c21b3c2aa858101be039c49b832b0d6a12bc37490e31ee201b41f68cbb05360a4c14b8153130a25fc89d897712de25244c18605222a0eb46ff41a7a2a61b9436781a69eff07ac33a4a3b9b362cdc63c465f964a2a8c58d8755230d09065888a9b21ce461a0d3c6db096e01ac05f8fa700c2447c04d832b092e1ad48c786e921c6464451d82410f5e1ed432f85c503c63c9c8c490db0c2e46548c283870762069a51dcd07065607ac10a8f7f03b60fb41fb83511e4e462486d867112962d945dd8995134e28ec2e2860510063dd43aa8c7916353dd658f8e13153d28ee3d8837f2329090624b80bf00c2447c7d3809b0db612dc374919100d2133c871918f01360cac35a8f272312436c51d85c50c2e3c7400a829d0482465251dc6b521c6436c04d91891e4e0cac3d89195228e28ec7ba51959862464e826859b1fd32bdc54b8af91fd22b02826cae9152a2bac7f48abe986330c4664c43d159528ee195904d0b82332451d504da31e172431683e70f1e07a429f904ca32327ac78e518f82a6186c2e4518d95d2462e2cd8af6a3133a3c588429d853a00528c3c3a91949438e30c90e2a19f1da4867511f8656145c2158f710cf20fb465d80b902aa1ab414d8297223d069e0d38106a307091c1bf4133811e04ca8bdcb0d153a276c5594e9b9d362f9a798c433158d02fe37280be905f1ef44178f309fd73fac5f34bd197a22f9a8b8c7ed07fe2b8476a8aa8a0ef41dc87f516f95a2458e2cd8ad29a43) (q (ReplayFast.packedGroup 6 0x329434a8b8f1dce11ec48680468cbf07dc51944a39536327c56242418db6341c35a85a5094644b44c78995129a259c4ad824114da2c6c5898b2122da2a8c32f9117157232146449165079a10fc44a8c930a5a159e77386710e3e22dc48d847b1e0213b45bf42418d6a1b6c896898f181e2f644a68dc71a0e09042aa8567161e2ad454f892721de103c0fb85cf092e3e841a7456784821ad436d912d132a256c4c78bd917ee1d546448ce10972181414b44a992ce2f6467b8d5b17190a5e2aa8bc90bc618b43178795033e05c403081c309ae048c2bf42418d6a1b6c896898d1776263c6078bd9129a371c86c8bf70eaa331436d86b5225a263c5ec8dc7129a303c86c8bf70b4a12a4251824117b2253418983311302348c14b856715a1090636d86b5225a263c5ec8dc7129a303c86c8bf70b4a12a44ca895b094610c4683884b04823214644821d09720dfc1c383cb0242135a425c7b1109543666838b0f156a2a7c575892721de103c0fb85738ae60d3a425d12d131e2f644258bf795662c34597c40f18f5212e896899512b6263c4b38bd90b4a1d546428c8919c20b9c296860503363cb45fb85911212074442585cf0b8a13845c68a5d15620c6c26d484b8fda33dc87042418db61ad424b8033165e09043ca85cf1dbd12a6896898d177626544ad898f12ce2f644a684a31a0e443c25484372276447c89a90ef1f1a28cc400871d190a322467b8c7908f6144415c81c7171a1c0c296884b051d41de2be8af0a0d7365c1bd8d90a0d30ea41d58a74a07b2b643aa8ada9cf340f410885f31cf140f616787390c9e082402484fb2079410e5e0865101653fa66628ad09a13023c30d8d089f1325ac4da4f678e86179c7174f57820200fa796ca55143a251a78ec6450d292cc62aa8b309e1705dc2e64eab91e226cc1ea880519b70a1c66d4e81880a0c5c1ea4e2d8aaa178c49b4e17926e2a12384c54315f5026e1f987090136172c3dc855b0aaa0fcc1518f1c9bff39dc2e487b90e120fca6e2c9670e0133266648b269693116422a8457002610c422b84591e56314472e8e5f1cda3f341cc8315169136c64728f0c96eb18845ba4b49904e2d226ccc4e10e0d12a66e384a92276366251fc339147d367e7d382110be5366686c8ab49aef43ec0d88ce2937b26f44024d5b8b9e13842e24d4782aa2d9c7828b869a2b2e1c3184ce380263972669c76d1e5930c687d8d5a970f17948a44b5f8a021dac38849778bc615542be49498aaa01842f1857c8cf313f400b41818302451a251cdc7225a26344278bbb0945133e65d83f305ee0a9a251c805202a123c4eb8a61145227b415b8b1a891f299451689f1056e2c820f2cb1919122c7a0abc55b002e054c2e640618d9e00ce01985e700c1027658c8aa1091e2c42030c6e512921b6c019851d096e156c00d842b03ca17342f4809d00c2055c0cf8cd080c30184019851d12921b6c25b855b03ca133c04e842b0b9a054c8ad8831002e09de3bb881a813b00cc28e89490db612dc2ad81e50bd210ac2e6801b013a173c24b827702ae067c31a8d1d0d6a207c8ba86e912ee45a213bc9490066147436d86e9013a10ac25b855b03ca17a403682770b9a054c00e801b099e173c03084970d6a3c9c86d8b2f1ee20cac1f682c3094619e43c7863503862d7c5c383b106fd2e1e6189193221d2d7e8a387c8965f285c5979191169f103c55b4b2fa25a263c4a68bd921e23b5455844a38946092a4c4c4371c7925f63f68a1692ef285c83b916e92df2a541138abe924f2c8c76a8ab48cf3156c2e681530cf214fc6bb80168e1b166c57446798616457a0d3c0b906560b0c0d345bb858a1c5a0f2c6e503c9128e17a84a283cb00cc2f381e4891f410c56541e58c3200cc28e85e900da189c493870d1292123c2e784970d6a0c2c3d087530b76079479386190c0a285c8ba880313622f6469141e5929200cc28e85bb0dd2249c38686270bd201b418587a10ee60be424786190b7a173c03084970d6a3c140f283f1083219e48ba45bb894e249a247c927091e00cc2dd870f0e1925262528927806614742f186db096d1c3630b861b002d1bee37d8d9315691bee6c98e17153d00ce37280328cf3341c189833121be443c877904d1fd23e244a5414790061d5408f40338066122c2ad81470b890a5e8698d9922d9051e019848b0ab6006c0a382970b963a0475587fc852f079430c82968cef10cc56b42978066051c245848f00c6129c2ad85cb0036367c0338e811d5645cc302801d092e1ad436786e9052e08548be9168852f2b8459483ff052d170e83588028b832aac0fb8a94828f3ce40a344a98fa226345dd8ca5100e1d5488f414783ca18640a344a385de0b520d3cf7107d9051e019848b091e018c2ad8e810b96069c3678146848730d45624147829a090c1f384a7028e128c7b841478d6a125c1fb87990f1e018414b91910c0a46640a38617002e0f8e11d83008487018424b86b5094e090c19583ed07c62c9c8838b65132a1f44884838909520d54161806c87c70cac1f68287094e341c24b86b507c62c9458f8b191622366c38e875512962e1c38143e386560fb4251801d00da0a4c252913284871ba4253801d042e128c0368f0b052644ba0d3c6cf034d078e1cb8b2e834f00cc245855b0b963a040a6806103c60cac251806d1ee2) (ReplayFast.packedGroup 6 0x263c4e3898d17761ad44ca895b1f1a18ec5f885a514ea20145fd87530b363c6401883a90c0a06644c786b50c7626544ad8bf1133221544cb8885131a2d142d28181003d046e14d806c803f253473886b50c762fc45db8bd9017611d4238884110be0ffc48983ad1c1a242444880a70142001c260869904aa096c337811b0e362b4c53f801f170e01b44a3c1c10c5d007e14d8e2716a2007a486c73509f6179429148f78132025c218843708ee29341fb83ed101a0fbc14d8155170e111447b4257931e271c4c68bbb132a256c7c6894d1ce22edc31d85a504ae0ea44c68bbb17f629444ca895b17e22b8c3098b39108217064cc8855131e2f642098a730fd9095e528863b132a256c5f8898f129a20040cd8f830d2a14b47738947121a12f40238e6504ae17024e3cbd9129a1c9c7a390588b8329444c7894d1ce22edc4cc885517b23ba402384131cca25f412a90b2805b1ad431d899512b62fc44c7894d176e22c460786ed1096170455c8aef22ca0e8c6708c93076619c43af8513093600b43098afc8b831ad431d899512b62fc44e385c097e300ec01c8698938f26345dd85a514ea2fec2cd8aad0c76263c4a682411ce22edc4ca895b17b207dc02f86711082217c431849b12260eb470689c7108529d631d898d177626544ad8f8d1002066c7c18695007229d2425ca45074633d22e0c98d17761ad44ca895b1f1a263c4a68bb717b2213c31d8aab1432170452883a31e9219c44258801056d2cc636d8e8e94df0c1c5374a758a5a3c6202fc41700bd26fe3168737170d016636d8d0700b22c3c7788f75131e25344bb80338d6a125c65080328b2f0b0c7d44591817626fa2b3ca4713450eb6004822109821a62120c49d0e4e19b20c0c2270d320dac2cb8199128d016612086db0d6a016454e8b0d0ace16441d68b1b0302268640389b3109e384a2c8c98f1c250eb64f68a2914c225345ec8a331b3633dc63c81f5092e14440b685911366213c3e8856d075a2ba45988a848b23217c401880708823d2a2b3cb0d1a0e1ad42d28591131e159c58d89158bce20dc3bf41818862447c81b8329083a3de45f88155029a30a47d385f30bda0b0c0c045918fa20eb45428e2d2319159e38e89ed14c225345ec89671466366c67b8c79057207bc288816d10ce016c45d891f03a22e34382875d07fe0a3a0e8c5291e7d016612086db1a0e1ad42d287550ace01644e68a4103a2200c65289b312b2213c644848515460eac48a8a74890b200c4d8896717b226cc4a78cb51466366c63c8b8d0a220ae40b685271bee3cfa0e8ca41141216440e883ab14ea121448ad0ff0aaa17b449b44858eaa26345dd8cc51e722a4a0e8c7550fa22ee44c78995131a256c5dd8c8913ae270c296843f033601fc43788ab122a08bc24281d1121116463028a41139a1d5455185910fa20e244d089571912162c54b49a1879e1ee42544591931e26544c6894d17b2256c5dd8a331b3633dc63c8c891f1a275c15c851102da3ba202ccd07075201621e7c94d17b23e0202cc755067616943e88bb9194a263c4ca898d12b62eec64483cf00b2331479c8a4c80b3275c0cd852d12ce0884113822500721d54773886f116e2454662848500b224221e7c7d1131a2eec4eb899512b632244c7899910aa1d545dc8221044e0894652833b1c0226842aa86050b4a0f3c2548a6c879f066c296896717b200e4773886f116e24542428909079e01664498059051e3862242c52d0b2212142604e0193ae066c296894d176e088411382250eaa22f4218896700720cec2d28e011672025c04c8a4914da11dc1948cc50e3a0fdc7ff8a4c9c03259c5ec80391c8a242444983cf879a0f3c63c916c9127246c45b889293431f444c78bd9129a1d545778a511b3633dc288884a8acf1b6c54d875504821ad474783a90aaa329430285e320ce15f2120c6db1a0e1ad412087e30ace299451689f1161e2c5c55a8a9f192607dc1d1871b0fa201844c78c0f13422bac6f1c1f707461f444c7894d0ce2126c6498513132a256c45883b3133221544c68bbb181e33843af802d0882378a016c3a310d625b4396805520c20c6c0164de3948e1cb44b6897110d6219c018840d08e133860fb83a30fa2263c4a68671093626544ad88b107660e8c3e8899512b63a8434a8697131a2eec4c78ca5100a14b40cd8ee71c0239144e345678db6090468386b50ace2a745598b0d192607dc1d1871b0e421f44030898f181e26845748ab3153a0e8c58681f719c126862f68f410ffa03144d04ce18fa226345dd898f181e25344f68a2914c2437c3ad8ce1100e11046f180cf081a0d3a670c75b0eba1f444cc8855131a2eec2d2880121da166c67050ed806211c41fb85e721f9437e65290db8c0a3e8286cc19f02e2070a7d0c5e71ab720dc3164ce1945229844a345678eaa090436d86b519c218142b385550bda11843ca80610af9159e896899512b632144c68bbb13ae0b9c3aa8ce1191214b401c88b1131e259c607894d1b8e341c2d28e8f176e159c5228a8f15563b9c6738ea1086e22f445b891b1c8a2424449c893000e13b438087070e423c022b3c2e7033614b401c88950ace290454a886b00fe10f445e885f1156033c008822e8acf2254173852d19ea10dc64981f70acd2dfe7808706924f178c316484b973e26345dd899512b6))) (q (ReplayFast.packedGroup 6 0x1c2638488d08b7f0fe41d0846e8ae72b4c18b8aac893b059c7cc448586663e72222cda31551007e374801e880f3e0c173880481371cdc04d42a58832082c1958354852f1ca420387ea84b73bb442f41518cba2d7c0a8801483cb007432d909282a31db40a8409d82f618ca04dc419061e0a6c10582d4803f026c04e874b0be61ccc3ca801f0db63cdc152409b813a1e5400f86db16221ad42d28b250136121430289270939026e00f809b15ba2c9436d809d0e362c4458c8d6f1fda056c55086050ae62c945768add14d227d45988b330b7e267c2ed8bbb10822d9a04dc01f164a1b6c58886b50b4a079400f8b25013a1e5438d8aa10db62c4458c87371ade1cd404d8bb711262ada04dc6db16322c44550825b029a1ad45c3809b156e07dc4be8b2481370cac7b8809a84b718140a68b871a2a05ec6ff409d803e1b6c14b809d04b60a9656e8aa116222c6458f8755198a26cc46c89db0549096e79c8296813b0a5c030801f15421b6c588890d21b602742f687fd04b63d0455b817f17ae01b420f8adc813b007c36d829721b62a84588809d15ba2f5c152c915156d027636d801f052e01844868445156e252404e8331054a06c42288ce30a021dac82b8b35053617ca4a4c01f052e1b6c030890d088a2adc04e8331054a2dcc22884530f6a2d7c671409d95420e7458881f715da2c645658cc9013a089c18a8f0d11c6303c2b8834a888b012412d87f70be61e3c14d8e2716a2328214bc01f0db62c4435a85a5164a11140f2c485093a15542d286b5090a181458f8b190eaa12a44ab81e509720a5a242cb19163e1d5453489f5090a200c4d681e4893b2bb455086db16222c9458f871d16321d547fe8add093a224e62d880d966e2e0224ec6db0d6a16941e68afb16322c4458f87551b9e2c94598863b14d228c44fa86110c26150c24e843f167222dc406828f1d4207544c08956901b1c74381885712d2104c4a7880c893b2c6458f8755162218ec5348a31220a275c24e89b3136225644688967190a43247508893167111164a4844496e7114c2288ce30a021dac8a88714969b197419b8dba888b111436d801f16322dcc36d801f15422c4455b81f7164a2c6435a897d969e0e745988aed164a18ec5348a3113ea2bec2a1897d0c762d344d98c37117d2d3646c8f331dde23441a7849b06362d32658c3391a8d2dce5508b1115da2adc592863b14d228c44fa86b5169e0e7457d86110c26150c5b9897d8bb6090459b897c96e72cc40fb863b117e23644ac8f3311a20d3c2b3849b0636033c5b948bf934a0adc2c8c43f0b2111160308977088918a63af84bf0d29111600f86db16222c6457686ed164a18ec5508a69146227d435a85a5166218a42228add1fda368c7f58727136626c42ee895900b6218c48f8afb117e13c4293875f0d2922fe31d854312120c941918843093612f445f484b88a611446714445910a3dc442584450c36185c6718d770542197432d8ca1947e2612314c885164a2bb43028b310dda29a451889f50d6a111456e843707fe16fc2ee85db10822d9c4d989b112b2159c75b862896cf10dc5348a3117f620143b08b390c262bea598ce71166e00b2314c94d11de39c4433884111762ce40ca83d91fe20f5a2dfcadd07fe1bb431d8a69146227d435a85a50fda2f444d2899f0a621d844a7824115f6184c2a18b39119e246c192832309e220fc26d849b117d11167b8884b065616fc5b384450c522614280865d0546334c1f981531cb916fe5c3829b16a228fc1f989850b7e27aa53ac7d1131e2f6459e4059853240a200fc059003e29d439b87951ade41545984bb7a0aa15540738580966318dc0bc8eb094eb252400f484b86563dc4425457f812e026423a45738aaa178c5e4862d0c5e357c22287950f1e05c40cf8061052e070c0a8857f01b2010a00fc01f231906062b98670803f01640c0801e932f004c72f490d8e6613ec2f88522854b212c6b690d484b701243fe41818bce0a9200fc6db1d1e430c1d480590db6221400f86b50302096c47bca51075b166c52a425b8fa226345dd8da3132a256c2b3863b17e2263c4a68bb704b62bbc5718ad1138e39c44ef8ca5100e30d43a9843108822afc59c83311082056c6b7806d053632c4782425b8fa218ec4ca895b17e2263c4a68bb7131a2eec376880711ee39c41d641818db61ad43e8899910aa26544588059003e060412d484b87de0fb40a6811a83031ad40c0884a84b71ad43e8898d1776368c4ca895b0ace18ec5f8898f129a2edc442825b15de2b444e38e71194a30dc4038c350ea610c42208abf16720cc4420815b1ade01b47138f05053605545a8898a84b71ad431d87d1132a256c5f8898f129a2edc44286ed121a39c41d6825a921b1ad43e8888511ef26544ad85670c762fc44c7894d176e26345dd86ed186e201c47b83ad875a378c55c48f797b2271c2c8401fa1b6007c8c648858e6a0184486480d8482210200fc01f218506662cd8a96805b1ca420887ea803f2cc470986db166218ec3028059131e26544cc894d11622154019802d0676066400f91128acf08943b08f82875b10c48b6832b1ee20fb440683ef05360854356835a84b7266442a898f129a159a12bc5150cd9007e48686b5003e095a0ccc3a90303026404a86b504ce089c52483290132025c47b8474803f) (q (ReplayFast.packedGroup 6 0xc341284f0f886e208c1ff88fd134a26cc2378b33100a0c0c38d8f0e9f3b0efc3f0482f905e00bc7ce9038a0c30f043f050578e8e19f27a3c4371e8d41561c5839514ed40e641c87d90fc218d431687af135207045c38b97186640a616487a48e1f1c3c6aa8716a03f0efc6744fff878233a27f8c8390fc23fc44d44f4787fe0c5c7a34c7f863a0e5463f482f905e1f0441c802f0fb13ff65698f418b3a29ea417cf41005e20bc7f8c8390c6a18b409487d509ba12248ac482f805e20bc4d4c8390c6a18b40be8b870386023c04689a91fdf1e943d187370f0d20be41c882f17061ddc3a6845e9e8320e47a04fa990721f8275cce731d720f5a7cec02f17a53e0618e88c51a413de646882b69e8f0e7c0668e9f9d3e0ada0b9c5431b4637444d840eb816a05cc0754f41805e1f822f9c83316f217cc3bf4bd797ae2a2a78cc0b313cd326616482cb06b500be372802e979b32641b54b5f90463ff25a1d18115a126fe57f875515f1221680a8aba903b439c58a478995d61d54578474d834618d2017c01f023a00bc40f87691e7620543d78b43103626fc44290fb170e2072017c11d103e00bc3c4801e8be31d342f887f4805f047440f8927023a00bc413911286db166c568402f823a207c58f89270dd22a8400f811d103e2bec58c8643164a2b7435a8aed0a861b6c588836d0ea61dd40178acb063a2f321b6c71d0c8629a44fa8b5f10362b2c218831d044e260446688e312ae2d941b690c918462e6407c80f703de136a785c8f107ad3ade18e83ff166610cc857474f8e9e081c3414eab98de2ad273dcb171592348454f4e5d841e4472728c08f1ca1389e0ba806c9c3339b4637903a974711bc23882d903122e8a12bc51104ad37fe558863b156532f63218b6696b332f47c1442d96b20b142164bf7834606b40984bd795de167457e411d8db604725afc7c50f2a205a507ca0f163100be3e28b5f005e11746714b5f8f8a116c0174b498c9e2d7a40ec5c70c66067c0b8916089e713cc036469795a225bc6e18abe823b007c34b881d023912a628f857c823b007c30c811d003e2c9458c8b11169220c42544b49823a007c34b8455164a2c44218845708b2338c3ba8dff16ea3cec57d87af16862c7c5a48acb163218ec35a8cf7134a23944ac86e915420e4c1138b578d32163c1b54b498b9e438a5a1c50116ae3c2c5a14697803e2d2430c801f10521e22254c02f0f6218ec40d86970ed212a44ab4b579ade2d7a5a4c11d164a2b7458c8b110c76007c30c883115f6397457685431692206c34b802f0ed2255c3d884a989522c7a5a4c3ff08621e54565831d11a223c44d283d718f22f9c09a8b1f0b9e1da479d85c6922b20c448a4a0f9a422b2a34bc6b5103600bc3a987c50d2e2b2c1138bd68f2b1f1422e845b16ea338a254c4a90ea6206a251c3a31401047672e8e8f023a007c7138dff09461e5472e86b50dd2438c2e79113228233da08ece5d023a3bc23cacb790be61e5248ac619124d128e00f86190946007c713811d0d6a1ba448a90e30b9e3bc473d845588aa386248ac01f103b41d42f9874b083e2d5a251c01f0c321ad4374912d132a256c00f8dff0bda155471383cd023a341c40e87530eea2d2401787c51d6e24542518b0c94171c844d1481d903a3adc896898d168a26544ad898f1b8e0f346838555122a2c3454d8af515622b1418a8a0a922b39ec896898d168a26544ad898f1b8e283c2e785c509c244b44c7896717b2253468390ef17ee31e438e8a3309523aac014851102da1c1415c8759148a245273dd12d131a2d144ca895b131e2f646e38e7b17b233dc507cb1b15722bf45668aa3062a283a75bcb21156a103c8c243638d320d8c4674eab881e31e240ec7c5103939ee5898ca31561389e00f8dff1c4e18643c4c5e70f112dde5bb87c51cbf023c048877508be206a3c4c7890f6211823c4c8150f1221b2713cdff023a007c35a86191cba1ba487185cf1cbe39ec3e28b751c4d397e8a08d229cbb007c30c8dff124d391622d88169c4f1f1440a802f0eee11747e64e198f8a00ba700ca9b1a422b123c0c7c50f01018e32d850300c537fe418801e910b1da430c8831102a1e843d78a1a823b007c30c8831110a26fc41887690c3220543e287af1e76206c81c90fb0e26140c08e8dff0b8d047608e83e908bd37fe5c382c10f4137de0c581ba9917322c4eb4de39cfa43126e0c2f503be09426ddc0e31d6135de1d08ab29adb10dc1fc83171d55351e1dd80e1038235f268ac39118e9340e15181e899c319740f449ad874229da019c17902f60d5a00fc01f164e00cc41b85e7135a4422650cd030fe900ce37486db003e2c5458e863b164e3c9c79a898f129a00cc4bb91208f2b3e9c3ca8f36991b08745dc497d866e454a21ac005064607241ea83db086a05024a4c4bd119524560e48fee813b0cdc1f9401f8db6007c4a48b19162225f404e8605103e179c48a8ab7191a2b7421b8dd5206a1d5440589b311b2276c5ebc6e9154102765eb897d003e207c2f38ca1013a30a2650c5e70fe932362f38f3697af25f400f881f19192ede17b83ee96e7407c2e34b67862e233a5a8c29307d92cd647183648bdb17b44d6cc5f1baa1fd46148d0302ea43147a0497d9e4e007a4a4c825003d24366b7876d1b8115ae4a68c0f0ad62422449c01901d5) (ReplayFast.packedGroup 6 0x3d4621e83669e8344f46444f1d87160e4c5474c75871631d2787c20d0cfd3ace167821a9c3f11442298e1f07053a5e169842e9937326c4024e8b9d2e1fb251fc321108508562cb8215059e28fa6a0c7451a8139060338211172d1b8637083bd209537761958f711ee60d5c10880e100d9367e32787391b3e018634180610cfd363678282a699b712f478e4c138f820edc6c64361862a0e2c1b082ae922f188c451c459103120be18a88d08be7215423a41578a06055a2a4c807100610c43a98b4c855f0c5421e838b1ef1018e0318aa9105e185c372815080c7245c031882f0c2e1b640a8c8390fc23d745274063922e0abc03185f31635018e5748b0d105e186458e8af70a86186c30b8c5114c227b451486051fd63fb441185cf0bb6177438d871d0e52217c58b883902a2018c0448c1301423c442a442af922e17cc41786190c2e186c30288a315fe2bf457a908d1fda208c6d1871b0e3a26cc41c8af911ca1db41578c13152e348456048a3905e186466d860511461ea431d864316262c5452e89e91fd63fb421b88231b46176c2ee89b117b223bc7398f209147336c41786190c2e186c3028839182620e42a18ddd1146208c566831d0b3a242454588e31f3a34843738aa29147150c41a8f2b11462b326eec839159e3d4418e8f9d12121b9c4718d211549336e2f9882f0c36185c2f8861915e218144518aee922f20bc30c8abb0c36185c73686051146390455c48a399b63fb241ac31d122d1c2e10790668b2b193c745454995b22b1c6ee870a899b1b643f041e58b2a1a620b9c1e50c36185c0b984cd15b240ec31d864315ae152456d44cd9146179c41a84cd13f7375468348a38f52186430b861b0c0a169445189fb13da29846288b1d16360b5c81b8feb1fda208c40385db0bba26c45ec88ef1ce63a0443388bb03ad27ee2d286050c32228c30b861b0c8618ec31c833b10721b943f08eb313f63ae438d87311fda2c8275cc8390dca1f845fc87a50cfe00541648273042527ee1c4863b0f522c4c52e8a2513d23d1c78789fb11ca0d861b08f1a9d67427c58a8b230a931cc45fc417383ca186430b861b02e62b4c86b903b15c22b4419d85491c83179c41a87f50ff20b4c213817b106a18da2a4cadf067620e45fc86e50e361f845c089a511a230ec1dc8f4082e715240b94d6d9ada1f626a9c7d90fc21f041e14549906a179c3fc833b0fea0b4c213854782f618da0b9c1e50c36185c30c8605062e1694451817314aa2bfc4f08a1d15fa3fac21b83f91046176c2ee8da3136626c446c88d117b223bc2a485470ad239cc1ea834d10c6072442141738a8605cc40f8d531c822ca458984371ba226c440587531fba445a720c81f10462c543728beb1adb01143f04d53903e150c18b8d531ada233c46a89db1b122a8a6b6c81f0a860c5c46788d51046276c6c48aa49aa7150c18b8d5315160fe45f28c689aa7150c18b8405119e23544118c69151905ce2a1831702e6233c484899f13622ccc7208cdb8e362fe641c86e517f1262e17987a4855f0c3415748a3862e29444ee8af115de0fe44118feb086e3fb46d1851513622f644778eb88be3004c00b8015131505ce57e81731651133641986d90be10abe373879c83cb3e844178b19005e0abc31d864316222c7c0f288a31e4d07964178b19055e190c58f863b1622191c3228639164a2b741fc831715da28c453489f5005e1cc445181e5164e35b446c84cd0bb6177463e44cd886e2f4466d8eb283cb1cc44178add005e228c5938d6d11b22bb453489f514623d1c5448b49062e0ab46fc81e5154213346c04c7d90be218c41d88a101920d241a6839d03f9228e398843590621da43cd42af905e2b7459283f9062e2bec5768543163229a44fa802f0b4a233c3d688cd133e235447a895b18d22a2415787eb17ce02ec28a856f06920d341c4839d03d60aec550884910c6012c44688a1050210d410e81fd0cd2354c34c42af95da0c5c59285430f5a23d447588cf11aa0fe458c85a5103e3c9c7f08795159643ac5078433195e31f4786822b1d0230f415781fd1146388c44680aa8f2b1f143ca88189fc32bb418b83f918d22a2433089db1542012c87184dd1fc2137a2c8c8230b213f763988fdc938f20844e34c918db640c2016c82300592de63e38c908eff20dc5bc8d2d0efd43461b380f901ee434245fc823117d0d8601c8360a1b71af477e4f2981323ca269ecf231a793ace18b8eb29fbb193c7ee499d9e462672598c8231661133e19584ce97a3208c5e84feb90463faa7f6c8231fd9401641190049f1b1adc7c64d6b865635aa5bbc82916ed159e35c8566834f01ac0d3429d866e0a72864c6432191410600e90409e9f0c5c7a74c7d862a31f2486c067121941ee3e39182849b0c5c1264bef8f862fba648c659192141ce3e290729f5b19347d64daf8cba36ba4c4c3cd13111d3e329874e83a3142c0e84a538f8e294a816c32d20f530be3e08c2e9e8702448164f3f8a163cfa768c64d1da1067e0cf8f429dcb122c772405d85a6017286ac097013211da721c7391c851d663ac822d21e52d263988b48a18b02941484f5195fe2b845468e3f159e0c744628c7e8be33d442f84ffd9ffa2b42857c34916ce23522f8c5f10e861f92640c54f19013dbe1048f6ea1271d544c089b11009419e7b782850502)))) (q (q (ReplayFast.packedGroup 6 0x2fce108806c883f1fdc3fa841f1a592f1632589089707103c74f4b758caa1b5488a417382e6141a5b9c4c7094e136200fc02f003d2cd62a2854315e5292e10082370501042e00d810a912b253451981f1112a2f6431e8cf718f2095c1a084171212286e43185511cc126163268cbe930714f431a49178aae15644c149158dbe41223cac31105da0bc41f6462186560d5c7b980e705a201b230ccd9511ae45c22f8c40f087a3b5415b8f09135514fe1cf843d14be0e5647282b6831b10f452590f8831706340c5836685870a3c382402f922a18645c1802e80c30e54544402f80c220c430c824f058600bc3b488151e761ebc2308b8716e6433a230c73714361e72161c6190ed2205479d87af1aa639da13bc2110cfd093e3e18cf0842b3bfc522411d8d963bfa030c619023a118441887750f2a206c72888310c32118408e8775103610c448a8aed16ea342c2a1879515961ec43d786211632023c58f8277058601842f8824f1542089c1c9853f0c460c5455b8917040a08544c2491780d625f405c8f73232a2612311c981166917c6418846116ea1dd43d882c3061e1ba43d144f38312057472b4461823a09dc6718831122e2b743118acb063a24545768afb0a862c7c2798b191302238c30c8c7f20122a2208ec11d0c3220c42308e5f0f8a2dd2230c46115f224545f9446188c20474418891504ee13cc2f88623213d17c630c88270be22b4c57b8ac107fe0c742198cab130215045e24cab872e209c47d8471036a18d25e2c619232117c648a86190b3617c48048caa89e720c45e242c38c320b0a08ec27708c220c45e28917104e461c30c811d16ea1dd43cd87a30f620b345c386330b8a171c0b884f2a17b1c8c392886292ff005c009801512fd342637b83d480c31d1c03082c90f4111864188461122a444a161cb870b8a0b0c2e349178c3211640a9891721ae1ec42f285c6978b18645e244619a12118413b891517da427e88585f09a13186423088190bce06a487b8b7d1a112546104867e8f0b24244a8836484ef186441882770f0a00bc3bb909f10351e163e18785102909de418861904ed11863d886190bce1182688c64d217901863d780608c471f143118d10a34b1ddc7224b839706018a8d1c8d9195d37be6f780d0a3431d1c3cf4de98c9a37a2124c1df0491467e1138266a33b05041ed519b8cb2279a161c14d09e50a9e16182a6a2a30ca48a85199847e42da8a8c10322a1465e2cd8a1c8cef19dc562519581ae0f228c9cae9157e2b9c35b90f8a3232f644778e3587fe38d28c7c04b0e1546265cb820d00d90fee1fd8840a30f423448a859b0be139163e28e44a30b2a548c1c3f911bd2dae2a787ab072e2dac86850fd860643f2899c6d7226546061818476a2fb1e5c1768712a2f741943e8505d847e41728bcc23d22eb012c13f5173876a012c11d4cf5948a33d452043e3861a0f8a8b4ce0115ad45860258a4ea09f0174827515f9626309458d515d878e09f28add0eb16562ada5a9c6e316a5415e364864d20ad3d4e1048f5296a3115c5a85159964218f458951578dae09f28a9cb1b15b23adc563515187620e025b5c43b16d509de22b8276850b0c3c1058284a293194c103867ea28f0c3c14282d10f3d45061dd904aa27b2c4c55c8c93154542766078bd91a46427458944cb8f86195c265513b963e2c4438e8b24a27308f485b5135898e1352899c23d07a5349619580b908320b0c1f94b838ede2e0a155c2ab1a493d8e0628f629df725345ec8efb0b9e33da897c64f0a4144861b388e1214544768bd8ad88c43188460b5115847e0edc883cfcb19bd44163be871889971e0c26586a8a1ff239463a4f899f121c1a6c6c08d010e0ce46c65041972a005265bccb7100540e638d8e1c9fe310f45664fc78a7214f43544d8d9b1a0fd275cc2f305de1aaa6bfcab115ea2b146bf8a829d2f1b340314d5385361cdc3894bab80d22eaa5c2c55b0aba2d2213cc279182a2e143554b5d8e023e244024b498082010c35749a995620c5456245bd898e410213cc6af1f8e1aa20b9c5370a661aa2031cdd300c5055e41c8d8880c71f2c0ab817300c5055e41c86e50fc21f643e0827902ae05447ce8617135109e66a9861b0e99055e0ab86e510721f643e087b30f5e1f8479c8b491fe2185c30d8a4f0b7a1b946c4827916ba1e8c3d282f90fae3a5c1f64b498dca20e481c86170c363ae43a38c33170e053431b817b07dd055e37288390fb21f043d7815716923fc430d8d539c96427c2334b498dca40e430d8b4882af1b9441c87d90f821ebc3f08f3902ae2d247f88617149e43fc2decd53025218dc2f285bd1ebd43fe3728d8904f22d743b687a296932d243988eb88cf3190c38144a1862a128229fc4c50cf214fa0abc61b02ad43f61438300a1e7201c46b87eaa1e31ecc3d782a11a7d43be411910ea1db10f46dc50e386220b0416583eca1bf0b4410c50d78f623d7c2e34045808a2aea677c82319dd427e17887a296bb3f3484685f1213e3cac78b8b5d1cd91cf6327829b0e7a1c5a833c8d5195d3ed618a8fb49cef2e1c73b4cb1806211c20abc15702a632c41f2808682af023404781568f131e24574503b93e228b45328860a06327a45128a5d10c108ee186823b05052ede5db83f29fc31e943cd82f306213e8638e8ab4828f051c7bcd11f100d) (q (ReplayFast.packedGroup 6 0x470e43591c191823e628dfc78f0c6e0694316476d8ed61db400951bd93fe0d2c008834f0636103466041a1834606841c351bb9d6a1fa2356c08f0d59288e5118ce51585126641f8499108146e63749102a36f0cac1f951b5863a23146e151b197b22e028d7c54b15f946b638985370e2d146e38987190a361412250c4a1186943d60d88012998f103c66350858f6a3dc41a985810a3a160a7adc4511eb541de07181830b01416e04790f496832d047ea41a987e60fb40d48466a05f116422b801281bb037404340ed81da342a815cb1d159e2a946908ae0a01f19344b2867f0a3e3daa04ec2a301393dee3b084491009380e3228e0296a720c43d8900e8dd715642ab80870f6a12cc5a9453f83fe14fc3754e85898e129426a4e77964a2c9c5e88adc922f343485886c5122e3432735d03f2109360e0d0862e896b19fc33e8211096a01b25c2c0e70bf2160248bc5590aae021c1048e6a8f2f3c8c4f446a78f660d522aec23903d1156e2ae855b010d13664c7898d17b22eec3f4905b15f9010659391ad170a1b4426c8ed90472010448b910880831b4402085350e6e35bc1378afe8a6b1d9c3cf44d995fe1ec459391ad170a010436887670f3e35bc39b826f8b36167c5788fd71519010641b8797061e0104315826f00da070488d42a98b3e2bfa137c7670caa09bc3d8871109b22bfa137c6d10ece19541378ed880830c3c3b38655008201b436882a90d561ec43888aff0a32136628b859b20ed0aa618787670caa010403686d104df09bc388851709bd010618791ab159e0e5c59486d10ece19540348041011e14d4389871105460aa413786a719e61ec48158ee509b10aa636887670caa0aa435587b1235d14d6187830323562b3c570829f063a0ffc6de8e7711f608744778e8523610106186830323562b3c1cb8b29002601045708e77043a417a020c30d0026360c8d5846700d21b443b38655169a3dec388902f0a6a13fc154804102923d7c3174b858da21d9c5938b85061e46cc0368aff0b3e46d40e08a8ca36b166c578903f0c6d46ce39a879a9cef36f44708e76970b1b443b387a28d4f1a9c5c251b18da21d9c32a82a90d561ec48d78718a35b46b47934b858caa40bc5c291afa05640ba8d6c81f0caa1d9c36884611a5a37528d5c7c7047e1b4476c51a995da174c58351698ee61dc4009497b967221d4420897b138e1d8a76cc6551db1457632a8daca2632c9465b8b26a20745d48ae508d95a60c74560505d81ce01b27e7c98113613f36025901899cf03940cf4b6d8a8a3f6a4e9cce716da274a6ecc1f1000a00441a381691bb12d2622d845d20ba004a385c3bb00961b8c10791411ede1c2c4b287b3065e129c5a44f2b806e00e47ca8a1085d7200c17588068bfb004c30e8fce8843107c5f085fd08421fe278bcacf1e062b0276ec64f0e7239b63fa867d0fcb14743f24e1988ba004a39fc7f90bfa1cfa68eca9913b62c02671c8e511a218ec8b44c519ca2205c29e88188d5b0244233408b81221412044c57d0b02147c35640878116022404380128cbf1af432f4b918e4a10543f54b838bb61c8c3f449d38732089c7dd49978b6e143c3f4498787420ada29fc2c104fd0aa636889d2808720146f98f6c807b0c5c1544021862a14fa00bc43d07160c545c14015922a33a2009c021002a005c0098043007a25fe37284dc92c7038c0e0812a928b290c2fb82d310d9067e2fb85808043338c00a8017002644c48d491ab19c6007c00a80170026010c01e84d700423c5c2cf908c80433b9424b8a5b18a246b400b8015002600f476e8b9100421ed42bc812b025e1b6c37484af0382067c1c48963132e01b44bf8625128a46bc4138987185221b24a2c017002a004c4c7898d129a2d1473281f71cda0ec46928f2b1a4225124bfc017002a004c36d89630c5a356c40f8d1d1f9a1f44881897e9723125c8d68015002e004c01e8edd0b9e17dc2bd86e91f9a04bc4cb8389211a152c36d882712c61f445ee863b131e0fdc207894d121239b473283131721008624b8017002a004c49b8e6d0db61ba44b18997074607dc732895316ca2f1c4ca91af103e18b431280211c320d1c2079075130d46be3e891ad8d6a46ae00a80170026010c01e84dca353005400b8013008600f48d3c6cf09b946563a1886ca32315343248908a097060c3014f5d8652412a4e5c9cb1b793be602684de899b26cc4054439949e023c6df81c38c5a18d40be81c282a31efc36f883902a213340488f5d213214ec26e422390be3be421c8315063e0dac1118a2aa30f00ac2c0475789d21d5c3804bdd97ba1f422ddc05d0306196c2dd511580ba060c32d86830b77147424585bb00d9444e2ab84ad0b0a0174341510b94b200bc5384f9f9dee3e7a87bcbbb1869435e14583d487f70ff41fd50cf848a1aaa7bdccf30ece40bc3884f13a0be3b72725c65709123c4a71fcc35158138f671f802f131135167bd8acc966b0fcc1f681a91c9526266a28b3515c50a7e71e8989053d427e4118ade9b7336e45664da19b422ca27e8c8051016182474f4f3b96022c2438e8b049e13288c5794eb9887a2b0a6a2cb351a893a7e4118afc9cef26246e14e579d7231521f5c41b07d538a6339825906d532fe18a83f9197d342e7828fd107dd33c661a843d21fe26ca65fce2918e132ae662829f1009) (ReplayFast.packedGroup 6 0x469a843c6cf191e0edc3e39169145e3d5c84343b7a4521f8c38d8cdf076e44ec1da859f244948fe2cf922899bf08fc82f81590d9e337c7ea81ad203b004c8b4901ca47b2c3438e8b16a1df1f2c74a815723ba1f8c89d8b0d1b7243bc11383bf1f4248ec6e98da0a4771f8c6dc8a5d13d228948768394a473152c57a52378de216c2877c7e322761f8c3698c4b0f821ef46d0883902ae1f8435a90ee978b0c7c5e25235a2d21e7a919d231161e1ca481d52318e4a1c74818522fa45248b62cd9226a4571c743948a6510c22c5a914caf90e3a2bd2913caeb0e3a2b9a626c389244e31345515227a3ba0e24626c3a9072644ec6268db89f433e845585225950e1c745415223a38e206a910c6cf0f35377e3d78ddea43f0c3c6c352198e8e333a79ecc370ebe3cf2907cfcb06fd482e365801ea40f0e4418a844e9acb0c541c884171aca2f728fdc43d130d427e0628586977b2ef441e50338c1e11044034ffd9ffa2b4280fc40f1ed13ff65698151240d3dbe1dc86d297d710ec5bac1b708e900660d680188dbf34dc043421383b2084a30cc3f708e512860ac8b7482a31b3425086df17d6018c56a8ad104e6483c56f85d31ede3ef46e98abd15c247ec80286190e36407c62281509edf29ec5f590328db31b645d34beb9072128448a8bea98373d7472e8f6f179b194404344a19ba62b84139909f18362af4569827315be2b844ec8a4d142a20e425086e702ae1f8453d83bd00422aa2250cad71526306c5698bcd136620e42508c1b15a62b8414f8d95107a482a5e6cad9157a089c35c89591846162c2c78ad9157a089c570829f1b2a0e4c5e644a189423ff2819d21915a1128656984a11d2a2af2250cad915ae2b440318ad51ba62b8430490330a8a18ec2508aa9243b0efc90dc6e51f5148662ce8ad2a3ff07c48ff8eeaa42f1ba468b521583463332909c82b23bf1ccc3b48dd51a5a477c39f5211847e1f1c0ac83868a6314c416f886aa41f1b945698bd30c122b82906c5a114f520ce3e28832970702ec5c1885f0b223d2c402520b95aa181449352098b9e161a8e0c1672381481e2cd8adca40b1d849014861938e3e344304d33888234ca901c43f1009480618d80c9069547fe3d387ab0ad547f68e38818a3f740cc5e98ae0a1af32cc3688d17238d40ce84f8273206520fe45582308167195c32c80b288870c74421883f10de110c86b51ef9cd6452406c51c9807e050c06143358b020cd406c4b4b804a2d2a1cac38b07292dae2a68b6aa2430c5489040e981be03a265fc38b197d392e00e8e4a9e330cbc78c49d38d76274a663c39f198d1d5e3218756a2fb0bcc8be4d8d829e36328aec32d23dd42b619491c89eb71d9c8ae4d5b8bee356a1f5c32b07d515661988f5a866b155c7264159a15a037a083c55702b1037e1998106810f037c04341498292021a0a1c143010d053e0a7808681ab035404340d981b2021a06bc0d7010d05560aa80868183030404340b7816e021a0acc559010d02d605a8086820f0cd404340bd817a021a050c0a1010d006e00d81588033006408351f988ba305253eca7d15023da454551f7836a18ba8fac6eb165947ce07185f90966161a897c6eb225d47c60bd817101393fc67f88b28a3d347a455348a39146004a2fec78108ba17f28f7c20903d1432e8658ae88297052c0434235840608d219cc337067144d625391349d0716e474184eea3db039489f4e919d2226ca654c3150c760e3435c8ca8872b0e547864e9787260c5474b4b4b8b6616c40af847d1695419e2c690f280f701e403d87629d2f07dc6bd4de3862a07dc4679066985b30b41a34d7b856e103c6bd4279836209e21e0c6e710721f8474b83c1077a378a8f5d16907a5415682a8a79073e2a9a8f4c43d1575378e75889770bc6378a2f8c315073a17c28f3c5d3031d313e0a283f489d313a462751e5886646d28f1cb030a8a2ba2139c6e504e52d0e5a18af0a3c3341c48451df85961e82736cabb162a2b84552803d163939265738ad1152a2ba401e8aaa9943317c2fb8ca1033d2fb6047808d0f0d20ce5f68ce3234a38623fbc43715a909ce3fb8c29106609cc689c5470ff1030e0618086983b45a460e801299c72da48e38b7a820b3924558403f820a00fa139c7f70e9609cc3998c588fef20cc3fa85fb10661fd43fb818300da0b2c3d247db98762364671911c84e720cc36c874323be39b43d787db0fea1fdc0c182cb00da147468982731fc139b63a186d9106639b23f2c7e50fe9477e3a188330db21e92894c2fd05de1e7248ec529051e22ec48e807f0c1e07427bbcad721a644a41ff8f769a831b6c6a051dd953e1c7454d51db8ea63e1a8ecc6091b45042632a810891e70f7447985b6a3af3d542d851d5895601b28e9c2c906214746188879e865f0cb41978086a39f1dd400951c981c247228e6c8371fc1472e696886ca3930ec41ab472f92e61cba06dc0db010d471e30e91c697e72fcc1aa4df18c9e1cc46f851c78c3e004a479c90511e50ce619c8086a38b14e471cc1af002504068e28e390202420c1db8b27076a446a84dc54b15fd420e11f86d119be3f540d68fcb2136196411f86d120be004c186915721be1e7a080d1c51c7208fc36883af211642443698fcb164e420c080911aa38b1b443e3823f0cae131c35750a5876a42926b6c8391ad9))) (q (ReplayFast.packedGroup 6 0x286c91240778316209c0f3898d177648144ca895b131e259c03a8d0717360fc424786b7161e2974873872513ae3524662844100ee217c9198ee9116a14a45bf8c0680ef062c24786b7161e209c0f3898d1776263c5ec8d490c0a1f8c20980bb0fda489c2e785d90c5e3cec2aa8bc900ee4362247c2530316209c0f3898d177648144cc8855132a256c03a8d0707e22fc479e89f70882123c919922500aa013c20981b9238527de0c5882703ce26345dd9205133221545cd83f10afe170452388412466230c01889f6891f123c1298d691f421a848764d6983ce26345dd8827132a256c03a8d0703163cf45f89205133221544c78bd9109e2e6c1f8840f194643544c38441246621ac02a91c0891f079c4c68bbb109e062c3f183b5077636e48768fa11386123a525cc4d22f5079e0f3922e94371f8c1c48397074236e47d086a18096292c6c084df0912035c7ab812e83cf35a403a90650d6a1c6c350802b0aae167c912804b1b02137c5278da5095e15dc29d862f0f3e07040f346a18f9e062c35b807520ca1ad43508077961e1584413804b09be12942578f6f21c201dc1da8f7701c603640368237061e3f2203bd0e11f422c3c392807521ce297451288270316341c5cd83f10fc636e4876923b055e3e1c03b822b14353dde6c0804b0ffe062c03a8d7d036a0704645806d21da451c8b9853b0f0d3dbe07283bb050a41f26b4c7e3173e0e2462683ab07421ba49128fa100960394142812f207e414c49b42e98d320ba434a4cb1888232c25f5c3b110b9027e04f87ec97cb374c89d4b7981b204ba47fc7251a92275c7748c888f0b01d4683818b17e22e6c1f89233245643245874465a07e18b2155c5d91ad1062e03a923c82cb0c545f28fb480eb1f8c03a913b10721f8c03a8bd5227501d63f182ab1b7201d46d0876f0f86229c23284330fc601d46d0876f0f86229c23283ff055636e418e802f1e76209c1cb816511fa23ec472884f17b223bc87c8d2307ae1ad42d5878482cb1c6c41887e3005e3cec0b288a708ca209c1cb8b9b07e215fc52388411132062c35a87d1131e26345ec8b451a461f9c64384711bee03cc91448a7906213a668c8231a38e20520c5c8310e361e6a0b2c827072e170420985d921f21fb435a89ab0f3a21548094075904e1f8c1558db9072e1c6c87680750b8243e435a923f244a48a42cd922700ee1d4c3cf830302ca23f447c88e5177630d441e858d1e7631d47168fa080ef104c4138b8f1f0e26e40b388fe80eb0aac87688270fc636e403a89b31372213c42a90f90d6a01dc91f80791736209c3f182ab1b720e5c2bf83f1148e210444c871b244a06ec23a90a306060c147d0879f23ba0eec6c086a51f9101de03b818722d22e6c41382ab21da1f8c6dc839700ea26e442a857f07e2291c420889910be229c4d9884f21f21ad447286870e361e7c1818beb08ea36f42378df7031611941fb8ced06260c7c10e823120be094c009830b0f2901de5cd8827055643b43f18db9072e01d44dc88550afe0fc452388411186226442f89b3109e26c448388e5246601dc914859b0b3e18449139225037611d423890a306121f9c7d08ee120da38b45878c811e7613a42d849f7861211d203ac2ab21da209c1f88bfb00ea01bc038923280eb0aac876882717f60fc403a92331a6648a203ac2ab21da2e3c3f18db9104e2e6c03a82e9072a3e84914859b0b3e20f491392251c5a3cea232cadb0e3a2b5a1f8c7270e462c3a1dbc6d1047e0f4a155c7c70e361f8c36783b72452421c155808f01221dc49108fc309922de4517881f0f6a1e7c1f8913b10620c44164846513622f642cd859f244e489406c91ed0b0227dc7d044658fc6368418180a10f6e31348ee8f6f08ca47e46ef8fa10b3e0ec49124f6f86220b2c16090e307e610c40aa883d1e750fc615584c9076e3dba155c3b70556131c1f88f6f92fe3dbc02643f18fc644ec36792291d0a48b2155c3f1076e0aac026922524521f8c4bf91a68d4348fc91242ab8d9e323c06f83b70556035c1d889e68557421c35086cf191e037c91487e3076e31348ee87c70e3640741c083870772091c214913b0026209c0df84d509ba049c84e898f0b363b849138107095e030c0d581430c6a18bc03688310b9e0aac6d083031eed42768a587e317b242742e7862f0c3606ac79d80c31ed2041c9134e1fa2d230541e946a181be1f1c3508e1f07011a863678c8f01be1f1c3508387048e363400946a186de114c8f543f181be421c91487e3076e31348ee86cf0f8e1c6c9218f6f22761a841d88fa1203a264c1c380a1048e1a94009879b0f3e20c418183111b420b0416591f9029e0fc28fcc827081e47e438e924591be2b6a8fcc40f161e28944f48a5d15ae434c7bb8723056e0c5c7b688d91b6e23ec20191911c9d40763f18f6f22760edc367871b203a114c21888271f42103c3f18c4d23ba06fc0d8845d0c5e36842e7917117ba3e1c4cf86bd11da2c3c56b86f31d011a863f180df1ede44ec84383b7189a477436787c70e360e041c186a5048a1a8460a91f9104e1e7c13c81bf08a63684181862f025a173c06b8f7722961af45ee5243a44a48a43f19242a34f167c89d5087a4521f8c36790870992131c8d392252487167c366913aa483315c31651a78f8e040c8208f56a10f0edc8438103009a) (q (ReplayFast.packedGroup 6 0x1fb42e78fb10e3603345288a590aaa1f2c74a83a3074a290451e920b1c9a36ec8f78eb09d2b033452886d514b22f64202910b10421fb42e785551c2b303c70a46d58daa21362a58a548dab2f6436a87cd904e3ec236ac317121218e438d80cd199e2942066cbd9080a0c5c06687ef109a1b5453488212216151448487cd14ba3a5436d8a5c8f9b303c3e68f1e9d2b1b54534831717b203344268821221615144848639080a1fbc38d8c0f0cfe07ac3e68cfa8dab2f640668dd31daa29c2250c59d14a903362b08c0f0ba629641d68a6900c61efc25080cd147a1b5436c8a5c8dab303c0ab89db148112862b0806300e601c40378053012e013c0288405062e0d241a683891d2a28f47d5903103ee29041e086d509424184524881f197d3a56202831718d139f63338eba9cdb4824635448188fe12026dcc5d917b936ae2538daa9b53335c3f4404582520ef40224d8987fe2f726c2c3b101d535ce0948aa507462c9a260c4c10a4e14b42d84d558c820c8c4674d0b8f8e41ec8a1838097a703642c148ff8e4623fa2b3c43d107902162b38761087e0212120c72717a60902641c8d72049302e2e986091fd52fe625884de8e1f193c72187390e1e19f477284b1094e02446aa8492966b0ce43dd45bd865216f41974a4b8e9e1c4a4c1c20700d91f6e0728a4a8fab1d4c517478d8bea3022266c32b0cba4214043835a89271c4c38b85370a090bee1f68b3503520bec355443987da114c1dcc451002504a63728839092604a4035851f1fc104a6249878d08721b9441c87e1077218dc3168129037e07046df897f002612245fc8c33096d0ee6249878d0dca20e43f0843907723e741398dd30d9a302c03187af0f66412c301806703823f8431a84cd0e6235a484c89830f0d13360338fe1096e1f5c266801d1b5202446c286ad21c5133630289890c4a02346b990991cda1d4c26644939fbe20e437287e108721f5409486350a72181431b878d07723e746e986cd1816018c6d284930f6601144c48625003a02340d881ab1bf642643a98787099a320c39a8f5e899b0a7c3ed84cc8f1b10e437288390fc2302c3d8878d0b06049c3ea478d9072302c3d887af0dca1b3421c87e11ba612942578d0b12fe049c0948eb120fa18d43c68d6981220234312478da132260c2828fef0f0e1e3416087169a1721a4048853b213110e641c86e5009a1b3421c4c8390722fe487187a4989b2d248484c4b8c9a3bfa5f8c08706ad2fa63db86590cae021c8cd4be5826a030a5f0c6570cb2021a5eac441036e428a0cec0f103392f4e59b87e8979b1d9c3894bc9882a3a9477943058f7215f2021c39d060a10fc3ae8042973740cc4358f4b1d9d2dfe73e8d0a949718041088be90b060d5c256832e8c030d64300835c924f034c00290c491cf181c305886e914707ac732474f9e9a400c3cf46018f6e444c19744238bfe108c30046838ca62f32300c6010bfe2f84108874f06b61edc19784ad0d051d3e2ff82110c022f842bd86830e9e2f321e1d1c7114500561e186d3155a00547f18aaa802b2a3c5538ab3044e01341e18a771e3a005455886b918961ef48f48aad01e60dac473895b124e308a511c3f9178e23ac42a8349190e3d8c2364a1b8bb2218a501c777238d27de56185d3157d27be17f914e938b152c0414785902a39148e3445d88b611748e744d39ff2488a1dfc22723c907be5628ac9077e123c2698785152201340f788231ba62b3a0f7c6e50d9a2b1c31e8a1114922f4c567875516622d7c4e2895712b625344b389b5146619b438086791a92275c0f782e3123927166448927897225fa3c2d21b09a628444ea8a4915922b142b086e7077a2a9c36683c11ada2b1c5618bd310461d5444a89b11e2d134e26986b51f51134e1df8ac509a60ef4553848f1ba62b3c4118b81133e2eec41c8bd51582051c3028609124e288a269ca910d721b3456343bf891e3a5456286e51ba62b3c4118839021a36243f08bd515220efc56386b91dfa280a247c7e3031644ec24792250f0a1f8c0c5913b09a6368403a848f244a43bc38e8a65145a2e6c21e89c51f423a5c0ab91dc938b1f8c0c5913b091e487491247858dca36e41dc8fa889a71f8c0c58be4891f1f8c0c5913b10720fc63f1818b2276043403a871b04c71b943d287e103cf401c21c418ba47e489491787e300ea209c0f38a4b133221544c78bd9189a01dc6d0871b1062062c7d0840f1946173c3168637238e06d43bb83f108ed062e3f180771b4220c438d818b0b9e24dc31687b11906471a0c5c0e50fc601dc6d0883100ea209c0f38a4b132a256c458898f17b2419462691dd0316341c38d8bdd1a460fdc195835b17d607ac6dc8c9f044e1d4c13183f186061e820f3c6e90fc601dc6d0871b1062345c90f879b238e1dd42328013244e1f8c03b8da11062168431a81bf244901de41387cb031601d468387e303ce263c4ca898d17b2256c5dd80770d6a007c3748f3d1e76477481989ef0f0901de0f3899910aa26345dd899512b6263c413818b00ea341c38d87e300ee4774626906507e23cf43c2844100622e3c23a875313890fc603a807720ca1f8c62681e7133221544ca895b131e2f64413818b1a0e1c6c20980bb0fda489c2e785d902ce3cec2aa847706061e7c3a98ca50d2a181425c85c509a6135203bc0770756) (ReplayFast.packedGroup 6 0x303c18b834d004a0464330816b05623c840eb81cd0daa23bc59386471596242422384488c8f073436a8b27019a2f6420287ed1f6214546078317069a009408c866102d60ac479081d70e3633ec1c48437073a424c5508cdf163119165ec8fb111de0c5c484843708931bdc74042b1981e0c5c202834d17b21fb42b78c0f18de1b545768bd91f621c6c08c86d50e4a2c7c12dc64f199d075e6078317080a0d345ec87ed02d6173c7d880c519f61b5406688ef0ad202a40eb82b11ce60f6c0c985ab0282222c43d80d3074a394c58341d7815215a42a0816b0b9e14540628025109221f406983a50b022bb208ccc0f062e10141a68bd90fda05ac0128cfb03ae15a4054825b0232034a12dcbd9080a1fb47d88515039a0334477831710ee21f444388491dda0ac47398b1507b6112c2d5814083af303c18b8405069a2f643f6816b1f6214540128cfb0daa033448481d7074a031c5188b111e22096a0ebc31712122f647d8848f0dda303c202834d0fda05ac28a802519f6073436a80cd11de0cec2248b11144a2c547908791056239cc6e391ab07b62c3405286470c8a2114423888d10fa22ec0eb87cd9ed2034a224cbd9080a1fb40b58fb10a2a009406688ef062e3bb4775884910ce223443e88bb124e0a442e98bd900be10143f68fb111de0c5c2b480c9121205040c987cc83af112422581d723391f367408c3d0f9a075a126cbd9080a1fb42ec8fb10a2a03344778317049a28025d0cebd1d01280653e8908888703345ec84051f621fb42ec84432179134e5ec84050fda173c70a44438a2a03344778405062e2e9c1268908839b2f645008fb10e3600bc36a8317039a134c2478b1f0e4a110c5d9876f17412ece418878488871b5406688ef181e101418b8acb195e10cc0f58e81187a3874146844289a707346348bd914023ec438d88310ed234720e6cc6917b2101450087ed1f62145441880cd11de303c18b83a118de24245d9834908062f2478f81cd0c72218c79086ed1302192437b848f07aa0f6c2188433014a210c5148a110f861dbc36284d2974f192c3928ba698d32f642028a010fda3ec428a802f0daa03344778c0f062e31a48d483a118de2ecc1a48403057615a4730886314320932634ca010ac200bc36a8c6917b210143f68fb10a2a03344778c0f062e0e846378bb308060aec73088630a9628741264a01805e1b545008df10a9636ea6abc827146131a6583854b15f5280663488271401305e31d8af494030c5c36a8bd9080a1c6c3f78d57106200bc3ef8c170f86280430f8814982f2c645d08b1f12121cc431d8b10940320c4500861d182d28063e188310daa004c7978aa11cae1b5460786c516220e745004d578b9e20c43b4876f0eea1ddc8e380130c6606f461991e098d300bc36a831718d2355c3b7882717432e845834b3b946227d459d4df1904e2c1a221c96711de28c44fa8b0715962c64702813b027a376c22187230ead36ee4138afa9aaf31a441886d5062e0f343c28d569adb07ac7374d57904e00bc5838afb0a9626044848b190c7a1f0c5ef8b11102a31440d88c151f5931a6418802f0daa31a43b48827160e2bec2a58d1d9a3a1e163e287849a3b1b5447783171596242421986391cea3a02634c827163d30be3d7881897432c645d08afa974f23bc70286f7174d09362d58551039209325d3cddb07b52e862a5898094fb0aec84b8e7c8dab1b5409486e71ad909e67e382788fbf18e448447cd80f2050236ac8ef17b20c5c4118b81086e3b5438d8e81187a0a1c36a8661091e29f45d087df15d2018c31d87cd15c91f7e18b8bd91daa2e0438d88ef086e3a0414386d50cc2123c4118a7d181e276c61e81610a2a39cc0668ba70b4a1f7c4e68e608fbf208c21b88ef17b22e0436a8661091e2e9c18b85551c6a3b542e7871b1d020a1c60784050dce30bc3ef85810712355a617c7af0e26186c3b64ba797b23b545c0871b11de10dc74082870daa19842478ba10b9e30f46178ba70f5e1ec438987170ed63b942be4c2f8cc2303c18b833b079a34746dd911c974f1b9c5d34a7d981e2f6420283170ac231a47b48a7d00c62e8632a8bcc94fb303c5ec84050fc634740ab8a7c8dab2f6476a88ef086e30f40b08b810a2a1c6c18b88231ce6033460784050fc61b545d98ba10692219c0f589710e561bb42478e1d185e15842b480632126432a617cbd917020c5c4778437104639cc76a8515019a30f40b08c0f0daa2ecc43389710e563a0437b805b1282304e5ec8ed511de10dc61e81611702145418b89090b56177a36ac389073a1b547ec8e5915351b561cf838b02ae29e46098a82819b1b545348e4d019a294436a8a690132025c6078bd9080a208c5c084370e3611cc47c8bbb1be2290473380c5197e30bc5244e6794aa20f47588a589be310dc411807300e201bc0298097009e014420289db073a29745d081eb1be2387481d8c8b1c0d39366e98a708dab303c20283170daa03141d083489b7718ec3e6c5ab12111b566078053009e01c4039805100de1b5481884a314820c5c6dd8a590f9a0e445248a550a96242431d863d14c246ac53247cd97b236ec52c8c0f00a6013c038807300a201bc36a9031062e2e843e6884d12111f3633387cc9b7703345288bd9080a16942aa910b1042399c3f646d597b2101436a910b1042)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14c0ee8e070d762e7c04a8267812e02642f98998812b01bc038805100e6013c02981dd1c0e026404a821714d21aec1a5838d14da2e7c4ca88b104ce089c524821d13322154410864703d610c421b90d506b229341fb8a4506560ec4353837e8847085c211438d871a1dfc522456b8d761f421c6c06f00e20144039804f00a60774703821714d21aec129833b071a26544588cf51e7229347b38a59069601bc038805100e6013c02981dd1c0e085c53486bb1b1629521c6c21714d20d2c037807100a201cc027805303ba381c35d88250fa10d2e10b8a690ad62914538838d14da20a4037807100a201cc027805303ba381c35d88331e722924526834b181a34822b5c79d071b085c53488270719108e53483998b3e29521c6c21714d201bc038805100e6013c02981dd1c0e1aec1c683a90fa10e3610b8a6907520e34522899910aa26544588a7100de01c40288073009e014c0ee8e07042e29a435d8099012a025c133821d044e292419487c521aa11d41fb83ff086229341bf8387183e0ec466a438d9332215410b8a6907460d6620790d4869701bc038805100e6013c02981dd1c0e026404a838d233d085e129812883bb1ce42b58a450732085c0ee834b1c3a29b438d840f104e1e420eec56b148a0e641ac831303d60774536840f104e36cc86a41dd8ad6094c1ac81dd042e1b143db8dfb0cf620dc3f242178ad629141ac805100e6014c038804f00de108c81d82532062197c536834b03ba085a2b5c35904a61b3c2de439986b20e6453483890da50e661d18399148a0ca452443598d8e29b4028805300de01c4039804f0ad640c43668a690d7a0d640f58253115a291475983a30c8e207c1d68c5f14a122b62b586cd14d20d640f587cd00a2014c037807100e6013c81886bd0752191a363c05100a601bc0388073009e15ac81886cd14d21af41ac81eb084640ec519895311660ea471b456b8e7223dc52a8de51866167c8f98a3c86b30144039805300e2013c037842320760d6452286c714d215ac536865f115a297232fc3a303ee1af432f8c191c6d22b63638a690d8a259425988f68ad70d6452286c714d20d2e1d1805100e6014c038804f00de108c64b903103ee1af471b88af115a3ce4028807300a601c4027806f207618f44a68671092e303c526831716ce15ac1a5854116b62942363c6c7124f09cc53646c786b2108c522805100e6014c038804f00de40ec363840f073a1e4443bc8231c991e464e790d48d8f01cc038806f00a6013c38d92310c9a1b1c33f44a384e629a21acc7390f220e2425183588f23128c3c887cd904e1e763bf8a6c8f231f2c04c87910d6a1af452e864d122e403c33f8d4107621c6c3a180b9149229b44e58a4c8f230d6c1fb8c0121a9199e2578586884719543668a69084629743988ccf11ed191e33387d0884702643668a690752025435e86cf08461e4470989951162099c10e8ed90c8e1f0c538479194da209c39cc6cd14d11c3e1d188211dc11b5632a87311799199e5da8e368847199c52e86cf0e7209cc53486d50e1e3e9c21188f68e1f390c3878d9f1cf11b5612986cf0cce297432a87391c8626bc5e646678d9e094c1398a690d7a118440f882914e2191e1d486cf0132025404b87d1132a2664458885504ce11d410e843d1db21f1c52444618caa1d9c39987130f3a118417683108c8b0b1469645698132025c219846c89a712942c144a394aa11262cf859b14a2039451e444394423c0c50e44039652445c8af42778c9e09da200c0b107463b121edc0870b010e9614d83f2849b09342ec85d710cd09363f687e908261c9c43341ed8f6230120ebc06d207e300a0c9caf1008a437208cc3bd1f51011609488390dce1f6402287e0819b30cc3a38fd681631b540e680b1164e075c6078405062e35cc1a48119154a07b420084a31472009c0668bd921823ec43f6851502d62124790893f0886064c2ef864918f9075e0e686d501622c9c19d825303ae4304751824c869b125c2c341d7839a1b5486081cd01621b545938c0f17b2101419d87ed1d46100a058c0b1074a2f6420286d5039a43043f68c0f0676371c0eb834c81630e945ec84050daa073486087ed181e094c05883a1080502c65ec86d5039a43047d884050fda145408c8027019a0c5c53e8909086e2f6420287ed023223bc7408c3d039216ac05843a597b21b540e690c11f6210143f6851502320aec01380cd11de0c5c51884371d0230f40e4816110ce212442f8971127e0e944848e0d18250e9615d86670dee1caa0c9c119004e2f647d884050fda145415d80cd10be0c5c22189091c1a3982058c11917b23ec415d84050fda1454066802710ce22ec43188a110922234477831703fa31e414880b1028201e40c98ba0869b100c126c317019a04640138bd9080a1fb47d8851514fa24242a082bb181e0d242b48e61049a134c50c41d782322f644108fb1057610143f68515004e03344778c0f062e128c21b83a3187a0d242018f210c8a15a40eb424d82322f647d882bb080a1fb428a8027019a093450d4119839a1b5486081188563041c83e41d78b56398208ccc0f062e10141a6802519f603344778bd91f621fb428a816b023219840eb82b110923c84446887d08920e9448486f707aa0f6c0c980a50f9a0502224c0cd17b210143f68fb10a2a) (q (ReplayFast.packedGroup 6 0x2924522805114da103c0378097071610f40388e93013d01c60288a6d081e01bc1c590d5182229aa037c04f14d2249c027887714d1014e1c5912080a3128c027c3ad14da0144029806f00e201cc02782312062094435b8a610d6a022452482b10132209c133821514e220c41ac879b149a1c6c4e54215875a29b44138215043a022452482b1043210f447e88f911ca2eec1b58c350b1a29521d6cf3900a2014c037807100e6013c118903104a220dc04a8a410d6e298410a821d011229241588a4d21ae347c53888e5104a23f410c426780a2014c037807100e6013c118903104a21adc53087530ede29c4412857e84a3112415887d104a2266442a821884a30ac43e8898f131a2d141d68447133221545388267086209441acc7c30785094610a82b121aa0fdc0f080891b8209441f687b306562da41ac444780a2014c037807100e6013c1189031207618f410a821d011229241588a4d063a3eec484884d22150eb6028805300de01c4039804f046240c41588215043a0eb47038bb90ea602246e087d1133221544c68b451492347c86a8267149a0fdc21883ed18720cac3998359948a0d6453643ad85621f444cc8855131a2d1410a821d011229241d68d1f043229341e18a70875b1f0c10c8a708463022452482b1012a290404c83ad14a2191c118871b0e861d146198a6d0f22272c2078a4d148a083c07380b88463191c04a8a410dba085410e808914920ac404c8097088e29c4118843108ea23f44728d1f1e1a29345228c450785111e323809514821b740448a4900e601c40378053009e01442238219148a23e477f8c4b1776193c70389c3207508c641891292446471c3b78c2f04620942323c81f012a290436e8215011220944138a7114da1d0c89491cb21ae45241284447842a08740448a49043210f46d888fc8463076433f4219811229241588099012e10f423a4215812a290410a8a610dae086482f8231208245a40098fad0d560c343da8a550f3e167c51e859b009645d45288f6f21bd08c604a8a41042a298436b82191db208c453884490c8e20dc536857f088e1d4c47d8fad0d562f640c587b714aa166c59e859f14a229141828a3c8c8f0254520821514c208641188a710892191c3a9857f81122924158843d0afe37cc4024647812a290410c821514c21b5c76c8fad0f461e6c1668a5518b2167c51e8569837e18da118c6d7106208c2224c0951482085453086d70432207c4128a7104631dbc68b8230842b086410a8825221629c440f808914920ac404a8a4100e601c40378053009e014437483c31a2e29348e387cd104e291453683f91ab6477c2b48a51207623e42a28cbc842b086404a8a410dd2022452482b1042a29b441b844914e210f42bf826711f21adc5dd8a5d13863b745324449812a2904374821514da20dc0448ce31a2e0f0c22f91c72429085615880951482111c47e88fb11f223944278bd917761f4410a8a711062345c1e191c7149a18b42e78be6842b1adc52e808914920254520843d13862e3c532868d0e62193c7868214878720c44538d190eea0f0a223c08914920ac404c809708ea36f4218843d149a29c44188d1923f90866039807100de014c0278051043211247038647088e442c5268a550a960224524831d056210cc2bf88fd11ca213c68f87d10d162342223c219149a1124323806f00e20144039804f00a6381c0448a490562111c2bf826711fa23e44728bbb1a3e1a3459f464780de01c40288073009e014c70380891492293418e87b3056202545208099104a442c52a854b0b3e166c51e8a5100960e641829031148a18ec3d68433144511263e18a71104a02245248219149a1f0c538844714aa0ac42bf88fd11f223945dd8ded0b1a368a133c08914920ac4133421985620264039807100de014c04b804f00a2191c32f8e070892086436388fd08e91b1e04a8a410892086437487af01122924158809711b2213c3e886b714ba412452885a1147a3ce43858a6d148a103c535856f013d197e52a87c314e2191c3d9808914920ac404a8a41012e08642cf859b147a294479c830514da2914851912111f2163487b426784ce43e2323c089149210f4224c7b3011229241588095148201cc038806f00a6013c0288a7122161f0c52a8e070b3e166c2a58a3d14a20c140f68a45062a0e6481886b70c7611245368909090b263c41387d0889334bc52143998dc6412210cc8211e7229b210bc14900d9022610b82b1012a290452a859f0b3628f452883b501121ed43d887b9020e08dc24284310afe23f442787d10d6a0e647e58a60842f207c412882714e220cc536408994aa166c5288217148a0ac404c80970432266442a90d508ea0d641fb83f9086229b452685f70ffa0cc41f683ef058e022210cc095148229542cf8a3d00960ed42cd8a51042e0ac43e886b50732298411f90b118ba0a0416482190cb2056488343998d6a02545208a550b3e28f4025859b14a21adc5d78a5c842f085c1cc8a3c842f0ca404a821714810c161c6830488471b7460d438d9f660804083434b89724062182c0e51f66082c83e42b1812a29041d58397074228f45248a450652085e52a859b089229447d9820104160ac20eec0df094a0c1204ac21714d20ea404a8423147902561a5821714d20e34536882100de01c40288073009e) (ReplayFast.packedGroup 6 0x1074521400d801a282201dc3ad146200d45088397025e28a401c803719da321c21e8a1506b228e2006c00d075a28c410a8a04801b0eb4518803514220e5c21a8039006e00ec0068a0d007e28d46ab8305126e0c4c19585cf06d23a6c50a403f801a283401d8ce7086900360068a39006a284421e83ad146220941cb8f2b11ca26cc5a28435143a20f40298a21146a20dc2f6400d80760eb4518803514220e5c79588e3062a10d40978a290ede00fc11e800d06b220c49118a35142a10c404a403f825e28a40178a2117de18e4484854b143900ee1d68a31006a28441cb8435025e28a401b803b0f6a15043dc802b020e15541c682391442283479588e9120616643048218806b04bc5148435006a041c12287b5007e08667c88a38806b00fc51c812f14521f1c21a83ad14621124502803507120ea41d08a09141a08fc19491ed1782429c839820100263d5c1de84ca806b1124502803f147204bc51487c7086a0eb40068a351aae42c401a8a09047e0ed436b8b4902b20dfa006c82b128a17dc5218ce70afa41dc0068426807f28741d68a31007e28241d48825025e28a43e384350b3e281410c8753006a193436490b109663eb47db8106806b10d41d68a31007200d45128ee10d7a26544588ead04ca28340f591ec84330eb4518859f140a0ea441284350432289477086bd132a26344588bbb1d5a110c7168a0c84330eb4518859f140a10d40978219145108562cf8a1c807f04bc514823f0dae056401f84c9098e08542248a05076a342c7ab86591f95112650e83ad0b3e28c210aca1d025e28a40ac83ad146208547ea403f943a04bc51486d7047e0eb451887c70d5e323c1e98657007e2d0410ac3b5042900fe0978a29007e45a2223d16920fd10d650c83ad232e28c21dec12f0da228a21d6c12f0d9a28a2029c04f104610f450e88d511f2267c01b89bb19e23b545c083150716103c029860902ce291c28a83490ade3982158c6810d0a1edc32986511866036c1ad418b8e8a35d2097ca1d075a28e40c5882d03160eb451c87bd025e1f620c5c3ad1472062c1588a210a9600dc01d8a310d6e289441884350e8e0ef42cc859b0c0a119450c43bd831628c435b8a25056228841d68a390d76282441884350e6228b432187450a9624ac4c08313088e283418a8a110f8a0ef2223ca31041e3dac1dd8214886b062c35b8a250d762824097859b1432395425986eb041a287c73543bd856228841de8a35075a28e42a58039007624ac49789090162256c18a8a150d3a28443a98cca877b062c35b8a250d7628241d68a39025e20a43a187f5077a395410685fe875b062c1588a210a9600e401b803b0c121664497895b180e28b41d68a310d6e28943278731199e0ef21d6c03b00720ac4510854b006e18242cc892f12b6301c5168bff136604bc223869d088618ec21a881f075a2892223c03b00720ac4510854b006e18242cc892f12b6301c516818b025e1a1c3a98839088e289435c8a0902ae079e3f081e70f4510d601d82b11442152c01b86090b322ffc4d9818b0d12208c221418b856228842a5812f007200dc01d818b146210d42cc892f12b6308c34c869b144a190c3a98a2d088f1cc441c879a886b18246e980448317062c1de43ad9dba28d20c5c18b103e0ac4510854b007200dc01d83ad147218244108599146a24bc2fb8dd512b6301c51643ad8316207c1588a210a961a1c01c83ad146a1acc2fb877f10661d0c79c8dd514222cac50a8d0723c90eb6413818a842b167c502418b856228842a5812f006e00ec8cb8a190b3e28141d6895712ba256c4a68903132a1664302860914720854512863b0316416424b8435146a2f643e883890fd624241fb833d062621745064435905617dc31885870246137a0c5c71b03161acc51a418b8e3610d40c54215825e1984259821504a214821d6c12f007200ec6118699144a18e425982150a410ac61588a31075a28d441b85ed07790eb61588a31075a0ef62cd8a18875b178c2aa82b1146200bc51c8821007200ec73f8a251a4e167c502893707422832158c12f0d0e018c75880c50bc615541398fa9107228d41c487d90f8228441338937141a3cac5e78a6a84cf20e403185e31d6218dc0bc8c08825f04bc3728a30825f1ad43438039006e00ec3e5801f1442152c097859b14321b6c5128c2312ba256c48189950b3218146ad86e9146a355c896412f8d0e1f2c00f8a210a961ad401c80370076166c2cf8a19140a1b6c5128c2312ba256c48189950b3218140858a091ab628d46ab8e12821703947cd830500960eec0df832f0652042c09742518ca619445e942158f621ed451284df0cfa1a0410a81071432166c36c8a30842b1ec42a08a250412080c506804d042a28c467487311f7a0e245168a111e56190c18a88c4842b166c10a8a18846328742cd859f1432281410ccde5042b47cc6194145863e28fa04cc7b1207e07b42c0863700da038c81340978d9e31541788bde812b073441388fb131e1f442df86b51bf9022655f859b158101ce194823f21220ebc8458fcb01660d5a038c2a30536053c0a284f900d901be046808f087206a2028c273160d013e0278a691ba629c40388095148201bc52888391f521f6400783bd0f620142038c04f14d202543738a4080df12840278a69012a29040ab8a3c80a3))) (q (ReplayFast.packedGroup 6 0x5fe344883e828b263c4c68e03168a20ea091c7f30bee05fc169806d0c6e18b40d2851f0afa155c0a2908f0c5a06940bf806d01ca048c2138a3709d2130c6d24a1f8b9e163e062834c84a312cc66787b504a10da62c7836887470e8c0fb8bc31dc128763da8580943707ac3384a19825605c40614a1589962322508c4c909b92836207834f1de6031433884971cd9282602583b5210201b426f84a5203608dc7ab8b78940b1adc57a4a01876a35f24e7c59b15e526ee40f8b071be22094584883316151a8637486a093131b3c3b780972131261e878922292ab04a441c801512a925fe2f888a9045d25ee0df80ff025525de298843492e31d243fd433380b6244200cc3330031257619686590f7525161948bea924f0eec85c47db81ca249c3ed492f81ca329c1d88927a05a041a1c6c7b90719180607283bb041e18021bac0df06ea030a48ec06723420b245cb491588b63862211c3af0845240e279847091ff1b6c72a4445888a2aea47bc0e3030923ae328865301ad23a63e391988317083c1d7818b1ee5239e542859f15ed231676b8a82917f3dc45db47d38a221f023e5c2b90f8305b434547bfa0ca36a21e2c48f0fd109c6096812b04e20f123decb2518f22c42373c2a319c11b9604a88ce88931c943918434871f004c60a82f722b907be01680bb0869079e65488e2821f191c2f840639ac22ba2028cc1715ed00560318015131207bc3de8045071e01444ee843d04e62bbc131810f1555014603187cb03ce01443de804500c61f0475c89e5071e00544c481ef1612098c0878aae84c70e2c15b88e506c1079e0f787bd008a10f4139801503ce11245eb41e78f7a1efc2e982630ea620e4372844903cd098e0228823137a1c6c41c8262895317fc21a438f802a1efc574838f08922a121c7c7bf0b3a2bda126c5ed086904660da8474802b245400a810f82521b9c08c4015889209cc3de81ef008a1efc00a89ed16362bdc55980211509005612685cf021e09cc0f787bd008a1efc00a863b1bfe27a45898021150500563e0824d207e173c3de806303de01143df827310720e3c5578ab9002a182418790050e36361a1c7c43d062a0e3c0798f091516208c040438f887a33bc254410f84e61ef40f7804515fa2ab453f838f1d3e10f43478cef081e043c04f424d8f7a018c0f780450f821efc3d8857d0b02125c06282730d1e0934764860913ca005c557468f93c22bf400b8aac849b10f4139824d0952208c4038cf1136626c45578ab313a237fc558894f11ca2ffc5ec854b005a166402788a50d1e112482a836a8d1f1a3c808867089532c6c5898b09157218ec2a58315118a31d2126c27301e6093441184491515093607987cb0fa610f413988071366093400b844914ed093658d8b1316122ae431d854b105d05163d8903f095201b2006c00d0289013e027824c9167013c59d48af809e3c82456c00d009e47ea453c00d009e239a44ac04f11fd21de006804f1eb121d6006804f173514c6027800d0a612186027800d10c121be006804f169521b6027800d1d2d0e56006804f072921ae027800d1af521a6006804f1705219e006804f12390fee02783fa8933013c006849890cb013c6ec4863809e0034727485f809e00348de485d801a013c4bd484d809e00344c34223801a013c1114849801a013c6604017801a013c00b4847809e003444a4021809e003401044f3801a013c2794845809e28aa421c04f16d5210602790bc9077013c8684835801a3202416c00d009e31f23f2c04f1c110abe027800d055d0d86006804f06c11f86006804f1e8d1f66006804f117d1646006804f0b211f36027800d18cd1e76006804f1bb50ade027800d056d1e460068f108f0300340278f4a8e7300340278fe68db300340278dc88aa300342a846d3801a3ca2049c00d009e024a366c04f1dcd136e02784da8d8f003470646ab801a391a34dc04f001a3782345c04f1cc11a2600688468d030034422465f809e00346fa4647801a210a2ffc00d107517f6006804f167117c6006804f10dd17b6027800d10d515fe006804f10e913e6006804f10c901fe006804f00fd134e02788488997013c433405b809e016a251c04f10c512860278840886b013c42f43c1801a013c632426785a23daa031c063078204a2031c7bf00c6055c133406388921efc0318977086a1ec46af8869009a25fa10ac753101107be3e082150942245425187c1107212843d881ef1ade17e42c081790c6d128e41c87bf04c7112413144a18f822b0455f859d14f211260ab8128888714f431244358bc6018a20ec04f001a27845568a9715fa17c45604327801a0c9a132c26516210ef60f18d88875b05f431a4265963218ec097c12f163100661c1801906fd08c681f905d0b0108663e287690f0217f4911421584e62b32097cadd15423e045654095944e2b72029cb2715ba2c645888acb0c7620d201fd06300d900ee0d8862480730cbc3dc80e509a500de38d84e10e2900d62188804801b00341d68a31025e28a401a8a351aae00ec47589991c2608c45124035875a28c401a8a11072e10d401c8037007e10d400683ad146204bc51488eb1332014c51c88251c26379c5124053886a17dc02990751429014e21a85f710da238c607800d0efe1d0c50689db144900fe7958ced190e283421e8a151472) (q (ReplayFast.packedGroup 6 0x66c1738f2c842f1b6c3cd407185420a6c038801309ea3d0c10b4b2b8b3e2a0253ec955160e1aec35e8b030a422c0253cc727094129c63bf8b0894db134c44d466781ca199a4a1c943118e29945724a69820e2f8c1ed4a6592aa2c1c1d4839707562a645618a8106520c124b2c63b1e7a21824a1c955160e0e8455748dd8dd22822463c955139e2c1a385c6e3041e06047ae870a84a325545838af304a22a641d4859b0fa22b9435d8521160509464aa8b0715e6166c2cf88c715ca2a043a38250918f25545838af30b362b9481f91f48efb3e4c18f83648dc3095c3e046d387761b8c8c746158dc644ba17ac53d047e1df471c838682830fe41e68955160e0e8417a8b0b0fee0b646628da317f60504238846f00620b7c27c89430dc21b4c30a46e192aa2c1c17a8b0b079a1fdc16c8cc507f20e846d18bfb028211bc16f847100621f44370887711be1aec2cd8b0116061484572414187f20c5c47e88fb11b223bc1a483d522460b940ca80a502be0502370c955160e0bd458583cd0fee0b645fd8da3198a0fe41d080310dc223ec237853105be225c46088770612167c02a81ba8dc30fe418b8c0f11de0d241ea9123022e0b9427942d987f20c5c1d089b3136226e446c884f11de215463783490fa20f5489184711ec211bc130816305b2062446342f5879a255458383a105ea20c48e38af30da61f4435a8965061a025c54c86bb16050bd617a81b519a10bd61fc83cd12aa2c1c1d08a650fa21ad417a86e1161202c447d84770606259457942f592aa2c1c1d08a650fa21ad41e6833b158631c465f82f511fa23ec06280ef11b223940588c6f1a3e2c240f5821d04b220a46598a9916061adc58087430d0a32448dc84a70f6a1edc3298c2f061a23740614a65879a263c4cc80b110aa2c2463886e1158525964aa8b070b3e20c45408c530f461ddc8e39009002520ce2cd8ae48da720cc4b28955160e0e8456a831707f2263c6078349133221544c68bbb11de2c2c3fb861308de11c489181630da60294731496595aa263c0588b09106e18144c68b4512aa2c1c1d086e11966477c5618b03160a321c321859316cd20ce56a898f01622c244aa8b0707420c5c1fc8c0f069231bc4cc8855131a2d145dd89e51b462c2c41b91df0dd62c1456191911a3e321c6388c7f038e03dc0b18df70d031a0444d46eb905220ca370c7c516f62ddc48a42718db61a12136c955160e1f4487c83a107562b0c5578a8106620c144e78ae482630cdc68140d58ede193436487c30a4242dc35491391f1e08e426381ad034603543dc80b702621bac7ff82708263193438586e1122d03563e186c90c9a1aa42638d110f8644e47c781a3035a1b2432686a9098e42dc11c85210dd63ffc0258131096209c45fb80d504da468403641318f8642dc36491391f1e06b40d185210dd6012c4b2826b02611bae6e98d0c8a431b2432686eb0a4129868b48fac8dd71bac2599057207e161a375c6eb0d92193461584b31866038c77c437986f23f2a0d7c1af1b05297636787670caa3a146a9871305462966083857d0b0212bc06e806c87b7041c1ed427f809609fc8bc82390026295606c897a94a318ec61182e912fd265e2eb8996831f1f0c7d641299946309c2078c2d031e0d3c3d583190b6616c465b815f0a5604a2526c329021100de3d688d311a223d448289a507aa16c43f78287006d2926468865e948b38445074a418e86325c3628211239927ee576854513010cce3f587ef218200bc8d44001800e00041994997927226944cb48db975215423fec64d0daa1d9c3a7458f87521aec11387d1168e33b2139c4132165060647590ba801f06040078b188303094c586833b0b9e4194139871b0302303c4c7912d103e209484487fb163a0fdc01788330d66478c8ef8ac71a0e378a0c0c25320ca09cc38d8b0d03ee0e7419d85cf223a27ec77088db131e2c6c4a6858f15d220dc3fd83f71de606022c7c7fd07ee3bcc1a7858f0ce1236e1ce8ee1131e303c4a681f70b9e27b42078729068e3bcc1a78319063619c4062816b1092125c2c38ae884e7173c13982530676173c40f800f163242244fd88db223927ee40f8f372111236e58681f70b9e236c5b289fb0cdd09ce58681f7073a094c19d8a411dee26945228c0f131e1fac8968272948b07dc1ce8ef319263bf4139cb1904e62c6a520cb0d07ee103c58d82731632324c5aa8d06947f1b6c259883909be083402648398db612cc81f91f51df1174607088eb172d118e27185d10b61055e41b8637036a070461487a10ff60c0c23141299daa267c480880708820bac2078a230be222242a885b3144e3a2c18d813e802b15240a3400f82520cec41c8157001e005251ec1b70882322a51cc43d072928de8198edb0bd928d632c865701ae466a518cc831079028e0518366945b1c4c80187a08fbb06fc0818130802b005441c87dc945700a4012857486670ccc24f4a299a922a1a513c0a502be04fa0a0c141111217f2512c4eb09c60a242544a23a0660bac2fe46e7846e1b9a41fc83f037528863c0843491c31e44338483f89f2226a0f3c31503ce2d823f9cc3304a11a2672e806485eb31c44708c8684930bd4124424b83b2092a2abc651091619f2196c32d1971130e45b85fc8193032406784a884ef1cdc13b442796663adc4d285af11a1) (ReplayFast.packedGroup 6 0xd6c54c804d01ce044426f84d708aa12e45858c250d320ba479e825510ba11045ba4111894a12bc266811a80ef255458389430fa2263c5ec894d0cc2279458283c5146631e412b87ca80eb2b944aa8b070a422bcc03a86cf1d0a037c03b859f1502042c1da908280ef00ec5728d5b1612250c3678e8512aa01d44dd87c70a422c045838a9902ae29f47708b0b131e25345ec802d00ee1d9c32a8ed9048a041c088871b149504464aa8b0712863b844c78bd916662cd456a407792aa2c1c58089e5160a01dc1e28c790fa6364a03ac6cf02222b9401d8d5b1d0a2c240918075161620c43b7879b08ca0b343d1412392aa00ec5728d5b161237c42188b0715860e5c2908b011532055c7708b0b070a263419c8bbb033e2e3c38d848f0ea6297432a8d53207d04464aa8b0715860e5c572852116022bcc34389e502462a6453e8141161237c4770898f132a26344cc884f17b222c45dd8b4510aa3a140ab8b0b1d7222b469a8805005a17045fd8aaf0ea60cbc0cf871b0e4e1c743cf84d30f9a0c0c44d8e331d4e11d40dd81110445067e4aa8b0715322b0c1cb8b091be23b8442789e5161622b4557898f17b200b475c894d15ca29f426c87eb0f820fdc2888f7f20e1055e4188988828300ec6ad41238076048c6ad8b08824701d458588310ede345c911407595863ae403a8955160e2bcc4f2859f0b1a2a040858aaf21fe22b203ac521160225546f887e3160e0e5c57989e5186a0fac4d88bd90b3e2a040858aaf062a21ac3348b8080772554583860500762bcc0918b0b1ad220940a0815716061b3c0cf8b0100ea166c2cf8e1315ca2a0454c810b1b02012c5578539238a137c207921112c63b9475c8f5b00ee43ca03ac60500ea048c585814102ae2c0c0cf86cf12aa2c1c4128d690076263c4c68bbb1b4630d456a8ac306621f1c4638ae51d0a07bc29c91c50026264c1c38381242206ac1db810706e90ede06c8087079507be3e38b010d9e255458383b719e6369c58280771df5067e4aa8b0715e614844194157828225545838123161620946b48af3007601d4302819f03ca26345dd8da31a66352461b8ad505d62c14198815704a6438c0f78b010db61cc43cf41ef92aa2c1c302814102462c2c41281e5131a2eec61b8af31a66067c17581570d76368c56a8075007635245828b4d0bda200c4c78c0f17b225344a189e5138e00b40f7885d15ca104c3f685cf04a22abc17ac1f7141909460838f9707b507964a18955160e20945a08b9e833f250c3f18955160e20945618eb9186a0fac4d986b705e9055e2bf894100fe23240ab8aaf153225545838af3075e1a845954157953205044a18955160e048c585882515e61814207859b15ca055c58082510c2a26345828bbb1a91055e41286b70fa22f744c7899917b2271c42a802d0bbe0c2413941419612255458381231616209457980750c0a166c2cf8ae515023ce47608ad51b4605044dc8aaf10aa29940ab4123833e2b0c22d8aaf062a255458383971062471c579803b00ea485c04b8a991606089c35d8123132a26344ad8b451a3e3e5456a83c321e22c1432181e5119d048e4aa8b07238e20c404b8b03242e2a6435d819f15860e5c579803b00ea1f44413859b16122b946a6812288b72554583819f15860e5c41891c7007601d43bf8b091be2116c13682510fa22c0435b80971605116e4638ae50c3e471c56a832b078620c40f680991ee22d42136c99910aa26345a2898f11de10cc136419f9062471c03a8e448247290c3598123033d09b618e83ff1a3e36f41ea821d21f900ee13682f1086201d44aa8b070076204422d845715862b5418e88091602485c04b87a115322c0c38d914d1336209c5388aae90130bc42a7c6db0f4500ee136809100750fae4aa8b0716122fd45cf426d836210c403a860512aa2c1c8e38a5b1a522c2c2338539104a0fac58083b704da268454c426d92aa2c1c58588250c0a2fd413643b792aa2c1c35e86b715320edc58143eb92aa2c1c4128bf504a101d629e854f140601d454c8955160e0ea441287530c0a200c65289b30d7a0bd6427880e80eb2554583882500ea1d4c30282f515aa200c3fb89b910aa0fac584894307fe2d7c237871b08870c0c6c343eb92aa2c1c41282f515aa05043bf8aae85eb255458388250ea6181417a8ac31d7220244d9884f08860fac302875312aa2c1c41288091366213c5a3876716050fae03a82f5158618143a98955160e209475c88091366213c22186b5137221544d8896717b2236429e8b0507d63ce4584891716023cec63d863d0e0645a41fb82871e49245e4aa8b070d0e0e5c41289e50cc219341ca8aaf122e0cac8a04395881e0e5418a913688872554583882521f10fae4aa8b07104a1ffc581878705e60be487c8955160e20943a986b716023ce46c38b090e3630cc4de8b810b9e2abc31b817107d50bd64aa8b07104a1ffc3a986050662250c4018ca51366213c17a8b4b17da110a5a5c23f0f8e3f048b442f5968e2c0c3e382f4968f25545838b418d6e203e1288b0080eb203c585881f0ea618144aa8b0713ca200c4d989b1109e2f644b388371612250c5cf8b4116021adc0168b030ece01d458283c50fd62bcc5c6850d0b361f025a0c81f04a1153e17f90f48927153c484411b8236124a501ca0316152cee18a844c9673)))) (q (q (ReplayFast.packedGroup 6 0xbc5ec81cd17ce2ccc55385cf13ee42d449b8b85052a1e3403640839062488c16b802f00761ffc1cb8083131e2654136894d17b2256c4ec8ad70c761adc90b8a93044e327c7388d270a5e1d94027897881070e5c8bd90f9061a1ad43d1407792aa20c49118b1916362b1c56c9089072e09b490b917a806f25540a284310ed220c410c87cb005e00dc1e1835908b21ebc3d88b1916362b1c57b90891aa601dc04c898f01062f6418a87e91566173c865893711cd02664aa8af71632166c04c91928107255458c83971636263c4c68bd9168a2cf43f48b631566173c70b90ca80ef2554017803b028a1da4418803706b22bdc2a583c30f5e354c8178b1921121f2c5868219158e2c6c4f684570e361ca439382550e261c443d08a2d0f360f7c27f84f504f609d435a80a100da1a9c87c815b1566263c21a83150f22242201bc8310432394401b91c70e9a004a01bc955028a1da441882191ca205e456c8ac7063a2c6484487cb161a2bdc58d89ed005e00ec16b80370c0a181c30588150bfa1ebc87d871b22a6109c09e86aa806f25540a2876910620864728817916322b1c1cb8ad916360ffc017803b15ee152c18e908913da10c40d286390fbe1eb446780370a6e020c47d88f5133e17642eb8076834b255417b802f007605143b48af70a962c648448b1b21f61c6438d84e12376239c2e7880882f300bc32a824f0362471c60a82f70ef24414248851a828b255410c87cb005e00ec3438145205e05e4565809515f62b74588854b0c76242409788e318fe1f6c54441798ed21f2c10c8831028a40bc8ef81790d6a1adc3cd87a316262b5c562871b0606209c1cb89ca82f31da43e58219106210c40a2902f23be00bc01d81a513b22b7c5698abd15ae209c2a583970c7643e42e0898f132a26345ec890912b60c7c19081790fd21fc438d8727086a1e6c2ff86e9097a2a4c1b1858e82f3051481781a510622b4c8ef87cb043205e20d2c219106210c40a2902f23be069457e8ac1211a209c28c914d0b9e2a5c3169217238d06963e58219106210c40a2902f23be00bc01d854b0fee05e62e7880912aa0184017803b0a9610c441886370c5a30240d2908f238e05e490b8c6307921c6c462880f131e1f4c4a68a6306b9203e343917b104e4462404c8310c6e18b40e091c71ade318a3fbc6870fee0c74343839710022c4c31d83bf01062a8c3ed8a8a9003209c6c447f7959a35144138bdd077a01843edc6e922c1146657e8827072e36221d6c137086901de1ff84711ce601da030c9551ab201845654145906218743168769043220c430e8e5f102a1ebc6a98f39207e0eb428c4051931e1a1c18a814500a2242228cc769005e180c28c8dac8fa726345a2898f187637346bf47cb90621da47ee421990620862370c955164a2c7c5888b4f14751ace683917b131e259c3818a9f161e324c55a468992aa2c9458f8857162118863e283c28c3f125c7c540718e2601c438846159062261c1e1451d92aa285a1f1c2a108a20f8a0bec04b0dd200bc8e386350c5a137c0be851d11ba180a2efc76f0f09153e11f87c702b219349074537863a216226cc02f0075135e3db8a34898704ec1ec42a783b60a9a254c4c3051d124e2098907070a16c2240c1f1070904c632e813088b73dc43104455866204221f8cedb14450fae18b813b11a23c2a1dbc025004e0d3a0a8c15115b901160228b26870b13ac27184a886eb30c438b8713035214dc21c42dd8742359a12dc73104b5095632e8fa48447136c18d849283df144c3f241e5845e073c0048c728147029c051404987620ca402490ad17e5067e36d879e8283194c32687af11d63d5c1d8868882470c6c323411b889a1f32045c753191901de5368df68077255458389cf007501d61d887da80772b9401d8955160e279403a8b0300ee2b0c1cb8d5b161237c408d8b0b1d72048c4c7898d1332213c5ec8bbb10aa21344e18b8f155e2c143a981410b9e17d481f87ed17ce1cdc1fb8ad506560a6c6a981a90e2a196c045414192aa00ec6ad8b091be2094431781b508e20ffc56a91f11b5d048e08d8b0b0076356c0f28b08823700ec6ad8b0912aa37c458388310c5a119431a85cf02361ddc3ba87690026068c0df8c2f150248641f88b010d6e36a208dc03b106218d40da85cf12aa37c440d84310346027c0e183ff081e2b54557832b01ca326482787a08223041c7cb8a5880ef01d45818ae512aa26ec03b8b010db612cc26f811114fa2a648fa804b207e28fc3a38e5482231b6c2598595160a190c26a84b90076250c4aa8b070fa226544ad869519121d4c58588310a9e085c166846480ef00ec5728d5b1612250c4aa8b0713760d7c03a8b0313ca1adc31d87d1131e26544c6899917b2256c5dd885500ee04443f58bdd0e521c9c2e7868b0c5a17040b3827310620b745858f3d08821fdc21b85f100fe243c4648f99023607dc12a8aaf1f06094440085488237303c5ec894d141a19c40238007001221cc240411192aa26ec01d8ae51ab62c24583807516061adc31d807712861f444c7894d06be27941fb83ff082610442078ad5155e1b846d4871b0e4e10d402d8911022219c4023800700122244240411186622fac54086ed12aa2c1c01d8d5b161226ec4a186b70fa2266442a898d177626544ad898f0c7627940f583551b22) (q (ReplayFast.packedGroup 6 0x2547fb4133933604cc2be499b8b8a455401d41339a02341409985c691ff152c132458f84320e242c7839d10220efa2dac3d507ba0fec47f424d8eb61d7437885b5027604dc12648ff827617f2261c6f309861e023a0c9070e8213ac2d84741920e242476583230f39177e41892228a9f20a45ef40b390622f7c48a871b118d017632c865706520ec47ab8fd50165007e00f821900ba209c55c839990be055a02ec01f0f860f0c55488310ede055c367885f0bbe1e6c3d18ab90f962a9c38d83031395007e017821915660e6455886b709b22ad400f805d1572153c413848f0fa236a44c785cf0ba6253455583c31b361ec4769405d873237fc55988291e721bac5548aa711fe3e0454786e91a2e471c666862d0e8234b402e921e91ff13642a0854513362aaa00fc2190f961bac00f4865870a16e22a7cab504322acc35b8ab9003e209c8a58cd718f10e665598219005e0e642a7801f10ca1d1c55548398c86214486347478e8e1fce8f987f28e8f28fc41c874711fd219655c914b0432209c554802f156a190c26c85d3084a200461d86bb151e16840be8a768a9f20c4554802f156a190c26c86eb0e8632748e58aa71d320b2c55585451f02361c54743999e720e6438d854f10ca2aaa4d0c907178a26041908385025d21961e187af199d153e8058218873300bc5598219003e153c35d8a8f201a0e641e1454f84322ae441384d91b52173c2e98aab07861ec459644d78b3e29da212c54513923da21c9c1e304ea0e4c1df4371982a29820d6c317215d02ce32684d680e71b3c194827f0f8e0e0c1bf905f06e206b432686570166004c78c835708a2337c039874906f509fe3e38659048a483a039c3af2356153c66f904500da1d44212807283ff3f34264804b1d0a0c3c13f82d103fe1e7c06c897b22d11ff60e085e90c5d1cf650485e3128d000e18c8002825f1eac09746258d8a1ff21dec8270779133632d84cc84df019c137419d836e067222bc82313410dde22b917080e30954038437186e20dda0a0c6510281180e033873c8b4b169431245cb8b4a180a00dc5a50035157e2d2855e8a0b169428245098b4a142201dc5cb007517162e2803a8b8f171c01d415582aa00ea0a5c14b007513f627e803a8bd717ac01d45ef8bde00ea0a6c14d0075054e0a9803a89ef13dc01d461b8c3600ea30bc617007517a62f4803a8bcf179c01d45e58bca00ea2f1c5e300751406280803a8a07140c01d44fb89f600ea2adc55b007515562aa803a84c710f41314003800621921b1cb9d06c50e461c88b3a8ffb1cc43fe485f9062435a305c02910bd09be1378044833b182c0ce478d80d21e324d0c39f17a9266e41b8ca09313464c127418d904a06321e5d13d04d9047e1e5811e930f1f3c63b4145828a0bda231c6dd23110de62a2846286ef0ddc1bc40c9804a03220c5c6db0315255606f91c89287209490246a187621a8224cc0290931218e0138862909300a44244845804e21124a0c06b1a49245e755829491d74434132485d9e6a0112373c82721b50506197814081ab217406a4337866e1b9a473c6cf14210e3e329838e8daf1b5c626438b871629aa21cc3310871231e3b89220918b19345f446c98d9244d211ac653046922ce3e38ff890e71dc47e1485d8dae2d2242cc6c916e51c2e1dd870a831f1dbc0c74857918a05e2425c8e703290226044827490670aec73e481b8ca64572020c02f00810476326811c902f42240ca47dd9c1609b23e7cdb5008917362cd82f68477012c3ee823a8b9345a4408423b847e012c11d434b8b9200ea11dc1590dae3f5411d8f1282e3173401d401f803e0eac53b8dc70f9605c40be888482e32ab44078d771b8e1f2c01d83ab14ee209c0b88abb02fb1ba48b9883102f905c655a8f0313662564025834b0f9e322200fc3ab14ee371c3e58389155a007c0258d81149e185c299853b228e2e1c2e4862f02e2282481048118da208fc3e390b718421edc841480f95720e84136480984561b1a199c95506651fde4aa8e5a8fbf255452247d392aa27ea3e5c95522b51ef64aa87bc8dcb2554372409592aa02523e4c9551165014e4aa80528f232554743477992aa39da3b4c955220501064aa80408e9b2554898471992aa44ea384c95510951aae4aa8a0e8d4f2554384401f92aa007a30ac9551991181e4aa8b4e8b1f2554875451b92aa44aa28cc9551a1913fe4aa8f7489eb255483840e992aa03a222bc9552181109e4aa8fbe87bf255479343cb92aa40d21e4c95507910f1e4aa83ca877f255455042f792aa27d214ac955163d09ee4aa83c684eb2554565426d92aa2c92132c95515f5093e4aa8aec8433255455b41cd92aa2a220d2c9550f9106564aa8b1882f32554588414593ba166c4f0412f8b6216dc0ca900081334194896408392aa2c9456f8b1323062a8a03bc95504c900de2a58fda805f1da43e582191062484c01b861517be01dc911802f007602640418adf15fa2b34589854b072e18ec1df92171545020e04c8827010502664aa87690f9608644189213006e18545ef8077244600bc01d8afb1622152c31d9217025d020e4aa87690f9608644189213006e18545ef8077102e1ecc3768083158a2b0435b8099131e166c3e89101157e456c18281e2813308643b49213006e185455e87cb1062205c3d887af2446) (ReplayFast.packedGroup 6 0x28fc127827505ee0fdc7b881df096226147a9852303b606543fb855b09ee424c7c38155063e17741fa85c708922ff40f0c8b505ae0a3a0efcf7109b2011414383e703b6145c01d834b0f6a156c30d86170412077c14e41db852a261429181950fee13843218f8913ad049638d818f023a1244136871909b20f7c30a8295008a28fc127827505ee076c2ee8841071e0a1c0f089851ea606543fb855b0c86424c4eb800d136211e44b381250e0e138401d41e1852a124426c83df071e0cac30a8249024a2edc65d86ad17fa2912092c32b07d205340aa81530ca60824196889303c20a741aa81250c2e18ba124c4d9008a09d417b84790ca212342458489001a310c01d90930492054c0ca86c523d50e3e19584d90c2a011413a82f707da01bc1f986ad071e055423c800d2126065436289850912387a0edc71b031e047424887190656136416a81db07da01bc1f986ad071e124e0a6815500da13dc255852283b70b5438d818f023a124438c832b050e124c70e898503b627dc0a691d502a9124e08e84d907be09b430a8295008a28fc127827505ee124a16ac71b031e0474248826d09b20f7c38c832b0c2a0a540228a3f049e09d417b836904220b5470e8287092706543fb86432126275c7c3831f064226cc4d88413124a259c22485750e0e24642ff84e71e7d12462f38fa6823b063c08e846d9e7209b216dcfb51bee0b6a1b4c2c1061606a216dcde308da0b6c184411d823a0da40228a3f049e174c14a848f0fc615140c783cd05ee1c6c30a83df072612443fb86f1130a125c24984490176104c4d2809f124a058c2ba44938eba1e0443a860f23ad12463f183df0c2a01142e987250a8a09d417b871b09223e1c4028195082626cc4d88985089224944728907178a125c443857501460e147a2411d823a0992248c0450e4a1f8c13a82f70c2a0f7c7c38805082626c422488871341047624786dd06d2011451f824f0ba60a5439287e30a8a09d417b871b0c121a7408e81950c86124410c8c431476194430a83df01423fd47e88f87063e124c4d844918a8a0bdc131411d808a182412785d30a8a09d438d811d04320c5424885b10dea18547fa4491849e174c39187250a8a1c6c49c89251c56234432580c909211a761b48045147e093c2e9848f0a8a0a5413a871b0fee1bbc378811d0b620864417893886d3123c38d883106d21d4c10b4369831e0f0c3d78831147e123c13a82950e360da418a8219188a09d418a82190e361a1636d8e411fc10da61ac81950c860f0c132824f0a8a09d43e988cf11c6255c46a8685043231141df8393044e0da434e468587861ebc13a8d6d1f7112ee2ce81cc8923093c2ba849713090aee0528574843f124474641fd8a8a1cbc2ea813703fa23c449c83dd0df216da0fec5451c56234432586f70dea1e74479418f843e1f2c10c827502a210cc51f824f052a0aec38c826d0cc202c447d89b1097613642a280b111c61c9433083f904ea10cc17b8f0d043a063c0ca86ab0c8608ac5b381ad11aa033c0fe8fb8897709b413a82f7008a0f7c15b89d711b20e5215dc71b106e0aec170c5e70fe90aee0a8821f04320fe43e582750866025451f824f052a0bdc38d854512420b840ca86430fa61b941f581ad11a214dc8da895711aa031406788f101de08b41158caf0a360f540f582bb026a1bcc342871f0cd2032421a8695097617b2342c1790dba28ec33f87b50f6e194406142e19242094c51f824f0a8a054410f821907f21f2c13a8433012a0a5417b868710be01144f28dd116ce23448da89b111aa23c465783d505760b8438f868493cb054410f821907f209d42198095052a1e4437b8c9707aa07ac8d188f0924328fc127854502a2087c10c83f904ea10cc04a8295077e24844e78195192e07ac65788d511da34245b349cf8c863e02490c3bf049e15140a883f904ea05e43c88de2843f087c3bf87188d0b0f5c1ea813b026e1bcc1458435101618342f6421f84ea05442198095147e093c14a82f70e36087c70e819514b2190c1df86dd18861dfc6228a3b0d0a1ed43db865104da125c1ff89cf09b220c462885d30a8a292437288d10c0a24844788c2f102a15d41eb89ef13c9273e14a81950c8610cc02283df139e275a10fc20f077e0824108809502a228fc12782950e3629643628a4104da087c19783ff141e156c2e98fe1103e20c421286ef0ef1296613a8433032a1aac3218f8111ca15144d984d90efe01141ef89d6941f083c1c98209042209d40a88433012a28fc127829505ee1934520826d0e4a1c8c1ff821f02ae350402283df00da056c06d84a1113209942a18a5901de03cc6fb80c3013e174c0a5421f84da1c6c4c28393077e09d421982f708f212ac507806d04ca1f0c0ad8543008a0f7c2248a5901ee03e42ff8781043e326a52ccc870a6e239437789b3167d07f60fe88a110812916682834a948718241324a3f8e361d1c74c8718941f19343628e4b0cf91dce19c801320823d3450746cb8d961dcc44e4229861e46820f2c643190a352c314822903c928ee3298d1a89530b8c2544a358ca212b433e4a178c9a1b2c7874a118b22275a507c15507e9283618a81510c4209d2397c05b0e5d280e27085c493f7240491b49f7a36e2edc15349f5811a0a9c03749e5818a2f924e7c6a7136526ee2a182649337))) (q (ReplayFast.packedGroup 6 0x20140a889b10162086436d819f988639048e8412182420bc417f819e82431ee43d887b50db619f424682070f3e0bb4177838706fe02f411a8121149d081e3dc87b105f20bf41c3837f017a08d409081da83fb02cc08e871b03fa1b6c4c5821683fb063c3c38216831f1ec44188b53234a24548fe40b3852a012438c826d0c9a1b1416d82131c820834103860701661504083855b049e09942e981fd02ae0112059c0490e321c6c08e80b30c9a0d9c4c240b380921c6416d864d0d8a1c6c08e8301011e09b43e38de90ede01140c7824f01660b0430d40b38e36047402180490e321b1416d864d0602084c720820d0f8e37a43b7826d0166023415383df011e2614682818f049e0efc10c839d03d610e42e291e702a1063e32687c7146a063a109c0490e321d1c38d80490e32047432686c505b60c04185876f008a1f1c02182130f720e3c35281a105aa09e4317438f849e1c6c08e80490e32193436282db0602023c1368c8f0582156a109c71b023a012438c864d0d8a0b6c4c287c706ce294c3578ca704250d9e3e38489031d0c2e32686c5060202345d891d0860345a45d888b323a61e7a16dc04920721c62160c2c104c902ce02487190e3602cc70e42d58f8e1a940d783868167012438c811d04e20474024871904ca0b3c3a3824f04da023c04682a70562329c10480b30ab60114160c5d305a90ac60478429085e0cc43848c4e85270d441c042718d8a1934123c7c7088d063e06f87ba80931c6c71780438e3601240218837118e010c2f385f7049e34b414a818f008a173c0ca87f71486190c15682f700ce03b679c815080cf151421b880b1362241c1bc87408087012408e871b0e32010c04887710c9a1b14474879f123a0c42021c18f0e320114024811d0fee091c3158295032a190c0c780450fee09b4391872507be1c6402485250b9e047417b871b0e8e1b6c127877903620cc449280670bca077c13882190c0e1d347c38431088203b4021843f1e5a280425d40438a4a024417b871b077e010c8718f2d0bda1e7c2a184490a76033c67e84d484e3173c1088419056202e41328497018a150c2ba40678b9e1de412786db0a4a0244033854511a209c40c583110f3e14ec26e84d5009a12c4147c3b11bb909c6136804517a20f7c10c86071daa0c6c18c874d1f0e269c307843f12d612a43e484eb0e0d091e13683df008a02442e7871b0e8e1de419882650db6085c3d2853b048e019c1248fe10316181a123c6db0b9e077c90f82c10596438c26a83f30862129c0aa8f870ca6390430341b1934a26cc508418f8092047438d88310dd61dd410b87188093063c024406b8d8a40a470e404980d6047413887c700921bac8e3876f0e32091c7d64049852a04740358605052609c43e3824f04ca150c2e780450b4a06c416a8d2d00921e441478f3902a20c5c10c91510a310b5614a824f023a0b5413642938b9e0a4a138c06b0c4e18142e7811d04e20a4e26c85e703be0b6c0224271852a0654321824f04ca150c30282f70e36034402285a50fee2fb43cd86db0e3205e438f87211e72054421b87411fe5034608e871b0dd6471c38c8777042d01ae08e80d1008a20c43e289151031019e03580670b9503460c780d1009209b4132824f0b9e04741af829510460b542f281df04e23b543f68be704320fdc7be815104221c2405c83551b0a3c12138c11d052a09b416a82db0c22184c3ff8543134a267c492827102a21de437787f716ce19343628e41043109c62a182f70e360cc43848f0502a6004c16b82930bda10e422482cf1ee208640678575092e09c216dc26d10461ffc7f5815106621c24782815300260a4c185843907ee1d343a987f7048e0c0216ac8230a860bdc3048feb02a21c24126821903fa0fdc2098449053a26c448385b3026a32ea14ec2eb10e907f63048823049207f43f6424d8c12103c76a824903fb27ec4cf40498cc2093c13285430b9e047414a82f70fc61bac41b85e71a5a17ec2108045055a05443048437009208641fc831703fa0a3c1bc86f7127a23d41ea404980921462068c18f049e09942a185cf023a0a5417b871902f21e4437585e71a5a1c7c39080450c120a3c79c8151086e1d0418b8325064626c440586f30eba1d6c1268939127a249447a80d107b2130c1d640d18a860ff41fd84a3109217f443d8575033a0342147c8d1127216cc2d881350de23fd4218843702a20cc47824235903608d41e342498c12208c65b41df8bca17a403641db89ba14ec527418f8bee1d1c38c41258c2e18ca08ec295023a136451f824f04ea1c6c30a812504321f2c18a818f0e3205e43c885e70e3e1c8441b87fb07ee077c0ed8e2083bf0c5417b84350942226446181df0d8e234448488cf11fa238c46a836505b60d9a0efc31503e232bc0edc8d51376233a0c7c275024a1f2c08e84d90c2a0a54022818f147e093c330846d04320c5417b87250e46181c15b8a39002e2364715893b019e20b2092c11d09b2185414a8045031e28fc127827505ee1c6c19584910e3209b41ef81250b9e17942f48f7100da084470e835b06aa06543fb80c507123e1c16a84130f5611244048c9a824b28fc12789bb0e36063c08e84910e320cac0ed8125018a0d6c1968211092627da0edc2950e36063c08e849104da1c9438c84d907be0cac30a8045079a) (q (ReplayFast.packedGroup 6 0x4a245c61b0025113e2458397089d122e6998ac0889f166c846844e88f300342f842138ab6084a236c7c3205e1e0c2744215886e0fe418b83471b6e23541818bbb042a1e7a091c319024511767bc8b1c888f21440bf44458db21d6c380442980fe375a210c4fb007609ae13581530ed9107e368823907a50ff61c3857c85e318245698e3107f210dc5b385af05e10fee556860908890fa61d589ac87b317dc1ec88370c6e070461487f4825703bc0df812a87cf04140408aac87bb47a481143d98bee20dc6898c0887af0e1c2c243c794fe29ec8ec8a8c875b29fc41e8a8c871f30fc33a43818f720e040834387807634042e343838f5616da059c4fd01650e061ad835704020f221b3cbbf0dbe0d6a00cc7b1020e0e3411b8018861729a403643019b422cf459442ff8dda000417b8701144a1c0a17ec27513360542033c4371016019c4d8828912ce19e217cc2fd032a1b3c37683010f220bfc0a88d2d0e960ab42fb824f0bce173c41b879b0ea60bdc17c430185fe054417e81950bce17dc12785451a5a1d2c2e782f7192e285c0f58211077e086418b839d04ca10dc1fc8609068e236432f42ff9a5a1d2c41b841e85fb34b42fb824f0bce173c32187551e720ab417b815105f3290c03342f18ae60f5c56942ef89a624fa176c7f50ff20b4c2e285c716fa389a16dc5010b8901a600e8daf172601a428242d58e0a1c0c3ad84ec84fb1ba413e42c18f6e197432d8bf0856313ec38b428d91de38142eb85530b56128c323828d07b90a4e2e98b6c806700cc619426b829a097c6d7815484bf140c32d8710849b196466c4203840608e409842358a02180c4f5811c824319543bd8120839f18142e240f98e22354c27d806c806f00dc13240f781f203dc3e4418b80961b8c6be8dbf1ac504862808710823b077c2ad80d18a0202ce30b85c4815b053401d407d8bc615545964043959a188456f400580fa190c29685291912301c3838f01039e0ffc21b822f074e09742374001809208d438d80431c5e001402283df00010016002883101a10006132871b023a010c05980491c5e09b42b080050c0a0a5439187250cc2065417b87f7058235244d88bd9017621040008935077e1b0c64484b91f9a1462000c265032a1b6c330835f05ee09ac05684b90b3a0002056c15104a635244d989b117b202ec46c85431bd61c8c392866106be0bdc26a84dd096201340868001097a0a3c10c8607073a0c64064831b10c60d3a000cd4913622f6405d844910fe26cc5ff85431bd6166400080ad088203ea002c0b3052a1c6c08e804302420124717819506be093440f8831008a1fdc0c58747049e09b402283bf04d6054413287230e4a19840ca864305ee1c6c36d825f097212f425f84d50362125c25389250d4e0a4c4eb89b117b202ec420887b000a191c18d80a104320a9e3298950800b150c0e280050632084c2e98fe485270544022826d0e461c9417b843f088216442f6899f08922eec1538f03038a084a12fc2f7032a09b4392872304ca011416085430c86301c112822104be06c4353800108820a4c158425f808a0bdc13687250e460b0460382210a86184412f8deb015a0ac400042c192b625644da89df03610ac60228441087e150c13687250c860bdc1538449112217b42ff840f13be184427389b1196e15b446542a7808a110413685dd082602ec124874d134e18444b585c509523662149c5430e461c9400380ad014e097c0d885ed124a242c224849f0bba15d212fc9df0c223a42000c7230e4a275c7a089b3136226e4492895917b2215460380bb04ba097c11084491eda11bc44887e7014e00042ba426b84ca065432182f707fe10dc66289b3136226e44ac8bd910aa1d1c12786a701760c9419184490bfe336c25e8c0704ba097c237418b808a099413682f70e361d1c1278543031605443bc843704d6177484984bd08920c9419185fe83171b74132818b0c0e092c2e28a3b0aae084a135c6dd198a26cc4d889590162301c10c821d1dfe39746228a3b20850936021862c8497174c124421382aa171a0fec7c5103211743c2419f98861a12024c0490e310486021871b1c5e1c64090871b0f6a39bc38d811d008602cc14a8e2f04da1c9439181fd0122063c0cf80450fee15040ca82a70426041c2ad824f0ba60994126877904921824781821907ee26c48db89071959084e0f5818f008a07141018209077e0864303839d042608d63a3824e8427149432182f7036223644ac834f0d2a032425e826483fb1494048818f033e38bc13680450fee0a543da819505ee1ad433f867d03d60a9c24681fd017a452451d8209062208643cf853d0e8e3504127806d036223646638947039907f63da86b50cfe02440c780450f721ec40fe824b03b209941358c43020e156c1c08219049e081e2188e6883fb1ed435a867d091a19fc0c780450f721ec41c383830862416c40289b117b207f43a38d41049e081c2af91490412185c03687fd078d081e3dc855b01822e247b441fd8f6a310c1018219020e156c80f824e833f207c3fa83de824302cc08e818f008a1fdc38d81fd103e20dc136812100261e1c10386db033d08360d0862e833f09b40c780450f721ec43da867f054e067c0a889f5219a0b3c14982b0833f1ed466289b10162067c10c4207831e01143da84310e12) (ReplayFast.packedGroup 6 0xa54321843700020bdc0338ff51016175419183251362259c17f4051852a1fdc17c80010efe086418b81950c8610dc13286a70a8623c44b48ff522461c04302813509c20d2a00ec3d92212014400e80a902ca166c055877f0e6620dc1ec882502f6014400e80a902ca3ce422788250efe1bb44c7898d1332303c4778bbb10aa40cc09289431db617f445b821722c610dc0a34217904a0fea0bdcaad07420bca0b2c2890039051e18b83f91d7e31ba092c825206e2b6455987cd100a0b7c2df40a981561dfc37683d9155620941d08ae7024a2ba403186b70fa2263c4c68999181e23bc5dd88551e722b4421b831707f231bc6e88da322460acc054412587b202ac573877f1556051c8d5918515a102ae399883702c902a61ea834903e202a42d7815f174501ae24d88490c8e1e742ea88a71d95007600e83d92211007641b801d0e860b840358f39104a04943bf85450b3602ac2b98af71f9e2be2092c825003a01ac79c8743106e0f645688ae90f1210dc7f489b31372213c42a8119152a1dfc55584430b7d04661d4856a81931a8428c40ab8b86182457c8ad322d62bda00ec8250efe007405583d9023203241d0900a81930f64055801d0efe209408c84fd003a0f64055877f104a04642a2805106be1f444c68bbb024a05d42cd8af915ee03244df8253098505d657a881d1e05049655688851e0504665738ae915561e2457186b707421824652401d9e721dfc05583d9104a066400e80990a32166c7e68af515f22b4c57b84b9086e1adc7a0401d906e179c3bf8119131a2eec2e1860505da156c7178ec3003a30a40ba817b069604942834199904a2b445558789086e0b647f440ab80a21dfc0cc8f3901560bc46e382fd21a610dc10b8aa885e30d8c17882fc86c70e2411d83e885fb1514412859b155a38c42b98ad307f237442d088d111f626c447885bf08e233145fd912305be13ca055c3d915a210dc05542f1886e458a116cae715a22b8c54a86bd1b15066679c82f1045a1dfc2f388370fea3b0c38d83f7104a402c7e281990c7a491454f419999260662178c6d10a8108b6412877f106e0f645738ad1155610dc1fc82d91b46237c7f48605152a1d4c36884ec842f3a74064c8250c7a066435e81f71dc2324c4c787210e3e253460791ff0ce2126c064860a81fb0e241f48dc71faa040c2e440ab904a2b9c571883d1366213c70985271529014641b8051008a1854055873301fa05963fa82170bcd03f613a877f04320c543e587330dda0f64127883702f20a240ca863b1e7205441fc87df077e113c2a288d10f5a479429b816507d623c44d98bc7045a146c1ea828b19f604f407e8ebd1172220a145c60910161d4c374879a85131ccc3b3865505e21c4a055c051008a20dc14a82f91d9a014414a83d9049e01143c880ab0fee3ce413282f9106e150c76f82fc815701440bc8791008a0a5430a83d9049e1a1c79c8265012a054413a85431212233c3d688d311c6235447a890505121dfc10c87cb07f231d47d78e2313b6448c1ea893b01560a2c754888a8513150c04a815105ee182417e83790eb61d742da82890dfe0f042dc85d50276288210bc77f0e6620dc79c864f175a1fd41788d2b042e34b2115c82517762d1408d8cab17f640cc4a18f5106ca17c411586930d221a3446d836285e320dc6ea86450e7d046e4128bbb168a40cc08d42c58c7a199448b8ada823334ac4b84051906e0464399877f00a23ce43278bad0fea34ac69685e7058a085e16791ad0e2e4454282405185e204643bf87cb0e6620dc1ec821705e63ce4884877f131e303c1ec87cb1876318414f898d17762fec22783fb107a2b8c5608af70a8a0142227c8370bce3752179d17b0fa2146435a804b03b61e6a10bc1190efe1f2c39986ed07b21a1c3b386550e260a1c0a3829f05e6263c607821700822c545708abb13b62a92179c8370fa2149c35a8460842f263c4c6899911de2eec5a2885519562fec61d87cb042e113c21482df089a11bc55383f91579085e5688bcb1555051e32a87670e6620dc7078d531a5a1fec69791b30da228b208cc3d9221220940a383d9023244220a3c77f0f95046628081471e720a7c3a188370db6085c3d2875317da0c0c1798cab002626e429e885502323332280c14700d70f643a188370a32085c03591691a5a15a20a3c14705e30f644129108828f0f64884883707b21dfc3e582f10a0226340a38bbb0bce3ce476f85c2828f1f2c4c68bbb028e0f74304860d13c22b8c5608af70a8a10f402845018a022622178c3d90efe3ce414f8c3b0aa6151c17885590b3602042cecaeb0c7a2b9a2acc8eb15e9155e86c85c68a8f179c41b87f90fea151c614455387b2149e36788370a32149c0258fcd22d2137c263879b0e9212da178c98f131a23bc5dd82f11b29150641b85e70ff21fd4614817b024a18cc30d8c1c8a5b201421e8f168a4f1b3c28c804b1f9a06fc26f84c718ae18da28bc1530c36171a280c7d109fb166c502918a89ef351c28c42f197760bc41ee44ed8bce0bb43d8824d0ab513a61cb8ace89cf13ac3e444c38fa232944c78995131a1834307898112b62eec18c8c85128625fa249c4b1092512fe30685270b610ad623a82b508e112ee6fb84748957125c50d449f89b617f4057891b1d05124e27d852289230e5c68f448d8ab2))))) (q (q (q (ReplayFast.packedGroup 6 0xa043e5800302f2087c0ca863b049e086413682f7040e181c1ce839f077e0734374817d00963f3435387db008a0f7c26f88f1134a14946df84c50a6610943de8eed1daa2e0462b834b052a176c38d813504d6164428d4207803a0a043e58389000605e410f81950c76093c10c8317067e0cf40a8839d073e0efc0e686e900963f343ed84df03b636fc2628533092e451c62b84b70c5a147c178817d103e011410382ec85e300741368673166e0cca176c01d02f2065431d826d0dc219c44f58b65023a269c7b44281843e000c0bc8281003a086401782e1000209b412784d90a8a065431d860713920cca140c21f000605e40ca863b049e0a0400e821904da0f7c30382ed06923a2c46a8563119d0bb62b785651392328a173c349184e1fba140c01d0006087c0ca817905021ae41df86b504320c5413a804504da081c28c804b1f9a0ed43ed84df03b636fc262914718ae0f7c303833319fe18bc17689aa840f00740ca86b9077e1ad418a8275062e0544127826d0e36000428c804b1f9a0ed413287db03b613142998255228e1c447ab811d040e377a140c01d043201141368281092e0b9c28c83df1dfa0efc3748d5085cf007418c831b049e15b42b8826d0e5219ac4248417069e23644d28ed48503007410c8045032a18ec1368281101a19b2140c01d0432093c0ca863b05ce0c5413a826d0e521c9c28c8607050231243384281803a01140ca863b04da0bdc0f581f7077e1ba40258fcd076a0a043ed84b9043a149434c89590fb10b9e00e826d0ade0d141a18f33134a0f7c3f642e1862e2832120c5db0481033e20b85dd019e3a2a149c41503f23e7a0cbc761080d018e6448c8513ae0b9c26d4003803a0a4c555821f00c60bc45738ae900062bc4577802f091e20c435b82fd0b9e18b48e388271dfa485c54a4003803a1adc57789dd10422e7c4c78bd9181e271c77681970f560b8421a8ae30b3e000c41a4197803a1adc5778b9f131a2eec410899512b63cf44c78909062a0c6c00e86b715de2e7c4c78eeb104227744ca895b131a2eec7c68bd91dda24a44e38c0f15c6065c76a89dd0d161f040b588531a66136c52841979dd63e344108bd91dda271c05889070c120aac41e843510c21b642ff8483032d0bc61d08aaa85c3105c5ee816b140d0a4e00e82f116260b8426c802f091e087c68382ff104e0a4a17fc01f13520c5c3108ad685e3087c17882e105b613642e982fd805e123c00f83a105f3209c6d442f3829a35bc13542e19f8a402c1d0821f05b60b84178c6b723150bb60da885523010b8652b8821173e263c4ca898d109e25345ec895b1776311c776918b0c76271c79e87d885b7007428e42b38ada19b210fc28b043d08ee00e8275008a09b417b82b2843f087c022824f043205e428c82650a861b3c11d827505c219543b382db003a09d4022826d05ee0acc1df42e1803a09b417b8791055d08ee00e821f049e09943678543008a09b434387c704761bb432a8767021222cc2e986091426061c1ef86071ed21ce44cf423b803a087c10c81790a32085c1df81f7049e09b400087910476181c19989a5129e2364339857110a50ace30a886c84770e2411d839d077d00d600e83b5047e172440883df214a1d4c01a421f843e0a2e418876f005e1b3c04b87a30f36471c1668c590c59087e10f8aab07422bc45738519021a1b3c14586550ece0acc16dc04b1f9a137c263842b1a8612da159c01d15de208455589dd152a1af43878401131e213c568894d17b2303c7a482b305b322b455f42b3803a2bbc77687670caa27743e3810910e6369c1558069098e128c20780a110f6034c429428b803a2b8c577882115ce27742ce848f19262a5410b8abf081e10f4157858921e5087e00e859b20160e8410f851d15ea2bfc4f0882105162a5c8d580890d1e0c5420788ad0ade159461688d10cca2f72145c8210d7a07dc387898f129a2f6460791ff1dda017c7a49201086a21244704289915a2b02084c7c70ece19543678da71db2131c12280df0ab6042210fc519201600742cd8ef10a3a2bd457f8e310e3a20846498a97167a26944cf88e51776085c0448315240e0e4421e829310ed085e1da823a83330074589848f1679060e10f80ac82f70b6c2e38153002505963d98339098e31b2076c5451ae1007600e877f01da20a464e91950e86060c79c8d0f1985051e09f85b8824b07c41a340ed803a1bac00e802f003a1dfc00f812504ea0c5426c83d9049e15140bc8001052a1e440768195119e252c62d83bf07b2146479c81470fb503b63bf87cb07b2093c00e801f09b2153c076843102a20fe413a83150a8a0bdc1328537035a16342b78a48824b0074375801d005e049479c877f1876341c00e801f07421ffc1ec8e3d0a32242447181470fb639242cd8b70828f007430e8b76824b0e6400e40ed905611b42a740ab8f8a18748e389151fa502a65748abf0332274c3858a948053270c5624027805200940138a6713a1019e2e689e080a31854402401d87b20074022824f00a202ac0bc82891e721dfc10c8151062e10dc0ca863b0e6620dc13286a70a8626cc01e83bf0516113a028c3d9003a093c02280a9032a1fdc0288f3902a2290c033405187b2093c02880ec81530074022829505f20f6441b85190d9e18dc0df81c122d230a43cd40678a8a) (q (ReplayFast.packedGroup 6 0x2c8c567863d062a0c044d2909b11a1009601287d10d6a03ec01382530046000c2b08e85081e051c59e89a5133e26ac4a788d9177621540c4903300ae043c8d5876700e21cdc6b7903f0a5a1a1c06e8f6d05be1f3206ec6550d0e10c414f843f02ca2d340a484291a7e041c06e80c30a4a0a840d78012821f2be4304859f023e085c5434057967a267c5dd9033081e269446c83b71356215448089a712d618f408788971182057c7cc805709c606ec5c68705022e1d743ad8f4f00220c242548f6c828f03ec01180250fa21ad4013840f00063a142b0871b091e1c7439487270cd246ac3b38535060601c44cf88f911aa0aac23b83b7068e0d3c251831b022e3a22038c68717762d148198071107a1f341c88ac080e3007432a868708620a7c21e843f02ca01c478b842907de1c442928bab0a09009607d80270046263c4c6884f0162241c6078bd900062cf4247871d2356051c012838b13a9051e3688eed05562eec7428b3d0d0e123c39391ab0996134c4bc888d028e1824144414790060bac6ca8e3f0a9201ec3b1854b014214ac0a340fb804e008c001801d0da22bf4304859f1516085c02581ff159a0b5467884af01de258c0364027803a008c001802716262c5454d816321c200745898b81134a213c3e886b5133e2eec81989ab10aa24045ff88d90d0e15847428af50a9618242cf815d01f6175c8dd84e30e71057602a81f3060e37e41a78477063606ec43c80d281f700743e88b1313d2152c304883d0b3e434c07d85d9025216cc130815d08ed03ee00e8f030ea618241758c350a9640cc58989e9094210d48188881021e14942978b0f00d203ea0b1c01d162627a4343871b091e1bb40b186b515ea152c30490e1042a08cc28a850f1d6a31aa10ac53515360ab40f98311042a383c56b42338c12152c457872b055617644b6899f049225d403d873882c70074589848f0ece195438d89e90fa2213c38988ad158a1f1c17e40278046000c01387cf02c5086e24b909f0745058e00e8b29154a3b844c780e997b2253460782f4804f008c0018561004e03a453a86b50d7a2734742840f170226944cf89ab129e23645ff884f1776240442a903302c6225c46081891f32057c02b81bb0b3e15620c4c2ad03f227fc81f8ef3018a0d343394163a0661a1c43f8975021e13fc3b38a970a961824781883d0b3e3fb461a82eb0ec610c4549852f169a03ee2cc80a101f5057e4608933086a3e642ec81b902ba168c2a586090b65043e81988750f0210fc5c740e9803a009c01180030ac227e43ee8aa322ca0f2c3e8838f0f4e1ea44c783a3129a303c4838ef502d203a416e84a3121e34f2074c01d0a22142c16b402780461c6c074848f0caa009c35e86630ece273454b854b055e0bb454840278e4e1ca43e8898f131a2664427894d17b2303c48380b11776215415580270996128421a88c91132221c20782b7206610fc2fe860d194a14ac0878f9903763b8c09f85b90a962a5a087c1f710a60d1c51387ab0b7103a600e8023000615844fc87dd154645943e88083131e26544cc83cd129a303c48388b110aa043c053801d148e03a47f8410f80ae144c28a850f0ce2299c3d386410c7e3d142db888b014a191a074c01d0f8e2a8c3ee871b055a1c8452389f304362c84218821d026219543b38cf9132203a2053c01d0fa226345dd9033133221544c78907181e25344fc81890466103478f8853068e19c4053815f02c61eac18c838308e216cc23e843f0c1a043a119c01d206627e43f284350f02480c43a4189803a27e4119818885af3b1c2d842d58d9e137a119c16b02da0d3a0c4c2ef0bc1008e16a800300462ab426b81058aaa1b4402581ff09be12bc7eb806c8047007416a8023154e2aec55889d11572000c8f482d705e208cc4d989b1137223945ff8bd9120e259c42a802d009e2ccc45d88c91552062408287e883131b4474283390caa1d9c6a98aad0a9618242cf8a7700963f3447384df097201a42578599020e036403680ef1431041600e8ab90bb227442eb84a3086a094c55a8105001a1e043ae860f056a2ab41f381890a960c8418f8864801b1c0c3808f0109d6003478d42f1803a2ac401191e905aa1b4455d8ab900061c6c24786630ece2ab4040859f187629dc12a8e0f0096239c0098e8514a90b5e55d87d1131a2eec1ee42d5803a2ac45478ee1131a2eec4c78bd9129a1af40118aa71576274455c80030ac20b542aa91e9005a30d44028bfb0b8218143a982d71b521fac2e7914b0b8e053410f8639020a35bc03842d78ea6000c2aa8b4517761a1c38d848f0e3a1c9c32a843512ea1d8c16b844d187603e42f7817a85ab2ac45478ee1131a2eec011823387ba2aea011cab100461af45478217202d008e00e8abb1562274455c87d1131e26344a68bd912ce00b4011825323562ad4082848f078a28cc63d825702da10d442289190012072c0e488cf05aa16a43824023803a1f444ca88b1131e2f644a6898d15762ac44e88ab9000615841788da90fd6452c0118555043e18e41f04023803a05b455c8a8f005a27442eb804f094222ac42d8bbb06be1a1c556883d087e11a4119859f00450bc600e8ab90e360bc424742fd8d9e1d3a178c7670caa0bb63e382818d9e292a10fc16d0cde095c15c868a840f1e4417088ce82fb00748884003803a) (ReplayFast.packedGroup 6 0x12c90b81db0f46471c1878464807b007426c91af003a2a8c31d86b7003e010401e912d15be0f0c31087b1159a079c2358de28023007458d8561005e20c42478817167a03744d2884f0fa21ad490b91c708ca18d41878c53002606fc425400f803a00440078023000615841ef807b0d6e18ec3e8898f129a2f646078c47014e03a455d80b106022cf46518ae10e4e173c07c855505e61a2c28b85c71aca1db430b8acf07c6004a07cc6b70fa2263c5ec8b3d0e4e18ec4a680a704a60aac02784a311562bfc35b87d1132a256c4c7863b0a963bac4848315024612f469382e9045d03a612980318d6e1f444c68bbb132a256c0cb898f138e18ec4a68bd9014e266442a80e9006211042e08a15056903a635b863b1e7a065c4b2807f0826232424e8bdc80f700741ef8011001e008c0018ab3163a01ec47d898f0fa21ad407485e310961f6c30b873d0c5e447c0da90a281d3007401183df00222c7403d898f0fa21ad44d8800f0006007458e83df15ee212c304804b0fb611745048dbf0bf2251a03dc0231566103c4f680030ac22f640588c791dda2e0476a8ad9162e1c6c39385cf00f61554345851705e610840ad816b0eda171c07c806d002e185c3db8f0507722b1a03dc023156627b4001856115ee2f647768b810e4e0aac269887d111a013c4bc84a30942303c2078f1f18f202c448386090a96242418d812300f619a41a7859f01a501ee3e88ca5131a01ec5dd813f144613942dc40a78e521fac15c866e80871adc5cf898d177626544ad898f1042010c2048db880872f6441082970d6e18ec79e89c710c21a6c4f14011803a0f7c00e8023163618ec35b8b291572003c12987d1132a26344ad8bbb032e010c00e86ed0d6e1f444c78c0f129a2ae44fc801115fa18ec35b87d1131a2eec4ca895b1e7a065c69980a68023007431d86b713f20c640f8801105ba0d1c5cc867102d207ba053c6b70fa226345a2899512b6263c31d82231a4e294418a88431211010e00e8b1b16521f444c68bbb132a256c4c789f9222e2c842018ca5100a066c366891b15fa3cf42f888a912ce3c0c0f28222801f00741ef80a70086008c832800322f6263c4a68bd9181e003c17a8aa4801f010c053802322f6263c5ec9065129a311c4cc8855131a2eec4ca895b0006003c31d8f3d032e03a45ec8eed152e34cc76a88610bda3d94139400f953a003c76a40a7814e010c0119065000637fc559810502122ab2087cb9f131a2eec4108a37086a104c6dc410995522aec4108b9f132a256c4c68bbb1e7a2a3c4c7894d1ce22744699886102b6104c2e08d6f17ba10c48f485cf0bb20cc42aa826b08423c140364105879a010c0118ab3151e419455d8b9f131e2534738899910aa26345dd89c717b220844e880030ac245c48a583fb086e29cc34540a7803a010c01180030ac2029c1ef80dc81f710d41c288b5058503762478d0720ca45ec649898f139a211c54f40a7891e008c8328abb15662ad4547901510422e7c5dc8ca50d66263c4c68225044225345ec8967177641644d187eb171a20141e88866808700741ef801d00462c6c31d8b2922ca2a8c55c9065000615848bd83cb131e26544c68999129a303c458895b17762154021801d0dda2c6c55191651cca144c31d8f3d032e2ae42b080a71a662bf2053c57f12e61cb420583071f0a27fc0ae811504d1010e00e8b1b129a3994289863b16523cf40cb89f9222e100c5908ca5100a3a84505819b0446029c7964023851600741ef80228083007402040238516008a020c98f131a24245b383150085009600e8afc8047000c012804115fe008c0828f14804700740208b151652008c55280710dcd0106020802501ba03ec041c0030aaa178c28b91690da204140808617002608f4186913318aa020c13d828309a242aa07dc00322961b4408280fb053e0404302861b0c2e43cc009871b20de123a080c5e30aaa155c31740fb8da23a142f185550f8e08fc8d580df01f645a45d88133143903ee30d820c81bb00940208003003a04148bf4083a3561b4474285550bc6145c8b487c7049a05541fe4041803a00940118687000601044f48b131536020c59e89a51356236442788550fa21ad407d80dd158a009e2aa8e8508aa009a06ec43d0729009e19c85e30aaa1f1c06e802681f72b5c86985bf04c231ba041c01d00e22c4a020c0250046000c020807101f61af454b8083081e2a4421e906719c903ee3e891b1131d020e2f185550d9e3a140ee80270212125c3e3808301bb0e1c0a9815522d219648674083a2961fac4d2899f129e23644278bbb0df61c3c47582c515262d9c2c48da280e31c6c24780578caa1d9c38986cf24421e7c8be90028083007400185e300461f74551916515fa01041e5838f0f52086a020c01d0fba1f444c68bbb168a008c041898f0006178c38d805722b201045668ff1062a30d48bb8d148083007438d87dd0fa2263c4a6808322ca000c198804080af1d9c090825f1c1e09542458212808300743e387dd004e125c338863922b21d9c14040278d9e3a1416a8587009a049c13f80d8804b008c0138025162a007458990e115ea152c30480410fa2215c00e8b1313d2094c34386bf12c2085c44f8ac5135210f415790f3106621aa020c98f131a2f645dd81992356090a012c01d004e008c01280410202))) (q (ReplayFast.packedGroup 6 0x32a069cb9f0b361aec54b40cf8e6208d43ed851881970bcc4c7884f17b2019c4268ca30862173c1f2855b02f5015602a898e818f00f40c9803d014608640ca824f02a2047c05889b111f6101418b82f7028e033c3f08437198a32c42388bfb0ec220fa051c03d001e1b6c0a380a3018705f408a40a3a01a452c007916f016223ec4d88519086e368c662846f0c0a1d4c18187fd2129020e56c8119152500f63a3800e806b2bdc6428af8804f1b544d78e1a802f04540588ad0801f005c145800f023e181c00b802f00921e4414a821905c220c426c817905ee000c0ca8027077e00d435a9217238e18b431a84650b9e0ab418787a318a61d4c00980a3037e073201ac00f023e181c00b802f00921e4410c82e109b205e4001803502a20f0c13287b10a9600f47574035801e047c3038017005e01243c8821905c213640bc800304ca152c1038eaf035a267c24b80c51e0e161a013c2e109b207dc35c88ff0441005e0a38035002e1ad40078045043205e408f82f70006181c0fc81510186020c13283bf03ee009c30480c700021e4459e89a5133e253c46c8bbb120219cc4298a1f0251031e3e386550ece3b646a98245207e0442061c2f7023e05e402281f902a209d430a8315041a0adc000879111a23394879859304c9020e00782f7023e05e410c860703f205448d5808300020a541328b3d0c12267c5dd829d12be086a01ac1470069028e3f782e7134a269c06380cb11b225ac1a38481171900d60078195002e011410c8179023e0bdc01a8275062a185451c886b0d1a19a440288d7167900de2e78036806b000c007801702f2065435c80450432047c01a86070146000414a87f703fe2cf45c589a5133e26ac4a788d9177621540c48cb11006275c29484a906320492051c11f0c0e086402283bf006a05440ca863b05ee0854132854b0c12066c11981cd01862cf487989a5133e26ac21f8441129e23645ff8eef1776215451b818920a2230426d8f990226166201ac11f05ee10140fc4017828e003c08f8607008a08640bc82f7000615840fc815101a61a1c01a82750c2a08ec18a8a39002e0adc1df886b129e239436881f10146083400082950f2219b442382af11f611fc223420d85ee047c00b80c51472087432a87671db2354c3d8907c806b034c007811f02f208640a38035077e3bf40f9c71b00ae000201ac00f00060bdc08f817904320114303814703f2054406982650ac246ac00082950f222cf47cf8847134a269c4cf81f111f626c446c896b120232c401a81cd20a2020c304854b107a3c0c175875b09ce1112069c00f008a08640bc811f05ee065431d826501a609d430a831504c60adc2a688e512b218a441d40d3801e01140a382f7023e05e410c860703f2083413281950c7605440018561042a18242a5819b03e60efc0fb8efd010a2cc4393822f0bb2008c25183f110f626cc4dc88d912b2234442a88530c520c6c06984570bf9066e0a88045023e173c81f87ed03361cdc14d89a5133e1d4c3af87610e2a23445dd890109c20c6c36c880683e7003c132800305ee047c0bc82190c0e07e40a8820d042a182419881950c7609240618b3d21e62694218894f03e60d3433640c3842a0cc438d8269011e114c0d781f30b0e1294257850513d6041c0a780c284d31ba438d876d04aa1e7c18781108493000c119c6e900961f6c5048dbf128d08be3f68c2d134a267c18c831b11b23ccc480886f069d089632d8504842b15542f18222841b003c0ca811f0c0e08640bc82f70006158400082950fee08341498f9f108e2e2c0ff81f111f6255c4d888390429088e28b82f301a212320fcc317016210dc47d89b1100e3db4402886b196214c416f81f703f23d92110ce3b119900f624b803c84371a1c12986c0842b219c6a4401d803a203a106c01d0dc107fe00e868883e700745bf41ef803a1a3a0f3c01d0839079600e904683bb00747f841cf803a1de20cdc01d0e99066600e9158832f007440b4175803a10b20b4c01d20d5059600e911682c700748b6415f803a0dea0a3c01d07bd04ce00e87d6824f00745904121803a2b3208fc01d04d9045e00e8a8a822b00745774109803a2c6a082c01d165103e600e842e81df00743a840e9803a2c4a06ec01d1545026600e8ade80f7352449689b11e02353a011c72914f1003e00e8023001e2ac4589807b09b200bc17f8d07091e209c59e89a52472234203dc01d0046003c5868ab11626000c58a882100f620746838b0f091e06644d3899f12d62eec38081751a9213842aa85e3039d01ee00e800f15ea2c4c58a88210046000c03d892b131e26c404c88571f9a012c3ed84b90a7214cc06c86090a96090c2cc88dd01de258a06cc5550bc6171203dc01d0dda003c57a8b13162a20840118b0d1562000c5ec80b118d62e0456b85cf0e3601545cf80990d6a215c7e6804b0fb6076c262853304aa1c4406c8a1c80ab2f646358b810a2a20844c68999177621544ef8d33128617f42f68931112e1cac02a8f850b3e06ea020c821173e32946d4898f0b4e371201ec57d0b06173c06282e6802317ac39a8420801f000c011800f003e0044017803d091e00bc35b801f09b2121431d86b7129a2f645cc80411212152c5978af880830d0441387ea807b003c0018023003e004401e801d10622bf42cf8a8b0dd2) (q (ReplayFast.packedGroup 6 0x1adc5cf898f132a26344cc894d17b2256c5dd8855188e029c7c680e3008645ba071c1470d6e2e7c4c68bbb0c7626544ad8f8d131e25345ec80a7188e266442a80e30087010c07c8d3312ca03f621b85c081f30ffc21b8cb110ed038e00181470d6e2e7c4c68bbb0c7626544ad8f8d131e25345ec80a7188e271c5698d33021e25942aa841317ba173c49b912481bf094400140d58216212a067c7c10fd5032e1ff87d11002263c4c689990b82176c5ec8bbb10aa0a5c6d18cc5196225dc23740c78006082c100903f061502ce19d800280cf175c2ec84350f3a22d4148403d8bca1cec249401f8896278a00ec005002f0a6c0ef40058a2e03440094003800a1f2c0018687003a005c10c858f073a0e7c3a987670ede45a41df8427039a000402290a508a62d7c0a84017800a1f2c00180fd02b2371a001c005002e0864001839f0399000e00b8219000a1f2c1ce83bf00ce005c10c8005073a000c1df4017803e005c80b401f800a1f2c6e38067000a371c001c7cb00061ba450485f90465005e1d08004801f1cc43b6879e800b00140078021002e047c3038005005e000414a801f05c2136400781950c8609942a588cf133e1d1c1994017802e0014010800e804f20c43b787c317be09e440a40218ede20c40ab80d51af1005e00780170e8e0b6a00bc03d0a32001426c802f003e00f40138021001e005c1e187af01650086413840f01da022477883150042263c5ec89811ed22ba2059cd4110621f6c231861d038218d200bc027007a0014418801f005e136400b87db0c3a397a013c03d000a007c01784d9001e18840338017904e452c00b898f01060c5c010cef1231a190c08c84251529005e5ec8f69002d001601e8193016600f40028021023e086412782650c2a39a2010c147016600f4013800501861464343800f0cc200842e980890b3610f40f78aad03ce33ac06280c7009604aa010c0ed15562b8c4ee8abf00420c543048a39055e10f446c8c3503a637cc6e540c1801616c2059c03d0a3202cc013800f0d8a03043e3864d0c4a1b24123810308a6264c6c640c18c9a308452983b51a6234ea059c03d0166146205ec163016f20f401240b3800a00f401382170166003c36480df0f8e051c362864d0f76157c05b80bd018237ec13881bf12f604b426886af0d520dbc3a981b30c0a200c0c940b393622f6400b82db0ba60dda00bc0171555009e002800f004e047c10c8045028e181c059864f0e620994304854b0e8e093c2e9824b203e1d4c4cf871112024282059c19505ee047c14a80010fee190c59e89a7133e25ac5dd86790eae1c048198d4913ae0b8c27585a70be2048c2d640b19906200a051c643131e26345ec896717761fa438085a71a91009e002800f0e8e40343a3814722121d1c16d8747231a1d1c0518027203e2f6c069402795c6167c01340a38e8e03b4051901f134a14642cd88e500ce27841b08ac081471d1c07689dd04c62afc28c80678db61f6c7e6804b076a14ec5fc914700da07040c5405f821e17f4289850f11123d142ba402793ba2a5420786bb02322f744c7898d1332175c6078bbb10aa250c819815d021d00864ee82d8800b003c002805f023e0bdc10c804500ce028c0138265039a023c0a9802104ea0cc43848f0503be02ca033c05f0432003c002811f02a202c447d80450d8a019c2e781df039e10dc7b6875306064682033c11f016226c447d8045028e10dc6d190a30c0a47da02fc00f000a017c05180668167054c30d86c50c9a145c1a587b10ab612546a081730e62080c02b4027814645a4362864d015a033c01340ad8f6221cc0714027a2d21b1432680b3009a21646a08027123a01b40a680ad0196171a059d1690166004c36591330e6230cc3a281828167417c30b80b30472084a051c0a3037e054c30d808f0d8a1b243fe862f067230cc2f281df1e0a114c06685350a0e05c48a4855a81c71ec4820855a819f24740ef40cd85960da2051d1690d8a193436480c701461ec46a0891d004e077c03687fd015a032e30b85068147193443980a2818f45a4362864d18423f3402584c909be004c11e86cb061a19ec3b440a38d8a19341b8877280bf001400780a315fe167c2cd8a8d00be2bc2033c00f00c7148428c405f9da215542f180cd0b02387419a80e313050016007803d018e0f34002811f05ee08640228195049e051c132854304c609d4198805f052a00043fb8643167a26944d3899f0d4e25ac5dd83190cf234cc4ef880509520a1c21882ad07da0fd40a680f880bf0cc4327873105e608d4669870900263c141f281df0ab6145a02acbd912ce1fa438085cf1405001601e9109007a403401e800f028e01548c682db00c6001406980cb0a310016207898f132a26344cc884f17b2259c4ad8bbb10aa019c02f8b3d1946250c65888ad0a2a3bc43aa8b911a92225442084490362132c26986bb115222d4464889b000a06ec7cc406393ba2b8c57580630232146454a80cb8db61f6c7e6804b0c2e14ec5fc87fd045201b2031c40f131e26544c6899917b2303c4ad8bbb10aa2cf46518b9113be250c699851500fe1a2c464816b02ce0d247cc831906361aec0314055807a463400780c7028e00f416d86610dda1cc411a80550c9e334c06780cb01a501565718055023214643ed8a9481971cc411a80130c36) (ReplayFast.packedGroup 6 0x3a1419780df0cb208e420f824d0f6207b42be823109a214fa081c14719560aa207ec9b117b22ccc8934013a2d2227400940e380061b3c742832f060a15542f181010b022e1406f861b17c2031c0eb823922d207a418782c70f3d036e00186cf1d0a0cbc3b380db01be021c81f8c99209e14d206dc0030caa0cbc11c824d04021ec40f681e9053208c2065c01f00ca032c28c40d98ba608b457840cb8006007c03983290f8e051c367805d0762091c13f808d037e454408184311a5204b431780d70b9e131c3648cf3145e123c3a980bd9b5226f43e74065800601cc19487c70d9e019402682d509ba239c054903f0aee15ec64c904f0f761a7c3cf40a980060ca43e386cf01be19641229041034206bc31782791325028e3168c090c6e06f42d24073800608fc1d7807280fb000c3678e8506521f1c32a8ed9048e091406f8107010e255481f8d6f193214d2032c0030a420ca4367821701ca0ec413f89e680731f14032401f8072010c01c810900fa037400f802f024e190c04c84d9014604847c0854b0049028e05f82da80fb00e402180030e16007c01fc003077620c43748fcd0096485c26f8489050a471c2329240807301f40018039007e1c2c3a3918d0d76430a01fc03f00f9019600183b1065247b44a280e50412079403281070b0a12b47ab4083a17e000a01fc0030072007c01784d90e1620c43a38033007e2b6457485d3077900fe00f84d901da3bc4044882721f2263c4c0908d063a0db2019c0030db60ca40a083b1033e350472080331ed600fc0f2863680fb00e43a385188073000c00f802f091e20c401c86b520ca345c8e3807d0d6e065c56c8b3307fe26ac42a8635036a11c479886a1109501f60018831005e123c56b882716660ffc4d588550c6a06d423886770d42215a01cc01f005e123c01c819715b242a43e84039807214642428039003e00bc683848f09b22f6403e80ed1212423405e836c80fb000c5ec848f06520ec405e80a88073020c06c8003010600e403e83c9131e26345a2801f005e341c26c8b710a96242418980cb1cf6028c700407d8072007c017848f0006063c4188b8500fa302201cc08300720366413917a8073000c4c78bd9003e00bc05f8083091e00e405e80cb80062f644a6848f15ae2b6c5cc8c7b03d60fdc27a40bf800603940c791ed128a0b3c83e4083803e00bc2478082817b209c59940a980062b5c56d80a3904e0f3a041c831242e471c316807d8b9e0be2021c1170b3e009200fc01f017e0b6a00fc00300fa051c021801f163a2b841ff8083159e0a7c18e914d154a31045918643084a1d1c57840838e8e2bc42e988010d6a1aec07e8aa4803f01f40a3804301460a7c00f8ad9158e0ffc18e874715d2174c7b4842517a2267c476811b0dfa363a00fc0a3053e01f40a38043010602a41ff80bd003e2e7c06d899f11f23da45998be713ba2afc5759145148e176418e89b1051a424a05ec00307fe19843768c41019604645488a95063a3da4115899e8153010c0518083017a094c07140838006028c14f807d028e010c041825b003e2e7c35a80db133e2ccc5f3871b0b9e28d415383da8107000c02180a90106180489340a38086028c3a3918c814701f40a3804301b202fc051801f173e046435a80fd06fa2a542e98bd081fb000c1078e5d0ba21462051c003008602fc56880bd041e397436e85d12419007e21b898f131a266407e8bd9177621545998be71db6275c00f8f7b148e145481d408380fa051c4ec903d15b6020c549899501461aec4ad87250e46432408740d9800601f40a380430cc21bb462080a9017a032c08c80d581a62a52065c43707fe263c4cc80fd17b221547b48b3317ce277406540bd80fa051c4ec8ad101062a4c2e98545131e263442786bb17ba36a44918bbb0822104c76d90331286043c27c89970a26223415d813e8153096c021407d80fa442403e918d0006036414f807d028e010c05e80d50d76036c4c685191de2038c38580d30151035606a80bd800603640d2807d028e010c62080f90ea632ac4d988e5109e034c05e40f980061cc4327825f065e1eec2ad82091cdd038e0018ad1152616843698a7a81b72eec5a28cab13ae1a3481e84911591036603e918d01b21aec03e90c30193032400140d98086003c06acb9f131a2eec4ca895b028e010c33080d901aa170c01ec58b1911003e00186db0c9e1cc401e859504ee067c33f84a700da082406d855b023a2554009917d001d03660a380430cc22e7c4ca898d12b62eec2e180d50c8632144eb8f3d167103568b38adb13e2035203ec07d008502fe3a38042817b2ba45a186968087051c02181090132041407486b70fa226345dd8da3198a02f4302875302ca0b6c00185550bc6036428184fb0462160439b86df1c4a021a021c04315fe02fc0218b15028e2c7435b87d1131e25345708801131a2d142e780e280b3000c49b80df03ae197402c8c09149e1e3c0ba40e380062c7435b863b15fe167c546810b01ca40ac2c384ab227d010e001814700862c3456b8af513d2434c06a90650b36215c0858ae681ab2e7c400898f131a266407e8bd91776215459989d70197291c28a88ae8087051c02189ed15b240dc57b80cb20ca1c3406a800281972e7c40080cb131e263407e8bd917760a5c599883d0e4e1a2a021c1470c76)))) (q (q (ReplayFast.packedGroup 6 0x4847e2401d8006078c00c832b20ca45ec4c7894d17b2048c3f683c507ee0bcc00f8bb7236e156c00e412380060cac2e78123000b0bcc00f80048247443c2478d070566413200bc019021603240a390e9023a005c884411d823a000a00bc003003241948bd898f132a26344a68bd912b62eec09287ed078a0fdc1798123002e46da092cc47231a00642e78123091e341c77887eb1e7a275c07e8411088221a2091c01f0ab6088a08ec6cf0f8e017408e41218c7a1fa40b68019079a3c8c6c98257014e016c265891f117610f461a818d03a21df43ae82c2823b091c22991508217000c0728555126e160c2f785eb094a01b405c820502aa2502064c00300320cac18280c3000600641958305028e0324884800300320cac18286e90096137c7e6848918ae000c37483bb00960a146a3806d09be147c7e6848900261a8400c832b060a04846d2808903b62e7c317843d0f3e26640da83030be503f63cb8ae70b3a087a01dc0030656026c179801f03be00162ad803b000a13ec45f40c98006004c00c832b060a13f4085401f80060bcc00f40398006080419b401f8546027432e8f710e6a0ac200cc0390a32000c00f803900c241a41c48019019202b4418878d018e075c6cb921e8073007c07e90e90006007c07e81e3023a0324497803881fb000c08e8601003e0e2407e8120823b007c08e90e9003e047406480bf03c5047601f80c882172ba435b8ae68193007c08580c9028e0a7c27481e300c20474368812100060c14072838d126e1ecc197907d0b06173c493848907ee476c517401380061b446a380131ade03ba08bc00301ae03fc096410b803e0e240648073022d032600f80c90216007c090c3970111042e00180610216078a08ec3970241032600f83890192045e834807521d1036630287fc811b0ea454a407580060ca4072894523da01d44f3815f059e07940ec907d00da1ec42aa81c106fe18bc0468d288193000c00f80c907561a8408b40c981b2032208ac6a1000503f600183290282020a06cc0030652007c182842301b203f435b810387562a0a07ec003003e0ca418280d90006007c1c4842300320ca4182814710ae02b404c80c70dd2075c2e7835502d20c3c1fb827d0f3e1fb410e875316b103661d58a848133000c00c80ad04a2075c0638237061e09f2048c3a901b9009630b848a80431dac3cf401f804a007c010828a804b051c0488099003e0a2c01240978aaa025a012c091004a026600f852105b5009604880c301b2024408281630132007c0328121063a0094040819901b6040a06cc09105b6007c03280cb81c6044a056cb850005027e00187c719b9025e52680028123000c00f86cf012200bc3b7883102ae008404b92210f461b5c8e385df059a117c0d18c590c61024607e851901221c6c08a80fd01960a7c0a380d9013e03b400f868701123bc48b78b33063a272c75b89a5133e233c09e88e5109e192432581451b8635743e8825d02fd027e06580fd022a007c36780910e36027c3268c330ffa181430d80ad22de3fb41378afe813f051c044916f013e2ccc4d288e5109e321c2c6855881b31c6c14f81470e62047406c81270fd104766b787310e361ff4302809f828e45bc5998fed0239024607e8519003e045402b80fd01960a7c0a386cf012202842478129013d0286001864d1c81027e14f8147091e0224091916f0b9e20044e587cf060632544de40918006007c086811500ae03f4065829f028e1b3c092864d1a82261470e86c900da08240ad80a1025603b404885cf01123bc48b7813307fe0c7475b809f1fb604ec324864b03760514340413381123bc48b783ff063a2f9c4d2899f11a223b468440918006070406b862f011a0c443cf916901fe050c096835103090236048808d0b4904ae0ef855b02960e1a092c29f028e123c092812981b2348c093cda9134a267c3e7884f177620f42ac4125891e051c0ef8123803e0224091862f037e45a43cf8303139645ba091c61b22d21e7c18189cb1ff9045607e801f0d9e0454091851901df000c38583bb00960a1426f851f01dd048e001811501fa13dc6b7411581fa007c28c801380061b3c1dd804b1f9a3fec47384c70026035c4bd40fd8006032c00f86cf0a423a1419780fd020604540998123009a0f2416a84af04ce03ba091c00302320b441698fa28233000c81f866700d90456001801f019603f408181130a42123c3678e85065e0a7c0a380bd009a0f2416a84dd118a12bc08a879f0d461eec015857907020fdc3f5859f133e2eec1e3411580061b3c742832f022a000c367903f023208c205ec0030d9e3a141978521028e046c3cf875322d206fc09281230b9e02f2091c003028e037c31782050c0a048c7d14125800606fc0a3903f0cce18bc0368605035623dc091c3f70fd643cc08ec9a5162a213c42e411b800603943678e85065e326481f907d02330c4406f87b11729044e00186cf1d0a0cbc2aa85e3170a037c49b857d03ae08141e48101095e13d47b5861b059648d2081c1030226015a08ac2cb059213d2089c0030ece19543678e850e6a35bc5c287b11db221cc28289c08207000c2aa8b851ade015a07ec003003e1b3c742832f0a42032c14f8147060a036c24780e301fa0eb40818753021240fc105830f0f3e0b1c8278be10aba021a084c0030d9e) (q (ReplayFast.packedGroup 6 0xc4683862100c244046d4898f131a25345ec896710ae17642eb866f014e052c0e581c9119e152c2d4870515f100c6017802981c2094c01881031a0e051c2b0801500c244046d4898f132a26344a68bd912b62eec62387eb02da00a412b80a70cde052c0e381cb119e087c2a5803515fd00a658680291629040e00c80b7027a049a018c14701c2094c00a803b02e201848808da9131e26342eb85d9129a2f645dd8189188e1fac0188411162a2bfc56784a30c76152c450899d121101066838015162a2c3c8738103008105de6d487d10b9e263c30f857c805300a458740e1891e0384017814681c3123c017848f002a006404d80e10712049c03040e181c2094c00a87d1131e26344a68bbb188e06240bb911b006300c40694189802a212a0bbc48f02e3006404d80b7024f40fc04c40e1891e00ee01d801881a72bd43048242817317ac2f780b901a601b2041c0e90aaa1eea00ac01901060054017883101570f0c3d781891a8230cc09580e1038205c431b8177024d000e055800283173d4c0014189833e000a0c2c3670005060e160800280bb017400141819882000a0bfc70b000505f62e8800282f72f84001417592ba000a0b9c927000505c6196800282d70c1400140b381660c9a0b4c2770005059e1c6800282cb1a0c0014163899a000a0afc945000505762de8002810f021c00140d781ae000a0acc32f0005055e25a800282a746dc001414f88b6000a0a5c0b31089052664c8002828b413c00141439282000a0a0cd470005026e04d8002827b0a94001413b834e000a099d0e5000504be49b8002817302e4001412d89ea000a095cf71000504a67b98002824f35ac00141258166223a091cd370005048665d800281cf039c00140e581ca000a070c0e10005046e1aa800282330d4c001410f816607ea082c35b000503fe1ae800281fb0d5c00140e98656000a06ec4190005035620d800281a7084400140cd840a000a064c2090005030e1078002817b080400140b7875e000a048c3b1000502361dd80028107006400a805f05b600543ff801900be38f41ac802f0c42136404181e3104e0226832848f1a0e45ec3df898f132a174c2eb85d9129a24244ad8a9515ce2afc5748aeb12de28cc6cd8321184611ec0494083807e005202fc00307861ec4418832b01ca24dc83e904f034e326440987a0802b005402f87f3018501be00183bb041e0604041405f802a1fcc884800300320054046806f00361fcc3858661028e022402f408d80061b6c385864d01421b246a08f7100da03841968149011a1d9c267408d800619346a08f710db6028405284ce8113078c08680890122166c04680d315ed029600187310c9e334c13b91d0811b02cc2e9854500320f344c7898d109e248c5ec8907177628ac8128f69017640cc15e808c812310f488f86bb1521022654a86bb15d1017e001806f002a1c2c00c801b03c61fcc33081470fa2263c4c68bd91776051404890251ed2017c044871b057a10f4819805717f621a47784091957e159c571405f81661f444c68bbb131e241c5ec8923109e043400c83cd0a8a174c51590251ed20af481980bb00be02365fd8869115e265c289850f0aea3d140528dee80bf1f444c78bd9017626345dd9033204a3da415e85450ba6248c515890700320f3421f911f1db6017a037c0150fe64424001808d0032005400f870b0036078c36d87f300de463435d80d4803f1b6c32680a1003e00160ef8004811b000c00c80150e16006c0f186db0fe6051c3e8806f8006266442a898d177600640f18015028e0cac044843d186a201430287530ffa30cc3cf8303019a11bc1fb8794803f000c36d8d411c823dc4036814d01c20cb4267401b800605046a0828e802b005416d8147002a03a4064809101ba3b844c68bbb020a0064085801d03ba02da00bc0030bc6155449b40158192051c00c83cd002e02340f18015003627f458a87cf10ba2bc44c789950a8a174c2cd8bd9120e256c3f88da9017601c43938023163a261c26989130c7622342608909090604ba00dc1e3003e006c03880fd1b51006e0f185d3152a2b9c55f8ae31dc210f45de40158006032404681e3002e051c00c80e5003641948bd8015131e26544fe8b15154a2b3c58e894d17b222c44ad863b1ce2327c4c3804f0a5e25e403785cf0bea33dc05c876503d60eca037c00301ca199c2c380b9092e228a00dc00301ca032404681e300320cac367811b1d0a006c81f85f5209e02e402b879f0f4a081424791690c56189c05e814f01fe10c40d9401b800603941958667126e28747b880b90f62165c17d40158006078c0a38019065645ec4c7898d17b22eec00a85cf207e17e42fa83c508320a6c1f681a900de0fcc356890d0036141200ac01901be461c3048014811b005c06481470032047400e9109003f007c83290e9231a05148bd8da917ba104c4c78995131a0af44ad8bbb20662594747401fa0ca174c2eb89dd152a2b9c0468ae916620214087401d800647b44a282cf08360462002c0030656001200bc019021603240a380172212078c00c810b003a1b3c04480fd003e01c46d440fd81fa166c83c40fd952a1af4573401f8b9e0064085843d173e263c4c68999129a2f644b38bbb168a215461a88050c0a1d4c31787fd036a11c423a87e706061e7c6b78ef101fa) (ReplayFast.packedGroup 6 0x743564039800e09940748147008a026c0b5903f039a00f478189b311ca037c01c80bd026209d40308615043a2dba01ec015012600b43a9875f0ec2010c01e87e88087005400c85d90bae00f425080428127001c1328609133e2eec2a480de8087001c00a81cd04ca18242fe8a23088206dc07889b721e621c41fb8135013a037a01ec71b04aa037a008c007002a099402983cd028e06540bc863b008a00441278005052a00043fb8043077e1ae459880850482024c01483c5134a256401e4093802a00642ee807f099622ec04c807a80870044021851880ff005400c85db0bba1282021c00700a6004400280450fee1ba40a380e9011a04543ed8fcd00963544077861500a2023c30b853b0912315c3cf89b90d62084c1818855036a02f423983f70235004600a80070032014c13283cd028e06540bc863b008a158408581cd00860efc00886b9166202141d3829500021fdc08086051a9201fc4d98a3d129e087c014407f9a9201ec4d988bb12b22e9403f4043800e005400c856100a6051c0ca81790c76011400285e3052a00043fb80430c2a01444de8b5d136214345ec802d019d021e76d875f136626c44ac8907097e1a5202cc7150d5a0892029c007002a00640a3819502f218ec0228151086e014c1df86b91662021404381cd04ca0164304883d1fda3fac4d989b90e4e17644ac819d094218a42fe4059800e014c043804d077e054401581790126093c2aa85e301a2293c0568d6f18121e6402c4087800e005402983bf02a2051c0bc8045021a021c048826500ea093c6058093802a006400382650a86065435c863b028e0114120808502a200ac3768093039e3fac5f3875f0c2626944d3899f0afe1a9c6aa891f064a136c3e484f10936121a049c007002a00640ca86b90c7601141208265010a2cc42ee84a10126026630986110bf9024e00c8015000e065435c863b008a090459885dd086a2464132854300561bb46d189b3136215b44a789590d4e39943148325012613c44a44087802a001c0ca83bf010a10dc1ff827507261aac6e788e311ca1d7c47788fd120634e2029c0870a32001c00a8019010e093c0228151086e0ffc0a3819502f218ec1328543022a025437280530d4e267c309861111e226cc59980bb07aa32ac01182e50bf9021e00a800702a201140a3808704ca152c3048feb00a6173c0214087800e054401585550bc6037c09181a5008702dc04c403b81ca059c0b5812f20fa05642c185bb02e500c62e7812e8057001c00a804500021fdc5af4029800e005402282950fee32d200cc00705ed005608f8007805600540218063008600641ac80150a3200ec0038015009a010c35a801901d200a41e482d51d0a12bc095812901fa039c2bc8087019a075a014c03b002a00a424780070f9e20840268043003203a416a88e7092e12bc054812b0b9e15ec3f48105134a215c0f5894f109e13fc31e86728053005428c803b008600540268019006200a201dc01900860d6400a803b0a31027e69987808077027c02180070d6a006407480a31d0a029c01d85f9207e031c082817b010e08e44be403b814e001c35a80431d0a005400c80e901be042432c80bd04721dc401d40a78086005400c812b01ba0354257878d0bea031c2c381110212046411c879322ad028e06d8042813f038c021c01500861462045c6511b55010e3a38042806b155401a408981ce059461981568087001c00a88570d6e212a003c0150a321d1c003403581721612002c00501ba03a417983a50009001e003802b802a010a003c02b000e0d6400c402b828e005428c80890056123c00a803520d21f444c78bd90fd60fdc4c68bbb129a36a42e7804d000e006407482d511ce125c0548d9d025a034c0f5838e811300ac2478015006a41a46d485cf000e006408980418aaa1f1c04f817502f6195c0aa83d6806b00ac2478007006a1b4400a801901d201cc03091011d0a36a44c785cf17b2042406f87eb0ee202f411c865907ee00ee0518509020a25f43c580e703ae01b42bc8522806b038c003402b802a146400c8007002a00a4015804d006319543b38d53207e037c47380688057036c0034029803200ec0084007904e001c26c8029002a00640178621073600ac07680888057001c017848f0052005400c8621073645ec4c78bd90fd60fdc4a68d0701d204b40f5866f10ad001e0188035000e341c2478029002a41a40a3804102ee00ac425859f151a00540bb8b9f005626342cf8609177628a201ac0310aaa001c683848f00520054834814702ee215a003c0150a32006400a8029009a001c1e480350b9e022c39a814e800f00640148011028e0054834917b131e2534483804d01d2001c3df8bdd0e360fdc045903f05360dd421c83f30c721ed432d865d0306058c3b58135016a07ac38a858309c2125c2db86712471001e1af8019005200440a3801520d245ec0c4898f129a311c003408b81be09543b691bf03b5001e2ec85d70b9e2f644a68561002a00641e6885701be18ec0e280a70946243c2a88909024a001c02390590ce21c6c0f58255011604c2008c0e90aaa0044179812b02a60fbc2cb812d02360dcc0c24035805200541e4814720d2006407487bf17ba1c6c1fb8183186206a42cb812c8063005428c4029802a1464413802909b2038412980150032))) (q (ReplayFast.packedGroup 6 0x1445fd8d3314de1d7403f85fc800b001c00a800300261364022800500ae05446b780d91fd9002e003801500061b3c009815d0f8e024402e811d04fe091c0a881bf022e2d7c26387d48013000c2908007001a09d4005802f0f22000c26c8009039a01841ac8151012a10cc4e282648017006400a8007001207340bc80030d0e01140a38011001e09d40308615002e071413286090a9603cc2b389b3136223945ff89670d9e297c1b585990642087425c800b07a61d4c3b38b8d0529005e0038019001e09d40088147008a00240e680030d0e0994304854b01e6159c4d989b111ca2ffc48380df14be16642e78321063e0302007c007002a00440a3800f01d20114004817900061b3c039807d009a099447384df052a182405485cf207e15ec65a8149028a3252008c00f0006032c3e38555012e020c0ba804102f6195c2f585ef02aa050c036400f800e005400c8045001207340bc856102a2051c1ff8437001a09d41328c7f11c623945ec88ef13662ccc0168be71a7220f439381610d15003603280028013002414580028013001c00a801902f201140a38009077e005c00783cd003a09d430a839304ca159c4d989b111ca2f644b3906d005a013c45d8011052a00043c883c5010217642eb8321094610d407d800d00f21e02008c00f002e000c3b38042801f001c00a8019002e051c022817902a20ffc21b800f04ea025413286090102159c7f58fed0c7a18fc32089b10e5223bc033400f8012024403a4009800e00540a38167002e00ec0b5812f00021e4418980368007003c28c80070006002426c82650a9620c40ca802f052a004413a8021077e273c05581508043001c00a800f049e000c0ca8009005e0a54321800100de1b74061808d062605f407f86a707ee269419940118006002441886210065003e3a38003800e0024132802f02f2000c007803f0a31003e00a80070032136412785d30a96065414a864300020efc35c800f02a2188413a8393044e00444d2894f11ca25644688d930eb22e9434c8321063e126c07b84db08760daa008c007002a093c0ca86430fd20ccc208841308d6188c190831f1092366c4a58b9d168a2d5a007c01500321ae42e9854b0c860ffc3f789a5134e267c4a7895911a20afc4808d551b2622f4864832500d5000e003800909b209942a58195005e0a54321800f039a000c13a806101e614dc0a8800907861ec40748831002207b481f812b16a2471c0e1863508b243647824003802a001c00781cd02f2002426c82650a96065401782950c860004310818f02a20ffc01087ef134a269c4cf89ab129e2564468896b1aaa0674192875700060efc35c82bf1b26432424b85fd0b0612640628137037205ba010c009031e003c2e78011801220c40568c0880070024418800303f9003e003801500121364132854b032a00bc14a8643000202fc02f86e500ee05444cf816707fe00c43f74009800e00540228009001e0084008824f028e09943048023002a00640c0864f0dda18242e985450cc21b6c6a08169014a01b43a9815b04963c0c0588411136222bc483850f0b61008e00087f7016100860038015001e01140a88011049e174c5218fea80231d1c004400f800e01140ca8265001e00441278543000a0a5400087f70042001c00a80190c86051c12780e9079a011413a861500a226f484989b10bb6177418f8bd912ce0ccc38183f708220a1c21a81e103510086003801500121b6c0078011028e001414a8001008a1fdc0ca864300360084011843108a220145ae89bd004a26c427085cf00aa0d2c3da855b029a03245cb4023825604840a680eb027601b2010c6db0e8a1794258808b031613546d282128023003c00486db0966022401a400f800e00240228151028e00ac0c083bf00221d4c66289b311ca003c3554011800e0544015800901f2003c0d24009800e005400c8045032a05e431d814700a60f3413280110a96182401c824f0ba600a43768021077e1ae459880850482021c00489b313622ffc5ec8907204a02ec76585b10046016c2fe891f032213bc25e85988013005400c80070ba60994304854b032a30d4699883d07e217c42c8891b134a267c35389011d9616c405784ef00120492010c0150032001c01c8179028e099402280110c12093c2e98029032a014c1e6863b0dd200841258f0301620fdc2088413136626c438d872709a61a9c483906f111a3b2c09a80af024204fc0c38519022a119a010c0390ea6146400a800704ca0114008860902f200e412785d30dd2051c014805301d2023408a87db1f9a012c0a082750c2a023c6a884891ade36bc61a86b10042035c4dc81b5060604cc42a86188073001c00a801904ca011400886090a96014c1e68147032a05e431d856100720a5400087f7005235246f585d90bae26cc4d8894f17b2259c016804f0e061c0402d88a511760754275891100f6011c35c810f0ce500e600c800704ca0114304854b079a051c0bc863b0dda00e41df86b9010a00f47818dcf136626c44db827512b223444838ea119b61a5431480b3093e007409c80f5088207340db8870807b001c0bc8265008a18242a581470ea6010c01e85cf207e037439b829b02a630e409a84310b663d5441e404381d20394021903f0bea03740a28d53053604ec0af8058808704bc0838b4d00d2) (q (ReplayFast.packedGroup 3 0x141278045028e18541328a31002601c2005c007001a002400185190516002c022400d802a001c0018049235601c2002c0090a320054003800909b20434022800300260efc038800b07260014003801500321e4414a861504ea093c1328543028e01140bc800d093615b44de90051fb61d743ad861308f1003600380150f220a5430a827504ca051c0228179001a0f1480289a50b1a253c4728e290cd9003600380150032185413a8265028e093c2ed85dd001a19b4339825903ea098403f84351132003c4d989b911ca215425d836a801f001c0a38045013e0142006c007002a18541328147008a252c4a98bbb10aa) (ReplayFast.packedGroup 2 0x3000a19343628027002a001c004824f0016174c02282650c123fac0a88147000a00340008a310c2a006c28c400b800a000c0058062801b001400187310302015a005c015000e001400186c5014219346a0806d008a007c0bf87fd02a218140f98fec800b000c1458007002a002400185190016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458782 : (runProg 6 (evenMask 217) (s2458782,get4 s2458782 0) p2458782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h58 h59 h61 h96 h100 h107 h112 h120 h122 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u104 := (R u120 (R u112 (R u100 Z2054 100) 112) 120)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458782 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3231,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z873,Z3941,Z873,Z873⟩,Z1486,Z2374⟩,⟨⟨(R u71 Z301 71),Z3424,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1001,Z4023,Z1001,Z1001⟩,(R u1 Z1650 1),(R Z2591 u122 122)⟩,⟨⟨Z503,Z3620,Z503,Z503⟩,⟨Z1158,Z4133,Z1158,Z1158⟩,Z1892,(R Z2721 u61 61)⟩,⟨⟨(R u70 Z677 70),Z3835,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1371,(R (R Z2166 u108 108) u122 122),Z2847⟩⟩,⟨⟨⟨Z35,Z3265,Z35,Z35⟩,⟨Z902,Z3961,Z902,Z902⟩,Z1517,Z2422⟩,⟨⟨Z368,Z3491,Z368,Z368⟩,⟨Z1045,Z4045,Z1045,Z1045⟩,(R Z1716 u36 36),Z2636⟩,⟨⟨Z561,Z3707,Z561,Z561⟩,⟨(R u57 Z1232 57),Z4160,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u70 Z1951 70),Z2760⟩,⟨⟨(R u71 Z717 71),Z3874,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1388 32),(R u44 Z2239 44),(R u120 (R Z2909 u104 104) 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3320,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,Z3981,Z935,Z935⟩,(R u32 Z1544 32),(R u57 Z2497 57)⟩,⟨⟨(R u65 Z412 65),Z3545,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1086 70),(R Z4067 u107 107),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1768 u36 36),(R (R Z2672 u36 36) u56 56)⟩,⟨⟨(R Z602 u5 5),Z3749,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1274,Z2064,Z2788⟩,⟨⟨(R u112 Z778 112),Z3898,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1421,Z2315,(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3373,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z964,Z4003,Z964,Z964⟩,(R Z1582 u96 96),Z2541⟩,⟨⟨Z459,Z3572,Z459,Z459⟩,⟨(R u7 Z1122 7),Z4089,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1852,Z2688⟩,⟨⟨(R u6 Z642 6),Z3794,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1333,Z2117,Z2824⟩,⟨⟨(R u65 Z832 65),(R Z3919 u107 107),(R u65 Z832 65),(R u65 Z832 65)⟩,Z1457,(R Z2355 u48 48),(R (R Z3104 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3236 u59 59),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z880,Z3945,Z880,Z880⟩,Z1491,Z2394⟩,⟨⟨(R u71 Z309 71),Z3443,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1013,Z4029,Z1013,Z1013⟩,(R u65 Z1670 65),Z2595⟩,⟨⟨(R Z525 u107 107),Z3629,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R Z1186 u56 56),Z4138,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R Z1904 u69 69),Z2736⟩,⟨⟨(R u7 Z688 7),Z3841,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1375,(R u44 Z2171 44),(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u120 Z3292 120),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z911,Z3967,Z911,Z911⟩,(R Z1529 u96 96),(R u112 Z2471 112)⟩,⟨⟨(R u1 Z377 1),Z3501,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1054 u69 69),Z4049,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1724,Z2641⟩,⟨⟨Z570,Z3716,Z570,Z570⟩,⟨(R u121 Z1246 121),Z4167,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u7 Z1973 7),Z2771⟩,⟨⟨(R u71 Z726 71),Z3878,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1393 32),Z2281,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3327,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z945,Z3985,Z945,Z945⟩,Z1549,(R u57 Z2505 57)⟩,⟨⟨Z431,Z3550,Z431,Z431⟩,⟨(R u70 Z1095 70),Z4072,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1778 100),(R u100 Z2676 100)⟩,⟨⟨Z612,Z3763,Z612,Z612⟩,(R Z1292 u58 58),(R u57 Z2074 57),(R u120 Z2793 120)⟩,⟨⟨(R u1 Z798 1),Z3903,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1426 u96 96),(R Z2326 u125 125),(R Z3050 u107 107)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3380,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z977,Z4009,Z977,Z977⟩,(R u32 Z1589 32),Z2554⟩,⟨⟨Z468,Z3578,Z468,Z468⟩,⟨(R u7 Z1129 7),Z4117,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1866,(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R u6 Z650 6),Z3805,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1346 u59 59),Z2124,(R u120 Z2834 120)⟩,⟨⟨Z840,Z3925,Z840,Z840⟩,Z1468,(R u112 Z2359 112),(R (R Z3179 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3247,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z889,Z3949,Z889,Z889⟩,(R u32 Z1496 32),Z2399⟩,⟨⟨(R u71 Z313 71),Z3458,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1027 u5 5),Z4033,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1679 65),Z2607⟩,⟨⟨Z532,Z3641,Z532,Z532⟩,⟨(R Z1210 u96 96),Z4150,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u6 Z1923 6),(R Z2747 u125 125)⟩,⟨⟨(R u7 Z697 7),Z3860,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1379,Z2181,(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u120 (R u112 Z3298 112) 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z921,Z3973,Z921,Z921⟩,Z1534,(R u112 (R Z2484 u108 108) 112)⟩,⟨⟨(R u1 Z386 1),Z3512,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1067 6),Z4056,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1731 100),Z2645⟩,⟨⟨(R Z578 u108 108),Z3722,(R Z578 u108 108),(R Z578 u108 108)⟩,(R u121 Z1255 121),(R u7 Z1978 7),(R u120 Z2780 120)⟩,⟨⟨(R u71 Z732 71),Z3882,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1404,(R Z2297 u61 61),(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3335,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z950,Z3993,Z950,Z950⟩,Z1571,(R u121 Z2522 121)⟩,⟨⟨Z442,Z3559,Z442,Z442⟩,⟨(R u70 Z1102 70),Z4079,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1829 100),(R u120 Z2680 120)⟩,⟨⟨Z619,Z3780,Z619,Z619⟩,Z1306,(R u57 Z2081 57),Z2804⟩,⟨⟨(R u1 Z806 1),Z3907,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1430,Z2334,(R (R Z3074 u58 58) u59 59)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3386,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z985,Z4013,Z985,Z985⟩,(R u32 Z1610 32),(R Z2565 u58 58)⟩,⟨⟨Z481,Z3593,Z481,Z481⟩,⟨(R u71 Z1144 71),Z4122,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1876 u5 5),Z2703⟩,⟨⟨(R u70 Z661 70),Z3816,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1354,(R u44 Z2132 44),(R u120 Z2838 120)⟩,⟨⟨Z854,Z3929,Z854,Z854⟩,(R Z1478 u125 125),Z2363,(R Z3184 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3260 u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z896,Z3957,Z896,Z896⟩,Z1512,(R u112 Z2411 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3470,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1037,Z4039,Z1037,Z1037⟩,Z1699,(R Z2618 u59 59)⟩,⟨⟨(R u44 Z543 44),Z3661,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R u57 Z1225 57),Z4155,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1940 70),(R Z2752 u125 125)⟩,⟨⟨(R u7 Z704 7),Z3864,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1384,(R Z2196 u59 59),(R u120 Z2903 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 (R u112 Z3307 112) 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,Z3977,Z928,Z928⟩,(R u32 Z1539 32),Z2488⟩,⟨⟨(R u65 Z405 65),Z3522,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1074 6),Z4061,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1746,Z2651⟩,⟨⟨Z593,Z3737,Z593,Z593⟩,(R u121 Z1261 121),(R u71 Z2002 71),Z2784⟩,⟨⟨(R u32 Z751 32),Z3886,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1411,(R Z2302 u61 61),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3351,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z955,Z3997,Z955,Z955⟩,Z1576,(R u121 Z2529 121)⟩,⟨⟨Z451,Z3566,Z451,Z451⟩,⟨(R u7 Z1113 7),Z4084,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R (R u100 Z1848 100) u104 104),(R u120 Z2684 120)⟩,⟨⟨(R Z628 u69 69),Z3787,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1319 u122 122),(R u121 Z2100 121),Z2819⟩,⟨⟨(R u65 Z821 65),Z3911,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1452 u61 61),Z2339,(R (R Z3099 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3413,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z994,Z4017,Z994,Z994⟩,Z1640,Z2583⟩,⟨⟨Z493,Z3614,Z493,Z493⟩,⟨(R u71 Z1152 71),(R Z4127 u107 107),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1884,Z2710⟩,⟨⟨(R u70 Z670 70),Z3824,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1365,Z2152,Z2843⟩,⟨⟨Z863,Z3935,Z863,Z863⟩,(R u32 Z1482 32),(R u112 Z2368 112),(R (R Z3207 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3232 u59 59) u61 61),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z875,Z3942,Z875,Z875⟩,Z1487,Z2380⟩,⟨⟨(R u71 Z302 71),Z3427,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1002,Z4025,Z1002,Z1002⟩,(R u1 Z1653 1),(R Z2592 u122 122)⟩,⟨⟨Z506,Z3623,Z506,Z506⟩,⟨Z1163,Z4134,Z1163,Z1163⟩,Z1895,(R Z2722 u61 61)⟩,⟨⟨(R u70 Z679 70),Z3837,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1372,(R (R Z2167 u108 108) u122 122),Z2849⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u32 Z3268 32),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z903,Z3962,Z903,Z903⟩,Z1525,Z2424⟩,⟨⟨(R u1 Z370 1),Z3493,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1048,Z4046,Z1048,Z1048⟩,(R u100 Z1720 100),Z2637⟩,⟨⟨Z564,Z3708,Z564,Z564⟩,⟨(R u57 Z1234 57),Z4161,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1952 u104 104),Z2761⟩,⟨⟨(R u71 Z720 71),Z3875,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1390,(R (R u44 (R Z2245 u36 36) 44) u48 48),(R u120 (R Z2910 u104 104) 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3321,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z937,Z3982,Z937,Z937⟩,Z1545,(R u57 Z2499 57)⟩,⟨⟨Z417,Z3546,Z417,Z417⟩,⟨(R u70 Z1089 70),Z4068,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1769 u36 36),(R (R Z2673 u36 36) u56 56)⟩,⟨⟨Z607,Z3754,Z607,Z607⟩,Z1275,(R u57 Z2067 57),(R u120 Z2790 120)⟩,⟨⟨(R Z786 u96 96),Z3900,(R Z786 u96 96),(R Z786 u96 96)⟩,(R Z1422 u96 96),Z2317,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3375,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z973,Z4004,Z973,Z973⟩,(R Z1583 u96 96),Z2542⟩,⟨⟨Z460,Z3574,Z460,Z460⟩,⟨(R u7 Z1124 7),(R Z4113 u107 107),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1860,(R u100 Z2689 100)⟩,⟨⟨(R u6 Z644 6),Z3795,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1336,(R u44 Z2118 44),(R Z2829 u56 56)⟩,⟨⟨(R u65 Z834 65),(R Z3920 u107 107),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1459,(R u112 Z2356 112),Z3158⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3237 u59 59) u61 61),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z882,Z3946,Z882,Z882⟩,(R u32 Z1492 32),Z2395⟩,⟨⟨(R u71 Z310 71),Z3445,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1019,Z4030,Z1019,Z1019⟩,(R u65 Z1673 65),Z2598⟩,⟨⟨(R Z526 u107 107),Z3632,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R u120 Z1193 120),Z4139,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u6 Z1912 6),Z2738⟩,⟨⟨(R u7 Z691 7),Z3854,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1376 32),(R u44 Z2175 44),(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u112 Z3293 112),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z913,Z3968,Z913,Z913⟩,(R Z1530 u96 96),(R u112 Z2477 112)⟩,⟨⟨(R u1 Z379 1),Z3505,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1056 u69 69),Z4052,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1725,Z2642⟩,⟨⟨(R Z575 u108 108),Z3718,(R Z575 u108 108),(R Z575 u108 108)⟩,(R u121 Z1249 121),(R u7 Z1974 7),(R Z2776 u56 56)⟩,⟨⟨(R u71 Z727 71),Z3879,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1394 32),Z2283,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3328,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z947,Z3986,Z947,Z947⟩,Z1550,(R u57 Z2506 57)⟩,⟨⟨Z433,Z3553,Z433,Z433⟩,⟨(R u70 Z1097 70),Z4074,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1784,Z2677⟩,⟨⟨Z613,Z3775,Z613,Z613⟩,(R Z1293 u58 58),(R u57 Z2076 57),(R u120 Z2794 120)⟩,⟨⟨(R u1 Z800 1),Z3904,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1427 u96 96),(R Z2327 u125 125),Z3052⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3382,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z979,Z4010,Z979,Z979⟩,(R u32 Z1591 32),Z2560⟩,⟨⟨Z469,Z3579,Z469,Z469⟩,⟨(R u7 Z1130 7),Z4118,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1869,(R u100 Z2693 100)⟩,⟨⟨(R u6 Z651 6),Z3806,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1347 u59 59),Z2126,(R u120 Z2835 120)⟩,⟨⟨Z845,Z3926,Z845,Z845⟩,Z1475,Z2360,(R (R Z3180 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3255,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z892,Z3950,Z892,Z892⟩,(R u32 Z1497 32),Z2401⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3465,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1032,Z4034,Z1032,Z1032⟩,(R u65 Z1682 65),Z2613⟩,⟨⟨(R u44 Z534 44),Z3644,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨Z1216,Z4151,Z1216,Z1216⟩,(R u6 Z1924 6),(R Z2748 u125 125)⟩,⟨⟨(R u7 Z700 7),Z3861,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1380 32),Z2183,(R u120 Z2894 120)⟩⟩,⟨⟨⟨Z88,(R u120 Z3301 120),Z88,Z88⟩,⟨Z924,Z3974,Z924,Z924⟩,(R u32 Z1535 32),(R u112 (R Z2485 u104 104) 112)⟩,⟨⟨(R u65 Z396 65),Z3515,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1069 6),Z4057,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1733 100),Z2646⟩,⟨⟨(R Z579 u108 108),Z3725,(R Z579 u108 108),(R Z579 u108 108)⟩,(R u121 Z1257 121),(R u71 Z1997 71),(R u120 Z2781 120)⟩,⟨⟨Z735,Z3883,Z735,Z735⟩,Z1405,(R Z2299 u61 61),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3337,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z951,Z3994,Z951,Z951⟩,Z1572,(R u121 Z2523 121)⟩,⟨⟨Z443,Z3560,Z443,Z443⟩,⟨(R u70 Z1103 70),(R Z4080 u107 107),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1841 100),(R u100 Z2681 100)⟩,⟨⟨Z622,Z3783,Z622,Z622⟩,Z1307,(R u57 Z2083 57),Z2806⟩,⟨⟨(R u1 Z808 1),Z3908,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1440,Z2335,Z3083⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3388,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z988,Z4014,Z988,Z988⟩,(R u32 Z1611 32),(R Z2566 u58 58)⟩,⟨⟨Z484,Z3595,Z484,Z484⟩,⟨(R u71 Z1146 71),(R Z4123 u107 107),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1880,Z2704⟩,⟨⟨(R u70 Z664 70),Z3817,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1355,Z2135,(R u120 Z2839 120)⟩,⟨⟨Z856,Z3930,Z856,Z856⟩,(R Z1479 u125 125),Z2365,Z3199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3261 u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z897,Z3958,Z897,Z897⟩,Z1513,(R u112 Z2412 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3472,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1039,Z4041,Z1039,Z1039⟩,Z1701,(R Z2619 u59 59)⟩,⟨⟨Z548,Z3663,Z548,Z548⟩,⟨(R u57 Z1226 57),Z4156,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1941 70),Z2753⟩,⟨⟨(R u7 Z706 7),Z3866,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1385,(R u44 Z2226 44),(R u120 (R Z2906 u104 104) 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3317,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z929,Z3978,Z929,Z929⟩,(R u32 Z1540 32),(R u57 Z2490 57)⟩,⟨⟨(R u65 Z408 65),Z3524,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1076 6),Z4062,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1758,Z2656⟩,⟨⟨Z596,Z3739,Z596,Z596⟩,Z1269,(R u71 Z2003 71),Z2785⟩,⟨⟨(R Z761 u48 48),Z3895,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1415,Z2304,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3352,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z957,Z3998,Z957,Z957⟩,Z1578,(R u121 Z2531 121)⟩,⟨⟨Z453,Z3568,Z453,Z453⟩,⟨(R u7 Z1116 7),Z4085,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R u100 Z1849 100) u108 108),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨Z633,Z3789,Z633,Z633⟩,(R Z1320 u122 122),(R u121 Z2107 121),Z2820⟩,⟨⟨(R u65 Z824 65),Z3912,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1453 u61 61),Z2346,(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3415,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z995,Z4018,Z995,Z995⟩,(R u1 Z1644 1),Z2586⟩,⟨⟨Z495,Z3615,Z495,Z495⟩,⟨(R u71 Z1153 71),(R Z4129 u107 107),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1886,Z2712⟩,⟨⟨(R u70 Z673 70),Z3825,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1366,Z2161,Z2844⟩,⟨⟨Z866,Z3936,Z866,Z866⟩,(R u32 Z1483 32),(R u112 Z2369 112),(R Z3208 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3233 u59 59) u61 61),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z876,Z3943,Z876,Z876⟩,Z1488,Z2382⟩,⟨⟨(R u71 Z303 71),Z3437,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1003,Z4026,Z1003,Z1003⟩,(R u1 Z1655 1),(R Z2593 u122 122)⟩,⟨⟨Z512,Z3625,Z512,Z512⟩,⟨(R u32 Z1168 32),Z4135,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R Z1900 u69 69),(R Z2725 u61 61)⟩,⟨⟨Z682,Z3839,Z682,Z682⟩,Z1373,(R Z2168 u122 122),Z2850⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u32 Z3271 32),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z905,Z3965,Z905,Z905⟩,Z1526,(R Z2434 u107 107)⟩,⟨⟨(R u1 Z373 1),Z3495,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1051 u69 69),Z4047,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1721 100),Z2639⟩,⟨⟨Z565,Z3710,Z565,Z565⟩,⟨(R u57 Z1235 57),Z4165,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1958,Z2762⟩,⟨⟨(R u71 Z721 71),Z3876,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1391,Z2276,(R u120 (R Z2911 u104 104) 120)⟩⟩,⟨⟨⟨Z141,Z3323,Z141,Z141⟩,⟨Z939,Z3983,Z939,Z939⟩,Z1546,(R u57 Z2502 57)⟩,⟨⟨Z421,Z3547,Z421,Z421⟩,⟨(R u70 Z1091 70),Z4070,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1773 100),(R u120 Z2674 120)⟩,⟨⟨Z609,Z3756,Z609,Z609⟩,Z1277,(R u57 Z2070 57),(R u120 Z2791 120)⟩,⟨⟨Z792,Z3901,Z792,Z792⟩,(R Z1423 u96 96),(R Z2323 u125 125),(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3376,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z975,Z4005,Z975,Z975⟩,(R Z1584 u96 96),Z2545⟩,⟨⟨Z463,Z3575,Z463,Z463⟩,⟨(R u7 Z1126 7),Z4114,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1863,(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨(R u6 Z647 6),Z3801,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1344 u59 59),(R u44 Z2121 44),(R Z2830 u56 56)⟩,⟨⟨(R u65 Z835 65),Z3921,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1460,(R u112 Z2357 112),Z3172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3243,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z884,Z3947,Z884,Z884⟩,(R u32 Z1493 32),Z2396⟩,⟨⟨(R u71 Z311 71),Z3446,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1022,Z4031,Z1022,Z1022⟩,(R u65 Z1675 65),Z2601⟩,⟨⟨Z527,Z3633,Z527,Z527⟩,⟨(R u120 Z1196 120),Z4147,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u6 Z1914 6),Z2742⟩,⟨⟨(R u7 Z694 7),Z3858,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1377,(R u44 Z2177 44),(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u120 Z3295 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z916,Z3969,Z916,Z916⟩,(R Z1531 u96 96),(R u112 (R (R Z2482 u104 104) u108 108) 112)⟩,⟨⟨(R u1 Z382 1),Z3508,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1057,(R Z4053 u107 107),Z1057,Z1057⟩,Z1727,Z2643⟩,⟨⟨(R Z576 u108 108),Z3719,(R Z576 u108 108),(R Z576 u108 108)⟩,(R u121 Z1251 121),(R u7 Z1976 7),(R Z2777 u56 56)⟩,⟨⟨(R u71 Z729 71),Z3880,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1395,Z2287,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z188,Z3331,Z188,Z188⟩,⟨Z948,Z3987,Z948,Z948⟩,Z1552,(R u121 Z2516 121)⟩,⟨⟨Z437,Z3555,Z437,Z437⟩,⟨(R u70 Z1099 70),Z4075,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1798 u107 107),(R u120 Z2678 120)⟩,⟨⟨Z616,Z3776,Z616,Z616⟩,(R Z1294 u58 58),(R u57 Z2078 57),Z2796⟩,⟨⟨(R u1 Z802 1),Z3905,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1428,(R Z2328 u125 125),(R u44 Z3071 44)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3384,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z982,Z4011,Z982,Z982⟩,(R u32 Z1608 32),(R Z2562 u58 58)⟩,⟨⟨Z472,Z3589,Z472,Z472⟩,⟨(R u71 Z1139 71),Z4120,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1874 u5 5),Z2700⟩,⟨⟨(R u6 Z653 6),Z3810,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1348 u59 59),(R u44 Z2128 44),(R u120 Z2836 120)⟩,⟨⟨Z847,Z3927,Z847,Z847⟩,(R Z1476 u125 125),Z2361,(R (R Z3181 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3258 u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z894,Z3951,Z894,Z894⟩,Z1499,(R Z2404 u48 48)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3467,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1034,Z4037,Z1034,Z1034⟩,(R u65 Z1684 65),(R Z2615 u59 59)⟩,⟨⟨Z538,Z3645,Z538,Z538⟩,⟨(R u57 Z1220 57),Z4152,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1925 6),(R Z2750 u125 125)⟩,⟨⟨(R u7 Z701 7),Z3862,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1381 32),Z2185,(R u120 Z2896 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u112 Z3302 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z925,Z3975,Z925,Z925⟩,(R u32 Z1537 32),(R u112 (R (R Z2486 u104 104) u108 108) 112)⟩,⟨⟨(R u65 Z399 65),Z3517,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1071 6),Z4058,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1736,Z2647⟩,⟨⟨Z580,Z3733,Z580,Z580⟩,(R u121 Z1258 121),(R u71 Z1999 71),(R u120 Z2782 120)⟩,⟨⟨Z739,Z3884,Z739,Z739⟩,Z1409,(R Z2300 u61 61),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3339,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z952,(R Z3995 u107 107),Z952,Z952⟩,Z1573,(R u121 Z2525 121)⟩,⟨⟨Z448,Z3563,Z448,Z448⟩,⟨Z1105,Z4081,Z1105,Z1105⟩,(R (R (R u100 Z1846 100) u104 104) u108 108),Z2682⟩,⟨⟨Z625,Z3784,Z625,Z625⟩,(R Z1317 u122 122),(R u121 Z2096 121),Z2817⟩,⟨⟨(R u1 Z809 1),Z3909,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1450 u61 61),Z2336,Z3085⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3390,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z990,Z4015,Z990,Z990⟩,(R u32 Z1612 32),(R Z2567 u58 58)⟩,⟨⟨Z487,Z3596,Z487,Z487⟩,⟨(R u71 Z1148 71),(R Z4125 u107 107),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1881,Z2706⟩,⟨⟨(R u70 Z667 70),Z3818,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1356,(R Z2142 u58 58),(R u120 Z2840 120)⟩,⟨⟨Z858,Z3933,Z858,Z858⟩,(R Z1480 u125 125),(R u112 Z2366 112),(R (R Z3205 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3263 u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z898,(R Z3959 u107 107),Z898,Z898⟩,Z1514,(R u112 Z2416 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3488,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1041,Z4042,Z1041,Z1041⟩,Z1710,(R Z2620 u59 59)⟩,⟨⟨Z554,Z3668,Z554,Z554⟩,⟨(R u57 Z1229 57),Z4157,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1949 70),Z2758⟩,⟨⟨Z709,Z3868,Z709,Z709⟩,(R u32 Z1386 32),(R u44 Z2227 44),(R u120 Z2907 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3318,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z931,Z3979,Z931,Z931⟩,(R u32 Z1541 32),(R u57 Z2493 57)⟩,⟨⟨(R u65 Z409 65),Z3525,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1077 6),Z4063,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1760,Z2662⟩,⟨⟨Z599,Z3741,Z599,Z599⟩,Z1270,(R u71 Z2004 71),Z2786⟩,⟨⟨(R u112 Z769 112),Z3896,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1416,Z2306,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3353,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z958,Z4001,Z958,Z958⟩,Z1579,(R u121 Z2532 121)⟩,⟨⟨Z454,Z3569,Z454,Z454⟩,⟨(R u7 Z1118 7),Z4087,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R (R u100 Z1850 100) u104 104) u108 108),(R u120 Z2686 120)⟩,⟨⟨(R u6 Z635 6),Z3791,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1321 u122 122),(R u121 Z2109 121),Z2821⟩,⟨⟨(R u65 Z826 65),Z3917,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1454 u61 61),Z2348,(R (R Z3101 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3417,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z999,Z4021,Z999,Z999⟩,(R u1 Z1647 1),(R Z2588 u122 122)⟩,⟨⟨Z496,Z3616,Z496,Z496⟩,⟨(R u71 Z1155 71),(R Z4130 u107 107),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1889,Z2713⟩,⟨⟨(R u70 Z674 70),Z3830,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1369,(R (R Z2164 u108 108) u122 122),Z2845⟩,⟨⟨Z868,Z3937,Z868,Z868⟩,(R u32 Z1484 32),(R u112 Z2371 112),(R (R Z3209 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3234 u59 59) u61 61),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z878,Z3944,Z878,Z878⟩,Z1490,Z2393⟩,⟨⟨(R u71 Z308 71),Z3441,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1004,Z4027,Z1004,Z1004⟩,Z1661,Z2594⟩,⟨⟨(R Z522 u107 107),Z3627,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u32 Z1174 32),Z4137,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R Z1901 u69 69),(R Z2726 u61 61)⟩,⟨⟨Z686,Z3840,Z686,Z686⟩,Z1374,(R (R Z2169 u108 108) u122 122),Z2858⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u32 Z3277 32),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z907,Z3966,Z907,Z907⟩,(R Z1528 u96 96),(R u112 Z2464 112)⟩,⟨⟨(R u1 Z376 1),Z3498,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1053 u69 69),Z4048,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u100 Z1722 100),Z2640⟩,⟨⟨Z567,Z3713,Z567,Z567⟩,⟨Z1237,Z4166,Z1237,Z1237⟩,(R u7 Z1971 7),Z2770⟩,⟨⟨(R u71 Z723 71),Z3877,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1392 32),Z2278,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3325,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z942,Z3984,Z942,Z942⟩,Z1547,(R u57 Z2503 57)⟩,⟨⟨Z424,Z3548,Z424,Z424⟩,⟨(R u70 Z1093 70),Z4071,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1775 100),Z2675⟩,⟨⟨Z610,Z3757,Z610,Z610⟩,(R Z1291 u58 58),(R u57 Z2072 57),(R u120 Z2792 120)⟩,⟨⟨(R u1 Z795 1),Z3902,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1424 u96 96),(R Z2325 u125 125),(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3378,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z976,Z4006,Z976,Z976⟩,(R Z1585 u96 96),Z2548⟩,⟨⟨Z466,Z3577,Z466,Z466⟩,⟨(R u7 Z1127 7),Z4116,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1864,(R u120 Z2691 120)⟩,⟨⟨(R u6 Z648 6),Z3803,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1345 u59 59),Z2122,(R u120 Z2833 120)⟩,⟨⟨(R u65 Z837 65),Z3922,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1462,(R u112 Z2358 112),Z3178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3245,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z886,Z3948,Z886,Z886⟩,(R u32 Z1494 32),Z2398⟩,⟨⟨(R u71 Z312 71),Z3454,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1025 u5 5),Z4032,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1676 65),Z2604⟩,⟨⟨Z528,Z3635,Z528,Z528⟩,⟨(R u120 Z1202 120),Z4148,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u6 Z1915 6),Z2745⟩,⟨⟨(R u7 Z695 7),Z3859,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1378,(R u44 Z2179 44),(R u120 Z2890 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u112 Z3296 112),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z919,Z3970,Z919,Z919⟩,(R Z1533 u96 96),(R u112 (R (R Z2483 u104 104) u108 108) 112)⟩,⟨⟨(R u1 Z385 1),Z3509,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1063 6),Z4054,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1730 100),Z2644⟩,⟨⟨(R Z577 u108 108),Z3721,(R Z577 u108 108),(R Z577 u108 108)⟩,(R u121 Z1252 121),(R u7 Z1977 7),(R Z2779 u56 56)⟩,⟨⟨(R u71 Z730 71),Z3881,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1403,Z2289,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3333,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z949,Z3988,Z949,Z949⟩,Z1553,(R u121 Z2519 121)⟩,⟨⟨Z440,Z3557,Z440,Z440⟩,⟨(R u70 Z1100 70),Z4076,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1828 100),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z618,Z3778,Z618,Z618⟩,(R Z1295 u58 58),(R u57 Z2080 57),Z2797⟩,⟨⟨(R u1 Z804 1),Z3906,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1429,Z2329,(R u44 Z3072 44)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3385,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z983,Z4012,Z983,Z983⟩,(R u32 Z1609 32),(R Z2563 u58 58)⟩,⟨⟨Z474,Z3591,Z474,Z474⟩,⟨(R u71 Z1142 71),Z4121,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1875 u5 5),Z2701⟩,⟨⟨Z656,Z3811,Z656,Z656⟩,Z1353,(R u44 Z2130 44),(R u120 Z2837 120)⟩,⟨⟨Z849,Z3928,Z849,Z849⟩,(R Z1477 u125 125),Z2362,(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3259 u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z895,Z3952,Z895,Z895⟩,Z1500,(R u112 Z2410 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3469,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1035,(R Z4038 u107 107),Z1035,Z1035⟩,Z1693,(R Z2616 u59 59)⟩,⟨⟨(R u44 Z540 44),Z3651,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u57 Z1223 57),Z4153,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1938 70),(R Z2751 u125 125)⟩,⟨⟨(R u7 Z703 7),Z3863,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1382 32),Z2188,(R u120 Z2900 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u120 (R u112 Z3304 112) 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,Z3976,Z926,Z926⟩,(R u32 Z1538 32),(R u112 (R (R Z2487 u104 104) u108 108) 112)⟩,⟨⟨(R u65 Z403 65),Z3519,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1073 6),Z4060,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1744,Z2649⟩,⟨⟨Z590,Z3735,Z590,Z590⟩,(R u121 Z1260 121),(R u71 Z2000 71),(R u120 Z2783 120)⟩,⟨⟨(R u32 Z745 32),Z3885,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1410,(R Z2301 u61 61),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3341,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z953,(R Z3996 u107 107),Z953,Z953⟩,Z1575,(R u121 Z2528 121)⟩,⟨⟨Z450,Z3564,Z450,Z450⟩,⟨Z1110,Z4083,Z1110,Z1110⟩,(R (R (R u100 Z1847 100) u104 104) u108 108),(R u100 Z2683 100)⟩,⟨⟨(R Z627 u69 69),Z3786,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1318 u122 122),(R u121 Z2098 121),Z2818⟩,⟨⟨(R u1 Z811 1),Z3910,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1451 u61 61),Z2337,Z3087⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3412,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z992,Z4016,Z992,Z992⟩,(R u32 Z1613 32),Z2570⟩,⟨⟨Z490,Z3613,Z490,Z490⟩,⟨(R u71 Z1150 71),(R Z4126 u107 107),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1883,Z2707⟩,⟨⟨(R u70 Z668 70),Z3823,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1360,Z2148,(R u120 Z2841 120)⟩,⟨⟨Z860,Z3934,Z860,Z860⟩,Z1481,(R u112 Z2367 112),(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3264,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z900,(R Z3960 u107 107),Z900,Z900⟩,Z1516,(R u112 Z2418 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3489,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1043,Z4043,Z1043,Z1043⟩,(R Z1715 u36 36),Z2632⟩,⟨⟨Z556,Z3670,Z556,Z556⟩,⟨(R u57 Z1231 57),Z4159,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u70 Z1950 70),Z2759⟩,⟨⟨(R u71 Z714 71),Z3873,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1387 32),(R u44 Z2233 44),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3319,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z933,Z3980,Z933,Z933⟩,(R u32 Z1543 32),(R u57 Z2496 57)⟩,⟨⟨(R u65 Z411 65),Z3531,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1079,Z4066,Z1079,Z1079⟩,Z1763,(R (R Z2670 u36 36) u56 56)⟩,⟨⟨(R Z601 u5 5),Z3746,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1271,(R Z2005 u104 104),Z2787⟩,⟨⟨(R u112 Z772 112),Z3897,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1417,Z2311,(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3372,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z960,Z4002,Z960,Z960⟩,(R Z1581 u96 96),Z2537⟩,⟨⟨Z457,Z3570,Z457,Z457⟩,⟨(R u7 Z1120 7),Z4088,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R (R u100 Z1851 100) u104 104) u108 108),(R u100 Z2687 100)⟩,⟨⟨(R u6 Z638 6),Z3793,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1322,(R Z2112 u107 107),Z2823⟩,⟨⟨(R u65 Z830 65),Z3918,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1456,(R Z2351 u48 48),(R (R Z3102 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3422,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1000,(R Z4022 u107 107),Z1000,Z1000⟩,(R u1 Z1649 1),(R Z2589 u122 122)⟩,⟨⟨Z501,Z3619,Z501,Z501⟩,⟨(R u71 Z1156 71),(R Z4131 u107 107),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1890,Z2716⟩,⟨⟨(R u70 Z676 70),Z3833,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1370,(R Z2165 u108 108),Z2846⟩,⟨⟨Z872,Z3938,Z872,Z872⟩,(R u32 Z1485 32),Z2372,Z3211⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458782 ok2458782)
