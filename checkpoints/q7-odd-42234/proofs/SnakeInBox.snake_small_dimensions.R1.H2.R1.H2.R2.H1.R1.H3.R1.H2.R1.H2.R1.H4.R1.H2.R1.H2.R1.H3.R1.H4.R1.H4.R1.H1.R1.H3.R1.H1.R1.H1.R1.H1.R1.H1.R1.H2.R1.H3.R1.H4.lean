import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2158521 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 2089209) (lf 286739) (lf 286739)) (node (lf 3154436131) (lf 12885426193) (lf 3154436131) (lf 3154436131)) (lf 14161633475) (lf 69825364451415)) (node (node (lf 1695879) (lf 3326235) (lf 1695879) (lf 1695879)) (node (lf 15906250925) (lf 139650057355316) (lf 15906250925) (lf 15906250925)) (lf 128106595147973) (lf 1044961022799544484)) (node (node (lf 118208171532435) (lf 3408215) (lf 118208171532435) (lf 118208171532435)) (node (lf 1515577) (lf 128658162139236) (lf 1515577) (lf 1515577)) (lf 14966972615) (lf 131407546245291)) (node (node (lf 2214846491) (lf 12482723845) (lf 2214846491) (lf 2214846491)) (lf 12685107381) (lf 123709622509769) (lf 16175194345))) (node (node (node (lf 1220741) (lf 3187075) (lf 1220741) (lf 1220741)) (node (lf 89464347826477860678582280) (lf 15704342545) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 125907840311491) (lf 140202699579551)) (node (node (lf 1812111379) (lf 3178801) (lf 1812111379) (lf 1812111379)) (node (lf 16040468655) (lf 119859653066816) (lf 16040468655) (lf 16040468655)) (lf 8560262142083443769480) (lf 131407143526599)) (node (node (lf 119309428007063) (lf 3375461) (lf 119309428007063) (lf 119309428007063)) (lf 66524279119897) (lf 8855446076609906933904) (lf 1639370194860736556)) (node (node (lf 8191210140627843104918) (lf 15436128358) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4362592303) (lf 12765570287955624935450) (lf 135255098540210))) (node (node (node (lf 79791760605864921497911300) (lf 3326217) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6789194545579406164104) (lf 125354526933016) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630687899719) (lf 1585320401457250336)) (node (node (lf 29139004497941) (lf 3391803) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751766697) (lf 139651399532616) (lf 106114751766697) (lf 106114751766697)) (lf 1679437) (lf 66527500738601)) (node (node (lf 102815008792731) (lf 3309935) (lf 102815008792731) (lf 102815008792731)) (lf 4228358203) (lf 1531274456545656852) (lf 15906676909)) (node (node (lf 8265006124671624773776) (lf 12080701492) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1144019871287689390) (lf 53332555817037) (lf 16712130745))) (node (node (node (lf 1417373) (lf 3227925) (lf 1417373) (lf 1417373)) (node (lf 128655344107691) (lf 128654135607336) (lf 128655344107691) (lf 128655344107691)) (lf 127008023044291) (lf 59930162274341)) (node (node (lf 7822122132367603810436) (lf 3162439) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11363464596172608667668) (lf 136353804124246) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906611405) (lf 136904835899593)) (node (node (lf 4093878293) (lf 3416479) (lf 4093878293) (lf 4093878293)) (lf 855786745484361882) (lf 188022797295638) (lf 132507192058031)) (node (node (lf 88253503491431971867082756) (lf 15704342535) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12953575585) (lf 14832853149) (lf 1941693)))) (node (node (node (node (lf 1204357) (lf 17114800369) (lf 1204357) (lf 1204357)) (node (lf 127005338443943) (lf 14227767313) (lf 127005338443943) (lf 127005338443943)) (lf 46734412128323) (lf 105785658223678075989245982)) (node (node (lf 927837191354318982) (lf 3244321) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8707709976289488486564) (lf 117660227125306) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128107668906183) (lf 57731273252903)) (node (node (lf 963857191810515078) (lf 3539287) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8120639541) (lf 128658296356966) (lf 8120639541) (lf 8120639541)) (lf 1712209) (lf 131407411962059)) (node (node (lf 6375596055) (lf 13422862408) (lf 6375596055) (lf 6375596055)) (lf 106115557138589) (lf 123709622493385) (lf 16175177937))) (node (node (node (lf 73735) (lf 3260675) (lf 73735) (lf 73735)) (node (lf 92919941079177) (lf 16643981329) (lf 92919941079177) (lf 92919941079177)) (lf 125908377215173) (lf 9371954918371161129118)) (node (node (lf 12013707411) (lf 3375413) (lf 12013707411) (lf 12013707411)) (node (lf 12819226791) (lf 128655746220096) (lf 12819226791) (lf 12819226791)) (lf 113813212455107) (lf 8781695141208057757862)) (node (node (lf 119309428007061) (lf 3506533) (lf 119309428007061) (lf 119309428007061)) (lf 66524279021593) (lf 14295916739) (lf 132507057873069)) (node (node (lf 53330676293663) (lf 1966213) (lf 53330676293663) (lf 53330676293663)) (lf 69823350956063) (lf 121510733439179) (lf 17114783975))) (node (node (node (lf 7379454313395251101828) (lf 3260685) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118009301034123400) (lf 136349643374616) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56630687948871) (lf 15101321433)) (node (node (lf 83417800140907063963435012) (lf 3350935) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8855301943827497320592) (lf 125358553464916) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 6241755205) (lf 136904835916005)) (node (node (lf 120409073885339) (lf 3375481) (lf 120409073885339) (lf 120409073885339)) (lf 105016045559963) (lf 121510599237829) (lf 61030076833871)) (node (node (lf 2885984291) (lf 12886007872) (lf 2885984291) (lf 2885984291)) (lf 1581121) (lf 53332555767885) (lf 16712016057))) (node (node (node (lf 253969) (lf 3211543) (lf 253969) (lf 253969)) (node (lf 3288703013) (lf 102266661453876) (lf 3288703013) (lf 3288703013)) (lf 8486466157489772093574) (lf 1603340847750348836)) (node (node (lf 1677910035) (lf 3375433) (lf 1677910035) (lf 1677910035)) (node (lf 103916265447573) (lf 126458467762266) (lf 103916265447573) (lf 103916265447573)) (lf 6376005711) (lf 132506789159081)) (node (node (lf 10805813403) (lf 3539327) (lf 10805813403) (lf 10805813403)) (lf 35738222026781) (lf 118211661586583) (lf 131407411994799)) (node (node (lf 125906229469349) (lf 16643981319) (lf 125906229469349) (lf 125906229469349)) (lf 12953460897) (lf 8265136760400524181660) (lf 8523735135)))) (node (node (node (node (lf 1597587) (lf 2040001) (lf 1597587) (lf 1597587)) (node (lf 126455515504774) (lf 14630469649) (lf 126455515504774) (lf 126455515504774)) (lf 55531042054213) (lf 123710025195679)) (node (node (lf 401425) (lf 3195173) (lf 401425) (lf 401425)) (node (lf 4228259887) (lf 126456320278586) (lf 4228259887) (lf 4228259887)) (lf 128107668906181) (lf 1612345848116068390)) (node (node (lf 10330428900450345598996) (lf 3277151) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3825541145) (lf 16108044394) (lf 3825541145) (lf 3825541145)) (lf 12396576851988690042896) (lf 1071986469458690250)) (node (node (lf 12819112095) (lf 14362386518) (lf 12819112095) (lf 12819112095)) (lf 12685058221) (lf 136903762026649) (lf 16174948529))) (node (node (node (lf 1122439) (lf 3482023) (lf 1122439) (lf 1122439)) (node (lf 128105521160359) (lf 92369177608216) (lf 128105521160359) (lf 128105521160359)) (lf 8412670170696942895236) (lf 53332690051153)) (node (node (lf 12013756563) (lf 3506485) (lf 12013756563) (lf 12013756563)) (node (lf 1450033) (lf 116561655005256) (lf 1450033) (lf 1450033)) (lf 129207314784459) (lf 1908841)) (node (node (lf 7969822186296669536392) (lf 3457383) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614280873) (lf 14430134419) (lf 15906726093)) (node (node (lf 53330676293657) (lf 17046741118) (lf 53330676293657) (lf 53330676293657)) (lf 106115691405487) (lf 120410684874907) (lf 2039929))) (node (node (node (lf 630829) (lf 3211535) (lf 630829) (lf 630829)) (node (lf 58826892337187) (lf 105564391079976) (lf 58826892337187) (lf 58826892337187)) (lf 113812943986883) (lf 15504023779)) (node (node (lf 99516339626131) (lf 3506497) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170899) (lf 136353669906516) (lf 12148170899) (lf 12148170899)) (lf 13758980293) (lf 132506789404873)) (node (node (lf 120409073868947) (lf 3473785) (lf 120409073868947) (lf 120409073868947)) (lf 105015911276715) (lf 8117540287063797563540) (lf 13503516619794991923246)) (node (node (lf 55528088969251) (lf 14362001415) (lf 55528088969251) (lf 55528088969251)) (lf 35738221944865) (lf 123709890978005) (lf 1040491))) (node (node (node (lf 647199) (lf 3408153) (lf 647199) (lf 647199)) (node (lf 7315234853) (lf 117659824472116) (lf 7315234853) (lf 7315234853)) (lf 44535120453641) (lf 128108474425509)) (node (node (lf 2080563219) (lf 3211601) (lf 2080563219) (lf 2080563219)) (node (lf 828761849185206420) (lf 139652607492186) (lf 828761849185206420) (lf 828761849185206420)) (lf 7449862223) (lf 8855486620552901755048)) (node (node (lf 10805813397) (lf 1089553) (lf 10805813397) (lf 10805813397)) (lf 11658630518499585654812) (lf 9076798002144061571222) (lf 140203773452463)) (node (node (lf 1026919682362613892) (lf 10200743953) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 1450199766641705027) (lf 69825498701915) (lf 1720444884026638398)))) (node (node (node (node (lf 172037) (lf 16712081633) (lf 172037) (lf 172037)) (node (lf 57727649128487) (lf 15301640209) (lf 57727649128487) (lf 57727649128487)) (lf 112713432342723) (lf 122610245099679)) (node (node (lf 1450129) (lf 3309863) (lf 1450129) (lf 1450129)) (node (lf 7449600047) (lf 139650460008506) (lf 7449600047) (lf 7449600047)) (lf 8560262142083443769540) (lf 128108608643239)) (node (node (lf 88520954929301) (lf 3408225) (lf 88520954929301) (lf 88520954929301)) (node (lf 35737953542169) (lf 17047617662) (lf 35737953542169) (lf 35737953542169)) (lf 123709085556937) (lf 1071985919098699946)) (node (node (lf 14966579355) (lf 15033475168) (lf 14966579355) (lf 14966579355)) (lf 4362592315) (lf 9150593986187843240088) (lf 2023603))) (node (node (node (lf 1122313) (lf 3178761) (lf 1122313) (lf 1122313)) (node (lf 128105521160357) (lf 109961363914776) (lf 128105521160357) (lf 128105521160357)) (lf 47833655337027) (lf 1585320401457348688)) (node (node (lf 29138736029715) (lf 3424567) (lf 29138736029715) (lf 29138736029715)) (node (lf 97318524526761) (lf 125357748158536) (lf 97318524526761) (lf 97318524526761)) (lf 129207314768067) (lf 66527500755017)) (node (node (lf 10404224882845128286226) (lf 3309933) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1116998273120764072) (lf 51132995510293) (lf 132507057823917)) (node (node (lf 106113677893785) (lf 10201653272) (lf 106113677893785) (lf 106113677893785)) (lf 140200686117023) (lf 990912328639266970) (lf 206716307046456))) (node (node (node (lf 1679505) (lf 3326223) (lf 1679505) (lf 1679505)) (node (lf 129205167038635) (lf 119858042454056) (lf 129205167038635) (lf 129205167038635)) (lf 127007486189767) (lf 15504007363)) (node (node (lf 117108525703317) (lf 3490115) (lf 117108525703317) (lf 117108525703317)) (node (lf 33538661720085) (lf 125358687682646) (lf 33538661720085) (lf 33538661720085)) (lf 14832771277) (lf 128108608430249)) (node (node (lf 981886983952621714) (lf 3195259) (lf 981886983952621714) (lf 981886983952621714)) (lf 855787295844221098) (lf 990910679573102740) (lf 132507192090831)) (node (node (lf 29140078370853) (lf 15301640199) (lf 29140078370853) (lf 29140078370853)) (lf 11806208974138999439392) (lf 121510733455565) (lf 876603))) (node (node (node (lf 1433745) (lf 3162395) (lf 1433745) (lf 1433745)) (node (lf 12684992683) (lf 126455917625396) (lf 12684992683) (lf 12684992683)) (lf 12101532526851584983048) (lf 128108474179749)) (node (node (lf 84023517438318590189256710) (lf 3424597) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 170428463513638) (lf 16107962464) (lf 170428463513638) (lf 170428463513638)) (lf 16040730831) (lf 1925227)) (node (node (lf 14832345237) (lf 11274616837) (lf 14832345237) (lf 14832345237)) (lf 106115557187741) (lf 123709622509781) (lf 9372026984762365821102)) (node (node (lf 56627600613411) (lf 12080021521) (lf 56627600613411) (lf 56627600613411)) (lf 15235326147) (lf 53332690001951) (lf 17114718431))))) (node (node (node (node (node (lf 548883) (lf 2089201) (lf 548883) (lf 548883)) (node (lf 6912532515) (lf 12886089792) (lf 6912532515) (lf 6912532515)) (lf 8338874188302428700867) (lf 69825364418639)) (node (node (lf 1433759) (lf 3490077) (lf 1433759) (lf 1433759)) (node (lf 12684992677) (lf 105565599039546) (lf 12684992677) (lf 12684992677)) (lf 110514274869385) (lf 1062975421309026468)) (node (node (lf 711652314142883974) (lf 3424599) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4362543157) (lf 16107995236) (lf 4362543157) (lf 4362543157)) (lf 16040714439) (lf 130307900334283)) (node (node (lf 2214846487) (lf 12483338298) (lf 2214846487) (lf 2214846487)) (lf 12685107373) (lf 136903762043081) (lf 132507192074449))) (node (node (node (lf 1351813) (lf 3195139) (lf 1351813) (lf 1351813)) (node (lf 89464347826477860678565896) (lf 15704662122) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 125908377182403) (lf 9371954918371161194702)) (node (node (lf 1234000593027235859) (lf 3211569) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 11745452199) (lf 123158187999296) (lf 11745452199) (lf 11745452199)) (lf 8560262142083443753096) (lf 127008828350631)) (node (node (lf 119307817394325) (lf 3391845) (lf 119307817394325) (lf 119307817394325)) (lf 35737953443865) (lf 8855446076609772716176) (lf 132507057873125)) (node (node (lf 1318945) (lf 15704342533) (lf 1318945) (lf 1318945)) (lf 4362592287) (lf 122610379350227) (lf 17114800375))) (node (node (node (lf 110512261243017) (lf 3178765) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034123428) (lf 126454038577176) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 47834057990211) (lf 1585320401323032608)) (node (node (lf 46731190542357) (lf 3178813) (lf 46731190542357) (lf 46731190542357)) (node (lf 132503030833321) (lf 117661971955796) (lf 132503030833321) (lf 132503030833321)) (lf 5436448837) (lf 57731139051561)) (node (node (lf 120407194837147) (lf 3342703) (lf 120407194837147) (lf 120407194837147)) (lf 11584834534455803985946) (lf 1531274456545656852) (lf 8855504637150434525356)) (node (node (lf 8265006124671624741008) (lf 12482723847) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1144019871287689374) (lf 53332555816989) (lf 136905775456473))) (node (node (node (lf 1679517) (lf 3277077) (lf 1679517) (lf 1679517)) (node (lf 128655344124075) (lf 16107503656) (lf 128655344124075) (lf 128655344124075)) (lf 127008023109831) (lf 1603340847951945796)) (node (node (lf 7822230220957683957892) (lf 3211591) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101716973740197) (lf 139652339056726) (lf 101716973740197) (lf 101716973740197)) (lf 8707854109071898132676) (lf 136904835899561)) (node (node (lf 6241361941) (lf 3359103) (lf 6241361941) (lf 6241361941)) (lf 1548349) (lf 188022327394326) (lf 140203907735759)) (node (node (lf 88255274378863047984037892) (lf 15704580202) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12953559225) (lf 15101305045) (lf 1810621)))) (node (node (node (node (lf 1597573) (lf 17114734785) (lf 1597573) (lf 1597573)) (node (lf 95668787273862) (lf 14228267092) (lf 95668787273862) (lf 95668787273862)) (lf 55531042021443) (lf 123710025195735)) (node (node (lf 1187857) (lf 3359011) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 119859250413626) (lf 1433647) (lf 1433647)) (lf 119310502125705) (lf 61029808136231)) (node (node (lf 1253401) (lf 3391835) (lf 1253401) (lf 1253401)) (node (lf 4362543145) (lf 16108011622) (lf 4362543145) (lf 4362543145)) (lf 53331750412365) (lf 131407411962027)) (node (node (lf 6375858207) (lf 14227767301) (lf 6375858207) (lf 6375858207)) (lf 12953559221) (lf 123709622493337) (lf 16175177905))) (node (node (node (lf 188423) (lf 3350935) (lf 188423) (lf 188423)) (node (lf 128104447402149) (lf 16644186232) (lf 128104447402149) (lf 128104447402149)) (lf 125908377247941) (lf 9371954918370892693662)) (node (node (lf 14161191059) (lf 3391797) (lf 14161191059) (lf 14161191059)) (node (lf 16040452263) (lf 16107700288) (lf 16040452263) (lf 16040452263)) (lf 129206509478091) (lf 9076843046387410583718)) (node (node (lf 6789122479188201341064) (lf 3539301) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288703145) (lf 14295916691) (lf 15906726117)) (node (node (lf 35736342732825) (lf 16643981317) (lf 35736342732825) (lf 35736342732825)) (lf 8523341883) (lf 121510733439131) (lf 17114783959))) (node (node (node (lf 237585) (lf 3293453) (lf 237585) (lf 237585)) (node (lf 8560118009301034107016) (lf 139648178307096) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 98530627489893313900199942) (lf 15101321377)) (node (node (lf 83418980732527781374738436) (lf 3375425) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8855301943827497287824) (lf 126458065109076) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 7315497029) (lf 128108608659657)) (node (node (lf 102815008776339) (lf 3408249) (lf 102815008776339) (lf 102815008776339)) (lf 103916399648939) (lf 121510599237781) (lf 61030076833839)) (node (node (lf 1306066984232058915) (lf 13422878792) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 35738356260913) (lf 53332555767837) (lf 16711884985))) (node (node (node (lf 385041) (lf 3227927) (lf 385041) (lf 385041)) (node (lf 4094042157) (lf 105565196386356) (lf 4094042157) (lf 4094042157)) (lf 8486466157489704943750) (lf 13134568226422339960868)) (node (node (lf 2080579607) (lf 3457353) (lf 2080579607) (lf 2080579607)) (node (lf 103915996881045) (lf 128657491050586) (lf 103915996881045) (lf 103915996881045)) (lf 7449747535) (lf 136904835670185)) (node (node (lf 10537361557) (lf 1105925) (lf 10537361557) (lf 10537361557)) (lf 33539064504349) (lf 122609976533143) (lf 140203773485263)) (node (node (lf 125906229502117) (lf 16644104312) (lf 125906229502117) (lf 125906229502117)) (lf 7121298999747529801888) (lf 1826911) (lf 8523735103)))) (node (node (node (node (lf 106662426886276) (lf 1974497) (lf 106662426886276) (lf 106662426886276)) (node (lf 1384489) (lf 14630920282) (lf 1384489) (lf 1384489)) (lf 55531042086981) (lf 140202833862871)) (node (node (lf 663569) (lf 3227941) (lf 663569) (lf 663569)) (node (lf 7449485359) (lf 128655343566906) (lf 7449485359) (lf 7449485359)) (lf 119310502109321) (lf 13208364209916567142438)) (node (node (lf 10330428896601853558792) (lf 3318163) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8120639529) (lf 136355146301546) (lf 8120639529) (lf 8120639529)) (lf 12396644407632502292496) (lf 1071986469458690218)) (node (node (lf 14966595743) (lf 14630469637) (lf 14966595743) (lf 14966595743)) (lf 12685058205) (lf 123709622395033) (lf 8892402629997261095088))) (node (node (node (lf 1237127) (lf 3514795) (lf 1237127) (lf 1237127)) (node (lf 101716705222821) (lf 98966247473176) (lf 101716705222821) (lf 101716705222821)) (lf 8412670172895966150788) (lf 53332690051105)) (node (node (lf 14161240211) (lf 3522869) (lf 14161240211) (lf 14161240211)) (node (lf 35737416622121) (lf 117661166649416) (lf 35737416622121) (lf 35737416622121)) (lf 120410416439491) (lf 66527500755045)) (node (node (lf 7969822190145161576584) (lf 3539303) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614280857) (lf 14698569923) (lf 15906726061)) (node (node (lf 87045020344130017658339344) (lf 1187847) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115691405471) (lf 999920078253867210) (lf 25233924200))) (node (node (node (lf 9887797121271134814212) (lf 3244303) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994736874783114616866) (lf 109962437656616) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 118210990497987) (lf 15772459235)) (node (node (lf 117108525670547) (lf 3522881) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550824083) (lf 139652204838996) (lf 12550824083) (lf 12550824083)) (lf 14832738507) (lf 132506789404841)) (node (node (lf 837756402579759250) (lf 3506553) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015911276699) (lf 990910679573217428) (lf 13503584176538449985582)) (node (node (lf 29140078338083) (lf 14362402902) (lf 29140078338083) (lf 29140078338083)) (lf 11806208975238779568176) (lf 123709890977997) (lf 1040475))) (node (node (node (lf 647215) (lf 3424537) (lf 647215) (lf 647215)) (node (lf 7315365933) (lf 119858847760436) (lf 7315365933) (lf 7315365933)) (lf 44535120437257) (lf 130307497681093)) (node (node (lf 47830836371475) (lf 3342673) (lf 47830836371475) (lf 47830836371475)) (node (lf 846776247694688404) (lf 125359358771296) (lf 846776247694688404) (lf 846776247694688404)) (lf 14027448523) (lf 9150634525732254580904)) (node (node (lf 12684894365) (lf 1187973) (lf 12684894365) (lf 12684894365)) (lf 11658617006051033448476) (lf 9076770979996205891734) (lf 9372026984762366017742)) (node (node (lf 1026919682631049348) (lf 10201735192) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 13356277955) (lf 53332690034719) (lf 17114783983)))) (node (node (node (node (lf 303109) (lf 16712081601) (lf 303109) (lf 303109)) (node (lf 26940786647049) (lf 15302008932) (lf 26940786647049) (lf 26940786647049)) (lf 117111478853827) (lf 140202699612367)) (node (node (lf 1712273) (lf 3457321) (lf 1712273) (lf 1712273)) (node (lf 11879702699) (lf 109964048269376) (lf 11879702699) (lf 11879702699)) (lf 7969930299079227113608) (lf 135805726957799)) (node (node (lf 119307280507029) (lf 3440993) (lf 119307280507029) (lf 119307280507029)) (node (lf 66524816023605) (lf 139654620758136) (lf 66524816023605) (lf 66524816023605)) (lf 132505178579145) (lf 1941613)) (node (node (lf 12819095703) (lf 15301640197) (lf 12819095703) (lf 12819095703)) (lf 35738356244527) (lf 9150593986187843141784) (lf 1859795))) (node (node (node (lf 40134926082057) (lf 3211529) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521225897) (lf 116558433779736) (lf 128105521225897) (lf 128105521225897)) (lf 56629748359235) (lf 12986944728738600452128)) (node (node (lf 46730922074131) (lf 3473719) (lf 46730922074131) (lf 46730922074131)) (node (lf 106114751783085) (lf 126457259802696) (lf 106114751783085) (lf 106114751783085)) (lf 981897982156300482) (lf 66527500754985)) (node (node (lf 10404368998033204142098) (lf 3342701) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1116998273120764056) (lf 186923151433796) (lf 16175177933)) (node (node (lf 123705863938201) (lf 11274616839) (lf 123705863938201) (lf 123705863938201)) (lf 140200551866543) (lf 999919527894007962) (lf 206716307046456))) (node (node (node (lf 1286277) (lf 3522835) (lf 1286277) (lf 1286277)) (node (lf 129205167055019) (lf 123156577386536) (lf 129205167055019) (lf 129205167055019)) (lf 127008023060679) (lf 15772442819)) (node (node (lf 117110136316053) (lf 3178821) (lf 117110136316053) (lf 117110136316053)) (node (lf 1387141674337476644) (lf 126458199326806) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 15906513101) (lf 136905372803301)) (node (node (lf 1286173) (lf 3219847) (lf 1286173) (lf 1286173)) (lf 855787295844221082) (lf 1761367) (lf 132507192090799)) (node (node (lf 55528357437477) (lf 15301927012) (lf 55528357437477) (lf 55528357437477)) (lf 12953575613) (lf 14832853205) (lf 745531))) (node (node (node (lf 1695889) (lf 3195163) (lf 1695889) (lf 1695889)) (node (lf 15906218155) (lf 128654940913716) (lf 15906218155) (lf 15906218155)) (lf 12101532530700077023240) (lf 130307497435301)) (node (node (lf 87421443301523) (lf 3473749) (lf 87421443301523) (lf 87421443301523)) (node (lf 170428463513622) (lf 136354475212896) (lf 170428463513622) (lf 170428463513622)) (lf 13893198023) (lf 7449960523)) (node (node (lf 14832607389) (lf 11275378728) (lf 14832607389) (lf 14832607389)) (lf 12953559227) (lf 119311441764553) (lf 9372026984762097385646)) (node (node (lf 3154452519) (lf 12080783412) (lf 3154452519) (lf 3154452519)) (lf 13624729795) (lf 69825498701903) (lf 17114718399))))) (node (node (node (node (node (lf 548899) (lf 2089185) (lf 548899) (lf 548899)) (node (lf 6912598055) (lf 13422362641) (lf 6912598055) (lf 6912598055)) (lf 1613893) (lf 69825364418591)) (node (node (lf 1695903) (lf 3178785) (lf 1695903) (lf 1695903)) (node (lf 15906218149) (lf 109963645616186) (lf 15906218149) (lf 15906218149)) (lf 119311039013063) (lf 1062977070777794724)) (node (node (lf 963853893275631750) (lf 3473751) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3825639465) (lf 136354743648356) (lf 3825639465) (lf 3825639465)) (lf 16040845519) (lf 130307900334251)) (node (node (lf 6375612447) (lf 12885426181) (lf 6375612447) (lf 6375612447)) (lf 12685107357) (lf 119311441666201) (lf 16175194289))) (node (node (node (lf 1613957) (lf 3219847) (lf 1613957) (lf 1613957)) (node (lf 97318121824421) (lf 1966097) (lf 97318121824421) (lf 97318121824421)) (lf 117111747322053) (lf 8265145767599913156766)) (node (node (lf 10134659219) (lf 3244337) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 125357211287616) (lf 12819226795) (lf 12819226795)) (lf 1663051) (lf 9076870068535266394310)) (node (node (lf 101715094446217) (lf 3424613) (lf 101715094446217) (lf 101715094446217)) (lf 66524816023593) (lf 14430150867) (lf 16175177963)) (node (node (lf 35736342749209) (lf 15704563818) (lf 35736342749209) (lf 35736342749209)) (lf 8523358271) (lf 122610379350219) (lf 16712130791))) (node (node (node (lf 6198790635083801870468) (lf 3195149) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560081976655523119240) (lf 128653061865496) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56630151012419) (lf 123710025212121)) (node (node (lf 46732801155093) (lf 3277117) (lf 46732801155093) (lf 46732801155093)) (node (lf 132504104607913) (lf 119860995244116) (lf 132504104607913) (lf 132504104607913)) (lf 6241787981) (lf 66527500509225)) (node (node (lf 102814874558611) (lf 3482023) (lf 102814874558611) (lf 102814874558611)) (lf 105016045559987) (lf 121510330785989) (lf 1957999)) (node (node (lf 8265006124671490523280) (lf 12483354682) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1144019871287591070) (lf 51133398294605) (lf 136905775325369))) (node (node (node (lf 1679533) (lf 3326229) (lf 1679533) (lf 1679533)) (node (lf 1417261) (lf 136350717116456) (lf 1417261) (lf 1417261)) (lf 7896134315035445444742) (lf 1603340847951945764)) (node (node (lf 7822230220957885309060) (lf 3227975) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101716973740181) (lf 123159932829786) (lf 101716973740181) (lf 101716973740181)) (lf 1695823) (lf 128108474212521)) (node (node (lf 6241624093) (lf 3383707) (lf 6241624093) (lf 6241624093)) (lf 35738222026805) (lf 1540282755446259734) (lf 140203773485287)) (node (node (lf 99517413531813) (lf 1966087) (lf 99517413531813) (lf 99517413531813)) (lf 12953559201) (lf 14832804045) (lf 15839494332)))) (node (node (node (node (lf 1204359) (lf 2040049) (lf 1204359) (lf 1204359)) (node (lf 1035923583082487942) (lf 14362001425) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 46734412161093) (lf 123710025195727)) (node (node (lf 139273) (lf 3391779) (lf 139273) (lf 139273)) (node (lf 3288719403) (lf 123157785346106) (lf 3288719403) (lf 3288719403)) (lf 128106595147913) (lf 1612349146718330950)) (node (node (lf 18143619768341) (lf 3277149) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362543129) (lf 136354877866086) (lf 4362543129) (lf 4362543129)) (lf 53331750412361) (lf 131407411765419)) (node (node (lf 10805829787) (lf 14228168788) (lf 10805829787) (lf 10805829787)) (lf 12953559213) (lf 136903762026697) (lf 16175145169))) (node (node (node (lf 319495) (lf 3416479) (lf 319495) (lf 319495)) (node (lf 97318121824393) (lf 17046683665) (lf 97318121824393) (lf 97318121824393)) (lf 7822338331541218279556) (lf 9371950412022486253726)) (node (node (lf 10403111059) (lf 3424565) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 136352327729216) (lf 16040583343) (lf 16040583343)) (lf 120410282221763) (lf 9076870068535266164902)) (node (node (lf 7969714099905612644488) (lf 3359079) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288703129) (lf 14698602707) (lf 130307900350669)) (node (node (lf 53328528777241) (lf 16644087928) (lf 53328528777241) (lf 53328528777241)) (lf 8523341871) (lf 121510733373595) (lf 16577781975))) (node (node (node (lf 368657) (lf 3326221) (lf 368657) (lf 368657)) (node (lf 1400875) (lf 98967321215016) (lf 1400875) (lf 1400875)) (lf 98531217785703672605851654) (lf 15101272225)) (node (node (lf 99516071190675) (lf 3408193) (lf 99516071190675) (lf 99516071190675)) (node (lf 8855301943827363070096) (lf 128657088397396) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 7315628109) (lf 128108608659625)) (node (node (lf 120407194820755) (lf 3424633) (lf 120407194820755) (lf 120407194820755)) (lf 103916399648923) (lf 121510330671253) (lf 69826438291535)) (node (node (lf 1351717) (lf 14227767303) (lf 1351717) (lf 1351717)) (lf 35738356260897) (lf 12839366271999406604316) (lf 136904835801273))) (node (node (node (lf 647185) (lf 3277079) (lf 647185) (lf 647185)) (node (lf 7315267629) (lf 109963242962996) (lf 7315267629) (lf 7315267629)) (lf 1646665) (lf 130307766132963)) (node (node (lf 47830836387863) (lf 3162443) (lf 47830836387863) (lf 47830836387863)) (node (lf 846777897163571364) (lf 16107913306) (lf 846777897163571364) (lf 846777897163571364)) (lf 6375989319) (lf 9150666052579048063176)) (node (node (lf 12684861595) (lf 1089543) (lf 12684861595) (lf 12684861595)) (lf 35738221977645) (lf 9076798002144061571270) (lf 140203773485231)) (node (node (lf 810742502202318980) (lf 17046683655) (lf 810742502202318980) (lf 810742502202318980)) (lf 1597507) (lf 53332690034775) (lf 8523604031)))) (node (node (node (node (lf 1089541) (lf 1974465) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 15033171985) (lf 26940786663461) (lf 26940786663461)) (lf 97926090784102505085681668) (lf 122610245099727)) (node (node (lf 1187977) (lf 3162407) (lf 1187977) (lf 1187977)) (node (lf 4228243495) (lf 16107651130) (lf 4228243495) (lf 4228243495)) (lf 128106595131529) (lf 131407277777123)) (node (node (lf 10330428900450345598984) (lf 3342687) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8120639513) (lf 139653681234026) (lf 8120639513) (lf 8120639513)) (lf 114912858317001) (lf 1071986469458493610)) (node (node (lf 10671579287) (lf 14630821978) (lf 10671579287) (lf 10671579287)) (lf 7084401006900703232156) (lf 136903761928345) (lf 2023651))) (node (node (node (lf 1368199) (lf 3547567) (lf 1368199) (lf 1368199)) (node (lf 128104984289445) (lf 102264782405656) (lf 128104984289445) (lf 128104984289445)) (lf 8412670172896167501956) (lf 53332689952801)) (node (node (lf 7748434236364146507923) (lf 3359031) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416605737) (lf 119860189937736) (lf 35737416605737) (lf 35737416605737)) (lf 129206509461699) (lf 57731273498697)) (node (node (lf 7969822190145161560200) (lf 3178861) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288604825) (lf 14698569875) (lf 16175177957)) (node (node (lf 87046200935750735069642768) (lf 1105937) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 140200686117051) (lf 999920078253867162) (lf 206716307046456))) (node (node (node (lf 1286289) (lf 3260687) (lf 1286289) (lf 1286289)) (node (lf 102816082665643) (lf 116559507521576) (lf 102816082665643) (lf 102816082665643)) (lf 127007083520195) (lf 15369789635)) (node (node (lf 117110136283283) (lf 3547567) (lf 117110136283283) (lf 117110136283283)) (node (lf 102266662445202) (lf 119861129461846) (lf 102266662445202) (lf 102266662445202)) (lf 15906480331) (lf 136904835915977)) (node (node (lf 981871590655615122) (lf 3539321) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015911211163) (lf 972894631594852500) (lf 132507192090855)) (node (node (lf 55528357404707) (lf 14630838362) (lf 55528357404707) (lf 55528357404707)) (lf 11806208975238779568160) (lf 15101305051) (lf 1040443))) (node (node (node (lf 9961593105864873607174) (lf 3490073) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879686315) (lf 123157382692916) (lf 11879686315) (lf 11879686315)) (lf 12101532530700077023300) (lf 125909316706469)) (node (node (lf 5838659603) (lf 3375445) (lf 5838659603) (lf 5838659603)) (node (lf 846777897163456660) (lf 126458870415456) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027448519) (lf 9150666052579047833768)) (node (node (lf 14832378013) (lf 10200743941) (lf 14832378013) (lf 14832378013)) (lf 106115557187765) (lf 9076798002144061472918) (lf 9372026984762366017710)) (node (node (lf 1368103) (lf 11274616849) (lf 1368103) (lf 1368103)) (lf 13624713411) (lf 53332690001999) (lf 17114783967)))) (node (node (node (node (lf 565253) (lf 1144050660901912768) (lf 565253) (lf 565253)) (node (lf 89464347826477860678582308) (lf 15435874321) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 125907571876035) (lf 140202699612319)) (node (node (lf 1204243) (lf 3522857) (lf 1204243) (lf 1204243)) (node (lf 11879702695) (lf 116561118134336) (lf 11879702695) (lf 11879702695)) (lf 8560226109437932765320) (lf 131407277777095)) (node (node (lf 119307817394327) (lf 3490145) (lf 119307817394327) (lf 119307817394327)) (lf 31339638497305) (lf 8265082710607389065360) (lf 59930565189709)) (node (node (lf 14966579351) (lf 15301910628) (lf 14966579351) (lf 14966579351)) (lf 35738356244511) (lf 9150593986187708924056) (lf 1859763))) (node (node (node (lf 79790579942186610048679940) (lf 3227913) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104984289417) (lf 119856968712216) (lf 128104984289417) (lf 128104984289417)) (lf 47834058006599) (lf 1585320401457348640)) (node (node (lf 46731190509587) (lf 3506487) (lf 46731190509587) (lf 46731190509587)) (node (lf 106114751783081) (lf 128656283091016) (lf 106114751783081) (lf 106114751783081)) (lf 1053955576194228418) (lf 57731273269289)) (node (node (lf 10404369013426501156891) (lf 3211631) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1116998273120665752) (lf 186923151433748) (lf 16175177901)) (node (node (lf 123708011454617) (lf 11275395112) (lf 123708011454617) (lf 123708011454617)) (lf 140200551866527) (lf 1810525) (lf 16712130793))) (node (node (node (lf 1417349) (lf 3178773) (lf 1417349) (lf 1417349)) (node (lf 102266259734699) (lf 125355600674856) (lf 102266259734699) (lf 102266259734699)) (lf 118211393151171) (lf 1053968771944571074)) (node (node (lf 117110136348821) (lf 3195205) (lf 117110136348821) (lf 117110136348821)) (node (lf 1387141674337476628) (lf 128657222615126) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 14832738501) (lf 132506789388489)) (node (node (lf 2214830101) (lf 3277179) (lf 2214830101) (lf 2214830101)) (lf 855787295844155546) (lf 52232641372183) (lf 140203907735783)) (node (node (lf 55528894308389) (lf 15435874311) (lf 55528894308389) (lf 55528894308389)) (lf 12953575609) (lf 121510733455517) (lf 1702429935492874298))) (node (node (node (lf 1302663) (lf 3244315) (lf 1302663) (lf 1302663)) (node (lf 11879686309) (lf 16107601972) (lf 11879686309) (lf 11879686309)) (lf 12101532530700077006856) (lf 1062977070778040516)) (node (node (lf 118207768879251) (lf 3490133) (lf 118207768879251) (lf 118207768879251)) (node (lf 170428060712982) (lf 139653010145376) (lf 170428060712982) (lf 170428060712982)) (lf 14966972619) (lf 7449960491)) (node (node (lf 8117414157133615939732) (lf 12080021509) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399665325) (lf 136903762043093) (lf 9372022478413690945710)) (node (node (lf 56628003282983) (lf 12482723857) (lf 56628003282983) (lf 56628003282983)) (lf 14161600707) (lf 69825498701855) (lf 17114587327))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 2089153) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88859811084653856798556166) (lf 13422960712) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 55530236715075) (lf 105785658228184424664121374)) (node (node (lf 1695919) (lf 3211553) (lf 1695919) (lf 1695919)) (node (lf 15906349229) (lf 116560715481146) (lf 15906349229) (lf 15906349229)) (lf 128107132035271) (lf 1892455)) (node (node (lf 963857191877664902) (lf 3490135) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 3825639449) (lf 139653278580836) (lf 3825639449) (lf 3825639449)) (lf 8781650092566125297862) (lf 130307900137643)) (node (node (lf 4228112407) (lf 12885991488) (lf 4228112407) (lf 4228112407)) (lf 106115557138605) (lf 136903762043033) (lf 16175177961))) (node (node (node (lf 1105927) (lf 3227907) (lf 1105927) (lf 1105927)) (node (lf 101716168335525) (lf 1966225) (lf 101716168335525) (lf 101716168335525)) (lf 125907840344261) (lf 9371954918371161194654)) (node (node (lf 10403094675) (lf 3309873) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 126456722931776) (lf 16040452267) (lf 16040452267)) (lf 12175328519692063703115) (lf 9076870068535266394278)) (node (node (lf 119307280490633) (lf 3457381) (lf 119307280490633) (lf 119307280490633)) (lf 66524816023577) (lf 14698586323) (lf 132507057873101)) (node (node (lf 53328528793625) (lf 1966085) (lf 53328528793625) (lf 53328528793625)) (lf 69823350956079) (lf 122610379350171) (lf 16712130775))) (node (node (node (lf 7379382255801213173892) (lf 3244301) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118005452542083208) (lf 16107372568) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56630687883331) (lf 15101321437)) (node (node (lf 46732801187861) (lf 3309885) (lf 46732801187861) (lf 46732801187861)) (node (lf 7084346957107568115856) (lf 123159530176596) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 7315529805) (lf 132506789404901)) (node (node (lf 120407060603027) (lf 3252619) (lf 120407060603027) (lf 120407060603027)) (lf 105016045559979) (lf 117112149942421) (lf 69826438324327)) (node (node (lf 2617548835) (lf 12885426183) (lf 2617548835) (lf 2617548835)) (lf 1144019321196232862) (lf 51133398294557) (lf 16712016089))) (node (node (node (lf 918828892453732484) (lf 3162391) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3288703019) (lf 139649252048936) (lf 3288703019) (lf 3288703019)) (lf 8486430125394151096454) (lf 1603338648727093284)) (node (node (lf 1237015) (lf 3260743) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 125358956118106) (lf 99517816152213) (lf 99517816152213)) (lf 5436465223) (lf 136905372803273)) (node (node (lf 85837127663781805736280084) (lf 3441023) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738222026797) (lf 122610110881991) (lf 131407411994831)) (node (node (lf 125905692598437) (lf 1966215) (lf 125905692598437) (lf 125905692598437)) (lf 12953526449) (lf 14832803997) (lf 2089087)))) (node (node (node (node (lf 1597575) (lf 2040033) (lf 1597575) (lf 1597575)) (node (lf 126455112851590) (lf 14362484822) (lf 126455112851590) (lf 126455112851590)) (lf 55530505183301) (lf 140202833862875)) (node (node (lf 270353) (lf 3522851) (lf 270353) (lf 270353)) (node (lf 3288719399) (lf 125356808634426) (lf 3288719399) (lf 3288719399)) (lf 128107132035269) (lf 1612349146718330918)) (node (node (lf 18143619768329) (lf 3342685) (lf 18143619768329) (lf 18143619768329)) (node (lf 8120705081) (lf 139653412798566) (lf 8120705081) (lf 8120705081)) (lf 53331750395977) (lf 129207851638955)) (node (node (lf 10805829783) (lf 14362001413) (lf 10805829783) (lf 10805829783)) (lf 12953559197) (lf 119311307448473) (lf 16175145137))) (node (node (node (lf 581639) (lf 3449251) (lf 581639) (lf 581639)) (node (lf 101716168335497) (lf 17046839422) (lf 101716168335497) (lf 101716168335497)) (lf 8412634141899923931268) (lf 1843297)) (node (node (lf 12013723795) (lf 3473717) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959783715651750) (lf 139650862661696) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129206375243971) (lf 9076870067985174806694)) (node (node (lf 7969822190145161576596) (lf 3424615) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101716973658265) (lf 14430134467) (lf 130307900350637)) (node (node (lf 53330676293661) (lf 17046683653) (lf 53330676293661) (lf 53330676293661)) (lf 8523341855) (lf 122610245001371) (lf 1144050661371723990))) (node (node (node (lf 630801) (lf 3162383) (lf 630801) (lf 630801)) (node (lf 25841543503907) (lf 102265856147496) (lf 25841543503907) (lf 25841543503907)) (lf 98531217821735768159698950) (lf 8302034753247350751392)) (node (node (lf 117108257235091) (lf 3440961) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550840499) (lf 16107864148) (lf 12550840499) (lf 12550840499)) (lf 14027432139) (lf 136905372803303)) (node (node (lf 120409073901723) (lf 3449251) (lf 120409073901723) (lf 120409073901723)) (lf 103916399583387) (lf 990910679573217476) (lf 69826438291503)) (node (node (lf 29139809902627) (lf 14228185172) (lf 29139809902627) (lf 29139809902627)) (lf 35738356162593) (lf 12839352759550854397980) (lf 1121531562716496056))) (node (node (node (lf 385055) (lf 3375385) (lf 385055) (lf 385055)) (node (lf 4094009381) (lf 116560312827956) (lf 4094009381) (lf 4094009381)) (lf 40136939708425) (lf 128108474425541)) (node (node (lf 5838675991) (lf 3178833) (lf 5838675991) (lf 5838675991)) (node (lf 846777897163571348) (lf 136354072559706) (lf 846777897163571348) (lf 846777897163571348)) (lf 7449731143) (lf 9150666052579048063144)) (node (node (lf 14832345243) (lf 1187845) (lf 14832345243) (lf 14832345243)) (lf 35738221977629) (lf 8191327264458147414166) (lf 140203773452495)) (node (node (lf 1026915284316102788) (lf 17046757502) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 4765294659) (lf 53332690034767) (lf 69826438225983)))) (node (node (node (node (lf 73733) (lf 1843393) (lf 73733) (lf 73733)) (node (lf 26940786663433) (lf 15033573472) (lf 26940786663433) (lf 26940786663433)) (lf 97926681079912863791333380) (lf 140202699612375)) (node (node (lf 1319057) (lf 3211559) (lf 1319057) (lf 1319057)) (node (lf 7449468967) (lf 136351925076026) (lf 7449468967) (lf 7449468967)) (lf 128107668971721) (lf 128108608643271)) (node (node (lf 10330428900450345582600) (lf 3375457) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 35737953542185) (lf 16644964472) (lf 35737953542185) (lf 35737953542185)) (lf 132505178595529) (lf 1062978719843958954)) (node (node (lf 12819095707) (lf 15033171973) (lf 12819095707) (lf 12819095707)) (lf 1564735) (lf 9150593986187843240136) (lf 2023635))) (node (node (node (lf 1630343) (lf 3383707) (lf 1630343) (lf 1630343)) (node (lf 101716168319113) (lf 105563317338136) (lf 101716168319113) (lf 101716168319113)) (lf 1630279) (lf 53332555735073)) (node (node (lf 1220629) (lf 3408183) (lf 1220629) (lf 1220629)) (node (lf 11215841098488869093392) (lf 123158724870216) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 129207314800843) (lf 57731273498665)) (node (node (lf 1269787) (lf 3195245) (lf 1269787) (lf 1269787)) (lf 136901614182553) (lf 1744981) (lf 132507057823949)) (node (node (lf 106113677910169) (lf 1187975) (lf 106113677910169) (lf 106113677910169)) (lf 140200686117039) (lf 999920078253801626) (lf 25233924152))) (node (node (node (lf 1417361) (lf 3293455) (lf 1417361) (lf 1417361)) (node (lf 129204361732267) (lf 117659019165736) (lf 129204361732267) (lf 129204361732267)) (lf 118211393167559) (lf 15772475619)) (node (node (lf 99516339658901) (lf 3391811) (lf 99516339658901) (lf 99516339658901)) (node (lf 1482805) (lf 123159664394326) (lf 1482805) (lf 1482805)) (lf 14027432133) (lf 136904835915945)) (node (node (lf 981886983818403986) (lf 3187075) (lf 981886983818403986) (lf 981886983818403986)) (lf 102816351084699) (lf 990909030104334484) (lf 140203907735787)) (node (node (lf 55528894275619) (lf 15033491552) (lf 55528894275619) (lf 55528894275619)) (lf 11806208975238511067168) (lf 123709890977949) (lf 876635))) (node (node (node (lf 1302673) (lf 3522841) (lf 1302673) (lf 1302673)) (node (lf 11611234469) (lf 125356405981236) (lf 11611234469) (lf 11611234469)) (lf 12101424440460528091144) (lf 130307766132933)) (node (node (lf 5838725143) (lf 3391829) (lf 5838725143) (lf 5838725143)) (node (lf 4228177943) (lf 128657893703776) (lf 4228177943) (lf 4228177943)) (lf 14966989007) (lf 9150666052578913616040)) (node (node (lf 12684861589) (lf 10201636888) (lf 12684861589) (lf 12684861589)) (lf 106115557187757) (lf 9076798001593970114710) (lf 8855513644349823500462)) (node (node (lf 2751782947) (lf 11275477032) (lf 2751782947) (lf 2751782947)) (lf 14161584323) (lf 69825498701911) (lf 17114783935)))) (node (node (node (node (lf 1122437) (lf 3162371) (lf 1122437) (lf 1122437)) (node (lf 89464347826474012186542088) (lf 15436226662) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 117111747289283) (lf 140202699579599)) (node (node (lf 1543675923) (lf 3162411) (lf 1543675923) (lf 1543675923)) (node (lf 12819243183) (lf 117660629778496) (lf 12819243183) (lf 12819243183)) (lf 8560262138234951729288) (lf 128108608413863)) (node (node (lf 119307280507017) (lf 3514795) (lf 119307280507017) (lf 119307280507017)) (lf 66524279119913) (lf 8855446076609906966672) (lf 59930565189677)) (node (node (lf 14966841503) (lf 15435874309) (lf 14966841503) (lf 14966841503)) (lf 69823350956091) (lf 1794139) (lf 1728691))) (node (node (node (lf 79791760533807327459983364) (lf 3260681) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521160329) (lf 123155503644696) (lf 128105521160329) (lf 128105521160329)) (lf 56630151028807) (lf 12986944728738600452128)) (node (node (lf 46732801122323) (lf 3522871) (lf 46732801122323) (lf 46732801122323)) (node (lf 132503030849705) (lf 16107765832) (lf 132503030849705) (lf 132503030849705)) (lf 1053962173398221003) (lf 66527500738633)) (node (node (lf 87421711769747) (lf 3285391) (lf 87421711769747) (lf 87421711769747)) (lf 1531963) (lf 186922681532436) (lf 15906676941)) (node (node (lf 7084274890716363292816) (lf 12080021511) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 864796144299262110) (lf 53332555817045) (lf 16712130777))) (node (node (node (lf 1679493) (lf 3195157) (lf 1679493) (lf 1679493)) (node (lf 128654538801323) (lf 126455112319016) (lf 128654538801323) (lf 128654538801323)) (lf 127007486173379) (lf 1876069)) (node (node (lf 6641530511650192507012) (lf 3342661) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1387139475112755220) (lf 16107880534) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 15906480325) (lf 132506789388457)) (node (node (lf 6241394717) (lf 3309947) (lf 6241394717) (lf 6241394717)) (lf 846779546229620890) (lf 188022797295686) (lf 132507192058063)) (node (node (lf 55528894341157) (lf 15436144742) (lf 55528894341157) (lf 55528894341157)) (lf 12953575601) (lf 14832853197) (lf 1941725))) (node (node (node (lf 1433735) (lf 3277083) (lf 1433735) (lf 1433735)) (node (lf 12685025453) (lf 136351522422836) (lf 12685025453) (lf 12685025453)) (lf 119310502125765) (lf 1062977070778040484)) (node (node (lf 118208171548823) (lf 3359063) (lf 118208171548823) (lf 118208171548823)) (node (lf 1396149973103722518) (lf 126459138850916) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 16040714443) (lf 131407546245323)) (node (node (lf 1302559) (lf 12080685108) (lf 1302559) (lf 1302559)) (lf 103916399665309) (lf 119311441764505) (lf 16175194349)) (node (node (lf 6912548903) (lf 12483436602) (lf 6912548903) (lf 6912548903)) (lf 15235342531) (lf 52232909938767) (lf 1148553160883421374))))))
set_option maxRecDepth 524288 in
private def p2158521 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x261400e801b0032252c41688ab11ee0b7c29f897d131614945e38c23135d2f1e4b580150faa1f4c3e889811326268c16787a116a203540a880b490eb007400d801910ea1eb43d5899f135e2efc3ea87d30fa2266c4c0899313461edc395894b105a22ac47b82df0a7e25f44c58381132f176c3f248758f6e007400c80171296254c416883311ee21d429f8117131606c45e3899697b3006c00c8bd8984f07a436f86530e4619fa612c73b00cd308e40589a690b30b3c1ba82ec905701d4415885890e303bc4384c178f3a1c4a438c0e7131e305c4384c0782a216ea439c52d180d21c6408898510e2203c4cb48718f4e25ac00e801b0032005c00a81b1022e21c4439882d105e22ac47b891b05be14fc4be898b0a4a15f45ca85730bd618f42de854f0aa60fcc06a8012923323dc4b0891898430fcc23346a38d461e8260fc3810fc930760a8836098371cdc033489d906a227260cc7230f25305e18688111309305600e801b0ccd304e214867c980b1cec6024c1188b61a92607c2a901113036417891a919b302c46648c391860dc2605c9611155302635c87b8980f182c2b8492392c2248a602c73d00cd300e48f887498031e9c5ca4bff884a153a5fec8b5119725944654bfb905e253243cc95710f12fe61b183d497ef25344a788ce97eb067c1e24bf3859e0d6a43dc95b10f52fc625c85b897df0e041ad4bed85d61a0a44dc83111352fae30a84b70b752fa620f854e97cf1d040334be5803a006429f4be38a4a15ca5f0cb9f043d2ede5db889a97bf18642bb4bbf8d662efa5eec2f917672ecc45a4bdb8a4e17442da48b3906a22ca5ecc2df17af22ac416894b0f6d0e361c6806697ab1ee45e9c94b12c222ac16f4bd1906623f2493c53f11f7249c4a288fa979f247c4584bcd92c223da5e5c3310f9d2f265be88ae978f14942bc85710c26182c4d787d313252f164b2896297871a345e0cb9912912efe00e801b0cce2ef65c187b89777185c2bb4bb9887e1a325dbc94512a12ed64b18bb3906e25243db4bb18036006416f4baf88b62e825cfcb9f11352eb621484a29757262c47b853e975311242af84f10d192e9e481894f12cd2e964298ba3928e23922ffc5ff0892157a5d0c5250af615ca5cfc83112a21ee25cec83712921ee25cdc7b917032e044554b9992ca24b25cbc4110ccd2e56292857d0ae12e4e340867f09be1ce40334b918d0219fc26f842c9717140c5c54b8f8ee2140c0444b8d839a0bca5c5c2ad01112e2626a827b00cd2e1e3cf834d0b692e1612a835c968b14ec21b840508052d0e5a18b4515ed2e0e4918b8192c2252a5bfc0f701ea2d6a5afc94512612d6e101820516672ccc0034b57816e14f25a1cb5716852d663d583bd0c421ffa5abcb5f16ae096c12c8a1713ae26643e98b5b15ca12e425b84b116b2004c044806702a20b4c2f08b6986b6067c2da4b6182a216d25afcb5f0f362d845b44b7d9062249a5bdc0ef05f52de6208853a96eb07fc17c4b658ac214f45ba88fe96c326644eb8b5f16b22d825afcb5704b6096450b89d713322d7c5958afd0fa62b940a78151029202245a88b3f00ce1c442ef85050b652d8e270871096bf2d8c2dd8b5e96c32b943e98b6115f92d8e5b28b5704b22d8c57287d315fa2de43fc8b6996d21c425bcc79d0ffa0d6a5b1ca1713ae26642dc8b630bc2019a5b2cb6516852dde3d486570f412dd641b88f496e71a0c33e86e303d92dbe1028b30969b001c0ef8b4c96cb2d5c1a78259142e275c4cc87d315ca0e140338b638bbe16e45acc5350a66004a5abca1713322d645b1879b0f3a0d7c5b28b5715fa1f4c5728385070616e45b6c5df00cd2d5e5b28b5916c61e741af8361142e275c4cc83bd16ae2dc438a4b6596b22d8c3ce835f06c2285c4eb899916b62bf41de83bb011212ac5b64b6396b2285c4eb899916c62bf45b78b570e322dcc1af835d05a62d940094b7393ae285c5b18afd16de2d5c389899916e12dbe5b18afd16b2285c4eb8999077a0d741b082d300262dbc38b8b71870a2cfa5b7ca17133212bc5b6c3850706019a5b1cb59142e275c4cc87d315ca2d8c25c8b5b06be2dae169801296b70e145ad4b638e2e2cfc1c285e106be1e7c2dc4b59942e275c4cc8b6302da2d7c0a7815116a22d9c5ab8afd16b62cfc5ac4b678e261c6414384d500cd2d8e5b1815116bd2d8e4eb899916c62d9c0094b6396c605540b787e516d31c9457c4b6395ca1f4c57e899913ae2d4450b8141167e2d8a5b3ca171332052459f8b5296cb285c4eb84b9096a2b9404487d307762bf25b1c71316c31d5c57c4b5f95ca2d763e98b4296b7285c4cc87d315ca0e0c258806696b3285c4eb89990e2e1c5432d801302a2052c57287d315fa2d5e3b6876b01112146428882580a620944224b55903e001a5a9c65b09721c5a5a8c65b00252d3e0038b4d80a6207c4ab884296970be45a4c949168f259445a4b419682213a5a2c7d116872cac57e4b4192ae23ba59fc7330e62019a59ec4b70c3616ca59dc45b0ad92ce62088ab6966f114459ac4b308052cce03a882312b62142598c85100e92cbe1fc83f50e212cb61878aaa9657200c57c4b2981b61552593caab164b0c3c3db4b2396422c8c189830f03d22942591c30105da2c86184830f14d52c7e58b8b030d662c2a58ec021014e05ac0a9807700cd) (ReplayFast.packedGroup 6 0x247648f891c9a13149459d4cbb8022054465d4d078936281a682c0e705f5340e3cf84b916a60d5c2dd4d018362332c67fc63d1846245a67ec6e913ed33ee0ff82fc99f31ac43dc4cf78ef61c42309cc6b0c2601ec03b85db0bc618a2668c43719a12d4605b8b5099eb03541794cf3867a0bc2674c0db13e5330619c80db06792d462028554917733343d0483183ba1992416c931106222ec17c462d880a126a309c05900aa18b441686130c2e17a2416c62d141617ac02c8055145e33a450b85e90a5a16942d38a27105a33024b1c1dd0ccd20de4a487b2905b20dc35887250b7a26dc4b98781101a20543888a2b14061e745a887b319c6252c4f9882d01fa23dc5ab80b4906f026404a8cef0e8a1d5450f880d102a28ac5018cf112c620dc4a487b30f6e32c435d83010636286c4fb89fb03d2092a678c3a50fe133be04d80990fbe1e4a676c71b0cc52e965d2807499d7031416f4ce9945e18b43058cdd8fa6284a45cc94f117124be4a7892e96cb077416d8bc9172d2d163928a26910b1b1c513482f818a316c3dc46458cae1c4231dc3270f6d18b603d80770c5a1fd403b807b0c8a18942d28a0b141e285c6748cdd0bd616f44db897316ca1e744008a2b0b2e166431d82d1002620bc3db830f100e280a31dc9fb021628ac3ce85eb0b7a025c04a89b712e60c243db882f16d6004c31d80af015204aa417c949129620dc41688ff11ee2d142af463b945627ec18485eb0b7a026c04a807900ae27fc12e87b71292252c31d8837105a23fc49688f70abe14ec21b8405093a1ac43ec8a230e321d143b28a1f1043080c347463b93f611b44d9896f0136025404589491296253441b882d105e23fc47b891b0ac2157c29d853d013e03dc21b83ef080a031c003849d103e208444288ef19d60f240d9863b0986139c2884ceb98da0ce2670ccd70cfd337e21b8c2499ab241c48f88bc96cb337403b807b0c8a18942d385eb0b7a201c5b24ccd802219725b2c7a116ca337a65ec3ff07f212725b2ca031416283c59289b712e625244a58837105a23fc47b85610a7a039c05b80b516a231fa322ca0b141e17ac2de8097012a19145b28ce1197a28ac5018ccd0f6e25244a58837105a23fc47b853d016e04b466589f2999b025c04a8301064e04cc4f94cbd9416283c6708a2b16ca17ac2de8cd513e632f4666894899ab026c04b8095026604b419a8301016e27dc29e88f511ee20dc41688ff1296157c3dc84370d621b1466a4ce9941633845158b650bd616f404b809500f601dc3238a170c56201c5018ce313e604cc096830119cf02dc672cc5b0f6d338e19381b10f6e18f4606cc0d1299338603d80770c8e2004315462d8c5617543164b65941617ac2de807b00ee191c3158b6519bf20045154b65941e039c04d8097012a2d942b080b711fe338441b89fb11ea2524062853b187627cc2028a03026a0cd41808cde99c3039c507809b012e025403b89b70ac223fc41b88f5129214ec2028107026a0c041978cdf8f7227dc35886c50946281a66ec07b00ee016402a85a30c5a20142f44cdb9846252266cc6c50f71335e39a8a2699ab128450348339066241a669c83711fe1582454c8a905b933463a2868c9153308c4544ccf8bb616ca666c83711fe332e077856098731afc61c8b9699930b84663c3630fc9069e0d38640998b30e43324cc397061992660ca2f197f1f445114cbd862a1eda65dc4bd0b752eee3d58bba91a719743d04835906a234a65cc7470d1932de1c082f29037206c5134cb581de27ca659c1ff0d1d32c635987b2995f0c3c3dc4cad8d621eca655c6c106261ee2654c2f9042a0f4a653c40f0cc532960778ca387320bea650ca17193f204c5134c9d8b9614f264dc71b0fc932660ff8690992f1ee45a482fa992b0b44009471d8e3a104c3314c938b7a14ea437c8b512ca21ba648c80d144d323e1d28c78991b1f644ff4c8b86020bf2644c1ab01820442411c95b1045321e0d7885190a201d2642c0ef0ac5320e137826907b1320607782fc98ff289c63eca230fa231e263dc1a907460f5a63cc803145d31de198824a98eb030416e4c73818a14fa638c36507a931be18d836505b531b63748a2698d7200c5134c698db21a92421c84300a5319e40a8a2698cb0c843db4c638f26289a630c0c50a79317e35f84110cc52d564108b5498bb11042af4c5b92a62f4429e4c59905e25343db4beb8a5a2faa476c95711d9315e1fa84d10865315629385b498a702bc081438d871e0e32628c4dd0859313e3d684610d4a1aac3b0820a989b13742194c45988a2c0a625c6b1004600944c486bd0d8626844ce8c498ca21a02623c31d0076045a622cabf0d86298a5b6c5e116d9310e19a81bd026531061c582ee987f11643524be38afe2f8a61ec1ff17c130ee18d87b698732e0c3d94c37928a23aa61ac5ed0c7930ce0fa82f898630a4c1eb4c2f979a252a616c8fd10671ed441989529857195c3524c29979a150a612c83711fe157a5d3cba70abd240e4a789029847259447f487181de21c25e3cc1513352eae3ca81e90dbe19fa4c7c393072230924c2c4410d1921d632987a090e321c44d58315131e039c43889ab10ea26145e3801d00321eb43d5899f135e2efc3ea87d30fa2266c4c0899313461edc395837b12961f9441685db17552f1e3db898f10ea)) (q (ReplayFast.packedGroup 6 0x10d26d7c02303e507be01181ee83e3008c0f841ed804607b26bcc0211af122ae26888aa98af009462b4dad83ca097a6d5c275059136a60d8831907a9369e02181329b4b12dc2d94da38a2a126a6d0c4b70cae1d9c3884d9f860e2dea6cec3f30d55366e5698d998fa22b326cbc043026936564aa87b698231eb4608494f8e0e16e2456c94f1159364e3d687a09b230b4c1ad4d8f8e5a1c44268867c9b1b06641ad4d8b8e4e1ca40334d8984b20d62427c84f00e9361e13d825e9b0b13743414cd58d160be214cc299052e0be2425c0531226212a2b2c0ef060e0bf466a85649b0707d407382fc9047208c0034c17982e0d626c0c291051e0be26bfc25b06b135f61b183589af70d8c05b82dc91bb256c46e4d79814e05ac0714d77808604aa6bac0430b2a04ca6b9c27706b135c666987b2968314445a080749adf1e5c2b74d6d859e0d626b5c6eb0f9d35a63d387ce9acf107433e4d6583d221626b1c815159d34de1698d369ac3114c2b64d5f8c2e1ffa6aec52d0f41356e25a840299a7334c4a44c1b884e19f25b3c36106b205b45b34b958e72306a45dc0b3117523864ab88e091ff018c03087428787066c0cf8b9487830f0c04183c091970c340d88ccb07aa232c47f4d5988ca13d428187929aaf0a9c12f4d558f6e2e0416d4d538bce17940334d518be2338a11bc239046e128a6a7c5f50c82139c2af4d4d80c601941ca4d4b8d661ed45e086909a930bc4176817701c12e465c880250d0135061858d3987320be2677c7db15d5303e01a8c0e979300840128554931f2a1c5bc8a84929b077420888fa928b14942be855291cb0774472883091ef004469844018b6a16dc20084bc909f255c42748e597920b6a455c3f5097922264ce898f14ed093e01080250aad06ce50d824f143e06cc3588a27100633bc5178755197d06ce6488a2b19ba175450f877d0bb6282c2ad809b012a16f469381b3080a10442cc8a07094621163688a2683671df466e85db141632442ea8a17145616f43d98d27129625344a48405082610442058961129e259447b88ab123623fc29e81b30bee207a0d9c0b7140e042c50f89b30136025c04a808b12de157c2b086390c7a10dc073809f09ce060c0ae849d0256113436c830111c623944fb895b128e211442f888900a603240d981d983b224c61b682da849f1df466e85db141632445158a1b1366022c4b785bd0d66093c6588d2712a22524205894512ca24c2127cc911456286c359824f106f23fc4b28836849f1df421b8cdd0bb632442ad85d50b7a28ac50b8d390b2e166450d86b31416026c04a8d41140632c4693894b080a104c4b0849d11ee14f4127881f98d628ba127ca2b143632c44a6894f1236252c4b0888d088e112408585f70ac218e431e809f035206bc513846d1366022c4b786e90a2227dc47788f112ae256c40f884f108a217c003807500a603240fc81d7049e072a6a0ccdd0bb632443be855b0baa16f45158a171a72165c2cc8a1b0d661a1c505809b012e02544038a2f0bee32c46938561129610140738961093a23dc29e80b702560cd440a86ee91f714ec47d86669a73286c50586b31366022c4b78cb11a4e25444a48405081625144b28d07126324c447f8ba90d222dfc2b14d078136025421b84411a0d32564b989b71929306604d80990eaa306247cc94f11f124964a789248efb1df46488a2a9a131c3c2dd4d058af634225d9c3971a0922d63a38cb28efb283c6358a2f144e337403c80770baa176c50b8a0b0efa1e543cc87ad143e33f43db894b129a25244b0894f12ca23dc4b388b5102a280c1e283a50fa2288c39287e305f633742de8bb30e8a1c442d6835b1a571f544ff4bb39366022c4b989b712de1fc43ea85fd0bf614f417c89ff013e0d6c5ad815107da004a3beccdd141e31ac5178a270a5a184c3be856d0aee039c69c8bb319fb0c3c5b5c815140522fe46a88be8efb33746358a270a5a2dac3be4bc3978632c23beca1f086e33742ed8a0b145e01e403d85bd19fa1d143be87251a562054501830f0f6e252c4a88961128a23dc498868d0a761acc2028a1b0ca619f2695ca1f086e1ac46894cfd99ba33bc35887b312a2251449887df0d62287c21b807900ae25cc4db807b0fa2288c695865b0d22119c0ff8cfc9a571e843888713097234aa5b5ccdd0a5a184c03c805712e626dc03d805908c235243d08b6b1a8216ec25e87250eaa09743894d498d2e1a846774d47861e0bea6a2c43701ce15da6a1c70f06c134e61cb8099012e0eac1d289ff14060dec1f581211a71350603b80551a7f02c40a94d3d8e56340a69dc7ad0022118408185769a7301dc4db810318a634de056835a9a6b06c43214cdd99ba289a684c7ad1a1134ce2af868d16be24125cec09b012a26dc03d84a10946106c235492d973a24b266ec80319ba28ba698c2d50f4134be09689f291d7254401d894511d611e2696c6dd144d2eb604d8095175934ae5b5825c9a5304d44f94d278f663496617853a9a471eac2b64d218dba304a68fc5250ad92f3e32881e90d9a1a0247ec8fd179e0b7268ec6bf082230b6616853a9a3703bc1868ccb074a335417d4d198d9a19f268bc2fb16fe0be2429c85300e9345607784410ac5344e5e187b29a231b1c33e4d0f862a27ca686c5ed1995342e0d8863d181a1eea5d9cbb305f5) (q (ReplayFast.packedGroup 6 0x38be2028d269c5b24ec3904e1f86ca387a47ec8fd0a7938ae40a8b189c530234048822285270a4c14b821c9c4b1edc4a58bcd1c49389e4278b311086383420985429c4b213c4298b311086383420488271c4702fc6724409881214ea654c94912aa2d1c41a8ca89bbb0bec14c8ddd01f13886208866a9c3f03146d488cd919a0b7270ec3651c3706a41ea4e1986d6385e06382dc9c2b003c00680349c27194c39786829c2307743608b9b97360b6a707c4fd115537662e28dd89c1b172c2e488249bf317246fc4e0b8b7e2de2704c72100a624ea703ca1d13ba2142702c1f70395380e0ee8b509c031b1455c4b519246302c3338b5105bd37fe0fe81f91665236e42788da9bfb15fc2a74dfb8b8237e628786389bef07343424df58d0219f414281ec99bf337c3db4df3984a252266fccdf129137c606285bf0a7937be2208abe9bdb140c2324deb8ca21b243d286a49bd3332c5254de7899a210a6f2c9410ea1378e049808f0c8137865798ad90bda2b9a509ca13001e003446c4ddf8faa1f6c5784ddd90d6214a6edc5c91bb3104c29d4dd794e617b45384dd59baa0c9418d8a4c9bab294418f8a6a9ba70c4c1848a4c9ba31f543e98a8a9b9f373c6e88ae50c022b5a6e8c5f10bee2b526e7cafd15c617b45784dcd84ae1c526e5c55507e615ca6e4c61f0c42003a6e3c4f70a0212826e2cdb307fe15ca6e1c19902a9370603d80770c5136fe58386c114cd2e565ca806708561a0a6decd8b0e2136ee04384fd1b731c644dc825c9b6f1b443524db58a0213f42014db3806e00cc2b94107833a041a6d8c4f70a4136ae0cc815293ab002c329861313a932665338c99161d34ee31185050c52020c0ce877b0d3a15ca627c5050ef627be041862a8c4f008c01082f08c47189c042862293d7020403e862a93cf1e043c3871093c714a432d87a093bf067408449db8cb21a92023c095008d275e29385530a9e037445581530b7127562938653084612e42ab8711137216e43968b1c93a7196c00949c98aaa05e42a746138c2617644e449c585a227124e7c06302a5272e01b80350d5d27262d285dd1372019a4e2c0d513830bc4177828303dd26f625c840293731c4413d8718936f06c419183d8936b09dc0f6499583b61992472c6b711c925ae32c8c4e92cb14bc69d40139352004a4b0c99112c9257e4c6896092bb261c4af495b933225724acc9ad12b5255e4d88958928f26944ab493f9312251a49bc97f127d247e4bb89369227268448f490b933a244a483c97b1215239e4c1890691b3265447348d792e62362464c97111ad00c600f8030804f25b401341f3802a2322044c02303e5012614d8daa808f007c0244045803e0112020c01f008d00a60468028807b023401e403f811a0102014c029007d00f6014803c808300a4020400f801e0222006c00d0111004e4f3801292cb274c0094961939e004a4afc9c9002525764eb801292b727ac009495993de004a4abc9e30025251e4e58012927f270400949379372004a48fc9df0025244e4ed8012921726f40094907938a004a473c9d5002523664db801291af26d4009407f80fe004a03ec07d002500de01b8012806b00d400940318062004a013c027002523264b580128103020400940338066004a029c8c900a52106464884090cb232443248819192220203ac91300e9212649f8848905324fc4144007927e001a46ac93f11cd20fe49f883e904f251c4134893928e224a435c94710d521864a38860907b251c41e488392b6220a460c95b126d22464ad889090bf256c42f489f92ae227a44ac9571129219e4ab886687e325841f841cb92c2072a447c961121522364b088c0909b2594426485591aa2152051c8d5014521de46a887690af247c42b4167923e059a445c91f120d1f764ae87dc910725643ee485b92be1f721f8c8d707e1215e46c83f0839722340e54855911e072a426c88b0395059e44181668147216c051407590ae01d2424c85500e9014e4268052908f211c02948299092014a003c829000d209e413800696cb1b0c5b24c4f801e313a5bfc02b16fd2d6e0168b5a9ab300dc6ac48bb816222ea417c321105d34ee0078d3a997714d465d4d8f8ca6363a444c7351111322618c8c889aeb0cdc6ba4bef859e2fba418c6b710612f661848bd8971f00dc5c740f9805603e215bc091056d06d604781b48197006406541e1803607820f1c01b03c5081e0168206889700bc225444f805e113a226c02f0899105e00e8416882b007420a403f802e00fa01ec0170079144e04985128a23024c2884041802e0102064c019019107ce13b81f287871e9c1e14dab813236aa6b2c32b1ac930663638c18984300dc6104c51804a3142626c0251899314e0198c52975f1eb45d7452181361482235c03708d5119601b846488d300dc2344467806e119a218c0250861012601880488a47026c291451d8136147228fc09b0a3d037e01080de81c3008407040e38042038a163c099058d0b2e04c82ca859b026416641bf812e06fa0e1c097038501160188044838b025c0e240478062011a5c5c0371715040e0198102820f00cc083410580660412105c035041504260198108885b009421640e580420392164c0990591070604b81c0841f00d41074211806a0842106c035041910ce0128432885f00942174435804a) (ReplayFast.packedGroup 6 0x15962208564922f2d1c48b4f7183ba1b0c5cb4f6f84161aba7a7c02500461ac435d8f4e9edb1cd400943af875e03ac17d44c5881e131423a4f6b99b6158a7b4c02500461b7c3424f678b7a33927b2c02500423d8e2ed8f618a4e155a7afc3711ebb20a44624f5b801600247acc81500253d5e21c8b32979314945e44f55917e0bf27a9c0f70ac13d462bb857b08cd3d3e62489a09e9b0dec1ac4e1d87160bca452c00b00122294009439d873a38727a5c5bd0a793d2626184c50a753d067a083d502be057429e4f4182ca3c960b0853c9e2316142b84f0f86960972750c82503122cc2452c00b00123c844ac805b0042007c40189b1102620544cc89871e921edc4a58949179a2d1c792898d1e223d044ce83a505f6039c7508f4b114a03d404f80e912c214fc6728977082216fc49f88d90b0a3c3c0964f4b900626c4004800b102a261c1d28f491e4225643db8949168e0be40fa87990f3a007c01181f7040625ec4d086d3048a1e143534ea19e822674792898d0016002479089591026266440a89871e921edc4a58c0b179a200c4d88971002a102c29d87d51d42239c45182cf1c1a24c449b48a592da005441388a51d413d063ce802500463d02750cf111e4a002c0048f2112b220544c38f490f6e255441a8949168e252c60588031362017c01187d10faa251c47387251d420b3c3f2899d126e0d8c1d282f905b60f4c0ef82151b020ada788cf25131a002c0048f2112b220544c38f490f6e252c6058bcd0f3a25c44b68025002a008c2de87df0d06267478888e7059e24dc7228ce50a76031c209840b1e96209c423893183be24c27a5c00b00121e7401280230fbe1a0c4ce8f25131a16f47908959102a261c7a487b712962f3429d8411127e200c4d887d1128e0e944a48b4705f207d43cc81f7040625ec4d086e91db13c464018f109e4b002c00488031e493d2600580091e420c3c4ac4f4784b61c4a7a2c6a703ea3d0e1d282f89e831cd43414f3f8a720b7a661c6c119853cf63aa8e3c9e771edc4ac4f2593620094010879f1e4a155a661c31f198526963e889a49e731b04661c1dd19861ed279bc19f03320d7279ac1b107aa233c5fd863a9e671a94798c6ab0ec2082a797c05b0042007c09a813101fe0702457c1dd115e0b7a796c24704960a7416448a9818a22a46654f2b8e4a004a794c1350262063c0e04f278e4a1c42792c5db1e471f4c46c4f218016002478fc80d002531860d88c611e3b246431e4f1b810e0efa78cc7db11b13c5e72281df03ae3c560638f138826102c5a74f118faa26c2787c79f0382063478585b49e1b13f42dc48098016002440480129e17064c0e04f0983be1992397c72f0e5a019a642c0db05dd24261b182f290ef07fc07784410d7a00ec64289051212226c43b88bf044204541e782fe89eb0ff427a846a9e0f111c2248b329e0b0e441c980669e071f5c58a4f01829216e277fc3f308d53bf6557839915313bee1ad827906c13be60c6864e9def2fcc1af82a51b0d3bd60f4867e9de70bec77183a3109d3bc65a18a8c9ddf285c006895a969b075c5a64eed805e20947724eeb865a2162774c7ab0c3e1dbc3ff4ee7832a040a772c4ed03162cc2771c2fb052a0bf2770c0b905b936e63ce8db89dbf1b043da4edd884a3a7276dc00f0065384618f8e109db31d543534ed78ae614046104ed5880a153a769c42b1a213b46049808d08fa2812767c0c518ca3b365c082dc9d971584764ccdb0f6d3b1e05f88269d8b12041f9842e9d87149c2e885529d830fec27d846497cf1cfc5f34ebf9c52077450c4ebd8bc614942a94ebb805e00ac2b14eb980a623ca75bc31f062e2ab2720c5bd198d32a66548e409d6b07e43474eb38a9e3ac61fa8eaf89a210ba756c39f1cb532a63ea8ca91d57203458c4ea9907a211a753c1370b7536163298d851d43194c341867f0f021b74597842c99531f545338b1b063e3a8440a8aaf06ca1edc4a58c0b18de0e646544ea58872157a751c1af02c618f2750c7d516313a7e2148e9d8a4a15ec2a74e9b813e03e274cc57f0aa53a5e29385db0aa53a5626885b89d2719fc34186e108593a4621485549c3f0c6470f4d698b0e35a2747c7111d1b1f7c2d94b3b8b062cea745c36305b93a264088e849d0f25147378c549d0b20345554e739ce616ca741c7230cf93a063418e7f936a1c5a73ec6c70ca21cd433f4e7b86ca36a273cc363193539de01d84789ceb39bc2dc4e73833216e2738c641098a18f2737c16b014e037a736c72b0fc939ae7068b309cd32804733c8151449399621b847a98eb1cac341436b86d631d2731c50d087a11ea730c6bb1cbf07fc5a587b49cbb133c28e4e5b83620f5272cc9fb001a003c49b4e578a4a155272ac1750269394e0c585f51661394635b86669c9f20a44864bd797ae0b72726c09f0ac121c628686408227006400b88710225392e21486849c9310a42a74e478846153a722c0bf0a79390e277855e9c6f213c71b8b309c831f545404e3f8f4a1aba05ec84f16623834672853b0826102c42180bd104538f63688c109c7710446934e3983b602ee4278b311c1a339406180bb1c6f210c2048822988f17dc2b048b19c1a3182457c8b118062f444578c37018a00ec2088b79188e18dc23e4e358ca619fa719c84f1662214c41388431c1a1022718c029043d)))) (q (q (ReplayFast.packedGroup 6 0xc0c16b801f00160024011859512b20ce43db824512921b645e28b471846244c3f882f90d16157a206c40d0b2d20267c3824f12ee3d6c4c3830300b6008400f82fb01ce2024096489187760d6241fc36d05b610e613483d2814702fc051440d9f0e2664005800912b23d6c4c383030f6e255441a8949168e093c4bb82d700b6008400f82fb01ce10e42068213067204ac404c1a303820644227c18d1d5110e61b781af1f15103602f89911eb6261c1818f8713321edc4a48b4705f603d417c85371f1a254c48e8c2312e225b40058015001210341b68f6511b217b46fd855f104a211c21e843916620804413440d80be26447ad898706063e1c4cc87b712922d1c17d80f505f23e344aa883512a230dc4a58c0b049e25c44b682dd07a608646c080cb10ba218c427883f007a398a02fc24f12ee3d6c4c38303001600245fc858712b21edc4aa883500be260c1cc83650faa31c44d881a31011017e0058009049e25dc5fc858712b23d6c4c38f871332113c23b898d06061edc4a58bcd0b0a2624041808500b6009402f80231122065c0cc818d029e23642f485bf0a7610444ce840d074a26c43d587ff1cd61f8440186830d0a194c34a87769cd7229402e83591cda097a206c00b0012093c4bb8bf90b0e25647ad8f87089e03fc23b898d130e0c0c4cc8e2305ae008400f812b0672084c3db894b1816385c4aa883512a624744a48b4712a230dc5e68585131205fc2ad82fb081a0be2448cf5b130e0c0c12789771f0e113c07f8477131a002c0048bf90b0e25644cc87b71296302c70b8955106a254c48e8949168e254461b8bcd0b0a26240bf855b05ae008400f8e6b072e067c1de819105f60be44d8812b06721f4c10988d90a5a16d42de8e23081b22441b6840c9cd73d6c4c388a506b60d8c73583a51f2a26c2735cf5b049e25dc7c3844f08ee26344c38303001600245fc858712b226643db894b18160b7405f82db12aa20d44a48b4702fe156c4b880151d520bec1e981a301f209a44488e0d10d12fe67ad824f12ee3e1c22780ff0106261c02d8021003e002c004812d03463c2c0c8818d17f239ac4d887ff1e7631c479788e69e773d6c73589b10012002c4c38303119e2fec4008f3a9e5f229402e800b00123ddc1b04ea99eb6261c18188a5001600241ea8c7106c63e12735cf5b049e25dc7c3844f01fe0024005805b003e00840968f0b17f23e4c2b84bf9849e25dc22780ff1eb6007c010812d031a06440d189870606229400580090f561e9c4d88959074a1f543db88e712aa0d6c41a8bf89caf15fc72b444f849e25dc0058009089e11dc4af444f9e4239ac7ad89871f2a26c41d28f871332016c0e0855b049e25dc18182d70042007c005800912b2388c67287b7018e252c4a8894912a625545e68c37168e247441a82fb05f22244073836d025a04ac227858506720f444c482130c7a17f42064e6b8012002c7ca89b10fa6236429687d1128e3d6c4c383a51f0e016c0e0824f12ee0c0c010801f1cd63cbc09680e705f622dc45f89231816255479d88a5001600243d383370f4221d44838657133a244c0ee8f3f1ca139ae004800b1eb6261c7ca89b1074a3e1c4cc805b0382093c4bb830305ae25c44b68021003e00542c389590f6e25244aa8bc5168e20d417d80e702560ce475487f10bfa18cc2fd83d507ae0db46c08e6a9d533d6c4c383a5060625245a382f903ea255441a85bd001600243e889471f0e26642ad801f00463e5c75481a907aa0f5c1b182b10fca09143c389a89f2f1d143a689a913421eb432b86d30d4d3aa67ad8987060625245a382991296302c1d28f871332093c4b8896d002a377459880bf1c1a0db416e48d59d5200f223bc57f1791113e3d8855b1f0e266412789771eb6261c18182d712e2008400f80150f6e252c4a8894912a625545e68c0b186e2d1c48e883505f60be41eb80e7035204b4095858506722624109840d000202fc711853f05be172420888471126078a206c97112da005407c886910da3834412883f11aa143c6fc840d081200f44118477040613b42274f95801600247bc48098ab63e1c4cc824f12ee3d6c4c3830312e2008400f800b002a002440482fb01ce04b42c3857f12b226343db894b12aa302c41a82db05ba0f541e9889104d2027c0d48e0d10d203e2404c00b001222fc4aa88091e7522467c389991eb6261c18183d503520f4c2ad824f12ee0b5c010801f00160024073812d0256161c2c2857f067225644c4898d04261edc711894b129203e46058b4710d20b6c17c889104d2071c10c8e3b03c53e4e2968f229f230ab41e24f8f84b60eec1b04f8d86060e8c07b82fa9c2f0dbc70b4219856207d400f80230d620864122897a9f171edc5fbcbf707a9180e301843d0abd3e2666d8c5c98e30c0c1cc8c709f0f002c0048f7e9143228415b4f8586b6239a7c1c021003e00240988135031e04227c0c6d70f9d093e004800b049e26647bfc8130025093e00580091e42256416b8f5b02160cec4c38303003e008c0d88c651292254c4aa8b471846300c41a8f7d05f20f5c0fa82b10482241c10b89a9022e03144af8f65049e23642de8ce30be2200c4d84f7d8012002c7bdcf5b130e0e944d88f799006004a127c00b00123d9412788d90a4a34344c84f7784be3dd63ab8012915f03144574f7383fe) (q (ReplayFast.packedGroup 6 0x5441e88610052032429f86610816087c0fb882688ef3df402f8f5b130e25c44b6801501de069466582ff0ac613b40fb884f1bce38da227c05d1eb6261c00580090b0a160448f81b1133110367be800b0012017402f82fb01d203d44bb858512c1086600580091e42256402f87b712aa20d44a58bcd1efa3d6c7a08986842b002c004810f127e017c7ad89871efa3c844ac87b712aa20d412783d30562252c49189a908ee07d410c815f120e085433242699e42017402d897f1eb6229401080230b1e33ca0afc01f00461ba4122410f80be002c0048f2112b21edc4a589230d7e043c1348ca702bd09a600580091e422564127810f0d7e017c7ad89871efa1edc4aa883507a6252c49182690cc9057e02f8f5b130e3df400580091e4225643db8955106a093c1e9810f08ee0a3c35f83d512a230dc4a5892312e20054206815f104a228c22782b7131a0854710410f80160024790895900be3df43db8949168e0be44b8810f099a005402f8f5b130e3df400580091e4225643db8955106a093c1e9826d07aa057c41288f111461afc4a88c37051e113c15b898d042e104423e84790c6e139c289410f80be3d6c4c38f7d0016002479089590f6e255441a824f07a609b435f83d512922d1c4a88c3700b625fc4528021004611dc206840f098e11f410b897b05e20cbc48f810f05f5103600580091e42256412784770d7e3d6c4c3805f1efa1edc4aa883507aa0f4c4a88c37081a113c4af447780160024790895900be1edc4a48b471efa0be2227c971002a11dc41288a3114a0084011805b12fe0bc4790805d1eb6261c14782b704260cf42c5844f0352266223bc05d1eb6261c0d781ab1332162c4bb444f914a0084011805b12fe0bc47908f5b12e225b400a8843104a213c44388a3056e084c10b833d021611dc0da8e631321103600580091e42256402f8d1c858f2f345bc424f80b625fc4528021004624220c8c64309d21442086c91f01de0bfa02ec00b00123dec02e805f80b625fc45283010c4d017602d897f1eb6261c452802100160024011805f117222fc46789550f6e017202fc00b0012017c4678bfb1e42256402d897f114a0084005800900460bc40868977065e241c3da86c11e9e2672086cf5b0c76261a02fc05b12fe3d6c4c388a50042002c004802300be01764d6805d05e20bcc4cc833306c6396c48f405f8f620bec17c81f501ce016c4bf8f5b130e2294010801f0016002401182f105e60d8c1ea83d303460ac410c812d0f76247c19e894b01de04340d88245179a25844cc8bc9131a0e047a5898300be14b478c405f8016002478c80250046182c439856f0c9e1e543d688130fc2121c34186ec80bb20644d4405b9eb6261c7ca89b1074a064402d805d12d220d4404405d8322093c4bb801f0042017c4c88f5b130e0c0c7ca89b1074a016c17d80e7025a068c7c68f831f0e26642fb897112da002c00a80090fe21f4c14c880911b2233c4688f65115a240c5fd891d131a30ec4d68d4f0c7a0cdc598890703b2383202dc19100ba017c4c88f8713323e544d885f71eb6261c1d2824f12ee016c010801f117a22e444588cf0ac2039c163812c8323017c4c88f8713323e544d885f71eb6261c1d2824f12ee0c0c4b8896d0042007c00a8191081a30ec4d685910b2a26344c4844f116e22f445c8bcd1816222c48e88cf12ce3d042b086031bf220fc3f880e701ee20940958b31034630c2227cf87049e25dc7ad898703223e544d8805d074a0c0c02d8021003e0bec073812b034607040c6844f12d220d4754444f9eb63e1c02d81910042093c4bb801f00be26444c383031f2a26c41d282fb01ce04ac0e0818d034603d417c8f8d1332103461d89ad0b2a262402e85f7114a25c44b6800b002a00243ea87f111ce0a641ad8ea906c6233c456890305b6180c2af81c71ead103602e8f5b130e3e544d883a51f0e093c4bb830300b6008400f894912aa2d1c41a82fb01ce04ac163c1a3089e07020c8c05f13223e1c4cc8f95136217dc7ad8987074a0c0c16b800b00120644163895906721edc4a48bc5168e308c3f882f90fa21d142af840d128e10dc3458bf9134208ec79d42c78322017c4c88f8713323e544d885f71eb6261c1d2824f12ee0c0c012800b0012008c3e285910b2a0cdc3e6898d1312241c62582c705f207fc4d08c49133a10440ee89a50e8a1fc44b389250ccd2696353865713490b1e45e88b91116259c62e855f0fe2268421b87450d59064602f89911f0e26647ca89b10bee3d6c4c383a5049e25dc181800b001207d417c88bd117222fc445896712aa1fc461d87d10e8a26b42af89470f8a0cdc3e684371856083a02ecf5b130e3e544d883a5049e25dc1818021003e002c0048f2f0106066c0c8812b00ba07d410582f9066e22fc6ca895880bb3cbc0c8824f12ee007c010819b0256020c7ad89871f0e017c4c88f9513620e944cc85f70606017400580091cd60b1c19b823b12b21edc4a48bc5168e308c3f882f90abe1f443a2868b086e251c4d08f3b8cae1aa2735cf2f0322093c4bb801f0042066c0968e6b02553cbe7ad8f8700be3e54127897700b6008400f8009038204241e2812d02560a7c1548e6b97f21f2c206c9891eb6261c7ca89b1074a017c7c3840c97f3017c4c88f8713323e544d885f71eb6261c1d2824f12ee) (ReplayFast.packedGroup 6 0x35474b8cdc963b025c04a8b1c973b156c04b809500ee2e7403c807700f6334c30085f71a0e284c2ea8a16973b2e743db46ad8f2a1ab2445cc19197d21162a38a1f108a222c0d98d070ab6026c04a84a1086e2eb4687cdf30f6d318e38d8c629a0f026c04b85eb0bee193c50b4bad812e025403b8b9d86020c544f98b9b826604d405281089117151c50f809b012e02543658bad0942128c5058437080a2e6c480888b179a254c29f87b7016e0c0418a8d289737026c04b80950abe158c2f585f701ce285c32785bd0a762f344a587b7163b0c040998d0e8a8f026c04a8b1d173625246118547173a281c2af84371a5a12825cecc2318b9151e0d985469737156c3d986870136025403d86b10d7239ac5034b1d8bee285c03b807900f6180450980970bd6026c2ea864e8a8f327c50b85f71436327c50b8cb11292308c4a58bcd1246156c3f3807b00ee18ac3598b1d13e63c3c5ce8097012a2e6c62e85611a0e281c073854713052e7676a86671d5e1a1c2ad81dd13ee30942208a0718da2e7258eca1b19622524611894b179a1f9c2ad807700f6285c3158f0f1e0a3c3476a810b1962252c49186b300f201dc03d86630e361f4c509805700b21f9462a8b1d070239ba787c07900ee01ec02c8a0b0abe341c202843318ae14ec1fb85bf0b66284a786c5531e0b01e403b807b0a4e3b6e3e98a129d5f27ec754c0db0aa539ae2508eff0945398e23583ff07f61c4272fc72d08421c442818402871f0e3c4c64d6d870235b2718c949168e0bf407a80ef05f2061c4a88b5f11361a3c22082991e0e213c0e888391c6138865978eae9c2b2a6445a8a929b8b0bc417681771b89379e16782ed06ff0df41bf80669b8b0a1c0334dbd8f2a1c4a6d9c79906b60d840bd827900cd36565cc868c9b170cc419980449a9314946a44d538a6a18640a685b49a9315f42a74d1d89c205ec0334cf3859e3212653c16902a931d62ab867b05e531663698c4b84121a9a618cd05175e06740814c2f81aa03740aa4c2b8a4e3c3462a4919818e2f9c48c853c980b27cc007800d123d2fe618182f897cf06bc2e5863c89eb128c27a849e97c72dd456d4bc987de157a5cdc07900ee01ec293855f0bda284a004c0091e092e560048eda972700245f3472f80121cba5c4c0091c292dce0048b9480ff002403f49eb801227aa5b8c0091b79184e004861280fb002403e4033801200ca040c009010100d6004803496db00246d94037801200da4e5c00913952d9e0048dc4969f00246a94b4d80122d9a59fc0091b1526c60048d48935b0024602438d80120e324d2c00916d926860048b88933b00245c9499180122dca033c00900cd26360048b3e92b700245b848b1818a06c410c8117116220ec01f48d19e2e14f23c4c0090f321e7401a80370062256c38d899d121626844d286ab122623442c689590d66004c658894b124626443c4849c91a3234478f895891a300244c6879f12b626744d48557006a00dc3cc879d134a1aac489890b127e1ad438d807f006232c44a589230cca0734468806101ba24dc4188907048a091c3c583e70591234600488d112b526a626f842e934b26944ad49a18012256c3cf898d0a9e137c4ce842f006e00c44d084a1134b1e1c00949a192b61e24009499d9eda256a4ccc58f01bd26462028662931b1f7c4adc95b0025260e2c7812c92f7134425d497784f23c3a4adc0090f3201f4019803701022054409895d12b625dc3f28803101a0d8c4ab8959074a25ec4c1862b17c6247c4c4c3271e69261e62c88ce93071e7c2da8b8712ff05b40a9497b9e46255a4bbc5db11b2200c3e9895692e7259c1878c5892e3098c144496d84ee09724b4c16f02a9249e1848b9a91a3235c6028012915b195c3d486ae914b0bbc179833103dd22263d686ae90e717dc31c48578826102c5a648198bb6149c3f28d7b0aad20260048035006e1ac435989130f9b195c3aa86a8894f2ea422384a710ad189e30185130526189a3e2c56309da1582289c665132a144a313cdff166208741368824852707f4149868e81db03b42b081850221180e0ed851383a22d3a23bc6dd0025113e0ee82de881b075c16f429581de0442147cc2f0a7d093e062824e84d3195c3b48f46849f10444938f7084330db40ef82e0842b11040afc5ed0abd043e2338576821b142424e405f8362044202ecb55007a10ec23c405b8bda1582012c5b30047141438840218ed6186c3ff4015852a005200fc1c705b5005614783d28017194c63a4009914a25cc010802300b625fc4d48015133a0bcc004897b11123da2004c00b0012007c4898015133a3df4790895900be3d3c72f401f802a26744d4802500461b1c624401580160024790895913523df402f805b12fe3d6c4c3801f00461edc4a48955168e20d412783d307aa0ac4087893f089e264400a86e902be092c0fa832f021900567ad898700be3df400580091e42256402e87b712aa20d412783d5021e24fc227899112922d1c20683d3042a09b44a9891d1846252c5e6897112da005448382690566263410c847712ee164c4cc81a90a26214c42385f5098e133431c451380160024790895900be1edc4a58bcd12922d1c6118f5b130e3df44aa8835049e0f5410a83d304da043c49f840d089e264448382b304d2263410c84770d82254444d805b12da))) (q (ReplayFast.packedGroup 6 0x28bc50187ef064e396a262cc7d1436324451586b30f6625445af894b179a17ac25386870f361e5404d809900f6039c0c485710aee10dc1ff846709121a3434885850b021d14278829713e6285c2628c63198913160fa80ed141632445158c7d143626cc04c8095011625bc0e681c7048a27dc1948e38894f31f450d8c9114561acc0768a0b1366022c4b78a0f0f66252c4a8894912462f3461b8b5f18462ea42538a07172e317c208844118ba09c429d853f0d1a1a442b184c502c60a5c75044a780f61a1c40c8c7d01da016465f809b012a1274253849a90330ffc23544a7894e32445158cfd144d129e63e8a1b192228ac35980ed1416283c3d98955106a252c5e681b3011625bc10688190e361f941b184a713f60e041c589ff14060e647a083d304da23b429d84cd18fe24ee02986f91c5923b640c8c7d03661c6c3f2838b14060d8c50d8c9114561acc0768a0b0f66255441a838113fe0e641e9826d12962f347a080ed141631f450d841303661c6c3f2838113fe022c4b7805312761f6439044a798fa06cc38d87e506c6286c6488a2b0d66129c493466184da0f4a253cc7d1436324451586b301da282c3d98949184625445af894b179a254c4d9808b12de31fc330827103ae1be429d853f099a031406380bf13e6211c4218593104e23b450b85bf094d206663e8a1b192228ac35980ed14161ecc4aa88351296302c5e689230d0e26cc045807900ee25bc03d86630cca104c2058c7f0cb6235c04e881919d2275c72c4ce998fa286c63f865b11ae02740e68c9114561acc0768a0b0f66255441a894b179a1a1c4d9808b12de33a45018d1513ee1bbc30188031e820e945174d1598fa286c6488a2b0d6603b450787b312a22d7c4a48c2317522d1c04c8095011625bc120832f13e6166466580ef100a28bc3028b5b191533a663e8c910132025c1c583eb102a0cac377481998fa286c63f865b11ae02740e680ed1416102c2098c91036626cc045896f072e33a44fd881913ee1bbc30187251e821f941ed8a029033026404a807900ee09041958819078933a60768a0b18fa286c4d9808b12de275e46888570a72059416e481981da324419788050b310836343807918da0832076cc91145631f450d81b30f3601e403b807b01da10141fc88190aa602dc4eb8657143e235c35980cf01aa27cc72c83210f6a252c4918c0b0cc61c6c74587e493af288c68a8a0f13ae289c63e8a1b192228ac02c80ed173a206404d80950942116c50f86b3086e33a45af895119fa1ed2674cc7d1436324451586b31e1d275e68a8a0f0f3631f40d988190aa601640768b9d192228ac3ca86b109022e842b680a5144e1ba44fb89d716fa25443da831f065233a44fd49d7903203b42028c7d143606cc03b807b0cc6199c38d81dd0fca200c4fd88130c520e044eb4d15903232445158547103d206640c8c7e9a0f1ecc635cb830ccd20666488a2b00b231f40768b9d0af616242488405143606cc3cd809b013201e403b807b0cae287c65886b31296248c331871b18d628bc31587d3144e284c683879281db31f40d9809b012a01ec63f86570cb603b440c849d1d3a11aa40ccd15103231f40d9879b0aae153c63f865b11ae033c648807b014a166c7828c6b1b81345663e8a1b192228ac3cd81b30a9e155c63f8657143e32c44a48c230cb6235c06789f30b1215e45038d15141d03b663e81b30f36153c63f8657192203b42c488130dd903b603b807900f620645098c7d03661e6c2ab8a1b0a9e31fc32d88d701aa396406789f3192228ac19080b70cae287c658894b181610344a98c031292308c4a88b5f014a027435989b3011625bc50b8f171e0a283c07685ed0abe3c1c51388031db61d3c5174f17903231f40d98c7f0cae324403b807b1b8218944018e9d0dd9206663e81b30f36155c50d8c7f0cb6235c06789f3192228ac03d807900ee035472c83210cae287c658894b1816029c2dc8703103133762ed8cdc98fb31f45134f0f997231e263ec65318f93c360a8835e821f1e6c3ca858501fa043a782c65b0cae1e6c3ca8f509db71e6c3ca89b3011625bc346868f086e15dc50784410bfe111c50380ed0dd237fc4fb4ed58422090275ccf890f653abe067859a9c8f05746f9ceb90a21360e47885109a5f026c04c87250f2534a6513865718f9341e38485b299af0d8c1704cd38c5215c265fc3f9086530663cd87950136025c03c807700f617ac683864f141e285c2b685710be20ffc50985b5015a235a5d6c1510b712e761fc842e963b248c480488587f226a2422c7b512922d1c4a58c0b0132025c04a892705ba073405b82451b0604b22a3c547143e2c744428bad163a1ac45ce8845140e286c0d987b31296248c5e68c18975b151c5d68a1e963b151c50f8b1d175b195c65f4b1d908a281c5ce80e7163a1edc4a58bcd12462eb450d81b30d7e306660c8a0b143601e403b807b00b21f4c3ea87d1142627fc51185270a9e1014217866307ea1c6c2dc871719930d3c3f24c1981ce025c04a8411183132d62948e46975b335c5ce80e7163a1edc4a58c0b179a01e403b807b0cfa19fc20281cd175a396465a8a0b19a602dc2a68cc899a701e403b807b1d2e3b6a65ac097012a14fc05b80c51a5d2eb633e840501ce025c04a8bad1416306629f80b7025a32d25d6c42311ae) (q (ReplayFast.packedGroup 6 0x32540d9477d80ae286c05d8a07085234ba2a3c30305b502ee5138c79144e203468a846d0a8e1df405d87e48efb28ac64f877d19ba156c6bd454780ae286c513880d1456222c3d98949168e319c501807900ee01ec72c85470dbe1b1c4fb8a1f074a07fc5fc454780ae286c513880d1456222c68a80550cfe07346e08c671406289c4068a2b0636222c3d9894b1816327c68a8d2f08da156c2a385970a9238b666382da9b831df43f28363124d222e02b8a1b144e203451586b91116287a6bdc5970a8d321e0d48c869a8f1eac29287a09a5f2dac695c05714360154694c67d19fb34545134b6b80ae286c51386db0dbe28ac4fb8313144e33f45b54d1580ae1cd450d4cfd80ae286c51386db14561ac43638a1f0f7225245a386df13ee07fc7a1881e99d30c4c4fb4ca18422092263bc05714361b8c04c809503d231da647c945014a3002645c7a90f41320e36487a50f9d015e02b881e86e73d741b94c7f8b1e154a63ec0db05e52eee2968bba98db0cbc2c780db1b2d318e1ea83d905220ada612c807077d30666418664976b071c3324b6189963d7a517c1cd1989015e02b8a1398ce280a507c5590aa614a4217481b9036280a4fdc01101bd06ce2df81b3142527ce60582e093af104c69349b384da09cc1ec49b1899a131c321496f84d60ada1e7c3cf043921c62fd8870927720ec0144915864a3b7a474c30b0d6e07fc34781d1926622fc7a140579922015a0d9c1d10f41015e5158a2700ae27dc18586c10cbe06cc03c807700f623a472c81dd1e7239e449348e98faa1f444ff8a230702235e39287e480af289c02b880d145521166d7824a80af21143a28a27193e285c18787b712922d1c61180570bee1f442af8f4314461a2c69786d3143d015e03b807900f6289c4228745061e1edc4a487d314262d1c4a58c0b141e23a450f8747144614b403b807900f61f4c50983a50fce0f241e280550e4a1c4438984b900ae1f5417d89ff01ce2fbc46b8e5905a602d46bd835a80af01e402b88d702a20972476c3fb08cd23a602a87ad0da63d12471c5310f4121166488a2b061e2ed41d2807900ee327c50b865f00f61fc43e887d50fa617ac2fb8a2313fe284c0d98a0f0a5a16cc2da84b902a2235a40cc30f05fd181e33e868304721bd2289c441184a23a2262c5330f41129e41589150c0d0f8e2788e42841b14d45b041d18a6a14cc46b410f874a2dea076c4b90b6502ee1c08d2a812f0fdc3d0408b8d5e1a9411886f680b32d1c5bd405580aa34a450f4055903e289c5b58c7d1436324451586b301da282c02a87b30176327c50b8955106a254c48e8c031296248c25389b3011625bc5f38059140e16144f981b1064e338c2e480970cc61994205853918fe320c08b865b108e235c41e809d0a2600fa04bcc91145601542538c7d0366286c35980ed14161ecc05d8c9f142e254c48e8be700b2281c2c289f3064e01e403b807b0e361f941b187d513fe0e047678e5880b3327c50b8c7d1436324451586b301da282c3d98953123a252c49180bb011625bc5cb8c5f1bf231fc138893a80ab32840e884a718fa286c6488a2b0d661a1c0768a0b03661e6c3ca8097012a01e403b805500f61ecc4a5894912462d1c02c8a07030a2e5c62f8573039a1c6c07387e506c6043c07e820d1cb2038c18481dd026a27dc17d83e3108a280c64786ec841b32445158381071627fc50183991a8d043e1b18c91145603b45058c7d14361acc3d98955106a02ec253879d00f201dc03d89f3013627ec1c0838b021e27fc50183011d5a338c51785bf0c2e284a087c2f1014a26c204dc3211d9d01666488a2b01da31f450d86b30f6625445af8059197e026c04a84a3093610dc087869083a331f450d8c9114561acc3ca84a70f3615b421b80ed01361ecc4a88b5f0d22016465f809500f61a1c0c284a3021f07fc63689f6817717ac25386870f361e5403d80bb030a15b464f810e830b0ffc233410f894e1a1c0768c9100f631fc2ce865b021e235a05dc4c518fa286c6488a2b0d6603b450587b312922d1c4a88b5f1296248c02c8cbf0136026404a8819039a02ec331840b11c606140e881c713ee1a4421b849d041a322c12048e398fa06cc476418592a22d7c23689d709e2255441a85eb094e156c63e8a1b192228ac35981b30f3626cc045807900ee25bc03d85850b0231fc4f98a170cb6235c04e8823104e238c2258691052e214c2f9818514261c0c2d949d7894e156c63e8a1b192228ac35989b312de1a3434784ed0896071c4718c7f1046196c04e88d68177206463e8a1b192228ac35980ed14161ecc4aa883512a22d7c4a58bcd0bd6129c3cd87951366022c4b7871b04e2275c346868f086e13b40e3856d0b0a16044f98a17030a0c5410280ba93af31f450d8c9114561acc3d98955106a275c253481998fa286c6488a2b0d661ecc4aa883512a22d7c2f584a70f361e546628c190d221a3c21b88190ad9306663e8c911456286c3598cc50e3603b45058d07081611b43d98955106a25445af85eb094e156c3cd87951366022c4eb868d086e13b4225856d174616142c089f3142e06141028852830b31f40d987e506c63244515818b030a17f4517880714060c9c1ea49d798fa06cc40c88ed9832207a40ccc7d03661c6c3f28363192228ac2c2858113e6285c5138803102a) (ReplayFast.packedGroup 6 0x25445af868f09de25245a38e3105fa0be414c844b030e2e927efc527185622ac2dc4bd78aae02dc5eb4f9580ce0e1c7ca4fdd89ba0e1a7e0c5891f813f6e3b287fe9fb31e741784fd78ca21a9435786cd04153f5629881010aed3f4e660857f1d513f462bf8fcb01b6154c26e8b4f00123f3e0f282f49f9b06bc0d888d49f97036c72b4fc98ca21b343534f9f88b63e7a7e3cc5709393f0e3108fc29f8b34145d786210c3e2daa7e1c61f0d853db63288f6c9f8319443658dba99d315ec6744fbf914e318a7dec5551392037a323c6490c8e153a7ddc00f08ba3e6a7dcc461006d3ede00780129f6b2d444a54fb388c21aba78ecf1d0a793ec6006800f12ad0ad613782b504453ebe298852f12ad3eb63b4876716d53eae44988469f5312e47214fa7801e00344b04fa59e8a01e434b879b0aed20e60068012807f20e401f4fa38492091c13e82c89f4319640194f9f8db21aa27cec76f0ee22daa7cdcdc90a5e15da326c047026204ac32685969f331d6c15f87929f2f097438a4f6b9ed61eca7cac0d705dd35be1c08c1f05de035c4d645759ade15d27c9c78f0f0e0a221c3c389070e019a7c4c5bf19c93e167c285b49f0f149c62a8f858b66052425880669f0714cc29a89129f031e9c2be8d1e9b130e0c6c44f7d862a0c3c51b4f7b8fb21f5c5454ded8d4e37b43554f7797261f927b8c35f032e05521bcc79f01ba0bca1bbc37906ee019a7b6c6cb00f515163cd8683085615147b4c7e51ecb0e147afc38300cd33062928cc115c6149c3e98ad49983200c2928ade8cc30bb466082f2887309cc330426f84de10e27aec3551b953d6e3ac875b00193d5e0678c7e9ea33d4452e86bb15fd3d4635986c114bd0e3e57d85bf15dd015602a838e9a3b015468e4d8b80aa362a6d9c0551b65379e02a8de6801301540044b9380aa2e4a397c0550e5d2dce02a8b7296e301545b8400d80aa0032007c055001d372602a8dc8969b01545a64b3f80aa2cfa4d6c05513590e3602a838c934b01544d24b8f80aa2e3a4d0c0551341267602a899c808b0154022404180aa01025c5c0551715019e02a8066931b01544c6495b80aa256a4b4c35f06b2065c4b44f4f85b60b7c33381610996211a7a5c6b303be199413982da9e8b0154361800d001e00dc3544f3f8d66198a79dc7250e29177602a85dd0bb2019a79cc5290a5600ca79ac2831b5d3cbe14282f29e4701540078958969f01545a74f218f36137c27085569b8b01540f48ef50d02137c6e24f1996320e94555437f80aa0dfa443c85f110d37ce31c8ea31be53c5e02a898d0e253c3e2b685770b0a040a784c0550a66019c4d284ad0b653c1e02a800f120d3c1602a80091dcf1cd460d4ee589fe3b6e29685bb177616cc769c16f17113636052810297330eec1ac82a70ffd230e0cf8d8c87970c140ff86b703ba199c490892b17322d1c44e88b30d1e1a4417c82fd0526087416d82df09de061c13583cb02c2213c4614ecf8f321e7435589db0556082a75ec0651b5d3ab62a985570b1210ba750c5d90b7139e62fb8d1a9cbf2c6472ec7d315d9396e02a800d001e3caa721c7170e220a9c12e4e3980aa003400788e69c5b372c38a4e07873237fe1878d169b970a9412e4dc1952a1f6c5764dbb80aa10a4724867d0d022724270828500cd36163d28f809af707fc35e86909a5f13ec1fd84ba9a5b12d412f4d2b8ee21ffa5c4c1951711342e0cf8d0a9a531b1c3534d158d961a9a685c1970b6933f60a4835e99d3115c2b64ce1900629f266ec0430b31327e19b8d96992b13cc72e4c9181de28ca646c28306b131e63a388e898ef134c25e4c678bda18e262cc303194530fe54781dd149d303e0cd83be972b16ec2d9816f02a52e2605681528d6b1ad455f4b6b80aa00345ca4b678d1a1adc5314b4589e6133c28f405f818a0c6402f4a2b849a1c62513c30301de03140d88b7b10de0442511c49f0942135c2194a1f8086092a4fbc2ab0d8701545c4431d863a1b0a454c65b1151043e186810e915f1c7c78447758f2a27da356c05502d6019a354c6ad0d511dce3b980870ee91b0e36188ae8c07006c30148578036215a43bc30b10ed286e0178f068e471c8c6c24a17805a37fa454c4a91cbd0c1e18388a8942714a46e54a0b933e381a503c3271a15076618b81d88e6f1cdc7694a038d6e26524ffc5051b7527de3cd8b6691db1d8462c48ad805e3b92445c765115922162bc8ebc90370a8c12e467389f623b20d9c673110902ee0568ee681330154006800f1225025602a800d001e257203dcc3f00f30154006800f139501de4018b1680af303c02ac0bb140e015c50d8d2d142601ec03c8077012a396402b8a1b00aa0c0c6488a2b0f6e252c5e68c0b0132282c69584050a7616f4670807b00f201dc04a8e5900ae286c0e6867b1c59026667e80bb140e015c50d80551825025640d8a2b036633a40d983010176281c02b8a1b013202540f486e50495206e40d8c7713ee0c2c0d9481f816e0bba3bec3a516e906ce0d98799192228ac02b8a1b00aa2dac3be8a0b0f6e252c5e68d2b080a14ec29f85bd016e207c33f82f3168a0e046468a22903f015c50d867b0fca0e044ff87d5103d06ce0d9877d141506ce5b58057143601546948c9f142e324451587b712962f3402b8a1b0176281c02a807900ee01ec202841d0a76))))) (q (q (q (ReplayFast.packedGroup 6 0x42a423b904d033e0d2433c84dd214942b62eb8066a157067c3d6861500ae003c15686aea1531ff482650a79846400a852c9a507820f1c1c683df054a0a2284ec79905a22db2826c349213a0044299904ca1471f4456950a18faa427a0bdc17902f60bca84ec3490bb611dc33c866f06921ac462886dd2139427e6938a86a13b137474990438b7a101474acb171a4e2b3a2a0c541159d20be5678a47105e29f267ac505001d11de74a834908ee169467a9042a137186c41c5043833e1ff41e340599952410c5448a35152e252418a805888ef0d242ed8476a13302d403e50978bb610ca84ac38705dd424e2ba8b890b753a561a485db1d29414e3318b02a09b0fd41edc3db0b753dd60428197115616ea74ac34918ae3134008853307b616ec3fe90609c5b0024698447798ae313400883db0a6616ea1edc16f032e054a1a4c3db08ee0d243378e219cda0e0c1c2834700ce134438b4dcb861e39826d2c37f05e50d2623b8da50a4e1f941c1838506923a540334da588ee0f6c62b904d0e2e0d1c3f249ff8e221c543cd83550b7111de710847720a60f6c337903f078e11dc82983db1c4219bc21187fd207e31546d2815300c2372c38983c71b4a3dd223bc3db1c4219bc81f9093033e27fc007800d08ee38b2849c3db1c4219bc81f80ed1c5a1b7484080131b4b14d46d2800ca103065c03e85350b6938b68458e770859388671083db1c5a414c1e383db1c5a414c3fe90318a4e16cc2da8eb1206a40c2710c3db1c5a414c29382ad19ea388425884910aa640d462a87fd204a0f0281bcb190f6a252c60587d505ba29a2716cc57206e33d47fa90670b6627fc2828cbf00ca38b27facc57139e003c2dc84330f3639de0328e4299eb0ab46e68e2c87b70f6c33c908119ea39dc3f28383070a0dec03384d11fea1ff41e2501f841a417c2d94e77810e0a9414f905d11562eb42dc807f069205242108e769e37003427e8bad8a6a2eb267ad01f1e3530261688cf491d72c6c5608a6715022c3c5718a4b088223ac6044975957a29845848add12ea2912848d07f1631423e2bb856d0b0e02ea70aca911c2a293a846c77900f1422e26883f50859422654b90878faa2c6a5f1cbe314ad42161c382f29e373c6c1e04e778512019a4bac4411ced044e08989749e371ff478d50839512332c51a5081810a22ac81b507f8faa2a5283ecca91531412e3e88aa89e373c6c299853520ba01f41df4f1b8b6a16cc0cb8f1b11550f6e82583db1fe63f7a82fc8ab07ea02021edd04b20a6149c3f28fdf206a0f6c74b84911d62417a83dc48120ef0fcc2325065865e0bba825cc57206e41948258ff50ffa41dc83cc811078941de8328c57209641dc83c837b0fc941e67fa87fd206e2074306904ea0ef419462b8ff50ffa412c81b8815078941d661187d120432af48108b08a0e71b5c3d28f6ea0df14d4009504f801e20e2825d06518ae417482550178f6a252c4a8894912a6248c6058c37178a2474768906f209e1fc43e89017159a2aa433181df20e3385c704506f80562c1c5698b1515fa2abc68388af17ce075c4218b55013e0a3a836cb2106062ab264bd06d0fa2325c589506d992e2c6a835c7bd0f41419662b903720ca0f1c62b903720d2273c3fe85b6a0d3186c2d990678a6614d404049cf801e00344e78432a0cb407c62b905d20bf417c2d9506392fe1f92830d0610faa1f44549506195321f6458a5035814e40d282fc7fd07814176299853500fd416e2b9862aa0b3123c26b8434a0af341c8074f7394fa2c2c5318abf148e3dcc56f50558ace1192829c19f032e315268dcaad15c2346c52450519efa1ed2827c94b1292248c5e28667202e1fc2826c79b20971f941a485b8a0932c64823c7d1162141165338915155d410e6549019152d41067f88bcd181641045688c73149141066ea901505ba255441a902d208203147308a54a0833984518409b952e2a1c04d8a34a07f0ab41528712a07b299c58d8a81063e299c5878e61163540ee6838b02a073404c58d5037833e065c2db503582d6054a819cca9152940c62488552851f0a3c3d9502fa0562b3a816caf515222a9c53c8e7b148540ae54a8aab14fa2be470f8a46a053252c5e68acf14fa31cc52350278a5a348a812c38d0fc9408e24884810ad9408662e8adca03f0f6c3f2501d810e02141e2501b94f6077453050199ba61ed2642c32d1909405e580874715fd40566ea87baa0271f44589500da01a2a02808cd07160d403e3e88b00a01b2c6c5338b0720170774683500986620bb27fdcffb15b1401e57a85f715b5401658c8adf0bee2be2699cadf16322c2c5888def0e8e34ca801c55f1bdf37bc585500195c217dc57d4fff94c62c0c58b8cc314f93ff63f2837b10393fee2fb8af29ff31ebc3d04ff785da0bcc19780e09feb16dc7f9c3490fc93fc645b894b0f6629246cf8ae09fdf0e140334fed8f5a15ca7f5cb5b05f12d8e12c825b0f2a14b403184b116c63fa438884e10b72053c0a88fb696c712c412c852d0c2a3fac5b18f849fd712c412c852d17d6185428181511f0a020426e84029fd3019c2588b7099fb0dfc67e4fe785520f127f2c195015a042210fc1dd062e087a496c6b3125a1a3a076c53301d930261908c089fc71e6c32885730ae214040c24fe183fa38c63a5868e996f0b3c65b4ba583fe) (ReplayFast.packedGroup 6 0x420c66582cc84c31d8c82d8261010a39cc45584b11d621f941c68491091e324440e86111df216d2648c76304c239cc62b8eb109223a5c30e90dc91973b343da42618ec6416c35882611196374c64887e52062205c1b186490c1a3b0c05b90e102ee12c475880670012125413f828304f2346c3778ff11e2e42244e98f571efa40da7f8c9f704820c0481b90889a371d8c64887e504c2232c81886491d86438425880090c1a0d8c87a90e3001a39647918f071c22242a648c8cb1ba61d8c35884330862315c0318491092a16cc2dc90e1171217ac30588170c9604b44e7c9cf1a362c6a4e7c9cf129241424e7cc2321061f546f48ae2919709843b1905b068a1ac44e786ed0922125424088cb0fca109474b903106c6409400480b7206a05dc40e83951856185c3fc827f04f23c5c6488a9714fe2564556906d1eae0e6416e8c0b1fe132464e98f57001a3df415787bb03ea252c4a48c0b168e3df416e82fd192229c27d6c0a50065232e3b1843318ae018c2d985b921c22e242f590ff026e186c30b8ff50eda1c543f28807049a0d8c0e0812d1f5a2a5c57d8ae1155a29241cc88ca9f5b1ecc4a48c23129622347d69082a16f0e6454e4fad86860e6473bca9f199628da4e7c2610ec6416c1a28da11cee43d437b9031092212047d690f30c5509863b190b704c2183c306860b115616e487091090866441c03189cf02a5442632490d8a20f10cc218806300ca124424a86d91a7e2e243f288170c960e540968699867a2702130c763216e416c13086ed092243642198c5700c616e434c9060939f1ebc45d46998d32054a23bc30714910b363ec8a4484c3416c8488763216e416c1a2861b0c2e1ea445585b921c20b343f28e97100e05b4248859b0ff234fc7ba842f0dee1e8410480651a9a098419782af046a3f62166c7a9086610c44e7806300ca1b6440387711a7e0b3423b51058e220a9c38b50e38cae1da4389825721c6154a881c7d5151d374e6e9860f216216cc2da8491091e315c327818d206144063ea8a90a1ff31342198c5700c601942dc8e731712390c3ca8573189e18ac87ec715010e097287dc76d1b9943e64c18131066a070287bc76d04ae1c4a87ac6d91b42195c73b8eb1085e42c43888ea100c61da40cc8f74a1e743cc7edc7a91fb543ce32b8da10c3a1fe444587a90e260a8c03c4fad8cae36843d690cf175e18645b58fad0e261abc12b881a9cef195c73b50f18ee2082435750ef83ca0bb2876d06d14f933d667a8fdf21ae154a86dc4ff1155416e35890db0ec6200c876905b21861ba4031806509a210c485885b921c239cc3f28815026e36ac74b83631eb619247cb8715010e0934315857f21de1f5454b8a8d150628d43d98f7d03620e945fb50ef95322c6c55787b30732252c4468342a1db1e6c2938c5713cd416e86d90df090212443b18803080a1ac440a87e50f02204c82d84251d2e002486e8177072a09e478b879521d227ac067900d00b332a402c90eb874a2a0a82dc7630866315c03180650b6616e473987111f2e36ac0568795010e416a73bc43318ae39da874c573014a2db2873c14d00f943960ff892ca1c7019c12e80d300fd43862d990d70b71437e75886f30eaa191286ec5b52062029c03e50db9006418286ccfdf1d2e435e0cc9034a1ab1f5454b50d396922dea85bc5b319ea315a858ceb1085e13742d94f75801a054a6e9c5d1189933d62d990310f47021445546998fea22ea23bc261055e1a643d0434987322a921a2c34908ee0d146e9853307ea0fe467a8f75216219e43d189a5216e41e2866cb0b157e261456f50cb96161d1c58850b787064342858c3490bb611dc6e98cf50a663dd41fc83f5068a0d2426e84350dd614cc3d189a510220e0c1e290d107ba41aa3d1c533219a1e8c8654c07980e02026e9c34909ba0d146e9866f0cf242c284bc2d30025374e1a4876389ba425a1eec2cf03e10d5636d86e7085d0d1623b834909ba16f420286b1216e14cc1fa83f307f233d47ba87630cf2107421189a50baa0e0c868800f21a6148c86a83dd103a0f7c144834506aa1e842dd86150f5e1b3481c8dd31a4e366486350d5a19a1fec28350d3a16e11dc2998cf51eea1d8c33c8349134a0e0c868881510060f12868c2a5053e0a223b1c3490bb61d8a67ac3f907ea14cc38b903f165e0d542dd819f19e91d8e1a487632085433e3d6856ca19b0eec30d800ea19716ec1a987a08ec70d242ed90b707f20fd423b8349134a1d8c82bc2590e2d1d8e23b8349134a137421a86e90da2416485b83f307ea14cc2028f75102a0e0c3b186b1078a0a9414f8289039a415c5828b1b1626299458690c998f22ab282bd0572021431e6168ad2a18b141c007476387760ef4007861b0ec6141a85bc3490bb642da861c6df0dd210ba860cadd0bee2bda85fc3c51eeb067c7ba50bd9612398453050998f3a4262813c617204d36961678da4a17740fc12c87130e2e12dc3bd50b99a4e366a1eec4dd1bce0f7440e50b78692313462886dd20871ac482150b59a4e257a1a2c351068a0a222b2ca8d149e2a645348a8515222a2451a81ff0bee1592859c5a50e2214143bd50b18bb63a4a857c2ed05ea0b440704f6f8cde1ea46d086cd0eca41ec7b743db8a660f6a854cc2d12bd42961898e60a09b1e84168807c87b7004425c83da88ef)) (q (ReplayFast.packedGroup 6 0x962998e73004a44140074c4d82623dca289c66f0f410d562898adc860f0c1c6b9809b189a08342d984d106aa004a626c7e5060e35cc04d83850706019c40087bd0f8e203c2688bad16da27aa183cf6f060e35cc04d83452052313484b90ed1a86270284bcc4d0136270462683450136425c8144c4d81363dbc6b987e5189a430c26885b9069e1e0438a4c4d8fca0d1404d8f6f205244ec6b98c4d0d620d8c89c8d43175a256449b911f120d350e3ce85af1a8543b689b84d1227a44dc2d7802512ee0d8412c825b00ce05dc00990ed1e3525de169834b12ed44f686f8012a12f16bc84b835aa2773dbc736866f1ede35cc04d9139a26e13447b251378b7244d61a78716a263109c7b250ed833a02d286fc61d05a605447c78f1aa05344c47b74963a02a252c49187d1160229ec4b18a6088ef3f9453e90ed025a40a4568847715c140a681487b4a0170e945544f6f9ae6026c80f8e0f175a251c7b788030fa2255a7b7c09b1ae6407c70789c0860f402c1838f6f0da21b4c86f4f6fa016195c6b9809b068a3dbc32b87990d361f946c48711070a134403351319ae6026c7c2912f87061f927b7c013123f0b4c3d043079ae6402c04d82691ede1b2c36680470d8e36846268e6d1ffa0dec1b18383070a0ce47c280670bd61924325860b0c2210ac78d8e591f4e2e6c4af8307123d449e10680129edf0d143d487651abe3dba805c09b189a1ac489791270da21b4c7588bad2015249e5898b0114f6249c530500b880a402a893c09b224e44c2899c5010a0a1aba898d12f0136315c4e0512f81361b1c8979127a24e3f7a897c6cb01361b1c84589c0a25b1e647bf506f945a27b45838a6707962a026b9cd730a4e44b421886e720dd21de5878a6715822b8c5578877149544b66b986db20dd35ce29a8527189a10143588d73086241bc374900b92b224dc485900b120d44ae11582aea23f242c493c1dd124d3dfe03f808100fa42326b9c5271ae6124429685970a6a3dfa6b9c5351efe026c3f2837b0a4e313429a8d73085a018c07184050d622564018895f126e00cc03e828f018a0704096891e9ae71b748374c4d81360d141678c4d223e13742a685dd06fe35cc6d24975817615ca289cabd1612144c4ba5129859e0dd46424c4d81360d1488f84dd189a31441bf86dd17e6449e0a88012a24b0bcc09482eca2471b44009512195b6295c54f8c7915b9447e60f809aa23b020484fc711220a1dea4e0cbad0025026e202809b213e44643b187e5101a20444e08d4d085e1bac36a8a7d195243f64e189fd151e293c1e58a909383026c88c87630f8e1f9400484d1223a44643b1809b0fca0e4c00484d104c20e443e4909f08621bac87e90e1138143f63cd8e4320c127be04389ee989f16cc2dc8e73189e36ac31590fd1175447629390e10aa5446e6f78adea233026c36d909f2121445e29390e11fbe22ac85bc085206933de882802519ed427e400809aa10b0e645535019968e35022a0c2f305da0ccc07042618f3e16e47398d3e81371ac413086790136176c62886e50dba406458b90330baa176c26e85bd080a150440e501984c2026c2ed8c510dba1b943658679080a1ac458b8807134a176c2de90a9213e1ecc80c8dd51a4e2b2c52a90b71cc140661c89019016e252c4a48bcd168e150c5658d4114a9406680c82f28a83421405b87b312962f342a05085870e406484250a99a4e2a726a0c1ff1a81406617a82d1060242a204dc09b20c2406413086c70136424280cc2610136406436f9090a0331f9480c83630cf219bc35886f5102a1e0440989e70e26134484582790012149c5b9816d02ee16d474b9089202a25244aa8c23106a32a45428a8d15222a645348a83222e15fc51a83a51b51445e2f58c5d1511406636e90909c2b32a470a9018a22b1f4458451138a5a182c2d951118faa2a32887c50108cd44361848a7ca21702b40194e15978238525efc52d17bd44268008b1aa20f06542bb50ff8faa2a1a87ac0d90aa5009625b8024a1e7095c15dc2bb0511008e25b8022a1c72a342fb8a88a19b2a0418d8aaea08338e43ea8fb09eeb184484149778e2601fc3bd409b9006026c419ca950fb22c420b9c5b50b72186c455409ba1c609843f28363100a200c403866f068a1ac459e8f750bd6185c3fa87f920f61e84388871321e6134413c89770012019c03f817702e602bc04d8b0b157e2c5c56f8c5d164220ca04dc4050d62124424a84290dca026a7bad0e3167a09843f28363100a200c403866f068a1ac42da8fdb0b6605b42688b8900ce002487b82791eea3c5c0c687450fe641042338bbb162e2c843dd895116be4332820c4050d62124424a84290dca408c6bc809b94fa04b404d8c912081438e401906ea1bb2a3455183990685420e87385b4a0b700340a390f700cd40de5d8897c9feb324454a4ff1867204aa7d5c4411af53be65448a9f07322f8a558cacb158631745584ecd959633ec52a4dd3818a0a3a68dcde3142907867d581e099230e6455542cd851e058c693426184c214d403e82610a4e10cc0328c570f36390c130852718ae1d8c29a843300c6054c2db82cd0c1e4182166d06104c2149c62b87630a6a10cc03181530b6e17ac218849509221f94296905b100e07046a68b17059a03841748b9a859b1ac43d9894918462b7c2b080e7025a) (q (ReplayFast.packedGroup 6 0xf765f9835f054a097a165c7d114c2372c55442bb85060d7211ec6d70daa1b243bc86f08137008c04d823d09ba176c1aa42638a66003c0a785ba813708f42ed802309ba16f420286b1013610d43688e94813708f42ed80230d8e410c11e40238596200416580230a2608f426e8263086614cc04d8c570b7617840088cbf0576144c11e84dd04c610d421985330596026c3758c57134a32fc2de84050d620cfc82b906b059e2e12165c513047a16f420286b112e20b2a1a2cd2715950b2e289823d0b7a10143588e950a26098c62b823d09ba0b2c65f89e720c10b2e289826318ae08f426e84330a66008c2dd89a520b232fc76283450706415c0a782cb0dde1dcc283800f05723dba165c51304c6315c11e84dd086614cc01185bb029e26941c1843520b23b141a286e905950f2e4f48a29161a29941e58b0485971e0437383dc8577054c0428e7284c71204400823d0baa144c15d9119083a008c29983f3090217841fa85bb17123a4c26e809b10221b8c008815301060b2c0c68085134a19e4337909f04c60a2400480e320fa38b402387c3025a1f542b24e938f4e15da240c513047a16f420286b1090225c64018e94890308f428985bd080a1ac474a8513047a0aec88c84810cf20fd44d280110bc214cc01185bb02a6020c3d787230cf219bc13184dd1c5a3e4a240c23d09ba19bc33c82bb22320fd420e89a50022178429980230b76054c042808312e206345c485d507e6144c2bb90930f32167424080e31d2525c640a838d0dea427c16089709d271ef436f8e73a13e41824efc3ab1df91ef60238ff08903002489242bb85762004240448f8f3e16ac77d4481847a277c28990428577277c33c866f0a26008c11e84dd05761b8c3708e93008e422c008853307e616ec0b7814f0902175440881c10f7a1f1c3e4908f173640147b9448186fe0b3c2a042bb93be19e43378513004608f426e85bd068a26942f085d5103a0aec80c8481091e10744b18773202e107420286b1197639ca80cd08b085a148c82b853307e61dcc2dd8507029e003a80bc5070b5216b42d14e7380fa313685a8f2293bf19e42898023047a137436e908b085a14cc1f985bb02de053c03383830f1a1e043738f9292ef36941678277212d258e82b82590b5a12dc77d897706b91b9e12a90c48db700dc01985748b4716ec77d82d320bd0d5636486d50869026e36d86e70869008e011823d0b4e16942d184dd068a0d5404d87a70c2e185430c851313be124424086e10daa15cc65f896316d5277e289809b0c32185430b802306aa08f42d385a509ba0d1421a842d0cde1b240078963a13e258c4d2437786ee0d7204dc0231002026a47dc41b0025026e1aa8023047a169c26e85bd068a101435889a50baa176c04d89ef07f2277c21a86eb0daa42cc626826310220b2c81980090512073458c900f11f62b3a626c6b1067e2fbc5c2cb0b20de403c56787d1203623ea4efc23d0baa269404d83f913de0d5401186c92166418411e85db06aa008c36485eb0dc217544d2809b0dc6011c00885e10b4e0d145f780e313be1f1c3e48c4c813708f42d3834501363bec16989ea86ab008c11e84dd0db61b9c2ed8434804708f4289802320850c1e58290c914c9008e0118803068a08f42d389a5060e0d544938963892a4182475d019129112561c18b8486ab200c11e85d50bc226942898023060e169c26e8345080a1ac41aa84350da21ba4830833f07062fcc806881512c6403c4f48a29161a29941e58a7e86ab00442f584050d62107436f86c7102a165c7859061008e0e0c5f980e3067204d447587d106a9008e18383f9047a16942de834516a6008c8828495001e18740c985131ce6390c13c827513ce1014358881d07d60c0480b90c71635405e8508b169ce709644d245138bb608f2183c23d0b4e168c26e85bd068a1014358809b1b661d8c2ed851305a6257c6938958847b0c1c008853307ea0fe464b823c8de341cc3784c978fca16e4739906b069a25fa493c6150c32003a325c5050ef112563068611001d11de16787a085770ddc15d8066847b0c1c1fa85330b660c1c1fa8533002208f42dc8e7320c50d261a48a8e847b0c1c1fa85330b72052460f80111ebe038c89b83f91ce617ac1f98345080a1ac411e861b0c2e183c00788030c961ea43b8880721e21abc78586f703e20a8c14e8491092a106423b90c300cd192e40186ed0dde1064033838305721fe47b7423d924e3ff41a2830707f20fd489585330b72052489b8419124e1f941bd834f069a0d8c2028f5f183e00440718e730c1a182c00786b10bd61bb437b8209183e1e84324864b0d360abc11e8476924f0c1c1fa85330b72052489b8c1f07f2009420286b1192e1b4c3f28363201a1f44493501194de077452a4f5f8fca107c7af4c97860e0fd429985b9029244dc60f83f9004a0fb420286b12256130420c841f0fca0d8c1bd8813207217ac59087b51296254c491891d192e28b44d789ed162a2b4c5838a81155e2bf48088be7115e075c4238ec71195325e59087d114f6268c55483a5202e325a895c30707ea14cc2dc8149225544de210912b9ebe1f9288fc6f721db1ea487843dd87ba3e4a861c3630511425e1bf835887bb0f741ac42bb84aa0aea814c3a51559083e007820f055d3dbe12a912b051135ce187831314a1) (ReplayFast.packedGroup 6 0x1d34273868c926b3c8c40a8c151baa29ac7a581dd1c56330a3f7c5bd134a14f431e863904ca391a0fec7b312a22d7c0fe8f4f12962f346ed8923182a254c48e86f9064a24d45f383a50fdd3fc62d6835e9fdf1c94258851b0bbe138a7cac51b09c53e4e5d18d891fdd3c8e00487e49cc31e3424d47ef92922f143ea8955106a1fc43f7874d1c35335e1bf82cf17470d6c1ac81491edd244e5a9895e83b7073c5be86f30bd63c8c40981db200e14b4880844b8e4a3ad412c838316a63c3448941db8bd6204c0ed8a5b0bee295c296844b0faa293a225c7251d6a09641c18b531e1a241a0edc6b106261ed40ed844b1363205454e444b874a39821cfcd891d6909b64a9891d1296248c0d889b10c86130c79f41db92aa20d44a9891d10261c940ed8093011e024450a88150c8628042de8cc707b1076e358895116be07f47a7894b1246204c392846d19ae076c728840b04da3e4c2fb85fb0bfa214c5d1844b0fd21a32136c94b1246280c4a88b5f1e9e30544aa883511362f3437c8935087209b41cf8a7499af204c66b4f93902a2a8a66bc6b108da335c778c7d51de10e7e1cb839f151a0b3c60f8d89134938b62888642937b196c4de4cd792a22d7c0fe8f4f1296248c60a8bcd0bee17ec2fe8e2d19ae214a0fec1fd0e9e1a3a3f7c955106a252c49187ee9ee713343314f6f84b2019a7a7c02f005a1a42791c5eb039e2df43588aff14ba1ecc4a48b4710263fec2968ec7151e20546a08aa49d8f1c9475a825907062d4c786890a9d6b26947c24ced8962138a66bcba303f12df60e786b119ae1f445be8eb50bb61e1c3ea8c1f152519be29385890cdd008e358840519da008a75aca6116122c044d189e114420b5c56687b3129625244a9895512462f1448e88351026205457b8aa9064a1f545f3900b0fe21d343a78eb50fde386a75ac4130b9242e270dc82506e6386c5984e4384ee07ba5bec7d114c22c240e78b011346278451086f308da1ac43d9895112a6255444d8b5f16fa2f4441a8813102a2bdc55485f70bf617f41928add1d8e2b3413687e90d1e3ad40fe8e429d8f176c74e87870045390e05e87ef8872280a136c3250bfa17ec3f783a71d6a38b44298a0303b609b4139883d044626dc0144e2d8bfa02f20fcc00503f2112c3484cd7839e1ac43e88a2113c2268c5808b0914f6298466181dd063e1c6c3da809b1296302c66b8acd126a20545544e2b863e1c8449c884b018e0b7a49ac1dd063e1ed44a589230cce330c265895116be226c1498955106a302c715874d126a0ea421c9070926b0c7c42789351e961c82715c1dd063e1ed44a589230cce102c4a88b5f1816330c75a81d91e9e3b1c16f4cd78bb63d843f280b719ad3856063836f05c106fe0b481be841f3d842c78e6e839f083c715820f039e2c626dacb8118dd23ae06a8f60839f083c58d8735039e23aa6cdcd9b1b6923ae58786df14ce2abc54c83250d6223ac3dd4db583d626947364d9b85061cac32980090962390a65cc1eb060b26943f2420f841e41fc0e7820f0e56411a107c3ab0e6a073c10783050ca61a0c0f589a51c8639b42588008860b1cd40e79060841f1cd40e786df07561ac418287350ca6083c34143059c2a0c122b7c52d0c1616042b74b298b1e149c59449718aee12242b848b5861229b2416c52701ba38b20d5c1ab10a10eae33b8022860b2c345898a6514fe2a5c18288b503fe0eac41649639f0a16dc3cf870706bd19c68148b1a8a273c6c10644b38a2641a20e7c09b039e194c3418f47041e3c8c15d89a51cda0e1403384b1175a447215dc653050642ec4b18e6c841f194c36f878103a326d438941cf83a2073c58c41d1a08e073e35886df0dba20540e8879d0caa19c41078b1b14ce2abc19281cf183e32dc2de85db016e339456941cf94ce2c6c557832515821eec4a88b5f1292255c0a889711502299c58a8b0f1fc2255c04e8aaf13da26bc5168361049a073c81e81ff1af60e8c34784ef08762cca107d03903a219c43ce820f183e0e0465b85bd0bb60bb405b830119ca366a107c8150dbe37543e8900b217907460e886b11026205458d86df01361a0c7a38a81202a2524611895116be1b745608afd219a299c58789b503da0a0c3f28f0d0b7a176c3c6878112ae2b4c2998e23041e36d415d420f936a07b41418f0d12ae25c410742bb87da26bc51684e50966141c21b845d0d222b8c50b85f918b9074604d86831e8e205436f86b105762c345898a65155a29fc75b81ff03a222d2165c94920ea1f4486042bb8dbe026c3418f47102a37544da81ed05061f9478682cb0b4e0aec1cb8cb89e1b0b4c7864f47983e07ac4d242cb81361a0c40a86df0d621e343c082cb0fa2251a165d01512a22d7c165820f072e375465cc7d12179083e0f6827d136a0aec0a7820e859712cc2838437222a32e480582ca9e4714cc25c84030e22140c84f4e7385561dea716c5dd0aad372e2298402997f14cc2da85b3029212b40334c8d8a4e17742ab89990a9d2cde59b8080970b026c3414971872e40f215dc9b5057607b2426c32d1f291f0e0068f228ee71d6c7a346f18ba642b2373cc8d03d919e625b87590e2119be2e8854e8acb153c2ab80db0b3510ce167852702a2083406a84330bb207ac6d241cf839e07e4426451389660202240c4b3001d10ce2dd84d306fe)))) (q (q (ReplayFast.packedGroup 6 0x73c1a580590596403c83086e90d621e0c29385db102a1e1c04d8c1f0fca0d8c3e88aa914f6235e18d8bd68f071ecc2f589490f06254c48e8c231296248c3e88c1514422b348108c3918be182c13888d685970d2c0e7900f06960b2c83048d795ee37e439082c71272172c42542cb8d62073c02c86e90696249c10688d70a4e31542d9881302923ac43c3854f1ec2307c06f87b30afe0b2a46bc6e90d621e0c40987b30fa2252c4918c1514422bdc5668c3918be09c446b85cb0b923822493c5bd0bb61ecc80788d792962f343c187d116f22b323c1c7d11579112e20582cc86970d2c225878321a922f6392809b12c23c8a3c1c72501361e344b087250f1a3da2225c34b21aa1c9433c8dcb134a08344ac434b9b7a01640e7844b0696440c392809b0f1a235c0318065096233b45d687831216196c7f4478d934a16942d388b686971ba435888bd06962aec880899f143a1c9404d86f90d62307c4098a7915ea1ecc4a5895312462f3448e878d159620543f28aa71ec20d8c18d88b5816e232a3c6cdf9131d0d2e35886e9117a1c9404d834b0a4e20543f28f6106c61e340bb8ced1e46019c1c18e410faa2f5c18d8a8286971be437482130d620d2c3ea898113fa2a1454387b3082230e44a582cd1a4e248c7288c5e86971ac445e87250136204c3d9894b12a225244a9895512462f346058b5f178a308c48e88351e9e346c45a8ab10a5a18644ff834b0eb63d6c493895e93ff018c2588b05175a257a1a5c34b1f2627fc25c895f1e36096c7b28f0c916b204c77886b1182a1be46ed898f116a1fc41cb87810e4a0d2c7c98d8900c62a6a45ac74d0e9e22d254dc4b11fd22eb432d893e916b1c9460f88151169263e5bc8c5f172e172c72348b594da22d454d8f4b1c2e20944518b31056e31ea4b0c4b10f1a138a1a5c79d0e260d2c3f248bd8e4a16f44d285db0b4a169c3d9894b179a263c45bc38304b2415c3ce835e889736f402c86e9039e1ac42258aff15721ecc4a48c2318ba3b1c56c444b916e44047c1844a916f1ac43748eb7117a1be440987b3129625244a989231846247460a8d1b0faa3bc445b8a85150e104462f8c391bf23e1a45bc6e91d6e03b445b820d0a5a258462e893e917b1ecc4a58bcd0b7a22f44c7c7d5131d36f67158dbd102640026dece2b0bd61c9402c86e90a5a3ea407685b50b6612c425b86730f02439c3e18959028e02b4033857704ae36f27d4c5eb134a43546e5c7250cf2372a715c1cf00b238ac7d488131ff53ea62f58ec78a5a3b1c8814f0786ca0c6c1e94e2b8bd638ac75bc7250136149c2ed8c550b661f940768f6109621ab48738383206938ae35886e90e4a026c75b8e2b1026401a715c6b10f6625445af8c3712962f3449186f90dd230544098f071c561fa477889851586104461c8c5f1bb63e1e1668e469e0f2acc2fb8ab6917b269439288bd116d3ade2f587250a5a3adc2ed8c550b66153c7b084b10afe3c8c7374eb78bd61ecc4a58bcd124614b437c8c15116e1f545428a8713fa104461c8b7918be0b34728c4cd1c8f09c470448b78e4a19e475a83830586096445b8f0d12bd39063ea8a689c57024c0468a0d088211ea183c729060d37ce293854e9bab0df40f282cf05d933f60f28ff699a3020425e4c798cb63ea2586d0f306563b52582c65b0972100c6688b708ee700f423e46798cb612e433c877304c526c61678cfd00cd22f63cd85a920ad22de1448f0d039a30e449f430786fa0b0c12c81e505110166183872500b2073c5328b05116e205455648b798f22c32338cbe7079718e441284e711e218fa183c815039e016458683cb060e2c4a1e5c09b00b2073c3798fef0796176c3f28f6102ee1f540338383152d0f2e40a805921aa01640e786f301363fbc4d88a7f067e3754236881315f6299475b8b0503ba2ab45688b0d145226ac33883cb03fe23a45fc84130e9a22dc45e8c0b123a0b7c0ec85391be526c60048f23134a09645a989b09bab17ac40991090a5a026c0ed90d51d6a372e1c18259136131e663c8b1296fb186412d800c834f014c41288f3034d296e3a684490d19069e5988511034d26ee28886388c7f2cc428881a90c7d26c67868958926b17747c341db8cb612e46e54059839e1bcc5be81db126a149c35885db102a1c9404d87e51e46153c74e8f610b1e05dc033838300b124d639384b10a3610942ec84e283fb023c04883d683b72df437c81cf0de61ac40ed8a1d133e297c57f8acb0e4a026c7f7881315ea1ecc4a58bcd18161f546ed8a91126a29e40ee831f198635541398e2a83b7076c0e78b7d0de611b4358872501363fbc0fe899b14322b244098af30faa2a3c26588d79eca235a265c7b312a624744a88b5f12962f342de8d270c72130c6ea87ee83fb1c9404d8fef0d62204c0fe8a5514b61ecc4a58bcd0faa376c5278935149a132c40a8a5092f3003478344cb8f66254c48e894b1816248c4fa89bb12f21c9437c8be706363d2c42589390e423cfc3328857017e388c72082dc83fb204c392809b1fde1be423686b10faa07f4504898b150e24d453790111362330c19289151296248c60582db03b239441b784cb1c1124d639280091e460b3c4d2878104b23fc479d41fd9de21c9437c87b3129625444a98923179a302c5af891d182a376c68d81fd126a16f43f786391bab) (q (ReplayFast.packedGroup 6 0x132e358809b0fca177c4d282c10f6625445af868f0d1a07d421b8241093602245a2851f09f21c52079c81715f229f44f289a7144a11b4358874d0e9e150c2c785850f662b3c8028adf129625242658923179a308c6ed8c470fca1c6c4c68cc51e7e056c0ef8857104a03cc59845438e9e1d3440b8af914fa0cd402186b10a861f944c681b90266039c3d98949168e1fac0c3454393ca289423686b10b7a176c4d28acf0e661ecc04d894b1292254c5e68c23123a150c0738c4715be14b40ed80fd0025150e0988133016e068c2a1863d0c86104c2fe8b40837701640dd9046929f163c2a741bb80b206ec58b46278a4e31fa0ddc1bb0c4e09840e780590dda1ac45558a7d06361ed44a589230046253c40e495b89623d924a7c8bd12b641fa45ec73d1eca41fa0ddc059103a189c13080590d622c2c5558a7d06361ed44a58923179a1e3c3f2871b0cca3cfc0ef907f0376056c4d38a250c5e167c0a4817d016e03645678413042e14f23c7c98d0fc9189e02c85d510390ae6399804905723c5c38b84ff0ef5098602c8b17039e016437686ef0d62189c1c5832b0f1e098445e87e512c6216483042618716205c1958043129e1f9447f89631dd60bb417a82d104c2036c7ac8b4518ae13541fd874309360b041a5812304220aa41f5494f871626940f282c10696084415187df05111e3e313838b039e0164377832b0dda1ac43c788bd0fca1c6c66281cd05da1e7c1c5894f05e9258e38d8a2e929f0e2c3f28731131a1ccc46d80d121c212e47ac48db8292253c4d848bd86560e2c2ed89a50bc20794857478f86560e2c021878f0fca263406b81b902fa04d46bb85851fc91e3e1c589a50fbe07941608b0c8c4f016440e8059208e073c358862700b21bbc37688bd0baa1e3c0318f230e36236c51780631e461ac44e785eb01da258c1688f2a92c703b40318f2307260bcc0688f2a91b717540318f230726018416781491f2626c44b182a50c1a184472d48bd917a411c3c7c5d5131a026c3c787e4917b164c19780d70376365a3c7c5d500121f8439ec51919d919c633887e48de70b3c1c08c1f0ce3419406b898c8c4f073c02c86ed0c4e207231fc51f0935189e35886268adf02ec2b746278a5a160430581670baa16d4889904709620024791871b0e6633143568b8c8b9b07940334415937224d210dc5851f96086c20d909c84373f2c4ab8fdd1909085e02981f9921e17320c3c30905f5059e3cc8d61213901760a48ff680b3205402c8b1b00ba149c2ed82c706c61e1c04d8167150243345eb416780ba176c163878701363d843c78527030e1ba40b382eb11d63c8c06d82e921c2010412084ad0069017602c8aaf030e1ba456082130c4e17ac0e78b07161e2c6c4f689af145a1ac4569841110262bf461c87b3129625444a98923186e247462f8be71bf209c44218847107a07e454081d7051e02fc062805c83f3073c02c8b07030e1ba45608b1b15a61ac4313881315fa1ecc4a5892318be17ac4a9891d1bf230e413889af145a2abc5f3884b12721c8437c816720c1061e40a8059039e2c6c31386f310262bf42368a670bd62c1c58789ed145a1ac455783250f6a252c4a8894912a625544918b5f1846300c48e8835004607e429b85270bb6155c1638e9d0a9e02dc1b18ae30b1e292c0d88989136e39c432081170222061c148821b042e199c3478bc909d6236c20a41f980b207e483e863f117907e602c8aaf039e2c6c3798a67064a1ac43da8ad308da059c3388a8082cf189c1c081f9134a16942d381670e7a22da313c8150c4d19c65838a6703ba2c3c4a589230cce102c4a88b5f13da26bc516867092af163c7544671974a3262313c059039e2c1c313895713fe0d8c58d86b115362a048668e110f6a232c533894b016e248c0118f610d6243343da894b0dd22b045e68923135e28b456990610df2204c57e86710b92263a54dc62700b2073c583895713fe22f645e906093ff2c6c2de85db0bbe002433849578c4e0e141c18f0900b226944ab46278c4e0b1c31fc059039e176c31f46799086209442788f1035238b2338cad315322abc5408365153518fe3588b1b15a616f454c8aaf160e2c3c31f8e3b158118fe35887b312922d1c3748d4114cd189e02c867902ce0b1e3c387e483f31e1c60f416780b22c5455781cf160e2c3c58d89ed135e28b435885bd0bb6177c4d285e10baa2b4c1328afd0f66252c4a889531246302c44d8b5f123a1c740b38a81219a388c1638ac10dd2299c80681dd1fc2102c3388e151086209431388e116aa23c431f85f903f1059e358805915a62c6c3d9894b179a0b3c0b3835f04ee2d5c6d2416780b22c3c0e78b07067e2b4c1328b1b0d621ecc4a58bcd12461c7416b89ff059e04dc0a8816719fa1bca0b3c2d70d621ecc4aa883512a624744a88b5f04ca0cfc4f689af145a11b43748a67064a3f843388ab1035e059c1ea80b7072e25da558c843104a386c42788f1031618fa338c7490d1a13b433849ff935e28b479283728cf31c944ff86791349255e106895695371ac454090cd0f6a252c5e68c0b16f20b6c56081dd0dd2299a4ffc20d01da255a33cc2590cf23c344ab49f3854a0d6a4cfc25506b125867378f6092b327cc4a54927801e3bba3c1cc2912950d2e19581e5048101661a5805920250b2e666891e80b3) (ReplayFast.packedGroup 6 0x40dc2048399068910263d9894918462d1c4a88b5f12962f3466643458f66252c6058955106a223453e8f0706ca31bc15881cd051209343868ea70685094e05e80230fe6176c3b6876b0a861bb437c87e70d62167c4b880e716d603fc5909051129625243ee8b470393324417d40bd8046201c0118c550a861ac40e4879b0f2e14cc29a87ff04a602f47958f2303c712c438840bd9642094c3d9894b072e1e6c37c87e70b3e1f7405e898d0fc216a205ed03f0811028610280bc800f1ecc4a58c0b206e255441a894918462d1c4a88b5f18fe29f43d98955106a09bc0fe894b1246232c050813b10fa21fc43088931052078c2d8800713ba2b2c0df83448b6313247b945a995561ecc4a58955106a223453e879b06ca0f5446581a3016e05f409b85b114560d0a204c7e50e26097613c825c84a71e6c4d285a9137107260e48cac839f0e6404a41c9804631542a186ed0426072412981cf0b6a03b42d984b11e4626340a38f2a839f008c4d285df0bc21f7c3f181e501361024042851f1cc6098403e82d105e60bb4066823f039d10260f284090ffe1e543cc90f716ae00347fb4409a1a20efa129c7ab2046076c4b88d5f181e00cc16880ad1aba16d42dd8703134a1f8c0f290d08393255441a894918462d1c4a88b5f129622346058bcd1246008c62a85430dda1be43f386b10b3e1f745908bb3113e1e5474784b7097210242da90e7026e1be41298a6b1cb20a2c1cc81c884a704dc37c8c91206e0a345528aa7138e280454e8aa3153e02544508f4b05f62ea41458e0d04a50a361b28f0703920a341a144099296302c59090371292308c5a3895116be2f342cf85bd134a1f7c3f190f7068205fc03e809d12ea102453549759296302c81b894918462d1c4a88b5f179a2284204c399081122865528aa7138e28046428a9c8683003404c8e591f4e242c464802712be0d04626489f9296302c59090370b3e1f9c37c87dd12aa20d44a48c23168e25445af888d179a248c3ff8397113e0efc0bf8d0b0b7a26943ef83db0fc601f404e8ccd0813252c605903712aa20d44a48c23168e25445af8c7f039a29f44aa883503fa09944a5888d179a3c1c1b282b107aa232c144815d049a0d0c09d887d10fe2184414800715fe2b2c6ed8af4800f25245a3895116be252c5e68f4f11421024003820305f122865648ac704da032a44fc397206e0a2c67e85b5026e07245528aa7138e280454e8aa314d62a7c7a582fb1c32376c4c741c9a06e07f463f826f039229dc53c89bf14ea29bc5388ddb17523d044ba82fa84a703dc59841c984de3c1c1b283430392094c44f88a099fb0e5c2de89a50fbe1f8c86881cd18fe33365528aa7138e280454e8a6b190b2a7c854834197520d0263fc1fd18de29dc53c89bf14de29c46838ba9081637fa5d9c7ab12e22ecc6af47dd98162f344918a8f13022a444fe8a8d150e29a454187dd0636376c7a58e171051315629385db0b6a160407690e6989f140c27f84030101311e87385ba9857140c7724c2988a63c3a60ac1e71c252f2622b9026971b416c03f4b57896e26e25a0c52d0b6a06544b8432b865642521a0c40b11a20c246aa83411a2d2c363bb87fe960b0b041f54ab18f5633a254dc7ff145f021c04283be940707ac2ee856493ff350452644a78312129a4e7c4d30b7526f662a8f61032e40d24dbc653207e1c4c4b68682882b12dc20a49b18f56357a4c7cba912eb03dc42849638aba1a4246bc00f1215231e38f8a02905f20bc55c48bd88ae0b2c787473d8e7a2b72417caff18ba2b62416c48109791cf65548af7148a19be0d882948c9f0d9446b4581a06215be29385b5206a155a2a1c8030045009632d84b90049132e3cd81511a123c32243c06110590f963cc82ee871b1e6406b906484c314cc4de41f981fa00ca0e7c599093501663fe8f5d0b75008e02c8023163106fe05f8856836b060c0da4135a1c23d82011c1cf00b22c0c02c8023162d015633288570cc5008e02c8b0b00b2411c0fc8059039e1bb41308055026a1c6c4c68a7d0d6206fc5238c651296248c0118f3f071a149c7b08e9d1cde05dc62a8c2b0b7218ac3838f3720fd0e3638d8a47198a077c632894b18160c844f289a7144a26340ad8acf20fe104c42b833f10963b84463881d07920dc20fcc059039e1bb41308055026a1c6c4c6815b14fa18bc358859f144a269c4f28a4706421ed44a58923179a008c3328f3f0cde077c567841310ae014c0fc8e44837f26943999046826b0164823809b039e01643768135037e0e34031806509621cf46768515213e1e543cd8ffd189d0e360e780590dda026c09a9025103a22f43f241bf826a026c02a81cf00b21bb429681bf204a12c46768cf70b72121c24b879512e906fe0e780590dda04d402a881d013614b40ed860b0b023dd42da81bf0c9e121c2b741bb968a147c27c8710826b176c2de805504c20164358882e81e70964786405580b22c5c02c8b0b039e016437786ed03760984823833501e60dec1c680550bbe12c404d84e3092e145484f879b21c20f946cb40f3934e289440b86b101e604d42c287b3200a2b7c4a889491ae23654223844916be2dfc347413581e6205c57c833500861ac42658731131a06e409a813302d6039c3d9894b12a225244918b5f1846008c3468c47086e2b7c24d8beb0a3d))) (q (ReplayFast.packedGroup 6 0x37e4480890512462f3461b8663172e31cc23c827111a9064e4068801200a2c2c58c874f13ca269c57c846d1e321fc43a68193148e06c46d48e7106da069a0c9c6eb032606ea7aaca25134e22e44818f4f8abe11242238f37874a0c0c4584f059e0a0b4c0a88f8e9e5712e41314f2587763c6e1de904e9e0b1db412d807f0cb612e438c4ef7901a2b3a262c65b0989396e0df82da99731cd433f8e5b19713bbe0f4829c87571cac6cd88a107561a0a772c9a50b690a761258247053a0842437c1b1061a2ecc43782949d07194c7414ee1901a2a5276dc14702f935d63958d1712da1c4a0c9c59500861bac6e3862b033a064c6ba493f801a003c49f4ed589b6147a769c0c70a793b1e6528b17194a2a5c4019086974b1adc5d24cf58a4e33d2710c0431d8d1c363958e208ddf1c343774eb785a63ada754c5db1d51005e04780169d4f1eb47534e5b8dba3c1245bc733116d38d62308e5a9c5b196c71a4e1b865e38b2458c2fb01ee03d47f54319863222c26f1c1fd1c35069e6f181a691a300744684cf599ea153a46dc8db00cd280e2938a029d8f163c87c49ff96a627fa31fc0310c7d073e2ed81ce9d6f1e7489643dd859e0f72754d0d91ae1005e00b8fcc9d4f2dac7d24d6f859e35ba48cc5cb12313a861678ef6966f419c59b497780ca25da731c54d222d396e32c90aa9ca3067c8404e478f4e423a71ac79b213138b62928fd098cf16fc6334e2b8c2e3b6a0b3c79f02cd086e292821a86970b041a54e1fa1be08321edc3db01d938663d58f9a9c2b1eac7dd4df38a563d5a6e5c7951fc533a62928ce89a2b194468a4dbd8ab63f4a6cac5271d4134ae3d48d2a93bf0cfc4ef4d718bb637ca6b0c2d720d934b62809054994f021c69647378ca21cda0c6c18d194d25ee1fa897a9a3b0a1c68e4a1f866a287a0eace2710a607544134c9d818e32726afc08f01220f6268bc72b1c6934260d4863c8e9f0e9c3a787f099fb1acc6ed8f4b1752210c427874b8e9608143474c478ca61cac33e8c470cfd2dbe1b285469143194c3958d9b0cfd06ee19b85950f9e1e543cb81bb0e5619f433f842703ce269405041bb866e16543e78795008620445b785df134a1f7c0dd88a10946315c38b4b6f8b2a1f3c3cb85b3168a2dba086c4370219333665687e502da0e52656c4d50e8532964008970993f292c5408e1f155d0c765818a7d148e2afc18e8a6297fb39ec5fe8d9e96cb2c0455e8b6514c11af655f86bd14c532168888afc98ff135433e4c558b2a327a626d08b1cfd311e8458c0fa20a25b438b4bed8caa19f25d9c30d19492dbe62b849907f613ec2354b41814e05ac0704a2b95fa25d63e88af6800f001c400897493ff311c3cd871693bb2b3c78c902a931f33b47914975800e25c6406909092672b3c489c411157d235e15482109143022412b80491da918fe01b80810c7d227e2088ac09127003446b431192660c440778f548fbb14b43ee857090fb06c408b47dd8ada19cc3ee4747957a1d1c56047dd8b663b4c2dd473d81da420a003c0070a862c5a0dfc0c7037d1c364d287df03d61a0a381c4ff09791bbe7b0848717262fb43f245a9952a2c2c5558d4114c512365c987e50d060a0c1ca440995ba2dec522434595ee06c452243418bb615ba02fc95318062be45678aab14fa017c523428d861e2aa2130c73d0fb2083a129c989148d083e5468a83151219bc51a41db91fe1f92003c0070a8620ca05ec2db14f9028673685b5050605b403340078a86001c3778023100e194c39583ab0d0607346cd89b50e261ac480a895116be1d1454a80a1154e32cc52840a192922d1c4a58c0b18de27fc53c400780461ac400383ab0e56194c60a88070d06269463c81cd03d239b43d98395129605b460585b50a6a25744738c6f126d001e01188050046201c00385350a66150c0094007804602f43b6876b0e8a150c37682130df21f9c358859f014216d407685b30fe604dc38484b10dfe1e8404d87e51e4602c41b1897f02da05fc5a0806716421ed44a581cf0fba2c843da894b181640dc4a48c2312a22d7c13286f9000e076c55389c714022a745518a9f0d1e38345d48b6e83b71ed44a58c0b206e25246118b4712a22d7c1078a7913f229c4347868d07320bec22381da841f1ed44a58c0b12aa20d44a48c23168e25445af888d179a324414641cf841e37ca050c023017a150c2de85db134a1ccc12983910fe62a5435887b31292308c5a3895116be252c5e680230eda08440f285430dda02841808f7d05da0bd402182d1016e090429e8049122502862a186ed00461dac3b6809b014208440f287450d62073c1a0826116a610dc24680490d1a090456d832f148632945534341a09a1c2462341cf801a003c04c81cf189a3e9c485895f119207cc34782fb0816076e5d48b7e814325c40ed810116d5001e3d9894b18162c8481b8949184625445af8bcd04ca1be42cf834102fe001c53b8a7913f226fc53a8a6f14e21a3c5d488210141001e3d9894b181640dc204895116be31bc1a28c9111961ecc4aa88351292308c5a3895116be252c4468c0b179a0f54003828c86831ecc4a48c23168e25445af894b179a0d02003c15d000d0d1600f81d70d1e2bfa0edc1db006625c2129c7e3134a1ccc2ed85bd004602f437c85430fce1ac42cf82530f66252c60587dd1642) (q (ReplayFast.packedGroup 6 0x177c4d28435091e1e841698f571a060c5c5d3c9a507f616b435284950ef10c5e51086d70f4a098c2018209086e1a9c3a28aab15be2be48028b19174e0c5a681c98d1a052d9e36b87a5041a2d9c29985b30b6a3d761fd814f1eab1aac4fb86a496cf1b5c3d28f56837728843d286510d9206ec29687a105a62df47dc86ab0d4a2d9c767820909fe12e43bc41bb94421b2432887a503763d546264daf841a36ba7aac0870842082a63fc4ff09f61a92626c6a70a061aaa210c65111ca419c10685b50b66052425b905f18ed06ee51086c90ca21e942108c7f189a0c140dd4c4d8d9219443d28401134a2fac247841d1d6e1e82200c40102922e4c33e91310fc906ee3958d17189a1f8c4da81bb0e2d31fe32888e5189a10040a78149211a2e4c82e901f0cf931363958e6d226219f2210ca210d9219443d28f5d18fe10841828c4c98ff288436486510f4a177c4d2848f0f422fac21690771d9d1086328820d080205245c9867d084241dc7aa44018b6e10042688c7e989b1cac68b8c4d0cf93d7651086c90ca21e94472820d1eae32fc3a084209eaf11947aac0350d553d3e2dd815106a637e43d04f4789fe16ec0a88df9189d3cae13d8f0c9def12b42714e858caa01fa739cc1d00fd39466d78df98caa02026d7cdaf166d30761698c1c9b5f10740404d6b84223e8a6b4cad915722bfc7d58a5c99ef0b3c5f9835902920544721854099db1e5c6d985b4992f083412a8cbf00fd1cbe32982590e5e1c5a5b2c7d1159a2d9453d4a21901e288263bcbeb0cfa135403346f18de23e12639ca7d124a2aaa5f5c681050a19f25e8c083010a3caa510c80101112786296887500420d4c5f549d99346278451088509337266c4ec8a1910a12df601b80330aed0226408808895771e9c2c18d6a93e727cc1af4089901a02223a3cab915761d1c4748a5296cf14b472385ba832714b42b685710ce6064a58ec4a1093e135c28f4a5b866e35a24c7c6650cce1c6c202898e94471b8c1988eee8113022484849d3953a249453749918d863e8a49dc5bb18ee16d2291c5b30a0e177c291492f9632432c44e8967125e2d9c585492b893e0fe4511430386060c2c526408981124122494c7e509c63d92492c30305f524860f38684913b227448dc7d120151af635e8b0a920b325c3f28903895a3d92210c67d0fca10847b248e58bc226945c984c583ce19fa0c9c0bb0b7502260c987a70a5a022416784c50de502260448ace91b714b42b686730b65132e15082488577137c21a40898576064c04487a70a5a132c3d088db0b061ada265c79d13a605444808beb06be2df426548db91b60c7618e8af891b71e9c2c3852d0d6e13145b680fd02a224042b88beb16fa3c32044c19311b6064c15d87a70a5a23943ce865b0112160c5b6815112023c34265835b04b618641e249018fc63d942588bac8113064c15d88e50cb61e9c2968041086202243e58b6d02a22fac2908185120615cc2b68f0d033a096c5b540898cb61e74296890102a22fac29089031e1a132c1ad8089009218647f3824092071f8c7b287e119d924063d38b6d006a01fc3e38fa291cb1e9c29687a10d6e1f1c3e5858300820a740448daf00c21ccc82b82b91e2e12dc739824891b70cdc2c387a70a5a1f3c37586b7098a2db407e81510ae62fac23346b78a5a0b4c5b684b90d6e26343ef8f008d6f00943c68d0285771adc329872b1eca0aec3f248d58376415a396c4210cf9064e40881928d6f194c39684b10d6e419c84f48b38fa22b72454c1e92011064e40688010326412244ed0cb0fe1064e40681928d6b2abc0d88a4a832720043d88ec703261ad43cd865b0de520c646183c48de70b3c1c086f301e6362403f88308de7269460f873111b51ad635a87b11d8e064c16783810de632dc17683330f822d043d084c517de14d482e883180fa0f12379c2cf0de607bc14290bb1b111bce1c082cf0662079417789a50de6307c5a0873111b62fbc299905d1ca20f1235ac7b11d8e1ad40c9474f86fe019c0a483dc8d6f194c39684b1220a427c67b90b3115216ec0a8911c8d6b0b3c1c08801060a1ad43ef85df0bc226947a385411bce14d40a88f0d0f922fbc12a90bf0d091ad61c08c1f1726052475043058ca61cac7a38683013619fa15dc9a504b2415c85d81bb8b5a0d720c9c193101a2b7a0c9c193101a2c2a0c9c1930f623b1c0dd8745101a200458c90cb0ca61cac15d87110e26422c12c899080b31c64833805885771cac32988010dc2345c33e841d084e0aec7b28304899b3bec12f41bb900206ec4b3880d1632401478c87f0862f17dc67841bb83763a1208ac4470d1900fe01f81148377087c77b8801120622e447c8be50375087e4068a7c837720345128b19200a3d3a0c9c80d14fa2034581880d03262aaa0d6c1ad0c79064e406819315bd069e0d4864083273bdc400880d161640140c98a6303ba1adc0d38c5d163a2e5a0d3c31715f2401448c8a25134e2c6458581a7119e246c4b387d11e321fc40dd84391c12131c266887283771adc0ee831710622394490892912560db46118bd1113a22cc2af8ddb19d61a2c412893b043d069e35b81dd144a269c49288b9125e199c52d840b1e6d064e40688011dee2be48028919161628944d38b1904263d54467891b12ce1f4458881931bde1ad455f855f0822) (ReplayFast.packedGroup 6 0x149c75b8eb1199d3ade75b85db1af6449a792c7a90f12322c34a8cd10ffe13547f94eb79af60c7429386590a46003c0a785db0b6935ee3d485271d6e19443d082d31af61ea475b86510a4e1e8416988010c1e36c403f85db08463d842a7859b01b2240e5c987e5120624a275bc61b04c6200437b8eb720f6026c59d89a921da312a75bc61d0c3635e4400860f0a4e176c75b807f02a21a84757854e9d6f200413186f70bd61ac432c90ed1b2b10dc58b875d8f66252461184cc84c71ea42938eb71e563ac4131861b0c3a3c9483b875d1eaa3d144ed8b9d00fe05446ca4f2b8ca2108c7ae87a084c70c748588eb101ca098a792ceb70f52186c30e8e0f20ee3d5432c85db13813ade3d48eb7063a3c943ae87ff077a3d140728f2b1ee708342594f2b9e8a149c2ee808102a216ec27984fb0d52082c1618793050e3caa072c7a90cb203927aec2d30ec53c9675b831d0a4e176c77fc5b50b6608340a7848100253ade50188031d6d294e35f86c114a5280e307861d0c361ea4400865117d61a042b38f55140607b46258b8f04123f2275bcd711002183c2cd85270bb615942ed861b0c3a183c40085270aae033c6d887a90ff23d1403f865908be1a9c49482090e363ffa2b3c61b0c3a159a749c2090d5138e67d38095124e30144378e389ce706bc1ea4e4785ba29f271fc2cf1b4a0df413b835e9c6b1dbc54d4dd58cb211926cfc07f1af7312c0094d79989620e2681c1b1146932ee77f8b1c9897186c30e800e80630034007803082eb07040b881750aa527de0a682d49323004416a89e2899726444fb84ca974f033c2aa4b678c363c925b2c3311ba90c46523831114c52cee0d9809a8d43149c0b98f60862311046bd81ff06211a5e3b48c4a8acf11947aa45018f4a2cea22fcc7f07f63d521aac77100fe11544ed43379002038a18ec3bb1a550ba64898ace833f05246bc81c1025903963b7845f0d49038e51080e306aa196432b80e5029e067c4f540e5901a204451080e506aa203c5b381510cae1e740718bf113de27cc51086d506aa19445b386970dae1e6c3d283810f8e15cc07e831c81cb28841aa86510cae19643ce879b01c61e944078ba70d42140401b8f450c56054422d856b0ace27cc05a87cf06c60ba40bb830101ca0cdc5b24ba794420d5432b86590f3a038c5d38087010205445f8c3c506c12e9e5d3805706a21aa25d3cba71e8a1aa403f82a318392e9e32582a71ce527ae041807d05a60d82499c4dd0869247e4998b0286ab20341aa49058a021414352435594421e9448f80e306aa14cc296880f13d50d5651087a5123e2e9c0718355029e067c03e904911aa2fc2266c55f15bd0d5651087a50f42247c07184cd06aa203c31587c70d6d0d5651080e30f4a247c2668f7f211a203c3158fb91c6a32ec1aa849506ba26946818f6486ab28843d2891f0b4e16bc482840309be0d52681c4ad0b7113363d2880f099932ee15182a71c7d13363158fb91ea90d862668360974f038c51087a5010e44cc28085050d4a1b5c1054b8b95b2367c52049cf95c62a046cf8a4a849f29f45678b03148e298c1278abe81c7203c071472984b21ca438940e3901a038a11ec151139e0832071c23d010e021483c80e292272c0c489853a939f273c65d43538a6614d43b143179eaa015c5c586a6847b288418b823c86a30ab43bc423d9442038c3d2891f047a14cc82e807d20f108f63d2891f174e1e841a985b50b7617841a88f7f07f608f415682a91c7d0d461a888111a063c5c03e8f90923f14d448f4ba78f4a1d8c29987a10b460d4c2f085bb1a060fec5d340e3901a038a627c1c503411d8e01a80370d55168e2d985b5029e3d541fd803681c72044071452388be2cd20ddc00f16f9038e51080e31c8e14b40dd87a50bbe3d942d18463219e3a4c2c18d3719ee148a2d1c5df0a5a1e942d18657197633da2d1c9a50bbe14b43d288d51aba32ec75b8c4f1f72168c3b18ba69c8f14b41068c4f0b6933de32c8b7c989f3ee472340e39442038c627879d0cb202040a8820d1df62692627c0e314421e940438085189e1b5403d87672091313e07181bb19ee148e51088d5010e02143d285df134a10d424787a105a63adc627845f0902148a67bc0e319ee3d5e04380850a6612042d94cf781c608340404b6596ca2c625d3c6ab0d4a0aac3bc494d8f4a1b5c10486aa8a3f03b400940e39442038c18bc657062e177c65d8b66862f28841068b6681c70c5c51087a501c6269446a848f0f423adc28f86d508aa3b3a3b1c9a5091e235420185ad092a08f228fc0e303760c5c2ef8f6519ee16f45678a7d188a298c581894d157d038e51087a5041a2e1c07186d51ee5038e51087a5170e083418b81bb1eba011c1068a210f4a1e842da8f57059e1f1c0a48fe50f92038c098831d863a2b3a18bc1bb14421b5c18b8ba70f36196432b8f750bbe1d8c28f8cbb006e00c424e4f75841a16cc80f803700622d1424e4ba7862e288436b87a51eea269424787a111aa3adc22a8ba70d56082413148d58bbe3d944d285e1131a096446a4f7594421b5c3d2820d170e3dce7ab8f5d8a663dfa7abc7a10b6616d47ae8eb6970f2e1c3cf8f930e6212c43f291350b6d2e1e3d08eb5170e1ccc3f2431794420c5c32b8b671976177c1064b678cb2004a18bca210dae06ec3d28b670bc2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12f45d6807e839f149c21284d5039e16e2494c011083632340e7849491b707ac709414d829a16ea1a0c0ed0b6a119c0ca8bba826b149c4b085b4825724a409588db000e04d429385db0e7a0d02494c8db026a240e49a85db0e6644ba1a0c5270bb60d0407690b10856028468b48db9006200458b812b0bd6185c55f8b0b15be1ae475c45138fea1fe43fe85db0c3a149c782851318961e243d08f931a861cc438a8cc90b7122ee0f282448d431ae455f4135900a04d22d1caab15be2ecc5234135826a159e4008076826b176c09a452185860794125416992861d4a09ac8030269050e35986b9157104d60958527026a16cc33985b50a42201c40081430a4e04d42da85b30256168c00381690ace436c45580850d420efc3ff46a189a21e54309814720bd1a763db83991695184e5c980670fca0a0c33f41699d6205a22d1c1350286149c77f434f869e26843f24143900e050a290c7ab11b615dc2bf80ba8287200c04385210a4e04d42d988ab010616d409588011ec635c42b780b702d6029c1dd8c971ada037c2bf8143120601fa0a1c3bb163e1ecc4a88b5f1616050c3a2911b0d19050e3ff87991afa050a09ac8030269159e29385651ec2153c870859b01b2033c63b865511ce257432789368aa332c45c18f3e826b176c09a4415865e371209ac801162e200430b860f026a10544038ea90b3615447ef842b0846159c7918013028e2e4a2b3c8010c2e183c09a8415100e3aa42cd85510846004c40086170c1e04d420a88071d52166c2a88fdf08561fe43fe861d0c3604ac0a3800d1726019c3f2827904fe0abc0fa8b0b15be2afc6f78aab14fa1ae43488bc11875154629385651ec2438406c80cf091a2e4c32a87e51a9a334220ac1350c1e36c430b88010ffa10547078423138110562938f610a9e166c06c80cf1726240c494878900fe16bc1b041358bb604d430e812b082a3f7c3fa88bb090325fc0ed8daa882b04d430786171002149c40381698aca2c5c54a8a7d0c9e2aaa09ac5db0fea04d20a1cb1f162e1ecc590894b1816391a09ac12b026a050c1fc865c828704ac400860f0c2e149c7b0854f016e166c0948127100e2c5c2b28b1f0dda1ecc590894b181629f416e82df06c607343f2871b053a3ffa09acb67026a3f7c0a48e0f175a1014400812b163e149c3d087891ebe1c6c58b87b31296248c82941358256185c30d84690c1e200429387a11ec635c4165859b0f12036462584030b5e12b424a8066825704ac09a81690c2e050c2ed8fdb0cae1ea42938b3d0b6a26f40cb8b3b062d050e09a812b0c2e3f6c0b483db0a4e050a0b4c7650cae185c18e841516b23a9a09ac12b02d2120409a87a90c2e176c32885270f4216cc2da90db016215bc7dc9106890305a409581350bb626c43d486510a4e1e8430b85b50d2a065c05884b31d4d04d62ed813484c71ea471a41698bb605a409586170f52149c2d985b51d6215bc6a981951f722f7a0b4c12b02d2185c3d4852704c61dbc11e8cf70bb61ea42d142638c2e0c745ac8f450bb63dca0b4c5db0256185c3d485270b6616d4758813502d21a74883858082d3185c2a841358a4e185c2da85b30f520c74106814f09022df2095c527026a04ac2e8860f17b62cf40768fdb032e119402b888a825704ac2ed813504c605a47ed83db0eca195c3d48527167a26f42328b3b0d4905a609a852716ee1d9432b82630f52184c35089d513962cec0548f60825704d4131852702563f6c1ed8143a1623f6c2ed89bc825704d43b2865704c61ea4400861b0c3a333c3098143101623b40b4812b0acd05a63b2865702d212e4232888b05461e1c38941698cae279a0a1c61b0c3a04d432b87650c26333c131880102861ea488f8f54828711941f98d7b1ae104d64028c450ca205a409a82630f52200429385db100e16cc0a18c7f115531164028c449a633df43db4c458bb6200409a82630a4e16cc75885651889333632c807c988b149c2d98eb10b6a1ea440188071ec60d0466680a7010a019425e86591a6105a62ed816916761ea429386510f4204d413188010b6a02c42b7807d100a3ada59dc6770135050e29385b50aca15bc0a1848c8d2b149c2d98087010622ac2b741698bb620140b445518f5226f43ff41699002149c09a85b31d6215942da82630f523d8c4de80a70ffe1a546984135900604d2095c0470a4e004432c845f13b643842dc83f30aa2054c7f285650672166c0b4812a826b2cec35085db0269280e3d4877104121a9c6ea86a88d431ea43288a030846159a09ac1350cb21a8430e909a8d43200430782631d52166c30d81350cb2119459d877100fe201c35480cf03ea082435080471fca051c785812b06022c5c54a8c450f7625245a38c9105f104d659d861d0c36098c3d485270ace3d5422f83f302692cee2ed861b0c3a2cec6bc4cf589aa1f9259dc60f04c6200479286590ca22cec67a807f1d5e3d82792c7a90c1e098c40085271d521e846bd90ed0dee3adc3c480a901621a8275bc0110846159416a4d7b8a4e34b41f983fb0269098e3d482630cae1d947828ccf082a3f6c1de8078999f1ea430d861d00f11a7e06a8e3e8a471964291800e84c7200c13143578cb2100c2dc869f06ae0aba131c2631af6333c32885db0f52149c3d082d3063a16cc2da84b3029e003c7924ccf9af6) (ReplayFast.packedGroup 6 0xfe4218419f8fca1c6c62f8abe82e7067c2dc81730776125430b828b0bd601fc2568f6500ce3da43a1815b0d022c5c55581cd16421edc4a5894912a6302c5a38c23123a40dc53e83171a360b6c16f836d016e2b7c0be8f8d034639c46a78ebb10a1067e30b861b08d202c42d781490f420d3403f87e508062e4c15d412b84c60eec30d86170256004460e846505461aa2095c61b0c2e187482e82631406011c058859700fe24d4095845f20ee16e4084819f1bea093a131c7f50d6236c430b85eb20ba098c04d8f6909c63bdc2d7807f05a627cc1b18b1705371ecc4a48c23155629f418d835701ce0a6a1abc8b501690c5e57a8ab718ba2b5a14dc56115bd0a1e29e8ac684c70eec3f0826302a23642131c3bb0fc24174058807f050e2e4c13186ed00ca125414089a1086a16bc1ab42878d620eec30b85eb11fe052433685b906ba0fec15186af162e1ecc4a48c2320062b7a131c6b10c2e17ac5c980670dda32b426f89351b2a100a107c083010e1ea47ed8657062d073e3c5829b0e2502c640180b0828f010c4c1412b8f52276a083c043048903b64fc8ebf13e902c6058860f02562f6c2c480ed014e3b0a076c1cf0162183c2e8851e8163073c09580ed084a02c408382630a4e176c39e8432820f02c409580ed084a073c29386170c3618741da82d101aa00343b6820f1be6041c05a85af028e019c6e68287050a3022107c5dd0b4a083c6e6443381aa04ac2ed88071e4600246f981c31db62632058c48704c604ac0768429080a073c40085270bb616d4403873d1c3e37cc2c080b1014e2ddc74b857b092610ca246c6c114c5121e0e7861b04c61874006876d1e0a185c076812b1002176c4038df3091a13242148b1f0bb610145909051090e252c38d8c0b0fca026c1b1843314fa124c16e80b71d2d10ce58f833b0866132657d8a7f152e2b845248aad07322ff2219cb21090e1c6c3f283631e6a0a7453e843321f9123609585270f52195c5bb80a91d2e11fc24886a488671ecc4a5894918162d1c16d84331df207745188bb314a1121e3d9894b1292248c5a384331e7e2b6c5218a79154e2a440778c588867250c53b43b581da04ac20d8d9e84c704ac47d80ec841f347479740ed8bb603b20a9c33b048503b610781cf0256149c59e80ed0b6616d4258826312ae121c4758e9d1ec202dc0a983b500fa15ba1dac1cf1002053c66b87c3076a13220a9c0831e0a054a131c20f026a04aa130cd61164229fa107c617039e04ac40085270bb635c47b1858f0a26438425c84b104c2083c243898d1e45083e403820f0ca612340bb8e6c841f02dc40385eb163e083c57d8a97155a2b844378a48841f1ecc4a98c031292308c590820f04c6193c73b426394ea28cc538832114d509865bb81db81521e220e7c80510022c5c09582610852073c2198263084a398c29385db0b6a16cc3d181da84c3098c21985db1ec602dc0958e9d100e2ca47be87b712a6300c130426390022c5c095863f085210cc73181cf1002176c4038e970d2a189c249849104c62c7c3d98949067608445a38fa30b51098e31f8527039e176c2d988ab0866201c13146ef8d9619445f5466f89f60fec49d463f8bb604ac0e781348bb30cd46d341358a4e253c09a4433839e19bc4948433105a04ac21482cf0bba17640f5837d0dde26844b08da5001e152c31f482d839e24a43378433059e149c2d985b5029e2664032837d13422584416492990022c5c49481cf0a4e176c80f49a18776267a448cc971121266665f8012925320040e7866f13322c7c0958b290bb6201c74e89291ec5266616785271916196429385db183e16cc47584d519a125fe34186b1039a2f524b0c12b085237e459b46ef877a053c77d466f8bb6149c0e785b502920834095901f0cdd073e40081cf162d0c860d8830d0529073e2ed81cf0dde0c82264c9271f4e301404a831503621324593495d8ca2322a377c6170256149c724858f085223ac2438f61016e187430d88070dde2e4c7428c1f1c710c8609581cf0852201c7b080b70a4e39242c7861715f22b7c53e8a471556319419081b10993254c6018294839f20040e78b1683b73c8c47f87431a7e12020e7c7f90bb6187430d8d790256076c0e782d111d603542128fdf028e019c240cf2300123cba0e7c12b039e106c03f41cf8a4e200409581db0fea13240e788070c2e12047b044c98d620d5458f448192ae3df405b87bb12a6300c1078adf15f2291c4378aaa855f1324261863884ff115420141db839e04ac29381db1be6120420284251cc63f7c2a98147092211fc24980670c2e20044038d311efa0cec53e894b1292248c5a38adf1286257438d87e506c609fc14182790ffa3844157824b03ea3204518495d8cc62c7c35482091ffd250e1a48b8a8903004430d85271ec2438425e84d5100e35343f241db839e18740ed84811fbd076e0958f610cde05dc0ed41cf8c3a186c0e78d78926f322c49ac65900fd19be293854f13323d820e7c1cf0c2e04ac4038c1f0fca0d8c7b28383070a10946468f631be602dc7be8d311296254c6058c0305ba29d45388a330cde29aa0e7c3bb0c2e04ac400852711fe073c4ab82cf100e35b45f7825502a21fd4033807f0f4219647908b1f125302dc7be87bb12a6300c56f8af9148e19bc55541cf8776186c0958929039e)) (q (ReplayFast.packedGroup 6 0x3c14041808716421edc4a88b5f094e14b43d589b1047a0a9c15084c91d0a113c03f8c2908be01941c187411ed20a242de81e70dea38bc6fa44c9877626c43a28087024a3c14296823d0f560c740418b1f0d1a10dc5dd856d1e1e040c376811f024232cc2658a62894f04ec24ac80315bd121e092831d08d3200c585445f934a32fa21acf6b0d160bf2200c9410ea50a6e4ce81e700cd071e2fc8f528277200c09d8807155504ee09d81250536001c0e388330517020c043876d0ca61cac6c790f718f22e3482e8ee4838f094409d829b1d8e0a2c3f3859f163e1ecc4a58949179a2d1c6118be51d760d545128b0b152a0c3c69c8003038e157a001c5f50732381c001805086ab1ecc4a48c231d76252c5e68be5168e25445af8af5142a2a341aa855f1ed62ea4253429b85362c5a1a1c2cf07020d0a14dc3bb1e0a04ec0438125053610041538c1d1d0a10d4227cb0b0d421aec18b8a62886b0a6c1dd812508020a9c60e8e851ada1d141288f05067e04ec14580870b3e1ecc4a58951129225545e68b5f18462f9475d8435161604545128af914fa17e42fa868f130a3274424868d157e21fc2ae8317027a028c50b8a62886b04ec12887b31292308c4a58bcd17ca254c48e895116be049420087450abe346c5858433838e1a3a200c3bb1e0a021c3ff87970f3208f41a1838507063c2403f429b84a20eec78283c9027602c41458b1f086a0a9c6b6829b16220f2459087b312a22d7c4a58923179a2f944a48c231d7610046058af90bf228942194401943a2c2457f871d080110d63d9894918463aec4a58bcd17ca255441a895116be302c4918f0507760cfc1e4828b024a02c43f3859f0ffe1e641a183631eca0e042608b211abe0a6c2008ba9168617e4598888308672c0c53e8431993a33f2200cb0915ea2bfc53c85f90bea22bc64e88508537156c14d43cb861e1eec4a8894916be2d1c08a8e0686cf1ffc3ca87971d1d0d5e5a28fc6868722444d089a4862f1b94472840084cf200c56741c7888e11245bf85608277200c4038aab0f521dc40928d2b0552020c18e831704a2200c5958357162e0e5c145859f00fe0274028c5f50bf20c3c3db894b129225545e6888d168e308c41a8be51d763d040fe8849109e21fc09d8a9505f2071c5d980511085071e1b383d304ce0d0a028c84910c61edc4a58c0b179a01442e48ce51c6e03240e38c6e876b0d9c41243178022196418b86ae86af049469582a910060c7458b830f0f6e2524611855f086e222c41943178a660fec5ca425190060942092c1250c3a186c62581d3801a3de2092c801100e200c09281d306ae194c58f831686af049478281d31d8e0d5c3588b1f0e56228468b90f714fa07344d28e6d06c62c846aa435783a60c5a1a6c72b170a345a18bcaab069a167c3f385eb0c2e0a2c09286f91e0a3b1c3d989491846254c48e8d1b062e2d1c4d38adf161632442248447061e22c21aac02f15ea11242238e06869b17ac30b81251e0a1d74763431793862a44544855f0ac2112407b82cb91062cc20e9c803162e049432b87a903a61edc3d986b10d2e35ca0e9c1250c2e3c142f58949168e308c5558a95099a10dc44581f519220c3c17c4125900e0492095c6bf15fd0496401812501620cdc4194125962e185c56f812503a604ac2f582cb0d622c2c35086bb14c607a459389491846332c523832f00860a72165c1250cbe074c09582d701620a2c2f58acf144a279457c8aab16161ecc4a8894912a62d7c611891d175215842af8c5d17ce111c127c7b312a624744a48c23199603dc07a8b3110be2374064828f055e105a092c61715be2c440e98b1f01621ecc4a48c230bd604ac567855f086e252c5e68be5062e11b44a9891d1a3625445af892315f22c2c5818ba90e3a1fbc0cf8b0307760b3c1c08bef183e26840a8871b0e9e1fd40098cc5083207341dd905d059e186c058838117de093c65b82cb05da1f940a480e10252049476a849a862f1ecc853894884a302c456741d3962204ac0cf83bb059e41745f78151126d04ae58b8617025602c414585eb159e28944f289a715f22b7c5888aab14fa2c2c48c8c3b129625444a48953179a2d7c5a38c23123a157c2b0844903a61a247c680f50396286c5988251062d074e30b8adf088e112405889a713ca2894567828b0bd62dfc0e586fd0d1d072e2248bcd12323e3407a8a1b1662072c0e983179c1a209415dcf490c710a6e3d98953123a346c4a48c23168e25445af894b179a248c1458acf13ca269c57c8adf16222aac53e8b03161632746ed8ba9115e210c7c6884e825704ac419419f8fb22a52095c12b0536067c58b429ba0ba1ea4365835505a625720cfc3bb0ee21ea409586170bd6067c3588a7d06aa307415186a9086e2aac2668cdb1875067e0588771025611b430b828b0bd61ecc4a5894912a6248c5e68c0b1846247468d8acf13ca269c57c8b11155629f458184cd1bb6327418d88af086e0f2c131819f14c5098e0ee844f0a72341a0cfc6d91d2504ae095883282e72afc62f8b0282571fe43fa83bb20ba185c2f5824f025605cc0a882d313e60d8c58b829b0d422c2a0b9c3bb049e04ac131905d033e05ca127c9a50b4e12520cfc617025636c405885eb1d0a2c5c58f87b3129625244918c23105e2b3c0cf8f650fc2093c77b807e849f) (q (ReplayFast.packedGroup 6 0x1ecc4aa8835038205fc1cb86f9061e07f454a800380062c2a02cc7b312922d1c02c8af480a3005c128812501e600841ed8397100e200c55586570f520c3c3db8949168e014461986a680a30c3c3db894918462d1c32b87a91006167c57c8a951a720bec0fa80f50d5e10dc232855f0db201440fd8a6281e7200c4038aab0b3e1f9c0588021002e04944038fdb10060d9c00387ff0f2a12e409d883902fe2b3c6ba8b1f0f6625245a381c112aa20d458580590df20c3c0798003073207f2001c30f0f662524611820f12962f345f28b4700ba0be41e582050d16000c2af40f390062a5202ec39907420b2a02ccaa3090e0d54187805c8043005c09d81250042093c03c87c317a20ef407983168043005c09d812500f201647d383bd004101e63b580788043093c01087ff1f4e2f44079c0f300fa1c2c60e4059824a005c12781d500b2194c3fd80f391aa2e1a02cc01703aa1dac3a28125100604ec02c8b1f0f6607044a8894916be308c092813b00b20cfc37c87e70b3e098c17f8bd100fa14d407942ff924e0034007820f038e232434782050595098e04c8bd11f0601f4079ceb5120203ca0eac125002e0754127c7970f323ad43fb8d8883ab049400b87ff03aa01e625b906700f10756401813b1e3501e68348eb50fbe096438a40598f523f6c3b28657077a01e425b8b5700b1072e4238843104e098c07a8ee2833f07a4342413d8742017610282f8802f201c00b402f84ee097a00bc077002e200c5884017892a005c401819e802f005c18780a2802f049409d801708d209445a187b7129625245e68b47184600bc02e86bb0d72200c5558abf14c604f40ea83970ff6081417f80ef0395075609d84690d721aec35887b71292308c10781c712962f345f28955106a2d1c6058a25157e298c09e83971e820be40fa82030d12158c0778a4700863e8c197848d14f904f658f813b024a10843bb813c83971ac455f8a63163e291c021813d072e2fe453e832f1ddd04f658f84210ffe1e54227405d8f6e25445af874b00ba028e4018aaa80bb1edc4a48c23041e071c4a58bcd17ca25545a3895116be02c40e5868f022a32cc4018bcd067e167c5128a6316622dfc5ad887b05f602741cb80a314fa0b3c1c08d6d17de36b402e40a3993a04f405141cb900628940e58a7d059e0e0451281cb14fa1edc4a48c23041e071c4a58bcd17ca254c48e8b4712a22d7c4aa84350dfa1bec0778a4703aa07fc3458b7f14c60fc4197840b05da07a458141d581ea03bc427885d17ca1a4422384410aba286c5f388550192075412741cb8f6e2524611820f038e252c5e68be512aa20d44a9891d168e25445af8c0b193a10d437e81cb04060bdc246c83f1c49072e5e68be50d2215740e5420f8892083a210c4210ffe12342de89a50a76123c2028f46891b083472844218f2a1b944728dae862f053c1de87ff0f2e33b42ef85b4802f201c00b402f805e00ac2b189d0802f005c401883284c7213c5aa80f50f89083e2fa855e838300bc0158f6b13a1005e09288030f5204ec0588317072e0ef400b86510ff601e47b6820f04c60ce40e08acf15f22b7c5558a7d144e291a0e0c0470b2e2e6c0e085e102e20834084864c84c7419c23b420f8d9a108200bc317077a200c09d848d016204ec4018317072e0ef400b8acf08da0cfc1078a2513ca269c57c8b1715562c445818a631e360c3c48a86c109ca252c4aa8923179a20d438e8f41094e1b0448a894b12461c744a9891d12922d1c60588af17f2098c0fd8678894f129c38f84c984de3312253cde306e60acc1e9420f8f5204ec09280b10db23d1403d80e508b21e6c1078c06891b1dbc8274017900602c424680b1062e0e5c4018acf15562be458b8b03157e29f459084110d7e30e461d8e95051e07740ef82d912a217247c58c370c6e005c23e448d959e2c5c5818abf0917104435f8c39051e073405b8cb6890b1044147445f810202c47ab89330a450d0e58b848d16050c5e3d481250ffe1dbc18b85330a6a200c09d8fb7029e27aa18bc7a9024a1ffc3b7823d0686117c365865108ee0c5c3b1841d1be9117e1a187a9024a1ffc3b7823d100602c409d845f029e33342da85bb17de24ec33785bd0fc626943d083ed06ba099412684850d621b6474a8acf144a27944d38b171606298c53e8b210f66339420981bf1c46031c4a588431c0a2d52242c20f1d9d117e3b78fb686871ea409287ff0ede08f4401813b068619447db814f13d616d42dd845f07ea1f7c3f1868304ee0d721a1c125047a04ec0588fb7029e16d42de834306af2c5c58186bf157d0d0e48f8e94854f2b1c59c8af28277200409d429f802230a209dc13b00ed0a2e3288d2882770a9c043812510060d0c3b688070276001c1458b1f094e14b43d589b1072e0aa414f83db09922c2c5558b030f664294187894b1292298c4918b4705f6039c5dd857108ce122c2428585048a0d5c81544c98f5614b4058800715962a74564830f195e42944a5894914aa248c5a382fb01ce2eec2b884670b0a12142458249048a0cec1abc1cd03ca26944c7420f98ae2d141ab8cdd093104ee092880306861db409d80b10f5234ac32b820f05520a9435787130d621c6c3958adf08b61ecc4a5892302e62b3a243ca8d07322a8a1a1c833054f121c128812506860c7440188070776) (ReplayFast.packedGroup 6 0x10c0428e6b053a0794175806709b2136c3f242cb84c6046c19a804306ce365c165821107d20922165c11b06820b2c131833500860af412482d501fa114c2b4856b16f90d9e131811b066a010c06680d702323eb41b3849f08a604221b3cfad08320e1c03382c106cd098e08d833500861b64112826316d611641a084a1093e036c0668fad09f210744958c110211098e36c83350086046c07d819b036e01f46cb845501ae128424f84d7023b0e1c58280668237046c042838b0239046e19a811b0b0a0e64084422584120af4124411d8236098c36c82cb066a010c08e82f506aa2dac07d819b00fa3e841f58455044a1aaa17fc51509390b165768af900b62b7a131c807066a046c131838b05e9098e07385950b26161413181e90771098e08e811b066a010c16286e9143e07a41b3838707120bfc28d8cbd006619741318b3f1eb61e4a17fc1e90b0a046c2c9859501ce0cd402183b90dd2146c17f83aa87732c7c56f8b170f66252461190050ac10eae24e841900660e661688c4086570b44195436799420d560438083057a092402b83ea86830cd40218d970942127c0dc84d7062f0e1c7e7806685ff0bfc07e845300650bfe19a804305fe092416ac211010e020c16a42ff886e039c16282bd07d2315417f82d1059e00dc1fd84510ef636e441942ff858a105458f82e9962e3dac56f42d588d6004408442cb866a1e64620426381f606dc6bb410d929625244a98bcd1846247429d815f0c7210140864251859e0bbc6f380dd050a019a127c5bf1a01090e3bf87e4847b081c44b8899104601d42fa84430abd075654089cf149622e44678da8838f1fe43fd81a08377176c2f18a8b0be22a320c9c6511b2505360e38ae282772b4c44f8b06824b0d8c5eb4121861a292208fc1eb0cfd02f63668ef48163003c006894681431a345e08cae80072014001407982f6150203bc3fb08c9000e400800280bf1f6457b405d8eae2c5a001c00300ed005e39c87928007005c403805d00061eac092807913c2017a03ccc2b145e26c202fc017100e017400187ab024a200c042852d027601e45dd856d01ce017c14f85851e1e3eb405d8c53041a0d844d285df072e38fc6988949168e028202fc003024a14b43d5805d002e01e42b68bbb01ce04ec02f8807100602c40a6811f024203f46fc8081096611dc59a85bd1642101459d87b71ad6252435e8b471a4e3b3203cc7ab0a5a140c27d8f4f1361017e3d584630ede3f5a00bc05d024a017c03c801680bf01740018125010a04ec02f8c2b184a26c202fc05f00ba021400187ab0a5a049405e88bd029b1eac058859d032502f602e8003017a16145e440bd824a017400187ab1006017c58f80b10a5a1ecc4a58949179a2d1c56780bd072e05345dd856d01ce048408d818714fa0e0416782ee829b0494401852d09f616cc2de8912817b017400187ab024a200c02f8b1f0f6625445af86ed100e14b409d89b10e8a140c585868f177615b465981f5023e04847d18a6280bf000c09287ab00ba118c5dd80e7100e3ba41cb8803010a04ec71a805f020602ec6c68d31041a25244d285df168e38fc050c18714f9017e29687ab08c615b45dd808501fa161422f405d824a04ec001852d0f5603cc02f81bb00ba342c12883b9017a0f6c0cd8bbb08ce093c7be85bd032e02c44018397205e41346738e2c80bf049409d800300ba02f40dd80070a5a1eac07980b11362201c11e805f0ca6345c1d58c470cfa3574127841d084e02845be89f70bc20404627405f837601740928803163e02c4001852d13621eac403813b017a03cc0ea8e2b17be12e407380ff029a017c82841d5837601740928803163e000c4d88745100e04ec05e852d0f5603cc21b81d508a6093c0a6905112aa20d4121414d8a5a4134384814d16f9093e07f8f108487090c68990852059090e5478bc3152107560dd805d10062c7c0ea87b2847b1bfc74641d58162000c092880312922d1c40387ab027602f4003852d01e61f740c2867308ce0d042ce8011134a1f7c10889ff1aba25b413a82d50b52072619782428377049409d800300ba02f4401852d0f5603cc0588fdb0eca195c1ed83b90336342c5dd85bd0bbe1f7c22d842d209a26dc59087b712962f34174405d90060174419411592922d1c0e48a9481e700340dd40bd8f5614b475a873304b20e0c7868b5316f90176001852d0276049411e805d0f560ef40dd405d824a04ec00189b10f56200c3bb805d029e14b42dd866f17be03fc07380b117de201c02f8d3080bb2dac5c78bba8007000c03b4021979a302c72d853a802f1dac02e4003802e000c3b581250042017640384b7145e0d9a001c80300062b7a02cc1cd16dd01466da87b68007005c0928803004202c40288765000e000c40386530e560eac68b867d1642073420287b712962f346058acf0a7616f473683630179000e4038017100601443b28b1f004203cc0e087450df21f9c2cf8aab0f66252c5e68be500b201744a48c23038e255441a830f073207f4001405d8f66252461181c7168e25445af89fd15222a0c107811500ba37fa079c0b10f6625445af87650e8a262c50489cd150e2b2c34684490796201c54e40518042005c09d812501e60944028800703aa194c6ba41d59006201c555859f0fce008400b880710062c7c02c813b077e)))) (q (q (ReplayFast.packedGroup 6 0x79c33f8d1716da1e74080906113e62fc210dc09b1a922d3c3ef8920820715f43d3809b0f9e0c045e58a5b101e2044400880d0a4a040c6a485551ae23ef42f28b4f016e39bc00880a921d21e84697865d116e41fc5578afd14962a0454c81b106ca233463841038136296c3d3857d1796086c400880f101a106c21281031742300422b822f0c520f0c0cc82ad04833d940d6835a845f086c2128811100215f429287a71d2e0aa430c8e6f1c1e424435b8f65174627cc1e241038afa1e9c04d8bcb14b6040c74b85db1d0e06746c641038136296c3d3857d1796086c20d880d0206179c7d689448207086c21281030f4e33a405d841b102220040338241191e0404057800d045e1f8c4f983c0848315f429287a716d908be40080af1df60ab2081c801101e20442be8525033a363408186290aa6021c3f183c51a6e424210dc57d053e08ba04dc80d0dc61bac36b82411c3615f429287a701362d3c6a4894501b2033c033841f16d9026e400880f102215f429287a7043615cc2b680e701fa03fc2f5809b163222744b388b91e3231ca04dc061131a0aac04d8d70855701846e1862909fa22dc155421b80ca20042be85250f4e19cc762821b1a9235c43ef82b905820b1615e8b188583415c1ff8b6c857b1f443e98aea85730194762857d1ae22004156cdd116310aae292899116d9090636b87c90dd6203c400880d0afa14943d382ab1a9208bc6b88b4f0fc61f7c5b290ef0f3a090460085731a7619cc388906084830aac6a48b4f0dae15f4375822f0f921f8c877879d03ca14940208b6513922044400880d18a6020c108824105724182155c6d70dd61b8c14fc29f05490aa674b85db1ce90a962be85250f4e3b5c600429f8afa149411a8263810a06746108f80846b3634081855300221794217422f8a4a1e9c2aa8fbd014a0044600910f0ae508966188baf1a0a02940808e970c52371c282822f1f3d086e2c8852b174d06de67d8b0e835b0b4c3c441ab839a0b820c6c43b087e2cca091c5c3035904762ca8591157e382c567411b87a60f5415981aa823314fc569410988aa107424e403380ce2e4c60d4007823600cc0338007066a010c36c822505aa06340668f5908aa106424e4033800e1b6408440078236001c2c2858f0b26165401983350086205408c8491092e12240db831700ce048c1a588d7023906de1c58335036e31041688f590372134c67a41b787160cd406681231eb206dc15e83eb055a0a941d888330cb63c5a0dbc0cd1eb2048c1a0838b066a08440db88070c46086c42c824102ae0f7c0d0421b900e02143bd8065046a0fac1d98833131a12bc7cb41b7819a3d64091806507160cd40078155095206e48928235036e0faa0dcc79d0f3e100a0dbc397019a3d6400780b70d620e2c17388070c46373c1e385071ac60f743a286710b7a14f447a8bcd178a252c3f883668233046c00385850b2a0cd4021811905820af4033818d019a3d6416a8419197a12741fe81b7100e3fe20dbc2e7053906360198335008631046bb82d1036e06e47ac41198716046c01983350086092410d8c411aee0f9408c879d059e06dc0c682ab05463c5c830421b866a010c124838b000e048c1aa8210837b17b456f41b98832003c22882fe831b001c2c285930232021c15582a901121ffa08dc033066a035c0dc8d7682330cd40218ca0821307941608a1e800f00cc2ec81b700860cd409880cd058a310c1c58f59000e0464084806703ca0b0450f86d90dd60ba41a088070c510466229845101131894001862a800f010c19a80330262033406d82c51eb2310c00384550232000c0448f090046079414e4119806617641f0803300860cd409880cd1eb20ffc1fe845308aa201c40887af02320b9c3d0411980860cd40198131019a3d642ec81b708a2003c15e8807031a2fbc1ff83fb04820aac151871920c1001e0218335006604c406680db058a3d641c58c430212019c0f2834b1dd60b0450f86d904220a8c00386e90512010c10880871daa18b405b8a1f0d621bac5678e95051e0e3a084c419093e126c37485151daa13643f24033866a010c08d826305961b9437583410212086c07e80ff058a0e2c01984530a5e0cac0b38f0f18820bb43ca811903ca08d403383eb083206f414f849a8657046c13182cb0dd60d0408482c501fa00cc229880701fe010c17488170c510ba604384f70422126c1a5841900cd06f608480ff01fa098c16586eb0682046c162815500860ba4195837505520d2c0338033083212bc22981bd08050dd65b583c708ae0dd4167835f04b2019c01984191b450cae07e832a85d30edc5b5845705d20cae297803285d3187c69142c5866a035c0dc8d96853f416420184cf09e612fa0dec1090a5e114c07f826305961bac1a0811b00861e543ce83f9053e126c27b8b6b00ae0edc1a586290a322132084c11b037a31b406d8f39036e15544ab810909ba0caa0dec26305961bac1a086e90d62046c073833500860ba45cd81a3037a2be41628ac315a22b1441b805a858b2be41628aef15c20e3c2f68cff00b50b163d982c512910d06001802285d30b2c37586e90d62046c0738335008606dc6cb80d7068210dc17443678f662c6a162cc2305890d060cd811d1f5a106424d82d589b2136c1c587e48597046c19a82cb036e365c06b80ff04c6) (q (ReplayFast.packedGroup 6 0x1f243e587c1029e02ec2938d71078a1e845ce8087126a32ec58e8b03180210dc2f5892e80f320344008031059e0e043ef80b112d201e45a78259058901e603c82771e3e03cc0bc809505de19543e487c1012e19f2079cf1f01c2019c17788a509ba1f245f640b18bb6038a04ac06102f22292018c2cf07020ccc17780cd05da33cc19b80d700463c7c13b8067101e204440080990162373c079808304be2634257865b0e221d1401887f10fa6037a018c2cf07020ccc17780d719e60cdc066802305da09dc408880101e6020c12f898d183e16f440780b7012a259c47c82cf07020ccc17780d719e60cdc066802305da09dc408880101e6020c12f898d1e3e196c0338c1f09ba021440684af0e221dec0df87c70cfa16f405b8031023a2c0a0dfcd851906390a079c2cf02aa27cc1e28bf281630b3c19982ef019a035c67983370f4e161c058808100fa18a436d40b1859e14bc3d087750cb603fc0aa83dc80470b3c1c0802281332004755409592ce23e414340318a7a2b12013c2cf07020bb417789c51c860374011cf711ad9004e1678381066243bc177825101aa03743988ea102aa020c0cb825f1ad9003600681e2801f35543328d0705be05841398b60801b003400780131eb20252009c7e703a60264007800d079206fc32b801311261cac011874513961c4c1e287990fa623641a680b11f2625b2011c0131126074c04c81bf0cae009c3e1802312f20c941958949178a0f24007800d0faa0cd43e988e701e623641828927069a07b42ea83831cd9004e0df800d001e074c04c80270f86008c4bc8325065625245e283c904ba1f4c46c8013066a03cc49381d30132195c007800d00621e5c4e5425d801e003412e893f03a6026436180370e8a448c354425d8cbe06fc0e980990cae0034361800f004e008c1e487e7006e11b412e895f0f120d143a286a90dee1c943e9871111b212c41744345837e009c3e1802312f20c941958949178a0f24007800d0faa0cd43e988e70bd6240c46c425d88da06fc0e98099001e0034208825d00271d54009425d804e1f0c01189790d82197c0df81d30132195c00686c3001e0c941e487e7006e1aa44e583c50dee1e6439287d3185a1c4c38888d90b7a12c41638f9304b90cae01387b70f85074e01387c3004625e41958095064a1aec0e98fb10f7625245a3877c86831cac3298e8085931ea436686510d55091e14082c8847b03d411e40238046078e7d881d3801e074a011c023124e204c82740b18e62078a018c00f001a1f5419a88e70bd607cc3784023804e1f0c1958095164a0d043a2862f06561f9c007800d20821f4c3e888d901620f1401187950f2e1e640f98b4d05d23ad45b18088804725245a383410fd60cac04a80270f860c3c17c87d10162003400787d311b20d146118bc5006e1b0c82783170a860264123868b0046157c0188fa6868b1fa41a0c32b01e6009c3e1809512e60cd6678809481e71f9c007800d0bd617dc2f88fa711b214b40798799078a1f543e888e7073e02c2195c00f001a3d6218bc6d30f990bfe2f1855285d3003c0068fb10faa239c1e287d31f2623620f9c06104b23c5a0dfc7d1016100c62968b7c8047008c013c80d209d008e007800d1216000c04a87c30046257c82080031f6217ac18787b712922f143e880b1168e3d0c4a58bcd1bb60e943f8829912a624745f38955106a302c491800f001a23240f98027209e2024392878d183e396441f8843104a382444a88a30cc633145da8cc3040e0adc0df874d18f6389a011c00f001a242c3e18095061e18bc04480031f620e942cf88c903e617ac29b80230af615fc698893f180a254c4aa86bf0362281c48e883507ae0f5473881650b9e09ac7274023811214b4001800d001e00dc5b58d711fda02640118030848f000c7d88095074a0f143e890410fe202c43a2865311aa363c7b28e6c80633ec431487c3001e003448586b30f661f0c007800d12161acc202894b12aa248c41a86630cce1f443ea871b0162239c0e680310f86003c361800d0f1a307c72c830903ba241c122824705620f9c04a83a5198e0f4a170c6570eaa1ca216ac7ad0ad606747aa42cb818614f2160c79d06fe3694356835f13e61c146c342b98f321e5c06e8c74855b1374179817b0a9a17a2155ccc10aa50aa6508800314590a9e1b483b4854b0d14554429f954628fc5d98a8c84c71f5454142358cb20fcc79942259de22bf210dcac7054e14ea081c35f06b2065c7c841019dfa277c87540df874a2a82057c9df05f1026e2be85250f4e2004407809b0f9e296c5e58101044a040c06f85e50bb61f8c057879d0cae19645ce85551f5a43a460084630c52230c83040af8afa14943d387a1015e2414314819d1fda1184217855501523ef2057c57d0a4a3e046008461015e10bc7de40df8206026c52d88010afa1e9c3e7880f020208940208bcb102220342928d49128a3ac4154821b045e0fcc231842f00c6019406f8c8f015218a404182c90d460912117c5250ae615b40ce82348437089c75e842f173a3672081c09b0afa1e9c08085250436194421584230206251413181e7045e019a131c4230ca2149433f8b93045f034c5b64103969e1f7c26241018afa1e9c04d8a5b10222004081821b0852108c1528101128a098c6c64101817614945a787e30fbe) (ReplayFast.packedGroup 6 0x195c3b280951115041e55b85f1158103ee1d9835881030ecc006407f8a6a14cc01b407d8aee15c422d859c806f01f4040807f001900d62ac85570a4a166a00fc8130da61d5432b8b1b102a1c9455787130e220c3c00f88ed02a61a9463f83fb006e003401a80fb00ca066c40d822d05a61e847d781d308c903ee36987250cae1d543898711003e054c35288ed18fe003401a81f516362054557830f00ce07cc34e8a98806b0fec01b865700c6018409f8d2f10360d4c2f089010b6a0b4c461401f8cae1c943aa8711102a2abc40986d31636007c5608c950f263e6415882c3006a018c0868a811876255441a81071eca1f940b78db3078a021407d410d80c61e640048f2302f605e411983e481f7018c3cc8797155e1c9461d894b12aa2f3441a81071eca230c07d8eb5160e25ec7414107955e2a640808f0681f7018c7b287e50b7a179c0df40358e4a1d5436988130cae1c4400f8c950f260b0c1588f9915821eb45718b1b102a2abc187871300ce3fa46c784d3095e12ac6e78623160e1f94232800d005a0d8c18b894912aa206c6118835006a0d3c1a383d90346068407d8de8803f204c3d68ae316362054557830f0e4a195c3aa871315fa1b4c343801f021a292c02181d3058607cc13b8101020e07d45ee41d395c61c943888b1b00ce3fa426884cf1b9e337c24e410d96360c3c3928713021a1f9413c8fe915e23b24686410d83621c9438885bd09a6019c16181f30f262a642848bb3122e190a00fcae3155e0c3c57e8061003e292c077810d0fca26946e78eca821b018c557836307263d9408081d4803f01840318ae3155e0c3c57e8213145a27b44d7804303a62a0461d894b129225546058b47184620d47c6810d0fca0d8c7b28a99015e328c00a801f047904365718afd0b7a2d3c4d28ad315e2373c08641d380c600241c641bf96f22b4a0cdc7550cae1c9c3c984cf0e2106163b0875f0019054e32b8ed8823b195c5b840f3820e054a070cb0b21ca298a058cd4d085d02b606d80ab8b160bfa052c7d50fb62abc0018aa0812b206c38c4079865e010c37281e9082a3bbc624879905a210743b1402d8d7e1eca015c02b005a0bf2018c6e51825009e26f854e80270e04167880f102220044068013002201e43438027012a00c429580d501e60bbc4528d8b0f921f2c03285550d3e10bc0a58cbb010e0f12018c027012a3a2403c86870162004c40688011022203c01882cf070204745a080ab014a27cc05687a1037e0f1404288c31faa15c42c181848167104451c40ad8f4e06fa013c0790d0e02c40098011101a2004408880f00620b3c1c088a901c20114056802713e62fcc0cd8e6d0e56194c0e9887520d61efc05941d3802202ac17787c90f9602ce1e2867d010a32ec628402781620384056880f0062200403c86871b9e0e0416788a9008a004c4068145014e02cc5c982ef183e1f243e587c10bd2136426e84a310ea009a056c03107020b3c454804501c202c4009880f0f4e14c43d088750336051405680a717260bbc65b8c1f0f921f2c33a85e909b2128c6e5419b859e0e041af83dd00c2066a03cc0b10026200416780790f4e14c43d081d30ca22c3c3e98ae883a701e43d382cf002614c43d080b11002203c01883811d1203cc08e80b7168203441af819b07ba263432b8c1f14862c3c5658af515d216f40d885f11e39066e032827b0bd2307a08ec0b1101e0b3c1c088a500ca01842f4848081e7025400985310f4e02c44008811101e0b3c1c08c090afa026c1e18e43078a0d7c04380ad19a501e6406807915bd038600982cf070214ac06a8c0905de07ac3e58b4f0aa501e640788010162373c0098031059e0e04744807915fa2bc452580e1049e2b4a070c52b01aa0bbc3e585530b7a3402058c0130022200440880e30a4e02c41068bad11d61bcc707409580260b3c1c08bef014e25dc452407980f21f4c57240798fa639e451e4013901a2004408880f00620b3c1c08079183e004c04a8e8901e60bbc0708b4111fe0d7c4f98bf30e0a3c7c19b83c51186066c08e87bf0f4214bc0df411d823a06fe56f8dcf15f206fc5698af1049e292a0dfce79148d04763d3852f0ae103ce04a8013066e01e460f880d1002204401882cf07020cc46c587c90f961f0407982f30a822d04031806111fe0d7c4f982c10e02082c3d086a71e3e14bc1fb84f51cba21da079c28503dd025603c8c1f0e56004c19b8049901a200416240278d7a34ca009c079183e0e040098b930e7e03741288cb70f9619ec2ac4013812a01e460f82cf070203cc024811d037e004c03380dd1149004e01884df09b635c40098045004e1f2425141bf9d12307c4068801102200c40df874309be35246b8854f00261e6c3cb8529004e1f246f68b1916062c2c89083110e8d06fe4c6873101ba283a08ec2cf07020a8c6c388a501ba2632024c80d1022012401882cf07021f2c3e3858d05da09440208e430e62097c151824881e7025403c8c1f101a2004408880f059e0e046b6835f032e03cc1778251185e135426f85270b6635244f783c481e70b3c1af81971b161f243e587c102060f147f380871daa025c3cd85290a4a149c3538e6b185e26a42ac40978a9e154c26f86ac812b01e460f880d100220444078031059e0e0403280610e6609ec3a08b6504a235b41af8023008a))) (q (ReplayFast.packedGroup 6 0x34740bd87110e26134c13c8066852b023c05b80db052a27c220fc6c71449107632b8f3c8323064431e42b5856a2c6220cc4b905a51056885857687fb10a40df85568573195c15c43f192a230dc76843eb8f66252c5e68e451a4e327478943e9883627ec2aa43e793c600da1f2c74919650f86169835e87bf002417682f3060202dc3c187b680fb1eb403e43db8caa03321e5c0dd17250e7e2f9839e878f14e416e43c5819e15521d7c28302ee019a054c5270f4202a474b438f80fe05442dc895b052d038e1c780e30dc2012417ec6531a2e1cac4da867d05fa1c5a1c7c01312e10d9e3298d170e56303c33e897b084e1074043896d062d0cde16987a0863b14a42a9854f01b226347af40998d92026218bc7130e2e13fc25d4303810e020c044831c85c7196401b42b98eaa1c4a15ac65f0f6236fc359801f161d0a5e14b89f30b6a16e427e800c852f053c5b4424f969e0e442f38b4f172607ac12782f30f3a0d9c168424f969e07ac2f38b930a9a093a10fc2cf043e2d3c2ed87df03d60cdc179824f870e1a0a10fc2cf037e307c5c9873f01ba0ae46d283170f41046e2f785c10a1618e2087c96b05a500ee526821f14fe00ec53c8ce1049e429201dca7d0076200c1c7403b843e29fc5198a6b14e600ec08788bf12aa18ea087ca3300062a040878a6a807729c43d6821f14fe2934535830314e6000c54082970e8a093c51982e30cae357401d8a6d1c7a29f201dc74513f225f44df803b0d8a1eec4a8894912aa226c61b8b47106a3d0c14c83af056a07d4444843708c211ec23c82d309d6130c5348b31054e046a171ca730006026a14bc7e7049e429453c8a330fa61f5404d8a7314d2195c6988949178a2d1c17d87f116f6039c2f58a710f5a14b42bb8eb508c207cc12c838305a6040a106c0031b81061619782e282a7114c0a941438d220a5c346412b8c3e083202bc18500ae1aa2086c143025503f63d6825f1fda15b407f80fd02190f0e6f0882e832b442c0ca8154877f18e431e84c7190d06060c081388777137421743b98a7a14ec7228f14858b10dc0af405f80be0b120d3c5fd034d0ede3e98a98870f195401b416b82d60e1a1dac5b113ad0ece3ea881315290eb616882f286671afc0168b830cc50c8e32c8fac82370c8c08d42a18a5e0cca04ac7650129073e15081ce875734f4169411d8eaa04720abc525156103563b28644806f035401b4145828a00da0a5c14b006d033e0678036819b033401b415182a200da054c0a9006d027604e8036802300440ab4155802205520acc01102b104160088104873f16fc684434b8b8a130c69343358742214a199cdc90ad901ee34b807a835734943db41798fca1a141b181aa80f700343b3807a804705e45a785db01aa09dc01143118ab618bc2f683112009025632b89b901290cc61d682990fe107b600181ec8623000c5764071810608ca037c06f00e21d4207ec0fd1f410b8e06d8f2884bb0614354424f94d60e9454040e381c642420edc46113b506b60bb828305d60e52024c04900062034824413f95521f44557409b94f61f4454040858ed61db4006405f8e56017c3d38d17010a02642be85250f9e21d417181db035a3a5c18840998ca61cac33e8d17188e422c0098e7e810b194c395867d1a2e108c04c405f81361b8c042865500be1cac68b867d01330fd419a405f901a017c04d8a2103d90216042805f013220443718a5b101e203404d880113b902663718a5b14460cc412740858136203402f88110dc6296c0428653027e0264567413f901e203457c4099901a004c09f8a7d100202643e88a4a8133200404d8a2101321f445784099901a16fc04c85f118c22aaa09fc80d162102163d3825d006d017e3d3865100be097401b880101361e9c371865114b62034297846113b604fc355894d06660e7c3bc808512c9017e32887a710221b8c52d880f0136203402f86ab1bd6253412f813f0082311c1a5839f0aee23dc01b8fd51f3a277202fc6e308b6026c4078c470756017c54643ab81361b8c52d845b0ca211845c881e9101a2a544068acf100204043ea8c9e873f3f0c32543998fa62c3a1c7c7d3150108be2b68573045e06746c68554871b1f4c58342b19ba20ac205ac0b5006d0af615e8f0315e10e1e7bd8cef152505ae0019060827f160c36a845b0a02141409f40a7859e0e0465b835f014e05ac01143758dba3b9a1b3c4230d0502ce0598a3a869b1cac329800b069a0cda1aad05703e613fc4bd435394e2375c2fb800315010d2e328833103d202f4125828106950d3e06b8e54869707a47964347981e31fc4bd43458ca23442168c2d1006d0cde15687e481a3034401b411f8e82047a19ac6530492303a199c6c90492311a195c9f305a70b4c01b43178cea155a188c6530cfa19fc60789b505fb25ec27f871285d3194c43a8df505a6108c01b42c5989a1aac83b8df485831d643ad800c8563377c54c428784be064a079c6e901e509ee167835e84e71c4c27f871684bf14c4297803684bb0b4c471424f95760102124c337100208f64068e5e84670d7c1ac8197078908b61de83bb00190836310800c83db2bb40f1c7d7162107563e98b1881a7034c01b41d3961e2abc5338d41153106fe2958529006d063e0c7817c833711540a9c41b093104fe7f682d5219d04364828f54812b) (q (ReplayFast.packedGroup 6 0x1562218c1b1064e2fdc3dd43098612355214bc527052d0a7e14f8ad687d70dbc73943138626086a015c2f10435004e015801307d50efe0158013077d0ee6009802b07710a9e00982a6831b00ac009818c801f004c007442d8056004c78941e1802607820e5c02b0026072a213c02b002638ca010c01300560082210c0131c11107e0098f3687e300ac0098430842f004c10b4055802600ac02a431980260c621e4c02b002637fa1e1c02b00262e921b9c01306e50eb601580130c050eae015801310ad0e2e009802b11a10e26009802b1de50d9e00988ac86a7004c77643478026383219ac02b00263892196c0130056389a194c02b0026377218ac02b0026394a189c02b16a90c16015801316610bf6015801310a50bc6009802b109d0aa6015801310550a560158013109101d6015801300e908de00988288463004c42540538026014a115c013108d088600988248437004c42141fd80262d6a0fdce79146507c65298e0114b9079e16886af03b6082c118822b05e9070637484988357097c23b407b8db2195c03d40e181c22c0a0cac1950ae505ee2c2845b12d607e47f6414183f6081452f411f8fb62a62087c2d10f3e163c06d817a816716f460f402b8056043c4e3402b816627a4187802b117e25540598b2513d103f636c845b0b0a03f2087c81513c903b62bd8e9081a3392c0f38b4e816720344f240938caa0f1202ec3bd06b209641ad814100ce13040a5865b07da02344618fdb000605fc4c687110e8a1d5c4008805100e1fcc02e80930b7a2d3c26c84dd1616004c04787a104be1ecc4a48c2312a22d7c0598ac713162b1456185ed0866057a059c08f0f42097c3d98949184625445af894b179a0d6412c853b0a7a02dc0768cb705de03442cc833d016607a411b821a8167166419e81e9046e0f0c20880b3156a343455940d1816e0bbc18081cd003a1e8412f808f021641940f7865f0c0e11b420b88df108200a457c8c3d14ae034452c40ed8f66252c5e6853b003a14f44a48c23168e25445af8af9038203b40688ade81db004c5508a7315aa2084722820f104e0cd46ff40d1802617b41078e4d16b61a3a049c1410f1d02461a98a7480bb0ef41ad8359011a052c32d8141131a1c44400805c811f1ac433e8b1e811b09640a58141095e019a036caed101a2bba009c013023d01ae2bd8429037e2722034ccd50fe1013612785570856108c00483ac8027399c5008013145a200c512401380260e94026405f870e155a027c0e7030d01364c381fc80970514033401380260c3c5004013944a004c18489f88027202c009831513e1004e51680130faa27f2009c01313ea001c502806d00d601a4027804b009a3594894899b14121afc3d9841107e1004e0768a2900d201ac026806d0096013c0098a0b0d760244046831303fe2e7c110401380260aa451280d10426017c0d586c70126200c4098a2d142a32a404789fd021e28320d5c0d113f2084c0f8829481c7106c2a740d180be004c167816a81270c4c08f405f812606ac51480e3039a0134027806900d601b4025899b0d820c4c02f40a98f6616fc62d4093944a024c4068a2881270c4c0498a050d8a038c0e6805e81270134036804f00d6012c034801313b202a43d487d11459023e04780930bee034432040a9842602a451286cb0ca23cc46db40a9944a004c05482a9809228a2068cc0d0f6d02a622a865101c6116c50684370d9603444fc831f1006204c51680a91a1d03461ba81eb1972019c068880314220aa451686011a1d0aa6180832505de0e2450040e381c627e40d58a29144a0a5618f804d00da013c035804b00d239f44cd81dd0d8238a444d89511dbd06ae009804881c7038c08fca2901db203451240e3823e038c05b804d00da013c035804b00d2004c4ec808d011e03b44cd8cab12a625546018835022e27c40d582ed065a28040fe83a50fae0aa20d5c3630716357c500411f86020c94176838b140103b632880b7011a023c3db895112a630dc601811713e2035c5c986830cfe101435886cb1da1038e07189f1065238741798a0106c60e441c98d5f119e2fec76f87bb19b228643588a050ca200ca071c0e314020c943db8955106a24246af40e3865a0bc2054c5f71429017e02f87b48027004c734405f976e38a2009c2951432195c076872b0cfa101410983c9002628a4192805f0132307c2de824f0356282204ccd170132047c395867d181e0d9c268908b169e3c8a04cc3051b35017e10980ed052a286400986570e5619f468b82fd136a167c0018da10e261c5c15487550ed213443ea881d001a27f42ea861107561c347c940138e56345c32b87a5101a200400982fd136a017c5a980a901c60262009c7a50cae1cac33e8d17002622841a3405f8e56345c32b89b50e261da410587a50cae1cac33e86ab08fe017a14aca25101a28a43608803102a28b450083250122023c3da8955106a0e941eb40ed81da0a541898a2881db03b451482958d9e2892076c0ed0d6202440468cf912a2226c61b822103ea28943588657011a024c3aa86d10d5e3994502417b88361552076c41f0d62195c3cb87990f4a1a6c3d68a29141a03b450286d1144903b6189804d009e01a4035806d0096266c109808d01261ee44a88953113630dc60180ed1c5211f40e684050822282414a82f30aae) (ReplayFast.packedGroup 6 0x376c7b28ac50fca16f45a7825904d600c413f828f15420614572806d15de15ec2c78dcf19c628f2018c0a714e601b4577828f15420c6c0df827f057a1c9423382b900622ba2135c27f057a029c53982cd1516096439281cd03ba09aa114c31b1261037e027818515ca0a3c550806d15de029c539831b0716252c6058953123a255441a827f15e208cc3e88c03179a264c2108053198623cc4878a5904e228f406f822884e306c418c85cf032108a60c28ae5051e2a840368aef014e29cc18d838b1296302c4a9891d12aa20d413f8af10466264c10d8ab504e208a425981a705e108a613f8af1014e29cc1c5894918462f140c28ae50bf61fc41f1874d04522b52138c27f15e2029c539838b12922d1c5e2806d15de0a3c550831b030a0cc409e82291b9d08ce1b783eb05ba1fb4751404f84fe2bc43e882bd014e29cc1c58955106a254c48e894b179a248c1478aa100da2bbc0c28ae50636264c0cb8ac5037e2074392804f080a103c0928b4f04e20994119427184fe0af41478aa100da2bbc0c28ae5014e29cc1668a8b13260e2c4a58923179a2bc43e88197158a0c6c0df881d0e4a013c2028125169e09643f186bf198a330c0e6826b94b2077e1618288809f0a3c13f818500da264c5778ae51542029c539838b1296248c5e68951186e2bc43e88197158a1afc4aa883512a624744a48b470636199c33181df046616c42878d3510e618e423a8a3d15aa10dc2bf804e8467108439083eb035e24e41d483a710e201d20cbcc9d1bb6317c61c82710841058e738863d0436058c1b782dc814f2bb4401819700da2bbc0c28ae5014e2b141478aa113262bc415882bd059e0e0465b881d05de1c941808c1f0f6e16f44a5895312aa33945e6891d106a14ec20280df046641940f48a3d15ce06c40618ce316f2376c32183d507ae17ec13584b284670a3c57880df057a1c94158806d15de29648528ae904d208cc2548e42832f01b45778185014e2b141478aa1016e09fc15882bd103a1c9460f85bd061e3392053c27f032e0b245a782b1057a008c12c80a6832f0b245a782650bca00241278ae70bce16f40df806d15de0614572828f1542264c13f82b1057a0b3c65b89771c7e09644c6881d05de07340f2819702aa0c5c1808a5905821e5432b8edf0d823cec574894b12a225244a984bb1246226c5af8c23123a1054332829315aa373c1e842c98762307c16443b195da200c1d8404d8aae0134215867b1e4512ce1108d8289531b1c74144a78af60aaa251c1f511150f4631c855f09ce0efa1c5c06d15de0a3c1c5405f8f36093c215805e844713a424b4045845610b4430804480532de40c8802907a2088a24ec0db20c9126e0328b4f037e12662158125824a1f9222ac7e5182e09645a7403180da2bbc22a86b300622962027c06d15de17ac3f6804f0ae9125e3048295122100c657386530061105632d870f09fa13ec20a827a871730ec550428f902a2bb20d2c1a501d6044210cc405051d085e6058e17179a248c1da8497042e14f41c58021198a0db421042178a72086410b44979a4e199c0ef821689230e040b5438f80c6162c06c8559063a10ba071c1bf01c60e3a22dc1bf01c60a5a046c31d019d012e12d8259011a00342558ca700950ec639282bc81030ec4040445580da2bbc36286bb0d822ad4574803315cd06164098aec826306fc5f48296800f001c2c78185026101e60f4849100f10ff607582f0879b0e8c1824351976a0be2166c33f05930ac413fc80315d908a607e8ae883170bec1e68190821303dc17d818b1d95011629f82cd019100ce365865118261cac21486cb0ca21bbc5a783fd008a034c019404582d61b2c32881bf1b76163c2148045179e304c3778497169e0ff47378c4908aa09fc4fd81090932116c1148d5709fe0d7416483508933011436584291892115408482290d51125e36586510e6a304a22dc1771a3a0ff21d7ce6f075e0d7a09ac5eb1b9e177409a40458d96194460987350d9619440df8dbb0b1e011421486ef182604245c98b4f01a6155a084c1bf1f8210a436586511826042413f84f31da90e3e0df854f0aa610940698066852f06fc22d40258bb60094169838e804b176c14b87e10049101e2038662892b32d4067855288d7163c235449187b63f62153c50f0c6a0a9c1ea448f8eda04aa246c075114d05e62ab80b702f110e63598439099101de63f80768913027c17d417182e20712243c14b06b50aa615488f288330c140738c8904410a8e151820a87eb19541fa867c862702fc0638312852f149c2ed878f02923c0420c829688bb11746ad447b92b21ed223cc5e7135911ae2148d210f36024a18fc31f03ba2f4c76f434f8d66232a0c2c043065e0d3c0c244679f6a1ed2232c9b50dcd01b63d8806c82d30aa40b441b983720b4a044c0870106022216ace3d1a0a2ebc368875f05a90c461888af881a31b942f380d080d71b9474f806b01a32e4c06841578c3e055a231c5251d31117e1978fce88b700dc2a944598fbe43d44c644578fca0a245a7431186222b7a0fdc1fb14d51146868899e83f707ec538403f871200fa098c0db065e163c02189571e7204c2227c65904fd11262f2873b084a3e52220c653181e1a0a21fc1ad0d0510ee36e8e4a868310a43298031068110d67208a80833b067462944338b1e))))) (q (q (q (ReplayFast.packedGroup 6 0x141601288150a0914a6207865b0e210dde293827306ed149e3ce865b02a20d7a1bbc25920ae0204264837686e3172c2e48371046e2312291c6511a31147e12d876d0e250636410868f0d1a08140c6451ba20a003403f84a906f91176216806108b9143e32b87670a1d145628a87108a331c44394851587f2019a289c7d30971143e216871088bb117403f842d09360df2285c3f906f9141e0a480308a0b44340ce43f588ce0fd223ac151099d117622e847500cd06b63f281ad0aad13ce17782f303d20ce226ec7d7000508d632886c7046a19f21fac07f06f90b0e26181510fca19543968f64802f1b7c00b814902a219541fa867d053613741be40178dbe133c1b784cb096e0fd425e870300ce13cc16180168a071954211867c898b194436684c4898314946fe419387e2064a191c151098219543d0402f810600bc038409387e21eb460f82cf0f42132c25b865900ce05441f38093019a0c8c280807c82f71b440bd45018962105400642cb8b960b2a071c7d501c513ee1be90d7006113e670788ab216e133a27bc58f17fd00ae0d781a9005513d61c082cf18f9138605382bd8fa20af226fca4703622be2247ca630d8a2afa22ac7ab074e15ec7b28d1f091e1152036c157074e15ec1168f6500da1ccc22a44db802a38c218bc74917710c2e187830b062d121635f8484845f149411741e78f32079a0b3c57b02cd12060328480809b06fc02643b18f5a0ec2030c0610e5d13662cf85e88023167c00841558b3e05520acc59f02b112fe2cf84be8977167c25d44d38b3e188a018c5b90061133e2da803082a3054401844cd8b4a00c2265c5e1006113262d680308987169c0184149829200c20a7c14f006113062d580308973176c01844ad895a00c225bc5df006112c630c803089531844018449b8c1a00c2243c60b006111d62eb803088cf1754018445d8ba600c2216c4b70061105630a8030881f12e401843f9896200c203fc07f00610fc6296803087d3149c018437f86fe0fc20f3c79d03cd008601088fc81c303840ce4167821e059a0bdc0fd02f50f1629483e882e705cc0ce430d870e326214dc6df05350136127804c834b0c340d243138d66331200cc019062503ee0df83c480e303ec03841e1803a10b200dc01b03c10f9e0328e3e8777196c22e40998ca602621d8c6591f65054e2bd815285431eac15040ed8a4a03b203cc32f00f10ea6596819c874f179476e410d88da043215ac2b5014d076e3d681da803f200c00f40bd8ca202f2146c28d05790e2e86680a6870f36fc05342e797b20b9a1bfcbbf05cd0df62d9803086eb16dc018436f8b7600c2130d0cb201e24b488a423f81ba08fa012c02504c10d0e0128342806b009401a4359804a1a6203ec02500f90d5e0129088811f0094047401f804a007a1aac02506ad03ce01280f2867b00942b2433b804a1982045c02501150ce6012833c862f009453242e7804a26aa166c02515590b26012881c857b009458942b1804a0cea156c02506710aae012859a852f00943d74293804a1bd2147c0250dd90a2601286f684ff009458f4255837e00dc14b83bb0aa901de03b86a4847f154c2ab857b1351087e09587fd1afd07e635f8e3a824300947be8121155906760128b1682eb0b4c243404b8e26012c388412f861e2d2c65740ff861e2aba049c37d04aa09ea046cb19102a2abc52580a7061e024c583812f1502052c4a58c0b01fe02dc06c831f05be0b744d68a67039a0d8c4cb87e5169e023415e40ff9632205455780a7061e292c0a5846308f203fa0a5c7b7014d03fe5258463169e099472b84050b7a15fc74b8b1901262c1c40a8aaf014e0c3c4098afd135e25244a98b47123a052c3cc82d31426106c1f980e701fe2b0468f8ee3066617ac31484e5077d052e5258463169e15fc74b8e5702960fe41aa82bc8297292c2318e57080a179c2f28b19025e024c4098525067e07e421780b5175e052c5878e2120dd04be0498b071026205405382cf1b7a3f2c1c0849d0bb610141568dbf208a073463540939026024c096c381043d024e0538815155e0c3c2bf852515021edc4a58c0b025a02dc7458092825b009439a846b102a204c2bf852508c6395c2f285e708460b4c0fc8dcb016a052c0ba812f025a1ef411f829a812702dc06c8b930fca1534049897f0cf9000e001827e82cf0b440b38453033a2e82138c2e707cd071e0e38084804b00946524047808e3ca2024ca9f1a1a28da012c025009109ae19b820b1f650926380810283bf1e740ef4025804a09220cac25906b20d743ce82d320ae2d4c1fd8194804f1384013423d89c2134c38a40259002009411e425186fe09420efc65b0e0a05141af41858b7e2be2071cee1152d037e1c3804c814f3aac58d408d870609640ef406d969e038a027c08d055500c613f828f00da061440e827f057a0a3c550806d15de029c53982cd151600c4573872b0ca60e2c4a58c0b0636013c1b18f6505b60dd424d81cd1a2e002c84589e6809f09fc15e80a714e60b34545803115ce013c12c872b0ca60e2c4a58bcd1cda16f45a78ac50e4614ec4da84050dbe19f2027c27f057a1cac329806d051e061438b871309fe25ec33e8781103900c6576806d15de0a3c55080a714e60e2c4a58c0b0452013c55a827f057a2f340c28ae5059a2a2c39280df0982) (ReplayFast.packedGroup 6 0x114c0a98517097e003420188c30f2a347a0acc15901ba041a0acc027010615ec2f1845a820f05f41644083847e34c4041894912a62d1c48e81590b7a12e40838141853e018c11c41078106056425c81d50a9615340df85e50b7a009c1678023006e0cec3748107052e1e841ff81c10a1205020acc0dd02b205f64d687e482b3090458c414192a62474515811580c618e2083c19b0a62145c25f40e187d213ec27c854e8107178c01380778b12116a013c23f0616009c5a785e5049e0564399810710060d5404180db08be077c14487bb12922d1c070879d0f320b3c03b85a881c308fc1858027049e041c401835502b22d3c04187bb12922d1c06d845f037e2ddc2d48027169e020c63e81cd037e041c0ac8b77047e0c2c127880306aa178c39985e503be1eec4a9891d12922d1c4a88b5f01b6117c13284b90b7a01746c489a1001a0e5c2728d69198a341c00e8b5d05f2050455581bd077d020e070830b004e178c11f824f020e200c1aa87bb12922d1c2f381c5008205645a78733037e12e408b80950f3a0b44008817d02fe0a3c0d980830422045445d85a8822b09d438981c701ce04520d9c79d18a6021470a82571e2d05fe168879d0eca118478b825703cd05f615581050aaa071c59740e18616009c1278107100601040ac8b4f0e66152c01b865b02fa1eac6a38271045e0b941fd84610e220a3c3a2829d01c1041e0138b4f02b217942f384b90bc60b2408380db022605563e9811e82270b3c6c4825907ce01c480e81550976150a083c02702b2041c0f285e30bce0b241278b4f097216f411f830b022e025408082d10366020c0bf8c8504921edc4a4895312aa2d1c601891d106a1f4c0898ac1155e2c1c5258b0f15321afc5038d35027a17bc153830484930b443aa846103cd079612785e30556070c12a4107804e05640f2803707da152c05b85e3049e12e42de823f0616041c3db8953123a2d7405d82398fa61ad431e41e5806e070e2f184b909a62d3c2f382c9036607141278307020a0f0400881a08367196c1608b711e2e12d412b800c82b30a040ac417d847e0c2c013824f10060d543dd8949168e01041bc8803049e06fc2f38b4f09720b3c4d08023006e120419d828f0422091413a827b1ada0ef40aa4159804e12e43e98f02822f093c2f280ad169d041e3d6822f08c200da05dc7b712a6300c089891d0be217cc2f78107155e2c1c5258b0f036234d4088811701d211c40fe8d4a812b025417940ad859e369404ac1e506b1018e2f685f115c5009e0138063015a018c4028dbd012a06fc19e4095804e39b43f2871b0e4a0d5411f830b00c620146de87bb1296248c4a48c230006101404a856301763cfc58540bb95722b6410a8afe812b39b43f289a907e63ac41758094815b2014001878f01ba1f94736843f028a098401a865b07e6351c05d8e190106070c0ac817c80c7009c73687e50e4a0b24056878f01ba2214031823f061606fc2ab8ead03660fcc1e58477052e0b3c1288da506b2089c11c82490d510f2e1aa83338f762524142cb4706f1009e0138281900607b2013c281004e08fc18587e510260a140568333163102b606d858b015a0fdc2ac433386aa1eec4a48b4706650de62d18a948667246c204428587960132140c065047e1f9438d8281160e2b0435f8333198a10140e68378850306fc01380650fca0b244d6833d1d6215a2130c2ab0ab9009e2178813163208fc6de85410a4a15e42a7881300820c2c3f28027135214cc1f98285050208bc3cc87ad06760a3c12281f504c1150644280dd1eed10be11f80650a4a1f94164871b0a8226b439d87870efe1014758842f03b615942b4c16b0fa6141a2b2cb070aa22c3a2b1caf30aa22bd2032c06505910de62a082c9067a0de44d645418a4a155c2a780dd0af21502219c0db086510fe3f2878f1352037401a405f80120e040df873f0856017c21f85568abb00d42a983f787ee26a211fc55d033904c62bc813083bf3f2c2bf8eb1085e0fcc87d82a080ef03543b28076831f1eac292823f02ce278a05dc0bb031e314a0a2c381059e307c02e878f0e66070c06e817d037e077c0a280970aae351c20d82aa8abb200c053855d0e4a144c2b143078fc62d3c16783070676008c1ac4563983e038a2aec2bd0ace029a27ac157134208b40958fc5161912061678cb705c6322a175c0db059e13d424e848103dd04b62bd845a81bf093c0df8805009a037c09680dd17263c8c3f2842b087d019639a824f037e3c8c02680df0fca018c03282eb16e5150e1608f3a8a8326b41644325955e0c945334433884a10ca185c54306161504053445f8722117a2a1c30b061e2abc2a0c80307510c2e09083010616150418081210616038a2a0c30f04c50c2e1c08cf2859b0c2c6b982cc89a30fa429f8e6f0062133c26886468a7f0fa42a985570c9213441be447b8cfa1a0c35881cd08f514d64098b108197122406543cd87420f32299c7430a5f019c5a7855302ee1f92120c52f04820dec83f45318836113a120d07f0a621f4c25c87e507d214cc823878f0e620524283840f048114c63e984b907d2133c3e8907f029214c211bc5cf046e2432299c7d30a5e12e41f487d120fe0dec04084fd0a0e14c63c78b108a5f1f9c16444098fa210220cfc6df033d14b6018837d033234fa295c52902a1)) (q (ReplayFast.packedGroup 6 0x2e7438b40398bc6009c2c58039037e125201cc039004e042c00385050c5e14dc1aa87b5129225545a3883500ca2a04557809702022a64492836518e2232c0ae81b5110e032a04bc58b0bc60e3c3c78363119602dc0df855280cb00e4013806520fd02561f48eb306f901962c585e3071e0c743c78f650fa6033c29f405f8fa60fa201ccb190fa214d2013c813033a001c01381d500bd009e58c8d3112921f4c5a38095007216242f1800707d2153c17f841b1cde00c4267842d0952003401380650655025601c8589000e07542f183e90a9e0bfc043ce6f010500e6409819d03aa001c28285e300be1edc4a48b470072021c04a8e6c810f001c282805f0f6e25245a38087012b019401340878072001c282805f0f6e25245a385e30f1e021c013d07f004d021e1f4850702923ac432384ce8073001c282805f0f6e252401c8065050901de1f4817702da020c2ab40398072001c02f83e900820ac428285e30fca13445c9874100ee39bc0a480970aae192421186770cf60df425e8087048e092c247833280ef0fa426780830c8d01962f184d11ec900e6003803900bf0fa42f18885090e39bc267403995be0d548288949168e00e453d8a45162a03bc8058186807341444a48b471e321f444e7401184420f32003c0070022200c1c08ff5000e00242f280390022200c6de8adf0616001c11f80090bca017c01c84330022200c1aa88050f760e040b5894918462d1c0018af902be10dc17c84a31bdd01360528a828023001c00485e5007236f400883910702013416481550e6217941f483f906fa00c4044819905823e5a008c007001200e406d801110260752024c50d0bde190201cc00700120e041b1823f061600e4001880300ca01dc1d380491fea0252024caa30f6e336c024409584a62be203bc0070012019401c88030bca017c1c08363047e3fd41aa8af9155610c45234065900a00e60038009070208fc185804d00ca0b2401c83a7089201dc1fc4039809a01940038381020200242f2805f06c608fc01c87d315fa2abc5838a4b056a10c203bc7b712922d1c3e980268073019402682c9000e002439883810202179402f839306c608fc18583e907f213ec296837d0062155c2a98199026e135c15585430a0209341ac8f990d621edc4a58955111a20d486e803904c61f5468183d480cb013400383810012179402f823f00ca01dc1d387d3155e2c1c01382b5169232ba03bc007102600242f2805f070208fc185835502620cca013caaf004e292a032c0090bca0e041f483f909f60042026c491000d00e65578431149500de1f480e10aa5009e54c8bb315c500462f2853e800f08fc013801101b6163c087804d05e612740e6800710060392003c011004e043c24e800701b601341798e43047e0c2c01b85e309722d3c2f385e50fbe0b2408982b91ea21eec4a48b470fa6074a01bc0270022043c06d82f3039a1274003804d0b1e08fc18587e50ab21c6c392840500ed008e5238311140d004600380230fbe178c2f381c5049e17945a784b9004e08fc1858037015a02543ce879905a2059c00881c3020a200c0e38f170e2209dc1fd82f5067231a413f8332806f001c0118b4f004e08fc01b865b0072200c06e80650f56059c6a34065850a019206ec2cf00ba02140f94039800e008c01b854b0a9a02dc12784b90bc616f4013823f06160b240e1815308a60e3406f80dd0072398424f40df856a1acc5538af51aa2290a06ec7b512a6300c5ae87d3155e21f4525402381be2014003878f01ba1f94392871b1cda009c11f830b028a06fc0c78557080a106c16882f316ee073413f80230f76290456c834921a5037e003878f01ba1f943928027059216240df82fe80ef0d0c5818023977a19aa003c027047e008c40180df100a01dc06d858f021e001c63e81cd01cb06fc2aa8405068640ea03bc0770046037c4018027047e0c2c0df812d169e179408b80950f320b4420d80e5089e09fc0b3833281cb0394001412d837e1f942ab8425083605fc3a140778046200c0138077169e04b43d5816709ea05aa096c023100a01dc0df85e5016e037c4018003004e08fc1858065184604b413f87bb12a6300c57c804909ba0502096c0030f520b8c6458037059e03942984077804e04b43f28023100a02dc06f8803000608fc1858065184601dc1a187bb12a6300c0ac8af881cb12fc27e84ff153501de0118805004e08fc06f880300060c2c0cd86d900ee1e7c168853101ca135425f419b80ca09fc3dd89531806000c05b8af91846056602487d7028329141908adc80ef0b8c0df8c8a80cb25246984023804e08fc01180db0b1e043c03b849d18fa01940e68159097206fc0a0855482fb0e5c6b6810082b3008c013810f18fa073406d807700ca12742c7823f12ae15641f48141880a1f4c0be4023804e008c03b806502b22d3c0df81410af6155420d817f85a202520a0c159004e008c03b84b90b7a08fc18581170f6e25244a98b47123a05020acc023004e05642ad84a682fb2c1c1c38d0682b3009c011807702b2019412182c7037e154c2ab841b08fe0b4417982ef0672089c354829711a5056603b82c8810700c470784ce80ef178c03b4023804e020c0ac84b903aa008c0b5415385c60b52011c4790a9a12e406e83a700ce15ec29282cf0046114419d80370dd2) (q (ReplayFast.packedGroup 6 0x2aac01a802d1006000c01c81e30afe1eac2ad8459009e2d3c2f385e50fc609640ca8065045a0eec07d4039805a200c0038027004a029401a8ce100721be455f83550f6a252c4918bc70f56000c3f387b512a624746018949168e25445af894b1816248c57c84df148e2c2c09e8049019e3d2c05d85f308320382052c035005a200c01c8b770eca0b4c5ac846103b60ec4144820902560a842bf896480730a040164035806a00de2b3802c806b00b44018adf004e001c01287b71292308c0168003006a157c21b8ce1006e2cac02d80e712a624744a58c0b08da200c4d38b0315561f5c1148b11014a09fc58585ff01b2291c2c7803908b2380c5a885bd169e1f8c53181cd186a18e412c80430346142422b813304761282052c3030f521d9432b888b18d2082a01bc02d100606740168803155600b44018b03006a001c0138025005a200c1aa87b51296302c81b800316ba1f5c6708adf0f6a252c605822912a624744a48c23168e248c401800302be017c55f8ea51bf610f41108421079a0d4401b405f835e170c61a40379f1a072a01ac027005a200c188402d805a00d401b8a99160e017c3ed83e880bf001c1c58a8115322abc1b2814b1296302c16e80b700be15ec2a987db0971017e003838b15022a645578365004e052c4a58c0b05ba02dc053822912aa20d44a9891d20fa084c57e8ae30fb60e741b289af0a6e12e42a9858f149606c473d836b012a318c1cd85f5091900de02f8037006a038a01bc7d3005a02942bd8007004a00d425c80370aa602dc83f87d50e4a10745348a8f0fca2a441b1834e814b1f4c0038027004a1edc4aa883512a624744a48c231296302c01a802d0a6e12e40b58087086a2ec483f8ef10faa1c945448a83151e1f942b0823304520d8c07380951aaa0b740d181b1187e02dc0a38a34810f1f548714035837e00b40038027014a029c5578b1915fa00d41d3857b011a3d940858087018216f45a785e719c60f142f587d705a62c5412c80b100e20b02060c027006a00b41d38f650af63a742a981070836034a043c097010d00d60038027014a0e2c583814b12a6247460189491846252c605892315fa2abc540802d006a1f5c0608b1481b3254c48e81b1019e048c259864081830ad40318ae3014e057c4d7846d1bd2163c01c82290b7a30d408a81af09ce12cc15784c70cc500d657180a7004e2bf455789af000e2a0429b84b9006a030452581b101de08a46448094810f15ec00384b90182021a052c027014a1f4c04b40a5814a0af2058c259074e07cc79d87950cb633a425d40a58fa600b401380070972025c06080a50af6021e74e80870aa50296013802d012e00d405880a48183163c27b85531eca036408340b1800e00943db894918462d1c5e2813f0fa22b74805855f1f1a0cc43f8806909de02b603a8de4814b029425c80ac812f12e41648725012e1f92056c00703f6163c01c809a814b009c778409780623d9201ac4b9000e17ac2678149020e0e0c7b28425026900b60df8007004e025c01680a51502029c557838b15322c1c560836502961afc4a589531196302c48e82290fb62bf44d78a810a6e12e40568035149617ac0d880c1012902963e980a4815b12e423184c11d6213ea052c02d01c6009c003802d012e12e401a850502d612c483f843505821c9429487e501620492016c097000e009c01680a515020e2c0468b1901b62c5439280ac81c317ac2f98577086e1a340a18168815b2c540538afd15822abc0d88c6512a624740248949168e252c6058b19160e26bc11480e1161e04f406780ad0177058c1fe8388815b31944a58923021617cc18288c104421c8406085c3015a02ea070c7550f5a195c00f826904d5036e3eb802c819f170413640ad821a101a052c7d3005b025c00380270a6e12e401a85eb09621404052802d162a2a0405389af155e0e2c0468b0715fa2b046328ce303621afc4a589531246247445780951d460594465402d804e025c00384b9006a12c428080a5005a0af2052c4b904b60b242a1872507f23da2016c007004e009404b84b9006a17ac29b813f01362d0c3e889a3157a2c0435f802d1296254c4aa8c0b123a20d41148233012a0a9423180d9016e041c1b180a4812b18f47388236806b0254267837d0afe39bc7588034812f02b404b811f0fa6025e056816b097202b40558027000e1c943f28d4d012e0e5413c80650aae153c27d82ab081e033a056c0ab004e001c05684b9169e036c2898a81014e2abc57e8ac115c630ec4a48c23042a0b8458740db815a12e47818513015b02ac0138007015a1c943f28f65070a00c406d80df8fa6029a06dc031004a1edc4a48c2301be2bf45608ae300c608545878755023a036c6f48eb1019e155a06fc7d30061036e32d84af0e2100c61fc8031019714ac0a782c0815b13840658b150fae02b2065c7d3015b009c05580ad135a032c2ab80831ebe0542065c027015a041c7b2838306c602ac4d680070196036c7af80ce81b7032c2a78129024e02dc05286b103e221143c884e3095a033a065c2ab1cde020c2a740ad8292020c2ab854f01b20aaa055c0270591029609f809b0636232a04bc17702da155c7588030804f20144098027163100e627b84591ed1009e02f8039004e162c2f180ab0a9e106c0674039902600e40ce40659d62) (ReplayFast.packedGroup 6 0xee2008c02d155e0c3c0038ad3004e2bf4583894b179a376c4aa883512a624746018b15135e01dc16b82cf0702122c01f838714ce023400885cb035e3d040c883a1055100464a589230146004402240a38e3e2652022c30f12aa20d44a48b4712962f3449182fb05f2029407a81f70089023608583210672207a01fcac10da2084c01f8a4b00860cbc290808c807f254c6018949168e06c4077803e805b1f4c01640878a22032443288f280fb254c48e894b179a16fc70589ba805b412c016807d004e001c6cc8b25129625244a98955179a2f145a3891d106a05ac5a187d117ce268c580828d20162c246ed87f108720cc43a690a5046202aa016c13f201e02e4043807d164a00b403b8027000e252c4a4895312462f346058bc5168e24743ea8be70fa2268c146900b15261fc404b874514f6376c1148f43032e10840fa8abd19863e7c530402d8d0e00b4592408d9ade0e0416783dd096e1ab4177402d92922f145a38c230fa22b74146900b0abe1fc4277802c80fb01f42f8808c80fb04fc03e80a30bfa17ec0038d990fd20e948078b25129625244aa8bcd168e20d43e889a3051a2c2421c88e9027a376c058c075015700ac453806080fb403c05583f1014617ac03b8027000e02c401280b90f6e252c4a48923179a2d1c03687d114f6402c17d819701ce2af40bd807c80d71c7403540b9800e3662058c077004e001c04b816a8157028c2fb88b2814b1c7c13786648147009c515409781260e044d681491d4102360138974810f009c7784079896e142a03bc027059101c639587130e2226d4845800a80db0b9c4be406b915e086a01ac5c71da5009e40980268067001c5674027806a00cc0138505024201e41664027833a00d40199049004e01ac55787b7129625246058b4700b21b2c37281d280b32a6404c8d1700b22a02035c3b3004f412401a81d5004d01861eb896f07a900d601a8b188093139c2748d0e806b0ecc0ce8aab20921be43178007134e2b3c581803514fa00943db894b0fa6012413f8216806b41243e98381059e119c3c78149006a27cc461849b001900ce019819c80af1eb432b81aa8093195c2338035009212a424d81f3007600341c2814904b627cc38c840f05a500ce0198b1880a30b44143404f87420bc2019c033155501263b48767009212a400640498ed21d9c006814f06ea0fe437f8f68808f181407b8eca8077263428a403588ce0fd42078022806741fc78c9049000e0ea401987d3004f194c395845d08ce009c28d83f91ec900ce37c8abf159e2c0c20883550f6e255441a894b179a248c7a08c2d16060d5455f89a7187205cc2d8826f084100b608482990159009e23387e4804701fc23a4007800e159c00380a701c6009c0118007014e1f4c1f4809680471384003c035014600d4401820d000e00d46708027004a00b401d84290092013c0058085039a008c3cf805d06c60c22011c80300661cac3298429011e002c0e68ce10f6a013c3f987fb15f2252c6058341008e0cdc2de83fb05be115405b8e910b1e008a01dc02d000e00d4670802500921cac0278765010a00ec3cf854500ba07341b18d54809f194c0f981bf169e011a024c281006900ee329880319c2011c5a7803b03e60a4c3f982e8808f194c39587e506c63d942158557016e11ea01dc6530e56000c5a785e504b2018460a8273084612ea01cc52303a100d601a804d006a01445574035805a009c00380ab0e6a00ec01a84291a4211ac21d879b035a16f4068907d195206ec5468ce3146900d601d8155007600e401680ab000e00943db894b006a302c54c907d18de1b7c0e68d1702d500d60038027006a00e401d84b9005a02ac39a87e5008e01246a6802512922d1c880804f0962140420a87d502d60b0428e8653039e1e4c36f8a4f02022dd2027cd4d06c60fa4267837d02da19cc0338b890aee15d414187950afe0a6c4ce810119521ac42188a34809300943db894b12a225246058b5f168e308c5d880870faa2a445428a890d722614752874d083d011e0138224807700e401680ab0e6a001c012803b008e10a469086dd08d610ec3cd879d00921edc4a5894918162d1c0bc80d108ca0e5c3e989ce809303b41d3806b136a0eba023c03b007200d40038025008e013c3db89511292254c5af8b471806247402889af15822c3c04686b90362012402b813d00ca01b41d180eb124901b603a84010319019605c80e90221015e3eb803a80a31f4c01d404f8f6e252461183990fa62b0410a8ae2808f00ec0138b5c807700e401680ab0e6a001c01284b907d21f9424c8f64807300e400384348073001c54087d3004e001c1f48097013500d60038025005a02ac73e81cd006a00ec01c8051076d00ee01686c70e6a140c73e87370066001c7b282d30fca2d3c262827d04ee0a1c23280711ab2407402b4035805a02ac39a83450e6e001c54080350fa600e636387350a0639f439b8651006612e41f487e50c260a0c03b816d0a5e0ae43aa84cf1a5a206c3544035805a00cc01380071eca1f945a785e70a921534262803b055a011a016c035005a00de401820c806b06fc01b802d006a00e41d3857b02ae3d94116804f00da1fe40428d2308a605d2027c3a71eca055c2bd87ab1006000c29984bf09ea0b4c20d8453037100e601c802d10062c0a01cc02d1006)))) (q (q (ReplayFast.packedGroup 6 0x3c8c26584cd099200ec28c827704ae0f04179800d019a3eb40b881a0802f172415d400589c2001400b87d31629005e3eb800582d600a40138077162a001c57b900b051a2aa45928949178a2d1c611802d15ba252c6058005007a2c2401f8a7b002e4294530403f8052009c03b8b15000e2b3457b900b051a2aa45928949178a2d1c611802d15ba0fc40028735007e010c280403d8e6a064c3d6809305a629ec00b8234805b17dc02387f11a1e0f8c14c8069015900a6014800500ee009c3e88aaf15fa2c944a58bcd005a00f45408c9d008a05ac2ad8b0f164a25245a3830f027a25445af894b181626bc020801714ce1aec0db90a503b232cc1d18749060a0bf419a834710d6338c000c00101f1005e1f88735002e1b7c28082c3009e1f944f984cb096e1e7414d404f86c61f8c2a380831bed010658785eb0082299c35d81b7196606242788496808b2c3c57e8b2512922d1c1878c2312a22d7c4d7873515c60a5c107816b008a343c62e844715820f2436e839700fe013c3d0865502a20d841ad80890fc6008a027c79d1ace0b4a022cb0f0bd6010453381ff0d76258c0db40418e6a01fc00b403d805a2abc5928949168e252c5e6830f00ee001439a803d07e2010401f816a80830fc455780770e6a14040218a9903a634e465186df03d22eac0cf82bf03ea039c12281c90082124c241857280870b3c1c08c1f098627ca01fc077000a1cd41678381183e005c2de84cb096e019c0f58cb705da0f7c19c840507b61a0a01ec29702d60b3c60f85bd099612dc191853d00ce02dc1f3402d955e2c944a58c0b179a01dc00287351cfa0d140e68405005a2a042a3836319261f92016c53b016605aa014c007214500563d6828a800b13840168aaf164a00b458a87d7000900460d7816103220f641ea88ef05220bc2002c953123a252c4918007005a2b4c0138afd160e2c5455789af00ee00fc5f38011004a2a040028b0f0d661c7445782310442229c00a8029005e292c5338955106a25445af874b056e31ec1828749062e344c4108ac1086e111437485850086006410c849e805f254c601894b18162f34062848506310056569894b124626bc4a9891d17ce1acc38e88af1292308c4a88b5f18162f345718c5d041e12cc32081a906fd001601680111502009c012800715a62abc57e8953123a00fc5f38c031296302c5e68b07135e01dc00283f1002a1afc3608090802b2b4c583894b179a376c4d78c0b0452088441d8231114e255441a8951186e00a45338015149600f407e8ac102762de461c848508fa0b6431b8c62802b254c601894b181606c40328ceb0756374a002c687005a00445408027004a001c5698aaf15fa254c48e803f17ce2524611894b18162f344918b07162a26bc5718ddb0fb2343c54c82290436238400a86b1070e1afc560814d005e00140eb840d089a355402483630c7216f429c8c9b0cd100be4a58c0b0452086c1108437129200944aa883518462d1c03b81cb07da110c1698305009e36045fc83d303ea0d8c12e86a9005e1e14079401595a62c1c4a58bcd1bb6254c48e8be7135e302c5718229043623846878ecb0d0e25246118923029a005400281d7081a341c5cb8cc50a72113403983d0802b2b8c07a89af1296302c11482210436255441a894918462d1c5e68ad30396078422181191a0e0c1402782d9002a2fe2008c03f12a22d7c4a58bcd1246001c0168ad3004e2bf45838b15155e26bc03b80ff02d6376c2458011161e1acc02981b11496029453388c71fc232cc3a4802a8023001c0168ad3004e2bf4583894b179a2c5401f80ff1bb605ac16b8aaf12a624745f389491846254444d89af00ee025c5718ecb1a1e37a407a814d19960294008838714ce110c6a783ad008a0bdc1e74053867e252c4918ad3160e1acc38e82d712a624745f38955106a25445af89af0c82014c04683e5096500fe4aa883512a22d7c4a58bcd1246001c0168ad3004e2bf45838b15155e26bc01f8b0f0d661c740b580a3004a026c64e88af00d608c401488a70e960adc63d82f10e9213b405040a3804e2bf45578077000e028c1928327014a292a051cad3160e122c3ec894b12462c3c359871d12a22d7c4d780a31496029453388c71fc20c3485283c308960d4a051c2d71296248c5698b07161e1acc38e8955106a25445af8bcd135e06c416580a300a60dcc1108ae309b60c544c440a5859e0e0419790651ade0bb406b84b70b99028e19f82d70ab62b4c5838b0f0d6606c4029894b12461c744aa883512a22d7c4a989af0e96028c0468221042642941b3830c80a7255441a894b1246014a051c1b1123a300c2e580c30c860694111408d86e608c47df40538e3e3062014c94b179a376c4a9891d12a2226c64e831f03ba014c11580c51a0e3554479883d005100fe003802d15a6009c57e8b0712962f346ed816b12a624744a8889b18162abc4d78077061e00fc1f88097013632741148053045623cc41e808d0d820c7c0ee80c51a0e3554014c539005102364a98c031296302c5e689af011a0246560831902f6292a046c951186e252c5e686bf08222de46e986310ee500fe0168aaf061e001c569802715fa2c1c4a58bcd1bb605ac4aa88351292308c5a38c0b135e2b8c0a685f50022024464e82290436088417883cd1b022fe41eb82010c66) (q (ReplayFast.packedGroup 6 0x252c4a48953111e2d1c611891d16ba16fc0548d27080a110400584a503d20b341498ef908da057c02d8c670bda30d41f78183013e0d2c2d0815d082e1f6c09c888111bd00760008003001e0044004872b0026201432982d7067e0e041678c1f0a3e037402e8b23069a16f4042800d0f6e07a46728711009612d4255894b1292254c04e80b7094a2fbc033888f168e2474279839702b6042c064885d10f22d7400e863d0302168200ec5ed17c500563d581aa8027194c3d4876501aa02f438982a3111634541fd80511d8100460088037000100460008803160600044018aab001e001400080091006000c0098381059e017404280150f56087c0088b990ffe09fc00683970f66349c4a589511292254c00e840b179a2d7c5a3891d0a7a2be41cf82cf016e0bbc18084e5043e1eac244846903fa1a4440c825f1a89005600780010012200c001801303f20b3c1c082d7003e2c944a589511292254c5e68b5f1846247429e80b7196e0bbc00a827f0a7a37640fc8b0b15be308c2f68d0d18ce017c5d48e4d010d00560008381059e0174042880300061ea432b801515660b14045401f800a2cac000401587020004167805d0f52195c03d80dd03dd004e0078001000a200c0c2800280230b3c12f8b76801f001c13380008013000440181ed0001001640280018002037c0088505000a003c329800100ee009c003800915a62bf43db85bf12962f3429d84051d061b7436f878100e1004600080df00ee00140078c27059a000439286f9004e001c0048aaf15a62bf453387b70b7e252c4a88953179a226c5af891d0a760e7c202800b068a3a0c0e68b0f0d621b740ff8ac117c20874237847305661a4c00d8638801f00040028027000e00443ed800e8023037c28286f90fa626bc5578ad315fa2c1c540814b1f1216fc15a894b018e02fc0108d2707560db420984211989003e00080df00020edc0008077000a1c9401380070702307c16785bd001e00245578ad315fa338c1878ce5149602dc65b90651c860d7c081816f047a1362007c077000a1c9460f85bd059e0e0400086f9004e001c00489af155e2b4c57e8b0700c617bc2f982b5061e2c946938ce503f2015c4a98955082602dc587891d106a32dc1778011039a0c4c2108439136605f40d88e43065e292a004c7d30003003c1ab800700ee0014000800f0012004c00a87d5155d00560038077000a00040078009002632a436f87d500b22e045924013804e009408080050df201dc0038a9913022a0c5438a8d14d22c944a5894912a625545e68c0b178a2d1c611891d106a20fc70b8f4305f600b40fa8a8900262a44852813d0406293c00a86df0fe2311c3a6846d002e0cd425981a6802b2c944aa8835005d004e3aa80148013194c39280990dba279c1fc908b1e46236c00440018002029c071800f80ee00143928013000a01dc39280cb1eca01fc007801f17ea096c293903e803f3d941ae825900121f92007c72501963d94007836f04b2103c1f0401b89e205a2009c4b700fe00c2007c079099e002626580668003001437c8077004e001c00089af155e2b4c57e8b07056a0c3c592894b129225544918bcd18162d1c41a8009161e003c0808a99087202bc6a082030036004c1b283b500420f1c21085508027376c009401b835e0da41ea401380361084189400f964a252c6058bcd12460c3c15a89af0df20cfc0148a81193a3d2c42d83b5046100260028077003e002401f907c8003001437c8027000e00f40208001020243fc02680250f6e255441a894918462d1c5e2894b179a248c0368ef10faa2a3c5348a91005a0be417d8b750d6610e46ed8c9d027a080c017842100261fc479f80550a721d34078832c800301040038027007a00943db894b18162f34491806d000a1be419f8001153a2a8c5528a6b154e1acc7a5800f076a32740eb842100263cfc1b883c680030e940138b43000a01dc39280cb008200f401286f90076000400280770e4a032c3db8955106a25246118b47178a1be40168b7505f604f4073802f0fe21d1429482d300fe02d405b8ce50b7a008c0188f6506b627cc418402f8bf617f414a807510da229c03081b10c663a6c67240018f6e255441a894918462d1c5e2894b18162f340368aff14f2376c01682f905f6327441f822108422b6c4348897127a330c1f8802f00861fc4198806f0002081a021c5eb0bfa133c74d8f668077009c5a1800500ee1c940658041000e00f401287b712aa20d44a9891d1292308c5a38bc500da2b245658a6f13a62dd421c813d07d600ec04a80690fe206a40d8855f0e8a1d341948529013900ee3598955106a252c49185eb0bf617dc2fe803b052a2b0c2d8826d10da0fc407c836f081e0272020c007004e00f401287b71292308c5a38bc512962f344918077000a00fc87f810100da1be477887d5151e29a4016819715121074542403f800a01dc39287550cae1c441fc8529019609a428c82d31eca0d6c5fa84cb004500f600280770052098c03b8005005204040038027001243fc16b8ef10faa2a3c4c08a91061e2c9485286b3129625244a98955025e248c5e2891d106a08141da843900761fc45f3874d0056023201dc5fb0bfa02c2014c72501960e0460f827b099612dc7b7400980ee001439280270eaa195c2878f270a521c4c1fc82d10012) (ReplayFast.packedGroup 3 0x3c01287b712962f3401980050b7e14ec20281e3000e194400780010e561d9401c800a800b001457c4007800e0042004c8030001001e00780050002001c00480251006099c555800319c2200c58187b712a624745ae839f12962f342df8e231be200d46058923129201b437c8dd9032e0084114821b0442219c47880130ab603e45a3818a80271edc4a58bcd1bb216fc4a9891d06222b7c03e80490c71003e00780118ace0002007c0010022000c00488030e56194c009800f003a005404c86b10f6625245a3801f0b7e349c202800b03d216a200ec0010006003c00880090e56004c40288030cbe007404c86b10f66))) (q (ReplayFast.packedGroup 2 0x3c6708025000a1edc4a58c0b000e2f3400180330b7e14ec2028011206e078c00581cd05b60db41b18c6f0e56194c04786f91f1202fc4a9891d073e32744a48b4712a22d7c3f38b0b152a04f428f80131042109c272811b001a006402e83ed05a5004e00d80170c7a18e4275802a8023000440180010006) (q (ReplayFast.packedGroup 1 0x41fc002807f00050016000837b099612dc4c6806704b20dda001c00106f61f943c78507081e10b438382d301023d32000c001100606740048aab0002) (ReplayFast.packedGroup 0 0x2205400188070001000e58c90470fa6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2158521 : (runProg 6 (evenMask 217) (s2158521,get4 s2158521 0) p2158521).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h44 h56 h58 h59 h61 h64 h81 h91 h122 h125 h126 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2158521 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u128 (R u126 Z3291 126) 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z909 27),Z3989,(R u27 Z909 27),(R u27 Z909 27)⟩,(R u65 Z1684 65),Z2394⟩,⟨⟨(R u71 Z310 71),Z3449,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1099 70),Z4062,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1828,(R Z2591 u122 122)⟩,⟨⟨Z513,Z3718,Z513,Z513⟩,⟨Z1375,Z4148,Z1375,Z1375⟩,(R u71 Z2002 71),Z2730⟩,⟨⟨(R u7 Z688 7),Z3911,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u126 Z1514 126),Z2254,(R u128 Z2890 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3318,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z976,Z4005,Z976,Z976⟩,Z1725,Z2427⟩,⟨⟨(R u1 Z373 1),Z3545,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1146 71),Z4093,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1850,Z2632⟩,⟨⟨Z563,Z3775,Z563,Z563⟩,Z1391,Z2062,(R (R Z2777 u56 56) u62 62)⟩,⟨⟨Z735,Z3928,Z735,Z735⟩,(R u27 Z1539 27),(R Z2298 u41 41),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨Z164,Z3359,Z164,Z164⟩,⟨Z998,Z4025,Z998,Z998⟩,Z1754,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z433,Z3591,Z433,Z433⟩,⟨Z1200,Z4112,Z1200,Z1200⟩,Z1905,Z2662⟩,⟨⟨Z609,Z3824,Z609,Z609⟩,(R u61 Z1432 61),(R (R Z2142 u41 41) u58 58),(R u126 Z2797 126)⟩,⟨⟨Z789,Z3948,Z789,Z789⟩,(R Z1582 u91 91),Z2331,(R u128 Z3085 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3415,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R Z1055 u69 69) u81 81),Z4043,(R (R Z1055 u69 69) u81 81),(R (R Z1055 u69 69) u81 81)⟩,Z1786,Z2560⟩,⟨⟨Z469,Z3642,Z469,Z469⟩,⟨(R Z1295 u58 58),Z4129,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1951 70),Z2687⟩,⟨⟨(R u6 Z650 6),Z3875,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1480 u125 125),(R (R (R Z2193 u41 41) u44 44) u59 59),Z2839⟩,⟨⟨Z866,Z3969,Z866,Z866⟩,(R u128 Z1623 128),(R u126 Z2365 126),(R u128 (R u126 Z3199 126) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3295 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z931,Z3993,Z931,Z931⟩,Z1698,Z2408⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3471,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1105,Z4080,Z1105,Z1105⟩,Z1833,Z2604⟩,⟨⟨(R Z526 u91 91),Z3724,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u27 Z1379 27),Z4153,(R u27 Z1379 27),(R u27 Z1379 27)⟩,Z2011,Z2738⟩,⟨⟨(R u7 Z704 7),Z3916,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1519,Z2260,(R u128 Z2899 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3323,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z980,Z4009,Z980,Z980⟩,Z1733,Z2432⟩,⟨⟨(R u65 Z402 65),Z3563,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1153 71),Z4097,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1879,Z2643⟩,⟨⟨Z569,Z3782,Z569,Z569⟩,Z1395,(R u121 Z2098 121),Z2783⟩,⟨⟨Z749,(R Z3932 u56 56),Z749,Z749⟩,Z1544,Z2307,(R u121 Z3036 121)⟩⟩,⟨⟨⟨Z190,Z3376,Z190,Z190⟩,⟨Z1002,Z4029,Z1002,Z1002⟩,Z1763,(R u128 Z2467 128)⟩,⟨⟨Z442,Z3613,Z442,Z442⟩,⟨Z1213,Z4116,Z1213,Z1213⟩,(R u6 Z1923 6),Z2675⟩,⟨⟨Z616,Z3858,Z616,Z616⟩,Z1457,Z2154,Z2818⟩,⟨⟨(R u1 Z798 1),Z3954,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1587,Z2340,(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3424,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1069 6),Z4049,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1797,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R u27 Z477 27),Z3652,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1307,Z4134,Z1307,Z1307⟩,(R u7 Z1967 7),Z2692⟩,⟨⟨(R u70 Z661 70),Z3886,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1484,Z2211,Z2845⟩,⟨⟨Z886,Z3973,Z886,Z886⟩,(R u128 Z1633 128),Z2377,(R u61 Z3225 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u128 (R u126 Z3303 126) 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z950 u81 81) u91 91),Z3997,(R (R Z950 u81 81) u91 91),(R (R Z950 u81 81) u91 91)⟩,Z1707,Z2412⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3489,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1118 7),Z4084,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1839,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R Z550 u44 44),Z3754,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u27 Z1383 27),(R Z4158 u56 56),(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R Z2034 u56 56),(R Z2747 u125 125)⟩,⟨⟨(R u71 Z720 71),Z3920,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u126 Z1525 126),Z2265,(R u128 Z2905 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3335,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z986,Z4015,Z986,Z986⟩,Z1743,Z2437⟩,⟨⟨(R u65 Z411 65),Z3569,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1163,Z4102,Z1163,Z1163⟩,Z1886,Z2647⟩,⟨⟨Z577,Z3789,Z577,Z577⟩,Z1416,(R u121 Z2106 121),(R u126 Z2787 126)⟩,⟨⟨Z758,Z3938,Z758,Z758⟩,Z1562,Z2320,Z3052⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3384,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1011,Z4035,Z1011,Z1011⟩,Z1773,(R u121 Z2516 121)⟩,⟨⟨Z453,Z3618,Z453,Z453⟩,⟨(R u121 Z1252 121),Z4120,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1938 70),Z2679⟩,⟨⟨Z625,Z3862,Z625,Z625⟩,Z1465,Z2165,(R Z2829 u56 56)⟩,⟨⟨Z849,Z3959,Z849,Z849⟩,Z1601,Z2356,(R u61 (R u57 Z3116 57) 61)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3433,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1076 6),Z4053,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1806,Z2571⟩,⟨⟨(R u27 Z486 27),Z3690,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R Z1319 u122 122),Z4139,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1978 7),Z2696⟩,⟨⟨(R u70 Z670 70),Z3901,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1505 u62 62),Z2219,Z2850⟩,⟨⟨(R Z895 u81 81),Z3979,(R Z895 u81 81),(R Z895 u81 81)⟩,(R (R Z1661 u41 41) u49 49),Z2385,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u128 Z3307 128),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z958,Z4001,Z958,Z958⟩,Z1720,Z2421⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3505,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1130 7),Z4089,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1846,Z2624⟩,⟨⟨Z554,Z3759,Z554,Z554⟩,⟨Z1387,(R Z4164 u56 56),Z1387,Z1387⟩,Z2048,(R Z2752 u125 125)⟩,⟨⟨(R u71 Z727 71),Z3924,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u27 Z1535 27),Z2272,(R u121 Z2938 121)⟩⟩,⟨⟨⟨Z141,Z3351,Z141,Z141⟩,⟨Z992,Z4020,Z992,Z992⟩,Z1748,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z424,Z3575,Z424,Z424⟩,⟨Z1190,Z4106,Z1190,Z1190⟩,Z1895,Z2655⟩,⟨⟨(R Z601 u5 5),Z3816,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1423 u91 91),Z2135,Z2792⟩,⟨⟨Z777,Z3944,Z777,Z777⟩,Z1570,(R Z2327 u125 125),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3390,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1039,Z4039,Z1039,Z1039⟩,Z1778,(R u121 Z2528 121)⟩,⟨⟨Z460,Z3629,Z460,Z460⟩,⟨Z1286,Z4125,Z1286,Z1286⟩,(R u70 Z1946 70),Z2683⟩,⟨⟨(R Z632 u69 69),Z3867,(R Z632 u69 69),(R Z632 u69 69)⟩,(R Z1476 u125 125),(R Z2169 u122 122),Z2835⟩,⟨⟨Z856,Z3965,Z856,Z856⟩,(R Z1613 u64 64),Z2360,(R u61 (R u57 Z3123 57) 61)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3441,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1091 70),Z4057,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1823 u44 44),Z2583⟩,⟨⟨Z496,Z3710,Z496,Z496⟩,⟨(R (R u27 (R Z1344 u25 25) 27) u59 59),(R Z4143 u56 56),(R (R u27 (R Z1344 u25 25) 27) u59 59),(R (R u27 (R Z1344 u25 25) 27) u59 59)⟩,(R u71 Z1994 71),Z2700⟩,⟨⟨(R u70 Z677 70),Z3905,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1510,Z2250,Z2856⟩,⟨⟨Z902,Z3983,Z902,Z902⟩,(R u65 Z1676 65),Z2389,(R u128 Z3245 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u128 (R u126 Z3292 126) 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z913 27),Z3990,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1687,Z2399⟩,⟨⟨(R u71 Z311 71),Z3456,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1100 70),Z4077,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1829,(R Z2592 u122 122)⟩,⟨⟨(R Z521 u91 91),Z3719,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u27 Z1376 27),(R Z4149 u56 56),(R u27 Z1376 27),(R u27 Z1376 27)⟩,(R u71 Z2003 71),Z2732⟩,⟨⟨(R u7 Z691 7),Z3912,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u126 Z1516 126),Z2257,Z2891⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3319,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z977,Z4006,Z977,Z977⟩,Z1727,Z2429⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3546,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u71 Z1148 71),Z4094,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1851,Z2636⟩,⟨⟨Z566,Z3776,Z566,Z566⟩,Z1392,Z2063,Z2780⟩,⟨⟨Z739,Z3929,Z739,Z739⟩,(R u27 Z1540 27),Z2303,(R u121 Z3026 121)⟩⟩,⟨⟨⟨Z187,Z3372,Z187,Z187⟩,⟨Z999,Z4026,Z999,Z999⟩,Z1757,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z434,Z3598,Z434,Z434⟩,⟨Z1202,Z4113,Z1202,Z1202⟩,(R u6 Z1918 6),Z2663⟩,⟨⟨Z610,Z3825,Z610,Z610⟩,(R Z1449 u25 25),(R (R Z2143 u44 44) u58 58),Z2802⟩,⟨⟨Z790,Z3951,Z790,Z790⟩,(R Z1583 u91 91),Z2333,Z3086⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3417,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R Z1056 u69 69) u81 81),(R Z4044 u56 56),(R (R Z1056 u69 69) u81 81),(R (R Z1056 u69 69) u81 81)⟩,Z1789,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z472,Z3644,Z472,Z472⟩,⟨Z1297,Z4131,Z1297,Z1297⟩,Z1952,Z2688⟩,⟨⟨(R u6 Z651 6),Z3880,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1481,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2840⟩,⟨⟨Z868,Z3970,Z868,Z868⟩,(R u128 Z1626 128),(R u126 Z2367 126),(R u128 (R u126 Z3200 126) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 Z3299 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z945 u81 81) u91 91),Z3994,(R (R Z945 u81 81) u91 91),(R (R Z945 u81 81) u91 91)⟩,Z1701,Z2409⟩,⟨⟨Z315,Z3477,Z315,Z315⟩,⟨Z1110,Z4081,Z1110,Z1110⟩,Z1834,Z2613⟩,⟨⟨Z527,Z3735,Z527,Z527⟩,⟨(R u27 Z1380 27),(R Z4154 u56 56),(R u27 Z1380 27),(R u27 Z1380 27)⟩,Z2013,Z2739⟩,⟨⟨(R u7 Z706 7),Z3917,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u126 Z1520 126),Z2262,(R u128 Z2900 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3328,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z981,Z4010,Z981,Z981⟩,Z1736,Z2433⟩,⟨⟨(R u65 Z403 65),Z3564,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1155 71),(R Z4098 u56 56),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1881,Z2644⟩,⟨⟨Z574,Z3783,Z574,Z574⟩,Z1412,(R u121 Z2100 121),(R u126 Z2784 126)⟩,⟨⟨Z751,Z3933,Z751,Z751⟩,(R u27 Z1547 27),Z2309,(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3378,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1003,Z4031,Z1003,Z1003⟩,Z1768,(R u128 Z2471 128)⟩,⟨⟨Z443,Z3614,Z443,Z443⟩,⟨Z1214,Z4117,Z1214,Z1214⟩,(R u6 Z1924 6),Z2676⟩,⟨⟨Z618,Z3859,Z618,Z618⟩,Z1459,Z2156,Z2819⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3956,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1589,Z2342,(R u128 Z3097 128)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3425,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1071 6),Z4050,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1798,(R Z2567 u58 58)⟩,⟨⟨(R u27 Z480 27),Z3656,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1312,Z4135,Z1312,Z1312⟩,(R u7 Z1968 7),Z2693⟩,⟨⟨(R u70 Z664 70),Z3896,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1487,Z2214,Z2846⟩,⟨⟨Z889,Z3974,Z889,Z889⟩,Z1634,Z2382,(R u61 Z3226 61)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u128 (R u126 Z3304 126) 128),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z951,Z3998,Z951,Z951⟩,Z1710,Z2414⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3491,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1120 7),Z4085,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1840,(R Z2619 u59 59)⟩,⟨⟨(R Z551 u44 44),Z3756,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u27 Z1384 27),Z4159,(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R Z2035 u56 56),(R Z2748 u125 125)⟩,⟨⟨(R u71 Z721 71),Z3921,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u126 Z1526 126),Z2267,Z2908⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3337,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z988,Z4016,Z988,Z988⟩,Z1744,Z2439⟩,⟨⟨(R u65 Z412 65),Z3570,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1168,Z4103,Z1168,Z1168⟩,Z1889,Z2649⟩,⟨⟨Z578,Z3792,Z578,Z578⟩,Z1417,(R u121 Z2107 121),(R u126 Z2788 126)⟩,⟨⟨Z760,Z3940,Z760,Z760⟩,Z1563,(R Z2323 u125 125),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3385,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1027 u5 5),Z4036,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1774,(R u121 Z2519 121)⟩,⟨⟨Z454,Z3619,Z454,Z454⟩,⟨(R u121 Z1261 121),Z4122,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1940 70),Z2680⟩,⟨⟨(R Z627 u69 69),Z3863,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1466,(R Z2166 u122 122),(R Z2830 u56 56)⟩,⟨⟨Z850,Z3960,Z850,Z850⟩,(R Z1609 u64 64),Z2357,(R u61 (R u57 Z3117 57) 61)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3434,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1077 6),Z4054,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1812,Z2573⟩,⟨⟨Z487,Z3696,Z487,Z487⟩,⟨(R Z1320 u122 122),Z4140,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z1988 71),Z2697⟩,⟨⟨(R u70 Z673 70),Z3902,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1506 u62 62),Z2220,Z2853⟩,⟨⟨(R Z896 u81 81),Z3980,(R Z896 u81 81),(R Z896 u81 81)⟩,(R u65 Z1670 65),Z2386,(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u128 Z3308 128),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z963,Z4002,Z963,Z963⟩,Z1721,Z2422⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3512,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1139 71),Z4090,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1847,Z2625⟩,⟨⟨Z557,Z3760,Z557,Z557⟩,⟨Z1388,Z4166,Z1388,Z1388⟩,Z2049,Z2753⟩,⟨⟨(R u71 Z729 71),Z3925,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1536,Z2274,(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z161,Z3352,Z161,Z161⟩,⟨Z995,Z4021,Z995,Z995⟩,Z1749,(R Z2457 u44 44)⟩,⟨⟨Z425,Z3577,Z425,Z425⟩,⟨Z1191,Z4107,Z1191,Z1191⟩,(R Z1900 u69 69),Z2656⟩,⟨⟨(R Z602 u5 5),Z3817,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1424 u91 91),(R (R (R Z2138 u41 41) u44 44) u58 58),(R u126 Z2793 126)⟩,⟨⟨Z778,Z3945,Z778,Z778⟩,Z1575,(R Z2328 u125 125),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3410,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1045,Z4040,Z1045,Z1045⟩,Z1780,(R u121 Z2531 121)⟩,⟨⟨Z463,Z3632,Z463,Z463⟩,⟨(R (R Z1291 u25 25) u58 58),Z4126,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u70 Z1947 70),Z2684⟩,⟨⟨Z633,Z3868,Z633,Z633⟩,(R Z1477 u125 125),Z2170,Z2836⟩,⟨⟨Z858,Z3966,Z858,Z858⟩,(R u128 Z1617 128),(R u126 Z2361 126),(R u61 (R u57 Z3124 57) 61)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3443,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1093 70),Z4058,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1824 u44 44),Z2586⟩,⟨⟨Z501,Z3712,Z501,Z501⟩,⟨(R (R u27 (R Z1345 u25 25) 27) u59 59),Z4144,(R (R u27 (R Z1345 u25 25) 27) u59 59),(R (R u27 (R Z1345 u25 25) 27) u59 59)⟩,(R u71 Z1997 71),(R u61 Z2714 61)⟩,⟨⟨(R u70 Z679 70),Z3906,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u126 Z1511 126),Z2251,Z2857⟩,⟨⟨(R u27 Z903 27),Z3984,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u65 Z1679 65),Z2390,(R u128 Z3246 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u128 (R u126 Z3293 126) 128),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z916 27),Z3991,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1693,Z2401⟩,⟨⟨(R u71 Z312 71),Z3469,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1102 70),Z4078,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1830,(R Z2593 u122 122)⟩,⟨⟨(R Z524 u91 91),Z3721,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u27 Z1377 27),Z4150,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u71 Z2004 71),Z2733⟩,⟨⟨(R u7 Z695 7),Z3913,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u126 Z1517 126),Z2258,(R u128 Z2894 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3320,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z978,(R Z4007 u56 56),Z978,Z978⟩,Z1730,Z2430⟩,⟨⟨(R u65 Z396 65),Z3547,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1150 71),Z4095,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1852,Z2641⟩,⟨⟨Z567,Z3778,Z567,Z567⟩,Z1393,(R u121 Z2093 121),(R u126 Z2781 126)⟩,⟨⟨Z745,Z3930,Z745,Z745⟩,(R u27 Z1541 27),Z2304,(R u121 Z3027 121)⟩⟩,⟨⟨⟨Z188,Z3373,Z188,Z188⟩,⟨Z1000,Z4027,Z1000,Z1000⟩,Z1758,Z2462⟩,⟨⟨Z437,Z3602,Z437,Z437⟩,⟨Z1207,Z4114,Z1207,Z1207⟩,(R u6 Z1920 6),Z2667⟩,⟨⟨Z612,Z3830,Z612,Z612⟩,Z1455,Z2148,Z2806⟩,⟨⟨Z791,Z3952,Z791,Z791⟩,(R Z1585 u91 91),Z2334,Z3088⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3420,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1057,Z4045,Z1057,Z1057⟩,Z1794,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z473,Z3645,Z473,Z473⟩,⟨Z1298,Z4132,Z1298,Z1298⟩,Z1958,Z2689⟩,⟨⟨(R u6 Z653 6),Z3881,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1482,(R (R Z2195 u44 44) u59 59),Z2843⟩,⟨⟨Z882,(R Z3971 u56 56),Z882,Z882⟩,(R u128 Z1629 128),(R u126 Z2372 126),(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 (R u126 Z3301 126) 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z947 u81 81),Z3995,(R Z947 u81 81),(R Z947 u81 81)⟩,Z1704,Z2410⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3479,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1113 7),Z4082,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1835,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z528,Z3746,Z528,Z528⟩,⟨(R u27 Z1381 27),Z4155,(R u27 Z1381 27),(R u27 Z1381 27)⟩,Z2016,Z2742⟩,⟨⟨(R u71 Z714 71),Z3918,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u126 Z1522 126),Z2263,(R u128 Z2902 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3331,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z983,Z4013,Z983,Z983⟩,Z1741,Z2434⟩,⟨⟨(R u65 Z405 65),Z3566,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1156 71),Z4099,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1883,Z2645⟩,⟨⟨Z575,Z3784,Z575,Z575⟩,Z1413,(R u121 Z2102 121),Z2785⟩,⟨⟨Z752,Z3934,Z752,Z752⟩,(R u27 Z1552 27),Z2311,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3380,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1004,Z4032,Z1004,Z1004⟩,Z1769,(R u128 Z2480 128)⟩,⟨⟨Z450,Z3615,Z450,Z450⟩,⟨Z1215,Z4118,Z1215,Z1215⟩,(R u6 Z1925 6),Z2677⟩,⟨⟨Z619,Z3860,Z619,Z619⟩,Z1460,Z2161,Z2823⟩,⟨⟨Z845,Z3957,Z845,Z845⟩,Z1590,(R Z2353 u62 62),Z3098⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3427,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1073 6),Z4051,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1799,Z2568⟩,⟨⟨Z481,Z3661,Z481,Z481⟩,⟨(R Z1317 u122 122),(R Z4136 u56 56),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1976 7),Z2694⟩,⟨⟨(R u70 Z667 70),Z3897,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1492,Z2217,Z2847⟩,⟨⟨(R Z892 u81 81),Z3977,(R Z892 u81 81),(R Z892 u81 81)⟩,Z1640,Z2383,(R u61 Z3227 61)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u128 (R u126 Z3305 126) 128),Z35,Z35⟩,⟨Z952,Z3999,Z952,Z952⟩,Z1715,Z2419⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3498,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1127 7),(R Z4086 u56 56),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1841,Z2621⟩,⟨⟨(R Z552 u44 44),Z3757,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u27 Z1385 27),Z4161,(R u27 Z1385 27),(R u27 Z1385 27)⟩,Z2038,(R Z2750 u125 125)⟩,⟨⟨(R u71 Z723 71),Z3922,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1528,Z2269,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3339,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z990,Z4018,Z990,Z990⟩,Z1745,Z2444⟩,⟨⟨Z417,Z3572,Z417,Z417⟩,⟨Z1174,Z4104,Z1174,Z1174⟩,Z1890,Z2650⟩,⟨⟨Z579,Z3810,Z579,Z579⟩,Z1418,(R u121 Z2109 121),(R u126 Z2790 126)⟩,⟨⟨Z761,Z3941,Z761,Z761⟩,Z1564,(R Z2325 u125 125),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3386,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1032,Z4037,Z1032,Z1032⟩,Z1775,(R u121 Z2522 121)⟩,⟨⟨Z457,Z3620,Z457,Z457⟩,⟨(R (R Z1263 u81 81) u91 91),Z4123,(R (R Z1263 u81 81) u91 91),(R (R Z1263 u81 81) u91 91)⟩,(R u70 Z1941 70),Z2681⟩,⟨⟨(R Z628 u69 69),Z3864,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1468,(R Z2167 u122 122),Z2833⟩,⟨⟨Z852,Z3962,Z852,Z852⟩,(R Z1610 u64 64),(R u126 Z2358 126),(R u61 (R u57 Z3118 57) 61)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3437,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1086 70),Z4055,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1820 u44 44),Z2577⟩,⟨⟨(R u27 Z490 27),Z3707,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R Z1321 u122 122),Z4141,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1991 71),Z2698⟩,⟨⟨(R u70 Z674 70),Z3903,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1508,Z2221,Z2854⟩,⟨⟨Z898,Z3981,Z898,Z898⟩,(R u65 Z1673 65),Z2387,(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u128 Z3315 128),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z973,Z4003,Z973,Z973⟩,Z1722,Z2424⟩,⟨⟨Z368,Z3515,Z368,Z368⟩,⟨(R u71 Z1142 71),Z4091,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1848,Z2626⟩,⟨⟨Z560,Z3762,Z560,Z560⟩,Z1389,Z2059,Z2759⟩,⟨⟨(R u71 Z730 71),Z3926,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1537,Z2275,(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z162,Z3353,Z162,Z162⟩,⟨Z996,Z4023,Z996,Z996⟩,Z1751,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z428,Z3578,Z428,Z428⟩,⟨Z1194,Z4108,Z1194,Z1194⟩,(R Z1901 u69 69),Z2657⟩,⟨⟨(R Z604 u5 5),Z3820,(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1426 u91 91),(R (R (R Z2140 u41 41) u44 44) u58 58),(R u126 Z2794 126)⟩,⟨⟨Z784,Z3946,Z784,Z784⟩,Z1576,Z2329,(R u128 Z3083 128)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3412,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R (R Z1051 u69 69) u81 81),Z4041,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,Z1783,(R Z2537 u81 81)⟩,⟨⟨Z466,Z3633,Z466,Z466⟩,⟨(R (R Z1292 u25 25) u58 58),Z4127,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u70 Z1949 70),Z2685⟩,⟨⟨(R u6 Z644 6),Z3870,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1478 u125 125),Z2188,Z2837⟩,⟨⟨Z860,Z3967,Z860,Z860⟩,(R u128 Z1620 128),Z2362,(R (R u61 Z3129 61) u62 62)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3445,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1095 70),(R Z4059 u56 56),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1825 u44 44),(R Z2588 u122 122)⟩,⟨⟨Z504,Z3713,Z504,Z504⟩,⟨(R (R u27 (R Z1346 u25 25) 27) u59 59),Z4146,(R (R u27 (R Z1346 u25 25) 27) u59 59),(R (R u27 (R Z1346 u25 25) 27) u59 59)⟩,(R u71 Z1999 71),(R u61 Z2715 61)⟩,⟨⟨Z682,Z3907,Z682,Z682⟩,Z1512,Z2252,Z2858⟩,⟨⟨Z905,Z3987,Z905,Z905⟩,(R u65 Z1681 65),Z2392,(R u128 Z3247 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u128 (R u126 Z3294 126) 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z921,Z3992,Z921,Z921⟩,Z1696,Z2406⟩,⟨⟨(R u71 Z313 71),Z3470,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1103 70),Z4079,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1831,Z2594⟩,⟨⟨(R Z525 u91 91),Z3722,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u27 Z1378 27),Z4152,(R u27 Z1378 27),(R u27 Z1378 27)⟩,Z2005,Z2736⟩,⟨⟨(R u7 Z703 7),Z3914,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1518,Z2259,(R u128 Z2896 128)⟩⟩,⟨⟨⟨Z88,Z3321,Z88,Z88⟩,⟨Z979,(R Z4008 u56 56),Z979,Z979⟩,Z1731,Z2431⟩,⟨⟨(R u65 Z399 65),Z3550,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1152 71),Z4096,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1876 u5 5),Z2642⟩,⟨⟨Z568,Z3780,Z568,Z568⟩,Z1394,(R u121 Z2096 121),Z2782⟩,⟨⟨Z746,(R Z3931 u56 56),Z746,Z746⟩,Z1543,Z2306,(R u121 Z3028 121)⟩⟩,⟨⟨⟨Z189,Z3375,Z189,Z189⟩,⟨Z1001,(R Z4028 u56 56),Z1001,Z1001⟩,Z1760,(R u128 Z2464 128)⟩,⟨⟨Z440,Z3603,Z440,Z440⟩,⟨Z1210,Z4115,Z1210,Z1210⟩,(R u6 Z1921 6),Z2674⟩,⟨⟨Z613,Z3854,Z613,Z613⟩,Z1456,Z2152,Z2817⟩,⟨⟨(R u1 Z795 1),Z3953,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1586 u91 91),Z2336,(R u128 Z3095 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3422,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1060 6),Z4047,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1795,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z474,Z3647,Z474,Z474⟩,⟨Z1303,Z4133,Z1303,Z1303⟩,(R u7 Z1965 7),Z2690⟩,⟨⟨Z656,Z3883,Z656,Z656⟩,Z1483,Z2201,Z2844⟩,⟨⟨Z884,(R Z3972 u56 56),Z884,Z884⟩,(R u128 Z1631 128),(R u126 Z2374 126),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 (R u126 Z3302 126) 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z948 u81 81) u91 91),Z3996,(R (R Z948 u81 81) u91 91),(R (R Z948 u81 81) u91 91)⟩,Z1705,Z2411⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3486,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1116 7),Z4083,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1837,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z532,Z3749,Z532,Z532⟩,⟨(R u27 Z1382 27),Z4157,(R u27 Z1382 27),(R u27 Z1382 27)⟩,Z2022,Z2745⟩,⟨⟨(R u71 Z717 71),Z3919,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u126 Z1523 126),Z2264,(R u128 Z2903 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3333,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z985,Z4014,Z985,Z985⟩,Z1742,Z2435⟩,⟨⟨(R u65 Z408 65),Z3568,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1158,Z4101,Z1158,Z1158⟩,Z1884,Z2646⟩,⟨⟨Z576,Z3787,Z576,Z576⟩,Z1415,(R u121 Z2104 121),Z2786⟩,⟨⟨Z755,Z3937,Z755,Z755⟩,(R u27 Z1553 27),Z2317,(R Z3050 u91 91)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3382,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1005,Z4034,Z1005,Z1005⟩,Z1772,Z2483⟩,⟨⟨Z451,Z3616,Z451,Z451⟩,⟨(R u121 Z1249 121),(R Z4119 u56 56),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1935 70),Z2678⟩,⟨⟨Z622,Z3861,Z622,Z622⟩,Z1462,(R Z2164 u122 122),Z2824⟩,⟨⟨Z847,Z3958,Z847,Z847⟩,Z1595,(R Z2354 u62 62),(R Z3102 u122 122)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3432,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1074 6),Z4052,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1803,Z2570⟩,⟨⟨(R u27 Z484 27),Z3689,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R Z1318 u122 122),Z4137,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1977 7),Z2695⟩,⟨⟨(R u70 Z668 70),Z3900,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1493,Z2218,Z2849⟩,⟨⟨(R Z894 u81 81),Z3978,(R Z894 u81 81),(R Z894 u81 81)⟩,(R u1 Z1644 1),Z2384,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u128 (R u126 Z3306 126) 128),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z957,Z4000,Z957,Z957⟩,Z1716,Z2420⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3500,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1129 7),Z4087,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1842,Z2623⟩,⟨⟨(R Z553 u44 44),Z3758,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1386,(R Z4162 u56 56),Z1386,Z1386⟩,Z2043,(R Z2751 u125 125)⟩,⟨⟨(R u71 Z726 71),Z3923,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1534,Z2270,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3341,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z991,Z4019,Z991,Z991⟩,Z1746,Z2450⟩,⟨⟨Z421,Z3574,Z421,Z421⟩,⟨(R Z1186 u56 56),Z4105,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1892,Z2651⟩,⟨⟨Z580,Z3811,Z580,Z580⟩,Z1421,Z2117,Z2791⟩,⟨⟨Z771,Z3942,Z771,Z771⟩,Z1569,(R Z2326 u125 125),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3388,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1034,Z4038,Z1034,Z1034⟩,Z1777,(R u121 Z2525 121)⟩,⟨⟨Z459,Z3623,Z459,Z459⟩,⟨Z1269,Z4124,Z1269,Z1269⟩,(R u70 Z1944 70),Z2682⟩,⟨⟨(R Z631 u69 69),Z3866,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1471,(R Z2168 u122 122),Z2834⟩,⟨⟨Z854,Z3964,Z854,Z854⟩,(R Z1612 u64 64),Z2359,(R u61 (R u57 Z3122 57) 61)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3439,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1089 70),Z4056,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1821 u44 44),Z2579⟩,⟨⟨(R u27 Z493 27),Z3708,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u27 Z1339 27),Z4142,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u71 Z1993 71),Z2699⟩,⟨⟨(R u70 Z676 70),Z3904,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1509,Z2222,Z2855⟩,⟨⟨(R u27 Z900 27),Z3982,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u65 Z1675 65),Z2388,(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3317,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z975,Z4004,Z975,Z975⟩,Z1724,Z2425⟩,⟨⟨(R u1 Z370 1),Z3517,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1144 71),Z4092,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1849,Z2630⟩,⟨⟨Z562,Z3763,Z562,Z562⟩,Z1390,Z2061,Z2760⟩,⟨⟨(R u71 Z732 71),Z3927,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1538,Z2276,(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z163,Z3355,Z163,Z163⟩,⟨Z997,Z4024,Z997,Z997⟩,Z1752,(R Z2459 u64 64)⟩,⟨⟨Z431,Z3579,Z431,Z431⟩,⟨Z1196,(R Z4109 u56 56),Z1196,Z1196⟩,(R Z1902 u69 69),Z2661⟩,⟨⟨Z607,Z3823,Z607,Z607⟩,Z1428,(R (R (R Z2141 u41 41) u44 44) u58 58),(R u126 Z2796 126)⟩,⟨⟨Z786,Z3947,Z786,Z786⟩,(R Z1581 u91 91),Z2330,(R u128 Z3084 128)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3413,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R (R Z1053 u69 69) u81 81),Z4042,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,Z1784,Z2541⟩,⟨⟨Z468,Z3641,Z468,Z468⟩,⟨(R (R Z1293 u25 25) u58 58),(R Z4128 u56 56),(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u70 Z1950 70),Z2686⟩,⟨⟨(R u6 Z648 6),Z3871,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1479 u125 125),(R (R (R Z2191 u41 41) u44 44) u59 59),Z2838⟩,⟨⟨Z863,Z3968,Z863,Z863⟩,(R u128 Z1622 128),(R u126 Z2363 126),(R u128 (R u126 Z3198 126) 128)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3446,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1097 70),Z4060,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1827,(R Z2589 u122 122)⟩,⟨⟨Z507,Z3716,Z507,Z507⟩,⟨(R (R u27 Z1347 27) u59 59),Z4147,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u71 Z2000 71),Z2729⟩,⟨⟨Z686,Z3908,Z686,Z686⟩,Z1513,Z2253,(R u128 Z2887 128)⟩,⟨⟨(R u27 Z907 27),Z3988,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u65 Z1682 65),Z2393,(R Z3263 u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2158521 ok2158521)
