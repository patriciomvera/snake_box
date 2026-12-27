import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3162371) (lf 155655) (lf 155655)) (node (lf 10920724719606218129416) (lf 15435874311) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 8412670172895966150788) (lf 122610245099727)) (node (node (lf 1187857) (lf 3457325) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 12886376500) (lf 3691421747) (lf 3691421747)) (lf 7315529805) (lf 129757943210180)) (node (node (lf 828750302433935496) (lf 3408215) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 33539064487963) (lf 119860995244116) (lf 33539064487963) (lf 33539064487963)) (lf 121510599237829) (lf 130307900350669)) (node (node (lf 1297054836638056464) (lf 3539327) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 7084410014100092207262) (lf 1810525) (lf 140754200363224))) (node (node (node (lf 172037) (lf 3227913) (lf 172037) (lf 172037)) (node (lf 4094009387) (lf 12214255633) (lf 4094009387) (lf 4094009387)) (lf 127008023060679) (lf 12986944728738600452128)) (node (node (lf 5570224147) (lf 3473719) (lf 5570224147) (lf 5570224147)) (node (lf 29140480991253) (lf 116560447045686) (lf 29140480991253) (lf 29140480991253)) (lf 5436465223) (lf 1071984270166769830)) (node (node (lf 102815008776339) (lf 3514795) (lf 102815008776339) (lf 102815008776339)) (node (lf 68723570810925) (lf 138552827412566) (lf 68723570810925) (lf 68723570810925)) (lf 1540282755446259734) (lf 69826438324303)) (node (node (lf 11208532131) (lf 13422862408) (lf 11208532131) (lf 11208532131)) (lf 106115557171377) (lf 105180088500219139439820828) (lf 1144052859522465978))) (node (node (node (lf 900799099506311300) (lf 3227925) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 15906349229) (lf 15301640209) (lf 15906349229) (lf 15906349229)) (lf 1477220814650114056) (lf 123709890896033)) (node (node (lf 99516339626131) (lf 3162431) (lf 99516339626131) (lf 99516339626131)) (node (lf 30239992635415) (lf 123157785346106) (lf 30239992635415) (lf 30239992635415)) (lf 16040714439) (lf 1117020816129425608)) (node (node (lf 12684861595) (lf 3441003) (lf 12684861595) (lf 12684861595)) (node (lf 139101174472877) (lf 139653010145376) (lf 139101174472877) (lf 139101174472877)) (lf 15101272279) (lf 140203773452463)) (node (node (lf 125906229502117) (lf 1966213) (lf 125906229502117) (lf 125906229502117)) (lf 5033746499) (lf 9298167940976811344076) (lf 210015244632126))) (node (node (node (lf 253969) (lf 3293473) (lf 253969) (lf 253969)) (node (lf 11745452199) (lf 12482723880) (lf 11745452199) (lf 11745452199)) (lf 58829979639883) (lf 7181459491)) (node (node (lf 12282224791) (lf 3162443) (lf 12282224791) (lf 12282224791)) (node (lf 171527639580724) (lf 1966272) (lf 171527639580724) (lf 171527639580724)) (lf 6107603027) (lf 1071986469458493610)) (node (node (lf 6375596059) (lf 3449251) (lf 6375596059) (lf 6375596059)) (node (lf 69823216672799) (lf 2031856) (lf 69823216672799) (lf 69823216672799)) (lf 52233044189211) (lf 132507057660081)) (node (node (lf 127005338427555) (lf 12482723847) (lf 127005338427555) (lf 127005338427555)) (lf 55531042086981) (lf 52232909938767) (lf 141304358904001)))) (node (node (node (node (lf 1204357) (lf 3227907) (lf 1204357) (lf 1204357)) (node (lf 58827831861283) (lf 1966087) (lf 58827831861283) (lf 58827831861283)) (lf 56629748359235) (lf 140202699579551)) (node (node (lf 663569) (lf 3211569) (lf 663569) (lf 663569)) (node (lf 3959873587) (lf 119858847760436) (lf 3959873587) (lf 3959873587)) (lf 14027432139) (lf 1062977070777794724)) (node (node (lf 972878685320429704) (lf 3359067) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 11584834534455804051498) (lf 128657088397396) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 120960776315076) (lf 132507057823917)) (node (node (lf 123708011454623) (lf 1089553) (lf 123708011454623) (lf 123708011454623)) (lf 9371810785588483047582) (lf 53332555816989) (lf 1153058409375531192))) (node (node (node (lf 1220741) (lf 3260685) (lf 1220741) (lf 1220741)) (node (lf 4094009381) (lf 1572881) (lf 4094009381) (lf 4094009381)) (lf 127008023109831) (lf 123710025212113)) (node (node (lf 10134659219) (lf 3211577) (lf 10134659219) (lf 10134659219)) (node (lf 11363464596172608782356) (lf 125356540198966) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7449731147) (lf 136904835916005)) (node (node (lf 1286173) (lf 3424613) (lf 1286173) (lf 1286173)) (node (lf 106115557187765) (lf 126458467762266) (lf 106115557187765) (lf 106115557187765)) (lf 122609976533143) (lf 13503516619794991923246)) (node (node (lf 1351717) (lf 14362386518) (lf 1351717) (lf 1351717)) (lf 141300197728417) (lf 139103322218715) (lf 208915598770236))) (node (node (node (lf 368669) (lf 3211543) (lf 368669) (lf 368669)) (node (lf 7449485359) (lf 15704342545) (lf 7449485359) (lf 7449485359)) (lf 119310502125765) (lf 9445746397716005191840)) (node (node (lf 14295474325) (lf 3547567) (lf 14295474325) (lf 14295474325)) (node (lf 11437260579116744491030) (lf 16107651130) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 53331750412361) (lf 61030211084387)) (node (node (lf 14832378013) (lf 3342701) (lf 14832378013) (lf 14832378013)) (node (lf 9298023808194401697964) (lf 16644866148) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 123709622493385) (lf 9372022478413690945710)) (node (node (lf 1026919682631049348) (lf 16912523388) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 13356277955) (lf 9298154428528259072156) (lf 17249067231))) (node (node (node (lf 647199) (lf 3227941) (lf 647199) (lf 647199)) (node (lf 16040452263) (lf 14362001448) (lf 16040452263) (lf 16040452263)) (lf 120410416455883) (lf 59930162520101)) (node (node (lf 118209782145171) (lf 3342667) (lf 118209782145171) (lf 118209782145171)) (node (lf 136901614297269) (lf 116561655005256) (lf 136901614297269) (lf 136901614297269)) (lf 5839151171) (lf 59930565189677)) (node (node (lf 10805829787) (lf 3391869) (lf 10805829787) (lf 10805829787)) (node (lf 106115691405487) (lf 17047683198) (lf 106115691405487) (lf 106115691405487)) (lf 52232909905947) (lf 9445818464107210014896)) (node (node (lf 1035923583015338118) (lf 13422362631) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 117111478853827) (lf 69825364451359) (lf 141304224751809)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 129204361715875) (lf 16912449543) (lf 129204361715875) (lf 129204361715875)) (lf 56630687883331) (lf 9371954918371161129118)) (node (node (lf 1712273) (lf 3391797) (lf 1712273) (lf 1712273)) (node (lf 3959840787) (lf 128654940913716) (lf 3959840787) (lf 3959840787)) (lf 14832771277) (lf 1612349146651181126)) (node (node (lf 32437673615379) (lf 3539291) (lf 32437673615379) (lf 32437673615379)) (node (lf 11584834533905444192282) (lf 139652204838996) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 990910679573102740) (lf 139104127590573)) (node (node (lf 15101075617) (lf 12080685108) (lf 15101075617) (lf 15101075617)) (lf 106115691421857) (lf 68725718605853) (lf 2072795))) (node (node (node (lf 188423) (lf 3211535) (lf 188423) (lf 188423)) (node (lf 11879686315) (lf 14227767313) (lf 11879686315) (lf 11879686315)) (lf 8486466157489704943750) (lf 123710025179297)) (node (node (lf 1220629) (lf 3391803) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 16644489270) (lf 103915996881045) (lf 103915996881045)) (lf 14027448523) (lf 136904835915977)) (node (node (lf 6241361947) (lf 3359079) (lf 6241361947) (lf 6241361947)) (node (lf 103916399665325) (lf 138553095848026) (lf 103916399665325) (lf 103916399665325)) (lf 999917878962077846) (lf 132507192090799)) (node (node (lf 29140078370853) (lf 15033475168) (lf 29140078370853) (lf 29140078370853)) (lf 9445602264933595545760) (lf 121510733455517) (lf 16980484317))) (node (node (node (lf 1417361) (lf 3162395) (lf 1417361) (lf 1417361)) (node (lf 4228243495) (lf 2031633) (lf 4228243495) (lf 4228243495)) (lf 128107132035269) (lf 6913040483)) (node (node (lf 1237015) (lf 3162439) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 13423345736) (lf 105015642742935) (lf 105015642742935)) (lf 132505178595533) (lf 59930565173291)) (node (node (lf 8117414157133615939732) (lf 3482023) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9298023808193998979228) (lf 16108011622) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 14564368585) (lf 132507192074449)) (node (node (lf 56627600613411) (lf 1187847) (lf 56627600613411) (lf 56627600613411)) (lf 1613893) (lf 53332690034767) (lf 17114587327))) (node (node (node (lf 1695889) (lf 3424553) (lf 1695889) (lf 1695889)) (node (lf 26941189365801) (lf 15435874344) (lf 26941189365801) (lf 26941189365801)) (lf 981897982156300482) (lf 1603340847750594596)) (node (node (lf 12416376981) (lf 3342673) (lf 12416376981) (lf 12416376981)) (node (lf 12953526453) (lf 125357748158536) (lf 12953526453) (lf 12953526453)) (lf 1744981) (lf 68726792429613)) (node (node (lf 10671579287) (lf 3506557) (lf 10671579287) (lf 10671579287)) (lf 106115691372703) (lf 12765570287955624935450) (lf 9445818463007429755056)) (node (node (lf 22542605918217) (lf 14362001415) (lf 22542605918217) (lf 22542605918217)) (lf 125908377182403) (lf 123710025195727) (lf 141303956250849)))) (node (node (node (node (lf 1597603) (lf 3547567) (lf 1597603) (lf 1597603)) (node (lf 1053944578930204834) (lf 327697) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 118210990497987) (lf 53332690051153)) (node (node (lf 3422724115) (lf 3522869) (lf 3422724115) (lf 3422724115)) (node (lf 31339638579237) (lf 139650057355316) (lf 31339638579237) (lf 31339638579237)) (lf 15906611405) (lf 13208364209366475784230)) (node (node (lf 10404368998033204142098) (lf 3375457) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33539064504349) (lf 126458199326806) (lf 33539064504349) (lf 33539064504349)) (lf 1540282755446358086) (lf 1957999)) (node (node (lf 6644080675) (lf 12483338298) (lf 6644080675) (lf 6644080675)) (lf 141300197744825) (lf 68725987057741) (lf 2089147))) (node (node (node (lf 1237127) (lf 3326223) (lf 1237127) (lf 1237127)) (node (lf 12685025453) (lf 14630469649) (lf 12685025453) (lf 12685025453)) (lf 44535120453641) (lf 123709890961617)) (node (node (lf 10182981046450943836164) (lf 3522875) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103366241058964) (lf 109963645616186) (lf 103366241058964) (lf 103366241058964)) (lf 13893198023) (lf 136905372803273)) (node (node (lf 6241361941) (lf 3506535) (lf 6241361941) (lf 6241361941)) (node (lf 139100906021021) (lf 128657893703776) (lf 139100906021021) (lf 139100906021021)) (lf 136903762043093) (lf 140203907735759)) (node (node (lf 88255274378863047984037892) (lf 15436128358) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1597507) (lf 139103322218701) (lf 1153060608667254972))) (node (node (node (lf 1417373) (lf 3178785) (lf 1417373) (lf 1417373)) (node (lf 11879702699) (lf 17046683665) (lf 11879702699) (lf 11879702699)) (lf 8560262142083443769480) (lf 7181492323)) (node (node (lf 10256777031044682629126) (lf 3424585) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 855785096552431766) (lf 15033958496) (lf 855785096552431766) (lf 855785096552431766)) (lf 132506252353737) (lf 13355938164705535475786)) (node (node (lf 4228128799) (lf 3473779) (lf 4228128799) (lf 4228128799)) (node (lf 69823216705591) (lf 16108044394) (lf 69823216705591) (lf 69823216705591)) (lf 16711950553) (lf 141303419347177)) (node (node (lf 56628540137507) (lf 12080021511) (lf 56628540137507) (lf 56628540137507)) (lf 55531042021443) (lf 69825498701911) (lf 141304358969585))) (node (node (node (lf 1433759) (lf 3162411) (lf 1433759) (lf 1433759)) (node (lf 132504104607917) (lf 16912449576) (lf 132504104607917) (lf 132504104607917)) (lf 5167996997) (lf 130307766132933)) (node (node (lf 12416458901) (lf 3473749) (lf 12416458901) (lf 12416458901)) (node (lf 1116998273120780468) (lf 16644636744) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 1531274456545771540) (lf 139104396091627)) (node (node (lf 14966579351) (lf 3408255) (lf 14966579351) (lf 14966579351)) (lf 105015911309487) (lf 14832853147) (lf 203416228479026)) (node (node (lf 10920724719606218145828) (lf 15033171975) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 125908377247941) (lf 140202833862871) (lf 9482770506747171700960))))) (node (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 15436144742) (lf 1400875) (lf 1400875)) (lf 8412670172896167501956) (lf 140202699612375)) (node (node (lf 139273) (lf 3522861) (lf 139273) (lf 139273)) (node (lf 3959857203) (lf 109963242962996) (lf 3959857203) (lf 3959857203)) (lf 6241755205) (lf 129757943210148)) (node (node (lf 972865490509791368) (lf 3424599) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 34638576115755) (lf 123159530176596) (lf 34638576115755) (lf 34638576115755)) (lf 121510599237781) (lf 130307900350637)) (node (node (lf 10805829789) (lf 57349) (lf 10805829789) (lf 10805829789)) (lf 9371810785588751548590) (lf 53332555817045) (lf 140754200363192))) (node (node (node (lf 303109) (lf 3178765) (lf 303109) (lf 303109)) (node (lf 7315234859) (lf 12215001142) (lf 7315234859) (lf 7315234859)) (lf 118211393151171) (lf 1585320401457250336)) (node (node (lf 3422773267) (lf 3506487) (lf 3422773267) (lf 3422773267)) (node (lf 33538930286613) (lf 117659958689846) (lf 33538930286613) (lf 33538930286613)) (lf 6376005711) (lf 127558852591782)) (node (node (lf 120407194820755) (lf 3195235) (lf 120407194820755) (lf 120407194820755)) (node (lf 68723570810909) (lf 139652339056726) (lf 68723570810909) (lf 68723570810909)) (lf 12617996332616565440534) (lf 69826438324271)) (node (node (lf 11476967587) (lf 14227767301) (lf 11476967587) (lf 11476967587)) (lf 106115557171361) (lf 105181121531399715726917660) (lf 2072701))) (node (node (node (lf 237585) (lf 3277077) (lf 237585) (lf 237585)) (node (lf 8707709976289488486564) (lf 15302008932) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1477224663142154248) (lf 141302345474209)) (node (node (lf 117108525670547) (lf 3277119) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437260579666835947558) (lf 125356808634426) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 16040845519) (lf 1117024664621465800)) (node (node (lf 14832345243) (lf 3457387) (lf 14832345243) (lf 14832345243)) (node (lf 139101174472861) (lf 126459138850916) (lf 139101174472861) (lf 139101174472861)) (lf 136903762043081) (lf 9372026984762366017742)) (node (node (lf 810742502000967812) (lf 2031621) (lf 810742502000967812) (lf 810742502000967812)) (lf 5570617411) (lf 8265136760400524181660) (lf 210015244501054))) (node (node (node (lf 385041) (lf 3359011) (lf 385041) (lf 385041)) (node (lf 12819226795) (lf 1572904) (lf 12819226795) (lf 12819226795)) (lf 58829979607107) (lf 106993846205060452603936802)) (node (node (lf 14429708439) (lf 3195211) (lf 14429708439) (lf 14429708439)) (node (lf 171527639580712) (lf 2031808) (lf 171527639580712) (lf 171527639580712)) (lf 5704933443) (lf 1941613)) (node (node (lf 4228112407) (lf 3187075) (lf 4228112407) (lf 4228112407)) (node (lf 11732412989545260630046) (lf 16913399932) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 51133398278219) (lf 141303419314385)) (node (node (lf 127005875298467) (lf 12483354682) (lf 127005875298467) (lf 127005875298467)) (lf 97926090784102505085681668) (lf 69825364451415) (lf 141304358772929)))) (node (node (node (node (lf 1335429) (lf 3260675) (lf 1335429) (lf 1335429)) (node (lf 10994736874783114616866) (lf 1966215) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 47834058006599) (lf 9371954918371161194702)) (node (node (lf 1187977) (lf 3309873) (lf 1187977) (lf 1187977)) (node (lf 3691405347) (lf 123157382692916) (lf 3691405347) (lf 3691405347)) (lf 13758980293) (lf 1892455)) (node (node (lf 972878685320413320) (lf 3391835) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 11584834534455804051482) (lf 16107864148) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 120960776315028) (lf 139104396091597)) (node (node (lf 12953329821) (lf 327685) (lf 12953329821) (lf 12953329821)) (lf 9371806279240076607646) (lf 51133398294605) (lf 1153058409375531192))) (node (node (node (lf 1351813) (lf 3293453) (lf 1351813) (lf 1351813)) (node (lf 7315234853) (lf 1573009) (lf 7315234853) (lf 7315234853)) (lf 7896134315035445444742) (lf 141302345490653)) (node (node (lf 10403094675) (lf 3227961) (lf 10403094675) (lf 10403094675)) (node (lf 11363446580124630417428) (lf 126456051843126) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6375989319) (lf 128108608659657)) (node (node (lf 2214830107) (lf 3457381) (lf 2214830107) (lf 2214830107)) (node (lf 106115557187757) (lf 128657491050586) (lf 106115557187757) (lf 106115557187757)) (lf 122060287959238) (lf 132507192090855)) (node (node (lf 29139809902627) (lf 14630469637) (lf 29139809902627) (lf 29139809902627)) (lf 106115288670369) (lf 123709890977949) (lf 208915598639164))) (node (node (node (lf 630813) (lf 3227927) (lf 630813) (lf 630813)) (node (lf 3154468903) (lf 15704662122) (lf 3154468903) (lf 3154468903)) (lf 128106595147973) (lf 9445746397716005126304)) (node (node (lf 14295670933) (lf 3178821) (lf 14295670933) (lf 14295670933)) (node (lf 105015777091751) (lf 16644522042) (lf 105015777091751) (lf 105015777091751)) (lf 53331750395977) (lf 61030211084363)) (node (node (lf 12684861589) (lf 3162479) (lf 12684861589) (lf 12684861589)) (node (lf 9298023808194401697948) (lf 138553766936676) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 136904298930389) (lf 141303419363565)) (node (node (lf 1368103) (lf 17046683653) (lf 1368103) (lf 1368103)) (lf 13624713411) (lf 9298167940976408625308) (lf 17249067199))) (node (node (node (lf 9961593105864873607174) (lf 3309863) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 16040583343) (lf 14630469672) (lf 16040583343) (lf 16040583343)) (lf 129206375243971) (lf 55531981545509)) (node (node (lf 118209782210711) (lf 3178833) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953526455) (lf 117661166649416) (lf 12953526455) (lf 12953526455)) (lf 5839151123) (lf 68726792478797)) (node (node (lf 10805829783) (lf 3416479) (lf 10805829783) (lf 10805829783)) (node (lf 106115691405471) (lf 139654889193596) (lf 106115691405471) (lf 106115691405471)) (lf 50033349713947) (lf 8892402629997261095088)) (node (node (lf 1035927981061849222) (lf 13422878792) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 125907571876035) (lf 69825364418639) (lf 141304224686305)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 837765199746654370) (lf 16912539772) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630687948871) (lf 9371954918370892693662)) (node (node (lf 1204243) (lf 3424565) (lf 1204243) (lf 1204243)) (node (lf 92484965266054652776169490) (lf 16107601972) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 15906513101) (lf 1612349146651181094)) (node (node (lf 50031738740763) (lf 3277149) (lf 50031738740763) (lf 50031738740763)) (node (lf 855787295844155546) (lf 119861129461846) (lf 855787295844155546) (lf 855787295844155546)) (lf 1761367) (lf 9298240007368016167116)) (node (node (lf 8265006124671624773776) (lf 12214255621) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 141300197744829) (lf 53332555767885) (lf 2072763))) (node (node (node (lf 319495) (lf 3244303) (lf 319495) (lf 319495)) (node (lf 11611234469) (lf 14228267092) (lf 11611234469) (lf 11611234469)) (lf 1646665) (lf 141302345490641)) (node (node (lf 46732801122323) (lf 3440955) (lf 46732801122323) (lf 46732801122323)) (node (lf 103366442524836) (lf 138550679928886) (lf 103366442524836) (lf 103366442524836)) (lf 14027448519) (lf 136905372803301)) (node (node (lf 2214830101) (lf 3408231) (lf 2214830101) (lf 2214830101)) (node (lf 103916399665309) (lf 139652607492186) (lf 103916399665309) (lf 103916399665309)) (lf 122060220711062) (lf 140203907735783)) (node (node (lf 55528357437477) (lf 15301640197) (lf 55528357437477) (lf 55528357437477)) (lf 9445602264933595480224) (lf 123709890928845) (lf 16980484285))) (node (node (node (lf 1679505) (lf 3195163) (lf 1679505) (lf 1679505)) (node (lf 7449468967) (lf 2031761) (lf 7449468967) (lf 7449468967)) (lf 128107668906181) (lf 7181475939)) (node (node (lf 47832446984211) (lf 3342663) (lf 47832446984211) (lf 47832446984211)) (node (lf 104465954168998) (lf 14228652116) (lf 104465954168998) (lf 104465954168998)) (lf 132505178595529) (lf 59930564976683)) (node (node (lf 1302559) (lf 3359091) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 16644882534) (lf 1564735) (lf 1564735)) (lf 16711885013) (lf 132507192074417)) (node (node (lf 30239724216359) (lf 1187975) (lf 30239724216359) (lf 30239724216359)) (lf 46734143692867) (lf 69825498701915) (lf 140203773386943))) (node (node (node (lf 1302663) (lf 3457321) (lf 1302663) (lf 1302663)) (node (lf 1369121227842879504) (lf 15704342568) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 1053955576194228418) (lf 1603336999258325028)) (node (node (lf 14563860629) (lf 3375445) (lf 14563860629) (lf 14563860629)) (node (lf 136902151184565) (lf 126457259802696) (lf 136902151184565) (lf 136902151184565)) (lf 51132995624981) (lf 13429720636300764741676)) (node (node (lf 12819095707) (lf 3539325) (lf 12819095707) (lf 12819095707)) (lf 140200686117047) (lf 12765561280206010400794) (lf 811091)) (node (node (lf 31338833174537) (lf 14362402902) (lf 31338833174537) (lf 31338833174537)) (lf 117111747322053) (lf 140202833862875) (lf 141303956250817)))) (node (node (node (node (lf 873787397950718084) (lf 3383707) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1053944579064422562) (lf 1187880) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 127007083520195) (lf 1585320401457348688)) (node (node (lf 5570207763) (lf 3359031) (lf 5570207763) (lf 5570207763)) (node (lf 31339638579221) (lf 102266795671606) (lf 31339638579221) (lf 31339638579221)) (lf 8707854109071898132676) (lf 131407277777063)) (node (node (lf 87421711769747) (lf 3408225) (lf 87421711769747) (lf 87421711769747)) (node (lf 68723570860085) (lf 128657222615126) (lf 68723570860085) (lf 68723570860085)) (lf 12617996332616565440534) (lf 69826438324327)) (node (node (lf 3422871587) (lf 1572869) (lf 3422871587) (lf 3422871587)) (lf 106115691323553) (lf 68725987057693) (lf 1925339))) (node (node (node (lf 1368199) (lf 3522835) (lf 1368199) (lf 1368199)) (node (lf 15906250925) (lf 14630920282) (lf 15906250925) (lf 15906250925)) (lf 44535120437257) (lf 141302345474265)) (node (node (lf 10537312403) (lf 3178813) (lf 10537312403) (lf 10537312403)) (node (lf 846777897163456660) (lf 116560715481146) (lf 846777897163456660) (lf 846777897163456660)) (lf 14966972619) (lf 9150666052579048063176)) (node (node (lf 6241624093) (lf 3539303) (lf 6241624093) (lf 6241624093)) (node (lf 106115557138605) (lf 16107962464) (lf 106115557138605) (lf 106115557138605)) (lf 14564384981) (lf 140203907735727)) (node (node (lf 99517413499043) (lf 15704342533) (lf 99517413499043) (lf 99517413499043)) (lf 4765294659) (lf 139103322218653) (lf 2089087))) (node (node (node (lf 1679517) (lf 3211553) (lf 1679517) (lf 1679517)) (node (lf 11879702695) (lf 17046839422) (lf 11879702695) (lf 11879702695)) (lf 8560262142083443753096) (lf 6913024067)) (node (node (lf 10671546515) (lf 3457353) (lf 10671546515) (lf 10671546515)) (node (lf 104465886920854) (lf 15302393956) (lf 104465886920854) (lf 104465886920854)) (lf 8265082710607389065360) (lf 13355938164705535475754)) (node (node (lf 6375612447) (lf 3506547) (lf 6375612447) (lf 6375612447)) (node (lf 69823216705583) (lf 16644915306) (lf 69823216705583) (lf 69823216705583)) (lf 16711885001) (lf 132507057856721)) (node (node (lf 56628540203047) (lf 12080701492) (lf 56628540203047) (lf 56628540203047)) (lf 46734412161093) (lf 53332690001951) (lf 141304358969569))) (node (node (node (lf 1695903) (lf 3195179) (lf 1695903) (lf 1695903)) (node (lf 864788446912544912) (lf 17046683688) (lf 864788446912544912) (lf 864788446912544912)) (lf 7315497035) (lf 130307766132901)) (node (node (lf 14563942549) (lf 3490133) (lf 14563942549) (lf 14563942549)) (node (lf 1531963) (lf 138551887888456) (lf 1531963) (lf 1531963)) (lf 1531270608053633044) (lf 132507057873101)) (node (node (lf 14966841503) (lf 3441023) (lf 14966841503) (lf 14966841503)) (lf 105015911309471) (lf 14967070923) (lf 141303956185305)) (node (node (lf 10920688686960707141640) (lf 15033491552) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 7822338331541218279556) (lf 123710025162911) (lf 9482770506747171700928))))) (node (node (node (node (node (lf 548883) (lf 3195139) (lf 548883) (lf 548883)) (node (lf 58827831877675) (lf 15704342535) (lf 58827831877675) (lf 58827831877675)) (lf 1630279) (lf 122610245099679)) (node (node (lf 270353) (lf 3440943) (lf 270353) (lf 270353)) (node (lf 3557187619) (lf 116560312827956) (lf 3557187619) (lf 3557187619)) (lf 7315497029) (lf 127558718357668)) (node (node (lf 972878685320429716) (lf 3473751) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 34638576115739) (lf 125358553464916) (lf 34638576115739) (lf 34638576115739)) (lf 119311307415701) (lf 139104396091621)) (node (node (lf 12953329823) (lf 1089543) (lf 12953329823) (lf 12953329823)) (lf 9371810785588751548574) (lf 53332555817037) (lf 140754200232120))) (node (node (node (lf 565253) (lf 3195149) (lf 565253) (lf 565253)) (node (lf 4094042157) (lf 12482723857) (lf 4094042157) (lf 4094042157)) (lf 127007486173379) (lf 1585320401323032608)) (node (node (lf 5570256915) (lf 3522871) (lf 5570256915) (lf 5570256915)) (node (lf 31339638464533) (lf 119858981978166) (lf 31339638464533) (lf 31339638464533)) (lf 7449747535) (lf 130857387475110)) (node (node (lf 837756402579759250) (lf 3375461) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11658617006051033448476) (lf 123159932829786) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 122610110881991) (lf 69826438291535)) (node (node (lf 11476983971) (lf 14228168788) (lf 11476983971) (lf 11476983971)) (lf 141300197728441) (lf 123709890978005) (lf 68726792364093))) (node (node (node (lf 368657) (lf 3326229) (lf 368657) (lf 368657)) (node (lf 1433647) (lf 15435874321) (lf 1433647) (lf 1433647)) (lf 1477224663142137864) (lf 9445746397716005191888)) (node (node (lf 117110136283283) (lf 3309887) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437260579666835947542) (lf 126456320278586) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 8781650092566125297862) (lf 1117024664621449416)) (node (node (lf 10805813397) (lf 3506539) (lf 10805813397) (lf 10805813397)) (node (lf 139100905971885) (lf 128658162139236) (lf 139100905971885) (lf 139100905971885)) (lf 14564384969) (lf 9372026984762366017710)) (node (node (lf 1026915284114751620) (lf 2031749) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 6644359235) (lf 9298167940976811344028) (lf 1720444884026638398))) (node (node (node (lf 647185) (lf 3457315) (lf 647185) (lf 647185)) (node (lf 16040452267) (lf 13422362664) (lf 16040452267) (lf 16040452267)) (lf 12175256455500821782594) (lf 1876069)) (node (node (lf 14429905047) (lf 3244363) (lf 14429905047) (lf 14429905047)) (node (lf 106115288719541) (lf 16913006716) (lf 106115288719541) (lf 106115288719541)) (lf 5704933395) (lf 68726792478821)) (node (node (lf 6375596055) (lf 3219847) (lf 6375596055) (lf 6375596055)) (node (lf 11732696719070564040734) (lf 17047617662) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 51133398278171) (lf 132506789224625)) (node (node (lf 127005875364007) (lf 1572871) (lf 127005875364007) (lf 127005875364007)) (lf 97926681079912863791333380) (lf 52232909938719) (lf 141304224751857)))) (node (node (node (node (lf 1597573) (lf 3326211) (lf 1597573) (lf 1597573)) (node (lf 129204361732267) (lf 2031623) (lf 129204361732267) (lf 129204361732267)) (lf 56630151028807) (lf 8265145767599913156766)) (node (node (lf 1319057) (lf 3277107) (lf 1319057) (lf 1319057)) (node (lf 3691405331) (lf 125356405981236) (lf 3691405331) (lf 3691405331)) (lf 14832738507) (lf 61029808365639)) (node (node (lf 1269787) (lf 3440987) (lf 1269787) (lf 1269787)) (node (lf 11584834534455803985946) (lf 16644735060) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 118761551593620) (lf 139104396091565)) (node (node (lf 15100813469) (lf 1089576) (lf 15100813469) (lf 15100813469)) (lf 106115691421881) (lf 68725718605909) (lf 2089213))) (node (node (node (lf 1613957) (lf 3326221) (lf 1613957) (lf 1613957)) (node (lf 7315365933) (lf 13422362641) (lf 7315365933) (lf 7315365933)) (lf 8486430125394151096454) (lf 123710025179345)) (node (node (lf 10403111059) (lf 3277113) (lf 10403111059) (lf 10403111059)) (node (lf 11363464594523139899412) (lf 128655075131446) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7449731143) (lf 136905372803303)) (node (node (lf 1946378261) (lf 3506533) (lf 1946378261) (lf 1946378261)) (node (lf 106115557187741) (lf 16107913306) (lf 106115557187741) (lf 106115557187741)) (lf 122060287959190) (lf 140203907735787)) (node (node (lf 55528088969251) (lf 14630821978) (lf 55528088969251) (lf 55528088969251)) (lf 7121298999747529801888) (lf 121510733455565) (lf 1711436585126035516))) (node (node (node (lf 9887797121271134814212) (lf 3277079) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 4228243499) (lf 1966097) (lf 4228243499) (lf 4228243499)) (lf 128106595147913) (lf 9445746397715736690848)) (node (node (lf 117110136348821) (lf 3195205) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015777091735) (lf 138550948364346) (lf 105015777091735) (lf 105015777091735)) (lf 12396576851988690042896) (lf 61030211084331)) (node (node (lf 14832345237) (lf 3285391) (lf 14832345237) (lf 14832345237)) (node (lf 9298023808194401632412) (lf 139653278580836) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 15101272277) (lf 132507192107185)) (node (node (lf 25841275035683) (lf 17046741118) (lf 25841275035683) (lf 25841275035683)) (lf 13624729795) (lf 1826911) (lf 17114718431))) (node (node (node (lf 1302673) (lf 3375401) (lf 1302673) (lf 1302673)) (node (lf 8781505959783715651750) (lf 15033172008) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129207314784459) (lf 59930162274341)) (node (node (lf 7896026205551422750854) (lf 3211601) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 136902151184567) (lf 119860189937736) (lf 136902151184567) (lf 136902151184567)) (lf 6107586627) (lf 68726792478765)) (node (node (lf 12819112095) (lf 3441021) (lf 12819112095) (lf 12819112095)) (lf 140200686117051) (lf 12765570287955625001034) (lf 9445818464107209818288)) (node (node (lf 1035927981531652230) (lf 14227767303) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 117111747289283) (lf 69825364418591) (lf 141304224686273)))) (node (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 1053937981860438178) (lf 17046683655) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 98530627489893313900199942) (lf 9371950412022486253726)) (node (node (lf 1543675923) (lf 3473717) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 16644472884) (lf 1482805) (lf 1482805)) (lf 14832738501) (lf 1612345298024710182)) (node (node (lf 50031738707987) (lf 3342685) (lf 50031738707987) (lf 50031738707987)) (node (lf 1548349) (lf 123159664394326) (lf 1548349) (lf 1548349)) (lf 52232641470535) (lf 9298240007368016167084)) (node (node (lf 1335331) (lf 12214902838) (lf 1335331) (lf 1335331)) (lf 106115691389105) (lf 68725987057749) (lf 2089195))) (node (node (node (lf 581639) (lf 3260687) (lf 581639) (lf 581639)) (node (lf 12684992683) (lf 14362001425) (lf 12684992683) (lf 12684992683)) (lf 44535120453701) (lf 123710025113761)) (node (node (lf 46732801187861) (lf 3473723) (lf 46732801187861) (lf 46732801187861)) (node (lf 103366442524820) (lf 139650191573046) (lf 103366442524820) (lf 103366442524820)) (lf 14966989007) (lf 132506789388489)) (node (node (lf 4093911069) (lf 3424615) (lf 4093911069) (lf 4093911069)) (node (lf 139100906021045) (lf 125359358771296) (lf 139100906021045) (lf 139100906021045)) (lf 123709622509781) (lf 132507192058063)) (node (node (lf 55528894308389) (lf 15301910628) (lf 55528894308389) (lf 55528894308389)) (lf 9445602264933327044768) (lf 139103322218709) (lf 16980353213))) (node (node (node (lf 1286277) (lf 3244315) (lf 1286277) (lf 1286277)) (node (lf 7449600047) (lf 16912449553) (lf 7449600047) (lf 7449600047)) (lf 128107132035209) (lf 6778806339)) (node (node (lf 47832447049751) (lf 3375433) (lf 47832447049751) (lf 47832447049751)) (node (lf 104465954168982) (lf 14362869846) (lf 104465954168982) (lf 104465954168982)) (lf 132506252353743) (lf 61030076801099)) (node (node (lf 2214846491) (lf 3391859) (lf 2214846491) (lf 2214846491)) (node (lf 34638576148527) (lf 138553901154406) (lf 34638576148527) (lf 34638576148527)) (lf 136904298930377) (lf 141303419363537)) (node (node (lf 56628003282983) (lf 327687) (lf 56628003282983) (lf 56628003282983)) (lf 55530236715075) (lf 53332690034719) (lf 1153061708313116862))) (node (node (node (lf 1433735) (lf 3506473) (lf 1433735) (lf 1433735)) (node (lf 106114751783085) (lf 1966120) (lf 106114751783085) (lf 106114751783085)) (lf 1679437) (lf 13134568224772871192612)) (node (node (lf 12416458903) (lf 3391829) (lf 12416458903) (lf 12416458903)) (node (lf 16711622837) (lf 128656283091016) (lf 16711622837) (lf 16711622837)) (lf 46734814781461) (lf 13429788191944442740780)) (node (node (lf 14966579355) (lf 3359103) (lf 14966579355) (lf 14966579355)) (lf 140200686117039) (lf 12765570287405265141786) (lf 811059)) (node (node (lf 31338833158153) (lf 14630469639) (lf 31338833158153) (lf 31338833158153)) (lf 125907840344261) (lf 123710025195679) (lf 141303956119745)))) (node (node (node (node (lf 1089541) (lf 3178761) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 12080021521) (lf 1417261) (lf 1417261)) (lf 118211393167559) (lf 12986944728738600452128)) (node (node (lf 1812127763) (lf 3408183) (lf 1812127763) (lf 1812127763)) (node (lf 33538661834789) (lf 12886392886) (lf 33538661834789) (lf 33538661834789)) (lf 1695823) (lf 130857454854342)) (node (node (lf 102815008792731) (lf 3440993) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723570860077) (lf 16107880534) (lf 68723570860077) (lf 68723570860077)) (lf 1540282755446358038) (lf 61030076833871)) (node (node (lf 6644129827) (lf 1572997) (lf 6644129827) (lf 6644129827)) (lf 141300197744817) (lf 68725718556749) (lf 1925307))) (node (node (node (lf 1630343) (lf 3178773) (lf 1630343) (lf 1630343)) (node (lf 12684992677) (lf 15033171985) (lf 12684992677) (lf 12684992677)) (lf 1477224663142154308) (lf 123709890961569)) (node (node (lf 12147925139) (lf 3277117) (lf 12147925139) (lf 12147925139)) (node (lf 1499191) (lf 117660227125306) (lf 1499191) (lf 1499191)) (lf 16040714443) (lf 1117024664621465828)) (node (node (lf 10805813403) (lf 3359083) (lf 10805813403) (lf 10805813403)) (node (lf 106115557138589) (lf 16644833376) (lf 106115557138589) (lf 106115557138589)) (lf 123709622509769) (lf 131407411994831)) (node (node (lf 125905692565667) (lf 15704563818) (lf 125905692565667) (lf 125905692565667)) (lf 5033730115) (lf 139103053717709) (lf 69826438225983))) (node (node (node (lf 1679533) (lf 3244321) (lf 1679533) (lf 1679533)) (node (lf 12819243183) (lf 12080021544) (lf 12819243183) (lf 12819243183)) (lf 1663051) (lf 6913024035)) (node (node (lf 12282159251) (lf 3490121) (lf 12282159251) (lf 12282159251)) (node (lf 1515577) (lf 15436611686) (lf 1515577) (lf 1515577)) (lf 8855378520966094717072) (lf 13355929156955920744490)) (node (node (lf 2080595991) (lf 3539315) (lf 2080595991) (lf 2080595991)) (node (lf 69823216705567) (lf 138554169589866) (lf 69823216705567) (lf 69823216705567)) (lf 9150593986187843240136) (lf 132507057856689)) (node (node (lf 88859811120685952352403462) (lf 12214255623) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 55530505183301) (lf 69825498701903) (lf 141304358969537))) (node (node (node (lf 1695919) (lf 3260715) (lf 1695919) (lf 1695919)) (node (lf 1080961229026328720) (lf 100067638165556) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 5436448837) (lf 128108474179749)) (node (node (lf 14564139157) (lf 3539285) (lf 14564139157) (lf 14564139157)) (node (lf 34638710399019) (lf 139651399532616) (lf 34638710399019) (lf 34638710399019)) (lf 12544200348022960848916) (lf 132507057873069)) (node (node (lf 8191210140627843104918) (lf 3473791) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200551833775) (lf 14967070875) (lf 141303956185273)) (node (node (lf 10920724715757726105608) (lf 15301640199) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 8412634141899923931268) (lf 140202833862863) (lf 9482770506747171569856))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3219847) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 58827831894059) (lf 15704580202) (lf 58827831894059) (lf 58827831894059)) (lf 47833655337027) (lf 140202699579599)) (node (node (lf 401425) (lf 3178801) (lf 401425) (lf 401425)) (node (lf 3557187603) (lf 117659824472116) (lf 3557187603) (lf 3557187603)) (lf 7315628109) (lf 129757741613220)) (node (node (lf 972878684649324680) (lf 3490135) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 34638576050203) (lf 126458065109076) (lf 34638576050203) (lf 34638576050203)) (lf 121510330671253) (lf 132507057823949)) (node (node (lf 15100813471) (lf 1187845) (lf 15100813471) (lf 15100813471)) (lf 9371810785588751483038) (lf 68725987057755) (lf 136904768684216))) (node (node (node (lf 1122437) (lf 3244301) (lf 1122437) (lf 1122437)) (node (lf 7315267629) (lf 12483436602) (lf 7315267629) (lf 7315267629)) (lf 127008023044291) (lf 123710025212121)) (node (node (lf 82814444134824463330082835) (lf 3178809) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11363464596172608782372) (lf 123157516910646) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5302214727) (lf 132506789404901)) (node (node (lf 981871590655615122) (lf 3391845) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11658900734477227884572) (lf 125358956118106) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 122610110881943) (lf 69826438291503)) (node (node (lf 93469629776035) (lf 14362001413) (lf 93469629776035) (lf 93469629776035)) (lf 106115557105825) (lf 123709890977997) (lf 208915598770268))) (node (node (node (lf 630801) (lf 3162391) (lf 630801) (lf 630801)) (node (lf 3288719399) (lf 15436226662) (lf 3288719399) (lf 3288719399)) (lf 114912455614661) (lf 8302034753247350751392)) (node (node (lf 12147990677) (lf 3350935) (lf 12147990677) (lf 12147990677)) (node (lf 11437233557518980268054) (lf 128655343566906) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 1712209) (lf 1925227)) (node (node (lf 12684894365) (lf 3309933) (lf 12684894365) (lf 12684894365)) (node (lf 139100905971869) (lf 16107995236) (lf 139100905971869) (lf 139100905971869)) (lf 16711885015) (lf 9372026984762365821102)) (node (node (lf 1026919682161262724) (lf 16912449541) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 6644392003) (lf 9298167940976811278492) (lf 1720444884026638398))) (node (node (node (lf 385055) (lf 3522851) (lf 385055) (lf 385055)) (node (lf 12819226791) (lf 14227767336) (lf 12819226791) (lf 12819226791)) (lf 12175328513094859710530) (lf 59930162520133)) (node (node (lf 100615985488019) (lf 3260747) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416639157) (lf 17047224446) (lf 12416639157) (lf 12416639157)) (lf 6107619411) (lf 59930565189709)) (node (node (lf 6375858207) (lf 3375485) (lf 6375858207) (lf 6375858207)) (node (lf 106115691405495) (lf 16913465468) (lf 106115691405495) (lf 106115691405495)) (lf 52232909905995) (lf 9445818464107210014928)) (node (node (lf 819750800901554310) (lf 1572999) (lf 819750800901554310) (lf 819750800901554310)) (lf 112713432342723) (lf 69825364451407) (lf 141304224751841)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 102815948431523) (lf 2031751) (lf 102815948431523) (lf 102815948431523)) (lf 56630687899719) (lf 9371954918371161194654)) (node (node (lf 1450129) (lf 3375413) (lf 1450129) (lf 1450129)) (node (lf 3959840803) (lf 126455917625396) (lf 3959840803) (lf 3959840803)) (lf 14027432133) (lf 61029808365607)) (node (node (lf 50031738724379) (lf 3490139) (lf 50031738724379) (lf 50031738724379)) (node (lf 11584825526706189451290) (lf 138552693194836) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 120960574849172) (lf 139104127590605)) (node (node (lf 123708011454621) (lf 12080021509) (lf 123708011454621) (lf 123708011454621)) (lf 106115691421873) (lf 51133398294557) (lf 2072811))) (node (node (node (lf 73735) (lf 3162383) (lf 73735) (lf 73735)) (node (lf 90673421238059478307651620) (lf 13422960712) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8486466154191170060422) (lf 141302345490649)) (node (node (lf 84672462880915) (lf 3359035) (lf 84672462880915) (lf 84672462880915)) (node (lf 11363464596172608667668) (lf 16107618358) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7449862223) (lf 132506789404873)) (node (node (lf 4093878299) (lf 3539301) (lf 4093878299) (lf 4093878299)) (node (lf 139101174472891) (lf 16644784218) (lf 139101174472891) (lf 139101174472891)) (lf 118761685827734) (lf 132507192090831)) (node (node (lf 55528894275619) (lf 15033171973) (lf 55528894275619) (lf 55528894275619)) (lf 9445602264933595545776) (lf 139103053766869) (lf 1711436585126035516))) (node (node (node (lf 1286289) (lf 3293463) (lf 1286289) (lf 1286289)) (node (lf 7449468971) (lf 1966225) (lf 7449468971) (lf 7449468971)) (lf 119311039013061) (lf 9445746396616225063072)) (node (node (lf 7822230220957683957892) (lf 3342661) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107859607) (lf 139650460008506) (lf 101717107859607) (lf 101717107859607)) (lf 12396644407632502292496) (lf 59930565173323)) (node (node (lf 14832607389) (lf 3309935) (lf 14832607389) (lf 14832607389)) (node (lf 9298010295745849426076) (lf 128658296356966) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 136903762026697) (lf 141303419363561)) (node (node (lf 30239321546787) (lf 139271) (lf 30239321546787) (lf 30239321546787)) (lf 111063963566275) (lf 53332690034775) (lf 17114718399))) (node (node (node (lf 1433745) (lf 3408169) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 15301640232) (lf 1450033) (lf 1450033)) (lf 129206509461699) (lf 1603340847750594628)) (node (node (lf 10805764245) (lf 3244369) (lf 10805764245) (lf 10805764245)) (node (lf 16711622839) (lf 123158724870216) (lf 16711622839) (lf 16711622839)) (lf 6107586579) (lf 68726792429645)) (node (node (lf 14966595743) (lf 3473789) (lf 14966595743) (lf 14966595743)) (lf 106115691372719) (lf 12765570287955625000986) (lf 9445818464106941382832)) (node (node (lf 31338833174565) (lf 14228185172) (lf 31338833174565) (lf 31338833174565)) (lf 125907840311491) (lf 123710025195735) (lf 141304224555201)))) (node (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 1053944579064430763) (lf 17046757502) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 98531217785703672605851654) (lf 1843297)) (node (node (lf 1812111379) (lf 3506485) (lf 1812111379) (lf 1812111379)) (node (lf 33538930286643) (lf 138550545711156) (lf 33538930286643) (lf 33538930286643)) (lf 15906480325) (lf 1612349146650951718)) (node (node (lf 10404224882845128286226) (lf 3318163) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33539064504365) (lf 125358687682646) (lf 33539064504365) (lf 33539064504365)) (lf 47834326425623) (lf 9298226494919463764140)) (node (node (lf 2885984291) (lf 12482723845) (lf 2885984291) (lf 2885984291)) (lf 106115691389089) (lf 53332555767837) (lf 2089179))) (node (node (node (lf 1122439) (lf 3293455) (lf 1122439) (lf 1122439)) (node (lf 11879686309) (lf 14362484822) (lf 11879686309) (lf 11879686309)) (lf 40136939708425) (lf 141302345490593)) (node (node (lf 10182836931262867980292) (lf 3506491) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101167217803412) (lf 12886425658) (lf 101167217803412) (lf 101167217803412)) (lf 16040730831) (lf 136904835899593)) (node (node (lf 4093878293) (lf 3457383) (lf 4093878293) (lf 4093878293)) (node (lf 139100906021037) (lf 126458870415456) (lf 139100906021037) (lf 139100906021037)) (lf 119311441764553) (lf 132507192058031)) (node (node (lf 55528894341157) (lf 15435874309) (lf 55528894341157) (lf 55528894341157)) (lf 9445602263833815416992) (lf 123709890928797) (lf 141304224653533))) (node (node (node (lf 1679493) (lf 3277083) (lf 1679493) (lf 1679493)) (node (lf 91277957943850287122169894) (lf 16912621692) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 8560262142083443769540) (lf 6778806307)) (node (node (lf 10256632915856606773254) (lf 3408201) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101167352037526) (lf 14631305306) (lf 101167352037526) (lf 101167352037526)) (lf 132506252353741) (lf 61030076801067)) (node (node (lf 2214846487) (lf 3424627) (lf 2214846487) (lf 2214846487)) (node (lf 34638576148511) (lf 139653412798566) (lf 34638576148511) (lf 34638576148511)) (lf 15101272265) (lf 132507191877809)) (node (node (lf 56628540153895) (lf 1105960) (lf 56628540153895) (lf 56628540153895)) (lf 46734412128323) (lf 53332690001999) (lf 141304359002361))) (node (node (node (lf 1695879) (lf 3522857) (lf 1695879) (lf 1695879)) (node (lf 132504104607919) (lf 2031656) (lf 132504104607919) (lf 132504104607919)) (lf 5436448843) (lf 1603340847750348836)) (node (node (lf 14563942551) (lf 3424597) (lf 14563942551) (lf 14563942551)) (node (lf 16711688377) (lf 16107765832) (lf 16711688377) (lf 16711688377)) (lf 1531274456545771588) (lf 132507057873125)) (node (node (lf 12819095703) (lf 3383707) (lf 12819095703) (lf 12819095703)) (lf 140200686117023) (lf 14967087323) (lf 679987)) (node (node (lf 89462576903014139050622984) (lf 14630838362) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 125908377215173) (lf 123710025162959) (lf 141303419248833)))) (node (node (node (node (lf 73733) (lf 3211529) (lf 73733) (lf 73733)) (node (lf 3020251173) (lf 12080783412) (lf 3020251173) (lf 3020251173)) (lf 127007486189767) (lf 1585320401457348640)) (node (node (lf 3422740499) (lf 3424567) (lf 3422740499) (lf 3422740499)) (node (lf 33538661834773) (lf 109963377180726) (lf 33538661834773) (lf 33538661834773)) (lf 5436465227) (lf 130857454854310)) (node (node (lf 102814874558611) (lf 3490145) (lf 102814874558611) (lf 102814874558611)) (node (lf 68723570860061) (lf 16644751446) (lf 68723570860061) (lf 68723570860061)) (lf 1540278906820018198) (lf 61030076833839)) (node (node (lf 87650737709102135901454371) (lf 13422362629) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 141300197744801) (lf 68725718556701) (lf 1794235))) (node (node (node (lf 9740205138888510980100) (lf 3195157) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15906218149) (lf 15033573472) (lf 15906218149) (lf 15906218149)) (lf 12101424440460528091144) (lf 141302345474257)) (node (node (lf 14295408787) (lf 3309885) (lf 14295408787) (lf 14295408787)) (node (lf 34638307680279) (lf 119859250413626) (lf 34638307680279) (lf 34638307680279)) (lf 14966972615) (lf 1080992019110461640)) (node (node (lf 10537361557) (lf 3391851) (lf 10537361557) (lf 10537361557)) (node (lf 139101174472885) (lf 138553498501216) (lf 139101174472885) (lf 139101174472885)) (lf 136904298930391) (lf 140203773452495)) (node (node (lf 125906229436579) (lf 1966085) (lf 125906229436579) (lf 125906229436579)) (lf 6644342851) (lf 139103053717661) (lf 210015244632158))) (node (node (node (lf 918828892453732484) (lf 3277089) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 16040468655) (lf 12214255656) (lf 16040468655) (lf 16040468655)) (lf 58829979623499) (lf 7181459523)) (node (node (lf 14429642899) (lf 3539273) (lf 14429642899) (lf 14429642899)) (node (lf 31339772813353) (lf 15705047146) (lf 31339772813353) (lf 31339772813353)) (lf 5839167571) (lf 13355938164155175485482)) (node (node (lf 4228112411) (lf 3252619) (lf 4228112411) (lf 4228112411)) (node (lf 69823216672815) (lf 139653681234026) (lf 69823216672815) (lf 69823216672815)) (lf 1794139) (lf 141303419347153)) (node (node (lf 100617059360931) (lf 12214919222) (lf 100617059360931) (lf 100617059360931)) (lf 55531042054213) (lf 69825498701855) (lf 141304358904033))) (node (node (node (lf 927837191354318982) (lf 3309867) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1080969475564863632) (lf 102266661453876) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 6241787981) (lf 130307497435301)) (node (node (lf 12416458889) (lf 3359063) (lf 12416458889) (lf 12416458889)) (node (lf 34638710399003) (lf 117661971955796) (lf 34638710399003) (lf 34638710399003)) (lf 1531274456545656852) (lf 139104127639781)) (node (node (lf 1318945) (lf 3506559) (lf 1318945) (lf 1318945)) (lf 140200551833759) (lf 999920078253801626) (lf 136904835801273)) (node (node (lf 10920724719606218145800) (lf 15301927012) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 8412670170696942895236) (lf 140202833862815) (lf 9482770506746634698944))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1192679c823009933c60da8bb499df17343e34ced87be19ba675ca2b0fee293a401cbf50cdd2006401880099d3103c28c4ce78dc61dc45274ce592e22fec27c4ce387be33863378cdf97e613da66ec06b0e5220dc48b894e99b70814104856f0ada043c08a846308be2df25c0c0e5170123864b188e086970f2c245840086930d2c02c834899b3068416782b699af19443298b530e562d6a639c7ab12ce206c4ba8b7897fb135c639434386862ff266ac493091e1a02669c73703c21a7a651c4291945334624c805f0b761c5a667c49507f533362138ccd0d3a14cc39b873501d601fa666c019084e1a74351873703cd332e59a853f162d33266648aef0a7e2baa664c5430aaa2c52663c4950801331639b876e998702340488a37147e14fc3264cc180a2014c04887170ee132fe140828315361e6455a4cbd8f1a1e445b4893d8ba62cba2b3c7af12ce206c49e89530db2159c3bc4cbb8aae193265cc33f056932de20f869c996b1ccc34e4cb38a7614ba658c5f70c8932be1fb855116d932b6210852e99571abc34f4ca98ee2097c3b34ca783420aca46dc95111b532962fb841d0a61328e39a869c99431b8c3404c9f87ee144264ec35918c1326e4dd86e5136532661d482b4992f0fdc2864c3f85ea1e125eac2f50f0520564e1881517aa319c61f8c7785ba1e1261fc5530a8e268c61f89a691ff206c47f851898cf0b743c14c398f4e24ae5f389669123151c3c3481593862f5440a4817903624c434a4815902a263c63b89a7102e1e0c3c2892b18cd205e011802105de264c4c582810556224444b8811102e21bc47d8c390f02319e2a98c6698ef151c3c28547102a263c011802105de264c4c5828105562244408886f0f0230e6011801f18712f565ea89c2986717646308c2f979e1462493c96112052056493899b17aa313c17a878301a2205247acb890a3121ce4bb88fe902b154c4d18c2f11ea23e44088815186621cc4c94c3f985e24ae47c8815125631da61ccc3903f9249e4d382f50a8e1e1c0688c3f13262f040e58926992b2edc49249278046007c4c581fd10de20444938c77937e317e35686b318ee26da61fc98b137e008c00f8c3f0d5a1acc0fe89b718be26ca63bcc771365230e0358363106a25344614c93881e1a42631c84712c6216245dc4a3117530960128021184920e619482b2901f01ac407883890e721cc6314c9186360c2a647cc7f0f7d323627385cf0add30ee47a896b123530ce4378023003e30ec6194c8b8502263a644c3c90859321e39287be990b0a041554c8385d21e1a62fcc5f18ed21de383805e9033206443b487192c221c2640c7c318ff2f9c4924c7d82f6099c1c34c7b98de1eaa63ccbf5176931de012802317c131d61fb868098e71c1c3b84c458e163112638c373180d31be5b8889298db2dc447b4c6b881e31a6328869498cf30bc4d14c6586ce0b52631c023003e2f040e58c3298c317643e14c5f988e21ba62ec4c10edd316e210869c98b32f9c48c4c5784ce01fa5c1cb8312e93156356878098a70ba43c24c518c4622ee25287be864f22ec1934c4f85e61e12626c96b1121312e2f7852c9893235c623c96b124d3116386805e98871ae43c04c418e361a62428c96310a130fe35689b703ae262a257c7c3095e1f0261ec06b023220c4429c96510a530ee4c58c3983ae26dc35689be986f146425687be986b206c4ba87c2985f00940108c2e986707f44c54c3187f2017a617c4df09f530b617482d4985720544394c298e22017a613c2ed05a930962ca84fe9847068c10a4c2192d625a260fc53f183b1fd43c04c1b8a721e1260cc2ed06e60b525e3c02500422f1a60bc5390f013056354878698271f74608c2f30f05303e2a1878097ab2f544cd4c0d9136223a605c8111265300e29f8c02981317342964c0785ca0b52602c535180717e42964c018c0a14ca44cc81911312ffe29f8bbc97fb0d0402f4bfb902e23ea5fcc7e90f092fde3398bf589f62fce495895111f12fc647d8bef9242225a5f6c96b11e92fae5c7889497d31c143414be792ee25d25f2c5870f552f8e206869097c319443394bdf85da1e0a5eec309115f206c4574bdb804600841554bd985da1e125ebc42117892f563f989be91bb205c46e4bd38a9e1e025e8c7c7179f240c4b0897a979b0bcc5e5c7f30f052f2632c87788bc3139c2f084130a312f1e27084fa978b14dc297488780d620bc401888704e52f0e19f83b697830ba416b4bbf8d5a2ef63f8878090fb253443e4bbb85060c6c1534bb985020b7c0eb82ab0d2a223c5dbc97712612ed61ef8672976719443384bb18fb615643c24baf87f2141415c833d175b0cec02f4bab89c21de25d4c5390a592e9e3428683092e1c2402f4ba58d0a1a0c24b83fa973b13045ce4ba38ca61b9436c4ba192ce2e7e4bb893c973b09ac03f4b9b8ca61b7a5ccc0d501a62e4a5cbc2c30d262e56450893792a224da5c9c1d903b62dd65ba8006972302c427c4b8f902a24aa5c6c3df09ed2e2e0eb82c297132e0c47f4b87902222441544b8589ee2e0e40d88f296f7001c0db8b7a970315142974b7f9062201e026880710492006400800696fb001c5bdc04d1002258c411489b92ee226a5bcc3590f812dde210852a96eb01ac402896510612dce418806a96e3204c4b64b6f81ca14ba5b6c0cb0a19) (q (ReplayFast.packedGroup 6 0x34f46aa8975149d24a64b0892892eb0244047876f0e66296c4ba8c7314ae16046a2c5d91b1534de3548d37148531ce3d8879118e5330e6a2897c98e731cc5298a37009e014c29c853f0b9531ce6618a2314ae294c3d885811b8231cc50f4d118fba1e12639c79b0f3e292c5138d11063631cc38d8a4f148e28ac6e1c7f318a937065298a4f1456360e3f98c4e9987294c1b68d830c2e36ac6614d83946e294c02780531b06172a6c0cd810f4d23664b088d89b7f14dc5bb4dbd81960ad26ddc1350c3d36b632c871b1a8d35563c887b0914b23244524d45926e1a423d8c7b114a535062078d3f8a321a444e9c937120910c6048808b13a601c422c845b07d210c237cc091011e1c6438d876d0df2292a3d8cdad1a0636ec6d68d3f0f761e3c3d88a4f0122023c037807118aa35123dbc091011e01bc03887b71aaa1dc268bc08f011a0d4c68b8d410769345e047808d1a2d36ee6948dac9b73357c3df4db78f4e25b46dac961120614626d9c091011e1b8c372876b0e56292a6d6c36d1a7e013c0298dac9b630d4c1694daf8d521a7a6d6c091011a171c675864c9b571fc45274d7f8122023c6bf4da99b4a293a6d3c6b518e936963828091011e1f945f7c6b30ee123ee47d8bef0551368e1e884f69a7f34fc6d0c55914a52f0e047808d05e62f0a6cfc6b50ee120ce419806a9b3b1a9c3404d9986e61f5269fc04f00a634fc2e14d9780d620d44a6885f0301365638c876c98b3316430f4d7f8e0a1db248fc921123d24c63ec8a4e86db0db4527481b811a022c17a85531b1d204e3d6861e8fa71b8c34147c9862a1eaa313c31b0f55180e068851c86db36543e486271b2a180c51b858106da28aa3d6c87312310db652b8091011e02346cb8a2306da0bc41da83b70fa60c543b7876d0dc61eb44b3881b1262294c35686b30d72291c5218a1b145e075c635436d94ae0244047808d00a2013c50f8d990fa60db43b7876d144e0d3c371831b076e1ebc4b6881314a624a43bf8d7f14353666047808d00a2013c6cc83b29b37292c396876c9b2f023c0468051009e0dcc6cb83b49b331e641a74d9787661e64172834e8c4f180c313807100da16bc2da860c9b2b180c313807100da184c2d286148c07189c3018d951836294a6cacd9114a5362e048808f1b15364e3288d049b230bdc5154d81976e259a301c60300e201b46c04d8f8196042a6c6c92b0f55362e3b8876f0dc61c646c4c7a71b0f24ac3df4d818c5636026c1c5391b0634f43c24d8586ce289a6c1c2ed145536062bb86109aff024404787810d5a1db43598a470dc635b45214d7d9842246a6bdc08d011603946bcc2ef021135de32c86909aeb04342b74d6f816235ba6b9c871123935c606282b88c07013c02985f90c061e342e34d6f87a214326b6c1b51765189e029804f0c4e15dc2e14d6b8a8e30fa3dbc091011e1dbc3db876a9ad31ab43b74d618dc619ba6adc4f7176e23ca6a6c09101161084358854308b1351e0eb86928c4f353451986270c5617bc51d84e114a61e143c08d5b1ac2287c6a38a1b148e290c32881b5149e1ae45178bb5124a206c4a9877905020bbc5114d678502302e0eb87790d26302c4aa4d658586358e4bd889f92c2227a6b0cc4f1455357e4bd8d5d92c224d26adccff0f0135660da82a717d62ed26abc97f17f613da6aac6f90e91354e07282eb02113546480896b12a9353e0eb8a1a9713137c20783df0a322e2427b4d4d80e201b4029804f0aee17243c6861491eb23d469c4d4b836a2f826a3c6b3149d339e048808f0e5a1be43b648119a6e2044332808f0fb21e346604811902225d62ac8a3e9023296c5258d371022194c3328091011e17645278ce70ce2249440d89751a8e1dbc38c8d269a8f0244047805300a21f943df87170e321daa69bc8111496194c69b8a5b149e1ae46a38a2f0ce232546964d378ef6204452586530f1a295c3728671124a206c4988a4f0d7234dc5174d4989be13da606cc0d0589351e5258091011e01c403786e319ce1dec3568d458e921db26a1c7d912621e3469b4d4185da288a673c6e519ce1f9452b4d3f8aa6294a69eca4f1a771fcc5154d3989be13e269bc05300a2199438b8a4b0ca602440478cc10eda1ab438c8c93148d34b63568d2d148d34d60f186a49a67078c3514d318ca619c2676cced07be2fd2697c9250ce134b62078d2b8e361a42694c7e5149d349e2ec87be9a4b137c2ca8d2109f1348e5fa8674902320445154d2198da1eba68fc1a9056d2046529881105e6286c0da8a1e9023294c40887831a3b1fcc527481194a6286c0da8a1f0cca023c046805300a21dec1db83b5067e1c5c4088cff8d5a293a408ca530ef6286c67f88111266292c3298091011e01c40378a47149e1db438c87490d260dcc0eb8a2296e32dc44944d1b85d20aca68cc40f0d29345e1a9835907660cbc5134d158e361a4a689c3dd0cdd34463cb8a5a99ff286c0da8a1f19fe0bc45154d0f947e34362ca87a69a171fac3dc4d098f1a295a683c6e50f5134160eb86949a071e3452d4cff943606d450f89690352292c67f8a570dca33e667c87a89a03138c2728b7c99ff286c0da8a1f03520acc19f8a2a99fb194c37383e10cdd33ee35687e50f05339e048808f19cd33e618a82b2900b25944024cf7819615725bfcb7f00d533d636f86db08f6) (ReplayFast.packedGroup 6 0x25464d88952929b27144a84923939a2532490c9bd1245245e4d08920921f264448b490b9372243a484c9b51215241e4c68908918f2664483407f935a231a01bc027006d01060138040803f020c017801e8027004c03f4011802201fa007c00f00fd006e505801a92bf27cc00d495d93de006a4adc9e7003525664ef801a92af284c00d495393f6006a4a8ca0f0035253650b801a9247281c00d492193d6006a48bc9db0035243e501801a921727fc00d490993ae006a483c9e30035231e4fb801a80eb01d400d407380e6006a01ec03d003500ee01d801a806f00dc00d407780ee006a01cc03900350136463804c800f231c0034845918e2112035c91700d5218648b8860909f245c4274829929a20a2406c94d1019202e4a6880a91cf2534473480992be2022455c95f115521a64af88689097257c425484192be2102410c95f1041198e4b2866291c72594471487b92ca21ea41fc965107d23064b188c090f3258c43c484792c6211a432c96110c923264b58dca917325ac48548b192d622c2431c97710c520b64bb882c911b25dc484422f919208ba41ac8c91069029e46480a6910b232445c48839242243a440c921120d20de4a88836833f25440cf477992ba1de2433c95b0ef121964ab877890c7254c3bc483b92b21de2331c9230cc50a4e446829284af221412b422f910608ba41bc881045d067e432819e906b219c0cf482d90c6067a053c83b014d01ae41b806a905320d4035404d905a0132413c82700992036414804c800f2034003480b9016001a404c809000d2eae3298baa975f00b45d74b958ca22e52666c01319992e660188b98972700cc5c94ddb807a376a660c08f1981310632c8c409bb300f46ec441785d6374a06cc03101b109ce0438272830302140c040b9804202e20dcc0230371035e01880d683bb00cc0ee4415806a10521f2c035082d0f8e01283e4807f00941f1401f803e00fa267c089099d133604484cc816f008405b4e1d85e620e25e1c7e9178537360488dcc9af7151c6bd4c89807a3222667c02d199d331e0168cc6885700f4215442f807a10ba216c03d08590ffe01683fe808300dc02044db8122136a26ec09109b9033e01480ce84fb023c13e427b811e09ea13fc08f04fd2e7601e8b9c83db00ec0f641e78076079a076c03901d90fee01683fa839300ac0e44193811a064a0f5c03b03d507a601d81e8880300b420043fd805a0ff2201c02d0805071601581c4838f00ac0e341c38056070a239c48b08e50d2e016834a9c3710a43524bc98322192a4aac96b12aa2f2270cc769096e1dc24a1c9511285224e4b088929c1b178c580493f92d624fa418c13d07612096708872100d620c44b288251c1a1bb4375804c9c2f139c57f4e1589ae192a709c6fb0dfa017a417c82f00d535de2078d769c23166c707c3230f5538363d487a706460c842cc804c9c17095412982c29c130d84703c5df0f85381609c82a89057013448b882a9c07178c700c4e70a3137fe3b9866e9bfb161c58044938ed2124c3b74dfb831e0eca6fcc65116092016402800691db23b4466c965119937de2ad878a9207139c4b089030a3937d638c84050d3937ce2c387a692d325ac4b487a89be3156c3c34def8ba637b638d87be88df11bc1e74deb89ce2c026f4c7f709b21dba43bc3f50d011c5638488768e271c4c02e871491a3258c4684de78fe62c2a6f2c28906b20c2a6f1cb79153937860f182da870b05dc0bd8ba887070e1403c83829b7725b448e859b1b761eaa6efc3610bda1f0a6eec77519861f0249ac93512c225ec3e04ddb885612cc260876a9bb30dec5ce4dd78b7e16f402f45bb8b7216ec02f45d78bae188c2508518874b0e941c982d29bab05ec1c34dd386e2038416a4dd18f2e1e7c5674ba5974a373e01686849b9b124c26d4ce38ca2338a670c4e119c1372e4aa87789b9310d430d4dc787be2bb26e2c659172d312662484409b83075c029869098af00ec62b4dab805200b42864d8b9aa22b426c0cabb15722afc6a8c4e11719310e2a18c429a8b06d46a1c3df0f6d34ee1418281153534de29c850a97570f7c5d5866f171e2562696c1b518e635b2694ca0f00fd339e3288653169d20be4b1882e98e72fac1534473879611ca5cac691192a19ba5c2c7791aa21462525c029005a143a411c04d0e52208c4a5c963129525d603580d7106a2534426481185060a9a3dbc4f717e619ca38bc9d30a3101460288a4e80a72e54161405180a231cc6d287e514861c5c673881100a51c5e3d880510b5e28cc6d28a430fca31cc2d48a3f12ea291c2c08a5b0f6e176435c8b89145d014e3d880510b5e28cc6d28a4318e6137c2c08d290d7228bc1ef8b851a85014652787b11a6e169451f8c730b02014402986b314861e6c408405394ae1e5c52d8d3b1a89014652787b11a6e25d4639858100a21acc0298a5b08631f643c04053949e16043d88c7312ea34dc2d28a3f00a21acc5238a570122023c0298d3b0ee1014e37186f714961c6c61c8d2680a3144c2188a2f14ae291c048808f00de01440388053148619443cb879b14b6292c38b87490dca1dac6c08d2c88631ae42184d558dca1e9a69bc36d0122023402780530b9636ac2ac864c92eb1ec43cd897499ff31b427b48f792c223da4baccff12ea34f43c04d299a521e024bacc731a6e))) (q (ReplayFast.packedGroup 6 0x10d40598e809c9f137c7278a9914ba2a2c4c789d9143a1f0c2c1897b12f225fc47b89271172247c27b8d390a3214742b6861f07be0f841ec8133012a3a22727ce4f0f862d0472b8a7a9c9f0a0c26f897b12f223dc493886511722f1c28c8e4f0b0615b42538e6e9c9f39dc59f44399c9e10e4747c78d161e2b345988b3f152e2c8453c8b4b0b9e395a746c88d173e336c36d44399c8210e45608abb159e265c4f08a25158629fc55f8abd0b06138441b8bed1172360427b8d390ade15b421983d9016a02cc745888110e625fc48c87c30f7e187c0ac84a904aa392672481169d17146428e8e8702ba232408b82851012215241bcabb15822afc2708583144a2784480891b12f2146428e861b0c3e1f0c3df84a102ae0954407882911e2215c41b856f121a23dc6c084f708660f84266483782ae027409581168a37043c08989011236186c30f817f08ee127c0c08c6310b2216c28d83b1076a2384417880707820c541378467040e1ba441b4e8585de1e0a21cce4108722a645428a5d15162a344c789d9143a2a24543858309c23a145f688b909ee15bc2b683df07c20f64089810f022a3a2428c888112fe1f0c3df835b060a12a45b988c90cae2012744cc47094e3a1c464828f101239c4472882708ce1ba44af4e878ca2195c7384e85950a2a1c270890112f21474503866b81a229f46138a8088730a0c720843916222c1457f8b0f15a62c04273866b11923a0e3298e6d8f1e2c22735c4a71ce2119c1ee847b0ced19ae58084e7120225e428e8a0701a2309c55044398506390421c89b313fa290459a8b4d162e2c9c2c184e70cd62fb445c88c909ee34e42b7856d077e02cc08984791cd614647368e81894e39fe1f188cb11a2200432e83e49cd72204439897f123239ac3e14e6d8a32147425384350c3624645f387c3140e319e1ad89748cd7139c2c18a4113fa240448d89790a3a187c3e181571cd510e61418e41087213847368a6d14f628644c589d50b0639fc5f688c909ee19441ef866b14e2299473186b118cd39fe53484e1120239f64bc851d140e034452f8c2714c539ee5038e79919225e2736c4e11c8239b472b8b41167e2b6473b890112f2147450380d1184e2a9a73bc2831192194c739c78f1671395e27082830b0639cc480891b0a32147430d861f094220540ab8e5705be318c2b7890d11ee39bc4324c6382ae043c08a818118c6035a72bc089094200d40da84e11cee195432b8e6f11e623f444688990ade15b4408810f022a11dc72b4e6f8cae1954328803509ee34e41ef80b31cdd39de04481b509c20a0c4328779121a22642b7856d1022043c23b83171ceb0604406885e9ce7160c270828317da22e44648bc709ee34e42b7856d0ca2195432b865307be0f8405a80b3022639c428c88731232186c30f849f11cf060423388e710bd39c601a84a71cdf0f9400388d29cdb06d42708b23146a27c458a85831cd2246c4bc87c306ba39ae1ad8e4c9cd327c451a89a705062fb44648e6309ee194416e83df16322bac733c6b10f0510e61418e4116662c945358b311626137c21c82dd0f061e142ad8aed1cce240428c840f16521ab45964e679192399632989ad8f1e2caa21ccad709be06d451d89ad147227d44d58e6310de240448d89790a32147450387c30f7e0344552835d06b612b4176880f05b223c40e581f903fa09bc1da83af02fe0d0c311847508721332731c28317da313446482ab1022195432b80b501660c5c4008cf31cc3164c72fc3e109ed393e727878d16cd397640488e49cb72a242e78a869cb32c0c58085cf15fd393e7208e4f16d1391e32a8e469caf0c5c5be4e4f961a270c59e8a0d14a22d245978acb163e2a542c184e10506393c72ac97b12f225fc47b88651172247c27c86550cae394e2b7861f012e04b440081131ca321640c04e4f850613842c187c30f7e0d741ad8e4d123a246c47b892710ca22e427c85190caa195c2b78097095a2dd2726c4e10b06186c30f88bb1052217c0c0812b026615bc27c8e4b91ee2432724c85316e5391e32b8b749c8b139c28e4e419c82390c59285e31629390e2e985d9162539065a08b230b9e2cca65eccbd167938fe14482c29c7b14341e4852e9c772cf42c38b2e9c73033419e82b49c6f2ab43728aa89c6b2d042c38b329c671c5402f83f90d0d38c61328269034d38be0f086a49c5b2ac45658a0716d138ae35a86809c531abc34e44bb897e12ec1e7405580ae01542e38a4a9c4f00f401c852e9a2b196468a4e259c422ada711c359153938865038a9c9b97372c70fcb5f0dca2d326e7ca07155d372e5af8a131699364e6738a178dca19ba509c6530cdd283e5ac86e5168d282e0158dce940f0d643e14a03969a29ec5ab8d93156927fe03c86128c1f00ac01482b68c17183c03d860a93f7022c02049ef9552278c53e496192c227bc3d349f78a1a053428449f381d20b524f7c7a906362a2c2c38a8893b700544ed49eb80b604924f3c03d00761a924b1c1a312c5278e0da8bba93bf3574493840f0a3214843b980d10d2a072c0eb82d9155d276e06289d7856e0ad411e81c492c325843d349c98a9e25de358878692d7153c4b2c6b70f0d258e11981c292c32b042c38abe92bf06cc5d9401b9382006a4aec9a912bd256e4d2895c92b326744ad4957932a25624a9c9c912ad) (q (ReplayFast.packedGroup 6 0x3b36141878f1c82139c7668da514e6358c5568bdf15bd3b5e263843c9d9b19947208ed71d9a3b4e2ad8e889d9b139c4db8ed31d9a30ba76bc2fb1dae22044bf878305ee0bbc7124ed789ce199428c851d080a20547668eb10d461e0c13482ef1dab079c00c81a117493b3601a8283160e160c7668ed3940e2aac5ef8adc9da31acc59686b31676393627386b70d663aec72685191d9f103c57b4ecd92f625fc47b8865123e393a726c88110e625fc48c87c31d060d741ad8b0b1412393275dc6a91d531acc5a846ff839a3aa437f8eba9d97358c5594ebb9d8e3aea764cbdf15c9358e503835905be075c6b14ec78d662d8a37fc6ff1d8a2b9c2a98eb29d8b1acc5b246ff8dfe3a5a6b1cd631c7d3b0e3598a928dff1bfc7478ad89d830d645c54ea38cd62a8a37fce410dfe3a8a74fc6b316391bfe37f8e9e9d7f046405c884110a93af61ac82c49b4b196438d88c912f21efa37fc6ff1b4a1aa475dc5530f013ae6260842a9d5f373c74ac2ed15c1369674a86591372291c56e8b510e0a1acc34083f90f020d0c28087b88dff139c75b87051b4a1acc3408a0b07f21bfc62a85010f721e3c1a18ade8dff1acc382868107a23ad437f840f0a32241444088db12fe10f43df84c70e321d9a37fceaf15a22b7c1fb86b70dfe1a02757ceaf0a9e1adc759c2f70f153abe3c78af49d2b139c14184f1170a23244318867080a240448d8979111e220c28e87c30f7e205474a871903523ac47598eaf1d6f1e3c5ac4eb58f1e2d3a759c71b1d5e2d42758c6a90d393abe38286b30d053aa60e68b67152a2da458f8a771c823aa421c87731d4e196432f866116a62b8c4bd8927113e0a0c28c851d01a23ac4756840516a61a8c0e58eaf1a662ac416f82c29d5f10145a9869d1d5e2d82758c4050f1e294450689c306a60d741ac835b1562378475686a30d3a07947578747093a12f44198809012625341f883ce9d5f1c1439a86830d02070c1fb83f904f2136c3b84ead8d4e2d82754c2831d5223242738b2e9d5325e421cc7bf0e323a9c38d8b6116a61c1435386810ece1a741fb83f90966136a0e6c2fb087207345a48e8f15b53a9650387bf15522b6c176878f0f062d1438d8b470d5a2d0a0e6c2fb087207345b38b1f152a390459e8ea91d4a2cba755c35d06b62dfa752cb6914ee13c40da89c30506139c46489790f86219c441888110c6223c48c8ea517093aa63298ea78f1e2d6a752ce950a39073672081cd1d473a3c56a4ea1940e1efc551871b163a0bb474d8b18839b073474fce8f15ad3a7650387bf154a1c6c59682ed16523a6e35687829cff0a2473c4e7d8d722d920e6c4e71cfe39f40e64e979d1e2a02740ce8f15cd39f617d8e8f0706382e2a9866b85de1e120e6c4e7039a2a6454b8e0b1cfa31844bd892710ca1474144866a9cfb0d6453e8a8105da1e3c3c18a911cba25ec493851d1cd7034416a4e5d8f7e1c6c54986ad151d382e3298c278f1e2a4228dc11516f907362738283039a29ec53c851b10ce23244408e7c8a37194c12bc78f14e5073614184e7036a146c61381cd16d631844bd8e5d10c9073614184e71d2e218c43388c910ca2e1448c8881110622744bc88b3006a3a0c30d861f0a3a15bc2b687c3094211dc0bf815715ce2054087811507823a0466d8309062a0c5c1d883b319e60b74176826f105e200455a8e0b039a095a72ec6530cae195432884e712f625e449489271172146428e856f0ada00d440a81151cba39aa613c28309ce13c474d886310ce232448c888f110225e4741851d0f86309a74dce971d333a3c5724e978ca63a44747c5531cad146e0da828309ce13c4747886310ce232441d8b851232223c440888312f200d4741851d102a3a545738c271d0606d4273856f0ada0bfc40882dd05be146a613cae7102a03440da82830b1216146138ab505be034c40882ab01720c5c42088269d2b058c741803506b61efc2568829105e210c42f8e950ade187c08781809d2b0a0c2c4858519e60c5c156809501713a3e3288e8f16d62d541ac8ae515660bb43c18e938d5a2d8a747c6531d02194c3288e8f1d231e3c56f4e8f9d160bb43c1878f169e1ab45ac4e8b86b21e3c556494f929e1ca2744c6b10f013a0e04480850c453a063c78b5e9cff2d0459f8a8b05062b643c78b390ca623245c28979167620dc5038aa6906f0bb43c287830a9e2bbc20786ad166d10e621c83531d1e20da73bc2ef0ab61e12737cb35162e173c5934a3b9476004c007801100fd39a648f85191c9f278430d4d8187c6001c46749e1878a128427c84f7016610d423e8e7e906f390441b8e4f16d21f0c4bd897912fe23dc493891f167a2cbc5a48b1f09ce146428e8b0d11722f1c2c184f90ada13dc30d861f026602541e0847907be022401a8e891d0e29744cbc283119120de7208ac115762b3c4cb89e1158629fc55f8abd0b061f0c41b84e112f62fb445c89271b02352469c856f0ada10cc1ec80b501663a2a727ce411c9e2c445828b0115fe2a1458787c309ce0a0c4bd8e8310c9393e7208e4f162e2c8c5348b13150e2c543e181b509c2160c73489789caf0bdc3c24e4f89be393c5998b2715122cc43e1828312f639944324e4f89be393c4d989fd166a2a345a6858305061f0c4bd897912fe23dc49388651172247c27b8d390a320f142b6861b08f2) (ReplayFast.packedGroup 6 0x395a4d6c1b512f624a44bc88c9135a150c5da8aec935b224c494878505ba19cc27a82aa8b7b16f42a387810f0a19ac17b89ad1ac62a724d6cadb0d522b722dec5bd135a0b74748c5470f0939b62708583171926b60da8283135a151c328897b11260a0c5ed89790f0a39b417b8773145227947314e6d960e315458549ad92f223242708e6c8b7b25e41418653119213842a38ad30f021e141768aa11616358c3568b0684af29e453b8a6b0ba6299c2c184e104ae27544c58a190506369453885bd12f625e443288b1117236fc3308cdb0ade15b408781150226117c2308809104e20cc18b835b061116f65038a7514be1ab45ef8a628873073421c85bd167e2cd45458b3d0a721e1473982dd0a720a0c53681b51682194c771889d12f22b641768aa7140e0d6416285cd01a22ea22dec1cd1dce16f454b8a89184e29744d68a949d170bac1694e3d9b7e23245ebc4ef101126b62e985390f0a305c72e82dd12f6227c54082ed14fa0d6471f81d7151e315454945bd9dce10e40e685bd17ae26b45a58d7f8f1e2d124d6cd7f0ba626b45984d7f9afe38f45b38b550a7231545b14e3d9d4e3ad429c8c551d6d35fe6b18d7f16ce2b94559853917b135fe7538651036a0a0c29c878505ba3b8c4bc87c31d160bb47484bd78b7a095c53c45bd9dce10e40e685bd14de29ac2e98a770a721e145eb8a7118aa29d25ebc2dd0a72194c141871b0f7e25ec44f8d5d0d22101429780d11d7a297c1768a628b7b3b9c21c81cd0b7a2cc42e98ae516c62d9c29c8c550f0a2d541768eca8b7b0a0c2de85cd0ba62c9c5978653036a14e42958785080a0b7477189331a562ca462a8b2c8b7b35fc75289790f7e1c6c2de853717ae3a246218b5097af2d845eb8b528b7b1efc38d87210f860d6c1ae8a07036a194c2de8895111e2e3c44686710ce61b9c37486cb004a0f4477485390a121e142c08eaf1d3a15c462a810f183729145008b7e8b7b306c3df8719140e0a0c15580b11dd214e469b8dab0a1a1e142df85bd00a2375c1fe83c91c7a14ac0bc8611096a3abc62a8c450eda09e456e4ea59afe3a9460dc2dd05be306c774cae3156214ec0728edf0a5e12fc20b86109d4b06d432982831dd135fe5938b490a723a943c0897b12f225fc6ae88b1123e35fc57886b9168d35fe6bf8b4318aa2d1a6bfca4113fa26cc1418d7f1b493bae0da8ee297af1abc5eb4ee98a763b8a773ce8116d13b9673e8afc9dc7311c62686731ade0aaa770c0b10a1921164138841017110e6422843916793b7e29d8ec981ca14b221cc439108a24f44228b689b7f197c27688c89b530604312471183aa07445ba4439908a10e45b446ff8a76142221cc845167a21140e68b67152a36fc21c86ff12f625e44bf8d5d1162247c53b8b2f14a2283452989c513860a0c7538da50e2235fc57c471187ee14dc2848dd70e221a026bfc4ed09de196438d82831a2a1a440ea81d1081a20246d4880110660d741858319062e33cc505c5851d411bfe34587bf0dfe1c6438d87051afe1d9c3b48e9104f2282c76444399b7e10e44bf891f12f222c44bd8d5d050629dc5978d631d4e2ac438d86591b4a345434881d503a2101476f80e517893b7e27689c3141a13bc40488011d061a2c14186c315f21c1420688331b520d74185831506320c5c3dc8cf30b023a86265861a9b7f3a845a98edf17af36fc5eb8c5b098605e43084edf94a62b8c5b08a0b0e0a328c3408cd507f21dc41a182791bae1ee2768c6850d023b3611f81c299ab335426d4ec99bae33541a187b89d770bac74ac0e505a9393618b81b1054d232e46888ca908b073429c87810d662d8c29c87810d6621145b28b2d0ba62cea422c5390f021acc4228a929b5313bc276811316e9211629c87810d662d9414185390f021aa435987851b561bfc4bd897912fe224c45c891f108a16046d48dd7043a1e3c59d8b2d05ba0a0c4498bdb1aba227c35985391d06186c75d8e4d0ee613bc2768b590e36345434884050a5e034476482c51d2a2aba764c4a100660d741ad8b73100a074453a4e4d90ca15b42b78da50cb611dc24f810f08ce23864708cf2908b14e43c282dd0f0234dc28480b10cf20aa418a87b88dff1efc75b871b16a1073672081cd0cca1bfc4228b0f16622cfc54b8a11138e2c845b58583050639a45038ab315ca2d9c7268bde9cd3137c4bd897f11ee249c73488649c9f281c7648ab2908b21145b48845163e211454a8e41108a3b343c78b2f167a0a0c33284e71c9e3b446d28b5a9da30bec3df871916a638b45718b610e0a1da434f868304f2078c0e14ecd952a2cbc14184e71d4236947534e4f89ce25ec4bf88f7124e219448f85190a3a00d440a8b0d0b06393a750cead16a521164228ec50f06394e17b8ae6908b39044228aff134e27c45898a87162a138414185830f1e2c6c750897b12f225fc47b88651172247c27c865f0cc2394a750cea115a921163328e411da21e3c7668a91150a2a2c54484df0b063b6c4bd897912fe23dc49388b9123e13e427b85190a3a15b42b7861b012a0eec22f810f086a0f8c05b8845119d3b6e5038a7d17be2a02766c2830f1e390476d84e71d9a2ce46d28b370f063b744bd889f124e146420286a303960b7417782f7154e388c71f4edd940e2a9c5ef8ad89db73b643c14e9d9d3a2b5a76cc2f715ad)))) (q (q (ReplayFast.packedGroup 6 0x3c2658a84df15b22a9c1768a3d135e27e4141831b18ce2cd40da8f090b3a167c789896d1126249c43282ad0cae1954059880510922dcc06b85eb0a393c4e58a8a3d135e27e43d486f119e62cec4178ad90cd62f7c2ad86ad15de2cdc2058c2e9e1306d4141862712da24a447b88651e3a19445778e67166d1e2635887889d3f19446ac4e858d721e2261bc5eb186d319e12b8bde985f17ac6178c86914f0d6c1ac835d06361654313896d12ce25c447b8893124e2f9c48f8c671d0a275450c83d7105e229c1714e8594c60d644ea898b14320d6c1ae828310223bdc15480b317ce3a7c0d781b70545319e2ca862712e2247c4b38be712da224c1ad835d05060c6c6338e231d0a06d415680b313362794514892907ae3c245b94e859e263a12751c6f10dde2df2633c5950c4e25b447b831b184a259c5f38971123e0f5c4b68927112623dc494835905063a7c0da8f1d055a02cc75185d909be1474741803118cd3c26731827110c93a8e74e8ea30ab62baa74fce9f0bb2137c28e861b0a32218c01889e09d3f3a8c79985471d3e3c22783cea31e0e388a751ce9d1d453cd64f88a3505453cce5ef8f319d3a2a8a797ca77167a0d6c1ac835d06a61e8c17d85950c4e259c4b88be7123e3c6c16e8a0d14a22b8c5588f2d094b187c3df861b02fe12941d883b5105e08e442c834f02520602796c3530bb23a5458f4f1b8b2a189c4b8891f12ce2f9c4b6889311ee0d6c1ae82830636204477b8e4d17b60aa40d580b3141a2944151c2a307af177478d42a3905e0f5c5b941cd839a0a8c3c88a969e571abc62d4f218ca22ed21ebccf307ae2012731c6570caa2012727c5d91df50a8e0e682a30f222cfa61ec71b16710a8e61e8f2b05462daa4d6c4e309ca201244bc6b916c50f160d28212854729e444b82dd05be2d9c57282a31566295450882831d3a0f143c28bdf1642156c2ec84df15f63b1c5a581b5055a02cc4d6890112f2146428e840b18c2319e1ae8c66935b26b446442a394f2225c5b382df15662b9416e82a314aa28441418e9d0f0a2f7c590855b0bb2137c57d8ec716960f7c27d88f310e62f9c43185190a3a31843df86530ca2102c0b1835b19b9225e5728a7916ce0bdc44b81b516963b1c3c14897912e398c408489796ce0f1644b8bfb111e2f9c4398a5514220a0c74e8b210bb2137c6308519193a147472787bf10c60d741ad83c5169612b43468f209cc729e47318b66981322744bc82c50f8603446044e63862e0c6418a89c714aa28441418e9d1642176426f8f2d0f8625ec4bc889f124e2194731851d0a322d2c73483c51d8e164c5ef8cf315660b0c0e780d310013cb674e8b2109be0bdc4e38a5514220d4c1ac83af07622acc137866b17be03dc76382d91696072c731886f03f13cae3c881cc9e53137c5914ec59d8a2d32793c8fb1a713c964318d2e995b15146564f2383c610a47784f21901e20cc469884b01ae02cc1f283df09f53c7e041808704013c761ef84f70ee62ed2124c24904a607e21ebc4e307ae13da78dc8bb0c353c6677f820a9af7288c6bd8a369e2f3a7458d4f1587be19da789cadb1e231acc57049c18d662702787c6ad13813c363298b1a9e170f7c27f49a99d3a26a2784ce9d162d3c1e56a8f058a8e19aa781c9b50e0a2702780c6b30f053bfe2718efd8cbe219277dc4df0a393be626f88649def0a0c18c80b5055130f60e68c3d1deb1e445b34ef382de0eca778c013001e00ea777c2a9025a0c2a776c6db08f61b7a766c6850d0206847664edb90a621ec105830f012e046276cc6f71d253b0e38186869d331c54749c6a70d0539763cd8b5c9cab06d433b4c3d839a1e4461e49ad8ca226b2727cec71c9d30f674c8b0e935b3a4c5aa4439849e30f2117c0971d7d07360e68439045e2a6454b89ad1529309e2108b80935b2a145458a890b0613844d68a8d1caa2a2c54485d31db639746134e5592f623dc27b83d11d861a043828a92935b160c27085d313b2263c4d6828914fa39543e18305150215bc176890d0f0a23dc2a184f707be2a0a72ac291051e160c270897b12f225fc47b88b9123e13dc2b6861b07b20f841ef849f100223ae47584cc935b174c4ec898f1caa281c53e89ad150139562c184e11ca908be1178ed916793ba6395869c9db308bc76c81cc9dbb151c12b87809db33a7456c4ea79dba095e3598b3a845f0734117825716d1398e0da8e629ca7151c762878084af151c7298784845f10e40e6822f04ad39361418e4c9d230aac138c77309ea19ca117c22f161e2cc45b385d304e2281c5598ae5135b0bb474842718ba6160c27089c714220a0c4bd897912fe219445c891f0ada15bc08781150226151c4d68b4b1d8e1e02117c22f04e2174c7538b2e9d970efc1f14ea78ba6151c76c87849c5b2fac15542718f860d4c17d82711c5a3aec571427185f6151c13845bd91ee13da138c7850cd60bdc712422f92f222e44bd82830b7a2c344e18a0d14a22cbc27085830ba621942b7856d021e04540898ea7078e25e445c898119b6198422f84610d9e20144008cf316e60c5c0d88271045d26b61e386530cae2014003885b11d206043108477093e119a2dec5bd0ba626b22dec5bd135b2c044d68b271d4b151c7524eb589c613944004eaf8b263a82752c7811ccb1acc59649ad850639944d64e9d8a8e) (q (ReplayFast.packedGroup 6 0x3d741ad835d06a60a0c18d86271c221ea42c0859910e224645f3886b0f7d21c65288a0d13862c34438888b8aa22be4445883f100e3d5c628c1b10559222e42d8b7303021324311487194a228344e182dd1d2a2c7c22281b50de20ab4403880d10b62dcc4218181017213ac2eb4445961a294450689c316923d6c7a980b10a122be415683d1036207d4403844509922dca435ca51141a270c1ad835d1e89198e1ac8ab11eba294450689c306b60d744b6897b1e8d077679c81dd14523a3c51841dd8cc6224c18d828305520d642af8c5112e2247c34781dd0b3604cc30f85cd0bb23d642a98f0683bb31444b8891f12ce2f9c45788931c9a0a0c5ed835b06b20d740ee84cb8bba0f5c45d85991cea188a0eec31b112620440d58283055239345ed8871105201ac4198b731086217c435888b1042201c76d80b90302166404d862510ca132c32c8273003e0772628c31b112620440d58283055239345ed835b06ba189c70887a90b323d246798807101a21e442d8843030202e4000809b105e21942ee8f4d061e22dc442891f130231427a6c6d104153cce3cd8b088cc7198c347c9e51d1e27b2331c55f1eaa2254615888f12da189c2cc831b0f5238444bd88b306b60d747998f6118ce1efc7a686631d1e266a331c6270b320c6c3d48e1106b60d741418807104a06c411186f1044e0c3c08c80a50006001443186630d1e07e27a6c55f13462b4c7a68e9d15fd3d861ad835d0bba17645b98f61100e1bb43cd8f1715bd3d864cd8e9d134d3d665508f3d15fd3d564b686270b32160418d87a91c2225ec459835b06ba0a0c5ed88111c9a0aa47aa8f49035633cc05889ed061e21e469b820b13e21b346934f3994a23ce44b6889312e2247c4b38be7124e3d627afc0e5020d3d6618d828305520d645588ae31eb2166c099861f05d63cb27accb0d1ebe16042cc8f589ebf0d645588a0d06b60d741eb882910be3d740c0861e83bb07740ff4f5d8b9a176476f8b1e9e73189c70885810b32294479c8893124e3d627adc50b16193d66528828317b63934406884306360aa4058880706b60d745868a0d16e617742858f57961a02e404d80950a76147458f4f5592f622cc31385991c220d6c1ae8283063620447268f490356201c415830f16e621fc2ee820b104a1efa79ccf39141a270c313859906361ea4708855f1e993d4e1fb85089ea320447268f4f83562df27a6c5d911660d6c1ae82831e66319c4038e4d0446223c187887302320276275809d0a393ce658f835906a63d3479c89e51d7627727a6c99b1d76264a7a5c3f10a113d261418e4d0552203404b885702313ce61ac8ab106ba0d6c4bd8f391e8f1efc7a2c8251e871e6c5ad4c6792f6247442d8c6716e53ce62e68edf16193cce4bd891d10ae214441488590bba319e45d81810c4521f62af8283039a0c6c43e8b411396285452c8a7b0b2a189c4b6896712e223dc49388af123e229c16f8b6915ce3a7459184df1a9234e47848865077e02d4633830b0612067440488550232176c0aa861e98cf319c0b38e5382b2187a633cd39016a35241df8f0909be0a0c633824d061e046442a88511096202442c80d70cae060428f89e10c49319e1b288c510c201ac0c085d6914f1654313896d112623dc52c8a1513960a0c18d88111dee393415489e316d206a40d580b3169a394c59184df1a9221941e883bf0d0a200435b8cf307b62bf243ec283039a0c6c453887d135e28f459e8c6700ce2b6474e8b1509be17b47a187c298cf2cf4536855f05060c6c6338f3905ba2b6474e8b1509be3d143e0897b12f2219461088b10f520c243688f329e8b1c9c59d8e9b166d3ce651e89af05060c6c7a28f390f813d16141831b0e4e093c59d8b3706121ab44598885112625cc40889e30f5206a43e98b3498cf2cf45368a3d135e157c141831b15b23a7458a84df18ce3d0e4bd897910ca308445886270f520c242ce859f0da20674111882b10fe082a633c9f9135e28f47a18ad905be2a9c18d87c1095e20a4035882f10ae21fc02486270f5216742cf8cf30de21b5e6338b3480930a0c4b6896711262194457830b0612067436b820b009206c408c80b305593d0e141831b1e7e12bc79cc97b12f2224c61088b11dee3934313830b0b3a3ce44288cf29e7f0a0c18d8829105e215c79f86270f5216742cf8cf31e8339341118bdd111d3cfe141896d12ce224c4578f3906153cce3cd8b3890fb0a0c18d85950c4e259c4578be706160c243e087c3049e21f479d4f319e7a2b5243ec5950c4e259c5f387c30bba177c3e0831b050622bc184824f061625c448f896d112623dc610855f184a3c2443e8a1913aa20a45b98857023202d415684f9032e26b243ec8f70f8617742ef85cd0f82093c6308893050621f416f8f331e622a7279ac0b505593cce784855f1e6a3cf451a882916e6215c7994f3d8a8e3b2279ac9e51d3a27c243ec8f71e121f0c2ef85cd0f82093c63088930abe0a0c4088ef71c9a3ce40d5885510ae3cd443e8547041630242968eff01ca27744044f3b8bba177c53b8f378abe3cda79cc2831dee0aa405981189e6f1654313896d112623dc141831b184a28345288b7310a63c24799c119016a3cbe15684f91e3b06ac4d64f0989ca02cc27c48a7839a0d741ac835b1e5e229c5368ad91d3a3c22789c9371075) (ReplayFast.packedGroup 6 0x21944468be7123e15b42b787bf09521b541e3810f101e20a4474885f08ce060423b862084af077414181cd0636095c5368a191316275453585870ba62f6c313835d06b20d6c4b6896714be224c4468be710220aa43df8a770546382c53342a389c202cc432856d033221f212bc1dd0506073418d82a3164a1b5c12b888f113222bc5f3897306161f0c2b0862684af1b5c59e883716060a0c18d88111c9a0aa44f181a9035602c459a88ff12ce2f9c3e18257182e390247fcb25147a26bc4fc828306360bec4b086270dc6121c2c08591104e34dc7208b150f86139c4bd897910ca22c41858683022a1aa4404865b166d20de592858d0c4e25b44b3889317ce278c3e18b351dba390236bcb2506b22a9c56c8b3d05da1b5c5818bdf0f0a14e42a78e41162a2bbc2738c67166a278c59d888f106e23fa633c6a91d4e2cdc4bd840f1b691b5e56c858d0c4e25b444989e30dad0a8e0ee81cd1dce3bbc5ed89ab13ea28e459782a3111e22645f3897318ce1f0a151cbdb0546278c5938bdb1e7e259c5f38c611d4a2c4a79fcbdb09e22e1a773c2a306b23b9c79f889912e6189c2c38f1a9e7f0a8c773835b06ba0a0c18d82a91e7e161c2e9862712e2247c4b38be709e21a3c7a2ce8307ae187c728c82f0266394279fc3591e37382c5524ee786b60d641ae83530f460bec59785870c4e259c4b88be7123e2b8c5588a51141a174c17584a485470a0c18d82a317b626ac4fa8a39160216543138967115e2f9c18487c10f8612bc12785df1e7d2f6e2c385d3139f189c49587c2927b1654313896717ce24f43e142a386b230341518b0115422b4c2c3862712da224c4f18f4485470a0c18d85950c4e25b44b38971112622345f3891f17b6204477b8e4d055206ac05982a30ba613843df856d10ca12a436a83c71dce001e23388e9009a273c0034ee788ee186a151c0b30b2a189c4b8891f12ce2f9c4b688f706b60d744fa8a390545303678d8b0c90fb12a41e38b7483bb21f40ee85a19dce2c420eec87d03ba1682489c2830636189c3d4848710e210e409881390616211e15488931165168656c8b031d1e2cf221cc5a1101a244a0eec87d0abe07340ee884714ce10e416e8f5514ed186600889068873262c50c828306363bbc21c87c312f625e44498c2111622044154862706160c2410f8197012e1664413882b101a21a443f8857037204646838067041510e677789d514320a0c18d85df0bba18644b68967112622bc5f382a906160c243e08097087118662ec8a690b9a0a0c18d86270b02186453b85391a6e305c284852b01620f44202844b0552299444a88db0879211e141831b108e303416e82df1eb61f0c4bd89791126249c458830b06123084141831b0c4e38443d4859904463d547a0c55f1562270c5068a5115c6209c406884110ae34a47a08b1e9a53294c76f8e950c0a18041b78d289ebb00444a64f5b9e923d562a987849e933d745584c0d908e157c141831b1dde3d1c7ad8b879dde0a0c18d86270f5216644388b870f8625ec4bc897f112622c448f8bdb05520c2c04b8e8310892e1e313858105060c6c2ec8f49181a00045108a350a7234dc60480b1170d303640a8bdb181a264a000c5df06361ea443886270b323bbc1418c67101a000401889dd10ae0b1408c889d11620c2a7a4c5d90b9a3d247aa8edf14693d562ec85cd1dde319c76f89f09ddf0a0c18d8eee9e8f157c141831b1eb6157c141831b0c4e1ea42cc887114a23d544e18f469eb725b44b38893115e2f9c154830b0f86025c2ef8ebe9eab1f0c4bd8979112622c45ed82a90616203404b884301713d2676f89a69e8f283463348478abe0a0c18d89a3146227b4586884705be2a845698e9d15fe1764630897b12f2224c4938c211162189c70887a9061616647a38cf3101a209c42888431e83027405c8119055a05740d585210a3a0f0c4044eef9c2225b44b38893115e3bba799ca311346157c141831b1e661f0c4bd89791126227c61088b1058a189c185815d0b323d22799c9ed1462268c2af82830bb2319c57f8c211d43151c6044c678bba177c141831b0c4e1ea42cc8871100e20ac5b9894718ce1f044bd8979112622c47a4830a98cf0a0c18d8723049e0c2437988b31126278a438c2831e81211e51889a305060c6c42385d918c225ec4bc8893124e308472682a90c4e384404a85991089211e57f8e9d15a5077643e81dd14ce298c7478a768c47166475044a19092319c5b98927095a028629085190142035a0eec87d039a21c40ee8e0b1d1e388a0eec1dd05ba2b4c74e8aff0bb22b4c51889a306b21a3c1ad835d06a60a0c18d87a305f612844b6896712e2224c4938be7123e1efc25285990b36175c0d882ad012a02e441e8847105e035c2568520812b0254275851c8baf201c2658b72894317645698359154228c44d1868f06b60d7418d86271c221ea42cc8f47100e212442d8c6716e606044938f3312fe247c31185d7094213ac06b85209e6728c44d187bf104a3cca7a3c6f11e8b2c145858f078d662f7a76dc2790ee1222e38d8b5290e3073417d887d03ba2c341ac8ab11eba2b8c5288a0d13860b741ad835d06a60a0c18d87a30cc6224c46c892710d6259c4b88be7123e12942c085990b36222c222cb0d088a06d415680b10a1521ae5868663124e236444983591562))) (q (ReplayFast.packedGroup 6 0x38443d485810b320a0c4df8a4d0aa60bdc28580b109420aa4156882b03de06d44a38b470de634543c38c518d522d42606c7f314120bdc3f987c306a6281c5578c0d1d2a2c72606c5530f0e1f0c1ad835d06a61efc18d8283007e27ec57b8c0d1252224c49389df16a21aa45a381b5055a02c4083850d01a20f4428e87730ce5303652689bf12da20943cd8b58807f154c52689bf0f860d6c1ae84f1050610cc4bb896516a22d1c64381b50ca2239c41788cd16ee25b449488651ada19cc27486ef007d2dde18d86271c221ea42cc86f119e5263e26f851892ef156c4bb493d81ca151c6bc487b8a862dda435c5d316591fe63f98ae489430a0c18b8c508547073415181dc888b1fcc5b142a385462b943f28ae085471fcc3f48b6283bb077453b8b3d127a0b7416f8ab1088a2c342508b2f05462f6a250cb3d0b2a189c4b8891f12ce2f9c457896d112623dc18d828309421f0c3e0830b061212bc2ef824f1e6d12865288a0d13862cf4141835d06b63cb47a283d7055a13e478e88e6888b29dc0ee81cd0f4624f416f8b3d0ff20c6c7a484451c76189c4b6896712e2224c4578be70941198e37b8680888b29dc0ee893d05be2cf47a484f105ba0c6c141844512f625e44498927184222c43138e110b32198c4748f410615198e0ee8a77127a11144bc8c21167a13c4435444594ee07740e687a3127a0b7c59e8f490ff20c6c222862712da259c4b88893115e128648f87c306b60d743df8a51141a294c4e282831e8a0f5c30f82ad11ce20bc0d481ab036206d443d885916920604094812b061e082c38d8e9916a511160e681dd0f461ff453b893d05be2ac416e85811a522c7c59e859b0b323d243e1835b06ba1efc2788a51141a270c18d82830cc6128444988d9124e20fc40381b1055a3d5c222493d967a29dc18d8283131e3034586893d0b2a189c4b388af17ce0c2c18487c11b6a1f0a4c7ca0d167a29dc18d82831b522cbc71d85d317b6189c1ae835b12da259c4b8889317ce247c4c74db5849e3cea6d4c4f11e723bbc2788f391e8d2fa63538be8943f162450f4c6796b6194c5a44a1f821e15ba0eec1dd0399273e0f286a4935f077c169498f9e8a0aa212bc28304ad262e54e89739dbe2b524b0caaf1dbe2c72347c6ab18b5095e18c8e0483bb2d9c5b087ed15c507360ee81cd1532095c5428e970d1d23a618e87a904460c22473c35d06b62dca453c8bb095a110a41bc6f112bd1b5e1448ebc8d1f077454a44a58f860d6c1ae87ab0f4e186c1eb831d09022dfa24fc0d10a59095e50e898f15160bec2ca82571512174c2708a95094a25ec4bc897f184222e448f89610f5615bc2b6822d08f60c7c180804d10ca23a41e386cf08ce127c30d44a59512138454585d30b2a28744ec898f05f6281c3e187bf14fa0d741ad8a810d1e2a3417089610f5608b436b831f05fe201c2b78b73111a24641eb42e192da259c446856f0ada045418284a91c8e219212bca95094a2a2c2ca8a1d131e095c53e8a8105c225ec4bc897f11ee249c610891f0f561e9c18e831f1d3a2a1c2ec84df1a92147430f848501aa39d2170c4a51516095c53e8a8106b22a546308e9d150d095e54a8595143a263c15e8257106e25e461087ab0f4e0c7418f8a8105c21b5c40388a8906f31843e18a870b9a3cf212bc5950f460bec1a9835d06b6095a244c48909b512965458a95094a20dc4b38c2117ce31843e18a870b9a3cf42a38a7d0512302241bca8b106e2a5243eca1f001e004c008890e906f16543d5831f063a1e9c2528a1d131e20dc54385d909be31844bd897f11ee249c48f8d490a3a187c242880d10be055c0c048379d3a2a02252c5950f460bec1a9835d06b20d6c53e825784ae259c4b88be7123e2a041768a1d13b23a7454385d90949095e540835914fa0bb41ad835d06a6165450e89d9131e1eac3d38315063a0c7c1d8817f0dae201c5b985dd0c3e24645f387bf0e42095a36bc6ef151a1a3e7838a928b430f5c41785d710b212046d442578f362a420eec1cd03ba095c53d85a11c6a189c4b8891f12ce22344b688f7166628544e58b410506229c27082df10ca2ad45b486d70ada15bc087811502260f1c30f861b0302127c42c887d0cc2200212bc1dd05f607343d182570d1e29b4535858717b6189c1a9835d06b6259c4b88be7123e298c5368a6b0ba6275450c82dd09491a3e12b81dd039a0b7c34788e7164a2a9c59e8e0b0dae2c0c3e1858d106d23fe610862691cf2f6c5528b2f1e361b5c23b89ce906f24ac313468f84ae0b7c0ee8283039a0d741ad868f13f226bc51e8b25154e2cf470586d716061634270862712da259c432888d17ce15b42b787bf095204545b98e631d4e2cd2347c25705be0b740ee81cd106e13c47ad88e70d1e3c6c2c3862712e2247c4b38be706b60d741a987a305f63a0c70584a51c45239e12b82dd05be07340ee88371eb60d6c1ae835305f61e8c71d8a0d14a22b8c313896712e22f9c48f84a4906f0d6c1ae835305f61e8c15184770c4e25b44b38971111a2f9c48f88370ba61efc4738a3113da129456948e78ba623dc1ae828309c221942b6856f09521b541e3810f10fb13dc30f861b08fa239a41bc9f514722a9456b84a50daf3c1472044778b2a37f2151c35b06ba0a0c5868b2f1c76283452884e10ba6189c4b6896712e2) (q (ReplayFast.packedGroup 6 0x1d6c3274efd98de073479c8efd16ce0d6414189c514a62ac457183430b72135c385854d161a3d145a481b50f221e3c5978b5b09c2194c43189250aae2ed457c4f45961a1fac3c8878f165e2d6c2708541082e2c7c5e486150bc6130c6d287670d4e2d4a7a0c3d11b393cd61fc8d9c8f6316d42dc85a90f6226941a18ad29dfb0d641a98f3506b20d4c77e8ae28ac30f442b04f3986b20d4c63781cd138a294c5b38ae30fd63bf41a185b91e713bf677e8ab08083064417583b504720d3c0a7814b0c9e042c26c80409e7f135c3274f3b89c215ba79cc4d70322193a79acab315ca1fdc7534f1984f21db277ec7eb1d4d31be1278a74843f065c10f820a833306640dc424f98de07341278b608fa706a43e94e3d8fea19124a3cad71e6e2a92438c7f51d1d0a8e5698f371541093e71e8f3b0ab229344df8a0905463ce418d828310e225b44b38893115e2f9c5dd82a91c9a0c2418587c1095e06ac0598161049e20cc035880910fe3c62438c31b0506189c3d4859d0b3e21c44158807128e3bf437989e3111e22bc5f3830906161f042578161049e2dca77ec2831226224c77f82a901663d42489c8b312f63cd2151cb0b05460b7c5708aaf0ad31fd470542a3961629344df8a0906360a0c30b82a312da259c44988af17ce2eec1548e4d06120c2c3e084af035602c404b8161049e20cc03588091dce21fc596820b0ad23bf2151cb0b149a26fc18d86271226178c1518b1c9e77156479d4e3d8ab20c6c1418617141226fc5268f3b0f8625ec4bc8c211162189c3d488e906120c2c71e8f3985be3ce271ec131090e20ac4a3882711260c6c14189e317760aa437981ab012e1b444048e3d1dfe10e279dc3591e732abc5708f378fea2f6279ac3090d9a1f02799c9671e6322342b64f2f822a043c05c4c6f98de29d2796c4fb1e3b2fec4334f1b83221922723c4df14cd31be5b081cd18de2b847238b629ddf112c1e483fc9dcf16942854e479dce14fc7238b1c9dcf1fd472b4c6f95c22d8463781cc9ac72fc427d4c6f8fea2d8c6378e9d163931be3fa878f16b2358c57b828318de3b9c5a381b50ca623244318979124a373c5da82ed1616152c3c24ee78fea31bc3c78b591b4a2d4476ec6a91d970bdc3c14d638fea15547448b511ac62f645574ebd971e20ea614c1b503f91c3e3878c289d4f0644752c2eb07610db61b68ea48a2300a401689a50b6a14421b6c08d01220db43274d53832215046a94ea5811a02443264e998b6a142a74bc82f103a007a123c20103fa091c1394e478bc6277a702c04d11e135f614183191e6931be27389df8f222cb20e6c1cd13be31bc6be87f3150137f62078db58d221dcc28c4da98d5a1e1a6bec9df152535e62cd8d6f863e1eaa694c91d1b76188c6794cc39afa1e9a637c9df1529314618e87a8970f19740e8869296ef0f2c24583fc93bf07340008ae716d2262e3f98b6492e71e4459948a789c213da423c40712c11586058850e83bb14dc2844001839a077400085610fe62b622b0c00116750b860ce8f4c85470a0c2c085611a6e0c2c05888468093156c4b2400183ba00040e68a630fe629d2000c2a30636077414181cd00020b845ed88a70fe62b4c2ca862712da259c44f88af17ce0c2c3e18c61095e1f040b085cd13be28a402448a797b60c6c14189730b9a177c2ee85d913161654313896d12ce308444f8be70f82277c0248a35114e151c16f8c0893bf00c401989f105923cf44ee40498506259c4578309049e0c2c4b6889313be01ac4148b7310fe215c02484e5135a04640d58f34931725cc2ec85cd17b62c047ac82df1dde3cca4b9c7c312f230844b948cd8d061a1c35b83fa899731bc31342e186360a0c1ae835b05c22b4c711899b145227942ca862712da259c4b888f711262f9c48f83d711ce3cbc7a285cd0bb23cc2170c7f309960b82453ca211e7a28d2265c3590b9a17645578f3d1639128663782a885c32ddc504897312e2247c4b38be712da224c1ad835d05c2262c25042e192e625c448f82e112ce2f9c3df8283063625b444989df11b223dc1178b0b0996012c05a82ad03ea06ac0da88a7119a0f5c47348cd91ee23344d688651d9613f2453c8a709f226b447344cb85060c6c44989df06b60d742658d970c3d2dde4b98971123e259c5f3896d14122dda170ca310b2a0b825bbc31b0506224c154835b06ba262e1178f4492e7189c117c59516150006151831b0f46077414181cd09e200043ff8b770b9a174c2ef85d912e6262c7778b8712da259c44988af055208bc185498b85be262a4b9c9731c452dde278831b05062ddc5ed87c312f625e44498c210c4e154c2c08b870a160b7405882ad036a1e1c3598ada96ef0c6c141835d06b6388c4cd8a2913ca154c17787870d661ab435c8adb15ba2b440da8651181a20bc5bb896d1252224c3398d6f05593036392840d1986321a4b0c4e90a3100fe3cd8ade8003077415181cd007e1fcc60685d90aa6174c2e68283137e293458e89611dbe0b7c0008c21181130362ec85cd06b225824efc02100460ab2170c089010a188201fc1cd03ba0a8c60687f3141226fc5268b2d0aa60bdc2c38bdb0c4e0d4c1ae835906b625b44b38aaf17ce3a543df8787163a139c01f82e115ee2d1c4ef8c50981b07740e687f305460c6c606897b12f2224c6ae8c210c4e) (ReplayFast.packedGroup 6 0x3a224cec5551349132e07582d4803b132c5dd4009803a0024175899c93330f7c5fa8998934315543c045eb881e102e27385cf0a3100ae07582da801b0a0c205400b8bd6321a004c02b133a0034005800913522532307c25b076900ae006800b001200ac4a6405589ce3d92015c9c513422674006800b0012292c02a89b1005626d40058009001a183c48783df1dfa352c4968bfb09ee160c2ca89bc9a9700ac4da83df001a002c0048d4a933306d44cc8775176927164ce89c517963e2a77ec00b0012003426f8efd12b93e6e38d87c09eef0f5432a86729ecb178c28e4f5f89aa1d9a100c2270401352e6a5801a9e1f03447874f4f8bc61f0a787c35305a93c0e27385cf0a393bf600e85471ebd3a8e3ee87829d430f7c74fc5951a913a163f487829b57137c28f415b82b2056c3e14d6385d603946324c1d81ca15046254b9784ce07a2015c02b1389273613481e893830bac0c883ac937316043d34995851a139446444a38c4a128c266498d8b1a1eaa4c4c4e10b1a13e200ec01d133926162ca8626920f14ec28645a189561a42205c799118d06c60d88f4e805317ac2058518804f05ac076401d801a002c00480270052002c004800d138a007402ac95b0aa636aa00ec9c5003a00ac4da402d83ae3d92015c02d00562704342401d80160024006802b004e271470e890f00aa27344ca82811312261400e898d124a24b44978b8f188e2f9c5fd891f113225bc48382df036a0aac15380b5064226a44d083df149626c42ca8e091a921e9c2d0895d06be3a824c6c00b001200340158027138a38744878995135226844dc898c9497156452549b987be0a044c48985003a0b7c0da8bb51332395432b8655016a02cc75149a985ee003400580090ab6006c4d2c7f31d0926660da8d62932312843d4436183ce1a92162c721105d05961b082c502ca1f0a02bc6ef1caa120c3d340298f26254a013c027001a002c004894c804f01544e689950012002c006899112a626644d88b970ba61fa402b802b13520bdc013855b0aa626844d285830f0600a44dc88cd13692e5e004800b001a26444decf7712a506163288b84805317644dc8f02804f00a4013800905ee3a740858107030a03b24ccc99906b20a242ac800b001200343f4878f137a1e04787890b120e1c6c32c8b9694970bdc77e4991933226545258c1d1f36264260ec00d001600244a68559001a002c004801b1f3e0a2460e831b005a00a4006800b00123a7c286895a9dfb00a40138efc9f3f00a401382dd138a3df62ac8efc949701544e68999132a0d64006800b001226c47cd890f1496189c4b38be718c227147be89a89f37003400580091f3625327c1c2b7071a0ae2232c3bd08c901564ca800d001600243c6894d0012002c00687dd1f361e6448789990f2e0a047cf8fa1001200340058f9b121e254c18d8055134a0bdc7c187829f430bdc5d84f9f85be2632729c5db1ca53e7606a851c917b203445e83249f3700a40158f9a972f075c5cb82dd05be183c4c84f9b85e60ada703c35d1c0d11fe23e847f1a913e6638c87c49497003400580090b021654525895a9f2b30847ca87a69f2f1cac7954f9597da232433384f69f2714fc7c8c7f5189d3e3e34e8f8d8d461cdc0f34f8b801a002c004801a9f13038c0c94f878caa195c4004d6387be2ed415587731ac5352e006800b00121ab44858d4b120d23ee47d84fe98e731cc72a4f5f8052009c7af4f858c961dec3234f8380363a7e3598e9f13693e06085810702d6064a4dcc00d001600245c489b90d5a006a74fc00d0016002435686b91216241c74f89a09eff0f841ec8b7c9efb1fcc00d4f7b90c6259a7bcc6591a7d3dde3c8807e9eeb05bc0c94f738a6a142a698c1b71a613dc617a8dbc9edf147c4e9c9d30d29116e35c845a9edb10442098b749ed70d141a3805e9ed322943bc4f6789ce21927b2c9330d253d8e49488930ce23d863ba82a69eb73af43374951947e004400789509eb3195c7abc28510c92dee0d78b7a9e9b1f046d8c1cb1b613d2619086f10f513d1e32b828511913ce617482d297e30aa45f884f89e0f0bc441c4e4d8fba3a72618c7f31e0d2eb6285850d029e30c233dce3917590a8e33d867d093501061518c6f039a393402082fb0f460d243fb835906a627145298ab10aae15042a6819105d627ec58683b5047209dc1a7814f0296040406880e101ba3ce44b386270b1a2cbc7a284d50be22f227a2c011002600e279ccb0d163e137c57c87f710e6147428f85cd080a103c5e48b530eca1d5c34e404198de073417d82a30f4639341a487f706da0d641a9804115613bf60c8810a9d4f0fec3444e998e561a7a726cae318de07343fb835906a63a9c5584cb184f2070a63bc4d51961251e3cd84730afd144629784bf19110a8e1ac8c6f039a3bf41518ab315ca15643f88bd88547251c15187f106b20a0c74c87b10fe2144463b87f106da0d0c26b864f07461e12151c35905060a8c4a3c5590fe2251c63bc66b1c45251e3f88c5506b20a0c5ec89dd1326288455587910f1e251c55684e10cb21c6c6d2886310ca179c447890d1282239c63b8e4d1dee201c2c5845f1dda0c1c2b942a38fe20a8c74cc54b0a7e2a845698aff0f222f7c3c78b010d5a2c242f184e71b4a2c1a151c7f106da14441518e990b6a1ee46228781028a))))) (q (q (q (ReplayFast.packedGroup 6 0xf1c7434a2f8cb234aa170c22305c10f1613083c49457068c7b24a2787a2115a485c04f0022003c009890a92b3013c008800f00262562511ccb713cf013c00780130022279a50dc04f18ad27860088ef093a30bbc024409185ca0dcc169408f86b238fa028c31501620ad2027ca2b009e294c68e8a5300a2290c048808f17de293a4c3cd791d551be62e985870c350eee5f68d4886db0dcc75d404f809e293a040c521179e3182038c0e505ce0b5a027c05114861b8c382804f14ad01be7ee8d26809f28ac02780511486294c527806d8d662f32027c04f1456294c038806f00da21f40408a2305be286a027c04f0df228cc1b68a3f0b2a23dc4b687a6809f013c4b686f914660db4687408180a2290c6188a4e809f0204513807100de01b443e8927009e1be4519836d147e165451b8d4909be01444e889870f321e7c52d8e430f4e36dc1dd896712e22f0c431891f13c2352a027ca530df2151c6c8804e8103294c038806f00da21f437c8a3306da28fc2ca831b0f5e25b447b88930102138451d87970002296a040c28306360aa40598bbb03523bdc1b68a3f0b2a014452189d10102261c27b83d10d0a1adc5178a1b01160f4c7a8499186362642498c5dd190d206e18d87a88df31be452940538fba3a3a028c05314b6294c49880508e5b19447e840519a06294c0298a5b06da28fc037806d00e2330452b881b10fa293c675872d0d72291c50d8a2f1ada24b45fd80510aa6151c5198ea1146d01460298a5b14a6293c6758a470ca2330439686b9145e295c681836d147e01447e88a3280a3340c038806f00da206c43e8a4f14a6286c0298a5b19d6291c6b6892f113206d40288e0b0a161e1451180b105ba321240dccc114ae340c0298a5b14a60db451f881b187e28cc2a3855b0b2a28dc51784df19c6345a681c05314b6340c69e8d089b0b0b7c0da8e5517d6204268bcd17148d35ee065850e9ad325b43d44d4f802a033a69ec05314b6366c5274d039a7a293a660c0531a051cb60298a5b0cca0244047876f0e5a33026a6c281058d34f60298a5b0fc228aa68bca4f19d71f646b44cab8e6632aa128c7270f8209447f84bc386da28fc2ec887317ce274404089870eee0a1c1428c610f7e30dc28e880904aa33aa029c05314a51be637c8a2a80a728ac0298a330df334f4747405386da28fc4e8808100a6291c37c8a571b6616543d3896d12ce25c449488f717ce247c5e18a2f1a9a28dc2ec8c611a4e34e430f83d71ca609547284bc387be37fc27b46f980a6291c51587e9149e02363568eca80a7293c038806f00da28ac7fa8a57178621f43f48d170df219443dd808f011a014c1da83b71b0a0cbc1c58783057a1ae450d8a2f036a2ed44928d7b09be218a029c2dd05da288c6a7828100a63fc27fac6f914560db451f8595149e1fcc17b808f011a0ed41db8353062a36343e046f98ca228ac1b68a3f0122023c38c86f9149e295c3f9876d0ede1b8c35c8fd1145d3fce2a98da89b6f176426f85951b6d3fc632886929b67293c3568db29fdf1b943298d070ce20c540d482b29fdb06840e24feb92f6249c77d46f9949e1f9437c4fe989ce178c6744fe78f8636860b1851c86db36841b64fe58b3e1eaa045c59d07b613da027c08d0116013c08581090152033a6b4c091011e1ccc6b44fe38d521e0a7f0cf9507c53f7e0688c2c986f21cc5f38c369fbb25ec4bc88f71842328427b4fdb98da26227ecc6e50ce1381670284cc9faf24dc4be8d269fab137c6a04fd390e633a27e8c5951f9d366e048808f0dc61b946cd4fcf87be19bc7e6cb8f12de1e9a7e5c2df1a593f261448f129b0b0a041418d851445202e2738e791e9d0a4e40582929f8f0f443404fc58216042405480ec99430f4465087a699d7058c419436d99d60db27e1c0cb0a15308e1b382e500b23f0409f814506260eb43ce825918460aca7e0c2e505693efe54d8acf1b5a2b1a7dec2d7172e0b527dbc2b70566052c7db4fbb85660cc6198833300bd3ee615b82b30d061a140a584971f6f090402f4db5976e21cc6da4fb584d60e2c03d87469f6714e42844fb18932053c02f4bd789da2f5a7d7c57f0f3e05a409e81249f5b22e42b68f3b0f8612a40af8097025a0954414883316e6215c4048e63022e0a3c4644e498aea15b40af81311c913d8649488931ec219ca7d5c4d90a921912689c6ef1a25230618d832106c6230467941358c46186c30f84c9026a2dfa4abca230022003c00989569f5316947b94fa789b21fdc3274fa5804a008c33b4fa38d3e1a7420d81e30079258602689490de519ee3348f60830b0a040c243bb87762582004c0090cf53dae0048f6a9e8b00247a2470f80121c3a5d6c00917593c8e0048f229de300247784e33801238ca03ac00900e901ce00480728073002401c4077801201da01dc0090075389e0048e26807b002401e49e78012279a6ebc0091bad1c5600487148b7700242dd4e138012384a668c00919a131160048c44868700241a14ba780122e9a02fc00900bd3e7e2f187be9f1705040924f658466084a77ec14507653a260e282b89a97176430d4b7b87c20f645bd42278ca227144af8a4b044d26f628f84ab0a39257e5d9895f1379089e3888b7303f2089c4034a4b83aa092434949c5836626f60d68b7c936b06bc14282aa93631ae44d049a98aaa) (q (ReplayFast.packedGroup 6 0x1f0a85fc9291aba42ec85ed099217142ee5a28b1716862bc42078a2ea17319cc52d8a91036a29ca85bcb5b169234745b350b587320e543b650b385e236f2858ca5b15bd42be5ad8b4916a62d9c7cd8c7f14b542b685587c0a14f4264853888b91162d6a855cb450e362d0a854c59509ed429e3e0897b125219cc5a450a583ae36e2698cb63141e2d945a88b59168e2c747678d30844b2d2c5088a5516aa29e45598a97050208927ffcb6516a22d6453a8b47155e1c6c0eb8ffea1472dac59085d9167d42368468b16a1432cdc2ec8b18a13f2d9458e85d91675427658e8f7996ca2d445ac8ecf0e363de284dcb6516a236e45ac4ecf9d9e2d4284ccce7168a19645a1509796462d0474f8b10a12b2c7c2ec8b3ca1272d945ac8b470ca642463e18c7f0cdd423e2ca8b3aa11b176459a508b8b2a2cd2844c8f311f22f9c5c787c31b95421e2279085891e0fea841c171015a03b2840cb550b1a2ca265ac6ad196941fe20784df087a2374433507d80b601741a74f6d93f6042a1abc7f71ed90d561aa835716e541ee0ea871f0d25248e00889229e7f1fdc79f507986de0ed283bcd4909ee1384589503380be40bc8195075863e1eba839c495205d32ee26c8cbaa0e30a44431506f8a763f0a1b2c06b118a0d92836c0cb120d146e087851a8fa3099c0f347cd8d563d4a3a0c6090c0e1f443e689e703ca0b6c3a085291c5d41ae16886a4a0d3003c00d506781ca41962a0852ca0bb18bc82e50638b02142282ec62b0a113fde213803c8e83418c16d8ff70e82417401c506386fe00aa6ecc9fb02050de62148dd906f20dec4f3506197861a8a82fc6a50e6a1cdc008505788520dc41b79056a0bb109c352505b84ba1db2491c00f0026248a82cc37114360b941b78c6f05ad415e008904ca0ab1cd439b8c6ea0a71dbc3b3823b04f541464348826a09f1ccc3f087d4a09b109c214800f00792576009800f00222572825c00f0022006a824c1e51e4614ca823c05f07f21422822cc211be5410e34f81e514454106259842aa07f1534800850a8e831cfc3a08c6e85470adc15a89d7054640ba81ec9fb02113ede0e08fb70d0d40ee26f8b84a073096c13e42c58e460b1281bc2eb18c940d638d86591a8140ce06382b4994b155c03880e51d2a105c6528a1aa06316342b9502f867a0cec02f502d8192017a815c7f3188540a629c852aa04f153c35c8430a04b0df4811c1e505a53a163588e849b731c6c6dc8d149d731a7c75c86a28423084400847638ec61922810c32d0656017a19cc6ab14450cde19c833700bd407e22f8b7ea03b0d9c169501b8bc635027d8c40f1709013e0278fb09f6f013c7db4fbb809e3eea7dcc04f1f71002602780089ed7013c7b54f45809e3d12387c04f0e1d2eb60278bac9e47013c7914e33809e38ca008c04f0021003e027800e8027013c0094dd7809e375a38ac04f0e2937660278dd88b77013c2dd4e13809e384a666c04f199933460278cd0988b013c6224343809e0d0a5d7c04f175d2e9e0278ba6973b013c5ce405f809e017a80cc22d11792e4e27184e51725405e11682a6a02b013c4f0800f0026004401e86a099571ccc655869d083e286a809c04f0b6216b402f5011828e36f2807c2e72013032c80449738f1a25ca7ecc6531fb13d7602780131eb9403625f84c31a69402e3728a5689231924326849109b90cc60278330a013013c6de82b7001208f4803c14f06994016120823f05752fbe0638a4b85e20ad230cc5951aa90c9e02780130c310b1e02782d70d462fbc34f422585be075c32881b50ce624944978bb71136206444c8ff10d2a0b0c1638a4b03f20a9c15584ad02c6089409b882f064d400e13481e6a003013c2d985b700bd3ffe3e28ffd9abe3fc27fdc04f0022003c00988c688ff25ec48e85d91a4e1654704800b0e4e186c6dd87ab0f4e2dcc23f822d100d3d4e02783f71ea61a0434289f7093208fc02f4ff989720f342384ff781d20b6a642c17119091d7e324875f0c8d3fd6353869e9fa316343d34fcf8e362a427b6c1910c9921e643c8cf29ecb09e41db4f51809e1da43b3827909ae16ec1a187b89e6b1b8c26387669c0b16542ec8b8909be25ec4bc897f11ee249c610891f1a9234e428c87a70f56352c1f0813708261bc47024ef78ede1da426386e31986186a244c4b109113bc61ac828905913a8606d80729d0f073453f4e71809e18d40c78e130ed9394605181169c8714fc2954dff87be2e526d9c1e50d3d366e1ac8d979192364e4bc87c69b0f361c6aa4d91897e286a69ec40f1a631c6c5ca4cdd97ce22343e187bf0ada09542548cdc9a57079417682d29a3b194c50b4d178aaa343e17b89a49a13103c5ca4d0389be338a675ca7f051229f2660cf7b0f4d32de56181b514c127be4f78a5e990b02b40924c6f809e003c7a2447788ee2c0c2c68b2498af2cec585872d15ed306e3ec8b6292a7013c0088013001e254a5f7c17717392f0e13489e096f703ac29649e1809e2782020c2950081291e3dd8a4680030a540004a5b8d8e364a3a2c6e91a611d0e027813f00bd17163a1807d0e8917062e0805b0b89230619188c094af19447e7424f8f76093a4e2c0231389294e0118b7a949f00d47b64a47852a31ba000c7bb00011c460198710948702146cb4a3f936e306a51bc7071e690f061e08e709467) (ReplayFast.packedGroup 6 0x42ba878cb5d0e362d52860c3c90d4a1b0285bd0690eda1dec3fe506988a2123c26d474f8f3e1d3a6c2c5f11b0938be0e382429b0b004c83449eba1e242da3a7c7911c5e441c7ff834b042e1e5c6c281730afa442422989eb098a1d3c35c86b10b891d3e2be81731c7a1d3c5b049eb8026003c4f584008e9f1e5c1c3838b0d5e2e5c84484c50e9e191488682e5054542266378749216a0b5a6c2c7971c5e0d2c10b835307a215fc0bd838b070e444c1768d8508a61ae43588fbd211231ba6c2ce2f0f2e0d2c2bf817b070e0e2c10b911305da1734883835307a20ffc201801300ba18042f884c321822d945b187c312f625e40e289291842361488f831505663a1a860c2ed06a61fcc356876d038a0e3c15990c0a2430a0c88cc40f2075444e3cb817b070e0e2c88383532226004c50d8c6f20b20ffc16b845321864432889c5cd0be22da43e1897918422c345a48b5b16ce186459e50e78fda1db2861c399223138f605590e69c5f099c13580791ffe0d4c3cb87910d4a430c8898e2f06de38f288ec78522330e5c3274e3d87a244048838fff06960f442bf910908a614ac87f8e3d213d38be3cb83831ffe099c13586a521321e44883834b06a60f4488c8453223a1734717511f941e1ea288ec57f22361914323877d1f5e02b416b511b8ffe314c87751199ffe099c13591178d4a1afa882c07900fa44142938612a22b1e5c5735113a1861e44135879704ba441c10b86b90eda100c3f987f10efa01741a681c5056644460e68ab6a21f2d345888afd16d62d5c70f872d168144363cb90e8a217372c5b5510987fe100c00b89eaa20f11442478402a2070f4487b50f384ba09ac8178393091e1db2861c26704d60d4c7ff86a507a21e5c861434d80b601741a64fff88960f241ff42178f3e085a717cb6308d3283c5b287c312f624a43378ada842f085c4a3801104c6286c234867d034d34d6292842a928f05ec0b9894688d31e6c3cb826304ce01e47ff8217002a0f442398e2f08d2114c69a81a70352440c35c8b650b9a42641a990f2a20b0dbc16687ff0f09440e717879707a21e4487bc353215d34d669a857e88d338bc10b84730f2e01e400c801507a20ff402d848f024a15fc23486c104ba09ac1a985cd03521afc3b687f315b6426487b4e2f84d6440c2258e2ea207085c239879704d601e47ff8019002a0d4c1e883fd00b601742478469024a06a42bf87910b9a38bc21585ef22061ab45b290fd1903320433bc677168d440e3c886c504ba09ac3b681c90ffa0e4c8594fff8f3e3ffa880c5cd21ff42645b290f90f8625ec494866f21fb283c5b150f994de2d0c5a28aa91f3640366af8dac9fff085c7ff867d08d21e6c2394fff842e4034225801907a210041a586bd00b611a400a81250afe1e6c3cb8ffea1e71f0c4bd892921f13ffe2e6801104d60d4c3c88e2f21e643f435c8ffea1fb004471790aea1f71fdc3b650f384d638bc1a9836f213217340d490f30d7243d487cc673168d43ce84c85cd21e643de33990f5924a2f9c3e18ae6a1e7429c5a650f1924a2f9c3e18b68a01b00641ff83fb0cfa122c234c4690d7b05ec0b9857e88d3004450d8263034d085e3cf84690f2e085c229844b07ee0fcc03d807d07161af41c34d35a1ce142a35ec07b002a142c8738d35201a1af42f890e90d7243ba35ec50b201a1af435c90f08d7b1af487487f71f55403686a80cd0376017a69acd35201a12f42bf50e7827e049210bc07b0f3e01f43cb838b070e11a4873867d07f2435410b85f121d243b635990ee842f01ec03e838b042e0e1c00a90ed0d8643c62b490ef839a2b22876c07d00f60e1c35990e909aa1fdc3258faf073612f43b650eb839a2b32874c1cd1595085e03e807b002a1e6c0f181a7201a085c02c81250afe12e425e8d34a1cf01ec3cf807d0f2e0e2c1c38469003200541e883fd00b6122c24781250afe1e6c3c885cd0c0217c4261900d0d8234c41a983d1216a1fcc3b68785071e1414862c2b5218134665918b571a322bf2860c1cd14fe2b3c65b90c099230a0c6484d85941e206c5308e551585157618d8d8488d30064862867d0aba11a446683fb21cb1ad45b050e38c8a0e7c32350e185ce0aca86fc1070212051406750dd8cb21a4a86dcb0b219f137c58e4dd196121964583455da18a19f43cf807d00f600643cb838b1ba2157435988cd00ba433c2e6879b042e069c0e586b32135436658490d79b722c1a2aec55d16c1435681790d385ca0aca868cabd09be2aea867c07b003200543cd857f0b8a049402d83fb0896114426250cd803200542bf812500b60fec864c453089614aa6e8c67d00fa00643cd86ab03c60fec0d3805d042d15763cf8797218a19f400c86b50d4e0fec247807b002a016c092805d13f601f41c3838b0f3615fc10b85cd0c0217c426181a70aba42d40e582d121920acc3cd8dd121972d4c6dc8b5a9ba307346e850c987220422862c79f00fa01ec00c801506a60f44200834b07fe016c22981250f2e0e2c1c390c50d721ac4844c7970f361e445ec857f21321fd42e6860116c6283c84490970f8625ec4bc89291842431e33787a72117422c58250c58f3e01f403d834b002a0064200805b024a1e5c1c5835307a21e5c862900d0afd43163cd90c38f2242be8578b68a183430484c89291aba19cc85d50c192f6))) (q (ReplayFast.packedGroup 6 0x25ec4bc8d5d18422cec117913d96ba2acc5aa8dad14f108be11787aaa27744a41c5807d191211cc1a9857f1c7a3e0c861913996ca2d645648b1d155e2d4453a8a931d9e0a0c32c871b05be3702879d09316c9430e2a3852aa1131e5c6c280c307360d4c84490c316c21a9c87485ef22462da2861c2170736030c3cb8d85211244a41c5807d0cfa3ab487986c308a611441fa9139205e184c86182b2a27319f4229844b07d6389c29780a91f0543ce3cb91291b0a0e2c061839b0cfa43cc89bc2f1056540d626f9034a11344a41c5807d08e619f41a9857f1c7a3e0c7568b610d6a3224844912e9f7f2b147df8a60a11314ac2a090e89b0b030c1b7879722520e6c33e821721121acc35486b703d2438c89b91391b0a43b289cc2ed17820acc15b839301e619aa89bc2ed0cfa15fc71e82b721da449e3fa91058ab22f62844cb61073619f40618797220a085c893836f0d6a1a9c0f4912906de43a42f88013210a4222893d05905ca0acc26184b5071e0e4c3b68b60921f0dbc2f786011246004c0078ffb20b20004487510581860dbc3cb9129073619f42be8b610d6a43a43fb8bc9091e135400983faa1c7122c1e583fa9f5332142bf457da1aa0b9424582b71c7a15fa127cacd16d629e41278a9686932b2c5b48a471529031681782b881871e447d491290f2e0e1c03e821704ba098c133826b073619f487183f107ee0fe403a80c30a1634d42be80af0a4e1a94309862d0a961b0a061c0c501860d24121805ea1c73ea42e691290f2e0e1c1c1839b0cfa0d4c1e890e30d661aa435b9105224e44d65858b65225a137c7bc512d957a291c543512785d20adc0588b0b16ca1f0c4bd88f721b613ea882c267070617bc8828bc121dd438e8948797070e099c135807d06a6438c89a912d0d4a449a89ad0e30f2e3ea42f79110a1c71e5c10b9129070e099c135807d07060e6c33e835321c644b435282e7056e02f403a83eb225d44c606080aea1c701c41c14fa9a2521e5c1c3807d08e60974133826b07360d4c2bf87911c7a438c28583f70aa63ea489686a5225f2da45ad8af9163e2d4c7cd840f216f357c5174fa99f5242dc5b0512980f611cc35e50e38f2e0e0c1cd867d042e0d4c1c3807d04d6099c239857f1c7a438c00b80ad05ae44a489686a5225e23345e090ed0efe1df42478644a25f0b9c89351298cfa14cc22583fb069a0ae460e9110a1c70e1c03e84730afe38f4133826b0cfa01d47d7812507920fac1f781410d4a0ae487191290d6643b426e8f84a2530d4c893cae722472c345658b5b163e2d4c54a828309be39e632c8e791f35440e08182cd0215438e1c180e50a65430629f90eea1272a4c5238ac8928f0734567474f80fa0e021cdc79f073518be38d87c688d31ff43b686ba87371e443a78947042e0d4c3cb8469073618bc1c590c10b9a43f41e890928c5f251c1b7862f1b0a18bc2e6835307a2440c28289eb05da43f45b287c312f624a433b81a9056e438a881c62f0b9a0d4c1e889eb05da2f641c990fd06a62d943e1897b125219dc0d482b321c7073465bccb714fd18be3178569224e12c64a38bc508e612c4871462f86de251c1a983d1220618bc85782ed2246114c6985123978a142c23983cb00ee02a47de462f8c5e114c29c86baa207251c88186b116ee154c5e251039592440c8938bc4a20711cc1e580772206276c0e6510385ca43ba5e2d1290afd0e6e234874f178a1fdc747839a9f9f3f3c547439b928e1e5c1cd838b00fa09ac13390c1178a17bc87a9102a1232d245ad8b6715f22c7c5a98d3d8dca34f21cdcbc508d21e5c4a3821706a60f441b7839b0b9a17c44918013001e254c48489210ca61b94848439b8e9e11a45e2856906de1fdc4a38fab16ee1b043fb91230c963ebc1cd800f0e6a43ea891c75109aa279a862c2e513ad2f1623487970e9e251c10b90c5071601f4135825d218241a43b687f3178a14148914bc5928e0e2c03e861304ce09ac897850b0d82112c1f48bc5015201d2897c50b0d4a0f2401e80c521d1431623487970e9e251c10b835307a244bc2e6913108a6141429d8613098612d485a89eb0d5a1fcc3b6838f218944c689890af22671fcc5ec51318b9a1ab44f5512fa25e1fcc2a98bd8a25f0d4c1e890af128e1abc5bb857f1c7a42c617589d721d118be296852b18de03a4211803c88d31e5c3a7894706a60e1c1c1826b04ce43042e6862f216217bc03e912d07a22d8c352909908d144b62259112a16301f430987ff0b9a0f44858853918a62d8c56d8469039a194c56351299c7a142a858c5cd07a227aa317c9470f2e0e1c86085cd04ba09ac03e838306a60f4485885ef0c5a18bc35c86ad0fe2314c894512b95be1c6c56e512995ca449688a87c3217e25ea317c9470f2e0e1c135825d21820d4c03e90b10bde099c892462d8c5a18bc3b6512580fa0f4485790f58d5e44a2858c5cd07a241a43b687fd0d5a2b9456d90f52161251e03d8946a1831d3c03e807908e615fc71e850b21824492894d1130d49449e22986c4a24b114c2a986c4a2270f2421550c18e9e01e471e850b08a60974133826b00fa1e5c88991230a9643ec24790c107f9448e834876d216a1dec1c982b521d1444e3a780791c7a142c229825d04ce09ac03e879706a60f4485b854b0a6a448c1e49112a24701f421591138d4a) (q (ReplayFast.packedGroup 6 0x2dac8858b711aa90866571879707a2086424a8cc70a0e3ed41fe86af16d243a481782b505ca429a10ccae30f2e002410c87f7215e114c22886448433086487284532181439610c8b7707fa15fc02d8c8521c9440e5668b5516ba2acc38d8b78a1cb2ddc4fd90c10a0a43a417889db1f5e040285ad0b5158509b61368aa8a1833f0c87450b59a3a2b1a136caad1c6e284a10cc3d108020ffc1a5805b0d5e15fc6428b6921d2301c85341eb88020d2c02e857f1f5e13140b48015001e07ac10c826ca15f2ddc1fe83ff091e15348574cb795862b1c65b86530ce542be2bf864702d22f126f2d0990cde38dc7c18a5b0f4a379456350a795962ac41ac90aea11306d454b505b84ee1db27dac5a5198d3e0e56d8d5515bd00263cf80089e1b2d4438d8b5899af0bcc15a49e78d661ae41fe49138cde2e3c4b78b631aaa2d623fdd0fd1ae219bc5a4462d9636176459c43839e1a2c5a1a4c17718dd00263cd800884bb44b459140c39596189c54a4009818615dc004424f961e137c590400984ba19f406184950b020d4c1e8800907920fc43cb879119ae0d2435483830c5a093c4f38b65225a352447988f717ce25b45498f8312262b1a316d0c10a550e0e2c083530ff60e0c17490e1056e0c54058862d0f562d8a316c96d12ce23dc5f384ff07372c241cd8b1086931e443cb867d092a0f4431683489f07189c549462d8b0208d42e5862d0ff60e0a316d0e1183a2d9c3e4896d11ee18b266bc00901861e443cb825d07e20fac1e4867d092a0d4c35386b3059a44bc4a6c5410a551fee81791368af32c345658b5b163e2d4c54a84df1a9219641418f1c873b3074897439b9f362c1a166c5cb21d208d60a687fa8013097433e80c3092a335c2d285070a0216bc3cb839b046a00241c18f8321d9002633e90ef00120e72165c07b223908d62d285070cfa08d41c18f8321dd08d62d285070cfa43bc80982b70af20ae416582cd015e08d40d3894c87371e5c0618cd70a0e09742d2867d0d4e1acc874839b1f060e0a1cdc5a521d2125400485a50b5e0fdc2808353073614ac897439b885a01ec259839a99af097433e80c3092a333c46690e4873340bc1594397872e0e643264a17834e01d24f3cabb1622291c54247fb829e0ae2362c2e7056d09763cd825c8d770c6c540425d818615dc12e44b1a05e0aea1cdc3870ffa098e135905a84bb1e5c061839b202616bc28085070b4a12542c0835307a2098c12e83e90d721ac4234839d05e640bc4ed81bb857606ec00d439d87060e363ff8c5284bb098c12e80c3092a3bbc1cd85010f2e14ac2d790130a0e16942c083d107fa00641c684b11a62086c1ce8fb506c10e765ec90c5073a0e4c71744b1870e0e0c3ff807b0f0a1d1c1659116871b086c3568b97096209e43f98785189e0e3471744b186a60e1c1c18177178211a60e68ac715862b3437284b084c72d841cd826308a21e5c061849507a216bc2d2825d2026141c357846921d240bc35d838b00f61d2485a82b48d771254886902f1f8111a65b483530ffa1aea131c79701861254777839b0a0214ac1e885af0b4a0974809850716ee0ff400c826320d201ec1c390b10715098e10d835313d62da4362909f16d20d4c13c826308d213144f386a506e2079a362c3530ffa1b1435dc2630eda08dc11c82b921d1098e38c87c112f624a45a48b5b16ce335c50b425d81861254777839b0b6214043cb85af2026141c2d2858106a60f4403e807904d6099c131825d20d2446c1f486a508d21aec3fd87f31e311aee1c1819313f6440a234c35316d21aec23490a71e3206a4844511b81860e6c2d284950a021e5c80985af07a20ff489486b922360e0c89c8c4f21dd44e61c1825d04c60e4c1cc824321de06ec4ed8074a2370dbc88d512986a62d8435790aea23b01f41c550f7a1fa1e9c4b689290cde2d1a10bd0fd042d0e6e3c8839aa1cf1fa474e50ad84f2439a6c2c4df0f6d35c64968bfb0c5b2c346a48b1e8737030c24a840307a21e5c316839a8ff72d8c87e84b08c5b160431687fa921f0a247ad47fb8b9a0d4c4f5439b87a2030c24a834b1ffe441c663840308a61e5c2c0839b0ff618b635c86b10c591fee29587970b022d9c00c8353121e43f43d384b112da259c4948be722161f0c3e08719098a1a9400981e702da0dc43fd864d213d243e35790f68737030c24a84031ffe0f443cb858104d6099c352839b0d7218b65b190fd06a612c684c87a712da259c4948be7221619bc856439b84d63ffc13386a507a21e5c87b421798421e9c5b140c38f361e7c3c880c322520e6c33e82170f2e36141f883f707f212c435986a90c5a0e2c03e807508e613742168d71121e44e4309854b0fea447289ccd370a7202a4297490f978a152c876462d801215a487644b196c20e6c6c283f907ee0fc43cb80c3225219f410b86a709620e2c03e826b04ba01d4216890f1ae243a431680bf0a1535c68178d70921f44a41c5807d08e60d4c2bf80ad0a6644ba258c79707361a9c6c283f7018644a410b84b1121e0d4c897400985ca002415950898726090a258c7970736361406191290cfa15f4874854d0961244e7cd8ac505060c6c489881a9b0b1e5c061839b0cfa361484486b30d521adc1a9913b227e43bc2f79138a27f17341a982f305660c5411785ef21b64272117cb650f86) (ReplayFast.packedGroup 6 0x8640f5879703763b9c8674c8f8f362b9c66381cd05a62b045628ac7157a072c64750cfa2223ffe3f98e8e93ff01f44ff4ee793ce3b9c7d4c7f305e63d52773c34d1ee1331e663913915be389438d90a0837708bc0dd86be9b9f0d343ff82b50a0a1e120ddc27f0f2e43bc6e781eb07e6086411782f3205e276c77385070376404a773c1eb08a63f0a6e7c79704fe43bc3cb827f0432114c3ff8c5316ca08bc1e8879b1e1a331c89c8e250b9a4322663d10312f624a46ae8fbf15be296c6f1457d8afa453a200c6ad0f3643f488a84011c4a15f68b9897b125232dc5098a4715191006177902284ff08640f5854b1dce08bc7da827f13ce1fc4247864f069703e43c2427f8f2e43cc10c81eb0a9608bc7da8fc283d707ac10c822f07fe1ae446641eb843208bc1ff86b10d72114c2008cc70f2e00240f583d116ca11d402e827f06961e6c87e909922063c342be911f0f4e45c4845813b063a19bc4928be716f2373c3e08b3b132628844ee85dd1d55378e554835921f115f64b68967125235745f3826d16f23efa1a5c34b185a3ce48b481cb1fda15f42e6879b213509fe3ff8c530f3642645b291031616423c87b41eb843208bc1ff86b10d72114c7ff91070f2e00240f584531f2107ae1e884011bc62d9402e827f0f36171488181eb0b9a44048a3914e83d7331c0f586469bc701741748f391f223fb41a682b2845f1e4411744b196a235745ac8a2f1d9e2c721d4c97b11ee13ea117c2190d6619f43cb822f07f20ea428384b10b4a43b2258cae105e612c2642cb65156e3c346f1897b113e1b5c5574a1794ba351c53e43a98752086435988cd8f2e43ca1ccc2f307310ea610c867d045e3f0c282877f056d08be10c86b70cfa1e5c00488cd199e438c02d879b045e1adc35486b30752463c877853f0bde3ea21d4c6b30d6e1aa41d4877f05aa32142bf85cd0a4e44d21d4c6b3075246247d443a98d661aa435b82ef05aa32142bf85cd226909666dc8adc845f017402d86b721c6333c35486b30cfa465417982b3056e433c117877b017a03ec1da827d04b2096c50b422f862a3e445b283a9045e3ea67d4852c875327ec1d4422f8b9a454c11750cf85e63a5479c84170afa46440e585cd1e52433c86c5195869a0b621d4c2f3187e0ea47e291690211464e2ac8f90a323105c2be85cd2139463e8498d18a31b45445835157a2ae2c828c5cb0b211f423c5b15151a2a22d5216cc2f5056508663cb82d9092a086433e8b610d6a333c28385a5159607340628ae2a31317bc87751878f56461635d8ab6a307038463742d98f220b62881d13d1abe440a8c0d06f03990b6616c821916c21a9c3cd879716d245d65658b5b14ee2d4c558871b221736b46af8b78a19b2b2c5ad8a7716a62c345588b1f051236b432c84df1e2534665678b5f16ae29ec55a8f290512075c32c8d1910750b663cb821916c21a9c35a910b0f36002416c90cd22ea43a43cb821922160b64004867d16c21ad435390cd07f2435457150cda19a17bc874917985ce3a52866c3fb00b6438c866857f190a14cc16d842d00fa07a216cc79704322d843cd867d05b20fe48bc8ae321aa43a28bcc6b50d4e40d48bc517f8eca0ed28bec54d0322173432450358a9a3f0a16cc79704322d8435386b50f360b645b4909516a62d6c57c8b0d206a2c7a8bdcb5d16362ce474f8b0885b308645b086b507f6123c87187970d4e442c3cd867d00120b648bccb69159629dc8978e3180822a5216cc6c51c7a15fc2f8917905ca3d1413b90fb178638c405482d8a2f30d348705177a2a61f028bac5ef0a6a2f1423984b90a5545ce5638a47152102b60568038a21708645b086a70f2e1e6c35a910a9a3324dc68c510b80f611cc8b4842d180245cc8858b68a2e7105c5715171959a2b042ca8abaa2df1fdc0b4516982f245a28b6d02f2165425684a8b68a2d7349c560510b9596442c897516982e215fa794cf29162105a62fa81690afd459e31a83b282d305a43255165819240fa126c239069d082e187830b049a082a418c1411061458e2078d04a2c32a7c6748aaaa2bf103c32c915d85122e128adcb0715fe33a45744efd82963bf28acce831479455e58a859515fd45561448ab0815302a401c5153955e0d6456451518b2a2cda8a7caaf140e2b228a6cac5140e2aaa8a5c12300e545265b8881aa28f31fc85a514589be3d6a10cc21916c1450e16d80f105a508663cd8218a2830c6c187513f8a5e02a4713513b81ba00e289ccae7226f2b546938ad8a25b38f415c512996422d546748afa99d734ec675511d83ae2ac2647c5d91b71077e16a82d30072077c63742198f2208624f5c359154108663cb821913d61abc1e88b690b9a2d245ad8b6716a6296c38d8c8ea21b06447d34f4598de0b524f5c797043227ac00483d11e8a443288dcafb16aa2c848728c93222f357c3e3510d8b9a43045b450f58e6e09dc87d50c195962d245ad8b6715621b945038c7f14253d162f785f10bea1b04860800f1e8a278416d50c18e6e079487a49eb8f2e086400483d113d61abc86090cba14e2da2860c5cd16d243a417382d30396432a4f5c3d116d2173486089eb1596442e1ac8ab0a1cb2b341ac8ab2a16b09b41ac90b4a1830ffc860850521d20b9c36282d30342275a860c5772181009e08589db004e041a857cb4d16be)))) (q (q (ReplayFast.packedGroup 6 0x1ab41a591090806441c03c916900ba07a460081c505b605a415f834d05b2444215fc6b30d721ab468c87f307da0bcc15b82d901620c5415f457d959a2bec5aa8b21167e2acc587840f0bb20a2481d42bfa132440c6f28de3139e09f458d8b390bb20afa1f6d07d07621dfc69e41698fe205a21a5c6ad0d660f2c3cb80190f3e005c7d783c907a240a41a58fff222a0fb403c916903d20b6c66344018aa63f0a1f6c6ad0d661e5c2bf81251c7a3e2c5e280591d121dfc647434b8a961d8a151c7970f3e0a8c2e68c810f360f9c1e4801900120f4481f807d00f20d2c20086130afa0fb422986b10a5e2d9407290ff0cee440a1f6c3d107da100a33bd14721110fb65b2805d0d7e07141f6834d05b2424a1f6cb6516c643f469583ed05e619dc8a7457d8cfa0fbc877839915c110061a5903f0b9a00641e8857d0802114c2e68ae10fea44147c883ec88030f442008402996f426467b440180ba1afc0e28cb7069a0b642004cb79a56464c1f6457d8cfa0fbc570839921e50d2e81f807900fa17341e483d107e20fa41a586130a721afc2be81e516ca1a9479c8719196e1efa2becfc307db43f42be8b64869740fc03e83e907da13741a590a78fea2b821a5c54b0696193a81fc5cd207e429c85890bf096342e400c84b121821ac40f48f3921dd43061e88b6321fa100c877805d038a438418a87a912da24a447b917b14262d1a85fc6010c0a004a85cc0190d5207a42588f3921d942c681f83c900320fc41f490a70d7e0d84705877b1f8643ba853c4c30e8d41a65b282b5212540fe2f885f50025349635889fa9a3b2a9c2ca8aa084ff09fc59c44b1879200641b08b6507a242244bd897912523574610913d096243f484c90c689630fac2584cf79252357433790ba996f43f44bd8929168e32dc5098a90996f284c72a8a7285471e441514c7f84ee0eca54dd135039a25ec4948cb685470f9c0048c8100320f2c3cd8cf70f3e0a8c35686b30b9a0f443cb8ae7226a2b7c63f8d1c85471ab435c86b307a21fcc54d910708061e5c69e877f05460b5416991690a4e07a403e861285471dfc887805d038a42642e691031a4a0a8c16c80b1062a151c6f28de3139e09f415f8b1a9bcb2b1c13e8ac29a4b17342a38d249a7b443c5ec8c4f220607345638ab9158a2b0456190f915752a6e54d85530f2e1e141798946953717342a987bb0f0a2f64179879b039a2b1c5628a61214a2a6a692d099217e25b44bd87bf2156273c85c892d17f645ec38d8619166d33de3c8879b07ce1e7c3cb86ad0bde1fc435c86b30b9a0f4467b863106961e140c8911522a60bbc49282f5220642d4892434b8696142a67bc5ef0fe21acc2e68cf7220e15643274cf78fe2185c1e8855f09e2152c74791150d5a44d44bd8979184222c435c86ad0d66357485d89292132317c3378673045633dc629913d1bca296c7c186ef0262292421c4cf79aba42ec85f8dce939f34f4584494d95e22c1458b911916850afe26f84fb11e62f9c43988630f863bec15f916087cf2d8464089cf0f221e5c3cd879f00120f444a68cf70d6a0f9c1f490c90d5e43a46928ae299ef0f2c3cb80190f3e15fc00b8faf079240fc4fd90a700f645a48348c0121d22b8c17882a319ee0422853c12500b2071471890e8a07f0f2c3cb80190f361e7c2bf83c9002e19f41f886a721d238c403c916903d230048534e319f1644b24a6cc81002e0f2c4e78faf0ec6114c4e78c81002e0f2c7d7894d1c6240fc5714d1d95b63474572503f8ec645bc2a691068ec71d8c3234e318afe1e7c71e81252212016481f494d8012320400b801907960f244e7879b0f3e19f41f886a70f2e2534718425984b22b7a718c57f1c6201e48b481e9214f0b6c8668b689c633e2c71e8b69057238c24e7c791139e2d825c0cb0d09be2c7a4e7c79f190244344e78ae307a21e5c3cd911d0d5e43a41f483e7079234945c090ca9a4b42645b490a703d606a486a49cfa21a32043cf87970f36447457183d10f361e5c5b485cd079200648b9840300ba1b040e28d250c0218144e74d2596d243a48608b49003242c487080b1062a2d9c5ad8b0d167a2c7c3728d24a2e71e5c1f69123a2da43a2886d12308a64434571512399021e5c3cf879b223a17d43cd879707920f44360917316d144762e680090cfa0fc41f786a722462da45718acb16b62d4c53b81cd1b72435488e5123a2462b8a8a9cbe710e644d457e8b2316ae3ca46745123832217d42f79153205e2da4718cacb224638c453b51738b9a17c44e7c0130e6e273c86051538fee17c41d98277002544d689587bea23f2a140da8a669a7b2c3c57f8ae91a7a2c1a880c4df19d143e6372872ca1ef12d4261876ca1b325ec32c90cf9aba324a844cf0d0f7d416e39d87e120b5069e10781a69b9f422453c4d718fee2f2267cd161154532063cf81ba96ef0ca485949db95b61b9456f427f8b2a2c2213eca5b16e2341a0f5cb490ce635c45868b670b2a2cf20ddc791045e1e5c10c800903d609fc0dd86ad04fa43ba282d093222909f63588b7707fa016c24a805d0d5a0f447e185050ef61dfc15b89db1b9e06a47f68f390f3643f45b2827d0b9a32048a7867721c909f62bf8faf024a0ed403c827c8cef25ec4bc8929184219dc0d48cf89dcf1ffc629909f21fa453c56d897b1252284c56f41bb84fe) (q (ReplayFast.packedGroup 6 0x2b041418a8a98a32bac2ec8aee930f0224042862482772c6c4d38a35027521364cf8a2d15ea04ee38d87bf027642da414c40f0b02404c10e882912f625e44bf89271aba308448f8dfd0a421eac30f872702ae04d2414c40f0ca230343df87c3140e381c39385c51052240442680a08b8b311c6108d130b89244e0448083146a103c22147bd854213ea2e2c219130d15e62cf8d6e88db135c236444b89fe13dc05a8d0085b317742ef8d79130e33cc16c87c084331bc46284169829a017a053c7910f7a1d640538b4916a61b042af8b670f3e2b2c3cd81690b9a32042e29095039a15e422582188f7b1e4409280a716922d4c360855f16ce1e6c0b485cd19022b8c3cf8acb0af21ef40e6457996b6244c84a81dd0b023554610857882d32d4c5ad871b14a2270c09d87bf1abe05a2640cb0d014e2d245b38b5b0dca29dc5a98ae30f3e2b2c6408a95229235b2640c9c3141a29445a98b5b18722ac41728515126625e468a8db11f3530e637286511b5a24cc6238c21132a296c1148d5507b2167c4af4c1d8e4a104c3484c0185ca0b4a5e2c1cb05a5279e41b86f113cd2a6e377822913cf2dc46864327801e0c9a346c68d0a31273e6438eab0f8511b637d812508d907560ea87271fe12606243866e88db1bec23685a70935238601a80330d2916661918fe488cb166437787a680130f446b0800884530f84377866e82771efc4bc893f184225ec4948d871fb2296c6838ba3090608a409d84a711c2119228acc4718423fba1e1c4ab0a2a0f0c20a49138a9216947e1484b8fee064465d482d865e1ee23fdc4d90a7a19123dec7f70b8b16947d545798e3624cc4bc8a2f0f7e10142e68218873b06d47ec42198a6e14aa053cb69014e2d82088c71b12da259c6ae8be71e9a4372053c79f15961e6c2bb86b522ea0e7457182e50ec61ef43cd87910f3e2b2c35a9175073a29dc57182e515f22d4c5ad871b0cb22d9c5288a0d13862c342e28b3d0b2a08644bd8979130235746108b8720f605a486e87ab1a1a35e4204840d03960c5418e86eb104e0b5c15a880719e6202406880b116e63ad41488111014d086638d86590f7e1f042ee8353043224cc610893f0af21eaa2e2c79b0f3e2b2c35a9175073a2b8c17282bd183a44bc1ae85c4873b29dc54a81cd00820e723ded0131af51dfe82c82d48ec701747db474789ae017a10cc2d303961e6c68a82191d2a2c6a361cac50e362b1a33bc31b05060c22316c5ed0f8d171657c8b5316b61c6c58f8d77127222044998bed081e28344e189fb0322171458684df12aa147c14780d102020a4405880d709f621241e988048b97212c06c45c58b4a40d22bcc31d063e0bf47768eaa8aef19e40044505881e33a434a84df06991376574859515dd12c639c876c88d31ce43ea445389a21db2228cbe7186a42847cd862c880730e43e043ed85e240ca1f4c00f1eb90e662a08356872f0da463f434ba1b2349a16cc727105d0b3638d8d3e835706ac14281d1105908be78c805e83d708f41a841bb89aa0e5a0b4cb53145e2d6a092c3d1024a12540b4800903761aa435886ad06963bbc1fe85010a0e16bc2d2902900321e5c3cf81eb21de085e17989d683d71e5c3cf879b222a3b9c87741bb8f2e002409284950f3e3ab40dd85a522462b8a0ddc4030d5e2d82004c7910f2e05a40dd8125092a002420181eb21920b6422983d10f3e1e6c2c0822f215e085c4bc9089213e3e44849422fa1fa42644898ada83d706ec0048125092a100c0b4858107a21e6c86490990ff606ec09284950012100c3cd90990f2e05a4864879f07a208bc2e590e903d606a411a422f801206ec092849502d2100c5718453220e0d5a004c7910f2e0024092849503760b643cf822f07d6005c33e82cd0b962b841cc80cf0ab2064417b8f6c859b16ac11a90ee80131e4400442659c462b9a004c79f045e0fac00486c28487105c7a240098f2e1e6c0dd879f045e19f40b4812500120f442c083e915c6006424a82cd0b56017c121902f0af1090e13c87f70766090c320821b04ca3c621f4c3c90a561504166c49505990f9e5348b1916362a8c0eb90dc86c319041d9434d94ce075c5504219a1ba1a5c2078af483771e5c10c81250b5e05a424a83d106c20d3477790290f361e7c0dd83e91a610d8610c81250b4a16bc2838169092a16041e886b313ce3bbc00c90290f361e7c7ff911506c2275c1748cc686c30d8454d87bd08d10f2e3288c9286c343ac8c3892b227108663cb81250a0205a424a8219069a3bbc2954219824a16bc2c083d1069a1e6c3cf90af04320fa4848434d87e232021a5c6a90d62100a16cc6b30d72100a15fca7516a22abc0eb909a85472dc47ec41698aee04960048c81002e00641e583c907ce1e6c3c882a30afe1e7c3cb8169057e0b641a5834d0d6243242e290ef213e049403c84b0869b1e5c884807b00f245a43a386bf21de30b41b0434b87920f2c00b867d0d5243bc2e28e3100f245a4600909f09610b663cb879f0afe3ebc7c28e4308a2123c26e910700f601f433e86a91c6207a48c782ef05a50afe0b483cb0f2e00643cf801707920fc41f482be824b049471e8f8b00b23a2215fc6bf057e01ec03c91690e8e0d8416a8c2d05da141215fc57f1c7a3e2c5e2877f20d105a61e5879700321e7c2bf80171f5e0f241e886b30d72) (ReplayFast.packedGroup 6 0xf762d182cb0f2e3edc35990990d72271c1f38b5f1c3e10045918b41159e2bf4705840f14b228544e58a7b156a280c4018289126624dc1ee83d51076311c61084eb1af2257a200cacf0a72100470f8a7b15ce2a645ec8f8b156910066c18ae687cf3edc35c86b30f2e0b2c2d189c70abe26e442683e7158e26ec5028a4916362ce42ec8829080207321f3c55f1f6e1ae416586b30f2e168c4e390991372213438d83e7227225ec8678ad4909b314442643e78e363edc35c86b30f2e0b2c2d189c7213226e45e2871b039a0bcc28a8b9512660f2c1f34bc5957a324c49b897d22d52e5628a893312f234547cd81cb06a63ce24dcc539205210144dc8ac7039a360c56f49b98dca1c6c5178b9512660f4461089b91f65271e5a68b451586378c0e68c530a72423485d8d5f1bd9168e1658fb70d661ae42d18b43166e2d3c5838af316aa1b941ef89358c322dc450945a38596168c572855d9f6e1acc3cb86b9221e2b4c26e8adb15a2157456f45a385961e5c7db86b321321ae42d18b6b161e2bec8788e9d21461d6e7ea8b208b473edc359879705961ae474e84dc8abb1b9438d8dff080a430a26ec39b0aba2bd457e8af109ba42bc6288d868abb42642ae8b4d162e42448468fd48abb0f7c2ae85a316362ce413f85c58bb22e222d1c6e50e3632dc684896d22ae1e9a2aed09717e6372a1cdd09916062bfc55d89a3146227b45748b05162241cc2ec8d27181a25e42e2839a85973edc16585a50a961914284875b02490b2e1658add1f6e1acc16587970d72157c2ae85a30a7e390c629840515ce2b4c5729099126a2b6c7b78ad0926b24945db912b0d21168e30b909915a624d45908b6b16ba271c52a8afb1696137c20790f107be2e5434886e70dd224cc5f685a31a9124d6568893515b527be6ee88c8926b2b4c56f8ad507be296c4928bb7081e28bc573455d9f6e1acc3cb86b90aba390c2028ad315ca2b4456d8adf07be200e3728a5b172a249438d8bb71405157649a8c9485973edc35986b910e2200c1658ac514e22d0c5a78b0716322bcc5aa86e50a7e3e4c1ef8bd9151e157455542cb90063edc43886170f2e1acc16589ef05da2f64169853f1992332c0e58b2116362bfc85b83df178a3fc24f7c8031f6e1acc43887970d72325429f8f931c86312c3c28ceb080a034416e8dc113de2dac5ae8b0f14f22acc69e8a9693df33ac6e08e6b13de3dbc5328af515fa2a7c69e8a829b8342645a68aa9158629bc84883591b813dbe1ef90bc93df24944978bb7113622647df8a030dae27ba735cabb16122a845828a67150a1b947c54c9595d62c8458d8aff162e42dc1ef83e7178b325452d42cb9f6e44147db88710f2e1acc35c82cb1d3a3fea401cfb70d6621c43cb90990d72144c5e28e6b1ff62b145a18b4f160e2bcc5aa906909aa0f7c37284df05da296c7ad8803125a0a0c0588bfb151e0ad46a483910b023e12735c7970a263edc35986b9220a24d25e2d099178a2b145a18b4f160e2bcc5aa906907be1b9426f82ed1eb6200c14180b105aa0b4c5478cd9042d2f1684c893505da2f145668b6b16ba2c3c57d90f11aee137c2078933155a265c0688c2d152d2f1684c8bc514ca2bd45748ab915e2137c7b782831cd53dbe3728863124a35b4735d19315052f161769099081e2f1464989331272311c4408f6f09be39ac28f4f6f96122c147ec9193223d2f16207909920e6137c7358aad978a3dba49ad099126a34645568fc921ca324c4998937188e42d44f584df07be42e441d49eb93d62aea2d1c5a309f53fee84c8ffb16322bac5908b1b15fe2c5c85b86e507be19bc4928bb707ce0dbc1b8895c9ff70d4c84c85131ff624d48344ffb86de0dc482c8ffb12a60044007801310fa256c48b890912420a0c26f83df0dca3d6a49ac5132132346455689351f93299457a8ae915722a7c26f8fc91b5924d649a8c92a1732aa41448ac2955b41cc85786c30e36137c2078a73206a2ab285bcb230e362c6a1cdd099192624cc49b8c4712fa1f041cd83df1b9542c67e78a98a15f2bd438d8afca12342ac5a6507396121c6c5885069a1322b145a7906916a941c611b823d0765168e09c85a2a0d32d0c5838b1915e62aac37283df05124512825c4d7205d40fe16f8a94a06b0a247898d049df33be458f474f80f61d3a4c0c483130140160b6817702113f963288b469edb436c7b68aae9f97004c8254fb78f2e029a7d7c73b06ea1f527c5c28906363f2a6b7c6510b2a1eac4b689290452259c45788f707be2ed439684f709fe1bc43bb84e306160c2409681971add3db614488c89ebb1cec6374f4d948a244c5164ef38022004c4844eef9dde2bc213fc27f16b93bbe5a18b0522022c5a776cac5157a2ae48688ce8870301ec03e873907021f52773cf83211609fc569861915b13ab60c7864a8d771aec3d44e9181be00e2738c6511766294c3374e3d9d9201c474a86010c0a286a6d8d005202524568368db120e642ca2d1c04d122a168a053c0a716c138c63cd90889bfb05140a382b49bcb026c05c4db18aa23f0a053c0a716d135be6798d619d6a41c44004d3f82f63bca69ec2810ca206d416f8dad198e24ca698c28310c534ae13b87311ce134060588d3886831c341a087b892a3004c4a84cf7a0420da41d94cc7988e313474888c8991f2af41418a869903))) (q (ReplayFast.packedGroup 6 0x3fc3fa8c1081ff3acc5b18eb3163a1d8c07f8eb316163b8c78e8f1316753c763cd8f0c9e27137c2ca806e8f931f246af4ef3837e3ee2771c76307ce38c41798ea31d662d92513c405144d3ace3b183e7179a38c2723c4950d0138c61f380ff1c6230c458e83e701fe38c46188a9307ce03fc7188c3115920f9c3b180ff1c622f7c3ee87f5186219945858b650f360a0c7868b3b137e28248c5909f1cd2349a718c3e70ec635dc67580ff0cca1e5c3cd8e31158a26dc5008b07231a2cdc58c8a8f16ae2aac2ec8e69193938c667587971b822b0455e90d1159e2b1c2ec8da49b831e5c0e643e787ce370457087631bff1fc46eec5591b970bd43c54dc1919a0f9c3b187971b821e6c56a8add156e2b4c5688a8115ce2b7c26f82830cb21c6c61c4dc18fe226825e2c2370ee10f9e57283e715b9228e0df8ba487cf1d8c07f879715a62b642ca879b15aa2b9c26f8fdd07cd11662ca8ad5153a2b9c26f8fdd19390f7617a804881ff0f7422c80ff0a7e1d8c5de8b6281ff11645878acd07ba1d8c5b18b2116962d543f880ff15f62f1414482831566228c54b4bc589be19445e240ff8fe2155407f878a9aef1fd46bb445987ba11643fa87631aef156475948a385d21e0a22cc45915c1116e20284c708ad116645182f707ba1fc43b184590a7e1e0222cc8a305de2b7456d83dd1146370456a86511aee1fc43b184df05ea33ac464893301fe372c56840ff8fe2136465d864501fe116c22c83c91f6937062ac83dc9aef2c1c56982ed05e61e6c7354bc59e26372a451c3dd0ec61fc43c143dd8f2e228c5e28d7715ba2d8c6bb8b3b159243cc16e82e907ba2b4a5e2c8a3178a2cea6bbc2f321dd2f164518b5111462f146bb8b62978b228c3b187870a862f126bbc8a316ca2c2c5a38b1d0bb226fc5268e051c61228e6e08add15b237744518b6b21d60ba46bb48a39bba370488882dd05d22b4c55b83dd95ce388c2ca8adb133628a44f28a9d14c619444f381d7153638fc44e88a3113e308448f897b1af20f726eecdc115b2370456e8dc10ec637743c385430f362b9456d8ad30b2a2b448058ade9bc708f402f4ddd9b822b946e08ddd0b2a2b4a6eecdc10f363e0c4b38be707ce2b9a6e0c2f71b81372e26f865110762e3c1ef83cb20fe19bc38c8f349b831d8c5e54d778f36440a6afc77717232e4415a4d1d89be2b52684c79b158d332e32883df18bd332656d899b14523812275c4eb1585171655a8a9f154617145544cb7839a2b12200cb3515822bbc32884008ec71e443b14c9581d23ef263ccecf2075317e78e84f698af2b0c54680011699314654c8afd14f63ca46a2476385961d8c5a84c4b86a63f7a61ccf1319251c4e092879b0e251d8e3cb8762978b1e6c46c49ef92ce1eba3b1c2cb0ec643ca46cd0fd16c6315c5a347638f2e0b2c3b1879b17891d8e4f78fb705d223642bb87632026154c28448d99f6e0b2c3cb879b11b22d8a619c5a50a96142246cc8d9168d27be3cb879b059627bc5e2cb6514bf3c345ac8a75155e40348bb49ef9f6e3cf43cd8fb714be1adc16589ef1a323c345648b590cb200b24f7cb651e1a0ba458e8b5921b62bdc7678d770cb2271c499835313dd2e564958d0c971b2c7486d909f1ef1297e1658b630f2e0b2c52f8b46955b0f7c57e4a5f85961e6c52f8b5916ca26fc5048a4d161629d461c8aae94bf0b2c3cd88d91f6d29162aa8f9091b323645b249c7985a0344556490f87be243a016ca75155e3db401649b9801e3bca4d3c289153923661748b9516b10b2e3cd82ca804f032c17a8553004d217e7718932909b156433548299102219a401c2f3205e168a3bdc7f10d7227ec17b81910ab204243268fc502ee45fa3acc863124a2ed22d1c3df056a0acc05881a918f115760d0803a8a0b103c61944eb957a2aec55c8ac122e2171216cc6b905b2267c5168aef15d22bac6288a9f1c0a281a16cc65105b210065368b1516062a9c20784df20690b6635c865105b225b44b38971125223644938d5d17ce247c62f8d131e9a238470384eb14d22bfc55181d5106e0d642eb831f1add0b6632882d9120224cc4bc840122ae13ae2ec8504880335e410c86510f4e1bbc2ae80250046269c6c289a285b31ae43288c4709d6317c68985a305b2455c68e840f193a357c68242d99af2086416c84008b47391c53444018aba25fc48f897b124e227c32884010bbe187c28281571546075c778455d9c0e100452f8c9d14d1100632888e103aa1004207840d146a2dfa16ccd79127224dc46e891f12fa3d34703880d10be060430f85d913e20b62275cbed11920a245508d1d1719077e82c81de88032384682869114421c945bf43dd85b21292165cfb705961fcc56e8fb705961fcc57282cb0eb204947db87f10fe61dec3cb86b30aba14242c08ae707ba3e0c4b38be707cf2b7c38d913887bb40a42028f8312da35745178ade85971e5c7db86b321321ae416585a307ba2b145388b431402291459b8b57169e2bcc5aa86e507ce428458c8e0b15564534144897b12f221944948c2109d213ac7ec8d131af227121f3c5390f0a0b741f38a8f063606d440d8f6312d90f9e1798adc87bb168c16587971f6e1acc84c86b907ba2b345b58b5d21e20f9c8518e0b22350f9e5b58539175240a43c280d1080a0b74517893b114a1b5c5598c530399) (q (ReplayFast.packedGroup 6 0x1dcc3ba879108b20b2459b8b07163245445aa879716ae0b645f68c211f2a3a7c6868b4307a21b8c754868085b324044bc8e4f229a312c3e142c984ba002c13e87910cb2397400584590f2e0b64005825d04fa1164328847f059230c43cd909888ff01b456142c98016097413e84590f2e19443b9806d162e2aa45a68b3506b214144d28af084fb03fc2e682c9160e2c6454784df0f2e2d5c2008b510f222d5458382f31632137c3f98c3117be2d0c35c8af30b460f7c18a827d0f362d3a200cac5155639fc8a642c988b21e443cb82c916c60b6616c83dd139d0b66585879101fe173459d8b650f36422487e8b9485931e5c3c882c900da0b621cdc44f0d010b6656789a509d50b263f987970f2203fc2e682c905b230c45ef86b90f3613745b58afb21e21d6a16cc0ff0f2e0e6c30984c3096a0b243f987910b9a01b42008b23162a2c845518b17140e0b644bc876718421b8c68644018f221e5c2be806d0592137c3cb80ff0b9a2f3435c84010b2a1714144886710c62e144328bfb11ba259c01a840f1e9a11fc57e439b85921fcc3cb879105e603fc2e6817b02f205bc61683b1062a01b41cd8b231642455c5518f790f550e6e1cd857d96d626942be439b89be269420089fb0b2a04043d580b119c90b263f987970f222c3c1648c3117be1ae43cd839a85932c4407f85cd13d61f0c4bd8927059226948ad42c981fe173458889eb0f8625ec6ae889f15420a2457f879b16120d346208517059129fe4998d0493ff0a247d844599b8229fa12ecadd04ba1964684825d001611624e7c79b17191166570865101fe1e5c4ff8dd515021e445698adb0d66116417489cf1e7111663288adb0d662b6422c8ae484bb2b7455b800b15a6097457047c997da30843e488c8938f20f405b425d81fe1e5c4ff8dd5150209741748ad509be1aec568840f138d273e77981e8934f06840f4425d8b9a097417a86bb8d7237c212ecad5134e1aea005c00b007e2c345a98acb04ba17d42f885f307d2029c4e78cb70ca219645a48b5b16c237a63fb82770dee1cc43b44cb78be6029c1418b1f16a63be44a0896d0f2217cc5b485f50be20fa42e68b6716c20c6c26f89971202440457c89791266283452889c30fee09dc26c8de90ee21c6439886e30f8e2d6c3d786db0b3a167c1028c1d1d55273e01f8ae284bb00fc5a98f1d1dea00fe0058cb704ba17c42fa803f139e194477e87f513f6064417b8eec9dfb0a540678b470d6e35da776c5590cd63f1201fcadd0cb200fa654c7f10d72136465487710d06004411b81c29cd7194456d425d801632dc2f885f504ba2b744e7c295019e2d4212ec00b196e17c42fa825d156e0a540678ac884bb1e4412e46bb89be219c440910115a109760058cb70be217d42e682950d7609740678b6284bb0a542fa85f10be6173435d8e6b1dda273c6bb8f3d1dfa097279ec6b7148e2d3277ec28318f1273e14190db10c623244b389790c4e16647a4859d141226fc52689cf16c93bb614a86bb019f1fd40c882f70ab226944fd8fc50216042406e8c6f019e09dc1b78efc9cd73dbc5878b0b1cd62c143598d769cd709dc3fa86651cd6064417b8559076a27ec1b78fc49cd709dc3fa86b90aaa37a43c5873105da39aa35dcad315aa137c141829515ca219c431888112ce440435d89590dc62b445708ca98fe21ae426c8ca8996f3bb479e82950f2e32da79ec6591e7a34227a8c76f1b9b37343b44eed801617347768a01166e2c1c4db8b19158a137c141879716ae265c4328867123625e44b68bfb0b2e1e448a884a516a93bb60058f511dda3cf45644eed8f22173479e90d10f2e2b3c4d28eed09d624046188d3b1191269617b855b13493e1635c8bde9ef324ac5034f6f801e004c7b74917801e004c00889169edf00444ad4f6d8d72156c2184f51956e3cf614a8dc09e6b13a42088b84801703fc5a98f1d0f2203fc5b3879b01fe2c345658283163e137c432897b10c6259c5a98a0d14a2270c5ad879716d20c6c3d485991f36002c37686eb1d553c8e4a1883a9e3b19647a14ef5961a3bd45654597816a165c27c4ef5967a2c7c26f8c851de930962708c24904b1c8c4124c95802a32525f7c33d17dd3a0e270903098470ccc61144a59d061292612c0211f5904d6741813488ff309423f495f9f4a257a695c665217901063dd8040985f104c61741df85ca077a3bdc77b1aed221e04388868c6f18dc6954f138cb241ea652c2e719493b8e3fb8f5099571abc65549918506264271ec2e71c7906ae32e81aa9d671c348564e8785064502718c5f920cd388e0f28f2286831fb41a04d358fc23eba65cc2e5197133d625f8d34809f09040274c858506165460fcf7b0c4d297e2ec8dec919b025c105476381e63ef22efcb6514be2d421f3c7711c32136a07fc7910ec603fc1f3853f0f2e307c3c087870a5a1fc416e80d10bbe0ba43cd8c848bbf03fc3b183e70a7e1e043f888cc87cf177c17b83e70bbe0ba43cd879718232adc56e8c1115cd0f9e3cd855f0f2e2b945738e8700020f9c55d4c1195be388c32c871b1f3625ec54e8a631aba351a2efc0ff0ec622421f3cadd15b22b9c2ca918712da25bc4b3897111ee250c5f3891f184a0f5c89a8adf0bbe196438d8a81156e2f9c3e08d3106b628a44f284e316e6238c4d6820919e903fe3b183e71c62) (ReplayFast.packedGroup 6 0x139c2e789bf1412293453a8f9d196e2d446f98cc112da259c494888d0ce219bc41b856d0ade06b423c83bd0a36028c1494f9d8cca24045b185870d8e43f43018b651236139c2e78af71e0614640688c711f3a37242a989351615180e4bc890109ce173c3e183530c0630b27d2c7e915c13e76174861713f63c0c0688c2d0212401463c46138abe156c2a98af716160f7c2c190768c1b18343cb86128e8b3e2c3a284f89f17138426f8b1293032cb459d8f0316391d1623b858316610a766238fd9035e1d1461086531aaa341c4c0829d064623244138bd7087112de25b84c30c993e1604c813716f9113e06682f50aa64044085425f9ef21a0403e825f089e1d9a7bcc6811c321dc4227c44f19a93dbe2708b329e8b037c7fb86a4900714b407188029e871fc45b24e259c4a24ac8c349919596264454a4aad96222ab45a64f3d9d862c3279ac1c10d053c7637586ed104d2486009800f0022248278dc0131a113bf6384876a9deb1a9c34e4803801e200a776c1a503cd39860eb81fe862f20044048cf310aa081418b8119061d08ce119821499fb39845f98cfc9b5700d40188dab13e126f6417880101a626f2761caf907be2d222edc5db1f393aa6354826c9cff00c44ba4e7b8b2a461a468cb1f22ba2ac220ac8d108292ec657b8dc9176139ae8898ed09cbb2cdc5818aef22022c5207cc3b301f20eba721c2370ed52e8e0df868697432e845d14b8d971a2d8a241c48308fa186a71ecb5d0ca62d2a635cafb164231ac5a54e2f83823b0a32dc65b1e6937f62a68f1a9bef27ec0804df1837a1a0a33ccb4f16362bd48b18a72849b0ec412683b4824b19e40924dcb96b62d243728b669b831f6474d421b843638ba6d8c193028a0524285485f8ca20a0468281b510bd363605f850c9acb154c7e180cb05ea36c42a982f516da04943c34bd38d6e2f4a669c6ad19a53426215826c99cb2e9476881c300ba0fea669c733202932de17a897698f337f40c94c518e7e109434e4c4b8fe62f7a608ccd300212f3e6c687be978712fc261869c97632c7486d8518973b097c12d869e973310a47214b9585ee25da4ffc26d14362e7434f49cf807600f43514803802600444ff44bd951a0a0455444b98ca63142136c6a317861a7212ec4bd09721a7209dc69f09821a8a07fc2f51761033e81083b0814f42bc579403f801600b42f7879f01fd00b6005826d0f3e00fc05380cf0fea0bcc12e813b00591d6e32c86da8d1b1f0c49587a88af70064768426d80161e7c01f80ff014e17c42fa80cf04da15ea016c02d159115ee005803f014e03fc2fa857a84eb09d467b457b85ee06442ac89fb1f89116617b819108b1077e0a283b680171e5c005879f01fe17344e7879b03be40ac40182be83bf002c4e781df0a4f1fcc74e41df8f36077c3c8868c83bf1e7c3cd80ff0b9a0afc4e7800b0f3e03fc302860105da325487781df0eb6149c29487870af615dc1e74b8d95920c6c5494b83a0e62c1a275cb0709d62c224ddc9bb140a29245bf4a5f936627f45208b7e93ff00f401c85328c63039417786311d29273e3cf89cf0f3630424f5cb551e422d2a4e7c9cf0016151c71e49cf8f3e444247ac7710ece097c13d48d98dca2a4243bc7ab0f5209fc372908a903b0bd444848038a860394177889110061134297475b8eb62f02401ce3d01ca0bbc64a90de8eb7286c616468d91b22d4231bcadd14c6429456f463194360b5a307c03900760b5a2f9cd650f81128625087aa8afb19442d145058fe63e12275c34d1b7113a62ca85d90f862e0c69c404985ee01221bdc37b01ce30b226ec4df11e9036e05e80db015d12d63838876892701640e08ba688ff0cc47dd82b50382031c02f446d8d6e37da005c79f0015100657e89d1156909f635986628277155435b878a805b03fc2fa85f104da17cc2e6813b1f962d44122879116ca2c74557828916162d8c0168fe518f100b621984df051228244df8a4d168e29d432881d71192218c016886f113a24cc49287251de21a5441b80d501a620bc4438a4f103a06b400f81fa827703fc2fa85f104da17cc17987f50b9a04ec5838b1912162d5c26f846d2132100209dc0ff0bea17c413685f3027609f2136c2f30fea3cdc82c82d30c62183c7a2413b81fe17c43c885f305e61fd42fa85cd0abe09b45918b21162e257409d846d84ee1cc431b83b7205e11b4249426d81fe17c412e87910be617d42e684df08fe09b43288af1155244045e78a0684db137c16c8ab31552255c54f827722020f7c48088031faa311c02d84d70e3209b470990fa88ff2d3457e8ab50ca227fa13ec25d05e61fd47b7827704fa3cdc82c8631076909f65828ae916222bfc2e6827c88b315647e2427d9542103c32889a31462281c16c8c0d12f613a44938d5d18d22e6429040cf81fe029c2f885f5019e2a4a053c0a7156d097635c825c814f2a040538ae10fe21acc6ee425d8fe215546e540a795ba2b547358ae115a603fc2f985cd0fe2213457384df05b22a72005c25d161a2c7c5a98b3d09be1e5c5b480a7212a002c3288b490f222d9c2ca82c91fba240434687be801709743cb8b69163e2b2c0058a9504fa425459e8791161a137c5a98b6705b2165455882e50f9225e452f8f4285b30a2473d42c98b2a2fb46108ca11d3d09f6571825d801603fc2e6825d04fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44009800f007a278435686a29bef03240c681029bab053c2e4448f891e12543254dcd842a229c59843bb9ea20eec8294da9884e14b406fc0e301be304401c4d6984ba2e7439b8dcc9a3f14a40bc826c984b30943df4c79862a2632132c13305d209924e7c53905ea113c06589cf020e042c3f48f8882db0bd449e8e9502da31e267dceb11907400c351485f995a3cac07190548de7118438e86d88c071fcc2a982f71d3a26947f9878b16462bf45ab86b314f6103c42f8b4c89d328e43cb8a58800b30845f684e1131a1e9c27b822d026e1214679880d009a210c46789490de6001405b829f09d2180c4644005800a02647f046f397da138427b848511720f7c1e986f309d202dc04c809711921b3c74144e997da13dc2428f0909d22002616cd370a1a0fe42e34ba1824a30ca4ebcfd71925273e2a9844f1aca41b47e184950b8d0f367b18d688777136c02e827a870f0bd4099c90f0d5a2f346e0813315b20e1c57385d315ad0e1e3568bcd19f60e1c57243a9840e0c221c3c3a90f361ab45e6803b1fe6048c6d4854315a63e0c4b6892911ee2b6c5688adf07be3c2c32986e5070d0ea66e0890f02661ab45e68ad90752176457343a98d5a2f3456a43878162347c33a42c796d6174c59841338d5a2f340998fc915a904ce67d86ad179a2b943568dc1179a2b9c3568bcd121e00ec7f98ad9058e25b44b3897111ee249c5f3891f07ae349c630825515a6394c30f85131a7236ac0998a42858f1ab45e6812300763fcc65b8f831dd210145688adb15a6263c1ef827f877624020f2c1e3058e0b4a01dc9cf05d23fcc01d41738b0e2b9206dce3516d500ee4e782e919f63704356890f02462f34471879f05d2320c06d80f305ae30b401d81e502e60e1a06dccb71906151c17482b71cc6275a01dcc830a8e455c65b88e30f3e0ba42c082d7185a07940f183531baa0e1c4eb857f01b602c43cd845d00760f3434e871904fe2cfc5878b6b049e08541d48c6084ff09fc8458ba11dcd34767d68ae4939f273c2a98d1c9bd700641e48f8e87fb1f943dc870d188a1c2c066850f1d1200641fe4d1d921e09943cb878d11c50996356881d04c921de3cd887684cb243c3568bcd15b209943cf81230f26243c3568bcd1c820a545728adb153a2b9c5698ad515ae32dc56883df1d3e23cc47b8be71f6909963568bcd04ca34745694265921e048c3568bcd05ea33ec5738ad515b209942ec8c6112f625e44938c210a3210147748a9d1dce38f416c8acc921f1ab46ff4383962e2a8c5758383121d376e2f1898e99eb3ca43cb8448828310ac820807d028111262248f8b15fd09961328ab6998b38dc5594c759c3e2daa35ecb2716621b94595437b931213ec10acafb07be2d2a0c1cb2716022cac576865319d9050639a90528247048c35682f51de5048e3568123002e050417482151d623fd47d18427079210940f289fb0d023c6c0c18714842b0dec091874b0d7905060918215084e048c10a83c90281273e17a8da8842b1ab410a414186f61fc43568123002e2f3434087150e96031c7fa81e700f203b40a044499f1637aa1bdc6ad17a90cce572858d15a50cc61328e3e82471ab40918bd484bb2e7466242159f1a3bd20a0c2f5196e31e46fb41238fe21f647e486ad139e124c5e6814100f601e4091811b1f9603440bb80e703ce1a7c35187190e561d2c21582150d0231d4199844915a63eec6d482dd153a2b9c89b897b113e249c36b8e4f1579048e0a0807900f61f643f28fc90d5a273c249871500be1a041fa848b08563ba435181e706f6048c3d041419f921ab42498bcd04ba050438a805f0d020fd48898ddb00fa09ea12ecef50e6a3aa20a0c6ad139e3f2417a80c100b61f643f286ad09262f3460a82b50662050480383dd085633d403e825d0afe09ec3d086f71bb50cce19983129f97046c8984fc98d5a207235ec6ad0d021cdc39a849307920fac1f780130d4627ec02f81e705d2060e0708183018e0402091c0e7024630b405786bd0182125402f4fbb8f021fc43c382f315b13ee62fc86449f6b25b44868a07133628a42c384e70ade15b47d9c7a70f5611ec7d7c12f20313eb62c3879f15ad3e762c08fb28a2314e42888ba89f0f01ec0bc8f71991240a26c6c5531b193ade2f58b32873f24f41cf8e949cef070402f4e63803233f60d08eb8986b1c146d3440d881210345ba48e388ee2cc459f8583161d113622689fa8c073e1c32f86f289d33d1c14286f3074b1984464429399fa19941498b5905de185c4718015003213a47b88e0b01960adc2ae83a50f2a1ffa274c019002a2d8c2c382ef0b9e2c2c3ca8b6509d202c415a82b7062a15744c682d312ce0d4c61a44e99a7213a4479835310e6180a471c66519fa2d8c2c3829305de0af427385cf137e28244eb80b1019602f4585860f1a720ee4479888d0ada15bc69c88f9171e23cc43984dd1df60274253815d01ae21244718e630452119a67ec2931d6d180e1778c2d1e7203447278b0b01963e72149c51305262fb43098c3f18420bbc6238fef066b3e945b142938ca60bbc27385cf0a2626fc5048a4d0c062d9414987d70cd639dc705861315ee2c2c47988f90b060f7c67e85a3111a2e3c6c283350ada15bc3378ac908c61ba453a81ad0a353e7666c89d685272d8c2c386650d8e43f43298295057a) (q (ReplayFast.packedGroup 6 0x10de84c88c88663213c54684bd15520cc43c68b4c8663213c4b986ad168629bc16f81d706620b0c1ac879315850cc642789730d5a2d0c53788a1126e36b46bf41fd909e2b6c4b986ad15ba1e340fe8a8114c62a740eb82df06621e4c55b41fd8ca225cc356878d114224dc0fe8a9916be285a0fec9730d722b44450893718562274623865114c62a740eb8d05036a0b7c0fe843717c13dbe3288fb096bf1e3c7e749738fca1e043c187930f1a156417a82f7222112e63c7878d12e62d042c184b894e72f5c4134a618b06317a52ec07b00f21d22462ca6105062972057c0af00e521ee1bb83b28b8b2aac2e28aa681cf42646cb894d18be0f7c053403981ce00e225ccb4d162212e45af48619ede2c42317c3590c5d213e35987e50f02213c35987050fca1e0c17b825e909f213c35987050d0608dc34087e50a9616ec3dc8fbb0f060e840e188f50032421a427c7050d661f943c085591ef1096e134825b0ed1097e7bc825f0d0512d62a186b1084221ec2618d1e895b06443fb83b6875b1ad425a436384ee0dd41da423194e61b9453740a18bb2349c630887d02b60d8c462884f10c201ac0c084ad1b76249c05040dd875a402402c823106261e7c20b903701ba049a804d03905a5401e0c88fa72079400e43e89749ff71ee41c790f69fdf09dc83c4fe590c624944798bb5054a13ea7b2c7b51eca16ea7f0c1910fda0bc419f83b717de09e462285bb1f913f7e0c885570c9d3f6e32e88c903361a52685c5b51a15320e641869c9faf0c4463e85729f97220c4a24fc9867e396e3f787b891472a1c72d85d90f2e2a623aec0191145077e19f8c450eba077c15a425f84be09ee11b827a9f771c1403687e50d661e042498fbb1ef2097c13d4fc784f61daa4a4c0c712913eee3f585bb11ea1ee426b8f6a92930b9c15a46f592921bd2060c0c100e53ed622390849f5f255c09d4ec58bfa3b127b4c5e30f8d3cce3ae83b69dcb39dc15940818bb203440404ec58bfe003263ec883116d3176215904118b91cc625f817900191cbe2a58bbc8af7153c7a9413b82761a8c75c91130af5157600c80150aba1a6c34144018e5e1cc40064327968213c401f8b330b060bbc5ab8b231c8210045a68b8915fa156c3c38327128d10062c182ef057a296450a89cb0802103c2f584dd12022d9435987830fca00145b5432796822c4401f8b330b062d5c1938b231c823b945c48ec4864f0bbc74a807118fa0c9a3f3c7e7109938fe79987a6871301ec1c44e1b85123da471f473d8e7a386a7d6c0c9029e142a7d1c55305ea032c0834f0d88522f0c8144eaf85ee2fe25e8cb650a3a3c345e84051923a246c47b8c2106f601444c64dcd90d62cb46e68eaf22b226fc5b18f8d11ee25b46dd87a7203226326e6c4e1123a246c47b8c21117237346a88bc701161e9c4c6856f14823eba7c7c92911ee21945da82a109f93e3657b8d51168d1826304800c9f17174c6c44f898286017a7c1c92711ee112472e874522b53d8e7ed8fd09ea3161c7998df29d5b1fdc7564f2b8f363fe43704f2986ee0dd40064f1b884e3c2e29585f71a3f14bc68f852a9dcf40048234e898d061a040e083f900bd38de5e1826c9a43174c581407793121634690407586d60032039c07300ee01d40064e35955a425a70fc6fb09ae1d9a6ffd02106d60eca6d4c2f70a8e1e2a672c559177d334e586858d165d32c639b8735001931be2f18b308c5b239c3168b72883f107c714419d916624344b6830b061215b43d7819d078e11ec111851a94772d9c5e78b689373328c6d4852a936b174c704887d026925763998f2a92b71f7c2fc87d492b30a2c146880908c639224abc1a103cd254e0e58ff492a308f4749492389c23302490cfc320da12548044917835e000c4da82a7026e2112485cae70f2e2b5a484c5870ee6308445c87a70d9e15b2463c031006635344ee487d8f7e09543e1471789ce30e2307c4e120350b362f182cc89571fd43c544978fb61e02241c37f00190fa624b8508871301f41c44327903a151c0b680e5089a14c200dc48309ed004e643872509561a5a006c00d07d10046521861e801f1c5c34b400d8022003c009801b001a256203fc3fb0d0100f67e38c5e801b003401bc7f31d9500360098011001e00dc193860f12ae00f4669890b03ae1e5c51d86b90d66245c484800d12ba103c6348939110217ac22c8950801b00f4669890b0026004400786b31212194435c89170c1e255c3cb8a3b0f1a387c4a9895b09c216341ef8c5f0f6e003414481a910fa3874463403d8026004400783270fe6183c4ab803d10fa0bcc09989210d721acc48b890900fe35ac4ae407f9216075c49180130022003c2078c69127222047f4807f1d1e00fa490c03d179a21f201ec2951246004400989b91ffe1e7c51d89a518de25742f18dff12ba245c0088013001e256c270860f12ae0a0401e803707be11644a8858318be2e24329890b124232a63568ee898df0044009800f1ffe0a5401b8c6f05ee151c86f49e18a9e343a4dcc7f31d1e0044009800f118e27840088013001e256c307895712460d6419382df05020a543f9890b007e075c51d82c309c222744cb86510cb226e449086b30dee1e046728683195232c47bc460f80260044007895905da183a713c5cf1f61387e29c8e269bff26e43598ce493c3) (ReplayFast.packedGroup 6 0x190c6c7463195c22c2c24d881d0d520a5457b8b650a522abc7c98b3b211e18c41ac8dcd0f3e2b22318caf71616126c7c98b3b211e151c40e86a9168e0f7c5b189fb187e0bd45b2863109fe02c464c810a8c6323cc47b8be712da1f0c3d3886b0f36283a24dc529155e2a4c5708a7505be151c17b8c1513f62fe45b290930c620d4c24d88710f3e151c60a8b47036a14a455782df16c60a0434e82ab016234dc483810b092a05242e3469d912a2e3c33c467b98f60a9a24dcb6316ca291c5578a7505be27ec17b828115ee2c2c3cf8b2d0b1a126c59d87f503223df41d880b1062a1282318c54715c20bdc60a8b4717f22d8c2948aaf15260a045b28c09188e18c45c68a750cf30e743ce8b588c6330847a48c4d149a28244df82a70f521eac15481af090e19ec2c08139016233cc4648d371d6a2c2a294c2ef0a8e3b245b7863113e614a2318c54716de10a4764817b0c610b4682b83710d4638dc16890488a533fdc2948de08c7b05ec4ff45df8b060f7c6704125807e1e1c3cb8ba112d604943cf90ec824b00fc3c381250a12404c3c887970f0a18f435987ff0676070468d88390bbd18f601f8ba10fe21afa2e2c0cb1f01155659b8c3d1681140e6f68a2f0b9a101481444d1941229345ac909f104a1efa25ac4b518b513162aa8bbe8973109c34e41ed84ce07b224dc61711c637345b189bf14122abc53a8f8d168e0a0416f88f311fa2fb447b81b517ce226448d896d054e3d244da44918fe62cea22ec6b3086111660738b3b0fce2aba07ac0f5092110de1ac8bda885f160c7c64391965a174c15f433181ce2b820fecae515a639ec56c41df88c2407a073c7e507223a3c3c981df06621f940738a710f2225cc35c86ad109e2c145748b01160e2a143288abb050621347828b031c4e2bfa0efc33107220bb43f28bd90f2225cc4278cb903fa0cfc0ef87b91a3618f46158fed01e62f021c8c7e506623c143c88ad712e61ab456e878d07210ffe14188668723213c4b986ad14e20e4456a840f15ce1e3c84c82cd15bd0ff620789d319d10e464b986b915a10cc6198839112e6213c35c89fb14dd0e4619880e715a50cc619880e714e21e444b986b90d5a213c8738503160a2ba45808a6715422bfc328840f1a0a24cc49c88810bd62c0c3c9878f1ede33ac21b433181ce25cc35687e5160e3a3c45080e712e61ab458386b913f6213c50b41fd8fca25cc35c884f07f907c61ac8e1a81cf07f407381f112e61ae44fd87e521ce064417b84590ab21dec7b28179200d0c9e6658a8283fb07c43f28e9d12e6039c3c687930f1e1ab4427909909e229c40fe8ceb119224cc7df897912021e4435c8e411a3233e419886790c5e2a3a0fec78d12e61ab407381f114e21ae442787e50f260bcc3c7833f03be42643dc82b50b02313c058863d09f223cc5db88631f7e0a2487385c481cf07c43f28bd901ce07f407d8cb883fb1f9c3c787930fca1e342788a710f2225cc35c86ad109e3ec425c842f01ce1f9c4b986ad109e1e3c84c879303e21f945ec82ed0f1a13c453887910d72390425c818b01ee311416a82d706a60e440e58d970f8e1ee44628c8f12f6160462b8fd511ee35445a140e78fce25cc356884f0f1e42643c981f10fca2f64176878d09e229c43c886b91fde1ecc0738343067e1ed487381fd1c8212e42688327039607a400c83ff0936117421784c5118a1b0c5468ac305062532462caf315722a0c349899712651b0e62b85831aa2392c2b644c595de2c946408b370e2e2c52217ce41213213c40538fcf0d863ccc62b89970b06240472e432785a60b5c1c78d951189039e3f2897303e20bb43d98fef0fce13c43c887b907620edc1b887650ea60034073814d0b8612343f381f105da1f945ec878d0f2225cc35c86ad21ce03cc3058fbd098a006421740e783e20bb43f283b106a625cc3d987b90b021f9c3c787930f1a13c453887910d7227ec356884f1972439c0808e410972034407383271e6742640538fcf0d8642441ef828318bd1ece3d98f328c7b18f47b24dd38b720d0a462c0d101ee0ed41a98d97064f1f1c7f58c8e83fb374c00641f18f1a25cc35c8ad10f222b5c0f881fd0f2625cc35687e51ad60c9c4624f6f8fca39ce2ac8c3e918b2a7456e8ae715aa2adc14486510bc64462193c9730d5a1f940f88d6b03fa1e4c5388791057a213472083271ce6160c4f28a29118a2b52739cb37162a194420782cd1ce507f64278ada83e31f940fe8f0503fa29c43c889730d5a213c3f28c5703e22b9a62bcb27162629ac5948a8907be06d45f0884d124a39047e941f18f2607c2462c3df09ee23cc4468f3b10e62f9c0148055013a057480141f192e61ab40fe8a71109e1f9456a85e3109a315c56e8ce9120a24dc46d8901188e103c1ef86511ede31a42208bb503e22312538c79114e211247dd84e121ce2b5a7ddca7115a629c43c884490fca3a727d8c7e51e0934866908b009ef32ca42708b069b732c9c2708b049aff29ac2708a669857017402c85c3068129c63f28e0b14e12d7e58c8db9163529c64b986b913f6213c2818a6f9142285e01381fc91431f946b581fc8a071f9474743fd85e6313c19f82b50a060ff2198c1fd0fca3a3c4b986ad0f1a0a0419886b9109e1e4c3c790991a3210dc41d893312f22e3c7df86790c5e2bcc5388cf1160d))) (q (ReplayFast.packedGroup 6 0x184c311cf7513f624f2309cb650aee154c22c8b1d1c16175c07282ef18ca00045644459852a0bbc70580a10a26184c5b28ae10fea427c22c90928c270bbc2a986128aef154c17785770c27344457045778aa60bbc3c386230cfa190c54980a10026184c58e8577165a139c5b285e3148e2b243ce909c8c87032c3624623802602842a982ef0d7e1e1a309c0e50a21175e82e8ec88937004c05086bf08db0bdc1a3c5530f0d015e2c38f8a802702845708057165a1e5c01f8d6500262abc2b4879f21dd004e5708057165a028401f82f712d62d1c6b28a9316a2156c0098a7505270a0432882df1dd5004e02b8b2d014200fc6b28a9305022b8417b80a100ae2cb401f896b168e1e5c5b2843316a229345048a7512f224cc44e886f03ae0b7c24d81d50026059474b405795c20bdc2ad80a116a228241498aaf068e0a046888b6500ae29d42368e9d05be2d1c58e8651036a139c3bc88c90f12226480b84d080af2b8402b8049168d015e57087e916c61fd459d8587068e0bdc2ad80a116a20a4c5578d1116ca0a045268a09137e194453a82df036a19ec190832309a2311c6108c4d1192331c02b891714e513460eb886f113a24cc4bc81f902ca075400988868937075c16f8c28868f2b8417b855b1a222d945498293155e157c0508b5112ca3e445a38b3b0ca2174c1c883470f3a2b221a3c28906b20b6440584e1163a2454585429395c20bdc2ad80a113a22d1c2268347152619ac79b8b3b05262c7407280711d2a3ef41c98ca6889b0bdc688434781420a542ad8ae105ee2d941a38b1d0bc61134877845986ce0b4c0e5879d21351136050855b15c2274414a8347163a2d9453a82f717f22d8c5a38b51149a28244df87f510e20644585844d15920d9c06e82d3076a0cac81c444d8b1a178c27381b50ca20a0c4cb83ff0ef2218c4998883113224940ea8c1d0ade35f441b822902262dfa1a3c2f701ca319479b90ee866b15bc2b6812d077a2df20c9c0e505de2dbc0c9844d1121028622c86c309a22cec19a85d70c261ffc17b80a0866b126c36184d1213e2cec1a38bed123623cc47b845916ca2c745048b0b21b60cd44398e4f17ce36ec2ca8c6110fa30dc30f8163148513468538458868f11642688a93196e0bd41a3855913f61f9c6c786431f850d1e26884590d86126c58e8b3b0bae2c2c1a38b470c262d8c3ff87b31d3d184e7d28458868f0d1c24d84d11676175c5858a93196e2bdc58e83df0c263524596879123150d1e24d84d11676175c86d8b0b152632dc57b82f508b22c7460a8b4713f60f7c6a484fb231602c43f48f81068e0ad22ebca9305ea32dc24d8b1d0aa6359460a89fb165a2d1c149802689a3116457082f70fd21fd43f380a18aa630545a389c915ee27ec3618b6516c60a548498a750f0e126c84f8b3b163a1a2c5268a09137e028433c84d1123a246c48c8713125230845f3806700d20e7402b8f491c22208c69344d1982a2d1c24d86c3213e2cec5b28b1d0d16188c30f85d702fe1342389c1b5123a246c48c8929124e30845f38f770ce6015c7a48e110f56318443e87730cae33cc4de88c08cf32cec5b185810b0e2cb4389850889a3126c08480d10f3e2602050c553182a2d1c53a81b5139227ec5b186c316ca291c14a90930936427c59d8b1d149a28244df8679123625e4435817f02b60284085828105be02c4155879d112625b426846798d862d9453a8553182a2d1c14a9093188e19e2435c3d120c6187a394c0670e51175e5268a09137e24044938c47184224744bd8dbb073a3d24693887d19e6175c4a5872980d21ca23f3c45915c21fa45b1849b0fea2cec58e8b0b1d3e1ecc5a383df172a2bda3d9c4590fd21fd48c58b0b09361b0c84f8b3b16c62c7402486a90592240448d8bb083270b540848107200a03240c944598d862d9424d8b1d149a26fc3f382bd05de382c7f18e6716162d1c57b83df08b22d8c3d98a93109e213459d484f8bb2165474f88f317da23dc5f3891b12da1f0c43e86230f56394c46047b38d8611645b187e705de3f8c5a38e6715ee382c58583df09362c745b28a09137e314c2ac8b3b2316427c74f829311e62fb447b8b2d17ce246c4b68dbb0f3e129456444598fce0bbc7f18b47057a126c58e84590f660a4c4ef47b38fce0bbc7338fe309360af422c8b4715ee382c58583df21b62a4c3c98ac905061e3c3d947e7955e1f9c570482596b2139c32987888fcf1b0c5b2849b163a0bdc7478fe31616436c5a387e71cce2bdc1ef88250ab23e445498a7513f60b7c7be80b1133120965b18b0b14122cec8c58e9f002317644798bed11ee2f9c61b891b1b76377c43e80108fcf0bdc7f18b4709363a3c86d8b0b1d0a2fe457b855907be2cec3c9878f15920a243d947e597e639523d9cb590f22194c5308b2c8d871b0c3c68b628f130a040da8f248d871b0c3bdcfa115c11b0e3618797165a126c59d858715c20bdc0298fe316162d1c3ca8b591aaa25b447b86130f123e323a2cb0b165a2d8c59d8587149a28244df8bed000a1d1224dc63109361b0c3d98b630ef629d43548b470c62126c2948aaf0a8e30fc3ca8a9316b20b7c0da839d125e22645dd879915911ece318878d09351dee2a387810c62126c361c7dd15c118c635884b48937151c24d8c3f13f61a747d286308d3b0bd42a38fc3139e) (q (ReplayFast.packedGroup 6 0x9dc3b443a585160e922d1c52f0a56038c71b40df884e10a406f42cd859a2cd2229c6ed0dca297a016c02d1b951106817838f08a50b363728b3884a7155c7d342178bda3f9a079cb1b0dca2c5a016c2cd005a25ac16e90fd134a1fcc0998e9d12e642640798cc5004e25d401f86bd0b1a39cc099803f089205c414486f30652168c6af89fd14822c5c5a18bed04a505c62248c5f10ce0f7c44088dc81e71fcc0999133109a382c0058171042e11040798cd90f420dcc79c444182e231c43d042178ec6085a166c96b05ba43f46e587f31d3600b44b590fd046223646e587f305ba3d544ba89a512e63a7484c803f0d7a11242c68d45168a2c5c5a1840f08820b342ac844d18e925d658486e5160925ce57a86e515e1110684c844111e623e44398b8f19e223767378eee8883262427b8f09178e022c05a83df07a62d144fe8a41162e39bc3768827101219845a181d107f907be3f98e9a805b25ac16e90fd1c7a2d2c0168a971b9e372c4d287f315f63d545878215176a24b45c78bfb1d3a2c3c12784fb053620ea016ca7912d60b7487e802d1b96269401387f302662c3c6b581ee805b2d2c4b582dd21fa00b46e541f586de0dc400641f3a0b245e20f7cb5515f62c842078b4b042a07d463581ef03e631244f541f5926624e462388dd17c207d4220402d934a1fcc0998afb1ad6382c5aa802d12c925ae4ed8ae492cb2c3c6b58e73164217944718b88929b2d0c84c90fd0fb21fc463a9091166a05b448bc9d7162d202e6b58e731636202c59c48d991b22a3248ac7f7205e0ec41d7818f04f2017a476cec50fa9134e35784d30ecd20e639986a71d261f847fa825b12ad05c61948c2305ca0d9c63282d3002e0c4c13081a5046620e200bc01702e2005200bc0ad02e2005a472c535085214aa43dc18910f523161ab905b1d89168664387250b41221e3928be289570bb4255477395921bce55b86f31b861dca379c55b0ee62ae42ac8547157a1bcc5618ab70fe63b72379cac101ce2b343b986ad110e2aec1ef8e9f11ee25b401b80e7159a1bcc3b98387230d23062a58bbe8de71bcc55d88878aa62b243b986ad110e1e023f4c1a103851bce27887e90c2e1bcc8b847e98ee61fa43568ac88fd32b042ac87e90f011f9e3f889b0873f151c1cf4773956e1f9c3b948a18d662ef2443c7f3156d21ae288850c9027173c40985ea8ee72b243b98fff156d208e202852b0b9a37b23f4c7f115911dce01f877315762b143f48ab68ee7208c3b98ab690b3156c757482395922b0c01f8abf1576039c566858d157213845628ce30dca1e54563480b8b9e2e223f4cabf15860bdc567877315721fa455e854715921fcc3c247e98bc62e242c686f315991f9e17b8ac90f671acc5e54701835e1c047a3477d83220bac1da477b925a2fec6a444cd87c623b42664773934a2b223a2c15b030100165f6800513111c4e14380b305551c063b98777198d1bce0738ac88d8b14dc7a943a985122024402883306aa0ea2361c4210a7a3c2a08dc039023602ba34ec54d0a163d2c05f467b886a13da33cc65107f90cd60108334873f14a41cf412780423e1208fc6590de501ce08f80728237046c0394121824201ca074c0e900e502ee05d8072817f02fc03940bd817a01ca055c0ab00e5024e0498072802f005c0934015802a049a076c01501d90cce1998ad68c4703242db8c9e8bcb2cc459f85cf164117863fa89a088171e5420586f70f3a43ca2ebcad709c22b4a2bdc0b101a2041a2bbc7dd17b1132635b857a88cf03242a9810288171c0c38086f707da2b821edd081160d0e4677980c105690b0619f90b2814312641d883af029208ec02f40698a26185c2e785d7213d004e0508013024a0b042a38559163a2cec53a8b5116162bdc01f8b2d0b06103c205890117da35241ed83d3124e247448289371172173c26e84e1149a28244df8f3b0ada3f6c09680971002202442c88e500d20e44233815f02ba044c3638ac90f322f42034c0690992060430e43919172138479d856d1fb6025c404871111ca20cc34b871f08cd0b061c88fa507221e1417b833084a71dd420784e1120224cc88085e10a3e324c34a85e5013e0b04129897487230e443bd812500262bdc2bb8b1d01422d4401f8b2d167617ac3a289008aef0e447268ae0873f039417789fb192a05b486f439196c60284092803f165a2c2c0098af716a22b8417b83910aee2c7474e89fb073d184e4fd8f7c87232abc5708b650142049401f8b2d16162d8c2c684e100262bdc5a88a4d141226fc2bb8b1d07222b241ac90f31f262cec2e987c312f625e447b86128aef2d942c68a4d141226fc20785e31bb61374002890087232d940508125007e15dc1c84613800a13e22bbc7f51d390e461c88b3a8937103c273865912aa29fa1c8c79d0721116620784e7059b19641664125824a3a3c5704125893615dc05084590aa6184c3be8623024a21c4570412596ca424c59d879d024a0e42311c05315c1184e2a98ae105ee1e1a24dc49b15c1175e3cb8b2c8aef004c22c802781960bd44fd844f0aee175c01383f91b7a378c15b45d78d3a35aa2bbcfa305ea154c6c7816b1b1a41b407644598aa615dc22c8b6d152511662bb8e0b05de154c0098459163a3b242eb89f70c26344431146138aee154c22c8b1d13ee382c2eb8ec90026) (ReplayFast.packedGroup 6 0x1adc607408d95ce02344d28b648c071c5474441938f363902046ca7b03262ad404680270c062a6222ac1bd00bd023657387ff15fa11545a08b650fe602344a341938ffe11540c98ae716ca1fcc5918afd1682039c6188b6b1c6a23cc439808d16ae00fc75b494781ce2dac5888b2314b2272c50a8b57007e2ccc2f581711201064e4fd8455068e262c2278b650d66064c3ce89469317262c705486181961c3a301c2df15ce180c5b247ff95ce262c74e445588aa2d943f88e8088ab2d943f8855918aa280c54c803f10c22d945ab85590fe2115453d88a1169a2ab40da865117c2249442687ff1569280e5018f9315cd280e5b287f10ab2314c58880e716d600fc599858d10c2115457e8b571646103c6ee86b3155a356c5014a498d0e14240d485810039284e3e48932934306246ff44559e8639f44d042399aee0bdc0c883b5076241f411c805f029e052c3278f7d08aa27ea507c2811b491ffe140886280932f4c02487fe84ff09fc4c749a98a9e1f321a3c2ef068d242e2708954919b101470145c58a963e420b9c17315ad113e17a8553089e1712412c3df142500ee354868080171e8c29c853f231614e429f8477001600ec4e4470f856e07045d682b48b7f173c2ec890a800702e400188cc868b3b44342868103421d2c6d742b99bae0d146eb81c10572375c0e085bf0e1e141c34347db995a1514210868f0d56038c29584c320c1125e6b483ba8703039c00940f181e20d262ac80ff9142004a07ac26b069103c607f80f501e23e8456e40f19f422a045078a490fb615643c282dd092e20944d480f50f321afc53887970fb61e6456b85590f0a13842738ad50bf2300c295838101e232242868ad294e3194435f80e715ca1dcc431888f13c6298a524c78d0f2a156424b86b90fb61e1416e89a901ea283c84c90fd14ea2a4c3cc81b50ce224bc44c8b8d054d26a63cc8ceb104b1f6c42640f58fb6156407a8bd9177e2b8207ac55901ea2efc55740f581ea15645df8a7481eb20942ac8bbf163a1f6c4d48559177e1e1460185f9173203d2412c559104a2efc54948258f1a1e5450785590f2e2efc87e88251659158e3d785630db1283e7d08ada93b71e5484c41e1827626d403e807903c2342475483c91da126d676a813a92eb0f7c372907717e6284a4b9cb450462340a48bc53f1e6d23662c384e71ea21b54660480ba1322d0c8488af1169a245c59a46f9988e308433787a707a23e72379c1931ffe2a720c9c55305de382c8998ff30d761f643f8909915a22b7456f8ad915ce1c6c4eb819315a91a662fd8b7a859b0b9c6de423193b602663d18dcb01323ffc50740f38a72360a04cc7a31b9602641668973046203ca166c7a31b96269450742318dca1e8c6e5897514e200fc35e858d1016283c3f989b517123c5a04cc9750f46372c538803f0d7a13842c69099141e236404c8c750f321bcc31382831ef5026646c89750f46372c538803f0d7a13842c69099141e1a6416682310df21ae44b98d4501311be64da87a31b9629c401f86bd12ea202c50787f32132326c3718ab70e321c6c3b38a051492131c2c686f9000a246a55bc4e10b1a1efc5e7897b11ee219414f89888d331e8c6e586990dca25d4538803f0d7a163450787f3134a2ada405ca0f0f46372c3f98a71101631d455e8975007e1af42e9858d059a1a6468b86e5156f2adc4b94abd8f46283c7ff8dca85270a040da829309a1202e50787a31b961e64379802d8f461e5c35e8dcb141e1fcc4da8a7100a6269404c897512e61b942c6880b156e00b446c46098c0e182255dc5911c1d26d653889b4957340046fe44b189aa12c255bcb4f07be269417b84e113f63df405884fd11f22e3c4058d2a94ff1e643b94a738f3e1dca538c7a31b96283c53887f313b529c650787a31b963a6c17b89da94df154c62a496b8bfe25aa530c5f70bf60032523c4170019107e39a841e805b00b416649f38e3238a2258c7e10961277e3b48e190e9100b64ef802d12e9277e4ed82950c2e014c0e6402d941e277c35690990d7225cc3d1802d04620c6c1418d590131277e4ed82950c2e07344e9c2f71d4526d65a186e5169d25363f9808c91bb0ba40994699941e026419ac6ad1aed066e43188f3131103ce50783870133066c56d833521221e8c63a82ef13a600fc35e89751686426450789a512e6026430780f2866b0bbc4f9419b8f46372c0cd89de8133274c4b98099141e1e8c07289fb1f7a24f408381451a9e360c4a68d6a83370bdc56d41718b1a001204ccb4321322d1437586ed148227f43d185590a8e154c2ad82cd211603cc4ba803f12e626d426f840f0d7a23740b884dd1202241404c8bed117224dc74f856d066a1b2c0cd869893e7274c4ba87a3007e1af42c68db9168642645a289f30ab2151c2ad8e6f11ba03cc4b989011faa22e450bc6cb0ad927ce2268ada93bf1e8c6e589d3007e36e45a190990462283c66281d713be31d43ec87850ab2151c2ad8e6f01e60ff44b949df96861e8c6628dcb13a600fc6dc86bd213208c44ba8a0f21562b6c3f989a512e6183c6a38b17126635ac25e88c893a7283c7aa87f315b527463cb89cf807e09944e4c79f137b07343b949b58bb239bc3cb8c74936309e480045ed8fee32c47af85ec9303038c832496b86ee413a3b1c7f70bee17ec2f6ccb1001a)))) (q (q (ReplayFast.packedGroup 6 0x1aa4341419981ce293207fc0ff033229420e3ca3d14b245644c385d9001628d20ccc387149903fe526819901fe3b64520416b8f3a0f1207fca1d0f1e29540b581cb037221bc07f879d144906e60da8087010607ea0b5c16b1d3106660b589630332071c0e481a100ba08fc526872b1e561a820cbc6f7032e198a0ccc96302d606643318a4c833305ac33f8a4d032f1cac3cd86e109163fe4774416b94a204e63568a4c8263128c30f41198312190420090fa81b70bc425640b98e2a1c248b2400381b605ac0018b68814b16dc5d3400381b6000c57140678a9a15045c0400381b62834001802301fe22c4610831b10361eac1158487014a02e433b819700ce06d44b086d10006008c610881b06361eac243822b01fe33cc0b58283052a07f446481cd1d6a0b82033cc2110360c6c3d58487000608ac01180ff104e036c506828303320ccc03388c88173000c0118c2110360c6c3d58487045603fc052880d115a210c06d8c4d05060d64020819905c60aa446484f31bc9029606d8b611162313418d87a305060a5417d81290b3604c412b8b3d06160b743fb819106a60932033c0031842206c115831b0f56121c07f8023105621fc4138869101a215c45882830372341c10580a50232019c0af821e81370404082855713f5000e626828306360ab401080ff1162308440d87ab090e04e40018665013602e4406896110ae210c46486d106120c3c0af80970472046205ccc4d05060c6c1568c210f5604e440d881102d6036c458822311d20c3c0af80970172163408c885511562da41ac843688731fdc3be40b9989a0a0c18d82ad1162308440d8223061e025c47487ab027220440b580db16d20d6405c883f115210de02082e281373134141831b055a30843d58139103603fc45884f3013610dc11188e9061e057c2b28ebe886f026c2798139090e00844224003989a0a0c18d82ad18421eac09c8021000613cc04d80b918420c6c3d5881b090e05ac07f88b1050620f44218851101a3d2411188e9169a0c3c1ae85650231000e1418c21103608c43638c4d06360ab406d8003169108e64c680b88007308418d87ab0272206c243802101fe22c41418f491e8e20344158857108621fc001820b0b1a08e2170c617087108e6610859906361eac40d88b1050613cc05988c90232057c33b8c9104720b82199cc2106361eac2c8881b090e03fc4588283089a0cca10fc21f0ced0cce0cc88c882d705ac06d8b6083fb03fc610831b10361eac2c88f1d090e03fc458831b05060ccc22688c882d7308440d86e302d6175c363823106361eac2c084ab0f2e036c626828319a607f43ef82dd032237f41b18ec483fb2eec15481a901623a4c7b981fc82d705ac610831b0f56206c243879701fe0a0c4cd89e515ae2324199879515bd0cce33086ed086d05ae610831b0f56160425587df0f2e22c43d1828306662b5c273856515aa0c2c2fc8535180a0d4c7dc864912b613540b58f5c8cd3194458b45018e763b1439c8501001907f60fe8b2e8c7b28344e18b748c4f25ac2f645018d0e1a0c3ef8189091e1e5c3a9875110f6192c32685011ba9175e06d879516b507f658f81fd16a5090e17583731a6a1f5439c824289571e5c06d8c21063638ec3d54437916236fc3688436889b15945eb81971d0d10de28d830e87b70c6c1f241fd89ce255206dc1fd01b630841ed881a833308ac828819887cb1ebc1edc795046107f60fe808c81b707f454c80da876b2f0c31e40db863607f41da80db01e21e8c47f855311c5036e61087a30ab2036a1dacc4d18420ed43c382dd10361f4c5dd43b59e2207f4226808c83fb004c0fe8001076a0f6c1388ada87b700040fe83b50fe2152c6268a6313c60b7c3358a9c876b00040fe87f11d1d09c62a588a08473019c08c41fd984208e401f81fd04e20ed41ed898516761fcc76e8b3487b708e4610866504e20c6c3d18876876b09c40fe823918420c6c3d183b50cca21da1dacc210636206c371803f189a2c1435486830352204416e8de71fc509c60fe823904e200fa0fec23918421e8c14a82fb03fa00fc6728ae0847330843d182390666189a11ccc21076a08e4138cd770d5a004a11ccc21047209c45938ad7076a39946bb43b58f46238c3134271847209c45698b0516161acc6188aa1086e35dc581427198420c6c4c6423998420c6c3d18239136e2c1c5008b2907b63de43d786e50dde1bc407f88b1189a0c6c14189971e8e1954334851b041635f443c42398f760c6c14186511192175c11c8b011afe313462381b504e20ab211ccc2109c22c2c31387f3089222c418d87a305060a5417d88e30aca002c1858353047103fe51480ff146229447ff8a4c81ff308431384f1189a16542c68a3d1472294401f83b5016215641f280ff14810f962ac8c4d1432278c16e82df145228847be8d2509550ed6278803f00ca018c03080470086011418d828305520ab416e8559182a297c0da8a18833319a40cc426384ee1fdc0c884ad076a013c13143bf877e15b44c784791466129c1f188cb07c92ab60388b971d292a663cb808c94f71aac7db4a758cae0a3c43140db81b61eac5b54a71a046460c16a49c183ea27020a5c23d0296017a501c6ef1f9a08a24e5c79d229d262e3ce89bc925724ac7e849479c1a2bfa22dcd4907a2186c22d898e8fff) (q (ReplayFast.packedGroup 6 0xea20efc00b0012077a268c00909a12156004800b118500460048010909f002c42740058012002c0024845801600244ac462d8016002431641b1801600240d8440d8012002c206419d8012002c0ce41278012002c093483f8012002c612483d8012002c7bf483380163eca14ec00b00120a7218bc00b00120c5a417c00b1e3920ae0058e7e904f00246c0481b8012358240bc00b001239c2408c00b1179203e00580091add0d96005800906c9112e005800908950d56005800906a9146e004800b0a350b16004800b058920360058e049013002c80c480780162e4a402c00900163372400c009001639223ebc00900163a323e9c00917ad04d600481348f9b002400589c48f5b00240058a52844f002c00482268e5f002c004895e8e23002c69446c38016293a34bc00913591a160048eb48cff002400588e68c4b002c0048eaa8c0f002452144a5801212922ebc009100916fe00488088b470024400459b8012002c5b945658012002c41945238016002441745218012002c407406b8012002c03544e98016203226ec00b10550136005804c898f002c41344b58016201a255c00b19e5128e0048e688917002c38844698012002c66d445395b216fc56a444d842e1eb47294443881e137221fcfd916962c3c71e82150ce510de370848d1e55102e35786c287cf40047b94363955e039c5594357954a2aa455385df153d0cce8aa8aca85c32b6c7ec8ade85972da45658b5316922ac432882d8849b06442a2824d1f4d095e3f0836281df03bc15a4253817a0ad2126c4d906ae098c53042398322094a004c0091419087e69f864c83ef17dc47241c987ce1ee413c8dd6838f09e42dd4199882e04e66589042806b0eb4019c49307d900be21085450b4500260048a0113ca0bdc0f78a08801300244f88a0d005e00cc01a81990cb2194450289fd081604e434b871914121acc5ff878104be01b43ff8c170d021a0c87189630dc106664708139801227c4506802f027235ac4ec41399276229409c89dd118e0b7c4ea4139941a00bc0048f0513e1048e3038468805f00bc50640318a6e325a017c9e50fe62822003c12f000d002609189f509ce0024019802f0062260c01a8a0d027228440cc85231202241461088b911b624dc63486950d2e27f432c8719140a102c34083d1141206e44fc87f10ece131c26c843f13d106e600585871be61eac2b6856f045a11ec09789608333178c2e7808d01e227e209cca0d01ce2822091ca0d00121a2c0918a090e5e00fa091c797142a00cc01a8123120a24dc620879b1409048e3cb8a1513f2176401880350a4100263458033006200d4506813913fa194463489331272311c440812313da06644fa87970012285461989f90bb214820ccca0d14121ae44f48035006604e44fe8c691272220401884e70bd6148c4fc85e301e2023209cca0d0d662822091c5131b5503fe2b782ff0f8503ce357825c8113228c5454087965a039c597408598de2c82041c68507922e92037c8e316421794587821504fd01962ce8e5e8017002c50c40638e0a0d0c68540618b663cfa005c00b14a1011e19f90d2808b0b941218ec503223fba005c00b0331010e2a98edf127a05bc6d8400b949a28a43f9806f134a002c74e8f4c80170184031804500ca010c0238a290016287446b88df00062064512808314420bb4618836705a6297c0e581b881070184031804500ca010c023806f147e021c04182df1cc1002e51489a500da0184031804500ca010c023806f147e297c32880891442075c51487f3145a02147c980f3189e28f4518803f001628e43ca82310bbd022651487f30f460184031804500ca010c023806f147e2f7c61891330d72297c516865101120d9c1b98a59001628d44898085081e23540e588731782380c0688a390a421734165400b85e61e8c7c980f3001628f4518803f130e28e4028c4e100a102260308063008a0194021804700de28fc6188a5f0ca21fcc5ef86b9145a3ce40e59179010b28d4489840f102e2352037ca5101fe0114023806100c60194021806f14be07240d48085008a01940238063008601844dd8f1f024621ba042c13905ba0114023806100c60194021806f14be07240d480ff13761e0c0428a3d011221bc43a8c47123e45647ec8a550f221f5c51c85d314b102260e481a9010e020c0fd81cb05ba0114023806100c60194021806f14be07240d480ff1376020c04486a3080a071c22189771459071e46b8123988e3f640cc406f80de2932042c7f5145101be528806f066a28a2037ca5103ee07240d4808500de071c09141f785ba3f8c3f98a288247048c3548087010607dc0e5813b0a8e087a0e3c0e714aa21d448f81c7043f370c514408581ce29540438083010a02243dd80f10e6637042748a3d1b5e0b742c381cb04721892037c21f149a01bc528423fa0e2070a037c6ab098a039c4d48eb1147a2954518806f096a28d211ccd7303ed087e5268421146a106c35581c914a213140738123147a29544d48a3100de1a7c76681a10cfe3ed472181c280df165426f87190e6601bc52c420b8aa21f320e4ca51039206660cc8a5483fb1ab43f98da8839304e407f804500ca011c031804300c226ec0e48a29041628f40fe846d1461082e51481391aed07f62ca8cc3130d0726032806300c2011c02186e308a6) (ReplayFast.packedGroup 6 0x41c1278037088a2c3c10a8afb16960ddc5b58b21010a021c4718b8904fe2d542028ca8810f2bec2228b0f00de0bbc1bb824f010e00dc10a8b6b0ab21fc40a2878b0d5a27aa0a2c4e1124a15ec4964107888a2c3c01b8e3d06ee093c0438afb03e22d545b590f10c1e2c844fd806f0bb22b34177854701ca358c49e8fbd020e0e7c0a28b6313d2353a0f8c06f03e210fc2948b20887f2bec2228b0f00de0bbc01b8b4b14f227ec71e8b5d06ee093c04384e1042a2dac54b8dcf1a8a10fc4718925125a15642bdc87317f601542bd84fa8bb30ddc12782fb0f41093e0378445006e2d2c01f879f0ee6176454b82831b9e1e6c294824f0bc907c60f8806e8bb301bc222803f03e323745b1406f888a0ddc037803f0bb201bc3cf877303e215641bb81cc80df07c42ac83770a8e428c222824f164200dc5a58afb15662c3c471806f171210145aa8b6304ca1ab454b8dcf1dd20a042f241f183e22b922f2cb4b16ba38f475e843e83e307c417b8b630fe61ab43c542258fe2004a0f8ca79088a2c3c1bb803f010e138401b8b4b16aa19445b58ab3042a075c2f28a97044a0b7c0f845e5806e0bd461f87870ff21afa2ecc26516c502061a980808a4b22ec475446f897e0b5c0bd8a1a888b2b942228e8e806f2b94763803716c5108e00989a515c90ffe38a8da6872b343c009437798360dda130c2611dd90dde1ca83770ab61e021cac89706ef03c43cb802d15f62d8c1bb85e51642139c3ca87990ee629e41ca86b30d5a2d2c71e8b55225219e444081cb03ae0ffc5598a9701222b920a0c42502810e565b187d90f060bdc572437786ee2b921bdc7d90e6631543ea852519690dde5b187d91d39064e3838e468113017c817814d056901a603485d901121eec4e88e408113114c3f985d90326108c2e6808d19ea1e5c1bb879908ee0e543b9865906f601b4618808919d6307a1bdc5d9011a1e5c72c84530326108c2378477005a33d43d18e6f118e25b449488f7073a3f6404481a905e62f3415b86b901620dea2ecc4531ffe01a20c9c795011a1eec0c945cf87be2fd478a45c5816602d443a457d8a460fda1cacb37072a2c62237ca6d072a29a2211cb3916360e562ec85cf011a1e5c0164377a09e0dd41bb800d0d5a32d465581ef18a20e5462e4335884611ba016cb2d005a2b5a0c1c9e317d60e72016c0871c9a276459389a515da021c0298b0107be03c407388e314d600b454481b5162636143288b290d5a274a016c0e71662021c3ec80f113b22c9c1c38b2915ae304c35c8aed00a635ac3cc8b0111c62c4c3b98d030f2a00b2043cad7165a184c4d58b2513b22c9c2e28b01010e2a247c982f3121e29142248b290afa2bb2043cb2d13562c9404383351651021e0c18773010e2cc418d8a6b13b22c9c4d58b25011a26848938aa48b8b021c5988b2d03061dcc4d58b25011a29ac4ec8b27118217142b48b2915122a9418d89a08c2726ac5928ad7232626ac5928ad714d627645938a89036a2cb43098895171e276459388711aee269458086ad15da3c845944613810e2cc459681830ee60a0c53589d9164e06d456b831513562c945dd82ad05ba02c44ce861293d31fc473949a1836a0a0416f82a71a5a313437884d08d7b43ec26a84d7134200320c1c79d010e26ac59289d90d7a27a45448ad705e60ca42e28f93056a291422480b1030527a65958ad713b22c9c0438b3114d626ac5928b2d073a24945db808d066a2ca46d68d15154a072c176901c93572b5c4488b011ffe2cb2448c087165a26ac589861709e2112459888e3011a224455289d9164e2b5c00889a51b8e3a7a4d5cad70a4e2cb2448c61709e222444d5438d8a8e0e32448c54705de19ac4488b2d0d721fcc1cf49ab857a185c5898e4113d22bb404389d9164e0f7c2788617011a26ac59888e31712213c5968b2904ca2a2222dc8f7124e116a4f4cb2d0d72312c56b49e590121eaa4eecffd0f8127664ec8ad70fe62cb24eccad7165a1acc765460d80fa01e430649d5830e3a8408141c9986a07224e6ccfd0d05065e35381968d370f14370869b1399271645c8900936f0d0c72d41c98e0a1fb451b86a70686018c0e446c58d6a1b124d6c207040a077a034c069167526a602688ce930f152c3f88c52930b03a47de45119f0e14424c1c6b3002525de2a982f510c1113e4fd844e92c318447b8495f80fa1ce47e348eb8a4623aa4acc07d00f23422034c0691639244e18e817085630ac428748ff8a1e0fe481748e98412146a167c2cf015d239e02c8efd046e2e9a387c0cb05ce14ec38748e59cee4352241c37d0905238606680c491bf072c04848db81a21b5a46acca3196236cc00648cb81920542463c2310f4d230e25187c2917b1f846cc45378666218a286c7a71af20fde37686eb0955077659e8b1f212a173c3cb8b2e81530fdc2e68b3d16ce14dc36281dd0a5627dc286852d14f6171c20c8b2f093202a42e9868716d206fc3cc8a951596292407288aa915b287c0ef45758aea15c43e98589098d22ae53b903f1561228e748852c90ff06fc783445b923e116a43cca8709ce2a2243bcdf9160d19a63348b18906724344b6897b0ade15b4503883290eb168c255486995ee039c57d463d8a4612aa005c00b0c79215e005896082e3002c73a40098012002c0b8429380120a4a1d4c0090016))) (q (ReplayFast.packedGroup 6 0x22344b6856f0f321dcc1f2830113b6218a0adc2ef00261f64780415582b60554002415b800a1f6433541558aee2b8207fc483001a00ac07581e90a66006421640a3800a3c14028c7d9002500160098085057a085404684f10b2a00146258c310d5a00fc01684e10ba601440e68773014e259c1bb4051842a02342788013010a001462586ad007e00b42e984e10d721fcc61882ed0f461654028861f02fe3fbc07f89a71e720d4c3e1897b12f201bc47b8c2111721f2427b87a70f5615b448484790cce08b405140ff842a02342788013010a312c356803f005a174c35c87f305da1e8c68d82b71ad60c54058898d1f0625b2002c013042a13c400289cf112100164cd8215011a165427085d3000a0bec07f8be7111a1f0c3df887d1c0e15b42b784a9022a0c142cd88630daa0f1c402865d0bad03fe04282150b2a23cc4b387ab230e0c5407f4005842a02342e984e1010a0af42ca80a711e6259c3d58315000a2a0407fc2e91721001610a8595011a259c3d387ab045a246447985d309c2266c00980851c220bbc35d8ad10116001430f897902b605c2053cbe7111a1f0c3df887d0ada15bc0af84a910a902162788215010a05544484085814e08542ca84e1010a03fc3548fdc81ff08542ca808d010a25e461087a70ba6138445c856d08f61eac116856f025e25fc48f897b1aba029c33280ff034a00941de804d119e0f8c6e48b51145e06e20d2c08512f623dc10a84e1215103fe042897b11ee25e427080a7042a165427b86b30b2a30846504085842a02342e984e1014e165407f808509ee0f440d2827d226a0bdc3d941a5811a272c84441358fe62bda042c215010a029c07f808d0ba6138427885950d521efc38c8eb10d3e101404181a1026a1b8c6d1803a826b02342e9887d0f7e1f0c27085951be63d446db896d12ce12a4446856f02be166c4298135140e13e404b812d022d04d638c868b011a174c27084f113262a7c55184b909ee2abc402809307a6099436a85d71eae29f207fc08d0ba613842ca88f311ee22344b687a70f5608b42b7812f0ada11ec3e187bf10fa03fc0af86cb09521dcc3ce89ba814f021410a808d0b2a0b1c01684e10ba604d40538993153e2aa4555839b0ca2295c47988f71b76303437786f117ce223425a87c310fa15bc0af859a814f085404685d309c21654053897b12f223dc61088b90f4e231c3d5856d0ade11ec363812f045a028c6a8899f15e6137432888bf10ca0b641408324814f085404685d30b2a281c3b980a711ee25b41bb40a7811a08542e98a070ee61efc2ca879d014e35448554135842a0234163802d0ba6138409a80850b2a1a2c1ca8013034a25b44b388f717ce22342b6898b04620e6c7048a0700ae1f0c43e880509521b542b28865191621121cdca9f1aa22aa20d2c7f30d5a1e9c46386e30e563a643b3825b0912079c0d286e0872b0234278829504ca174c2708595085e26fc55788f710650b1e2788155807e27241328012826b08542788085026a22443cf8773007e2b8413281cc826b0b1c046859509c2174c56d8ad11aa223cc5f688f7111a246c4b6856f0c3e1e9c3d58155045a21f44cd8134858f16544bc8c21072a0b1c016439589e21eac01f879f230a099457042c78b2a02344bc8c21118e1b1c3d587a7045a22e44bd88f709c2174c2b6856f08f604bc6c580a39366215a042c215011a13c4163803f005a174c1cf8085072a028c7108ad519922b72051c395010a0854163808d09e200fc01685d309c210cc2ca8773073625b44b3897117ce223448f87bf0f8621f456d856d0ade2b74254815f0ca2166c43288530146045c025812b0a4a18821cdc085042a16541bb4395934a004a042c215058e004c35c808d09e200fc01687a30b8202141ca87f30f660e6c4bd897911ee2f1c004439b8ba613842ca87bf0e323bdc13c83ab07420eb402f839b0dc637cc7b18967016222346ba815087370e6c3b34085873e085416380130d720234278803f005a174c2ca855b07ba389456a808507810e7e10a82c700261ae404684f1007e00b42e985950a860e7c3328395103a38941e085d309c225e461088b9153a2b744cd8a81141e06e21e0c79d22690e7e16380130d720234278803f005a269440e8add15b619442708a81070226344b6886505022a721c0c65106422a74531828105be06d446484d086ef1e7446342c7802626943588215011a13c42ca82c7002609941bb806915aa389426f82c90f3e3f74480802d0f7e37d46ed43778d621ffc210868f19f61a8c3a5855c858f18c43588433042a01a4570868b011a13c42ca826515aa2b6c71284df0f3e00b40438ddb1e06101440a8ee90462231c7a88a811ec625b40598f590781093e7ca8978842b2cec10a89a515b1085656c82f7042a1ecc59d4215849e2bbc59a8215058e2cea10ac4f1007e2cdc23b8214858f253456c424f95b2149c59d4215962a01a45c441f1863e18920b6c5d318b2281a0a2c793006d041e1c08037884600da043c901124e2fb44bd8d4909f20f6441f408592f6116c4bf406f92f222e44bd88f70b1e13e4096856e806f2d8c037808513f6093c57d8445161e00dc5a5837704ca2d544b287f30fe22cfc471816d058e2e24590408580de0bbc01b8b4b13f6373c5b180850a8e039474a8b6f1d920b5c8028d90810b) (q (ReplayFast.packedGroup 6 0x8c482289790f7e424456f802d0b0e02346aa896717ce37b456e4347a13208c459a8b39044a2cda053c02d08a608c404682bd085e259c5f387bf014e1552024c79d0f46108c21483e5068e01245a88b590f460f6c1c6843087b702340168b3b0ba642244bd8d5d145e182c1ed443180862a021a3c3e50d660d1a0f7c1ef002510a62148012814f161c56a84e7014d10be6f98ad888531ab41a383e4884710a421183e483d7258c0f5831288530f942b4854b042a10a44508a9312ee0f92214c3e50ad208542148a8d130e2d1a214c6650f3a0f940168423213215a410a8231011a004c4c387e7151e2a447e78a83044a2a1c43c901a844b1be411244238ad2230457044119182004a1f2c79d0f321e4c01b83e5011a0014584879f15a6245c176901d1a42072c58581ef21ad0f9617d879f0f2600dc00283e516161fc442643e5806e00140468947089200b44718b0b000a0af40538ad312ce30c446343df806e001458543dd8f320de21edc4051d9e40a458e43c78ee62b2a1bcc08d16d10b3e231845f10e903f60728ec90a66109c1bc8e9505b6378407e82cf0242388a1e0c2e71ed6252477243bd850e16fa016c02d165d0eee1628b78875728ac74943a98ed218cc3b543a185d629c21cfc7f71c2a26da1b4c4d90d6a1d9a1b0c7f706c20d0c2dc84d70e16192c1d3876c86c31fdc1b48361188a1d846fd436189ae1fdc77189b70eca0d821b4c7f704fa1ee47568c4480eb0da403a43758fee135426b800d205e34d41ba827722cd0e6e5308398872b1bbc25a438783221534030916c870727ec6a941f3955a03940f9917920ae12ec299438194c2419a09bc13710210dee2a88f5286c70d8c54e87f3155d0d8e1b18e8f15390d8e550800506c50dde48e896d12f636ec30d87a70f561294240880886af1b1c32c8c671dea2d4a1a4c7151e310c9e2b586dc864b270c54a831b0f5e25b44b38865115e13b4277830b0cee044c10483a885df242c58642e98a7a0ba206ec19105ce0ca41b383b10fee0372174c4210d5e34cc78d80e90a5d0b863ef82770e9a23b216fc2791bfd0b1e22f858b0ad90a4e17284d709aa07d448a427d9d6616ea138c1910b6a15340308341205a142a113c04315c2085456e800515a6409c04687a315b20a540e687730f3a2b7c68e827112ce2f9c6f7822684e3132446342278f3e26aa021c00515a6154c5708a6300861f6422e878515b60b740da879505c224bc44c89e314fd010e10a808d00021dcc56889fb044e00b43ce821515b2174c56e800515a62b7c31b86590e362a744eb804315a9089e10a808d000229ca112c93312f2140a10acae1042a07842a587f10cd50856078808d15ba07842a58a9d14c60b7c570827115b62684190829283c30014569418591422c2a028c4fd053e1eba002c051000a464c0c241b992563d3a0c2cae100a227a40024171830e03840844155801a13542fb839880a30144002822510990146002805101471fd40514051800a2b84540815500a213c4078808d19ca00fc56e8adb005a1944270858d07021eac568896d07be3e3a0aac3490009028e2ac8e56812b1aa40f04051800a1f9c0094005802600147b680050fb205c402886b317a901460c280a300a201a40028797005a08540dc8155213208c41ab8a7f046213842ca838305122e1432d886310ce103c49288f31102220c5788a65045234e404a8a1f0e5d06e60288005030a1e5c10a859516862bcc4ba8795169d06160b880050fb235aa0b8c005030a39340b84185830a05c40028ae10a8e11720d2c88d1e7506160c28051014600144ed81a50f3234ea0d2c0050f2e00b427082150b2a21944b6879907b61dca0c2c17100a2028c0028797005a138410a8595151e2a3454987d90f32310c675832682e306140518051000a1e5c01684e1042a1654009817115462c5c543866915aa0a0443189a511e63544575417180260614051805100d200143cb802d09c208542ca81a502e206e42f58b89120212f44aa879512e506e6270859515562d0c14083df18be1e54673417182e22bcc4d28adc82e31e5c01684e1037226945318adb153a266c0b841b98f2e00b42708af1153e267c532817185be05c20d2ca8f151a3db45c48a82830b00140c280130d66274c56a4185830a014400280130d66274c56e4185842a01a40028797005a16540d28443004206120d2c00500263db435989d315a106162f58009120105c6140865b0ca206140da88c910761de44318c5f082621bc4808933171e226447983e10bb61c4c2cb822682b70e1c57041558f2a0012028c00502aa014400280130fb21ccc356837b13a61f545e1860d0775055635880f78ab610c40094051800a014405180051da6004c3cc87330d5a25343a7849681470bbc05180051b82004a077c42920d614ca051c155000a0bbc2ad80ef01460c5456883730fba0ec407b8c18814705542ad80ef133e028c5758af300d200143cb802d09c208542ca84f10f46056c3cc8af10ee619440d28901131e10441f2896d12ce3e0c432888d14ea02541418a1f1036271a077c1550ab6028c0348005042a1654278817101de056c7778901034b30841f240ef800a01440b88005062a0bbc3cc87730636056c56d8a8d06e631c407783b082e3028c03480050f2e00b427082150b2a19946a888f311ee) (ReplayFast.packedGroup 6 0xfe0028797005a2c7c27381dd16ce38ec2b6403b800a2d8201bc90312d9005e05d80ae802b256c091873b0019004e00289c315962d6c08a810f059d0016009801700763ea400b803b05e603c421980150ee6028c00980e70fe601b409980371ad600fc0028069005a238c22489a316062c1457f8b0722b619e4480892703960d3461088b9123a25ec0488a1f094a023201dc0130076253400b403b808600fc00b8fff00861e5c01d404381ee041c30b8043150a014c54280171c9a00543b9861700020232029c0150ee60a0c58380f108922bfc72c8ce9120225540018b090f1e00da021c0170086014c1bc40438f76041c30b8042820f03dc0518b03002e124474740a38146005a07bc005020d03c609a80f115d2001443440f1826a04fc07b86b901e104fe00b80150ee604fc35b85e1002601b40e6413f827e005c2828012827f04d409f8363028a051c01b8005029213145854149826a001457f808d002a1dcc00b8b03193a25e40018a8505e604cc585414790b2005a0a2c363002e051442c83de828b04fc01f8449011a00543b980e70fce00dc720800510ee0b6209fc017002a1dcc2a180131b061f9c0e64135802e04d44f08012826b005c09a8e8e827b0d64013413b8006240200bc01715c104ae20784e7170903ee28d80aa80631f5c492401781ce00dc0028ad3002e00c43ec8a6e806300543b980fb0062073200bc031002e03ec021c0151379005e00b9027008603ee17a801301ce1aec01b81e10062113a078c78d07bd03b63cb802c815b1e6c016401781ce005a055c5750b0a15c2053c7910059026636d89ad0db1010e5408043015502562ee8c0c8093044c1864031820e0014569854b15c21fc43c282f515c2041c460803080770234849801580920d8c3ce803b002a029c3c9803700d2025458c8a6903ae2d7c1ee4095815a02543f98793006e001404c8e8f14cd026605680950fe61e4c01b8005007602647478b06813302640248363012a1e4c01b8005015a0a043ce80ed0f3e00b4584849b134a2ba2076c0ad1ffe02560538094815b026401d822701570cc401b40a78132041c002803b042a03c40248363050200543ce88710f3e11246e88b83160e302c5334099814e026401d8add002a2b54078808d00921e741b18a6303ae1e7c01685e304b1029e0518099812a039c01b800501321fcc0538e8f1509029e3f980e7006e005401d879d0f32387419482f31b0601b45e6808d0352335c84c82310d72202c338892508a20d4c07d83b0813302540738037000a2a045698d6515b200ec56e879d15be266c00a8ad5012a039c01b806905f600b40b984e701322b442f588131202308445c90450ade1bac09589e48133039c01b800515a62b6401d8add0f3a2b7c81386b90a9e023438d80571ea608c204ac793009200ec00a803700d21e743cc82be810b068c11940278f1a0de200ac015010a2b6c04280270f3a005400980e7006e08c43cc808d0076426404a822515bd0256042803b15b902162938012804f1e7400a801301ce00dc1188005007601243cc808d21320d8c3cf8b831602268c5848b0714ce2c1402b8d4715a62c0c4998f93053a2a1200ac0150f3e00ec3ce8049010a02540738799004d025604c80151615021600a81070a7e00140c24027806e02340428d2109d5005e0f08036802b005400c83f112ee260c7684015809213240138017012a06f40d3820f002a00ec02481ed062609040534095812a14e402f83f9068e260c3404095802e1e7c0168793006e00ec02487990992005429c805913ee14447d680c913f6142c1f3814912c2042c17b83890626068c04a86e3014f260c3414095807602343ce82272162015c54540179d22005a018c2151501005e29c803b175214bc25f84c90859005629c803b002a02ac056803110d5005609f879f002e00540ba8ba88077012404a815b01da1b8c053813d04161aa401d868307f20fc44b1813b0a72051c18981451be21d0c7c4850a828b029c0ad80ed0dc604f404a86a90d06258c024820b00760fc409d814706261e4c60b879f00e605120a3cf0d070a27fa0a2c539002e02ac5d48c2d0c56142a09dc9cd027625640f3413d81da1e7409e40a781da1e74053813d84620512053c0ed0dc6056c04a820b0d5200ec34183f907e2052c11e81c320420cdc4e680a71a6d03b63cf80130f32039c04a8265041627ec35481ef02b60d4407685391e1a347c06f89b9076a18440b7817508ce07ac5d340ed812a0994354815b00920d44537834507e21e6410589fb0276256413081e712ae27345d3874b1d6210ac03d838901da119c09e814706250d4613280950d5211b2132c1fd0f3a056c00980e7006e09943d3896d12521ab404a846d15be2b6c531839d1501099600980e7006e1ab40f780950b0e11b456c41ef882202520adc15b05e607ba0fec79f0059025604a8099800a051204acad3012a07f45854095812a26945854095812a1e641328b0a812b01241b1879f0892299c3ce8b09150a025458286530f122c2c04c80e7006d0d1e24c83e885db139c414851c824b126424686e080931e7c3cc8048814f053c1a84049828a012417680a70f66049209fc13f028634da092c12507c9029e1f282bd00261e7437940498092108c0468429005a0f9417d879d014e0d1c2e9802d011a))))) (q (q (q (ReplayFast.packedGroup 6 0x240448d897900a63bec215c87d07ae085c41543198eee0124051815b028a0524371842b089210c45bb80e705020a1414381351ac603dc0ee879302461e6401d86ed0b0e0c62224c42b0092028c0fe8431878e089414182eb01ce36f406588fe885710ac218844103fa0f1c112900f0506039a215c7770eea012405186e308560f1c112828305d6039c71c886105721c3c2a88e8901ee0774083803b0d4e02bc22888df07f910ae2c087770092028c0a281490dc62ddc0738281050a0a1c09a8d6301ee07743c981230f3200ec37683199b4e0c6408383f7059e168c2b689c5108d0c1e353830687bf0f44715437d8ba60dda158c3f9056238ca18cc1230eee2aec191896703de223450b41a5834a23ca024c665030a01241bf43079b5a02ba153cd3d026905063f6882c81fb03f407dc2ff0e6e36ca024c665030a05bc37181450dce1ba433281850076050402480fb054d0bfe21783df00190bf60b08d45184e041a153c3790dd2194c0ad82a70d960bf4432890d014e160c2b642fd89c2029a153c15b0292029c10dc4e10b0621946cb890d06b60d74456856c81f703ec0a240ab81a2039405540fb8cca0de4329814705f6089414180e70eee13c40ad81490fda0cfc7e082e5008e1ee40b780a70b0205340778449120201747f682d701a201c4055ce4f01ed01260a08665030a051407881470f260f1c02480ab050603ea055c665028e03c40c281450282012405580fba166039a055c665007606140a387ed0dc605140a080490f7216040788793078e029c0b783790dd21b9c0a480ab063212ac07d87210d9a0df416286251222044c442831081f705243c983c70632131c14a87ed0f72375c13c8581014e05bc0a283790ca6086c07d88b51162250c4bc86df08c218943e3421b814e082417e87d31b2d03ee1e3814501f611845cd89451286220c4be857105fe1f1a07dc149098e12ac1e381450cca189418881150226148c122821b032a1f4c1678b9b1f9615b2055c7ed0dc61ee46eb82790b021e4c1e380a702de0de437486e70ca6056c0a480ab02c206d421582a7112a223c4a188af111a03ec23086d3060d10ae16e83af06a60ffa055c7210d9a0df463e8306809303c43c983c7014e05bc1bc86e90dce056c0a483150f6a0cfc073828301561c843668307116e220c0248160860f0c3c184810f0c4901260da872105061ba4373865306fa16242558625009210ac45940ab850603c41bc86e90dce194c0a483ff06b60d740b081b508560c1c459890d015510ae49488930ce6158415643078506043c18384e903be210c36f894111263cbc15640ab861e1b4c10480aa87ff1f1c6cb897909da22c418588e906110f261128d9a86ff1e4c1e340fb8dbe15b410484ed01f50df639087230d9615c419cc113021e18f2024c6cd00920b120a0c6650f1a0612077c8b901de118c2b640ef9172232479d828f0a35030607380c101de45e2060c78d0f2a039c0a080c082371cfc19c8ef481831b8c0c2803b0e660c3477a86a71b66078c340849307920ce4215800d075a017c060811a867312fc259904f07fd05063c6879506e6120c1be87cb0f9e0dfc0c2803b06723bd4353814081df120c39f874101dd0ffe353849312bd0e9632c871d17c50cc619883fe80d322e41d28955051a0b3c034434d8cc2197c5f688b91a7235241638f3b012e0d32233c7391179099607880f709ce178c0ad85831a9209fc62f88f3080a2f9c7cc826488bb03945b7846f1d91099e038826722f106763ba819c810f178c04341f3803207ca034c77700d100d6355803488b7157c30a44538abe171a228c55f0f41113e2af85c88893157c2e144458abe1702221c55f08e100b68a5802c888316b4016443f8b6200b2218c5af005910be302802c885317d401644278be200b2211c5ef005910462d5802c87d316a401643e78b4e00b21f2c5a500590f7e300802c862f00642138c8285cf0a0c18b408789ce021a0f9c2e703e50f7600c89cc87b71e3428043a180fa35a2037c4e100dd07c618e81f083331abc0cc4393872611021c6c7ed1ff50e2629d8920870b14ec4dc43638dca24d21abc47d09990b1e27082c6804300842e241b18aae115a011c02303610d463f78f64804b009441e434d804a209a1a3c1f50741090e3f08242808b1f7c02243458fc621ea19bc2e50efd0cce39a84d28143013c05043318aa2188a192c54d1bed09d602e8274861b1ccc7fa42f98e063cd217bc5fb13010bd61e48fb485e715fc016415782ae181a177c76b0ece09dc09940179d22005a165c2d305ca0732002c00511150afe002832484cb00141ab4259800a0bba054c005015108ce00288aa83bb00140ee4227800a14da112c0050665002e002800a80cf00140334215800a0b2a107c00518cd07be0028a3a83db00144c841eb800a23420f0c0051e79069e0028ec2830b00146e54173800a3be2061c00501850106002804082df001465e4161800a29da0adc0051679052600289c2828f00145714145800a2d6a09fc00505f104d60028ab0826700143fe4123800a2d9a083c00515f103de0028b1e81e3001458640e7800a2a52057c00516a5028e0028b48813f0014360408d90fa20aa036c79d078d01a62b6857302c23942029ce4509ce027c04e8867110615ba021c005163e2be45868d031691) (q (ReplayFast.packedGroup 6 0x56c07680f10b0603b4270803c810b051409186eb0dda008c1bc80ed002e03c427081470092035c01680af0cb2028c3718107010a1b2c0b08c0b0e2e04d41b680f6810b048c3cc83c702b6041c0768583015e05240b084e10cb2219c41d8c5f11060f441e98e830d0e146c0d4820903a2067a03ec1dd020e04ac07b401780460de4076815b028e0124051878d0246161c0a287e101ae00b40578659029201f42e681dd0baa17443cc80a9078e0584042813503ae005c78986930a461c64366850d07ee1f544b3831f06a62f7200bc15b0246161c4998c21002d021669a846701fd01f6011837901da056c0a3804901461e340918587028a00b405781490dc601f427380f70f320f1c6d38107010a25b44b38d5d111a058407e836d026903f632c81d71e261a4c1d286cb0ae2030e08781130af90216051879901da056c3c681230b0e005e00b80c280fb008c1bc878d0246051406b802d015e196403e8865121901f60a3802306f21e641e380ed02b6161c0a286ed005a02bc32c80d7029215b42b78469143e1b2c0098113032a077c122807d01ce030c4b381ab02c101f6057816103d202446058134802f41b41f8853b20da3f0c24a8453046a050c0df8016805b0124051802306f21b8c03e803b0d4e3a4c18687330d023bd404284b30059021647387e880fb0124051802306f21b8c14a80c100761a9c749830d0e661a040df87d103ce3bd408d8b9d0ed600b62238cd48047012405186e3010a008c073802d037e01f207dc6a71bd61a02016c049010a008c07386e3014600b40e0807d9d2600ea016c03b0092035c0a2807d01e2021401180e701f603f437180a30f761a9c34083d102ba00b40ee8158805b1a9c3408ca308e6114403f81330346108417a8ccf05de10bc01682f28347320c13680eb066d04ce3538ca30d0204cc47a825f05ea347a0aec0a30dc61a9c34083d101fa05bc05384e1043613da0acc0f709be352411588f281fb056c2ca8583014e048a07dc07d01e2056c0d180fb0b2a0c6207dc04901460214371803b0d4e1a041e8807d01e213dc479807d01e2035c0ad81fd0ba613841158144804700ec0428049028a035c03e8001078e03c40d1802280ff0c5c07d8ccc8047056c1dc815d01e2056c11588f3123221b40ac897b12f23bfc43288b90cc21b3c15c80a30d4e0a540b080f102b615b407e87db04660c5c083807f0b2e13dc78484f90c3610ec011820100410566115891911e603c43df87c310fa1c842cb82b90c3e0564303415d81e2056c0a480f703ba137c0ae822b11e6246415c8d4903e2128c30d8e530f7e21f429284350d922e1215cc6e30b0216540918141028d08ae5f388630d921efa10dcc5f11e61b3c798407f81461b8c23a807e83e3056c0a480f703ba230a042c08508920f1a0d1c4e103f9048616e8233075a11fa042c161028a02bc00280850223442c09a4085828a056c06b807d01e202bc00281610222029c04241118cb2052427085d30b0621943bc8d97043624341ae835b0456088c79d856d022a118c230848b106a002a042c161000a1eec03e80f101ae0124051815b028a1b8c09181cd00761bac0a382e502221a04042810707ea0fac817839111c90216057865902920212088c0af0cb2052435a8107010b025408885950a1a1eac0f88f9b1cf225ec3428d5d170d01f63dd80490146056c0a286e3028e00ec03e83c7010a02bc0028da7020e04840b081cd01ee442c387813482430d2c05740858d4e28dc1e387bb0066073203ec2b90076051c02480a30f761b8c224820b146e1a9c7499021085601f4651807519aa068c090808511a9068e74986a71be2068c608805f023a0c4a090cc8305de021603c8121010a0c4a177ccb105de413203ec20b146e1a9c215846d0d4e1a04749820b00fa444c7318c8280fb01f439a89570d3d11b68108e930d4e0d9c4ac83dd010a0c4c09080731962342402f8ef50966239a224c14701ae051400281fd015e19640ad8def12f625e46ae895509ce03dc0b08d470863358c09a442b87e21a0215cc793028e0124051842b014e0ae41e380d7028a056c2e987bb1b4a139c8c080f685730f1c02480a305721eec0e6442b815e072401d43c183fa0f1a1dcc5d303f90c663c9812285ff1e6411240d781ae051a144c2830f320f1a0aec481090e12146a58c3b1a9103be02686f481af1ddc3ba80490146056c0a28149063203c421883c7044a0a44144828301ce035c09186ed0dd616540ae82ff01ee07740778901123625e478180d118e210ac1bc42ff82b6048c2ca828301ce0bac1b6917906f20d4c2e984490f85057609180f101da0de40ad85950506039c175828905221ddc3ba87c90892240448d8e0701560f5c0ae917904ce0bfc038841706a641247cd80ae82bb1ddc07b81dd011a147206bc225078e0a0c07382eb051e0a2414880f102b6052419f8cb9008e0f0405881bf04a60ee41f785d703e6212407b81dd014e1ddc2c18d3911e621cc4468efb0ade057406b44318f2610c409a828101ce012405182f106521b8c43f825308fe0fbc3408161063203c43bb877502b60514091803b0b2a1e641bc8a13060d10c621881fc88931ddc3ba897b12f223dc61087c909f21eac14f80e688631e4c0ad831901e2160c6b181dd01ee0af43bb87750292048c3cc83790012) (ReplayFast.packedGroup 6 0x644175841701ce0d447f7828314c2003407b838d05aa034417641178fee136435a83ad0ee2071c4db40c5802e00b406286a70d6a02bc08b836f0241045e0a28107002e3b14530837901ee045c0068459084d045e22c8428818b00b437180170fee046c0fa80c5022e0034090c2770871046e26a84c30ecd045e0a280af0fee17fc21485fb14ba0de407b836901df116408340c58fee17b41da818902f2301c6f0823f0d05018e3538062812f09dc134876c80c702bc35a865900c5021635385ec80c73504083402d80c600b40fe406989aa109c325402d80c60c640a28135005a018c17d80f109c208c401d86ed0b1a02141bc8161018a05241fb885101de051c00b86e300d217b40a980971172046c07b85e30ade15b408b86cf1329046e17b85ec812f005c0628147028a0524376803b026a00b403182fb01e21384118858d010a0de40b083f710a203bc37180c300d217b40a9886f120225e404b810702360bdc07b411b89c2178c3e3802906be148a04bc147002e00ec0a28135005a018c17d80f109c208c4376858d010a0de40b080c502920fdc42880ef0dc601a42f68153105e20843fb843309b204843b8826f003e00d442581ff01ce17340e9828103be025c2b64069828a04d417d84e10b1a0de40b08149015e075c03489331a2903be0a486a7060e02bc0348932818b02141bc8147018600ec00b87f702c200b4078814504621e8c2708063026a1b8c09480c5015e1964077805f09ae064408d86b51816041c140860f01ce03dc19483970735046e26b8145015e19643fb83790ee21d9c13b8a5d001a130c260848f0362041c307839901ed03be094805d04f2113c0c880ee81ff13646cf40ef8fee33dc6ff89df0d7a00343a890f70c950316094803b002e051c3fb823100c61b8c35385ed0312031416f805e818b051c00b803b04621b8c35385ed031201e43fb8e931b3a0eb44ab83ef091e1d8c75c40c38076005c3fb8231028a05243718719000a1a9c2f687690ece054c13c84d7058a017c09483f6812f03c42c686eb0dda1384371890d11ee3bfc43286610042046a042c79900c700b40788135002e05140a486e3078e08940a3803b010a0614091806301da035c27080af0cb2219c441809701e203b42708c0b02c1025e38e871f0d96030c7414063828a021409186eb0dda08941e3802d01e204d40a4837906b2025c2c6806312f6012418f8b79140e12bc1fb87230bd2148a04bc379010a048c0c2803b028e08941e3802d026a005c0a286e301de03fc35385ed018a197c33086c90da21a9c1ac809716f1046e0788f4109f9025e07881490dc625ec4bc88f711620c44184812f0f4a1a041fb83d10b46025c27e40c582a605243bc8865110a25ec062835906220c2409783bb07ed03fe07783c7026a0de41ac8145044a39e405740ef86f202140c28147002e00ec1e3802d01e204d40a286e309be03dc21180ef015e0014885816081df1fdc3538d9d081617b40c4848f062e0fea042c225078e00b40788135028a0214051820f014e04f4270886512f61de444286e90dce05240778311061204bc08984ab0f1a0eec1bc40ef818a009a042c7a3028e005c01d8225078e00b40788135028a052437186650f1a029c1bc835901de064408d80ff01090316432897b0189046e371821d045a088c2dd8309073e22c42e68d9281ff138424384851aae2de2077c78d06f21c6400286a71dc503163668b78810b1384077858f021e018c459890d06221b4c2b9406389c23bfc43286610da21b3c28d8fd6809322cc4bd830b0612044c08786cd040e12ac3e385e70a4500f6211852c805b051c01d80630dc600f4024802d002e36740a280af0cb21fdc0838135070e1a1c0738161046606a404280f7081e3b845dc4085850206a40c886ff120e4004058907105560d4c447889b1715018e2a680168093005c2a6803d07f2005c3fb802d0dc601240318379018a12c41a28085001a19f439d8768818b1fdc13c82772002017c762818f0c9102163fb84b1068a3ca400683db07661f5431a905a80c70fe403180af0fee04d40a28005010a05846d6893b126e22944be8683023604ac28380c501ce08cc1408b8b06a603fa095c7f703220ecc324835319dd046e3fb82790eca4004719818f0c9d021633e81a90f7602bc1fc83f10fee04d40a2816103ae36b449d8819010a1da44ef826b01ff06441d9408584de09e40fc805f05ba0e44119406387e21a9c74985ed00c640042838df113f62752031c5ed031201e43fb86490c9e34fc3b187572082255c3504049828a005c01e802d026a1b8c02483f900c6048c81780e720420f1c00189790fee051407683e506f2142c0a58e93015e45f4317404987f240841128107026a1b8c024837901ae02bc04285f901ee03f624d816081af1a9c31340858fee231455c84d5047a3ca41ed87d480930fe40318123205e039c81083c7000625e444e8135140e17342f180f7093e04d411986d6807b005c0c2803b04e2051a016c0170dc6152401681850b6a14241f989b7028d00b600b83310075005e00b803a8047056c078858309c202bc0a480f703ba05cc62f865b121a218c03e8f3b11e610cc27c83e3025a26a200bc02306f21e340118379002e051402480d7005a021437180a3015e196401e40a9875a124c819403d8d6a))) (q (ReplayFast.packedGroup 6 0x546988d2e85830454089800a8573028c07881e1228905060a381410289062e178818b018e042a158c66105cd0a9e1eb861b0c3e14940258606854707d4075426784ce269c038427d83ea29c213dc15310a909be175845d1d7509ae2f180551e1e1f1a134c4e11c2d034e069805484bf0b040a342459e461b6a0d8c405036108fe3958ff48037164c00d423d850e00943de8672846b108c833422b8bce129c2b64223884614aa10ecc4717da23243de8bb4843710a40064207850a0ef2035c06b129d08060e683c683ff00141e580ae83f306442a6806083e308e44d8877c82cf059c6d041bd8d8e00ac00581e9041206f449941e9970e002a0efc777060a15ba0edc0f109c21b1c0158149107621946cb8943121a0d7436d80990b1e11a20e3c13507920f1a0dec93f0eb501760788ce3020d0116363802b0b020fa42da80f109c2071c057804501460174357810703c2337c412405d8d8e011402e81bd0b761c343f581d38ee209e40a341bd8b6a160431484d90356419c07b404580ba071c05785bb0e1a2fa43538237047a01140a3405d838e02bc2dd870d0b6a1fac0e98be90d4e36740de805d05ea320a0e9c793078e04d41ac8225038e02bc1f485b501e213842dd870d0fd61b1c01580a3041e2194431897b124a209408386af09b2102c3b380f70e323da20e3c68b028e0506057871b0cb205840a0810703a608e20a0c7eb0cb205041a1816104e203c40c8871b03a61ee40e387050ec213540518fe113820a9c07341d384e203c40c883e906a2138417582f1026a359c07341c78c96071c327414184e203c40c887eb0e16135c2dc8f3f073e3f247ef81410a8217340738107078e448407b41c78b9a15047ea80f6835700ac0a28107014603c40f0877b104906963ce8799028a34541bc41a38d56108464141958462056c05181450546343208cc3e7012e40bc13c86fd02320eda0bec58d12450576056814482b30d7c39381db13b9053e37881b70ce1052e2328b711a2504f625b86bc8267015c0fe412d8a8204b2090c54114c20484451412d94c2200a095c58d00d104a6195832d1dcd04862a08f1a805700ac01d410f8b1e043c0d284f681d7408c09540c59fd203da061c2f51b3902166588db3001a135413d876a80c7178c880405d8d4e2f14749405980ba016422740498c7e1da2016c9a70d0d00ae00a8146802f1a9c46a4015805a005c00a80f10056400413c8439002a03c400b802b0b6a06141988107005a16dc2d988e501ce051409186eb200208741f2814906a60dcc1b381f506f20f1c04280c300060c6c14180af1266012432c83ff02c21a445c38f1310ca17a4277840c8057005407880c5002e1fdc6fe4015818a005c3fb802d002a00ac031864b09aa07d475240638322005a015c0170322005c01585bb04f200b400a87f705d60eda022c7f70ee2386432081288057005400b87f7005a1b8c0c2802b010a1a9c2f681f503123a92015c123030a00540628017005a1b8c015810707060514057865901ee018c02280eb0e321d4c649893308720dcc1b38379078e116400183e70822239407340eb8fee22f478c837908b2025e1f3841100bd018e3fb84d709aa19040fa83b304f21d5c02f88bd082211641bc4045815e03dc20784df028a19642c087f70ee21d9c13b8719192624cc49c8bed1102352428f83d101a21a244d3804508ce0de40908459082101160fa82da805703144258016802b031400b87f7005a1b8c02280151ba606141c184d90d6a14f43b883a70c990056016804509e2031400b87f70dc6018c04b801505d223541b8818901d6192c6038de1199a135c11f8ea6802b025c0318045018a005c3fb802d0dc60054015836f071e277a095c4cb001900ae0228ebb005900563fb83730faa005469a83db134e00aa04bc063008a005c01686b50705018e06280170dc606140c8839e808b031400b804509aa35c43718017018a011403d8063005a119c1bc80f7029e021405780050242025c6e98184824313543fb8e190ece09e4260805f07ce12542f181b11faa041a04bc4df0d6a041c649860f12660f9c810902f078e265c0734085802e13543fb86e30e6a09f43b386a70309018e0a2820f0cb202140574045805a005c0a286e3008a083c32c80af0d4e105c2f6404581ee018c26f804480c7005c0788063067e40bc19e833b030a16cc158406381e204841e386e3002e00b406280f704860de407380970b6a40040c2895100c5025e07380f102420f1c3718017005a031407b824306f21fdc7d58097136e061403186a71d260f7411e81c2812f07d43fb84d720fa192c1b08097031232c2090c0c5002e1fdc1958ab8812f07d43fb836106861ec43a484d7073e025c1d182d280c700140578017030a048c1988003020e24cc6494045805a005c0318799008a04841e3406381ee031401680170dc60de409580e7067e0a4c81781850246030c6b883790fee05141f384950bc636740318bfd0ece09dc3a4412b86f203dc062802d002e04ac1e39021065e048c06184d70fee0d1c0c88cbb015e192c083860f07cd04ae14a8121805a07d406280170fee0bec090819105d61df47f78279001a0d3c070883102f904863fb834309ae16e45e440c5802e00b437180c5030a083c090412983ea0eca090c793078e029c2e687f71fc2) (q (ReplayFast.packedGroup 6 0x1e641e3831b0f5e25b47188172808f009c3ca82890056048c07684e1015e19440de8047004e0a2407684e10336048a023c0ed09c202bc32880b31d7a205a022c007015e03c407380a306f2011c16e8233008a019426f84e101ee14f434c8223007a106420e80e9001a26bc1b7814680cb009c32880e70246218c492814f004e048c078865110c623cc0328925119224cc4378233057a10cc073807709f2160411c814680ef19440a480b501660a9425a8673103e22244548025003e0b8c0ea81d104e607ea022c02701e2048c3bb8283050a0a1c14c829b052e0f1c02286f100ee0f02022c027015e194409180a7008a25b43d7859f004a348a022c92911ee19d402284f8808f001c02380f080970a143bb804b0b32167c05a819f0391011e1bc80af01ce028c0a081c3008d076e2728685004a12ac27f8bf30451011e01380e70246076c013812301ce0594023814683e7167450141658646167c05a84a0808f011c27084231095011e0138651024605244648863113a24cc4bc89250b42094411484b50b360594023419f8646167c0cf84f883b71bc40e7c321036e0f320e1c0a301ce05040e18146839331b422541c38502011e0238134837b0c8c2cf80b517e1067e47e88f7113225b4157866d0f5d050601380f709be0de40578651024605246178141120224cc4bc821704a2148c0cf817310c625b44928f490b3208a4255419f89be05241408285050e1b0c415851e82df06d40b04141988e2fb4610870111923d242cc823c809b013425588f10b46133c1ea8409087901560c88fef0701001e013812301ce03c400380ed0f2a1e640a0858d09c200ac1e381e1063633fc3d7400781e2039c003885f03c20154119813505020584013885f020e039c051812302de0274095c4e10159027604e81b513321d6432b8655025505be05180e7036a15040158145041e2eac66384230446051c46b8399080a3b5a02ac9fb1aa6051a003c0f101ee039c051816f033e07840038233026a0a040b0802703c2041c07884df0146048c4cc80550cae195404e812b80421bbc3f28064813b06d4378832118e501560138107014603c426f81231a8a35643d282b8800f009c08386c701ee137c1bc8123029205840da814700aa02c427d85cf11e623e447e86f10dde21cc4468b8f113202b40148bb51eee16342f187750cae15bc2b682ad013a001a02ac9fb09be1fdc0c882eb1fde040406880e1001a04ac27b805511e504ae2c0812a833f009c0b780f706f203c4051819f0245068e26f903b144e317a0cfc0ad022e1634043416f81e203dc26f80e7014600ac107819f0466068c083816f0571068e0138123028e08e40d18581078e0c6c0d8cd3113dd067e107802b01e203dc07380a3033e05840138107041e00ac07884df0146048c0da899905720a7c1e6419f89b21abc07b84df02c206d40cf8135050220ec0a38b8f109619d42e683d103622e120cfc027024603dc26f8161033e0f1c0a381a38fee08e4175834706ce0284199419f9a62223c4f141418fbe1ccc3ca86af0aae1364079876f0ece3b1411d8cd10c89045e39580ad119a38a202ac87300aa02b2053c79d005501162cf8024804f00ec0a38045067e009c05387051f9216ec08ac27901b5011601d8027028e029c3c7878d0e0a045c0a28379028201145f486a70682045473181c2822b009c0a380a70e0a26dc26b87ef0f721a9c87a877114c20e9c1cf40a78076009c0538fe1028d029e053803b028e09c401340a780761e3c051820f014e03c4073878d022a0de20b7c29b19d904560a284e102c2051c013804506fe06d46988925176a03ee11c810681cb01d400681890761011e175824c804f009c12f8046804f1e3c3c680a706f200ec0138793044a0f1c0ad85d3006204d41ac814501ca051c023833f0fda1c145f487b91b3a03ec0df83d1199e068c13240e58f1e1e34107814501460de4078815b02c2009c09a8149014e1e4c2c184e10ba608941e381c710ca20ec3918721121a0b1c50f84690ada15bc23181150226002c3e681cf033d011e3c68793040100c60ed8144804f051c01d87ed004e029c19f878f1972011c17280b104be1e343c980f102de0de40ad83c70b0613840188705037e07043dc808904a6123424a84f9079e36740f988f3080a02bc0028db501ed00c60a380a709c2160c3c78145002a052402381a9041e039405181f50bbe041c20f80af000a00c45d940e5828e0b94023833f0fda30041d782791fd9009e01d8147004e029c3c7814501ca03dc0de878d03920de40578c3501dd06f601d8027014e039407b84e703ba039c3828793078e0a0c0ad878f028a03c42c181bd1b3a1e341e8837904ca317c6a4827f06ba0d6c32f866111e6223479d822b022a002a0dec15b0076009c05380f10b06039407b84e701ce1c143c983c705061e3c0a280af0cb201f41ef8c5e81cb051c0de815b0076009c053878d06f2174c0738793078e0a0c3c7814501ca076e05780050cb2076a0dec53b04dd03960a38417002d009e3c780e70146083c013803b02b6029c162837f0ba6051c3c7801502c206f407280f10b06138417e40e5828e039475d9057196506f61418145015e00146b6892517ce2edc5cf88630f8e075408f84ef09da0d740de42c586fe029c07b84e70076051c3c78161036a) (ReplayFast.packedGroup 6 0x1fdc42581910472109c214809704ea0032014c37900d6005c00e80ab0292039c05780f1078e0a0c0018901126625e40a38077020e047407b84df081e00a40de80ad028a0054002865918820914431824b040a23cc316808b0969047605580e7078e000c44e8283015e047421185411d9204d45c58160823b108c1ac9067026901de055831b050602bc08e80ff028a005432c817312da01dc3d740ff8fee1ad426c86f700e603fc0c4842904f2025c325411d8fee108c3fd811d08221c5208ec7f708461fec07f8279012d01ae0a38017003a0cc403581fd078e02ac0738379015e041c07b8003081e24cc517815c80e71bdc00f4017828e053c00b80f109c2056c1bc85d30156161c0738059003a05040a2801500e6343402b90451ea20a1414389670e421c8c4bc8463001622343e1815f1e7501ce27085d30156051400a805702fa1b547a84017829e007402c8147146e056c1bc85d30156161c07381cd02820f1c0a280152042015c82287190e421c8c48d89790f86005c07b88d91ca60a0442a401786a6082c51b86a7194612e47fa84db11ce017c00b8261062601cc08e8c10802f0af413d8016829f07341e04141832e258c76c4059828e07341e3815b06f202ac3ce801500b1033e21f844100bd007600e8795028a028c07380ab0f320f1c0c18160803b00740a3406d8eaa191a02ad001032207e4810805f064a420c465404186ce06440fc82eb019d00761bc805501ee007400084f101ce05240a08617014602ac0a2829d12f200ac0e7820f00da178c2738f4f1f3e21f4390804102c206d41ce83cd1e4a24941918285050e2234167880080db028c01583c102c6039a00ec05506f203dc07380ad0bc60074036804181ce02ac18d868d0082058200ec0a30156052400e405586f2053c01d800101ce050405180ab005605940fb816f078e05840da83cd062a01520b7c0e702c6028a0b2c4f101ce052430b80ab028a0a744bc89330a6a02bc4118a2e829f0de40a780e7014601b40b1c0ab063605bc1e6414f81ce028c0558149015a00760b0806d036a000c00e804110de25e42c887c30f8212bc04e85e90492166a0a0c15b0156011c0768587014600043ca820f118e25b44948795005619bc1e880ab01ce03b42c382891982139c07b879903da02c448341338f3a051202cc0050265011e0ad80590056051410080e7014602ac023896d12520e740b04047808e02aa02cc79d0401009e01380588263009c228412b804e114a091c027089d045e0138444807f009c01f4113804e0e22074c02703dd036601381848157009c09140a7804e0d3a04ec6f1072901ae1f287f700d501de2c0823880d7108c6fe401f8fee10043b3876909aa007a033c84b047207c480081f50dfa09e487b404b8a921abc26c823900964004120823b0ede32c40c4821e80cb21cc5f384e70bc63e7c61b821710fa01aa02ac7f703220e5c096404b8fee1abc11c84d91db64002023cdf303f9007e13b800c800f13643578766800300ec0a38027003e08cc15e812301e2001c0ad859501ce052400087bb01da1e543cc84e10056051410783c706361ebc4b388af111a0db40ee803f08d21f5c2b784a90cee044c12a836480030004057800706f2007c11982bd01e2039c051804b004e1944091815b0b2a05240ee80f709be20346178c850f8621f422688548003007c11980f1000e00040f080648003009c00f8233000e0de416e812301e2056c2ca80e70146011c00088c7078e25b463289270155007e0a38027024603c4003815b0b2a039c051801f020e0154076879509c2083c6a2816080ab001c078801f03c2039c0328135004e03c4091828102ca041c0f080a302c20274095805480cb009c1bc815b020e048c0738149057a213c07b804d80960de200fc0f1000e007a025cd6300020f1a00fc027009a02bc219812302b6039c051814902c219442ca89e7036a2a6c0258165198e131c25a886f1042222400f404b8eee0a14143804b004a1eda026c0270246056c2ca80e7014601343ca879900560f1c18d87af12da224c4f18160809b039c026816080ab009c091815b0b2a028c0158145041e06541b18cc109ca1eb2026c0a3036a009c1bc84330246056c2ca80a30292011c015820f118e25b44b38971125223dc4498be7123e19d41ec83e10b2a013415584f5198101363bb82070b2e217447787450261011e7cb80ad01ee021c08b401f803e091a022c7f700a90086141828108620f1a003c0a3000e02bc32880f101ce011408381e1008e013401082331fca137c270823501ed0136013812301da1e54270858d0056338a010c027015e194409181490c2e0de402684e509c6008403281af0b7e019c0db81db0b3a131a033c3230b3e23ea032ce2d1769008601386170292048c1bc804d09c2137c07b842309c6139427980671d9204d452b80b50de21bbc25a802110921c040ec889d1a9a0b0c0b180d8809b194410e8ccb037a218c7ad8f2d11ae24cc2ce89250de202cc4438bb5035e0132023c65101e20194023828906f101963bb829905362fda023c65101e21ddc10e8933110e235c023899902c1011e0138287050a1ddc32880f10246052430b80b505420a7c6a18f610b3a25b47a4804c808b009c0518007015e194407880e70246011407687950b1a00ac14480470466)))) (q (q (ReplayFast.packedGroup 6 0x1f8403a4017828e005c073801d004200f407b8135004601dc1448061815e1e540a280ed00da03f4083402381ee02ac07681dd00461ccc3cc8ef5078e1014030402381da02ac0ad858701ee139c3ca802b028a0a2433280af0cb201f443286b5121a25b401f87af08be0c841bd802280ef0c3406b87090fd21ccc77a896b0d4e02e40418cab03221f8426c85570472231402782e1076501b60c887e109b2155c11c884b118a013c2fe8ec51e5231fa030c13b1c0100f6010801701ce1e5407687bb003a1e6465f80610156051401583c701e20c6c2c6806d00ee005c00e896b007901de3f086a7061a257418b83a10149018601080170f76039c65f87e10f321e54076801d0d8a01840ad80ab028a00ac1e38587063601b43538ca300eb0e847948609209d01b605587af12ce22bc4b78943078e04d40a480af0cb2047c11382bf09de13b41aa85d704120c9c1874061802e00a62fc8d3505ee0552010c01701ce1e5407682bd0f32008401482690156052407b8289028a00ac1e380f100060c6c2c6890112361ebc4b689670486012447b8865111a17340ad8d490cb215bc7228e011e120efc21a8c630c39012612182eb0322095c762402986da005a010c0170f2a1e6407380ed06da008405580af01ee0a240a2802b078e139c32c831b10c6259c3d44021803a005c1b987330d4e0c34827820b1dea2f0c0f18e6a802f051c1bc8017005201840248269004200740a080e701e204d400a814501560a0407b85e30b1a38fc0be86d51b11005e0a3801d002e008402ac7f703220bac7f7805500f60d1a02ac6a71962003434f8ef509aa078c212876722761c5405d809a8093018400e8021002e015403a813f041627ec024818700d9012651b86a7196215347e2818d0e2a2e9c02f8df1046e239c024869c80eb015400e80610042005c353820b0a9a02e42158e9307ba44ec04280bf030e376202ac021003a0184014801700aa01dc098406d80f2082c35389fb1f5e15343538ba700ea05e41924061803a005c010806100da0282052c957174901b62fd80790d4e217c2a0818701c60484298808313f606840818ff51a9e05340368648814300743538ca3196200341368c110d1e12e45ce801d0d4e028438383fb1da1028600e86a701861daa030c6a71946018403c812c80eb1a9c74980a50ebd01863538ca3001a2e7465880b907520e1201ec03d0fee1a9c651800d04da304412e82f51da100f63fb86a7194600f4658800d0d3e02e412d403d8a6a1fdc35381890bf619242969001014a05dc8384021828e02bc1bc803d0052005c00e802101ee01d40288061020d014635a84d901ee139c3fb80af06f2039c11c884b00a20dac0ba879d028a00ac0028a5d0cb21d9c02780a080a3212c11c85570d6a136407b84e706f2178c3fb80af00e6116c0a2802b000a046c25f86590e2a013c22b814307a201444bc87c706a60286050831305d6080c09a82810489014605580f10b1a2fb4610805104b101d60148021007a005c00e8331020e0de405780f700c311640994055866201540534021815e039c01e802900c2008403a8259026501d64998d63026a05840eb81a480c3007400b803d0a6a018403a405593f606243fb804103f20b7c02a40a78fee1534020819103f227ec8108055072e1c2413c813d001901862fd81890fee14d40308649136237fa03ac12900ea400413c87f7032212b41cb83b3001a29840dd40758a6a04a43fb8c770a16003403a827701f1023e3fb884b03220e5c530403d828e0f1c05580e7000624040578379007a00a400b80a7020e03140558003113a0a0c057808f06f1029e0c487f7078e02ac0738003113a0a0c057801d066208e4425802702f205ec0b08ec1026a0bac04d83b1029a029a045c1890fee13642fd853d0c9900f61e38147003a005c01480e70116041c05580031202227414180af06f200f4078806301ee023e0b089fb1d82354c09a403d803a005c01480e70116041c0558003120202bc1bc80c5002e1fdc00e802901ce022c08380ab000625e4499831b050602bc1bc803d0b02058404781450056001432c8f13074a28bc2b387af08121f1c4b6835d10ca13bc0f4408f8b6e1c5480085350fee100478c84d50c52003410684370a5500f629a80ab06360a0c0578f730a123d2c63b80b107f210b422182a9007a22544478893028a00ac002894312da19642b18d30811702ac18d8283015e0de435a833101e216340a38073028a00ac00280310cb2159a01ec6f708021b84108913e805307f41bc80e70156007401486a7002e0f1c141831b011e054c08e810701be16041f2841101e21c5401e80f71e4e137c05980b5028e02ac1e3831b0506052403b8015028a1ebc4b6896711ee3bfc43288af01160ac201ec0970156000c44e803d0c7618e40e9403d8d3200f446d813481bf007400b8029011e04740a3801d0d4e037c0af8079029e26d2047c3c7003a00a43538017011e104438a85ed028d023e0148cb10156039c001889d06f20074353801702c600346d9813512a6023a0b1c4d5084e35c40a3411d823a051a0afca3707ca153405c850b1d261a74064845481bf150406f414f85d606443fb806904f9047626c87f7109608e42148411012e32c41a440df9e16037c01e40778d4e065c37b8de9075500a60fe802880d7) (q (ReplayFast.packedGroup 6 0x11e026801f8156008c051837902b6161c2e980470f3a007a029c9270041007e05581490146008c0ad858706f2174c0578651078e007c07884e1042a0b6404a8107016e03dc4068087185e393c0298e07011902de2a2826e812b02ac0a480a31cda01de47b8020803f0de4011815b0ba6007c10a84e701ee040c0608077092a04aa00fc0ab078e0de40ad85d30b0e02bc0518651003e029407b831509ce2f944b6896710ca2f9c44681df18c1011e0558379028a00146c3402383fa025407880230fee02bc051865106f20f1c05b8135044a0d640b081d7008e03dc26f88c91816386c499800505ba1a5408c840f01f5011e05781d701460d640788047028a00ac0028dad1b8a24cc16e8c47104a093408340b7804603f40614095809a008e0fe80ab0292056c05780a30ca20de41e38023026a089409080f1012a10cc0b081d7028625ec4bc880d1aba21946108d470d2a138c0a0872508290256055814901e216541ac80a30ca2041c0f0872d012a052c665880f02b21bc4272831f096a131c2cd88411c1225ec47b80b709fd050605580a308ca05020a1c0ab0292028c32881f302b20d6470389310f86148c29088d3028225b46ae8865100e0f0c6344141815605240518579043212aa090c023026a0f1c0ad80a306f202bc0b081d7010603dc0ee8c9d042a25ec44f8d5d1de2145c6344113815a0362011c3c7015602bc05180fd06f202b40a28005022624cc4bc8ff100463e6a075c31501d501c608d812100e2078c0e240018316000209fcba30001046608c8000818341bc0004017802e030209ec01706ed04ee149800081bb0374000413986ea000209bc017106504ce717800081130224000412d91ca0002094cfc10001048638780008123024400040db81b6000201ac0350001047e17c8000823b0e4c000411b8c86000205ec0bd000104563ae800082271454000410b96ee0002084d0c5000104168178000820741b4000410187da0002038c071000103fe638800081fb0b9400040f9867a0002063c0c7000103d615d800081d70ad400040e7856e000205bc017016d0386194800081bf0cec00040d785e20002067c58d09c201a43d78315063a035c148828f019e00942de890c81af00047928863035223cc68082ba819f0c74148828f06020b3c741402d8002024471c88e50e2a28dc1fc802c810b021400040cd82260002065c0010322245402f80f5018e026a019c6a70fee00cc26b87070ecd00ce00086a7006503262008e130ed903160008387004e0222006c00104ee09e405c8097001a412c6b840c380020a4c3fb81911fde02e432583e7012e40bc08a40b9884e086a03ac00101960adc0e080cf000202e415a833d00e902fe00081f5148e0cdc4d7913a80f30004353807910721d740df87150e0e238205dc00105e2153443040b98002143c285867d175d02d6065800080f3000435387e1061a027c03c40b380020b9465182d101d501e60f3807907420dd412e40a9800228dc81786a70142017c0668a4a80d3164483a400d80021fdc17880db032209dc13c8069076200340bb8429020235c40638746814f0c548598000814b0b3400040a18926000204fc0010e660b9463888bd204a05e43988e368073000435782e503ca3ba420f8139083600e419b408b995e0002042c09118e200040658cd92189020e00082f1022501ee000819105e21504084407797de000203ac6030001016e00087f705ca016c0c78411122a01a40fa407380020b9435a80a880d700041728e3911ca0fe42208d7a80cf0004652838280b31ad4045807280ab0acc0004021802e0082028c00105e214ec430404f8b9a35c2026c3870001012e00b898d026e2622023c00108461fdc0c882f10a820464324404580020b9402240418dc608c4200876c807b07d4165402383960d4c16540218b0e0df200fc00104ce190a00bc2950003000401d40099be61e9c2c68b02800716343d38967111a15ba000c147002e08cc00180090fee0b7402a819100023fbc025854d03f227ec0858171019232c4006805f09aa09e478c864f009e12b2004c147002e08cc00182dd02c202ac073815b001203b43ca879906e6090c2c3814500560f1c18d87af14e225b45e189290d4e0e740514009802e000c11982dd008e1a9c0e683c7068e40dc0f287352276109477a4003828e00240018017009208ca004c147002e08cc00187950f32039c07680ab051202bc0ad814500560f1c2c3865906360db43d780f71ece25b2001c147004203dc00b82dd0466016400f802313f600f407884df015e041c207837901ce02ac00181450056001432c8a2f187224cc14b8968800703c407380031202018c0564003829202ac0018009078100f63fb81911fde15340fc81710216003406484d5096e1c541174023802e08cc16e8059003e008407b80af01ce02ac198823901e2160426f8023078e0c6c01e8145005619640d8403d8d6a155c11c8331032201cc07f80e1004e04141d681688047016400f833100420144035401f80b206443fb802101ee0de407380ab002e08cc16e80010146153402083c7000624cc4bc8023020e27ec04f81ff02e2042c00f80c91c25008e3fb81f11096008c1a985cd000a1f1a011c7f700cd00860108147002e08cc16e80448043039c00b8233009a051a00ecca312ba) (ReplayFast.packedGroup 6 0x3c4006858d000200e40f088a6801f02ac002800101b200e40f0801706f2028c37280f1001a1634345800f01ee352403288f2801f02ac0a480050002036401c81e1020e005c1bc80a30dde1bc437280fd01e200342c684e10d160114151879d02b612741e38e6d0ba623cc5f688f7021e1c445f3891b013a18944a587c50c3e216c3948180801b051c055801301ee00443fb800f000a007c4fd800d01b6038407c8105044a135c1f38d7108520104064820f0571007e06b84d9109608e413180b88027004421187f701ae06442a083990c92135c04b810504f212b2008c0ab000a004c00780a3029202ac00086af000a03c40ad859501da04d41bc80d7005e03dc0ee84df027a00444938d390a3202c4202801901c203d435181a11905006605584df0b2a04d41e38225049e3272007c0fd018602ac002800f002707840ad80a301e20d8c0ae400f83320002002c147000202a40a380a3009a042c06b8005001e1e54066820f00260582007c0ab000a04d408583c7009a056c06b80b506f2003c2c385d3140e25e461080eb0f55003e0558005026a042c1e3837906b20134089800f03ba029c346400f8216020a002c04d02b6035c05a8001014a046c084841701be3fb4042807120be3a2c16b837901ee10140404001828e0004007804905fe003c0008049026a001403080f6801f003c33280010f2a00ac0a280ed000a006400f87990156052409a80f101ee139c0ee815b0b0e02bc32c83c7044a089c8af915d18be2194176865b12ce24642098357121a035403487af0c3a0b1c489401f800a000407680f709ce077400780af0f2a051432c80730122041c0e583fc803300040028019001e1e540a280af003e0bfc0768659011601f200fc0fd005900663068d34801f02ac05780010f2a00ac0768005001e0064078858d00da010a00cc04d001f001405180af00021e540a28659001e03c40b08799015605240ee80f70056051407683c7002603f407f80cf01a200da007c001000a028c0578795028a19640b0800f0f32004e05580ed02b6161c07b84e7005608944328f25121a06cc0d68c8d002600fa007c0850001001605580af00021e540a28659005603b43cc836d044a00140be80f0800b00043cc80828003051c05583790046003c015800500ae056c05781450cb2058400f80f10b1a138400080dd026a302c6d6828b12662fb4610893f0f5e1b6c36c822108be118c0938988801f1e74000c147003e0f1c011801906f202bc00080f70bc6003c0a28031044a01cc077400f80460de400080f70bc600640b0801f01e213841e380af0dee00843fb8025008e041c031840f124e003c4bd81cb03ae1f1c09a83531d15011e00c86b5075a047c08040258156178c2c684e10e321c943938369020e018c2078901120a09fc45c893707a63cec7ed82c080430de40238024800302ac0a48023003e03c427083c706f202bc00081450056001432c805702b601141128227038e21944b385e9128201a404c400180320584011801f078e0de40578021009e011402c8135044a27ec0eb80ab0fee03c42c684e10322150400080510b9a19241cc84d70245013e05581490d8e03c42c6866506f2056c2e98057008e1efc074822d020e25fc18f8857123e282a010c01902c2008c00f80f1078e0de40578021008a016409a89fb009d0146055814906b21fdc06b819100f603440718ef102aa227444f827711920edc18a819c809f075c01ec0ab0fee035c0c8807b01a2038c7788155113a09dc6108c79076d00860a480ab015e0de4393872500321bdc0b08023003e03c42c684e1078e056c2e9802111ee227c4c484f701620f440998663027e00f409a81d7140e3bc40b6806f02ad00f61e380fd02522614082846b066a1a6c01e4047815605240ad80f10b1a1ad433183d100ee229a00fc1470156013c011801906f202bc00f804701ee0514015805702b60cc4077404f86f200140a3804780321bdc6d3802306f202bc00f80bb004b02ac0a480f70bc6139c083815b00a633a2011c1fd028e009407b804701e2137c05780ad028a19641bc800500560f1c011815b009e04d411283591cf1013e01280f701e2137c00c80af00b601cc09d812d020e0f9c0278d40808f0de40568005003205841e380af00d604d4112835903ae17cc16e8074804b051c0fe801f02c20de405783c7015a051401580050046056c11a811080470524055865901e21654686840312de259c4a18be70db624c410483030cfe1a5c660401f80a200660a38379015e008c00f87f70032009407b85e30f3a0514002816101c2035c0c880dd076204d41a991171b5900960558023008e03c4270858d015e028c00f8019004a1e74015805c804b038404740198156052400f8023015e028c3288379078e011c078858d09c2058403380f70bc62e2408380250032089411381c702e624943928727121a20dc11483391e75006626c87f71fbe009c00c4025829202ac05780a301e213842c6865106f205140158031000a1f5c148828f124a259c41b8a5b00d2009200cc019082e100200cc0fd00321bec04440198fee03f40c88fef018a04941098a2b078a006405f80e700aa04748a1406782c2008c02380f109c20f1c00f80af014619441bc8067026a08941ac81d71192386c44e82dd1de2034412689fb00f5))) (q (ReplayFast.packedGroup 5 0x1a9c332800501e2056c2ca800301da1ccc3ca8799013e138400e8ef5028a089403c80f703ba10145c284331c020d344804003829202ac00280f102b6165400080070d4e0de400180f703ba137c164813d1fba240448d88f710fa085c4c78d4b003619ec292400381560de400280f102b6165400080070d4e002427081170ba6002c7b18d0d00064114058896d021a246c47b861f114e05fc1e88d9d0cc61c54098832d02a1002e00080070d4e028400a819702d608fa004c0ab0002001c353851306f20014078859500fe07f405680b3078e0514015813506b23434201896d12ce1c643908723113e2f9c3478ff51c1204540e585650126172c7784007828e02ac00280f1001a1634000800901ee002c3fb800706f21ccc3ca896b027206ac07986af1445001e055800b001e002407b8011026a0014078800d0b1a138405185e3000e041c0f088a704fe23cc47b840710e622344b68efb01a615bc3d780d1062a04bc06b8191095a026c0b082790162031c2e7805f08ea1f32003c0ab000e083c00584d900021abc006800901ee178c3fb800f000a03c42c680d70472155c013826303463344112833301c20392003c00b0fee000439580070dfa1abc70f8100801702ac0078009000a03c4006858d09c200040ee800b0e661e543cc820f078e08940f58c5f080a38a40d3400b8156002400281dd02b6003c07b8011026a03c4006858d09c2028c1bc81b9012a021c822816706be246c4bc82a68013002401480ab01460014078800d0b1a0004004840b03c2229c47c8b8f0022041c47b896d0f5e0c544128145001e000420589fb0fee035c256819100f61e7413b83b101c60e2a004c0ab00220034051800501e2056c00581071cda23dc4b68008801702ac0ad8011001e04d400280f1001a163427080a300023e5c4ae8145041e0de430c817d0ba6015c4b3828d051638fc391872117ce118c704800a8023052405580050002036439586e300221fdc00381e10f2a0de4007813501e200342c684e1002603dc2f188a711ee04da009c0d90002004439586e30f3a0f1c3fb800713f61e541bc800f026a003400280f100f600f407181cb02aa1cf43528f4521ea084426b8f2a802302ac0a4800f01b21e541bc80a30dde1bc43728135000a03c4006858d09c20004345815b0ba6025409b810711ee3e5c07b801900ca0bec4b3804a801f051c055800f000a03c4006858d00021e9c4b68011020e1abc009809f06f1004647b8011028a24a400780a3000a2094078401381560014078858d0f4e259c5f3896d124e03f4000801301ee380c135840513e5004e07e8001083e0a8a008c0ab000a) (q (ReplayFast.packedGroup 1 0x1a9c004811500061fdc00080070d4e028406b819100661cd465880cb0e0e064c26b8d9d0c960fbc0bc80bd0135002600380350001000e0558001000e) (ReplayFast.packedGroup 0 0x76051c0028001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  intro h32 h44 h52 h56 h58 h59 h64 h76 h84 h122 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3317,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z977 u52 52),Z3967,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1744,Z2419⟩,⟨⟨Z315,Z3531,Z315,Z315⟩,⟨(R u57 Z1220 57),(R Z4050 u32 32),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1921 6),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u76 Z574 76),Z3718,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1434,Z4114,Z1434,Z1434⟩,Z2154,Z2785⟩,⟨⟨(R (R Z760 u12 12) u32 32),Z3886,(R (R Z760 u12 12) u32 32),(R (R Z760 u12 12) u32 32)⟩,Z1581,Z2329,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3353,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u6 Z1065 6),Z3985,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1780,(R Z2459 u64 64)⟩,⟨⟨(R u1 Z383 1),Z3577,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1277,Z4066,Z1277,Z1277⟩,(R u7 Z1965 7),(R Z2643 u113 113)⟩,⟨⟨Z618,Z3763,Z618,Z618⟩,⟨Z1499,Z4130,Z1499,Z1499⟩,(R (R Z2195 u44 44) u59 59),Z2820⟩,⟨⟨(R u65 Z821 65),Z3916,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1624,Z2351,(R u125 Z3155 125)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3415,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u70 Z1103 70),Z4001,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1823 u44 44) u52 52),Z2476⟩,⟨⟨Z453,Z3606,Z453,Z453⟩,⟨Z1336,Z4082,Z1336,Z1336⟩,(R u71 Z2003 71),(R Z2697 u84 84)⟩,⟨⟨(R u70 Z667 70),Z3805,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1522,Z4146,Z1522,Z1522⟩,(R u76 Z2256 76),Z2850⟩,⟨⟨Z889,(R Z3932 u56 56),Z889,Z889⟩,(R u1 Z1653 1),Z2376,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3473,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u71 Z1148 71),(R Z4034 u84 84),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1866,(R u57 Z2506 57)⟩,⟨⟨(R u76 Z506 76),Z3661,(R u76 Z506 76),(R u76 Z506 76)⟩,⟨(R (R (R Z1398 u12 12) u32 32) u60 60),(R (R Z4098 u32 32) u56 56),(R (R (R Z1398 u12 12) u32 32) u60 60),(R (R (R Z1398 u12 12) u32 32) u60 60)⟩,(R u57 Z2070 57),(R Z2749 u113 113)⟩,⟨⟨(R u7 Z701 7),Z3861,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1553,(R (R Z4162 u56 56) u60 60),Z1553,Z1553⟩,Z2280,Z2901⟩,⟨⟨Z937,Z3951,Z937,Z937⟩,Z1710,Z2393,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3321,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1022,(R Z3971 u56 56),Z1022,Z1022⟩,Z1749,Z2427⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3546,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u57 Z1229 57),Z4054,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1935 70),(R Z2593 u122 122)⟩,⟨⟨(R u76 Z578 76),Z3733,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1450 u61 61),Z4118,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R (R Z2164 u105 105) u122 122),Z2792⟩,⟨⟨Z775,Z3901,Z775,Z775⟩,Z1585,Z2333,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3376,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u6 Z1074 6),(R Z3989 u32 32),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1789,Z2463⟩,⟨⟨(R u65 Z396 65),Z3582,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1292 u58 58),Z4070,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1974 7),Z2675⟩,⟨⟨Z633,Z3778,Z633,Z633⟩,⟨Z1508,Z4134,Z1508,Z1508⟩,Z2214,(R Z2829 u56 56)⟩,⟨⟨Z845,Z3920,Z845,Z845⟩,Z1629,Z2358,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3424,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u7 Z1120 7),Z4005,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1827,Z2484⟩,⟨⟨(R u76 Z460 76),Z3620,(R u76 Z460 76),(R u76 Z460 76)⟩,⟨(R Z1348 u59 59),(R Z4086 u56 56),(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2016,Z2701⟩,⟨⟨(R u70 Z674 70),Z3817,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1529,(R Z4150 u60 60),Z1529,Z1529⟩,Z2260,Z2858⟩,⟨⟨(R Z897 u84 84),Z3936,(R Z897 u84 84),(R Z897 u84 84)⟩,(R u65 Z1670 65),Z2380,(R u125 Z3240 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3491,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u71 Z1155 71),(R Z4038 u84 84),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1880,Z2548⟩,⟨⟨Z516,Z3670,Z516,Z516⟩,⟨Z1405,Z4102,Z1405,Z1405⟩,(R u57 Z2078 57),Z2760⟩,⟨⟨(R u71 Z714 71),Z3874,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1562,(R Z4166 u60 60),Z1562,Z1562⟩,Z2289,Z2907⟩,⟨⟨(R Z947 u84 84),Z3955,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1721,Z2398,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3331,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1043,Z3975,Z1043,Z1043⟩,Z1760,Z2432⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3564,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u57 Z1235 57),Z4058,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1946 70),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z592,Z3741,Z592,Z592⟩,⟨(R Z1454 u61 61),Z4122,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R Z2169 u122 122),Z2797⟩,⟨⟨(R u76 Z784 76),Z3908,(R u76 Z784 76),(R u76 Z784 76)⟩,Z1616,Z2339,(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3384,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u70 Z1086 70),Z3993,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1798,Z2468⟩,⟨⟨Z421,Z3591,Z421,Z421⟩,⟨Z1312,(R Z4074 u60 60),Z1312,Z1312⟩,(R u71 Z1988 71),Z2681⟩,⟨⟨(R u6 Z642 6),Z3784,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1512,Z4138,Z1512,Z1512⟩,(R Z2221 u123 123),Z2836⟩,⟨⟨Z856,Z3924,Z856,Z856⟩,Z1636,Z2362,(R u125 Z3192 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3441,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u7 Z1127 7),(R Z4009 u60 60),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1837,(R u57 Z2490 57)⟩,⟨⟨Z474,Z3642,Z474,Z474⟩,⟨Z1365,(R Z4090 u32 32),Z1365,Z1365⟩,Z2040,Z2707⟩,⟨⟨Z682,Z3830,Z682,Z682⟩,⟨Z1533,(R Z4154 u56 56),Z1533,Z1533⟩,(R u76 Z2264 76),Z2891⟩,⟨⟨Z902,Z3940,Z902,Z902⟩,Z1693,Z2384,(R u125 Z3253 125)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3510,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1164,(R Z4042 u84 84),Z1164,Z1164⟩,(R Z1900 u69 69),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u76 Z556 76),Z3696,(R u76 Z556 76),(R u76 Z556 76)⟩,⟨(R u76 Z1413 76),Z4106,(R u76 Z1413 76),(R u76 Z1413 76)⟩,Z2117,Z2771⟩,⟨⟨(R u71 Z723 71),Z3878,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1566,(R Z2300 u61 61),Z2911⟩,⟨⟨Z954,Z3959,Z954,Z954⟩,Z1727,Z2410,Z3307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3339,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1055 u69 69),(R Z3981 u84 84),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1774,Z2437⟩,⟨⟨(R u1 Z376 1),Z3570,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1271,Z4062,Z1271,Z1271⟩,(R u70 Z1951 70),(R Z2620 u59 59)⟩,⟨⟨(R Z602 u5 5),Z3758,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1487,Z4126,Z1487,Z1487⟩,(R (R Z2191 u44 44) u59 59),Z2806⟩,⟨⟨(R u1 Z802 1),Z3912,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1620,Z2343,(R u125 (R u121 Z3144 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3390,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u70 Z1097 70),Z3997,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1806,Z2472⟩,⟨⟨(R Z443 u12 12),Z3596,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4078,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u71 Z1997 71),Z2690⟩,⟨⟨(R u6 Z651 6),Z3791,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1517,Z4142,Z1517,Z1517⟩,Z2252,Z2840⟩,⟨⟨Z868,Z3928,Z868,Z868⟩,Z1640,Z2369,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3469,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1139 71),Z4013,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1850,(R u57 Z2499 57)⟩,⟨⟨(R Z496 u12 12),Z3654,(R Z496 u12 12),(R Z496 u12 12)⟩,⟨(R Z1373 u123 123),(R Z4094 u32 32),(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2054,(R Z2721 u61 61)⟩,⟨⟨(R u7 Z694 7),Z3839,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1547,(R Z4158 u56 56),Z1547,Z1547⟩,(R u76 Z2268 76),Z2896⟩,⟨⟨Z913,Z3947,Z913,Z913⟩,Z1701,Z2388,Z3295⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3517,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1204,(R Z4046 u84 84),Z1204,Z1204⟩,(R u6 Z1912 6),Z2579⟩,⟨⟨(R u76 Z565 76),Z3712,(R u76 Z565 76),(R u76 Z565 76)⟩,⟨(R Z1423 u84 84),(R Z4110 u60 60),(R Z1423 u84 84),(R Z1423 u84 84)⟩,(R (R Z2140 u44 44) u58 58),Z2781⟩,⟨⟨(R u71 Z730 71),Z3882,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1571,(R u125 Z2312 125),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z973 u52 52),Z3963,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1736,Z2414,Z3311⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3318,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1004,Z3968,Z1004,Z1004⟩,Z1745,Z2420⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3534,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u57 Z1223 57),Z4051,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1923 6),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u76 Z575 76),Z3719,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1439,Z4115,Z1439,Z1439⟩,Z2156,Z2786⟩,⟨⟨(R u76 Z766 76),Z3895,(R u76 Z766 76),(R u76 Z766 76)⟩,Z1582,Z2330,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3372,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u6 Z1067 6),Z3986,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1783,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u1 Z385 1),Z3578,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1281,Z4067,Z1281,Z1281⟩,(R u7 Z1967 7),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z619,Z3767,Z619,Z619⟩,⟨Z1500,Z4131,Z1500,Z1500⟩,(R Z2196 u59 59),Z2821⟩,⟨⟨(R u65 Z824 65),Z3917,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1625,Z2353,Z3158⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3417,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1105,Z4002,Z1105,Z1105⟩,(R (R Z1824 u44 44) u52 52),Z2477⟩,⟨⟨Z454,Z3610,Z454,Z454⟩,⟨(R Z1344 u59 59),Z4083,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z2004 71),(R Z2698 u84 84)⟩,⟨⟨(R u70 Z668 70),Z3806,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1523,Z4147,Z1523,Z1523⟩,Z2257,Z2853⟩,⟨⟨(R Z892 u84 84),(R Z3933 u60 60),(R Z892 u84 84),(R Z892 u84 84)⟩,(R u1 Z1655 1),Z2377,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3477,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u71 Z1150 71),(R (R Z4035 u32 32) u84 84),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1869,Z2511⟩,⟨⟨(R u76 Z507 76),Z3663,(R u76 Z507 76),(R u76 Z507 76)⟩,⟨(R (R (R Z1400 u12 12) u32 32) u60 60),(R (R Z4099 u32 32) u60 60),(R (R (R Z1400 u12 12) u32 32) u60 60),(R (R (R Z1400 u12 12) u32 32) u60 60)⟩,(R u57 Z2072 57),Z2753⟩,⟨⟨(R u7 Z703 7),Z3866,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1555 u32 32),(R Z4163 u56 56),(R Z1555 u32 32),(R Z1555 u32 32)⟩,Z2281,Z2902⟩,⟨⟨Z939,Z3952,Z939,Z939⟩,Z1715,Z2394,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3323,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1027 u5 5),(R Z3972 u56 56),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1751,Z2429⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3550,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u57 Z1231 57),Z4055,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u70 Z1938 70),Z2594⟩,⟨⟨(R u76 Z579 76),Z3735,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1451 u61 61),(R Z4119 u56 56),(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R (R Z2166 u105 105) u122 122),Z2793⟩,⟨⟨(R u76 Z777 76),(R Z3905 u84 84),(R u76 Z777 76),(R u76 Z777 76)⟩,Z1586,Z2334,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3378,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u6 Z1076 6),(R Z3990 u32 32),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1794,Z2464⟩,⟨⟨(R u65 Z399 65),Z3583,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1293 u58 58),Z4071,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1976 7),Z2676⟩,⟨⟨(R u6 Z635 6),Z3780,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1509,Z4135,Z1509,Z1509⟩,(R (R Z2217 u105 105) u123 123),Z2833⟩,⟨⟨Z847,Z3921,Z847,Z847⟩,Z1630,Z2359,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3425,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u7 Z1122 7),Z4006,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1828,Z2485⟩,⟨⟨(R u76 Z463 76),Z3632,(R u76 Z463 76),(R u76 Z463 76)⟩,⟨Z1353,(R Z4087 u60 60),Z1353,Z1353⟩,Z2022,Z2703⟩,⟨⟨(R u70 Z676 70),Z3818,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1530,Z4151,Z1530,Z1530⟩,Z2261,Z2887⟩,⟨⟨Z898,Z3937,Z898,Z898⟩,(R u65 Z1673 65),Z2381,(R u125 Z3241 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3505,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1156 71),(R Z4039 u84 84),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1884,Z2551⟩,⟨⟨Z519,Z3689,Z519,Z519⟩,⟨(R u76 Z1407 76),Z4103,(R u76 Z1407 76),(R u76 Z1407 76)⟩,(R u57 Z2080 57),Z2761⟩,⟨⟨(R u71 Z717 71),Z3875,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1563,Z4167,Z1563,Z1563⟩,Z2294,Z2908⟩,⟨⟨(R Z948 u84 84),Z3956,(R Z948 u84 84),(R Z948 u84 84)⟩,Z1722,Z2399,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3333,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1051 u69 69),Z3976,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1763,Z2433⟩,⟨⟨Z368,Z3566,Z368,Z368⟩,⟨Z1237,(R Z4059 u56 56),Z1237,Z1237⟩,(R u70 Z1947 70),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z596,Z3746,Z596,Z596⟩,⟨(R Z1475 u89 89),Z4123,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2170,Z2800⟩,⟨⟨Z789,Z3909,Z789,Z789⟩,Z1617,Z2340,(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3385,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z1089 70),Z3994,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1799,Z2469⟩,⟨⟨Z431,Z3593,Z431,Z431⟩,⟨(R (R Z1317 u89 89) u122 122),Z4075,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u71 Z1991 71),Z2684⟩,⟨⟨(R u6 Z644 6),Z3786,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1513,Z4139,Z1513,Z1513⟩,(R (R Z2222 u105 105) u123 123),Z2837⟩,⟨⟨Z858,Z3925,Z858,Z858⟩,Z1637,Z2366,(R u125 Z3193 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3443,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u7 Z1129 7),(R Z4010 u60 60),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1839,(R u57 Z2493 57)⟩,⟨⟨Z490,Z3651,Z490,Z490⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z4091 u32 32),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z2043,Z2710⟩,⟨⟨Z686,Z3833,Z686,Z686⟩,⟨Z1534,(R Z4155 u60 60),Z1534,Z1534⟩,(R u76 Z2265 76),Z2892⟩,⟨⟨Z903,Z3942,Z903,Z903⟩,Z1695,Z2385,Z3257⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3512,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R (R Z1187 u32 32) u56 56),(R Z4043 u84 84),(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,(R Z1901 u69 69),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u76 Z557 76),Z3707,(R u76 Z557 76),(R u76 Z557 76)⟩,⟨Z1414,Z4107,Z1414,Z1414⟩,Z2124,(R Z2776 u56 56)⟩,⟨⟨(R u71 Z726 71),Z3879,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1567,(R Z2301 u61 61),(R u57 Z2926 57)⟩,⟨⟨Z959,Z3960,Z959,Z959⟩,Z1730,Z2411,Z3308⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3341,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1056 u69 69),(R Z3982 u84 84),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1775,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u1 Z377 1),Z3572,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1272,Z4063,Z1272,Z1272⟩,Z1952,Z2627⟩,⟨⟨Z607,Z3759,Z607,Z607⟩,⟨Z1488,Z4127,Z1488,Z1488⟩,(R Z2192 u44 44),Z2817⟩,⟨⟨(R u1 Z806 1),(R Z3913 u32 32),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1621,Z2345,(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3410,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z1099 70),Z3998,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1812,Z2473⟩,⟨⟨(R u76 Z448 76),Z3598,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨(R Z1321 u122 122),Z4079,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1999 71),Z2694⟩,⟨⟨(R u6 Z653 6),Z3792,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1518,(R Z4143 u56 56),Z1518,Z1518⟩,(R u76 Z2253 76),Z2841⟩,⟨⟨Z876,Z3929,Z876,Z876⟩,(R u1 Z1644 1),Z2371,Z3211⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3470,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u71 Z1142 71),Z4014,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1851,(R u57 Z2502 57)⟩,⟨⟨(R u76 Z501 76),Z3656,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4095 u32 32),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2059,(R Z2722 u61 61)⟩,⟨⟨(R u7 Z695 7),Z3840,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1549,(R Z4159 u60 60),Z1549,Z1549⟩,(R u76 Z2269 76),Z2897⟩,⟨⟨Z916,Z3948,Z916,Z916⟩,Z1704,Z2389,Z3296⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3519,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1210 u84 84),(R Z4047 u84 84),(R Z1210 u84 84),(R Z1210 u84 84)⟩,(R u6 Z1915 6),Z2580⟩,⟨⟨(R u76 Z566 76),Z3713,(R u76 Z566 76),(R u76 Z566 76)⟩,⟨Z1428,Z4111,Z1428,Z1428⟩,(R (R Z2141 u44 44) u58 58),Z2782⟩,⟨⟨(R u71 Z732 71),Z3883,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1572,(R u125 Z2316 125),Z3095⟩,⟨⟨(R Z974 u52 52),Z3964,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1741,Z2415,Z3312⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3319,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1013,Z3969,Z1013,Z1013⟩,Z1746,Z2421⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3539,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u57 Z1225 57),Z4052,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1924 6),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u76 Z576 76),Z3721,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1440,Z4116,Z1440,Z1440⟩,Z2158,Z2790⟩,⟨⟨(R u76 Z771 76),Z3897,(R u76 Z771 76),(R u76 Z771 76)⟩,Z1583,Z2331,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3373,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u6 Z1071 6),Z3987,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1784,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u1 Z386 1),Z3579,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1283,Z4068,Z1283,Z1283⟩,(R u7 Z1968 7),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z627 u69 69),Z3775,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1502 u32 32),Z4132,(R Z1502 u32 32),(R Z1502 u32 32)⟩,Z2201,Z2823⟩,⟨⟨(R u65 Z830 65),Z3918,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1626,Z2356,Z3178⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3420,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1110,Z4003,Z1110,Z1110⟩,(R (R Z1825 u44 44) u52 52),Z2482⟩,⟨⟨Z457,Z3611,Z457,Z457⟩,⟨(R Z1345 u59 59),Z4084,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2005,(R Z2699 u84 84)⟩,⟨⟨(R u70 Z670 70),Z3808,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1525,Z4148,Z1525,Z1525⟩,(R u76 Z2258 76),Z2854⟩,⟨⟨(R Z894 u84 84),(R Z3934 u60 60),(R Z894 u84 84),(R Z894 u84 84)⟩,(R u1 Z1656 1),Z2378,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3483,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u71 Z1152 71),(R Z4036 u84 84),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1874 u5 5),Z2541⟩,⟨⟨(R u76 Z510 76),Z3665,(R u76 Z510 76),(R u76 Z510 76)⟩,⟨Z1402,(R Z4100 u32 32),Z1402,Z1402⟩,(R u57 Z2074 57),Z2758⟩,⟨⟨(R u7 Z704 7),Z3868,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1559 u32 32),(R Z4164 u56 56),(R Z1559 u32 32),(R Z1559 u32 32)⟩,Z2283,Z2904⟩,⟨⟨Z942,(R Z3953 u32 32),Z942,Z942⟩,Z1716,Z2395,Z3301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3327,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1034,(R Z3973 u60 60),Z1034,Z1034⟩,Z1752,Z2430⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3559,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u57 Z1232 57),Z4056,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u70 Z1940 70),Z2606⟩,⟨⟨Z580,Z3737,Z580,Z580⟩,⟨(R Z1452 u61 61),(R Z4120 u60 60),(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R (R Z2167 u105 105) u122 122),Z2794⟩,⟨⟨(R u76 Z778 76),(R Z3906 u84 84),(R u76 Z778 76),(R u76 Z778 76)⟩,Z1614,Z2335,(R u125 (R u121 Z3132 121) 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3380,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u6 Z1077 6),Z3991,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1795,Z2466⟩,⟨⟨(R u65 Z405 65),Z3585,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1294 u58 58),Z4072,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1977 7),Z2678⟩,⟨⟨(R u6 Z638 6),Z3782,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1510,(R Z4136 u56 56),Z1510,Z1510⟩,(R (R Z2219 u105 105) u123 123),Z2834⟩,⟨⟨Z849,Z3922,Z849,Z849⟩,Z1634,Z2360,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3427,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u7 Z1124 7),(R Z4007 u56 56),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1835,Z2486⟩,⟨⟨Z466,Z3633,Z466,Z466⟩,⟨Z1354,Z4088,Z1354,Z1354⟩,(R Z2034 u56 56),Z2704⟩,⟨⟨(R u70 Z677 70),Z3823,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1531,Z4152,Z1531,Z1531⟩,(R u76 Z2262 76),Z2889⟩,⟨⟨Z899,Z3938,Z899,Z899⟩,(R u65 Z1679 65),Z2382,(R u125 Z3251 125)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3508,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1158,(R Z4040 u84 84),Z1158,Z1158⟩,Z1886,Z2560⟩,⟨⟨Z526,Z3690,Z526,Z526⟩,⟨Z1408,Z4104,Z1408,Z1408⟩,(R u57 Z2081 57),Z2762⟩,⟨⟨(R u71 Z720 71),Z3876,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1564,(R Z2297 u61 61),Z2909⟩,⟨⟨(R Z949 u84 84),Z3957,(R Z949 u84 84),(R Z949 u84 84)⟩,Z1724,Z2401,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3335,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1053 u69 69),Z3977,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1768,Z2434⟩,⟨⟨(R u1 Z370 1),Z3568,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1269,(R Z4060 u60 60),Z1269,Z1269⟩,(R u70 Z1949 70),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z599,Z3749,Z599,Z599⟩,⟨Z1481,Z4124,Z1481,Z1481⟩,Z2181,Z2801⟩,⟨⟨Z792,Z3910,Z792,Z792⟩,Z1618,Z2341,(R u125 (R u121 Z3142 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3386,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u70 Z1091 70),Z3995,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1800,Z2470⟩,⟨⟨Z440,Z3594,Z440,Z440⟩,⟨(R (R Z1318 u89 89) u122 122),Z4076,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u71 Z1993 71),Z2685⟩,⟨⟨(R u6 Z647 6),Z3787,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1514,Z4140,Z1514,Z1514⟩,Z2250,Z2838⟩,⟨⟨Z860,Z3926,Z860,Z860⟩,Z1638,Z2367,(R u125 Z3194 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3445,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u7 Z1130 7),Z4011,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1844,(R u57 Z2496 57)⟩,⟨⟨Z493,Z3652,Z493,Z493⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z4092 u32 32),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z2045,Z2712⟩,⟨⟨(R u7 Z688 7),Z3835,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1545,Z4156,Z1545,Z1545⟩,Z2266,Z2893⟩,⟨⟨Z905,(R Z3945 u84 84),Z905,Z905⟩,Z1696,Z2386,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3514,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1191,(R (R Z4044 u56 56) u84 84),Z1191,Z1191⟩,Z1905,(R Z2566 u58 58)⟩,⟨⟨(R u76 Z559 76),Z3708,(R u76 Z559 76),(R u76 Z559 76)⟩,⟨(R u76 Z1417 76),Z4108,(R u76 Z1417 76),(R u76 Z1417 76)⟩,Z2126,(R Z2779 u56 56)⟩,⟨⟨(R u71 Z727 71),Z3880,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1569,(R Z2302 u61 61),(R u57 Z2927 57)⟩,⟨⟨Z965,Z3961,Z965,Z965⟩,Z1731,Z2412,Z3309⟩⟩⟩,⟨⟨⟨⟨Z35,Z3351,Z35,Z35⟩,⟨Z1057,Z3983,Z1057,Z1057⟩,Z1777,(R Z2457 u44 44)⟩,⟨⟨(R u1 Z379 1),Z3574,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1274,(R Z4064 u32 32),Z1274,Z1274⟩,Z1958,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z609,Z3760,Z609,Z609⟩,⟨Z1490,(R Z4128 u56 56),Z1490,Z1490⟩,(R (R Z2193 u44 44) u59 59),Z2818⟩,⟨⟨(R u1 Z811 1),(R Z3914 u32 32),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1622,Z2346,(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3412,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u70 Z1100 70),Z3999,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1820 u44 44) u52 52),Z2474⟩,⟨⟨(R u76 Z450 76),Z3602,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨Z1322,Z4080,Z1322,Z1322⟩,(R u71 Z2000 71),(R Z2695 u84 84)⟩,⟨⟨(R u70 Z661 70),Z3801,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1519,(R Z4144 u60 60),Z1519,Z1519⟩,Z2254,Z2844⟩,⟨⟨Z878,Z3930,Z878,Z878⟩,(R u1 Z1647 1),Z2372,Z3231⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3471,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u71 Z1144 71),(R Z4032 u84 84),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1852,(R u57 Z2503 57)⟩,⟨⟨(R u76 Z503 76),Z3658,(R u76 Z503 76),(R u76 Z503 76)⟩,⟨Z1375,(R Z4096 u32 32),Z1375,Z1375⟩,Z2060,(R Z2725 u61 61)⟩,⟨⟨(R u7 Z697 7),Z3841,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1550,Z4160,Z1550,Z1550⟩,Z2270,Z2898⟩,⟨⟨Z924,Z3949,Z924,Z924⟩,Z1705,Z2390,Z3297⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3522,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1212 u84 84),Z4048,(R Z1212 u84 84),(R Z1212 u84 84)⟩,(R u6 Z1918 6),Z2583⟩,⟨⟨(R u76 Z569 76),Z3715,(R u76 Z569 76),(R u76 Z569 76)⟩,⟨Z1430,Z4112,Z1430,Z1430⟩,(R Z2142 u58 58),Z2783⟩,⟨⟨Z735,Z3884,Z735,Z735⟩,Z1578,(R u125 Z2318 125),Z3096⟩,⟨⟨(R Z975 u52 52),Z3965,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1742,Z2416,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3320,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1019,Z3970,Z1019,Z1019⟩,Z1748,Z2425⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3545,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u57 Z1226 57),Z4053,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1925 6),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u76 Z577 76),Z3722,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1442,Z4117,Z1442,Z1442⟩,Z2161,Z2791⟩,⟨⟨(R u76 Z772 76),Z3900,(R u76 Z772 76),(R u76 Z772 76)⟩,Z1584,Z2332,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3375,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u6 Z1073 6),Z3988,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1786,Z2462⟩,⟨⟨Z391,Z3581,Z391,Z391⟩,⟨(R Z1291 u58 58),Z4069,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1971 7),Z2674⟩,⟨⟨(R Z628 u69 69),Z3776,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1505 u32 32),Z4133,(R Z1505 u32 32),(R Z1505 u32 32)⟩,Z2203,Z2824⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3919,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1627,Z2357,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3422,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u7 Z1116 7),Z4004,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1826,Z2483⟩,⟨⟨(R u76 Z459 76),Z3613,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨(R Z1346 u59 59),Z4085,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2011,Z2700⟩,⟨⟨(R u70 Z673 70),Z3816,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1526,(R Z4149 u56 56),Z1526,Z1526⟩,(R u76 Z2259 76),Z2856⟩,⟨⟨(R Z895 u84 84),Z3935,(R Z895 u84 84),(R Z895 u84 84)⟩,(R u1 Z1659 1),Z2379,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3486,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u71 Z1153 71),(R Z4037 u84 84),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1875 u5 5),Z2547⟩,⟨⟨Z512,Z3666,Z512,Z512⟩,⟨(R u76 Z1404 76),(R Z4101 u32 32),(R u76 Z1404 76),(R u76 Z1404 76)⟩,(R u57 Z2076 57),Z2759⟩,⟨⟨(R u7 Z706 7),Z3873,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1561,(R Z4165 u60 60),Z1561,Z1561⟩,Z2287,Z2906⟩,⟨⟨(R Z945 u84 84),(R Z3954 u32 32),(R Z945 u84 84),(R Z945 u84 84)⟩,Z1720,Z2396,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1035,(R Z3974 u60 60),Z1035,Z1035⟩,Z1754,Z2431⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3563,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u57 Z1234 57),Z4057,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1944 70),Z2607⟩,⟨⟨Z590,Z3739,Z590,Z590⟩,⟨(R Z1453 u61 61),Z4121,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R (R Z2168 u105 105) u122 122),Z2796⟩,⟨⟨Z781,Z3907,Z781,Z781⟩,Z1615,Z2336,(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3382,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,Z3992,Z1079,Z1079⟩,Z1796,Z2467⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3589,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1295 u58 58),(R Z4073 u56 56),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1978 7),Z2679⟩,⟨⟨(R u6 Z641 6),Z3783,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1511,(R Z4137 u60 60),Z1511,Z1511⟩,(R (R Z2220 u105 105) u123 123),Z2835⟩,⟨⟨Z854,Z3923,Z854,Z854⟩,Z1635,Z2361,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3428,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u7 Z1126 7),(R Z4008 u56 56),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1836,Z2487⟩,⟨⟨Z472,Z3641,Z472,Z472⟩,⟨Z1356,Z4089,Z1356,Z1356⟩,(R Z2035 u56 56),Z2706⟩,⟨⟨(R u70 Z679 70),Z3824,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1532,Z4153,Z1532,Z1532⟩,Z2263,Z2890⟩,⟨⟨Z900,Z3939,Z900,Z900⟩,(R (R Z1687 u105 105) u113 113),Z2383,(R u125 Z3252 125)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3509,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1163,(R Z4041 u84 84),Z1163,Z1163⟩,Z1890,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u76 Z554 76),Z3691,(R u76 Z554 76),(R u76 Z554 76)⟩,⟨(R u76 Z1411 76),Z4105,(R u76 Z1411 76),(R u76 Z1411 76)⟩,(R u57 Z2083 57),Z2770⟩,⟨⟨(R u71 Z721 71),Z3877,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1565,(R Z2299 u61 61),Z2910⟩,⟨⟨Z953,Z3958,Z953,Z953⟩,Z1725,Z2409,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3337,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1054 u69 69),Z3978,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1769,Z2435⟩,⟨⟨(R u1 Z373 1),Z3569,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1270,Z4061,Z1270,Z1270⟩,(R u70 Z1950 70),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z601 u5 5),Z3756,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1486,Z4125,Z1486,Z1486⟩,Z2185,Z2804⟩,⟨⟨(R u1 Z798 1),Z3911,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1619,Z2342,(R u125 (R u121 Z3143 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3388,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u70 Z1095 70),Z3996,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1803,Z2471⟩,⟨⟨(R Z442 u12 12),Z3595,(R Z442 u12 12),(R Z442 u12 12)⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4077 u32 32),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u71 Z1994 71),Z2687⟩,⟨⟨(R u6 Z650 6),Z3789,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1516,Z4141,Z1516,Z1516⟩,Z2251,Z2839⟩,⟨⟨Z863,Z3927,Z863,Z863⟩,Z1639,Z2368,Z3198⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3446,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1132,Z4012,Z1132,Z1132⟩,Z1846,(R u57 Z2497 57)⟩,⟨⟨(R Z495 u12 12),Z3653,(R Z495 u12 12),(R Z495 u12 12)⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4093 u32 32),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z2051,Z2713⟩,⟨⟨(R u7 Z691 7),Z3837,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1546,Z4157,Z1546,Z1546⟩,(R u76 Z2267 76),Z2895⟩,⟨⟨Z907,(R Z3946 u84 84),Z907,Z907⟩,Z1698,Z2387,Z3291⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3515,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1198,(R (R Z4045 u60 60) u84 84),Z1198,Z1198⟩,(R u6 Z1909 6),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u76 Z560 76),Z3710,(R u76 Z560 76),(R u76 Z560 76)⟩,⟨(R u76 Z1420 76),(R Z4109 u56 56),(R u76 Z1420 76),(R u76 Z1420 76)⟩,(R (R Z2138 u44 44) u58 58),Z2780⟩,⟨⟨(R u71 Z729 71),Z3881,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1570,(R u125 Z2305 125),(R u57 Z2928 57)⟩,⟨⟨Z972,Z3962,Z972,Z972⟩,Z1733,Z2413,Z3310⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3352,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u6 Z1063 6),Z3984,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1778,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u1 Z382 1),Z3575,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1275,Z4065,Z1275,Z1275⟩,(R u7 Z1962 7),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z612,Z3762,Z612,Z612⟩,⟨Z1491,(R Z4129 u60 60),Z1491,Z1491⟩,(R (R Z2194 u44 44) u59 59),Z2819⟩,⟨⟨Z814,Z3915,Z814,Z814⟩,Z1623,Z2348,(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3413,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u70 Z1102 70),Z4000,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1822 u52 52),Z2475⟩,⟨⟨(R u76 Z451 76),Z3603,(R u76 Z451 76),(R u76 Z451 76)⟩,⟨Z1334,Z4081,Z1334,Z1334⟩,(R u71 Z2002 71),(R Z2696 u84 84)⟩,⟨⟨(R u70 Z664 70),Z3803,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1520,Z4145,Z1520,Z1520⟩,Z2255,Z2849⟩,⟨⟨Z880,(R Z3931 u56 56),Z880,Z880⟩,(R u1 Z1650 1),Z2374,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3472,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z1146 71),(R Z4033 u84 84),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1860,(R u57 Z2505 57)⟩,⟨⟨(R u76 Z504 76),Z3660,(R u76 Z504 76),(R u76 Z504 76)⟩,⟨Z1377,(R Z4097 u32 32),Z1377,Z1377⟩,(R u57 Z2067 57),(R Z2726 u61 61)⟩,⟨⟨(R u7 Z700 7),Z3854,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1552,Z4161,Z1552,Z1552⟩,Z2276,Z2899⟩,⟨⟨Z935,Z3950,Z935,Z935⟩,Z1707,Z2392,Z3298⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3524,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1215 u84 84),Z4049,(R Z1215 u84 84),(R Z1215 u84 84)⟩,(R u6 Z1920 6),Z2586⟩,⟨⟨(R u76 Z570 76),Z3716,(R u76 Z570 76),(R u76 Z570 76)⟩,⟨Z1431,Z4113,Z1431,Z1431⟩,(R (R Z2143 u44 44) u58 58),Z2784⟩,⟨⟨Z739,Z3885,Z739,Z739⟩,Z1579,(R Z2324 u105 105),Z3098⟩,⟨⟨(R Z976 u52 52),Z3966,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1743,Z2418,Z3314⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
