import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15301640199) (lf 155655) (lf 155655)) (lf 4228243499) (lf 1744981) (lf 1957999)) (node (node (lf 139273) (lf 15301640232) (lf 139273) (lf 139273)) (lf 8120508441) (lf 14967070875) (lf 901182)) (node (node (lf 972861642219094152) (lf 126458199326806) (lf 972861642219094152) (lf 972861642219094152)) (lf 112713432342723) (lf 1585320401457348640) (lf 3490115)) (node (lf 725166411895472272) (lf 1053962173263995074) (lf 57731273498665) (lf 3473779))) (node (node (node (lf 73733) (lf 12214255633) (lf 73733) (lf 73733)) (lf 3288703017) (lf 1540282755446358086) (lf 141303419363565)) (node (node (lf 10403111059) (lf 16107601972) (lf 10403111059) (lf 10403111059)) (lf 68723570860061) (lf 68725987057693) (lf 3326211)) (node (node (lf 1286173) (lf 136354475212896) (lf 1286173) (lf 1286173)) (lf 56629748359235) (lf 9445746397716005126304) (lf 3342673)) (node (lf 125905692565667) (lf 15906611405) (lf 136904835899593) (lf 3539325))) (node (node (node (lf 40134926082057) (lf 15436226662) (lf 40134926082057) (lf 40134926082057)) (lf 33538661834773) (lf 136903762043093) (lf 679987)) (node (node (lf 117110136316053) (lf 116560715481146) (lf 117110136316053) (lf 117110136316053)) (lf 516151) (lf 139103053717709) (lf 3211535)) (node (node (lf 14832607389) (lf 138555109113976) (lf 14832607389) (lf 14832607389)) (lf 8486430125394151096454) (lf 13134550210374361710628) (lf 3539291)) (node (lf 1035923583015338118) (lf 16040730831) (lf 13355938164705535475786) (lf 14362001413))) (node (node (node (lf 385041) (lf 119856968712216) (lf 385041) (lf 385041)) (lf 3691421737) (lf 136904298930329) (lf 138554170359994)) (node (node (lf 100615985488019) (lf 128656283091016) (lf 100615985488019) (lf 100615985488019)) (lf 1597507) (lf 6376087583) (lf 3227943)) (node (lf 14966579355) (lf 128106595131529) (lf 13208364209916567371846) (lf 3359079)) (node (lf 3020251173) (lf 123709085556937) (lf 132507057873125) (lf 1187975)))) (node (node (node (node (lf 9518817198302440767492) (lf 15704580202) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702699) (lf 12544200348022960848916) (lf 7449960495)) (node (node (lf 1187977) (lf 16643981352) (lf 1187977) (lf 1187977)) (lf 11584834534455804051482) (lf 53332555817045) (lf 141304224751857)) (node (node (lf 50031738724379) (lf 138552827412566) (lf 50031738724379) (lf 50031738724379)) (lf 125908377182403) (lf 141302345490653) (lf 3375433)) (node (lf 2886000675) (lf 5436448837) (lf 66527500738633) (lf 3408249))) (node (node (node (lf 1122437) (lf 13422362641) (lf 1122437) (lf 1122437)) (lf 131953275011216) (lf 12617996332616565440534) (lf 132507057856721)) (node (node (lf 46732801122323) (lf 109963377180726) (lf 46732801122323) (lf 46732801122323)) (lf 103916399665325) (lf 123709890978005) (lf 3482023)) (node (node (lf 4093878293) (lf 16107995236) (lf 4093878293) (lf 4093878293)) (lf 56630687883331) (lf 7181475939) (lf 3473749)) (node (lf 1026915284114751620) (lf 5436465223) (lf 1117020816129425608) (lf 1187845))) (node (node (node (lf 237585) (lf 1966225) (lf 237585) (lf 237585)) (lf 12148048020) (lf 123709622509721) (lf 141303956185305)) (node (node (lf 7822230220957683957892) (lf 125356808634426) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4228341807) (lf 9298154428528259072156) (lf 3326223)) (node (lf 2080595991) (lf 57729259987013) (lf 130307766132901) (lf 3342687)) (node (lf 58827831877675) (lf 14966972615) (lf 15906726091) (lf 15301640197))) (node (node (node (lf 9961593105864873607174) (lf 128653061865496) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 450585) (lf 9150562459341049888920) (lf 208915598639164)) (node (node (lf 6715326495144419672198) (lf 117661971955796) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 13356277955) (lf 123710025195735) (lf 3522861)) (node (lf 8191210140627843104918) (lf 8560262142083443769480) (lf 13208364209366475784230) (lf 3506535)) (node (lf 90673421238059478307651620) (lf 8855378520966094717072) (lf 139104127639781) (lf 12080021511)))) (node (node (node (node (lf 1204359) (lf 16644104312) (lf 1204359) (lf 1204359)) (lf 11745452199) (lf 119311307415701) (lf 132507192090855)) (node (node (lf 1204243) (lf 109963242962996) (lf 1204243) (lf 1204243)) (lf 855787295844155546) (lf 68725718605909) (lf 141304157634800)) (node (node (lf 10404368998033204142098) (lf 128657491050586) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 125908377247941) (lf 141302345474257) (lf 3490121)) (node (lf 11476967587) (lf 7315628109) (lf 132506789404901) (lf 3187075))) (node (node (node (lf 73735) (lf 14362001425) (lf 73735) (lf 73735)) (lf 3557187603) (lf 122609976533143) (lf 132506789224625)) (node (node (lf 86321931657363) (lf 123157516910646) (lf 86321931657363) (lf 86321931657363)) (lf 139100905971869) (lf 121510733455565) (lf 3178761)) (node (node (lf 10537361557) (lf 16108011622) (lf 10537361557) (lf 10537361557)) (lf 118211393167559) (lf 6913024035) (lf 3408215)) (node (lf 56628540153895) (lf 6375989323) (lf 61030211084387) (lf 1089576))) (node (node (node (lf 1286289) (lf 16912621692) (lf 1286289) (lf 1286289)) (lf 11437260579116744491030) (lf 123709622493385) (lf 16712007896)) (node (node (lf 47832447000599) (lf 136351925076026) (lf 47832447000599) (lf 47832447000599)) (lf 105015844192430) (lf 6510338139) (lf 3277077)) (node (lf 6375858207) (lf 12101532530700077023240) (lf 129757943210148) (lf 3490145)) (node (lf 10994736874783114616866) (lf 1712209) (lf 59930565189709) (lf 15704563818))) (node (node (node (lf 1302663) (lf 12080021544) (lf 1302663) (lf 1302663)) (lf 434217) (lf 12765570287955625001034) (lf 17249050845)) (node (node (lf 1253401) (lf 126458065109076) (lf 1253401) (lf 1253401)) (lf 1613893) (lf 123710025162911) (lf 3391803)) (node (lf 53328528777241) (lf 58829979639883) (lf 131407143297191) (lf 3457387)) (node (lf 11879686309) (lf 6107603027) (lf 132507057823949) (lf 12482723847)))) (node (node (node (node (lf 1597587) (lf 327697) (lf 1597587) (lf 1597587)) (lf 16040452263) (lf 118761551593620) (lf 1080995317913796814)) (node (node (lf 1812127763) (lf 123157382692916) (lf 1812127763) (lf 1812127763)) (lf 4094124061) (lf 53332555767885) (lf 3187075)) (node (node (lf 102815008776339) (lf 125359358771296) (lf 102815008776339) (lf 102815008776339)) (lf 8412670172895966150788) (lf 141302345441441) (lf 3342667)) (node (lf 55528088969251) (lf 14027432133) (lf 132506789404873) (lf 3416479))) (node (node (node (lf 1122439) (lf 15033171985) (lf 1122439) (lf 1122439)) (lf 3959840803) (lf 999917878962077846) (lf 9445818464107209818288)) (node (node (lf 117108525670547) (lf 16107618358) (lf 117108525670547) (lf 117108525670547)) (lf 1135011022429847708) (lf 139103322218709) (lf 3260685)) (node (node (lf 12684894365) (lf 136355146301546) (lf 12684894365) (lf 12684894365)) (lf 127007486173379) (lf 59930162520133) (lf 3359067)) (node (lf 127005338427555) (lf 7449862223) (lf 59930565173291) (lf 12214902838))) (node (node (node (lf 1679517) (lf 102264782405656) (lf 1679517) (lf 1679517)) (lf 12282282134) (lf 119311307448473) (lf 2072763)) (node (node (lf 118207768879251) (lf 119860189937736) (lf 118207768879251) (lf 118207768879251)) (lf 516157) (lf 6510338079) (lf 3195163)) (node (lf 12819112095) (lf 128106595147973) (lf 1892455) (lf 3424613)) (node (lf 1053944579064430763) (lf 12396644407632502292496) (lf 68726792429645) (lf 16644087928))) (node (node (node (lf 1695903) (lf 14227767336) (lf 1695903) (lf 1695903)) (lf 8120606761) (lf 14967087323) (lf 141304224653533)) (node (node (lf 119307817394325) (lf 138552693194836) (lf 119307817394325) (lf 119307817394325)) (lf 55530505183301) (lf 1008928926440472734) (lf 3350935)) (node (lf 88521357631641) (lf 120410282221763) (lf 130857387475110) (lf 3482023)) (node (lf 15906218149) (lf 5839151171) (lf 139104127590605) (lf 14362402902))))) (node (node (node (node (node (lf 286727) (lf 15435874311) (lf 286727) (lf 286727)) (lf 7449468971) (lf 1531274456545771588) (lf 7449960551)) (node (node (lf 270353) (lf 15435874344) (lf 270353) (lf 270353)) (lf 1531963) (lf 14698504347) (lf 770110)) (node (node (lf 972865490711134344) (lf 128657222615126) (lf 972865490711134344) (lf 972865490711134344)) (lf 117111478853827) (lf 1585320401457250336) (lf 3195205)) (node (lf 1008894837821505680) (lf 1679437) (lf 66527500755017) (lf 3506547))) (node (node (node (lf 172037) (lf 12215001142) (lf 172037) (lf 172037)) (lf 132503030849709) (lf 1540282755446358038) (lf 141303419363561)) (node (node (lf 84672462880915) (lf 136351522422836) (lf 84672462880915) (lf 84672462880915)) (lf 8389107765) (lf 68725718556749) (lf 3350935)) (node (node (lf 1946378261) (lf 138553498501216) (lf 1946378261) (lf 1946378261)) (lf 47834058006599) (lf 9445746397715736690848) (lf 3375445)) (node (lf 125906229436579) (lf 8707854109071898132676) (lf 136905372803273) (lf 3383707))) (node (node (node (lf 79790579942186610048679940) (lf 15704342545) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 103915996881045) (lf 119311441764505) (lf 203416228479026)) (node (node (lf 117110136348821) (lf 117660227125306) (lf 117110136348821) (lf 117110136348821)) (lf 516143) (lf 139103053717661) (lf 3244303)) (node (lf 8117414157133615939732) (lf 8486466157489704943750) (lf 13134568224772871192612) (lf 3342685)) (node (lf 1035927981061849222) (lf 13893198023) (lf 13355938164705535475754) (lf 14362386518))) (node (node (node (lf 647185) (lf 123155503644696) (lf 647185) (lf 647185)) (lf 3691421721) (lf 136903761928345) (lf 2072701)) (node (node (lf 118208171532435) (lf 16107765832) (lf 118208171532435) (lf 118208171532435)) (lf 5033730115) (lf 6376054863) (lf 3195179)) (node (lf 12819095703) (lf 8560262142083443769540) (lf 13208364209916567371814) (lf 3408231)) (node (lf 4094009387) (lf 132506252353741) (lf 139104396091627) (lf 10200743943)))) (node (node (node (node (lf 1204357) (lf 1966087) (lf 1204357) (lf 1204357)) (lf 11879702695) (lf 1531274456545656852) (lf 7449927759)) (node (node (lf 1319057) (lf 16912449576) (lf 1319057) (lf 1319057)) (lf 11584834534455803985946) (lf 68725987057755) (lf 141304224751841)) (node (node (lf 50031738740763) (lf 123159932829786) (lf 50031738740763) (lf 50031738740763)) (lf 117111747322053) (lf 141302345490649) (lf 3408201)) (node (lf 3422871587) (lf 7315529805) (lf 66527500738601) (lf 3424633))) (node (node (node (lf 1220741) (lf 13422960712) (lf 1220741) (lf 1220741)) (lf 3691421747) (lf 122610110881991) (lf 141303419347153)) (node (node (lf 46731190542357) (lf 116560447045686) (lf 46731190542357) (lf 46731190542357)) (lf 103916399665309) (lf 123709890977997) (lf 3514795)) (node (node (lf 6241361941) (lf 136354743648356) (lf 6241361941) (lf 6241361941)) (lf 56630687948871) (lf 6778806339) (lf 3490133)) (node (lf 1368103) (lf 6376005711) (lf 1117024664621465800) (lf 1187973))) (node (node (node (lf 368657) (lf 16643981329) (lf 368657) (lf 368657)) (lf 103366241058964) (lf 136903762043081) (lf 140754200363224)) (node (node (lf 1237015) (lf 126456320278586) (lf 1237015) (lf 1237015)) (lf 4228341791) (lf 9298167940976408625308) (lf 3178773)) (node (lf 4228112411) (lf 57729796874311) (lf 128108474179749) (lf 3375457)) (node (lf 58827831894059) (lf 16040714439) (lf 1071986469458493610) (lf 15435874309))) (node (node (node (lf 1302673) (lf 16107372568) (lf 1302673) (lf 1302673)) (lf 991287) (lf 9150593986187843141784) (lf 1711436585126035516)) (node (node (lf 7895918115861830975622) (lf 119860995244116) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 13624713411) (lf 123710025195727) (lf 3277107)) (node (lf 1318945) (lf 8560262142083443753096) (lf 131407277777095) (lf 3359083)) (node (lf 11879686315) (lf 8855446076609906966672) (lf 130307900350669) (lf 12080701492)))) (node (node (node (node (lf 1335431) (lf 16912449543) (lf 1335431) (lf 1335431)) (lf 12819226795) (lf 121510330671253) (lf 132507192058063)) (node (node (lf 1543675923) (lf 116560312827956) (lf 1543675923) (lf 1543675923)) (lf 1548349) (lf 51133398294557) (lf 141304157634784)) (node (node (lf 87421711769747) (lf 16107913306) (lf 87421711769747) (lf 87421711769747)) (lf 7822338331541218279556) (lf 141302345474209) (lf 3162443)) (node (lf 11476983971) (lf 14027432139) (lf 136904835916005) (lf 3219847))) (node (node (node (lf 188423) (lf 14362484822) (lf 188423) (lf 188423)) (lf 3959873587) (lf 122060287959238) (lf 9445818464107210014928)) (node (node (lf 99516071190675) (lf 125356540198966) (lf 99516071190675) (lf 99516071190675)) (lf 851282596235411612) (lf 139103053766869) (lf 3178765)) (node (node (lf 12684861595) (lf 136354877866086) (lf 12684861595) (lf 12684861595)) (lf 127007486189767) (lf 7181459523) (lf 3424599)) (node (lf 56628540137507) (lf 7449731147) (lf 61030211084363) (lf 12080021509))) (node (node (node (lf 1417361) (lf 10200875032) (lf 1417361) (lf 1417361)) (lf 105015642742935) (lf 136904298930389) (lf 140754200363224)) (node (node (lf 84022336846697872777953286) (lf 138550948364346) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 105015844192414) (lf 6510338135) (lf 3211543)) (node (lf 86441664369572614550798358) (lf 12101532530700077006856) (lf 127558718357668) (lf 3514795)) (node (lf 102815948431523) (lf 53331750412361) (lf 59930565189677) (lf 1966085))) (node (node (node (lf 1433735) (lf 12214255656) (lf 1433735) (lf 1433735)) (lf 434201) (lf 12765570287955625000986) (lf 16980484317)) (node (node (lf 88520954929301) (lf 128657088397396) (lf 88520954929301) (lf 88520954929301)) (lf 46734143692867) (lf 122610245099727) (lf 3440955)) (node (lf 6509830173) (lf 58829979607107) (lf 130857454854342) (lf 3342701)) (node (lf 12685025453) (lf 5704933443) (lf 132507057823917) (lf 13422362631)))) (node (node (node (node (lf 1597603) (lf 1187880) (lf 1597603) (lf 1597603)) (lf 16040583343) (lf 120960574849172) (lf 1080995317913796782)) (node (node (lf 5570224147) (lf 125356405981236) (lf 5570224147) (lf 5570224147)) (lf 8389107771) (lf 68725987057749) (lf 3195139)) (node (node (lf 120407194820755) (lf 126458870415456) (lf 120407194820755) (lf 120407194820755)) (lf 8412670172896167501956) (lf 9445746397716005191888) (lf 3178833)) (node (lf 55528357437477) (lf 15906513101) (lf 136904835915977) (lf 3441021))) (node (node (node (lf 1237127) (lf 15033573472) (lf 1237127) (lf 1237127)) (lf 3959840787) (lf 122060220711062) (lf 9445818464106941382832)) (node (node (lf 117110136283283) (lf 136351656640566) (lf 117110136283283) (lf 117110136283283)) (lf 1564735) (lf 123709890928797) (lf 3293453)) (node (node (lf 14832378013) (lf 138554169589866) (lf 14832378013) (lf 14832378013)) (lf 127008023044291) (lf 59930162274341) (lf 3391835)) (node (lf 127005875298467) (lf 14027448523) (lf 59930564976683) (lf 12482723845))) (node (node (node (lf 1679533) (lf 109961363914776) (lf 1679533) (lf 1679533)) (lf 104465886920854) (lf 136903762026649) (lf 1925339)) (node (node (lf 100615985504407) (lf 123158724870216) (lf 100615985504407) (lf 100615985504407)) (lf 4228358177) (lf 6376087639) (lf 3277083)) (node (lf 14966595743) (lf 128106595147913) (lf 61029942616163) (lf 3457381)) (node (lf 1053944578930204834) (lf 123709085573325) (lf 68726792429613) (lf 16912449541))) (node (node (node (lf 1695919) (lf 14362001448) (lf 1695919) (lf 1695919)) (lf 335897) (lf 14832853195) (lf 1153060608667254972)) (node (node (lf 720660063086346376) (lf 119861129461846) (lf 720660063086346376) (lf 720660063086346376)) (lf 55531042054213) (lf 1004422578034032798) (lf 3522881)) (node (lf 123705863954589) (lf 981897982156300482) (lf 1908841) (lf 3359091)) (node (lf 15906349229) (lf 5839151123) (lf 139104127590573) (lf 14630469639))))) (node (node (node (node (node (lf 548871) (lf 15436144742) (lf 548871) (lf 548871)) (lf 4228243495) (lf 1531274456545771540) (lf 61030076833839)) (node (node (lf 401425) (lf 15704342568) (lf 401425) (lf 401425)) (lf 34638710399003) (lf 999920078253801626) (lf 7382745150)) (node (node (lf 972865490711117960) (lf 16107880534) (lf 972865490711117960) (lf 972865490711117960)) (lf 125907571876035) (lf 1585320401323032608) (lf 3342661)) (node (lf 1008894837687255184) (lf 5436448843) (lf 66527500754985) (lf 3252619))) (node (node (node (lf 303109) (lf 12482723857) (lf 303109) (lf 303109)) (lf 97318457409680) (lf 1540278906820018198) (lf 132507192074417)) (node (node (lf 1220629) (lf 138550545711156) (lf 1220629) (lf 1220629)) (lf 8389107757) (lf 68725718556701) (lf 3416479)) (node (node (lf 4093878299) (lf 126459138850916) (lf 4093878299) (lf 4093878299)) (lf 56630151028807) (lf 9445746396616225063072) (lf 3391829)) (node (lf 125906229502117) (lf 1695823) (lf 1117024664621465828) (lf 57349))) (node (node (node (lf 684626317392527492) (lf 15704662122) (lf 684626317392527492) (lf 684626317392527492)) (lf 12617949348) (lf 123709622509769) (lf 2039929)) (node (node (lf 6641530511650192507012) (lf 119859250413626) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 516127) (lf 8265136760400524181660) (lf 3260687)) (node (lf 1302559) (lf 1646665) (lf 13134568226422339960868) (lf 3277151)) (node (lf 1035927981531652230) (lf 14966972619) (lf 13355938164155175485482) (lf 14630821978))) (node (node (node (lf 647175) (lf 125354526933016) (lf 647175) (lf 647175)) (lf 8120623157) (lf 9150593986187843240136) (lf 208915598770268)) (node (node (lf 118209782145171) (lf 136352864600136) (lf 118209782145171) (lf 118209782145171)) (lf 5033746499) (lf 6376054815) (lf 3309867)) (node (lf 14966579351) (lf 8560226109437932765320) (lf 13208337187768711561254) (lf 3424615)) (node (lf 7315234853) (lf 132506252353737) (lf 132507057873101) (lf 327687)))) (node (node (node (node (lf 1335429) (lf 1966215) (lf 1335429) (lf 1335429)) (lf 12819243183) (lf 121510599237829) (lf 7449927727)) (node (node (lf 1450129) (lf 100067638165556) (lf 1450129) (lf 1450129)) (lf 11584834533905444192282) (lf 53332555816989) (lf 141304224686305)) (node (node (lf 50031738707987) (lf 125358956118106) (lf 50031738707987) (lf 50031738707987)) (lf 125907840344261) (lf 123709890961617) (lf 3424585)) (node (lf 3422904355) (lf 6241755205) (lf 57731139051561) (lf 3449251))) (node (node (node (lf 1351813) (lf 14227767313) (lf 1351813) (lf 1351813)) (lf 3959857203) (lf 122610110881943) (lf 141303419314385)) (node (node (lf 46732801155093) (lf 117659958689846) (lf 46732801155093) (lf 46732801155093)) (lf 139100906021045) (lf 139103322218715) (lf 3547567)) (node (node (lf 6241624093) (lf 138553766936676) (lf 6241624093) (lf 6241624093)) (lf 98531217785703672605851654) (lf 6778806307) (lf 3539285)) (node (lf 56627600613411) (lf 7449747535) (lf 1117024664621449416) (lf 10200743941))) (node (node (node (lf 630801) (lf 16644186232) (lf 630801) (lf 630801)) (lf 103366241058964) (lf 119311441666201) (lf 17181909224)) (node (node (lf 47830433718291) (lf 128655343566906) (lf 47830433718291) (lf 47830433718291)) (lf 105015911309487) (lf 1826911) (lf 3195157)) (node (lf 6375596059) (lf 99135754491495030974873608) (lf 130307497435301) (lf 3408225)) (node (lf 58827831861283) (lf 16040845519) (lf 1941613) (lf 15436128358))) (node (node (node (lf 1433745) (lf 136349643374616) (lf 1433745) (lf 1433745)) (lf 8120623145) (lf 9150593986187708924056) (lf 1711436585126035516)) (node (node (lf 7896026205551489900678) (lf 123159530176596) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 13624729795) (lf 123710025195679) (lf 3359031)) (node (lf 2214846489) (lf 1663051) (lf 131407277777063) (lf 3391851)) (node (lf 11611234469) (lf 8855446076609772716176) (lf 130307900350637) (lf 12214255623)))) (node (node (node (node (lf 1597575) (lf 10200743953) (lf 1597575) (lf 1597575)) (lf 16040452267) (lf 120960776315076) (lf 132507192058031)) (node (node (lf 1812111379) (lf 117659824472116) (lf 1812111379) (lf 1812111379)) (lf 4094124085) (lf 68725718605901) (lf 141304157569248)) (node (node (lf 120407194837147) (lf 136354072559706) (lf 120407194837147) (lf 120407194837147)) (lf 8412634141899923931268) (lf 141302345441489) (lf 3195211)) (node (lf 93469629776035) (lf 13758980293) (lf 128108608659657) (lf 3375485))) (node (node (node (lf 319495) (lf 14630469649) (lf 319495) (lf 319495)) (lf 3691405347) (lf 122060287959190) (lf 9445818464107210014896)) (node (node (lf 117108257235091) (lf 126456051843126) (lf 117108257235091) (lf 117108257235091)) (lf 1135011022429913260) (lf 121510733455517) (lf 3195149)) (node (node (lf 14832345243) (lf 138553901154406) (lf 14832345243) (lf 14832345243)) (lf 127008023060679) (lf 7181459491) (lf 3473751)) (node (lf 88858040197222780681601030) (lf 6375989319) (lf 61030211084331) (lf 12080685108))) (node (node (node (lf 1679505) (lf 98966247473176) (lf 1679505) (lf 1679505)) (lf 12752183462) (lf 123709622493337) (lf 2072811)) (node (node (lf 87421443301523) (lf 116561655005256) (lf 87421443301523) (lf 87421443301523)) (lf 105015844126878) (lf 53332690001951) (lf 3277079)) (node (lf 10805829787) (lf 114912455614661) (lf 129757741613220) (lf 3375461)) (node (lf 837765199746654370) (lf 53331750395977) (lf 68726792478797) (lf 1966213))) (node (node (node (lf 1695879) (lf 12482723880) (lf 1695879) (lf 1695879)) (lf 991285) (lf 12765570287955624935450) (lf 16980484285)) (node (node (lf 119307280507029) (lf 16107864148) (lf 119307280507029) (lf 119307280507029)) (lf 55531042021443) (lf 122610245099679) (lf 3506491)) (node (lf 6509830169) (lf 12175328513094859710530) (lf 130857454854310) (lf 3285391)) (node (lf 15906250925) (lf 5704933395) (lf 139104396091597) (lf 14227767303)))) (node (node (node (node (lf 873787397950718084) (lf 12080021521) (lf 873787397950718084) (lf 873787397950718084)) (lf 8781505959783715651750) (lf 990910679573102740) (lf 1080995317913600174)) (node (node (lf 10134659219) (lf 126455917625396) (lf 10134659219) (lf 10134659219)) (lf 68723570860085) (lf 53332555767837) (lf 3219847)) (node (node (lf 837756402579759250) (lf 128657893703776) (lf 837756402579759250) (lf 837756402579759250)) (lf 1630279) (lf 8302034753247350751392) (lf 3211601)) (node (lf 55528894308389) (lf 14832738501) (lf 136905372803301) (lf 3473789))) (node (node (node (lf 1368199) (lf 15302008932) (lf 1368199) (lf 1368199)) (lf 92484965266054652776169490) (lf 123709622509781) (lf 9445818463007429755056)) (node (node (lf 99516339658901) (lf 138550679928886) (lf 99516339658901) (lf 99516339658901)) (lf 4228341791) (lf 139103322218701) (lf 3326221)) (node (node (lf 12684861589) (lf 16644964472) (lf 12684861589) (lf 12684861589)) (lf 127008023109831) (lf 13134568226422340206660) (lf 3440987)) (node (lf 127005875364007) (lf 14027448519) (lf 61030076801099) (lf 13422362629))) (node (node (node (lf 918828892453732484) (lf 116558433779736) (lf 918828892453732484) (lf 918828892453732484)) (lf 104465886920854) (lf 136904298930377) (lf 1925307)) (node (node (lf 118208171548823) (lf 125357748158536) (lf 118208171548823) (lf 118208171548823)) (lf 516129) (lf 52232909938719) (lf 3522847)) (node (lf 10671579287) (lf 128107132035269) (lf 61029942616135) (lf 3506533)) (node (lf 1053944579064422562) (lf 132505178595529) (lf 13429720636300764741676) (lf 139271))) (node (node (node (lf 927837191354318982) (lf 14630469672) (lf 927837191354318982) (lf 927837191354318982)) (lf 991273) (lf 14967070923) (lf 7449862207)) (node (node (lf 7969714099905612644488) (lf 123159664394326) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 55531042086981) (lf 1843297) (lf 3547567)) (node (lf 123705863954585) (lf 1053955576194228418) (lf 66527500755045) (lf 3391859)) (node (lf 8707709976289488486564) (lf 6107586627) (lf 9298240007368015970476) (lf 14630838362))))) (node (node (node (node (node (lf 548883) (lf 15704342535) (lf 548883) (lf 548883)) (lf 7449600047) (lf 1531270608053633044) (lf 7449960527)) (node (node (lf 663569) (lf 1966120) (lf 663569) (lf 663569)) (lf 11584834534455804051498) (lf 1810525) (lf 7382745150)) (node (node (lf 1269787) (lf 136353804124246) (lf 1269787) (lf 1269787)) (lf 125907840311491) (lf 123710025212113) (lf 3342663)) (node (lf 2885984291) (lf 7315497035) (lf 57731273269289) (lf 3375481))) (node (node (node (lf 565253) (lf 12483436602) (lf 565253) (lf 565253)) (lf 131953275027600) (lf 1540282755446259734) (lf 141303419347177)) (node (node (lf 46730922074131) (lf 102266795671606) (lf 46730922074131) (lf 46730922074131)) (lf 8389107741) (lf 105181121531399715726917660) (lf 3449251)) (node (node (lf 4093911069) (lf 128658162139236) (lf 4093911069) (lf 4093911069)) (lf 56630687899719) (lf 6913040483) (lf 3424597)) (node (lf 810742502000967812) (lf 5436465227) (lf 1080992019110461640) (lf 1105925))) (node (node (node (lf 900799099506311300) (lf 1966097) (lf 900799099506311300) (lf 900799099506311300)) (lf 12617949332) (lf 136904298930391) (lf 25233924200)) (node (node (lf 7822122132367603810436) (lf 123157785346106) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4228341815) (lf 9298167940976811278492) (lf 3293455)) (node (lf 4228128799) (lf 44535120453701) (lf 130307766132933) (lf 3318163)) (node (lf 22542605918217) (lf 16040714443) (lf 16040960235) (lf 15033171973))) (node (node (node (lf 647199) (lf 126454038577176) (lf 647199) (lf 647199)) (lf 450601) (lf 8265118743802991411352) (lf 208915598770236)) (node (node (lf 118209782210711) (lf 138551887888456) (lf 118209782210711) (lf 118209782210711)) (lf 97322144410151951708749891) (lf 105784551419033653416149022) (lf 3457325)) (node (lf 14966841503) (lf 8560262138234951729288) (lf 13208364209916567142438) (lf 3457383)) (node (lf 7315365933) (lf 8265082710607389065360) (lf 132507057873069) (lf 1105960)))) (node (node (node (node (lf 1597573) (lf 16643981319) (lf 1597573) (lf 1597573)) (lf 16040468655) (lf 121510599237781) (lf 13503516619794991923246)) (node (node (lf 1712273) (lf 102266661453876) (lf 1712273) (lf 1712273)) (lf 12819341499) (lf 51133398294605) (lf 141303956250849)) (node (node (lf 10404224882845128286226) (lf 126458467762266) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 125908377215173) (lf 141302345474265) (lf 3457353)) (node (lf 11208532131) (lf 7315497029) (lf 66527500509225) (lf 3473785))) (node (node (node (lf 1613957) (lf 14228267092) (lf 1613957) (lf 1613957)) (lf 3557187619) (lf 119311441649815) (lf 141303419314353)) (node (node (lf 83417800140907063963435012) (lf 119858981978166) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 139100905971885) (lf 123709890977949) (lf 3383707)) (node (node (lf 10805813403) (lf 128658296356966) (lf 10805813403) (lf 10805813403)) (lf 127007083520195) (lf 7181492323) (lf 3359063)) (node (lf 56628003282983) (lf 5302214727) (lf 1925227) (lf 327685))) (node (node (node (lf 9887797121271134814212) (lf 16912449553) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1499191) (lf 136903762043033) (lf 17181909208)) (node (node (lf 47830836387863) (lf 16107651130) (lf 47830836387863) (lf 47830836387863)) (lf 105015911309471) (lf 53332690034775) (lf 3227925)) (node (lf 4228112407) (lf 12101532526851584983048) (lf 129757943210180) (lf 3440993)) (node (lf 10994520702001000833058) (lf 8781650092566125297862) (lf 68726792478821) (lf 15704342533))) (node (node (node (lf 1695889) (lf 138548666662936) (lf 1695889) (lf 1695889)) (lf 8120623129) (lf 1794139) (lf 17249050861)) (node (node (lf 7896026205551422750854) (lf 125358553464916) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 111063963566275) (lf 123710025162959) (lf 3359035)) (node (lf 6509830175) (lf 58829979623499) (lf 128108608413863) (lf 3441003)) (node (lf 12684992683) (lf 5839167571) (lf 139104396091621) (lf 12214919222)))) (node (node (node (node (lf 1335443) (lf 10201735192) (lf 1335443) (lf 1335443)) (lf 12819226791) (lf 120960776315028) (lf 131407411994831)) (node (node (lf 3422724115) (lf 119858847760436) (lf 3422724115) (lf 3422724115)) (lf 4094124077) (lf 68725718605853) (lf 3162371)) (node (node (lf 120407060603027) (lf 138553095848026) (lf 120407060603027) (lf 120407060603027)) (lf 8412670170696942895236) (lf 123709622460577) (lf 3244363)) (node (lf 1351717) (lf 15906480331) (lf 136905372803303) (lf 3391869))) (node (node (node (lf 581639) (lf 14630920282) (lf 581639) (lf 581639)) (lf 3691405331) (lf 118761685827734) (lf 8892402629997261095088)) (node (node (lf 99516339626131) (lf 128655075131446) (lf 99516339626131) (lf 99516339626131)) (lf 1135011022429913244) (lf 123709890928845) (lf 3244301)) (node (node (lf 10805813397) (lf 16108044394) (lf 10805813397) (lf 10805813397)) (lf 118211393151171) (lf 1876069) (lf 3490135)) (node (lf 100617059360931) (lf 7449731143) (lf 59930565173323) (lf 12214255621))) (node (node (node (lf 1417373) (lf 100065759117336) (lf 1417373) (lf 1417373)) (lf 12752183446) (lf 136903762026697) (lf 2072795)) (node (node (lf 100615582834835) (lf 117661166649416) (lf 100615582834835) (lf 100615582834835)) (lf 860289795624386718) (lf 6510338127) (lf 3162395)) (node (lf 10805829783) (lf 119310502125765) (lf 1062977070777794724) (lf 3391845)) (node (lf 1053937981860438178) (lf 12396576851988690042896) (lf 68726792478765) (lf 16643981317))) (node (node (node (lf 1433759) (lf 13422362664) (lf 1433759) (lf 1433759)) (lf 3557105689) (lf 12765561280206010400794) (lf 16980353213)) (node (node (lf 119307817394327) (lf 136353669906516) (lf 119307817394327) (lf 119307817394327)) (lf 46734412161093) (lf 1008928926708908190) (lf 3522875)) (node (lf 87046200935750735069642768) (lf 12175328519692063703115) (lf 127558852591782) (lf 3309935)) (node (lf 12684992677) (lf 6107619411) (lf 139104396091565) (lf 14362001415)))) (node (node (node (node (lf 1089541) (lf 12080783412) (lf 1089541) (lf 1089541)) (lf 3288719401) (lf 1761367) (lf 1076488969238724782)) (node (node (lf 10403094675) (lf 128654940913716) (lf 10403094675) (lf 10403094675)) (lf 68723570860077) (lf 68725987057741) (lf 3227907)) (node (node (lf 981871590655615122) (lf 16107962464) (lf 981871590655615122) (lf 981871590655615122)) (lf 47833655337027) (lf 9445746397716005191840) (lf 3260753)) (node (lf 99517413499043) (lf 15906480325) (lf 132506789388489) (lf 3506557))) (node (node (node (lf 1630343) (lf 15435874321) (lf 1630343) (lf 1630343)) (lf 1482805) (lf 119311441764553) (lf 811091)) (node (node (lf 117108525703317) (lf 109963645616186) (lf 117108525703317) (lf 117108525703317)) (lf 516155) (lf 139103322218653) (lf 3162383)) (node (node (lf 14832345237) (lf 16913399932) (lf 14832345237) (lf 14832345237)) (lf 7896134315035445444742) (lf 13134568226422340206628) (lf 3490139)) (node (lf 819750800901554310) (lf 14966989007) (lf 61030076801067) (lf 14227767301))) (node (node (node (lf 253969) (lf 117657945423896) (lf 253969) (lf 253969)) (lf 450613) (lf 123709622395033) (lf 1794235)) (node (node (lf 118209782161559) (lf 126457259802696) (lf 118209782161559) (lf 118209782161559)) (lf 1441185969645944864) (lf 6376087631) (lf 3211553)) (node (lf 12819095707) (lf 128107668906181) (lf 61029808365607) (lf 3539301)) (node (lf 1417261) (lf 132506252353743) (lf 13429788191944442740780) (lf 1187847))) (node (node (node (lf 1187857) (lf 15033172008) (lf 1187857) (lf 1187857)) (lf 991257) (lf 122610245001371) (lf 901214)) (node (node (lf 972865490711134356) (lf 125358687682646) (lf 972865490711134356) (lf 972865490711134356)) (lf 97926681079912863791333380) (lf 1585320401457348688) (lf 3457347)) (node (lf 123705863938201) (lf 1053962173398221003) (lf 57731273498697) (lf 3424627)) (node (lf 1433647) (lf 6107586579) (lf 9298226494919463764140) (lf 15033171975))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a244284a7b87de1012508ca110a7d29be2bd859714de210253cc1bb0af129de0dd857694e301540288a7094eb13ec2904a738d1a2122538c40f098926ae41d86590cae209c41b86fb857e26aa356c6ad0df529be1938a6b8c061582526c6891091292e31b86010d5f134c33f453b908a065c29d884d1036067440f86af049209140528293055a29ac42888330b9e29a422d846108c620bc41d882b07de0bec24d840713ce19aa357c529032e206c0ce881f00a601444138a57014a29ac4198a6d102e116c23180f5105e20ac1f782fb080e1c8c357877b149a208c122825714960ae2536c27b103529ae2278a6984f6205a52bc1970491253e2cb88488d4b253c3ac453b8a761a943c48a5694cf15f43234a6584fa206a52fc57b0c8d2966301856294af206c3abc58b0c8d1ace17c853c8a77065c40d819d103e14ec4a48a59102d1a5e32b84fa8a7714ec4268a5f1036162c0ce881f0332066c3be87570e4a065c422882f14a21a5c41d8a5705f620ac22f86998502205a34bc82f07de065c34b8a5508091a5e29483ef0fbe1ea403f849b093a214402786b30d321a5c52b824505ea0ab400488270476190a52fca5f1065298e24d866494c3173c3334a5f903614ec426858b033a207c0cc819b0eae1c940cb88450fbe1ea403f8a5f102e11342218449105620bc41d82fb14a20924052840b080e12741f983f512bd297e40d8a598a760a044264a518a52174417e853c8a77206c0ce881f0eae1c940cb88450a5214ec52c8833089620ac2c68a5094b3295c41784571056163452c4a5d8b2e296e344864c94b321142948a518a7a17342e7885114a2212252bc3ef080e29560528248947b023c0468a3c94a71f7c3d4807f014e02ac4af453b8a76206c0ce881f0f2e065c424853700aa014c52985ff0cea0912529c24505262944333885094a3023c046806f00da1a2431e8a4f8c72165c30f4a4d8466190a525c06d00d60ab416a4a498cfe291e30085728d371e4c34d46b58d6a01a2522c6b3009d25464a8878a948702b42024a418b120bec29e49a3934614f24b0c69912c128fe1938420947b173431e884894770a8c3344a3985f614f451bc9a1080528d6034860f0d8e1d1c3bb496381be258a389c7910e250ade175839506310ad615b8057056928ce0c7824894630e6c1cc854e945f18540dc857494170cf45054a2d822a1212515c39d062528a619d8a290ae610ec30a861301ce01f2514c01b067615cc2bb8615037d289e48c844711fd2896225845d11f9288e1ce83189443185431d4a1f8116023c419883b088e148a50ec92911c616344434a1b9436237c2c68882943715fc2c088769433195c2688914942f0ccc2b94a15861e11644a54a13866a10da508c96f0c8d283e3c486468e1f1de43874a0d89de0cc421c4a0b8c2615ca504c2bb0d05281e2e6854e93ff133c28047af861e10723d6c99d0f111aa61608680803f1f5c00f89df0f5a1934327845b089e1efc35487c08f4f113c328401f8fae27fc06587af0f6e095c3e9864913be1eb406587a90f4e007c34785a3008e040c080813702b2060a3d7c2670f5d27fe4ef87ad0ca2113c4ff87c0940b134c501c2c10d0528063c6873293f72594210475b8f461cba354c9c30e521aa43ad89fa93ff277c3d680cb13fe194423089c90f8d27fe15d82c104ae1eda4fec9830ea927ee3e989db8af6165c2ce87cb132a1f223a4c3270ac10eae1d589da8d931d24351c0690d461b224fcc29d05111d863b087a30e1127de15d89c893eb1c943cc874c93e70ba41a049f18c1619fa4f7c5f100b927b60b3821705a927ae4d18980932b009c012899493d30c3c2a749d58bea27524f3c94f0e4d2796293856493c70cd42b949e1842e01f24efc27b0f5d27762cb864a93b70eb433f49d989d210d24ebc7990ead27562fb805c93a7168c32549d18c0615a24e7c30b08291a9e353878a8daf1e4436b49cd8d060ee434049cb888e10d2360c06902221b0436cc7930db127262698682938f136c34149c3804e008c4e149c5862201724e1c3ef080d270614d8668937f17ec02e49bd867610ea4ddc66913731e244dbc7990f2d26d635287970cd126ce22086509363110432749af8b2619424d6c44b0c9526ae2688682935326342b949a789ea10ea4d2c4cd0d051cae22389848d571aac39549a3880e26863ad87790e51267e385899d8f321c924cdc5ef0aa126662b0899793061e1a4cac5270a811b863c286e08ddf1abc377499388420edc33f4989866a26224c8c30f06d51c463558710931f115c325498d8c021a024c5c31d0ac1262621f8436930f165c4c2c68f0c95260e3d1876093030bec2a0497f8a4e14fa4bec3f10c8525ee220843492f3154c2a8839f0be601724bbc5530aa20e7c1894971879625c24bac5290b9e17024b9c7950ed71e8c3b54971843601f24b7c7570f321e224b6c7790ecd25564aa800892d7029420249698d521d6a4b3c2fb0805259639786af0e45258e22684368d6b1b0434ec04f0d3a1ad24b0c6970011257e004804f0d2e1e4435946ed8f461bb24aec2c70d01256e151866692b30cd4219495785f6236a4aac0690d361e4c36049538d8201a24a8c665129f1a9c3cd494d81be10da4a5c0c1083125260608248928f09ac13e8872928b09ac13a888c928724f4494857d1261) (q (ReplayFast.packedGroup 6 0x1df420184050cd6170c32182f705e606340f18a528f570bec2bf84030e4a1e643858aef069d14ee132865b0a751e2e22b89908eb3279c20147278f1a1c9a29dc94f0a761314132864b10921a3c3ac453b898a14ec26282650c9a143c3acc83b09a619ce34182bf0ce51c363c687588a77164c29d883c898b099432b870d098a2134419805100aa110422384ca8e1b1c34411878b04be207a3c5c78b098a21343868ac9150e205a3c5ca93098a2134047808b00a2015457484ca8e1b13144268a930e1a13f45688a1e8e1b20cc262884d04ca2a4c0288055099611044bd843301ca1c32397c59d0ca11c36220806d00d61f84037872f0c9e194434a85a30682006c0e0870c8e5f01b403587ab0fc20cec00e81bb0e1b197c16a82548cf32b0433246718f1a1c32262c8331526014402a86710cf21cbc323878b09961314420881b0b1e20ac539c43f12b11e2e549808f01161e2c29184451056163c40d478b9526143c21a80df15851cbe42884870f121e643cb8265138219ca33cc26b1045049e09385008cef14bc3018aa28ce7197c41346718cae0992262c57d0b0620f4415843f15c10996549808f0116014402a867704ca13142648a730a4509964248abd107a19cc4268a8b097220ec33b883715261eac02a86710cf213444198433086a0cec19a8315151a191c3c5878d15ae205c06f8265104519e6339884d151612e441d88370cee022c04483f7099e19e42bd86470f161e1c3c687a315ae1cbc40b8423019603f40608275103d19e654584b9107620dc2678a3d0cf12ace1938a7d88421584526c96d0e69277604780890fc201bc1b4836b06060d0a338c9dd0ce22a2a4eec841151612e441d883709a219fc2f1c08f011a180430186390bc62112339ca4d151619dc32a86731092023c046806d00de277453e4aa1811e0234036806f0cf22a8431e4a4d949a2a2e33b8a93011e022c0288055098e148c424868f109a09d45598a8a959b19943cd878d0e66108255ec677159a014402a84c709922b8c5498aeb15792b862bd858315c12bbe020881a95db0a4c4dd4aeb811e022c574cad10a452b9e15d825495cb164c2ba4ae39526023c33b808b00a2015456684c70a462b7c0288055159a19dc264883710660fdc26d8ae310561a0c33f82bf0c02209c573878d0e661e2c5724ae7959a214441b883307ee136c243873d0f3611c433285b30cba21124c8c5a113212b9632384210af6160c18e857310812b8e4c8859f10912b864c8882a95bf2134568c68f10912b363388ad1159a21224c8c08f01122642566c08f011a2b3256dc31d08412b4656888488f5b191c3d6840295172a2c40f4ad18c0219dc41b8a93011e022c56d8ad095bb167c4f44adb8d1a148a56cc5ef011e0234344859d0c792b4641d8a8f89a219fa3b3c31d086519de549876709fa143c33b8833143e11245674a8385e2100a52fc2bf0d0119de3b3883700a2015424383f714be2134229846108ba20bc2648817105619dc41e82fb08061c8c3d1872f09b62a544208a83155a2122541c601150519de52f884d00aa01443b384530992118441788370a1e136c33b4a8784d2208a33bc817090e19345478677150d297e41b84db14bd1b0e361806892a325443234a9f864e10924ccc9990c8d26e64dc864694e316442a74a5f953e1d9c0288055099211545614767906e022c044805100aa20ec26284c714e22b4407d883b011e023452f884d08ae1104415883307ee133c42486890ece165c339863c8ecf1a24047808d10820c9c21087350ef21d9c51e86790c7216742f1883d108a149c5374a5f902e20ec2688ad70f1a1e2c33f86011092297c33c4ad7890e1d3c5524ad589a22a92568c0cb15a21344243844310660fdc211872f0f461d2c569c50105ba2722568c4d10196121c40b8ad110660fdc211872f0f461d2c5524ad188822b3e561884c959b17bc31c47518ea61d42565c3090a9e15ac1774ac98116022422d8aba950b05d45428a9995321402563c2930cd12b1614e86689523032c2114a8b84d609fc5488823102e035c0608a8a958709fc40b4a998eb61d2a549ca931532133450188229583260c3ca4abf811e02242bd858b06d60c3c41e426581160224132826f103e205c2218abb8182041254cca9915762af6559884c951b023c044857b0b122a3255dca9908822a6c536ca6d102d2ae62808ab78cd226dc3a64a9b8116022454d4ab58a5e1582559c08b011209ac13f8823102e037c221810295630b6c2804aaf889e193a33cc08f011a18ec33c8636955b023c04686890b2e18ea555c5cd0a792aa620189830e452a9e2258650954b05d42804aa38362158a3b2c78d0ec92a862f1861e95332a642668a9f8cb2209c54ec2bf0d052a6e06f810295332a4c02a8051099613a42644a978e621e643be453b8af614ea54ac3ef064e259617d842112ca100a549c06f00d611e427d4a918116022413f8103102d2a3e1f785a10b2620ac420832713f727ec53d4a8d86d620aa545c08b011201ac3f0810501d52a263ad8786950f02940568247103d2a1606884229507108c34380cb01a22a0615d8257104528f6300867e8a7714ec42285291092168c51e882b0a7e27f45374a7f87de100a527ca0904ad28f6422808f011a01bc03685cd147a19245274a7d8c3e18e251ec5cf147a) (ReplayFast.packedGroup 6 0xffe1ff869e907f20fc40186b4964f163c46e4b25888606be06f8434835b06bc0d6895487ab0f5427f4b238aa6153c590c1f9034d2c7e51883e6963b037c12b4b1b8c8e24f258cc91309a2247a58bc421162b2af433f4b1393ea100a588c1bf0036063c4bb4b0f864e238a586c92315ee2422585c59d127d2c262ce88a0960f0f2c19f4b058caa24da581c5930ae52c062ce855095ff0c241774afd85960b2435a4afb8b2e193235ec19b052e08840e486bc95f3116c3274af7857e272257ac10d12bd1dde2cb893e8c1f1ddc3074af38b36192a281c0870106140a578c4630c9d1c7e36d871f07ad2bbe48c88ff099e243241bc837002a004400980388d7b174c35e4aeb8caa247254dc037075e0bfc00487068933126417e84028d9b254c36680ae94b309f413a88709433204448584db11f9204626884d311f50a0650c892084df09bc439828110ad09be137826d10a5203645b85cf116520264f7805d06221552402c215043206523fec1b90af11fe62cc85728fdf00fc01d84368fd714bc52c47cd953a1f323f3c7b911711f663c887d58b9e14f23e8c29b14c11f3650188a68f8b14a429e47c3926e173c49447b9858e1a0a016c07709f100ae016802b04911ed603a807109f11ec60b280ea8053022401447a38f3221cc13488528f3309ec13388568f27106409f84148f1b039412b4781802e1e023c2c05902391e0e01f803d0af11e0605d877f8492091c3bec1f703511dee22b87798b3619423bac5a10ca11d4e0cd897e803b1f5400e47478f861dd239fc7b90ea51cee3ec87468e731f4439f47378f6a1cea37cc7cd0e7101f63d8873680731f1437c4029805200e2022c0290089008604080310041005600a807c8027004c03e4011802201f200ec80d00391dd63fc801c8ea71fbc00e47479022007239fc80900391cee3f5801c8e73201400e47378fce007237cc7fd003901ce039801c80e301c400e403f807e007201ec03d003901d603a801c807700ec00e404f8df2013a004c6f9001101a63a380688d731dd435c46a18eea1a8238fc7750e3d1a7e3c2869e8d9f1e1436747158f261c52371c7930dc51b363c986cc8dcf1e3437347018f321df237fc7990e751bc63cc86f08dbb1e8c36e46fd8f461ce20f4c6fd03d1054e37e81528def1bf437b46c58ea61b12375c7530e7d1ba63a9873685cf1de417346bd8ef21af2321c7830c851b9e3bf86428dbb1dec32146c78f02190a173c6ff05cd1b1638082e6847b1bac11e41e98dd207a235ec6e703d1054e36e815280d31b1c03446b98d8a01a2027c6bd009d1ade35b804e8d431ae402740098d42002234fc69f0011292e2c288868f5714a43d547258a4e1c924c8c57f132128a600a8a28947300fc52549d18a5e2742196c03f147105de041817681a700cc06941b5806a06d217fc0370659010e01382fe8043008402143d9810e0f621ebc08707ad02be01180ae9457168455349a1811e2682511c44f153527ce01f89f2805f00bc5154343805e288a1a0c03f06850cfe01f833e862f00fc1a04047805e0c5a01cc039008d0fb604783ec87cf023c1f343eb811e0faa1f4c08f07d1031601580c4818f00ac06340c980560322112c08d0449089e046822684530234114418181160602022c03900890616045818492e300fc4b840e9807603a2075c03b01d503b601d80ec838b00f40e241bf807a06fa077c03b01dd0c4e01783128307022c0c141c3807a070a0e0c03d03810c660178318862b00bc18a431b805e0c6a0d4c02d0351069e01681a68e670e5439942b7805e0ada574c33d0af10f0631a83c10c791dc63bc87708f2f1114219476d8f321db22f3c7970f1117962f285e700b92b8e19e83ce8d7f1afc0344ab5864e2ad2570c4d90d051aee02787470d752b6626d83f708412b5e24588ea8d371a6c00447038e3a1e4c3814abd8c020c742b94aa3891619923cbc7990f2e199a550c4630ca12a5e2688a8d8c0619fa545c4cd0cfd2a1e1fb88ea95030c342a749ef8be627ba537c233058e0a22169c1bb04b90b46169807705a1049e3cd874f0942049c3344a5389ca1a0a525c33f077a0f2c31b4a39859e25c2261c4c30982017250fc4bd097e01724f0c16705a927761248245027a031a4e9c29b119925de4bb802f0aa526861cd83e69323149c51c477d8efa190a1a3c34709fd25f601e89e092cf0fc44b3497b8896274a4a7c19d05f613123f0c441082d1eae17d897d0a7a25a43c047918a4e14a449746bf8f221afa399c2eb06f91c962b089fd0a7919ae3218a97084114ee03480d30d8a1dd436a44c5880626842a040519092099402884b3105e2b6441e8689098a12b441d853b1082121c55084d30b462a54415405184ca0144254883b098a14ec42084870cd6116c22b881710560c9c26981750a021d3c3c68733084e272450180cb150119ae424848704ca131429d8051095220ec335859d1082023c0468a4b0bc2211433cc6030d5d19ae20f866b10562144420808f011a01b4029806f00aa20f4293865b108a17fc30f85cf0c6e19e4537466b8b4627720f1c5cf0cc9014642884c50a762a4c047808b00a20154243882f09962b44291846108ba205c415884910820fbc19387ab107a023c046859d0c7a18ec2e685e10c02211429781e30f321d8c2b085871035078e39287970eda))) (q (ReplayFast.packedGroup 6 0x281e1788a070cc93196060841698c7229c33b88cc98c30964613825698bf04fc0178c5d8032031a1fdc249048a04f41fd4c01848a2eae15482ab00b90e7e12482450aa2154c09e839f07f707ec02e43f993061d6c5d58421084e182c31f83f907f630025d5c9830eb62eaa62dc21b05ae01e430e4c59888210521ffc3a1028201721fec3fd07fd315e242865f02aa04bc08e46db8dfe11c45e586830766052c04a8123040e1ae436189530db61a7c5a8810f04721c0262ac3e508a2146a629c43d08651ace2ec86b28e7f208c0098011002a1cfa628ca73131205940744c4f89522fd22a2c027004a1512626c5750ae60cbc0dd803e9897013c3b985dc893b05cc24e85009893058c0754beb86be00ba4d1c2fb1345002e0058bea976f002c5db4bd980162f622fcc00b0bf117b600585ec938b002c4e24b4180162d02598c00b16612d0e0058b429013002c4044073801601ca3dac00b0f6901c600580708077002c01d4075801601d201ec00b00791fbe00587ee807f002c01f478380161e0a261c00b098527be00589ee943f002c50f45e5801617924eec00b13b9275600589d492f3002c4bc405d80160172623c4db0cfd31161ca837a92ff04cc08e41d583da07524afc1a904951d4e1f2859906c906664bf87530332257a61dc5a31875310e26d8a9c9883010459783a9069d30fe2ed82a50ccd30f63458c3b88ba192a61cc327057b0fdc267842082a7042c15e8152986f160419382fb170130d64eb89809867037c0d7843b089a0c5a618c4970cd130be15f8c28985b039c12e4c2b89221eb2358c3f70d6130a630186808e6f03ec0658b4e8d63136c21140218d62008203ec2c50d6900ae15d8256801f0fdc2678422801b126c53f400b801a002c007802b0e6e09c403e442587de10924ecc0df08922762613c217038108de11b83f50e010ea61d483d8984b0bcc4af40d181a22cd2611c4910cd130861f884910809307e2218418876b0ed42b0432389c60c8c2104c1d82ae03ba60dc79b14752fa60d88be8983306fc2bc4c178c0e1afa60ac38d0cc9304e04a810e828f13540a34c118dba1e1a165c2cb15c104b6096812914f530364db8c0d0cc9303e3088b52981b267438085390805302e2bb8615037d302606e81828a5714ac2968960980f1484324851c980b041408081570305300e4fa85009803159406781ac97ff0bf417a895e97fb1b743ca416b82d614025fdc52f14f92fe60ad818297ef134c3e6466d8bb60a943364bf5887a105a2f6c5ed0bd601725f9c0c1048d2fc62128bef949a15923b0c76106a12fb62d1836a86570ca4195895497d70abc158805c86830ba41a04be98ec6158a5f3c15b03012f964df853c97c714b45f0c22f0dcd2f7e3408ae783562b9a5eec52d045e1c024e2c417083205044e24bdb899a146a5ecc013002a00ea5ebc4df13e12f5632d873309092f4e1888a7097a3021c040835310512f3e26f867e979b136c47f4bcb87e211ca0f0c09d018907460c381e103a12f2637982870b6a1a025e3c7950dfa11c25e2c07901d5190e355864297870fbc43c4bc184ee21aa5dfc35905d20c525dec4a9082d2eee0568b3e8d931b242734bb984e2221a5dbc4f109de2cc24dfc9690d8d17e62fc89be95272edc045808f152614925dbc08b011e148a5dac4b9082d2ece01b803308492ec60278720975f195c4894bad88a212a45b04b7396ba2dca5d5c5610c7e10825d4c5970ca12e9e25082a10cd12e963a7812707aa291214fc29f0ccd2e8e2eb8666974308ec1444b9f85d60e5418a4b9d87e2100a5cac31f17292e6e0b9812b0a012de6221841696bb2de45ae4b9988c61dd25bccb7904e20afc34189c9099a21ec139825f10a62d6c4394b978aa215542d08312972b0fe42104b9387de10825c8c0e104ad1de62318778971f037c227810292b3112c4ac4b8d8dfa1d2a5c5c26111792e2622b8b60970f0f0c1be4b838bc2153a4cdc591133512362468b82970b24e4294892a970704242394b8180820d3a5bfc1bd0af12df60db825496f716544f14b7984e229644444b778bb61d4a164c68305920b2c334866509fe0eac14f838b0d692dce438827b14b222644388b7316eb099c4464b7390aa228c15f89c90d0622542668b5a96e3207c008801500261cda56bc789136e27023eec49b15ad00261ba8719009e1f740044b6f8a4e16042a04b6d802601f239dc0130e752d9645d8b6510d9127e3cf87510a010f5624f83d496d7109c210809b01a52da62d188b88127024c1fd842296cf180c4994b65899a134c592890696c7110422d885e96c30c3c20a409987f602642114b5f861210520a3c1470a012d76138887e96b7113c0d74b5987ea02a42024b5792da1b1a579c46315e5264e2718992876f0edc2104b5589c627c21d5c4d707552d4e2cc89e296a314b4295869a969f134c59a4b4d8c0624725a5c27710dd2d262d1893e968f064c0ea4b45939224225a1cb41037610ec2798b30942711345094b4183760cf45984b3f85f6101a59ec2fb0b1a100c31f898087570eac27f4a239046205c5118832967714a44814b3985f6102a59bc3f30a661b9a59ac3ef08452cce1f786e696630054008803c9643154c2a7818f16412cbe0208352965b16442a846c18246080c3604963866a258a595c6110ae52ca61f983f512c1) (q (ReplayFast.packedGroup 6 0x3ec28c8464982f182460b4cc9817a091a569c49b15a633243344ab195622722664c2d913912b4e24d84d30f3e1d445694cc7892211da662c62f0c4e07f2661c44108652f9e13f8868962714945f3851a94d7122417d8b1314d533060f781d8997f06f412a4b078aea2c1c2bb4cbd80f620142bc85750b2a0cfa65dc1bb0b5518b6316851e99730dbc35a4cb784fa21ea65ac4db156519ae193866a996709244a243ff87fe22042c2892487ff15f42c5888280a301441ff43fb80a20fea600c05118010e7e028839e801701440054bb780a22eda5ecc05117b117e602885f88bdb01442f649c580a227125a0c05116812d0e0288b4290130144404401380a2004a008c0510021005602880148987014426149ef80a227ba196c0510659287e0288a1e8bcb01442f24a2980a228a24eac05113a925e6028897880bb014402e4cb1938e245a657c5270afa14f2258c051096a12c402e4cad82722fca652c0c1194931d62948c748e77014400a873a99570f241e68a789953014426185fc994f22c40d8891a92f71a3c4bd4bab80a22eaa652cbf30492328e0fb8ca182820ae264fc1fb03f2093264ec4ff17362ec264dc49b03c52db6028801516d925c602882590aee25c42ba4c99886a325e04e80e8992b08640df4c9380a212dc25d805c9923005c12c809d0efd2d86028830f16c2153c2a98793074207e402e4c8f8362161c2b24a4d949a109a1bdc3c305da0dea646c0e504b9322e00c80ea944705745114c89826e0602643c5910ae931be248866498d70cc42194bed8c06227a022c05100890946163823304a12f4e06a807096ef05945b8c16704ad07ae0f5822496bb111c2194abf85f62afa5a3c1bd0ae92cc61e4882295930c9c561c6030e4928d637e86830cfe11c410383b314691f5629487d4957f15fc3924a9b8b4611741b14a6b899e13fa534cbfd0cc92996464819d10e9292612f827110e5288e050811c942f01440088bd88fbb1f744768491121526ae0ba8c03148525c60b1897092fb0864047485181ce10d2047c051011d21362bf8bec8fb308fc5ae461b8b5e1f6230cc61900f6186a195c037065506b601a81ac907f1f2c41f48498be22f4a172c2e5153521062978a6a907b16045bb483b887a2ed241bc211168d09961e1826483ab06440ea46f980a2004c00880150df120ce50b882f80a2004400a80130f0520ae0b2825c904f02d4051482380a225f2047c0131661023647c8b4f1211014e00b81a313b90146532884d10920144046808f00a620f42ce86370c0226aa40dc48b1381205e5d38afc8f17267453f473781be096234cc43b01170aec4d24089802e0312028c053107a17342f7805080d7277463c801718c101464288051107601ac417849b0cca2b0c3cd8a010e4e014441d808b0112206c13d8267102e288c53d80a50e6d01be393879b0cc901b614e866680d7206c036806b109a163c4158abf08b21a62035c81b00da209c420857b00a620f441b8823135e014441d8053107a1e2c037845b088220cc269806b067e2922035c83300a220ec035801901d627de4fb825692a300640758258906f01b42bd8a0300a220ec26989b31065209e029883d0b0a161c426878b105501b6534884d00da209c3238789136e31f2036c051107601b4035806f0cbe20dc245895094d3206c534806d00d601bc564827116e12fb62938c6e8bcf179c3234aed802e0322549c60d0d0208145494a6d95da191a02ac0190189014e40d8053049e2b0c02a827b1445015602a8a6c955b03ac630405593562b0c300805510822124028883b011e02342cb8aad0c6e15cc42885cd063a0d044178acd88b62ea21a0c4d307de126c56640559586014441d84d3083e26ac047808900de156402a884910a231ac417849b152a20ac23185a317da0d041b44c6b80da01ac0378ac916e209c440d4ad185fa1eb2508c529142126ae34082bf1356209a549c5270ac526ae028883b00da01ac037865f151e20da422c5cf0a52298429f8293032e09122ffc24504aa178e0c781a880ab212434485e280a726ac029882305822a4c42288490d020144047808d0c02180c31b86391082165c34940538a6e014c02a85ff1527208c028883b00d601b40378a750cb620da4d5c051135529d62688a0284cb0bb418b405184ca0144426481f8a3a133454e426595a20992028c051105e022c044827f04ea205c40f8455157519ce1fb84db147d0996047808b04ca148453a84cd0ce529d6028882f152610f4035806f011e022c53a826580a220bc2548264986f1a0c0a7c14f0845303615d868095bf0fbc3d64acf854e1294334405180a22b0e532884c8fbf128c17b840280a301442308ad115251ea62c9864c80ff3034021405195862a4c047808d011621240288521099a19fc300863b159e15ec63588170fbe01fc3d4845d0b3a165c415883d1036210461b8709864e0fe4384405180a22b3a561cac315bd0ee606784e508450ede1dc83b693271d6c4c94c858346092a641c2c30c1a1a02635c833158621345688c6a9903281c2014c7f93ce308263ec29b0ccd31ee16182c5182d31e6124809d13b925be323896f0a8131de4ce8a0e98eb173c29f4bb197620f5a639c3ef156531c63ad8a3e98df126c17d853d18db25a43ce866498d7111c5494c6984662d5a633c33f0ae5) (ReplayFast.packedGroup 6 0x36363238789136e19a413f886e9a3b195c68e4d8b8c8e23dc53f89069a3b0aec4d282f101160e7415b8d451ac60d0c18d835f090e15ec68e8d8d0b46166c6c54d8d88660aec6c686830d0218041e7801502b21a442918d0e9b1b0aec2cc898d00360f3c00a816318c20b4268ec08b073a0c6c6a282f1090e15ec10d82170af234742d18d8b927e354415d8d878f22361a68ec08b073a0c6c1af8d4508660bc4243857b1a3a362647c890915be250268ec08b0436351410b85790f220bc424382bb0af634746a88d878cca1e6c386853d1a3d3476045839d0436351410b8579041a084c1788d63057615ec31c8d21090e34743498197095e01740fe8ac70f361c34340827d1a36186c4424d2d936e199449f408b8cb6022a5e4cbab0495022e32f808a8fc31f84220809d086d0a764708885125e240c696886880db30a4465822d053a2f240364c639196318c43a4d858c3a20ba4fcc9f91afd2c6e1ca82eb062527e64fc8b1a866f10d419b843293f31e2437888a113f2233a6c1ca23090936064f9843a9aff2ee44524d699772228a6b2c0bb01720ad40fe805c92a32ee444a408b811625426a0c0b7014534b61938b8092a3254403c87331a91254616889511a5a0b5403d82170e6612146b482d500f61ccc2428d43042e086c2a5807318ae04741748305060e04cc2bc824b1aca16746a083e9180d359615d8d649afb111c69f4d7b977222824a8c65f0cae2542532ca65111d35de21e8d7697ab2f542424bed97da2272564c92b1272250447289071266173c5644d79864e1c926bbc4350866285c19bc0e5066e00fa6b9c3591ae92f566a1841692a32f5416a808b12a135562cc8d7697ab01e45ea49519aaa01ec03b82170e6612146a1841712a235ca6bbcd750af135ce1af8d4305a235cc2d64d7585d20cfa6b9c7e108b609646b8c0a101d509e65b988d110ea09e444749519aaa01dc6a18417041a085c10d807b1a5a0b446ad843d08aa25446b480729adf24ec30189349ab735b431c86490d251f0e3e18937119e24a46ad8c749adb0d741cc83e69ad70ad40fe4d558cbe35526b0c0470f6a0d7c3f7427584ea097c45d4d559aaa35846b3c15f05a935866aa82b713c212126a1c09f1a8535566b08d5505a2085c32b8d63056e0aec6b3835f134a12146ae851d18ae35a605082589acf351410b821b0af2169a6aacd6100ee0adc15d85a30f0a35526b0cd45042e086c2bc85a51a8a085c10d8579057635846b2ca591a411e16023831b00321e126b1c35d07320c6a6b0c21b0cae083403b82b71a5a0aec6b0805900b6355c6aa811d013e257a6b0c657056e0c6418d801906be0d7431c8693134a357e62b851c9aaf016402d82b89a8b0d6417480469a5b197c6968bd50026084c4118d450a9606526a3c42b067d2f560b3815f17a9351632d80771a8e34b400b87331aae0d7c0458d449abb1a543274d459a8a12126adc9691ab31e7463e4d579a5a1ccc03b801b002e0aec18a8059023a35564d284849aa71c3463a4d478cbe351a6a8c7c3127d353e61489269a9724c461489368eaf1d5c43d4d479a5a352c2a58d470cb61cca6a6cd0f0d05352e00d8319056e352402c8017023a022c2424d479a8e35260b3815f0909351e0098823042606526a2c4171a8704c408e4d418b3a34fe5b988ce9a7b2dcc4694d3b96e6232c61488cc995701ec03c80170cb606ec0ca8cab03b2015c08e848507860f1c53c49f9845a27e269cc101020604dc06445638a5e158a69bc8f507de2412653cca710fd342e6858b731a6b230c1f788c09a5f006c1898cbb1a5d34ce00d8017090a047402c83131a630d7c1ac84329a5f065402d81d89a5b197c695c07b1a5301e416a4d039a0623ba693c92711fe249446e8d25864e2102691c93b185224d2690c939185224ca68fcd1b0d0134763c886811a3625bc5b3cb671271346e493860312493466323892a9a2f089434986389a2b24fc3e18931126e24a44828b0f1585098644588bd04c22292689c90909a6248a682cd0511fd344648d84d31201343e48284d3123d2fee4828931126e2c3c3018bfa9a1b24c45468936961f2c3c49847918f22249c29789249a1724fc47a893d123e126c3d64d09920e134c4904d078936247a682c4d31231340e24d89188e8f14a44b747398ade065237cc399062500e601d803d04ba0aec039807500e23034300882f0df230a439c803f00761a0c266843b0cb61d1c4e380389a0312a422883e5177a33fe644851c99fb057405080ee99f718e410481ea872729fc20183f111f50c06180836507260bba67cc23b0db933de071843a99eb110c6324c1f8182307a57ac10915e91d6617d8758991b00440de8c8c99e7094c2bc4c6b81be112421a443f887e31aa285c50b0a121052678c43104b933be19d803e99db25f42bb4ceb8af2184c30a801299d30cec2bc4c79841a18e257fcaff0a9631e2673c0e50875339650b825899c7184c30a8a1683eb18ec31981f5044933864f7863699bf0cec19e8011007d0ea609c818086a70d3c1d4835299b3336409f8c93018d336666c80c719bb0174188841499b3016409b8cd899b70ae402c8139028233661f4851c99af27740638057035133564db8aa299a715d40de883299a311ac20b4ccf844a28e2666c4551926105a665c1a507f6155228cc0290202)))) (q (q (ReplayFast.packedGroup 6 0x350c125496f91961ed66888a9c8bff240c48e8d9b1391076e32b81da83cb0b1c45541db80da0bc42bd81db099a1ed44b7835f0b3217fc0f2892b127222244a088bb12662fac30d45ff899a17fc49c8a8d126517fe6c684ed09d217fc52c878118ca03ac12b45ff8632016c6ab85ff14b125be0ed87b51b1a01b4023896f1b15364e3a386869b171334675cd1917b32f6422a826e97b309bc632894492df13a427584ed12de16a25bec1bd04b925be4b7801117b2023c12e496f8c2a06f46aa47ef89e613d421b878d142e2df43f747b583b601b42bd87b50b3213341788d9f0c8e1e244eb86830cfe366c67e86030c3624d20f2c6470f12275c4c6862f0d05009656487910c8e1e243c786a713ae1c3c5e886830cfe346c4b7853d004a07946b7861b100e2334481892f123a2d540938afc8f6b15ec17884cd0b521ed46758d1991a21ee445d4ceb8c8e1e2434189d70c5e1d1e46982c7117918be31782c70e8d1ed602387b508222844646c24904aa063c3bf47b588f2105c6468a1118ca02ec3d882d30f69323627984f5191a1fbc0dd82d3086233aa60ec1050f0230740804be786be0d7428d498d91a624d449d88bd0c0625723a3c747119118be31788b28e8f1f54466462f916e20343e241db80da1d1c6c6898d1a320d7c1ac835d0b32147428d8d9f0c4618bc5f381c386320adc02d848518ae0f3c0aa80170022070c0ed821c9a3336345cf8315008e0e6468084550f453406242851d02aa2f524c6c98d06be0d742cc851d1b3e36645f3cbe714b133f615f88c897cf105c05d8c6518ae361c6804a65857e232a4c6cb9f062a121402c8399144609742d482d30ade15b40de803d079e046c008474785e215ec6c98a650e8e0d7c1b085991b2a362c508826f131a121c68c8342931b319418c82b71aae12141378cfd048e02cc62b81028e8f364c18a804700b2016c1cc839d1aae2e7c242857b05e209e42d48be70822092c0cb81a9031e005c08e80791aaa1d1c4c64be784f22f5403b8d17048a26340cb8747857e366c4688747119129962bd869300da365c1af835d0b32367c5088be7090e0d0c20984b10c8e29943c489b71ad6368615f88d297cf367c6cc8c650c8e2f9c6cec8d3126a30bc49d4be78f1e25b43c489d705e22f9c12a861b035636726cfc8d11a430afc6904d9d8fd624926cdc2bf1199366618c82b700b2121451182569b2f01b45cf83150b52016402d8399073a1214511825d0ada06f468b4d939a622e7c18a804700b20e746ab8485144610d42088d929b2b234445d82c71a41364e12382789b2306744524d8d89520d0a68cc4131a31362e4a0888b04da22f268cc7911ad61e6c38686a71a32186c2a08939032e32ca6c3c0790e6535f649588ef11fe340c56f4d5992d21e3c6ac864711a135ae68e866903c6274a036c65f00d9342e4988603126d2ab66618aad086d32962ce85a30629316e29e89690f3a24fc0f1893697d727f433b4b3b9206134c48e4aad89e6285a4eecb3b11fd276649e8d371b0d01b632d806c84c7229c447826310b126ee2068bea92a31abc461408b9376191a036c08b08f201b2168c8f907de2422106c4e9027e132a036caad0a96022c24382bb05e2083400c82e9060a0c2432b8ca505a2164c4ee8c5b1afe364c4a88a7f0e4e1e6c45089d900da233262dcd7d0865277624382bb048a092414980a505af0b5c334893e85af1e6c393840b1a1623ca168c6570a960e74178857b05a20b5c2d549d9958a228216bc48705e215ec4ee843b02c6276462d82d7104615e24ecc2f1090e27644eecd6912a22ee456f889293b30aec21d82530d0218042bc42d1890e04fc26582d1048a35ac4ec89dc9ad73624563879b0e4e1a9c6c54ca5841a022c32b8aad06120ba42a5839d05e215ec2c8859d057632942438d8d0a1a143c6b5821b0876058c16a4d8d886635ae15d8d211a7726e410989c111f22b7c4844d0b985223c2652c4cb1a7604fe09f8d90841b2ab4045820d194a342a16bc07905ad342e25484130a96092469f4ca581160834556854b0af616442ce84a908260aec6908d3b0966121c652824b05263632106caad0a96022c1ce857b005e2fac5cb835906ba167c32b820c8427230469a87ac841b0e74685813f09960174348852302b2322416a8217042608340fe82b5016606540394d0b88660e741788d0b095e35ac02e4d939772224a6b5c6910a46056416a8249042608346b54d0b8996342c6c8c1410495361e3d688f4955b196c5564d2982c6057c05180709a3b27044644c7988660d7c1ce831b081a10ca556c08b08f22ab210dc21b18f12ab60458d1d096610342548d291b1e34a4556808b073a347420684b309520c5400d8d5d0b2e309c16a82d102c60962696cb73119a232446985cf1b0d34a60458d1d0966121c2bd8a0f1a3a34a41ae808b0af612cc25484b108260aec3498a649a53022c68e84b309522ab425884131a5a34a46b64d2d857615ec34985ad14cb263431c81f103e6092c508cb73119a232446988d114ca173c5084aad81160e745df8d1d096a10342198413095201dc10d82171a5a006400d83030af20b440c18029020a2ab2696c08b1a3a12a403d8d6d073a10342598487062a34b46c7c5a31ab934b62bd820d04361a4c69642d780f60b5a696c639141f24f45078d511a59) (q (ReplayFast.packedGroup 6 0x71410286030fd6257433f87c3194d09b65ec8d94840b221413688b683b3234449c8889126623dc45d8907046619dc29783ef16ad032600e80a10b22167c064865b0a9601b41028745079e09e400e865b014216446cf857b0cb60074050859f0b220814036854b01921d141e78cf50c8e16443c7896d100a0764413c88304f6219a0ecc54b0af6180c42087eb0cfe0c740d584cd086610ec6738411007632cc0ca81d9042a01ec1048d5a900b221413d88688e8b1d1426684e9100a2dcc4668a8d1195201658e806a8e8b0c4c02c8b1b1a661214511843b04ba0c5c03d81c0840b007405085910192196c0368481040a17fc4a8860312dd08162c88d9f0af60bc42cf859108de1d1427e85910b3e0bc42bd846f056a08142a58455082e02fc05a8809007209540db8193011e33141ef84eb0a351d1627e8d9f0a320812273c603132e1d22102c6470f1e1c3c4b68bd1053a1ce442087eb0c0630a401b82050ffa0c9433f81510d720c9c3a284e68ffb0afc45f473984fa220a28cc45518c9120e49d8903123a00344794481803a02842cf83130b22196c2a580f908d329646cf42278cfe1a0c079c0f31b3503e66ab824481e7180c53240a18192196c00e80a101f2089c07943cf89d210f45ea8733078610ca113c54b1af633d43e684cd0492104464c40f381e60c4c2a58d57163624f452c87cd099a2fac24240f981e6152c2bd80f9062224f46c5822705e211a41e78d7a88d30f441f483bb17aa11544138646879f1a4428d82b78822092207cc3130732362c348822701f235ea113c4cd0f9903e628d852108d203e412440f3927a1654685857b0c8e1e3c4b68c6312ba22e2050c0c90cb6007405080f30b56152c036822701ca00ec65587331b0a20143fe8431085e2f54699422796fa2d0c12e40f38b2a098c69840a1803a01b42a5865b01920adc39c83110b5603cc1f68227014232ac03a85a501ae3342050c73309f2361424281bd197a028401d422785a62df41138d8503ba01d412e8d650ade15b4051848309020f3a079c01d00da152c32d80c9056e1ce418885ab0a3203cc65585a5049235ea079c6910e7216ac3998d731b0a0fa40de80f30af211543008d7115161212413c78f0e1e238c4438b2f10d51ce6178857b1ac20c4c02c8b1b0b56095c511848509d632fc6c242b78cb600741af835d061e16543488d4d0a36098e2668d0c838b344415b40c980ee007439c85910cb601e439989f90b3e152c0648a2d038a187c697848509da35b468b86930c7233ec0f98195048a01c45b9882704c534be03b81c5023601c40ca8cc1048a29646ca4c2d919a231c4658679118528b603c873313f214660368256819301e439989f9062e269c18983990191055646988c709362302064c07700b6016403c861f13f2355c68b84ed1976121408d8155048a1474064851908d127e60b28d2e8f87134c4564739803a01b432d8739061e16ac03c873306220fa403b861d0a9615ec348822719761f0c6c584f5090a28b4083811b02ba0174038843b086a15bc2088cb316e6365c4fc47c380f21f0c19f856f18591f0e03b8a790f86077408d80e11aca028a697c15d09091ce669780790e66152c6c385ab06260e6403b805b03b21a4465d8d8b09ea121408d815d00e21ce421d4d8b9a1e1f9a65dc4ed19761212697c0790e6601dc2a58d871a5e01c408d8daa9b0f1a441af83591b16353427a843292a3297c4a888c69977055429040f3882e149464480b501e6096c65d803c9a9b353415f88d3118e230456988c29ad30d7c1ae851c9ac324f43238789133a24fc482891f001a23d268cc503107133ae47e849b11d1007632b801c982330443234a0f846622ea3fec82f0ffa1e0a2d2c09d0075007632d801c856f232c3dc88b483b7046c038415b9aa224f450786470f12275c49f853d1a0500760ed806d02b616b41ae835906be169400e8d8d056e15e46288d01099a095467542b78b4a16b46d684cd09da13ac6c281bd19d5007669f85ad02b60c2c1ae835f0b4a00746c68bbd018602ec02e82b70ada314468084eb0c3a0854039819f032931461e38732856f0d741ac835f1b3211f46d6401d82b616b41ac835f0b4a007423c841718ca02ec15b87c30ada095215bcc51056d00760ad85ad06b20d7c2d28d311a32104c258801d0c02343c33f4cb3833e06540f7824a803b1e0449e801d0f86067c6594d19882e319406180bb056e1f0c2b6825d144603ac6c384848f8729e43c142b784de342468c415b8686056c30082b71a7e2a2c6d742b782b618041a185ad056e2a2c6d642b78b4a056c2b68319068616b41ac835f056e0f3430e8077042a13e421b87c3002e02746d147c3927e15ec6b08195032e1f0a15bc059056e16b42428a23127a09741378da9002e027c6d1415b868616b41ac85a50af2056c69f8daf09da13ac41781bd128a35a26d7c5ad1b5b1a445f34d998f061ff46af84ed09d6004a0adc2b7068616b42d28d9902b6027c6d5c4851b4f13341b0ca9d119d056e1ac85790632016415b834306c20d7c3c180c70376369c6d4816502b6040a6d4c2b706c20d7c2428c571446040a6d3cd43090a369626687e78fce233a6ccc5a50b5a0d6418c8da3002e36626d1c05b0352355c1254d998af228cc3c141db8cb6076a6cbc2c1114d362e2768be697d7) (ReplayFast.packedGroup 6 0x1a3c65d42638b2e0bac00d865f0032315c1748cc304c6099403b89f9038209741a1448388b63192132c5970b3a121408e8d4312fe015c4af856e84c7114c31641dd8cbe0774384865b02b601b424184cd0af209942cd826286bf1e441af426584ca169a2bcc4cd0b263432241c4cd0af2188c31889a508d315ec4ae801b08d2120c2cd89b983820952241c2f1127e354418d8d3f00b606a412282930cce1e6c386872709061f1449449a589e613d400a495d8036164c0e0825508d118c62bc82e90036006418483030c621a5431185a718322be43d882568c6313d42208aac8c470f3430e45ad848e35ea2bcc4eb09da005215bc2b7123911a6174801b183234321afc70d0eca14f469341dd8cb6056c32f84cd0b2e089a0e2c67f0c0626e20adc70905e215ec2bc865b0cae07140ee835f060a0c0c698815a86bf16b40ee82eb0cae197c242801905d20bc42a5830906be10ec4fc81fd1a7d0d7e2bd8d6083bb00641758c571ad216b417586570cbe121400c8c57060e076403c83e90d2214820ecc54b03fa35ea0e2c7090af201b40ee82eb0cae006c32d865f090a006417482f10af607140ec89f9134e09e613c88d11a122a7213cc64712ba1e244eb85ff0c621a0c3ea8d0483b3047402b81a903fa28420e2c2eb0036196c32f848505d200642bd854b0612164413c81fd00ee27e40e089a704ba07140ec41fd92fe2faa0eec70900320bac2bc8c570c5a0d7c2bc870900320bac62b81dd00360ba4036846900f201dc4fc89a70b5207f46b185210c46355412b81be83fb18b422a81fc8c6333f43ea8da08c5b18b428e4469890a197c6a1811d0f0a313c02b8ccd01d207f612b87a283bb1c2417585790cb6197c242801905d2152c2c881dd087627e423441dd80da1c2400c801b05d615e432d865f0a960c2418385910cae12140838c570af611a403b811513f207740e0805d04ba26340ec81fd0526191c3c4878f136e1bc44b6866718c60afc1458a5f14de16d445b41fd83fa3314318446992fe350c12584688c6318c429045798cae197c384806d05e215ec32d89a50af2133454545798cb6133417482f10af60c245868d0d1ac213cc27a801514c206f451e8578961b0c1427584ed002a16ac65f8da4934b197c32d8b0d0af60bc44d28cfd1b42366c29485cf1ab214f2586c4cd0b22089a56bc6471b3d2a2e49f8d51127a191c3c489d7136e199c34189d30f8a33f2530c1c30d0528b616088ba942f280c45949bb87de28fa1dfc3bf079a18e24dcca03116d22d64418603110908366c8888a82b7056c106482f858222d23f0c17510cd1c2632f804689cf210c40388e1125e1f3c43488850e120a7218cc941126a242449d88e70c8e14bc27342b7893623ca0adc93d02b6191c2948789133a120a10ec61b0d4a2982106cd7d1259070e16088b8808f195c02340c599fa347a023c21d003a011c0e180c50b2e34fc2cd83150b2e0c62074c9f901d503160e1801d008e087403682b70b4632945cf8059073a03a406284410add031620b856f041a13cc2668317086e1f8406280df0f991fbe5b988c70f07229c50288c28adf196c5b98c2c805b01ec01640e98b4632941ce805b00b22e7c6ab80e90822091a074cbf3082e02ec2b7820d09ea13cc18b84370fde03a22b7c65b048a178c12a834392a217fc3e686031a210ade10e82b70b4d0c666ab8695048e104432742b7838600741af8d5c83870074023821d00da363422981c30b36165c5cf83150732196c68084cd09d613b46c28265997e1f320e1c01d008e114c0e182298d1e193a0e1c21d0b4e35ec00e804708a62ef410e8d8d18ca0d7432d8d0b056e2a2c68040478386007410e80470b4635ea0e1c01d043a011c2d1835f1aba007410e80470b36168c1af8d451ac601b418c826500b608a432d86191b4a0d0c0e1851c84cb016c12a80f98bc603e210ec657003a167410e8265137615ae2548d5c88fb196c1e7cd0b07760f1635488a68777342c52f426584ca15ac00e42b78e6611f403c83bb19fd099610e801d0b42164c2ce854b00da0f3c132865b056e16842c9841718ca030c1e2820d09ea13cc64b8317086d0f162ce85a106221e0c2c983c50add1e0e1f48079077e2f521e2c4170176164c2ce82631abd099600e854b0b3a164c2d0821d04ca196c3998079078a0eec66182b7082e319406181810a3a15be6858950879f095c1248411018202ec32d864f0d2a15bc4fc83cf01d515be32d847d04ca1ccc2198bc4843b00742a58b97043a15ae2ce8d7a843b152c07c420d9b0610d2102c6a50a7907be6758908814323d4683893e803b195c00e820d0b2224f400e820d0142165401784131376152c0368a59095212c42c884870af6081412581f303de11e421a84330ade15ac19e821d19661e0c071882e840b08144ae420d814200742a5857b041a167c0178413095226e4468892111122a74133827b16c926e6254848704922dcc32388d30f1226dc3a2495d961a234a106c93d014200742d589bb073a121c2a582f10af60d641878d3b041a10cc2748d3e841b0834698421384262b5c32347458cd20a6c51d888e89030a6c151888e84df036c50b4205937203264e088ce8143195c00e857b0cb602842c880c9090236541028a5919ea09ba136ca5f18c508161368d95038b191c3c7896d18c6))) (q (ReplayFast.packedGroup 6 0x240c48e82b709a62a5214ec5cf0c060d7c6bc879b03de19920d8c8ed11d22aac35740c581e6031425484530a3610543148024818b03cc2ce85a30af603144658925125e23c446f893505f60a6c10e40c581e616742d1857b08de06c4062812b888e193a062c4fd0f22129c062890912761f6c42788e7125a0fbc1938d6f05f61c942b085d10ba61d8c4ce812b14fd031636380c5094e1e4417d873b110a366c34088b70c9e1184035829d032e30d438548b784e22fb239dc73b11861d1e55a8a5e8e770bec30d875513063492253c8c107b32aac52f41b181e616742d1857b03622d7418e81e5094e0f64363c8bf155a297a1ecc0c50cee0bec1ec4677910a099c45b43d98b9e2b0a0f2c8ab04ce21e20d8c1e511ae242448188e911fe2ad417d81b113fa186a1c2cb2f0daa0e1438d83d88c5f1cec5f841e58f222b2454586770e8e1d243b1896d13ae18bc0f283ef05f62b0436341e583ca2302095c12b080d2b263c88a8b0d0119de43b88e111aa22fc45483ef18d219da560c8b304662322545caab155a152430183ef064e221454588b6956b180c4814aad8c062382555c60311e5129e4458267117904ae09584a6951708cc5ab8c8e95132ccc4834a7d9172099c4434a65923a05d4434484d83ee04cc02e4391871a0e423f7c15902c6040a1f9cd3714ca22e20e9c2a903a5061e293849b0cd21e6c38686230f2a1bbc39382fb13022134201840b0bb619041f98289050e048c0c387ee94df099c45d4a6584661c02526c8e911fa326c4844a1188361dfc124819f09610ade15b893a93f3249447789bb11fd1f4646588c3117e34d451f41559ad6055468187d1056d2766440826711651e1649a89bb11f10c0e02b830286bb239c1ae8784934f14044af49a5921207bc4e088c2931b036401d495f9382231a3a1cc9f0961129e0278743094d04e609b8139048d257642c89c110dd20f65448646902f116463247ef948a1b565948cf912c1074e0e9819f19891ace11686dc8a0b0fbc45543d591ae134c46d4087810e020c2824351951a23820b8c4870962077c193852713e219fc34187b9059618341a886b90e621d3436a83d50a022dac0b88afc86a3275c4db86b30fc10206043808110620c9c1a847e1853e205a0ecc4d709b22e9c40b8a4503b21a0214fc5db053d1e164e088be846f173c29386770ec6275c4db82370c36188c0f182f5094a066203ec2c300f91cee0d5825484f30b3c16682788e4320f43528c3e8e1300445b646a783e608921c8c3910a7919f64db89d70bb230546574631806e00d42b2401d8af60bc4555801c80fb2b3c03e462d894a04b4334462385fa176429e461d948a19fc63d86828c33275c4db88448b5b0f94222851a8af312a462a456f8c06158e3cd876517be158a079c65f01e6234432d8d208ad7016c665454784fa09fc42940f38a8e197c32d80f3008f011c39c45499196180c466454794be197c265c27d10e911ee05d841a81af035c01d446b8a9217ac1fd430381860c0a234c6a30e420d3c1a8838907b110362a3801c86bb239c46a849b11b50c6e16782cd00250c663418d1118522cea181c4b108350b5e243808a84f3004439d4213882a106c060846a83b3183435f415b834a2f22036c60314f9011e614827d110900960ad839d003a00942cb8469081a12cc2b540258cae00740ec815b073a121c178857b0cb6197c23d804705d201b463c8025095209e2036c48705e215ec2c8830900da084c49e406d85d210cc21d85910612152c1ce8d7b00da04fc22484ca80db0ba457f402585e215ec18d859913b1007632b801d02b60e74036802506ba0bc42bd865f0cb6121c6a887911a161a0462d8cfc804b15ec178806d003a056c243839d03b20c6c698865f0cb60092036c65700d909b626988e880db0c0c0ad839d003a0d7432f854b00da0bc432d857b090e09b46bd8245052609540d58249014a0b5c6858da114ca366c0648ac10ac509b64c680c91a161e6c3b2826c8607195c32d865f0a96056c2bd83190606367223cc93b1b4230a218cc79b0d4e2b5a181c4870e8a2b1c12241b190f6240448188ad0362158a109c2131b1100966c482131b3d007600e815b096607641ce82f10af6009423c8bbf1986196c32f804706063452012c01d02b612a4259841303b20e7424382f10af616746528bbf0036330c32d865f0efe2544113867d1a5900760ad840d03b20e7400e8479177e10ca00ec15b095212cc24382f10af611e432d865f003a0c0c56483190c8e1e243c789b712da199469385d90b9e2cec012447986121c22234c5930b360c6a1aec59d0b460c6a1a1c88717822282132cab5064e2932131c87704ce22a20fec7e10a01077654e88c683b311e40adc06d0e12006400d82eb05d2056c32d865703ba121432f826304ca07640fe83430b3634c430c8d3f1a1e047403b846886871e1403c807713f218741a185a683fb0ba417580190a96164c69f861903fa01dc4fc89a71a1e11a20ecc65f090a315c603835d07320fa46b1807903b1099613182eb0036197c00c82e906120c0c132411d823a350c4bf805712bd09962d3826500f201dc4fc861d0687095c60c4265890a350c4bf85ac84c70bac00d865f090a0ba42ce85a30b2e098c3c2831b1ac601dc4fc805b0382269c0d4825d04ca355c12287ee84cb) (q (ReplayFast.packedGroup 6 0x2f465de88f6978b06942a8426b84d622e25e1c015168109a6458826910c517ce2f98636978316442b94193832606fa0f6c1ed03ad2efe06d8256884b00dc01984250fed251649e894512512ef647282fb1255255e476895712310a5e14b869c974f164c55f4b9f806614ea5cbc91b11da236c4dd88fc92eb23b453d88fc928b162c443427584ea251445141f98b2a07e24b9c1a30aa90e364b9897487130e341c484fe972324ec294892c96fb0cbc1774365808a0d92104c20903a92db62c1858510ed2dae01480fa96bb06842a84b5b927224ac2e789408b1316242c5887696af0cbc1b14b4385da15ca4a5c27110a51d0e05a8418804b116c63280c10e86116c4a580250ca1263e2d0898e96830cfc55f4b3392ee2c8c0d3805b06252ca61e182ed157d2c3e66b877e961b04e40c14aff867215ca009ca2f00252b5e2e68b2c95930b0445e4ac787920f342b9420f841e082c2ba4215842208542ba4ac386aa1472560c8e911da2814455403f807a00fc2bb49eb91de27ac48c4abf8aee25f42b943c3878e0f0c2b94ab58aea0f2c2bb4a1b8a5e170a1f9ca1b11ba0fcc4924a9b83e618f2535c01b1645210e0fc854f072e0172282c505115907e62a981f90a9d023e0478ce48f9f1f3c40388430d69269e06f8a6b1639257624d895d02ea269a493c935125a149c54d40c78cbe031c2668926936b0a4c4da4aad8c7a18cc1078224913f173c44f4a9b8afe26020e2c1c5105e1a0a549c2591046095a545c2bb185129ae411825894ab149c2bf81b093d722cc4968d0513d6219223cc58108f1281e1678b9093f70fbc4fd40d58166035405149fd8be22a022fec05900ae17f24f5c3ef09362a124d8c057034a25e24d0cbab1802091c0d280bd00b9260e4708587110925be2ce8b8292d711743ba49278cb6089a45bc49b133a26dc503800c88f71cc44ce89b708f61c0244ec6cb015d127e0ba849e909b063c0e047e18b462a823edc9c912451ed654e88ca8c7718ec36dc9a10c690fae1cd83ea8a8b0fc436d4023804615120ccc58103310f3e00b83ce8a070fc466342c98a060b2236dc0230db515162818c9c833315140cc479987de29aa3b0c57d15251cee0de8b4287430e8465446c987ca2a6a363c1bd168112ce259841488270f246a342eb8826317a0fdc2eb188901460fd805089ab1354352c16f0a010f0631e83c107cd19de223864b0d1e35ea324c8e30b0e221a318c8b104ce21fa063c053018e194422786310c87216413d88748c63014c0638651089e209c02980c70ca2113c32d8c2f10090f6646083d911e118be13d88788c5330a4479447b958e11ea273c1a3073d0eee1ce854e818f031c27388cf018e139c32d83ba8c4f118432845ff84be09a442a456b83e218f2063c0c712dd158e0d1897689cf014c258c68f0c9911f644e827310cd027e04f82470492355c426417183ee0172063c65b02e1027e04f8131018d053614486e7029a0fbc364447b8c8225ac123440d8f32222a1f9c5871101014e32b8052879f0394630435f913609cc43243378c86100a181c8c90fb2226a029c02b126200ac0298d7a846f21bc0c4c2731149014e015847d00a603cc0c4840d060615ac258805d18b211ec20a845b057209140d18c6100760de407441898056196c2bd8189127d07662548453082906261af892880a7014c015893e80a7196c01583cf01e60fcc11b85a100562d6c0c48053034a318407281d916b6111c19b8cdb19b2091a0ecc02b0cb6342c2bd81d889071d842b041d9919e24dc3e9880b108e23d40ec891e87e7196c07982370b4200ac2bd84831a16233c49b852f07e5120e6858905126e34dc587852f181a120a11bc02b127e00ac11b8928894f16943bf42378056196c2bd84a7126e1f4c405884711ea221c11b88b8894f00ac32d857b06bd120e12b80cb0c5d0fce44388b907e62fa21fcc26711710e160cb8a5486bf11e449b402b8cb600aa17cc87b04f6217a132c0c108b6307210ec4610c9d06c617d8247048a02940cb89ea830f063c01e40c5978621ea015c0f30b3a168c2bd802b0c92189c01280c51196220c492892f11be24d414d8271043a227417d88f104f6252c43340c59b3a00ac313802501e61a3c324859d0af6061c20a8487018a05c625385fe818b330c18e8d6b0f361d944208805164a19da015c0f3018a06c401588cb13621ed2015c1b1018a03cc2d1857b02e224ec4738d6f1362344c4848d9304ca032c015868682e315ec07985a30b3a03140d8838513620d7c2b188cd0f9e201c4218903123a134c4f8817116e6120c48184d3064e221442188070f9e21a427383f905f21e543f089c88ac703cc06281b11362129e301895088f318643b187eb15ce30a21c2c9270c9e11046828a8c83630314079859d0b4615ec0d88925123624bc47888df126a173c17d8c9b0d4a1f120d8c0c5030e11e20c4cb5b00d5061e079859d0b46129c3c8857b036205543cd870d0eca276c31883850d8e0624466884313a624746cd8186870b249c67e8c28853b31cc48441d98ac6298c2ea8a630bae0764546418985f6173c301861b157e1d543ae8969006e0c74192832113061dac388879d08661fac4ba85c314c6113c0c4887f0f8e231c1c28862836306c414e835f955a0f5433f429d8f220a7447f8d1b1a0a31ca14ec2fb053a) (ReplayFast.packedGroup 6 0x4763c084410ef604742ba8573030e104c19f824500f2092432f897f081e121208ec441003615cc2ba82e906720e3427c87811422103c32f811d09090e363c0844100ee06fc074840f142103d65d484410ef6165c07a82b796860f0c63340f5975228e43008aa081ab28e40088597090e2a4432880d5159a11043c080f5056e197c074803d0c0211044a8403d8aea15cc0dd82ed007903a60748d4904ad0ade06a8acd14ba28e40aa81ef091603b20f7c87f04f6218a0aac86101f309ec43e40f59522004406a87810b2e19442208acd01d62a4c12c861303762bfc01e40d5952229742cb8a39002203e41ad865f0ca2055407a825904ae03540de8d6682ab1de4328844f04920c943bf40d58ca2113c0f7835b0cbe121c12c8257037a06ec15d89e105aa121406a865b06da00f417685730c021f6c15b8d03071a055207cca39152229741ad865f0b2e194400880f9094e10b427a873b04b103e62cb8a39090e2a4452e835b0cbe027c00884850cb60f0c582825903762c3c00c837d00b603e2582c0110b2e027400981bb02c6095204ec77f013a2c3a253c02d13c2095412b81bb094e00643d84a9195222ea2565c65f07892a86220865f12a12a46062845b0f452a060718682818b165c06287a70f451fb6476895708051e660f183ad8cba2472062ca39018a197c50c83ad0c63280c45843ad818a197c51c8a1915020044062865f1472286432c8631140a1fb43db8821115622cc45e8857115e1de445489c90d5e0bec3cc8207058a0eb400686bf0e4e2e943cd8c3e950b23bc0f188f28c63031432f80110cb228e41ad897d143218c44f5c9eb1503280c45649eb82ea03c4280874b0e9a26dc3a7872713d62a143f687b7104222ac45e8993093219b403e89c88c6328e4062865f11fa22c4503890a818b031431887790f45031654080c4950f23f41f788ec9503099c28246319472004452e875917ee18c23acc90911fe33ac47488d70eb2269251cc5970961288626d8b929413180452f4a0789b6280a4bec97d17be23a24e5c2bf1b2d203640688bc8e87243448b85cf12211c5661084070a67239c17d892c88cf0f8c556411b857e1a1a071c2c1115d0046008859709cd00462cb801100322bec347871501c6194408d8b03190e313419d82e9067206f423380290a9e2f0c0bc89ee82372bec34780110c4214ca071c01102360cec008811b05d2038c5d4411b8b2e046a071cafb0d1e165c00887430e2a119c00c854f13de188405e8c87037e01dc07780e292fb2f7c5434743865e046a38ac0110b2e26c4424830900ba153c383c0c300a3106c02882468da7217c55288fc8c3b1aa4457453f89b61a1a008c597002219320c2c20f1441046e6058bc081db21bc13d888a81c71de45868b6a80231a3c0718597007e26c4008807701da044c29f816301c206fc2ba86010c22075c29d895081db004403b80790d12038c2cb803f136227bc02e854f061a0e5419f8b2b0aee06fc503811b0cc100460718597007e26c40c2801101da27bc02e854f061a35d451c842b80f60892008c575156a185400841859782184c5d340ed8b2e00fc0718571016e01643448597136226bc1238bab026632840518185173220cc0768217197d061619f841300f60f0c24282250cc2178451c40e38b2e00fc505818501c62afc008897d066a083c21589ef016e2ea421782470266028a29dc2ab052110ae31b86350d1e2c7a071c597141626c403b80e3044a14ec215853f16f62c7c67041858b2e00fc2ba85770c02185466f80e3085614fc4f78c0d030914fe0898d40885713c44e541858b2e153c19a8a0b0f4e26c458f8aad0d122ea4071844108560c4c02c818502d2046404f453b81c615c40df8b7119ed14ce30885970a9e314430a861313620ba41828307002a15dc014805d037e194409c853b0a6628a40738b708a77036c29d417981b605e429dc0bd01f514ce565830508cd046e070811b04ae028c6a480b7073a01721e2ca5f078914ae2438c58891b27cc66143af88b61d0a1c1c1f104490c9600d818f160d0c86190832512a90d6e3ee89171246122447c42e186b600a20a4c52b0a661772069cbdd045e177429a8700813314fc29b84fd0132034c34a8af881a7006c00b893f0916133c47a80d3014a09240c38a0904a9034e53d89c90e460aec3ad848c813314dc29d853f127e122c1c1824f01e20fdc26787d310161dfc05280c1016623d401c8a7b05c21c8c37e847108e629ec39489690e461d6c4fd8b3501320ebc0a480d30da61c545a8862306e914fe1c18b04891b095c12a80cb169e23d40608aa08707221c20f8a91133a1c1c4eb86510af614a4540853f083e2a444ce8707136e275c328857b108a24fc37f848d032e066c122861d0706002a5f4c0f519192a86519877e95231cc41fb84cf0d060aec5488256891b0fdc267848c950314dc2d78d510ba2174c1fb84cf0dfe1874246c48d0cb2233a30ec4cf0fa6202c423861c8e0f11bc231845b11c623d417d8489072514ee2bd8aa114390e161c2840686af0d5c189833f08222fd21bec3c306f90bfe351870707de2cd4210853b000e0bfa533c05d0bf22a024ffc8f91212245c24489fe932f15f4533899713c92f665ef8bd908092f7e1f883ef11f52f663ee8489122d0c06197830097ab030c22d8cad0209))))) (q (q (q (ReplayFast.packedGroup 6 0x11545da423387e229a20d9c2330dda09442af81b307fa1b721a3c67f040e1a0a19fc3f119690be62ce864c80db136c036429785f6216a136c9f5080909a63d3844f0252037c17084388483128c2ea8664811f1c2404782670e7d03662cb8b2a807b18ec01e81f48027037406c8013007507760c2820f0c2a1b6a0c0c43102ca2afa0a4c5450cfd04ee2208bd501820404604810482532e3c58e815916190316094890d018a243c00a89128253244c43e857b0022243c2c38aa711b1035658180d3992a15da062c58110f9027e5098b5301ba338a03fc51b0a4604ec0c04007936e26741f88c230cca100c0f38129071e2914350804f0da21c143b980c5000e02bc120809f02921c02003c007012e01fa062c99d07e2100c1c786ff05f60bcc2ee809f015e025c04a87010b6e140a04fc99d08060e3c5ac80d312c1021e00380950a062f2c1d88374807f116c5ea8025183e31941ce84c6807b0f9c02d822480732994280401581aa28e400885971752297400a8039007e00f40438a19028e1e9c2688861018a2312043c09f0b2e29743d3808701d9053614c8296810f165c01f809f0f4e190c52e803f0b2e004451c80d51752005401c803d09ae136404f87a70896053423789c1057e0a6c3cd87950f3e1c9c3778751010e03143f1886510b60bec201840b14be19041fa82890d820a1a062c011002a165c06a89c10f361c9c5d487a70896053413d80c510ee220459c8a5f014a18043bf81bb0ae90536317885c813f165c0088a3901aa2ea452e8015007200fc01e826d007e297451c80391a26165c00880d51752005401e823f013e03c43bc8d0509b2135c26983d510621fdc4d288c30eb20bec3cd8795057e0a6c32083f50e4e1bbc52f8289050e102c09182030d99027e52e8a390072165c00880d51752005401f803d09a60be201ec4cd124623b44af88c70f361e5414d87270dde0774237814d11fa25d453f80a514be255c300877904d2092404f824703ee3284242877f002e00f20a6c727057e23b441c87ff08961fb431f864114be27341438203029907764768a191216112c1f887ec807f00e400a8a5d1752035451c80110cbe2864225865d007e248c19f88ec807f00fc0a386650f361c3439384d111d62364486891116720bec29480a514ae150a0a3c4d1122d00fe26887428073004452e80150b2e035451c8039007e23b447c88e90f4e21740ba85010e9a26dc4e08a850cba230201fc039002229742cb8ba901aa28e401f8147144a077419fca390022246400a80d50cbe1974485891d07e2078c4f387ec828f165c0088a3901aa2ea452e8015007200fc0a3899d0e4e1d343cd850109fe19941c5833f134a1e9c4ae433f8b2e004451c80d51752297400a8039007e1c9c3cd866903ce26743a68d190e461bf432f833f0f4e19743a18a6507e211c41b881e30b6620043e4807d0d090cfe393879b11fe293432e8902828f165c0088a3901aa2ea452e8015007200fc0a388ff067e197c1c98bd905f6029446b82470ef20a4c55b86d2867f2a7446141478b2e004451c80d51752297400a8039007e1e9c2258147067e197c1a582fb10ca0d1c486434b90b623641a3c17518421404052874d136a091a19fc33f05f6216c24f835c867f219424f8d1c828f1e9c201840b07e2029434182bb028e1f3412a878d14662c3a0a3c65f048e092407182a901ea06a201fc92312121e9c225886f0a6605d4280874f0e4e100c54e83f111a6197c48b40398022297400a859701aa28e420f80390ef200fc49188f9125a0b44473853314fe1c8c394899d0eb61bf44b4874d153a2e4c27f88d3063a0d2c32f8b2b122e2e4449d867f08e216cc29e403f802228e406a8ba9002a00e43bc803f01e2107c2ac833f0f361e7c3938a010ea20eac35789c91a32081c15d814715822fa412b4147828e107c5c9800d084a0d1c16082fe867f165c00880d5002a00e43bc833f1ad62cac18e8a9d07190eb63c58730871b107c46488bf118234d44b2433f8b2e035400880150cd20a4c12380a50cba2a1458a89fa807f107c3e387ff107224644768a8712ae2a7453f88c70e461c9c32f86fd13261e6c485868308e21994336838700f900e620f801114ba00542cb80d51472280c01c803f11622a7446380f5067e1e6c3938975014a1dfa19fca390022246406a8798807f004451c80d514ba0054501841f007e14144f58856807f165c0088015007e03d60dd80e992e2095201fc09d13ed00e64378923117a23e40ba85010e9e1c9c5008a7b1726029418e8249048e29dc3be4015975211043bd8acd0b2e297406a8a390022005450c803f01d221fc48c892311fa236c485858d153a231c01c87310c320eb201cc3f70f021ac421080cb063a095c53b82cf00721dfc594841105dd03a65d4844101d221ec13d8b6281d3165c0088a3901aa2ea452e8acd0ef6110400a803f143203a4280817510ca21bc42d886110a616341fb80f50f36047633482db0d0503d6280870d1402108418e834716561f5453240e98e9e280434182bb04ae032c3588154807f28643188a19150200fc53a88ac807f28641fb803f14022c5a01fc74f0a0228140ba8856802b2ea456685971472004407a811d0c02184c30a803f003600543c084410efe103c32f80e9078900fe3bd84410f0200fc58381bb1595) (q (ReplayFast.packedGroup 6 0x1a2c49f88e307f2241447a8d3705f629fc2038491014a244c082865f02fe067a3dac0a107f2343c34a865906c1060e06586b08207095c08181010fde02fc0c140a187f2241457c87a915e623d449488e305f61ed449f80a11142003410e891e801b126c00682c98e4e306a050c7b5127e1f0c3d4892915e6238c57c88f505f60fe4482880b0fa6193c230891f0142343c0068099133a1c9c489874d0f36049c32f82c9119d1ed63e187a912520fe448283930f6a02645d747b595e61ea41fc83931252238c57c88f505f634dc4508659119e08b432a87b48f870fe445c89050c9e1184502891e8f6b24dc32b85290fb6244a335c59b0cd504ee2278c650276144c55d43f9910e0b4c1fc47b191721e3612f88a088631a2c53a891e85a7113c0d7894d08621e341694431889e253419e81af02ce269a169ccef08620b4a3c5c0c118091dee22b82088e7f2d3448d46f5951a2104266831d198517fe2ff885704e62232344c7c3116119ae39f89e28c8711744c3447d867615ca159c13d03ee090c159439380da157c48f43518fba31fc51d434f869e252c42a434f84e609ec43841e586e232e2036c06d0cae1a240f286590c9e110422389ec85ab09ec42c41e585aa01b40f2865714b6165c2bd877b12fe23bc47588f10a4e23a43218cb486070c9c5f78a3e85ab01b432b8a5b0b46165c34488df11aa193c229865514320d4212dcbbb10a5071e12b82550f62005c0e040f781ee096a036ca5b0b4601b443b81c704f6216a0e3c34f14b6168c32b806d11b20e4c32c8a9d117d01b632b86890cb201b43c081c7155e0d3c47d89c91215071e32b815480db10040e3830305f619640f28a5b0b2e15ec3bd868900da11f4335864f00d60f3c2238197161e063c12c825501ce0b5432a8791036213142a0867509121d7410d886310fe1c441e88b2e8cd701b43d1447d80da10040e383030f4610040f28a5b0b2e15ec3bd806b0caa1e440d8835f855e178c64886f480db1004181865903ca195c52d85a30b2e15ec3448aaf00da0d3e344821c80db28641a7891b11fa149c193806d15d50d3e200848912ce1c8c3ad86fb0fa10c0e344877b0cb2232432b890d14b6168c2cb857b06061df44fc87350caa25b46934303883e193c37d8a26838f1dec4ae8689038e2abc52d859708fa079434481c7155e0bec293830310e2214c05684070e461b7432c878a86071a240e38aaf04e209ec42a41c783ca195c52d85970ef61a240e3890d11f621f4487889705f609dc0ce886116de08743aa8a1918e1071e32c8a5b0b2e07942bd877b0d12254426d834f043a0c0c0e387b4869f11f41af81c7947e1cd44b6870f0e62275c19382fb0a4e19ac4f2834f1302071c3c5487390e609c444647d5915e21f20f2c65712ca26bc3ea81e507e222be13388ae83cb1f544b281e48fab296c2cb865712ca26e43bd897d0d122abc4d287d50cb2193c03583cf088e2c3c0c782550caa0aec4f389ed91d627ae46086fb11d9279e1f88c291221269632b89650d1225f455789a504ee26ba4dcc90f07e223c24dac90d07e223ba4d7c87d07e221e24d2c85d07e221824b2c97f088225924bfc6890cb2195c52d85970c9e19542298a19044d25d6138889692cb1a24327495d913609c4440495794922dd4438466b8a4e19aa4a8c89504e221ea41cca75118d1f6e24483368fab225c1f888928f3301e403b861e8f1721d411688708f030afc46240e1910a21dc692887a8147028c038403b81c200ea3becbcd12191dee2ce8a5a8eb3086410586348e7f112c2cd833512b20f341fe473b8b3e27f2384c9b70dfe19a42398293020e0a42382c8850b9e220237cc3090aa914c629887010316159214bc29710b91bd612a8c4904b11bb646789130db7310c48240d381a615ca2b7c28d0ade11da366c4d311291b06328864d088e1a522b1c01b0ac51a16183805c8c871954555463b8d1a287c556867b07c6002a318c7730bbd18be05b80708bf717ec5e2462994622ab21aac3550df1186623089ae8bbb178458045c98b42299a2b7c6eb0de908266c7865083f718cc31a83df03f608242e54551956a15dc5838d7514d5061e00d8017030e15b42a84269963a1cdc4f682688abf1a2c10e454582b2055c12e4543978e1992291c45d0d29141644b888d140e225227cc61715d1136622d80c10201135e32f8a18885f05d46014397912e242c4d5886086ff290c43540b9817201c215cc68f0cba34320cfc249048e1dfc0cf82b8818b153c2e684e7094e3184328864d01d601c4223844b088210bc06382ef0cde0db42e4839706fe01ec33081c104aa2eac15d8247014a135c26c80c510f2222c27c887c89b3236447384f911a9031606384d9018a161c49a88f10a0731fc63744d989b2243c49a88f109f313441f8846c89b3348c3148a630ade201226bc87f1236236c476890b124624742c3856f18dd129e630807702c626e224fc3f11842100c3ef80ab014e3092236c48b178e2a8a216c65b06f6172a209ca5f11a1104619d840f886613bc1fec437030210ca1eacc9319b90f0e2a8854f034a0c4402e43b1818612ec20b439389a2236a03ac91909a22432039c43b086a0cd4236407180e201d4039808e871b1854309808e86bb2edc21d434b89b6245a0fac3330ff106fe0c781be830b06140fa42518182) (ReplayFast.packedGroup 6 0x1b44698527117e0c9c64787630ed2275c3748673118a0764178865b0c36233208cc8cf0136231c3478127005609a446189cb0f9a271c1d7409b84d21e0c015c2691186233c03688d31196049c46487bb104a1fc4015845308b6115c4638859117e134c2bf83270d5e27c4306811914021d942108427172a279404d80cf035a21d208cc79b187e134c5d2831b0d7d00ae43a82691186233c46581270c9e1a3c46384d300da23242c0802b118a0fdc3bd88bf005b272457381188057233c09382690c9e1a3c0368303004a1944015802d13c2071a134c8cf024e1104171822910ea0c0c13482d4860709c444742e385c623140938441119e1f342688229118d0b8e09384411192233c03688d3119621d42c0865b119a15242e782e318b20bc4392831d0866133454642e38b9e149c24386650cfe1e6c26687651316330a093c8c1018e23141f882e310b2049c463848909a205d44d58501111e1d3c393804306c1049e06388cb118a23044648303117e049c461844707110c0e22e838885c7031c46282e3089e0c0c41c83898452233a181c2e3089e229c467864f0fc21a3c05d42e39196031c46088c51192230c09388bf0fc2233a15ec4cf1529049e26d8a9509220c0c46940878eba1aac53f406787222b42011c015018e008c462404387e2122420182f1002a232c01188bf05f623244b78a8d1199008e27e83f100da234c1a288c709161eec41280151196008c391899d0e4e1bf43a6879b024e11c427f86690cca0e1c1d381e71761008e03688d307e2231c24584030b460d1401180670f2a1e7c37e875108e213fc1c482e3074e010c38183d680cf232446983f1118e122c640402380da234c1f888c70916100c6108401068a1eec412849905ea0af40f18acf0cda291436b871300ce1bfc3a68bd70045019e1f8847308e2021c087806706e90af6460849107e21e6c3ca879f0e4e280437e87511842100c17882fb05fa22fc1e7847308e2025409183d3118e0af427f810f074e1c7a1e9c97b0d922b6c46143cf89a2231c4bd84db118509065678241148a01f460b8680875f23142668578872719f43b086b486370b145294007933a001c610430380da233a17bc5ed07850b8619a8445081d05de01d81130145047e1f483bd09de10ca08cc527060502ee169817680e302ec0384113822601c2075c11900e103960728070816302c403840b5816a01c2059c0b300e1024604880708033006408f4017802e03aa15ec4890d490ae605f84bb0f5d0a3e47d885f0a0602b444a4265922e248c26789088387026443540b7816e17846bd41b3814a032c0804195924605d443740c58346065205bc5e90cb617b42f585e10b9a11ac1fd854d127e193434a865108c21b042738a7d018a318405b80cb048e0a4c333879b1402244c3588904833f1efc63b89c2822f045c03841718c5e091a0b5c3ef132504ee1828b5681431114506409982760264471816b08c2113c05080c71262192444388f5123e24144898489064e0af4398899d14fe0bdc17984cf14021d3c39a896d13f6211c40587d309fe13541e986ff07e22f2c2388531012a1a7c0d687170d86159c302837482d705c40cf88b9014204ec06389130726134447a84890132238c2af8931005205dc48283270ce627ec50080a50e9e05ac082419f82e2028406389130862193a0bbc0df00520f3c0948d3882e302840cf8d4b02ee028409d88f5018e244c49f8491033e05c445c8d4b1262271c482884710161f4c26684df09c210d4065865d119e297c0d9860d0d8506ce4e08a5f03661e520b8c0a1018e244c0cf89c7120a193c34a81710142031c48989c7120a2c7454e88cf059e269c27781ae833f0284063891305760afc0e18257119e193c06f8695051e24120b8c4cd035d04ee0cf88b90f1a02640cf80ef818200a45ea80ef027609941888bf302e2092209dc13b155d03be26c845b1576055c1d78c1f01dd067e170845b057224143c98af9033e06bc04c8bf900522e3a15cc0990142107c170845b0ca215ec57c831b03b2244c26d80a105721bb218dc41f0d2a343c259891307ee19545fd42e188b61944170854b129235ea170c0990142116c2d3865082ef2a740bb419f8a1606ba0c1c45b0ca105de32e88ce8133026405088b903061aa432e8d0a8133221c04c8271114102665cc8929030605dc33180a1033e2414063891305c2026448f42e1814205dc3318183033e241423180c71226193c147c4db0571087e1478244833f118c06f8b1d18c20c6c5068208830702840c180c71225060e46786db02ee198c23180a10f4e082453e80df0e6e095c5068c61036e2784549843905c21fba0bbc93f15e21a2c48f8657122613440bb890514c2037c527410381be253408182e10f4d05de49f841f0cb22bc4467868b1a1e2a72050c7b5033e1c9c3cd872912d21c8c05083f9120a15640788847101613f4345893f030623d469b89931af618643bc8929110e28740bb865f1226211426d8491138e0b1451a41778e4e1e6c4948c3f159e1cb4356884710161f4c46780c9057e0a6c54e84a309ca291434e86bf0dbe087c0bb82de830711846bd819f0e461d6c1fc89050ef2009406080291226060c080419f81422ee445087790f6a1184014819f1576144c632419f977222843bc87b508c200a430c89290142))) (q (ReplayFast.packedGroup 6 0x176c2ec81250011021607987fb07ee00cc01b84db08521cd44b6801d0ffe202c0368813006a274439886ff136e1e940ec401d806e00d407987fb07ee00cc26d84290e6a25b400e80850ad1007601b803501e61fec1fb803309b610a439a896d13a2201c018801d0ab2180440580b7100216043f240b78d1e02dc4b785dd0cba07ea042c0f30062107c2ad855e806303cc3fd83f7003a156401a803100661e9401b8085101e070440984db08521cc439a89b70dfe1c3c4b689e50aca159c400852f0c02201c05b854f05e2202c0ec87ff0d1e18cc1e883e5069a1fca0ecc04909162a8c334847108e6079c1c3812518950706042880f00da202a042c0f30ff60fdc04240f381e60764407841f006a00dc14287f304ca1fd40e08424850b00d401980370b06191c3c7878712da1d6c2b2863f153d09960ec880f006a00dc5d68997100107662ac80c681e700d401b80f303831cd44b689d10cb6201a079c7ff09a600cc01b8426803b156401a8033006e15ec079880f04ca200429389e50ec61da44eb86e903821fd414287fb003a07643ff84d3084d0a1601b80350af6099440089e50ed21ba401983f709b610a2132c0f3101e167440541c1883e1092079c5590c8a03cc3fd83f70af6021641e8bb2810711cc142868281030e5c47540638d9a2262030c91300da245202fc34b121101362a982e912ed012e1ad890904ca23e429983ac809320642bc85c9108e017c030804b00c601240268395107e02140418271103a09ec133881510421f8441480290b0e0c0c41680c7106a0704611879b0f4219c435682df05762c7404041c184ce208413d8815072a0a4c16c8245138e20c4098c513031e1cda00cc245048e095412b818f0382129c2d282110522197c09880188b93213c0368846872b15e41ca8015108d0e56138881c86f717845c186110cb6172c1ca837b165515e613e884a8abf1fec62387f68a97035c05145498a92125c24a86ba8a9319a433282a70bb21aea298c05d1926273a07dc0fb01fe117c014452d81ca028a295c52711fd148e40787d712a9144e39b8c271639142e29684ff84721b72137ccbf04de095a26cc1f7027a0172068c77d10ca22cc06888fe89ab17646368622899f19743f344b78cba008a0b8c5a102e20c1632685230ca105c632c8170856316844d6417182e2008c2d08c3d16e505c62d085fb0b920ac412285a102e20c142a785a10cde19320b8c5a10bf6068c2e482b102e112ce2ce849f93de0f0a216c22500b610b224cc0c107f511ee4cf8b2e819f0f8c25b8b12819b033c0668954875b0eb45c9446b863a2b62231c6fb0045113654e8022870b275c4ce83850a81054e0678152887f116c5ea878a8873164c2a741c3910e09ec0e144318c5e028a210c1630d7e305c5e743fb849206944e2824683d708540f5863687f32c8c2a9854f031e188457243cd9426113419a8b7b0b2a037421983cd19d900f60ee803c837315441fc807b00ee06e45a08ba705d22c8a1fccb110aa10fae248849e87d30f5c1eec7630de90f5e4eb89b70a7a1994178852a82071f8408180ef10e5040e57c8acd0fc21a3c014830307ae116c5f688990d5e040c44a43d78356256c3cd876508b619442bd82711106040c07043d38b4619421e7c2c515c10ef6277843e876b13c442843af80b20f8c1ce8b12874f0fc417d8c2a872313bc278808e83eb184c0fa43898c02311a1b3c491000d0b8e2d9847085ab2dcc01141ab8cc606aa075c0eb03b61982009c33b067a004a14ec4e5186d06ae16a8d5103562e44496888b04fa099c1388b5b101a229400a87e1126a00a447383f3060623e406382bd0d1e248c0948d6f10220a7215ec8f9155e0874484826506b62a520d5c2d51aa21c140d5827d04ce09c45ad880d05c600543f08791124a00a446e8303018e23bc3a189b509220af4557821d11fe2bbc23d8a3e857b35443478d1b123204a435788fe83571c1416a8d510b9e09f4133827116b6203417180150fc224bc4c1802911c206ac15d82bd11e60c0e060845b15f22f543478c04857b173c4978d51018e1d0c24882bd0d1e04a44e38902857b2abc10e8903057a24720d5c92f0f22095458e81ab12060c9c2b2876313ae267418181970bc607dc4c08bf311e50c0e1248949014a031c479897d167d0b56076870504f60b52171c89f11350b6e13d886e85ab21a42e7886484d316641ee8632838f27c430583b4835b11244a6416389c20b1434141278546308a04dc0ad06a1008e43a830300460054467404382c6005a015c18f034d008e0158043119e2e6404d80c7118a230403688d30922010c1e783f110b2049c46389ab0046223a093c04302331a3c61d40438086233a05dc44f0175010e015859d008612c446340438136031c46288c100da234c248812709a2010c4ce87270e9a1e6c34181190a01049e45f809b118213f406388c500da234c248802b0b3a232c447874506a21e6c0568a0110b230e43d388c282330b6c611409b8056026c22988cf0b3a261204dc02b0232233c2ce865108b6026c42c411980562e6422b898f061e1684022836b06ce0ef408c862b13d104661f589e88137114c46384411186134c46588bf151a233432a88d30cb623140ba848b099e2a6461c402b8136231c43a8119119623242c081270056229c13488c3119e) (q (ReplayFast.packedGroup 6 0x234c22780df163a2e3c630825902020b3405d8137109a24fc07c8aec8227012c076823702260b4c484411391ce009447c80b7125a222c2c68029172224ec0c9806107e214cc452820d129e044c1ad87550eba11840d9c75b0d561ac40d9840685672a2c12a426183260a0c330422b888e193c347893e8327012c4738025016e24b4063865f0046064c452822d111608342c6865b04560b4c5a5422b85a209820c9c0ed018d012e02580c701da012c32f8023032610342308b728097064c2068461089e344c01282d1121202dc49688e71116163445e88f906b6012c54a831d126a24fc00a8597114a0834595822b04c1064e0c9888a84c324b449d8b91137e044a0c9cb8b114a03b40c941d98d1e02620c9c8bd018e018405b864f0ca2169c3478a75124503b600a893e805b0f4c49f402591160b6c57c802501da197c01640ed9afe1a3c69e402d81da064c57c818308b600b40cac1af129a037c58e83c904b2059c411402d80c224d42bd80b7125a242402f83f71692239c2d3868f005a248a012c193016e009406089490efe063c39b825512120aec6584193830609845a480ee81db1ddc0c140b7927e02dc076868f0f5102de05b8da10326242406389c700c102de0c9865f00be24d4546893b01da031c33f893f0c02167405b412f8cbe1132076c0ed032624240978b0b032a22f432681830d2a076400a83f916e6154446981bb0cbe2ccc03082e907122c0a0ecc19305a223e4484812f11ce248c6898935018e1e144e48b5500c20d6c3988a01057e0b1416181d90dfe1d3c1a684730db22e6c60941958582248c5a28193927e16743d380ec825f28ac0978b9910de1684326896b0d2a00440c4412f8b4204bc22e85890c9504be5cc89351212168449181950eea115c06388f913fe04bc3a78727060a29fc33c82f10a8505564f78adc825f121c5c4835a81fb08440c9403d941600f2071c5f10775018e371834c80a72864029865b1675014e32f8023057e038c32f802300a6198c34a80150fb2018a071cc291a21014e32684d7099a286402985971a1d020607e812f0145018643e89750102242c489806108a623aa030c9130102242c51c890f0d1e046446c806101c62434200864f088e25f452a406190fa22bc2b480610102242c07182b502aa0acc0fb877f0bc6244c347864f088e00da0aac0811216244c07cc68f1472114c10e806a810313f4030802316e6244c00688eb09fa03e421f886080c321f44ba864500c2245c4898015121e15e443e80e3121a180c23c861c801b1f5427e8401001a05543d389130b4602ea006c4fd0c8a23ec50c808111b20184071890d05f6100427e891706b62a540068913121e005444b408191f6020448786791392244432e878081031de42cd84fd080219143268061143225f41ad8695002a0202071c9130b3a05543d385870ad2245c0aa89130b3a1a3c48580e3139223ea071c2bb01c6060c3d388eb04ae23ec0658b4f116e1cc22c4c68f02e1161e17c89128af3197448845698c8a01820dac34b0dc206d227bc59106f50226044841a83cb2d4c53989890b32184c0c04159839607240f24157991205640ab8256894f10d412c8257086e059c598445388a608a2246c071094e322a21fc7e1005210fa215c4f709190f9e03d80771681090e121841a87832ab41e0842b07cd159e02b85f303e225e21fdc0c108860fea2b2ca0b071a2d1c047441d88b210722afc1ab0cc915762eb85d504c9156e4c684348a9330fc56782648a8725bc49d4007800e1cc2295c52b12010d961b282648a471d8c4db8acf02c6134e1948264809301242a443678092148a000c00100920d9a066c00100920332210c001009210820f2c049000207921c9c04900020e4a003c0010092001a120c001009209020a6c04902990c86000804906410fae000804907d50526000804902910bfe000804905fd1316000804917fd11a60248b9e8853000436a407d8002012403e44278092000423444258002012457a441f8002012460b43af8002012451a4199809200040cc432b80920caa1cbc04900022bf21cac0010d350dd6000869e86cb00044b0434d800201244a9434b8002012436143298092000435f43038002012435142e18002012435c40698002012403442df80921a82027c049009d0b6602486b6850b012434e4265809229120fdc04900022d5426d8491188e1a0c546834702c61a8c38c81fb13f62e4c1d6873105ea05220fdc0490002149c26d84910aba0ca426a83750a8611c42ed86eb0f3e01f20ecc32713f507062c38748828716245938880822731d449688f9172214cc2a040f38b320b8205cc45f06c9010e0218414810b245c49688f907e214cc262406599262fd2021c3af062900de12c8255043a010a01ac8b900da22f2019ca0f11a100c6664805c803b292c49840058172044c0a1400180021f92001c38d19a50006000827d101d000640587e50002200c00a82710fd1000600180010fee001455787e304f61f92004c4ef18d5000e0018005901e09f43f2400380061ffc347880a8007156400180c70ff5000e2688a8d100e197454e87f0800300c4000880f0b0a1f92000c037006a03cc3fd83f70066136c214873512da274439886ff136e0194002800300021e9400e87ff101601b4409848b08e211cc0428aa30cd2) (ReplayFast.packedGroup 6 0x8742008019001e2a4c00b809c801f003c003868f043a28e4063806100d6001c0088a39001e1a3c1f980c700c20874041879b18460a4c046877d142d02361f8808d0362149c295882f138d02361f887bd11be07ec46b408380c212441f8800f08021c343938a0113b6101420180d1052e14e417d85db014e02ac37388a9046a1312035c49107e2100463785030f361c343938a010806034414b82f505fa0bec05380ab10ee066446f4011801e198c008806b012201841f884910132020c43280ad05921c52041c0990122018424883f100d6004400780830f361c34393808d015209cc42d40a9833a2cf2041c0610922020c2af40998122018424883f1000e01ac008800f09fa1ecc44d889110aa21c417d858d0082100c39487270e1e1e6c597855f18de308c1c585db06a61c7414282a1096d024604880070d1e2bec063409585f616343e2409180d60d0a041cac5096d01ae00381d9043900662588006802300642ce801100c20264035859d09220fc4093879b0e4e0dfa035cb090033001c313834e8023003c20080c70cbe164c0118011003215440dd8b2116660ba45048b028033001c06385930ced0046003800f0802031c2c980110e561ec2008c5930371003e00381190385003637e8bca800f070c0068007010601840078015047e126c2688a9d00461a0c1a38163057600641498c230f3e00443a886cb07560ca2008c3f10f361e543cf87270dfa1d442028473154a127404a80ae801f001c24d808300c2134454e83f10802004400784d1153a008c33f865d17d90046003808300c2134454e868302c60aec04880110ab20034003849b0106018426883f1113601ac552874d0e9626dc0f183ae80d713441f88855163a095c44a80cb00d62d3a008c007010601842688a3d0386165c006800708022f04643831d03762c8417483551666159c5a98b99034e2cb42e68010812313441f8849b0802003e51d87950cfe1bf41a3816308e211cc1d9834d0db203241a8400d800e003c00680838cbe008c06380d50385003e00384d107e202a424d8083001e100c178809112de0712048c4cf1a19003e003800f0152020c26883f10802126c2c9867f0c022c0c2ba831d009a063c04885cd150610e2048c4d1068e19fc34183f109362a8c23683410f361e541d986fd08e6052c1a686d901221ee420280c9812a048c08740918c02156426883f10f6e22a4456847d080622e41d7809105e600542de839517c22232041c4d107e2126c39187270dfa1e6c332866903ce11cc0928471070e1a0c33f83470106052c2d983b3004619743e740a9801e098c4ec80070936003c064800d01521e7c3a887950dde1e6c393865f1396008c17d83ab078a0b2c201840b0c820fd414d8289050e048c10181110db20d3206ac01516e5032624d84d1142e03244b3899d0e4e1d343cd811d0a01032653a88a8815319a4063865f09020054064400f800e003c063806109a21f3432e81c4813719742af401f8cba06aa008c341051d003e2cd8007001e05c400a801100a625443e688b70cbe1cc4030867f157a2882008c59b05620cd45bd80d50aee18840c3400f8cd6166c1a2800700a6070c2ac849b0c8a00544a8895d0f9a0fbc32f806100d62884007831d003e2cac0d5855f08da1414281879b01522f8c1724007923e001c00885a3154d0046008891b01362d340298a9d096d026e029867e802303b40308401150e014c47e80151132026c00840ed80a604ba06cc7311725001e003889901b209cc43140d981e2100406c80ed017622c2076c00704be226206cc0071132100447e8053150e04bc008c7c7080201841a889c7000219fc05482c505820b0c39883b708d21ac2003c0ed000e004448f400781da247c2ce81ef0802031c3ee80610f8e03c43d3800701b103b620080ed018e246c03087dd1232236c2bf852709aa0fc420087c70fda1c9c3cd8bd702c61524641832881db005448f40d980a62e5a05bc02500da070a046c25b10ed021632c802480971dac36e85c10b8608e4016c37306de07241b24025809624fc0168643004a0214016804b099a25646894025805a012c012866b05a102160258085127e00940168015114a156447c80b7125a036448487d911a6197c030835b01190366042886f005a0b4c50188bc811b0d140358c47068e0a7450183b705fd021649f802d002a0622016c04b127e046401288f9018e01841f880b7125a248c1ad8147005a2424035808d1392032c15d8257159100b6025844b005901ae398899d14fe101417a81488097012c49f405f82c60d1c1a6404b8096017c014806b0326239c01288f9016e24b400a8935057a1a3c491835b0252051c54a890880bf012c03580b7125a00a4106893f00be113c06f8b1d129a06bc12c87ef1661017e0808193016e009447c853311ce24b4484805f010a0d6c54a83ad126a0c7406c408591ce009447c806b0326018405b853308c21a3c04286530b2e249a042c3f10eaa06cc3ae406b846e03b40c9806111ce009447c8935009602dc496857f0a660fc429383850e6219cc484806b032e0214115835a8203009447c819300c20fc402580b711ce24b449d826111a6044c49a8101046e295403582a90bc60aca080c02511f202dc5c8819300c224b4473888b0b1a044c49a8d6f067e2424014804b04c2)))) (q (q (ReplayFast.packedGroup 6 0x2fca15ecaa5030d0a5e14b82b98cb2049a15ac12b056709c40c442a38a6e0a8c0e342b18c0e18242d984750216042426942a38cb20a8c01241498b6a052420f42a3824e0a5e37d8186851f049c11c801485031bfc140837308e10a0637f8701179608e421241f98c6611140774155910e163c4714037806e07e40aa4267928e05c41338188815b208c05640e98b3203a210bc737042e2c720b6c17f046a1472008c4a10021020e2c8808282a705b40a9427988de13ea13ac46f098d09a6237866084c711bc26441db88de0e02030c1db00c1045e08b806084c312d4030425f88fe018208ac11500c1096e1bc806084b313d4030425389da0182120c4eb00c108de2748060846b12bc030422b895a0182114c4ab00c108762548060842b13cc030421380360cec06940838bc2020a0eec07b03b9054e26e8152819f0164067411f823e0fb2108c2e906ad01d603a8182841b1144298401787e2005a05cc0b906c503364ef80cc8413009c26242038eae051a0fec3911aed07ee309826883f3116415c413b8b2a04ea0cfc19f030507be174835483db12140304039931a00e2003c00716cd079e003894483c7001c6844033800e00ca039c00700e50766003836683af001c5c241d5800e104a0e8c00717a1073e0038bbc838f001c5ad41c3800e09e20dcc00714dd06ce0038a888363001c51641a7800e084a0cec00716c9066600382808327001c2324191800e1a420c4c0071111061e00389208307001c3eb4173800e24e20b8c007117505be003869282b3001c4a0414b800e23920a3c007120d04be00388f68257001c4514129800e21b2092c0070b55043600389328207001c49540ef800e16a2063c007128502de0038921016e134401a40bb879e0d1c194409387de126c3348ab90f361e540ba816f0e4e28044c984050846024c501834708d102de54e80b18cba049a03ac0270f921f2c3df87c10afa2b7a008c2a7002101b620d88170629014e08482648093001c49e40398162028a00ac0070fae234449c810d02120492003c0b70206001c00a80c6806b196c0304007800e01d403040258cae0182011c5c302b21702003c0b70072008c003891f00da00940298a9c800f02dc003891f016e01b401a844b0411001e05b891f00da165c01289b3000e23b201fc31d090500d60368025006a060c01f4035800e02dc43c8267006a02ec097403f80da00940038029016e00fc43c827104ce224c01a8129025d00fe0368029016e04ac01f882700da00a405b812b007e0fcc077804907ba201432d806103de01d601c8462809300e401182bf136e02dc22083f30072008c01281470b5e196c253806101ce01d440d80390046149c1eb85d9136e0a7c4eb899500c21bc405b895f19060a6c0248487092e1b9462c826505e210ac2a083a503a20ca40a4c10b051501d603a8a9c828f06ac3c883d71a9d03be05b80ee825702dc081c03905a902de0a48147016d03be01c80230f4603bc5b940cb832207b2031c063039d00e632e8173019622d401c82670069032e01c86a90069021632f80608073197c042812b029605cc0b8866301962c6448f869515f2197401c40cb82e2052c0b980610256093c32e81030196061c268803980c206ac66a874d091619fc68d803900c2122c0f1879f0ea22a340fe41878f2206ac48c891d123621fc2c083e88197014c0d580610cfe1a0c39f82bb0916199412b879b0f3e032c0c341718cba052c0b9817100c2247c2688d0c82e304ac0b8818388821cba0b8c12b0b3a060c0b9817109ce31842468247055612ca0b8c12b0b3a05c20c3ca010ea21ac43694173802a04ac0e1859702e3060c1a74015802a070a0a5c12b0293114c0e1412b8cba197c32c80250256051e003887911ea1a3c10e812f84f62172095c025000e23cc43c806111da23d41388893002a2a5c478412780462342092c37306de0d92091c1bb0efe26f4059411d84820a945d141198bc2184464384f7042219740ea8b2c822706ac63e411187ca111403f410f81ce10ea080cbab0622090c2aa4021864e0ca4010842681f3115424c40ed87ca167c31940d58bb20a12068ca7919e60d72054c527038e0e4a04ec39118d50186030891504fa21f2038c595061e154c04e8071031e02a2038c0710b2a0c3c59189e90e0e27ba056c38d190d022610a81d680e302742ca8b6108ae27a403885f9061e07e4261841b018609d2038c595061e27a404480710e0e0bda038c595061e154c0d181f913d20e842fe841b10862df403840898b2a2d8422c830f03f2154c4f4802b164602b41d085fd011102b62ca89e90b8e15d2054c5950aee0cbc18789e916c211642ff84e700e2014204ec59501d20c3c0fc85950aa627a40dd802b16c211640228051018601c4180805c8133094c4b840918c2218da01ac7a310e6024401a8b6901dd02460c180359156001c01a408d8bde266c2c881a50c7501ae222806a81070dec30881ea80d70cd42cc8a770822039421b40378b3e0c3c22883e5008a0daa00bc36f091e11c2008c1731571003e151879b1476199c00784970ab9003e0b18bd70651001e0e180070d1e0be4007800700221a3c10e8a390802005c223806b01f2213412c8037013901ae003868f043a1e8a00cc05b08cd005e1148006801f001c347812b00ee01ec00380110d1e) (q (ReplayFast.packedGroup 6 0x9a4614884103a60b0c3b2800f0255014e008817304ce005c0e3810d000e00bc2878053029614bc0ac85d50bae0e9403d8183025e01f43938a010eca0c141f886e700c6051c08883eb013a04a2088c18b0ece2742031c4db1375014e0b9810d0a5e001c0ac85d50bae071c008801707be0e940c185cd006e04bc0ea807d010a121c0ea812f0b3e0e9403d805307e21b9c03182250c6e0f2c1b48363008a0c344d0406382b2297c0958a3b046208bc33f86810f3a1384161877100c607641b985c4805f14bc0ac85d50bae0f7c1d2807903061734017812f03aa01f43b28111028e07040a5859f010a014c556411180f20f7c01781d50222052c0a28084822301e405080df022105161d2818302b2175c2ea812f00fa121c61482bb030604d458e812880fb1e6c03e413587e214bc39387650dce0fac201818b0fd60d244e8402f843a0bfc592843d00fd005e00885cd005e142428380170972324c0e3805701db133416940578b2215ac5964017802200bc2838509099a173400b839109e2015c50f82230c721804071405784ce05cc0e38301151a043200bc173002200bc266813500ae04bc0a383ef0a0e142424381830b9a09e40a28149143e005c0ef810303ae17440768659024e0afc11d823905021cc434386010c12181c31981d90b322e540a5414982e604bc027815880af004401785070a12133409a8173021a14bc0978147099a173413c80070f3218cc2bd833f0296167c07181c680ab13fc214405380b6015c131402f80aa00bc029801702b2051c0978487002205cc02782350292270415c414982e6056402783ef0f2a021409381d50b62001c3598591136204aa09aca9d0571013e1f7818309b6013c153855d068e1082027c4db188e19a41688794802f14dc097814707de121c00881730306198c1158a1f097e19640ef812709b60afc09a812b052a08b402780ed002e16e43a086f7050d04d6097814707de05cc0d2808d12f2001c176405380aa04bc017814707de121c00881730306071c08181d7045617442e984db01da196409382bf045a08ec11c86870b6a182430382b10e7a1d0439386f7026a0a2c0a48052826b0fbc14c814d05b208241a686cf0812054c05740ed8dce1cf423885b301c702ec343402f80aa099c00885cd005e071c02080070d1a075c07183b50f3214340fc40e398d604bc11583f10d1a121c047811101c6074455440e3821a040c0a5857f143e088c3468561063a10cc28680ef0c790106097822b07e2287c3468103090e01ac0a581d118d60104094808f071a100c11187290c7218d438783d10af62cbc0c4404181ce01ac0a5812f090e31ac21d8129063a100c394870f031216345c0403f86760bba017c05504ce00442e6803f0082038c2c8806b14e228a401740e3811e039c50f868d0c3e03b407186390a1a0ed2071c1f11b021552020c26700221a3432c8127057e287c0ef812f04560fc40b986630a6e121c2e6807703fe088c180810d000e14bc020850d088a112431e814b02521a1c2bd84df09c2062418187730bbe0e2c1c7847b0805010603b8301021a07fc50f822b090e31ac3468659024e0afc0ef812f07e2198c29b818300fe0f940a5868709be138418187730bbe0e1c1c78337080608ec11c872906420b9c0ec403f84ce015400881730b9a05642eb85d5061e08d4071808f0602043400381d5038604d406f82550a5e07fc09781830432082c0c4803f0a1e14442198637063a15ec2b08a8d09be148a01fc20b043204a407686390eb2052c1e8850d0af6010401f8432826b097410c820b086a143c286863881c700442e6826700aa0c3c11a815902e601dc07380e3026a098c1ce800703aa070c12e884d0aa904d60a281830269038e13380e7028a015400885cd02b205cc0c180e3026b04840bd81350aba05a415d82ca81c71644187823501c6098a187c05b00ae098c18780e7076a10ec287850d088a0c142c8833b0c7a00bc0f88556861f0c04182c00705fb02140ea405584ce00442e6821d097212ec64981c7006e0bf4592843d18a60ed402a83018b22159202ac31713e61be420c81a500a90bf601b82fd05ff311c0a342fd8c02001c17cca711aea2f0211ac229046a017217bcbe7078e0e8a0e0c1c103110bb62bd85910b3e04342978ab302950b961f5814a85c706c4340428d822a07b2144c2ed170d013e1f8804f0926042414486f30e7a0a342dd847685130fc459b86e70a6a16e42db84250add042e3798289050e042c08485b50396099434384df065108de11b843485b7002c15a4275819e002a09fc471171a140201ccc1f0612110c60f8c65073a09d409f8135034600e2100c283000e0752031c20100c50b56184854e85730214093427384e604aa008c011054704a413d8188833310bc20140bb857e0ae203ec07d1851004605d815900220a8c0cc868285470aec58e81b08177004415185cd00920acc331816f020605cc09580bb021a0b545458b1c85ab06c461440bb8b2226c45058aad079a2c7a008c01102b219640f18a9d024d013e02786308023078c0a3818702e6060c008855d02e61abc30380ba85a7001c33f42438622090c40442d18dfa0b8a006c00d0e450b2e20f8680842b096410a808e84db0fc4244826d1549048e58e82170e6e037c4f08122859311644e742ad855a) (ReplayFast.packedGroup 6 0x2fcc2a3402f89721a34017800b048e19ec06189d4805f12e428c80250d1a099c02c805b07c617d4067867b087a090c03e8145005e013a03ec68d06be19ea02bc057028e01f406082a280fb092412381f709862de41514057804a02ec4e3404182a2053a016c5af000a060c2e0802d0b85005609783f10b5e040c007868d000a00540868007023613342d6812f1322052a00ac06b031207440a5812f0b5e040c0028040801f16bc0028487045612e409783f1002a043403e8103001e16640c4814b03a2010651b8094801f16bc03e8057002a0434007807f0311003e03e80570cb2049c00a810d143e17dc25c822b0d1a18f431986010c26003c11183910081003e007814680ff287c2fb84b9090e141c1f283df004601040a3407d802a043450f899b034a0ad202bc015021a287c2fb84b90d1a01f44cd859114e2068402b81ef01a501f632c812702e20b1c0198015021a08ac25c812f07e2287c2fb868d0b5e001408181d70dba1d540c48095029616641f280f30c66051c300853e802b08ac346860300fa0f9400a8659024e00cc08d84cd09b6051c22283b5035e01fa00aca1f0c0614bc11584b9025e0fc40ef85af000a1b9c379876f143619642d780050b820dcc00a407d8c0614bc11584b9025e0fc450f81df0b5e001403e86e70de61dbc2e08a1b06e6196400ac127057e046c0e684e10029021e2bf87aa80fb287c2fb86590296180c11584b9025e0fc450f84870b5e00140938033023608b426684db0256051c1578c6b1322040c0d2855505d6092a011c00502e6052c081812f03a2021c04a4015824e05cc00285c3039617040c1802306e2005414c8ba103b101ee248823280ef04e44f74053806a001a008c449072200442ad4037871a15ca015c3d5017e0192008c449082100160028048801f136c08d400d892604240068402800b099c008800f000a00ac02980ed006e01dc097403798d600dc21e8bf5076a2d7c2198c89062e0f7c28e407782e6099c0078005021a1734008801700a603b400382fd18d604a40ac85d50bae060c03b807b17ae01f203dc3f118d604a429781830e4e1d94373807b076a10cc088808f06620b9203dc4910306111409a814a80ef05642ea85d7030607fc54684e109be01f419487270aba02ac6104053800a001c52f8147024e311c04240178cb2049c0038025057e01ec346867b000e014c6358129013a005c29083e3001609ca00bc68d0a2e0ea403b8799002d027663583b50752147a03dc53f028d01e6277803a80571734008800f000a071c015804f07be001c346867b052619640128127057e042c34383f107ee13340978147087a146a027c3df00f61a3433d800b055e006411280ef077e0bdc31c402b800a173400881c70d1a003c33d804f0c3e00ac1f280168057001400881c70b9a003c346802b0cf5013e00282670022071c2e6800f0d1a19ec027802b8d1a06240778019001600aa027c0770d1a19ec1f2821b00f218e410c804e80f31a341f2821b00ee19ec105804f813a009413c844504ba149406f83a880771a3433d843d1076105409e803b13e608341f28359153500ee41d813d087a1a3421b81ad04ea0782002c0e3038e164400289b1056900ae138812a800b04cc2e6801104ce038c0e3859102a601dc065802b001e05a4538804f1092017401d817b14ee0012027c5cd0022099c07181c70b2204cc0a9807902b200ac03b80cb02d229c4399800f02e600ec53b804f04d2094c0f681150d0a0182027c12f010a0b3c2488291009e05840ae843b028d00ee03c87330ae2057c167803b0521057e134825303da0454511815f04b906f60f78a70800b0b5400241698b22054c03b8079044a18d431b83e50a2a0ed417c4153871a2d1c04783df070618da099c0e315ae071a01dc15d04b900ae07181c70b9a2cb407181c704ce003c00885cd0b2229c40158a0b0602039c27883b5087605a4108402b94e207dc2c8815700f21ccc01d830705d201742bb813300562eac134825303d900ee0fb8a7102ae054c2c8803b0e76136402e80f502ed00ee03c8325062600ec0b4cd570386095a0abc591071a2f045a388331aea0ce466741538b2200dc42482d5165a07dc26c805d00ca0c941f38177044a023c1c683df0c6d0526047838d16fd051612481570a422ddc13c410b825608b40b981830206075c2e885d30dce042a07bc43d03ca0ed4047838d060206f467482170085038e00785cd00221a3433d80e3055e0ad2071c5cd001e0044346867b01c60f8c16d40e38b9a003c008868d04ce038c31c863d071a15b42a2852102ce20aa071c5cd00221a34007867b005e099c55682250c4a01dc10d81bd013a1a5c6788b7e813b148428d80f7075100be03d83df0c26005e3538638801f099c00885cd090e005c1ef800f0d1a12e41158a1f097a12fc09781df07e20274309802f03f618e40eb81d103e607c40c480e3028e136c19b8a7f0e461bf45e584710cb20a3a071c07b07222b8c0ed80090252317413b824d025502760088267002e003c115800701c6136c0a381890012018e13d812880a71334071400f8022005c1ef85cd038e00bc003800f048213bc17f402f80f6184c2c886370ace0892007c159038e005c03d807904ce00440b981830b9a0434003802f00a6087464982ff18a607f418e8b5d0af6))) (q (q (ReplayFast.packedGroup 6 0x82036c06d010f09f4043406d828a32dc03680d784fa21fc569887880db151c06b80ed0a8e2fcc4a480bf015603043bf801b00d905162a38513042e2c7400d8d2b13c230ca062c6470f121e1c4ce875b001a009447888e90ce62352016c683005a136c474400b81da002c2c8809110920174061826108360c2405181bb190a28bc66080c4821f0cd412c810e827f09941cb82ca801303b42c8856314e22c6c2c88091046a2cb4538815304a604cc0f6805d060e002209ec0930c520f0208bc0930781028e08b80a306fa07b4563818102ca2d02005c591012213dc41b800a802b06ac4eb89b70cce274c14d88c90a52005209cc8bf11820e9c464406791aa019c47440e38922038a09bc0ed163a1cdc0dd8823016634a2048c9b101d901e61f285990c2202445958079041e10b209ac0ed1926016402e4133846a094c146412b800603d40be8bbf01b60aec07f80b3065e26a2091c0ed00e2030407a877e823703c408d411f942a03b208dc7d3004a23d206bc0ed12922fcc06081a3017e318420d830901ad045607680c112922fcc0fb8ccc81df1e244db80ee81430284411400d801a1efa088c49f01d9042e5b688df0b1e220a084c23f01d903de19c80d681df2a8c332849111d903b652c82b481d70a8461840e3891623b2070c1b1138d03564748a071155034e2c881bd0c6d034607382cf04ad033e224840f002608da066c0cd01c1014e093805314bd03362c1887680b7016c09740cb8aba099424a8664801300240754039801200e2064c00904d102fe0048ca2817700240e340b580123542055c0091aad02760048190812700240b7408d80120562043c009111501f62ed80d4805f1d6c1fb84db188e264c14e8347005d01063ad83f700fa01044e3407d80ce107c623407987ca16640f540678eb60fdc4e38c47053a0c8c103802e80bf002449f405b8012061c0ac81e30126051a02ac4a309a900b62488075004b191c0008788802b23244608a41117d003e02d8a1c8017184464340098caa00b432c8025001600244f5800f04fa22142688014801f002c007404b84fa21e201fc8ed14ea22aa016c02d004900ee0c3812f09120fc40ba826d057a066409f80a50e9a0bc40e8836d0dfe00fc2cc8335179629dc083852c805b002c14b401983621a0a00bc09f00f1005624483f10cfe1a0c0b18a9d0c0e0b7402f85010db21d3c3a687270dfe10140648bca801f09f443f400d93861f02005c65500ce05cc024800f000a0024097818304ce1a3432c81270016043400380250236133426d81470b5a052c00681030bde005a006c3f10a5e15fc04382fb132214f411d849300961d52005c00b00ce0aca005c659004a019c0938173000a0024097818304ce012427e812b011a040c0c4800b00d6048c00a814b039e04a4249848f0b1a02543ae875f0e22310438e8285029a07240cd822103d1002e033804902560624046810303ae00240978659004a0fc40938173001e00140c1868d028e136c016867b001600642bd85990296073c3d580951346003411c823b0eaa1d74025875b0076181c30486b100aa033444e402d89b60624046810303ae002409783f1057e05cc002868d09fa275433a8121199204a4016870b0e622b641dc8687063a107c300871b0ff215cc0a581cf004615ec2478c40805b06241f889d70eda1c0404a82390476052c01683e50b3218040c240678caa019a034c4490329019e024826700ce01a432c8025044e02d42668c6b0a8d01a60468a5880cf1964012806904ce00241ec80b507fe1e441278227099a137c635880509fa01f4301899900ce0c743cb407d84fe219a033c64702c61e3c4b6870f0f12275c1f88c110c061fac6418c2914be062c2108cfd0ffa21640da871b00ce01f2034c06914b101fe2df828680d3099c03486590246151a034c0250cb201a447f8cfd138d01a632c8069057e132a03ec2fb188101a60048659004a01f44e383f10f82240c4ee887b118601a42c587890f1e1e1c4eb86ff0e021af42858a510476297c0b189cd0c12107c1a5826506ea0424249837300fd01f64608c4311d101e60a58095031101a610188fe80b711142bd80c7066a103a02bc2cd0386185c19e80d109f10126024804384fa221a01dc2f306e60c7c362402f80d2183a004c65900fa00bc0048b73024d002604e84b900b61a3402b883b087a0ed401d8009008632242f7830100f2147a01dc83b097201ac05583bd007602fc4ea404380ae027402d8043001310f425c84150d1a253400482e901ee0c5a021c4b900ae10f420a805b013a0ed441d86590d1a19540218c8905d2149428f83df099a052411340b5844e136c4618747120102ae34684b908a202aa02bc65900ae01f60178a5880b7027402d807d01be12e421e8415129a0ba41da8009011e20ec05a81b704aa0b3405d407d80b620ec04e843d076a322425c84150cb201f46d38ac3086502ee6d3843480fb027402d883b087a0ed46448659097201f420a405b8cb2016a055c3e51626149409b8416813b00bc4ab405b80b6009203fc64108ed01f603e8da70a3901f61cc811e80b7241426d836080b3030402c4057828e049c6218024809f2a94094402f80ae151c02784c100ae00bc67a82ad04fa21fc43d8af710e90166185841c805f094402b827f005e21aa027c0570016) (ReplayFast.packedGroup 6 0x214025402d800200e40a3806509b600b201cc00100ce0a8a016c02d0cba00e2033c001007201b4034806680db000401c818700ca134432e802c80cf19740b880070d5101960428039800200e4151405f8042081463e40538002018a01cc001031200e4093810304ce01a40a38115025e310c01080270002051c1f7810d0b02149c02a8c83024e00dc2d7805303aa2a744e0860b09ca1e6c3ce8795060606cc285871904760cac0ec837705ea0b9a029c0010042009c08685810a4e01540a38c830e4212941428a9d09ca138c1a6404b8002014a01cc001024e061c37d8035006f0004100402d80020b4a013c00103050086000808c803b00e4088401181a20c02007c5910c22020c5c181ef0ae5003621e8099004100062a3801100be00b4007857b001a012c008800103ce007405f80af00ee0e6c2a681550172334c01b832d04dd0076007857b002200040f380af0a9e0c340aa400f80ce009c032400d803a009c032804b000201b405782290cba004404e801d001e0034685867f08be0f845ed406d803a01b4008802711ea003c48285e70c8e1e244ce812d0f0e1d6c3c7896d07de067c498892902d60a741528392803b004400e406d928e021c032800100da02bc2e6800f00960044114809d001a117c18683e101820e8c28d825b04be02842a5408780da02f4025402d802209aa013c1150095003e008800f005a021c013402d80220074013c0010022012c0078085004e046a007c067005a012c008800f00cb004408d402d809600040168065004a02b2043c3cd02a9012e025894680db000400880b48097021c008804b018a000439b8b1d01be034436386988097021c0088001015a0a4c02580250166022c08f831102aa0b5c036408b80020044056804b0526079c055808b090e0b22059c0a901661cdc0dd81a8810f004404380c3018b23d448f8ad31209021e056829300ce031400080ad003e0a4c008811f02aa049404385cd0bcd031600880c7123e122c04540c3928e00440008b1d057619746a540b58cba02d2060c97301d902fe1cf80ec817b03e407640b387f603b2057c9a101d902b65f980ec8153252407640a1816603b204cc3b101d9021e1e180ec8103158c07640758a7603b2036c1a701d901665e480ec80a30914076404b975603b2023c4e701d900fe084823c8073030c076402d818203b2015c24701d900a608480ae804b0aa4076401f855603b2009c1a501d90046043802d0002007c008810b002600fc4a3401381da007c000802d002215ec048802a802303b40168001003e00a40788067004a164401c803f008e158c008806d01a90046076859114161124109801100260ff40598615041e02044f780d2808f03b406088491756091a01fc0ed0b2226841cf85f100ee054a01cc0ed003e00942c889b1005a0004015c13d0be22682012c025128d009e07684490182307c015831102b50096076802500ce00b4000801f01e203e40628131043e2c72012c0ed00ce00b4000801f004a009c01c865d007d009e07880e3004d0096076800101e226842f88025018a2fcc14982d70201009607680390262038c028400d804a000432e80470c8e1e244ce800d0f1e25b44db8787058a012c13e80cc80972404478892f07de264c08e403f838a0c641608688805b0004016801e804f009c01f402d81da1cec4d0401f803e021a012c0ed043a146200fc025003e019c08a814301e2026408a804a804b251c033801f000201f402c80a107fe03c40258075004a191c045802d11de23c43c4878f054a0b14153896d0151028639b8b1d01be0344050404b8922012a02cc0ed12922fcc0fb82ab0269010e2e680790355007e00080590286019c056801f008502b602c80ab81da050c0008bf3052619740d585e680b3019c4a3800100b202ac03ec59900f902ae07180f107fe0266013804a80b303b400080c112922fcc3bf82931756063c02c80e9090e0ffc045407d800601de1678bbe80db1244013c3f1004d019e0428000804f1eb4013802480a329b4122404381de191a000c001008500de1ed859506660c3405c4021887a0f52000c001128d006e07680b317a603fa00ac43101d9004e06e8013006d000607680210a8e006c00085910122139c00a802900a209bc056809902fa05e407d89ef00ba02cc1838a7080a303b42c884e70c2634ac5e080f704ad0056076859109ce0f9422f8003027605f406d80b301fd000601080670036151c08a808701e201440a180010c8e1e2401a801480a303b42cc845f0255006e076802100ce151c00d859101220e7c0368029027a27bc03b854d017a0414028819280db16440438547196e048c06b401b81da019c0108087196e151c06b80c117e625243bf80ab017e006c0dd80e9062a069a033c0210a8e010658e82171a562784018c0df137a04da000c0210ab204e432387890f0e26744db800d01d6000447488d511de019c020829f019500864a3806d0a8e01a465b8115010e03b439c854700fa00842bd810b0b0a26c41f2845f0e7621d402e803102fe050440f40218a8e01f439c80f1033e191c3c7870f16aa09f464188790042009443b80ed0b3e0f9422f873b006a26c4113805d028b13340b6407d8e720ffc0cf86470f1226dc4ce8b5504fa0c6c641887510f222041a68c7d0c5a01f2010c4fd0636)) (q (ReplayFast.packedGroup 5 0x4003800d0b22002c05b8005025e061c24d86650f3e1d440098a0b0126005c0ee808f01ce00c4039401780420004003800d0b22002c05b8005025e061c24d86650f3e1d440098a0b066a2d4c55f860105c6258c0878ad502510036000801702e2003400c80210002005c0d8800b025e0034248800700461994340879b0c022d4c393801c804700840008007001604bc00684910176303c0e88b9d0e4e1e6c4e080b0802f0084000800b025e00342488017004607440378b9c8047005c0068023004b00840008147000e1664005812f092219943cd879f0e4e28043a88a7f05e200941f2846b017100960058012804700040038599001a002c4b1806b066a04a453b803b099a01cc51480e4802f0084000800b025e00342488103000e156405d85cf016e062402181d100a6005c0008b1d00ae010200ec1d11739005e0a38a7f005e1c8a006c001054600040108027002e051c005812f001a052c0e883ef01e2040c01a8173000a075c0c4858d004602545f28055134612944b4809700521e743688c3f05bd0036000800b025e005c0a383ef001a006c00e8085000200840eb812700662ff4089401d8002001c22f83e5010a01e409385e5028a2a7200dc001000e166422f807d01ea000c093817d0036297c1978a46802f0004081800b000e027c0a581d10312163401a800503ae017c15c400d804200040c3800b016e04bc24d855f0f3e1d44009800d0545004e0108001025e061c24d814703c62ac402d400d8042000400580b7025e061c24d855f0f361c3400281730206005c003400b8002004c00385910122002c0068147004a03840128013000e1644048800b19260034424805d003a01c420d8309160e06ec0bb81570bc2153402c80c8804b004c00385910122002c649884900ba0074038802508360c2402380a28017002c1334025800e0464009400b804200040c38013000e1644048884900e2045c2e685e10016122c26880c919aa02bc3a6804e8017001c0098071010a002a009c00100260a8a00cca07028d004e08a8001030e00942688019000200840c380250916004c0c48103000e02a403e81970296026c32e858d0f36354c0b94025810a004e1338001024e061c078824f033a2a72003c001007200dc003814709b6197416940078002008401c8013025e00dc141810d009605cc00280070a5e19fc637868100f6138426f879b0f3a0aec0d882c105861c9c3b88b1d05c2170c094818d007e029c6104013800200e4025800705fe000401680390096001c5478187006e0034012801300a1012e32e8037800200e40938037153a02dc26d8189028e06e403480628073) (ReplayFast.packedGroup 4 0x2480010042003400385910122002c0978011028e0fbc001849109b62a74093800501021a0c62382bb0c02003c0448bc10e120c7406c40058002000c0088015000a0092001c08500020084004800502e6000c0d8800b025e00440a383ef024e00cc14d8c7d14be1e6c3ca86e70dde01fa004c00702320032001c0010042009c0088147001604bc001814b001a001c2c88091002608d41f7800f010a00240b98005024e27bc14d82bf18fa2a7452f81210f361e5426684e509c6180439386ef056e1f7c09f81ed0392041c14540038006099a00ac013001a001c2f0807880070034003859101221cec02e80130016003c00181f50266006c1448733008a1d4a008c0010042001c0068591001604bc00b8011036200543408601190e2f0402681bf01fa083c27b80050192140c06980a513de007c01540158026001c0068591019e1e8a008c00b000e00342c880170102004c00780110602039c27880c914520024030801513dd005e00980f3000d004e0108001001602dc002812f030e126c332879f0ea2003400385910122024c0098a0b002e02040ee8089011e007430082e3003204f410a816702c227bc03a80c8803b00840008007001a1644049800b016e00140978187093619943cf87510026005c01e40198042))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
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
  intro h28 h32 h44 h56 h58 h59 h63 h64 h84 h122 h125 h191
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3965,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u7 Z1124 7),Z2117,Z2806⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4041 u84 84),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u28 Z1395 28),(R u125 Z2318 125),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R Z577 u92 92),Z4126,(R Z577 u92 92),(R Z577 u92 92)⟩,Z1720,(R (R Z2458 u44 44) u64 64),Z3629⟩,⟨(R Z786 u96 96),(R Z1903 u69 69),Z2651,Z3839⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3985,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u32 Z1174 32),(R (R Z2191 u44 44) u59 59),Z2887⟩,⟨⟨(R u65 Z405 65),(R Z4059 u56 56),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1491,Z2345,Z3327⟩,⟨⟨Z633,Z4144,Z633,Z633⟩,Z1749,Z2485,Z3696⟩,⟨Z878,(R u70 Z1951 70),Z2687,Z3879⟩⟩,⟨⟨⟨Z161,Z4004,Z161,Z161⟩,Z1275,Z2252,(R u57 Z2928 57)⟩,⟨⟨Z463,Z4079,Z463,Z463⟩,(R u63 (R u32 Z1541 32) 63),Z2372,Z3384⟩,⟨⟨(R u70 Z679 70),Z4165,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1795,(R Z2565 u58 58),Z3741⟩,⟨(R Z947 u84 84),(R u71 Z1994 71),(R Z2721 u61 61),Z3919⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4023,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u28 Z1377 28),Z2268,(R (R u125 Z3155 125) u127 127)⟩,⟨⟨Z512,Z4108,Z512,Z512⟩,Z1640,(R u63 Z2398 63),Z3501⟩,⟨(R u71 Z727 71),Z1841,(R Z2615 u59 59),Z3784⟩,⟨(R u6 Z1063 6),Z2048,Z2780,Z3942⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3970,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1139 71),(R Z2142 u58 58),(R u63 Z2821 63)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4045 u84 84),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1451 u61 61),Z2330,Z3301⟩,⟨⟨Z590,Z4130,Z590,Z590⟩,Z1727,Z2464,Z3652⟩,⟨(R u1 Z804 1),(R u6 Z1918 6),Z2661,Z3859⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3991,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R (R Z1215 u84 84) u96 96),(R Z2196 u59 59),Z2897⟩,⟨⟨Z431,Z4065,Z431,Z431⟩,Z1512,Z2356,Z3335⟩,⟨⟨(R u6 Z650 6),(R Z4149 u56 56),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1760,(R u57 Z2493 57),Z3712⟩,⟨(R Z894 u84 84),(R u7 Z1965 7),(R Z2697 u84 84),Z3900⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4008 u56 56),(R u6 Z255 6),(R u6 Z255 6)⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),Z2256,Z3095⟩,⟨⟨Z472,Z4083,Z472,Z472⟩,(R u63 Z1549 63),Z2380,Z3390⟩,⟨(R u7 Z697 7),Z1802,Z2580,Z3757⟩,⟨Z1013,(R u71 Z2002 71),(R u125 Z2734 125),Z3925⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4027,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u32 (R u28 Z1381 28) 32),Z2273,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z521,Z4113,Z521,Z521⟩,(R u65 Z1670 65),Z2409,Z3534⟩,⟨Z735,Z1850,(R Z2620 u59 59),Z3791⟩,⟨Z1079,Z2060,Z2784,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3974,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1148 71),Z2158,Z2833⟩,⟨⟨Z368,Z4051,Z368,Z368⟩,(R Z1475 u89 89),Z2335,(R (R Z3312 u96 96) u127 127)⟩,⟨⟨(R Z602 u5 5),Z4135,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1736,Z2475,Z3658⟩,⟨(R u65 Z824 65),(R u6 Z1925 6),Z2674,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3995,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u57 Z1226 57),Z2214,Z2904⟩,⟨⟨Z448,Z4069,Z448,Z448⟩,Z1526,Z2360,Z3351⟩,⟨⟨(R u70 Z664 70),(R Z4154 u56 56),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1777,(R u57 Z2503 57),Z3718⟩,⟨Z907,(R u7 Z1973 7),Z2701,(R Z3906 u84 84)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4012,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1348 u59 59),Z2260,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z484,Z4087,Z484,Z484⟩,(R (R Z1582 u96 96) u127 127),(R u63 Z2385 63),Z3417⟩,⟨(R u7 Z706 7),(R Z1824 u44 44),(R (R Z2589 u113 113) u122 122),Z3762⟩,⟨(R Z1027 u5 5),Z2011,Z2759,Z3930⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4032 u84 84),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u32 (R u28 Z1386 28) 32),(R Z2297 u61 61),(R u125 Z3187 125)⟩,⟨⟨Z527,Z4117,Z527,Z527⟩,Z1693,Z2415,Z3591⟩,⟨Z752,Z1866,Z2639,Z3806⟩,⟨(R u70 Z1095 70),(R u57 Z2070 57),Z2791,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3981 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1155 71),(R (R Z2167 u105 105) u122 122),(R Z2853 u127 127)⟩,⟨⟨(R u1 Z379 1),Z4055,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u32 Z1484 32),Z2340,Z3318⟩,⟨⟨Z618,Z4140,Z618,Z618⟩,Z1744,Z2480,Z3670⟩,⟨Z849,(R u70 Z1944 70),Z2679,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3999,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u57 Z1234 57),(R Z2221 u123 123),Z2909⟩,⟨⟨Z454,(R Z4073 u56 56),Z454,Z454⟩,(R Z1531 u96 96),Z2367,Z3376⟩,⟨⟨(R u70 Z673 70),Z4159,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1784,Z2547,Z3733⟩,⟨Z937,(R u7 Z1978 7),Z2707,Z3910⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4018,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R (R Z1372 u89 89) u92 92) u123 123),Z2264,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z504,Z4104,Z504,Z504⟩,(R u32 (R u28 Z1588 28) 32),(R u63 Z2392 63),Z3443⟩,⟨(R u71 Z720 71),Z1828,Z2594,Z3778⟩,⟨(R Z1054 u69 69),(R Z2035 u56 56),Z2770,Z3934⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4037 u84 84),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u28 Z1390 28),(R u125 Z2305 125),Z3198⟩,⟨⟨Z566,Z4121,Z566,Z566⟩,Z1705,(R Z2433 u127 127),Z3613⟩,⟨Z766,Z1883,(R (R Z2646 u113 113) u123 123),Z3830⟩,⟨(R u70 Z1102 70),(R u57 Z2078 57),Z2796,Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3967,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u7 Z1126 7),(R (R Z2138 u44 44) u58 58),(R u63 Z2817 63)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4042 u84 84),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1428,(R u125 Z2322 125),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R Z578 u92 92),Z4127,(R Z578 u92 92),(R Z578 u92 92)⟩,Z1721,(R (R Z2460 u44 44) u64 64),Z3633⟩,⟨(R Z789 u96 96),Z1905,Z2655,Z3840⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3986,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1193,(R (R Z2193 u44 44) u59 59),Z2890⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4060,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u32 Z1494 32),Z2346,Z3328⟩,⟨⟨(R u6 Z638 6),Z4145,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1751,Z2486,Z3707⟩,⟨Z880,Z1952,Z2690,Z3881⟩⟩,⟨⟨⟨Z162,Z4005,Z162,Z162⟩,Z1312,Z2253,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z466,Z4080,Z466,Z466⟩,(R u63 (R u32 Z1543 32) 63),Z2374,Z3385⟩,⟨Z682,Z1798,(R Z2566 u58 58),Z3749⟩,⟨(R Z948 u84 84),(R u71 Z1997 71),(R Z2722 u61 61),Z3920⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4024,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u28 Z1378 28),Z2269,Z3158⟩,⟨⟨Z513,(R Z4109 u56 56),Z513,Z513⟩,(R u1 Z1647 1),(R u63 Z2399 63),Z3519⟩,⟨(R u71 Z729 71),Z1846,(R Z2616 u59 59),Z3786⟩,⟨(R u6 Z1065 6),Z2051,Z2781,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3971 u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1142 71),(R (R Z2143 u44 44) u58 58),(R u63 Z2823 63)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4046 u84 84),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1452 u61 61),Z2332,Z3302⟩,⟨⟨Z596,Z4132,Z596,Z596⟩,Z1730,Z2467,Z3653⟩,⟨(R u1 Z806 1),(R u6 Z1921 6),Z2662,Z3860⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3992,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u57 Z1220 57),Z2201,Z2899⟩,⟨⟨Z434,Z4066,Z434,Z434⟩,Z1513,Z2357,Z3337⟩,⟨⟨(R u6 Z651 6),Z4150,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1763,(R u57 Z2496 57),Z3713⟩,⟨Z898,(R u7 Z1967 7),(R Z2698 u84 84),Z3902⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4009,(R u6 Z256 6),(R u6 Z256 6)⟩,(R (R Z1320 u89 89) u122 122),Z2257,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z474,Z4084,Z474,Z474⟩,(R u63 Z1550 63),Z2381,Z3412⟩,⟨(R u7 Z700 7),Z1805,Z2583,Z3758⟩,⟨Z1019,(R u71 Z2003 71),(R Z2749 u113 113),Z3927⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4028 u56 56),(R u71 Z301 71),(R u71 Z301 71)⟩,(R u32 (R u28 Z1382 28) 32),Z2274,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z522,Z4114,Z522,Z522⟩,(R u65 Z1673 65),Z2410,Z3559⟩,⟨Z739,Z1851,Z2626,Z3801⟩,⟨(R u70 Z1086 70),Z2061,Z2785,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3975,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1150 71),Z2161,Z2838⟩,⟨⟨(R u1 Z370 1),Z4052,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1481,Z2336,(R (R Z3313 u96 96) u127 127)⟩,⟨⟨Z607,(R Z4136 u56 56),Z607,Z607⟩,Z1741,Z2477,Z3661⟩,⟨(R u65 Z830 65),(R u70 Z1935 70),Z2675,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3996,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 Z1229 57),(R (R Z2217 u105 105) u123 123),Z2906⟩,⟨⟨Z450,Z4070,Z450,Z450⟩,(R Z1528 u96 96),Z2361,Z3372⟩,⟨⟨(R u70 Z667 70),Z4155,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1778,(R u57 Z2505 57),Z3719⟩,⟨Z913,(R u7 Z1974 7),Z2703,Z3907⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4015 u84 84),(R u70 Z272 70),(R u70 Z272 70)⟩,Z1365,Z2261,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z495,Z4088,Z495,Z495⟩,(R (R Z1583 u96 96) u127 127),(R u63 Z2388 63),Z3424⟩,⟨Z709,(R Z1825 u44 44),(R (R Z2591 u113 113) u122 122),Z3763⟩,⟨Z1035,Z2016,Z2760,(R Z3931 u56 56)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4033 u84 84),(R u71 Z309 71),(R u71 Z309 71)⟩,(R u32 (R u28 Z1387 28) 32),(R Z2299 u61 61),(R u125 Z3192 125)⟩,⟨⟨Z554,Z4118,Z554,Z554⟩,Z1695,Z2419,Z3593⟩,⟨(R u32 Z755 32),Z1869,(R (R Z2641 u113 113) u123 123),Z3817⟩,⟨(R u70 Z1097 70),(R u57 Z2072 57),Z2792,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3982 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1156 71),(R (R Z2168 u105 105) u122 122),(R Z2854 u127 127)⟩,⟨⟨(R u1 Z383 1),Z4056,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u32 Z1485 32),Z2341,Z3319⟩,⟨⟨Z619,Z4141,Z619,Z619⟩,Z1745,Z2482,Z3689⟩,⟨Z858,(R u70 Z1947 70),Z2681,Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4000,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 Z1235 57),(R (R Z2222 u105 105) u123 123),Z2910⟩,⟨⟨Z457,Z4074,Z457,Z457⟩,Z1534,Z2368,Z3378⟩,⟨⟨(R u70 Z674 70),Z4160,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1786,Z2560,Z3735⟩,⟨Z939,(R u71 Z1988 71),Z2710,Z3911⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4020,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1373 u92 92) u123 123),Z2265,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z506,Z4105,Z506,Z506⟩,(R u32 Z1590 32),(R u63 Z2394 63),Z3446⟩,⟨(R u71 Z721 71),Z1835,Z2595,Z3780⟩,⟨(R Z1055 u69 69),Z2039,Z2771,Z3935⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4038 u84 84),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u32 (R u28 Z1392 28) 32),(R u125 Z2310 125),(R Z3210 u122 122)⟩,⟨⟨(R Z574 u92 92),Z4123,(R Z574 u92 92),(R Z574 u92 92)⟩,Z1707,(R Z2434 u127 127),Z3619⟩,⟨Z769,(R Z1900 u69 69),Z2647,Z3833⟩,⟨(R u70 Z1103 70),(R u57 Z2080 57),Z2797,Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3968,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u7 Z1127 7),(R (R Z2140 u44 44) u58 58),Z2819⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4043 u84 84),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1431,(R Z2324 u105 105),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R Z579 u92 92),(R Z4128 u56 56),(R Z579 u92 92),(R Z579 u92 92)⟩,Z1722,(R (R Z2461 u44 44) u64 64),Z3641⟩,⟨(R Z791 u96 96),(R u6 Z1909 6),Z2656,Z3854⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3987,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R Z1210 u84 84) u96 96),(R (R Z2194 u44 44) u59 59),Z2892⟩,⟨⟨Z421,Z4061,Z421,Z421⟩,(R u32 Z1496 32),Z2348,Z3331⟩,⟨⟨(R u6 Z641 6),Z4147,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1752,Z2487,Z3708⟩,⟨Z889,Z1958,(R Z2695 u84 84),Z3895⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4006,(R Z188 u84 84),(R Z188 u84 84)⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),Z2254,Z3052⟩,⟨⟨Z468,Z4081,Z468,Z468⟩,(R u63 (R u32 Z1544 32) 63),Z2377,Z3386⟩,⟨Z686,Z1799,(R Z2567 u58 58),Z3754⟩,⟨(R Z949 u84 84),(R u71 Z1999 71),(R Z2726 u61 61),Z3922⟩⟩,⟨⟨⟨(R u7 Z294 7),Z4025,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u28 Z1379 28),Z2270,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z516,Z4110,Z516,Z516⟩,(R u1 Z1653 1),(R u63 Z2401 63),Z3524⟩,⟨(R u71 Z730 71),Z1848,(R Z2618 u59 59),Z3787⟩,⟨(R u6 Z1076 6),Z2054,Z2782,(R Z3945 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3972 u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1144 71),Z2154,(R u63 Z2824 63)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4048,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1454 u61 61),Z2333,Z3304⟩,⟨⟨Z599,Z4133,Z599,Z599⟩,Z1731,Z2472,Z3654⟩,⟨(R u1 Z809 1),(R u6 Z1923 6),Z2663,Z3861⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3993,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u57 Z1223 57),Z2203,Z2902⟩,⟨⟨Z437,Z4067,Z437,Z437⟩,Z1514,Z2358,Z3339⟩,⟨⟨(R u6 Z653 6),Z4151,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1769,(R u57 Z2497 57),Z3715⟩,⟨Z902,(R u7 Z1968 7),(R Z2699 u84 84),Z3903⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4010,(R u6 Z257 6),(R u6 Z257 6)⟩,(R (R Z1321 u92 92) u122 122),Z2258,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z478,Z4085,Z478,Z478⟩,Z1571,Z2382,Z3413⟩,⟨(R u7 Z701 7),Z1822,Z2586,Z3759⟩,⟨Z1022,(R u71 Z2004 71),Z2753,Z3928⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4029,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u28 Z1384 28),Z2275,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z525,Z4115,Z525,Z525⟩,(R u65 Z1679 65),Z2412,Z3572⟩,⟨(R u32 Z745 32),Z1852,Z2627,Z3803⟩,⟨(R u70 Z1089 70),Z2063,Z2786,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3979,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1152 71),(R (R Z2164 u105 105) u122 122),Z2839⟩,⟨⟨(R u1 Z373 1),Z4053,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u32 Z1482 32),Z2337,(R (R Z3314 u96 96) u127 127)⟩,⟨⟨Z610,Z4137,Z610,Z610⟩,Z1742,Z2478,Z3663⟩,⟨(R (R Z840 u89 89) u113 113),(R u70 Z1938 70),Z2676,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3997,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u57 Z1231 57),(R (R Z2219 u105 105) u123 123),Z2907⟩,⟨⟨Z451,Z4071,Z451,Z451⟩,(R Z1529 u96 96),Z2362,Z3373⟩,⟨⟨(R u70 Z668 70),Z4156,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1780,(R u57 Z2506 57),Z3721⟩,⟨Z919,(R u7 Z1976 7),Z2704,Z3908⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4016,(R u70 Z273 70),(R u70 Z273 70)⟩,(R (R (R Z1370 u89 89) u92 92) u123 123),Z2262,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z501,Z4102,Z501,Z501⟩,(R (R Z1584 u96 96) u127 127),Z2389,Z3427⟩,⟨(R u71 Z714 71),Z1826,(R (R Z2592 u113 113) u122 122),Z3775⟩,⟨(R Z1051 u69 69),Z2022,Z2761,(R Z3932 u56 56)⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4034 u84 84),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u32 (R u28 Z1388 28) 32),(R Z2300 u61 61),(R u125 Z3193 125)⟩,⟨⟨Z557,(R Z4119 u56 56),Z557,Z557⟩,Z1701,Z2421,Z3595⟩,⟨(R u32 Z758 32),(R Z1875 u5 5),(R (R Z2642 u113 113) u123 123),Z3823⟩,⟨(R u70 Z1099 70),(R u57 Z2074 57),Z2793,Z3957⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3983,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1158,(R Z2169 u122 122),(R Z2856 u127 127)⟩,⟨⟨(R u65 Z396 65),Z4057,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1488,Z2342,Z3320⟩,⟨⟨(R Z627 u69 69),Z4142,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1746,Z2483,Z3690⟩,⟨Z860,(R u70 Z1949 70),Z2684,Z3877⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4002,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1237,Z2250,Z2911⟩,⟨⟨Z459,Z4075,Z459,Z459⟩,(R u32 Z1537 32),Z2369,Z3380⟩,⟨⟨(R u70 Z676 70),(R Z4162 u56 56),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1789,(R Z2562 u58 58),Z3737⟩,⟨Z942,(R u71 Z1991 71),Z2712,Z3915⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4021,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R Z1374 u89 89) u123 123),Z2266,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z507,Z4106,Z507,Z507⟩,(R u32 (R u28 Z1593 28) 32),Z2395,Z3467⟩,⟨(R u71 Z723 71),Z1837,Z2600,Z3782⟩,⟨(R Z1056 u69 69),Z2043,(R Z2776 u56 56),Z3939⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4039 u84 84),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u32 (R u28 Z1393 28) 32),(R u125 Z2316 125),(R u63 Z3231 63)⟩,⟨⟨Z575,Z4124,Z575,Z575⟩,Z1710,Z2435,Z3620⟩,⟨Z772,(R Z1901 u69 69),Z2649,Z3835⟩,⟨Z1105,(R u57 Z2081 57),Z2803,Z3962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3969,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1130 7),(R (R Z2141 u44 44) u58 58),(R u63 Z2820 63)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z4044 u56 56) u84 84),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1450 u61 61),Z2329,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩,⟨⟨Z580,Z4129,Z580,Z580⟩,Z1725,Z2463,Z3651⟩,⟨(R u1 Z798 1),(R u6 Z1915 6),Z2657,Z3858⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3988,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R (R Z1214 u84 84) u96 96),(R (R Z2195 u44 44) u59 59),Z2896⟩,⟨⟨Z425,Z4063,Z425,Z425⟩,(R u32 Z1497 32),Z2353,Z3333⟩,⟨⟨(R u6 Z647 6),Z4148,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1754,(R u57 Z2490 57),Z3710⟩,⟨(R Z892 u84 84),(R u7 Z1962 7),(R Z2696 u84 84),Z3896⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4007 u56 56),(R Z190 u84 84),(R Z190 u84 84)⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),Z2255,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z469,Z4082,Z469,Z469⟩,(R u63 Z1547 63),Z2379,Z3388⟩,⟨(R u7 Z694 7),Z1800,Z2579,Z3756⟩,⟨Z954,(R u71 Z2000 71),(R u125 Z2728 125),Z3923⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4026,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u32 (R u28 Z1380 28) 32),Z2271,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z519,Z4111,Z519,Z519⟩,Z1661,Z2404,Z3531⟩,⟨(R u71 Z732 71),Z1849,(R Z2619 u59 59),Z3789⟩,⟨(R u6 Z1077 6),Z2059,Z2783,(R Z3946 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3973,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1146 71),Z2156,(R Z2829 u56 56)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4049,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u125 Z1458 125),Z2334,Z3307⟩,⟨⟨(R Z601 u5 5),Z4134,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1733,Z2473,Z3656⟩,⟨(R u65 Z821 65),(R u6 Z1924 6),Z2667,Z3862⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3994,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u57 Z1225 57),Z2205,Z2903⟩,⟨⟨Z442,Z4068,Z442,Z442⟩,Z1525,Z2359,Z3341⟩,⟨⟨(R u70 Z661 70),Z4153,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1775,(R u57 Z2499 57),Z3716⟩,⟨Z905,(R u7 Z1971 7),Z2700,(R Z3905 u84 84)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4011,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1322,Z2259,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z481,(R Z4086 u56 56),Z481,Z481⟩,Z1572,Z2383,Z3415⟩,⟨(R u7 Z703 7),(R Z1823 u44 44),(R (R Z2588 u113 113) u122 122),Z3760⟩,⟨(R Z1025 u5 5),Z2005,Z2758,Z3929⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4030,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u28 Z1385 28),Z2276,(R u125 Z3186 125)⟩,⟨⟨Z526,Z4116,Z526,Z526⟩,(R (R Z1687 u105 105) u113 113),Z2413,Z3589⟩,⟨(R u32 Z749 32),Z1860,Z2630,Z3805⟩,⟨(R u70 Z1091 70),(R u57 Z2067 57),Z2790,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3980,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1153 71),(R (R Z2166 u105 105) u122 122),Z2844⟩,⟨⟨(R u1 Z376 1),Z4054,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u32 Z1483 32),Z2339,Z3317⟩,⟨⟨Z613,Z4138,Z613,Z613⟩,Z1743,Z2479,Z3665⟩,⟨Z845,(R u70 Z1941 70),Z2678,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3998,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 Z1232 57),(R (R Z2220 u105 105) u123 123),Z2908⟩,⟨⟨Z453,Z4072,Z453,Z453⟩,(R Z1530 u96 96),Z2366,Z3375⟩,⟨⟨(R u70 Z670 70),(R Z4158 u56 56),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1783,Z2541,Z3722⟩,⟨Z935,(R u7 Z1977 7),Z2706,Z3909⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4017,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R (R Z1371 u89 89) u92 92) u123 123),Z2263,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z503,Z4103,Z503,Z503⟩,(R Z1586 u127 127),(R u63 Z2390 63),Z3441⟩,⟨(R u71 Z717 71),Z1827,(R Z2593 u122 122),Z3776⟩,⟨(R Z1053 u69 69),(R Z2034 u56 56),Z2762,Z3933⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4036 u84 84),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u28 Z1389 28),(R Z2301 u61 61),(R u125 Z3194 125)⟩,⟨⟨Z560,Z4120,Z560,Z560⟩,Z1704,(R Z2432 u127 127),Z3596⟩,⟨Z761,(R Z1876 u5 5),(R (R Z2644 u113 113) u123 123),Z3824⟩,⟨(R u70 Z1100 70),(R u57 Z2076 57),Z2794,Z3959⟩⟩⟩,⟨⟨⟨⟨Z35,Z3984,Z35,Z35⟩,(R u32 Z1168 32),Z2170,(R Z2858 u127 127)⟩,⟨⟨(R u65 Z399 65),Z4058,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1490,Z2343,Z3321⟩,⟨⟨(R Z628 u69 69),(R Z4143 u56 56),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1748,Z2484,Z3692⟩,⟨Z876,(R u70 Z1950 70),Z2685,Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4003,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1269,Z2251,(R u57 Z2926 57)⟩,⟨⟨Z460,Z4078,Z460,Z460⟩,(R u63 (R u32 Z1538 32) 63),Z2371,Z3382⟩,⟨⟨(R u70 Z677 70),(R Z4163 u56 56),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1794,(R Z2563 u58 58),Z3739⟩,⟨(R Z945 u84 84),(R u71 Z1993 71),Z2713,Z3917⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4022,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u32 (R u28 Z1376 28) 32),Z2267,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z510,Z4107,Z510,Z510⟩,(R (R u32 Z1611 32) u64 64),(R u63 Z2396 63),Z3470⟩,⟨(R u71 Z726 71),Z1839,Z2607,Z3783⟩,⟨Z1057,Z2045,(R Z2779 u56 56),Z3940⟩⟩,⟨⟨⟨Z315,(R Z4040 u84 84),Z315,Z315⟩,(R u32 (R u28 Z1394 28) 32),Z2317,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R Z576 u92 92),Z4125,(R Z576 u92 92),(R Z576 u92 92)⟩,Z1716,(R (R Z2456 u44 44) u64 64),Z3627⟩,⟨Z778,(R Z1902 u69 69),Z2650,Z3837⟩,⟨Z1110,(R u57 Z2083 57),Z2804,Z3963⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
