import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 130857723322538) (lf 155653) (lf 155653)) (node (lf 125905424130211) (lf 3195211) (lf 125905424130211) (lf 125905424130211)) (node (lf 33539064504349) (lf 116561655005256) (lf 33539064504349) (lf 33539064504349)) (lf 990910679573102740)) (node (node (lf 647175) (lf 141303419314353) (lf 647175) (lf 647175)) (node (lf 8560118009301034123428) (lf 3506547) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13624713411) (lf 6510321755)) (node (node (lf 47832447049751) (lf 141304291852512) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879702695) (lf 10201653272) (lf 11879702695) (lf 11879702695)) (lf 12101532530700077006856) (lf 53332555735073)) (node (node (lf 6241624093) (lf 3227943) (lf 6241624093) (lf 6241624093)) (node (lf 104465954168998) (lf 98966247473176) (lf 104465954168998) (lf 104465954168998)) (lf 6376005711) (lf 13208337187768711561254))) (node (node (node (lf 1597603) (lf 130307900350669) (lf 1597603) (lf 1597603)) (node (lf 56628003266595) (lf 3490133) (lf 56628003266595) (lf 56628003266595)) (node (lf 103915929829532) (lf 16107864148) (lf 103915929829532) (lf 103915929829532)) (lf 999917878962077846)) (node (node (lf 1187977) (lf 1876181) (lf 1187977) (lf 1187977)) (node (lf 129204361732267) (lf 3441023) (lf 129204361732267) (lf 129204361732267)) (lf 117111478853827) (lf 123709890977997)) (node (node (lf 18143619768329) (lf 3547567) (lf 18143619768329) (lf 18143619768329)) (node (lf 132503030849709) (lf 14630838362) (lf 132503030849709) (lf 132503030849709)) (lf 8560262138234951729288) (lf 141302345474265)) (node (node (lf 6375612447) (lf 3309873) (lf 6375612447) (lf 6375612447)) (node (lf 3825639465) (lf 102265856147496) (lf 3825639465) (lf 3825639465)) (lf 16040714439) (lf 66527500755017))) (node (node (node (lf 1122439) (lf 13503516619794991923246) (lf 1122439) (lf 1122439)) (node (lf 8486285992611741450374) (lf 3375457) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 96114251522628260181950494) (lf 136354072559706) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 119311307448473)) (node (node (lf 10403094675) (lf 141303956185305) (lf 10403094675) (lf 10403094675)) (node (lf 4094009387) (lf 12080685108) (lf 4094009387) (lf 4094009387)) (lf 47834058006599) (lf 53332690034719)) (node (node (lf 6789122479188201341064) (lf 3522835) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 92484965266054652776169490) (lf 10201735192) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 120410416439491) (lf 6913024067)) (node (node (lf 87046200935750735069642768) (lf 3522871) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 101716973658265) (lf 117659824472116) (lf 101716973658265) (lf 101716973658265)) (lf 8265082710607389065360) (lf 136904835915945))) (node (node (node (lf 630813) (lf 140203773452463) (lf 630813) (lf 630813)) (node (lf 101716168335525) (lf 3539303) (lf 101716168335525) (lf 101716168335525)) (node (lf 1441185969646010416) (lf 139653412798566) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 12765570287955625001034)) (node (node (lf 117108257235091) (lf 1720444884026638398) (lf 117108257235091) (lf 117108257235091)) (node (lf 12684992677) (lf 15301910628) (lf 12684992677) (lf 12684992677)) (lf 127008023109831) (lf 123710025195727)) (node (node (lf 120407060603027) (lf 3195163) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685058197) (lf 14630920282) (lf 12685058197) (lf 12685058197)) (lf 7315497029) (lf 13134568226422339960868)) (node (node (lf 11476967587) (lf 3490115) (lf 11476967587) (lf 11476967587)) (node (lf 11584825526706189451290) (lf 126456051843126) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 46734814781461) (lf 9150666052578913616040)))) (node (node (node (node (lf 286739) (lf 1941613) (lf 286739) (lf 286739)) (node (lf 125906229469349) (lf 3342667) (lf 125906229469349) (lf 125906229469349)) (node (lf 4094074925) (lf 125357748158536) (lf 4094074925) (lf 4094074925)) (lf 52232641372183)) (node (node (lf 9961593105864873607174) (lf 9445818464107210014896) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034107016) (lf 3187075) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 46734143692867) (lf 51133398294557)) (node (node (lf 100615582834835) (lf 3187075) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819226795) (lf 12080701492) (lf 12819226795) (lf 12819226795)) (lf 110514274869385) (lf 1585320401457250336)) (node (node (lf 12684861595) (lf 3424553) (lf 12684861595) (lf 12684861595)) (node (lf 104465886920854) (lf 116558433779736) (lf 104465886920854) (lf 104465886920854)) (lf 7449731147) (lf 128108608413863))) (node (node (node (lf 172037) (lf 1080994218402152652) (lf 172037) (lf 172037)) (node (lf 88859811084653856798556166) (lf 3424599) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228341791) (lf 123159664394326) (lf 4228341791) (lf 4228341791)) (lf 136903762043093)) (node (node (lf 1204243) (lf 2039929) (lf 1204243) (lf 1204243)) (node (lf 102816082649251) (lf 57349) (lf 102816082649251) (lf 102816082649251)) (lf 125908377182403) (lf 123709890928845)) (node (node (lf 10330428900450345582600) (lf 3178765) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1080961229026328720) (lf 15301927012) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 50032947060803) (lf 141302345375905)) (node (node (lf 4228112407) (lf 3277107) (lf 4228112407) (lf 4228112407)) (node (lf 66524279119913) (lf 119858042454056) (lf 66524279119913) (lf 66524279119913)) (lf 53331750412361) (lf 66527500738601))) (node (node (node (lf 40134926082057) (lf 132507192090799) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663461) (lf 3514795) (lf 26940786663461) (lf 26940786663461)) (node (lf 140200551833775) (lf 128657893703776) (lf 140200551833775) (lf 140200551833775)) (lf 136904298930329)) (node (node (lf 29138736029715) (lf 7315628093) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315267629) (lf 12483338298) (lf 7315267629) (lf 7315267629)) (lf 56630687948871) (lf 69825498701903)) (node (node (lf 7969822190145161576584) (lf 3277077) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538661834773) (lf 12080783412) (lf 33538661834773) (lf 33538661834773)) (lf 981897982156300482) (lf 1876069)) (node (node (lf 123156108083344) (lf 3522875) (lf 123156108083344) (lf 123156108083344)) (node (lf 833265998702641304) (lf 126455917625396) (lf 833265998702641304) (lf 833265998702641304)) (lf 5839167571) (lf 132506789388457))) (node (node (node (lf 1417361) (lf 9372026984762365821102) (lf 1417361) (lf 1417361)) (node (lf 97318121824393) (lf 3441003) (lf 97318121824393) (lf 97318121824393)) (node (lf 1441184869865881632) (lf 16644964472) (lf 1441184869865881632) (lf 1441184869865881632)) (lf 12765570287405265141786)) (node (node (lf 117108525703317) (lf 140203773386943) (lf 117108525703317) (lf 117108525703317)) (node (lf 1433647) (lf 15704563818) (lf 1433647) (lf 1433647)) (lf 8486466157489772093574) (lf 140202833862863)) (node (node (lf 119857237680274) (lf 3490077) (lf 119857237680274) (lf 119857237680274)) (node (lf 31339772698647) (lf 15302008932) (lf 31339772698647) (lf 31339772698647)) (lf 14832738507) (lf 128108474179749)) (node (node (lf 29139809902627) (lf 3342661) (lf 29139809902627) (lf 29139809902627)) (node (lf 103916399583387) (lf 139650191573046) (lf 103916399583387) (lf 103916399583387)) (lf 1531270608053633044) (lf 61030211084331)))) (node (node (node (node (lf 1204357) (lf 7315742797) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 3342673) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 499741) (lf 136352864600136) (lf 499741) (lf 499741)) (lf 1540278906820018198)) (node (node (lf 1695879) (lf 9445818463007429755056) (lf 1695879) (lf 1695879)) (node (lf 58827831877675) (lf 3416479) (lf 58827831877675) (lf 58827831877675)) (lf 55531042021443) (lf 6510321749)) (node (node (lf 819738705199775878) (lf 3260675) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 16040583343) (lf 12483354682) (lf 16040583343) (lf 16040583343)) (lf 128107132035269) (lf 141302345490653)) (node (node (lf 14832378013) (lf 3195179) (lf 14832378013) (lf 14832378013)) (node (lf 31339772813337) (lf 125354526933016) (lf 31339772813337) (lf 31339772813337)) (lf 14027448523) (lf 1071984270166769830))) (node (node (node (lf 1220741) (lf 1957999) (lf 1220741) (lf 1220741)) (node (lf 100617059377319) (lf 3359067) (lf 100617059377319) (lf 100617059377319)) (node (lf 8523341879) (lf 16107880534) (lf 8523341879) (lf 8523341879)) (lf 123709622509721)) (node (node (lf 5570207763) (lf 8121024568) (lf 5570207763) (lf 5570207763)) (node (lf 837765199746654370) (lf 1187845) (lf 837765199746654370) (lf 837765199746654370)) (lf 7822338331541218279556) (lf 1008927827197329564)) (node (node (lf 101715631349911) (lf 3293453) (lf 101715631349911) (lf 101715631349911)) (node (lf 3959857203) (lf 15704580202) (lf 3959857203) (lf 3959857203)) (lf 12175256455500821782594) (lf 9445746397716005126304)) (node (node (lf 1318945) (lf 3473717) (lf 1318945) (lf 1318945)) (node (lf 8120639513) (lf 128654135607336) (lf 8120639513) (lf 8120639513)) (lf 114912858317001) (lf 132506789404901))) (node (node (node (lf 110512261243017) (lf 140203907735759) (lf 110512261243017) (lf 110512261243017)) (node (lf 31339370061861) (lf 3457381) (lf 31339370061861) (lf 31339370061861)) (node (lf 139650796011694) (lf 126459138850916) (lf 139650796011694) (lf 139650796011694)) (lf 9150593986187843141784)) (node (node (lf 29139004497941) (lf 208914457788476) (lf 29139004497941) (lf 29139004497941)) (node (lf 90673421238059478307651620) (lf 14228168788) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 118210990497987) (lf 52232909938719)) (node (node (lf 50029725442067) (lf 3277079) (lf 50029725442067) (lf 50029725442067)) (node (lf 11363464596172608782372) (lf 12483436602) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1679437) (lf 55531981545509)) (node (node (lf 3422855203) (lf 3408193) (lf 3422855203) (lf 3422855203)) (node (lf 1531963) (lf 139650057355316) (lf 1531963) (lf 1531963)) (lf 6107619411) (lf 136905372803273))) (node (node (node (lf 1679493) (lf 141303419363561) (lf 1679493) (lf 1679493)) (node (lf 97318121808009) (lf 3342701) (lf 97318121808009) (lf 97318121808009)) (lf 5570601027) (lf 122610245001371)) (node (node (lf 7822230220957683957892) (lf 1153061708313116862) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449485359) (lf 16644087928) (lf 7449485359) (lf 7449485359)) (lf 57729259987013) (lf 140202699579599)) (node (node (lf 1946378261) (lf 3211553) (lf 1946378261) (lf 1946378261)) (node (lf 11437260579666835947558) (lf 15704662122) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 15906513101) (lf 1062977070777794724)) (node (node (lf 29140078370853) (lf 3342663) (lf 29140078370853) (lf 29140078370853)) (node (lf 855787295844155546) (lf 119859250413626) (lf 855787295844155546) (lf 855787295844155546)) (lf 14832836821) (lf 61030076801067)))) (node (node (node (node (lf 1335431) (lf 13429720636300764741676) (lf 1335431) (lf 1335431)) (node (lf 56627600613411) (lf 3375445) (lf 56627600613411) (lf 56627600613411)) (node (lf 103916399665309) (lf 123159530176596) (lf 103916399665309) (lf 103916399665309)) (lf 122609976533143)) (node (node (lf 139273) (lf 203416228479026) (lf 139273) (lf 139273)) (node (lf 10994736874783114616866) (lf 3539325) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55531042086981) (lf 6241820749)) (node (node (lf 1253401) (lf 3416479) (lf 1253401) (lf 1253401)) (node (lf 3288719401) (lf 14228185172) (lf 3288719401) (lf 3288719401)) (lf 119311039013001) (lf 141302345490641)) (node (node (lf 8117414157133615939732) (lf 3457325) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8120639543) (lf 136349643374616) (lf 8120639543) (lf 8120639543)) (lf 13893198023) (lf 1908841))) (node (node (node (lf 73735) (lf 69826438324303) (lf 73735) (lf 73735)) (node (lf 127005338427555) (lf 3277149) (lf 127005338427555) (lf 127005338427555)) (node (lf 69823216705583) (lf 125358956118106) (lf 69823216705583) (lf 69823216705583)) (lf 123709622493385)) (node (node (lf 3422773267) (lf 17249018041) (lf 3422773267) (lf 3422773267)) (node (lf 1053944579064422562) (lf 10201636888) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8412670172896167501956) (lf 1826911)) (node (node (lf 119309428007063) (lf 3244303) (lf 119309428007063) (lf 119309428007063)) (node (lf 3691405347) (lf 16644104312) (lf 3691405347) (lf 3691405347)) (lf 120410416455883) (lf 7181475939)) (node (node (lf 2214830105) (lf 3408183) (lf 2214830105) (lf 2214830105)) (node (lf 136901614297269) (lf 100067638165556) (lf 136901614297269) (lf 136901614297269)) (lf 123709085556937) (lf 136905372803303))) (node (node (node (lf 237585) (lf 131407411994799) (lf 237585) (lf 237585)) (node (lf 89464347826474012186542088) (lf 3408231) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 4228259873) (lf 139653278580836) (lf 4228259873) (lf 4228259873)) (lf 52233044189259)) (node (node (lf 83417800140907063963435012) (lf 69826438225983) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906218155) (lf 14630821978) (lf 15906218155) (lf 15906218155)) (lf 127008023060679) (lf 69825364418591)) (node (node (lf 10404224882845128286226) (lf 3424537) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464596172608667668) (lf 14228267092) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5436448837) (lf 13134568226422340206660)) (node (node (lf 3422904355) (lf 3547567) (lf 3422904355) (lf 3422904355)) (node (lf 34638576115739) (lf 117659958689846) (lf 34638576115739) (lf 34638576115739)) (lf 6107586579) (lf 9150666052579048063176))) (node (node (node (lf 918828892453732484) (lf 132507057856689) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104447385737) (lf 3359091) (lf 128104447385737) (lf 128104447385737)) (lf 6644359235) (lf 120960977551514)) (node (node (lf 30238650343447) (lf 141304358969569) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228243495) (lf 1187847) (lf 4228243495) (lf 4228243495)) (lf 57729796874249) (lf 1144036915530088654)) (node (node (lf 4093911069) (lf 3227941) (lf 4093911069) (lf 4093911069)) (node (lf 11437260579116744491030) (lf 16644186232) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 8707854109071898132676) (lf 61029942616103)) (node (node (lf 88253503491431971867082756) (lf 3457353) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4094124085) (lf 128655343566906) (lf 4094124085) (lf 4094124085)) (lf 14832804037) (lf 13355938164155175485482))))) (node (node (node (node (node (lf 155655) (lf 1071986469458493610) (lf 155655) (lf 155655)) (node (lf 99517413499043) (lf 3244363) (lf 99517413499043) (lf 99517413499043)) (node (lf 4094124085) (lf 117661166649416) (lf 4094124085) (lf 4094124085)) (lf 1761367)) (node (node (lf 385055) (lf 132506789224625) (lf 385055) (lf 385055)) (node (lf 8560081976655523119240) (lf 3539315) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13624729795) (lf 53332555816989)) (node (node (lf 84022336846697872777953286) (lf 141304291786976) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819243183) (lf 11274616839) (lf 12819243183) (lf 12819243183)) (lf 114912455614661) (lf 1585320401457348688)) (node (node (lf 85837127663781805736280084) (lf 3309863) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 104465954168982) (lf 100065759117336) (lf 104465954168982) (lf 104465954168982)) (lf 7449747535) (lf 13208364209916567142438))) (node (node (node (lf 873787397950718084) (lf 130307900350637) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628540137507) (lf 3539285) (lf 56628540137507) (lf 56628540137507)) (node (lf 1564735) (lf 136353669906516) (lf 1564735) (lf 1564735)) (lf 122060220711062)) (node (node (lf 1319057) (lf 1876149) (lf 1319057) (lf 1319057)) (node (lf 102815948431523) (lf 3473791) (lf 102815948431523) (lf 102815948431523)) (lf 125907571876035) (lf 123709890977949)) (node (node (lf 10330428900450345598996) (lf 3383707) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 132503030849705) (lf 15033171975) (lf 132503030849705) (lf 132503030849705)) (lf 8560262142083443769480) (lf 141302345474257)) (node (node (lf 2080595991) (lf 3162419) (lf 2080595991) (lf 2080595991)) (node (lf 3825639449) (lf 109962437656616) (lf 3825639449) (lf 3825639449)) (lf 16040845519) (lf 66527500754985))) (node (node (node (lf 1237127) (lf 132507192090855) (lf 1237127) (lf 1237127)) (node (lf 8486322024707362447494) (lf 3408225) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 105015911309487) (lf 139652607492186) (lf 105015911309487) (lf 105015911309487)) (lf 136903762026649)) (node (node (lf 10403111059) (lf 141303956185273) (lf 10403111059) (lf 10403111059)) (node (lf 7315234859) (lf 12214255621) (lf 7315234859) (lf 7315234859)) (lf 56630151028807) (lf 53332690001999)) (node (node (lf 7969714099905612644488) (lf 3178773) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1482805) (lf 11274616849) (lf 1482805) (lf 1482805)) (lf 129206509461699) (lf 6913024035)) (node (node (lf 123705863938201) (lf 3359035) (lf 123705863938201) (lf 123705863938201)) (node (lf 136901614280873) (lf 119858847760436) (lf 136901614280873) (lf 136901614280873)) (lf 8855378520966094717072) (lf 128108608430249))) (node (node (node (lf 630829) (lf 9372026984762366017742) (lf 630829) (lf 630829)) (node (lf 92919941079177) (lf 3228009) (lf 92919941079177) (lf 92919941079177)) (node (lf 1441185969646010400) (lf 16108044394) (lf 1441185969646010400) (lf 1441185969646010400)) (lf 12765570287955625000986)) (node (node (lf 99516339626131) (lf 141304358887647) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906218149) (lf 15435874309) (lf 15906218149) (lf 15906218149)) (lf 7896134315035445444742) (lf 140202833862875)) (node (node (lf 120409073885339) (lf 3244315) (lf 120409073885339) (lf 120409073885339)) (node (lf 846777897163456660) (lf 15033171985) (lf 846777897163456660) (lf 846777897163456660)) (lf 7315628109) (lf 15906709733)) (node (node (lf 11476983971) (lf 3178821) (lf 11476983971) (lf 11476983971)) (node (lf 11584834533905444192282) (lf 128655075131446) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 51132995510293) (lf 1925227)))) (node (node (node (node (lf 548883) (lf 7315742821) (lf 548883) (lf 548883)) (node (lf 6641602578041397330052) (lf 3178833) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4094074909) (lf 126457259802696) (lf 4094074909) (lf 4094074909)) (lf 1540282755446358086)) (node (node (lf 1433745) (lf 8892402629997261095088) (lf 1433745) (lf 1433745)) (node (lf 1400875) (lf 3219847) (lf 1400875) (lf 1400875)) (lf 55530236715075) (lf 6241869901)) (node (node (lf 118207768879251) (lf 3195139) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040452267) (lf 12214255623) (lf 16040452267) (lf 16040452267)) (lf 114912455614601) (lf 1585320401323032608)) (node (node (lf 14832345243) (lf 3457321) (lf 14832345243) (lf 14832345243)) (node (lf 1515577) (lf 117657945423896) (lf 1515577) (lf 1515577)) (lf 6375989319) (lf 131407143297191))) (node (node (node (lf 303109) (lf 1080994218402152620) (lf 303109) (lf 303109)) (node (lf 96218610196643) (lf 3473751) (lf 96218610196643) (lf 96218610196643)) (node (lf 8523341883) (lf 125358687682646) (lf 8523341883) (lf 8523341883)) (lf 119311441764505)) (node (node (lf 1543675923) (lf 991336) (lf 1543675923) (lf 1543675923)) (node (lf 129204361715875) (lf 1105925) (lf 129204361715875) (lf 129204361715875)) (lf 117111747322053) (lf 123709890928797)) (node (node (lf 101715094462613) (lf 3195149) (lf 101715094462613) (lf 101715094462613)) (node (lf 1080961229026295952) (lf 15435874311) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 58829979623499) (lf 9445746397716005191888)) (node (node (lf 6375596055) (lf 3375413) (lf 6375596055) (lf 6375596055)) (node (lf 66524279119897) (lf 123156577386536) (lf 66524279119897) (lf 66524279119897)) (lf 53331750395977) (lf 57731139051561))) (node (node (node (lf 79790579942186610048679940) (lf 140203907735783) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112241189) (lf 3375461) (lf 57727112241189) (lf 57727112241189)) (node (lf 105015844192430) (lf 16107962464) (lf 105015844192430) (lf 105015844192430)) (lf 136903761928345)) (node (node (lf 46730922074131) (lf 25502253148) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094009381) (lf 13422362629) (lf 4094009381) (lf 4094009381)) (lf 98530627489893313900199942) (lf 69825498701855)) (node (node (lf 7969822190145161560200) (lf 3162391) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 29140480991253) (lf 12214255633) (lf 29140480991253) (lf 29140480991253)) (lf 1053955576194228418) (lf 57731139264549)) (node (node (lf 1335331) (lf 3277119) (lf 1335331) (lf 1335331)) (node (lf 1116994424628740264) (lf 128654940913716) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 6107603027) (lf 136904835899593))) (node (node (node (lf 1679505) (lf 9372026984762097385646) (lf 1679505) (lf 1679505)) (node (lf 128105521160359) (lf 3457387) (lf 128105521160359) (lf 128105521160359)) (node (lf 1597507) (lf 17047617662) (lf 1597507) (lf 1597507)) (lf 122610379350219)) (node (node (lf 117110136316053) (lf 140754603065566) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719403) (lf 1966085) (lf 3288719403) (lf 3288719403)) (lf 8486466157489704943750) (lf 122610245099727)) (node (node (lf 119859250946194) (lf 3522845) (lf 119859250946194) (lf 119859250946194)) (node (lf 34638307680295) (lf 15435874321) (lf 34638307680295) (lf 34638307680295)) (lf 15906480331) (lf 15906676933)) (node (node (lf 55528088969251) (lf 3162439) (lf 55528088969251) (lf 55528088969251)) (node (lf 105015911211163) (lf 109963645616186) (lf 105015911211163) (lf 105015911211163)) (lf 12544200348022960848916) (lf 59930565173323)))) (node (node (node (node (lf 1335429) (lf 7315742765) (lf 1335429) (lf 1335429)) (node (lf 8412526040113757855876) (lf 3227987) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4094074925) (lf 139651399532616) (lf 4094074925) (lf 4094074925)) (lf 1540282755446259734)) (node (node (lf 1695919) (lf 811091) (lf 1695919) (lf 1695919)) (node (lf 58827831894059) (lf 3441021) (lf 58827831894059) (lf 58827831894059)) (lf 46734412161093) (lf 53332555767837)) (node (node (lf 963853893275631750) (lf 3293443) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8781505959783715651750) (lf 13422362631) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 114912455598217) (lf 123710025212065)) (node (node (lf 12684861589) (lf 3244331) (lf 12684861589) (lf 12684861589)) (node (lf 66524279136309) (lf 126454038577176) (lf 66524279136309) (lf 66524279136309)) (lf 14027448519) (lf 127558852591782))) (node (node (node (lf 1351813) (lf 69826438324327) (lf 1351813) (lf 1351813)) (node (lf 127005338443943) (lf 3391835) (lf 127005338443943) (lf 127005338443943)) (node (lf 8523341871) (lf 136353804124246) (lf 8523341871) (lf 8523341871)) (lf 136903762043081)) (node (node (lf 1812127763) (lf 8121024568) (lf 1812127763) (lf 1812127763)) (node (lf 1053937981860438178) (lf 1089553) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8412634141899923931268) (lf 1008927827197264028)) (node (node (lf 119307817394327) (lf 3326221) (lf 119307817394327) (lf 119307817394327)) (node (lf 3557187619) (lf 1966087) (lf 3557187619) (lf 3557187619)) (lf 12175328513094859710530) (lf 9445746397715736690848)) (node (node (lf 2214846489) (lf 3506485) (lf 2214846489) (lf 2214846489)) (node (lf 66524279021593) (lf 16107503656) (lf 66524279021593) (lf 66524279021593)) (lf 123709085573321) (lf 136904835916005))) (node (node (node (lf 6198790635083801870468) (lf 140203907735727) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727649128485) (lf 3506533) (lf 57727649128485) (lf 57727649128485)) (node (lf 4228358201) (lf 128658162139236) (lf 4228358201) (lf 4228358201)) (lf 9150593986187708924056)) (node (node (lf 46731190542357) (lf 208914457788476) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686315) (lf 14362001413) (lf 11879686315) (lf 11879686315)) (lf 127007083520195) (lf 69825364451407)) (node (node (lf 50031738724379) (lf 3326231) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464596172608782356) (lf 13422362641) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5436448843) (lf 59930430971973)) (node (node (lf 6644080675) (lf 3440961) (lf 6644080675) (lf 6644080675)) (node (lf 34638710399027) (lf 102266795671606) (lf 34638710399027) (lf 34638710399027)) (lf 5839151171) (lf 136905372803241))) (node (node (node (lf 1417373) (lf 132507192074449) (lf 1417373) (lf 1417373)) (node (lf 128104984289445) (lf 3285391) (lf 128104984289445) (lf 128104984289445)) (lf 6644342851) (lf 122060556427466)) (node (node (lf 7822230220957885309060) (lf 1153061708313116862) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3154468903) (lf 17046683653) (lf 3154468903) (lf 3154468903)) (lf 57729796874311) (lf 1008928926708973774)) (node (node (lf 4093878299) (lf 3277089) (lf 4093878299) (lf 4093878299)) (node (lf 11437260579666835947542) (lf 1966097) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14832738501) (lf 1892455)) (node (node (lf 55528357437477) (lf 3375433) (lf 55528357437477) (lf 55528357437477)) (node (lf 103366643761306) (lf 123157785346106) (lf 103366643761306) (lf 103366643761306)) (lf 121510599237781) (lf 13355938164705535475786)))) (node (node (node (node (lf 1597575) (lf 132507057873125) (lf 1597575) (lf 1597575)) (node (lf 30239724216359) (lf 3391829) (lf 30239724216359) (lf 30239724216359)) (node (lf 103916332548268) (lf 125358553464916) (lf 103916332548268) (lf 103916332548268)) (lf 122060287959238)) (node (node (lf 270353) (lf 2040037) (lf 270353) (lf 270353)) (node (lf 10994736881380318609451) (lf 3359103) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 97926090784102505085681668) (lf 6241820701)) (node (node (lf 18143619768341) (lf 3449251) (lf 18143619768341) (lf 18143619768341)) (node (lf 3288703017) (lf 14362001415) (lf 3288703017) (lf 3288703017)) (lf 8560262142083443769540) (lf 123710025113761)) (node (node (lf 2214846491) (lf 3178801) (lf 2214846491) (lf 2214846491)) (node (lf 31339772715033) (lf 139648178307096) (lf 31339772715033) (lf 31339772715033)) (lf 14966972619) (lf 66527500755045))) (node (node (node (lf 188423) (lf 69826438324271) (lf 188423) (lf 188423)) (node (lf 127005875298467) (lf 3211615) (lf 127005875298467) (lf 127005875298467)) (node (lf 69823216705567) (lf 126458467762266) (lf 69823216705567) (lf 69823216705567)) (lf 136904298930389)) (node (node (lf 5570256915) (lf 16712016089) (lf 5570256915) (lf 5570256915)) (node (lf 1417261) (lf 11274616837) (lf 1417261) (lf 1417261)) (lf 1630279) (lf 53332690034775)) (node (node (lf 88520954912905) (lf 3260687) (lf 88520954912905) (lf 88520954912905)) (node (lf 3691405331) (lf 17046683655) (lf 3691405331) (lf 3691405331)) (lf 129206509478091) (lf 6778806339)) (node (node (lf 53328528777241) (lf 3424567) (lf 53328528777241) (lf 53328528777241)) (node (lf 101717107875993) (lf 102266661453876) (lf 101717107875993) (lf 101717107875993)) (lf 132505178579145) (lf 132506789404873))) (node (node (node (lf 368657) (lf 140203773485263) (lf 368657) (lf 368657)) (node (lf 89464347826477860678582280) (lf 3424615) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 4094107681) (lf 128658296356966) (lf 4094107681) (lf 4094107681)) (lf 51133398278171)) (node (node (lf 83418980732527781374738436) (lf 210015244632158) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879686309) (lf 15033171973) (lf 11879686309) (lf 11879686309)) (lf 118211393151171) (lf 105784551419033653416149022)) (node (node (lf 10404368998033204142098) (lf 3490073) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103916265447589) (lf 14362001425) (lf 103916265447589) (lf 103916265447589)) (lf 6241787981) (lf 13134568226422340206628)) (node (node (lf 6644129827) (lf 3391811) (lf 6644129827) (lf 6644129827)) (node (lf 11584834534455804051498) (lf 119858981978166) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 102157552558725185994768402) (lf 9150666052579048063144))) (node (node (node (lf 253969) (lf 141303419347153) (lf 253969) (lf 253969)) (node (lf 101716705222793) (lf 3391859) (lf 101716705222793) (lf 101716705222793)) (lf 6644392003) (lf 122060489179290)) (node (node (lf 47830836387863) (lf 141304358904033) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449468967) (lf 1105937) (lf 7449468967) (lf 7449468967)) (lf 12101532530700077023300) (lf 1843297)) (node (node (lf 6241394717) (lf 3309861) (lf 6241394717) (lf 6241394717)) (node (lf 105015777091751) (lf 17046683665) (lf 105015777091751) (lf 105015777091751)) (lf 1695823) (lf 61029808365607)) (node (node (lf 88255274378863047984037892) (lf 3490121) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4094124077) (lf 16107651130) (lf 4094124077) (lf 4094124077)) (lf 121510330671253) (lf 131407546245323))))) (node (node (node (node (node (lf 286727) (lf 129758144315562) (lf 286727) (lf 286727)) (node (lf 99517413531813) (lf 3260747) (lf 99517413531813) (lf 99517413531813)) (node (lf 4094124077) (lf 119860189937736) (lf 4094124077) (lf 4094124077)) (lf 52232641470487)) (node (node (lf 647199) (lf 141303419117745) (lf 647199) (lf 647199)) (node (lf 8560118005452542083208) (lf 3252619) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 111063963566275) (lf 51133398294605)) (node (node (lf 84023517438318590189256710) (lf 141303889133792) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040468655) (lf 11275395112) (lf 16040468655) (lf 16040468655)) (lf 119310502125765) (lf 1585320401457348640)) (node (node (lf 10805813403) (lf 3375401) (lf 10805813403) (lf 10805813403)) (node (lf 101167352037526) (lf 102264782405656) (lf 101167352037526) (lf 101167352037526)) (lf 5302214727) (lf 13208364209366475784230))) (node (node (node (lf 1089541) (lf 132507057823949) (lf 1089541) (lf 1089541)) (node (lf 56628540203047) (lf 3359063) (lf 56628540203047) (lf 56628540203047)) (node (lf 4228341815) (lf 139652204838996) (lf 4228341815) (lf 4228341815)) (lf 123709622509781)) (node (node (lf 1450129) (lf 1745077) (lf 1450129) (lf 1450129)) (node (lf 129204227498147) (lf 3506559) (lf 129204227498147) (lf 129204227498147)) (lf 117111747289283) (lf 121510733455565)) (node (node (lf 10330428896601853558792) (lf 3211529) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 132503030833321) (lf 15033491552) (lf 132503030833321) (lf 132503030833321)) (lf 8560262142083443753096) (lf 141302345474209)) (node (node (lf 4228112411) (lf 3195187) (lf 4228112411) (lf 4228112411)) (node (lf 8120639541) (lf 116559507521576) (lf 8120639541) (lf 8120639541)) (lf 8781650092566125297862) (lf 57731273269289))) (node (node (node (lf 1368199) (lf 140203907735787) (lf 1368199) (lf 1368199)) (node (lf 8486322024707295297670) (lf 3440993) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 140200551866551) (lf 125359358771296) (lf 140200551866551) (lf 140200551866551)) (lf 136904298930377)) (node (node (lf 84672462880915) (lf 141303956054201) (lf 84672462880915) (lf 84672462880915)) (node (lf 3288703013) (lf 12214902838) (lf 3288703013) (lf 3288703013)) (lf 56630687899719) (lf 69825498701911)) (node (node (lf 7969822190145161576596) (lf 3195157) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 31339638579221) (lf 11275477032) (lf 31339638579221) (lf 31339638579221)) (lf 129207314800843) (lf 7181459523)) (node (node (lf 88521156264080) (lf 3391803) (lf 88521156264080) (lf 88521156264080)) (node (lf 136901614280857) (lf 123157382692916) (lf 136901614280857) (lf 136901614280857)) (lf 8855446076609906966672) (lf 136905372803301))) (node (node (node (lf 9887797121271134814212) (lf 9372026984762366017710) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104447402149) (lf 3359083) (lf 128104447402149) (lf 128104447402149)) (node (lf 1441185969645944864) (lf 136355146301546) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 12765570287955624935450)) (node (node (lf 117108525670547) (lf 141304358887615) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906349229) (lf 15436128358) (lf 15906349229) (lf 15906349229)) (lf 8486430125394151096454) (lf 123710025162959)) (node (node (lf 120409073868947) (lf 3277083) (lf 120409073868947) (lf 120409073868947)) (node (lf 1499191) (lf 15033573472) (lf 1499191) (lf 1499191)) (lf 14027432139) (lf 15638241477)) (node (node (lf 93469629776035) (lf 3195205) (lf 93469629776035) (lf 93469629776035)) (node (lf 105016045559979) (lf 16107618358) (lf 105016045559979) (lf 105016045559979)) (lf 1531274456545771588) (lf 61030211084387)))) (node (node (node (node (lf 548899) (lf 59930565189709) (lf 548899) (lf 548899)) (node (lf 8412490009117514285188) (lf 3211601) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 499765) (lf 128656283091016) (lf 499765) (lf 499765)) (lf 12617996332616565440534)) (node (node (lf 1695889) (lf 9445818464107209818288) (lf 1695889) (lf 1695889)) (node (lf 32438747504683) (lf 3375485) (lf 32438747504683) (lf 32438747504683)) (lf 46734412128323) (lf 6241869853)) (node (node (lf 118209782161559) (lf 3219847) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819226791) (lf 12214919222) (lf 12819226791) (lf 12819226791)) (lf 128107668906183) (lf 123710025212121)) (node (node (lf 10805813397) (lf 3522857) (lf 10805813397) (lf 10805813397)) (node (lf 3825655861) (lf 119856968712216) (lf 3825655861) (lf 3825655861)) (lf 7449731143) (lf 130857454854342))) (node (node (node (lf 565253) (lf 1067481769849749676) (lf 565253) (lf 565253)) (node (lf 100616656707747) (lf 3490135) (lf 100616656707747) (lf 100616656707747)) (node (lf 4228309039) (lf 126458199326806) (lf 4228309039) (lf 4228309039)) (lf 123709622509769)) (node (node (lf 1812111379) (lf 8121024568) (lf 1812111379) (lf 1812111379)) (node (lf 129205167055019) (lf 1089543) (lf 129205167055019) (lf 129205167055019)) (lf 125907840344261) (lf 1008927827197329612)) (node (node (lf 119307280507029) (lf 3244301) (lf 119307280507029) (lf 119307280507029)) (node (lf 1080961228892078224) (lf 15436144742) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 58829979639883) (lf 8302034753247350751392)) (node (node (lf 6375858207) (lf 3391797) (lf 6375858207) (lf 6375858207)) (node (lf 3825541145) (lf 125355600674856) (lf 3825541145) (lf 3825541145)) (lf 12396576851988690042896) (lf 66527500509225))) (node (node (node (lf 79791760533807327459983364) (lf 132507192058063) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727649128487) (lf 3391845) (lf 57727649128487) (lf 57727649128487)) (node (lf 139650796044470) (lf 136354475212896) (lf 139650796044470) (lf 139650796044470)) (lf 9150593986187843240136)) (node (node (lf 29139004465171) (lf 25502253116) (lf 29139004465171) (lf 29139004465171)) (node (lf 7315234853) (lf 13422862408) (lf 7315234853) (lf 7315234853)) (lf 98531217785703672605851654) (lf 52232909938767)) (node (node (lf 1269787) (lf 3211543) (lf 1269787) (lf 1269787)) (node (lf 33538930286629) (lf 12215001142) (lf 33538930286629) (lf 33538930286629)) (lf 1053962173398221003) (lf 59930162520133)) (node (node (lf 2617548835) (lf 3350935) (lf 2617548835) (lf 2617548835)) (node (lf 1116994424628740248) (lf 16107601972) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 5704933443) (lf 136904835899561))) (node (node (node (lf 1286277) (lf 9372022478413690945710) (lf 1286277) (lf 1286277)) (node (lf 128104447402121) (lf 3195245) (lf 128104447402121) (lf 128104447402121)) (node (lf 4765294659) (lf 139654620758136) (lf 4765294659) (lf 4765294659)) (lf 122610379350171)) (node (node (lf 6641530511650192507012) (lf 140754603065534) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3288719399) (lf 1966213) (lf 3288719399) (lf 3288719399)) (lf 1646665) (lf 140202699612375)) (node (node (lf 1286173) (lf 3522847) (lf 1286173) (lf 1286173)) (node (lf 34638307680279) (lf 15436226662) (lf 34638307680279) (lf 34638307680279)) (lf 14027432133) (lf 15906676901)) (node (node (lf 55528357404707) (lf 3211591) (lf 55528357404707) (lf 55528357404707)) (node (lf 104466222637226) (lf 116560715481146) (lf 104466222637226) (lf 104466222637226)) (lf 1531274456545656852) (lf 59930565173291)))) (node (node (node (node (lf 1597573) (lf 7315693645) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 3277139) (lf 1368103) (lf 1368103)) (node (lf 4094074909) (lf 117661971955796) (lf 4094074909) (lf 4094074909)) (lf 12617996332616565440534)) (node (node (lf 113261375783046) (lf 811059) (lf 113261375783046) (lf 113261375783046)) (node (lf 58827831861283) (lf 3473789) (lf 58827831861283) (lf 58827831861283)) (lf 55530505183301) (lf 6510321741)) (node (node (lf 963870386017198214) (lf 3326211) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1450033) (lf 13422878792) (lf 1450033) (lf 1450033)) (lf 128107668906181) (lf 123710025179345)) (node (node (lf 14832345237) (lf 3260715) (lf 14832345237) (lf 14832345237)) (node (lf 3825655849) (lf 128653061865496) (lf 3825655849) (lf 3825655849)) (lf 14966989007) (lf 1071984270166769830))) (node (node (node (lf 1613957) (lf 61030076833871) (lf 1613957) (lf 1613957)) (node (lf 127005875314855) (lf 3440987) (lf 127005875314855) (lf 127005875314855)) (node (lf 8523341855) (lf 139652339056726) (lf 8523341855) (lf 8523341855)) (lf 119311441666201)) (node (node (lf 3422740499) (lf 17249018089) (lf 3422740499) (lf 3422740499)) (node (lf 1053944579064430763) (lf 1187973) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 8412670170696942895236) (lf 995415378645057692)) (node (node (lf 101715094462601) (lf 3162383) (lf 101715094462601) (lf 101715094462601)) (node (lf 3557187603) (lf 1966215) (lf 3557187603) (lf 3557187603)) (lf 12175328519692063703115) (lf 9445746396616225063072)) (node (node (lf 53328528793625) (lf 3522869) (lf 53328528793625) (lf 53328528793625)) (node (lf 101717107974313) (lf 136350717116456) (lf 101717107974313) (lf 101717107974313)) (lf 132505178595529) (lf 128108608659657))) (node (node (node (lf 7379382255801213173892) (lf 140203773485287) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 89462576903014139050622984) (lf 3539301) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 4228358177) (lf 16107995236) (lf 4228358177) (lf 4228358177)) (lf 1794139)) (node (node (lf 46732801155093) (lf 208914457788476) (lf 46732801155093) (lf 46732801155093)) (node (lf 11611234469) (lf 14362386518) (lf 11611234469) (lf 11611234469)) (lf 118211393167559) (lf 69825364451359)) (node (node (lf 50031738740763) (lf 3375385) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363446580124630417428) (lf 13422960712) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5167996997) (lf 59930430971941)) (node (node (lf 2886000675) (lf 3473729) (lf 2886000675) (lf 2886000675)) (node (lf 33539064487979) (lf 109963377180726) (lf 33539064487979) (lf 33539064487979)) (lf 5839151123) (lf 132506789159081))) (node (node (node (lf 1679517) (lf 141303419347177) (lf 1679517) (lf 1679517)) (node (lf 101716168319113) (lf 3309935) (lf 101716168319113) (lf 101716168319113)) (lf 5033746499) (lf 999920078253801626)) (node (node (lf 1237015) (lf 140203706269886) (lf 1237015) (lf 1237015)) (node (lf 4228243499) (lf 17046741118) (lf 4228243499) (lf 4228243499)) (lf 57729796874309) (lf 1144037465621479630)) (node (node (lf 6241361947) (lf 3359011) (lf 6241361947) (lf 6241361947)) (node (lf 11437233557518980268054) (lf 1966225) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 15906480325) (lf 57731273482311)) (node (node (lf 55528894308389) (lf 3408201) (lf 55528894308389) (lf 55528894308389)) (node (lf 104466155389082) (lf 125356808634426) (lf 104466155389082) (lf 104466155389082)) (lf 14564368581) (lf 13355938164705535475754)))) (node (node (node (node (lf 1335443) (lf 132507057873101) (lf 1335443) (lf 1335443)) (node (lf 56628003282983) (lf 3424597) (lf 56628003282983) (lf 56628003282983)) (node (lf 103916332548252) (lf 126458065109076) (lf 103916332548252) (lf 103916332548252)) (lf 122060287959190)) (node (node (lf 401425) (lf 2040021) (lf 401425) (lf 401425)) (node (lf 96218878664867) (lf 3383707) (lf 96218878664867) (lf 96218878664867)) (lf 97926681079912863791333380) (lf 105180088500219139439820828)) (node (node (lf 13745439023113) (lf 3482023) (lf 13745439023113) (lf 13745439023113)) (node (lf 11215841098488869093392) (lf 14362402902) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 7969930299079227113608) (lf 141302345490593)) (node (node (lf 2214846487) (lf 3211569) (lf 2214846487) (lf 2214846487)) (node (lf 66524279136297) (lf 98967321215016) (lf 66524279136297) (lf 66524279136297)) (lf 16040714443) (lf 57731273498697))) (node (node (node (lf 319495) (lf 69826438291535) (lf 319495) (lf 319495)) (node (lf 127005875364007) (lf 3318163) (lf 127005875364007) (lf 127005875364007)) (node (lf 69823216672815) (lf 128657491050586) (lf 69823216672815) (lf 69823216672815)) (lf 123709622493337)) (node (node (lf 82814444134824463330082835) (lf 16712016057) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288703019) (lf 11275378728) (lf 3288703019) (lf 3288703019)) (lf 47833655337027) (lf 53332690034767)) (node (node (lf 101715094446217) (lf 3293455) (lf 101715094446217) (lf 101715094446217)) (node (lf 3959840803) (lf 17046757502) (lf 3959840803) (lf 3959840803)) (lf 120410282221763) (lf 6778806307)) (node (node (lf 6509830173) (lf 3473719) (lf 6509830173) (lf 6509830173)) (node (lf 136901614297257) (lf 109963242962996) (lf 136901614297257) (lf 136901614297257)) (lf 132506252353741) (lf 132506789404841))) (node (node (node (lf 630801) (lf 140203773485231) (lf 630801) (lf 630801)) (node (lf 89464347826477860678565896) (lf 3457383) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 4094042145) (lf 16108011622) (lf 4094042145) (lf 4094042145)) (lf 52232909905995)) (node (node (lf 86321931657363) (lf 210015244632126) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685025453) (lf 15033475168) (lf 12685025453) (lf 12685025453)) (lf 127007486173379) (lf 105785658228184424664121374)) (node (node (lf 10404369013426501148690) (lf 3522841) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 12685090997) (lf 14362484822) (lf 12685090997) (lf 12685090997)) (lf 7315529805) (lf 13134550210374361710628)) (node (node (lf 87650737709102135901454371) (lf 3424579) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 11584834534455804051482) (lf 123157516910646) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1744981) (lf 8855486620552901755048))) (node (node (node (lf 385041) (lf 141303419347121) (lf 385041) (lf 385041)) (node (lf 128105521225897) (lf 3424627) (lf 128105521225897) (lf 128105521225897)) (lf 97322144410151951708749891) (lf 1810525)) (node (node (lf 47832447000599) (lf 141303956250849) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449600047) (lf 1187975) (lf 7449600047) (lf 7449600047)) (lf 12101532526851584983048) (lf 53332690051105)) (node (node (lf 4093878293) (lf 3162407) (lf 4093878293) (lf 4093878293)) (node (lf 105015777091735) (lf 17046839422) (lf 105015777091735) (lf 105015777091735)) (lf 5436465227) (lf 13208364209916567371846)) (node (node (lf 95119098552483) (lf 3539273) (lf 95119098552483) (lf 95119098552483)) (node (lf 499771) (lf 136351925076026) (lf 499771) (lf 499771)) (lf 14832803989) (lf 130307900137643))))) (node (node (node (node (node (lf 548871) (lf 130857655943338) (lf 548871) (lf 548871)) (node (lf 125905692598437) (lf 3293515) (lf 125905692598437) (lf 125905692598437)) (node (lf 4094124061) (lf 123158724870216) (lf 4094124061) (lf 4094124061)) (lf 47834326425623)) (node (node (lf 647215) (lf 9445818464107210014928) (lf 647215) (lf 647215)) (node (lf 8560118009301034123400) (lf 3449251) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1613893) (lf 6241869909)) (node (node (lf 84023517546408279781031942) (lf 3162371) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11745452199) (lf 12080021511) (lf 11745452199) (lf 11745452199)) (lf 128106595147973) (lf 12986944728738600452128)) (node (node (lf 10537361557) (lf 3408169) (lf 10537361557) (lf 10537361557)) (node (lf 855785096552431766) (lf 109961363914776) (lf 855785096552431766) (lf 855785096552431766)) (lf 6375989323) (lf 131407277777063))) (node (node (node (lf 73733) (lf 132507057823917) (lf 73733) (lf 73733)) (node (lf 88858040197222780681601030) (lf 3408215) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4228341807) (lf 119861129461846) (lf 4228341807) (lf 4228341807)) (lf 119311441764553)) (node (node (lf 1712273) (lf 136354744402100) (lf 1712273) (lf 1712273)) (node (lf 129205167038635) (lf 3539327) (lf 129205167038635) (lf 129205167038635)) (lf 125907840311491) (lf 121510733455517)) (node (node (lf 10330428900450345598984) (lf 3227913) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 797232803100295312) (lf 15301640199) (lf 797232803100295312) (lf 797232803100295312)) (lf 1663051) (lf 141302345441441)) (node (node (lf 6375596059) (lf 3227955) (lf 6375596059) (lf 6375596059)) (node (lf 31339638497305) (lf 117659019165736) (lf 31339638497305) (lf 31339638497305)) (lf 1712209) (lf 66527500738633))) (node (node (node (lf 1630343) (lf 132507192090831) (lf 1630343) (lf 1630343)) (node (lf 1384489) (lf 3490145) (lf 1384489) (lf 1384489)) (node (lf 140200551866543) (lf 126458870415456) (lf 140200551866543) (lf 140200551866543)) (lf 123709622395033)) (node (node (lf 1220629) (lf 1153058409375531192) (lf 1220629) (lf 1220629)) (node (lf 4094042157) (lf 12482723845) (lf 4094042157) (lf 4094042157)) (lf 56630687883331) (lf 53332690001951)) (node (node (lf 7969822186296669536392) (lf 3227925) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 33538661834789) (lf 12080021521) (lf 33538661834789) (lf 33538661834789)) (lf 129207314768067) (lf 7181459491)) (node (node (lf 123156108116112) (lf 3440955) (lf 123156108116112) (lf 123156108116112)) (node (lf 136901614182553) (lf 125356405981236) (lf 136901614182553) (lf 136901614182553)) (lf 8855446076609906933904) (lf 132506789388489))) (node (node (node (lf 1286289) (lf 8855513644349823500462) (lf 1286289) (lf 1286289)) (node (lf 101716705222823) (lf 3391851) (lf 101716705222823) (lf 101716705222823)) (node (lf 1441185969377509408) (lf 139653681234026) (lf 1441185969377509408) (lf 1441185969377509408)) (lf 12765561280206010400794)) (node (node (lf 99516339658901) (lf 141304358756543) (lf 99516339658901) (lf 99516339658901)) (node (lf 8707709976289488486564) (lf 15704342533) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8486466154191170060422) (lf 140202833862871)) (node (node (lf 102265051635858) (lf 3391773) (lf 102265051635858) (lf 102265051635858)) (node (lf 31339772796951) (lf 15301640209) (lf 31339772796951) (lf 31339772796951)) (lf 13758980293) (lf 15638241445)) (node (node (lf 1351717) (lf 3227973) (lf 1351717) (lf 1351717)) (node (lf 105016045559963) (lf 136351656640566) (lf 105016045559963) (lf 105016045559963)) (lf 1531274456545771540) (lf 61030211084363)))) (node (node (node (node (lf 9518817198302440767492) (lf 59930565189677) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526037914533249156) (lf 3244369) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 499757) (lf 16107765832) (lf 499757) (lf 499757)) (lf 1540282755446358038)) (node (node (lf 1433735) (lf 9445818464106941382832) (lf 1433735) (lf 1433735)) (node (lf 58827026571307) (lf 3391869) (lf 58827026571307) (lf 58827026571307)) (lf 55530505150531) (lf 53332555767885)) (node (node (lf 118209782145171) (lf 3227907) (lf 118209782145171) (lf 118209782145171)) (node (lf 16040452263) (lf 12482723847) (lf 16040452263) (lf 16040452263)) (lf 119311039013061) (lf 123710025212113)) (node (node (lf 12684894365) (lf 3162411) (lf 12684894365) (lf 12684894365)) (node (lf 31339772813353) (lf 123155503644696) (lf 31339772813353) (lf 31339772813353)) (lf 7449862223) (lf 130857454854310))) (node (node (node (lf 1122437) (lf 1080994217999302828) (lf 1122437) (lf 1122437)) (node (lf 127004935774371) (lf 3539287) (lf 127004935774371) (lf 127004935774371)) (node (lf 4228309023) (lf 128657222615126) (lf 4228309023) (lf 4228309023)) (lf 136904298930391)) (node (node (lf 3422724115) (lf 991288) (lf 3422724115) (lf 3422724115)) (node (lf 129205167022243) (lf 1106053) (lf 129205167022243) (lf 129205167022243)) (lf 125908377215173) (lf 8265136760400524181660)) (node (node (lf 88520954929289) (lf 3260685) (lf 88520954929289) (lf 88520954929289)) (node (lf 3691421747) (lf 15704342535) (lf 3691421747) (lf 3691421747)) (lf 58829979607107) (lf 9445746397716005191840)) (node (node (lf 86441664369572614550798358) (lf 3424565) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8120639529) (lf 126455112319016) (lf 8120639529) (lf 8120639529)) (lf 12396644407632502292496) (lf 13282196222757233557544))) (node (node (node (lf 79791760605864921497911300) (lf 132507192058031) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57728185999399) (lf 3424613) (lf 57728185999399) (lf 57728185999399)) (node (lf 139650796044462) (lf 139653010145376) (lf 139650796044462) (lf 139650796044462)) (lf 9150562459341049888920)) (node (node (lf 46732801122323) (lf 25502122044) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315365933) (lf 14227767301) (lf 7315365933) (lf 7315365933)) (lf 113812943986883) (lf 69825364451415)) (node (node (lf 32437673631771) (lf 3227927) (lf 32437673631771) (lf 32437673631771)) (node (lf 33538930286613) (lf 12482723857) (lf 33538930286613) (lf 33538930286613)) (lf 1053962173398212802) (lf 59930162520101)) (node (node (lf 2885984291) (lf 3375425) (lf 2885984291) (lf 2885984291)) (node (lf 1116994424494424216) (lf 136351522422836) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 5704933395) (lf 128108474212521))) (node (node (node (lf 1417349) (lf 132507192107241) (lf 1417349) (lf 1417349)) (node (lf 101716705222821) (lf 3309933) (lf 101716705222821) (lf 101716705222821)) (lf 5033730115) (lf 121510733373595)) (node (node (lf 7822230218758660702340) (lf 140754602934462) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228259887) (lf 16643981317) (lf 4228259887) (lf 4228259887)) (lf 44535120453701) (lf 140202699612367)) (node (node (lf 2214830107) (lf 3178785) (lf 2214830107) (lf 2214830107)) (node (lf 93694038668630720082395158) (lf 15704342545) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 14832771277) (lf 15369543845)) (node (node (lf 55528894275619) (lf 3227975) (lf 55528894275619) (lf 55528894275619)) (node (lf 104466222637210) (lf 117660227125306) (lf 104466222637210) (lf 104466222637210)) (lf 121510599237829) (lf 61030076801099)))) (node (node (node (node (lf 1204359) (lf 7315693613) (lf 1204359) (lf 1204359)) (node (lf 30239321546787) (lf 3342675) (lf 30239321546787) (lf 30239321546787)) (node (lf 103916399665325) (lf 119860995244116) (lf 103916399665325) (lf 103916399665325)) (lf 122610110881943)) (node (node (lf 1187857) (lf 679987) (lf 1187857) (lf 1187857)) (node (lf 10994520702001000833058) (lf 3506557) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55531042054213) (lf 6510321693)) (node (node (lf 963870385950048390) (lf 3350935) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3288719405) (lf 14227767303) (lf 3288719405) (lf 3288719405)) (lf 128106595131529) (lf 141302345490649)) (node (node (lf 14832607389) (lf 3309867) (lf 14832607389) (lf 14832607389)) (node (lf 3825655833) (lf 16107372568) (lf 3825655833) (lf 3825655833)) (lf 16040730831) (lf 130857387475110))) (node (node (node (lf 1105927) (lf 61030076833839) (lf 1105927) (lf 1105927)) (node (lf 100617059360931) (lf 3490139) (lf 100617059360931) (lf 100617059360931)) (node (lf 69823216705591) (lf 123159932829786) (lf 69823216705591) (lf 69823216705591)) (lf 136903762043033)) (node (node (lf 5570224147) (lf 17249018073) (lf 5570224147) (lf 5570224147)) (node (lf 1053944578930204834) (lf 10200743941) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 8412670172895966150788) (lf 1008927826794610844)) (node (node (lf 119307280507017) (lf 3211535) (lf 119307280507017) (lf 119307280507017)) (node (lf 3959873587) (lf 16643981319) (lf 3959873587) (lf 3959873587)) (lf 113813212455107) (lf 6913040483)) (node (node (lf 6509830175) (lf 3359031) (lf 6509830175) (lf 6509830175)) (node (lf 101717107974297) (lf 139649252048936) (lf 101717107974297) (lf 101717107974297)) (lf 132506252353743) (lf 128108608659625))) (node (node (node (lf 7379454313395251101828) (lf 131407411994831) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 89464347826477860678582308) (lf 3359079) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 4228325409) (lf 136354743648356) (lf 4228325409) (lf 4228325409)) (lf 52233044189267)) (node (node (lf 46732801187861) (lf 2089087) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992683) (lf 14630469637) (lf 12684992683) (lf 12684992683)) (lf 127007486189767) (lf 69825364418639)) (node (node (lf 50031738707987) (lf 3408153) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464594523139899412) (lf 14227767313) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7315497035) (lf 59930162274341)) (node (node (lf 3422871587) (lf 3522881) (lf 3422871587) (lf 3422871587)) (node (lf 34638576115755) (lf 116560447045686) (lf 34638576115755) (lf 34638576115755)) (lf 6107586627) (lf 136904835670185))) (node (node (node (lf 1679533) (lf 132507057856721) (lf 1679533) (lf 1679533)) (node (lf 128105521160357) (lf 3482023) (lf 128105521160357) (lf 128105521160357)) (lf 5570617411) (lf 122060556427418)) (node (node (lf 47830433718291) (lf 141304358969585) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449468971) (lf 139271) (lf 7449468971) (lf 7449468971)) (lf 44535120437257) (lf 1144037465621446862)) (node (node (lf 2214830101) (lf 3178789) (lf 2214830101) (lf 2214830101)) (node (lf 11437260579666835849238) (lf 16643981329) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 15906611405) (lf 61029942616135)) (node (node (lf 55528894341157) (lf 3424585) (lf 55528894341157) (lf 55528894341157)) (node (lf 1548349) (lf 126456320278586) (lf 1548349) (lf 1548349)) (lf 14564368533) (lf 13355929156955920744490)))) (node (node (node (node (lf 1597587) (lf 132507057873069) (lf 1597587) (lf 1597587)) (node (lf 56628540153895) (lf 3473749) (lf 56628540153895) (lf 56628540153895)) (node (lf 103916332482716) (lf 128657088397396) (lf 103916332482716) (lf 103916332482716)) (lf 118761685827734)) (node (node (lf 663569) (lf 2039989) (lf 663569) (lf 663569)) (node (lf 102816082665643) (lf 3408255) (lf 102816082665643) (lf 102816082665643)) (lf 112713432342723) (lf 123709890978005)) (node (node (lf 31337759301653) (lf 3514795) (lf 31337759301653) (lf 31337759301653)) (node (lf 97318524526761) (lf 14630469639) (lf 97318524526761) (lf 97318524526761)) (lf 8560226109437932765320) (lf 123709890961617)) (node (node (lf 4228128799) (lf 3244337) (lf 4228128799) (lf 4228128799)) (node (lf 66524279136281) (lf 100066832859176) (lf 66524279136281) (lf 66524279136281)) (lf 14966972615) (lf 57731273498665))) (node (node (node (lf 581639) (lf 69826438291503) (lf 581639) (lf 581639)) (node (lf 6715398561535624495238) (lf 3342687) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 69823216672799) (lf 16107913306) (lf 69823216672799) (lf 69823216672799)) (lf 136903762026697)) (node (node (lf 10134659219) (lf 16711884985) (lf 10134659219) (lf 10134659219)) (node (lf 3020251173) (lf 12080021509) (lf 3020251173) (lf 3020251173)) (lf 56629748359235) (lf 69825498701915)) (node (node (lf 101715631349897) (lf 3326223) (lf 101715631349897) (lf 101715631349897)) (node (lf 3959840787) (lf 10200743953) (lf 3959840787) (lf 3959840787)) (lf 129207314784459) (lf 7181492323)) (node (node (lf 6509830169) (lf 3506487) (lf 6509830169) (lf 6509830169)) (node (lf 136901614297241) (lf 116560312827956) (lf 136901614297241) (lf 136901614297241)) (lf 132506252353737) (lf 136904835915977))) (node (node (node (lf 368669) (lf 140203773452495) (lf 368669) (lf 368669)) (node (lf 97318121824421) (lf 3506535) (lf 97318121824421) (lf 97318121824421)) (node (lf 11806195463340117327904) (lf 136354877866086) (lf 11806195463340117327904) (lf 11806195463340117327904)) (lf 52232909840411)) (node (node (lf 99516071190675) (lf 210015244501054) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906250925) (lf 15301640197) (lf 15906250925) (lf 15906250925)) (lf 127008023044291) (lf 123710025195735)) (node (node (lf 102814874558611) (lf 3162395) (lf 102814874558611) (lf 102814874558611)) (node (lf 103915996881045) (lf 14630469649) (lf 103915996881045) (lf 103915996881045)) (lf 6241755205) (lf 13134568224772871192612)) (node (node (lf 11208532131) (lf 3457347) (lf 11208532131) (lf 11208532131)) (node (lf 11584834534455803985946) (lf 125356540198966) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 51132995624981) (lf 9150634525732254580904))) (node (node (node (lf 647185) (lf 141303419314385) (lf 647185) (lf 647185)) (node (lf 6789194545579406164104) (lf 3473779) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13356277955) (lf 53332555817045)) (node (node (lf 47832446984211) (lf 141304291852528) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879702699) (lf 10200743943) (lf 11879702699) (lf 11879702699)) (lf 12101532530700077023240) (lf 53332689952801)) (node (node (lf 6241361941) (lf 3211559) (lf 6241361941) (lf 6241361941)) (node (lf 105015642742935) (lf 92369177608216) (lf 105015642742935) (lf 105015642742935)) (lf 5436465223) (lf 13208364209916567371814)) (node (node (lf 99517145063587) (lf 3162443) (lf 99517145063587) (lf 99517145063587)) (node (lf 33539064504365) (lf 139650460008506) (lf 33539064504365) (lf 33539064504365)) (lf 14295802005) (lf 130857723322570))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x13543104dc3909a1e326bcc6bb0e0934de25d87969a4b08541b84d1795ce202c56f4a518862237248ecaef1a2e34946bc889d1b862b3c528891d143e34dc6d4cd6f15a5364e10a83849a6f03d46bc8919156e36a41c5889f157e364c561838f1a6d36a63218637159e37245694d798716231c44e889f159e2afc48c8ab70c6e2b4c3248da915b5349668b8aef1a4a35e26c8cdb1119534961c5838d158636446928ad29b5310346d44d25913a2b3c2068da91a4936c66908a8c9b23246455b80f515622aac31b8d909a8b37143c04d1795de377448c8ab7113e2afc6a28ad31a2e36c40158029081a371c1ac4db1918e36c43248ada9a2f0efc561832f005600a468b4ddf908a335a6a2c89f157e246455b80f5005600a431b8d451b26231c561832f1b8e0d526a2c919156e18dc44f8abf01ea00ac01483bf15860cbc1aa89ab12462a6c30e8db10d722b6c6a28dd715e537765778d25113e2afc6d8c89d1b622b3a6edc6c51bad36c620686911b61371e6e389b09bb336cc3af4db1805600a46d84dd78862237a6eac6c51ba7367c6e8cd0b0c15373e5438a289b9b32f43054dcb953a28926e4cd6f143e371e48e8a511b85371667b8a4a9b872bac68cc7990f721f1468c8ae29233246457783b11b85346668c8ade9b8724644578aee9b8313143be4dbf875622ba6c6c3b1115d160e2c085829abf00b40148d5e9ac30e7c457493f947e245e0448917127d24666c689189aa7100c1ee4d059b66236a680ca57153a27ca48cc919113e2afc0158029113a2b3c6dd8d6e92332b4c07a89191a0218bc3198adb1596226c44f8d6115be2afc50f8391074e24745618abb14a2354c571879d1a3134061c58d931a022b0a50dca1b1522290a48ccad3123234126dec8970bd124663148acf0c5e246456d4d0581ea2b4c44e8acf005600a46828919805a00a401381bf0252255c48c8a1b1abd341656d889f1a0a2afc6ddca21081a247c4d983589b7311fc2724db7907a236a6dac16507e920964128078931b24844c64989950e26226d9cd21149536c61ac8daf9b56233a680c3911a0136b626c861e9a3300b40158d189b5732044d74da98d22362c6b74da7990228726d2c7370f01368e11a878e9b4311141f74d9f8d8a237a6cec6f11b37217c4754d9989b21e326cbcd21148136560158029004e04a41ac89ad12ad364e5588aab1b23187430f83850706167c6c7c30d012936361d18d009b172884467891f152d32c66588a9a9b1326b44e845838b06236a4d6ca91135934166828ad71b0f1b7c30e4d859a4223726bccd79157d360e4fa8a4d952229326c0cc9d1309256e524895a9aff0fdc1f74d7d90661e126bdc9b7153a273a4afca8912bd35e644f8aee9aef237c2c788dc9aeb1b9c47749378112056c49b89619516258269bcd37157535ce305858d11b535c64918a9b11bd345e1aa89b3123e28846b78d169a4b349456d4d6f805a00a46b54d6d8b6e22326b5c5c90bd135a61dc83829acf0ff4467498b923a262a6b2c89913562a7453c4d638dd6151433d4d61805a00a444e8acf1abf1a442f64d5d909623b26adca91151d35663408d5792322a3c4674d559a4226aa6a9c3bd1aa308d41c24d05805a00a46824d4f993a26aa6a6c6bf11bd352e35c861c9a9316fc3994d478c4a3516373861c9a871e8c4584d418f3622c269fc3bd070934f62a3867a9a771a7c33b49b5924226d269cc3b5070934de3e98aea9a6b17a4699c91f144134c62f48d2f94a229dc50f4d2d944234ae52489b29a532a4450d4d27998e26c2692c8fd15d5348e10482809a432a7454d4d1f8dda188a68ec681119d346e261877c9a331cdc3ae4d17913a2b3a4c0ca85130134561ed89c39246270a689c02b00520d52688c4d91a05343e257852493f7247c4fd4d0d8992182c2c7877c9a1728a45438aa093df2a144f74d098e7e2262683c5d10d9a13243054d058b9617a2681c6270c3d340644f8abe99ff0ee41c24cfd89921cfc41a877c99f725944caca73132933e6198840306a133de54e8a5699eb125c3ae4cf38e6e1d6a678c5cb113133be1978a9b1542248c48d89ab139e26ec1a9846302360dca676c2eb052d33ae4ff8a8913c533662d08cd899d321842d0809499cf0abc4034ce5845e1f043c94ce39086201a670c73910161fca66fc739101632443f98cdd951a336e54e8a6499b30c4404a4cd791ee23aa66ac56b0cf1334e08080ff199933465c780d51789333e4de8a5d94ee2972666c223044a3216642800e9997065c1f74cc982ca19da663c91d14a1331607e83729987125c2f24cc1843e0dc265fc60f0bce32f66588a24997715dc3ff4cb9923226b41a94cb7908a23b265ac90b001d32ce48c8a1b0bcd32c64918a18993f003c0fb8c9e995f111c1fa4cad9002201c172856b00f132ae18681e4995324dc495c065121a24aa653c907001d32962a388049947035c650c00f193f01944838a891251327654e89b69933326449a4c9b93fe32665448a0a992f151464ac6ef0ce5324e21b88dc992310344664c8f89b2186a646c497180d322e2678c898a821212643c3eb0ced3216044890b151624da641c9370111320648d8a9298ff12043ff4c7d821a187a63dc4d918f308d43c94c7780a20a1263ac399115d31ce1d78b9e98e30e641d28bb898df31a462a879b18b9) (ReplayFast.packedGroup 6 0x29477d4efd888a23b277dcef7111d3be66e58a409def1e644554ef596e221144464ef3915e2de2778c799116132fe65f891f011a1bdc34f86f8997f247c65f8eef913a2de2776c8cf03ea3bae54c89b506a13ba643587fe997f247c65f8b4d115e028c050838b07260e7c5a48b410c563b9e075814a9dcb36c44674ee391963a966d888da997f3b8c5bc891f0be222842fc88a516d22d2465f88ad014e02843cc87a71d493b8e44e891e9dc3103476fc705119e3b766ad8a429db7028c050810d077e052276cc73f0ef93b5e19783509d2b12ec74a4ed5906223b2769c0a301420e2c1cc83b1169a2d04086862b02913b460868dee9d9f11543824ecd83ea33ca765c1f50eb93b263dc888e9d8f20c446d4ec590121d62761c0a701423b0626c87bf0c66148a75fc1bf0e093af606a83549d77087c3bf4eb9954226ee54389ba9d6f2a8475aca8714b53ace0fa83511a4e33d2758caa51a661792757c84316e932fe05180a107160eac5a0810d0291247e48f806b00ce1adc36f86b4923f023475786f70e1a32fc48f8b79124622ba757c06b00ce1adc37186b49d5b28b452489be9d57289c5488a7a9d43087c5a24a9b8b92131424b860b197a1792512c0a70142023457e806b156a13ac25b851e9247028c050838b076205245a0491f96ba2d640508cbf0146247c0a48b410b921ae433e806b00ce227c5a486b70d6a03543718e8d16fa28644918a2515363a6c5a683831d3f108c46f491f997e2d745ac86b90cfa028c050838b113e2d247508b4102860f1c0638b4516b23a7c4d9891f14423a326e6cdcd1d193a8644f8b490716172406a8e8d14322884491891f144a26cc74d8b4d077a2d1474fc89b16d21034724c1f506b132fe03580670d6e03d45ac8b5d0d7219f405180a11c922d2465f8b791d3e031c06a8b411c66052a65fcb590cfa1ae43888e49169203d45ae85c91d422d0406a8cbe9d432d2405180a100ce2ad47508109077e03c40a54ea181ea2d645ae85c90146028457e8b4d022e0cbc00e80bf0186052c1c583c7168a3a844df891f145a183a750c08b00d20dd41b9821f084610c42128b6d16fa2d4447683f510aa0aca724cea11c923a9e44f8b789c9303d45ae85c9014e028c0508afd0c1e28944918a190bca121c724811502960e2c1e08ea69c93121c751801f02122d047248b55092e3aa64518b689c93029c050808d15fa149428e879909d639244584ea791622d143cc87ad1d4b14945aa4ea38146028457e8113022e0edc0a54ea181ea2d740638e9f8b9232fa74ec88f16e93a6e07e860e9d233a441a94e999062222a74bc5c90bc93a56418877c9d27029405083bd1c353a466e589aa9d1f20c44754e8d8b92179a71cc0a501420e2c1cf8e389d1708ec3cb4e8984761e4a743c54b0ce53a162a5867a9d0710ac6a649d7954e118c490c92113ad3a06419877c9cff1b1446d4e7d8b921a442f38da711a539ee3dc8b749cf30cdc1b94c819902293a73bc0a501420ef41444e758f3622aa739c4c50f0139c6419877e9cdf09242304e6d892a1d62735c5d3121139a607e8e67884a0dca732c80b1199398e2e685cf1941203639c880d09321d624dbc9b7153a2552730c1b901a2048a65ac00f12fe242e545890a921b24342488cb4995332a40444e5f81fa184272ec2cb058a11a272dc32f06e539663fc87f50aae14c272bc0d51ad539561fc84629ca70e9467c4e5187da2d42494c92900c9393e35c87308edb1db444d88a316f237a45a44e4d872622ba71cc287046a2d323b6c0a7014a01ac034882d0eda2de445d88b71c71392e2e48e3781aa179a3b6cb6900d601a4416876d014e029445488ab0f3238dc3cd8b6d16ea222c42589009c931f0c1d98b449c8f1e9c24b87589c831e9c455476d9c82228c5a4876d116e39166f48b789c8339043b688b716f22da43d38b550c8e390e6c68b409c831db445b8e3f91562de2713c42307d91db6052876d16f222ec44d8e269c7b34c43ac476d915638dc4518b490eda2d543238dbf1681329e243851e8edb1e6405380a501421eb45ba876d168924264848ca69c7713143054e3991222dd271bc799014a389a71ac0d5152e34cc2f3476d91221db41448e33871622ba718c3a5116138be20688ce9c5b0ea44584e2b81aa0d4a714c4970eb2246e527891b1526232a713ce0516e9389624b87591a5e1792711c089108224f451e8a749c430a4414a86630cc2054c0ab852f0a56328270fcd270eb527fe54489fe883b12042b384b688371074039841a9c3b233c54689231536324a70dc235050d38664278e1784721e3a6e1c4e11b8538562bb882c9c2715cc2584e1189be1e34427884d0129383e622862f185538367068c070c5e300a706c6330c8a30a2705c573096d3826427888e9c0f028c0538b5d16ca18bc3994e0580d201ac053882d1121380e60987ab18b137fe6ff8c549c030e9c02481289bff303c3d58bb29bfb37ec60587ab175d37ee3ce879f174529962ce8591111d19764698a8d1246299453c87f30cba2262479c85311e537e642885b5111d37de32387329beb135c3c64df38f5a22c26f8c3af116537be315861e9bdb0ebc4574deb8f761e3a6f4c3a5115d379e1c988b09bcb224418288869bc708ac1424de18f5a22aa6eec22d070927e653b89f89b931e844554dc78dca)) (q (ReplayFast.packedGroup 6 0x3ba078c03101e10c9e052832686570294195432d814a0cb20e2c0a30389072605181c880a70104029405580820152676c2bd19d933660238cd88223010c08841138086044a08ac0430229090e0228242847f011411f41178086045a258c035096103ce01880f28653029419442138066084a0e3c0a3038d091602282448483011412044b7806a12da259c035096512e601a84b8842300cc108420d80660832107c033041d082e019820a9f3f00c47cf4f518ace3d4220ec03508394006317861a9fff07fc10282b2920f1cdc3a08743001e07ec4838a8912ed3ff616983289ff706fc1d184629ff3065c35b8ff780ee10827fac5450ce53426270879694f72a4453d8d089fe715143ff4ff18b4616544474fef9112165c4484fed8a8a215c3ff4feb80a2148a7f4c39119893f9e44d8c1a94d729dc5354fe5887a23727f1c05102953f864ff85309fbf0d444d7ca87135d3f763678c1694cf2a445334fdb915e308a7ecc29f06253f5e2e88c149fab207440f8078926b24d40444fd38a761ffa7e8c2d905653e0e7c18b889f9f1b8c4774fcd8d7223ba76cc4c51db13f2e35c85a70e113f2634b8fc7882a233a7e2c2fd05f60dc27e1c43f1f831b2c46f4fbf81a210541a94fbd82fe0d4a498c065147a24c27ddc6cf1f7317443054fb7832a1cb27dac681182d3ece4448571111d3ec619780fd07220dd475686129f5f356c5134fad8976186a7d5c6df0c35242e485800e93cf2a144f34fa9855a0fb27d3c3f707d93e9650689e595162792514c5d1150e28a43074fa38fae3e8632588c69f3f03040c380f09f3b07841084f9b80a205027ccc1e307d93e5e25d878c9f2b014432581489f271a044654f9181fa2e227c7c0510a493e363c9821506e93e2e3eb8633118d3e2641988da993316b464c80889f0f0abc1f64f858dda23d27c1cdbf177d3e066e48c009eff174460b482b87ea0fb40c48cac904b209c4124829905201dc41549eb951227aa7bec2350701296e5438a5b0efd3dee19b843707b93de611d83889dff3bfc72f4f3f9526291434b8f3f119d3dde21f8f758db2237a7b9c8951e6a23727b8c4e30b261684445427584ee09d42924f6f87fa2fe27b6c5710b81389639b8e249ed70e547b4c337084a0dc27b3ca7b1131360e6c184fc9b1f01146c74f6590a63d8e22388ec9ec30c8c429888e9987172c6614f5f83ea3d7624b8e7a9eb70cc41978bd299e3125c6788759198e29fa7aac1f51eaa3b327accb3901293d5e39b873918b524d654489349eab349c1a84f518902152a7a5c77d1b8a1d62755c8991d56182a7a1c90511d53c7e3dd8b749c0f12ec7034eaf8112040c49d8a7312a13a7619883509cf71794697875c9c0f03d43084a57888a0e22357c80b1195019e70386af16da247c033806b0cfa227435b8f1711362da439b889f169222745ac80a7014a028c39988bb0c9219145a08b5501aa13143ce8e8d14322a7452b877d10623a72357c06700d63d0c48f80a701461abc5aa86451e3d1abe7038f4b0d5e39ec30180a7014a01a457e808d00d613b47578f509ea7369c2f24a1d950e28727a8c78d09c6151c3ff889b105e23f44474f4f90aa23aa7a5c76d00ce01ac7a58b7511fa3d0a7a5c91f014e028c033806b1e953d36640875a949f2a1c5274959950e256279acf3515453d2e3998f429e9310c47694f4788c635ec1b94ed3865e38bc1c68f3a9c0f3b4c5bc891f1e8e1bec78b8e069e8f3b4c5bc806700d63d0e44e86b69d971cdc3cf8eca93ef2a1c4fb4ed396ba019c0358f41115e3d0c76986b69e8b189c6474f43923e029c0518f430e6618c47214f43923e1c8430e810d1c853d0663a8b4c9e7f05e43824f3d8e7e20cc75d4f3b952626ec1b94f399542237279bce7516d927064ec89c09e6b29743be4f3390861db2798c42311b93cbe00f80c31d093cb65a0810d16993cae4188800951f2a4454746af80ce01ac35786b49e4f1314792c60b0efa3c6e52e8a2a9d431e643e98ea0997f3adc46d46af8d5e247c05380a300ce01ac35987331e362dd447e8b79074a3b4c65f4f1b923e029c35780a300ce01ac35987331e2e2de47928799123e029c35780a300ce01ac359873316c23c6c5b480a10cfa1e9c3cd8b5516ea2db429188fb097613645be8b5d0d9e17447938f2991962a4c5438a290c153c9e05380a51012202c445884316e13c9644e88ad16f13c8e117878e9e43012412c4f1f9e2e1cca78ec83111b92a3e54788ca9e37019c03588a10d693c665bc8f1791fa2dd2687c0a70142343a78ac4bb0c153a86750877e9a57052c5a04cbf997e2d22510ca211a560d4a789c4870bc93c4621588dc9dff3ab41b946af9dfe2de403580670d5e18ec35a4f0f8e721d6a786c37319a60dc249cc93901113c2e6e48b6c9dff1abc033806b115e1ad431e8efe8d5f019c03585f10d5d3c26418888c9c73365c38243b3876638e45a24f078e16291e5248a469e0b007c0b28e849e0723dc5ba4cdd99ba1fd248fc91f16e93c0607a86129df706fc74d8ef99df21c12777c3f7119d3a8e20188ce997f0e641d88923169a2d0408480eb1d45247e65f8eef11ee2de46c68b41123e028c0508e330be217f40a54eef997e247c77780a51df6212c4228b6d1dee38147808dc916a93c0605380a1095e14943208e429dff0ec45a04efb814e) (ReplayFast.packedGroup 6 0x29d4420507d813e026c384507b988a30ac35d8c3896c32d8400d8017003228c283ccba5177e41de8218c22a0db127400789e888f311e42bf85e70bca033c277855920d941d64d58afaa0e70cc44f04e2193b2336c71087f4a0a7414c0ac5071921e258a168c80f05a141be39b873d20c541b624e89e313d624243a184cca0d7253c49c50699f3a419e4f08a9ea0c31cf439d8737007e17947468497019e4182832c331113226d457d5063807e1614830c4cd001e27c282fc68f20bb12642f2505b8a66243c501505997861aec5e050579832305c35d8c14a04f31b481388aa9aab10ac57d8d5511bd41568288bf4a0a7258464150518f5222aa827cc83128a0362826c5d10c1d412e4579049875e0e945ce5047915e4116822839d07522ee2822cb9d07262e7a821c3a9115d2bee1fc8afaa08341048218c370d9e30a2821c6bf0d8a309a820cc4f186a1aec621503f866e0dc281ec2a1100540ee6268681188140e6378801aa06f16542cf8522a06b10941fe8460a0670abc41550319cea30b2287c50f0a2a222a817ca7d18ea2a02816c0fd0c2540ae5f1880b17bd40a662786811885409e62c87a9176d4096185830f03c9408e11c8796a0430abc7ea8800a03f3f543ff501d8126166c4038ab50561406e3dd878ca033011c021861ea02f06fc38350158b3e13aa738c73f1ce1404e088861ea00f401c808c42b11bd4036806900f98ce202c62c500d98ce401462c500b9eae40264058758a00f375c5e950058e721d627fecc63101631527cec43711bd3d9e04886f69eab21c443a87fe967b12ac28e40578142015a59ccb39173e0e5c5bf4b39875a0e545c14b35988a1a0461c4b3197be2c145dc4b2d971a03f45ed4afd923e1a9457e4b29821e0e0a592c2d310012c863c787970a1a1f8258ec031006a180258cc07502cd2c5602380450f2d181e303837496231ffc55a882e955707845554b0d97022c261df8bb8960b07d467c4b0197be0efc5c84afd8cd61a9c55a807895f70cc41d081f506a12ba6212839508c12b662a38484956b1ffc16c8806955f06fc1d6846895570b541054a9d9af61182548c1f319e52a2e3cf8f5480472bb40114a8595aa2a12541cad115052a065628a8094ff2b7453f4a7d95e229f253ccaf514f129de5748a7694e72b345394a6d958229b2531cab914c529265728a48947b2b8451e4a37957a28da519cac9146528c656c8a30812b2ad404a4a2d956a28b250bcab3142d01060178040806f2ab401b49cd804a2732544c0331f392a1e17f8ffc80af00bc02b4053805e014a02ac02f00a9013604c804c80970264025404f8132013a026c0390099012e01c804a809f00e40274095955e025200dc01b0129006600c8094802f005c04a4023966a008a542cb1d00452a0e58c802295032c340114a7f964a008a53ecb39004529e659e802294ef2cc40114a73962a008a536cb090045298e580802294932cb40114a3d9652008a51bcb05004528ce588802294632c840114a2d95fa008a50bcafb0045023e0478022808f011c0114045808a008a020c041004500de01b8022939b2aac01140918122008a021c043004501964e68064801f27340074953939a254a044ca3d0111244e51e8912940f28f4503492f94e624ba48aca73122924465398910940b29cc5024975950a25d249eca851279243e542890e942b2a145314979950a25e24a7ca85129d251e5428946924f2a1449349679516259a509ca8b14d928065458a0093232a2c4c84945951625124a0ca891281263e544898e92fb2a244be494b9512252a4d3ca87134d25ae543896a93c32a447b3496d952225b20c1ca910305277e5488a32938b2a444e249a5953a26920eeca9d03b9276654e8a30835f27640d7493b93b224ea05ec9d9017927264ec89c892bb27644ae4969949225a2499ca49126527765248a3693b72924516447d94ee11f2168ca7705a12266541889893532a0444c49a794fa22624d2ca791131268e53f88988bb728542ed4999942e176a4baca130bb511f64ef847c92db276c23e496b93ba11f24b4c9e108f90d064d4834092cf26941a0494193460d0249ec9a706810b464cc82d083bb25d40ee41af92da06ba0c1c967030524ee4b58182926725a40c140bd928202f2044c93d011124be49d808880cb24cc032492d925a019248ac92f00c9003e48a800e9227244c00749119222003a487c90f001d33c639c8cf099df0e446774eb38f563aca7a5c7371e9538963ce8e249c23006c7084cd38076334a666c03d1999400e4578c4c9ee3011c7b849078056241a730c3a31cc138160528e049afb1cfc6be4fa3878e3e8a7cac3c71f293b363cf8ecc99d3011c67441058076041218ec09d0639070604d81c081b700a406d41f9805607e20fdc02b03f5041e01d8106820700ec0814229807a08a2113c03d044d132e01f84ca899b00fc266449d805a127224dc02d09350136013804c8097009c02545af813e16ba2d6c09f0b59013e013804e81b300a406c4f9d85aa3e727fec0a51ff93db60538f6c9db718dc76d4db9808e36e2709c0351c253a4e3e08e929c1700d470545c7814e171a275c04709d5138e02384e289cf011c27344e9808e13a2272c04709c912d601a84b480af010402b45c1814e17022e2c0a70b89170e05385c281db00c407640ef8062))) (q (q (ReplayFast.packedGroup 6 0xd4c1ee83db1b3e237446f81e9015a0bdc365815b12c625944a3894f132a036c08382990fe2269c4ba800722f6026c04c81268dfb195419884031d46233434a8d1522ba1bf46cac8df15422a7c5528959135e27145238d1306a60f744958915015a45445068949010a068c0cd80db0e12049c02485ac8dfb3a8c20186b90d8a1bf48468d9515a642b455b508da2b245e283bd07707420cc4201908d17ae45f486fcfc915262a344d789c321bd45f65ab8acf0caa0cc4201917d11be2a8454f89af1376356c4e283731d460f740d1869522a145f658b8b57159e195419886c522f245ec60a8d5b171218dc6a5508d962e2d5c5678655066245fc6cf88df211a45f48bd517f954226bc5828fe6a2fb3f246d58fbea2f71b243658331080645e45498a8d135e270c690835307ba0f6c46e80c9126d45e636486cb0662100c75188cd0d2a34544958931190629bc8bc88dd15422a7c4d789c522a20f728bcc331080620ec17b83db1032271c4d78b049a2b0cc468a508d86ca19548b186b9211a237a8bbc89d176945d654b8a470e09428e34a90a2a2e71ae436290ad174d45c664088cca2df02ac2ea860ea2db20cc62f516b8d721b148568c32a2d322745ab5167913a3f9a8b2c7ed0531458e5eb8b89225a30528b0c89d162d457e0868146a2bb2ddc5ab90b511422d9a8adc9b312b604928acc8af166d455e74e83ff22ab07a465051538baa02cc307515186620ffc1a98915015a453e4b2815aa29b308c8a5c8a118ad45264508bde80bf017c6278bb722670e848995143833e1c12899c6911d462a4c4d788af160a31b4885c89b18b1017e215805f1756442c89983a12286237c8a38aa0a2870cc420181a722920f72899d10b175619548a183a116c62b6c1988403229644cc46e514b8662100c17b83db2293271c8a3c9af160a44e28a1cbab16c62b6c59186550742450a8a2c0cf06ad450e1988403225e35dc899caa1153e26bc6ad89c521ca0ffc75183dd0d32450c898c95f125144be1988403125e24d44b2912f1d46233434c869b125234561ff82c31a2a26aa897c33115262a344d789c322860f72885d12f1755017e19884030d223a8c54689c31a420f741ed88dd11be0bdc02f86911d462a3469088df0d921b2c46e84030662270c1ed82f707ba2a5c5238a93135e28746ad86551abe45048858b43160624bc641896502b6035c1ab85e7039e446a885c3a1221544b631b90aaa21728748a088df0d961ae446e82f71b3e26bc32a83311d3a43941ff8353228607a406a896312ca44c489989950c6e0a646a5861d21e20434585890e80bf1b2436586911d462a4c4d78a1d0caa0cc4201912d16862c0c5da8935190622bc4bb8961228241140ad910b00be035c3a48357039e07ea896c6552259450e19890e506a6033c0ad512d8d223a8c54989af143a0cc42018d5f225a0ea459b8b77190625848a0815b01ae0d5c2f381e9223545062e780cf0bcd44b63488ea3152628746af8a97148e2a3469089af0662100c4578e9d21ca0ffc1a98b3716ee07a4067912ca27f29744d1513d8c961efc463513b8e6e3aca89cc89b188935ce36b8d72a26f16343054dd18dae37446db513591362eb2899cb1b16b644b2898cb3f15fe44b2897d043189944b624690fd8d9243f2246c935091a320a895c739179544a60698128a24f125c27e51258f763662246c929091a242a891c73d0e76242a890c6c521d5447e4198c48a23b432c71b911b8b9a173c48547019366256c69989b113f2331c06a8049092e440470087010a01446649a8c831272243c49490cb0919445e0f182b09a9726e454f837311be03d46a550ef87f243ba88ac5c91869444e2128be8a2232884746510f934a292c3ad510d821a36b2885cbad07562dfc35c86c5174e043430e86351c822e8a6d6c6351b59442624b85e8a20f026404e825ca20b0f74881c14d0ced440624b87ab0bca224c67a50ff85e20bec12b448d8b9a12342f2506b915e315a7e2c3731f8a41ac08250fd8b061c0a87dd0f105313b6e5a68b411db62d7287cc4970ec143de0ad8cfb053143d639c8c2ea1e7125c2f650f18b9a1d144d350ef81aa3fec6c4cd8906a543b61528800a1d7172430750e987f206dc23150e78b92269a872c3310802438e06b8352a1c3006c00b8044a1bf0d4c0b883dca1bb264464150db8092140286cc1f50ec142365538921153e271455089af066210ac1fc908c926f0bdc49b50d78b363d4286aca0b0b59434e26c87bb21a3210c3c650cf890e17a2866c7b91895432e349868f125543261d483ff86620ffa863c355112617843ae50c5824a25745304d4f9a9e2bea861c57d0a6543062e685cf121142fe34790a2a17b03545bf50bba152278485cc5d9121d42de1d490b58f5222b2859cb6b165632a2858c7ad181142be2778702a15b18ac855c10d0c3942a63a290a78bae2782852c21d04323212851c5ab0e0542860868382a13f22ac63443ff87fe07c41a8509d93d6278a84dc9ff125142665238702a12f342c46d5095898a303a849c921154d42462d48ca8a11f0cdc1ca8370a11b0d4c1ee8ffb08c605bc056819b02b6036c4a38962a11710dc1b950898e7e20cc4f08a9f11b5421e2d084e2a10b1ecc3c65083887610e465443fb81b624444a442d183e60fec18d829105a142060ab8ca0a0ff) (ReplayFast.packedGroup 6 0x162c0d68c82a46b0dcc17c8374a467174c25e8610a46308d41de8284a45f032419a8352a45b10341d189af149e0d641a880d101922254199875b0eba205440b848b194148ae3e7922980a21482913c0190036010a912c8a11845488e3698db6a443210c3c7521f8da6236a90ec6cf1855486e23f84b0a433172c3314d159a2a2eca90bc1cf057e0a62907c1d303f5345602f8d15241d36166c28a8ca28b451464150fb82ea41da85dcdcf0c21345685d842b16e62bac59992130742100c1988d1515262a344d789c31a4233e41a983ff07b60f7446e8d7703d2033c0d382f712720224487899721f5345620183311d46233434c869b1a2a24c44958a6f242e206458289ab138634841ed83dd11ba35dc0d382f71905485e19887e9135e43c41a99215819e455a3f4c9c715421fa2909c89d1841456e0148027123a344c8ad8ab6a177100c19886fb16662bac5b9842b11be2a8454f8d5b138a3a8c466912f07b60f741d081750ac624c4537892d135e100c1988b0519f20d4c40c81e9015a1fb448790bb21e241da908c6d718651fa61ed87e911b9483e8218c68a41b2a344ec8660a417272454c52099a6626a2715c3a31c55481e2e48ba4a213141c23f84b2927f035488446db927e1b6a902c4830b32138a901cd2d0bd1480637290e0a3ff331c4d151fd807200f459381f504b1441e88381f516cd47ee24984fa923f47ec05180a7123e1cd28fdc0a3014e1cca8fcc03f007618428fbc065142147d63168c8ea3e713148f8c77d1126182a8f7c3ad22f50946231825108c947b634b91eb880e233a8f4ca451e7e428c49451e79b9e2874875811b1d193b7676e88caa3cb0bc417d825aa3c70b3446651e1880a23328efc8a1177d477631a90aaa3b7087c81f51d98e8608643bf51d78902159c25951d59dba1c1a8e9cedd0e1547468ba8ea2a39f249c49651cd837e036a8e5c60b235b46b427d51c98b9617928e3c4bd236947160558104a3871cdc6305191a32207028b2c1db22c947064d78352a28b07d48a291229e2b172478a51bf9ab626e28decdab1d4546ee1d38e2aa37336ac1a951b79136315279ac83d09863cd46db51b58ba6182a8d9cd5b1a9546c67518edd0e0546be3408ea2a35b372c4f951838746460a8d5c147029206340e351a981ea43aa8d3c5c90c1546963df8d98a34718cc64751a193b229028cfc0d71d19465e8b583dc8d071a0c8cb519d98ca1ce462b519b885646661fc8ffaa32f054c33151958206185269bc2151a6d464e02484fca32324bc4b9518f847a1e5a8c6c2370701462e3c68c2ca313061c06080eca30f27144e84401866210027dec7b51b3124de198835307ba0f6c06781a7126d10062008fbca30b158c4955183866243ba8c0c28b100145fe4558bcea25f101446682c307b5041e21d84391905017e02f8bd1020e2efc44e912ea2fb205c548508b866e422a8bdc42b205144be02f912f17a144ce0728198a25f2f3c0838bbf173a22ac3d488a1178d041e5ce8107075a44bc0838bc5173a44cc1ca8bb8a2672e045e78691085644cc8aeca9f228f356c6b351339b3e237c5e086b9225944be82481069f6b15942e04107978a22bc5e7842b020e2a3454c8d5b1a4224846cf88df17821ae47da8b8120530ff40df84629f6b44b431b8bb9066e352a6cacb49002e006c00c8a6c820f2f143488d6680bf017c0838bb71f6a30948ae8bb71f6a30948148ea3152626bc5828d949f6b44cc627410780be041c5d58ba9085645da083c3a1020d2aee3488fb4820f017c1988403225e2eac5a18abb16062ea434086bf22ee3a8c21d843915262a344d789d91a423a741a988db115e2ed4083889d1749041e2e580cf134e19840e98106a25f017c8978c372006451c8bcc89d1831451e3438ea3228e2a4a897c05f225e227489791790d023a8c54989af160a22bc8a55179988242d44508c38a25f0cc4201842b22ee2b5c58f8b5f182e1a447518a8d138634841ed88dd11be35dc17b86cb225d45de34086bf1d4645ce6d888de95ef14cc504806515ee003a846c89b164d041e2c4847b1909017e02f8107176e3094846915d875245728b5c1a30166056a846c05f020e30945db908d22bb22746365159835a1b0c64151518e6e1e7c3ae508d984a42d46cac8a118b1041e02f8107175630646ca83a92119365660c8d95211b227462650778d3a245451c4d95983242d44508c44820f017c19884030856041c5d28b431576365483b88df15422a7c4d78d5b138a3a8c7e488cd07ba0f6c34a82c3125a251c4bc91770756423445550df803228da846c2c321be036c1ab81cf2119437e00480ad06ae42363aa81faa0ef45dc82283ab22e62dfa6cac8af22ed041e198840320ee041c1c783a9074e1fc446f8aa1153e26bc4e283dd07b6356c19884031d463f244668695058622745778b77125a251c4508c5703ea0d5c05680da92eb006453e47f1913a1bf65f3916b1731041e83b86fd113a041a37ec3310806437a083c6550662100c08386fd15262a344d789c31a42344c74e83ff06a60f741ed8d9f11ba237c0f480ad05ee1b2c0ad896312ca251c4ca80db05321fc44d38975000e45ec6df8b768dfb195419884031d46233434a8d1522ba36548468aef1c9a2b0a083c6550662100c1b286fd15262a344ac89af138634846898e9d07fe)) (q (ReplayFast.packedGroup 6 0x38bc197838d15262a644d789bb12420d44737836e842f01bc0368343084210fc57a8011002a004c10b8a850dce3d1c7bbcac500de005400980110846109451983ed25f623d27a3cac5065e0e340088013002a10349508ab9042e2a143188f47087e2bd43738f7701ea04c4769867d0e5e23e49574f77881a18c4018802f002a004c00881431a8e361c0d88ad11462118c34389d11ab638ba21fc0110026005420692a11572085c5428631158a0cbc1c68ab3155a00c40178431195e0dcc07a81430362118c4e989cf135e34841a988dd1aee10fc0558fc4995f10345598aad004a26e44dd8d5b135a274c5508c911c5e0d44982846311be23746bb82cd0ac605ec17881a119512c7618388009427168430d474b8622114210dc2ad195d085e58e821715ea23e41a1806f00da108410d8ac500da005400980110846109451988ef07de1b8c0b4421b881a2c7410b8af5002a004c00892a11572180c32492f3078e28dc3a58ad10b922b14197838d15da4a2c44d8ae103ea0d444d58c9d134a0dc439b92b9042a1e3c572421784360054009801125422ae458e86030c924bcc1e38a370e962b442e48ac5065e0e34218930b11ba35dc7bb8a13042e0dc2509cab3155a320c509840d004a26e46ad89ad13c2324446783510fca451416686991031085e00a801300224a8455c860325e60f1c51b8ac5043e085c5598aad08624c2c6bb8f77011229d464188dd081a0cbc1c68031005e00941b992f701fe050c48581b108c6274c8788840a6171034218832f071a2a845539309935e26ec490835106e2092498253078d0e1b3c8b98e2e84370054009801125422ae458e86030c924bcc1e38a37158a0cbc1c6842d0632086c1b889bb13a64c162068460a6070acc1f95301865e0e34217810106e545560f89154a1c7102c87152ff8dd24bf647d88ea89831b5c260860a9cab0e342128e54a5f70c2c04a885b05654be64cd831ca5ef180c97ac011022d2c7600a8013002229f463a8ac48e972b149508ab9065e0e3400a8013002218f42068b1d0cfa1a7c51885d1113a228453e8ae11c5e2a4c4d789a706a21d2c45652f3806200bc0088117028d4bc6248890ea5df237c6bb86daa5432b14008801500264a84976cc7514f94bae39f89a8a5d31aec74d52a1958a0cbc1c68015002600449508add25924b9e20680d50d224b961a989af25c72a4c71752e1908a008a510c0d51442392a950cac525422b5407e832f071a226c44e8ae115a2103406a92cb1d220d4c35c89ab13663274699895b06e6392c09184310cfa06c457a88f90e5d4a8608c801500260044317889d15a24b8434392a114614b862068ac5065e0e3406a8353136634cc97080150026004487992d394e62bb43e892d28e03035438049b7824a26dc1ba52e191362b8296fc5990c45480e0fa87ab24054b768dc88cca5b70c1c3c752d9847e1e5a96bc83912694b562cc8796887f10fc1b981ab11bd4b4e01a802f0b7e18b429252d18d7e237c3318423259f05341f752cd8e6e3aaa965c0150026004431786490c8a2b545318acd092e4982964c89d15054b1e2c492c588de14c2777ceef07dd4a6e94d89bea57f172c95f51438d8e450a961c1010c1d4b062628e5ea57f035469652bd8c560442874c42921d13f0621d8fc08ab715642ad8e96a5774aec231817b02ee3a3295dc18102fa3a3295cc0150026004439c873714ee215457252b783de446a95ac2ad10014ace2188370a563356c4658d2913c21d342f252af915e29f2956c0f5036205027a3c031005e052c0a381b101ea3d1a955c85310a20252954d0c112ee07e2953c78d0f26213c11f4f098e6e087c81f89b9137a29344c589f914ba1d6412d85010efe202418a85a71e114a5e0368031005e4a5a952c73b0e7a2422380c1f50e020d52951c06f005e00cc142828906020ca2901c49719ea0d5444992029d97005400980110f721f4c5248ecb146d494610f9250a2bf00c4017915ea54304446c3529f80464a2e3e2928b15c14a764d4929b93b6397a94cc8fd00453a462e480d51d223a6a94bc1c702954a560df8e4b2527286c38252918f7e138a947c78101f64292946c015002600443e98022a517005400980110f721f4c3e88a49146e44ec566528981ae4a1e24c849119414a1600a8013002249f2941c9a515194a062e48cbd9d3632f471b527f83621c1293ec7d1004549ee2cd8678a4f3071c0a052778d8a401a93ac817081e2352787c1f71e1d2086411882100f149ce03a8073105949c63088f1b9e361e02937c4c50f4a01243c08d019a0213fa936c21f01fa13143d280491cbe28ac517898b12ba270412d812708b20dda935c7d10a4949a626384c91909499e92c8372a4cb172c33f8e36a4c7058c33c52618b92035451085e8a4bf16fc291525d88fe13aa92dc5bf0e6949664f089b8a4af20c44444cb9997226e292ac3f505ae1082929c3ef05ae0fd2928ccf70efd493e17981d5052d493620683a103ea492a79dc431065e3cec648524b949e26bc3ad9249912a0d42923c44507d9126e2aa849aa3ff47fc3ac524596ca006400b8a7ea48719dc33d81970ad201e2920c73d0666269a91fc40d07460d649178c9f83de327a91ec413102e233291dc73d0666278291bc03f125648da696c4030d0e0d4c69685e6a4731bc442f88f4a46f) (q (ReplayFast.packedGroup 6 0x102494f53198026004400a932d269e2b82036c01100da05a400a801314624cb45708a370f3e00c4019807126ba29b498c89b31a6622cc57883bf113a298c56880d525714d760088015002600c49968ae100e24d561dc934ea63300540098011146e00c4019932d15c201c41a181f526320efc44e8a6315a203546bf8358a6a74cb45708ab3004a1584248929fa53e24a298cc77300264c64120830707e94d3e73a8a7ca68310540688358a6471b5c6db4b1d963a090298ec1670ced2c761878b1ca5ef17c433b528b8ba24a2a965c1f52406225467a52ad90662372955c48b0e761d7294fcaad004a0cd41998908812b01c42218094a53303d46c95297842a0a12945c6cf0c1d4a1603880150026004407a810d2646298a91fc1bf024500c600a8011002600c4951515f8b0616ba765c433246d12f60d88f9a80634a5c56e80130022005494c929715ba00540098011006229cc3229285118d00c6019934515a24a5c56e929f15ea004c0088015113e29b4206932d15c22acc5568025092e00c496586490c5e225c5318ad501aa17a450c8a1f144628746e589f9136a2a4c26083591c5e324491e87550d321a6c032923f142212f42d784fa80634cb457084970026004400a889f14da1034018802f118e2bb4765928b0f72292c52988971492372c69985e901aa2ae48af814726824c7294fc0130022005444f8a6d081a4cb457088f925562b2419892cb253e231a955c071088a23b41c088ef061e4bda94bc0130022005444f8a6d00e24cb4570934515a21bec9568af5269e2ae48af92970c962b5456684970d223a5c50e8a931d462bb451988f725563bf29a7d2ad15ea004c0088015113e29b4038934515a200cc06a81bf269e0e0c07a812312ae34a49a6c69126994d3e0388423088a460c56452ad8026004400a889f14da4d1456880330d2238bc5498a97143a373c52392ad150a457c531934da5ce225c71b52ad806200bc3628e4b22421c149568ab8a68b22749a2534b886a32a29a3c6cf11bd4d1600a801100264a8e9518a7ca687174435d860ea54700cc457528da65a39d45704033802a004c008928d1506227453e932d15c200cc73a8a4880670e2c00a801300224a34541889d14fa229453683a9157a01c4017803326894a369a98a931b9e4d0c578934f26960e2c00a801300224a349a68af5157a4a8c9a387d714924d74566515fa2be01c29a7c013002200549a18af1113e4d3c536515f8c6e457a9a5c013002200541c5889f14da01c40368031005e0e8455e935526bd4a360098011002a0e2c44f8a6d00e20e0c07a810d15aa0e8455e934714924a349a5535f80de00bc019827f050a1f4c999535da65a2b843ce873700e20e0c1c080f5021a085456a935b8b924d662629270a6af1a4474b53538026004400a838b26862bc444f8a6d00e201b4018802f00664d4c1d083a3157a2ae4946828526ab0dfc0a081470c92071a9a9c013002200549a18af1113e29b49a983a1146d4d4e038934315e20e2c1c080150026004411880230026004400a889f14da4cb45708095192238bc404880b0d0e29dc51893518a8a211c3ff534b8b9200d4017801500260044890861115ba12ec2628a730c8a1482951c38b00e20e0c07a935115aa4d2c47b92a2a6a301c41c583830026004400a889f14da04349a7c3a314c54d360098011002a227c1d08a6ca6973f3487553498d2238ba9a3c071005e00cc918c7c124614d0e1c5932d15c201c401780331cea2b949a18abd268b08d477b8284a6874cb48288ae0a68301c400a8013002212ec2628a85021a18c430f533f8b92184299ec6732677168c3ff533990b61bbc47a5337833e068446f533586fe188a999c30306514cb600a80130022226c53e932d115d4cc6222932f91ea21c4477532d802a004c008889b14fa228c1d28a6ca65704343188d86a653111447a5327838a1cca992c30d04814c8e0df80d502454c86466931f9ab6274298ec0f50c222b5298dc24107114c66038931787020e2408683ce85db0be4176531583ae07341a842ed85da1182989c33b0b9e2782988c57f0b5d4c3e38585810b594bb60558ca0958b12246504071958a0054009801100e24bb2986c049137226f44df8d2913f2256c4ed8e9721b6049c875867d0b4e393e0d88e4ea5f712442f252f78dd20252038c071113e2b0297ac687119d4ae62e586870bcd4a866908dda842f2a846ed4071842e4ae497b92a1157200c40178071028622fc0a0407180e24bd297bc06d038d4bce2048351058a11823cac2330f2902f606780bca5732b1400a80130022393453e52af857e3282933c6911d45473e4228904a28b071c0a14caf81ea3b4a038cac5071a00540098011255e2b140388af50862085c03681c725422ae4197838d006200bc31b814301ea32bc1b9436f8f7a1e3a038d2a11572085c1b78011002a004c3768a3115ba2b14197838d00e22b4433f914515e218dc44d929715c20f1c2068eed146d01c60368035006201c431586b30c0145167268ac49eef10949334f47855a0fd2737d1cf009510fe2c5877c86df085c03681c725422ae4562834300de0054009801108423ddc1b7863725d90dbe10b92a115722b14018802f002a004c0089297028603d4976840d042e2b749508ab9158a00540098011113a0f1c5688a370d22) (ReplayFast.packedGroup 6 0x39fa9bbc5c91e4d4dd698f8462a6e7059433c4ea19d424dc675b88dca6df1a447144ef5814e0294404880b1de94db61c78a8aa6d7131424b860b0eb2293451353698c5e247a7cbc9e11372331278fc5d120ce4d1a695c117028528b605280a1046a0eec143434192220d021d9cf970c1503ae0758b5526d22db430180a50146028477b88ab115e1eb41c583b3168a2d04143814b029208d45164d0f82960524516c0bf022d03ae9b48b6d1e3e4da46878b6d0c06029c050806b0a46149423f84b7115e029405180a1011602341c583b3168205240a580bf022e03ac516823b1b2a0a1c1d48b449a1f4da45b680a7014602843da8d0f0a4614945ac84bb090e17249b58a271a5217a445780c707160ecc695536b8b924da45b680a30142184407a88af071605241d98b40a6d3180c4558773014e028404687990f424d945aa53678b5a1c229b2c52324ba149270fc7ab03ea387c57d4607912e181a9b1c385264a0e0a574c425066e2ba48c383daa6c30abc4024419882e106403c535d8d8a236c305858d099932ae3fd82e3195620aa9aac44710ba23d2947ccf71b9647c43058613107a224c2e985d5251d47c667b8dcb23e14d4e2bb819700f142e62eb90b8a0a7277c330921911be16240d280ad02e20bf4497893919062594487912302b20cf44f046698cd219840d2817520a54d3e52789af24921d729a2c5bf0c721caa996c7bd263308cc3c74e6d902a39b20bcd0a30e061c142d4817919511fbe54689d91526198c33083d90fde269a969cb4d0032005c00d8a80a59b23746bb933705e2320a964c02d00561d8295ac4d3008d4a8e0328a7110314a7e3a79248a4f749ec33b528d81ae489c50d8e8c940b14cc502896494c72d0400c801b002e298a942c32f2599490e197838d06e1489e0de86930e09480e0c980eca40346f41b88373043e03f45c951bd985a476c5f751b5892e38f28c9c46d236900460089242a23b004490050ff8022489a410c0111041438600890e0a04300448105033802240ca047c011011d3d9e0088f66a03f004480f4afd80222bf2021c011008502460088090808b0044022501980224062023c011008d2c560088b14904b0044412482b802220aa7eac0111fa901e60088078995b0044656404f81aa06fc019840902524474492804e9f97065c0c583f09c9f1b3c46d4e018ad6152a6ddc641028534c62b38548993f06240b34af18e7e269a576c2d505612b96362870291ab103446a4ae18932124464f40718e6e2ae40388ae115c92a46308858b0c1d01c66798a9100e12b968528c8304ae0b244954ae1843a43fc3bf4add8c1e393c0914ab983e601c60f58ca0806b00440228043065e0cc45408a57146500ce0f7833306a900c62e4802581aa2aca00ac3bd0fa6231a009d1bd19f100469968ae100e200540098011006600c40128ab9077e0eec01a4ad590b24ad2566c85511d92b06506802f8092436c98884fc804b00cc00a8013002200c4038802515820ee453e932d15c20ed40174ac9902e103c4664abd90861ffa012c011002a004c012934515052ab63de8da2806b29f4017d0b5146d009606a932d15c200cc55681f51b7600cc0128ae501aa2ab401883430232091c1e78035005e17a2559c7ab092e34c49654035a65a2b840fa80150026004444b85c906aa2a144d88ab3198e480c566402f955a00c41a18119048e0f3c45f932d15c200cc556802515ca00c41a18119048e0f3c00a80110026125c53987bf006a00bc2928aed0b7e4d3456e4ab38f7e00d401784d90c661482556cabd002a004c008807100620ef4951402580624cb45708071002a004c0088025077a4d3a204c40903ee0d62304c4c5012b174435d860a80db13943114025802a004c008932d15c24d3c5788ac915ba1a440368ad5002a0044009807100620efc5318af1077229b406a803315922b740df8a37012a255c09180f701f617249968ae10f3e1cdc52c8a271a1a07d45598aad004a4a5473d8609092242943c04af1802a004c0088a83113a4c62564d32d15c20054009801115922a0c44e934e95934cb457080150026004451b879f006200cc03888b315e20ee41df8a6d14c603545644af581f62bd20d7c155085206ba57ac6d121d52b463cf84c5092e464a564d32d15c207d43cf8737006a00bc00a8013002222fc20683591362331c67a8a7315da28c62df926a80db4cb45708015002600440188071006601b45188add0dbe4cac9aa80150022004c5318a3714da0f3c44e862f15a2187406a80f5012a255c092804925a528c603880150026004451b8031006600d40178aed26ba29b49468af1077e22745318ad1037e035404a895714864a147008a730c6618747e5926a812b4cb457081f5149a26b4766915106b20d54167840b26a501b600a8013002228dc518806d15924cb45708737006602549ae8ac0812b4cb457080150026004457d8331216a26ac4d28af10b964b22037c3f906622a2a036c011002a004c518932d15c228dc3cf807100de01b42118445012a110c57a832726ba29b40fa929f19e64d7e6638a9519214a7e0098011002a29b451b8031006601c44049319077e22745318ad101aa4a7c54f88df11ba1afc4188add15da23f46b6529f8b964cb457081f50e6e2acc0128a4d1a5226b44f091510bce0d642b084910d12))))) (q (q (q (ReplayFast.packedGroup 6 0x22ca65ac06716fa1e9c5bc8c7b96ea2d4647b8b5096bb1cf40e6875a969300842714af9996a089a558c06716fa1db45ba439f87220e7c7538b488edb212c6f540eb902a32a2050c3751b02096204bc32f1fd101ae77288dc80cf1d2405380a501d620c463d806716ea1f4c9d9888e80d31a44465406798f62d1444e809716ba31ec3a480a7014201ac5ac8b7500ce2d5431987d124d6148c23f84b680cf047c5b28c7b01d61db45b6869116ea1cdc033809716ba01a441880a7014a38a4404888d116a222a3b6c06706ca31ec04b8edb16ba01a40758831234a2d5402484970eda13f425d8b75144b1ee43c6476d98f639444fa409781d631ec418811f16ca029c0528f2d168228945aa8d45168a3b745ac8b75012e2db43dc878d111612ec4048f28812f1eac08f8b650d8a2be404b8ab10ed935165128b5518f603ac4188067014e02940508e93077a2db439b879d098a2dd43e98e7711160a1c0f38809042a35143ad4edd913a31ea512cc7b113a047c5b28f2d168206fc362806701d631ec045808d16b23b7451283b91b2a1a4494a4edd9062047c5b280a7014a1f5c5ba888b0d22202476e8704944b2d64796860300ce03ac63d88310e923ccc5ba87d1144a007c010811326c53cce2e4811f16ca1b143df878d0976182c5138e519ab63942796c0eb18f620c47968b6d16ea047c5b280a7014a1ee4445878d101212ec9d68f298d8a17243488f289e5b31ec08f8b650d8a180c05380a1011a1dcc5ba889d16b21a4454d8b550c961f44935925d0a4531ee5bc8f3716f203ac418806718f622aa163c2c706393bae3658ec3886a237a63dc7990f523cb2075c067269a1e640348b5d1dd62de43d4879b01d62d145b68b751e66368a034c7990e9201a49dc8c7b16f23b0c5b6879f168a0ef473b93b504213b0e63d8b791d263b0c5a287ab16a931ee3cc87a90f361e9c5a28b6d18f62d529dcc799014a028444f8b790f521e6c5a28b6d076a386a9d3ca1d25714d367758e3e9e2f1cdc3bf4eeb80ce0d9444e8eeb16b13bce10981e49dd7047c5b2808b011a227c7288d9515262a3450e8d211cfe3b6c773c3a326993a861df81129ca3047c5b2808b011a227444f8b59269236525b8c1df0419296e21887370f3e087c9b8877e81472a846e790ea80cf2d347738b45072a10c408f8b6511ae029c052808b011a3bcc728880b16ea2dc452d888b111a1e6448088c100ce1ee446187d116da2d5439b821f1d4220f441f80a315424ec46ed8dd716c22d7435c8673275e186a051c43115f2028c0508097156226ec75a92b306ee1e0419c833b01ea12fc0a4890f168203e449c4ea18f723a845b64e519de62d34218808b11ae11447758b710e722dd478b88dd153e356c53388cd0fea0fdc1fe828b1ca13c5e46b811f014e02944188833111622345b687b912013bae5ba811f169a3b9c5a28eeb16923bcc21888d7014e029452d888d113e2402779cb4d1dce2d141ca8ef3169a3b9c5a28809274e3bae1ca81f5065e10347758c9094b720c442188dd16da2a8439b879f043e296a773cb4d014e02945ba8f1710623d045bc87d31116202477393a6a76f1a046c893b09dcf10c47738a9319214ed605280a10512077c14353b3814a0284034889f11720a2414381df04214ec635f8dd6a75f120c2724f17969a3c5c63a8b789e2f2d3421888dd16ea1f4c5a684311e2e2a82773cee7275b22745ac4f17913a2d649d38ee7937626bc05280a1071a0cbc921821505060a1c0f383c71d7a2d0248fc62b0c39085e6e78216823f247c5bc811f115d247e78b891e823f047c5ac80a301420e2c1d883a516822d2431e8ee6a7570cbc1a953a9901632429bdc16907dd390e2e886cf1c75247e08f8b59123e18ec5bc863d1c853c6646f81a90c1d3c2e4048a8f144d3b2620889238d36233a08fc11f1246191c5aa8f1916f23b2478544938d32124c2f249239e322de40758b5d124622ba9b4c4870bd53c6608f86491e2e247a764c11f115e22ac63a83af0f322d345168b449ad31984465852710121ffa5a8c0a7014a212c764411f9682047c6c68b78823f047c5be8f1926d217245a080a70146019c39886b926f64eac5138e9b0c1e2d3407a8b51152628749d44b519c5e359c5a48b51088a35a29d5cd292753392c9d34ca7a562127208fcf19123e029c05280a316ea4eac39886b9023e236c418888f27521e649b48b4115f2025c55886450f8a1f4c3dc8b5516d22d145b6876d95a2131494789f2823f4da405380a31e324eac39886b916ea247c2e48aa1143a373c307860b0976047c3228b551c762db43dc90d10ed9047e2e48b410c06177405380a116f2193c45788ab023e1e6465385e8a757019c9d4ce4316f14e9e44f8b48a74b0e5c06a840d065e32e49c953a3922e28fc36e53a181aa0d629cfc0fb0db2183a89bc58f226d35ce6e58d211ae53c665a08d8d1e314da65ae8e4316f23c5c9b4539d81aa4e6e71793999b4e4ae29cbc3fd11994e562078460a72710c466253918a8e19ca63cc7b718f14e3e2938672a71b25bc0e04f2d9b462d12491c39912460ec47964dbd81aa36f20dac1b50e094e2e1648460a7130e241358382a70f06cc231538582ca0fca9c1c80b0eb54e0624b8b54a6ff47dc2d6537d941a16b29bdc08b011a1a443438b650dc62d829bcca5d1546) (ReplayFast.packedGroup 6 0x4f842418599113e23949f6885d0616152c03a80770ad2108433b83ed257f030c0b345c780ce23bc66c88ea8a9f186c44d854f0b8e4eec2d092be8a9f187430d85990906153c2a4856b27d221749f653f997722e045dd93ef872e109481453e991ea200418493eca78738bc5e652bf8c3a226c7fe93e927d9171e44e93e127e2187445c88b50976226c44f88cb1526293c50e8eb50b8e20a495f93e927da16849e1880715122a1c5e68c5d1d9a4fbc9fac79d181d4fbe39b87590f0208541408ba3092e2e929f6c067002e43fa9f4c85d11ea4f961848806a57f019c44e93f10c3a03d444d889f178e4fe4855810b17be3b4c21188f51426217487f45c780ce227c9f0889d27e2232c5498a1d151a187407a889b0b8e31448b38bc718724fe42e590ab02162f7c1978ed3134a108c212873f14262fd4629935521fd171e2e393e1113a4fc44658a93116a12ec44d93e909aa13442e284b70a4a3084033889f113a4fc49f4861d149e26bc75a93e52156042c02890ff11962a3495f8bc917c22ebc20681f51cf14afe39b93f5106223d422392bf17994f9650e889f27f9171e44e93e10d5a12ec44d93e50b8e13449f693eea7ef4ffc60e53f58e6e4fd29f7c06700ea227c03b889d0c3a22e444d81c727de4fac00e810f002e08449fb53ff9792311c7738b92a7fb2f3462593fb9dce2e5a9fbc89d27e222e444f93f711ca111c999808d0ffe09fc4658a93151a293c50e93f91eae2f3490992bf9eb626942e592bf18754fe644d889f27f231129fbc89d27e222e444d889f11ea20c442e8305061e09fc4658a93143a3ad462593f727f32f1c5c88ee722cd4fde7ab8c5d27eb1df49f9c79f17654fc655d8c190d0e30da9f5c06721fe40649f58110a7df042c078814aa7db14242858578a7d74e4c8c645c78b8e36e42bc53e5a786164c26d84b50af14f86033861d116a227444d889f27b24f7433d86730186062c7fc86b702ce15dc9f293eb0a4a135426893e121fd4fae44e889b18aa4fa662e93e79896308408f8c0ea7cb019c7fe93bb26c24d542d0801b20314f8e2e681ef19454f86020844727bf0aa41f653dda7b619ec339818b0ade1ada9edc5910aca17129ecc41d0cf619cc0c585730d6d4a4e0df92931c6d4f5e1188380a47f03541d1923ea7ab071c0e4818d00a2051a9e9c067055a20aa9e8c2a7279f064c21053cd8b923aac44c84c9098e270478653c788924f1a9e5c6f12793216c47553c790ba23b28d6d1ad1c754f161888866a7871bc49e0c4d50c352b7619785c901fa03541c88cc5137226fc694895b13b6179c33e8adc997332e466253bfa34a182a9dec5210a4615b425b53b391f24ecc6ba53bb90121ffc7fe53b98c6e2e4a9dac303050d4ece033862f0dce23ac9d7ccd90c354eb647c88eaa727019c224808d0032006c00b901921fe22fc1c24a138de223bc47a88b714254e062438520a6df0144143534d861e022a996d0e11715022e033808aa5cf202c617884518614b2e03390390032005c969804500860e2295fcecd175111e64498478a0c317248304e298f3a38a208fc79d023d1c061d387009a5b172c6964d1591ae34528bec34322f9402e1cb93929d230cbc7484f0f8fc6402a432c80f1e1d218e033818700f11ac6431809310c91ab635680750d6138a639b8e28a4db1eac96547018f561c0255cc02b15712b860158ae0a4d30e5493651a5807e49a2696c3311a5934561a18d14a2fb235c02f50a5807a42928b2c7a11e4d445e19892be9e770e3479d4e9187223a42859cae3216501be1d0806ea1c30e8c973506388ea418a837c47b20dd40762d1901c9d031cfc74050b58f3e45f27f4c84f26593d0642a8796893711bc24d4f3785864592799c307222d3cb62cc93ae95db07845764f038186044277ac5210b26149276ec0670032005c00d8a489db7335c3dc859f0f193b5e6fa8d8e9c8b030c0894d8f80ce005c00d801916292db65da823518bd2da607080c4811b019c6c7408b80324382033c08d0116019c5b48b6d1b2a226c722495d92ba288a754c6c30c153a9e21b903e9d27103473cc38d1dad39de4fd84fa9c7f0d441ac833501b532d67a8867296fb204c4088ca896eb11141c04b6d80ce3aa25b2c10d076e0e125acc40325b92d5606a839106a52d466778dd6968b1b246db460788062332053c431248502963038e9a80cf019c5be80a71e06029208fc73726dd02960338b7d014e2dd45a88b6d0e6e02943e88b550fa637f45a2811f16ca32d49b78b58996b22740534b45968a32d25bcc38f03ea43646938e9c968b029c0338f0316f92d060f0820c945b0abc40040a79c7e2de40538b410f321e6c3d48b6d168a28b47a04e51881a38169268deb9526233263dc22d07010e7e2128e78814f31ec65a811f16ca0e7c5b680a7198e39d45bc8a9511961a449d64cb580ce2df477a8b7498f70e7c5b6806716fa39d47818b78969b19c41f740a7814e0e7c5b6889d16990bbe231846905de0c72053cb5916ea0e7c5b6873700ce2df463d88f71dea02943cc87d127021d62052c06716fa1d2405380a5111e21147024c7b873e2db45a6ce7516f12ac63eb8524873f32d45aa8c7b16f20e7c55883b1046a42d45a2439f98f62de45a6839f115d3606197837498f7019c63d8b7c996b2dd465a806716fa2d445bc8d458762)) (q (ReplayFast.packedGroup 6 0xb04494898f052d0db6033889f11362f1c4058739235a23ac5e8889d177e17245a38b0706da1abca018a9514d6510446d88dd19c21fd436b86cf0db2149c17a8bc3190619cc4c886a30d420f5c15d8078a88351041b6c7e3288a019c33e91ad113e22745df8687178619cc293867711362f1c39c87e311d62f4437d85c911ba33842118a6914d6269c54a8e6507ee0f4c5dd816302ca0fb41b68d950a8214e404882a300f1511644f91ad11d62f445e58603113a2efc4198bcd17921ee43c694410cfa1a1c5e186730b32120c2a584e30b7619143955441913e46b44758bd110662f245e687b90f1a12ec41c883b11362f1c44e8bbf0b922d1c58386af1526373ca2194411905510e36c88df03521852a20c89f11362f1c3578a93143a1ce4405889d177e1724a018abf160e510c19d83392881510e033889f11362f1c44e8bbf235a23ac5e88bcd10662f243dc873910161724a0186af15262874a218a4f1772368c5ce944512ce07443ad875f0f56121c5de86450b7e49ac4638733027e014aa22c89d113e2efc0578e8ca887172455f8b07067e0cf4a20d2fb12150f5e3fa88dd03b20f5c14b436d913e2f145e6889f11362f1c5e5880b235a23ac5e8889d177e0db43cc87d10f722ef45e4849728731314a17c8331e950db6293889f11362f1c5e5880b05d246b44758bd106da1b5c5838b470db2320c44e8bbf157e50bc3c78bc9106633845358a951196399434c869b081e24aaa17c89f11362f1c5e5880b235a23ac5e8836d0d9e2f0c049889d177e0c1c180888f1f6622242df882d0a9649cc5de82e5003e120c1f6878d02ce2f2433b867d282d0db6049889f235a23ac5e8889d177e17241ec8bc306da19f4339852722ba2f2ca1c942f11b620cc5e68bc90f721e343c7848306023ecc2a5542f913e226c5e3880b0e722a8454f89a71ab6299c73287f707ee0a2ca175439913e226c5e38423011a237c54f8a6719c220cc5e68bc90f721e3a8aec89f235a23ac5e8915d11be108c96d515d913e22745df85c9235a23ac5e883d917860db433e86770ce62a7c6ad915d061220044049425272e2eeaa12c0670a8e14fc0b1816500f232ac047515d953e27146ad889f113a2efc2e491ad11d62f441ec8bc306da19f433b814d27a62eec9cb842b07fa20248c083de86db227ca12836d17964f4c5dd915d25b7227c9e987efa0222eea1b6c89f113a2efc2e4889b178e1ce440586af28062a4c5468dcf1a42237c46d8833179a2f243dc878f0f1a08f425d8bb906da18521ecc2e9113e2d1c44e8bbf160e1a1ca129435151a34844ec88df11b6198433185890a4e05340d28c8307b22f2c41987ef179a2f245dd87b925b60fd21ecc89d113e2efc3438abf11362f1c58393d30ffe2eec40483d902ae448ca015435913a227c5df868711362f1c3578bcb27a6359c5dd5425913e226c5e384230612237c54f8d5b11961abc4048801179546b644e889f177e172444d8bc70d7250948d68bd111f21ba437188ed1b2a2f0c223830908921a1c5dd8bb91ace0cdc5498a8d134e276439c86611796472e2938806a35b509435c889f113a2efc44d8bc723962f245e688fd235a4daca1a94390fa22ef454d8687178650fe3708d94a8731ae4a12889f23962f2444d8bc7179a23f444e8bbf235a4daca1a88871012365435c8bcd235a23f439b859f0dc22f0c3438a9b11962ef45498645282a148c52788c7090e09ec3ac879f173950d644f8bcd06060bfc1909435110e2024a1c93d3177650f69cb943b9b624042a1cc809113e226c5e592731066108446d83ed153e2eeca1bcd5b272d50d644f889b178e2f341918b9d06020bfc18188bd10f20e044008bb9179650ce4198a5aa6d71cdc2e4888f111a1e643e8880926d62ef28d6c5c90b4e16fc5de8497098a1e748d651cba84a1ae444e889f177e172444d8bc7286223f43dc878f0f1a12ec2cf8d951fd20c045ce888f0b4e16fc5de84970f56472a711cd2113b2237c46d866105fa16247115431913e2f32a16c23903c9509644f85a3285a50946ca542f87da0f545dd542d8d72227444f8bbf11362f1c5e4942d285e2f44a158bcca85f227c5e4889b178e1cdc418889d179a236c47e8aa1149e3ad43be84bb098a2ef432287d10b7e231c28d8523090e10743ac8f0f10122f2c4488849100a0b4c13d8326a85b1ae42e487990f3a1e7c5de8bcd173a191447e8fa3118e2e041de8bb91d36373c550942b1bae2f42a15c5a32853214c6ca54278f1a1ee45e650098e724022a12c84f1799508e34385e4a843151c271541f906221344238bc9179613143ce941d90163d2aa0dc497098a50663ce8f4aa82f172471254158fa2191428d54139776504619b9402a81f2eec19b8bb8a81b019c44f889d177e2f042e489db0976182c35c86c517a22f3447b8cd719b223baa05c5690a955026647854ea80f1aec3814e67871a399aa02c5c928074a0c46553fd97ea07d45d04b3196622e7a9f5c38d07422e7a9f4c67b0ce64f860c581668a9f227444d889f0c3618742e388b50a9e4f649ee93e10b323cb4241852527fa23d4046939327da0c2418193eb0216014480c81e5042601dc17193e90a954fae033861b0906166430e85c7117222d444e889b113e4fac0298f03003a0a0433b82110ad2500603986b6a7fb186c30e85c70a9e) (q (ReplayFast.packedGroup 6 0x16447da5435953e324aa14c89f05822f2ca1a8bcc87b3227c1608bcb07b250a45e65449913e0b045e5817728922f32a28c5cb1785513e44f82c1179605dc5e6862f2893186c79694358ffe50ae1ec9429908e3652a13c89f1792226c5e38bbd0f3a22745df84970e6e05dc08f8759178a331c3178a950c36232c796944aa83f510433b536b917622d439552db80be2eea0bbc89f02ee168c8d6c2c117960f646ca4b099612232a1ecc849179905de44f82c1179605dc40487ff0b360f646ca517585a60c9a584ca8d1a42375a1ecc89f11360b045e58177101220045448bcd07b20c1c17f82ad17762c2402f87d3111222e41404b09913e05dc404936b07b22f4435c82c1179646b45e092db0dbe2a7c5e18d5b286905de44f83d917a2513c35c82c11796232c5468d2111be108c0bb8bc525b6517a0bbc89f07b22f4435c944f11962a3469088df084605dc5e082c1179622745df8b090b962f0c3758d9527a610ac5dd4b09a89e232c5468d21152e291c5498a1d1611413e05c81589613227c1ec8bd10d72236c46f82fd289e2d1c44e8bbf11362f1c583870321fa1c142f28559266e125c64c4177913e0f645e8944f0d722d1c44e8bbf160e17248d68bc511962a4c5468a97143a373c6908d73148e3a348908e7f1b3e1c148b781a902360bf40bb904e87b3513c44f82c1179622745df889b178e50c447b88ed1db62f2439b9175177a4dac404881f28260f645e08b09113e51445e2889d177e1f4447b944f0d72024c7f888cb064e2a4c54b8fa3148e2e048f3870487b3227c44e8bbf07b2504e2e485cb17821bb45e1536b913e0b045e587ff1002166c1848d94a2eb227ca1888f711da3b6c5e4944f0d720b045e5889d177e226c5e38a9b17821bb43788bc31b2a0c242e588011012389276dc7b9289939de45f828687b3513c44f86f1272636545dc844728250b0644f82c107b22f34a15889d113e2efc73b8bc10b920b041ec944f179a23dc44d8bc710161ce44768edb161336547b2844916122eea76dc067113e0b041ec9451178a22745df944f0d722f3447b87e311362f1c2cf85951db62f2454d936b177a1f4444382df24e601e42ba851b0c962e040df91750d5d39de44f82c107b2513c5e688f711362f1c4058739113a2efc37686f1178636542e588531eca23b45dd9393161350445dc43d9913e2f341608cd710a250a21b5c6331e590b0644f889b178e202c3f1889d177e2f441ec836b17820b045e286910d8a515479488310976509a160c89f17a20dac5e08bcd1cee1f441ec889b178e23f42df86450582231c3958733106219f40c886af151a348446e81c508622c221b5ce7706d60f6444f86330c3613546ca4d4991fa352273bc3d9113e2f4444d8bc710161ce444e8bbf177a125c73b8bc910661e743ac8a4b198e336c54a8ce10a4e512c4654e77913e2ef4a248bc5113e2f3447e889b178e22745df849706d639dc5e082c1283e3652a2bcf111b624e5a73bc89f179a1ee41b58e76a893227c5e687b911362f1c44e8bbf177a125c1b5880b0d22232c5498a1d1d2e2f0473bcdc31b293856117828486d7227c5e6889b178e202c39c889d177e38545e2869111962a4c527836b177a125c08f875917921eac7f48b9c86d70dac44f889b178e202c5e8889d177e38545e2869111962a346908a97179a50345e488331cee39fc3198bc0a81b4494a06901a9cef227c5e8889b178e202c44e8bbf1c2a2f1434888cb151a348454a8a6b07b220cc9568ce11cfe5154211852717821afc30d861d17861344339867b0316030c35b93e9008e01dca24436b913e226c5e3880b17a222745df8e15178a1a444658a8d1a422a545358a931d6a0ba41ec8bcd0e722d1c55f8b071062213c3fa8e7f17922f0408f92ad28aa2ef40d686c90c66320c49c861b130212ec7408d7d0f3e0754113911b06d6500a70ac3d9113e2f3444d8bc7101622745df8e7710620c141858311109e2f2470a8bbd283212ec26290011781385644f8bcd11fa0f645e887e311362f1c3e885bf0c8a1cac448867d1c2a0b9435783ed151a2eec6908f109cef227c5e688fd07b22f4444d8bc710161f8c44e8bbf05822f04317861b097639dc5e4883328322ef42df872b0fa2223c44383211c29506624b94189cef12ec44f8bcd11362f1c4058739113a2efc3dc8fe9224a1e3c5ce8bbd0602125c3d58e090eb2169c73b8a5287b3227c5e88bcd113a2efc35c945928ae20cc5e487b90f1e1e34a2694611fd238641839463235a2f0436f8bc30b960f62a31c59f113e1bdc37a84df00be29b46da8bbaa8c3227ca2b8833179251645e687b90f1a167c6ca545f913e46b45e0945d8dca3652a2dc23d0f1d51664189457a89e1ae444f889b28aa2f1aa27c89f113a2efc348944ea8ab3a9435754538b3a3652a04c6332811514644f93b3235a2f02a27cbc50d0e46b45e186df178151363c7878d0b3e0232a25c89f113a2efc33e86870ce62f0aa13c89f2896509c5e4544b979620cc5e68cd717a151261549447913e511621083eca883019c0b281630a8a14fc2a38d9500f229b4155942510020c4481283d785c20fb21b6c1d905310b0644f91ad113a2efc2e48b47157e226c5e3873910160db45508a9f134e356c53388cb1cca19f434c86870d362f0c33985270fee338417b81d907aa) (ReplayFast.packedGroup 6 0xf6495885950b3e23a445588af0f320de48ae904907622f1c5e48b810ed61e845de942b80a2147aa13c17718ea2f3aa09cc6f11554ac61ec88e902ee2f3c8d68d9517720e6418492b1179620044568379178e206c5e652b1a35a2ee40bb8bcf073222b45e683d91b2a111c5dd91ad17720cdc18188e711d21e641bc944d11122f1c5e4880911421cfc9cb8bbf1526504c4d3497792fa25da8d6c4491b290f661ec8bcca2ff087c11181f887b30f6418888511b290f668bf83d91b2945fe0bb8bcf089246b21ecc3d922fe05dc5e791ad98ea2ee28bfc79911d623ec5e28177179e11145dd915d17921e6c3d087a3178e2ef45ce88a10b6a2efc3488d67152628746e788af1b1a0e2c5c0805122fe148c28f8635090e3a5c5e0517f978a12ec26a859917821724746860b0c22031c35d80f51f362f0c0e381910ce545763cc8177179e1e346d184d7173a1eb45de43d982ee45fa1e9c85111d50de60bb8bcf0f321e6ca268bc885831f544484177913e2f341ec87b905822f2c421878f02ee377c5e883d322ba23f45e286c51782370c1bc880925610de644d889f178e22745df8bcd05822f2c1ec884307a605dc6ef8bd122ba23f45e286c5178244945de8497116e187407a86910f721e3c10a88cb1526293c50e89bb0bca224c44b87590f562e746d18bb908620de28aec89f179a0f643dc82c11796210c3c790d1113a2efc44d8bc722ba221c4478809060236546e184d7235a2f045de88cb092e50365498a1d1d2d457644f8bcd07b21ee41608bcb10861e3c8688593284e50348ae8ce2a81b019c44f82c117962f3440e8fd507b21ee4868859302ee120c2a4940d0cee05846ca8e1914d95036033889f179a0b045e58fd510120f643dc90d10b26210c33e86a311962f147b6940d152d509e44f8bcd07b21ee41608bcb21a2164c421878f256320048aec3071b29450e54b8a471d7d352640485a7110d0f4e1ec889f179a1ee41e98bc11b860b045e588430f1e08540bb8ddf17a202346ca8fe927a608f45dd8bb91f3a017c21b8aa111fa18bc4dd88c7071640fa1e9c89f05822f2c5e6889d177e0f6442183d30d2246b45e288fd22ba36521e9c89f05822f2c0bb8bcd1bbe2f441ec87b921a212ec44e8bbf0b92182c6e78aa111be108c46d8a271ab634a44218b47157e226c5e38b0707a64ac21ecc89f05822f2c0bb8bcd1bbe2f445a38abf113a2efc44d8bc7160e2f241ec8bc11a921a443628a9b26fe367c73f9323107e509c5218ae52286245c50885ad102a156ca14cda71195509e44f83d917820b045e58177179a377c5e88d4911362f1c44e8bbf157e2d1c5e4937f1cfe20c46cf84230d8a1a442e48737160e34a46ad89e107a73a5c74688cb119e1244829880907ee0f4c5e187ff177651041f7537f8d221b1454d85c915422a7c5528a1d1b9e356c5238e971d1a182c46588cf15ca12640be84c9102e4dfa6a4c067113e2f340bb82c117962f1447e8d49177a1f4432285bf0e561ccc0c88fd52856221aa0fc06704f6014a6a4c89f178a35246ca889f07b22f045e482c1179605dc5e68ddf17a222745df889b178e211c8d68a9b282e1b3c4048ff3178546b60bb889f05822f2c44e8bbf0d0e512c2a28bc29a93019c44f8bc905822f2c0bb8bcd1bbe2f441ec8bc1113a2efc2e484c51ba223f45a38abf11362f1c58382e91092457436786d91786245c6418935141246b4403880110123f546a486a3283e2eea8d6c067113e2f0c1608bcb179a21245e481771bbe2f441ec8bc1113a2efc2e484c51ba22d1c55f889b178e2c1c15682a1177635244048815102e1ffc494853f02da01e26a4c4c50f3a125c2e48737282e1d648ff869914a60cf419f853512d2242a1ecc89f02ee2f241ec86330c3613546ca80670c66227c5e687d102ee186c26a84d1284e46b41608bcb10922004403881f103a15246a48bbb288200441f94d4980ce227c1608bcb0c662f343e881770c3613542689427235a21244038801103a15247ea82e90c3a377c5e8889b178e1cdc5a38abf113a2efc5838d490cee19f435188cb178a2a4c5468a97143a34845238fc121fa320ca2781cb067a29b40878bb9086e50a2a27d11b2806179419f890c9a93019c44f8177179a0b045e58ddf0c6621244008fd5100e186c26a84d1103a15246a48b81103e0ba430e87d117a22d1c583889b029a030c7819019046e07941098247077a231c1c088fd08464e5c1fe943d178a2a3454c86cb0d9206fc4e1892101120f7c23289a1057a0c726a4c89d113e513c33b8f9f030a51246a4805ea89f1a8c0c8819500be51261e38fe2a85303d444f82c1179605dc5e68ddf17a2226c5e38737168e2afc44e8bbf0152030c33b867d0d46232ca018bc515262a342e689bb1a420de46bb8fc3199946b60bb861d113e0b045e58bcd1bbe226c54491ad1b2a0ab4155830705fe2eec536810f01862ee419b94290ffa222445c88fd289150a644f817711362f1c39b889d177e512c33d94512805509e40481770c66186c26a889f179a1f441608bcb1bbe226ca148801284e2a2446388fd1b2a0ab418382ff17765126140805ea85305dc319861b09aa46b644f91aca84f227c1608bcb101220040bb86330c3613545e687d11172222417f8d9487b3227c5e694271012513ca2488bb116e50a41ec888728b3)))) (q (q (ReplayFast.packedGroup 6 0x8aa92d5130de2005aa91c38928be538ca8d8042aa431034231551fa69a1e4aa8ec797109a213c00c551b89be1e5aa8cc3031119545e00b801b14f154562d18311003144a60dc9128aa27043c3115511a7da0e12a87c84d109e4fb2a86c88f110e0b7c193550b92f224b2a84c54728d9541e1da8f7caa0b137c2708017008d540e11d801910be3422a80c18f038953fe00d801700322a12a7ec3b51aa153ee00b94f98032008a29bc5370b4a15b424254f79ace0f7433e91029ab30ff48148d5913a143fe429885121fd4c4627e93110a0153d6143828505b60ca2a79c85b11e953c61da93d6a9df356c7c954ed8f1e08f476b54eb8f861e42a74c59309c5539e1938f70a9cb08f42248380a9c7217c43093eca9c3015c3268146a9bf40e431154dd86c605040c781c68e4f015c0a381410e4e1932a6dc147028206140e3872711d5536642494d78646222aa6ac5c91d554b5e41d92d6a3f7156c8fd54d39eca23b4976c85127d938e634892ed119e38e445754d19d9e367a71cc6c508a6116c71c8d9ea5db1a443628a8d152e348452388af1b3e115c38252cd8d0e199a8c2c88110ea0b9a4bbc6770ce6058c29f807884931034176846106a24bcc124822912ee07ea3bdc4310ef61d0497642c9881a274c5498aa1260a118c6488e2f05924b340bd91849e1b26ec4d387411e19533e1df83bd00a55336314861aa9970ec41cc8b82a993071439a52ed881a0e3419788dd15422a7c55389af1376356c490837106e638bc64892f306a64c540bf856325d910161f183df067a0cfc2038405194132fe4198cbf1ce1531e57d87371ac9421e3c790870f2553161558018a9871e5c3c787b509c5530643088eca97f21fc39754bd8f6a3b5aa5dc52b195152e62228b7507120eec0894cdd8e7239944058cdca96f0ebc5d3538b859e4e2aa5ac9c51ef552ce15183eca96323b4477830b0b46005aa57c8471092005aa56c7ff100a0c2c42390dea95752ac5d687a318a152ae3cd87a9175d32ae626867f1881019e0338caaa6a7019c9a9401180ce004288ec067223943fe03390fe9043019c410502180ce4082819c0672065407e033901e8033019c00c401780ce005a00dc067003540e60339038904b019c412482b80ce20aa7eac0671fa938460338e1099d3019c674405380ce014a02ac06700a933660338cd880f3019c03c4cad80ce32b2a54c177179e228c62b54a780ce0fb41f782a702c601e2a52c7bb109a528e26b8790a943019c0458017003600640238790a93f212c3b6878d09ae0232a4ec0670d4e1a9403c549b870204c41c4414f925a053c49c53838e724e0aa4cc2e10421525e1dd90a0a92b0e8c917497580ce006c4ba4f5980ce1bbc7ac549180ce52443788016a927202c714549180ce1bc400c903914f9523e476934d071152362188c6aa9171cbc399856f0b8510660338418a913065c20f5487a63e4e5aa42c6910d5d520e03387bf0a3e146c3258052a903186c31186350221437e033801b21bd51fe033879319b21e3aa3ec59d28f719ec68f867328f3062c95f5477817e0442354c0670d521aac03c547591c251ce75b8f16a8e31a9433c546f98ae36345c8546d900a1ffc18582b0a8d7019c00c8017003628caa34c3090561519e10f87a50f0151962cc84830a91518e0108543056551863e0878ea8bf043c1c4545d84024092a29c09309c6514600f8112a89f218447a544b8f621e3aa20c687119550fe39c8e6510161abc41d875b1cda06041658915125628e464186cb0daa1a72a13c16307e54ebe3cd8bc8a6df1f545e6515d8dca4f024f3c83317950f563ea936e86f32f3403383d506220de45e08177179e22ac3cc88af19b236542d18dc30c362f243d08bbd0c6a1eb21eac3d506f22f040bb8bcf115622bc4f38bc90f421e8c5de8b9d0f5a0e2c31a805107322ee46e9c10d27aa05224f3c177179e22ac3cc9427115d0f561bc8bc102ee2f3c4558799115e0f544f394271791279e0bb8bcf115622bc1bc8bc107aa2f343cc8e750f421e8c5e38bbd173a16fc316915d0ed6149402887ad87622e021eac067179a05dc5e7831128ba0f545e487a1177a18b49d743d586220f521bcc7ad06f22f241888bcd07ab21346ca43798f5a20c40bb8bcf06f22f444558423168e2afc73a87a1178e22845df85c911ba2a8454f8d5b14ce0f543488dd317890f5675a8a1d1196179c2f288cf0ac20b3c0be8929125a01944c789e714e2127440c874521e211b423787f90f0a0f549274dd391422efc188867d0d0e2f0ca1f94530ce51eb60338177179e0de45e888af1156108c5e687ad1012374c5e48e75178e228440d8825177e2f2c2e492ad10661cfc5508a9f134e356c53388cb119a1fcc3fa867d0d0e149c1ea8bc324c62eea6e9c7992881365e2e48dd28f5b05dc5e7837917a222ac4578bcd0f32108c8ae85a70f5a2f143629441179239d45e388a1177e1a443818d971b3d51060bb8bcf284f509c6d19048a84f05dc958d2b1179d1eb63cc85bf177a1e843d68bc9173a368c958c399177145760338177179e0de4457838b11561e64443888b073241241d88bb9064a2e046d18bc91cea1e845e38bbd00a224043238525095a1dbc03c828503860dfc0a4437982ee2f3c1ec88e911ce4ac42ca837911561e644438bcc86f3509c5dc8177179e) (ReplayFast.packedGroup 6 0x792adfd5e32a2a0c3418495fb03ca079c00e82771ea24fa4adf8423090e1e64aa9816700e6229410987d50d7257e463555ff949e1d72afdc021003a12cc03a95faabfb424c8f755fb82ce554aafcc8df15422a7c5278d5b1ffa1d844668bf508062f1aaeec7bd114a084aadfd5e304ee0f6418183112a2a008400e8423090e1e647a895530ce605340b38187030a239c3768075022e12cc28a85170a0e14440a19023111a229444e83792b0e3d6cabc8a4d138a5772a8ac2772b7e54543b495f7803257d618695f385520792af6c44700315456adf82770042108c2438799083a12d49b085070ce6545400c84470886408caf687d70fa257c635c958718d657ac46f8aa1149e3ff43ac55ed8032111caf655efa99622b2af6d3610846579aaf5cbad18a2314c5ef92ad1d6e3cf2af4cc5d255a318aaf3c7992bbd56fe3b295beabcb22cc63455e386220c2440055e1938a354aaefc8ab2bb756cc63655a7ab0e1ae43cc95a70eba292c69088df176e414463655a7ab4e3162aeaca4b1a42237c4568c6c87b3112400c427784ee0f64ae0c093089d061e0c38166a4f7017c5fd4b799a424ab21ecd5c104ee024c00e84870dde325c339927b0a7216642ce8591029a059c0398187030a575428a8517095e1cb4452889d07b223ac5bc95db120957767fe8d530eb22fd2aedc2b508461e643ea8213089607941bf8dbb2bb62744ad48bb517fa31345cc83a12051576e52689c52b762fd4aecc3311aa52de63cc87bb0f863a2c5bc55d79ffa181c5d090d917e92de66318bfb18aa2ecc5f2880b08062de2aeac0210eca12caae0c7652b81574eae68c208293051c0a4818d01e1574639f877eab9f311c5fb8bc923322e4aae6cbfb179a312c8c18b96ab973084ae4c5c91861571e60f873f183957165f785c917d9570e3ac88cb2b03560460d55c184ee56fe20e801d004212dcad1c07502ce19e213bc7652b46227413b55bd949e3ad4ada95bbab0e56aaadacc531856314460484c51d0156ae3ae8f0f179607d45d84277ab4656d42cd879904ee56acacf86b90846237c5508a4f0f32121c9b095b991564026632900918ad56d613b95a32b5600843cc86730a72151425987bb0faa56d2adbcc6d176e316485b8bd0ab6b121c452959f084656a4ad9cc6518ae317c9568db31e1d56c682288acab4f561cad388ab22db45b463255af98a620cc62855aba4f6058c04980210f3211143778c95192e14e42cc85910966145428b87bb0faa186cac382432b5656b647d872aab5700742228117004212cc1f58423090e071c45285ff07b207946dd81e72af2565c526875d18ae2eb48228d42ab4709dc01095a30fa21f1425a55a38eca568aad4d0491165568e13b8021090e1e6420e84b50f76568aad3c8dd1542293c3ae95a59156315aad1d361084619cc35c86ef2b3a567aad0c8ab18c9567e4558c6cab3b237c5508a4f115631947878c56ab370c9caccc9011119565e4558c5eab2b087c65f542f9ffa31ac62e8c6318aa30c484a942eab07560c6155593988e1b14616559198d630c43628c4aab1f31ac62e8cbf18c556263059095a12a3172ac3cf5718a61cfc6285577aaee30d213bc76504ed55de6279357184909de13b802124f6562429c86710b2212cc28a95872aee1caaac3c27724f656242cc8671004214e425985150c36151421184870f323ff46358c3118961b14ac3558d98661b14626558b9766315463490b71799562613b848726c219cc21186b90f323ff4ac3cc6b18c6315439c88df1b661d62ac2c6911895560e3628c44ab031a44622557f8f32427a13bc277113609dc44e86ef2afb107433942778eca09dc1f3927a84ef09dc37786730b3a23aaabdcffd04f955e64dc88ab17ce2e6404b8c3284fb356c64842778dde1114010801d120a19cc29c85990b221074259927b0c72186c45285ff0a2e0fac0b1872d022e01e40e28147079609f413b82e6aaef22d447f55758eca12daab9c56d096155c61c58393070a4b4aab7c16303260fcaab6cccd06e155ae03c853f203d55a6400881d1faa559e20c9426aacb0c3422855638186045aab0c73923fd557e3438c3a89f713142e484fb13f626a212cc1f507420962aaeca6714b1556e10e9559906e1dfaaabc6e52a2f0064a8b5555821a188a9f1ccf5228217b49f185e4814b289c4dc80a4aaa749ec7a88678aaa3211c42493ecaa9f223444382ff05a61f24193554d9d2e17942e58c269c2b07fc70a4df78b7e37daaa5c33f1349552642a88f4aa8f031c0a5554390aa3662737c1bd037e39baa91c307100d540e3db878ea103054c84054eb89b253aa965c41d0a3d40e608483ce91c71e2c378903911ce238c96594df847a0e24a918619204540e63c586f12072043c00b8449291d40e63c586f1207223b42248d8ea0731e2c430884b2072540c011478b8f16537caa1478b803a544c3c584492a091e2ea8988f50f16517aa6fd4df11ea538c7bc95290c45537e22488e52a0654146c7809129be55161bf8796aa87367447788eb2a66112442595032a83005c011553f8806181ca9ed20b07b954ee08686310c4235d4a9cccd911d554de31393c0aa6b08c41c455338892006aa98c231070d54be3e194a2a9bf006c26d94dea947217ca51552d8b3e23d21b7c84b06dd54ae2a387feaa53137c02355278036)) (q (ReplayFast.packedGroup 6 0x23a437686ef0dc6006ca9986b70606045c0ca8191111a050c7fe8cb511962a4c9098ef1943a3a5c6184cb5abde31a213bc7652cbe3bc497096592ca232d413b87992cba128493e9654acbb475cb2e566197ca2ecc9858bccacb74c2c6eb52e19de232d413b9391199225dc33982a723ae4b84400808f01221e64b2d88ab12e94b8613b8cb51de233244bb82a727224b84400565f9de232d420e965d900a0fac33c565b8fa21efc4354ef18eca3bc2b0cc0172ca93fd67fa80169de35964227965904ee32d4b0c8c97011a005c9f688a5113a0de44ba95711de15966af18cb4ac331074b2b9619203a19cab0cc41d2c31595e18887fe996b1d9465a5655915629f2b29ceb7255958f6664963d0ce5594600b859b26e5092698a8248ac6731b4b1988acac9f56e4635564d866254fab25c6230c3618dc781564990d2363a258c567090212c2b03c61d2c0e186a8decbd9237a2e9ab23cbfd179e0cc41ee564598da31946088c3318be4ab426296439d6e3a02b20cc2317fa31946198c5f179e0cc42e4963f8e7e419c956560382860df40a555b9979a34545fd557b80be2ffa804c093089532d6abd8cb504ee554c0b2963d0ce61ae41f3816307d6108c24387992b7258fc228874b2aca0c0c047847f0942129403c82e720121e5cb2087dd040a580ab20c7d32c8157feaff8aa0a0131ae43cc95df2c861f841028bcd2c364022b21c7bd2c83229410747d9920222343ec563f8f32111c64a801b14ee28f439c880b0eb2331c54a8c91114a3652adcc445113a1ae421184872b7158f67a88481012158ee3e0942eac734ff45dd56378c4a585ab1ac8a500bd279e4f38bc8a873315c6328c111866317c4059438ac672fa41c98bd0ac6313147a5562d901654fab13c6eb0036005c80c55b9ab3e237c5508a4f2b71585e30e861b27da581e0878d0389b6011a65ad6172af609dc211844f089a0c441868cb50d7258b468186df012641ac24387990f2e561c4529606a0d7141cb154d0381261bdc83596270a0e1284681810f011d41ae44e95530f2e141c835562daaf62274abd9617089e0c441818cb5012658b436f86b9061a121cb189632ac5f1c54b1756338f32108caed9009114a0e941bc56318f7658ac3cb562f8e2e2232b16d61f111a227448055fdabfa404265ac093196958ae23f84e2a0d7053424387990fb21f843cb847f008e030c1c294fd07163ff45fd9629198e41ac3ac9005112a54fc5e55629952a4e5ab11cf0f18c9585eabd82770846121c3cc9553029a585c37788e911ce1b8cb0f96230036005ca358a77147a202c39c87591496270c4528379006a354ab11c423060611244469622ac4f22743ec5623829a22945e68f5b17f63ff4a9f561f8a2215b42e05617aaf6554c13b86731ea2159c2ce84810b22024c2cc84b301220ae428a85170186058403c88a5113a23acb0f844b030e3d0c39681c529b60decb0b561f91021f54107841b05cd575e10782e6ab4f0e84018557da0323d9aabdd5a704ee588cabd52d98f824b62abdd5d72c3e55f435c842302ee55ec6358a9f11bd589633c8165117a010c9b1562384ee569cb0f841d2c121f443e984b50972006c03b86730b4622d4193888cac3f575c20e84230f32587c33996152c43006caa0561f890e1e64abe86b92c2a006c00b8975096a1f5480483af21bd575e20e8799192a006c00b84b5115649f44ba55a7abae107413b842306220c3422383090606110c33c867302ca0f9c0b195a7011d586e1d2838d17cd57c64dd88ad1cb62f9aad3d6092a2a121c3cc961b093e01e417381e72b4e427c3df87d72be1569e3e887bb0faa569ab0dc6b90f32575484f8797113e580aaeac6b90f32223445a89010dbe1c5c38e90092baa1ef4aef55d58716015c6878b38a01357544569008abaf575c227841d2c3558763eb927aac373254b0cc6790036005c58c84b6ac2b1ae4370959f11be2a7c6ad88ab1846315c63294851899584e02f95e791562ff2aebc41d0cf219ccb0995d6830f03040c355d7883a19e433996152c161ae418683110846121c3cc95e70fae31ac46f8aa1153e293c6ad95d702ed585e1dd87970fb5579ea8a8423090e1e5caf35615ac16108c22486ed2afe1efcac3814d2b9605dc5fd8f5b1aa6272444c5613ac16145c28a8303061a0c44b048487111a1eec3e887990846239caed844d12021b7c38e88ad07160e140618113030e052ab08d5872c1a237c5508a9f149e356c7fe95c2ac1f3ff4466527b913e49eab06cc59184a304c630900f023e313ab05c4b50972007c58c56098a2215b425c55bf8ada2232acec07500ee107aa8ac50708fe12d213bc277003256fcace95e32a2956763b495f4aa2b545444e959cac07561c3cc96030fa6581e7fe8c6b11be2a8454f8a4f1ab61d644669605881a2f1ab01d5dd11be57ac5508a4f2b75577662c8bd117d22edc630900f065e0e3c2068a8aab3b56fc13b8f510ce600642218447084657743cc959cac030e64456559d890e576c35c959d2bf331d45f455ddab7e09dca8a8019088e3d4433986b90886108c3cc95f503ce57743e188a52b6257e2aeed5bf04ee545400c95f5088e3d4433986b90622008421184b300ee57743f08c6b03fe237c5e693bb2bf709f454f55f998ae31b463288df1b664e0aadfc27700320c2404695bf0ed2) (q (ReplayFast.packedGroup 6 0x2af428887bb0e3a20c442494af108e4d34aa895170032437c76e8a3d0712567652d92d28e3b1ffc40085450a7e1074a6288a50bfe106cace808f05fe0a8444680791202058433b871d033140e61c483812072010ab11c1870cf12af68eb8abd0fbd51c6b519470ab3b005c86f89751b2a526e85b8a3ca8e351c413b826b2b3a145428396890a225a943ea8517108a1e643ff932f083a19c445285ff08360f2ca4d8d0f03320454ab580c521da588c536549b879606c40e4814701ea56c45fe8bb517ce2f3c21283951caa57c44e9547184ee09aca38959d0a2a1444b5287d5192e211499788ed1eaa200420e8671114a17fc20d949b2ad643b41508b1d2d55526e03981991e66526c0e45623946e28f485b8a7cab3b09ac42291d70ffd503e7ad940ea8e31eec56691d71ea941166178c492c5a367a6d9c3830702010c11b93ec9a0b10dc5eb426b84d61e64b5a94711b661eec3ea8487204e1ae48228c5718ca317c78788331a09411682288ad114a4122822d6590dc23d4425b867900ee01d40b38187003a0834ace88ad07160d8c8244db384d65ad4a38965904ee121c3cc84b3096a01d4b598db30f7a588cacf4db38d721e64b60904517fa315c6328be710163e746d99004a08b22b44529044ad8331b45db8be9073a22c2b59c6e11ea25acc3ef8679257e54d4b5456b38cf24afcb549613847a0e22a38d6b504d609dc3cc94710a2a141c28887d52c26382c25b841d0cf201d403b92bf0c3e1bdc04985a32b3551c6243879923ae12cc25a959f00ea51c495f96b30f7a50e437596a92a6a588e4559622ad7f0e64b0d8bb8a87322aca1c56bd98b2319c8068c810d5d5ad6b5a96590ce619dcb588f510ace164420e85150faa024c9a2872d114a061420d807902ce007410782b923095aee5fe8c5718ca30445da8bcf0e72202c70f56b98c4a361ab5bc42b17e95ad6b5893d90faa09acb59c7992c272294b0956b1a3ae12cc2b98672ad5f367c9568c48ac5b10ac5fc562397fa2f9c21b95da84d709ac28a85112d4a588c28396890faa145c13b962cad53005c0b356a58dc623ec39596598d3e382ab16d6590f324cbc3778f512d5217e42ee9553029a061cab188a50796051cb52962cad53121c70584b7114e5aa433c807500ee56741c5818702ce0d8c00e820cab43293c78795a0ad5b022cb55d3ed0711588e13b96590f3209ac3ea96ab090e5694ad095bb1016588ab55c487114a382c25b841d0cf201d40b392bf003a4d8c1c596a9ad525a1cad256a991663192b43c80b1e1e588e66396292bcd09ae13b9659090e1e648eb84b3096a1f7c03a80770ae651c42ee8c950ce605340c38167257e1b8c00e8017056e214c191831304d609b411888a5038e0504b169687149e22acb11914cad0f274c54995992c365a1c5fe8bf51a822fdab16c8ab17fa45346328bcf066258b2b2cc7990f761ef442591d7096612d402b88ed1f0a23d403a807728e2177444088fb038e1bbc0a68167003a005c15b8313042a08f445283cb0bea343cb2c96a596725a944d795b117fa45345da8b05179d5a964e98a932b32579cb43c607084a40aab2fd665119e1abc7b75659967259644dd95b117fa40fc5f35659938e274cacc95d92bcd56669fc8bc484ef1d9413b4cb598ba20cc631427784ee17e465a96872cb21204acc82770ae619f4243879909721f443eb87bf2d4a597ab53c6e10b495a9601084472d2e0cac33d818b07d60f9c03c82e7113e083ab51c5730bf212dab50c7c50fa212caaccc7652b315a7e184830305cd4c0e2219302acb3120440295e318fe0facb2c867aab335664abf569dab0e5a62b4dc759198e2a543578c62ad333ff493e87592b495a5e22396958dde006aaccd5990bf209dab49cbdf07262f1aaefc2a71009566613b857309721eec65a9687090211fcb0496930846121c3cc95990cf60fac65295deac2b169400d5599996a5a1c240847f2c125a4c13b84872b32578c63f88470035566621187992c2a566400d5693888e006c37788510b495a1e13b85f92d0d5a463e487d509655a3e61786c5189143d687a8c2aad1b0064b1355398dda54e4b44568b81fa3b4ab44c6ed0c355a1e13b96858eca382ab41d5e3054e5a0640088050a8a21aab3fc3eb0cf532d63b28cb4acfb19ac3ff85a310d559ee73f8beea4170ff49058ea2acf32ff47518bceacef0e746a152e1803e151c9705675989e30945e89293173559ce3518078acdb307cb368c24ace32f447168bb6acdf2a3469088ab11ba31b2b36d2ad183959ae18888eaacd307940475667979a3a8c5fd56598b46006a65accb504ee596433596570bf2382c010901d0035596613b85f92cb1482e90583daaccb359c5fa51db937622b45fe8bb518be476c5f34cb584ee17e465a551986225462b31c8ab1eb12a3e7fe8a8eacbb172473d527d94a634cc4558c231d2e30ca65ac2770ae612e428b85151c165824a8a841d0cfa108c2438799196a5974b31801b2c2a1f443df8ffd24f9598e33e87992b321f443df965f9ffa108c93e559986060c4404986b90cfa108cacc86f70e2222347fe88cb22e631aaaccc303061a0c4433e84230f321b7c3cb927d2b323ff2b2ec2772cb31074705801f25c34f8433d527dab0e232c5498a8d149e348480687592b5e237265ac01f27c219f43cc867b11ce) (ReplayFast.packedGroup 6 0x50e4acf579f8eca09cc24387992f3b0fdcbcdc8ab2f215e6662c977718cd56863b2820d04d656dc86b867902c609ccbc78277090e1e643ef979907da3e6455582a32be601e437084ab2b4a56844558a9318ca3134a428c22af33121cbb8c3f72ee256a4bbb8c64ab6f55fc1398de70eca08343cc96b10ce61f5429395b72b522f3c6328c5718be20cc66f57978b924222bcaca93151a293c690900d2f2732d446d4de7af1e1d9413582772afe379c3ea91d7192a006442982a904560c8c1894de7aafe09acbc7876504e6083413b87992f265c240b184872cc6214c15483ed07ee108403b8321096e0c4c2ee82371bce5ddcad8914caf2709dcb594e919d2230cabc8cc652eee315abc7c26b041a09dc3cc963d21ae2af69b98a7d14da2af4456578d8d721bacb92959eaf1719cc33b856702c601e2bc4d0d720d74dcc0114abd808601141c58393070e2a02139c26b04e63fb456a8765157a00648354abd8f761ef455e506b84e609ac56a906b2d0b5944011506b9992008a139c76504d609cc3dd96b123ae1e6410687bd26e641acb7084b300ee084cbc186e1109a024c2b696849bcf31945e58de717c55e16bc288ab17cd5e164558c33179e2ed4608914d17320cbc0fa838f009203f405056e194fa29b47168a36a0d71eec8eb93730f32325442586ed20d65b84b3142738eca09ac10682772aa60594bc280232b161f0cb5886b9045e1e64acf978700325e0c154827307da0c4c1fb88311d495e1e2cf85a30f2d3a96752960eaf0b5acc37686ef20d6008c00c88612dc55e0eaf9823900315e0615181e4aeff0cbc5f2577d91de23b4377902510cd09961328312aef7023c0489648aef310c45f0576994ce1fd2badc2af07e90836452820cabd72f7c21895eaad0b566c3f0420dad0a083428a87650969083644f820cacab561c7fe8c550eb2331c54a960e86c31a4460f420d8eca12d410687bb2afd08363b2826b096a09dcbad9373090e1e64106957f0faa59549b083612ed219cc375801905520fb41fb97712eea5dde7878c811cc95dd66328df117615dc662b8df117595da624393732caa4d84ac3959f2b4a49f401588ab2b2e2ddc6118c3318ca3134bb2c83326fe39faa8ac0192be64094180888ca9bb006411b95f286c31d9413b826b2eb61e642439373041a12d4b2a93612b0e145ca8a8c952d12006415483ed24fa079c1b0527dab4a1d74455927d18461a446264361ab4a0fdc00c95f3046e045c1b0835d29ba5d94ad08a931cc95d96af78c64841b1d9425b807704d612d413b975b26e6121c3cc97650faa5da4bb8958703ce08340f083ed07ee56943ae8cc7152a3994bb9cc6520a22ec2bb8c799090e09acbad93730eca5d9425a87d52c125da4ad693730f32409c33986e12caa0064af982372edb22acbb65433985a2e9c617943317b15dbe60e8ba5183e50cc5eb576dab665dae2188be6aed34d84b2a576584d65d6c3b295152c124dcc3ed976300464d840ff86b12d4e5d92bb3d48d17c95d96af9822b29f55d8e3718672abe757cc00c55ad8dc656b2bb0c8452ad55d7e9b080912ebb1ffcb6c886aaeb71d9420e573d81261bdab9cd739200d09ae135889d2e795d3eba79759847a0e02b9ed75904d61d9425a87d70fa25cf2bacc89f04d55d5e550975598ba3ad46318e81212a30c2528d30b14a15ce6b9c8a9eae7b5cf4b275753830e554a774d6d9267a3ba2ba8c40323755d3e46183bf29915d363d987bf2e97227425a573d84d62274b9e574998a22ebc57d8bc8ae8f32043ac57459ed65d0e8df8d66ae7b09dc13584870eca12d4a8a85150fa25a24b9e9741913e3bc661097331de22a4ab9fd6db18395cf67e7973bab0a30827e7c8f91f9d09ae3b2826aae73356cb9757379ce23192a1dd43b1acd5cd66b38db11e213dae10f8f6aae67233c1fe8e2f17755cc61fe840d17755cbe6b38bfaae5b1b7c339572b81fa422ab94c38102560e22b93c42b17d55c96acb88ab18ca30446118c3310661cfc9bb572191be5c84b16572381164fb41c3572190665c5ab8fc38b070d5c760618042a227444c5ff571b97e65c663488becae2f10ac5fb5715ab1a31b288ad115184959ee788967b17e54cf62a2933cae275314b345711a98a079299dc54526755c3e1d28bd0ae1b51ac8089516ae1715143708672acd320049a6966910d55c2633b86790dde3d42b83c1a502b55c1602a83cd04fd5c0e6168e9b17255c066188b9717ca425472f51578e82455ab7fc3e107ba0bd414c56fd97de5bb475156fb802e0584b6956f987960502b7bcbd51c762f82b7ac23707115bce19b8eaaade3307460a8e3b18015bbe0398161011e0ac2b76cc290d223052b75d50b03f15ba62128be4adcf10945eb56e5866e2f9ab71cd8f2dc3408c58a56df8b923a6ab6ec0bf00853a467488b98adb71a4462356d98ffe0c2c40256d7860e1e5ab6ac39307562e0ab69d6c700f15b465f28f9d17f55b3e150808f04560792b66c511011d5b2e0fe81e4ad93071c6dd56c790ba5b16150880084d709acabf56adad5a5b0e11896c187020e241dd8e44ad6b21841198796ad6723d4a388672ad57181c5e256a58b9247faac7c2152b1d51c62ce8f50a8db10c45e9471d88060f82288d4c5100109aeb51826b0a225a4403a80770ace19e40b3801d28d91446a38826b04ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a84a22ca4f18aa50bea179005179550be80290d9176100c66068bb1185e2f2c60f803117292af61068481157a12943e887c5003e58f4ad184b8957b12943e287d12c7a12e403b820d0902589433c8163288e09dca1786eb003622d444f8abd288950be3e986f7012622d4a17563d913a1292b12c6ef169a006aa23c20d094a511c24087d10f8a2274b05d60b0cf1587e1978a8aa88f0834370801b094a23f4240867902c62af413b87c50fa2227425c8077288d3a9646d88331d4912961068481094a19caa5fd4bf0e5956fe1e78382894b083424087cb094a1d94adf55d5ad0e5dd2adfc4870f323bdc5fe8c6518ae202cb148cc7200956de2128bf4ab1f2ffc1fe9798a67b5c8446d527d856648fe183830b0f2d12a65df81f51749129e5e58c1f189248fc5ca44a58f32427c10684810cf2058c3e584a70dda1b8c377801b0eca11fc13b84870f32214c0e384a90f7a1e5c10a8307047a1294ad283ed07ee5dd44558c23186631347328da726ad1da62068eb2894b1eec3de80570f32177425283ed08320f2c2ff85f502965e12254c765090e1e64ac384a924fa079c99e849f2b4a22ac6328c5f1822308c3b48c4ca67b01e414f832105ce106445344a98eca214c2438799094212943ef8079063e5e742544fe186020b9a253c799094e427a38ad76711bd129e10684810f9619e413b84870f321c5443f88711102129c3d887bb0f7a3f841f48901204e1b8400d8313047a5754a59976a9fc3129c3de87bb0f622204438816308fe008413b87991fc20fb4ac780772dae0aca8f4cdd717bd3f8699e8021041e1ae423584870caa01e415d82e705160a7c00d857b0dc222ac5778b77179e319462b8c11176a3134405873921b2292c5298a4f19b6291c8f487f721463f82253c163090e1e6425383f70eca5e6aacac2310625129e13b87992b3e0fb414584a72b0e121c3cc8ef718ca317c62b8f0f101620cc5258cdb0fe9563e45284b8a50310344f34ec78b9238ea3b4c80b023d12a614f826505cd129e3cc8769094612a4253978d00f2006c14f91848e2b083424087cb0cf2058c23f82771d8e1ef438a92810832105c2b6942f109e22341808796a96722b4a56c39918e550be00d83271e954a061f69281157b0bfc55e528180424a0415947159d8e1ef410684810cf21d940b18277295a3fdc763820d09021e6433c81630eca1eec3de8277295a50bc00d884f07d2015c03c84b905ba177444683132c3e1c5410a823d0dbe558c1e585ff028e5e12a17cf4b05ba50baa56c021041e50bc9408321157a0b9a940d4b300353b1e10684810cf21f2c3b2816304ee4a04763849f00f210641f6829f05a63d2c00d4ec784ee121c3cc87df295a3b1c00d5281841a120433c87cb0eca058c13b84870f324a0424f87d500f25dc4010820f2966006c14f832105cd52ce7a582d307d94a0610684810cf21f2c3b284870f325e7494054adaf1a3d2c252832500f14a063b287df02c609dc940942f80f24cf625288a6a5030c947a5801b20d70a7c1f64f4b8b2a168c4464ec786462af4bce83ec9d4b375c5f14abd853e0c2cadf807894f356a446d8c651822317c6198aa10e7e3ad46e047cba67a159eb6c801a84e72f346188c212e762f949408b96841b09cc10686730eca52b2106c26b0f96159c139820d04ee29e455e86ef00322d343b2974d116a5df444e82e1096a1f5c1094b4d91ee3d9255ec26b04e61f2c2b390d70cf209dc1fb8a792e9a0fa435c84870f323b1c55e9799196a3a9255ec6b90f321da43d9958f03c929e686b9373090e29dc53c86ed157929e686b86b914f25e223e5c56704e609ac13b87cb2c7a52ccbc547cb890e435c9b987cb0dde1bb45a693df00312d3653b8abd950a008c3cc87c50fa21ee447b8a3d14e62924476880b098a20c47a547cba1ae19e40b186b9090e1e645a697891f320fb415182a900f200642cf85a30dd61b843cb87cb1ffa50bc25597952e76232a3e5c7990f9631ac65a975711b529e63dc87d326e61e6453b8a79149228dcb1295951501159e139826b04ee2af48358cc90ce625dc1708567116a23ba2b3c5672d42151413595b72f065c4aadbc5672d42008a835cec704ee09acab5906b0eca09cca56c89d08393b1e1398b4d8f8a1f44ba54abd84d609dc55e978f0ce52af655e827704d63e1c5a6906a957b09dc1358f871579379e47b8cb6957b09cc3e2826b0fa2475c9b98a3d0fa628dc3dc8a49090e083453681f522a2292c6908091011e5ac435c96a100ee01d476342739bce09ac13b8273157a5a1455e827704d6379c139956b20d609dc1358b4d04e52af61358de7157a52b4b4885672b6d52b655e827704d6379c139956b041a1e64a56556ba6c219c4bad54adab6e19c41fa82ad2ca25b8255ecde704d6083413b87991f0e52b4b48856715793b1ebb0956b1d8e545aa56cde704d6083413b8799295a5e3e2b394a6ad0b56dc338975b07ea0ab4b4254ada6e652b453e8e2d14d956de33c83e9100940960b2821b2ca109ce6f3827304d609dc33989770ace151415390252d220fb41538cc905c259a49aa94f8a04b08346f3826b12ee0a9c339854504ee1e641f68cc905c25b8481990250031568642288f4a87308ac1894de784d656dcabf82731bce5e3c3b28277090e1e64ad087d52f3e0fb415480190dd6) (ReplayFast.packedGroup 6 0x29463cc87c90f8e2a3c52888a32b3e565cad48c652e2a20cc53c4a51951e1f1c3e48799262e19cc79688a30c46186c329810d2c6656a462f8bb518ca2f3c5f3883314a14c5e54787c90f32228cacf867d120258f498b84232b52317c6328bcf106659bc71753179ff20fbc1f6818b0d6e01dc2b7954f06160acc7cc9316ac7b19f4ad48c5f176a31945f396871e79569633d856908322df61f783f306120aca55ec90f13252a3e3e387c9151e228c3cc96252b4a2bbc59b8b7718be308c6088c65179e591461985c9086a10cc55e84c5152637447648b7d192158963cc959eab4b1e64ad450c596de2cbc57382c8951f228c54786770f8e5cb47968cc90f921d243cc86230c3603d431883cf02221d9c862821507020fac22181e527da150402150c5ab52317c6118bb5182252a46368c6517320e84738804901aa4312940c2e1084129265408a4914fa59dc51b4a8f8f321f243e3867d0e922a3c4519655157a2a4cad48ccb9c5e52a255ecccb2b52317c2628c10951f228c3cc87c90f8e1a8435180790cfa2af425d8f2d19962a4c55088cf2502108c5478e2f17a14a0681384bb19962a4c7d388cea04f19ec0b282a3053e011c26d801a99973ad4ad4827718d92af635086a300f21f2410687990c36188c390871f0c622af4a8c845127da043c1bf87672f0232240214abd879e19f492981650cde3c0c1c08215090a010c7cc83f7119e2a4c75a95a92c7a565a547d28111b909de62f8e8118c90836106857304d609dc2fc8cca84ef08342fc827691071f0cac54515ab0647a213bc765041a15cc135879909721eec84f426b84ee2af410685730eca12dc00f841d04d64f6433d86a302cd09de55e820d0ae61d9413b8a8f083a09ac33e84870f324f6435180792bbe3ff4ac3962484ef2af43b2820d0ae612dc00f841d04d64f6433d86a302ce09dc1068573157a1d9425b826b27b2442428a96890d4601e420e867d090e1e64aef969d2b4a23ec479801a8a2b08342b98abd0eca12dc13593d90d46107433d801f02ce08342b98abd0eca09ac9ec86a300f2107433e84870f32577cac396bd2d322af410685730eca12e43ea841d096e09ac9ec86a300f2577c01085152c12442413b84870f32409cb84841907da0b542b3888310e21ccc0e2976d076e0e02b84c8ab2df35e44b70c40d179d5af61068573157a1d9413584b90a2a442430d45678ace0902b50c42b22255a6e02b96f8ad232e9c6168c2f17b2087cae856899aea1c84b44568794b2356cad48e2f179d5a165d2821f17ad58567178bca9107220cb0a8fd9003559566199049115a30ca3c1d5d10f061314606563dae6e31b2b0ac5b72d4d220e44183212c295896b4d8c54ac3b1cdc6e055d5aaf65ccc6d8967aab4b2144478887f0b4949ee02380430c41332e3d987bf09712a3e3e287d1097109ae135820d0cda15cc13b95a5151e1b7c37695d52c3a1f5c93d8ccb0d6d5876aea820d0ae61d9425c4a8f951e09dc1358fcf2b4a083433685730cfa121caea86b7032e0fbcba04a8fab4a09ac106857304ee1d94547973d2baa12dc25c86b700421f5c3df80732cfa0acc7e5927aabab22741354a8f8eca5694135820d0cd61ae42b9867d090e1e64b2c869f0fba12e4b6c87bf2d7a5e4c5478a9eab4b09ac10685730f8a1f44b0e533b97d62e8c6058f6b17a93f86a1d8bf28acf0c1c7f0426b8f32427c1068573157a09ac35b81970ace19b413b84870f321d9425c87bb0faa56941f795d484d71e6484f820d0ae61a8c03c870f0e2209ac3ee85670cfa121c3cc8321111a20c43b2933b0dc61ae4b5e88db153e582e6ad965ea67708342b986a3267601e2abacbcf17fa100cbc8533b8cda09dc9294ef1a49a2a4a2b3c26b041a19ac99d8566957b17e4106426b841a09dc13585732aea1f3633692532939129615183f4841b08342408673157a083424087cb094a007c13b84870f321f34b058fcf0dda1d94b1284a10fae1efc44f95871ffa31543ac8a55136a3bc4b8d95852e922e940378bbeac4b5c240b380752c3b227425c560b8f9a2af41068481094a2274b1287652c3a582ab12c89d0902007c3b296092c16145433c8167030a22d439a5611ab0e5892a23c6eb00351f76370801a8f9b0834240867902c62af43e584a504ee121c3cc87cd0dde1bb400d889d0eca1f740bb96ad17ca0cbc7fe94468fbb1d9424387992caa1f74ab0c8b529811f363e6820d090219e40b18abd0d721f2c2528277090e1e64ab0889d0eca58f43eb87c12c220ef49eb5611aece5842b1ec0930dee071c23f801f090e1e64b1e9655893e1efc03c9655053e3e9ab1ec4b900ae01dc45d88bd113e187c078842102960fb4088963b860e0e02ab0c4870f32006c37587652ac21f5cb1d55618d72120400d85a30dd619e40b1889d038e008400f9561117622f444f8383070203c4089824102961efc02b55c397ba1a445eb436186c23122a22d4451525558623f802125b231ac24387992f262a8454f8a4f1ab655847fe95872b8555863cc84a32ea9511e63195cb2ac231523e6c20d09021f2c13b84a51f9e1b7c55e86b9090e1e6444e94470fae1f343e08ffd2b0e31acbc98aa12c4b293c75a87592b69511e24086e100363f3c33c81630d72121c3cc87652c1222ec44f944718d65e4cba78714ab471c5463554479ffa)) (q (ReplayFast.packedGroup 6 0x270c401828b07bd5f4e9b0816514f9484635c97cb1846083439b8b77166e2bbc3cc9211189a5c5434886c90d965cdcbe897d52fa62ff46b38a93153226ec4908f6b23de2f9c8ee8b98afa75eacbe98f30afab5f2c5508a9f1d6a356cbd697aeafa72ddc59b8aef106220fc641892b02da01e435b90ed199229f2be8c8152f3e5f3e6408068a4231ae4be587e316ee2cdc577879912ea2ff421583fd2f921a6c34c892b2f9a2a8454f89bb1d6a3dacbd68be706da5e3c90857cd87fa10ac35c87e316ee2cdc5778d7711ba20fc1b68c8313721b647b58c332f1e2f9abe5d0b519022b221b6ca4d138a42d4498892b132e320c0d383df06da0f72be4cbfd07fa1ae43f1873716ee2cdc57787990caa233cb9a8a93151a163c41f8a4f13765e7c7b58be72f1e30cc36c85c919062694500833f067a14d448591a5092225aa4bac4192f92332433985452c6625d2be4d673054e32949c283f314fa19bc9b057c7a93a25dab9bc5472e6d5f1640e853f0b7612ac3528578af8718e434f8d3b268a52fcb85939110ea21c40c2820d2f120714288860101c2011abe0c01721bd5efe3828703266e24d450585ad093215743ac57bd80be2fcabddd1ed210547ae34d91eaaf73566c44682ff10055ede40e820d2f495ed6bcf892aaf1f16fc3168d872aa25ec440f88752f1d5ece2d6870aaf63186c30e84d509a2043c288927aaf5f1b243658c8312561a5c20888ceaf5b087441f8f16af571064a5357a98ac61d62bd3c2a700f15e9640e853f0d4215e2bd1c03f007a1e029cac53f0af10c6e18d9394924710544914ec58f32121c762826a96830b545a0534b9d924d2abd0c00d0432132c3c0579f893220543ac579d8b0e4b1284dc8db153e299c6ad8aa1149e51549c18f0f1cca33842af82cb0302161484d92c4901f28044c8880eaf37102c2315799830a07124b3c32f13c1203e4b3800b0a621fcc3fc880f249d5e5634f9344af1720cc52c8a9f1d02236c25d86b92f155e3eb39872aaf1b07d49c14ebb975a3aec5ef578b8c4e186a9c7ca671ab61abc9c78ce0af1334ec2df86390d3e4d14a5f8875030a08340e2851d02761802bc2c763114d5df608784d1008d5dd62de8078aee30ebc1d88b7e81670cdcaec8e67034602cc666576d94d62a8a3b1cef70ec631a2b40c109008559563a0877c9333003c4cc4b1d963a595411b9680aed7188c286861cace30cc45e651fb831619ea8abc8092d351d8e3b188a30f9231b43cc96708ec7228c3b14a5182c219da3b1c76314a2206c3e387c90f323bdc6088bfd22ae017a8edc917142258028abcbcf17fa0cc42018bb518be10acb4d89af23b65dac61983a1098a27dc4d78a1d0662100c5bb8b3715de0d4c4508c2321ca17248fd80cf22ae269abb5d32b173246ec91251db976a2f9c1c791daad37271c55083db11ba3cae1458f2a834306ac0d0565583c62c72b22c40306620f6a0d0c1a1024d580627e84ff0ab216baad1c8a5184529464518a5096f306e465441079402041a528c7990ec61f243e38b7914a222ac62f8c65179e2ff4215805f0806591495686df153e19dc4e29515829a591a528ca5116f359c46364a518cfa22ac62f8c652cf22ff4546842b16f11d8e3b18a509d2319e43fe83f2990f0b641f64a499a42568a439d76b18d91d9ea4e86768e4f152c9b942438f8e1f2452887490f3221cc450876711461c9c22384450486594452496010dde321c0f24727841a1e6499786ef0e4e3a4400c95f305523e641fa914d82c61082748c6ef0dda13a4a8a83f70dc61bb437786b9084201d40b18193031e0fd433c82b30a960c1c00f8e91071203d4b2a88ab189a2f3c8a6869121d659de7d78e2e9d231ae408b969b1d2154561f683ef05660594536c671090a023a393c6e30dda1bbc27486b900ee494c2e081651f3e19c42428a6d05465374a8a83ed0796045c39383f71d2322ac5e78be71d224532ab8cc010d22301a536ca6d008629f404780452ae222bab28d6511991580698b92d32c0225d298bd317192929269698edd12ea59dc86f48738f9229443cc867d11421d9c45188732ce63fe45248423088a0de4b0d88ad18be2ed45f38e2f043e2a4c4dd9242aebb1bbc1e94a4987de19b4997487380ee29e437188fb265e23ac7b2844510e62144a8a8f0500362922babc5270ff15d562218018ad1f087c79e832f199e4aca6b8cd211ae2564c956968eae9f0c4c00c574dabc65a62ba5c547090a1ffc2d0975cae834d8415781e50a8a2004187886a9b23364446e55a582ca5694664573789a21212b92c6770ce6058c29e8078a71f19f49c7572182ca332492983ef0cf65274b3981970ad21adab89d2532e252946528957eae2700441f7570999160242b5ec6910b92233c7d78e3a94a3294477b93512d3b58ccb4cc01712e95a26b398976ad0f578c7d456738d4259cab1ed35100da58ceaf190be84170f5c105559f9e5a188a85fc84927a501b600d93ed00d92946b1290bf14a21ae43e3879911425c9285fc7990f921f1c52886b90dbe228c45088ab15de2cdc5bb8c5f18462ed46088c65179e31343488833197e236c10c8aa1153e2a9450e8eb51ab6291c8a0827700d23f2485f84bf10263282528c8a114a1565e41f89349e4b20cc792540183d20ccc10c81dca62f15040484a8f8a82006a53cc0772801) (ReplayFast.packedGroup 6 0x203a1f1c4970e6e5f44348811f102e3c5c5288a93151a293c50e8eb513860f8a78bc4970e6e2a8454f8a4f143a3ad44e283e399ea0f8c2f2480f841a59cc40744059dee25ac35c81230faa01cc202971514f2576a202c2bb06862ff409187d518221d8c62b8c23092e317c39b8b77166e2bbc35c82470f3219544bd8a93151a293c50e8eb5138639b467a83e30bca269c34d833d2dd50f8e95485cd039a073c78b88d90b1e10140d383e292f70aec1a18bfd0faa3044611849716ee2bbc12387992f6a4e44acd93971d9229f440a8931039643b44bd883103f257fc788496b9dee308c09187d518221d8c62b8c5f16ee2cdc57786b90f3225ac5e793e3189a565c43bc87510ee207c8a78fd4ab2f565cb4453e3892e1cdc36486cb2fa21a4408f963d102e2a4c5278a1d27c558f639b923d124624a449a883f2c7a296454f97c39e2e0be446e563d892e293469493e2ab2f2f3c09187d518221d8c62b849718be1cdc5bb8b3715de1e6415d95971c5e2a4c5278a1d1cda4f8a731c5ed0bca035c73155979d2219f4664978514f925ae77b8c2302461f54608876318ae317c35c840712d6202408f9689189925ae09187d51dee1ae44b5963d2e29101e40f840694a31b2436591ed2f7624a4acb88dc854b0a9c9c282a514f9203e40780792f0a294453e57bfafa619eabdac67d1acd478640b91e0a87f356c52685dd0d72202c9c792c9106620e45b58b2b287e302ab96d72d2f633cb430d57a58122152abc5c4232c99453eb398731030a19da1f1c8970b9e4aa40e681cf1e2e236441f83e307b624bc0b9914eaf1348f44945785a6a25a76b4e8018aa130084a84569d9092144274ac547090a3a5480f563597e63a8c5e24ff580e61a7c69d8ff502cd576e33b8673257e567a7fad4af2d8a3fd2152c1fd054a0b9aacdd70b002e52bcb6255678a8e2ad27a5cd6717ed29fe541869114fd3a469a896330035328e0b1867a92eb559c03c496b880e5a22407c5bd2f49101e20b8325054e0814173412392d621d477b876318ae1f7c3cc8655101e2ff42038d550d72048cbca9634880f3bdc4078bfd0ec625ac4048c5718be1f7c7ea881d287a05b45fe8bb50d72101c45297c300bd101e35c8bfd0e6e2ddc59b8aef09da1e646118ca3189a1b1436486cb2fa225d4841840699472ff45bb8aef2f964e5cbe48a8d0d32348449597cc901f3bdc3b18c570fbe1e6432a8f4b1dee25ac4048bb50ec6315c62f881f1faa207465188a5101e2f3a651c7630fbe317c62b8bb52b3605b4404873716ee2cdc57784ed0f32308c6518c4d00d21a44be8897515262a3454b892b1d6a34845238a0d2f5a36dcbef4ca38ec6317c62b8bb52b36058c3cc96732d121b7c7488bcf03ea5f2cb7083a119453a4620c8e90ab37058c0b688090e6e2ddc59b8aef0f321ae43b38c232d12313436486cb00d25f444ba8a9312563ad4bd68c82ab1b2834bea496b9dee1d8c62b87df0f3219544b58f4b9aaa048c32a87991aaa1ae46328c5f10664e3c52c978b04ee563425d97889aab317c632883316ee2bbc84d88db1d6e09da091cc230ec62ed43ef876318ae31944058c5f1066515c5fe8123101f4d7c766412398be1d8c62b8c651066296c5f397cb0d721cdc5bb8aef0f3219541e8880f186635549c7976b189a255c52c8a9f01ea0434be882772ab64ab45cc9237037e0eb40698122901f317c62b8c651066296cbe5873716ee2cdc57786d70db217244078433190626447a5829723b2076453d8a589e97202c3fa8cdd14d2104452797b4901f317c632883318ae1cdc5bb8b372bb64ab424c8aa1153e3ad44d38a671ce2556c8ec880f1905355662f8c65106618b49c7861b14b212ec13b496b8ec61f7c77b896b176a315c5e781f52f0a5f8cb7083a11aaa5efc5fe97e52d3a59fcb9e86f71202151442385b51e96200c169959aacff59fcb9097db2a5740cca958a7cacff110cb4c8545108e59fc401569d8c4e5ec4375969cafcb1a7cb85969cafc72f3c5da86b92f865c5431397b117ce0e3c5e796e12f7d5ec6bb595512f615f860b28d6307ea0ab400b57df990616b499b8706af0b25acbc24ca398461cdc5bb8b3715de30cc2e497df0e6e328c5508db72fb9328e4d7934f2482269c1ac8491066a328abefc6992f3e320446757dd95265f6616497cf88664d2abdfcb77166e2bbc5f388731cf25ee64d782c892d722944b5578f907a13243be496b9dee1d8c62b8c5f12d61f7a908ca4f148e5efa203c737080e20fc9b897ac880f320c49c89ef080d25d685a88172f9d101e4c887e3125605b48f684070d6e2a4c54686771d6a270c0a697a105320f7a4b5cc230fc61cdc5da8b77166e2bbc3cc86552f9648444ba8bfd287a4044a1d881515422a7c34d869113763ad4032892d189a3dac5048be72f1e30cc4b585350b0a20f43be578f8dbe5e3a4b5c7370b92278419f833d121e1244263896a92eb2ed4be5873709da1e644ba8c4d2fa25f64bd580770a7e16ecbdc97db908e2124b4c57b992025ee2becc69116ee2cdc577842311be2a8454f8aa51d6a356c52397ad1d9201944958a112faa15ec41e8a5b17ce5f5e2219698afab320c2d681b70e0d25d62df97b72f5625d4370974ca423083435c92110a7e16ec2bc97b70cfa5c54b9b867b029a5f4c5fe842b07fa359cb9a8a8d1062))) (q (q (ReplayFast.packedGroup 6 0x4adc3ae41ad97e60cc45e2411d98061b1460341078ec61e6432a8107023a3bdc6aa8c5682472b2c5a98c0d1066236c84d9642823b041c3b181230faa1e641f18ef715de2cdc5bb8c5f18ae304439b8f35023a31340d68bfd04d630cc262901115422a7c5278dcf1d6a356c4e281bb1cda47cc30991e123da229441f892b179e320c0d195d884d73bdc0d68bfd023a31343cc81230faa30440838c5f0ec6315c39b8f3516ee2cdc57783e30bba1f8c32a860320222a8454f8a4f1ab627140dd8e6d23c247b44988915132e09ac152c8a5179d09ae4b283312bb259144d380bb02b6176c041800d053106ee5268d5b1cda06ea0d6cef7023a31343cc81230faa30440838c5f0ec6315c39b8b77166e2bbc1f181ad15422a7c5278dcf1d6a356c7628e6d12d609ac1528c33114a38ec8e38bcf0baa3f2491e892d121e072c53e96512e7a3322152c79907c63bdc62f876318ae1cdc0d68aa11d6a293c762896b054a5f8453e8e1d02410a9677b97db02461d8c1f18ef7035a2a7c6ad879918be315c39b8aa11d6a293c762896b04d604743ea897b14fa05949b98d632c3214fc2e08323114a1f645e78809192109ae33e949d119e207c19283f7054906b608e8ef707c6041c46d88df1062108c09081652e425f84929973d293a5942090d0332a5629f440f8fd50a8e5274931411d8f32048c3ea8ef71822041c62f876318ae1cdc79a8b7715de0f8c2ee86550df6247c61984c5023a2ff48088aa1153e293c4d78dcf1d6a356c4e28e6d1b4a08548f088a51c76471c3098bcf2cf2225c07a8cd320ee2f9c20081750716354c2118386823b048c3ea8ef71822317c3b183e3123e30cc262869f2e1606b43cc810718ae1cdc79a8b7715de09ac452811d1542373c75a8da5238e184c07a8cd317ce5f5c9c4411d979e131434f86fb0e6e3cd45bb8b37048e236c46f8831107e108c3b3863d17325b8443983a3086a24bc48b8089147228444d08e9513a227d451396011c76184c090811d112e0bbc40b92dc9d2b1bec2ee8655149a356c7368e2f19221a74404816d2cfe3a5403c4f17981237246284e95864a58ba70ec86f2f0925ee1578ce7100215144048cf303ce57da4b5c5471d2a058c3538678923f1a7c36f86252e5921de04f809916b6131427f426b84d6475c9318fd48ecf1804a5393d110550f8e3f181070ec6048c3ea87990caa3bdc5778b3716ee317c62b8c1118461cdc79a83e3179e1d9c5138a9f11b6237c418887720222ff243bc4231846304443b8c4d023e3b1c4048c332fc254aa43bc423184630447638c332fc21b7c43b952a8ecf125c39b8a4d1ab633d4bcf923d124607bc494892d13fe430429a89e1066a243c25f896c87c7308c1f18bfd0ece203e54f90108ecf308c39b8bfd0f321f546088497149a356c3ac880920222a846e78ec718661d9c626869128751d9e36f897b101d0f8e3ea8c1107c6289c54f88db11be20c421197ab103a54ac76397e118650f8e20387990faa304439b8f35092e29346948d5b19ea5e7c3ac81e7059a0f8c5508aa51b9e291c7638c330ece313434888cf0e0a17b41fb80c706c606fc1e08b988ecf1b7cb4443e396ee2cdc57788db11be20fc9a542ab83de5bfa13bce6d1126124a0ddd1e12f7506b62de97b6820f1d8c09187d50f32195477b8b3716ee317c62b8c110e6e06ec632880b10660aac61188a5179e06b45fe95750c0e12542458a93152a2a3475a8a6b1a4209dc3f988dd0b16041c29841ad98ca1bf462f88330e6e30445bb8b3715de0f44a1f8a59153e09dc73888dd0b160be40d68089126a265c1f146fd90ca320491e43e39016493c66e87f5082a29a44948a4f1cd90aae62f8c651066315c4058b77166e125c08f94192b663c3cb18858b035a292c36d8cf705f239c20ddcef70ec6315c62f87370d72048c1f18f17179e247c5fe8331037652743b393910ce6053429f854500f20584b4c8a7d10920c8c15594392f0a108c404953e83772ff45e7876318ae317c39b81230faa30445bb8b3715de1ae43cc82bb103e0c947fa8c4d0d921b2c8818a93149e39b40dd869712d506ee54689c3152626bc54b8c4d0d961b24b8a82bb0662100c3f18c5f16ee2cdc57786b912d638745f386fd215a3efc06881bb00aa0e2c1ab893303ce053413f8d630462022a70ec331080610dc70e8f7b2c8a20fc0b8808906ae265c90b51038d922f3c5fe833116ee2cdc57786b92cf219f434a86772f7629440a695e1153d247e5e78b77166e2bbc35c87d50f325f1c40f83252cfe3a441528be705c20cbc439961b059257c44dd89a701ea18149218c33042a247cb824f17914a0f8a4b5c929210624d441f966e880b1a5440a88ca87c73bdc3b18c5718be1cdc09187d518221e64611849712d60f8c5e78405247a205cba3440595de2cdc5bb8bfd06621cdc2028a93149e28744d38e6d19ea173c2e681ef121e24b434d80d721e510165fe83310806125c39b88cf0cfa1a64202875d149629544d289b50bbe0d5a202cb7712462bbc494898f0662100c3f18737166e1ae40f790c1134e271c88196fe87c73bdc4b58bfd1846048c3ea8c110ec6315c62f8b77166e2bbc35c82470f3219541a183e3189a21dc77b86550f32048c123876315de2cdc5bb8c5f18ae1f546088c2312d62ff41a183e3189a1ae4202880faa12) (ReplayFast.packedGroup 6 0x26bc4dd89211e1e122c4528bcf065e3a465f38b7715de2f3cb70961b1da6490c2318353015606746664e8f999219cc79692bc923f151474897be90e30cdc201936c84a33f549a841339dee2ff462f8c570e6e041c09986e311f65864619825118461724997829987fa108c5ae8be7066e269c4e38a9329ed0946083813311f61b8c77b8c570f325e54aed8c6510163a3c48f41339dee31345fe83fd18be315c39b8b3715de041c3cc813318461a444678a93151a2a5c5278a1d1b9e3ad4523979f04a258bc61993570b923a3424b8491134a3434057833d066e242c5f38a0d16ba0a62128c79918461cdc5fe83fd189a1a444678a93149e5e7c54b8a471d6a373c50e8a8d166e2bbc43882511f0a30cc9ab85c91d1a125c24889a51a1a02bc19e890b141a0a662d6932f0d721c0a128c87110ea1e64611873717fa0ff46268691119e2a4c527979f1532248454b8a471d6a26ec5bb8b3715de108c0a78c110faa2ed47b590b517ce1124b4c857b1fe65dccaad93831d8a06f4128414f8e6e1a444678a93149e5e7c54689c3143a125c67a811f0bca17b440b88970b9a0f741ed8171039e3fd2099cef717fa0ff462f8c57020e1e6409997771cca2a4c54689c3053258bc0a7932f1eb233ce42988ec99a73dac5f3414f9d6a373c4dd8a4f10162ff41fe842316ba2f9c19b8f6b07b62ed4149814f0d722af25aec4492eba5a620a7ceb51376293c0a7429982661e6477b8c5717fa0ff47328a93149e3ad46e789af2eee202c62f810710e20a647c2932f0d723d641749395157b30cc5bb8b3715de1e6412387d51822131476c848b1c76369430988350baa2d7424accd315f10a6609987991dee315c5fe83fd1cca2a4c5278a8d13863ad44dd89af1ab65ddc6268c5f020e239c14c9395029f30cc21187992706202c5fe83fd0faa30442628ed9092a122c6d28837106a2d740a78677114a54520a7c42317fa0ff45bb8b3715de527415d8abd17ce0cdc05983dd22fe25e40a74abd848e108c5fe8b77166e2bbc1b28227114a26040a796468533041c47384232f762ff2099cef717fa041c63288450266576c14c88ec86d30ff46ad89c5272e0f6c404918085333bdc0838f590dde1ae4b178c33108a313462b8c5f16ee2cdc577879908920c0c1848be7053226e44e88a27148629647b58bb50faa304484d84c51c76471c4048fd52146369430985d52c5205b41118369198e242481a8cf3058a24a214ccef7020e1bbc6ad939710125d32099c1071dee31944228c5f18ae21d4a4d8a5905321bb44738f592f0a04cc3ef88a510ea5e1410688450836083c57e87cb2be104ce619888110ea1e643ea8c11098a369410a831305425274a8481328533041c77b8c652b423bdc6268c6510ea041c62b949b2f9229644dc884517fa317c55e8299176a4d447b58be708925a6214ccc330e6e1e643ea8c11098a58746d282fb114a0a6255ecc972e990a665fe8bcf0662108c6328b3715de19f4a4e92e12cf2482c15d90ed14fa2a4c0ea80a9134e0a642e98abcaf93041c4228ef717fa3e1421197bb854a27444dc919906622e6431590ad0c3a2f9c07a8e66a93721d44228bfd07fa356c4d689c51ace19f43e597bb2936239c7ac978502664e565da8afb054904ce43f8875041a4e543ea88a5083604caa4dc677114a0534a4d9646af771bb47c28677114a108ca8a57b7866e2782bdac3a9160921de5b5887716a55ece22294d3291d5c1600c801b147958be37697052c5d4b1e3578f0f1cca202c9c1802d0abe0fdc0c082cb07da24a414589ff0fea4b1c3fb567facfe3022bd0c01f0a9557869948f852ed6111c9f684d5290200746648a792b494af6af0861b26524af2b96cafb17495c16acd976b2eba214c9f6567f98a2306c7638c2aacdf30046018bbd2c8717246aa563d983a3054b0e8c009d0b5aa400d8e84ac5f1bb4acd975d10a601b2b12c33707b958663718d752b3654e4bae88530c5a01b2b00c44911d957feb2f971b2b020d844059396abef2eb47b58bdeabc35dacacf549b88464cba86fc4472066023a132c0171b2a526c86f4133811e099403c816101ca18040cc865102660312132c8812bc20a8413255f1af8a023caf0807902c2039430081990c820722af0c2a12309576e42288ea8f97151c3e5559999f25662ad9c8ed2eba0f62acdc6ed11d5565e53f8d67146555d6af6801b2abb005c541554b8216010aa95cd6717e552be0678ae0a87f06740e049d793ae4ab295bd2b7179947b68f68bcc9d7b225c75e53d1854e4e129a5c1650121041e083957ea56f498c5fd52a9874a2f22931c42b07f20cc4b4d52458c8e0f0407381c31fc547ce55a97c6a3db36fc5cb4f319e620e028f0cb2918f6008a8a7c74b1621440e35085b90e55431e05880daa13722347da8802a07b19f43004ff592523efe860954b12113cf6b8788b09d8b24a44958935141a06dcbd949eb8e6e24a4495807113d6242450697d50d8e5e82693c2a304064612083c1072c491d763ae8d271cf10f8e197873703ea0e3c79e83e314b13a56a1381631c3b0c241f74d55866226924bdca191c95247e608869f18ae317c39b8673123e149c61987f32aba3b624b5c9b906e11f662e48bd68ecf52bc4004763803649122edcfd5109240f21f1ca4d135a431c4f043879c82302a135ca4d13c2)) (q (ReplayFast.packedGroup 6 0x2c3c5f5971b177658e45c29733245a2a4ab93d7e90c3958b6bd194670efa2d2c41e8ca8ab7b5f243e281bb1bbe1f4c5fa941d80be3dbe44f97c89e134114419967a83775f2444e95bd2f921f143e88799037631446238c5b183a302c4058d19892e16bea428c81200906eeade97c90f8a50743e8960d2fda561c3e98799037657fc5498a8d149e3ad46908d192f463c242d78c0d2e4e4ab22d7c5af17f22dbc7b78c492c5a053a784cc532d6e4ab266dc049086e0e6c78445af892e202c4198f0f2832292c5298cc7007e12ec26184bf19ee336c4fd8a950c3639c467087f500d218dc0ea8bab15b62fcc2d78b8eac63100c0bb4f31842a3cc20ddc1bb201a30346098c092ae25f7c08e9454a01b561c8068c5918565f6cac19376a01b125c8069631185e31241b097ef8d8a2a6ab18c80b10665844b188a932dda232a806d5771a5e40320ddd587183230545f68acf16ae2c5c6008c1b184a5f543628e7f1e6a2a7c0dd966cab7b5f2444e97c90f8a1f443cc95bd17ee314462d8c1d1816125c1fe9776ab7b5f243e2941d0fa61f443cc97eb2b1f563c6068c1317d65fbc604558fafda561cac78c5918565f6cada96b70b92131452c8f7313c1563ebf684972b1e319c5738b2f16de2ec46178f6f2c5a5f2c2e484c52cda3744bf88815113e56f44f383a12fb95fc6b088deaab1f202cac78c3517de5f9ca2b558f892e3c3c5258cf7098a3a04ac757ed97da307c60d8c252faa5fb2bf7d7df2fdb202ca2b55bb892e56ea86dcbed183e2f5c60d8ba5177e202c43845afa1b63efc2a98a0b0b5d34166828becafd718bc6c397e98c363cb4a3c57e7986a20cc61757e5866205dabf1d38f153d59b6ac38dc114b229745268aa311ba59b424b900c93cf279c5e857df981a20cc60957dbab5e3162beacc1f10663092b17c6a10a7219caa0ed7c9113a5f2447b88eb10a620c4bae962f11de1f143e88799238e0f64a998edd29fe005c5398a3d14ee2a0c262849728395f4ea4d833717be2f5481584972c615a96ac38bf72d4a316aa4dcc0117ae526c5d257cd91d65f3447756a598a230746168c0b17c2202c24b83372d495f369aa93c4a8f319cca3c867aaf933bdc0838c68a95f035ca5754058d225012a9ec33707fa4e5c212953ca1cf439c6195643975e2ec439f8ba5174e590c5ce57bf8b3a152abddcbfb18ba5ea65f28f6b17655dce1cc8be2ae9b112447a50f788c2118c175819b21ed33ee67d815aadf72f5c5dc8e37170558962af97a8ac330fe45e655f1876e044aaf0c5a10b3a121404855a1803653e2a8ad14728fb59cc339539583861cb29aac5a128f93cbe0618f2f0cf615a433b53318a225bec04751478a8a2ad2871c54516213c2ea9994fa9d8b1cdc62a4cbbab965edc5f24abd8a7e32ea433c86711e921be00d94fa8487061c30041338aee19ca083c10702661f1c77b8c5f18222af443786b90dda1b8c7ac88a1186631347628c231d8e1a44785824290df041c0998abd1dee438c998914710dd4cc60998ef7020e2af4bae90e3820e438c9989147a6aa5a62871c87526a24cc255ec1331dee317c0838abd0f8e1bb43718c4d18661ae45fe8c111142308c7638691228e289a55ecef717fa04cc3e38c110f922ed462f8107157a58bc61984c52eba4e545f3833718be4db466984250e7e26e4632884506d12af655e8ef718462ff409987c9176a041c47d8c4d0d22359c54989bb19a6438c9ca4cd399a6317a871cef7026621d49a88c650af62af40838bfd184623ec62687c9176a2ddc59b8aef265e108c87188a3179d438e3488d671532248454689c3152626bc50e9645066245041d090e321d24bcc14982950919526e262936ca72b5a64224932ea6db3dac667946690df090c43788eaa66321d412152c790a65c8a95ecc1d2db63d2a8fdc1852d5147ce5fb8be107fa58928e3c85308953fd62248ff4a2ff058400b853900f143b62b4867aa1372fb4b42903f17ad3fd6bae88eb29fe005c76e8019003620c453b8ed914e53fce5ce821f17912af64508132923f19b492941339dee041c099891f1eb23b14632844705d21bb437186b918be315c39b8b770f32195455e8e91114a290c513880b189a30cc39b8b7715de1e6461185c90d22521454d90eb0c161c14a018a93182202d40ce8a4f0faa46949c181eb17692af662b8c651016317c3cc8bcf2dc23244bc88a93149e373c75a924d157a2ed2762d6331faa058c10d41219eb2214c22381210f9a409248fc107123e4cba748ca4d1ab6299c963491f9dee041c09984472d32247cbae4e8f8a8a09448fd8c9693d715148f9491f820e3bdc09984472d3221442bd842326622f9c62f8c570e6e2ddc59b8aef0f3221d447d8c4d123e308c348935118ca202ca42811f15262a5c54c8c11149e28744c489bb1d6a291c49087d52f3e4e0c7878bb503e612441ca821f1d9a556c1bb8371179e02d4af089eb257630ca48fc875020e3bdc09984472d322144211933117ce315c62f891f18ca3a3c6198e91065e0a92693c4171a4d3a46223969910ea247c632880b0af6108c9988e91199219dc339931702c60f9c1f5853900f2461469381fd179e5b845da961b15153a4640587370cfa1abca018a931532174c4d789bb124222947484e8f8af62f9c62f81070f3254dc6088e8f0cfa1abc5498a99149e) (q (ReplayFast.packedGroup 6 0x51e42b486b702da33ec5918b6318322fcc62796351fc20ff4215973515262a342c789af138624da67dc38b0caa484467d9733081a2a4c50e89af1dce2e1489683c7281e4ff41a84cfba4220e2c02f83c7077a603439b8cfb17d2444c769521197da607c1e391eea37b5fb49dc95992fde017cabd95d50e6e46f4b998ac7169e2fbc5878ba1107a20fc2768a93152e1b149bf879f24214ee6c178beca30705dc33e980f17ee30746308c472e2e60ac8c193b8b01f05dc44f867d306a180c3198637301a4f8c60c8e0d2c6a603c5c753e3a7c62fb45c297333073369c77353e3a3de0cc4b998a93143a357c8708aff170e2cfc3ce8b9b27c650eac1bc0d521e560d60bb889f0cfa60dcacc97ed988a306461481ad2c6a1cdc2e49282ab3360d45f78bed17fe2fd4bf686c51f465662c1ac331305e60c47d1980d0e6e4cb6b998a93134e17249965831b05e60d4c17842b306160de0bb889f0cfa5fbc02f957b237a2fbc5f68bf30c9660daaccd29517094fe65fb8c61188e5c5c5c98f4b263e40a267dc42b281e5ccc1fe8a93151a2a644d789a71a42270c49085cf255a3f0446e83db07ba4fe4acc883f242e439467d51ef984a2e245df9733263e466a84dcc252dce2e945c4909b1af647bac1bcb850d8a4a52c12cc5917d24454c125277ab7a10ac93b943b1ace1b1454c8b8b12420e5c814527795862d2c5ec937f24ed60d662c9115182660ce39b8497300560c6bf895bd0e6e125c3ce980307fa17245698b5b1636053ac17cc25182a60b6362943ab0532b1c5a7982917dd60ae5fb8c612b2650eac14cbff17ea2f4cc13d37f1bb560966b38737066e4a0aa0ecc25174a3054a0e8b88b0475fb45fa549b97da306c60a873729350f8e6228c19189e2f145d58c4917ba1e7c1f1582180be2fdac0fc05f17d9602e3d28bacaf53602c62e4d4f97662fec62e8c55179a353cbd45819803e5efc33d5815821e4d8aae6cc212ece5732c06cbf5178e316460d8c45172210ac8c15803a4121792bf7cbf5178e45f462c569197a2304c5db91151ebd46f6abd805f17de2fb45f597ef17e53dbe60f8c2f224231220ddc1bb18ba5f2444d8f6e999f5a4466791bc953b2a7492157f5a7da005c0a454b5a27e37027b7d7c9113a3dba786c6051e1926660f789988167109405953ad829a52d27b7cf6f03765f24c0693ad2fea1f5c319861b0b8e23e4c0a8c54afeb600cbe453ad9ede06ec9d68c552f921f5c832487197da2efc5d2887117ad4eb60dd8c55301a5f247b781bb0f3230c461098192fea20c49d650658e6e2fecae58bb320ca2f32c0dd81b18a9607600b8a3cb03720c4c0cc73717f630c4ae58c0f179a5874198913eb02b2fec5d9973b179a07d41d08012b01b06ecbe48799301a1f5c45d97273029605e6358c21181e32d4a0c5815b0222fec62a97f982ee100c6188c6b18425fe460758139842125c60758119ffa31ac65a8c55212b30c46108c0f212a5062c07c49701aa2a4c50e85ecb01b3dbc0dd964eb0132a3446951f78cee19cc796964aa2bf2fec6188c6b15d62dcc61095cb18aa303c5e68737092e0cc483991ff301213ec54f88170aba1a6c8fb915eb01730c46108c55282e303a9f3cffd27ce3152c04cbfb2e662a4c5e683312b96269ac03c577105d60166128c3514422e6a680cd010ef9600eb9388c111de5f3447593cb062201b2c00c49718255fee29f86a10ce55c1600b9704afeb303cb9d8497281a5cbabdccbb317ca32ec4dc8f6aa0eb315446b8c31184256146079591153506ee83a97c90376377c7b797c90f8a31843e9975197922dac5958ae3175e2fdcb8b974907425ee2afec3a724c14c3674b8da71e9548065fb8337185a2e4c1cd80fd261a480283ad7c9113a5f243e281bb1bbe41d462c873717fe1f4460987d3176e1e6461295fd2fd6445444f97f517a157f6be487c50376377c83a8c590fa2304c61284970e6e2ffc3e98bb70f32313c3488f6f17a20cc420181f50e023accb2e8b9b071e30d48968be8a83b1b14afe4eb99d720dda83ad7c9113a41d290ac3312ea141d6be487d1283a5fac3e287d320ea2b7c5938c0916ce306c5fa8bad1856172444f8bc70662100cb5b83a1059228744d789a709260d4c8728741242941d6be487d103765074bf587c50fa61e6439b8f6f20ea2b1c5a78bef17422fb4ae28b0f17d62eecb1c84c5092e5f2c1d0840d1cf637449a786992fb941d639b87d30fa25fec5d1966f20ea2ef2bfdc7d32fee0ff439b97fb2fff2e9c5e097fd87420cc475957fb87fa1e64bfcc5c9098a125c39b8177066241cca6a91ff134e2964404961d11b25a6abfbcacf16ae2c5c5d28bbf15f60e8421597b8a53b0cdc94e562d93b626a24fec497098a10ac39b97f715a2336c4fa89f313fa2b0c5268d291a4233dc6e5892116725f2c73692bb288658b2bfbd36d17055fd619881f5134a292c67a57f3892e336abf4c1df008956f6ac1943aa83b56f4be481bb1bbe1f4c3e897e9283a5fb2bf8d571023a50ea7b9c4c51ba210ac1fe873714b2297c5268d5b13c2276c7368ec91ee638ec41f836c9bab0ff42158dd515a62d6c58d814f182937562628dd4afdb2fbc5f68beb17e65c6cbf75207a40e2e9ab16c7372f465eb4b1684c509862d6c65457e9af921f140dd8ddf0fa61f443cc97270c6e227c02f8ac7169e) (ReplayFast.packedGroup 6 0x172407e8337098a3bfa87bc65501d61bec0dd88fd118e191431786491e96456c5c98be1185a302c1fe8425072e0cdc2e48cc5092e26e44dd930d1a52356c4e289e113a61a6c2f48e6523e644bc1ed873d019643da8adc89f0e6e23f446386490c5e1914454940f20ea456c5e88bb917022f048bdc5c927fd456e1fe909b071a2fa45c18ac316962c2c87dc42b2839426e1fe873722b6426c06a8353136226ac4d78a5d134a59bc27d911516b62c6c21582c8a1372e6c57f8b3f170e2e2c21582c91d6a13ea83acfcf238e335a7a5cc1d159e2d5c60d8b892dce2f5c6008c150e6e0ff419b83970f3a33144dc8a4d1ab627147368d671aa744bc87d83dc94a3079c67a40eb913e354c0758a5128125c9c31b8f4b18961a4483a8a932ccd41d650e93fb17993d2e5288c20933311c44cc4d5394a2312c5288c5d14a23b145288c211aa659c45fd4d538d225ccc54995c9134d33ee19b92591ed52c36319806c94a303ac66b88531bbe23dcbae85e1802e006c9f497bf00ea15a498e40eb81d617845288b0d23dd29466258bfb14a2593c1de83c72b9929461c583b907860f14908909a8bc303ac62e889f037603ac6258903118e17843198637301a05dcb9d93e28bc303ac625889f2c9e06ec2f04885a81e2f345f28b972cce100c1c880d52371178663590750bc230843488bfb18621b145e68b972cce47448f38a928bc3192c02893d927ba1492075c88501d617845868a5115b62c8c5b18c1917e6313c21583fd19f62f140d6805f283a0f1c5c74cfb989e0ee41e18bdd17563dac4dc93ad0ced2c361c58c612e7e5c5c7a593f91ab644b431b83c5281e352c5f04a518bc203ac44292db14a21a44b998a93143a2c345e8957b1dce0f1c5cd4b0d8d225ccc54c8921152626ec1c58d530c3a03d467d8bbb22f6422c5864a5194a2309296dc3b9078a47dc33b86331e061872908c69124222fa4ba28bb6a4231a446b38a93153226ec490917b17063dac5bf45e181d60e2c44291ef0bc22b6c5918b63188a30645f98c4f18521cdc21585c924222f140d69277934e0b22908c3b9078a2f749ff8b8e8bc31784908869124ee017cade92daa4ef0ef41e392768bc30e2c1dc83c3078a49dcb8d8691213503ae2f08adb16462d8c60c8bf3189e0ff421580eb113e2f140d6941d171e44b431b8bdd0c3a0e3407a952b859226ec733541d874603548e0d1c1059141ce3ce977681d717846238c4f188a1cdc5f98c1916c62c8c56d8c290b92227c5e281ad20e6269c54f8a932cf64c8c8088c911d922b2441f86d901d54ffe19b89e11372402a6a4c5c90e6e359cb9a943b152620f441f86d9143a269c49c85e5067a0cfc97845e1913e35242f08bf7183a3184b9f97171e962f2419890e11ab62e4c896863717c24ee61c68d4aa37b46f45e845e19a92227c2f08bff184a2f44198869121c22e6c896863717d2444c657861c8bc3352444f88850376294434897331526293c50e8d53118e187430d81770cee4f6433997271f3e030c95f84830b3249ec03a816d030a152cbc285e1101221ec5fa8ecd0a4a3b9c5d080511709354e34897331526287431986371abe60349f18b07168e2eec5de842b2b3129465f68acf16ae2c5c60d8bbf066210ac33b814d1aa654fc4e289c9102a205c54f8a9914a240426a4cd4923df5cfcc155197a02241cc54f4d49913e22140dd865523de465c46392110d225ccc6a48a8d1a42270c0bb967b1e1219dc9ec86732b7a20c49c8814d0a8a0cc438e84eb0516146c43d8800a42347bc5f68c15177e0cc41fe842b1b3e2a7c882c9c5220947be5ff8c2518b244545e883310d2238bc39b9282a32f465c3488d490c96603439b92112b7a2eea8cbcbed183630549dc83fd0d8a1a5c34a943d102e2b3c5ab8065142224c44d0892912be3094b7686c520222a9c4908aa5148e2a7c4e28aa11b9e10ac8cb84ed0c9650745c48247037e1c2423285ad010e0c728cbd6ed2ae25bc42628897232e184a8c1ca0f0b593526c119831112e375227dc5c90e6e268c66384970f3a587427d8759106235227f0c30510d922168c1867d0caa47bc4428b2316c6311460c8bf3189e3f84a95873707fa10acb9a858f15262a3441f89c327fe227c0d653ff87ba269c0d385c90db547be33e8c1d18c25c5cc158f4b1526287444f88b702ee4ffc30e912d01ea3b4c5f04885a30619f4442889f116e22e40bb97270c3618749e084d128f215a42a586b702da06540c885e117da5ccc2068a93143a26bc7738b85225a3f8c5e996391cf1178602f83311fc660348f791bd08561cdc19887e30caa5ccc9058a93151a0a2c4d38d211386173c7e08f111aa6056c418883f12ca20044ca8809242e0cc4b9983fd28062a4c52789af0ebe17841ab55d58f3e4e0aaccc3fd029f1e740a74885a30629e433e81bb277222dc44f88b902ee4f64ade88852b3156f69dc8ac7169e2fbc5ff95c517ea1b149bf973311b6367c549883f086a28746e7924122824efa442c05f06622214c185277a77260a49dc927730492216028926b0a4216d444284eb051200841085599b01a1cdc908d21117362f449fec33121c14846908833126594846c168bc09bab5fc4ade879d1ba946f68708b9aa30705dc44f867d0376460c463838b237a60841e393f8a37b06ec463838b0cfa19548de861d01ea))))) (q (q (q (ReplayFast.packedGroup 6 0x3d4cb994d57a01223d26a7c42517053526b738bd717120e5c60c8c1517ae2e248148ccf9af629421b6c8fd06d9221647e864506db231c6fb8e3c81d70db40758bfa8ed3400447c85c681d71da407588852fd528c624b9776910b1da4075900109a21354317861d01ea0db40dd888511f2333c8968a31021e49eca7d8db3113e08dc18183092c9e0a1cb65850b2ce61cb466dd7990ced333e6358aeb16662dcc5f296e902ee0cdc1c6952a910b1da4075862f0c3a0db40dd88c7113e4ecc518964f1f463c0c33b867d110a30824fec33708060e44930476986da31541b68bfb06da1da462e49f3a72e2a344e183fd084a54f41ed80ad255d1da63b4836d01d64fd44f988f92ff260424f9c36d01d61bec44f915f113e606c475476986da3174075864506da1cdc4f9873701d60db44fe876901d619141b681bb118e0f1c1e28d4e8ed30db43b48c5c95a30ff4198941c94a30cdc1cb8e688ed303ac322836d0e6e1da44f9c9f313fb23e4ae589fc94630ef41dc964e93fb227c0bb83fd0662269c549960f272e202495b8c6a93e70db40dd88c7113e0ef4832476986da30c44f9838b0e6e1da41b689fd07865ee24fec5c907fa503c4d289ab02ee0d4c06a8b9693e703ac322876906da06ec46388f9113e31ac5cb8be5274a2f323b4c36d184113ee25d85a70a3511de6168bc9175e2e4cad38c0a86db294407588fd03760db431797eb0b7e37dc6fd436d81d629446ab847707720ef41df836d17ea57145dd8ba1170a00944fe436d94a211dca6783bf077a0ee40758d5707fa0db46288c2d17922ebc5c985c906620094afe8c0b090e1914518436d94a211dc1dc83fd077a0d940758d5706da2b7c5938b67160230ac5e38bad0b920cc48dd89ab134a561c6ef8c592d6e50721b6ca5108ee0ee41df80eb1aae0e2c47e88a903760db40bb90f71c7a426a1b6c73714a211dc1dc83fd077a03ac6ab86fb06da5ffc706436d94a211dc1de80eb0c8a37f41dc83fd077e355c1c588fd115206ec2e484fb2136563c55f8b07168e2e045de8bd1173a1f8c262842b1ba22b447b98d4913ea27ccbd6869b0d320db494744fb9bfa23f47e78ddf2eba11241ec8ff5006254cc8d6801714b200d453d447781d629446ab838b037611dc5fb8bf52b8a2f4c39b84fb0c920f141e38df71776503c5d0876917d513ee5f78bf7170a13ec4fecbeb0c8a38f227dc497098a49a472f8ba1144e0f0c6948e57177511de0758a511aae0e2c47e81bb08ee31445f08c2d07fa109419b85c909f627f46628b93078a0f1c6fb97511bfa31846ef96a493fb0ff44dc89bb1ab627847ab8ddf18c2455c46644fb985a0e2c322864918162e4c24b926117920f0c6fe9201175d11de0758a511aae0e2c0dd847715be2c9c5b38bdf1856109419b85c909f627f41e283c71bee2f1c5d68c091ed613144dd936d0592561c6ef8c5893fb0e2c61585c909f62e4407e8cc5137e276c30884c51c7a302227dc6450c9230245c884c52536331223bc0eb14a2355c0dd8737199e13ec1fe8477078a0f1c6fb97ff180511de5ec8337084a0ff458d8b5b15a623f45c58e3d1806125c3ce8477186a507466d8bc107862e9a27dc7371aae23f40dd85c913fa0f141e3940f13c226e452c8df709f64cea6fbc8fd0b7e37dc395813f24d6148c23f965893fb172439b838b11fa06ec83a8e3d13fa43ea71ec8fd0b7e37ee399872b03220712667c73701d629446ab88fd0df606ec322864921f637ec5698b5b163638345ec83fd0f3a0cdc2128477238e44fca0e83c3178111de5ec8425066e1e7424b8b5b15a61cdc1c58ddf19ae30bc41892e71e1e333ca0c91ff14960f0c23b84c319ee32744e18bc101661dfa6fdc8fd0c8a192487d87370716172477f89fda38e10ac71e940f066e0f0c5ea8b9f1bf627f277fc737071623f47e78ddf19ae108c4188e3d281e0f0c6fd97d29c7b172439b89e11372296466284fb17a9355e60d8b1716ae2b3c5f6838b1dfe355c30e80f5113e05dc9d98331184a10acbfb82c9077a26ec7338bd69aaf2fb460d8d5707720ef4bfb90f71849355e60e8c1517da3bfc1fe838b11fa1bec5eb96e7066e3d2c71e85bf0e5619f46ab4f4b98362fb41e283c72fee436c6ef8c249aaf2e246628d5713713bfe1fe8c1b183a0e2c37d86450c5e192471e83b9077a2efcbfb8ba506622a2c612880b1bbe307a71ec6551e95294607588fd0376231c3178eff17ee2fb45fa95c511fa231c3228beb0f3a125c3178bef098a1cdc3248b85161e2d3c563805514a22f4c0bb90f701aa395c1d18bff1c7a287440a881723df3744bee4a518f3a131439b80fd1cbe49a49388a27174208545268a51050900961d38024a3cf227ca07513f9c1a2f64bf98ba6a1f72e0c19b913e9dff03ac87d8efea38f44546098c3517362fa4262929ca1f706ec47e88c70c9218bc32288a9113e05dc1fe833121ee43ec8e38ae316562dac60e8b9318c25c5ca0e50fb82ee0cc41fe8adf164e2d9c8b38b9121f631628e3c331238e426c1d1913f8e6e2e1c5c585c9227e13ea84dc3312135471e02a8acf16ae2c5c5c48c01182a30941d184c50f3a5fdc21582c922b73ad49168da503ce4a5a87bc8fd1f9e377c66b975d0892178277fc0eb037623f446386490c5e191437d86551e9643dc6288e0f17be2e446048425072e) (ReplayFast.packedGroup 6 0x2ce05982989feb206caf14feb87f20cc47158afb16fd3cae16e888c816702cc5fd80b31e56572c96d8c4a9e573084059c34301662fbc5f68bf32e3621c444d95bc90e32fcc35c9295170a103437788f728d6214c476830308923d6c5e9838d10e22bc644d8bf490e32a6c5f587d11f4622245d08809151502ce35c8331016621c457885c9134e4b6c5509011189d2bc6b76943b186921c635c8c2528764044215867d153e2714aec814d0cf2166c37b40b381661bbc1a1887111ee2114476889b15e2108c1fe8f2b0b922d6cb7e8ad3163630a46158a93029e26bc6018afb1f46481a795c331134a4b6c54689ab0ec631146488afb060620245d58f098fa62222578c33106862bc42e496ed265a30a2578c3fd0662269496d89ab1fe921c647b884511da2bc46a4844b0606226c60d88710fa61f44a4d48719112223c4048f6d1f4621c2578c845278e56cca99955c81670cc40598af1113657fa059c6ef113602ca57cc5d3098e3aaa059c8f706620d0caff8a93151a2a6452789af13763ad44d389210166172461796ed185230ac405932d15f6047cb218fa3180502ce4e188f706860ff45ab8c1518322b3c58b8c1f18362bec2e985d52c863c247d1966f098a1e74a6f8da5270620d417d80b3039a2be2784c8f722be2e241de8ffb08464b1c4764a3b85c21dc214cc0eb18d203ac62f82990e7e319439b8c570e861d045fe83f920060cc46118b3716ee2bbc40d8a3b1e1231b493189af1e561a6434d8a3e9e5710acb9a8f2b24153c2640d80eb17fa400c51d8c6d08560cc415d96732a123c24bfd8677106201e4bc293e310012d7632385bf1fd528fe494892d121225e4067835306ae0e840fd4a3b91f6576a4bfcb5d11dd1b7621495d8853303ac5fe83f9184630cc2e48331134a2a344668d670ac6202476489a71542400c62f834318d20a6436e8c6d08565a6cb2046dd98d20fe42e48331134a2a344668d670ac619f476489ab1c562e644f08a271346297444c89c9139e1bec59b8b7715de195446b9071182213147638611035603d4a5a87a50dba021c2c78785042a25fc166912f1cf23a74211971f17cd25fe495891500ca25c44bf896514e207048b588191caa1c7414a82268dbb1b7451d8a3f1256245c213912ea96b278451384c50c2206ac4d18a5d1a1a52d43c082fb274541c62df86472b590a6659b8b7715de202c40b8c6512560a646368f11202220fc36c8dd119050a6642288fb053223c2801c0eb18be556c39f8c6517fa0d0c32a907111ae400c634556d81ae1a4c2f3555b81d6555e6268c331846172496d8bfca3df17248f749f3805627ca829c5cb20a55076206941caa7f0144b644cb9865e32e2a9dc01d3029009e04d8026a8331124a0c552b8df645f2a6fc79d2c394b362e592cc817b0cd405e549f90aa566c5668d9d293d536e42a88f911d61b8c37488ed293f02343cb8d8f0612201caf1856b28c951ee1b9810101fe55b2038c79f00e127ce19b89f2809f0e8c02750538052414a49bc58f126d1bfe04d86fe82f341f40bc54459bfe5112a31c18729b5512646b87148ef700f43bd4479807e11e254ec38d1539482e198920a9ba313246e8542587425a3a737c69f0ce5009e0138e6ea8332184a6f54158ffa50922a7d3b30a9d019e1578066a51b1a4c9464e8f8dde3a3aa04c79f2f59501e2fd9752a8031cfcaad53ffa76650229fec67f280d4fee376947aa7f31eeca4f4b5986622d62733c32f1ccd02f62e780bc8bb701cc2ed50df90ba437a812d02519914fd63a19400a7c7058cb77471d86621c729dfc6251f554b869709390a75b1b9ca9d536d8b7e50529a9c3d12d411da636f8768a63b1554bce530d8dce555a976c09328c54b162aa92c49a63120469852e785ca4d4a96dc3310d224a0c75152b78136027423446ff836e1bfc9df52af8d8e4a760db870491c310cc41f88e0a0e32bbc59b8c5f184631346198bcf18da5c542e4833107f210ac8088aa1153e2a946e789a7138a291c89087410e86591c913916b22a641c294dc837044a574293dc6c51f1149a618e8464a00703ac934927b189a2f141d29002a52f206c9a8527ba4f62f245e78bd1108a39d44578bc72d7e206c9a891ad11e949ee6f483310376317c6198c6d0b921a4493388451bee2a4c24390e70e6e315c40d877110022bb418488f4a4d3308c6f48bbea4af02b4b7f5211a5065cca900c51f0976166430880f50282536c0e381910ce947ce47a838310a64bb28e3d58713c10dae30e836b0c4546eeb818be0a2bf30545c48a5117ad455e319861d2efa186a89fd80517a11c0662a8bcd172e303c3808bb287c70f8c623510591223fbc2e050fb86a635544d550ef97ae2ee45ee90ef17053e467c88c1481d7226c07550f7837e275a86dc8eb2eba214c5865065a0ca309284dcc0f0f4a2eca7b5cbdd1ed62eaa83ac2951cb141965e88bff189e4ff45cd4ff59c562e3a735c5d51cd532e606a839119713dce32594489ea7192477f4f0987fa3c227a5c42b07fa274c5498aa108c24e5c46e83151012495a786c649078a231a784cf112e6a2a7c33e91049dff0f1c4634ad188562b42769c38d072e2e02734c38d06625ccc8d88ed315261b0c7864af195262a346908f09222a2bc46334e3d983230546128bbf171210ac8cd90931b3d383654997329bef)) (q (ReplayFast.packedGroup 6 0x5c245c795b3878e31eaa98d5311869328e2a28ca304a154c62068c25189e1a4462c8c61201e58347178e7d0b6a2a4c06a8a4f17363b343258bb700a249aa28acd85012600d40bb88a9251e1144b89816304a2071cac3851529373094627911517d2403c348900d865e500a6c2c0350dee00d40bb88a9251e3614a4d953105d2110caab97132d5a381670296ed185a30ac6178ba71c5e202c3cf8ef09c0b561caad85c91c0a564c6238c512e7e316c5d78e2f28aa202c0fa8a93107250145278a1d24820cd4880890c9c0b561cac78e0509da1e74806558fab0656046298a7f1f113816aae8c4917561034405879f1c0955762e486910d8a3744aae8333066a243636286910b9238bc5498a97143a373c523905f26ae35bc8fc907d121a5632aaec9a521122a34b0a555b983a306460d97d5183e5f8c73f5531802e3b74801808b27da006c00c876329fe0e2451e89cd142e4dfc3628e9ea93731846128c35189e545c88a8c590d22110caab840d0e6e5c4c633900f119e39f4b56940315260d2c5db8a4f2ba93616454928f006a05dca4d953129aa555c28acd85267a1454b768c2d185630bca498c02a67b305460e8c1b17ae5f5460084310f3a59b26c2d33d0a2a5bb46168bd91c5e5f9c2188d848a2b172428a832f17c22f745618b4b17be5d945f15557ac66207c7ea89771ff23a5228ad587134a27845468a9f1922145440583612c294cf660a8c1917ae4cf46ed8431081a4c2c33e8cef174a19dc5c48f9f1ee554c600b8edd2006006c00c876329fe4b4c51e89cd142e609aa4dc03502ee22a49478c61184a30d4627951718b22fa4348840d065e0e348889805018e52d4a6a8f7318265834a4d811ea9ab071c0c78e94a96b2fa41c6832f081a31646308bb72bba2a2ca4dc8092c654cf660a8c1917ae30946ed8a7f9b6238ba01ac17711524a3c5a688f72eba4cf435c80171dba400c00d801929fe010401a94b5202a28f453f8a9b14e61f4432593bca67b23dc5a688ef1bbe57b4ac380172006006ca7f8035147a29dc53f85c91016500a963d7cf11bd41a619b9068a51f4a3c14c8c5f258e1cdca5452c7a51e0a645fe92c718450916144828506020912963cc330b92313459b8aef2952465c3488d670d862a4c54b8a1d21ce291c9ab905f1d1a0cfc19e84970922242c4888a0d129216b438581bf037a0362947c29902ed41b652c94668ab71d0c3a0873711260ff434888cf15262a5c50e8dcf148e4d5c6b78e8d1d8e47e487587030156156c836528d889253c274dce9b1d5b3ab452851978d2217246b38a93152e28746e789a7148e35bc9ab8e8d23f2464c19f833d244e1c1448481bf1e97250c06c4871889233ca14cc0b3053221c43718bfd184630cc2e48c5f0d723d2c39b87410e8631b421583f906622cdc5bb8aef287a50ec80885630d362a8454f89af1ab627148978a3e9e97465c63648718166317c4388737184630cc14c86b913e731344f98bfc92db0eeca984871aaae02ce14c80b312da21c45fb873715e121c644a86e30dc21bec35c865510e23d2c5718b6b1dba31841749717287650f446f86990d362a7c6ad89c5225e591449889971e6d3d2e32a86b90df61b8c43887371e96442c44d96b71856302446f925b9a163b1a7a5c6550d721bec37188710dc23d2c44d8ec49e97191439f873711fa1f44463925b11360e2c39b889516ce2c9c56f8ad11e962c044dd877b8ef64aca92dd51718b2319c40d8de492db0a6405986e30d7225b460e8c2d17ee31842e491969bef1f4c77f496d853202cc37186e10d7237dc5f795c528d62ffc5f6865505d22d3c5638b0f24b62fac2628ec729aa37445138dcf06660cd46948aa10926237c7c48435122e320c504890b0a6a12244b6525b97f619141748b4f158e2c3c1a188fd1bca1f4440488c719222a4c54689a71a420ccca07833511be4cf41df83bd086a206c5c28ba1234a2fd43cf928ea0c3191492d4df7853202cc37186e10d720cc437d865510e237dc5ad8c3515a62c6ca1d842b07f21a6434d901115422a7c4d789a71ab627142e785cd0bbe44bc1ed8357125a073c4874f6d91363752784ce2b173537de2e48331135226944f089db151a2a7c76393972e1a20246fb92c71bcb23f43e885bf1bc937de8088c129bab38ac5c84d5386463c22438c33116ae2b3c61283f9287610aca1e90110ac62a7c6ad89c51aa502ce14c80b310e230b460e86b92db6311c5fb8ae3112638bc54991b113e628746e7860b0afe4182438c73715e221c439b88930686017c6fb920b11363164ac08dd5188937de1a1889b301921c6438949b0d722fec6188737189627ce44983430d225ccc6fb91b1152600b450e8dcf08f2182a438d49b0dde1ae44f9971b10e22fba4f9c7372a1233cc224889b188a27cc6154e69911e3db444449f38d220d0c1fe84230e861d0439b88951126561c5938adf16ce2f7caf1838d1cd220249468df725ba004c2ac89f2aa13005c00d8019113628f2a5ac76321c2298aa4dc6ef0e6e571c60d900318423fd467940b3816630b45fb8c1d0b924b6c62353e39d9a2eca996ce4b1735400e00b801b200533ce47b8cf2a58f465c635520b8c9601443eb90370ded481e2ef8352a2d703d451390ea94e7005c00d801914e541c61d18b82a007006454143fb871a39e41a981ef07f5) (q (ReplayFast.packedGroup 6 0x58d400c88092ad547de30e93c127da47dc6b88673282a19da8fbd7412d0e3ba61708212963b00d431995c91ae259bc30e93c10ce619dca0a93ec90d709d444d8c4b006a589c77492f1004622fc43586eb003255ac4048d712cfa5d546d9486b806a2c74ba0886b042629e48fb4b1d9ae219dc3398545282a01b2435c2af163a4d8440083810a8a0c4443552f1806a226cb138ee904ea5f840b28d63117e1394b368c6b25e21ae4b308714a5e300d40b28d6323ee4bc43115627913609d462580350ae25954b1388091ae259f4809966f8dd65374b21c2e30425404e30d8f2d0ce515c644d8ee9006909d6481889b006a404c3198fa31f160ef477494f520320abcb2086eb003208acb6581e52ad620bc2b8857504e955aeaf1956aac83044430e54f5afc205946b19643002d4bc67fc8d712d0e4fb2809c89b189600d497880551dd259bc80988bf117653d4b209670acfb47dcb3ac6b92c6a31aab38c2af003a5d049b088012fd215144358305050d53d68f0822d088653d2809c01d006a589c6b8967123ee1bac2729012ace30abc1de91e1045a5d54b6586eb12ed59be01196552fc205946b188bf117659b41228a8929324e12b36c10f0886022c1c24ee98a8e3ba46b893910cf2511c0b182ad100e0c44b33c3ed2cb30b94210565580465f840b28d6309ca187c9f69643855a578c9c2961d85ca3352978c89b189600d431b83c72c3a4bc46ee96272c8320246b891f70d7258d46308c59023e304ab1ac069151a348438a5627855e4d8440085451e5a21ac188956b0c3537760868ddcac3b151c7748d71272219e4a238f9f29aa051430c8ad90aea12e2978d2f1004557f631b912d2142110cb1355c9806a3ba4ae482af2e824d8440082130a8a21ac1709686ab9318cc01191572c4e110cbf055c7a25a04341df90a10dd65d549b147018e02312aad9c08d0709564e021804507094bc608581650c3e358c2725209a41238da7ffcfff1681028e0518f88a4d328744d385e506760ce49784fc3886223746bb8fc31bae20fcbd78c8301122a6449589a1124206f42089268806b227c01a558f8676243aabac8db153e356c0345569855e55d4ab48847003137362e48dccaaeb21241569568aabb39f400c555b957a01e266ac82f300e3352774c5471dd25d2cb6c967d27b12df620c807902c62df252bc08b27da295c969507d8d8a1a442e48e2f252a2a4c5468a97143a373c6908a47228247e48908dd7255e41f47575531a4a60acaa79c4c72ca949deab18146a417058c1fa477b865e0e343bd8514a3a70cbc4d34035913600d28b9cba507422f5cb42832f256544468e988d489e728744ac89af009d00d601a84f3179939f673e81650435437e22395ed00366072794c44710dd39f642e82ad21be151c4034d858dde4ce42a2885b192a19ec53c980707d6200a645c4472ae913ce01a8c8b189631ac6108c5518ba13cc6184c8b806a36146458c5511524a3c37786551862312c20685c90af61a447178a93152a2a5c50e89af1b9e49045358a4726ae3b9c6af85e7228247e49578491092e003c48889f1141225449628e7d16d61334a5786111cf2040a73ec7371cfa111499494f31062318c7fe87f299173614454928f1e5230ac62295810b9238bc5498a1d1b9e3b9c6458bdf160211141c18b7501ea4fb418790eb0d724ca2645c32f134e561c64597049e5300d4618803518ba361401a88a9251e312c73e8445081a1cdc2e486911c5e2a4c54c8a4f143a373c92089a712424d5c7738d5f2ada3a348a0905f23f212441a2890f256e24b45cb90b5077e2ecc5ba838304624fb273ecc4b0e6e17243488e2f15263816bbf89a69b0b00d46104d7194f2601a645c44710ba4f4a486c9af07f502de1978431071a14547e1837311ba35dc05b8fc48dff237c46d8423106240ca28ac32f08620e3493b44f38d8a1a442e48e2f15262a3454b8a1d1b9e49046908a471abe450447087030dfe1c12128cc25189e1a4461a911116f62cec50e89af2aee52bc1a8403591524a3c0bb80351b0a024c28a86b90b2a167c2d1890d04a25bb460a8c2d185230ac7178a93151a28746908ee71bae237c7c48b8b17b2108c61783bf070240cc9a882411012482c08f8c0284a305dc01a85151b0a16542cf890d0b361ae42bd88a9251e13cc128935102c6202433c8ff907de108c572d173192113ceac38ae5183a311c628973f18b617242794ae5ab1e2b942068c8b18922a147c44c8b8d2238bc54d8a8d2aba34844704ae598325f5460f840d1cfe2a166d88e64921b1ae46308c25186a313c88a8c590d221cdc54d96751826192c3e8920b0a362edc24381f50f3e597228acd85006a05dc454928f27b214546519531121a5bb460a8c2d185230ac6178e2f2fce202c5498a8d19be047c5278a1d1a42149c6018ecd1dce4ab433d8c8b174e2e2c21181652b662a12486c177006a3614454928f27b2328ca9885152b0e15ec0bb955b0b9235c4ac98c4718a25cfc62d84f3a8aa1034717880b10762a4c54b94051e5239f45279241148e0cd41a5875b15ca13cc4864d7182ee563caad85c92b0e56f47178e0515262a3450e8d710bca10cc24b955d180d56f633e83610ce620cc2938cde9c0b13b40bb958f11524a3caad958727b238bc5498a8d143a348472596af084610ccb90955d1c0a) (ReplayFast.packedGroup 6 0x2f8a079c89b113e05dc13584f30fa200d431980692b8e014c7e183d70d724bc422180f329aa134429084872bfa31845db8c6718b2103475255fdab7a10341b055bd95262a3450e8d2127ee3e2460f8c491dce2e52a6ad3bd20321864b7a43d79136227c319915727825d54a6e8a8907ae084a7e1d42525e2555a752c79f2eed387670e83f28c2f4f6430e97372a9513ce034826b006a05dc44f889b1d4a3f0c1f1960d296a13cc31b8616a96b5dbc8b34fc39f861ae437580f1288f52d4a8b40f181e257f4b204ea580d209ac01a95c7288e227c44d8177081a3a941b08a93149e28749fb956f29aa2eac6248c452ae3202c766556f913e05dc5678b57162e459c5c48dfd095248b2a6ac6912b7a589aa23c89f006a3f0c375942525e2511c00c8017117e564aa12c443217d3a966008c072ae256f45c34e619122221c182832699df302460597df1746296c5ea461780d24d44218861717922e745de89e71796087c3d288dd1d6e39c230bc6912b7a2e4c5c38b7f172a1e94a12432d8d2256f2078cbdd1756596c5e2406984d600d4196889f00d23094627861706d62fa473091bd0dd603c230bc069189e309401a826b065a227c1b586172ca501a644d803504d60cb4319889f00d20dac73086b90dd603c4677957481e318cc44f83c700a25fd419194d507aa3e540a58307021655bc0784e618c6655ac9e0861b0c3a0f1c268810b27da4064191822b07a933be7308c1d17ae3a942188cee9cc3561c3488e6126a2426c584965590162f2a034c03504d61f4c1968633113e05dc1b586172aea555c35c86eb00d25902aabd55727824fb430e46178c66227c1e380510c2e555c9e097f48c2f014437597f5217e0c8c04683d486d718cc1de861706d647dc9e093ec80d34d446eb8a9f154a356c5238068a6a31a445dc95bd17050cb6135832d189e309444d8c5918c2304c08f88092c1a58cc9a89516aca746f45f4432d913e0cb2b1aca8d1a4257321b0c8cf119a0d844059580a40f592c33d40698d2201a438187051012169c0df94d914c5129e1918286865b129c44d826b006a594c196863702ee13cc60d8c1f17ae10347328431065e0e348d944f3ab0e13cc84d8be089e7561c279909b865e1034218838d1a96356c4d689e1240e233a279cbdf17ba2f54815811e816f2a346908a9313762b7c5938b67016e2f7a196d57509e630745f08b93065a2f22279d57509e6307c5c48bd7177e396c206909a89e755d412380350c061a442798a9f1ab658d2b29c03502ee3f0c35c86eb2ca659065eb96412005594eafe8bdd0ec65906218963315cb202457255fd8d2238bc5468d211bae237c9698423217d3f0eaab96529d97084412244f39cc21cdc76584f30f3a38a4be888172b7a2d1c5838abf1f862ee2aded8391c5d3b2e5c08ab7167e2bfc5c18e2f237e02da730cbdf17220cb45e344a7913609ac01a83bd23ee57f40bb86172ca6129c60e8c4718a22e4c62d98392909129e01a836b01ea09ac1de91f70c2e594c0bb95fd1136129c5678b571832306c60f97d5171230040df880b271e0e8c3ce840d2b7a44444ab8a5913ae1bf4a2a85ab1cc23b2c74044a7806a0dac07a826b077a47dc44f86172ca657f444d8247094e5902681ca9f1ab6593a1b5c617077a34fc311836b070608b433d808d02ca340a30bc3bd23ee185c9785653994601b2b27c6912c69590660c8c45180e2f1462495bd2925185e1de91f70c2d129e348962709e658d45498a1d12b23b9c2539493178d58d64658e2f2c2a202c5e344f38d222c4c5a98acb177a302427992e2ac4f2e1c5ca9493172157f61de8ddd2bf946f68de8bd0ab9b3a94bbc88de99df2e245df840d19dd572630d861d1e5a21aaabacc1915b62c8c5b18bdd171e2f1421890e9865e5072196c32f21c109d629185210ada1712135cc6b04d60cb413a80eb0d725b4455089bb2f7509ae196827504d6227c87495cca7cf10c41b94d059a0a2e245df919917d943a64818fa284d700d413a80eb0d720cb4135889f2b9909ae4818637078e226c44f88c718961e641358c6a9cb72e241cb8bd684d7308462e940f17f63154b74961916e62ccc5758be5181e2f348088737071a125c79a8aa1153e2a9c13589bb1242490c87482ed19050cb613a832d113e593a196c903006a09d407586eb077a226ca7a886f27ce08c41c2810d00aa0e0418483030622578c403827f05c619c466a4275806a09d4196863311364f9a196c275006a0cb444d8ffd18963084aba96751cb5502e33d940b0ced396e44f8e5b2bb955d613a889b27ce3084625832d120600d47d1889f02ee55ac35c957517d246f619791bcaaeb3ff4b1a556b8c3a4f047979640865b09d448186b1006a226c6258c2127ce53d419686b918d63ff465a9574865b186c8ab84d52eaa0064154823707da0cb418954f5877a3e2a9f3d3e718b9185e3758617011634fa196c2dd06594bc6375968ca3ef110c9eb50f7aca63a027f9cc5118a64dc47404e5b9cb62f9479cc38d072a2e7272dcbe50862187407a8e5b136e3fcc1bb4e5b996a26ec79c49b7871a396a0c9c0d5136d03ce0b295c7021e110c06283ef032603ca84dc43121ed2c7684d8c5c90d73c0c33d4275913e09d46104571888621ba13ac2751136312c01a886b0c6653d42b88023163a31ac8fb86b90dd6)))) (q (q (ReplayFast.packedGroup 6 0xe149b683bf2b4d019e44d8177006a019c35c85371ffa31acafd97928e2b0ef48fb453791361b84437889f0a6e0ab438a93e51ed51c561f683f502c619b433896590f95019e44d8c2102ee1c540338be5065e31acac38c310b92269cbb38aa12bd1019e38a889b113e5bbc0334f878cee19ecb5186b18b32146a033c0350e2a1ac403397132e423e1c635889b1ffa05dc84a867d11962a4c5278c5527c6317284accb50ce6149c62a8cdf18c53e1e1de96ad2d8631ecb4680228e2b226c44f80350e2a2c3470384511ed75abc188882f05ca2c44752d4151c39381e58697132e42058ca5393372cb24a04ba08022961b01dc350897695b301441e381488e2b00d444d889f0e2a108c2b8970b0a8a1a84b398b112d0620c44048ea48e2b00d4033889f2e26058c7cf871515b25c2c2a286a12ce6529cb2c95de95b321bc15693d307da4d34b4247158c8a1f5c1de96ad118e0e0cb8587251ee63912033c89b113e00d403386b90dc231ac43787150a6e3ff4586453788864f4c156934d1b6a0e24273cea10701019e44d8c21113e05dc03386b118d63ff46188f6b0b92108c2188c912e265c845f28a931b9e14dc1de84e71c0e0e0a29bccb51ffa2c7462a938f212a302a273c89b077a5ab463d80230a8214dc25c848480cf00d444d889f296a019c27384e929aa4e42033d66900ce4f9422896af09720ab441782e305ca2b64afa93850045019eb9092f100ce3e1c81994d5269a57cab34d66927ca1144b5784b9055a20bc17182e515b24e14b675669ae424bc403382af206659cca6a934d2d9552d601a889b113e019c3519673054e53542b894b52e42596494093372cd15356b3982a70d4619f4a6a8545296a59644025551aaa23f5440156ef88465a3a8a6d74f07da0fd416e914cad433ff4b508c61302e3162b50d7672d415bb63e88fa304f6555c447889106165b6e9399666ab371d2cacd8450ada31f447d1827b2aae212444756c985b24e129f2c53f0e964f9422847cba6e61f2cbaf56bf8e7e1fd2b57d5e308a15a9e6128c3517d22f445cd96a5881a32e2b50d5e9153e356c9e1569b983e30bc72b8b94ad1f31ac7fe8f6a9d4b3a946355067865e419ab46c5b3099e2a3cb535685ae42024c99b808f2be757ccad7caab2417482c94054339bfa5a146044ec585160c4a23bd5af106611da018c03118a528c67628c25182631645188c669d8b57ac677933d092e50ccae697771d8a2a82b42d80b18a159f6af5938f15422374a1997792c82506ab3acc1d22e62efab38c8df1b622332b37ccef267a57349c78aa0acdb39141fa5653aca63092b30c783119e2a4c75a938f2b6a3074bea963ca71f293c75a95bb2b691e0e6058c032fbe30346048783271e2962b2dc8fd19b659cc14f8321111a4b9c1f65653ad223162b20c431205544ee6308c25182631645f48bd1176e103479c832f2275336e66d86490e55589e206806aa58f1ae437087dd002e5f0400c970529fe29cc8018edd2a2e5f2c3cf89cd006e285c39b8a9b1d8e3cd434c8a271b9e356c55092c6ab4f298cbe0970529fe29cc80195a71b29583619382d305ba0fb2643c5b71fde1cacb3992e7190d5676be097052b3a3b72afec2e30421571eb399724a0d7596483555bd81260c2c9a683f507da0a0c0b19280ab670b64b2c83f2ab370c0c4475599903658caacbc3251fdd336e66d8730aaeb3324154829f2e4a023aaabd4ff2006545c9698a63274a3652762cdcf2aad2086153882110091c565f28c210e2a30c455085c9179a0cbc4d38ec518b955c61de8d3f011a0e0aaabcc1f18b63b1c6065511935639e2586cb0d2f251f663ec8bd8a9ab5a0c40497a8a96b59cc9e88f8725e12d561978b5480cf3324339970b12ee4bc400c80672d0e0b84ba053378a8e4e44b3992e72bbd4bc6011854727221a8425c8b1115b2578427452078ce6436e33e97a89f87598446e4f6b996a3a9646e8b0d953e356c6488bcc8a9f4cdc2314069865e0e349724035806a01a437680eb0a9e23dc86d953911dd153e376854f116e566c4778447088a3364586859d240d340e045951095cf03541ab4ae5861e201a3b3d7d518390f5e5738b2f16de32a2135cadf164e2d9c65440f39d222962078c0470086188a034c03500d203ac35c8177113e226c07880f30c6e09ac02f97ef304255ec5f68bd30e6e426a135c03500d203ac35c889f01e203cc44d81770dd609ac1e383d72bfe2a4c54689bb1a42401cb8691132c1a2b945f443d781e61d9c4dc8a9f200e5c348898be907ae2b961919243042a0f523b3cd5b138a3244b9988090cfa5c6cbc287cb26a65914acb828b0ecd03c644f8177006a01a407586eb15ca13cc07897bc89e704341df84f295cb226c44f8177006a01a407586eb0d720ef4752823107022b941c2810d20ca56f4aff4ae588463a94681906515ca578a752c44f2e4534161918231050d340e08684f3ab6642821f1cf6b17e50f5e5ff911318c230946278af316762dec609959918b103ce8329575200e2a7c5538d5b12425ccc3488d0481e3607c02f80b7865a2e12034c26b006a01a40bb889f113603cc05b86b90dd6511c07883e32b9a340ca5a40f18dd61ae407840b781e6226c44f8177006a13cc319806904d6555cab583e302325774a5a964f1526293cac38603213602dc5f08b9f2ae2) (ReplayFast.packedGroup 6 0x40cc0484701913600c444f97210e2a1efc3808d711ff21e0c1f696490e960aa495a470180621c543df971302c6227cb9087012c921d2caba84d3008e0fb4940942c8e2b227cb898163038e05dc44d80310e2a35c47fc876907da5924183830b28c222143c74715913e5c4c0b181c72e4205dc44d80310e0219ccb24957507da4a04bc1977b09061d2c38a8885917622f402b97591a1e1f2ebbf836a8f075c8456a801b0032011c2b84769ae4200c456a801b09d11d2e3c9878d061e21a238ac7c104661e4a380d72100624e4427487bf0ae2011c8198859003115c6a8f96e289d3138cb71885929f111de43492d8879330845e68dff18622ecc62a8c63181e07d439c888486db1e3c11c94a086d71c046104123983630ac62c9583234d03ce3c9934d0f1903ae2ce85990f19019e3c785a10f2500c601a80310ed223e43718fcf01d6111c0bb889f113602ccbae8ddf081a57b452b801b2e0a005c76e806714ee0cbc1c68f6b10162a2cbe040b38062226c44f80350dc603ac7e788f911d633644188445088e1da4059864522063ca42d9885b0b3a1cac39988290cf659cc0b283eb2ac60f9cbcc8ad906560b9c0f3820f004212dc28d87991ffa561c62a875b149631745d9925117c902ce018889b006a1b8c47c88eb01d63f3c3b48f2910b616747fe920680db3b4c8384067888e108c6ca8c8b14ae53fcb528a62806300d44548177006202cc36f80ea806300d401886df0c5e226c033806d0fa20db2036c031006a18bc36f8067278218749f6806d1136227c0bb8c2101e6108c3a5968f161a5a24b418b1100e6596475240f397ca1b7c7039587213631aa036c89f22ae0dacbaa94dd155656bc1f64067806200d436f9001097618bc30e889b113e05dc8098f2d0cfa1a843519673204e019cae4806d1ed6554420695dd119e03cc54989bb2ce901b6b50914f1c0d019e01a80310dbe4004796862f202659cc81386a30cfa12ec30e889b113e05dc89681c500ce23f4aa887330b6e01b429b844307da0fdc0798c012ade4b8a079d4332b0e233c5498a4f1d6a03ccadd8c0b1a7e1df2079d58718a25f6c3be4067806a00c436f90011e5a18bc8099673204e19f425d861d1136308403384230ae233641bf9607156a0794b6595871ffa079ca198c6b119632d47a68ff280cf1b7c8008f2d0c5e404cb3990270cfa226c44f817707da381c1fb8ffd11a22a4c527806728663154add924d1745019e1de853709b64782018c89b113e00d403388fd09d21b8401880f30c8a1f442df88c726ca566c09183c9027e418448f967282471f44acd96d12dd903ce018803509d21b8435c80671136227c0bb80f3258e50cca23966f217e58cc21188091faa59c41fb8e9481e700c401a84e90dc21ae403388fd1136227c3e98f6b00aa555c19180f30246566cab2874b0b7a0a0c6a982e31059048e19187d31136227cade8a6524e6354a079d0bf2c660ab421188091faa5a9ca1383f72ce100c601a84e90dc2019c47e80310c8a1f442df88c7299e4d92018c03509d21b8429b86b900ce226c32a92c7286650942219587006231846128c3516f6304c62c8c671d8e3a445134031913650ccac3889f02ee00c460e8b5722ce307cbea80f32c7900c6a19871502464e3c55088db0f060e2c1df847700611e0e1c1838101ea085497841238246302a38ad5871856302462897db26ed14de38a87ca89d3019c44d889f02ee00d429b878309d222fca1995dd2bd633bc99e938f092e59f420693eb14625ddc46c90c4917f13a401a889b00ce1e0c29b88fd113e05dc3e98f6b00aa22fc21196a7190e19f4b3983252c4e20c444482e32aca0a0a643cf6b0fa623f433b979908a2559439783231ced22fe7b587d311fa226c44f971302c65e6453295570b6e336c3999673117e0c9414482e31fdd299619195bd11123ecc835882c89d300d444d80670f0614dcac3889f02ee2994a1984e9190e108c89d867d2ca636cc3b39626a27716dc04988fd0ce64dac2ce950c9b6750ccb138d3f271e4b8a69fd7df1815321e033803511361e0c27485b714ca50cc29b958711fa227c66d867d2ca600d4033889b0f0613a453280932c1a321c1c08215113e14dca1985b711fa336c33e8177081a5982643c8fd117a22fc6434885892e59723c1c7d1110913a60bb889b0a6e00d45328d3f08865c84b89806711fa13a43c1913b2f32391445f87330e5e0e242de866f046e12e424280448f0713a4532889b286605dc29b80351a7e110cb90958700ce23f432483bf231a4d8c4638db3070203d410a934d2cb6582424285270f06318461a911526b2304a3c1c89b2866227c0bb878325e230748b38c1f2faa337a978d4332b0e4e3c54992f12b76292c67b93372752316a99bcda50efe1314bf352f198564d6c6284d3f80365c149f680192a2e022c00b8edd2f82103453b89cd006e285c1c4879f03ea0e84405842324960b22532c03500ce23f444d87d30e2a3dac44287cb0b6e29940b297991c8a1cc469f86a12ce608b425c83252bc2223a532c6770cf659cc1928a64a2775c4c84ace4507051f2e9f695708a6f019c44d889f006a328c58685372d120a9c40f95df194a58cc400841d09d620c49b687cb1ed6567489d4f6b91fa1f4c7a947cb9946555a29bc89b113e00d4a12801b27da022c27584b72ae2)) (q (ReplayFast.packedGroup 6 0x19cc2c8936a85cf0dac01880bd0f821efc3cc80f1113605dc44f891f05cd02f601880f106d602f444d889f123e019c0758215047619cc33e84b891a3138480044b99ffa232c1e4ca9313765d9c1e440bd80620dac44f80f1123e02f43d98829041a12d4bbd80310f7e1ecc3e0879902ee3324173c67d18aa30847fe88cb1526293ca1788d1092e07d45d140bd81e200c41b5889f123e15ec04983d10caa019c07586730cf619f43509673029a059415d8091104611ac26e84850f1a121c418859719de32d4195823f02ee226c7fe88290972083c61088cb05ce19142918a9315320faca67838301ea103405e4cb58f1a20c415d867d090e05dc44d84b90c8a148c2068cb499df1e344188487029a227c1e883f707ce05dc44d8ffd097219142918cb500a608fc61083bf119e0e0c5498a9901ea02f605e8c6b00d62874ae585eb086a10cc62a80292482339439c8b2f16de3212672ca4f0ebe0d2c4d34cb59ffa08d402888cf15262a545278a1d135e29acb4d8b0d19c21ce466e875f03de339403582f5052e265c503853100ba32d2672cc25265a30d265ac431086a2c2c0444b0d983622146ea491f8a8a215ca8a436b80620dac3dc8a6501e200c41b587b9161a047451895c7123e006c3dc829f190e0fb248fc03106d61ee40788b0d023a247c51895c711fa0b749738889109e006a586c8432d121e0e153881f10010f261e48bcc8b87077c0f0878f10d20fb21e4d24317c90dae3c180f1079200c444f889b1ffa5e0c0f3836b0f321f043df821300ee170c9b5867d11962a4c52788d1984231549c188d086d70064154889f190e0fb40108cdb0a9619cc351836a8f0703c41e48031023a1e0c411d52920011e0e3c188230062227c3df87c100ae0f2407888b5117622f4a458b0d196a3e7c93b9798996b3874b244b0d961a322a411c0310f7e03c444f8cdb0b860fdc1e487b31ffa1f043cc936b0cfa208a645c3812eb2022a586c8690886363a3c1c3c901e200c43a5811d2a52011c48f84d30cfa59cc00d8c87161a03c4b39829f0d460fb4018878f1062227c9408c8b0f060e241c083bf28a5322e18295bd05020f1c02a4b0d853e227c180823311363ff4414820f1bfe0b9c1fb8823919e2a4c5278c55302650ba3c1d7670f050f26078803107925a2400c978305c62b523c1cfc318d50f2601883c90f6603c458696890f0633249e8801725ce2b523c1c78310b2549a3c1cb150a8e2c421e4c0f100622c34b448c872e421e0c51888230a8e006c42c8b10823b05941e48cc881e300c407887b9023a32d470c8c8b00ce08ec2284cdb80ea3fda65ac03101e21ee4645884d01d61e3433d84dd2695322e078811d00621ee4643471597a2319c62c8739293515a653c86b70566065c9c244778a8a1c52078c47701e2024c08e803108a208ec27480670f821ecc2b4471590ae339a2b4c89f0ce619ec53c83eb1de513a62ce85991d1511de018811d01e2227c0498451113611dc38a8165199229e47fc930288ef3fb42a28d710ce50f268768f0481e300c464587b30f8203c41e480210062227cbc1821300ee29e474343c98062322c3d987c101e200c444f80192f06590c56a40f18062322c3df87b301e220a408e88690f82227c107847702ca0f9cb24808d2ef65a7c3cb97252a5219f41e444778062227c08e8c8b01e221a433d86770ad229e47fc854b2606120c45f847681e300c43df87b3023a13a40b283eb01e24e446b88ca489d300c43df87b3023a19ec33b85471ae2578c00b80f181e213a2645c11d0062321e079808d19b21e3a434c31110d12b663f9976d11b922fe1868796823b00c408e87b915b2370c45f4ad9823a5c8401887b9117e024c42680671dae1e3426e8091045e078c7cc83f502c61ee4b068f71113e596245fc0310f7222fc532ce19003122feb9080310f7228c448f88bf0906006c33d884f02c61e3c35b83010aee15bc4454a31808a011c3c9491f8ce603cc2418046917f00c43dc80f28f973fe41f8471580625dec380d3d9096b1374644411d8062226c08e84b52e4235c49ec870109c23fb430d86230e2a18dc08888bb1d111c06018811d2e42226c9ec84b51ae21c0438a889f1ff24f7cb24471594f25deca9484850ad21adc93e8fca8e035c8456a84e78036006407844b5999219cc33b84b509c222fc2ce964b1d1603c225accc90cee227c0b184b52c9255d41f692812f0654a430d88bb0e9512d633b81630ce633249c8853f01e2529c1b5d2812f0504763808093113600c408e87bf09ae3b5c2cb836b2e4212d40108ce51c16520a25ad3d92e110dae3808031023a1efc151c0eb0ce504763808093113600c40bb889f2e26058c7cf81c7023a0a8c53c8ff907da0acc0f180670f8222ec45e805702960e043e5411d8e025c4c0b181c7113e3e7cb90889b006222fc339811d01221664075889719ca139c45d836b00ae34aa151cd711fd9047644d80310e021c546358c5510523ff445f84b51992024448f94e90b3215e433a816300f20a8c1f683f725020d84bc08a8d045e08ec69094452892047424b8c20923f31547fe803119ca139c6ff8be5179a0cbc6488a93288a293c4d387390ea2307c468d0f9181922fe0498a8f0ce522165e3832f17bd1da66128c1317a22edc5cd802518b1139e11d84e71ef11c5666488572722) (q (ReplayFast.packedGroup 6 0x19cc33b8cc902c60f9c1f58a8f1b1e2c542cc85392a3a01e4bf491848af30a8c3cc889d0af2598c3e6c4470f9915e63778d2b231a212c2bc8d8f011e05949b98e1d0a96229466d4579a31a0a8c42596972d2a3574440887510fe15e433884832dae0fd22bcc20d090a19e42bc878902c63f6403c518d91420a8c8c6882904194636151889d0fc2463469f925d0d3e19cc6648a8f004634ac117885f25a9497644e918d24ba3d0c42f811d1a56008a92ed18d1a7e12d625a801aa31b1bbc69590bf113a1b8c3e5c447120a53021b6cd3f2d6229b400d42a3913a1f2c69f925106da212c47a94a114da0a8c45094a10cfa5274172878f114a0de4117961b115e3d8e6088c6518ae2ed490387390d5e1eac8c68a9285cb02440b2867b0b2216643c8823f064a222c17296c886db1f2c928836d1ec5494669f83652652217c52b436d9a7e1a7c3398cc9151e03ac1b680229ec71f2c44e8f4310be34fc9698c752d311f2e37786e30f96212c7b194a111ce229491fc36b08ee0fd41f681632cb2336c905c5c11115481e632880b18ad47863d387a9174546e65f38bcf1e725b8496e47cb8dde46e41b287caa3732274377836d0dc624147b188612d2a005c817518d949e1d6cad881f5179d353e6a78b84a2af134c28d514fa8f2152ca058075257d36ce3778db2a27706f42314f639ec652826abc85f1aad440e1c88b58a1f35a5401150ed9096335a2f9c165022a33242f980c49f670cbc2068fb2a1c73a1c01150c58892584a85fd6952a81421622494c085730ae4aeb506ba0d64fa2838cf0b11dd41ae54784e92f49409e9f98c5ca047497413a50019c8a0e227fbc3a116fd3fce37788e727ae5c8a7e5cbe5179a3f0e20680689f6746e446a4fa78dde216c4f54f71802e006c0204f67925207bc7354f4da81e2fbc5e98b85177603f40df8ea09e534024225808d27693c16150831f062524361c683fd0c0e4b74a9e8a9302e22432052ca931ab6373c052902c9de703f47504ee981fa06fc772c4251d41333e5cb8be5189630c45fd8ccf27dd3a96377886e9d430dcc6bd95209d2b5d245fb4e918dde366a743c7b90ad139de2e180eb0cf5216642c93189c0f215c8714db389c603ca65ac235077a2c36a3f8f7c949303ac24180f28e03216440344b9817a00c425c87b911ee2d34bae85699096528225cc0bd0062292425c8365088a2c34380801f02ca15a41f786ef14ae539473e83b90e4d2c362228f790476538c5ba878f118623b2380c0bd097211141b28031161a1c043778a5729ca230ca604b0d89720d9405e8031196a1bbc3e5ca5710c2516a25cc0bd006212e437686ef0f961efc6958b0d002e111cab04d2b80420064271886120452c3605e84b90dda045c01887cb0f7e1f0402b86ef0d722924a93844729822304461889f029209ca3eecb0d178d1f2e05e84b90dde00c41b687cb002e111c3ee436d803221841b64cef888e53023e5ca49017a12e43768db3022e1bbc35c80312a4e2184223808f0f1a23b4241878f06d6227c11980570f9633bc13947cb8f9619e2677c1631f3e33bc0e38d2a9b6702f425c86ef0062549c6a9c861011e134c3c644b9949202f40188d3f0ad212e43808019116a366a380c0310f6629242b48031017a34fca9380310e0202422b4c031017a34fc00e81651992005c33d85450a7215a269fc447289d12e644d889f196a006401880bd10be1e34270811700ce08bc76b84b91b3534ae462814099df058c7cf91448973015c45b88b9029212e265ac0bd006228c45368c87289e006a536c85f09ba1e32524c0bd006223e43718fcf1b363ca2393ccdb1ff21c9a434c9bb136d1d2e77288da81e344543b440bd817a00c407887b90b86299401880bd01e21ee42e1874b108621a486848bf97b21f643054869990e2924a50474b806202f407887b9113e170c643874b1462005c3eec36b1b691d2e3dc85c3190e007c00d87dd109e0dac23b88fd11365b6c44445c38b3e168c3c643c99862572c30540f1806202f4078889f0e96226c2e187c102ee1ae400c9783055222fc77483ed2eaa0f222e1cc8700325e0c15488bf2416170a3a5c03101e202f43a587b310d2588445fcad510b20ab440386712c3a3872434c0bd00621d2c3d9889f01e21ae4b2488690f1222fc45e8443070122fe5e683c987923ff464848698e9600c43d98829041a03c405e923f10d236d453683f490d321a445f47dd8dee54a4079474b8fba03c405e80310e961bdc0798c872fc254a23a5c7dd01e202f4018874b196a5cf41b58c871b6a54a265ac03101e2592248fd53107e91f7601880f1017a03cc64387dd1492226c48f4a4990b20ab44038db50a8e011a3eec7dd12eb005c518491f806203c405e8c870dbe59241b58db5123e5d647509612923f02f435c83c91f4e583a23bc30506021e3a1e4ca4915190dae183830b0f1d03c601880bd0b46167c84297870126227c0788477047611441e440f18062227c05e859f0b4642143c6859b0dc2024c45d80f11fda2c446b885752ca212d4abe40f18dd61b840498829041a12d47b3965114f23fe41599384817b03c4018836b017a1ee447e884d0b6e03ac447888705be51f2101c20312e912e625c8bcc879308547cc83f71ffa0f2446644b99842572c173cc55172e2ecc0128c0e817b0dac07880bd05ce) (ReplayFast.packedGroup 6 0x200c169888a93335b644008fb512ff0bfc44548f39bd23652397c89d133231a224ace7d2aba42fa213d0f90546109c34f86731e5a4efc87c84270d3e34ec0a6889d1e0630cc63488fb092a23cc4bf85b717fa2f9c1fe8337084a23ac1ee8853138e47ec4dd872f14a218f45cc4f03a1f2109c34f8673133223ec24a85bd0b6e152c4758853151d26661518c0f1b923172479c69f0ce623ec24a85bd0b6e152c547844711e5125647d8d3b0d3e56b4398863d2f3104ae99484450b3a51c49a683812d5a0e241e7812b0c7a1802213c427113a38c462690f905461254b938bfd26b60ff42f8889d05465c9c3158b990ce619dc796814d0c46030c87f8f8508462294435cbcf2c8e461c7fd4495884e180c44e8e310546317c6328c1121f2177432a886b092a19f498188a118ae481c3ce88a517ce317c39f8b3715de2f3cb708e2f1526586c52789af065e01a41a894031e1e02c44cc4495854619cc33b8cc920263cb431586231e0643fc9944427914a227471890dd17fa0a8c6198c6518be1cfc6268c1116ee2cdc5778bcf0662109c33e967924222a4c54b85d30baa293c75a8a47255e452c3ce938329be07bc41b88351909109e44e8e3121ba2ff41518c3318ca317c39f8c4d182243e433b814d262e1a5434b88a1179e317c6328b77166e2bbc62b92070f3a593437e84271256456424a531797fa2f3c19883fd189a2ddc59b8aef2cf248445468a970ba617544e18a470e3a591c9578293052a242c8ac8c830b521c0a86ece31113a0a8c6348c3318be304487c90dd0cfa4c0c5f388a518ca1cfc5bb8aef179e5b84717832f00d22a4c4d380b113763ad42e99301229613143ce94df1b4a20d466650dd87a238c444e82a318d230cc6328c5f0e7e30445bb8b3721f219cc66485271142229462b9207179e49443ce8c912d321bf45498a950af6214498b89bb1d6a29ac99481cb1b821fdc5f38837052e4c0486e535b920a5f32435c89d120a3d0c4778445278a3364a9c859d0c4618ac4355359864a0814144533d87622e5a99bc8ab115e4aa43d083a517794cbe6f48bcca65b059408e98190cf6164444582d305ba4e12981c3652652214c97bc85114ad4bc645592d98f364ad63d08c08a05f0064817527791ea1124440525190a6111c47a524d8642482a8f8c44711dd43e637786ed0d720a8c44e90f91c6322841518e309e2f3b7473a97049c6322947184387870e3c5a718c38718a230245e387a11c610e1e73a8386a1f35a6417488a118663044452849598be315c3ce9207098a319439f8b77166e2bbc5e796e119225e445498a8d0916293c6e78eb5249a47c49c18e3b0c261e0441a81cd0baa12527ecc32505120b8c445496d80320aa4af683ec910331c445747e1889225b2328c01921f10db6b4a94fa85470a8c1b6949f0fc23a3c37695490ca2215444086a71faa578c6c748819d1e552497088550ce619dc93b853f10ea4cc46c747e191420db415186ed0ca24b84b58918d0d3e34ec31282428ca321543768d3f11010db645082a30fc20db44258fd90d4a19446abc6ed012613846ab951320d519467c2808d0dda19443cb4fd986da1f84151884b1f0a1bb444e92770f7a4ad23f0c36d0546212c3768d3f24a2363c27086230c3618ac78192f68ca3137c8a785f10c390db6328886110be0db415186ed0bc119461518fd90ca213843c64651990e3e121b6c2a30ca23f643768d3f06da1f8442f811d10be12d467485708fc31bb43f046518dda5ae469d93bf0186138426f8ce9008e453caf68f84873b3c0c31142a3873a0a8c34f86e3192e4e4496c9548854722841ce82a30ca25524970918d1d1e4b66271808d1e81463642a87e191d622744824651873a2154151889d0dde15e457e87e11fd21944848c8552122151c2718f41011a0c1c5668875100142463808f5506122b321cec8a1231a0e7415190910d3e49dca2788f510be178296ad53d17cd4a06a6588aea123424415186a50d4e0e74940885f10c23a12940c89d05464a0495ac8a525694b1e47a8d57190d4ad682596baa4fb23d493e8449046a52842cc8790a5030e7447a918d0546368c93ecf630895424644e918d073a49dc47a884b213e42446ff52778ce603ac643509185460e748c6889d1b66424442f8c8724bb2414477518d91421e641518fd90f7a227445295a92d75424633988f5089608d496a8d8e9fb32274abf4db390c23d0a1cec8a11fb2212c44e86e30dde1ae4151918d29423d8c6d9867d293a1a9415d83210b824244734888b11ce0b64189823d073a304462b87ab17690e768f088af175a0e745ef4db39fb21bbc425918d294222743718f63054619466d98057003e29243c6878f2c4619e423f823d0c02059cab188a5079619440c28140a1230ba44558aef166e2ddc6088c3318ca313462b87392cbe2a4c54b8a4f148e39b43828703255e06f4848518d913a3f643de82a3114a3bdcb5d5185841a554c93981669fb322843f04f6390c24c623f0c7e1113a1bbc6d980f32d2a33a4452878f0466562a695d6ab17e51f863778d2b217e228444e88610f321b8c37787e12d6a138c45289eb2a660de4b0d95e493d7241447642a38546215473e8579110327ac6c745798dde363a151d18d109615e469f82a3265e23ac44e88810cfa1ec492887bd0f322294ad48f629103))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x481cb708c5f1cca2a4c5278ecd176a5b0c5f3961b065e4b722bcc6ed088e1bbc44096ad063f52acad44279968e441c5a141fda62e1db411c808e82570e8c5ac40c18646565205fc12b017e1b8c34f86730a7e227415188a11a76325c31c81fd02c2409406086012d52229442e88f506f211242bc8c692c3631bc456426dabee2fd20fec12b017e1b8c69d88a10d3e325c9c894f910ba09b418f40bf914a02fc095889d03fa09e42fc81c5192e005a13cc1fd054602fc25584af02562274377801710ba171425782788fb701449b245c58af2171441782df05b20c4c119823d208e31a22fbc7a917651716106836b100115e60468c8722121e5a0fec2a3017e12bc44e81fd04f2463409541fd854602fc25084af0256227437686ef0a0e17e42fa85790b8a3a9442e826d03fa1f6c02990228b8b227409580bf054612bc25085070bfe17d463786ef0dda12ac2e290230082014400c94c510ba200441782e318d25c4411b95b08b8b12ac25084af041a1f6c41782e300e65b3c9f6953e82771bbc09d80188af31bbc8a545078dde2154b718579162a141c70b44958a8a4fa218fce7d02cd02fe05f889d025622848c6827998de427a0e2c85d1e8502fe05f812b1d4a04ee42e8afc81cb586c95840bf914a1bbc437889d054604ac376813b017e22840e286ef10ba039413c831f120a4f1a18fc12b10ba22743768115018a19c44038309120a52c213cc26d02ce07f433c87db00a64f6c9d4851e84db01d40398b11105e151cb6641fd82ce19e42a3853f011e01e40fe822b2e210396095885d113a1bb4151813b017e22840e28c6f0dde031c2fb96230a8e14fc9ed93a90a3a146c7b3827904da5c44b6e808f01da039403c96c71e0a202421183792af2586c6ad8b591e9a34aa0e2c6410c02588c2a393db23f503b62249534817f2294151812b10aa15e418f813b0dde1bb444e88a1038a1254338853f0a1a180406380ed01ca02fc03c96c7101243148c38bcf17fa2f9c8818b9881db03b458a807319aa1442286c5f726d6031408a918f047a4d8a24ad623100e1804183836b0f862c8218fc547262d0716320872f0c024e3c07485470a7e2c5403c94c50a220b8ca16413b8dde1254095c2a3113a0c7c34f86e30c7234ec4508673105204ac7a8820d0b6616643968523030a071445292fc82570c7c371869f054634ec31c8601030e0a8c18f869f0dc618e433986011a7622948c4889d114204ec637812b0a1a31a2095d0ad0255143663888ac82771b8c69d82a30c721a7c30088a5231219cc69f84b50a1a152c2d984d70e5a04ec28e450d8dc634fc29c85b90a1a363a18fc8a5113a31a42e285f905461714257889d28260c7c33985c51ea216641519471095e20a4106878c8b8b228444e85c518d119462cc8483281517168ac86510d4a0c7c151889d0b8a19ec9ed85f110c6007c44148638ca217c418f85c50cf64f6c151889d0d4a218c01088838a96220c7c348638ca217c418f85c50cf64f6c151889d0d4a5e9426988830a351716151831f113a36cc2e2801710be220c76b45c58ca217149f04651913a31a444e9413063e19cc44e8db30ca201dc25a97bf1e85194644e831f0cee36cc339917f05460c7c44e86771b6619cc2e2865100424744431854b0c0213a467551d18b8a0c7c58c867699d719048c34651ae122c6400d97a48b8b22842e245f38546189c32085f28b8b2274634889d05460c7c32886a50be217e47a1941310be17142864651863e22743398cc91e861674a098d3f2b41143669f8ce900323dc428e431f91420c7a1b6c1bf23a10c7e44e8c690dde0c7c1b64427893633ac962431f913a0c7c4309412863f229421388290dde1a942e2949d0546227428680170ca20834a09831f120a421218fd047063e08cc3c885091c660a1a328d4130ca227ae224823d1c660e02328cbcd115e5b5432093b48a1b1bbc32882a3113a143422489ea8a1b504c2869046a76b411c0288ef70a49109e377836d114a109a9d4c483202949362af85590e0514363e19318884f109c37682a3113a493428694072aa60584061958b2a7e461c22496c28a1b493400f801d054622743979413230e1124b09823d231e5b743c7850d0c01493621382a3113a49342509185011e385ca09524d913a109c151924d28261bbc151889d271e152c24196b52b154e3eb118601262e4dae04796e304724d8e286878ea62f134c242524d80ea059c33c853d011e4934a0952fd80a2562a926c23911061e3a8fdd0150a36147402887daa30f2f347d3d6d5115d3d9e3ed8e3180a6147a213c6ef084e0db2397c0e10c821802213c447113a27aa151c2a3084e1cbc4228f6725f9266657d8bb48547227471884271ece1cbc4228fa7054606ec4cc86a7293a1a947ea8e8f249a5a624ccc89d1c62109c7b3872f108a3e9c5fe82a30376325c33b9699029a22944cc88f5179e2024bc54fa79c62109c44e8e7d1f4e5a628acc89d2825452eaae8022a1ff1e0cbe34af98e822be287cc8a12e094376b8383e09ecf227421386ef0dc61cbc42282a31c623d6409086ed0d7222940838c5f17fa3d9c5e750bf85fe20027b3c331182230cc2628b77166e2bbc4508c570e6e1e74755899910123d9cb148cc71cd93d9e4048fd52c5205b4663875b03ee3d9a809c8a325b13ed610a8da49e07) (ReplayFast.packedGroup 6 0xa8c32082430d4a1a9c08a80c3008a227405f85171d0a16d4292851b00a2135c05242d990a23a1213ec6510cf509a622588f48487045405f80c3008a090c42885e084870b640228677054602fc44e8517022a19cc12191890c02189c72288a1029a030c47a842306f24fe454782692d5216d429c859900f2147c02983251116202413e89d12b9e143428ccc4d2dc221ac5cc450d9cea36fc5c8426980ea01cc939854b0b6a1664445851f283e0c9c134838485b30a8c0228677113a045412188a1029a15e2121c6410485045645080c3008a227415180bf0a2e4c0c286811510a2171208ac89d054602fc28b80450a324c0c28681150ad2030c16c450d817e0a8c2f9850c85b35274353867d0a2e17142da85fd064a222cb2c82d907da17c621185f106f117f6029851f09ae4a0459c8bcf18ae481cb708be718be587c5da45198186011444e867319922a3c28c97bf0b3a01dc66d80190b8a0acc9234519854602fc44e8517008a030c28c8627022a4ca447a85f988460de4b0d9281189a30cc5cc8be7037e0cbc77945f1a50230cc5cc968b17cd0456022889d054602fc28b8641022a143608e81650a1a19ea08ac045017e0a8c44e85170186190428c93030d4e19f432081c70b8a16d42928051022a54dc1e580c7022e051208ac8810229171600d902e8a3319cc6648a8f0a1a00642a580471ee216ec59e450d8b6a1ac2061c89d017e0114151809310a6030c353850d2e9a146400f8f2f281605340c38521114215e22b4c2a30c4e55aa290c1c70c82171228cc8a1113a0a8c05f851710a6030c022850d27d21a9c0b386510f1a5d3433e80a50a32044468f84a48a331904914450d817e01149284115979e481c5f3961b1f65030e02280bf10a6024c44e82a30a2e19cc33b88a111ea0c0c224844727f2061c3008641079a02944318f2902ce146400f8e011115029618f92070419011645280450bf20452022c0bf0dde011400b82a3022a554c0b080a50186053486b9623113a12bc42981c70bea143410785788a2f1eec083450d895601e419084af1b760514a9f85170a12144c1c583cb231e222c404820d053b52ac456420d979e2ff462b8c5f00de2ed208ac8a1114a02fc3778045002e0834a4e8321003e1f34336867d113a214c37686b9054617c42fe80c5053a045422482b7020e4054290851b00a6169c1188883071622bc6268bcf23622ff215bc23d0ed90a76022820d0cda17f406280f50be21bbc00b801f0f9a02fc33e889d10a61bb435c82a302120a7408390150a420144b05831f13722ff46698bb4853b406c7f484bb2c16289c3099047186508363778045002e0294151872f017e214c00f801d0dda22741068449041e3914b6e86790c02152c28680770b76041c80a82b70a3e0304029420f8892083a106c6ef008a005c05282a30e5e1bb444e940f041a08de6268bcf17fa30cc5f38b992c363ba2106c04505461cbc94040a5803e05949b9844707de336c2a54045914a1bbc05f82a3113a011425780a51eb222acb8287990f3615a476e40a58546011425084af113a02fc3768853011e029433e86a7293a19b42fd8321053a07f411b820c8acf52acad8420d838e0834252d60b13724a045fe8c330ace2f9a11bc447094907f62248237062502960229553029a0a8c250808f095e227437681fd022602941b68579a5022ff490392d486db1124b7a40a5913a1bb405f8853054612bc37786b9088e25b415483f7229a085411b822b16724a046328c5718662f9c5cc80a51cc907f602295530546128404780bf10a612bc243889d0dda07f4a03918502ce385c0c2820d162a0c7c5da8c572dc2317c3cf9790841b190408b81451b7601441e541fd8546190405f88530dde1bb444e844712da058c15496590842071c8a6820d064208dc115888b0796144c68740458dde02fc151889d008a3d64b4a90f900323dc40238d95216e28dc3ea85210c8236fc531404591420a8c05f80450cd607f4ac3889d020e1bb4353867d0d7217742bc8afd15de2cdc6328c4d179e2ff462b8c33240e317c35783312422174c2ea806f15262ed44dd890d17ce2c541b68b98921b0cc4528890c95fb07f418f8afd162a044c0764afd95fa4a0258ac3bb00a2341257ec641038e045c2fe85c5aa7e0f2c0a245798f9a011605f889d054608e408386ed0af201142e28bcf17fa30cc9038be72c362d6430380c7152618044dd86410acf29445cc4045817e106c42986ed0546227422488ed008a044c107c0ed2b7d011632086012c4603a4b9493a9046e0114118851b041e14f443d856700f1171605f889d020e1bb415185c52501220e1408a890625218e191807324e6222c28c8ecb04560a1a2e2c6410c02588c9d485c484731db43dd82391aa515e6174889d017e1bbc37686b9054615e430086410226218c4418aef16ee31945e78c571866481cb708c5f173239945498a4f135e26ec6e78ecd292a2ed40768be71cf24c0481681ef2349220e15185790c021bb43208113088e220c1fa830707124a02441c6ed054615e430086410226111c377889d11065ab4adf4883854615e430086412501218e429936b2036120c0fe45798af246249018e1c8af3111c074857924aa38722bcc0bf054619c40fe85788b8b1484028831e8af322743768447018e15e46328bcf18ae)) (q (ReplayFast.packedGroup 6 0x9945778b37189a30cc62f8c110d223b1c5138dcf1ab6291446792af081e05e2132c265031a228c1c343cda5b2302c1b4c7a718a1083e022818d041d0b664518c1a84cb1bb40c6804504ca4cdc9474265831a1bb435c8045041e090c6268c3318be3044b7096bc84871bbc1b486ed209622bc6388237846252e2107cc231f0230720c6c0450dda030c42986ef0d7208dc3a487b11c323fa43c7823d031a228c6a98369079a503c83c904b18662f3c4f98264831b08dc45186ef0dda030c11b87b101e6214c3c7823d008a321c25d8fe90e921ae41e5923f031a0f346a4904b18662f3c4f985c9041d08de02286ed01861ae416c82430a2e38646a984af094a315c6f68236894b14641a184a518ca31346198bfd0e72465a252c85313d612942b3856998ea2f622b3d1a7144e14866ad95fe8a33308c7ed838b073253945eb44af90a6111c0b28db507de0bfc20c85bb11164b9c2b593728487030c0228243095e315c5d68de1181112be28984af18222ed43d585068a27308c6f68ba48a0f31346089207092e16bc63244afa3c222aa132c5c904ca412c5f344a58976406a1e6cbfd1bd22eea1b4c01f008a05943938e1c85b30114453418d80ae1bb4022864d0dde343c0e38185031a01d40c894e10cf25e8408b42438f7a3d8a061c6ed008a030c01884b91136090c1b4889f18c6315439c8bfb2b962f3419882d917662bec4d78a932bfd0da61068dfe8487030c44d8045097200c43768c212b96318c62a8bfb0e72090c44f8c6318aa1ce45e6833105b22ecc0fa8afb1362331c7fe875a85b330c443086b9027612ec7554243981e083424b8bb305b2090c5f283372b0a600a16cd6192ffa2f32151c9bb1b9e0dc469b91a684cb109479c8eab113212ec4e08d250f21090e1dc94e4847308cca30420d8f823d8a061cc69041a030c4558c5d0f462ecc94680be841b0834634420f98665bcc5f3420d81861f2c37688ab1862083437686b9008a318c5fd820f11463152107c8610f4e1ce43d48c0f176604ec25d91a7144e083c65d423790c24c645d6420f8892541a106c045184107f618a8ec482771f0c3ca4131981e42bc1e4412f981e391c62a40c3979a37a463440bf98ea2f92022c2a3017e011437188fb2f2901164528045113a0a8c05f8517018604bc422949d0d4e3f5409888f32d3104c62da85451e0504be4528045192e030c6ca889d1bd25a62061c2a3017e0114be280c30d4e083a061c8a5025e030c33b814d008a4e4405f88452e9a39f404982a32f8a22745e78bfd17ce1094b268809266104be05f80c3008a211493b41218126321caa440c3914a011405f81210186527433585da824322743778236818702fc061841b0546227428b80452f8a211409793c7281e04c409080e911da108c1848379100e586c3388199036222bc5fe836913a25482090c0bf008a211415197c5113a145c0978131278e030c20d8121094212bc0e483cd0486141c0479785101204ec7b083230456144c143413ba5020832098cfd500f20c84444412f817e030c20d82a30242128437780452f8a21142ff820f025e07241218199011e19c4a628806825f02fc02282a32f8a083c09085ff0bea030c20d84a1095e227437786ed0a2e21140978bcf17fa315c19881312f0a4cc4047819916d206c407a81092c363b945f34131901221ec9cb8a93135e2bec5da88590fb504be05f804505465f141078073108a045409085ff11ce030c20d84af113a145c09d801d02c2090c0628211025e04c4144904a82770a8c25084af017e1bbc4228507011e5314a1c81fd0acd0486377889d054602fc28b8045108a030c09086a7293a04ec450866b1faa559c2ed88031eb2022c7b88aed05a60a0c1324121913a1bbc090823791e63d62090c0bf05460114be28121041f3f54b694121808a04840e480bf0546030c20d86ed113a228412181130472083ca07850d046d090e0b09132824302fc15186410c0203a47ea96c72ec1045643e90be81871bbc44e80bf008a048473e80a598ea295a022c8a50186011405f8115014a51c442988510ce619ec35396a8814b045415180c3095612bc44e80bf008a145c121867d0d4e0294252974d0cda23d2052c0c3048617bc3538115280e0a8c25584a1095e011444e80bf0a2e23d40e382d90892580c74285090a2601442d280a50cde528c835837f16d10b66804914f0a41090e0618115017e0a8c257889d008a145c33986771ea2053412196b3084614646fa850c84870a8c02280c30ce63d4405f85b50126166408a84af113a145c320852300a23b5c05241158546030c2508045017e227408a885310a20474981902e822b0a8c06184ab113a02fc02285172652045433e86a7293a17ec12185210ad217c447a4243a65202fc1518243088e4fb4a9b9563022e56cc9964243a6525c847c28116822b011499482a3018612bc44e80bf0a2e19cc33b8f510b3203ac0b185b52a6e558c08a85f92d65045632085210a46031c0288567179e481c5f3832f2371030e45082430d4a1a9c08a80c3008a02fc2bc82d911e9143628688ae8af30454121867d0af2129435286a70186227405f80450546145c336c4231d0a17cc457904b0b8a1436954850d0bfb39d45e345f3989a2f3c5fe8b992cf24c7c8cc45c5846a528a252c89d008a15a425245799142) (ReplayFast.packedGroup 6 0x24140618d9b024221ba3e5c8ab114631ba3cacf0b10cd1dd6347892885ab0b5415945f9899217e2397cc7919d21bb611a95028ca300fc01d933f1635185e49a890901fe2a422fcc6c3234d17de5fc842517c517c6adb8bde8bb7217c4374569845e019a106cc690bee31520a7cc11092e315a09bcc19191a3112090c0c3008a04dc01884b9289e21841848cd711d6053c10681212bc6201c3d988c11ae215ac417861d0cee01cc95f420d826e030c0a780450062218425c944f061a05e44758093229e22dc30e414f8186011409b803110c212e4a27830d02f2024c0a7812125223d020a7c093008a04dc01888610186513c18684b902f2453ca05814f0f7e321a0e2c6ed17e5053e430944f11d6335c224820d258e015c4619463199d04de0618569089207140228c23189a1a4406185db0ad2111c5fe8d671532248454689c3152626ec1fe83111e8630cc475842316ee2cdc5778be7066e0f749f7814d173219dc09b92e10be23fd470581bb18be334c62b8bb5029e304431a80510c2e149443d9784826f19ec2238bfd061a0c44049940b0ca205e468f861b0376334c09b81391e522ed22b4c8ef11ea214c4824519803e17e20e2c519038a21742ed80c32e9a15a47c28ff511d617c432647279ab6271436345f1824221d4af141c58186071428cc0c30be2214cba685190ddf19ac32646c787fa53da28cc0c30bb61b1c2f888530a323e12376cbdd18923114405953c8be3030c2f885db0d8e36cc9ad46c79862214cba685688d632fcc2128bdc8ce331547208c0e8be3030c22385f1088e030c92e466d9c662dd22fcc4d12901176e06180450c06176c2fc928f088e17c463445fb98ca1cfc2e4869116ee2cdc5778c57240e5214a028a9306760ce46e792690bde24e48d28ea88bf3030c2fd85f910a65d34335c8af114631c22fcc0c3038a011406185db0bf206ec2fd866b18ba17240498f43269a0c146258bfb18c61cfc45588af25b61e8c1c58bcd1a462eca335cc2110a65d3411545fb8bb6030c2fd88532e9a19361af8e750bff22bc1cc8bde8bf7176ca0945f98186111c2f885db282622ac62e87a31766228c5e688af07260e2c8fb8be48beb504c6f4818c8be3214c47a45ef8d8e4b0a2edc0450c06024c061944f1b6634fc4308449061a05e4a6185ef0bb631346118bfd18ca315c5f392070b921ce434894108bdf513c186809302421db484845db91561e6496345798af23cbc1c44579870257c41c4455ba7b64b2a28cc0931dee321a0bcc01f0f2e120c9f440c3808a1bbc0619695002e00640bc90e3006105e637780c30ec61bb4a7f804520061ae47ac81791dba31d452b946b07ab156c6f49196841f365469c97c082f3030cb4a86ef002e0064011884b1b1d030e061817907aa0114018820f159a217411e88b50f1d0f560618179041e33cc3768c310d72030c73e8179041e33cc1ea8bfb008a00c415b885d2b0a2f945d996e91ace0cdc1ca82a31525129601d8eae87ab030c0bc8045041e33cc61042b78f822162107c0450062217437786ed061a0c246438f41100e1efca10418d91462f320bcc0450dda05e435c80c31cfa4a3c1078107031a112415b8c2d1bd222ac5e087a329e22e9a15bc0450dda05e435c80c31cfa4a3c1078107056e0634224836507aa159c45588af0f421e8c1d284a520262ef2252cd8d094a156c28c45679cea37a45fa88a317750f5695e973f152636346f48a1d1b9e2e4c5e48e8d21d622bc1ea83b729e2031c07a94e0856f011435c86ed018639f4947818d0892307445587a10f4630045d28b1529e23e0a0c6c22b0ad20adc1af818d115622bc3d18775074a31c428c9012831b469c4578a270732356c0c6435f98ea2f8215bcc7517a508ae63a8bd6841f24149e38c5d18422dcc5998aeb189630c45fd8be52dd2156c1cc833727990636ae18d6682f3011437680c310ba39f437786b9031a083c6268c3318462ff42e486911ace2a340bc82b7047a42443c7420f81863fa442e88ab115e1e641cc878f047a31ca0c6c0c3008a1bb473e86ef0d722414566830d190e578c7a08799101212ec4558c3318462ff42e4860b07fa3ebc46641799b9632746198be70c16109425d8f412d6a08548478bb481870114061885302f200c476d8cf282f3030c3768045031a041c0bc820f251e08ac6c68b8b115e31d41d78bd9162a2e9a115c18d0dda0114107928f02f2030c08386b904560d0c1af88af11560f543d18d8d07321464252873f0ab62fe228cc8af1b1a0e64252919717422e1458a8bd2895f356c45195fe894b2eac5c78b1517b90f566c68399075e2e4c5f08b15175d0d7e4578c75075e0ec45eb8ba5162a2e22115c045031a1bb4107928f0186214c82588af071631c47f99600841f05e427686ed031a011417486b904562cdc5bb8c65189a30cc62f8c230e7e1a442e4820f179e228c62b948515262a5c50e8dcf148e417c8d38703255e132464c420f8d22317c6198b77166e2bbc7178a93152e373c8738a47041e469a121cc2d1bd22f0445182379cea30aa115c0c3088e05e4376818d020e090c25788a3115e22ac1c594ab064608dc940811700a20f549ac8289060e08ac5be83ed00ea0d7c93c4265983a39d460d420f898e132419a8333234a242495781b714161a3c9b34179831a1bb417486b9041e))) (q (q (ReplayFast.packedGroup 6 0x308c348812109aa13846348c1118be524c225825f18ad004608880c30546044409080c30022041c0ef9698820f00443a48111189a0114611869117ce003c09080c3040604744288f850846228ca5496e12c3638bc54c892108c20c540838caf1a3d041e0b385990b26041c33d888b02c62092008c111001e048402280112d32216c2a28d6326723614673816302ca0fac0968a7c8023044462b8c4d008a308c348800f0242030c903811d04de004462f8e2918221464a40801d10c509be62b816709aa317c608879d0a0d080e0888c6882cf1384b4c4111801e048406187cd02224d547c282031e861e5424a81bb02ce097c68f93fb2a4a04341bf85390b221504bd286ef04de079415a82d304e3209c445426f8ede0804718425f81864d543ca84950376048402284d50b32136c2c993e90ce619eca3c8a791c260584412888b0ee20c9c137825f0709059e08880c3001e1f349aa8f8504063d0c3ca84950376011409093d9095e347c9fd9525021a0df429c85910dde147c02981670cee29e4a4486b7105a0654138416780a6061c64f816724e609c6445827106c61432257d3551f0a3d0c3ca8495008a13542cc86ef27d219cc33d9479003a29e4a44818702c2229c0e38b65076e0d8c0a082632649125627083e79aae14e49fd42e59ac6325c24a816105c9080e061800f0f9a20bc088c7cd001e030c0888445265248e442885a11a3e0434a0988a323d9077e42d92971e850446335811082731ec43c641118f9a003c022811110b615146b193391b0a339c0b1816507d60244096cfd51949044600780c303be186c68f804527b21f3409088a71912218c00e8111290204e409683e7040614e4339856f0b4a2144257420388320d8c7ff820287cf2f5c1cc8fda83bf00443e6800f09aa4bc41af4011808a003c06193d90f9a048491c84e110be3a4425a8d1f0c363d0c431801d2a3a077c088878d114e04e40968d2706c60f9c00848638242030c0228091199229e415995a51ff24e12417d35520123e123e6c00f0242030c16c46ef808a194cb9346c3842a0dba1f1c3e3188d139e1b288e2895f3ff46258c6318aa303c24b87a70b5d0b6600b84e6823b003c09080c3023a139a007c0c3008a003c25786c3251e215447582d90dde31a216cc6c305b11e562a2885b092a19ec0b0901e8ddf151467191471eaa3ccc3c746c38186003c25786c310b64ce42a29147100e51a400e84948d87030c090800f0dde12bc36192e107b2005c457838b2b251bbe3358121001e17e478b46c391ea473c477461783c608fa2fdcc19177e46645c445f990aa363a257c00f0242030c02284af0bf65a62257c00f024217e425745fb90b6151464a867b14f2058caad45f986ca111499c8a56895f003c06184af10b63a3c7a144af824231d496942e5957a1ada147c92d1252243c30b80ff2469090e0ad83e0801f030c022800f051e4a3c1218be705474ca422288ef120a214416c4243808a0a3c0078c23189a30cc1218a2718be17e4632873f0d2219541518bcf1146319439f85c90d222cdc5778c570bf6521441b8a93152a28749348a6b1d2e280c9628ce085b30484b4c42a39c5e0cbc8738a92851f030c0908045001e31346198c230d220b64151828f17fa359c5498a1d1d2e5a6442f8f4311464fe40a7428f8546030c16c8423008a003c6198c4d18461a44090824314864abc51389d118ca172432a87cd088a2f9cb4c857b1146315c14794850e720e5c1ca8a93151a26945cc8bb5143a0d9c3de8e970c22121c0a784bb0b6a50aa147cc650b921a445bb8b3715de315c90394850e722a4c54a9269143a29ac50189391d2e4aec82f92c5125a0a3c3fb42a381860b642118045001e30cc6268c230d2204841218a43255e31942e48b77166e2bbc5e78e2f15262a3450e89c32ada45041518bfd2c8a5a641498295052215ec88c42d991ea23bc4258904854701140078c23189a1a445e78e2f152628748a08c330b9255b44d796e10186090c52192af13a226e45bb8b3715de1f34425932911ea2f9cb0d8423065e490c15192f3262a0bb43619118848731940228c230d22356c71794852951003e41782430dde030c41782d905ca048445788ab07161e54441800f1cea363445185c9018606ec0228c6f2bfe52ac96c9581172212bc4288a930b6a01445138a1d10f9003e441857b115617241b2804515c62cac623973f257a2fdc4318d8d15262a345138a43143a4abc74b88a32b0e31444d287a709220cfc19e800f122227c44a884cd02061842441c8ab115e030c0dd92a90f42412c457838b0b92030c6c683a517022f345dd8bc5177a014442883fd0d2216d44678a93143a373c43ece8d1d2e031c24392008f2b3c5c451879490d754cc00b95928f2b22bc3ca83a5235a0e2c8f94867988e39d46224863808a12ba417c2e50242030c77b882f1096218c37688a32095218e42580c311ea22bc4558da327f247841d78bac905f24146cd90708a2749f464a42d985ca01142898c1d1bd22efc73a82d88a27011409080c3105e24144258513115e0ebc6d18ba48a271ef4289482f9b36400a377c2e506ca04840619329088a23bc97b890485cb1bbc09080c305ca02fc425826885cb1f34455866b0242212c0618799294229b463a8bdf1bd21ea45dc8b9f0ad2024417295a48f9b) (ReplayFast.packedGroup 6 0x309427680a5105e313c43e89af149e33d43cc8e03176e219444b91150b96310c25c825117fe18dc5cd840315cd21f644988658d221792417c82f18d5218e1a187a71e7920be20684ed014a309462c89af149e20bc7b58bb7074207d4701924919e920be4d78a1d173636f478448299956308a413d0ab070a0e0c372808c8f9b4a943a288188f9748ec19988190f2b1d1c4f0472f881a4702377c67f0d76317454d8c0f0fae192c02886ef17ca2a6c60787370ba205dc197928530061bde25d93808ddf19fc44f8bcd077e1aec37d811118ba2a6c3778c0f01ea1bce32593d51f291bbe2e8873721d6289c6948d5b13c24ae41a488ce8dc72f64a9e8bee8d8f1184231831916f11ade7998ae48cdf245c4f885c921d6182c757800b099919ae26984a30a3d176e6118cab0bc2179a24fc49f0036133c2ed4237846e30b22fcc6f3001e1bda2fac5cb187d17ce2f093f10bcd17862e585c9184d045e01081ff1146378c00c811709aa4ef22edc5b10a3d045e02181170af307fc11682848adf3df411a947e8a7329349c181ef10ca356c39c86af1cca58941a3841513c224b485c90768a27165c2d187328a0f0c9c17f830307d914062e58c42804f287c69489f914861404013870a84a3136c463825111fa31aa128c4db006205dc05e8bff196a2fa444d8c59118e100c6128c4f0d223a8c549833112060e347f482511b86545a26dc3bd09b602f488983c317a22fa461283c717362ffc1fc8cb90a0e30d226dc3c317a230941de8be9065e0f1c5cd838b1886172c20686871c5644fc4d584db1349141e5e88be9065e2e6c61280bd17fe0fe471589ab193a399c07a8d8720c9136e44f8bd1077a2fa41978c25078e2e6c06a889b18b21cdc39c8c6118ce46f42068687056e313c715930d136647d469990f3182512d68038db12e6512be20684311c5e0b249848a98892b0e8c206868714410f9e1d1843120160d7e4dd82c8868b1744974419f97fa2d645e7419d842a1e42099c19f033a0dca090c33920c50296612980118b101160a78c22801f011400786e3014a00c447c8fcf21da080c7488f0b008a003c37180a500623f3c25c88f90406112a08ec67d11a502960998121001e1b8c052811d11d504860998120856b0e5c5cc4133814a003c37181332792029409982b5001e1b8c9e388eb108a21ba15ac00f0dc6576c05f4167903e2c944444133814a003c47d816701260ad499c844b0bea003c371809310b604cc376832b9bda2eca172c5b31f1d0ad62a2885b001e1b8c67396890cf6559c9a54167801e23ec05286e302ce041c437420fa7da022c107418d91462d1a083c85d2e9902960c68107014a5d7463442a394f625aa0cdc19b02de4642083c0a5020e5a620c6c0a50243003c47d8c68814b003c3718121014a0ad40c6935511d506360c6812105460ad20c6c121056a0634bae8c30831b029400786e302420ad4748804511d65d7462e873f05ca19f4b978a93143a22bc61085c90bce269ca09834503190b962ce9763001d0ae65c28b5517750ad60528121020e003c37185e111d50a8ebae8c628533532c6a040a5820e048400786e304fa0294bae80be85032044409892c84fb1114477425f963a22aa090c00f11f60484631412f8036005c00c8a768243048400788fb008a041c5fd8c2107fa22bc1d28399075e2f345f28bb30f96541c39782351e163ff462a960f2a5e1ce45498a4f025d0486090800f11f617d2090c25f001e1b8c42f9329024109be1cc8be484bf041c00788fb10dd077e1fc90e5147d041e00786e3020e09f4101826f008a077c12f8c2318ca30cc62f8be717fa172439f8337134a269c54689c718d2214c47884230d8d09f622488ee84df59ac6ba425f801e1b8c08381df040606ec1af80bf10a623c4181888f0b7e19ac978420390c223aa0efc107001e1b8c8f84107801e23ec0838c6882f3121c3cc8770820f059c083800f265623ec6c68b96820f011400788fb020e05e40ef8203265e0a645e74203801e1b8cba6830f0892024c2bc41df801e1b8c0bc974d061e23ec5ba838b115e31a20bcc00f11f631a40b3c00f024323ec05f4107808a003c47d80930dc634fc430944f2e9a0c340bc94c31ffa02fc6118c6518662f9c5fe8c570b920cdc9cb87392505030e19b8bfa801f003c44d8045001e04840618031020e43b4099c5f90a8a3fb40998e06820f003c44d8106825b120c27141118f8232d2083c107001e011401881210186366c743886e820f011400780310242030c9ec84b511ee4f7425c81070896239421181111d16059c09685a5012214e433786b7032a227c06281092ba504b600b940b025a4fa20b3c829008a12e433b8673025a024429c816100f2077c44f841b02cd077e02284b900621f04289416786560ae2096c0171632152a088c045001e12e447b8bfb01863ff4083842304fa0534007964d02ed041e00780450062048406188ef11ea23dc2ed401193b61842007c00f0186041c090811100225a64022885b05c904764228c68820f0444626804518461a440088bfd001e048406187cd26aa3e1421181071a3e4fec2a0811d037620bc6b383fd2a4a04341be837f153229f45cc85f3124206fc8148465075a0c545da81ff050104763e6800f00220f9c083c00f018600443e693551f0a04446328c4d008a)) (q (ReplayFast.packedGroup 6 0x318c19792ea9c0338947074cc98d7e3b8a588d3911992023a084c8fd2f26226c44e889f0062237c46d86ff084620c41c193d30212045c0478543162201d466d937a9beb3e7c43e4deb9b9e28742f085f32de1378e9cc9440958b172c95c85e50926034c0658ac49bc34a5cacc81169ba71a049068f929b7b1d048534dbb89a6128428d4db598da5cd45fe4db389be36b630d86e51b2f187c639861a9b1f045c11f97868ff715aca3287fa9b131afc60c4d8598b2311435f8c389ae31ce463140918c46187426c8652811f024404781168ff71fec3c64d57814a55da6a9d1bf272d3526343954c9a7720742de88869a733ccc9104d37846a1ef49104d2b984a2edc5cd8bd10ed20e9c75e4d278c6e231a692cc230d0e3102427c84f109a045a691d11d0c45347e26b901a83b7271c51a8a9307ba0f6c33088d303b611ec2ab82c32101345639c8737172a536c5c94d0f8f7a08fa681c74b18d933fe61f8c31179a2e5c62586bb037e1a047704a91988a41ec5484cf38b7e3d82675cbef066e2f62674c3b72141230646086e70d564c9a670c84b2249335e47d86e711e1335632380510081333e2e5940299774d1c685928a8217134408545c58892171408b4cb993b22a3265ac0511ba5019e376806719b231e2657c6f1022d32ae01d803d1b022c2a653c8db05fa237a652c7b90f82345264fc1170dd24f2264cc6cf1e49325e47989a5135632361a183f906a232347f584a8992b2ea457d8c38991b375460d426d9376269c39b826c96c3402447685a311dd2ac604984509507125c5c34a739436179a531c5d10cc528f62e88efa946701445584a1797d6300c5c38e9b17a9273634c881111951dfe92685e48ec701248ed45719036200225fc0f906ed0b7e44a8333066a243c8528939107e1dfa08bc017022e5a6210bc1ef21722782097c2df0651022e4cd804783720bba020c5bf0faa148a01bc8dd21264c12011c331298d006e4ad89db024e183c0d886b92915006694586cf212d005e00c80170036008c00d8019002e00dc519812e806f22742b892d329fe006400d8017008e010401b8a7312ea1d8c54185c9042e192c531808b2a2e003c5b0867f0d763bea10bc0190036005c0238041006e29cc3e88c8c825f00dc53987d10032006c00b804700823252045c0fd042e448201bc89d006d01c672f832f2c5900de2b892d30036006400b89cd006e2a0c44d8a3d092e022c3cc87b90fa63b7401897c10e6e2d842e580710d0e389473d85e53066202c40a81d114320cec0978cf713b2377ca3386b9098612fc82d866080e3006400d80171506022c3dc803116c2226c51e8edd0ae24b4c3e997c12a2e172c1ca8737092e006c00c8017142e273401b868714b638942f29833107a205450c8a1f143a0cec6908cf7198e262c5498dd728ce3b2436a84bf00e1083e2e58eb12761022e00c801b002e2a0c44d8a3d092e15c4969808b16c2172c1078edd0e6e227c6ca832f0f271a1cc01408b8032006c00b804701161e4c0184c958c66323644d93bc8ae322742b84a338c5240622b8c0190036005c5418a331a060ef49f6808b19fe36546468a6301aa0e8c02380410ae253fc64a8031192e25d431986f50c35325e00c801b002e2a0c5b085cb2f824fb40458cff1b2a29cc5599508992b006400d8017008e022c3dc87928ae3006400d8017150628cc6468a6327da022c67f8d95008e32543dc8570992b545c00c801b002e2a0c76e803116c21b3c34385c901aa006400d8017008e01046e684c514e625d4949876292eb19144ba4a33a7da022c67f8d95191a298c1d1801b0032005c00788f72f662d8488b8a32991b006c00c8017077e564a540c431071a0cbc39749758fa2497a107c019003625d208bc01b0032005c4578c75075e0e941078a80821718d402883c10216045c0234c898d223092021c10b14ca010a639c61901e531c63198b9f89b21efc5bec61b0b8603ca5bcc0d30bcd2da682988da967b521c81a4a319b5a543c892406798f2137c11a87b700ce1bb4a2f8a311ef251749f647cda6ca40dc6fd47cb8b42148a244c52d106a1fca1a4cb5f001e2dea0becd5b1a52172c97a88cb0bca0b3c0be856112522454032894913d229c42448b3d01b20d243e587cd13c12cf600580af194d122669485cb0bca15844ef8497091220643e580d9015e02b44f087eb25991f2e69485e50ac245043e58908964b002c05692cd2432161c2994b218d8a1aec5f4800f17b52c7684c8aa496334de46e04afda49637aa573d00f001e25b2572c6bf28752af611d878e95232e448a19664951f52949f64a7d9a424ec2371cc2f10161b8a53bc47f254d29b66eb8bd894af30a42e48c18946f1b146cb4a219b4e359a4f9c6cf234d23ce88a800f0bc1239621183ed13d5138e27194e9012623ca2f0c8e50bc230524f5d11326a651b24b6cc39101630f24b5cb2d184d24362188bda91e72134a8648e58bc23dfa471cb8b1d7e30a2461c4771c1104a64ae812891831b9c3954863865e218a441c40d25b921f692993cf07dd21966eb843110d22a82431c3f91b123952417cf1128da23723bacc590eea218c636477589da02946128c59143a31ac4178c4f10fa07d40f781f7176e1f4c4328c2516f62cec57991150b96430462182510c6e2e6c06a90f30d261dd243eca1d18b2) (q (ReplayFast.packedGroup 6 0x2ecc44e8c2119863a5c027874d242118fe37788b50dde1f045d987b318aa1e6431f82c517ca227ca4f8bcd18c60e3c0fa978d14aa26d467c8d9d17f51bbe638863f181e18dc37788c71136527c44e83c718aa37fc6318ffd2766308468c8c4a8ddf227c5e68c710c7e003c61f88f918961a047178a93143a226c44e8e7d184118fe44f863e8dc736bc1a8463f858a2f945e6832f18d618dc5b98b3315d652341c6889b18aa0b242068d4b135e356c44e88cd18424a7c84d455b83ea0ca6164840d1fbd0b1631b8c7d09c213ca097c1e72461013e5b98b3315d6091c1a1800f187e1a047c98a93152a2a644d78a6b124204bc631804f07160f1c1de8b9717ca3f2c0df840d27de39e406880c92a4211a472e842f085a0c7444d8fdb133631544c792a503de33b43fb404f825e318c0078c3f181e3e4c5498a1d0c7e26bc4ac8b7316662bac123889b113a31546108739009e172c5cb8e050513227461086fb051104be0078c3f181e3e4c5498a1d0c7e26bc4ac87d716e62ccc57586fb048e0b1444d889d18aa3084027840d172e014409781e71cf22f94144c111196a1bbc618412f85120a145438301065204bc03b880528ca156a162c00f187e3e4c5498a1d153224844d786810fae2ccc57586fb048e0d0c1c583c7077a2e5c5f29265037e103467f832f184254842348351245e550c450842d058a0c7462e8c55133e241c0f790b9280518fe325863f172e499461045698ee6148644e803087cf447c6274239801e31aa108d1710ec107164278790830f3b4c5c183a3177105165ee8b2117b1030e44e806d80621f0410882391b46003c05e80310f8201b41e38117028a030c44f8211001e370c3c68e77097605340e241458f820f1c3248f530dc203ac73b867328f2061c3928144838b1c544f581c50a42289c54f81231b3e1b8a108c0311062213c018811100da0f1c01887c1001e02f4061864904a23ff40bb95fb105d030e00780bd1206349c061412b9e523662061cc551ffa35c40618c2118625014625406d825600c403683e70422213ca7542118fd201541f3889f006201b4088812b0f820a1c14182110ad22992108c031042257f403b88830c5e1b7c6c3882311a23cba441c38b001e02f44f5940f20ca57fc8828f4d1ab623146a543e7806201b409587c104660f9a3f4c03100da04ac3e0832307cf00c40d6cdc3022d01b644f80310f82003c05e81ad00aa01b41de82352462386c76582db042101b6a07806d159e2d5c58b8c25182a2e241f38bbe80db01b45e88bbb17023d1c5e0917b177101b64f5806d17fe2e6c0528c3513fa2fa2036d40f00da2b3c5ab8b17182a2e241f3c3e717ad01b6a07806d1c7a03543f4902b110538f657f8b3f156e2e545c38b9117160b2439787391016125c2e48ce48fd3103406a8e2b274a220c4d78c2f0fd22fba0d6c89f205204ac01887c1001e02f40d6864511fa16fc463884f0f1e099c44741adb01a57fc5498a8d1a42411439c880b205a06b471e8bec835b06b4614832d178106b66908a1d0b92269c0d68ee70d8a1fba816cb89170a2e3c5c08b8b06625012814c0310f82003c05e82510c8a4192095cffd113e003c05e8bcd18422e5c06a812b17f5030e0618be4a04b137c3c642039b36080c08b50238dce23aa80ec32f095f0e842575019a7e24e6a809cb9b1c6b38d49a4402597da2e145f58ba1004a2fd2805c43722ed32ce71b85e515062e424abd1290d1232cc4ab4ff7a0063fdc5c0500387460eb45ce4fff8de20f4a7f9c67f1cf93a167428c249fdb1afc7c44feb97e22fb45c2926517753f6e29694ba9f9f0c248c7812d0e013ece42a8f4f0bf22d8480e859f1d153ebe35c8dde9e370cc44d4493f898a3c6c71d486b927e2dfa1ecc3d910d53e7e2128ea49f1f0efc22294d3070536266c48c169f0f30e42e58c1a9f0b2e242e58b8c9f072f642e88bda9f0330ac5f78bc1174e008c6164f7f98122ef45f58ba30046302a7b8cc1b17da2e9460e8023177d083e33f820e9ecf2e841988b9c9ec710ac5f84f5997421eac5f540c5818a023a7aacf470fba1ce45ca8e2b183d3d36a0790ef17a50ae65e982b917d93d1e8958bc6833b12ec0ce4c97978e2fd41988c969e872ffc1988bd08a0314046124e95a43a30e2136d40f135e09b474a4f3d861e0c044444f298c661efc26c91a31b2f168c6cb4a078b0e0a5c4cb8a0701121b5498e43f19ab6277c467866307ee05341f84f259762202c5d64f179dc623b2785ccf517d52a0e5418b88963b2c748084f09a7964f1c08b4f0597824164362800f17a13c0e16d83269df726ec6694ef3864e222a071c0e3011d3ba628195729dcb1ba408b4ee38b4617e2770c59f022d3b76586838b077a3b72008c01113513b764578c6c961b08d43de8b0c9d9700848434ec58f3a456a423c8471092045a75ed20d11953abe3438c3e9d532f0c5e88bb917822efc367868716112cb65968f3b17b5123e485848f12553a9619b9259207d342642b8d088ad72004403856b0a913a6e8338dd69d233d9408b4e8f881a4e82746c4431e8d3a1633f8c428697293c50e89a719ea0d2c2f54e7d981e330c62a4e4788a20fb270cd2af0e060564502c57d140932f65e28c29197a2e3a704cbc3186e4a4c5c64d9d9b3a382470bc447022d38266ce94c1022d381e5e68be518ba) (ReplayFast.packedGroup 6 0x5dcb8d8a7f1c7a2ff444e971b11362fd40bb8bf317a602dc0078a1317de2fcc5f886bb17da5c6c717929515262a5c5c28a1d1b9e291c9ab8cc3234e1c0c2438beb0976169c03487d10c96146a509c00f02ee227444f8a1327261bc47178a93143a44b47f54a1394263a3a750c3831172523a747d46b10e22fea05bce3d17fa2274b8d8bed02ee2fcc5e98e8f17de02dc37ac89d058a18dc08680310c3e42ac2cf86f49d1f2ffc44e8bed11362fd40bb8ac7169e2c3c2e486c51b3e108c73e8b85077e0e0c07a9121144e373c6948d5b247645049ab923d1e7e4a1a73ec89d17da0cb40bb4e77821e188a0dac6cb036938f65e98e379c6e38f473b8bf71cfa228c73a8bf49cef38f473b8e7d9b7e2eea73bc2352a0e51fc3de8bfa9c7b37a45c283bb1776228c5fa88ab1cea1e642b78bf69c6f2e8445783a91776228c82a417d9a5205f495c4dff877632d631a8cb486ab0cd4067835493073b944774229930608a2247d1230eb61d640f7848e9bb718b46d64dc78c6242aa6d7c4ef0bc9367639b893e817b00a405e46c7875a1b1a0efc33103bd24de8728936992f3fdc64b4149858a05221afc38d06bd255e06989569ae30cbc7504b298c062ca264cc73f1931349e3b9907290c70e344314a77804229da68cc3a31d1d122639f848884a3003c1284cff90aa3b5a08ac30502290596421901e82bf21543ff408f82be023a087c10f011d037606e808e81c3038404740df81be023a077c165011d02a6054808e803f007c0774169803e05a20b5c01f02d5007600e8168822700740894cc997124bd45c64ca597521a1c5d2462189aa18d43104c9f8cfe4a72083c0930bf2041a644c0b3172d318e5758b3316e631ac0598bcd172e2f94a4690e918412ee60598cfe965346ecb7b860f1c7603f45c34b21a78e327a543c8f911de23b442e8ee49443305c5f68b891ab230624fec6cf08622f62483ceaf1841220eaaf8c1c90df4e5cb8d48599912313a413c6911c6d208e5948c7b011d05860b0808e8fd3128c8ab47b38c5a371a144c6030df61aec14495908167227c5e6804f113a02cc61f8c210d0e172c0348c0f18ba226c62a879d068f1cdc24b9833069639ec549834725e91e1e7178176829304341df80572a76227c0a44729821a209a260c73f14f641b2144c00f187d04c63408cc882130fc454f40698c96013c62e8729078e3e8c0348be5113622740bb8c55184202cc2068737187e0a242e592f518962a4c54688f9134e3484635833117f6042435c86cf215630c2034c89b02ee04c40278c5d18aa1cdc2608c3f0e52091c5998aeb081a0cbc1c68e2f00d21b8c5498a99018e07dc0f789a712423dcc85c81b10c7f267c17744c1809e1302098c04f026218fa1e4c39507910d7e1af92428ab70e542ad47299766013c62e8b7316662bac44d8c550f3e227c5e6840d074207d4be5889d184202cc3948c3e8ec32dd422288f911de23b4374934c8e53172c97a868715261b8c4d79241269e0cd4377d28906b118fe61f84c1913a02ca05ec6630cc205c42378ca0809f130450e889d113e3084549804f18d62f34648840d10124bd461f80bd11362fec9318ffc898305dc8db9213068613040278c6b0c7e30c43b9811916e62ccc57585dd0dde121c24b8c0f0c96240c3b08c3f017a56e41e38111146601445f287292a8e2a023b0c40d0b921b3c98392f5086210d42198a93151a373c6b9866e8ddf18fc61885c90bca19f42ee8749068613040278c6b0d0e240c61f80bd17f656e465280c310b25c2c43744c1809e31ac31f86ef077e227444d913d1842572c62a8c0f092e227c08884c10bca1a1c61f80bd2b7113063778aeb16e618fc618804f18d6227461083bf227a303c44d8c55092e227c5e6874d189604445d98649118e1e64ae58b331432287c50e8dcb198e2a4c26090d9102a205c1d097d88e9b1a449ab8715943a4b8a377c04f18d62dcc5998aeb17ca523444d8c550dde0e2c1e383c517662f342adc32f0ab51bbe31f8be51136315444e8c21227a303c24b804f18d630c437786491896376c65893568ddf2f9444d8c55009e52346358b7316662bac44f88c7179a1f04197838d0ab62eca2f9c32f03ea2694a8845ef865e07d488741318d0e484a027c00f187e013c31f8c310ba204c432494db113e226c6318ffd179a315439c8c911526293c70283bf0222231c5d987992f1904c644d8c4b0bde2f940078c3f0d023154098838b078e0f145d983c9179904c662585ef009e003c44e8c21227a30fc62586810bba39f451081308bdf003c61f8681113a30842f7864b113639f444f8a1d25c62f322f7c04f113a30841df800f187e1a0444f889b118e2f343df8e2f1b4e39f2027c00f187e18fc47c8c4b0d02013c2f783bf16ea1114377889b0f0e08d43cc8c5511ea2ecc44f85f9179a166c71793bb1de117be1e8889d02610f26206832f1dd904c65f2863f187e312c3408c310d76174408c8b7315d630842f98a2714864d0c1e485ef244e1c1438180f501fe12ec0d885a70e2a3a5c24381311f2a520a38aca19143a276454986610cc64bd42a98159081e44c22f9cc21187e312c3408b7316662bac694817d0be51bbe5ba8445047a0e0ca7193ed2a5a1e32027d1b7001e30fc47c8c4b0d022fec0bb8e2f152626bc50e8331068618fc61885d115f6))))) (q (q (q (ReplayFast.packedGroup 6 0x227c63b43c58c8622a444e8ddb006225b43438e37078a39ce20694a89c6f0efc3218ffd11ee37dc73943c5a01e5f6c3a586b921563a52151cf25240e3144ac3902b0546087c1e28c77110a38dc807800f113a25b46ed8f87134a2a345784e37a0562d9c56f8b272c820d7a6cbcf6b1bee23dc37a47e7913a376a321cc512b0e314c408881316ce2c9c32486370c86192c73e95811c7a376c0188d991eb21724262896d1b2e38dc6e68a27145602bc69489df14ba4d5c33080bd0fce075c3c24e739ffa23dc73987991f4250ca739c89d1bb600c44b686871f0e3144ac38f25191e314c739821504323aec32486370c9641ec6cb8e3d1b32289c9bb89df1dab1f9c3304ebb96ea04bc7fe88f7113a00c47c38c512b0e376c629881110262d9c56f8b27113e231c63b87d1070a0cc46aa8d9901ea043453d89ab1c7a289c91981de9ce73ff447b889d00623e1c62895871bb6314c75d889f118e31dc3e88f8f1b3204bc96d8331188a29ec9d98a591ce638f275dc6490c6e192c83d8e3d127e3662151d207113a00c47c38c512b0e3c946478c531ffa40ac10f8fb3201e23dc15186490c6e192c83d8e3d1b3250cc49f42a3913e231c442879914f60a8c52c84231daa3aea7d9cf252056481c44e8ddb006225b43438b6715be2c9c80e94a89ee7003c44f84b900da017c0974f598d8a41ec007900e9e5f213c812810e8f2b0ce43ca4f199fd2045a021c4df09c2010a778c3a5114a31da73ece7d18893bb6409880b04d53b0e30186c52b0639f64058c489c9b1b6478c4e3d985e202c6154e378bc2600c4d4849713b6365a6edcc1f1016306a6cccc0d101630226cbd07b2cfd358644f9206991f3c941d783a117fd31deb2a8bc697ff05dc9034bfb972a202c5c848f19dca23c25f7c6e517dd2fde3dd85b5110d2fc600e81692e392fbe31284e10c350b0619282c097db02c48e6443f9b6e20f421f4bd3a8fe0e02034c069170b2f4c5c24beb8f6e5f225e9c12f1c6e2ff25c2cbbb025e2ff47268bd280d304bc5fe806917d6228c5c24ba1a442059c7994b859c822fd2034c0690f322e122b3c6d51d8501a60348bf7025e159c5fe4b85825e579a578c40d25e92b1e40b892c80d301a45fd48d19b3213646cb8c8e80d323444ae8069025e2ff45188d611709257626c8dda91a325744684a23897602524aec12f18ea2ff2468ce3d17dd0ae606a9018851f527c7d9412f804a2fea05bc59b0bf1009644d8f731e5e1ee40128b85016e2fd444e8bed051e2d3c5878343081a0cbc1c683c91c5e3f0c3718ba1152652bc7b58a1d17e64d5c778812b17dd02de7978bd3058a3f7a012cbf5004a3cbc3dc828f12ba227c47e8bbb118e04bc5e980b7077a2fbcb1c8c7111a238ba097c89d17da227c5dd80d5051e3f0a012c0250c8a192c563402597d60094324863717de2bc45f9889d17da125c9ab8a1d15260a3c44f9732804b22745f6828f1e5e2e1402a8ac7113e18bc5dd8bef2b8a392c51189b511360094b988d19025e0ae2563cb8512bb39f45f948d195262b1c5a78b0f17d63d64916428f9dda1774b8c889f051d21a607b80cb0bd22574092428f9e5e0a3c3dc8bfa851f2eec5f98f2f158e2d3c587828f17de18bc9d98db317fe1a1c5f886df1b0e234407a8c7717a627ac1c68869059131de797810f14ca2fea147cc770b92180c5dd8f2f158e2d3c58786870d361a645f8800f17fe3fdc7f58bd313d6503c7e5838d05920ca410a81cd135e26ec6e7878f210e4c04418846b051e237484992f29fef2eec5c293a5016d31de79786450d0e2fc47d58bef18ee0d9405b4fab89b23eaa7f5c36526563f7e05b8bee98ef1a1c5f8800f17fe2eec7978ac7169e2c3c5e989eb281e0e341af8329283a08540f38b850f1e20c446e930b17420f1c63b41498c6e05227e5cbff17a62b1c5a78b0f13d60d7a797c89b1e5d3e967c48aa11b9e3ad430992991af93e563408ef89e5f22747974f7591f21b9c2e394cc9df31aec77c860899431e7c39b8a4d1cda4aac6504f53898a17444fa8a270c22341c07d91da994329344d690b5268248bc6504ca98d8a2a4c5508fc926463a3c6538ca89e5f3cbc0188bf117da2e1444f86872e662eec5498f3f81aa4e9a797c0311e5e2ffc5f68bf10b962fd47a98f3e9ee7227c5dd4f5397ee1cdc5638b4f161e227c28a8bba9e7f3cfc31b8bd3077e2f4c39480689e7f3cbc5ff8bf700622fb45f885cb17ea1cdc79f8bee9e9b23f44634f3f958e2d3c58781770a2a02da797cbed00622fc42e58bf717ea1cdc0bb86871e5e4ecc5f78f29016d3cbe0bb80691e530cbc785c9a725c53bc65f58a931c822ff44dd87491e163bc45f84f0b8f822eec00780c317fe34dc9108bd3281e08541c692b29de32a4c7208bfd143a1a046618eed913a2fb2769c7d51ec13b2e5298d331d2d3abe2c782f112692c9624e8fa50b5902162e586630cc22c940ac80850a6538f605b8e3d17f93a3e21a8f74816f180c44e95c5016e2fec5e9889d17da1a1c5f88031022201a447e87b91d1e0efc32488c69d1f1ee447e8177113a226c029802512ea16fc26b88c328d502de44e8bed02ee02dc5c28a138e2a392a05bc89d17da226c5fa8177113e01a45e983bf0c925cc47178a93149e26bc5fd88fd1ed6231c5d096390f321f441d092491e1501a671e8bfd113a) (ReplayFast.packedGroup 6 0x77c24b87e683bf10343f5802505461e740ef8e3d0c6e13fc815825b12da561c7fe875d03ea3c947b58df7113a39f447b8ddb041e403a27fc58109fd16f603a85bd0ae653222c0c25b12da077c71e86290c6e18bc6ed8bfb057205da27fc1df1c7a13fc8558c7d0b3e13ca27fc89f18ee096c4b68bfb113a376c06a86872735077e0ef896d04b7009429041df83be40ac3f584c5004a561c2e8825b1e4a519c27f8a5884b7096c73e85d103be40ac3f584c5004a561c7fe8f6b17f6397c51384ff913e259c63b425b8fd6131410e8ebb1c6d077e0ef8176843b1b1435d8ae683bf1fac2628025043a0ef427f879d05462fec1d181df1cfa030c4b6916701aa1a1c88b8dcd025e1b3c12d41df8fd613fc3ce8c53043a0ef426286030df6077c7ac8fa5201d13fe10e87eb098a160427f8e7d03be403c76180c31d7625b20efc1df025e1fac2628ffd001e23dc222896d1f9a3aea27fc80b16de2cbc40b821d077a3ff43e987eb098a13b468b8feb1ed6030c5fd805512da22741d18ec51bb647bc88b84fe8b0308741de87eb098a180c0128c5305462fec1d18ca9113a459c73e80310bc203544b68d2d193213fe097825b8ec2403a10ec7eb09da0094ac38ffd1e4a323ca19825b007a087410c858117f6012427f8c5316ce32846548e7d0ec6403c007896d0ba23d4c4f08331025e2d34772827c8ec7131474090f714be297421a89fb15464c8c3b14ca98fd60094ac381bf1f2a25b4007900f2fb62c62650c7eb004a561c7fe88f711fa403cbed8b191cf913fe024840d0fd6131401295871a2e3fac7fe88091016205c0fa8b6f245a32844c389f514b2097427f8dc1062a169c418888d11ee23f48078ca91cf9160601286030546227401284ed28663c94ac38ddb006217847af868712d9096e01284ed28660d0c3f584c52b0e1e0452c8a4d1f8e096c5fd889d0546376c24b95aa84b700942769433191e3c943f584c52b0e1e04530898d23fa0d0c13c8a5f13f6256c52c8d5b1fd6012493782590342096c2c08c5306323bb47e487629f8f1fac262802509da50ccac3878114be276c76387e69acb03840a34d61991e0a72646c8131f124ab491b8e8096ab1aa49a24a9d8d1a3f1a3f5c0250fd5142e1978d6516a9009680d8c8d240e35840618f251ffa0094425900f0a1640ac54e930b18ed40a644e9206a0373584285902b1ffa0094425900f106232349038c9320173ecc0974d6192da142c8158ffd004a212c8078831191a481c21888dd153e356c54e8c77081a4bd43f34a9d991a3582012cc8d240e227464692071ffa2a7447e8e7d0a1640ac012900f1bb6227c7b9964f12da29f653e8a8c953b32349038ffd0f7220244448315191a481c7fe889f18ee142c8158025201e1ee4b20878f081a085454e40259ffa323490387b9101223dc443900b1cfa009447b82030b2a3a42805cffd191a481c3dc880911ee222423b8df29fef23ec7b28df39dca23aa646c50b17f331d48154a2597f2202c5fa450b991a142c7928c8f144a37ca7f5c8151022314a7d0c59f0b3219ca512cfa11ffa1ee45128fcba8b6045a743c6871b9928967fe87b91f421e347fe889f18ee1ee42858a251c7a3a1c8078c8d09da12ec26e84e311fa39f4761805f1d7604bc4b68fb3913a12e2285cfa10a153a1e7fe88091f66112408b8643240e3a1c4574fb39ffa20243218c8d240e37a463b95071f65289651284e1022e3e8411e878f1ffa1ef47e587b9240d009644f802503be31da7efc6e5022d28967fe8fa11fbe28949034fdf9ffa3e847e587918f7a08d43c84fcb9f6632326f9cdf3240d3ece7928c8f1be53e864278ffc9d0f3ff44268aad191d32367fe8d99191a38d64268d1e9b2f10343a54c8d9b3232346cb4e338712361611e8116991b38cc6468c8f1ffa1eec6c283bf190e0e0a6cbcd99191a323c5fd8e871b0a365c71e8e7d113e31dc44e8e349d77174434096770c1538d66ed85c90d2238d2743cffd10123a1c9038de5022d3a1e6468c8f115d38ce6cb8c8d191e3ff43dd88091c6612ec26b84d31d0e014c72288af240e227c63b8ebb1bca19142df88fd113a3b849358f8f9c161caa75dc0f51c7a39f42fc940b12da1aec2e886812cee1832743ca652d0138ce7fe884f2035365e7fe87bb09b23a247978c8d09b2323c30f86331b0b22bc9034c8d9ffa202409d83bd1c66481a285caad1ff904ee11a94a50f763df408b884f0606341409d850b11150da696c836890db3bdc44545f78dd6045a1e2c8891fde21b20efc5f7191e3c9420183310df63ff46cb896d0d0234743718a93151a00ac16681f503d226bc4ec8c53164e2d9c4088c8d113a376c1e281df0a5e198435c90ed1b0932366478331054622746464d978bee0d0c37d800f00bd1fae628880b18b517de2fb900f1d7638f43f580c312d917de007896d1ffa23dc3e9840306620f443f585f71c791fae6cb8e8707462fea2fbc00f12da347454689d915261a047fe88090ba21aec4d386612b0e1fac425836f11122ab410a8315205617dc54e4ebb8df63b0ca1d86910fcd3a1e7438d979ffa18dc6cb8df7205623dc805900e9d0f22745fd91171bb5190e3dc88f7210a212c87688870b2a3a1a1e2cf731f0d0a8e4548b6715be2c9c7fe95870c860f1481582a31bee227447b80311f0e403c74ac5151c6f)) (q (ReplayFast.packedGroup 6 0x25c4778ee510e231520d5c8f9088a1d8413e88ed1aea0efc77286e9061631f204bcc55012e2d347fb885121bd025e62a889f110a003c61c8bc7009623e49d99167012e2d846158687092a2e446fb81ab0f72321c6ae41ab975a17c40979605178e2f7c1c6888515be2c9c5b3800f187231441368bfb2b0e3ebc0ed4097801e30e47c385d11eea30aa025c89f00960ee447c809708923b946cd8116812f012ca6d8a25025e0ee432286490c7618bca07889b02ee22ec26081df012e2e4468a81aa812f0e4404b41df8096536c0ef44c191ae23cc0078bd717aa2f6c5f18bdf092e1ce43c941ab91ae18bc31d88f30c8a19240078b8d17122e445418792812f503c21188d711e603f46628b6f13723d1c4d683f91ea9012e512812f11ae18bc31d88f30c8a192437d804b180630545c58c2d113e2f0406a80971136383a04bc737092e34d478d404b8772012c22481171dca23e45908a250c5e18ec32286fb0af604bc46b88f311360f4c0d58a27012e56220d5c12f2fca471a04bc00f13ea289c52c83fd012e302c60e88830fd5025e46b8c0f11e647e4ac384c50c2206ac62a879d184221dc2a789832745012e44d862f144a04bc46b863b11e61914324804b181231445ef8b91098a3ab472f404b8c5e289409783b90846235c31d88f30c8a192400786fb150e323c39b804b1a52025c2608bd717b6125c6a444c18df618bc31d86490c8a0ee42118a25025e2a1c647804b0e6e235c479833715ba325c8e34097af6e2f52025c8d711e6003c4dc89f5144e296459486b91bbe2ffc0258b8717aa025c0bb404ba3f22ca439b84c50f3a18442a788771a1a25ac0d5893923b6249c0258c5317ad012e26283370982397c0254c8f825e235c479800f181630745f08883092e0cdcc018c8f2b0e289c64bcddf0d722ca2543c62f144a04bc46b863b11e619143248a86991f307469488832a992b765138a25025e235c317863b11e65eda543cc5d17ca5c0439b83372c5928961dc8447022e23e477288eb10a2165c22284230c9218ec3178c3118422e5c5f28add28610ee6317863b0c8a192447c8a87144a0ee410188ed169a23bc77286e9061631f444f88ef0d72235c4798b2913b6381a63ed66d291d31de5e48c3b183a445c5c94b9d973a2ea45d2911716fd316ea2d88f098a71a1c6294bff981a2e549608be2958b1a1c5624b6f913200444e084bb1f190ee647c83b917fe2dbc62e4c53892e202caa68d2f20092ffe322800f187e18ec6108a870c5e1dcc44d8ffd0d0e5ea21dcca25150e191431d800f17fe0ee462d8c3d181a307c343889b18a60a8ca0b43b997fe04bc51286490c76003c1dc8c3b18ee05da3f5cc510fd6125ca0688d298ef0cc45fc4bff91f235725fccc1d092a2e4a4bdcb8d01aa305a1dcca250e7e23e4317863b0c9219145fc897b0771260e1518687282d25ee123812f11ae18bc31d88f30c92227c44d81770046325a1dcc12f144a1914324805511ae18bc31d88f311f2003c1dc897b0fa634144c1497b974a2dfc65281771aaa25ea1dcc3b9077a2e747b38ba9174a12545bf4bf98e7e235c47991e70ee626a44ed8fcd1651289654388d70c5e18ec4798645001e1bec6018c27182a2fe46168687113628925fdc21f1f3d2d3647c8b4d13052fe647c8b6fa982260a0efc203025e18bc31d8c15001e309c3228c030df61a1c44d81df1c1e125caa68a1d1526234c2018ae7913e2f02512c1df1c01080e47c820319de3b923aec7c11b450da66048ba31ca22ef2151c21d004b481c44e8a25201e009410e92070eba2fec151880b16de2cbcac38d171bb600c44b685cb1d2a376c10e9207004a00c44b685cb0d0e289480787eb0eba2fec151880b16de0da46cc864b1ffa1f44ac3902b113e0efc63b9615118e2a4c54688fd1b9e269c6908e7d0dea3dbc19a8eeb168a1afc65384a4944b087490383691b321d745fd864b004a0a8c7fe87d12b0e003c47b889d12da37dc4638ddb02ee172c79283bf081a17cc815475d8eba376c10e902892cf1f442df86451122231c3e6d41f0f991d7610e9207004a1774018896d0d0e4e745ff821d804a08746b0417d8d0e05f21ecc469062a223210eca25043a1d74807800f12da259c73e86811bd231dc6c68bfb07820da46cc80511ffa1f545fc8b15088a0f64b2f85b51526148c6e784bb09aa025471e4a25843a37a463b8d8d17f60da46cc8ffd17f20f0402887d5162a15e408b83830b6a5a042678522843b1d74807800f12da259c73e86811bd231dc6c68bfb07820da46cc8ffd0faa1fac68b88090c8218d410e8ddb1c7a17e435c8ee30b6a221c63a8e7511ce40ac5938b67070605f48b5421d8eba403c4b38e7d1bd231dc7fe83691b320094ac383c10c8218d46ed8e3d043a31d48cb902b144a11148f949678eba403c7fe83691b321f5447d85bf1ec2202444387e790a2045a3aec75d1bb636345fd83691b3200947fe88ab115e31d43cc94ab07160e948158c770ec639f471c8cb51c791d8e02885790b7e191c5ae852508fe037cb4081468ebb3bc44574581866607ea2a7c78105f61df227fc4350a9d0da6276802503be481c1b488aa84b7171c30d41df84b625b427f81df113e16042e587e68b0340ac63b840d17f60094ac3850b0fcd083e9ba88ce802f23dc5a68fff002d077e71b80250546) (q (ReplayFast.packedGroup 6 0x100c19883a908560d4cb2295d9019e177c0ad89e112ca265479b4b61801e2c7a2afc5610abe234a2dec07700e61ad2239c4730cc2469c2aa906f0b0a127484e84cc8473003c635800f04722fa40788b610cfa1f4c44e889f097209442de86490c9618dc6ab8a1d1c1916f60078bd109723d0c6128b9b01aa0e442de4239801e03c411c8edd0a412d8644d88a3001e2f446f48c6c969b03c45db83a918d9147631a851d0a4a1364be44b299e261dc2579c6c1193d2b7639e833d13492b1e0868e32956700842894a879022323253bc64b09f528f621893469367236c4d988dc944b502441f843326e1246e40a891b2f3d27f66d89440936b1a1c367943a936727f448645b98b7212b429249b19fba305227dce97090e1c0c27d91a6900b32f460c40f19136227440280f118b22edc44f8bd1189e00c47428c2518c21e7c5bd8af316761bbe0fa83a1081a38bc72886e31526205c19a8333135e1bbc9a74805976e316444f8bd103ea201427680f1189e2bcc3b983a1081a2274612885907921b8c717957b17d2225c19a833315262a3425c90131b9e276462182c5186a410451249758a162002402c89d01e21da642c889f17a210343b48a93119d1da65e88c1311361dd22dec12f08064b92078c89d01e115de3d28d8322a103c663588fd0aee304c5db8c250b7a20143dc889b113e3164701817703ea03c43b48cf514aa26d469582c51d262fa23b4cdad1b8636cc62c88930e721da463380431086488469d8d870c3a1524a91930c81e32edc63588fd0b7a20140bb889b18b207d43dc88c7071615dc0528e03113e30946098b7b15e62cec47980f115660efc06780d717d20cbc2068e931d6626c44d9873b0e7a331c699890f21b209dc5634805984a15dc630803118861a1c44f88052216304c5db87a5184a1cdcb484805913e2f44018850118c216f42bb8bb711363164052876903ea1cdc8a88a4b100a0efc3944805947a2fa22dec5770c9218bc44f889b01e115de09a8c6a8a272004402859d0a9104fe1f68443022d04d63e888fd0b7e15dc09a80770aea398209ac577113a16f432287d111fa231c2df813520c21cac09f81c3206e25d408b847f1bca209425b41358aee227432287d111fa231c2de83bf0b7e006c44d96a314ee11fc0188975026a04fc30f87330df2024c289950c8aef16f432287d111fa231c2df936d24d604fc399859f0aee230c08b45778fa223f42df8645118e16f4935813f0e6a15dc44d936d0e66167c09a813d113a0efc786801b0062519435a80730316398410992730df2134406281172b365d6c35b97108aef01dc2bb8e608b7b16fc47e87d10c8a014c4ba852508fe16f444d889d096d28f619789a4944b469c831866081f71bd48e98be881ef03ec07b8c84942f024c2fc8d3e8b8b1714a8349f5a34e289c6948e96930723b4a2688ea924f1e342708c8711e9241e35c870691f31aec51e48e99d1e342c9cf48bb82365482441c43503665482430c4bb1f7506be07d81ae81d303a4300462996562dac5718be12ef2156a1dcc62f0c524fc444f83b927e200d4430973a90ef1f0415b81ac90c31f0442fcfe903592176421880090b7104c8f192488fd71f0c70d403787420c64219883b006d1e4e2b3893525ae487a3b0d18910f91b3606d800924ad17be36686d11271142e1b591751115130635d934302361c1224ac7492951111e47588ed088e32ba101c17704062f3a1dcc05f097204ba101cd8d170106ae197843123663242025c68d1259006e44d801b009621841dc404b8036003c44e817700963b94474885d10a60c2cac382a304da06ac54984948357235c9d988f3134e0cc409781ab1c09012e9d9889d0406006c02588f911de0c44260811710b6165c15190db0e55130600d83110fcd080e00d82031dca217443095870616214c47486b92766003c46b889d02ee23cc7fe826d092a2a4c54689a713b20cc4197812f03560fd45ed8bd7029a1a1c90c4495920e234a136c3f708060fb409742038036012c47c82030622045c2d9885104d90ee642f811684db02cc6fd420391f223ba0edc31127d9006e44f801a812f17447cb401b91f20ee40978097001e235c00d8203092a22740bb93b311da23ac479840308461ae477284c10a161cdc5958ae316d630ec4418c2d03b62fe47d1826c8a17003c097840311ae23cc4d389e1134a28d454989b91356142c7b88c950d0e198446985271012595c151450b880623e43eb8fa322be38ac6798c888983003c097840311ae23cc04b804b11f2130439b89e113721d842f78bd9182a3e042858c891bee2e2a3b0d33b142e17c67b580b28bdf04bc39b8f1b13b638ea260cb2b15c62dac61d8c0b183a220c616849730063a5c50e81da892b23e40ef420391f20ee4101940e877323b447584471dc9080e0d597e5025d077e47596011dc9006e101812f2fca006c47c88ed11d63b94a2690850f722f9200dc01b29b6025c47c800f113a23b4475944d0f321ee43df87c11ffa2e945d18bb119e22ea200dc8f903be006c9d988eb1db630c200dc2471e7205dc0ef88f911d61ba4a2687990f721efc00d41df91f223b200dc00f012e536c101812f187e012c47c85d1191203f47fe85ef0e722c1460689b30092006a04bc8f9012e077c2248ee511d6025c0ef8449022e214462a41df91f2) (ReplayFast.packedGroup 6 0x2ec0ad8083034a319a14ac40100970cc402780670056356c20188cf0c0e158c5b789e1059a24c44cb86fb138a26b41a985df20ee012c32d8005162e316cb7f413b80ce356c30382cd0806233c2b1802b009e27144d683312f6a10ac1d495d906a610049518c8f0bbe04ea025c0671ab6181c1668403119e158c015804f10b6012a121c8430ae104ee32d907680cf26b4198840306ae00a474e804f138a356c30388cf0ac605fc121874905861b3448a92a312ca252403383ab13c21fb41ed83e1034a02b4538815a80cf013c6ad8403119e181c2b189ad06620d5c01482430e9205fc36692a30586085c60689c518da019c5f389e1086e3232033c217181a31b459b804f1ab6100c46786070ac626b419883570052090c3a4817f0d9a4a8c49482c31012314c74e838b138a10ac1d096452bb258fc5da8295015a317c5b687c9121204ec033846b210d323e6ad8607138a0cc44f0842b191b1fb4b2246cd8662356c10b8c0d138a44bc366842b18d91b364d68e528587090c4d6833108060d5c6ad88cf02fe181c74e8c0d009e27142ef80b1191a0b0c89783e1034a196c0ad8963128e1b32646c0b10bbe05fc2b18029122a2524366c0db0756489221dc10f0189090e4d6833108060d5c6ad88cf02fe00a474e82430bbe02c421d83a301b510ee6ad8403119e181c2b18217009e271419889431292257c48a923d058644bc62c83e10876196c0ad4243935a0cc420183571ab6233c0bf86070ac600a474e8c0d009e278412183ab01922cdc62b92a52f11090e19889e11ab6181c15187e3135a100c1ab88cf02fe158c62980291d3a085c606804f138a0d0c3668c57164e31649519693058644bc8248d3707c2314405687430e82244448989651292265c1218a71a5ea036a366cd5b0806233c0bf86070ac600a402789c5066248f491d8915126225944a489970d9a5bfc3438a7098a726b46068e5318d12fe637d907694e3356c4918403119e181c4e283310bbe033c4f0815b034a29c2121c43908763cdc1214a71ac8a57645fc8f3690b7356c20188cf0d1a181c2b1804f138a0cc46298c8c842f356c201800f10b6085c5384c67a42e5912538cc3f25ea308210bc9ad0662356c59a885b18ce0e946898403119e100402786070ac633e4166806514e224b437d85dd20ee2ccc6078217103132365b789e098cf216c6068c68981f013c6ad84030c0e233c3468c0f0501316e6ad86070fc6316a607c563009e2714201833118ce314c4f0485b9ab6181c20188cf001e303442d8d25181e316e45082a2981f216c6ad860710122cd447d8845181d216e6468d5b0806233c3038563166a23ec02789c5135a0cc41d28e5313c2344c1a9840110b64a7c0e9892d25461f8c53d87450fda0a8c1ed83e108461094056890f16562c2c42587b118b5319e3a3881318cd32366ad8403119e181c2b18b350df6003c606804f138a26b41988c8d1a4a0e947298d1306a6100416685df20ee24b458b8c52991b2cd447d85dd191a096e373862504b5323659a86fb001e30346468d5b0806233c3038563009e27144d68331074a394c6898401059a41dc49685d11636314a646cc410ba230ca642c737185531f659b8aef19092d2644388890f1e1e342db85bf08ee2d2411f4c0f83be30344e28be7084a303a5f1c84510012cd65f1800f1ab6100c46793f111422cd2633c9c521521fb46334c538cb642e40e7871c97c7003c60689ad1ab6314c5f18c4098cf42041f04c53801e30340278d5b0806181c467923d1a3a158c81d868d16462b6c4968217935a100c19883a51ca64a7c10b4b6f859a542c5b74c0d913a08e611c83931ab6100c6068c4325ea309226dc7d309b6231a606c2391ab63032607d1812c89303600d93f11d4508e644d8393001e1484635800f01e2030c15b87c1047243447d095168b87170c6434bff989646bc61f4bf98106056a5d0c84317422002582c40306620d4c67c8343160a42f425448638f7202ca1c9c9c51ab60cc4648842b1c5e2024b2295d905160e4c5fc874905462ffc42e889d183a00c439b8863182d2ffe4d68d5b08060cc42ee92671c564bd45ff885d00612ffe4d68d5b0806325461b8f6b19912fe66ad8e2f138a10acaec81751922158c198912f009e26b45fc8d13126229bc40c87e311360a8a5fdcd5b1c5e271421595d902ea32442b1833122fa278437d865b0d392fe61c99167135a356c201833124ce2fe47b68f6b22712fe61d0913487270cc44d68403113a30847158c88809f013c5ab839317d722745bb439380ba016403e807f00b601ec1c9826b135a356c5f1c607074a394c3aa88ac90c7196c4f04393809e22845ab404f9ab63a8c2ee89ad0d221a1c5b18b5f07262ddc018886301aa2cfc0278bb191362d9a027c9ad009e2bec5a1404f9ed6013a431c5dd006201fc03e807b00ba026c02c805b08060cc41ab889b04d607d45a1811110c62d2a4cac11116950e4e3438b5f0d222d8c4d68403066236fc59f89950b92177c5ad835326560e4c5a54995932a2d0c19884030d0e356c303880911522d7c4d68d2913c22ec4067835703ce1d3c5b38beb219e1dc25d8c33113c2356c303807d00f601644e28bb112c6264c0ad8f370e392ec619889e100b626b44bc8e5316df1d3c90749959ab61a1c1a4860700fa01ec02c89c5135a)))) (q (q (ReplayFast.packedGroup 6 0x1b3c5ab868700f601f402d807f00b20174859804f1686026c04f93fd1df229145a98a1d1b9e1f5c325805126ae1bdc8d340f1967e04ec5ab809d16ee02640188b5f0d0e013c5a183c700f601f402d807f00b20174859802716b6026c04f801b16c604ac9fe8ef9148a2d4c6e780f0827702745f540f1a3521bca013c04f168602745bb802707862d1c1de8b4b065e0f1c59f838b081a03c44e989af1c5645a2013c09d16ee22741358b63013202745bb8b5700622d7c09d8b53004e2ec209dcb57013a2ddc04c803116be09ac5b1867f04a2026c04f8177081a38bc09d8a9716f6291c47b890727fd09ae128809d16ee095647e8b7284a302745bb807b00fa016c03f805900ba02640278b431f16226c44e8b5304d62d5c0188b5f004e2d8c31788c702eb1f4c5b94027892e01ec03e805b00fe016402e809921661e74027809f0cfe009c6614099813a2ddc04c889f168d02660278b43013a2ddc4ca825101322d6c04e8b77013610c41c6952113a2273c1c98d21169e4d1c44e8174813302745bb916904a202745bb804f168609545b1862f02222d2c44f8b4711ae026c2ee80990d0e2d7c6c384b901ea27ac13cc38d1ae1026604e8b77009e2d0c3e0825516c6227c5a38111169609e44ae8b3f01322d4a13cc09d16ee013c5a181299ed62dca04cc099013603541c88129013a2ddc03f807d00f6017402c805b113605dcc1b826a84ab09440278b43013a2ddc04d8111113e2d2c5a38431071a1034107869122d109465bd809d16ee013c5a187c116e6090e47b817e831b03540c6421791f63fdc7b287e68427023c03c409d813a22ba095c6bb0d8a0d2204ec3991696013c5a18b73013a2dec0958b6b039f08d41b7409d874a2d1c1cc8b4b013a2d8c03f807d00f6017404d8059013e016c0e78b5b0d8a1c245208d21042604ac8594213809e2d0c74f950682570e940958b46839f0e945a3839916960ec459f809d0716013c5a1807f00fa01ec02e805900b62d9411a90b311561e8465a8b528277026c04f86bf0d024754467412b9cea04aa04ec09d07322d2a04ec09d07622cfa04ec38b013a0e945a3409d82760274095413b809e2d0c09d87d516e504ee0278b430ec62dca04ece4116a5013e04e8b77075e02745bb807b00fa016c03f805900ba013c6a190b281e3103495b409d82ee01ec03e805b00fe016402e804f2166091c1a183a1081a4adc4e98989113609ac3cf8278809f02745a3804f20862dda027c09d168e016c03f805d00fa016403d804f07ae03c409d417f9096260a0bac4b916bd04ee20683a126424ada078c07f00fa01ec02e805911363bb204ecded0139013e02780f1113e22ac5bb40f1827603c45bb413b809e1ea4095c8a316cd03c644f804e813b227c5bb404f96e604ac07882471086013c09d809d16cd04ee5a380f1244208540ba840d131627541d092b6813b206c3b888a121a231fc774850a809f210c5a380f100fe01f403d805d00b2016c121826b0276013c07d8174809f0fdc04e809b130e262c02789d5169e20ac21183a108bd04ee02d805d00f601f403f805901e2090c1358843168e04ec10a8175130e013c5a783f319c620047ea81630ff505d60fa809d01320e8412a413b81e24882095c247155604ec10982e3025504ee1238aab04862dca095c85d16e503ee10a922081e303c45bb87991be103c63dc8b72814b476410c8da50b1a132a041d30f0e0901c6038889d010619140954071913603c4038889d014a30940418c6b1ed6227c07d8edd17362f443178be9065e0e4461a840d24c101c644e808300e230d4317812b98d603ee04180f111fa136a038c89d006214046218c5918c21cdc609879d014a309404180f1098a31ac7b587d3113e2e6c02a8bd10d0e01c472b8e7b1432079c67b8fb5050901c607883c7077a2e6c0388be88107020c63540bba08213ea041c0bb189e03c43e9889d184a094442c8501010603ec44f8bd081f7227405d80f10fa6094428088591c5e2a4c09d889b18b21dd460980fb0256470a09dca97148e2a4c50e80bb01e21f4c44e8251188630946278c352aee4ff424385a71466226c6ab40bb913a313c61287690c66192c47988590107404c0bb40678c5a3eaa025cc0d0686085c09d8c6d0096017c37d89ad08060cc45a6835300ce2edc0f490c92f6a2cec015804f1ab6181c467856302fe24549518a39181e02ec34e8745147d012e10b8c0d027631b41a1824702ea020cb87804a810705d412382170276019c015804f138a356c2018331189e347430388cf059a158c48a8b6f12ca278416180830012073c86e4295890e18020bac2170276303463689ad1ab6100c1a188cf2e1e100209dc3ab02ea356c20188cf135a0d0ca95904922fa04ec14a43ab82ea356c20188cf135a091c1d583a508010eae6ad86070806233c2b180670056013c1988b6f13c210ac161cd5b0806233c03389c52c8a57640e7865b010505d66ad8c0d0c0e100c467856300ce0b34015804f138a0cc459b842b2c8a57640e78175126224544948a6f14720b0c4f0865b2182020c1238bfa85870b343a787ed103102ee033802b1ab6181c20188cf0ac60b340278929042e0cc41a18c0f13c2017c8608bf88107019c6ad8607059a100c4678563009e00ac4988997125a25e448a8965138a0cc40fd8e652dfe) (ReplayFast.packedGroup 6 0x2cca092cb1711362c9c24b80051636172401d803f26ae28646e5860d22420e44050cb611675026604c889f07462c1a04cc00516362c5c00385c9007200ec06a812512aa372c8fc4005913e001457f80a116060eb40018b2b18e22c4c44d8b270f5600f401c8b0701320962050c00515fe000c595803d007200ec44f8111160e2274585818703262c5a04cc987149a227458b80d524d900160018b2b000a31c4589889b164e00f401c803b058a18dc44f8b0b160e0cbc0508b03071e0262050c7c11dfd02663d581f50141001645b889b00062cac59988f7113e2cec5838209163e001458188770185001644d8b2700062cac3dc80050f562344589400591362c9c44f8b07000a00f401c82590132261a104c0051646226c5938003165600f401c803b0d021afc717886515262a5c5858989148e0b140888aff00a62c0c80b82590b4e1eac7608b12800f227c58340038586001c0018b1b0ee6094444e8b1700622c7c2e582e304122c9c3ce879f16262c0ca7a8fa31f160f0c0bb8b0b030e32ac197925883270cbc0c942e387ae0b0a128c2c307ae094212ac8ed11d6578c6574251807a00e4bd18a61131a0824593825104aa0964581425584a25e8c1048b2714c2270452f89fb0586001c0018b1b007200fc12a889d1f162c5c8938b1284ab0e2c1de8caa84a305dc161420991360b0a0c6c6e51b8d05ce1dd8ddc800f001c59b8e7502e609445834173800e37a459b4007966605dc0b98b3b11362c9c39b8003163623f4591889d116e2c5c196909b15fe1bd4585400591fa2cca001c00316760014003817391ee2cca003c2e3163e174401d803f000a0e4430a8a271a52000c59d801b16460eac0038b270f3a1e7c5898b03113e22747d18b07162e209c57f4007913600161718b1f0ba247e41d58b370f362c9c59982e3163e000c59d8173000a206c597873f1146001c5834173807e23ec59186bb1d7602064518b06800b0eac3cd8b270f462c0c1718b1f04aa00140c6400785c62c7c0018b3b0ba200f401f8a27145627840258a5d065e2c3c3c28b0b10623bf2002c6030ca21a1c5138d291ab63a5c2438771041238bc583400387560b8c58f85d1007600fc3678615144e34a46ad8003166e1e6c59388a311422c1c58b8687115e4ae41a788ce800700fc01e82e3163e174401d86cf0c2a28ac52e8d7d144e277c6ad8081000e00140018aa907c22c8c34086610cc60e5c7c988cf102e20540b98af6872f0b8c58f85d1007600fc3678615145629741f08b23007a35f451389df1ab62aa41cb43e1807e00f41718b1f0ba200ec3678615145629741f083d70f090f861d582550c061dcc4188b3311fa226c593879d0f3e2c4c58186450b7e3dac46387cd111d0f5e39b908c87570b8c58f85d1007a00ec01f88ab166e0e4430a8a2b14ba36948464397804e1a047c988cf0cc2198c167855702e64a8a1c8c6cf0d7601c400d8b228693363457f42e38ad20b0e59b88ab115e1e6c15bcb2711460e945834255807a00fc3cc8255166e0adc5938da514be276c1359160856f095459b87c5166509ae301865084ab0954583877311525f2458f85d10f3200f401d803f24e222c439b83a9164e2c0c3e48b3284ab1dcc45497c9163e17443cc803d007600fc938873704a3228c593418d91422c5a0bac3392b1d04ee23789e514021274405853282571eec46141299c12305a078d5c1089e0c447e740c582c2031204fcf0517890276649814511b5026e504853280ff4fc42fa8cb280f7016444e8111113e1f0403d90d118c501ee02c889d0222227c0bb889b00e21f0425d807b030e01fc6319221042a026c7d985e1013a0cbc0c3840d014e26e46ad89ad13c2233494f87dc813b2f645c18bd717b603543678e86813704bc4f58f5b004e30344dc915f1d4e32ac561941d170501fe27082b7022d01ee25d811100b20adc3e0807b0f1e0854117807f1ed65414038889d02ee02644dc8a27014e051445f4099913a05dc6ad8c0d1c5e04bc7d993f080ff227444f8c6280f7227444f884318c5016e4d984b9105d01663e0885500b2046402d8c8880bb2a24afe880080b723dc4c1405980b6006c3e088550eba1e3425d878f042a0adc02c800f00ba30dc613896b17b601ec03ec89f178501ee0df8fb104f21ae4211954880bb016c00d87c110aa1d7415b8059001e01747c1814517ba1a040df87051486356c4ef86610a4e3e4c404815e80bb016c00d87c1056e01641cb805d185217443e082b710aa1e3c02c801b1852016c07e878d097608543088a2f138236040bb405d80b6006c3e082b700b21a0447c805d11c61ae48768c3080bb1a0447c8a431ab638bc573405b80361f0442a878d09760adc02c800f17162e3c5c686bb113e3aec5c0405990aa32bc493404f8d324172013c09d16ee0264013852116bd009e078802716b602745bb809b013e013c5b1812b0d021c1c5228a1d113a2d5c9328176809f03c403d807d00b601fc02c805d013242cc0138b5b013a2ddc00d8b7b0d9e013c31d864516ae2d4c34384c5153637340c68b66809f04a404e8b77009e05d45a14129813a2ddc0278b4302522d2c1de8255118d04a6078802716b602745bb801b16f603f42188cba81e302745bb804f16862cfc078812916c503c60138b5b013a2ddc04c8b3f027600c45af80f116f6)) (q (ReplayFast.packedGroup 6 0x1e645498a97143a373c27d40bb987e0ee461d889f1786227405d93f11ed6006c038811112f62f6a1dcc89d01764fc400d8071182e2b5c61f87d311fa3dac44f8b8d178603543e08c270772231c1de8a328f83227405d93f1003601c461f88fd0fa6227c5e18f6b0ee6180c3e08c050c8a259c4638809077a2cb23e0c89d182e172405d93f1003601c444d8c39187e3dac5c6889f1786035439b869915ae125c3ce91b51cae374440b8a1d07461f02519c86517b502ee05d8769913a305a05dc07d113630e45158b8d01763e8c6028497146630dc61f8df70c6e1d3461340bb946630dc5158b8d187e1f4c47b87691876227c5e18e2f15262a5c50e8dcf148e28e4602864b000e02ea51ccc3f11ee01c43b48c3b113e2f0c7178a93143a28ac5c6889b1872125caa685e50c6e0b144498a388ed3226c61c8ad70e6e28fc6028e290f3a205c40a807d092e38bc5498a4f143a33d40f78768947f30fc47b8071113630e439b87d3146630dc5158b8d0c9605dc7178a93152e28746e78a47147e02ee05d8c26947f37fc51cd09b17b528ce5158b8d1ed630fa515ca2b02ed28bea3988dc945703541d1840d25c628744d785e7112e0d4a105caab0415281e0df8ede92f72b5c432889d12f507c60f8834e93d7111447685a32f6527a605b87fe93cb024c2fc49db87c22604113490993be289a149d1251e8a34443dd884d18e50a461498291121127564f783e0939f01944f449c1843e330495984231bce01c24dfc09310a23bca4d9c3d721a9265622290011b410a261448c30931717e408b966b11dd261e224811691831894460419b8336118a4c1cdc3109e3f2a3f7c7ef17a125ae6228ebf1721257620c8e1c92ab52ac45549398546232a49bce6518ad1f8608687e1292124d601d89a49263204c408834e8f97313461997150d76003c62044fb948e13ea2cbc5970f95026e032809a925f11ec2808964925b102c89d492b978217445e14929990a30b2493c38d059226ec3bd4917895e0d3a166c49719ea1d64166885a922b296452e8d5b15463b242b3891387ae0d3a128c25118a105d6b438e468007000c0ba4027804e31f2488c027254517be00180270bdd05f6001802702f903de001802701ed243e0138a869217000c01392ee8f27000c01387928ddf009c00186ee9213009c0018fda891f009c001848e920f009c0018eae817b000c01380bc8ab7009c001855a86bf000c013835e8653009c001832891f3000c013901c91c7000c0138a0691ab009c001915490f3000c0138ac490ef000c0138b6885bf009c00182de8cdf000c013866e90df000c013928690cb000c0138a808e5f000c013872e8d8f000c01386c68a73009c00185388337000c013819a90b7009cb754281804e0a0242cc02728f5129601384a49057000c73548278006009c51f43fb80060fea40cc00324d1145601380030a291dee00180270ef51fb6001802715a11f360018fbe8f83000c01397dc8f53000c013958c8db7009c00186da8f47000c01397ce8eeb009c00197ae8ed3009c0018e628ebb000c01390808593009c00182c88e13000c95246f78006009c96b46f3804e4dfa366c003004e388a334c003004e19a234ec003004e3882328c003217118ee0018027157118a6001802715c1184e00180272459183601391a48beb009c91b45df8006446a2c6c027219515c60138003126d15a601380032105158e0139076891b000c013848c8aaf000c0138fc48a17000c48945018006244227ec0031215136e001890e895f000c48444018006009c64143e18006009c49c43d7804e000c49a43c38006009c48b43ab8006009c49740898006009c04443a9804e24521cbc0271261019601380648723009c496438f804e24aa1a7c02712510d260138ccc86833adca6f42e39ed604d2161c0270006374436786871c9e237c7c48ca70ace245c50482c31b9a469c4fa8a2709222da2161c02700061cdc36786870eee131c48d85331d7a198440b89dd152e5f3a15bc7a51b8109e6013800315a62f045d3901d17b109ae0138003177a2b2c5d1901d17a909660138003178e2f7c4428adf095e2eb2128cbc90c522eba104c86f1195064e0018340830f47848588bac8143028462b417b90a6335a092c88d2a320c9a050cc5f0e6e00fa04cc6471c6100fe01f8c5e810321e4189403f97fa2ed467d8be680775b945fe403998da2ff462f8c5717ce1cdc83440058c6a186a001c005166e0d245998005166e000c58988af11561e9c15b400380722c0c0028b37115e000c59587bd000a2cdc1d28399160e2c2c11a94fd162a2a3a01cc039000a2cdc3d48b27007622ba01ec84f29d900ee0028b370752020201cc00511562cda003c7c309b218d45be4005913a00140038dcb0ca22c5a003c005163600f401d80391616001c591889f160e0cbc1c68375137e276c01d803f0c264d0c36280a0800f00e458580050df6006c59d8007004e10c458d89cf151a00f401d8aa9014e21947178c91071a09e44df86cf02f64e2c2b189db0ca241da01cc0031656026458980390222049201ccb2302ee227458b8985151a28640028b1b00062cac01e803911362c9c0888b0304b21a449ab875311a9049609a8b32813322740028b1b007200fc58b809915fe226c5938497024a2c8c1358a2b13f213f43d58b031ed6) (q (ReplayFast.packedGroup 6 0x58d449c41758b9617740ba80210dfe0abc9de8a9f09d62ac41f84175848a5264afe8a8902e901760a481770d2229fc290814900e2177423584b901761afc0bb889b2b9a1bfc03886bf2b9a236c41883430fae0f9c1e3805100ba0912290c6330fae2342235c177029201c42ee812f04722a7c23585210d7e01f463880308a43401c038446b829205dc0389267152628742ee8239153e290c51383430fae1a4401a8f9d0fb25bec53b8bd887cf0d0c3488e2f14fa4d420ddc34300e205243488e2f065a4d4454692a117150526625889f029206ec2ee87d10c66234401880bb0b960f9c6688b8f27e2226c622817715b610341d18e2f25ca2a4c54c8333066a28744d789210bd63464204849103ea18a4045c4af01150f9e3e8863311a2311c44d8c4502ee0f9c5ee83bf0dea23dc46343e7881a1cdc56d85150be6313c5d588f71bed06ee0a487d10bba00d452b81bb0062311c9f883e7189e23dc44f889b02ee311439b846b0c963e8c4638bab077e10342f98bdc88d7311c39b88f71852177452b8b8f100a392c5ee8d330a423c6c09743e78376177401893f1006a05dc23583e71062365a235cc2914262e3a1f3c1bb188e226c622873702ee235c61485dd00624fc405d8a57006a2b6ca1d840d260e38bc74d874b025e108c21a843315262f741f3883d2482269c1df903307c20cd41c1968108d6136a0ddc1490fa206ec1218c4e837706ec05d85dd14ae00d4614889f178a0ae448641bb8bba00d400784b900e2227c09789171789052656d85dd113e2f140a48b8f19a206ec03883e3097223e21f1c5dd203202ea0ddc5dd001e0ae405d41499136177444f8bc518961d3c0a4800f27e223dc6038c4510ee06ec623414991ee0a2431b8df70292005c09783e3047226e23a7c11900e225b431b874f0dea2f723a7c89f178a2b6c218832f071a426c19481ab0e9e44e24b6c89f178a1774614803514ae243425c812f122f08e4407490d881a2b6c2ee80bb27e24064983817d0e96033c21a84310866289c89b84a5251523e63f6812e90ef30a401a8a9a90d721ac5d1485d944e373c6948aa11d2e179c24888768f8b12643428e968ec7159c65384008e9b202442e4727822200c230bc617038101b603d806c8d8b1bdc1a745838b0626ca30bc3ab12e516c60328a1080cf019c018439f9caa35ec1cf4577860e185a290c01b13d61d32144c8f703771ee40bf4167a95a22ba09bc07b00bd030e4c88400814f06245f84035806a410405d813711ee15dc618409d819e035c48b4035826e003c48180711f6604bc01a814502ce1f4c290889f013e30344dc8a9f014e027410a88312442540c0614035806a059e00780711f6604bc44f917d013d00d644e8111006904de35c81bb0b620a246ef9041201616c414481bb0d72377c820807107a210ac0b38145026e0cdc418967b0e4e2a7a0b3c6b91bbe410444f805f1a6e148209bc1bb0d7216c41448ddf00e2410409b8145113e027c1c6852107a248840b382151e663a9c42e89b9101250da2d8c5b10fc6227444d8f728b6306ec35c874d20810f4e1e9850b930e23ba114c50b045106ee62581bb18610a266248c2f03771b1435d8071001e02ea09bc137051216c409b86b911d6262c4288288826f1ae409b8c4b03761d364758851131506ee7d99040826f1ae409b904103761ee4ac84137825e43346238c4b001e0ff435c8ddf0fa21f146248c0720f6349c44e81368b6341043dc85208aef1aec62545638cfa031c14a44ab89ae16d4291428780a20eec25580791dea1284142822d2d023592142c28505b60a1a255c4ab0b621492283d0370bf113ee1dd8fe28773228c61c412b8faa1d8a094c7bb109604aca8640bb987e0ee405d8ba9113630e444f8bc3025225b4728412981762ea444f8bc30742226c61c81f5025223dc00d8c37108a377c47684fb025e3d9474884450b2a2f6ca86832f1d261ee44d58c3b193a270227dc3a103ea004c44e8aba8773226c05d8c3f02522ea461c88f70f321e7c0bf8c3a825304a4097807101762ea444d8c3915ae3d8c44f8bc303ea0cc41d0832882530ee461b807101762ea444d8c390e9a227c5e18507025230fc47e84fb1ca220242b18443108e045c2db8f2b0249158e1dc8c37113630e4038889f178602ec5d48c3f09f6394440488fd0252141c66d874d11f21da42b18079054e494c6568ab317e2212498d456380e21d3405d8ba9113630e41dc8c37113e2f0c61f88fd09f639444048507025223e43b48c3b144a205440b8135180a0e840fa8ad702da06241c7975b1d1a09041c083bf171a012430989d31526220c71784010ac6130c24b857691f30b74b0684210f8306247464507913e2f0c0388129077230dc61f84fb11fa02ec5d4889b1872227c5e1874d1ca220242838443108e045c2db87830249141e47e83ed054e0ab428388471ada045a3b4c7b9108622223a6c177113625b461e83b9186e02ec5d48c39187e13ec9af978c89f702ec5d4889b18721eac09a8c04877301f43b44129913630e405d8ba915ae2f6c486855a80fb1bec03e85dd27e201c45ed80bb17522b5c47c817680fb177437d807d27e21bd45158b8c80fb309c0948c05113630e424b874d00f904a661386fb208217742f0889f02ee4fc444d8c390bba1bec05d8ba915ae04a43778e2f0c96) (ReplayFast.packedGroup 6 0x1774011814900ce022c05d4149913e2f3402e8149025d091619887ed074600b49308ad28293008c00d807115d602cc3f68b9680bb1774011805d0292227c25c80bb0d0e30c45e680b314262e5a0a4c64505c616fc47e8dfb0c8a0b8c47e87d1118e052425c801b0df105262df8dfb1fe2507c81b405d8bba12e405d805d0117008c47e801b026619143e888c7071605dc171889f00e204d412386870b961774717840d15262a646ad8a1d135e248408280590fba2e0c92080d51a3252542f584090c521244045413391fa53d409a405d8bba008c44f84b901761a1c322801b00e201745e68e2f1ab64574082853717c904161978431277101760118645173e05dc2ee84b901761a1c5758c551766409c3774059805a00a42f54023913e226c02c827318ba052402e800f0176008c02c82450c0605dc13981050e6e5dfc02e800f0176172c0a4869124123222082c5cb0d22314456f8bdf110a4f0c1c68fc321c22a4c5468a99019e26ec4d389d912421d043a184fd09b625344b182e70cc60414099842f2a4104160828e67026d0b9e4a686bd0d821004082923484eb276490c427382ee091402c802300ba003c05d85cb02921a4413a82e704e50df67b28fff022d0b9e00b8f5a84eb23dc00780bb2b0e377c42286b9195e111c12a88ed06125cc4404880711a6149c906427380ba003c05d85cb02921a4478542459136008c02c805d001e02ec2e581490d2209140bb814900b200d402e800f0176172c3488e2f081a0f8c75d8a93151a2a5c76f8a1d1b9e276452381b726ae198433193fd215e49342c2837d0b5a4b6c505895f026d09165ec8bc112523ca203fc9cf09390166139889f00b200d403f802300ba17741224273913e01fc2ee8059006a008c3dc8272848b090c1394059848a052402e8c7100b2226c151800f01761a441448274848b017403f8c710512003c05d85cb11360b9c0bb407f80fe017405988f71ab901fe02e88630b8643b405940238046017403f824504fb5064657424580ba008c3c5807f913e0524348805d004601fc122800f1771091646588090c8501fe0a48691006a2a5c523802300ba0a241f3402380ba0524348807f006a09f447b8455004609f4462805d00fe091400780bb02921a4444f92f52e660fdc22290951b4109f602e807f048a003c05d85cb02921a4413e8445025e227c44d81772e620cc41e38a9308d62ffa1e3c5dd143a26bc4d393f70e6e375213ec05d00fe09f2122c2450046192c1e38acb00fe300c6058119006a017400780bb0b96052434885dd0166226c0ba8c09025e1cdc23d8a27234e131c4678a93151a37ac4d389d915ba45bc19886830f9a3d2a1e3c0230c9601fc01a805d02921a442ee8479078e02cc44d967f144e11ee6ad846a878f01740598175078d11e603f805d001e02ec0a486910e92330c50e8a93016605d4097963108d7234c40482a31bbe21144f4402380ba01fc011800f113e2ee222aca97148e0f9e75f8c8883271d740c9437d9252469c6b793fd22a641bc23c427d9e2e23ba011c05d02ea04bc47b889f113601fc1b2800f0176172c2ee817704fa1f44463838b077e0ef45ce911718ee008c580427d80ba04bc59a8a272e62226c47b8035001e02ec2e581490d221774b3f8d8b1966330c6fb8f7e84eb50a47f9407f84fa226c02e800f0176172c0a486910bba05dc03f88b70c663c2465982a3285101fe0bb805d001e052434885dd04ea186c2e388f727fe1c5403f427586fa01741f38177001e02ec2ee86f1195e18644c38871070208c4183934d00a609b4b0088b525ea09d45498a1d00fd0df602e83e702ee003c0a486910bba22e445e94cf06fa3c2447782a30de232bc30c887104ea50a403f43e78c3a1bc44c38ea084fb01741df8637021a42ac85083850de202320bac8f713d609f20abc69115422a7c5528a1d148e357c0ba407d8b962a4c5468a97143a276452385e70cc63afc91380ad01b101760a480710bba05dc02e812f097202ec35f85cb0d221774717840d151a1d2c69089d9194e159c33086630b1210044b08137203101760bb805d02921a442ee823924ce2a7c546807d13b205dc198889b113e01c402f8fc1134a0444393958701761f8c35f86610cc61b34653847b02ae2d1439b874307c22b7c26d407d913e17742e5805f0e4e01f20b7cbbd01aa2e1a02ec89b00b904de056817102b101760a485dd00ba05bc03e84b9025e00c444f81371ee505be0b780710d221afc8f483e7198634a450e8a4315261c14467845511bd0f9e9d88bd4878f227cb98416f8d22018654f8d5b0f0d01760a480710d22177402e803101761afca1d889b0292017403885dd006202ec35f85cb09da1a441e38a93151a2a5c69089d9148e236c46f8ca723d2198433197790b12069439b8401134e258405c815900c205bc2c18706878f01742ee803104f302ec97a8245881a05da0ddc81907c105d638281bf02f9017644d8c710f7e0174276814900e21774348803502ea5ce444f84b9177105d63b980710bba1a44454889f04f2096425a85c9097202ec42e89f3268612ec48e90d1054624e46e98ea91bc62a4c067924120c501763eb817700ba05d40dd864b00a23e8c4818fe90956045a0bac05d029201c42ee846b097202ec35f81770686226c3eb86910376192c1e3805102ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11ee2df862d1bf511e61dd8b0c825316fc47d812888d7222438c888a83fb0cdc1fe8f69206a0f6c10a81fc86bf04fc053c0a707e90926206835f065e092222ad7a70a25111e2df87c7110d084e3ff82ad054e045c29d92ed04250f8e40a838e87733a2caa28d2285f702ec62082fb17520ee48288c388773228c1f142fb87c60ee41f180bb1882111c3cc879b187611545ed950705f653f222ac0bb07323102223c0bb115631021f1c3e3178508e632087d504710be617c89da869b1d6c1a688cc87cf3f7c6e343e381760e9462043c7915e31021bfcee512090dce243903c86e3029c1f6425b91f6096a1b4c4910ea2000c4d2435598c2003c61d434b8e8e13f21a3c84f28950bee1bf947e85cf210c44542e382864a045f342df8f423b6213cc14317ce2f54720914884e71cdc6d2854f13b5050e44e802317ad004e7178dab081a1b8c0098359112e0ccc33186610e9605c42c4814284db356c4ef8d6884d7330c608407f87823f8c7cd863501ea4d0c619400b9846172c53d40018016000403f42599196233c76482cf0ac22442128c62d09b21eec7448db3021e187a122cb931bfe302a11cc287162a045a0cad5691621052e29586850cc105263b189451c5e2a5c5238a93135e10340a1800906660d4c75f80da828738bc54689d911be10d4653840d0ec60f844b086510cc604dc972833502b101b62068023113622740368c1917124fc46c48a068267227400a412d935e0b22067c1b3086a275a059c40d15262a8471788cd00ce1a3449840159136005202ec43106bd005602e801b00e2008c60e8031182e10345678c1b18421cdc0598f6b171200545eb85150862195c5a840159ed62e2412388fd0e6e006c0388365002a19143178c01182a17844d8879d11d237442628d9d1e4e3aac17d81d713b502ce011801b1842306c0188c1700ba1a2c3468071183a10345678343174a12a409a8dfd07422894be58c0107520d3c4a48067154226bc3098e3e80cf159c91183d680bb006c0388023183a00c460b840d159e0d0c7178a93151a356c5278dcf1d6a34842b3922300ba20240598c2111fa033c600879d00ce04b400a8ba509520e8437192ab05bd04b600d80711c5e2a644908a931376008c5678bd722e61dec7a48fc308620e347b588bb1f09033e47e801b00e219141718967026604145eb40b380463f9a033c01b00ce01c202ece2f004601747f340678c5e390c60a405d952626ec5278d5b003601c40118c1d00622b3c7668c21174a23f47b587d31712011c6008645118e0ef45eb877b020a1782023c40d152626bca4a83a3149e3b3439b8a9912421e743ac86131cda122c0fb81ef095e266c023834e80b7136c501405981d604b2019c0ab06e5008e44f805d0046006c44d81770066192402c806711fa02cc06787b9118e0e2c1df805b16921e3c3c6814310120854186830709c609b424188cd100e2a4c93989af137659641f688e5025e503c1b88b3080b7008c00d80b30066019c47e8649019e1ee446383bf0bba226c0bb80711062210c02d82a3153e356c11c9441025e12e405d41438f1e1e3411f802109c5033e2ee802300ba226c019805900ae019c05988fd0c9205dc00d8071006202ec34380cf077e231c0a48143108e024c2db816f1faa070c0a581950e6905be40091751119050e37c81170286070c4248fd52bc658ec4004149a8660a8c49c836915263ad4b0884972b69050e0a594bf0e6616f40ca97748167008c02e8059006605dc44d85dd003601c405980310176050c08680ce8287177405980310176008c019805d00b219240bb889b003601c430e86e509e6033e34385cb28660944135834704b102ce011803300ce23f402e805900ae19240bb85dd0f72370c42788c71b5a321c08b878f0716010c4618f3d0c3a1c6c4048143018e37d45ac812e80cf02cc0194059804617c4019c17711361774019806d0176172c3438059172203542f38a1d1526581446740598bba226c019806d017601640338de30bba226c03680bb0d0e172c0bb80cf152628744d785eb0eae3462067c89b0bba01b413c406780b2177444d803300da02ec34385cb02ee017454185eb143a019a02cc5dd113600cc03680bb0b9605dc02e816f01aa125c02c94411526339439c8737172a01ec5c9405980ba05bc24b8177019e035406b80290bba226c019806d01761a1c2e582a3102e205403d834f17261c243ce834b00cd00ce0bb805d048a09cc05d85cb0d0e00cc54981488067293c50e89af00b221ac0fa82e701aa0e9c2f5803306b20d549a0841310dd0b9e0fa80590bba2e1c54187ab21b217ac67a92ab078d09ce122817700ba177425c812f0662100c1738a93149e26bc1398ab7170e2dfc54187ab03ea436467a92ab06ae0f1e40b88150e7a0272139c2e704e62a4a173c5dd097204bc01881771136008c00d80710c0e56e440482a311fa1ee45d0427382ee177425c812f048a26bc8018b04848b05dc44d85dd17222eb406a8245143a26bc95c80bb0972485409742458bba008c00d81771526248c4e3889b15be01c45788e2f192202ec34c82a309721f8c09796b7066244bc488414995e202ea045c4970f564012033ca9315e1017644d8023003601c42ee805d025e05241718177080604d4215806700da02ec9838245171501b6036803080cf) (ReplayFast.packedGroup 6 0x1702162c217088a0e241628289061e279499442c5888a003c00e42898482212c09c87b12652167ca5042618312209410b814d07ee11141c1838901da08d49c482610ee2121c11c88a104bf003c05d88d727e223cc4678a93151a28744ec85e520ae198a11cccaf0c3a4ca4311850510a236e2053c445001e08e405383ec8473005411c8445001e0b54049830b060e0bfc9948b7504be0fbc1448ff713ca043c4518619021a336c1e7854d0f921214251876b24150a26007844504720b5418382c484bf0054007844504720b54185932905fe0c1c049971d17e201d42a6828913ca09f430c810d090a1dbc251876b0eca170402a888b0506097c63442898472003c22282d5060e2dd41c5821705110b5648f82b300e62fc211cc445001e00741548239042e003c2228135058b2dd4148c38b051108e60078445026a2dd41c582392652045c4288289915e090e00a8c68847300540078445026a2dd41c580f501761ae46578113076e22bc619903b179e38bc5148a928427228c210401d87da00741fa41e18ee2228c10541d3842620020d5c015159a0dfcaa44193aace556a0c8c5f7194503061568443018104be02887d5001e16fc3238ee50e661cac29281910ae608e435a4111817214bc295819280e32e1405d8031115e00d61d287ac806300546268b99179e0e8c6ac4023915e117200dc3371eed005e39b83f9084a26dc1cf89b9037a26b44f08dbd0bb20fea00ac01700620a2400d807100460054097889f022222745df804b0856274454f85fb233640446cf86b9006a458c31b81048237012c4074031913a008c088801b113e2efc01893f1002a04bc6b38a93135e22a405d8ae508ba06ac5c481bf023623dcb988edf0d720f4a0d5c015025e012c5138031004606ac31b864b0bc2415cb7841ab91ee008c00a812f113637dcb968c1a82ef003c05d411b8236008c72d41438fea0a443f9411b8046006c00a812f2dce2882088c01b004645e203dc4bb1a0101b64528bc8803705dc011889d18420054097801b00e20e4c4e889b900da008c44e8acf02223dac0a18e5b1712422c432811b1ca901b600a812f003601c4011889d08562b3c5d2889f177e0cc41d0916709520ca2030c1e105a90056011806103561d24151889d00f6307456784b9002a17847ab806d0286074c0388431124e05da0e9c0150972178403681430036227c9f8900d177d030e06182968357008c8b340178046484a00ac89d00f6008c00a8023097202ec60c8c21113601840368143002e01c415193b680f72274011807b0512308203dc4b9017601b40a1807100f630649f893b1153e356c44f8e2f177d01ee036814300e210c40d58061183e2b3c25c80bb00f6227c44d8bbf054610340e989b12ce1074e37d806d0286459c29c81048357018460f8acf097202ec0368143113e2efc1c691670e72202c0e980710a2a4edc2f08c190c5e06aa0e9cc210f32090a03dc01b00e210c4011862f058901860308023113a005403d81d2858b192460a8f911975074e0308023113a12e403682c5183a308442188fd0f7234ec3c681d30f1d0b160308023113a1dcc00ac0150a41074e2bb9465100d05461568ad50ff61c02030c89d004601840a88023113a2b3c25c80bb27e201b40a183d10bc200d460a889f177e0cbc717840d071a3f0c5498a8d0dc626ec4d389d92602074c3318661015a24bc09b40618046227425c93f100da050c0388d8900c2375a0bac46f0aaa3862036c89d00d905260cb8420826b078c0538f9882673e4c466840d178901b6099889f00da008c8b384a9174a12e40bb889b07a230840ba87b9058a2e244c18071004612e45d28c21074210343b98acf07a217844d8814911fa04d460087ab0c262bf416488090546108c56a960d0ed10b16038802318421ee43b982c5077e17844d881490c923d320a4cacf01764fc460c8e2f02922a3469085670d9904ce44f806d0046459c2548ba5097202ec0bb8c1d0f3e04cc20693f1184238bc7288a93151a205440b89af13b20e9c1d086e302ea4d3c72486f5112e0cd4199904101790e9e01184b9017605dc09993f11c5e2a344ec8d2100da2e948b38c21113e12a45678b89074e14c400b80711b12004a298c023097205dc1e888a9184214c40ba845c8a63008c60e89b1159e02ec09993f1031e30620a8c01718410526717840d07422a343a58d2113b220e40a486630cc2004c3b181510a5e07a427e43bd9fa601e2036c3bd0a622c340364537a4461d8a0c7c40d1c5e1d2c76f8a8d107a06f4690814908ae237a036c4b9004614c4088817500e2362460c93f101760ef444f8177081a38bc036874b15262a3437a88310ece373c69089d90bc25bc43c188df25a2192c2118421031e37d47f14111913e2efc08881328a63008c6104521913e2efa289c1b7086a118a1abc0db06ad13ce0978bfc88bb01c46364459871e4df212bcd3715aa1e0c3ff832702de22243dd945883e310cc775870521fa11641eb81f104ad00ce0578032859f33a44c3810d0de2188212ecd29149a17942f688930b9e03644a483a905960b3c3af404da202020c026845d04b9016e02d853089d70cd426d44e38a32552a25ac4e1038912769239329055a32ba1e3cd410f360e2c6c995d0803b062400e42fb914a4fc205dc2fb01760f1a24bc2a3272d)) (q (ReplayFast.packedGroup 6 0x292c4e38e6d07b60f740a9827512de0d3c0e082bd08bd09d64c784af242e4aaa12ac01517ce08e696c88b08417005410592f117cd082e1cc80152c36039400780bb15de00ec6198c1117fa315c2e884c50f3a0ff41ca873713c226944d38a591496271c6d28e6d07ba088c0a982cd2b4502de05b816b802a532c15a8be6816f082c1718015016e05ac95a8c56841700542e88c3325b257ba0b5c015016e22c462b40b7802a1cdc14c803b18663e5c5cc4071908a4bfa00fc01518663044611941718ad005e00b88fb108a007c7fa8df2803f005c47d8cb6802f211440d87ff002e007c03888a302d602dc47a416b888a220209ac19908a904564ee8a97119d01c60388017108a228c47a8de906f101c600f8017108a206c3ff8135001e166c4f28d3115da3bdc3b8401f802e211440d87ff026a095400f823928b201c408a886c80e332bc08b884511ea206c09a87ff00e21664aaa900880e328b41568117195e082a00fc81b108a1ffc09a800f003e23d47fa8071088a0fac1f28117039222842a185990a76188c356845528ee0662038c845003e23d4211800f114601c200fc81b108a095400b87ff026a003c65786f103920ab408a82a104ea1f1c450888b0d5a1594451854900f2106c00f816b033109d6a2c886c802f005c00a8b990e92003c05d88a118460ae4a544017802a2bbc422881b0ffe149c09a8749001e1f8c00b88a11052308c11c8267146a277450e8a9704b2553211cc7c7001e18d411c85650b225194698922b0ee2228c55542398c6a222c17f82d3064e0144291852509aa34c200bc84510361ffc00b80151822149c00780bb18661f2c2e8823918be38ec4848267802a003c05d8c330ba21f2c81d8660847304e43d88058802f0054422881b0ffe516462681350516003c089825517ce40ec00b8caf055a04541838bfd0076222ca25842507fa0f6c3e489c71df62ed200bc84510361ffc47a80171fea13cc51681170417150c2cc954b0c45005e00a884511ea0f441fe8be7066e108c00780bb1822046457788cf15262a3450e89c307b60a2c09a8c571986308c31588a50c3a2f3c07280f50896005c1e48c5f1fd22ed209ac81b17c5044e00a8845001e02ec6088c4d021a40ec08988f5265242b44c38bfd18460ff446785cb152628742f2804510364b7c3ff4113802a3c241b288d715de1ae465788e70fc20ba46748bb5179e5b844678edf0742011c54981bd036e274452189af21461c0c2d483d707560d3c4e583ff08820c6a076c7d500a2141a018c015179e2114b70800f00c240ec0238a43189a2e6401886b91d7d018647d8b20808f00540078d5b009613cc10b903b119d00c600a800f017623d499488eb08462ff447d8030803b011c0078445003a018411c81350cd9011e00a804718d1018600e8445001e024c1af830716ea03b403083b706ba2652030c01504ce003c00e844501260d7c185932901da279438b8711060e0aa403088a70416180413a968108fe463c0894275802a01844538267001e0074222809306be0c2c99480ed13ca1c5c3888307041618045ba9451132a0f3c66d84b302261f0c1b5420bae521d82089c01500c2003c00e844501260d7c1838b750716011c14440ed802a003c00e844501260d7c185932904ce011c3738904808f005400e8061088a003c05d821701da011c45293f10226024c429835f26520c1c35c89e516ea043413a9207189a2e64a778a431d7d044e222800f047204d45ba83b706ba2654657820a808f005400e8061114e011c3f38015001e111400e8061114e011c11c813516ea0e2c15180ed042e02ec9948caf014e044c4578a930776315c62f8bb5179e293c7664047802a0a8c0769587042e111400780bb0126214c1af932905160c1c15480a713ca2dd454a810f021a18641c58a6b115e2bbc6328c5718be2f3c5cc87f7008e149c60884a1090903b610b8445001e212c994827d13ca17e411c81352f0d00762228383071622bc00e40a7854604ca00ec015088a0e2400e8061240e08f47bc891f029a31a400a800f0176085c4258c4d20764ca47c986b9195e2a3461989d914c500762228389001e029c0f1801c814f00540768061088a0e0c1c583890482029c144cc6f02d30054af240ed802a0184222838307160e24007809304ce0db4076830f060e4ca41f683f506ba06241e78cdb114e05a4070828913ca085c388871718de1804243829d04c10a260078ed10c561b9c27291450d661424300427587160ed414e4267812611140078efd291e0c2c1af4261802a5be212fc01518ca337462b4239923e0b541b840a7888a01841c183b5071208b411c82672712085c1058caf1dc6029c2fc4239a4e63f44b33420b8fce4ca2053c5951115018600a820b248e11140538389060e01847cc8fd11b4205341c1838b1142228c1308217051208d49c48771090e08e412f88af2dc1082e22280a70712082c0f1830707d2247a105c20b04c3111405382910705082e22283f5014e0e240078261058a082c00e82888417005405382610312209410b814d07ee11141c18389001e024c1b6830f060208f40b493290d72082c1ad87990f8e139430f8275076e22943294275802a003c05d83cf1da24fc446788ab151a09d4611435b91161dc42b6837f0b82140c30f420b86b6082a1bfc56d0a1e) (q (ReplayFast.packedGroup 6 0x26fa073c845195e23d407381151c2e01bc42287ff0f0604d208ac845195e23d4225884511ea01c400d8017001e02ec08a8622826b16444df4115884604344aa813481cf00544228caf11ea108c475807100de006c00b800f01761e6443f87df01ce28b408a976b021a22ac09ac015176a2e641d68152822b32bc13440e7802a1f7c3cc8caf11ea108c007976b0c3618d431381c9022e4fc435685a50a86043cb8e96dd089622ac00a8b390a8614ec6268b99037e083c1fb813480e301bc422800f00e228b456a80e7195e54140a893291a1e3d02073c01500de21140388a2d03a62b540af85270036003c0738059240a1ef47a0823f1b420fdc0f1903b022a099a0f1c84500de057c0738ef700b1039e037807115aa1eec67f405980b21e32038c06f02be149c42288010036003c0388f33060e078c03b946521a21e643de823f01ce22ac11b42559ab6003c05d97311a3a2fcc59a8bc4846f00540078bfd2076099c65c8d6681cf32bc99a88f480e3005400d8017001e02ec3b6836f24421e644558c5717fa40ec6088bb51ace2a4c50e89af19862bec1528c2280df006c007881f00e201bc14788750ff648847998ce280df01c400d8017001e02ec03780e704ea08dc3408a911b1a095211bc01517fa40ec5cc87cb07fa281a073c015001e02ec00b801b101201c4037826b06ca3f5408c80e715de313462b8bfd18be40ec61987cb02660ff439b85d129de3b7c5498a8d134e2b7451381b7067e3ee48268103098e14044a840e782662a4c54b8dcf148e22ac4578237074a52ac073879b04f22fd2073c38b188e314495486811c824d0c0738d79181603d425e42798f3641ec6228bc707aa229460d426b8c9a005462b8c5f207630cc01d8737035b1744a01406f802a01c47ea816d103e2074404801b002e211400780bb035a09e46268c5718be40ec099873715262a3454c89af124201bc49a85cb2b46082a037c01500e22ff400b8c57103e2074404801b108a09ac5e7811300de37fc5da42798c9a09ac00a810d1e12003c45390ad1bde32bc47394650d6e0e22135c10d1e12003c6748b6511ce3ccc40394650c4506b600a800f0176005c00d880900e209d413581ad1faa05b4099868115262a5c54c8a1d148e248413c8aef18ae2ff462f8b9900620ff40df8465114a308c382870b0b96047c579804f0d7a020c22c8a0b062e0f5a13ccd8d172639d45c84275802a31346228c47171e1e6c6a2426b8846202442288f50d72006c00b800f01761a04a778a43047236344b582559cea2e4a11cc0151d7e2e620d6c015001e02ec0d686b11a9e53bc6c689d117fa4fbc5f341ad82d64a040a9c015189a2ff46ac8b9882674e5c7c98bf280e33f5400b8845001e01c4099837d02a621d40a8864c826701c400b81ad0c9a01c400d8809002e211400780bb2652111477e81070d7221d477081331526373c457838b070603d48268c2b1cea462a099c8cb05f604ca0d6c01b108a285c0d694a1108a003c00d8a17035a1e3425d8071101202ec2cf8d1f265208e43408c7517b908e64658a931b9e31d40a28279117d06b642287bd10ea3bf44758e910b36339c6c74071802a0f447ea816d1012006c00b8845001e02ec3f18c4d18ae3e4c81d8a93151a2a5c54c89af1b9e27645238921047201c439b873b18be06b461987cb04ce198c12a87bb1822454c8518e1884ab0054422801b0f960ecc61941ad802a005c62b884500363f54626800f207602ec4048f93152626bc54c8921047201c439b8c5f06fa21d40a8c151035908e600a816d001e02ec2e585d1184630cc0a988a5041700545f385d70bb2172c44b8aef2dc22f3c07283c91d260fec0f781f7037e194431f4071802a003c05d80171012006c6268f93151a27645498a1d2076315c40e8fd5108a500c038837d10f6054c5f3832f179e10640ba88f51c2e082c3fe88a50b4a308c26a826a84170fcc0a691cb0ccd05d665788e71f51054e994849d0f8232ba038c0151012006c007903b280602ec6268f93152e291c54689d91526373c1e88fd502da207442287e318661f2c1338663029a02e40388efd1b4221d420c815318be1c0c3058553098e38620a9c015179e1f2c6198c4d001e02ec3c684bb1d7501c600a80171012006c007903b280602ec6268f93151a27643e58663017205341338c33152e291c5498dcf143a293c62b83d11faa05b440e87e317ce0d141978b99179e039c20c83ef00e2317c9fc807f914a30446618c2280e300546198c4d17ce0d145cc87cb1c763044038879f176a49fc03f407182ea1d62030c4590e0500fe83d86bb2061006e42288fb11da085c00a801b108a23ec0309009007e317c5f08399002a006c4578c5e807f003c7a78ee5011a0c247a08701090615aa00dc0150846211447d902300c2005c00780bb0ee601c470b801b0b7e054c5f3803b18662ff462b85d10e6e278401f89b914a202dc5cc4153908a005c03088fb084601c470b801b0b7e054c3cc879b110e223c5fa8bdf10120c541cc8b3c82a7211400b806111f6108c0388e170036408c3b9815283831f543ed41538b7e22cca59816b016f1f54028864726c9006e81187e3002a003c05d80b702321bec105825504722bbc01d8c3318222ff462b85d10f3a0ff439b8ea5003627844d289a7044a088c08080ff13a2) (ReplayFast.packedGroup 6 0xa6c03883f72dc2529c67488a3017651bc2e5811280e300543488aef119e3b7c5498a8d152e06fc50e8a4717324934a4b8ce90bca2ed45e793f50bbd018600a8dd717ce237c2118ca71dd60454577834f081e233c76f8a93152e06fc22b8989148e2e64381810d292e33a42c18389176a2f3c3d2821503e1005e87e8a431ab6232c4678809002d013600a8c230d22001422e943b09e6045457787e315422a7c5528157149e28744c48d5b148e02ec71788cb119e3afc3828703179e20242078b990362116c2d3855d2ad20e3c488825d124a28343a48757090e1d4c022804d0a2e5cdc31a851d176a224406f827b1fc5006e00a8c4d18461a44002845d15de1f8c61987cb0b920454a1d84f3003602ec036840f00c201d42a8853f069e059462f8dd100de2a8454f86f3143a356c12c935680df3bac65383d680db172434888cf1dbe2a4c54681bf036e28746e78d211ae6179c307916f1bae329c2524061802a1a4457796e1081e5eac21188df146e2a845528a1d148e4d5c926870309de15fc22c401b8b921a44002845d0fc6055c77588df00361b345468a411d9e233a00dc0150d22001422e943b09e6055c46f84231c9e20c437f8ca70b922bbc6e88537058641f44a28c5700fa206c467801783a635fa002c0150fc6235c00780bb108a005c00d806f00e2001403693f111e6018401f8aef189a315c62f8c330f96308c04d8a9b022a044c24380851d2d00fe46b88f3001e4fc405d803f01cf2b7c73a8ae2807f0994433803f1bd236340be8a430e0a1c0c457845b119e2a4c546807d143a27644a1954d0cc227fc926846f2185026e00a88d711e6003c9f880bb15de313462b8c5f18661f2c6118113022a2a6c60887d5010a553424880e7148a290c6e78d5b13be341c93a809b04cd039e00a8aef0e063afc2d38b9902fa01445138a230a3d021650c8d29143a372c5218a931a0e1c0c93a845880c3005446b88f3001e4fc405d87e312aa2bbc6268c5718be30cc3e5810718462ed40898737022a2a6c3cf86ef01ce0d3c1c8919712be27fc4a384f3145a02a40428a191a5233dc6e58a431a1a0182042c01518461f2c62685db2a9a03642488ebf2342021203fc6610cce069c827406d80e20014037801b002e211403f81071bd204d473a806c826b37a44528bc6820f00543ff85430a4e00840078267046e40ec4ee81d31c2e2a5c777407f802a0014038806f0036005c422800f00fe229409a817518ae2ed45e7903b0792054c5f38a2d020e11141209038826b22940078017003601c400281350a1a005462687cb2dc22e6481d8a06826b005412388a5001e02ec00b801b00e2001403f88450392313462b8c332dc22f3c81d87370ba2233c5498a991b9e269c4908609066204d460884f30faa0144320850726510726452801700e205d403f41998d022f120bac8af1cea0e945e34151869210b41bb4115882206f476f4113902a53bc6e98a430aa61c0a073d275190242d2065d04d0ba202d48a989a913ba198a03fc01518be37a40364005802e006c03880e7000a00c432640479c822f52018c03118a222ac96c8d8d1bfe2e42018c8ab115e39d43d383b10489001600a80e7048e01c400d8017001e02ec6268c5720760014b708bcf008e274409a811500fe00c40658112826b0054b7088cf152626bc5e78c5f0e6e2bbc5f380e5065e39e44d381ef03ee082c32881bd0c7d0456073884526520304657407f802a0014b708017179e011c4e8800f003640ec62b8c4d01ce01c405d807f00621f84856407f802a2ff4b7088cf152626bc5468bcf18be1cdc49a8be701ca082c212892c800b0054007801b2076005c62b80e700e202ec0028bfd1ace2a4c50e807f002a40ec45280cb802a13b46268bfd1ace2a5c5238a93143a2a3462f873715de308c2e589351bfe2e64579804f0bca4ae40df8ebf0922034c06580830e161af4505845907ae12bc146833d03da08840ee4005802a039c037801b108a003c5168407022a1ae447a93291c2e04d460884d52a6e16d428c80050c461ab42d281c92dba5c7429d80790832066209ac015108a045435c932917ce01c41a1800f003640ec62f801718ae313457780e7048e02ec09a8411081e229461185cb023e20540ba4135802a233c5498a1d0269045600a8845002e006c037800f20760df408a932917ce01c447a8e170686317c62b80e7048e02ec0a888cf119649d42088815114a005457783910af61cdc6268c230b9605d422c8703103229120bac7370f3a60cc7ae833910b5054600a800f2076313405d8a93152e287452388a51846330c75f8c111732001626a8004826b330cad14115801e02ec6578175055a086c1fb8803029a233c2938cb90cc9039e42280e7022a4f4c00a811500e2006c00b800f026a05440a98ce903c62e3c62683b10539078e00a8115001e211400b801b00e223d435c813502a2054c67481e317fa359c54b8a470471078ea5597711159054e00a8153063e2f3a0a9c0152e662a4c4d7831f18ae26645fe4151801e02ec00b801b00e205443408015189a2eac5e294ab1c59054600d800f05f504d600a813502a240ea09ac13502a352b414e4135802a2ff45da974319a50456073806f2bc5039e0738115022d028600a80a0822b0054038806f002e211426a85990b261f7c401888b05a6)))) (q (q (ReplayFast.packedGroup 6 0xc2439640098f02153c4ed800909490b1636782c4814b1e7c05243718d763aea03fc89700fd045634b811486df4eb446041af836606ba0e9ca2d03a50db6039882086bf195437c435d8caa1ad205dc67901750d6e33b80ba81df03bc05d416182c202ea1a4c54101750d1635280ba866f1a9c05d416382c602ea18fc53d01750c5e37080ba862b1b7c05d43098d4602ea183c6a101750bee34f80ba85cb151405d42e38dd602ea16fc54701750b5629f80ba858b174442e42c38862249a052c00d01490af62e5895685734b2424742878c820a1a0d7c6d1035d0ad61d18882855f173c43442ad8ba23262154c80b0b5d039e073815282971564592409d8b96052a014c029013904ee2b0813a8133026428d40f7923203da095c3b7025500ae01588d4805b00b443742a58056216a150cfdf2c6d0a763dd84aa85371f0c2e24299909a2fda148c3b50af10a363da87e885131ed433542858c621ca213ec67f198509ee3ea8b1484f318b48ae42759096512a137c26f048509a6954806084ab5dcc0a4421d88fe3ba20ccc84f1559003e1d2800e830b01443e1818482eb525c046826882cb19cc05d409f8cea02ea007d04901ca0e2c1d88b81013e05945de8051001e1f0c6a881851a0a2a3a0b2d04901ca37245e48e41178e2f3442786ec813f41240728235255209ac82480e5046a0ec45c0800f801e2f32020c67b0175003e02080052e1e003c32386350c822f140cc8bc0801f059402080052e1e039404f8bbb001e1fbc21580bb0d724d1c7418bc11b8e2f120b2c041000a5c3c07290490faa2c549548165178a37fc0ba8bc11142066671c8bbe813f0104002970f209201443ea80e5013e2f146ff8bc10a0e3c1471c8e7f1b3e2efc418845308ae3b7c0cc90ff0175027e02080052e1e039482487d5162a01441c581ed0b7e2d7410e8bc11b2a3f64267859f04aa108c9a396890175003e020800f01ca41243ea8b1500a209d43f786b92156027c2df8b5d1b2a149426785992c5e4a5c73784b684eb4aa454f81651ab62f14b99869104f5061611a87eb050a4ccc7be4165843a01049548aa1153e2a9c50e8d5b124237245de8d95030a16cc1d88b810c8e412402880e5008207b45e0838b2e1e4dbc81b82e50a46121c267859902ca339cb408147018e03846b58bbe84ab03941c590332d02051c0708df482cb2eecb98973308564e5c33e88090e561cb40b281b111160c54232421da0920ec45c092a91b922ef4028864726de165c6ca4185800a2f32020c3b1170241240728185008207b66e38fdf046209a20c2c18501760ec45c092a92092039410e8dc9177a37fc0f68bc0843b061405d8199178a2f2c1d88b8125524124072821d2e1e3fb435f8aa50e96291c22d8704843b02ec0cc8bcb003a095451382752e662a344ec8bbb178a02ec39f8abf178224ac04f809524221a7433184c7067a2044409875c83db2f144f3801d04aa289c4558777012901060c292a907622e0482480e50082279c5e6812f04d506160c28bcc80832f041d88b812552412407280bb125601045e8801d17765cc40f68a591ab64e5c97a91df043907b61d88b8100822f445e582df177a2f34097c7d5162a23ec097404197961cfc72786cf154245946e78bbd00a2191c7dd84bb00822f320c2c3b117024aa482480e50716003cb87827904fa09ac0f6805116ba16fc32393650a4a1b842cc85a11fb259cc33a872d030a01e425685fc84fb2f045e28e3904f72efc450817484f34cac13acdff04d737245de4269821a0eec1c24015802a45b2005c0150015039600a80e4841b0054106425d802a1f2a12cc015126d091600a8934848300543f0403b802a00ea048c0150121009e00a80268073005401c423f802a467211bc0151b69088600a8d02833f00540cf4045802a01120a7c015029d086e00a941284170054beb41fd802a334a0f8c01521cd07b600a97c883c7005443941dd802a5b820e4c0152c35065600a9678832700545b64191802a0f3a0b2c01511fd056e00a8bb482af00546264153802a2bba0a4c01518c904d600a83ca822700545f34107802a2402071c015114d031600a8904815b0054608409b802a30ca042c0150c9d01f600a8c2280eb00545e74071802a2e62030c01518bd013600a8c56803700546374017908e00540028901189a308c00d801708ba1afc05d86cb0d921ae43488aef009a2a4c5468a99143a26bc4dd89c3124201845fe8db508560ff4038807d029a358c33d867700ea14fc53c81cb00f205b4042840105d2045a042c9610bbe056c05685e680fb00545fe83dd07be225c19f833d05ee179445180270922315a03ac01508ba2ff42158d630cf634f433b853f14f201e407180c52a96043c08b8be702d611340fe4071802a2ff41fe800508ba10ac62686bf01761ae45e7805f2c8e3b9c2b8814d1732039433d8d3d02e634dc0878dff2b3d018603a8061145a4084157878302c60fcc973897680c32c440388a790292018203ac1952ad201c433d853f08320182038c163032603ba030cd631c3a045a026c015189a001422e86bf0176006c611869115de359c46784f3081e378462b84050eea0ba40c88116802f00546118691000a11743f1943b09e601346eb8eeb11b6237c65386ff17ce20c42118017011201bc200899714ea210403080630aa2) (ReplayFast.packedGroup 6 0x943a4809b00fa19f40f4815d029203541838441199607a40a481090dae1b6446b85c915262a3450e817b09e608dc3f28d55092905ee0a9811705d20a7c1eb813f126210648cf80748213235ca1d84f30416045c14f8321027e0fdc1108831002a08f418940d58b92054c367943b09e6082c06a83f7082224c40848a9f13be4b3c3314109994e1e4a06ac6cf088a233c0c18a8c80f701ec01240b389be121203dc1e907d201f433e815d02922024409881101aa110408b844905d205ec030845d0e7e005411b820b06a60434038807b070202cc18582ff0212186c25d830108961c8c44441098e421c7caa740b3871620444098153061e042425d861b0c5a02b40598075076a056c3d2804923b20af443c8cb1121d02ce79f80b288971cfc1748811102601f40a9880906020424185897e82135cd439f85cb1022204c1878d7d0896042446d444b90261b4c36a808907ae265c498924f08223b2406981b9152a2a5c4998a6b0cbe1fe2187c5cb14b2245436983f08603054c3cc87c70efa02b448a86d31e6901ee39f82e900fa054c10a8231061e0c040ad807b0e421c8c30d888b09761e643be8cbf0da6245203dc301061e01c4223888d1e7a02b42d3871f0f32012403d861a86a70e2418783010c3a1c8438f888c85c323ec28541798e9239ca06ac67d0df601dc039835d1b8e01c40bb845d00ee180c03e8149022e0ba42248061002a1cfc11b820b053e0fb41fb82e108321d2c03588cf00ea10d454980d507461b6c50e89af1d6a0d4c44b858b0efa05e42f544498f62260a0bdc98702f51116367874a88830c1c1848078848316dc2d1888683d30094089824101ca07a40bb81e3029211741f4807d0e9201d41978153102620440ee82c900ba21944d790f1262a035c41342d385a60c84723443990f202b20f4c1e908ba0a8c1f4807d0b96044c0a4815308721f94451851500e910e615181e908ba0fa403e86871146078c0ee806a83d3090c0f4821702b90fe654f804b295107a6121824101ca01d408984f3084a0fa403e8149004a1d2402589d1153e0fec0bb85cb009626e4409874907f2044c21281532486085413a806103fa1cfc1118d55071a26ac06b81e91d250fee089815308ba0b2495689af04910906451802483f705341ad41e983f625e414041ab848242b20b9cebf02ad05760b9845d035605240ae81e907f5103633091a10e09052e0ab807d0cfe172c030809b04ba07c4c018af9148a3aac9fe84c50992052a1fdc0610e7e05dc02688a307ab228403e81dd072907a60b9845d02ee05740d5804d02ae202445188a1295201f412186810b961ec442581dd039238bc3718a9303ce28745944173835605240ae83e902e607a21e2c11714ca0dac1fd41e982b601f40f481568623445c0384173848605cc0d5804d114601d43db8153109e2ab4089878f032b085402e417387d201f446b815d035601340ab814902a6202400a8441032a041c121881310221a443e4817305d20c8c44883110b4e0fdc3a588cf0d922a5c0db8f0682e7055c03e88d7002a0524030842d009a05cc3e48691020e0f1419282b307aa0fdc035842303c6525c03888a3081905ce026869111ae228ca5481dd065a01ac038817303c50f567398e2700d50c463e483c511120c4418583ec832b13cc0d5804d02ba0fa41ea814900c21cfc00a807d02ae1a444518075032a4b6c2018a950b9e17343a5806b14d61b2c36484390786009c504907487ab052403083d500f911061f4807d029205740d5815702b607a602688a32952077440988110d22233c1d086e315264b940f490f1005110b604d825d2f2d030e17a80c2881b06fc0a9807503ba0e8c76f820f25ca1b2c364843301a2244a075c0eb0bc9102e3d192ac82bb06ac026815d07c9101e85584e30c390fee07783f482bb101c22e88970356055c0a481530486204c408869107f60f44a548333066a38bc5498a8d152e28746908a472ada3bac0ae90fd08661232203c1ab02ae52a444b889525b60ffe19784f3003a044a1fdc4f3066252a21f4c1ab114201321f2c8a100f90f7e14583dd8ff20f3e29381648307276476a415d8686054c95688dd1dd635dc46f83cf07ba018441d81b70d7e0d3c4b0858d07a6035c205815d030627421eec8dd10763bac6bb840087ab055c35f85cb21110f4e03a815311ba35dc1e78831107606dc1a781c92f350f3e77583cb8dee23720edd50729fa1ef411a95c103b62994a8d810e85c70b8c08b437b8b9619fc5398ebe86831a4c5bc42d780ea044c07293aa851f05240308015068249ea0dbc1bd036e244a0e4c07503920e84556815a83571d24012415f93be057c297866082d3131c24889f482bf277c4f09219067a1d72075ca1b1d7d031606283a711460a8a062c3a7000a2154062945b08925d643cc838b02d1031642a800501d6057c0628efc82bf0014062828e81d7202442a880102be001477281ab022e4ca407585990a8613a4a348aed0f321e5c16b837b06c6037c5cb8d4504850f262bf85d1099a27c44a9810322a6198a1dfc73f05da55621d9c73f106a346a1d3c075073f003c457426d8d0e172c13643958b964a0c97a4393a95a044c1ca815a868f02341a3438d866243ea1c1c7bb17a508ee11d8bd286ff1ef411a84b484f309e408b430d96ca0c3467443798386)) (q (ReplayFast.packedGroup 6 0x547c48aa1153e3ad46ad89df114201f400585cb0d0e2bc411b92190cc2110c08883f103ae0bfc18595d10f3211aa000c02507ca00a4000845c8053177403b807301360574030817711f61a1c0af400181361724404815d03d201cc01280770d72052440888130e9201841b2815311ae005484482011f122a8454f8dcf1ab6299c7638ec9015a24c414085bf0f8e25f44ff802900021c5c223889104823f82014ca1501361cfc0a987af1ce25e3ca7981d7044e136c17980b500323962000c09b00c23e245508dcf1d8e02b43e385bf03063c541238f891542373c76380ad153e356c76489af0b92422440888130e920d940a9852300a6046400084c7114601d40ee83a1066600a419a802b06b100067c48a9f1ab63b24498894b1542373c76385c92112185400080b5086a040a03bc073029205740f48037004a0d9403b88fb08ba005404f88a100fa056c22e809b1022204c030873f02a608040c482b70159062622e815b030613cc04d881110261d24030873f02a613b42df87c703ca12ec26384c90132042424384a3143a07c40c492ad153e356c7648281040e136c19a94a8840f17240e5942303bd0626279845d1022204c0a98433086a1e8c1eb8a8d126234840c48e4f0396077a0f2c15300c2204c408809b08ba08042e4873f1afa0864103810903ca07c2103c45d02a6204c40882011afa08642e486d7211207960f280008403297475a8aa3264604220f2c45d086a10cc2e488130e7e054c0c489311ba20f5a0c4c45d086a1a6c2088ec9088a088454a86d714d6059406197568003204440992ad21ee2a8454f8aa7143a3ad46ad89211afa3b24126824f043224c498284611282232405780010bd5060e04d80610e7e054c1fe842b1e222a8454f8aa71d6a356c49088a100fa07c4764833f067a24c425794f3098e35f4126824f08c1027e22e88a100fa027c03d84f2813f026c45181dd047a0d6c0b2809f03be0d2410596ac813f08b410081e507d65b0203dc74900f501de0398149101205740f48037004a2044409807709e6027c086845c813f1d2400a807b87f23c4203bc0770136018400e845d002a01ec056809f0d9e393c5508dcf1d8e0f9204fc14911420d6c0b18165015a1314258809f0f321e943b8815b040e080403c831f03bd027e39f877d21ee0ab452c842314ce0f7c1f6407b88ba005445085bf0f8e111c03e87310e56224432383052f32045c2ce809f1146077411e40778136018403d84f3003a117400a8077098a02b42df87310e56191ca80407787ee026c0a481830f32228403e823d02ca0d6c0c4829f042601dc16e8fef0a950a7e18f8481147601e211ec6870889077e077835a83071cfc0a9877d14ba3ad4551932302120f92086c8ef03be21444c3407b87a2228c20d407380e620240ae81e9004a1ec44278aad28b6045c2db8f03111501ce01287b103d220243b888a1089201ec03b807280f71ec4427813928b63b5c90d40738f62213c556813928b63b5cb1584dd29cd01ae08b884f231d00de039845d02ba01ec2db81e902922024012809300c20054035873f0d721c44389870d0dca090401b88a101361e64056937700f9024e049884d0f6252f409c86ed1116137419382db0ee22284709406b804a22840ae814903d201ec039802500c2117400a810d0e421c9401b80ad0e7e2044409857b0126054c03e8109143a373c75a806b0b96269c092809b02f221e41f3807082f3075c7d68d7c824b1b3c763406b82a6052403d857b00e61174409881100c201f40848a1d0cfa0054012815d0df6228c22e815300ea0774110806b086610d436d83d7233e24c201bc14900c21cfc039845d002a2044409802502ba01ec2db857b0cfa07a437d815311421f1c03e82370212287409288a300ea0774110806b084610d46fa803708661b6c27d8e4b00e100de2bd809302a620240ad80372c1a1b6c1eb888b0b9224c42d080d726d2146a092c67d00fa15ec2e589a711461174b9a807503ba38bc19a8333044201ac54a86d5086629ac06180270a5e1fe2086c73f1022204c22e85b70af6024c33e81531012228403e82370212373c75a810d0136049405687c71fde060c0bc8444830719f422082c12c1a108c0bc806a824b0adc6e08e4302b61e64acb8440821b19f422e88a10af61bec08680ad024a0634038817b8c061d2422e88a3295207741d1822100d6033c21986da821b1ecc086847a824b054c2bd8813102201f4084867d024a2a7c06a817c824b054c409881100fa042433e8567255a108c21983d7126228740a980d5257201c406b8ce900e904265498aa1081503562e5873f143a3ad44d388790bca075c73884f11af901ce0ae807b0b6e024c404817711f6214401288f1110e1f2409288a100e501ee1f4815d00f61c3c38886b90cfa01f406a83150dce3f7c2e588092a3211740f48149004a112403080151f1208dc54f83f10616553a06ac07b03d205740bd80d51dca212c012823d289503560ae81e900f61ae4084809b0cfa11740a4807d01aa07a2084c67d021105ee0ae807b0e221ae433e81e902f604260bb8441021211720bdc06101360d7c0afc1490e7e01f42e486b903d205740a98809003a3b9401284f310a6204c408844702be02b45138e3a80f707a40ae807b05c21172039c07700e60d7203dc3e900f6) (q (ReplayFast.packedGroup 6 0x39c421e8fc103de276a044c73700ea054c27983310096100c52c8a9f087e10f47e083e1011210044a3899705720aac466819f15fa2a4c5469217134e270c38e8171218d0aae2018331102e0f8c7e48697151a4b9437189c302e20aaa15cc07509e6100c0a9845907c623340cf8afd152603240fb8a4f05710f8e40b83e288b3100c198869701a24b9222ac2fb02c90d161a2881d038d0fe642380c08597205c46682cb0eb50a86516963305410c8e18a97b102c905fe47d817e81ab0354216429988aa221a140c7bd109e0dfc14081168493210c14c817903a60cdc2fc835a80570164015423b864611aa070c5bf1b76089c070413d88620922070c2fb027a0382113c84329d904f611380ef109e2af2070c7bb0c7216fc6dd83f90c02014c09e823b01c11156a2c87fe88a7372c69085d10d9e393c6b98e4d194e098a204c2bb03ee10243549249018e0a543af43f98f7616fc1fc444b81c21802223c8430b7e1eec4ba4445847e0ffc4d2406d88ba055c12e806d0135110e8b8875e87ff0cc41ff440b949e28743af840b0bcd105634c891a81af105434d80d725c9104e20981f715f910f641f97c282bb058c7ea815c88770c5431685bf0e5a5e641ad4439822611740a981e30ab510b618a861c88372994077440d862a47d2205c69b00590a4e3cf87ab00c20a4c05643f98c7214921f8c2e307d707a408b43e98b963f5a1eec1ef06a10f263748ee5130e53c21bdc67f0bca179c35d809526864ff426091931b5e0f2209bc6710037006c45540eb8b961afc33f813708563a0c58e88ab01d62a7c2ac84f513be1984237857d0a66326c2d641378cfe1afc2e5837b15422a7c5528a1d13be291c1ee85e70bca198490c8af30e0611bc502813686f719fc35f85cb0ace353465388db06f6115c131858908190f9e622879b188d0ee636486cb07710f76347877e86f719fc35f8d4d0a6e159c4b0817314861c1422b88ae82e7172c69483dc81d7172c6a6867f1d6102d64cd82c681670854a2540a382ae01f433f85cb037e0dec0b980eb081a031c5218487008a149c4ef80b30f76136490c8e89029a10ea02dc15702a6026c12e842d014649ec6e880b515422a7c50e8dcf14ce417c8d396bf0fe6131c0ec805a87bf283c04143dd93be179c09b9218877302240db89a1058d0e660f188dc86db124401684db0eba1a242f7921886bf30ac3cd8c2c86bb18347dd434d869a22aa1a9c83115590066556823510620e2407a8018869b4ebc5e3416f8f7a05ba1a4cc1f0e72306a193c39917d10c7e1cc8bd50f4e2f7a189c3151b8d0c3ea4b844307cd0c2e1d183a100e207b40ad4307806a07b482443058da616143304303862a186a163c467058e118a180c9bb0076044c4d393e70e7a1cec07f42ffa87e119a160c07d0136172416042f38666276a170c0c325590b6e221820b10ae13841dc8d0885b33a3408b42c1a73e01c215bc98f069d0ab619984ea82ab055436e429f9c3e02b2140c3231cd106f60f786510a02267c4a482ef037a2fb2114c2ed0451098e044907e849f13e427b9004841b375c5ee41c785aa057405d4185877606120a0c38516e2071c13181408037083414d801a849b393c46d86bf185109063cd8c58844f02ec86b835a806f0d2401b42079a9a4d1c61441ff83fe081a10cc3b1170d084e1d78bb6840f08b463d827f0606113a0a2c25d07320512023c399008e2f7a100c01529be01820fdc03301b506360c6820b158d07a6172816483cb00040a480ad009a01f40228ecb0115075e3438cce829722840a541d585be1ffa0d6c43d107e08945174189880a32047364183809650d203bc2e506da01da0bdcfc90d2e4752043c857010d05e63ff878305aa01e20afcfdf05b1057642381d2822307ec7bd4109835a026a07fc10101fe009a066c15307ae009c066834e820729346ad834c81ab010c5be409f80a21f3c2d986471fc640dc7db408785ca1ffa03dc059156a11040b24077888201ce1728037862e0592015c163017500a62e88e4f194e39349ae913713a9000600082428017131c257400183d205740a4880900e6009440980010016228403e802911f60432014c07308ba0054404815d03d200dc01280010292204c0058dc700e220443a480610df6054c014802b135e3ad403b807b1afa574425d861b02f618b4464869b015a0a043d28979114601d468c85811c5501ee0a9809f14d60d9403d8086813f2a5455187a311b9021e0b285270e7e054c04387f9132e264c17981d5072e2604044822708220eb40674077829207a401b807300c20094404815d0002204c0058dc700e2117400a802900563ad44d7873f02a601dc54f8d5b14ce3b24498898f013e35f403d8086813f12ec261861b0c5a02b2043d24f07b901de2bd874902921cfc21f879902ca3d443b881e71a3252a2015c81110261cfc0a98a6915262a840848ec91e22237446d857b010e161c49884f30bea1fe44c7828b249e0a5c09f8d7d03b20fdc52c89ad1c561252014c45d1b8e01c4408881302a600a40158aa124460422015c5cb1b8e01c439f8153143a3ad44d3802b0c3605e408b84d5087100ae34381530c5a0354056402988ba2044409815305d200a436a86d302120f5c50e893101a64ae2014c6870e9239cc110400b80c20d940a481530d721b9c7ef831508ba) (ReplayFast.packedGroup 6 0x19f435488cf0442207c1538a93151a20c441e883f1006269c69089d90a4e0cd433488de831f091c457809b01c6018c0a9804d00ea077404484f302f605bc2e886cf06ca018439b819f00e206dc0d880ad098a3cd47938eab127e23a40c741b7992259c45498423149e1d8414a8758836305bc3ea85bf1012536440b8247108e045c0cb87ff02da166c1f1872d133a14dc0d8909305dd067e0718063115e054c026807503ba0224279817b02de018439b8195015a03a44048fd51922104c0b6819f152503a6071884707f2045c3ff819723ae03a20cbc783077906562df87d500a207041439037272902f646786e315262a341998335135e4d3c4ec80bd06b1064e31e86391ba201c405688e9098a3c9c49f8eab031f20fc179416f85f605ba0bdc8af00c2077403186fb00ea01340a980e30bba00040a4801504c2104c57e853919be097c0f789d114b22a7c1df82b882df057403982d8816322bc0308153009a01d422e81dd011213cc03180e3016205bc0ad8e511012000442382a082df054c026808909e605bc03086fb0bba0c3c03881710002052400a841315fa14e40678cdf04be07bc54f852d05c105c6312884707f23f7cb0b81170c361664673416f8c4a0bec18a83031b8e059421d8f2c816311740a9811303c610e419781ad00ba219416182c90652088c05889bb03ee26dc07a816f0bae1944257899f063a4c144e88d5b119a2a7440a834e82df189421640898662012c21589d1153e237c98288dd065213fc48382f103ea07dc97c4063915e090c457815700c605dc3408075009a054c07185dd000a000411f83ff1272500c54c85d90bae24840ee92dd0dc607d40fb81bc80c722bc1218089020e22bc0ee845d02ae01d402680e300c605c454f8d5b009609644668e2f09e60524404868102de09220b8c0e3115e013422e81070112018c3cc81dd02ae01d40a985dd1dd605ec12e809b1bae404465388db022613cc41881b719222a4c54a8a8d1532293c4d78dcf14d624840b88149047e20e437b840107c2278c4c8894f031e056c0fa87ab0ebe0d4424d889706660cd415687f719da11b45579194831f1e646d1417191b620c446f84230ee61f8ca2d817100dd05ee22e81571dd6041c0ee80750c0607ec279816f19222a4c54c89af137624840bd86b90d923d1405687ab02b60a0408981e305ae0e6419780331ff6155a0bdc299052505be404800121a605ba031c1dd02ae01d40a985dd00c21e7c0318aa1153e2a9c4d78d5b124248f42028fc9119a06941d48755133a25241a8835905de0cd48e6406380c21e7c0ad815700ea054c2ee806304ba375c80888df11b6044c279842310620054060806f0d02063a037c34502ba494c1f78079032e0fac05d82e50bf1018e0ab8eeb00c22d143cf879d0e6e1e640ee80750bba180c0fd817b19222a4c5278063029200547f692ad19be3374219842708021d7c4c881f703de0a5a031c07502ae180c0fd84f302b6018c35c86bf068a05741ad83371faa01e4929832508463c74444406380ea324454c8921152e291c5498a4f02ae180c0fd84f3015a189c775815b03ba375c46f8ca700de044c211899b1bfe01c43b081bf05de018c0fb85830ebe0dcc383417b8c0607ec279815300021d540bd86b90d7e0d140ae835b008219f419b82e50dc601e419792530416044a044c107115e077422e815700ea01340a980e30112097404d819500c2064c54f8d5b009609644668e2f09e605244048681049309240b7419380c2026c12e810708ba055c73f8d9f202220c421181e309e606dc7288c9102b6064c54987910712373c25d8f00836f202412b8000832b1cdc0ca8aa1153e2a9c75a8d5b12425e3c0d28513080210cc41f82ed28e9065639b8b451dd6375c653817b00de0f847288c9115fa266c5498a9903ee07bc18e8eb5124209cc23484c70c1a06dc15685d50d2a500a044c107115e077422e815700ea02240ca8a9f06a506560268d5b00960964279819502910d4e4578157020e0224301845d00ea013407181fb09e606540008149047e394464886fd02b62a6449082990d723d1405682810312078c1e942999bae236c1a98112832b054c869816f101239440ad87bd1a6e48840ca811282df210c56a87ff053251640b741fb9dd6054c198804b1e2210ac80889b913a2163c8cc872f0fe200cc2ab4089915e077422e8075009a038c2ee806101120f440fd8001029200541308c9115fa1bf466f8cdd15262a340f78eb51a4210f415cc8e31f1107ee0ee807502a6177415c8aa1153e2a9c4d789bb1ab6248491e84051f9238bc1d4867d0d0225241f8815d1d1a044c0f182d71ff607ea15cc45d168a3bac15c8e5119222bf40ad8a93153207dc75a8921087a0f5c4cd831d05de4c140df842303c6525c03842b988ba054c40b881502f61ae435f834502ba0d6c020867d066e0b94717807915262a649298eb51242108c105843d08720ee20bdc815102e20247758b4511c2236c03781b7080220c41a781a502f62a642d3892107b1069691e84051f920e3a0b8c6810ba20692044c07509e60224405883302e10a4e149815a85571bdc7f283d6834b276436681a50cc5067e5278e6d0eb61d641c881ef0916194415689a683073e2465f8a9f249e5da20b8c7370662012c20181831516296454f8afd087e))))) (q (q (q (ReplayFast.packedGroup 6 0x78201bc20300d23e9c01b40b18f6240943188043028e187406e882508d5027e015805f002602c4457807508ba077404f881b0166026c36785d1114201f4343823d15e220c454687ff13b2149c33040b3903658cc03081531fbe228403e85cb0586044c0599633108e045c51687ff1e5a150c73b40b3903658cc13c409f80c2054c0a48001002a1cfc6488a95151a29ac69096bf09121fcc2b38f89255a0bd4297865907c20ab432e409393fa236a02cc7c70b7e191c05b8cd500a20eec2d085b91fb201e40e1809e806f0c4403e402b80be004c05e802b115e01d4279804b153e2744201833108ba054c00980bd00be1bec01b80590cfa0bec03e823701ae10ac27f930520221fb4a9089072719016605e884f115e01d402589b908ba004c3d8805f0126044ca2d811700261ec46e18058812702cc7534037909e13cc0258a9f13a226e4201845d0f621dcc3a48fbd013653b4089843721163a9c080882f07f635dc1768262805703843d8884f006e00ac1848441104a024c07d8116805700dc42780cd0055035611984a6819b03543d88059862e016201bc84f0f6216fc01b844104e20c84192960d1c6a0d1a01bc5bf006e014c14480cc806f3c64a528317006e08bc0ef40e18f62213c0708093022e00ac1848441104a03ee19088890e46222a015c84f0f62045c06a805900561ec4412847708d5024e06a87b10b6e0c5c02c830908822094138809305ba0b4a02cc05902c903862df8647051a033671a80cc81ab1ec46e18e11019b1ec41a383c4818718c406a40bd80be004c01980b107a222bc03a845d00c201f405e809b00ee052400080150e7e32445498a95151a07c45358d2106665afc747932311ba030c145842305760fb41fa8163084101de40d80772c66045a05ec8af03ba018422e80750162017c37d80130c060c5406681490002005439f8c9101b62a544e88a9f14d613fc46e88db0fe610cc05e40db9ab6299c46587f30cfa0f3a05bc5bf016d033640d815d062a0d6c184884702f102c6011803300be1bec457807500c201f405884f2817b161c36d40b180962a7c4e884030662054c06b87ed08563c4427f84631aee20fc30b4089862a01cc0b28f2d05be188cb4e810e80bf22bc0ab845d00ea054c02f877300261d24019807d0d2207747178a93153226bc490813d02261124036c06d00f9017e019808900be22bc03a845d02ae018403e84f30d22077400b8e2f0292000400a8a950e7e3644098874b14d6108c35c96bf0fe60a2c29383ed1ff2059204bcde917a1022601988af00ea11740ab807d0d22077400b832d000200540388d910e96108c0f1949704b9018e69486871c9605f202ec33700f100ce4508013915e013403a80630026001411f80250066085c279804b137201740ad8129053d017610b84f3039e044c3618f68806722bc0098005004a08fc03a806311f6013407180610066056c02e87990f3a02b42df8ed31dca2d541928df9022d0176457801300c6017410b84f280bb22bc0ee8013000a009411f807507fe05dc026806301c6012c4dc805d0226399c21280f51a8e026c04b85d100e211148ff838d0c7a2a3424380c7023a180202ec8af00ea012c52c804d0026018c47d8005047e0094030803302b607740a483ff02ee038c02e80ad0766096c04d85d1098a11148ff838d1132443c2a78a8d0abe122c4e481f703de0554066405d800a009447d81770faa16fc31c8f6106de3b9404d872b0ba219f42229808806700141ff817703ea2a2c3cf910f08061744279837d0135004e02e80330f3222bc22e806300ea01340a980e303ba022427980b1017a066404d815b03ea1eac056863901c21b3c1138001047e32445498a8d149e26bc69089d90ebe39242b180128163054c22e811303c60cbc07d82c9000208fc4d38c911e7659c46ad860501361894082405d915e0184019845d00ea01340a980b102260cbc0f1805d06521de43aa95fb11b902c603180e3115e00cc02680610f3a02b431c879f08ba01d405881dd01b600040a4801504be324466f8a93151a2a6452789af1a42248420484ff11b64ab42c380c306660f7206dc1dd00ea11740ad8639016213cc030873702a605c40b7809b0ba21b3c0cf819500e206c46489671152610cc21a89af1b9e4904a4a835c8163054c2018088806722bc12188af03ba117403186fb00ea01340a980e30bba02c43b980db0226078c21c832f00ba2194164815b0652293c4dd87bd03de00cc07d8001029208fc3ac85390a2a2744238822881f7054c07d805c81b702c43b988af02a6013403a845d03ba0224279806301c602f404d80db02b607d472888090002202c421816f0ffe1e0c0e98447240a475c35480ad0f2e085409686010c7a114c03889851e4104b6063887d1c92108c09640db833202c205ecbef031a082c64581171fd20642058c8af08ba01d4026815300c21cdc058809b017a044c0f1832f05860b242e989bb1d6a5e3c42c40bd915e11740a9804d00ea0774044817b0162026c030873709e6018c07185dd02de1b3c2e8819f031e056c0fa8e51144a5f2c40a80bd0d1a0f8c1c88537128e2a8455389af1d6a269c4908e492f1e0cd406d82b50801063e457809b01c6018c0a9804d00ea077404484f302f605bc2e886cf06ca018439b82470326063a0cfc4f308ba) (ReplayFast.packedGroup 6 0x561ca0192b9015e2a5c5238eb51b9e01443ea829104f604640b680d9022e25142bd85b50a3e12ec267803f15e60254b408401185630b441b83c6816330743cd8c1a806322bc01880b1075e2eca058c8af016200c499e40b1806222bc13780310162061403180310ce102c600788a3043600c600788a3115e03ec0188101295a05ac02380a7801e1ef492280a71faa02c2080c00f115e03ec19380310202228c0234101801e22bca5687bd02d60e2c00388a5114601440a280d51c2a4d6480382b1153e356c104874d2bfd03ee00788a3115e0e2c0188b0d013e0322070c31701c1023685095c10119038e0ed800e8063003c01888a30c9900c601880e281e71ae41bc400994ba0022018c00f115e00c402b88ab0f36228c0764031801e00c40958063070d03b61d88b9080af0ec45c94031915e00c41098057296e00d41d78bab1c722e9202bc00f115e5dc4186844f19d100c60078031006a015a018c00f114600c202bc8ab1146015c5498a8d1b9e3484025967b01d2311c60e8e39185903a63cd87770245015e95e879b00ad039618b811681c7018c4aa40dd808203740b240e185ca01040f480dd8316407a06bc0490342479448540d1869e15a41e540cd9ab647aa064c187115503063de885e80471a1c01140bd817a01e4b628116817b07542888160811b003c674808d16c901ee42187bd00f502ce3de88430f1a3fa479195048163003c2df864711460f0402893590a4a15d441640a78b7e1eec3238051053a029a055c2e7064a210c69c8800814f213ca6b8116813f1eec01e4097801e08d41da8382811f003c1e088fb0b7e1f543238cd500a23b4c292847f26b23b945aa8f8e80ef23ec1e4810c80eb0b3c007406f88524e1a034cda9159d018e451800e80bf0c4c02f843b06123f5202fc62d060610b442384d509a21444087405989fe1b1a02bd5812cc9012e1208c60806f163c17886da806b229400740338686003e007839f048500ae7c988cb0d0e306200cc013054e1102009c073022d003e009800f0032213c0e4400f802603940158177000a0e9c00e800f11f60e941348149000213cc1d1873f00e24eb404d85d11aaa2a34648400f802603940158005003a0e9c0bb8033001e09a41d081dd07fe055c0a484f302b60e8c39f804b00e2289c01a80ad0c12026c0d5839500f900d63a48dff029500ce01583a7000a05dc00980e501c6561c00783a1014e0ffc0ad83a3152601c40d5809b0ba2269a015c013006a01d4019802b006a026c030845d00ea00dc00980e506ca0e2c08c83a102b6015c02c80ad098a228403e85c91ba2017c0a480010e7e32445498a8d1b9e3ad40f88d21288635f419982f92559017e03e85c9015a374426283651036017c5138a9f28860494308807701ea13cc7888831107e0e140ea84a5045a02a202fc1530096018c03b84f280af00d403a80130742056c015809b00c211740a980370df60394071804d0bba017c056879d00ae0524100853914b1015e01a80610056026c00980e5006e01d41d0815b01c6017c05684c5009a1e7439b863d03ba11741b2805709e605bc2e886cf033e3cd407488091922040cb388a9314b210cc21a924113b6369202bc7370c7a10ac198804b02363c7c52c86b90db21b5c17d845504e6475c16f81cb089500d6009803500ae00ac5e4803700260394824806900b209aa034c0570699017e31e80b70faa0a1c355819480af0e9400940378026006403a80330056006401b81dd114201b201bc1190056006412e809b02ae018422e807502a6004c07280e3009a177439b8037015a1e742628189051e2c6441883a103ba056c1b8811b022a13cc060805715422a7c52789af1b9e3ad46ad82cb1c7636941d4834f112e175441581cd12920d5a02bc8df084601ba01bc04d01c6097404d815708ba01d40a9801301ca13b432083a103ba056c13d80ed023613cc01b8149150a49ea01bc037153e356c717867d0d020faa01bc73700263bac47088df1b6e10041f0842308ae01bc0d286810ba22a4c5468a97134e276452382ad0cc21c1c29485828057004c072802b006e0c2c03a40378056004c18380e48057004c00c80750066006403a801301ca055c22e838b005601f43488017000200546c88423214100ce1d18070805742b4768859f074205d40ad4019801e004e00c83a702ee004c457802b10961ec409c84bb006605fc04d837102ad00ce009802b0f6200644258005115e00040a483a707fe05dc6708dc3006600dc6438cd6806f01c405681dd02a6055c1ea8c9125ba1a040df87470e8a2a6406880c90dc6444425789210b5639741a740338232004c01580190c0609d410a88af03ba00140008149074e0ffc0a9817719224b7454989bb09ce044c019924306ea01f40d480ab238a075c878834b129900ae00c8005115e0524030873f03ba0e9c1ff817700260e541f240238d02306200cc019004657e422e4023803200cc01b802b115e01d403e809b03c64c1a00cc033006e027c015801300be015c3d88da318f2336400c802280bf22bc04d405780ae025c22e40578026412c03a81dd00fa026c578823d152620c46e78861027100de009809f0056017c45080130f62370c4278117089203cc6438a651f7a40947f4847706d6015c09a80b1006e01a4412808f07e901a63d8888b043a)) (q (ReplayFast.packedGroup 6 0x1e7c39b845d082a289427981010fc6002c11b943b1ace20f436c8a93152a2a341e181f115ba282419f860d004e14d4248847c8017001c02080610f3e1cdc22e841501362894be5869b071e002c01cc6d90dae1002008c00700c2056c512842b07fa044c1c981fd14b626e44dd883d138a274c0cd8f7a801f00a41424009800e13cc030804d0e6e117401a807d001201c40078113002245ec04d4011800e0024007816b022613cc0808061009a00d40388011020a1bec22e842b07fa180c18a8111007202b43ce81ad00e619f411b8085841e20f40d986da80e70c5404a835b1e5a0e7201cc0070b7e10ec3ea80cc801f001c030804d006a0024008807d020a13cc080800f0136002c35c8039008a015404280730cfa50346b34073806201cc1ad9799297e341408b4039800e16fc3ea8039019b19f42208237103e0c9474c4039806201cc1ad8e45022e08c41c2400b800e010404d80610e6e1174808943d28762a8440b88150d36373c0f8834f234e0cfc19e800a801f001c0188009006a01840268011020a13cc080805f00aa003c01c867d088208dc40f803f064a20c413f81d50462113c411403980be0c5404a808906b60b7c0b08fd48023001c03e845d09e60ff439b83950d0e172c97a833f067a08dca1d8a93107a20fc36a8a1d25f6009a004c007008200d403e810508ba13cc21583fd00c2013439b811501361724004803b048a00e40f88a8d0db21b5c4e38aa1272e3b241ed882f07c60bdc2004009800e172408c8247009a1cdc1b280e9015a1e7426284151ba2046c36c8009067a09cc07580cd14b10026003804d0e6e268c004801081d7001c020804d0f3a1cdc0758dc504e5046e92d9010822b001c01a807d020a1bec27983fd00c2013439b845d0c0607b4318811300760e5418a810f015a1e740d68111022a19f411b8d67107a2a3436d89c3034e3dea08ac63106450446003811309e60ff4803943b153e19f44e28110821f16fc3ea8cd500a2149423f810b883a382c0b241078372083a082c00709e60404081c035002d0406003845d00020054a2b40ef800e03bc03e40fb800e01f4c1980ac81df389405640ed800e11740a4801528a901060038152803320c40ce40078032001cbb888ae8033006445780072679006603180191b1a010200cc0070032025c94040579d1e1bda020c8ab000e2e443d38b868033018c45788ab000e03b43cd80568027004c0208018818b4b143f940bf8f7a0c5404a8a49109e3c8c0ef40bb8f7652940e2978309a603ba02ec34502ba02ec70e83f307e20a9c02e404786d20f82003c0070656001c05f80c5000e018c0c2804681bf4d8406f40c580c6001c10d400f83fe003a019c033018903ae01982cc81d304ac00740df81be003a073cce9001d0366085800e81ab00cc15240c98066465a063d245001d030ea83800e817710640074079806624f203bc033128101a601981f8809700cc06c4041882e003a01fc205001d00c61da800e80530edc007401b8782003a003c00f1146001c00d82170036001c002801d0052212c0188a17115601e43cc8ed6806300a400380050036007451880788053001c002801b003a1932009c4410025001e03180068027004c00740239012111c151401982ba387400c83f2802705740094007800e0324003802302cd001e00388ab007e01da003c007001e029c095864c800f00a400380788053001c23c8386800f00c402595f909da046445580410b9617fc3cd864d000e02ec35f8069054622bca778dd304aa289c54f852f005229b205dcadb18522f740be86cf153e375a034c7e301d622ba025c00f00622294276811906ca11e46ff826501ce22ac0be835f144e2a7c02583e9040e09343678e4d226e0bf4074866e806301a4018807881631ef406140138176004c16a895c8063003c01888a5078201443ea80a70c8e16fc66a93590a4a11fc220841d012a40540b24095862a0592034c00f006204ac0234031806201a403cc8ab00ef0c7c45740698062011e455803f801e0f043cc856f079900c601f95f9001e00fc3ea83c100a24d64452810700360104018864d000e035470a82b31c8e0fdc1b088af151a05146908a6d1c720832018c01b02ba00c470e845107dd010600788a5045500fe00788a51bfe025c13288ab06be00fc1208354807f38e44334031801e006c1fb84190b76006c0ae881d05aa071c44380410cfa20c435c874a8037003c45188af003603b40188e41043100c60078031003622bc076816b2ee20a6c73a8056807b38d44c38c8a8037003c451800f006222bc00d94ad026e006c06488af003652b4011c8ab0f3200f4a55401b915e006c02388af003609bc00784ed115e006c0188177000a023c15188a50266008c5498a8d152e28746e789d9148e19343b98007028a0fa40348663007e26941a490f50bca454c239403f806205dc1f488af004605143318ceb209a0d9c0d18bdd06f62f5a00dc03f0ce2003c00d8077006100fe0078031003604bc14d821a8037006c338801b0062073c1c3401b801e00c400d800f00a222bc1c587d526b20a44018829b000a09ec45281772bfe22ac5498a1d01624ae40638079007e0f9a03cc00f083e01e41b18141093e5a0201fc00f006600c403a8177114a0fa401180052bfe2a4c50e829b054622ac05885e5090e) (q (ReplayFast.packedGroup 6 0x2a340f889d92432198405c8533001a01e2008c041000e00d4026800b0136117400786cf00fa1a1c076801700c22a6c05685bf00120f4439b87d5002208f4727809307ee103c2088aa1153e202440a83a91b9e07c44ef94d912ca48640a680b907de056416080e908a10046003804d0016026c22e800f0d9e00d403e868701da1f8c2e8800907a2018439b8831107a20fc008807111d20b140b483ab07863eec4b28a090eee05cc20a8a9f0a664d1c75e881700610046003800b0136117400786cf00c2013401a807d0d0e2a6c05680ed002e002405b80c71faa065a007c0070016026c00483d100c2013439b845d006a01f4007814900020054008815b0f3e5f2c5128415007203b436c86d700ce100201cc0410d3601bc1cb89970072060a008c00700c21174026800b006a0024007814900020054008809b00fa172439b805b00e223a46e8806700be1002033c00700fa17246e880010292013439b8a0100ce01bc49c8a93152a287453580c51d2d01be02086990d360e3a033c0070002052402687371592103c54a8a8d04be29ac69082bf0fe63e2498e844280bf0ba421980e500dd016e0038061001200d400780010016026c026807d08ba0054a0d80ad0292004405b8647062e043a008c007013601f42e4873700b5003e0038013002d002e003804100120f44030804d0e6e1174301800b00e20044007815b0f3e5f2c51283ad006a01f42e58687082a017402f8431043e01a41c7834f0802019c07c8eb880bf010439b879f0b961a1c02e8415075a2894be5805f00d20e3c1a783910802257c4ff80670daa2a8454f89a71ab6277c90c807f017201e400686af0a65017e02097cb0e6e10d43d1840107c22a4c54c838f13de287475a89a7082206e4069893b21e602e4052807880bb488c41e8aa1153e3ad44ef83050ef900c602084350d0e172c3d1840115262a341f18a1d13b2034c2f5866121e604ea007c0070022003c005800900c200d40038041048e01c4026873708ba01f42e5868700ba00c4089816b03c6017c36a86d300d201cc41f8d9111ba205c40a8aa110320e42039c0410d0e01a42e583e108020f8c050944080d31044083405f8d0e172c6eb8b0915422a7c40b8a1d134e356c98983391d9200b48e44031806247dc13c405d800e01f434385cb009a1cdc056804501de03ec3ce91c91eba205c40a8a1d03a22a4c76480d48023001c00786fb0c060024030804d0e6e117418a801300e6052400080150846078c21a843301b6296454f8f890db6162c21f8d7d0f3e08540ad80310701003e003804d02ae003c340801108b9003e003800b00e2003c0ad83ad009a11740308a252f961e7c0ab800907a20174003804100c2013439b845d0292000400a805f086a033c3658d910302060c34a82b680bf001c22e801500020524030804d0e6e017c49c80ed15262a543648a4f14d6100478787f314024b1202fc0410d2e1a541cb838f132e10043648182801f001c0ab804d08ba017c0038247001601c40ab81bf001201840268737001e05ac0f1806900bb017400b4069800e010422e80610292000400a89d7255a36440c0840f153e2a9c34a839714ce24844d087f508ce0bac163400f800e0024005807102ae06fc030804d0e6e117401891f7022e0b8c007807d002e1a440a48001002a24e407694931b22036c54a86cb0866290c54f8a6b0e161fcc2a98582801f001c0048061009a1cdc22e805d2a6e05240008015015a036c3ce8a59153e3cc4738400b800e0184026845d001601a40ad879f2f96289401a807d010a003c0898a5b1062005441e80410d0e172c39b841501121b541f08401071e3b24050c819152502266eb826d153d0216003800b00120184026873708ba0c4c0f1807280d30104003800b02320024030804d0e6e1174123803503da01f408981e300e6021436a86d300d202240be8149153e4ab2034c00700fa013439b80ad008a1e740d683e1080225e40349747288101a6020881707c63b242088a93072a293c19c806919e9022600d80350c6216fc3ea8cd500a2031c29280d909a23f5420e80df028d0216020800700fa07b408981191bae05f454f4073800e018418a80130292000400a806fa55a036c54f405f8d02004635f810301d9002e0038157009a1174030800b02b61e7c01a807d002e1a440a4801501da0aa452d86b9029e4774089400b800e055c026845d00c2002c0f1803500fa005c3488001002a3642005c00702ae00d46ff807d002e02b4000811e8013001c0208061009a1cdc22e84f3085600240ad879f2f962894008807100be026c00586cf268e50f4a1d8aa1154e20543468eb5035e0e3cbc784008017001c02f800902b60134005803500f9017e003800902b6004403883ad009a11740308a25020a1bec279842b07fa180c02f811303fa02844dc89bb1ab627144e98aa11ace3dec037865b1215017e0038041002201c4026845d00c200240ad97cb0f3e13cc21583fd0e6e00d403e841500be1a1c97a823728762a6441e86d512421b1a02fc00700c213cc08081050012056c00880350c0601c41d6804d08ba28943cf86fb08560ff439b805f008a009c40480890cfa08dc042943a804f5d1c9cb4011800e00240ad81050df613cc026845d02320044007809b006a01f44da800b8082001c04d85c900c2) (ReplayFast.packedGroup 6 0x7600380410df605dc22e803500fa002469b801302b613cc1d687ab07fa10ac00d9397004e08445498a8d1532224c0f98a1d1a4224842498d7700b1006e02087ab075a002442180dd05aa0b944048815017a0d6c33e88cf00d22a4c1f189f71581000e003801102ee1174026803500fa00243b981190036026c2e48003008a007408981e300621f8c4218013003e13cc0ad839300760a2c40088092a7a50f4a2b81a70dae0bdc131403b800e13cc1fe803b02262ba41ed8319138e27141808a9f1aed00c600381e3022601f42e4845d009a0524000823f008e1a6434d803115922a4c5468a1d134e34842f4833b0086250c0254031800e0104089807d0b920e441a7894700862a8454f8a1d2626012c2f4401f800e044c0bb809b08ba00243b987e3002613cc01d83fd003e2024a9e9397287a515c0d38a8d0dae098c4e182f707b5007e00488430f7a01ec11d80e4803b001c020801b013600d403e8003015a01142e481190022013400e8149000208fc005815b0f56079404591ff082a46d434d8cc7015e012c54a894915920ea200ec009005205dc421801301c203c46454003800e00d403e801b013617240bb8119002211740268009014e008c00e811303c6007c0a4823f0062000c023c007008208fc0a4807d0b92013449c8d9116122a4c41d88390db206ea001c0070726044c0ad85bf00121eec01a807d013617240bb86fb0d321a6c02385e3090e124404c84d709a6045c174805100062a8454f8d5b26261e54564840a8007001c02081e3022611746bb8e8f00860f841a7800325062b22028c1e70c765e0c0544047800e01040f18113013601f434c869b00721d643af824b03e6094c037834f12e2010c5508aa71376248417f83768087001c22e8057073100e600381e3013611745258a551a4224841cc8d771d1e0c6c41d806f080100c60038021847e13cc01d9283092d007e0038009014e191c2df817708ba004c22384f31faa03cca1e401d813e002200dc007008200440bb845d009a00d403e800914620c4c0588631015a011408981e30726056c181842d0f5612ec27084df0086552c0af878900360524000823f200a10545298a55198e29344908a951a960c6c7648939112e0e4433e8003012a149c4b4401b8012213c0bb80130a22531422680808023001c0bb804d006a01f40048157002e1a440a4800112722a4c5468a97149e25646908a47002a004403881bf1d7e1c2c35c809101ea006c056808b049e056c093838b161a05aa00dc00702ae002401a8177002e01f43488939151a348454b8a47002a004403881bf0e16169c22e8ebf0d921ae40da8a99124205243dd84d90036014c708810b0a3d006e003845d0012091c04b811303c60e640b582ab107602d200ac00700fa055c348845d01360974a68806c8023001c01a801700fa055c34889391526293c0008149009a002451880ad011603040ad400f800e010401a807d02260e6c02482af0f561724279803b086e5cac7cb89b9137a1c245268d2913f2282c13b802e80170664004c063000e01040048177001e026c2e8800b00c200140a4873f0002013401a807d0d0e007c008808f00e20054089816b01fa006c19d801d152628744dd8dcf10321794b6f8af51a0e17bc2488150803b001ca20807c8037001c0eb807c802b001c004800b11f600d40078005000201840bb807d0d0e007c04d804d00221f542df8f611dca0432008c007008205dc03e86870ba201840a4873f0002056c3cf801109e600740898393043e232c5498a4f13763ad44d39005253633f43c0833b0672124407f860d085e0dda008c0410f3e1a1c2e8873f07fa234c5498a95151a293c75a89a705a2276456e9005101a500419f836c801f018c0038009001623ec1be84f307fa1b9c030800502921cfc0008177009a00d403e88cd0b961a1c5468245275a11ec077400d800e097411c81568017018c0038041001205dc0ab868100c200140a4873f000201344658a93152a2a5c50e8a6b148e122401a807d0b96047c0058113001a026c3e293fd1032460a006c007008200440058113001200140008061009a055c01a807d023e05dc2e581490d02232c54a8a6b09122a4c75a8a4f151a180c00686c1001e056c3cf95d52536011c7874011800e01040058113001200140008061009a055c01a807d023e05dc2e5868111962a5c5238a93143a052439f8071037e013c40c83de801f001c0048005000201840268157006a01f408f80ad0faa05dc0a4800b0226180c00686b90c6a006c028840700424ef406c91aa801b010439f81d706760ce42e5868111962a545358489152e291c54689d915263ad46e9809d0a5e13f44f687a9099620dc11287848017001c0048005000201840268157006a01f408f80ad02921cfc00e84f3001601d404d825d0191002e0038041001200140008061009a055c01a807d023e05dc2e581490d02232c54a8a6b09122a5c5238a93143a1cfc03881bf0682013c57980830286282c41b83d68013018c003804108ba0184026873700120f44005809b001e1744367803500fa1a1c07687e30022056c3cf97cb144a105402e800d15422a7c6e78d5b13be510476492190cc20f8c03284011412068c29984c70c29003602080070d0e026c36785d100c2375c74793470a6e0f843d18a011526)))) (q (q (ReplayFast.packedGroup 5 0x12bc5508ad908ea42ea00cc00703c6044c22e8a93151a26ec6e78d2106ee184400c8398805b001c03e8ac9007603540168dd90085009e6a9972a803b001c00885bf00121eec40480250046004c055400b800e006c04d8035000601c400886fb009a01f4005815b003a05240008027015a01140f280490f56022c34c8a53198e27ec54a9311159201bc5064027800e010400e8149000601c400d800b02b60eb40bb845d006a01f404d85c911d201340188499005e009c5498a8d1532287469089212576237418d86c4804f001c01a817708ba0024001801b013601c403e85c911d20044005815b075a007401384f30b7e1eec01884870132135c10584d3000223341fb841b07dd00be00380110006006c00585bf00121eec0188487013212ec026803500fa124400e823f0002052404d85c902ee01c422e8433005e2a4c54a8a8d1b9e269c5358d730c16184446c80f703b21fd2018c007008200d40bb845d0006006c04d807100fa1724474800b02b60eb400e8027047e00040a48365009a00c401b803b15262a6450e89212576013c18d834e807701045648ec9139a0d3a01bc00700fa1bdc46e8aa1149e28744d3875f0bd202bc0f580768063001c00e823f0002000c00d800b02b601c40bb845d006a01f404d85c911d20134219802f15262a345278a1d1ae61d7c74b840103e601ba017c0070082108c01a817708ba0024001801b013601c403e85c911d2002c0ad83ad003a009c27980010292013456488cd139a1e8c1fb857b027e0fbc5a08d850175009e00380410002052403e85c9009a125c215945715262a545468a99107228741688d2112424aec02780d0803b001c00180710022006c005815b075a026c01a8009009a01f4009809f09e602b402283fd00921eac157801d10123f549cb8027042205b4549873b149e287413b863a803b002442187ff010e4814035401b800e00d4004800300e2004437d817708ba013403e8603081a02b4022801d0226078c0b5802f02b61eac00d81490002022c5258a5314aa34844ad898d0732035c6eb401b800e056c0898009081a02b418a860300e21bec00984f307fa006c018402f800e000c00e816b02ee078c08980110012103402a860300e21bec22e87bd005e0524000803109e602fc33e84411272364401f832515262a3441d8283137634844858215097d00c6003817708ba54f459e943d28ae069c01b402f8166002200ec007008200d40088009081a01140568315000601c437d8177009a01f400e8149000208fc018815b075a01243d5808b082a294c663895b13f62a54894802f159216c2018c0070012030c071837f0415) (ReplayFast.packedGroup 4 0x134004877302ae005c000823f119600449db8a93151a11746e789d9001a026c12e810904ce032c09091a6801b001c0018035002e0004026800b0226055c9db845d002202b467080088017001c01a807d00061a1c005800d008a50a48e44011800e01f40ab802b1b4e09f2006c00b00060044003809b0012025c3dd803500fa1a1c4658a93151a2a5c50e8dcf1a42291c74b8487001a16fc094809910c21172006c0350012003400a80290079004600380090f76000c01a910d04a213640388e8901461ae479780908017001c01a807d00061a1c02680090ee6009440580331a6e005c22e815b004602b402280130022002a009c007008201343d58035004a005c37d881500fa000c3438071075a01248e482bd143e0f8c4fc8ac08023001c01480e705b60232007c0452391002e04d8e9708a62862001c007009a00d403e817708ba004400180710036026c2e4800b0226078c0b580fd003a02b4022800f0292000411f80471f2e1a6434d833b0672004c0ad80390115004e003803500fa172400482470f7a0064016400f800e02b404d86fb02ee1174009801f001e056a00ec0070082006c04d800300e2002c08980fd02d605dc0f1845d006a002403e85c911d2004402687bb003a009c2798013029208fc7cb833b0672006401d80430dee)) (q (ReplayFast.packedGroup 2 0x1f40018687001200344658d91152620c48928a1d001d003600380090016078c22e8001022600d403e80030d0e01343b98809004a202c42190d3001a011436986d52392286450e8d21152623746b388cf04c613cc1fb82e903a60fbc558815e801b001c044807c8003001c020800b022600d403e80030d0e) (q (ReplayFast.packedGroup 1 0x1f400185cb001600040048005042e0082004c0070082002c0898003006a01f422e81e30012026c51e8cbb153e03f40be4009800e002c0f1845d006a) (ReplayFast.packedGroup 0 0x8007048500060318007006a))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  intro h32 h44 h56 h58 h59 h61 h62 h64 h79 h96 h122 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z2748 u113 113) u125 125),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z875,Z3663,Z875,Z875⟩,⟨Z1487,Z4102,Z1487,Z1487⟩,(R Z2165 u105 105)⟩,⟨⟨(R u7 Z294 7),Z2903,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z999,Z3840,Z999,Z999⟩,(R u65 Z1673 65),(R u62 Z2332 62)⟩,⟨⟨Z493,(R (R Z3313 u96 96) u126 126),Z493,Z493⟩,⟨(R u71 Z1142 71),Z3944,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1825 u44 44),Z2450⟩,⟨⟨(R u6 Z653 6),Z3501,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4016,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u7 Z1967 7),(R Z2618 u59 59)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2785,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z911,Z3713,Z911,Z911⟩,⟨(R (R Z1533 u96 96) u126 126),(R Z4119 u56 56),(R (R Z1533 u96 96) u126 126),(R (R Z1533 u96 96) u126 126)⟩,(R Z2221 u123 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u122 (R u121 Z2980 121) 122),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1034,Z3883,Z1034,Z1034⟩,Z1721,Z2357⟩,⟨⟨Z532,Z3339,Z532,Z532⟩,⟨Z1193,Z3962,Z1193,Z1193⟩,Z1849,Z2473⟩,⟨⟨(R u7 Z695 7),Z3550,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u32 Z1386 32),Z4034,(R u32 Z1386 32),(R u32 Z1386 32)⟩,(R u71 Z2003 71),Z2655⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2829 u56 56),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z947,Z3758,Z947,Z947⟩,⟨Z1560,Z4137,Z1560,Z1560⟩,Z2264⟩,⟨⟨(R u65 Z399 65),Z3095,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1065 6),Z3908,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1751,Z2386⟩,⟨⟨Z574,Z3410,Z574,Z574⟩,⟨Z1237,Z3980,Z1237,Z1237⟩,Z1889,(R u57 Z2502 57)⟩,⟨⟨Z761,Z3579,Z761,Z761⟩,⟨Z1415,Z4053,Z1415,Z1415⟩,Z2059,Z2682⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2850,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z979,Z3792,Z979,Z979⟩,⟨(R (R u32 Z1609 32) u64 64),Z4157,(R (R u32 Z1609 32) u64 64),(R (R u32 Z1609 32) u64 64)⟩,(R Z2297 u61 61)⟩,⟨⟨Z451,(R (R Z3236 u59 59) u64 64),Z451,Z451⟩,⟨(R u70 Z1100 70),Z3926,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1789,Z2410⟩,⟨⟨Z613,Z3443,Z613,Z613⟩,⟨(R u122 Z1314 122),Z3998,(R u122 Z1314 122),(R u122 Z1314 122)⟩,(R u6 Z1924 6),(R Z2567 u58 58)⟩,⟨⟨(R u65 Z824 65),Z3629,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R Z1453 u61 61),Z4071,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2126,Z2699⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2753,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z886,Z3670,Z886,Z886⟩,⟨(R u32 Z1492 32),Z4106,(R u32 Z1492 32),(R u32 Z1492 32)⟩,Z2188⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2907,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1003,Z3866,Z1003,Z1003⟩,Z1695,Z2336⟩,⟨⟨Z503,Z3318,Z503,Z503⟩,⟨(R u71 Z1150 71),Z3948,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1829,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u70 Z667 70),Z3510,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4021,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u7 Z1974 7),Z2630⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2800 u126 126),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z921,Z3719,Z921,Z921⟩,⟨(R u32 Z1537 32),Z4124,(R u32 Z1537 32),(R u32 Z1537 32)⟩,Z2252⟩,⟨⟨Z368,Z3052,Z368,Z368⟩,⟨Z1041,Z3895,Z1041,Z1041⟩,Z1727,Z2366⟩,⟨⟨(R Z553 u44 44),Z3372,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R Z1213 u96 96),Z3966,(R Z1213 u96 96),(R Z1213 u96 96)⟩,Z1857,Z2481⟩,⟨⟨(R u7 Z703 7),Z3559,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1390,Z4039,Z1390,Z1390⟩,Z2016,Z2662⟩⟩,⟨⟨⟨Z161,Z2836,Z161,Z161⟩,⟨Z952,Z3763,Z952,Z952⟩,⟨Z1578,Z4142,Z1578,Z1578⟩,Z2268⟩,⟨⟨Z424,(R u62 Z3178 62),Z424,Z424⟩,⟨(R u6 Z1073 6),Z3912,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1763,Z2390⟩,⟨⟨Z578,Z3417,Z578,Z578⟩,⟨Z1275,Z3984,Z1275,Z1275⟩,(R Z1900 u69 69),Z2541⟩,⟨⟨(R (R Z790 u79 79) u96 96),Z3596,(R (R Z790 u79 79) u96 96),(R (R Z790 u79 79) u96 96)⟩,⟨(R Z1422 u96 96),Z4057,(R Z1422 u96 96),(R Z1422 u96 96)⟩,(R u57 Z2067 57),Z2686⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2856,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z983,Z3805,Z983,Z983⟩,⟨(R (R u32 Z1613 32) u64 64),(R Z4162 u56 56),(R (R u32 Z1613 32) u64 64),(R (R u32 Z1613 32) u64 64)⟩,(R Z2302 u61 61)⟩,⟨⟨Z460,Z3257,Z460,Z460⟩,⟨Z1110,Z3930,Z1110,Z1110⟩,Z1797,Z2416⟩,⟨⟨(R (R Z628 u69 69) u79 79),Z3456,(R (R Z628 u69 69) u79 79),(R (R Z628 u69 69) u79 79)⟩,⟨Z1330,Z4002,Z1330,Z1330⟩,(R u70 Z1940 70),Z2583⟩,⟨⟨Z847,Z3641,Z847,Z847⟩,⟨Z1462,Z4076,Z1462,Z1462⟩,(R (R Z2141 u44 44) u58 58),Z2704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u62 Z2761 62),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z896,Z3696,Z896,Z896⟩,⟨(R u62 (R u32 Z1497 32) 62),Z4110,(R u62 (R u32 Z1497 32) 62),(R u62 (R u32 Z1497 32) 62)⟩,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨(R u71 Z310 71),Z2911,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1013,Z3875,Z1013,Z1013⟩,Z1701,(R u62 Z2341 62)⟩,⟨⟨(R Z521 u79 79),Z3323,(R Z521 u79 79),(R Z521 u79 79)⟩,⟨(R u71 Z1156 71),Z3952,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1837,Z2464⟩,⟨⟨(R u70 Z674 70),Z3519,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1378,Z4025,Z1378,Z1378⟩,(R u71 Z1988 71),(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2806,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z929,Z3733,Z929,Z929⟩,⟨(R u32 Z1541 32),(R Z4128 u56 56),(R u32 Z1541 32),(R u32 Z1541 32)⟩,Z2256⟩,⟨⟨(R u1 Z377 1),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1051 u69 69),Z3900,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1741,(R Z2378 u126 126)⟩,⟨⟨Z559,Z3378,Z559,Z559⟩,⟨(R u57 Z1223 57),Z3970,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1874 u5 5),Z2485⟩,⟨⟨Z739,Z3568,Z739,Z739⟩,⟨(R u32 Z1394 32),Z4043,(R u32 Z1394 32),(R u32 Z1394 32)⟩,Z2038,Z2674⟩⟩,⟨⟨⟨Z187,Z2840,Z187,Z187⟩,⟨Z962,Z3780,Z962,Z962⟩,⟨(R (R Z1585 u79 79) u96 96),Z4147,(R (R Z1585 u79 79) u96 96),(R (R Z1585 u79 79) u96 96)⟩,Z2274⟩,⟨⟨Z433,(R (R u62 (R Z3182 u61 61) 62) u64 64),Z433,Z433⟩,⟨Z1079,Z3918,Z1079,Z1079⟩,Z1774,Z2395⟩,⟨⟨Z587,Z3427,Z587,Z587⟩,⟨(R Z1291 u58 58),Z3988,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1905,Z2551⟩,⟨⟨(R u1 Z800 1),Z3615,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1428,Z4062,Z1428,Z1428⟩,(R u57 Z2076 57),Z2690⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2890,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z989,Z3817,Z989,Z989⟩,(R u1 Z1649 1),Z2317⟩,⟨⟨Z472,(R Z3261 u125 125),Z472,Z472⟩,⟨(R u7 Z1120 7),Z3934,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1802,Z2425⟩,⟨⟨(R u6 Z638 6),Z3470,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1344 u59 59),Z4006,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1947 70),(R Z2590 u113 113)⟩,⟨⟨Z856,Z3651,Z856,Z856⟩,⟨(R Z1478 u125 125),Z4081,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u122 Z2155 122),Z2713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2776 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z902,Z3707,Z902,Z902⟩,⟨Z1513,Z4115,Z1513,Z1513⟩,Z2214⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1027 u5 5),Z3879,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1710,(R u62 Z2346 62)⟩,⟨⟨Z527,Z3331,Z527,Z527⟩,⟨(R u32 Z1168 32),Z3958,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1843,Z2469⟩,⟨⟨Z682,Z3531,Z682,Z682⟩,⟨(R u32 Z1382 32),Z4029,(R u32 Z1382 32),(R u32 Z1382 32)⟩,(R u71 Z1997 71),Z2647⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2820,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z937,Z3746,Z937,Z937⟩,⟨Z1549,Z4133,Z1549,Z1549⟩,Z2260⟩,⟨⟨(R u1 Z385 1),(R u122 Z3091 122),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1056 u69 69),Z3904,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1745,Z2382⟩,⟨⟨Z563,Z3385,Z563,Z563⟩,⟨(R u57 Z1231 57),Z3974,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1880,(R u57 Z2493 57)⟩,⟨⟨(R u32 Z751 32),Z3574,(R u32 Z751 32),(R u32 Z751 32)⟩,⟨Z1405,Z4048,Z1405,Z1405⟩,Z2048,Z2678⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2845,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z975,Z3786,Z975,Z975⟩,⟨(R u32 Z1595 32),Z4152,(R u32 Z1595 32),(R u32 Z1595 32)⟩,Z2278⟩,⟨⟨Z442,Z3231,Z442,Z442⟩,⟨(R u70 Z1093 70),Z3922,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1780,Z2401⟩,⟨⟨(R Z601 u5 5),Z3434,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1295 u58 58),Z3994,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1918 6),(R Z2562 u58 58)⟩,⟨⟨(R u1 Z809 1),Z3620,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1440,Z4067,Z1440,Z1440⟩,(R u57 Z2083 57),Z2694⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2898,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z993,Z3833,Z993,Z993⟩,(R u1 Z1656 1),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z480,Z3296,Z480,Z480⟩,⟨(R u7 Z1127 7),Z3940,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1818,(R Z2434 u79 79)⟩,⟨⟨(R u6 Z647 6),Z3491,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1348 u59 59),Z4010,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z1952,Z2601⟩,⟨⟨Z866,Z3656,Z866,Z866⟩,⟨(R u32 Z1482 32),Z4085,(R u32 Z1482 32),(R u32 Z1482 32)⟩,(R u122 Z2160 122),(R Z2726 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z2750 u125 125),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z876,Z3665,Z876,Z876⟩,⟨(R u62 Z1488 62),Z4103,(R u62 Z1488 62),(R u62 Z1488 62)⟩,Z2170⟩,⟨⟨(R u7 Z295 7),Z2904,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1000,Z3841,Z1000,Z1000⟩,(R u65 Z1679 65),Z2333⟩,⟨⟨Z495,(R (R Z3314 u96 96) u126 126),Z495,Z495⟩,⟨(R u71 Z1144 71),Z3945,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1826,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z656,Z3505,Z656,Z656⟩,⟨(R (R Z1371 u89 89) u123 123),Z4017,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u7 Z1968 7),(R Z2619 u59 59)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2786,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z913,Z3715,Z913,Z913⟩,⟨Z1534,Z4120,Z1534,Z1534⟩,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u122 (R u121 Z2981 121) 122),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1035,Z3884,Z1035,Z1035⟩,Z1722,Z2359⟩,⟨⟨(R Z550 u44 44),Z3341,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1196,Z3963,Z1196,Z1196⟩,Z1850,Z2475⟩,⟨⟨(R u7 Z697 7),Z3553,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u32 Z1387 32),Z4036,(R u32 Z1387 32),(R u32 Z1387 32)⟩,(R u71 Z2004 71),Z2656⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2833,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z949,Z3759,Z949,Z949⟩,⟨Z1571,Z4139,Z1571,Z1571⟩,Z2265⟩,⟨⟨(R u65 Z405 65),Z3096,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1067 6),Z3909,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1752,Z2387⟩,⟨⟨Z575,Z3412,Z575,Z575⟩,⟨Z1269,Z3981,Z1269,Z1269⟩,Z1890,(R u57 Z2503 57)⟩,⟨⟨Z778,Z3589,Z778,Z778⟩,⟨Z1416,Z4054,Z1416,Z1416⟩,Z2060,Z2683⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2853,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z980,Z3795,Z980,Z980⟩,⟨(R (R u32 Z1610 32) u64 64),(R Z4158 u56 56),(R (R u32 Z1610 32) u64 64),(R (R u32 Z1610 32) u64 64)⟩,(R Z2299 u61 61)⟩,⟨⟨Z453,Z3245,Z453,Z453⟩,⟨(R u70 Z1102 70),Z3927,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1794,Z2411⟩,⟨⟨Z616,Z3445,Z616,Z616⟩,⟨(R Z1316 u89 89),Z3999,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u6 Z1925 6),(R u122 Z2578 122)⟩,⟨⟨(R u65 Z830 65),Z3632,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R Z1454 u61 61),Z4072,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2135,Z2700⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u62 Z2758 62),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z892,Z3689,Z892,Z892⟩,⟨(R u32 Z1493 32),Z4107,(R u32 Z1493 32),(R u32 Z1493 32)⟩,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨(R u71 Z302 71),Z2908,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1004,Z3868,Z1004,Z1004⟩,Z1696,(R u62 Z2337 62)⟩,⟨⟨Z504,Z3319,Z504,Z504⟩,⟨(R u71 Z1152 71),Z3949,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1832,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u70 Z668 70),Z3512,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1375,Z4022,Z1375,Z1375⟩,(R u7 Z1976 7),Z2639⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z2801 u126 126),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z925,Z3721,Z925,Z925⟩,⟨(R u32 Z1538 32),Z4125,(R u32 Z1538 32),(R u32 Z1538 32)⟩,Z2253⟩,⟨⟨(R u1 Z370 1),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1043,Z3896,Z1043,Z1043⟩,Z1730,Z2368⟩,⟨⟨Z556,Z3373,Z556,Z556⟩,⟨(R Z1214 u96 96),Z3967,(R Z1214 u96 96),(R Z1214 u96 96)⟩,Z1860,Z2482⟩,⟨⟨(R u7 Z704 7),Z3563,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1391,Z4040,Z1391,Z1391⟩,Z2022,Z2663⟩⟩,⟨⟨⟨Z162,Z2837,Z162,Z162⟩,⟨Z955,Z3775,Z955,Z955⟩,⟨(R (R Z1581 u79 79) u96 96),(R Z4143 u56 56),(R (R Z1581 u79 79) u96 96),(R (R Z1581 u79 79) u96 96)⟩,Z2269⟩,⟨⟨Z425,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z425,Z425⟩,⟨(R u6 Z1074 6),Z3915,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1768,Z2392⟩,⟨⟨Z579,Z3422,Z579,Z579⟩,⟨Z1277,Z3985,Z1277,Z1277⟩,(R Z1901 u69 69),Z2545⟩,⟨⟨Z792,Z3610,Z792,Z792⟩,⟨(R Z1423 u96 96),Z4058,(R Z1423 u96 96),(R Z1423 u96 96)⟩,(R u57 Z2070 57),Z2687⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2857,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z986,Z3806,Z986,Z986⟩,⟨Z1640,(R Z4164 u56 56),Z1640,Z1640⟩,Z2304⟩,⟨⟨Z463,(R (R Z3258 u123 123) u125 125),Z463,Z463⟩,⟨(R u7 Z1113 7),(R Z3931 u56 56),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1798,Z2419⟩,⟨⟨(R (R Z632 u69 69) u79 79),Z3458,(R (R Z632 u69 69) u79 79),(R (R Z632 u69 69) u79 79)⟩,⟨Z1333,Z4003,Z1333,Z1333⟩,(R u70 Z1941 70),(R u122 Z2584 122)⟩,⟨⟨Z849,Z3642,Z849,Z849⟩,⟨Z1468,Z4078,Z1468,Z1468⟩,(R Z2142 u58 58),Z2706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u62 Z2762 62),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,Z3701,Z897,Z897⟩,⟨(R u62 Z1499 62),Z4112,(R u62 Z1499 62),(R u62 Z1499 62)⟩,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨(R u71 Z313 71),(R u57 Z2926 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1019,Z3876,Z1019,Z1019⟩,Z1704,Z2342⟩,⟨⟨(R Z522 u79 79),Z3325,(R Z522 u79 79),(R Z522 u79 79)⟩,⟨Z1158,Z3955,Z1158,Z1158⟩,Z1838,Z2465⟩,⟨⟨(R u70 Z676 70),Z3521,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1379,Z4026,Z1379,Z1379⟩,(R u71 Z1991 71),(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2817,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z931,Z3735,Z931,Z931⟩,⟨(R u32 Z1543 32),Z4129,(R u32 Z1543 32),(R u32 Z1543 32)⟩,Z2257⟩,⟨⟨(R u1 Z379 1),(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1053 u69 69),Z3901,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1742,(R Z2379 u126 126)⟩,⟨⟨Z560,Z3380,Z560,Z560⟩,⟨(R u57 Z1225 57),(R Z3971 u56 56),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1875 u5 5),Z2486⟩,⟨⟨(R u32 Z745 32),Z3569,(R u32 Z745 32),(R u32 Z745 32)⟩,⟨Z1395,(R Z4044 u56 56),Z1395,Z1395⟩,Z2042,Z2675⟩⟩,⟨⟨⟨Z188,Z2841,Z188,Z188⟩,⟨Z964,Z3782,Z964,Z964⟩,⟨(R u32 Z1588 32),Z4148,(R u32 Z1588 32),(R u32 Z1588 32)⟩,Z2275⟩,⟨⟨Z434,(R u62 (R (R Z3183 u58 58) u61 61) 62),Z434,Z434⟩,⟨(R u70 Z1086 70),Z3919,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1775,Z2396⟩,⟨⟨Z590,Z3430,Z590,Z590⟩,⟨(R Z1292 u58 58),Z3991,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1909 6),Z2553⟩,⟨⟨(R u1 Z802 1),Z3616,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1429,Z4063,Z1429,Z1429⟩,(R u57 Z2078 57),Z2691⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2891,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z990,Z3823,Z990,Z990⟩,(R u1 Z1650 1),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z473,(R Z3262 u123 123),Z473,Z473⟩,⟨(R u7 Z1122 7),Z3937,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1805,(R Z2430 u79 79)⟩,⟨⟨(R u6 Z641 6),Z3472,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1345 u59 59),(R Z4007 u56 56),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1949 70),Z2594⟩,⟨⟨Z858,Z3652,Z858,Z858⟩,⟨(R (R Z1479 u89 89) u125 125),Z4082,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2156,(R Z2721 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2780,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z903,Z3708,Z903,Z903⟩,⟨(R (R Z1529 u96 96) u126 126),Z4116,(R (R Z1529 u96 96) u126 126),(R (R Z1529 u96 96) u126 126)⟩,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u122 (R u121 Z2974 121) 122),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1028 u5 5),Z3880,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1715,(R u62 Z2348 62)⟩,⟨⟨Z528,Z3333,Z528,Z528⟩,⟨(R u32 Z1174 32),Z3959,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1846,Z2470⟩,⟨⟨(R u7 Z688 7),Z3545,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1383,Z4031,Z1383,Z1383⟩,(R u71 Z1999 71),Z2649⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2821,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z939,Z3752,Z939,Z939⟩,⟨Z1550,Z4134,Z1550,Z1550⟩,Z2261⟩,⟨⟨(R u1 Z386 1),(R u122 Z3092 122),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1057,Z3905,Z1057,Z1057⟩,Z1746,Z2383⟩,⟨⟨Z564,Z3386,Z564,Z564⟩,⟨(R u57 Z1232 57),Z3977,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1881,(R u57 Z2496 57)⟩,⟨⟨Z752,Z3575,Z752,Z752⟩,⟨Z1409,Z4049,Z1409,Z1409⟩,Z2049,Z2679⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2846,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z976,Z3787,Z976,Z976⟩,⟨(R u32 Z1599 32),Z4153,(R u32 Z1599 32),(R u32 Z1599 32)⟩,Z2283⟩,⟨⟨Z443,(R (R (R Z3232 u59 59) u61 61) u64 64),Z443,Z443⟩,⟨(R u70 Z1095 70),Z3923,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1783,Z2404⟩,⟨⟨(R Z602 u5 5),Z3437,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1306,Z3995,Z1306,Z1306⟩,(R u6 Z1920 6),(R Z2563 u58 58)⟩,⟨⟨(R u1 Z811 1),Z3623,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R Z1450 u61 61),Z4068,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2086,Z2695⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2899,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z994,Z3835,Z994,Z994⟩,(R u1 Z1659 1),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z481,Z3298,Z481,Z481⟩,⟨(R u7 Z1129 7),Z3941,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1820 u44 44),Z2435⟩,⟨⟨(R u6 Z648 6),Z3495,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1353,Z4013,Z1353,Z1353⟩,Z1958,Z2607⟩,⟨⟨Z868,Z3658,Z868,Z868⟩,⟨(R u32 Z1483 32),(R Z4086 u56 56),(R u32 Z1483 32),(R u32 Z1483 32)⟩,Z2161,Z2729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z2751 u113 113) u125 125),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z882,Z3666,Z882,Z882⟩,⟨(R u62 Z1490 62),Z4104,(R u62 Z1490 62),(R u62 Z1490 62)⟩,Z2183⟩,⟨⟨(R u7 Z296 7),Z2905,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1001,Z3854,Z1001,Z1001⟩,(R (R Z1687 u105 105) u113 113),Z2334⟩,⟨⟨Z496,(R (R Z3316 u96 96) u126 126),Z496,Z496⟩,⟨(R u71 Z1146 71),Z3946,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1827,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u70 Z661 70),Z3508,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4018,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u7 Z1971 7),(R Z2620 u59 59)⟩⟩,⟨⟨⟨Z35,Z2791,Z35,Z35⟩,⟨Z916,Z3716,Z916,Z916⟩,⟨(R u32 Z1535 32),Z4122,(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2250⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u122 (R u121 Z2982 121) 122),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1037,Z3885,Z1037,Z1037⟩,Z1724,Z2360⟩,⟨⟨(R Z551 u44 44),Z3352,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1202,Z3964,Z1202,Z1202⟩,Z1851,Z2477⟩,⟨⟨(R u7 Z700 7),Z3555,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u32 Z1388 32),Z4037,(R u32 Z1388 32),(R u32 Z1388 32)⟩,Z2005,Z2657⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2834,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z950,Z3760,Z950,Z950⟩,⟨Z1573,Z4140,Z1573,Z1573⟩,Z2266⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3097,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1069 6),Z3910,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1754,Z2388⟩,⟨⟨Z576,Z3413,Z576,Z576⟩,⟨Z1272,Z3982,Z1272,Z1272⟩,Z1892,(R u57 Z2505 57)⟩,⟨⟨(R (R Z786 u79 79) u96 96),Z3591,(R (R Z786 u79 79) u96 96),(R (R Z786 u79 79) u96 96)⟩,⟨Z1417,Z4055,Z1417,Z1417⟩,Z2061,Z2684⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2854,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z981,Z3801,Z981,Z981⟩,⟨(R (R u32 Z1611 32) u64 64),Z4159,(R (R u32 Z1611 32) u64 64),(R (R u32 Z1611 32) u64 64)⟩,(R Z2300 u61 61)⟩,⟨⟨Z454,Z3246,Z454,Z454⟩,⟨(R u70 Z1103 70),Z3928,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1795,Z2413⟩,⟨⟨Z625,Z3446,Z625,Z625⟩,⟨Z1322,Z4000,Z1322,Z1322⟩,(R u70 Z1935 70),(R u122 Z2581 122)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3633,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1456,(R Z4073 u56 56),Z1456,Z1456⟩,(R (R Z2138 u44 44) u58 58),Z2701⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2759,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z894,Z3690,Z894,Z894⟩,⟨(R u62 (R u32 Z1494 32) 62),Z4108,(R u62 (R u32 Z1494 32) 62),(R u62 (R u32 Z1494 32) 62)⟩,(R Z2192 u44 44)⟩,⟨⟨(R u71 Z303 71),Z2909,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1006,Z3873,Z1006,Z1006⟩,Z1698,(R u62 Z2339 62)⟩,⟨⟨Z510,Z3320,Z510,Z510⟩,⟨(R u71 Z1153 71),Z3950,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1833,Z2462⟩,⟨⟨(R u70 Z670 70),Z3515,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u32 Z1376 32),Z4023,(R u32 Z1376 32),(R u32 Z1376 32)⟩,(R u7 Z1977 7),(R (R Z2641 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z2804 u126 126),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z926,Z3722,Z926,Z926⟩,⟨(R u32 Z1539 32),Z4126,(R u32 Z1539 32),(R u32 Z1539 32)⟩,Z2254⟩,⟨⟨(R u1 Z373 1),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1045,Z3897,Z1045,Z1045⟩,Z1731,(R Z2376 u126 126)⟩,⟨⟨Z557,Z3375,Z557,Z557⟩,⟨(R Z1215 u96 96),Z3968,(R Z1215 u96 96),(R Z1215 u96 96)⟩,Z1866,Z2483⟩,⟨⟨(R u7 Z706 7),Z3564,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u32 Z1392 32),Z4041,(R u32 Z1392 32),(R u32 Z1392 32)⟩,(R Z2034 u56 56),Z2667⟩⟩,⟨⟨⟨Z163,Z2838,Z163,Z163⟩,⟨Z958,Z3776,Z958,Z958⟩,⟨(R (R Z1583 u79 79) u96 96),Z4144,(R (R Z1583 u79 79) u96 96),(R (R Z1583 u79 79) u96 96)⟩,Z2270⟩,⟨⟨Z427,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z427,Z427⟩,⟨(R u6 Z1076 6),Z3916,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1769,Z2393⟩,⟨⟨Z580,Z3424,Z580,Z580⟩,⟨Z1280,Z3986,Z1280,Z1280⟩,(R Z1902 u69 69),Z2547⟩,⟨⟨(R u1 Z795 1),Z3613,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1424 u96 96),(R Z4059 u56 56),(R Z1424 u96 96),(R Z1424 u96 96)⟩,(R u57 Z2072 57),Z2688⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2858,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z987,Z3811,Z987,Z987⟩,⟨(R u1 Z1644 1),Z4166,(R u1 Z1644 1),(R u1 Z1644 1)⟩,Z2306⟩,⟨⟨Z468,(R (R Z3259 u123 123) u125 125),Z468,Z468⟩,⟨(R u7 Z1116 7),(R Z3932 u56 56),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1799,Z2420⟩,⟨⟨Z633,Z3467,Z633,Z633⟩,⟨Z1334,Z4004,Z1334,Z1334⟩,(R u70 Z1944 70),(R u122 Z2585 122)⟩,⟨⟨Z852,Z3644,Z852,Z852⟩,⟨(R (R Z1476 u89 89) u125 125),Z4079,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R (R Z2143 u44 44) u58 58),Z2707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u62 Z2770 62),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z898,Z3703,Z898,Z898⟩,⟨(R u62 Z1500 62),Z4113,(R u62 Z1500 62),(R u62 Z1500 62)⟩,(R Z2196 u59 59)⟩,⟨⟨(R (R u71 (R Z314 u69 69) 71) u79 79),(R u57 Z2927 57),(R (R u71 (R Z314 u69 69) 71) u79 79),(R (R u71 (R Z314 u69 69) 71) u79 79)⟩,⟨Z1022,Z3877,Z1022,Z1022⟩,Z1705,(R u62 Z2343 62)⟩,⟨⟨(R Z525 u79 79),Z3327,(R Z525 u79 79),(R Z525 u79 79)⟩,⟨Z1163,Z3956,Z1163,Z1163⟩,Z1839,Z2466⟩,⟨⟨(R u70 Z677 70),Z3522,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u32 Z1380 32),Z4027,(R u32 Z1380 32),(R u32 Z1380 32)⟩,(R u71 Z1993 71),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2818,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z933,Z3737,Z933,Z933⟩,⟨(R u32 Z1544 32),Z4131,(R u32 Z1544 32),(R u32 Z1544 32)⟩,Z2258⟩,⟨⟨(R u1 Z382 1),(R u122 Z3089 122),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1054 u69 69),Z3902,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1743,(R Z2380 u126 126)⟩,⟨⟨Z561,Z3382,Z561,Z561⟩,⟨(R u57 Z1226 57),(R Z3972 u56 56),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1876 u5 5),Z2487⟩,⟨⟨Z746,Z3570,Z746,Z746⟩,⟨Z1403,Z4045,Z1403,Z1403⟩,Z2043,Z2676⟩⟩,⟨⟨⟨Z189,Z2843,Z189,Z189⟩,⟨Z972,Z3783,Z972,Z972⟩,⟨(R u32 Z1590 32),(R Z4149 u56 56),(R u32 Z1590 32),(R u32 Z1590 32)⟩,Z2276⟩,⟨⟨Z437,(R (R u62 (R Z3184 u58 58) 62) u64 64),Z437,Z437⟩,⟨(R u70 Z1089 70),Z3920,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1777,Z2398⟩,⟨⟨Z596,Z3432,Z596,Z596⟩,⟨(R Z1293 u58 58),Z3992,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1912 6),Z2554⟩,⟨⟨(R u1 Z804 1),Z3617,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1433,Z4065,Z1433,Z1433⟩,(R u57 Z2080 57),Z2692⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2896,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z991,Z3824,Z991,Z991⟩,(R u1 Z1653 1),(R Z2324 u105 105)⟩,⟨⟨Z474,(R (R Z3263 u123 123) u125 125),Z474,Z474⟩,⟨(R u7 Z1124 7),Z3938,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1811,(R Z2432 u79 79)⟩,⟨⟨(R u6 Z642 6),Z3477,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1346 u59 59),(R Z4008 u56 56),(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1950 70),Z2597⟩,⟨⟨Z860,Z3653,Z860,Z860⟩,⟨(R (R Z1480 u89 89) u125 125),Z4083,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R u122 Z2157 122),(R Z2722 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2782,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z905,Z3710,Z905,Z905⟩,⟨(R (R Z1530 u96 96) u126 126),Z4117,(R (R Z1530 u96 96) u126 126),(R (R Z1530 u96 96) u126 126)⟩,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u122 (R u121 Z2975 121) 122),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1031,Z3881,Z1031,Z1031⟩,Z1716,Z2351⟩,⟨⟨Z529,Z3335,Z529,Z529⟩,⟨(R Z1186 u56 56),Z3960,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1847,Z2471⟩,⟨⟨(R u7 Z691 7),Z3546,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1384,Z4032,Z1384,Z1384⟩,(R u71 Z2000 71),Z2650⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2823,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z942,Z3756,Z942,Z942⟩,⟨Z1552,Z4135,Z1552,Z1552⟩,Z2262⟩,⟨⟨Z391,(R u122 Z3093 122),Z391,Z391⟩,⟨(R u6 Z1060 6),Z3906,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1748,Z2384⟩,⟨⟨Z567,Z3388,Z567,Z567⟩,⟨(R u57 Z1234 57),Z3978,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1883,(R u57 Z2497 57)⟩,⟨⟨(R u32 Z755 32),Z3577,(R u32 Z755 32),(R u32 Z755 32)⟩,⟨Z1410,Z4051,Z1410,Z1410⟩,Z2051,Z2680⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2847,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z977,Z3789,Z977,Z977⟩,⟨(R u32 Z1601 32),(R Z4154 u56 56),(R u32 Z1601 32),(R u32 Z1601 32)⟩,Z2287⟩,⟨⟨Z448,(R (R (R Z3233 u59 59) u61 61) u64 64),Z448,Z448⟩,⟨(R u70 Z1097 70),Z3924,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1784,Z2406⟩,⟨⟨(R Z606 u5 5),Z3439,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨(R u122 Z1308 122),Z3996,(R u122 Z1308 122),(R u122 Z1308 122)⟩,(R u6 Z1921 6),(R Z2565 u58 58)⟩,⟨⟨Z814,Z3625,Z814,Z814⟩,⟨(R Z1451 u61 61),Z4069,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2117,Z2696⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2900,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z995,Z3837,Z995,Z995⟩,Z1661,Z2329⟩,⟨⟨Z484,Z3307,Z484,Z484⟩,⟨(R u7 Z1130 7),Z3942,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1823 u44 44),Z2439⟩,⟨⟨(R u6 Z650 6),Z3498,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1354,Z4014,Z1354,Z1354⟩,(R u7 Z1962 7),(R Z2615 u59 59)⟩,⟨⟨Z872,Z3660,Z872,Z872⟩,⟨(R u62 (R u32 Z1485 32) 62),Z4087,(R u62 (R u32 Z1485 32) 62),(R u62 (R u32 Z1485 32) 62)⟩,(R u122 Z2162 122),Z2736⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z2752 u113 113) u125 125),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z884,Z3668,Z884,Z884⟩,⟨(R u62 Z1491 62),Z4105,(R u62 Z1491 62),(R u62 Z1491 62)⟩,Z2185⟩,⟨⟨(R u7 Z297 7),Z2906,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1002,Z3861,Z1002,Z1002⟩,Z1693,(R u62 Z2335 62)⟩,⟨⟨Z500,Z3317,Z500,Z500⟩,⟨(R u71 Z1148 71),Z3947,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1828,(R Z2459 u64 64)⟩,⟨⟨(R u70 Z664 70),Z3509,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1373 u123 123),Z4020,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1973 7),Z2627⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2792,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z919,Z3718,Z919,Z919⟩,⟨(R u32 Z1536 32),Z4123,(R u32 Z1536 32),(R u32 Z1536 32)⟩,Z2251⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R u122 Z2998 122) u126 126),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1039,Z3886,Z1039,Z1039⟩,Z1725,Z2362⟩,⟨⟨(R Z552 u44 44),Z3353,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R Z1210 u96 96),Z3965,(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z1852,Z2480⟩,⟨⟨(R u7 Z701 7),Z3557,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1389,Z4038,Z1389,Z1389⟩,Z2011,Z2661⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2835,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z951,Z3762,Z951,Z951⟩,⟨Z1575,Z4141,Z1575,Z1575⟩,Z2267⟩,⟨⟨Z421,(R Z3103 u123 123),Z421,Z421⟩,⟨(R u6 Z1071 6),Z3911,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1760,Z2389⟩,⟨⟨Z577,Z3415,Z577,Z577⟩,⟨Z1274,Z3983,Z1274,Z1274⟩,Z1895,(R u57 Z2506 57)⟩,⟨⟨(R (R Z789 u79 79) u96 96),Z3593,(R (R Z789 u79 79) u96 96),(R (R Z789 u79 79) u96 96)⟩,⟨Z1421,Z4056,Z1421,Z1421⟩,Z2062,Z2685⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2855,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z982,Z3803,Z982,Z982⟩,⟨(R (R u32 Z1612 32) u64 64),Z4161,(R (R u32 Z1612 32) u64 64),(R (R u32 Z1612 32) u64 64)⟩,(R Z2301 u61 61)⟩,⟨⟨Z459,Z3247,Z459,Z459⟩,⟨Z1105,Z3929,Z1105,Z1105⟩,Z1796,Z2414⟩,⟨⟨(R (R Z627 u69 69) u79 79),Z3452,(R (R Z627 u69 69) u79 79),(R (R Z627 u69 69) u79 79)⟩,⟨Z1325,Z4001,Z1325,Z1325⟩,(R u70 Z1938 70),(R u122 Z2582 122)⟩,⟨⟨Z845,Z3635,Z845,Z845⟩,⟨Z1457,Z4074,Z1457,Z1457⟩,(R (R Z2140 u44 44) u58 58),Z2703⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2760,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z895,Z3691,Z895,Z895⟩,⟨(R u62 (R u32 Z1496 32) 62),(R Z4109 u56 56),(R u62 (R u32 Z1496 32) 62),(R u62 (R u32 Z1496 32) 62)⟩,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨(R u71 Z309 71),Z2910,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1008,Z3874,Z1008,Z1008⟩,Z1699,Z2340⟩,⟨⟨Z516,Z3321,Z516,Z516⟩,⟨(R u71 Z1155 71),Z3951,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1836,Z2463⟩,⟨⟨(R u70 Z673 70),Z3517,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1377,Z4024,Z1377,Z1377⟩,(R u7 Z1978 7),(R (R Z2642 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z2805 u126 126),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z928,Z3724,Z928,Z928⟩,⟨(R u32 Z1540 32),Z4127,(R u32 Z1540 32),(R u32 Z1540 32)⟩,Z2255⟩,⟨⟨(R u1 Z376 1),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1048,Z3898,Z1048,Z1048⟩,Z1733,Z2377⟩,⟨⟨Z558,Z3376,Z558,Z558⟩,⟨(R u57 Z1220 57),Z3969,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1869,Z2484⟩,⟨⟨Z709,Z3566,Z709,Z709⟩,⟨(R u32 Z1393 32),Z4042,(R u32 Z1393 32),(R u32 Z1393 32)⟩,(R Z2035 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨⟨Z164,Z2839,Z164,Z164⟩,⟨Z960,Z3778,Z960,Z960⟩,⟨(R (R Z1584 u79 79) u96 96),Z4146,(R (R Z1584 u79 79) u96 96),(R (R Z1584 u79 79) u96 96)⟩,Z2273⟩,⟨⟨Z431,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),Z431,Z431⟩,⟨(R u6 Z1077 6),Z3917,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1773,Z2394⟩,⟨⟨Z583,Z3425,Z583,Z583⟩,⟨Z1281,Z3987,Z1281,Z1281⟩,(R Z1904 u69 69),Z2548⟩,⟨⟨(R u1 Z798 1),Z3614,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R Z1427 u96 96),Z4060,(R Z1427 u96 96),(R Z1427 u96 96)⟩,(R u57 Z2074 57),Z2689⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2886,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z988,Z3816,Z988,Z988⟩,(R u1 Z1647 1),Z2311⟩,⟨⟨Z471,(R (R Z3260 u123 123) u125 125),Z471,Z471⟩,⟨(R u7 Z1118 7),Z3933,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1800,Z2422⟩,⟨⟨(R u6 Z635 6),Z3469,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1343,Z4005,Z1343,Z1343⟩,(R u70 Z1946 70),(R u122 Z2587 122)⟩,⟨⟨Z854,Z3645,Z854,Z854⟩,⟨(R (R Z1477 u89 89) u125 125),Z4080,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2154,Z2712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u62 Z2771 62),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z900,Z3706,Z900,Z900⟩,⟨Z1512,Z4114,Z1512,Z1512⟩,Z2203⟩,⟨⟨Z315,(R u57 Z2928 57),Z315,Z315⟩,⟨(R Z1025 u5 5),Z3878,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1707,(R u62 Z2345 62)⟩,⟨⟨(R Z526 u79 79),Z3328,(R Z526 u79 79),(R Z526 u79 79)⟩,⟨(R u32 Z1165 32),Z3957,(R u32 Z1165 32),(R u32 Z1165 32)⟩,Z1841,Z2467⟩,⟨⟨(R u70 Z679 70),Z3524,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u32 Z1381 32),(R Z4028 u56 56),(R u32 Z1381 32),(R u32 Z1381 32)⟩,(R u71 Z1994 71),(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨Z88,Z2819,Z88,Z88⟩,⟨Z935,Z3739,Z935,Z935⟩,⟨Z1547,Z4132,Z1547,Z1547⟩,Z2259⟩,⟨⟨(R u1 Z383 1),(R u122 Z3090 122),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1055 u69 69),Z3903,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1744,(R Z2381 u126 126)⟩,⟨⟨Z562,Z3384,Z562,Z562⟩,⟨(R u57 Z1229 57),Z3973,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1879,(R u57 Z2490 57)⟩,⟨⟨(R u32 Z749 32),Z3572,(R u32 Z749 32),(R u32 Z749 32)⟩,⟨Z1404,Z4047,Z1404,Z1404⟩,Z2045,Z2677⟩⟩,⟨⟨⟨Z190,Z2844,Z190,Z190⟩,⟨Z973,Z3784,Z973,Z973⟩,⟨(R u32 Z1593 32),Z4150,(R u32 Z1593 32),(R u32 Z1593 32)⟩,Z2277⟩,⟨⟨Z440,Z3211,Z440,Z440⟩,⟨(R u70 Z1091 70),Z3921,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1778,Z2399⟩,⟨⟨Z599,Z3433,Z599,Z599⟩,⟨(R Z1294 u58 58),Z3993,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1915 6),Z2560⟩,⟨⟨(R u1 Z806 1),Z3619,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1439,Z4066,Z1439,Z1439⟩,(R u57 Z2081 57),Z2693⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2897,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z992,Z3830,Z992,Z992⟩,(R u1 Z1655 1),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z478,Z3295,Z478,Z478⟩,⟨(R u7 Z1126 7),Z3939,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1812,(R Z2433 u79 79)⟩,⟨⟨(R u6 Z644 6),Z3488,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1347 u59 59),Z4009,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1951 70),Z2600⟩,⟨⟨Z863,Z3654,Z863,Z863⟩,⟨Z1481,Z4084,Z1481,Z1481⟩,(R u122 Z2159 122),(R Z2725 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2783,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z907,Z3712,Z907,Z907⟩,⟨(R (R Z1531 u96 96) u126 126),Z4118,(R (R Z1531 u96 96) u126 126),(R (R Z1531 u96 96) u126 126)⟩,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u122 (R u121 Z2976 121) 122),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1032,Z3882,Z1032,Z1032⟩,Z1720,Z2356⟩,⟨⟨Z530,Z3337,Z530,Z530⟩,⟨Z1190,Z3961,Z1190,Z1190⟩,Z1848,Z2472⟩,⟨⟨(R u7 Z694 7),Z3547,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1385,Z4033,Z1385,Z1385⟩,(R u71 Z2002 71),Z2651⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2824,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z945,Z3757,Z945,Z945⟩,⟨Z1553,(R Z4136 u56 56),Z1553,Z1553⟩,Z2263⟩,⟨⟨(R u65 Z396 65),(R u122 Z3094 122),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1063 6),Z3907,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1749,Z2385⟩,⟨⟨Z570,Z3390,Z570,Z570⟩,⟨(R u57 Z1235 57),Z3979,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1886,(R u57 Z2499 57)⟩,⟨⟨(R u32 Z758 32),Z3578,(R u32 Z758 32),(R u32 Z758 32)⟩,⟨Z1411,Z4052,Z1411,Z1411⟩,Z2054,Z2681⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2849,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z978,Z3791,Z978,Z978⟩,⟨(R u32 Z1608 32),Z4155,(R u32 Z1608 32),(R u32 Z1608 32)⟩,Z2291⟩,⟨⟨Z450,(R (R (R Z3234 u59 59) u61 61) u64 64),Z450,Z450⟩,⟨(R u70 Z1099 70),Z3925,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1786,Z2409⟩,⟨⟨Z612,Z3441,Z612,Z612⟩,⟨Z1312,Z3997,Z1312,Z1312⟩,(R u6 Z1923 6),(R Z2566 u58 58)⟩,⟨⟨(R u65 Z821 65),Z3627,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1452 u61 61),Z4070,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2124,Z2697⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2902,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z998,Z3839,Z998,Z998⟩,(R u65 Z1670 65),Z2330⟩,⟨⟨Z490,(R (R Z3312 u96 96) u126 126),Z490,Z490⟩,⟨(R u71 Z1139 71),Z3943,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1824 u44 44),Z2444⟩,⟨⟨(R u6 Z651 6),Z3500,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1365,Z4015,Z1365,Z1365⟩,(R u7 Z1965 7),(R Z2616 u59 59)⟩,⟨⟨Z873,Z3661,Z873,Z873⟩,⟨Z1486,Z4089,Z1486,Z1486⟩,(R u122 Z2163 122),(R (R Z2747 u113 113) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
