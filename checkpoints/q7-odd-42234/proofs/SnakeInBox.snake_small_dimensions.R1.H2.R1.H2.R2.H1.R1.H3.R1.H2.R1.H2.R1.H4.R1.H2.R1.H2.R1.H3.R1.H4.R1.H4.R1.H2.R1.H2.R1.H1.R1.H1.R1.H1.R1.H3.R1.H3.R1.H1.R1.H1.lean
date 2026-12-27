import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2441140 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 100065759117336) (lf 286739) (lf 286739)) (lf 15906349229) (lf 13893198023) (lf 139104396091597)) (node (node (lf 10671562903) (lf 2064508) (lf 10671562903) (lf 10671562903)) (lf 846777897163571348) (lf 122060489179290) (lf 17181909224)) (node (lf 10671579287) (lf 846779546229620890) (lf 141302345490593) (lf 3547567)) (node (lf 127005875298467) (lf 125907840311491) (lf 66528037642343) (lf 3350935))) (node (node (node (lf 385055) (lf 116559507521576) (lf 385055) (lf 385055)) (lf 16040452267) (lf 6107603027) (lf 16175194319)) (node (node (lf 828750302635278472) (lf 126458870415456) (lf 828750302635278472) (lf 828750302635278472)) (lf 828762948696850582) (lf 139103322218715) (lf 141304224653533)) (node (lf 6644129827) (lf 139100906021021) (lf 1876195) (lf 3195157)) (node (lf 89464347790445215167578120) (lf 4765294601) (lf 132506789404901) (lf 3490145))) (node (node (node (lf 10403094675) (lf 131953475846196) (lf 10403094675) (lf 10403094675)) (lf 3691421747) (lf 14966907031) (lf 62129856946281)) (node (node (lf 837756402579759250) (lf 139654083887216) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614297269) (lf 9298167940976408625308) (lf 140754603065566)) (node (lf 10773348923201055662114) (lf 105015911309487) (lf 128108474425509) (lf 3375401)) (node (lf 1400875) (lf 981897982156300482) (lf 16040960203) (lf 3408241))) (node (node (node (lf 117108257235091) (lf 116560715481146) (lf 117108257235091) (lf 117108257235091)) (lf 1482805) (lf 1794139) (lf 141303419314385)) (node (lf 14832378013) (lf 34638576115739) (lf 140202833862863) (lf 1157564759124410592)) (node (lf 1368103) (lf 6644342851) (lf 13208337187768711561254) (lf 3473717)) (node (lf 7315234859) (lf 15906480325) (lf 68727060930605) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 119856968712216) (lf 1597587) (lf 1597587)) (lf 3154468903) (lf 16040714439) (lf 9298240007367613317292)) (node (node (lf 12282224791) (lf 126458065109076) (lf 12282224791) (lf 12282224791)) (lf 1499191) (lf 53332555816989) (lf 140754200363192)) (node (lf 14966579351) (lf 33539064504349) (lf 1153045214564941984) (lf 3244301)) (node (lf 1035927981128999074) (lf 125358017388738) (lf 66527500754985) (lf 3342667))) (node (node (node (lf 1433759) (lf 126455112319016) (lf 1433759) (lf 1433759)) (lf 8781505959783715651750) (lf 6107586579) (lf 132507192058031)) (node (node (lf 50031738724379) (lf 139653010145376) (lf 50031738724379) (lf 50031738724379)) (lf 31339772813353) (lf 121510733455517) (lf 140754468700348)) (node (lf 12013838499) (lf 1135011022429913260) (lf 15504007363) (lf 3227927)) (node (lf 97318121824421) (lf 5436383241) (lf 132506789404841) (lf 3391845))) (node (node (node (lf 12013756563) (lf 102266795671606) (lf 12013756563) (lf 12013756563)) (lf 3959873587) (lf 14899789974) (lf 13577312605488510992464)) (node (lf 1946378261) (lf 101716973658265) (lf 69825498701903) (lf 140203706269886)) (node (lf 99517413499043) (lf 140200551866527) (lf 130307766132901) (lf 3522857)) (node (lf 11745468587) (lf 6241755205) (lf 16040878251) (lf 3359091))) (node (node (node (lf 99516339658901) (lf 126456320278586) (lf 99516339658901) (lf 99516339658901)) (lf 11363464596172608782356) (lf 104576584825608357357961242) (lf 8892402629997261095088)) (node (lf 8117414157133615939732) (lf 94905178124557991190806554) (lf 14967070879) (lf 3162371)) (node (lf 56628003282983) (lf 15235326147) (lf 128108608413863) (lf 3408183)) (node (lf 4094009381) (lf 5436465223) (lf 16175177957) (lf 3441021)))) (node (node (node (node (lf 1245321) (lf 131951596797976) (lf 1245321) (lf 1245321)) (lf 7449468967) (lf 7583965261) (lf 62129856897071)) (node (node (lf 3825410069) (lf 139652204838996) (lf 3825410069) (lf 3825410069)) (lf 11437260579116744491030) (lf 68725987057749) (lf 8523833435)) (node (lf 123705863954585) (lf 68723570810925) (lf 1859683) (lf 3162383)) (node (lf 26940786663461) (lf 1630279) (lf 62129454227497) (lf 3424597))) (node (node (node (lf 1204243) (lf 139649252048936) (lf 1204243) (lf 1204243)) (lf 1369155862660497452) (lf 6241820693) (lf 16040911055)) (node (node (lf 120407194837147) (lf 138553766936676) (lf 120407194837147) (lf 120407194837147)) (lf 66524279136297) (lf 139103322218709) (lf 69826438225983)) (node (lf 15235080355) (lf 1564735) (lf 1876069) (lf 3277083)) (node (lf 128104447402121) (lf 1486230763086635074) (lf 136904835899561) (lf 3359079))) (node (node (node (lf 29139004465171) (lf 123157516910646) (lf 29139004465171) (lf 29139004465171)) (lf 12148170915) (lf 6510256153) (lf 13577312604388730732592)) (node (lf 6241361941) (lf 833265998702641304) (lf 12913153249393756454942) (lf 141304358969585)) (node (lf 125905692598437) (lf 1144019321196298414) (lf 1062977070778040484) (lf 3260715)) (node (lf 102816082649251) (lf 14027432139) (lf 130857723248810) (lf 3252619))) (node (node (node (lf 810733705035423890) (lf 139650460008506) (lf 810733705035423890) (lf 810733705035423890)) (lf 101716973740197) (lf 122610379350219) (lf 811091)) (node (lf 6375596059) (lf 103916399583387) (lf 17114587295) (lf 3227907)) (node (lf 10847144912193109418018) (lf 1017924579749298371) (lf 1071984270166999206) (lf 3391803)) (node (lf 11611234469) (lf 6375989319) (lf 16980484325) (lf 3383707)))) (node (node (node (node (lf 1417373) (lf 98967321215016) (lf 1417373) (lf 1417373)) (lf 12819243183) (lf 132506252353741) (lf 69826438291503)) (node (node (lf 101715631349909) (lf 136354072559706) (lf 101715631349909) (lf 101715631349909)) (lf 100617327796375) (lf 68725718556701) (lf 68726792364093)) (node (lf 123156108132504) (lf 103916399665325) (lf 6913024067) (lf 3293455)) (node (lf 57727649128485) (lf 15503777987) (lf 8121098345) (lf 3277149))) (node (node (node (lf 1812127763) (lf 116560312827956) (lf 1812127763) (lf 1812127763)) (lf 132503030833321) (lf 14765695124) (lf 140203773452495)) (node (node (lf 102815008776339) (lf 138553901154406) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119897) (lf 139103053717709) (lf 141304358887647)) (node (lf 29139809902627) (lf 69823216672815) (lf 13134550210374361710628) (lf 3309861)) (node (lf 8560081976655523119240) (lf 120410416439491) (lf 1117020816129425576) (lf 3309933))) (node (node (node (lf 46732801187861) (lf 136351656640566) (lf 46732801187861) (lf 46732801187861)) (lf 12282388627) (lf 991329) (lf 141303419363537)) (node (lf 12684861595) (lf 1116994424494424216) (lf 123710025195679) (lf 141304224751841)) (node (lf 1026915284316102818) (lf 9371806279240076607646) (lf 1892455) (lf 3309873)) (node (lf 837765199746654370) (lf 14027432133) (lf 1941613) (lf 3449251))) (node (node (node (lf 1252017190694215698) (lf 1867876) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 103916265447573) (lf 122060556427466) (lf 1859763)) (node (lf 10805829787) (lf 102816351084699) (lf 6510338129) (lf 3326211)) (node (lf 127005338443943) (lf 6778626117) (lf 62129454243941) (lf 3195197)) (node (lf 12685025453) (lf 14027448523) (lf 16980484269) (lf 3506559))))) (node (node (node (node (node (lf 548883) (lf 102264782405656) (lf 548883) (lf 548883)) (lf 8707709976289488486564) (lf 14966972619) (lf 139104396091565)) (node (node (lf 12282175639) (lf 2080894) (lf 12282175639) (lf 12282175639)) (lf 828761849185206420) (lf 1810525) (lf 140754200363192)) (node (lf 12819095707) (lf 855786745484361882) (lf 141302345474209) (lf 3383707)) (node (lf 127005875364007) (lf 125908377182403) (lf 7584161895) (lf 3547567))) (node (node (node (lf 647199) (lf 119858042454056) (lf 647199) (lf 647199)) (lf 12819226791) (lf 5704933443) (lf 16175194287)) (node (node (lf 828750302635262088) (lf 131956428636256) (lf 828750302635262088) (lf 828750302635262088)) (lf 855785096552431766) (lf 123709890977949) (lf 141304224522429)) (node (lf 87650737709102135901454371) (lf 139100905971885) (lf 15369789635) (lf 3227925)) (node (lf 89464347826474012186542088) (lf 663623) (lf 136904835916005) (lf 3514795))) (node (node (node (lf 12013707411) (lf 136351522422836) (lf 12013707411) (lf 12013707411)) (lf 3959857203) (lf 1818822) (lf 62129856946225)) (node (node (lf 981871590655615122) (lf 138555109113976) (lf 981871590655615122) (lf 981871590655615122)) (lf 101717107875993) (lf 1826911) (lf 140754603065534)) (node (lf 95119098552483) (lf 105015911309471) (lf 130307497681093) (lf 3408169)) (node (lf 1342097980676988962) (lf 7315497035) (lf 16040960171) (lf 3441009))) (node (node (node (lf 99516339626131) (lf 119859250413626) (lf 99516339626131) (lf 99516339626131)) (lf 33538661834789) (lf 52233044189211) (lf 132506789224625)) (node (lf 12684861589) (lf 94905178124558541550665770) (lf 140202833862815) (lf 1157564759124345056)) (node (lf 30239321546787) (lf 6644359235) (lf 13208364209916567142438) (lf 3506485)) (node (lf 3288703013) (lf 15906611405) (lf 68726792429645) (lf 3375485)))) (node (node (node (node (lf 1597603) (lf 123155503644696) (lf 1597603) (lf 1597603)) (lf 4228243499) (lf 16040845519) (lf 1957999)) (node (node (lf 819742003801809042) (lf 131955623329876) (lf 819742003801809042) (lf 819742003801809042)) (lf 11437260579666835947558) (lf 68725718605909) (lf 8523849851)) (node (lf 14966841503) (lf 68723570860085) (lf 9445746397716005126304) (lf 3260685)) (node (lf 1035927981531660455) (lf 125358554259650) (lf 7047274537) (lf 3457357))) (node (node (node (lf 1695903) (lf 131952670539816) (lf 1695903) (lf 1695903)) (lf 62125695688745) (lf 1744981) (lf 140203907735759)) (node (node (lf 50031738740763) (lf 126459138850916) (lf 50031738740763) (lf 50031738740763)) (lf 31339772813337) (lf 139103053766861) (lf 139104060407996)) (node (lf 15235063971) (lf 1135011022429913244) (lf 15504007331) (lf 3162395)) (node (lf 101716168335525) (lf 1663051) (lf 136904835915945) (lf 3424613))) (node (node (node (lf 801725406134829203) (lf 1490998) (lf 801725406134829203) (lf 801725406134829203)) (lf 3959840803) (lf 14899789974) (lf 13577312605488510992432)) (node (lf 4093878299) (lf 136901614280873) (lf 69825498701855) (lf 141304359002361)) (node (lf 125905692565667) (lf 140200551833775) (lf 128108474179749) (lf 3162411)) (node (lf 102815948431523) (lf 7315497029) (lf 16040681643) (lf 3391859))) (node (node (node (lf 117108525703317) (lf 131953878499386) (lf 117108525703317) (lf 117108525703317)) (lf 11363446580124630417428) (lf 104576584825608357357895706) (lf 9445818464107209818288)) (node (lf 1302559) (lf 105016045559979) (lf 140202699612367) (lf 3187075)) (node (lf 56628540153895) (lf 13624729795) (lf 127008828350631) (lf 3424567)) (node (lf 7315234853) (lf 6376005711) (lf 16980517101) (lf 3473789)))) (node (node (node (node (lf 1376393) (lf 136349643374616) (lf 1376393) (lf 1376393)) (lf 7449600047) (lf 62128917192781) (lf 69826572574799)) (node (node (lf 88520954929301) (lf 123159932829786) (lf 88520954929301) (lf 88520954929301)) (lf 101717107957911) (lf 68725987057741) (lf 8523833403)) (node (lf 123705863938201) (lf 68723570810909) (lf 6913040483) (lf 3211535)) (node (lf 31338833174565) (lf 6912860231) (lf 8121032805) (lf 3359067))) (node (node (node (lf 1543675923) (lf 100067638165556) (lf 1543675923) (lf 1543675923)) (lf 1369155862660481064) (lf 12544200348022960848916) (lf 16040911023)) (node (node (lf 102814874558611) (lf 139653278580836) (lf 102814874558611) (lf 102814874558611)) (lf 66524279136281) (lf 123709890928797) (lf 1720444884832075870)) (node (lf 12013887651) (lf 69823216705591) (lf 59930162520101) (lf 3359011)) (node (lf 128105521160357) (lf 113813212455107) (lf 136905372803241) (lf 3408231))) (node (node (node (lf 46732801122323) (lf 125356540198966) (lf 46732801122323) (lf 46732801122323)) (lf 12148170899) (lf 991317) (lf 141303419363565)) (node (lf 6241624093) (lf 1116994424628740264) (lf 15101321435) (lf 141304358969569)) (node (lf 125906229469349) (lf 1144019321196298398) (lf 1044961022799544484) (lf 3309867)) (node (lf 11745452195) (lf 13758980293) (lf 130857723052202) (lf 3375481))) (node (node (node (lf 954848893111279762) (lf 1736788) (lf 954848893111279762) (lf 954848893111279762)) (lf 101716973740181) (lf 122610379350171) (lf 811059)) (node (lf 4228112407) (lf 105015911276715) (lf 9371954918371161129118) (lf 3260675)) (node (lf 100616656707747) (lf 1613893) (lf 1044962122311188646) (lf 3440955)) (node (lf 12684992683) (lf 7449731143) (lf 15906676941) (lf 3408255)))) (node (node (node (node (lf 1679517) (lf 100066832859176) (lf 1679517) (lf 1679517)) (lf 16040468655) (lf 123159329751244) (lf 13503521126143398363182)) (node (node (lf 720660063086346376) (lf 138553095848026) (lf 720660063086346376) (lf 720660063086346376)) (lf 105015642742935) (lf 105180088500219139439820828) (lf 1711436586065690716)) (node (lf 2885984291) (lf 103916399665309) (lf 6913024035) (lf 3326223)) (node (lf 57728185999397) (lf 15503843527) (lf 66528037642281) (lf 3211615))) (node (node (node (lf 5570256915) (lf 123157382692916) (lf 5570256915) (lf 5570256915)) (lf 97318457409704) (lf 14295793812) (lf 140203773452463)) (node (node (lf 120407194820755) (lf 139653412798566) (lf 120407194820755) (lf 120407194820755)) (lf 66524279021593) (lf 139103053717661) (lf 141304358887615)) (node (lf 55528894275619) (lf 69823216672799) (lf 13134568226422339960868) (lf 3211559)) (node (lf 8560118005452542083208) (lf 13893198019) (lf 1117024664621465768) (lf 3285391))) (node (node (node (lf 10182981046451145187346) (lf 138550679928886) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 12550824099) (lf 794649) (lf 141303419347177)) (node (lf 14832345243) (lf 1531963) (lf 15101321423) (lf 141304224686305)) (node (lf 1026919682362613922) (lf 1597507) (lf 61029942616103) (lf 3375413)) (node (lf 1417261) (lf 14832771277) (lf 68727060930661) (lf 3473785))) (node (node (node (lf 100615582834835) (lf 1884262) (lf 100615582834835) (lf 100615582834835)) (lf 101716973625493) (lf 122060556427418) (lf 1851570)) (node (lf 10805829783) (lf 855787295844221098) (lf 12986944728738600452128) (lf 3350935)) (node (lf 127005875314855) (lf 6778691653) (lf 66527500755045) (lf 3277117)) (node (lf 15906250925) (lf 14027448519) (lf 139104396091621) (lf 3539327))))) (node (node (node (node (node (lf 141841429446674) (lf 1245208) (lf 141841429446674) (lf 141841429446674)) (lf 4228259887) (lf 16040714443) (lf 139104127590605)) (node (node (lf 10671546515) (lf 123159530176596) (lf 10671546515) (lf 10671546515)) (lf 846776247694688404) (lf 53332555817037) (lf 17181909176)) (node (lf 14966579355) (lf 1548349) (lf 1153045214564942032) (lf 3178765)) (node (lf 819750800968704162) (lf 125908377247941) (lf 62129454243881) (lf 3162443))) (node (node (node (lf 647215) (lf 123156577386536) (lf 647215) (lf 647215)) (lf 16040452263) (lf 5704933395) (lf 140203907735783)) (node (node (lf 1269787) (lf 136354475212896) (lf 1269787) (lf 1269787)) (lf 855784546461073558) (lf 121510733455565) (lf 140754468831452)) (node (lf 11208532131) (lf 139100905971869) (lf 15369789603) (lf 3277077)) (node (lf 89464347826477860678582280) (lf 5436399625) (lf 128108608659625) (lf 3162467))) (node (node (node (lf 10403111059) (lf 138550545711156) (lf 10403111059) (lf 10403111059)) (lf 3557187619) (lf 1818774) (lf 62129722695761)) (node (node (lf 981886983952629915) (lf 139654620758136) (lf 981886983952629915) (lf 981886983952629915)) (lf 136901614297257) (lf 69825498701915) (lf 140754602934462)) (node (lf 99517145063587) (lf 140200551866551) (lf 125909316706469) (lf 3424553)) (node (lf 1342104577880981547) (lf 5436448837) (lf 15906660523) (lf 3457393))) (node (node (node (lf 117108525670547) (lf 123157785346106) (lf 117108525670547) (lf 117108525670547)) (lf 29140480991253) (lf 51133398278171) (lf 9445818464107210014928)) (node (lf 14832345237) (lf 94905178124558541550665754) (lf 14967070927) (lf 1157564758855909600)) (node (lf 56627600613411) (lf 13356277955) (lf 128108608643271) (lf 3522869)) (node (lf 4094042157) (lf 8707854109071898132676) (lf 68726792429613) (lf 3391869)))) (node (node (node (node (lf 13020446866) (lf 125354526933016) (lf 13020446866) (lf 13020446866)) (lf 7449468971) (lf 7583965263) (lf 69826572574823)) (node (node (lf 1253401) (lf 136353669906516) (lf 1253401) (lf 1253401)) (lf 11437260579666835947542) (lf 68725718605901) (lf 8389615707)) (node (lf 1318945) (lf 68723570860077) (lf 1153045214564843680) (lf 3293453)) (node (lf 1035927981531652258) (lf 1026937276964839618) (lf 66528037642341) (lf 3457359))) (node (node (node (lf 1695919) (lf 136350717116456) (lf 1695919) (lf 1695919)) (lf 62125695672361) (lf 51132995624981) (lf 140203907735727)) (node (node (lf 50031738707987) (lf 131956697071716) (lf 50031738707987) (lf 50031738707987)) (lf 66524279136309) (lf 139103053766813) (lf 1153060608667254972)) (node (lf 11476983971) (lf 1135011022429847708) (lf 1859779) (lf 3195163)) (node (lf 128104447402149) (lf 50032947060803) (lf 136905372803301) (lf 3457381))) (node (node (node (lf 1220629) (lf 116560447045686) (lf 1220629) (lf 1220629)) (lf 12282405043) (lf 794709) (lf 13577312605488510795824)) (node (lf 6241361947) (lf 136901614280857) (lf 69825364451407) (lf 141304359002353)) (node (lf 125906229436579) (lf 140200551833759) (lf 130307497435301) (lf 3195179)) (node (lf 11611234467) (lf 7315628109) (lf 15235375275) (lf 3424627))) (node (node (node (lf 117110136316053) (lf 136351925076026) (lf 117110136316053) (lf 117110136316053)) (lf 11363464594523139899412) (lf 104576584816600607743361050) (lf 9445818464106941382832)) (node (lf 2080595991) (lf 105016045559963) (lf 140202699612319) (lf 3195139)) (node (lf 56628540137507) (lf 15235342531) (lf 131407143297191) (lf 3473719)) (node (lf 7315365933) (lf 7449747535) (lf 16175177933) (lf 3539325)))) (node (node (node (node (lf 630813) (lf 138548666662936) (lf 630813) (lf 630813)) (lf 11879702699) (lf 7584096337) (lf 69826572574767)) (node (node (lf 101715094462613) (lf 125358956118106) (lf 101715094462613) (lf 101715094462613)) (lf 101717107859607) (lf 68725987057693) (lf 8255135803)) (node (lf 88521290514584) (lf 11658617006051033448476) (lf 6778806339) (lf 3244303)) (node (lf 57727112241189) (lf 13893165251) (lf 66527500738601) (lf 3391835))) (node (node (node (lf 1812111379) (lf 102266661453876) (lf 1812111379) (lf 1812111379)) (lf 97318524526761) (lf 121510330671253) (lf 17114718415)) (node (node (lf 120407060603027) (lf 131956831289446) (lf 120407060603027) (lf 120407060603027)) (lf 31339638497305) (lf 139103322218701) (lf 1720444884832075838)) (node (lf 8338730055520019054755) (lf 69823216705583) (lf 13134568226422340206660) (lf 3391779)) (node (lf 128104447385737) (lf 13758980291) (lf 1117024664621465828) (lf 3424615))) (node (node (node (lf 29139004497941) (lf 126456051843126) (lf 29139004497941) (lf 29139004497941)) (lf 12550856883) (lf 696345) (lf 141303419363561)) (node (lf 10805813403) (lf 1116994424628740248) (lf 123710025195727) (lf 141304358904033)) (node (lf 125906229502117) (lf 1144019321196232862) (lf 1062975421309026468) (lf 3178801)) (node (lf 12550791339) (lf 14832738507) (lf 129757540335786) (lf 3408249))) (node (node (node (lf 954862087519248530) (lf 1785946) (lf 954862087519248530) (lf 954862087519248530)) (lf 103915996995733) (lf 121510733373595) (lf 679987)) (node (lf 6375596055) (lf 105015911276699) (lf 1843297) (lf 3285391)) (node (lf 127004935774371) (lf 6778560579) (lf 1071983720075411622) (lf 3522875)) (node (lf 15906218155) (lf 7449862223) (lf 15906676909) (lf 3441023)))) (node (node (node (node (lf 1679533) (lf 102265856147496) (lf 1679533) (lf 1679533)) (lf 11745452199) (lf 131955422773452) (lf 16175194343)) (node (node (lf 828750302635278484) (lf 139652607492186) (lf 828750302635278484) (lf 828750302635278484)) (lf 855785096552530086) (lf 123709890978005) (lf 1711436586065690684)) (node (lf 6644080675) (lf 139100906021045) (lf 13060754226330580041762) (lf 3490067)) (node (lf 57728186064937) (lf 126457663250626) (lf 7584161833) (lf 3318163))) (node (node (node (lf 82814444134824463330082835) (lf 125356405981236) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 131953275027628) (lf 120960574849172) (lf 9372026984762097385646)) (node (node (lf 120409073901723) (lf 136355548954736) (lf 120409073901723) (lf 120409073901723)) (lf 101717107974313) (lf 8265136760400524181660) (lf 141304358756543)) (node (lf 29140078370853) (lf 11732412989545260630046) (lf 130307766132963) (lf 3227943)) (node (lf 8560118009301034123400) (lf 14698537163) (lf 1117024664621449384) (lf 3309935))) (node (node (node (lf 86321931657363) (lf 139650191573046) (lf 86321931657363) (lf 86321931657363)) (lf 12550824083) (lf 8120967193) (lf 132507057856721)) (node (lf 10805813397) (lf 34638710399003) (lf 17114603743) (lf 141303956250849)) (node (lf 1026919682631049378) (lf 5033730115) (lf 13208364209916567371846) (lf 3391797)) (node (lf 3020251173) (lf 15906513101) (lf 62129722662989) (lf 3539321))) (node (node (node (lf 10268893331) (lf 1966192) (lf 10268893331) (lf 10268893331)) (lf 103915996881045) (lf 999920078253801626) (lf 206716307046456)) (node (lf 12819112095) (lf 855787295844221082) (lf 123710025212113) (lf 3449251)) (node (lf 100617059360931) (lf 55531042086981) (lf 7047274597) (lf 3211583)) (node (lf 12684992677) (lf 14966989007) (lf 132507057823949) (lf 92369177608216))))) (node (node (node (node (node (lf 1335443) (lf 116558433779736) (lf 1335443) (lf 1335443)) (lf 7449485359) (lf 14966972615) (lf 139104127590573)) (node (node (lf 12282159251) (lf 125358553464916) (lf 12282159251) (lf 12282159251)) (lf 846777897163456660) (lf 68725987057755) (lf 16712007864)) (node (lf 12819095703) (lf 33539064504365) (lf 1013431976714698912) (lf 3195149)) (node (lf 1035923583082487970) (lf 116561924366530) (lf 8121032807) (lf 3195211))) (node (node (node (lf 148439304618014) (lf 125355600674856) (lf 148439304618014) (lf 148439304618014)) (lf 16040583343) (lf 6107586627) (lf 132507192058063)) (node (node (lf 50029859676187) (lf 138553498501216) (lf 50029859676187) (lf 50029859676187)) (lf 1515577) (lf 139103053766869) (lf 140754468831420)) (node (lf 11476967587) (lf 851282596235411612) (lf 1892579) (lf 3211543)) (node (lf 89464347826477860678565896) (lf 663621) (lf 136905372803303) (lf 3375461))) (node (node (node (lf 12013723795) (lf 139650057355316) (lf 12013723795) (lf 12013723795)) (lf 3557187603) (lf 1622166) (lf 62129722499121)) (node (node (lf 1286173) (lf 139654889193596) (lf 1286173) (lf 1286173)) (lf 136901614297241) (lf 53332690034719) (lf 1153061708313116862)) (node (lf 125905424130211) (lf 140200551866543) (lf 130307766132933) (lf 3457321)) (node (lf 102816082665643) (lf 6241787981) (lf 15906463915) (lf 3482023))) (node (node (node (lf 117110136283283) (lf 125356808634426) (lf 117110136283283) (lf 117110136283283)) (lf 11363464596172608782372) (lf 104576584825608357357961290) (lf 9445818464107210014896)) (node (lf 14832607389) (lf 94905178115550791936065562) (lf 17114587355) (lf 1157563659344281824)) (node (lf 30239724216359) (lf 13624713411) (lf 131407277777095) (lf 3359031)) (node (lf 7315267629) (lf 1695823) (lf 13429734148748914294828) (lf 3416479)))) (node (node (node (node (lf 2751668233) (lf 126454038577176) (lf 2751668233) (lf 2751668233)) (lf 4228243495) (lf 62128917192783) (lf 62129856897103)) (node (node (lf 1677893641) (lf 138552693194836) (lf 1677893641) (lf 1677893641)) (lf 11437233557518980268054) (lf 68725718605853) (lf 8389615675)) (node (lf 123705863954589) (lf 68723570860061) (lf 1153045214430625952) (lf 3326221)) (node (lf 1384489) (lf 125358554316997) (lf 7584161893) (lf 3391829))) (node (node (node (lf 13825851550) (lf 138549740404776) (lf 13825851550) (lf 13825851550)) (lf 1369121227842879528) (lf 46734814781461) (lf 17114718439)) (node (node (lf 10404368998033204142098) (lf 136354743648356) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339772715033) (lf 123709890928845) (lf 2089087)) (node (lf 12013854883) (lf 1135011022027194524) (lf 1859747) (lf 3244315)) (node (lf 101716705222823) (lf 50033081278531) (lf 132506789388457) (lf 3539301))) (node (node (node (lf 29138736029715) (lf 119858981978166) (lf 29138736029715) (lf 29138736029715)) (lf 12550840499) (lf 8120967253) (lf 13577312605488242360368)) (node (lf 4093878293) (lf 136901614182553) (lf 69825364451359) (lf 141304359002337)) (node (lf 99517413531813) (lf 860289795624386718) (lf 1062977070778040516) (lf 3244331)) (node (lf 12550774955) (lf 100344827939109294114947140) (lf 130857723248842) (lf 3473779))) (node (node (node (lf 117110136348821) (lf 138550948364346) (lf 117110136348821) (lf 117110136348821)) (lf 11363464596172608667668) (lf 104576584825607806998102042) (lf 9445818463007429755056)) (node (lf 4228112411) (lf 103916399648923) (lf 17114587343) (lf 3219847)) (node (lf 56628540203047) (lf 15235375299) (lf 1071984270166999238) (lf 3359035)) (node (lf 11879686315) (lf 7449731147) (lf 16175177901) (lf 3359103)))) (node (node (node (node (lf 147339658756124) (lf 139648178307096) (lf 147339658756124) (lf 147339658756124)) (lf 11879702695) (lf 132506252353743) (lf 69826438291535)) (node (node (lf 101715631349911) (lf 126458467762266) (lf 101715631349911) (lf 101715631349911)) (lf 105015642841239) (lf 68725718556749) (lf 2072701)) (node (lf 123156108132508) (lf 11658900734477227884572) (lf 6778806307) (lf 3260687)) (node (lf 31339370061861) (lf 127007486173379) (lf 7047258153) (lf 3440987))) (node (node (node (lf 5570207763) (lf 1474612) (lf 5570207763) (lf 5570207763)) (lf 132503030849705) (lf 14765695172) (lf 17114718383)) (node (node (lf 120409073885339) (lf 136354877866086) (lf 120409073885339) (lf 120409073885339)) (lf 66524279119913) (lf 139103322218653) (lf 1720444884831944766)) (node (lf 1351717) (lf 69823216705567) (lf 13134568226422340206628) (lf 3227941)) (node (lf 6789194545579406164104) (lf 14698520779) (lf 1080992019110461608) (lf 3457383))) (node (node (node (lf 46732801155093) (lf 131953610063926) (lf 46732801155093) (lf 46732801155093)) (lf 12282388643) (lf 8120868889) (lf 132507192074449)) (node (lf 10537361557) (lf 1116994424628641944) (lf 140202833862875) (lf 141304224751857)) (node (lf 810742502202319010) (lf 1144019320927797406) (lf 1062977070777794724) (lf 3211569)) (node (lf 12550758563) (lf 15906480331) (lf 130857051963562) (lf 3424633))) (node (node (node (lf 1237015) (lf 1835104) (lf 1237015) (lf 1237015)) (lf 99517816152213) (lf 122610245001371) (lf 1666398938913718322)) (node (lf 6375858207) (lf 105015911211163) (lf 6510338141) (lf 3293443)) (node (lf 100617059377319) (lf 55531042021443) (lf 1908841) (lf 3178813)) (node (lf 11879686309) (lf 100949364644900102929465414) (lf 16980484301) (lf 3473791)))) (node (node (node (node (lf 13691617436) (lf 1376296) (lf 13691617436) (lf 13691617436)) (lf 12819226795) (lf 131956429430988) (lf 17114734831)) (node (node (lf 828746454143238280) (lf 125359358771296) (lf 828746454143238280) (lf 828746454143238280)) (lf 855785096552530070) (lf 123709890977997) (lf 1711436586065559612)) (node (lf 2886000675) (lf 139100906021037) (lf 15504023779) (lf 3178773)) (node (lf 89464347826477860678582308) (lf 5436399685) (lf 8121032745) (lf 3342687))) (node (node (node (lf 10134659219) (lf 126455917625396) (lf 10134659219) (lf 10134659219)) (lf 1466419) (lf 120960574849172) (lf 1974385)) (node (node (lf 120409073868947) (lf 138554572243056) (lf 120409073868947) (lf 120409073868947)) (lf 101717107974297) (lf 9298167940976811278492) (lf 140203773386943)) (node (lf 55528894308389) (lf 11732696719070832476190) (lf 128108474425541) (lf 3309863)) (node (lf 8560118009301034107016) (lf 14698504387) (lf 16040960227) (lf 3375473))) (node (node (node (lf 99516071190675) (lf 1523770) (lf 99516071190675) (lf 99516071190675)) (lf 6863008549520194945170) (lf 991257) (lf 141303419347153)) (node (lf 12684894365) (lf 33539064487963) (lf 15101321375) (lf 1157564759124410608)) (node (lf 1026919682631073957) (lf 5570601027) (lf 13208364209916567371814) (lf 3424565)) (node (lf 4094009387) (lf 14832738501) (lf 68727060930637) (lf 3187075))) (node (node (node (lf 100615985504407) (lf 2031736) (lf 100615985504407) (lf 100615985504407)) (lf 846777897163571364) (lf 120960977551514) (lf 141303956185273)) (node (lf 14966595743) (lf 855787295844155546) (lf 141302345490653) (lf 3482023)) (node (lf 127005338427555) (lf 117111747289283) (lf 57731273498665) (lf 3277119)) (node (lf 15906218149) (lf 16040730831) (lf 132507057823917) (lf 98966247473176))))))
set_option maxRecDepth 524288 in
private def p2441140 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b22341c5b30d051ec650987b094f30e542214a7787760dc253ac64b14e71a74538c7e50f8129be18182fb01b224024d4c5ff135129b60bd829c94d7092419982e494d323944254a6783020a921a9c107021611121a8c35300520d42532c75104cd298e25d84b9003d12d625a84b7003d298600d801d064d297e085835494bb0a0c13f80e300e5296e1ee841a94b3113444447cb8f9619da52bc1470aa1292e3688996924b2494368861f0d8624a4525462d8c5a0d1c361492589de249252ac87314a7113443b4a4f820e1112525c6d10d021b4436186c109de13c426e8a4b149e29461a5802e949f0d3c10c85eb0cd5293612182411091292e32e841b07b61a92524c34d09e21b12523c13f148e27ea388c7df0e21291e4b28266937f15744df8534948b1b9c3604a438486099a520c6cb0d8128fe345869a8f231f643c847ab8fb21eaa51dca3b0fed28f63b5828c94771edc2ae4a398b9a0c0a024c049018128de126867a946b095433d4a338c161742518c13f04d525864b086b2945f0a34516c077088928ae0ba85709453168c2b84a278732110a512c7f70c9e1f163e387c49447094c33d47158e2a009a510c5a10a9d1e863d187a0943f148450ec24f0cf5286e1df88f305f2120250cc54f0ace0dc250bc5d90aa12856347830b0d3d1bae2c685db0dd5284e3f887be942318f42e74a0f849e0bf2506c06d0145282e4e1869e94131a6c4e186b2940f1bac33e4a0581060b1c05049378a5e24da501c3310d8523fe02688fe94031a9c2ec853a93ff019c14249fd85a601b416b49fb827e24fa2e4c5c9060527e62ec853493ef015c13549f5851627ce3fa876b8fb21daa3dac7d90f6927c629385ce93df013421949ed810602824f5c51f0cf527a6182869e9247248c29b49e7830215d24f2c4a10d51278e160824d04fd244620a864891ef105432846ef8bb21aaa376c7e10dd90dde37783771221237647b80268faf015413447058e0a005a375c8dd0fad1ba637586e88f7b015c134461b804e186c38c879d0f791e163ef878486570d9c1e9838c86530cac00c83288fdf1aa435384bb13251c0e345869f0fc61c0c3f788e493c3011c04541bd82f606f24efc3dd07b2153a4eec62902fe15c24edc92d0781273e1cd89ce93b30f7c1c349d7811200ba4eac00b073215bc2b986290309274e1ef838c921b147c2a945978afa165c4144765895a2432380c7650e0219f24e8c1730541273e313856e939b140405049cb859a1a124e4c2a70d09271e4e1869a938b0a9c34349c392be1f8a4e0c61f126126fe4a287a6937b009c19e877f8e2e1eec3bf49bb82a616bc2a847798fc21de24dcc5210cf51c6e0a985af0a4217a42a843ed87d60fb2380c7010fb91bee01386fb0e3526de18582e4936b19e42e849b386ca0e724d8c24104d526be1608686935b0c7435549ab817e0c0a4d4c5fd003d1d263808748934f185c35947458fb21d124c9c6011325236e46d875e934b144c2ae49a38a2615824d0c5130c1a15e42af499f82f615c24cec4ef0c721b024cdc223005d26662d68680932f169c340477785821a121f6c3ed0d650c5e3bb83168ebb1f9c3ae499589a611123d4c7e70f51264e301801e8e831d9c3a0496391aa18344b146fd8dfa1f5a395c7df0e55264635b83f50d691c4e01380af0e261cb63f0872c931f176c2bc893e931b0c7417e498b8f6e15824c4c385003d1d1e12682c1053d1bfe37f8746930f13944c2c3bd0901260e269847a93030dfc21b497f8c0e007a4bec69f0faa1f963f387e492f7137c22249798da21a024bbc7670eb525d626e844492e713a42254971877e12024b7c49d08f525b6380876492d718b401749698faa1f9c3ae826a8f1f1f9c3c7496785961a1a4b2c7ad0ec1258e35a89618fa6257e3f887ee92bb25143e9495b8fae1f643e1495989ce112a37ac6f5015d255e243869e92ab0e4c2ae473d8fa21cf24a9c2e30edf1c0c3b749518b461a024a7c5f10d4d248601387130dde1d340e1475192421d7237ac7310dea1d440e1494d849a0b04150494b8b4e252636e8680928f090c1858266928b1fc43d8494387be007a4a0c37b0a7124fe2898536925b0f54496493d8aa615441f085ff003d24ee2a9855107c20e1a49cc409126524de0eb85d6926b18742eb4933844e00ba498c6d10d8124be1eb847e925b0f5c352492b85de11ea494c349068e00ba493c5250cf5249631586cd0d81248e3d489218fce1f523dbc7c70f6d247e09b8554923b0d2427886c89237003448cc0bf08f51eb637f87ac922f05ac145491589da13ac01749138a4e19ea488c6ed0009243e2aa854f0b62055a486c4ab003d242e19088e892130c84483c31f003d241612d890384ba0032480c5d10bae08041eb801e91ff0dcc21d48fd876e007a47dc63711f318d401748f78e2623d600b87078dde1c1a374c6e9000923ce29683bf0ba923c629688ef8a5e0032476c28b11d71f4c3b3c7f10ecd23a62fc85f7003d239e1de84eb08f1239619986b491c70ee41b848e1800a009c37687e10e25237e389802691bb1a6c46dc6fd0fd123661b483670b9d235e041844691ab160433e48d382f615ca2c6c58d0cf923461c1843a919f01b421d48cd90960ab441b48cb919622bc45b85791179232e46588ab0b0222b2465c57b0b1a22d2464c0d7003d) (q (ReplayFast.packedGroup 6 0x2da65b2844b16cf13940174b65873600ba108c2070422067a394c28d152e1ca403c4b6185520ad45b0453b86f614ea5b1c45110092c4e43c8b270b5a2c4a5b0cb0b1095066632481990c99103e32586490456103a5afc8e916bb14bc0e685d080b3090c184805904d12d6e13480c905c91cb6396874d03860b9c01a80ae96b314842fa855496af147c2d0855088271774209864896ab0adc43f4701827e16543808a4296a7038c21c4b51827e14ea5a7c7f50ebe2d361348b47809a10e214ac295168e22025a5c8bf0c1a22e25a3cb4710e51c4e1068712963300d458c4b4785b6129c3548b470d492d262538438968f080421c80e3064d2d1630e856e852b21dc14a8b049653090c594442f8ce210bc29c4b438b3e19f25a0c2590cf51096223844507320e542798029030d108e21184250dd12cee3408b0b166f2c9c58f884a964f21e42d1887a960b11344394a2d88b6201a14ac29510ed28062618a2c852b0a5441b42dd88521bc214ac883164e2c1440f829510f22cec09f82b70486165433e87d50eba099c3e9895f0d6e0b74500889b0eba09ac026877108722cdc241867108d1280609f82b70eba099c182859514012cfe35386a9097623a2500c75d04d601343d4843b06e6280214ac87916760a542bb868110fd2cee2628874852b2c1459d888110fe2c1443d813f04861a044cb8685052a1fcc35b8b3d95b6116c5854295854e1d7459b826b0a22013421c843b09720e24005836515e2110c0848ad309e615d4016829503092cee440887f0a26156409f82430d0a0a9c59b87430fe61adc35989a716460cdc19a8adb0c1a2c2c00785eb0e22069c352875514c6076c1184b39827e2cde3d4875d0a7223fc1354b3581061112599c4270ee925864b0867c9663154c2a781ff02ad2cbe4ef841a965b116443f4b2b81060a7a594c307027a099a593c881164b17c459288e194c61a92055c429084e02ac4704b258c0e148435381fd03e615542e885d5070610144ed46ad887210dc026854704d20c143564b23962a1aca590c5210be21a94353854f07be039c25e4b1f95aa0ccc1548b1d82d627ce4f98af4963716b42a84b19815e016c391872e962f0ccc1464b1590f62c4e306887c9623147c2d1856e961f147c2a74b0d866e0cd446e4b0b8d0a0b1c4024b09858e1a12583c7230e112c16349869511391ca6394871496072b543ba87f29603144c3ba4aff8a2a145c4704afd8f060ec257dc81f056e20da57ccaf905620adc4194af990320ab440d4af78d262b6257ac24905152bce0e485d295e310ec1b2844695df13bc576c4f1005d29be0eb8a6e881f104c20788dc95d704140614ae98576003c0d34ae79352007c1c2855495cb05fc2ba4ae383ae2a8c2e84ae19546173a56fc02d08062b762eb879303b12b6656c885e95b70ccc4254ad995aa212a56bc10501812b5619986b695a7102c2798029021218f42b3844695a314bc567c2510cf52b3632a865b0b9d2b2e347868b10e12b26296867a958b2b14563c45908be202a562c8a508b6204a560c5290add291e128867b025609fa4eac82d10da210c3e688ae90c7214c3dd88328fe3002c09983c10bad1f9e3ef84bf086d1f861c1800c8fbf10ec07284368fb3021c14f47d18d1a1a3c43147cf86ce0dfc3e547cd86161a3c2ed87bb11b61a723e5c5cf0f2618223e4c5d10aaa1e36093878c8f8f166c33e47bb827e251a3d2c3e107c610fa3d1c283050207f40ac479d877e0edc2388389086d1e561df83708f27173c0fa85d68f1b07c40ab478b8afe291a3c3c52913a91e0610a8ac0802f1e0400b40058f020012013c79d004d1bde3ce86f68e171eec38546f98f761be2379c7bb0de51bc63e886f08e6f1f4439b47298fa21ca2391c7d10e451e0e3f087868e9b1f843a647218fc21c8228ec7df0a391d2e3ef874a8cef1f6433b47758fce1f2a091c7e702451dc63f387948e6b1f9c3b847198fe21c62387c7f10e1d1cce3f887928e3b1e0c3ba403d8f4600f21fbc7c707ed0f3e3e383ce8cef1f3433b47198f9219da38bc7cf0ced14763d2851c87ef1e341fb43cf8f160f3a091c73502451c3e3998122807b1c7401e40278e32009a385c717004d005e38780168e131c2400b46f98e16005a002c6f900091bde37b80048de71bcc00246f18de2001219fc60d067d26fe28989be943314a450c4aa98a422aa2533c25714cd2636127898c93f715fc4fd49dd8a56277249ac5271269239634988e495871a2c35a4a8583e22a12560c1ef04792afe07384c1157b00741974abb877a175255cc4e508f12ade1cd857487ff199c1ff866e956b0e7c3244ab3877a149c31885ce956316ac3434aaf86ca15ca556c5c708fd1d7e3ec875e955705442a84aa98be6173c1e9854e954f15dc3434aa5820a0bf2551c5ed0bde007a550c8e90d4d2a7e0e782fa8e231c440134a9d89ba1b1254dc49515330c4c34f4a97842608441454a9589961ada02ac055062609a2549c0d104d11c3600b879d0e192a4637e867c951f11644424a7394e61922546c5b10d0d2a2e345869c9513144c4434a8789a6110a376c6ed00091c1e11780170e0e1d5a4dac9b505f52a16093815c9507120c3554a81825e04b417d4a7f8d1a121c34d477f82da146c2af433f8c1e1844013877f067d29f60eb82fa94f7093c17d4a1389ce) (ReplayFast.packedGroup 6 0x1f5c59488f4821b2cb40ee845b084a10ac36b87f50ebe21f43fc87a10fee1f143b58693048621d440284c50dde2b6c42582a9051a0a2c58f8b2902c221ec00984150b3a043409f8191164e25cc327410d80ee090c1358a43009a00cc184809b00b6043439284fb090a1be24b9c60b0a4e15c2377c4c50f6a1d7c16386870aee1bbc00984150c9e19245c285d9009a27b41368305150625ca4f6c577027e06445938bb70ac51bbe1638687162604fc0098415170a0134035826d11d20c1435584830ddd1096596845b0d260b6c43a8805098a1adc56c8331058e1092207c40f110125ce20a86ef89f604344f6440f881e2cb4349824303ba1b5c25389730d6a1fd43fb87ab0ebe1dac3e2887d0b3a2b5c4028439086e01345a6884b05520a2c135826903220c14377864a969b0dcc163868717862f1c13683050d5617642a38b5110f12b5e12182b5094e10e4026826b04d204fc1828b1710f125ce25381dd165a1b5c34982430c16116c4b98ad70fea1d7c402884b055210e4026806b17352b5e25386b7098611e423d8439086e0f4c1b38b9d00d601844648b5f001925ce25382db10fa25cc30682c710f610e43438bad0b4601ac030879d15ae11fa4b9cbb110f9103e59681dd176a1fd43fb875f0f8a2d3444082b5054e0cdc19882430dae129c56d880510fa167421c804d12e62e2c5e3826d060a0c2435585d9081d2f1e0cb84150c9d2e2e121830717152d360ee8b2d176a1fdc3e287f50ebe220419b82430dae129c56d887d169a20141638439086e1a1c0268bc384d209ac182813f0d56151c43c4b4d894e16745948243011a1f5c5d8840f0bb21aac1828b4c9763129c5d84bb586621a4c16d8bb51786130c3588bc58d26201459a8a6897872f0c44086b30dae2b6443e82c712e718344b9887a976b1a4c16d808d1786130c5da888097872f0c253888097871acc4408ad90dae21f45d8c60d10f6149c33d825904ae00341df8bb108fd2ea65d484789783223422688a4977f17a42a74bbd8aaa2eee3c685d4977311344464bb78722235a518c04d14612cb65968876976b129c5d9c47b17632e7421c492784ae249a5d7c3b108dd2eb629384a7174319ec5d0847897572e7423f4ba9820a11fa5d3c109088d2e9612b8ba38a5e19ea5d0c25904ae0efc0064b9f830615d25cec0d7008201c2475c58902d619f44758af4973709a41828b9991d21aaa5cbc805172b2cd456d4a9384862a4a5c3c84b166a20125b4cb8705cd2cee59a8856962f17c43554a9386122a4a3ebc24306121f5a4b9c083053e0a8c5338259030600345b4839912e52bfe17381c10ba123b6186869d03c20b8a427c337066a237a0eec1dd106d208e1248b16901316240b588ed0cf90b863f487e30e6611a423380ad05c20fbc57f867689ef0f4420d41dd83ba220a14ac3ad08cd07760ee82db052a2b2c59d82a7101220944118b9506620ccc40d84f7054e0ae421287fc90132cec0ee829505520adc15a884f172e0b6c5658b95101222625cbc851114a2c24405484f96760a9c3428b969013213c5848808972f2cec15382a9056e0ad40ee833110b2204c212c08305460a7c12b8259084a003259dc81f167621da4a9c73512a52cee0ee82db052a2b2c59d896d0fda2854243887496772cb443a84c508b61eec59d4b95890e131450a89c30d6d03b60768039015d2e4e241843883bb07744414b918a2615fc29c4b3d81de2df24a9c03505ce1e6610581c283bb077443b471384860c2c50a869d079a254c24d80cd01a20b94134875f0ee5126e24d86f90f311bd63f486fd168507765298461052a0b6c5658b3d0dea07741538afb09ef1a1441641dd84860c2c5ad84f70d6e1fd43f9875f0fca1cd45218269142a0b9417181dd023600d4249870d0df21d4c3988b91015d13de5ad82430616132c26484f70fd21f8c3af876f12be09a417282e30d6a00d438946f585b62b2c37a82a7056e1a1443f46f590e61184121830b16b61bd45a7c2430616285424184f7169e1ada5adc24306162d6a37ac7e90fc61d7c3b7895f14862ca413482e505c61ad435b8139006a083426586f4972300840e144f789ee28525adca9b0fd21f8c3af876f16b5015654d88db00a92e3e26484cb04860c2c5c787e90fc61d7c3b7895f04d20b9417186b5009e1c4a5c7c4c90996090c1858a150d3a124c4a988f50e1a237c3dc8b8f0d6a1fd43f9875f0e6a2df41724b8f84860c2c106861505c6179c3b9875f0f75254e1218952960f2c1c02d4b8d823607740e14b838a421552385c70b17061c94000805a968f2d1c1364b8b827a09b25c4c083053e111c12b8259086e0d940064b3d967a2cb25c3c13903852e16041809e97071cb446f4b81887222325bfc383086d2df61218b2904d21be401a8731015d2dee029826c96ef090c1858b7913221fd43f9875f0fca1cd402c8b29142a0b9424b8b770e561c125bcc24306161c2c388873116f2285434e849709321c144a9cb2903c2254c3ad4b7984861fa43f1875f0ede0b945bbc24300b209a402980ae96eb070c1734b739082183441f43778d521a9c303876484971e7c38c853904960dda3cfc5170a2a1bb214ac29510ed1bee37d879f09a12dc639480f505192dbe290855093e705ac4f986b496db1da43f9828d14021ada14ac44d05292dae12b82590019))) (q (ReplayFast.packedGroup 6 0x1a4c30986b30fee1f14206864e81932c9c343408f866a0cdc18586930486023c3f487e30ebe1dbc399895f128e09a459486b30272184c46f874d03860b9c064803511ea1cb4376848d01560a52047c69306161a742ef8a1516b60ccc19a8243023e2c3437c87090e1a184c392873d0ea61acc3fa87f30fee1d143af8735128e09a4086813912a6122c378805b084e0ebc33b83630a320fdc0b886450c8e023c0d2411f866a0cdc3498243152603343b0875b0dfe1dbc4af82e70d66184c3218641124204e408f819e832b00f458c8195087d179e26784cd06161a4c1218a1516b6118c246848f05ca23d438e88df0ff62e5a1bec04d176d0836185869304861dbc4af82e5172e26440788b78833b19240ce864c832b065443f830b0d26090c15b87c70faa1f4c3f2875d0e6a257c50a869d16b6099c5cb8a930bbe04e410682e30bce1ad2106ca9304860c2c3498705021a1d2c2318b74832b22f415b830b0d26090c27a86ef032a1d6c4b6876f12be1fb417182e50d6a285410680f108c62ddc3894195917a1bbc15b830b0986090c134804d06fa222c212881116760adc185824304ce065418582b7048609a402984250d261ad44c88a2f142a1fa43b58b70945f0adc4eac243061610c4134437d856e0df2377c3330986117c377443f887e00f24e4ca930fbb0f3427dc70d09f510fe3498b5510fa10fc43f87c70fa6257c35b86b30c262ca418586930f8e1f543f28a150d3a2a4c2ef8b0c8ec7126424b8b0c8deb12342478b0c8d5b1f8c3998466887f0c2c349824305b61d6c4b6876f12be1fb43ee86b70d66285434e8b5b0f8e182c30985d90bbe27542908b0d019a2bfa054c0ad0152016a0cac7f50ed61bf457a81950cf90df621c84830dea285201ec03d103d024e36c84b1087e01e6287850907fa0f6420e403d945e2c6459b888110fa1b64261869304860b6c5e589c900f21d843ad87630f5a1ccc4af8b9710ea28c426684cf10f2237c09f85910f06024c439842106fa092c38c8003007a02b428983b100ee21ec23684490736120c28286a50bee1072049c6d90962177422286ad01261422518c6d912a20b6c2618bcb139201e43ad895f0d2621ec3068a6916122c2c356872788aa21ca356c6d9096217742228509007e037403840798db221d426684cf0d5a28c4439842104861a4c43c813f0b222e6c135872711be213c02b805300f22e5c58587f5147a212a518c24310f228c42ee46ad8db21ab443989510d2621ec3068bb516162b6c4258b1d14d12ed61218bb48d5b090c36c86ad0d012f2e25085090d4a1aa406f8201064d2f26284850d07b60fec20e4bc7887210ec2578bc386ca0e22512c69311be213c5124bb7893a10e259bca2f1632220436c869305b62cdc43c813f176e2c2c56c884b0fea0aa43af8a43060a2a8425b86a8976f21f459b8879027e1b64349824305b60ad45db87f50ebe290c135830500ae2cfc4394bb7856a164409f86d90d66003c5db887300ae0dec13587610f5a1bfc5a88643034d2ede2588b3f0d4a298447480df1767142428783fd08392cde36c853117661a4c59b868097671b642988bb30fea1d7c12186810d0a0a9c58586ad10e62ed62128305129d1ab625886ac97671a4c3598b130d012ec62578388945f28bc40f4bad89be136c0174a2f963222045aa8a2e973704fc1218b2900b209ac47a805306fa1e7c38bc7ad0e2d2e5e349833512ff185435a46058c0a25fa5c2c0dd0a1d2dee229888a8bbb12c421c403d8842090c02980ad00790df61be85dd16a128be5bd887d170a21fc26182430f8e1f4c3b38b8b145e20125c7c45310e528be59a8a2f10952e2e2618b96970b117c43f4b7b96aa1a4c16d887d10fe1f1c22f87d3100a257c35b86b315b20cc4305860d10f62dec041839916d60a940c1844509be2d925bdc5270aea15bc0c181810b7a17c42e8878d03b2155400e81f311b22c5c2588386944b18541158a2496d32d6c5af87050926177c34d4b5f892a0c3c34f4b5b861a17862f0869c96332c6441b4a25944a1ad25a7c16b15e92d3628d81650abd2cf621b8b2d86ce2c7e1e98388963301544414ad7894e10da541c04d087928ee10281a493db1164454405580aa21da4b9c121038523fe09f8b7b0f3d043638687530616090c08647f986161a4c3ad896d12be1fb43598a150d3a184c24b84990bc22c323ebc521087210dc33d806104ae1f8202ac81f00aa2c123dec3870aa91ee646d8a14884b0ad43de41dd91b609a2086c947167a2da202ac10d06161a5c59686930486077421586e3084a130c26284cb0f7201543eb8b5b169e1fa43f1875f0ede09a458c82e48faf0aa45c340558d26090c15a8055098a2e3a3dccadb10ea2cd42218445100a2ecc04382b5090612a450a80710fd210ec3af83650f76251c0068879026e14942d6893c884b0c2c349824308b6109435b87f50fe61d7c3f28a1509062d3c21c82a7009a09b409f86870b5a21e2212c30b0d26090c19b833515b6201416386870aee16b42d3887910f604fc28983930e2210943f487ab0ebe14e447f826c8727185c1c98a3b134d1e8600080351716070a377cb3b1021179e30a81c30e1a1d4a27dc7b90bcd10961858a1515361a7424985e50e09103e2d18686821b207c0868b0486130b1c343410d881e04344404191856a) (q (ReplayFast.packedGroup 6 0x1cb62f18b5107921a6a390c49d0879178618885e08e3b125c34d47178df21dec18a47138d1e2da2385c693066e2a52380c61309921aca377c339152e1ad2358c1d50ba119362ca813f124619f2323c10b020a0bfa28bc5150a2e1ba2322c2cf0d09190e4f0802b07391906051809f01f6045a2f3c7190fc5164608b80f901fe11ea28ec40308fd03fe07f8116887f17d42f9801e885f01b4140442386460c9400f44118d4e1a941918325128510361f0801e87ef02dc23f43ed85fa07cc181433f848215e428989fb02d61e9c4a287670abe0a3c14580f3067d0fa6324895b0cf90f3e0a98550878f1eac3af85370ce6099a1e2cbb7093a2e7423d879d08fd024e25886a50d520804049801f07ba0ebe282850f01fe0452049c0df01c6024a1d6c34505f50ea61bd84210e2e14d21d3c153074717d42f9827f0506038c00f43638a4e2d121b0c3110bca1a72183c517048a1dd2125c5db0a2615e4306824b0aba26fc3da87c3074e1922170c2c10539092e30685790a261a2c2ed824b0d661fd43fb87ab0f8a2ad429a424b8c1a15e42ed824b07461922125c60d0af2144c34585db0f861f043df87ab0fca257c49f85350d361a7435a81e906f2034c12588f504110a562418436849718342bc85db041e08144d087b10c9508b627786390d910836080808a84130fc40d0c0f711bd06760bd82c50375066e21c843b01ce26220ccc67915b9065e26689a6832b18742b840c981920c2c054863f0d262d5443f870116861f543f2875d142a1a7459489c88323111422384071365043620489b2819302a458c80f111020644064810d060a1b74121899715b621ec5858681056a16b443c878b0bb21a92064c0c903231b74121899715b621ec5858681056a015c2d68879027e0dec135896517210326064887282430e14510410d896221ca078c0a91632043443f80f111020adc182870110f21b6c12182b70d260b6c2fd81210942039c43a8327084207cc0fe8b5710f6162433e87d50eea14445ac85d50ba210141b389da824317ec36d86a481e30adc078870102422202078c8810d2618fc1998335060e048415b8243027e165433e87d50fb61f4c3d4875d0dfe09ac029842f04961dd439d87570a2e144c078412190f21b6c2fd86a6821b043443f411f807e01c208ec45f102904360548b19021a21cc15b870101522c6444086db09621a942fd8878821b0c1443980c9110103c60b88231033d032636d8b3e8153000c40f40598ea209a2028cb3508ae1ff201ec4d31669008e08e8140800700f458c8195000621f4028802305520ad42618b868047016418586930486008c054805901e21d6c06440f1942a122c10640c980b2275450a40238d26008c01284cd16ed023e09b8a1680b30c2c349824309ea016404780a98fd21f8c3af876f12be251c59482e305ca2e5c09c80f11241023e34985e70e25016634984cd1322270c3894051800621f40288059056a2e2a02cc6b1066a1a4c3e6808f0fd21fac3f1875f0f8a1dbc4af8059128e2ca405481990bbe2c34266810c81531a4c1f684111619023e2618a150906122c43c8adb10ea14845d0405190fa000c04786b106161a4c12180a9027e16442ed869d14ea1fa43f587e3045a1eac3af87c512be14dc5a8826d033a0fb41e2884f11ea01443cf40a9856a1ac4261880501521f8c4af8bc4815321cc50a848310f21f5c56d408f80061ac443e84c306161a4c12184f510e602a43f487eb0fc61d7c3e2895f128e09a409c804d176e023c43a84cd109e2f140c885df009e1bb41d684270cee0d8420883ce811f2ca44a386b11526023c2ef83c7033102a643984c306161a4c27a8a150d3a2d6c24185df011e031c21c8445007e2e54038408f89361334586400386161a4c121887d011e1adc3fa87f30ebe1ed43f28735142a1a745ad82e305ca17642ef85db019a1be438688f50e0a02a439887530192122c08f81210386108c0108615041219dc05780030a3a16142b183a3144904863af8139024209b42168676823f008c01287a1015d032606687050f6a1a4c12184f50192126c2c2860d169a065a054c75f04860c2c1348947027204dc06687450d261be438687250ea6070c010822b04122df42458465015219dc288811f0aee003c0d2411f8aa221e2047c87d023e066c34987e312be1acc309824306161fa43af87ab066a0cdc46f808f027e16442ed88ff0a6d023e08f86930fc6257c359860d0192023a0cdc6930fc6257c35986130c1a023c15a833506660cdc18580c90bb61fa43d58591027e14dc28a867116a21d7c121826d0fc61ccc3b787eb0f8a237c0cd87210f060b8405483c9175d066e3d58591027e14dc28b8b510ebe090c136874511be1c543cf873d00a205c4385822d0ca20ea40d0411f811e0a9c19a830b0d26090c50a869d16b6177c2ed811f091e1bd438687050c261d4c3598aa701921fd43f987b50e6a2d340e182e7032f02b423286e90a3219da08fc69306161a742ed85df16b628540478335066e047c24c87630ff21be438687310ea61a4c30986b30fee1f143f987350fea1ed41538243154e03245a681c305ce02bc029826d0326065c2b183e90c9d047e1538693048613d424d80d1019a2a9c064860d0d661fd43f9875f0f6a1cd41368b4d05ce047c49040c9854e032208fc1970336) (ReplayFast.packedGroup 6 0x321e12682bd18e93216017834b17e21b22609c24d057a304a641c01f070a10da640c01b01ba10742834c7f8a5614a40064a5d94ba01cc00c815898fb312c21c4c7b83060d2c14e4c798c7218ec0174c7795de112a1a2c3450d9131d60bd82a0881b10e421b80e3081923f623d8479016e23f254fc31f153d31ce162868698e30af41268b2898df2014159884a8c031fbc3008c6d8d4e1a9425c84228b37166c1f44bb58be6168c5888571188204b42eb4b978d521a94300c60108451bd634a87d50fa61f944af8b97176a1bd430984cd0d651bd619b8b5b0d2a1bd43888ab4976b1f4c4af8b970faa1f945ad86950d6e2644267871111be2ed455a41d383a600ba635c6050d5531a628386610a11319e18081030185319620b850693fb09fc4fe828493271b6c4c94c638c423186311802e91e323c42e785d504421884017495788c21f444ab4c5f98be209c2c488aa98bf15ec2ca882898bb22c42ca882e98b707b438b49c986020bec08189c898b3144c2bd853498af12a4252801e98ab01b4070843898a707f40ae4c5185862caa627c1ff050930260a983cf0aa62a961f08b2887b7142428683db083929c610081ff050d254e47485d0928b0a842b98c090ae11e9e53886488e9310142b0c48112b211e429cc0db18350fce2228317807e022a0f2c10b154903ce154816b0afe144c09f85390f4e1ebc4a287670e9225b45e8856105160a3c4a9819f04ce09ac1f980f303ca033c3888316989b08940c24c4b895e12cc00f4c49894a11fa44dc89b118e1a3444e489b8d161a4444d41d98baa173c11081d8988f173c2e9852f188b087c0ec4325864a1a92621c16b0b161582620c40106d60f0261fc5ab0ae130f604382a49877096c0064c398c761b2260dc1011835197e284865f0a0d30de06e8114986b16842b84c33891628fa618c0b7060130be042800c985b041c0254c2b87f213da614c7f311c90a4619982490521309e20e850494131a2c5044c25963220d2611c24b108126fe0f7823a8afb0dec2be461b830615c21f7c95f0e661adc359846704260fbc30d457d8afa26fa610c835049220ca2f3c5e70d35218e431881a983f041c1a74c1d8032130260dc045018130663628c090d81305e44488a108a2203a60ac32b090211e406d83df0981304e0bb829c9823038c1974c0b8696302a607c4ef181b18d43604c0b8c6e1b0a604c10712712fc6112802e91db022422240f184c203c2064c2610191000e0c7800281531abc054405584c201521c0c52d07011f6612c87d881e31abc07840c9831e0322001c6af000502a613080a887671a3c47640558d5e01521c0c3b30701193615b864c8f9f0da43e747f18cf21fc257bc2db15ed29a63498a6896bf1a3c5af41218bfa04825adc68f16b52b7e2058ade95d3167c5744bcf8d1e2fc253ac62914e9065e348819695cb14ac5724ad58d262b52535c69314d52cee2978b3a92b718bc4ad43ad84aa0eb24b9c1e112e52dc62008bce8a87150c5b849d5824e2752106c0450419301e1998af4980b001c0a68a5c9807096c33d4c01809e09aa5e2cadd17892ffe1268083057e0a825fec00700e125e62d689788e7b1a3c185873c97f70b343434bf98b622fb25fbc4c9134d2fd60368bf385920a0a5f8c30b0d392fbe21c803f08892fb6167868697d709544dc4be9825e06125f3c12702b12f960eb85d097c705cc14e4be1800e01d219fc5db067d2f7e120828e97bb1b2c3404bdb8c322b0c1078bd097b31ea429a4741851e1d040d14bd7801201c25eaca0b0d692f4e2488a3e97a3144c2af42e1849a0b825e7c36b07392f362f586a4979716cc4b34bc58c2a193a5dac48f091a23d23e7c3830f9d2ebe24c869e8367153c2aa81b30b752e8630a833915852e6e30c8ac287d70fac1fa8648972b0efc23c48d38b4a234a5c5c36d07392e1e05f83008f5b176c3d6853496fb13cc2224b7986d20e32488c58312212dde05f847e8f5b1eb43f5869a96eb0da41c44b7186d2285a5b4c06d08710e062f983810b9e10241b84a2f8b4a28ba53dc31d14f52c7e46c8b1e96ab0a843d0829e968b03944ec8b43801201ca59dc1d70ba92ca6141827f01c62ca259bc24f04fe0c6e18c831b003d2ca6100801e963b0d1c31b86c895ff075417d82270ba12b76102897e956b1a6c34f85df061e1c12553c3e301ce007a16ec42705b910be127842e93272a5425b84b513262a5e18f86a6952b1aa4352832113250c9647483250d5129d62d4817982f215c2532c109011528f61288a3184a60032517c5a90c11147628e847a944b039c06d82fe867f0aa419f4a1787c20e224edc3d3078127560f881d89393036c06149a1855a09044cbca650cf906861f581a092cb0a0414282cb02b1256e293857492a705a4108855e928704ec122826a927f022414f4683858a1a0a491c5b312911ee63dc89469243149c31986b091ff18bc361484f8b52267a3fdc6d90d011fe627484448fdb133c35b47d781120a9228ac3750a2a14e20cec5ab03391f0e28c87c18a361bc23dfc4790f63102c2e747a18446061a3cfc68f0d391e76245868d0d3d1e0e30f86e68ef7026c07f84448ec7075418147618e6e05022aec3f10ab91d4611383568e9b07541a383028e8b16cc168473d83ba1a7239dc1850ae90a361f7846e81eb0cec14680f50d6d)))) (q (q (ReplayFast.packedGroup 6 0x33ce4738cf30d560d4423d8cab01b2306c6ba4d7d80220b540db41e78c9e079c324479985ce1e641724d518d1e3542679ccf309da11ec1a88101195600ac6bac39d12b133ce6ba8d7d09ae33cc23d4d5f805e02d46af801e9afb35f41a886e709ce1b126bec61f06a2284a6bdc0b5001935e66828d779ad600ba6bac4e71a0a11e202cc0590cf935ce5968d3a9ae314bc6a64d6f89a611e26aec4d91ab911f606081d3081611f26b6cd6b076e352c2e881c91a8d35ae2e782210ba935a643388e510a5350631b8af28657350419585b49acf21bc53488c69acb00a431e80ba9ac700a431e4d6190d628544204d5f8c6e07242e8438d8bb62f3a195cab30a4e0cac59683891a1e173c6248633020a00ba195c5271566274c1c6832b003a17545d481d303b1357623e850701f203026adc14f04fd3566429824b10ad355e125887c9aab09446654d5383e60a126a8c30b05cd353e2238d4d807e00326a5c52f03a617426a0cb671a81352629781cd0ba935066a08d3107a60e2c610cd3b087102ee05880bb1842007a6a3c01f1a8b01940064d43888e19ec04388ee9a7711e469d847e9a832cb42dc861d13e130865ae800c949b29346104d3f8666213269ec13f103534ee0828cd288a322944098451111934e622c88649a6f21bc199885a9a1f2cb41c483df08f1342e09f884486a30d446878d0a82b7093c0ad4d0f86d20d9c2ea8cd711b20bdc240810b1a1d34d642982ad107934ce0e785d49a6316bc1c44d0b86a2342c29f8d2f920a19ea696c20d0891056e12d815a9a5719e42978d0c9a23139c2214adf849e344255cccd7039e17442ea83bd0c791afe083802e86b31d9418f837686a32ae41a8853f19ae1afc56f8d2906a60d62694cb6b0cf52b7e0058b1f15be2aee085802e8d7f0d4429f8ab9157611c435f85ce9a4f0ac44044abb86a214fc66b8ab90cf62c7c4ec8c57088a041c0238abb00192c7e00483bf163d3496251801e9a4711644534d2181ca039c1424d1f857a33ea68ec1350019346e4308891015220e268cc2bf19f52aee0e6802f0a5e2aea68bc30b106d3436025800c91d721bc42d88b9118623ac4174b4f8ed61bf433e886d105a22dc5a7885886a32ae41ef8bc3088e34345ba8350992b089c64a4d158dc61dda689cbc3088534362738ab91a1600241b38b1e9a172ae45b3c3df07110d4633d829706a12c7e24080db0206030255ccab9163e343429f8cd716ce0e0c6728d0b1a120032685c47b05ea26e25b3cd0b02162c7c686853f19ae34145b34d1186360a12686cb1f1a1634346728b2d16cf2d9c687c40b005d343658f8227165a2d9a685cb1f1572311e5ca891a96cf174c17b847e963f2c7c672853f19ae0d545b38ce509ce311a5b3cb1f0a7e335c685810b16cd342e58f853f15722e545bccd051a1a0e1a58fcab916f233946238b1f19ca2d9a66acb7503b1311e678847a963f089c58f8d0a96f30cac66a8d0b005e11e456f840b16f200746234d0d803a0762685c22715e6311a684c02f08062dda4ffc25313fd341e6668d009a0b0f4c1b383869a0721a4306886a9a0321b446280a9108533fe43788c70152211267ecb1910e10d3e016834e99f709341414cf990ba0ab44234cf788b2227a67ac445088600bc0438395001933ce6698bb699e3334c21c473b8b561cea677c8cd10fd33b606c8c1a99a701046694ceb911e113c4534ce9803600741964ce78f5614d20a4c1490405338612d8cca95732ae46728ce1005d3396085810308f5338e371868499c314bc66b41d183a204d266fc349005d3376637867c99b71b7c2824cd995961a4c4374cd7844e087c2e84cb7996e224266ac10b020611f2669c0d70181334658c886e936f090c4db4ccf813e028406e8074999b2be433e4cb999722242079c24101e50cfe41888b31176211c19f885c9573147455c840108ee110a665c52b0cf533262928c02998f21cc22b8804998b0f641c34cc3816e038c1804c31863630c2660c22306ad32fe2548438997b22e424588969977028c546801292bb15ec5e8895d0cf932e622788a8996f113c26988a8996b147c2238445080e2e2a659c3230c061a9a1beccb1118a0ab431f83050dca166433e87d50eba0df41344cb1894e17c43524caf8cd6199410a81ef0b5e08ea656c5af181132ae31786c8995328f433d4c9b8cf20a0a64cc51f0ade15d42d281849913147c2d28c79828e24ea63bc8cf00da10e41ef8a63084630f60a7828695db02040174ae5919e2132528c51f0b4a15c235dc0d901891ae627786bb0d7a1ae457684f109de29440c18ae50cf2095c64c4ae583060a9464d844115c9294612c802f030630f235dc6bb09de13c43178a510d851aee63b86bb195131de6498c7706960d345b24c7799260964364856d18791aee35d86c918f2299c64e844a8d770d2c1a686bb19122d94006852918ee0a6c2ba4ca98d8a1b041a68c7912721122653c43b0fbe01c2652caef194705dc1514ca189fe10da64fcc4b087232040384c77805e0e5463b4c9d8732003263cc08918f1326e3eb8c3d18f231fc64ccc9700191f5e1a687d691a7147c4694c97873215d264ac2190cd524ce205810b1265324e043844a992318cc318802e8e6f1cdc3844c8f89e202242b6844a991b0efc0ec4c8b849a0af45364c89830214ac0178639156d) (q (ReplayFast.packedGroup 6 0x3076388875504611c3e24e8436827304e412281650e1d072e00e8c1c838f120405f81cb038e00341ca83509b5b07f417f48ef8a4614940064351805e02f4240409d91de0f7c04e8bc306a2110a04ec53f1b5a0e0c697809c9b5b0d4447783df1b660e1a1c7cdad11de0f7c6da838e9b6f2b6c4414885882a22126dac54b0a7e36b41a888ef07be1ef46d9c365088536c6410816b109935de56f824f03e235da6d7c61f11b1274e699847513a6240c1f64dad91de0d441ef8d1311de315c1a8853f070602746c38d329b57168c1c74da983e617526caca2d11092cee110821d0ae90da6229888886a30d441b488ef08e235ac6d349d384b6072c181435191de0d4404e8b3b120611cc1818d95039e315c4e94da789ca3686274802e9b1b1364017415b85de056c1014a8f88a62a3a483c6ab06fe241a477c8ef06ce0da43df4d7786360bea114c177045134c64258d1d8562207a495c1851b311efe5d487bf1aed246e038843891df0274477891b123211e423d88fd125602f40fe83bd001a14bc6c6491b86a2027459d8d09165a0d4404e8b3b120626e2477c09d06a229f4477891a96a718f42d18b2c91df139c4774a1185f21752477c351013a29f45a98d1d06a2027453e88ef0a7e168c6d48a109a3b0d4404e8a7d11de16b404e8b53965a3422478cba9005d23be6d088f10b6a0d4404e88ef16a62cee59d84771b2d28e633c847714712d4e5a98d3107a634265bb800c94fb096c53e4b539b4223c42dc42f185e211dc6cb89030606073c0ea801f01c6003468e8d089503164423b890505f923c62a5853f11de02741a88b531b4e23c412d81d7150204d2478c8f11b5311dc48182fc91e32ddc5d488f09b4f14fc3df88ef1b4202741a884e70b2211dc6cb8d9c96a714fc477809d06a20bc41e984771a0a365c48182f108ee0c0c0e78b53003d0bc623f82f10ba936966a5800c9b2f096c6cb4d1d8212012a477c09d06a211e423d88fd077a073c477890505f523be0e780bd123224ac0fe88ef1a39368e30f86c89b4302741a88ab31242368412d81d7005e02f41814da18a4e367404e4d9f863e1aaa6cec00d1b37097433d4d99880e102c2ba41d184b614ac0e8817f005d342e685882e9b2f075c1814d958a7e19ea6c9c38515bd359e017817d03a12b9e5ed88dc83a307440174a87967600322c8c5cf1ad618f2194cb2d18410276194809d1acd0a760c1829c871735345aa432987160276573809d0a6214fc2d88013150e0ca42538cb10d560e1433d867f0db2108c21c80e30086007c2c8800d00e2028412b8b5d00ee220c305885f14d21fd43b5884b05222c9c6b2c16b103d2a1e04e853f15ce0ca45438ca91ac935e60548841107e20643ff883302d61834157833313ea23926b2c5ad093a16c441b8cfd0152217a543c329070a02742d185ad0a7e2b9c3df839d1a5210e46b28a87088e19ec37189e11a2302543424a119ad61efc5084ae7813a2b9c2d18b2d071234441c54d67965a0e24688c3df184133ee094867a93b309341608cfb0cf604ac3d143298a7e2764682854b0f7a006c194867a86570a1413f82cd00e50ca623f8ba900910276194809d094e276204ec87f1a220cac04e83290a7e16842d284830aee32a46bc4d1186a2027468885671425027657383290656152c2bb8d670b5e276421a887f093a12a42418d931632027443787d50fca33ca6c9c483147a0a141418305054e19f43ea87e511023646565869e9acf359c43f4d8b88e2361e5b884429acf2b9c19484830656152c29f857713b216ec254843518ae12746b3809d0faa1f946798880813b19f456282a719de020c59a80ff0139359e68f888319b228f41428bf303e6337437e87e90fea17444f4860b1acd35e657d867d0faa1f9467f8cf395962de2573c35115cd2de61be869e95cf3444509840907390df668b885e86532b9c19585a50b4233cc19486a50a7e1b943558b79070a108c1be8d5d90be33b6054883686fb21c4460884704860df4694885c96f32acc682838716f235e400d83d9000e3572573c32b19e60ca435286ab0a7e2b9c2d787bf073a33b26c2c69316452b9e35286ab0a9614fc2dd8655159a174468281f315ce038c5a44ced99da1b926c1c29d012a0a926b6c4451a0f101c1ce4cdb986e1422630c045001911f658c88648653336c195853f08fa31841944cdb865614fc19485a10f7e0e746c18101088d31863df8c61087235b401745cb839200ba285c4d908f602ec07c86550cae142a23ec32b065214fc6828b790b9e17543108ba903a50ca62bb832b0a7e152c67983291b1611f42d28ab31b0e0e1420e85cb1a0e33fc3e9895f1b22336c2618d849b232c6442f45cb947a27f223eccf31b160ca4195854b0a7e16ec23e83850f7e35941ce85cb147a364402384469b23097c0178133025e352c10d82031afa007c6bfc06b0871172e6bf802f087235ac0328d6d003e172c10d82029b1f01ac63e47bf877a1efa6c6c1d31a39362e195853f1a511ec61de87b09b13093415e827e9b0f34145d48d7888fb34141c38b790b9e17546b5801b000e11f4015863c99db134c6764329865614fc65483289b0b2b2c56c888299db11ec67684489acb00ac6b28d8389d211ea6c0c3bd09aa11e26bfcd1d03a6003268ec5d117e23472679c4e719e535d617180ef015d) (ReplayFast.packedGroup 6 0x80a519c52f04b629ba4fcc25d1b85274e05f800c932f00f42dc498398ae23f20a4c1cd0291247e037843891d7108c355484980820a12108c889089e2282102c21115860814107819e8f2b14b43ca482d82d218645e84819879a14d21f2c5ed076e127c1f248098fca1ea42f18c59079228fa403c4a10db62f32400c3b707c91f761898bae8f9315dc1b989f9071d17ee0f88be6892f03e406a811486ef349428242f198e233a46c4403d9106274c01e85f10a42155424b82f106ee051c0a881d90eca2c5c35286e5076e007c06c876513050dde4e9803d0be214842aa849705e217c41bb8d5d03fa17c4290814d08460edc0ec449995ae2a3a1bbc6ab06ee128437242f1807a17c41784497807a274c2fd82f1092e14842aa8155029a1d940ec8b17076e108a24bc03d13a617ec290855517061a941bb81fd0ec900f601e888287d3126424b87048367120406d843e807b21fc0d983e900791dce043800c874f054c29083a70aa901ee03d800c8e8309342aa82830a4614941c543e98a4228da1d1c549074503c60348286807b06cc1f4803d13a615dc2dd81530a422d642aa843f0ee6109407882b388a6223a078c15316b214842aa843f0ee617643e4867d01e20a9c15987410fe61f945458305050e01a422988068f931f4c4af8741962a29a2212c45310c103c655c80f08563134c06441b3836600f41f489d30a42032433d84d304ae09640068a8f1b921f7c21f420981b612020d9c03d07d2274c2bb81b3149a148466c806315b61f4c4af86b516e62d2c3ea87e50dfa0c2c5e785d9041106ce1f48a4d109200f42bb83e9106a0ab433e87d50eba3364434886b0c1a258426185bb0a42274c0d98861056215545ac85f318ae1ec41f5c8c908790ac609b815104d6315c54141b387d221a401e886b0c1a33642bb8835055a19f43e9895f0ece03d44378ba10fb61f143ea87e512c211840d985d907d62f4c37d41b3807a15dc156867d0faa1d742dd852107d2274c6e481b30aaa04dc0a381b504d627dc006804d100601f404f40c988862cd42228b71158a11e424084a31835018e33e845908a6018c21b849d016b20ec156885080c720e4156884c807b0fa44e985770b5e14842f4803d10e220c40648555026e05540a681d9076e0efc00f8a3d001a02d4031804b146e01dc46288bb10ba09240b582b100fa1d0400788168193231c43885af0bd214844e9884704860c2c2aa88c51062211c15b8577026e265a01ec5e90a4216bc1f489d30aee00f42aa813702aa05340ec83b7077e007c064882d10da003412980b500c6012c51b8077116e2164124816b00fa204c00782af0e8103264e9803d0bd214842aa815507d205342d78a370aee07641db801f0ee60324229882081930324158884a819307641db801f077e04dc0648adb08491dce0378dc48e4302d423d442583b20edc00f83bf19b22d3c3fa86b7098635ec6de847a81e3117c40040c990d220740068849150e094c05a806302d619f402587db0dfe01f40d1800f100500f61f48cd90bd216bc4e9857701e2230c4368b19108621b4121830b105a148406482090ebe00f43b942b581a21f7201ec03d10260ad42128269111a01343904773905a21641548b4e84131dcc3fa82e30d6a070451940f187d217a429086210b5e274c2bb80f0823b0c2c12182e281e30824437882f108a334407882b711d600f408e42098412336429087c91632134c01e88191012182c2e783bf16e2324c22580891b49206640c87fd0616090c15c805908ae01345db88209013247c33e87d312be202435a491f856e0aec3ff48098192117c3ff47c99a7200f422f88028abf05a451d420999b233343e9895f0abe0824434455f8a42157c35a88e5103603244194209949a2be466687d50eba1f4c3b387db0f6e148440e8835109205ac404828f067208242afc60b0f9108264b0855f169a158c10485190dda00cc48f826a9573114c5724a87903a0ac442449d38a8e0e3a1f4c2f10a7a15242f9843f13a628d41f449d3816e093c18d8d21155a0c021f4c2f10bea274c2a3887f0aee176467783e9150e23f421b8cb6950f176467783e90cfa1f4c4af88bf098623f245fcb230d1622021f4c4831a4a220c33e87d50fca28fc45c88bf114e183420a83e893a717a417847b198ae11ea1acc2f507721202178c09d05e214842aa87b106b22e0c6e489d30eca2c5c190801f076e2ddc54349d38a4207f455c89d3162d2e0e29085af0caa1e342e8435986b21a9255dc343068200ba540c25d170d1ec64d681550ec90bc62908dc117061ec41788cd715750bc63d88591077e11c41db82f115012e0e04e8dc1170614846e48dbb150e372c1db83bd03ae052c2e888fd003e18f466b8a249b77097405f8dc31232120455c8cd7076e0ef400f8dbb005d372e04e800d1b930efc1b885cf1b8f10242c849c7938e1ad26e2cc570879370e05f891907da0bf42408c571a4a039c1ea84c09b5b1e346d681569b83370427485210d6218840174dc18b5e027450f8dc09b77041c6dd4dc18a421884358802f0aaa02f4290878d11e617546e083b711fa1e346e08157003e096c07383009b8307f40a58903060136fe47e8dbd98ae34945474dbb81ca012a6dccd2511f91ac631186b09a4b127c6924621877a18842e74db582aa2b7a6d9c3ed18ad))) (q (q (ReplayFast.packedGroup 6 0x158239ec2430e792c865928b209aff12a46bf44258032109232ac6370ca904e628d81389aa3090c6a84b1f963e2e524dbc68f136d1036100840c93cf14ac4f34d9183062d92571c52f15c5361e2698ccc8c0f14943034d8184c233ba5a2c4351689048628f812099b31abc66c49db86ce276a553c201154d2dbe2f88b6e8c4317a43104d7d806a1e626b1c5210be2153c6afccf10aa10ffe33783ff083534fe22285210bd219ec2a88047025200322c5c58b0b0620aa69dc1531b1134e62a785511a0a2eea68fc2cf0d11345e0a6893a99e3341466fcd6b13aa1752668c34f0d910466291854e81d303a407e8118999b111422186d3183132de3698680992b03ec08a42ab85562012311c623110d323602080d700e531c622a880498d3162c4134c31810e2d52616c83d015222ca567c2a90f99291e456860d11651d060158d628a830f8c304453d8a4a2b3a098c251148e19ec098884887f3150429e874087a314141fc83d1083930161288c0497e70b34034811319752f9e511800c97c735343d14bd383ee07e414247a78f4e1a6a5d7c125001914e629c8444970f0b04568824d13b219ec5aa852d1a992e0e3f48a8a96ef00240454b739a7e218229cc44316e211e429c8480969f1ed42b146078c0e052c2aa481982aa15521e4c1531a3d0d3e015834e87730d2c36440c1805600241dc80c1090106ce1e48818821f0efc5ca81b3021d2d366a58d5f00192d2e1de87928cb72ab432d86c48e930ef43e5465b844e196c49c8749005d2c7607e810701412be643c869b15db176c43e4ae795da1112566c0d50a0d2ae61f1847887d70d241f546218a42188208ec68f02392a5e23d843d0206334a301c7650c062a5a104c3bd14e208244734835877a20d2538caa30c4100f601e887e90030cc4363479f856e1eea366c4731b6519866c384788cb7139c5274655868e28cc00640b59a2e1e7a01ec03d0c3e196c05a41db958a11ea05ac03d0c3e2ab401e84e715721984538809d007a187c05a8b9508f6200456640b5807a1b344408577007a076c36a8ab9090602d43ea87e508b21952566c0bb158b334c21e4ab9807a29c4273861f13062c740e785d31b460ef466f47bf8a5a0efc3df41db94e2076c55184a9123d076e538809d03b509ce1398ac88cb7196c556c4e70d8129c65388a8e950f01f40064a83801a01f42224a71807a1b5430f84d70d8128ee69d843c93d323a4256890b0d51268e40784571111265e0e78a8092bb12ac48486a6909307f40fc81b6889f228c227888a846b17e43c0823512a61754202863c907302dc556895c906b1e4c4c1480794e2315a031c1d7026900f6031803d0b691f262ef8493147d1c8629781348caf037406f82808c47222c125888e8bd700dc02d44f78cd613dc2e944c98722268a031c0631105126612d8300842b08543354471843e0bf2212caa30c462bca031c06310fd0e3e3b2847108e60ac618f81cf1a6619e4180406380c617ac04e880709310a5612b8be280c721fc212803d00c6195c67b4063884a0e3c03187f50fe61eac3f284590562229c45085130f92132414a8654856300f432b40638a160e3c66c80630561195e24e8d6f165a1c3a158c2b115b10e3e1c7850b88b221da1c7c425007a127421b838f165a0fdc55144c98f561f240ed4425971e21fa1f5c9f900190f9624985e3147d018e031887e841f2f4410786b486ef17bc51d42b38222334a0edc70f084903e62f2830d1515018e0318aa30bde197432d84c3007a03e462b87b108f2035c596843c81f3130c1bb8a8e80c7018c04e84c301f2315c3d88479076e0faa0a1c3610e09043e005852d191903e60318a8f013a130c1f28d25003e1c842618d25172a02741f2801f001a03e429786211a96043c63440c986f621ca031c143098600f40318cf705662b92031c1430986018c1598d2300c6027421b84c30286018c15981db19b215dc241850b016a1f543ed87d30fca1edc4af8d91147e178c32a84c90996032450a830f15ce20fa32ac865142a20ea064c83515f221a205ac67d0192116405a450b85660274212c8cf15890ace00e849d12de2e542858cf080c72a3c03181430032130c23d847918362dc422541cd88a620e207cc6550cae1412031c09d028615dc24180f9056607343f486fd0562018a0e6c48319e503e604e8143132e053c07c87e312be109466382b1157223943058b5d039a080e29683bf0f2507360068a3d00be2fca07cc99702863364159814f0472006426189e9039a080c29683bf03921884566848115c200bc32b80f90a1907360a7823919b2130c4f48203039a0724006884909020ef45b8802f010a1122424c2531091050e26181430bde36fa0a1c4c3007a050c5a58cf713060074543849d0a1624646c08a82969700f40a18ae588a6221a0a1c997171e2b940a18b2388b222820a1c4c3130628ec0e781430986260c51d8239039e0074543800d017e09746e18a81090207f41de86e1083619ac64a8c6315860d0c030818d1af92be654d8ae695cb130c543849d12de360448c80bd15072a0c0064adb86620c0a561c25d1b8630b40174a878a5a0efc31086b106a125761278c31003d050e297814304b62d7409a860b02c205cc677895c950714bc358802e87cb10641f24a3b863208e451d4a6f83ae003251dc1cf029e) (ReplayFast.packedGroup 6 0xbc025815b0c7200343318a41182912ae0ad804b094202fc4c2802e89430d1c61c447788ee00bc0ad852b009618e41cd856e88ef012c0ad8527001a0e5c47e8c39005d0e5e31c83970add0e3e02584d702b5012e0ad8527009508864ee802e82bf1a2c50586b28097057c0ad804b0b4e0d6411089dd1b4108860ad815f009613a42d3835911fa0e3c006802f044226aa1c7c5a706b200242504359880e102c2b7404b871e012a0e3c3e11b55012e0ad8ce102b628740e3815f06b2168c2558477005e02f4025800d077e2ea40e585cf013a159c3ca44ab82b60d642d181c702be363423bc9210c6607542eb8477077e24bc54044a1993a27a21acc3591435012e084810b009511d62ed887886b3134c0af42178436085c2b84221843a08842b841c782be056c0168d99080e102c2b785ab0cf628d45f4415f82b6149c0ad81c702be0ef43188b4b1a4a11e20e3c15b038e169c4a4815e85ef073c2f785d0838f0d640ad84750b46057c25081c71b720bdc2558919132e00bc5538920895712ac260c633005d12ae00683bf0f9511d60af84a102b6071c6dc82f711fa27e4255800d0bea0efc01786330f950bde3a68d9c82bf056c293815b02be169c4e782f708ea057c301825b02b6169c26088fc895b006c55e42f782b6057c2d382f70c4e19742b78481072e274a17bc15f0c0611d40ad85a711c5057e0af82f702b614ac294800d017e1204200802d005611d4649835686b3096c665815a85ef300c23a815f1b3619ec1ac800c82bf056c293815b14de168c2d582f7095a096c0ad8a1d098200bc0e8815f124129be2568a1b8dc61a02260ca1d14dd0bde50d815b0b4612b423a84c1017e0bdc0068b95039623ca260c15b0b4612b423a848108f60f541df81cb0982335c0728ac30019286e256847502b6238e47e80bd11c523f64f4899b127215c2471ca1d08f6120455f83d5077e130400680e504ba211e2388ac2895b056c29384751806366c33d82f508f612b450d800c88eb056c23a85a70c0627e463f89cf19c2180c0ad89f909562a8c00680b712e1198e1cb88e288eb056c47e866308ea072c559815b08ea23f433181cb095511d60ad84750cc520f61cd844288eb149c23a4663923231fc33d825b0cc51d9641e824110a512ae4238921005d11d625589090eca12b447481cf08e9286e4748a1a93d315cc5f8856e91fb056c28f8cc90cf60974331cc9d0885197620284010add15f62b884090ae5056e0ad8d8714a9125e36e866c838f007424f88fc82b7295426985390afa134c22284430dba1a04342866116e216b42d98d250902071c24b89e9012e143420b865d0cc62e2c0ad867a892f134c2218b7109021b7451a8db31716125c20b850c8afb2954269853908862dc424080bf0cc234940e384a11876188c1c88ba3001a371447985d70bb2182c6e88b03117615f44594dd1917215f44584c3b89a6110c3308b71094632c4692424b84962052540c471150230ea4d5c25d135531a630689f48b2f165c63488aa95170c1434586b713862a2a5eac68b17a932c629081cf087e1752611c6450b6e1a02406c68b138d092e407881104962032581cb0310f5279604b850690ab21746588854908f1d3405e89f91b2e00323a6c02900560d42250c6d9094227943a6890907ba14121f5c02b07d520fe41f8847108a308c41e4dcf803600643044dcd81060b1c1fb8b2a9b9716cc5f6447188e20c02337c66f0cca086c11d4dc586da110a6e1c05f00192d8e5b188769b832fb46df4ba384b62e8a6dfc59d10ed27a6221844516e227a26dec9a90a9d2bde411885e945b2bdc42f459d889a28b22c5c58b116a16744144dbb82a2155a4f4c20d0901057e0ff815e925f080449749d1810627421c7c38f13d21d321c7c38f0cf50fde4cd82a0871f096c12e800d077e0e3c47486a107ed0e3e3df838f143536ce59a8083146a13945c5844688eb11d469949f593ea1ad20eec1dd0d3d36961f5802e90730c7441c8997001920e63b289ad0bee20e2311c623111124be3048541125d368e00c8155127930262d882cb18112cde127831b166e0a040aa8069003d35662aa809d0aa111d623a82fe9aaf0b145464d2b89da25761a486c48e9b257435243eb86920faa32ac65504ba02fc3a643eb817a365c01484ed07d60d461df83508cab18dc0ea86550a5a347e1df85d68397072c2a046038dae180c54a404b84ba07941f68c11009532ce35b86b30662182c5194a6f805202f423d848107aa2afc260830101ca2b0c1df8a6e9963356442d46238c462242651c68f0d26231a581cd5710f106fe3498249160506ee0df81bb042e06325dfc521177d32161658a8c94b70b0c651466d8b66347a333c66d14b6199a4ccc6d713312ad65ad8ab49863022464240938db2024a29fc00718610fe629f83f8856317e41584c778a5a34aa592c2c918ed1036553840c955b32c4592499d8c5e2ab429388ff133a1b042788da2972f1b6c65984b5172d135e31786d30d82135c29384e10d86042c6d1c99b0aea00bc10f85d719ae0f5c62043ef8d220fba55ac68f156920e641c801e958702fc5614bb58a562ed2618c25918610fe628f83f896a710145a94c8181ca32025edc57b17b5000e1308002841313ac104482d8afe20b26bbc01d1aed359e12b8d669913002c644456189ce)) (q (ReplayFast.packedGroup 6 0xf841bf800d174602ea04ec6cb0db20db4223844300fa020400c88e9046a027456b4235803223a457584f308060ac411a436d803a2dc45e18749086e1a8448d8d491a660db4006491b803a2f0c21b86a116e208d612f8d49001904c62d58ab50cfe1b643658a13123610dc4fc8ad714c61a8c3508d5b0cf204c4222844715a62dc42e74131923610dc53185ab13f22ad433f86a31ab619e40a78d89002204c43ef86cb14262784014818d046a06da48dc5ab156a19fc2d8819114ba246c1268abd14c61a8c6ad4abd956a1b2c2d8867f0b5606440438089157a110c12686d9087201bc55f84231ab6007a55fc3e106fe02744d6800d09e60a540168a5e957b2f0c1b289b3001a12e41f0802d052a26b41aa491b8b5606442d88a5d010e2af42218bc3003612e448d4abd8b622cb455c85ab032229740448ab50cfe1b643658a1315a613cc0168abd087212e435088d907112af6043801100e2006c00c838916ea08f4005815d036e0a6433d4ab99692129c5d54ab58d021a1432285b10b560b2c54bc2c514df27e40c88a5d9482291601581091366110a520c317011610e400484b90711284e2d98a0b8dae1a024fcc43b194e00fc00484451a0e111a25ac6a90bf212d24eec6bd1949270e35386a5063e12d24d5caa718d9256633c837091e30ae41238c008b4b01bc1668c5501450b3e1678ab08acf14842f88d630b4a10242b3863d16e235aa2d2c5210b9e17441b58b711a0a16942aa8ca90f19239e56c89c319e5238e26e8ccc8afb25d460c844286530ca421b412f825e19e42be85710c66170447847f190da1cf4421471d8886111c27784f1008e003401786370fe1189631a862f073917be290843f0aaa05540a681d907aa007a0e5c89106f622ca01ec1cb1b0e00f443f43b98c6e0ee201ec03d171d0f3e2d283ce8577207c15d880489cf177c38e43978a3e32a20e5c03d09ce072c473815b071e32ac2f7839712b2238a2f7c8e709ce00f40ad8cab0c4a26ac1c781cb0bde238e60f84448bdf149c4ac83bd15662ae42f74397807a056c28f85a3072e15f4471893b16822eba471c03d071e238c0ad49d59a420caa4d5c03d11ce056c273862f1481265e64787d6930b17fc334496f815e046c17343e996b60fa455a47838d921e0c362465b8c22196a4b4c12d030925666558931869a00ba497c0af05cd196e0b78bd08c77093403f865a8b1f0f5c45e859311590f5e2cc858e8397139c01e88e702b60e3c61c863b043e24c45208527052e335c2eb85a303960f5c304844508f6006460d48e791ce229401e8bb89233147c61a48e7807a2a3a442c93d02a2007a32ac5270b5605e2310c49116f115862c38593115514e6160824d18f513ae442888a87d7161c2cc88b4810b00340428444852f00a40168cab0a4e23f2114cc5f0cf9082611b822883df2a9c62741db808600320ccc9690cf903064758423189d02ee53086aa807b139c104853909ce00f424e88e712de195405e802e807b139c1048297125e187c01e85610176030429085e90c422efc6d18aa91b5e2d343d840bb805602ec2548c57094a2a8c5ae841b0cd207bc0fc81f711e627fc00640c18ac224bc2758209052e00f430f84e703b612a462b8aa307d62d7401683bd018200342e9819900ce27546a94561925e13ac1048297007a187c273898514262c7c2b0839d07d6041c4ac45618c3e239c1de84a918ae158455183fb12310fae273861f14260fac01740bb972a11e423d83b701622a8c05d49858a4217a43108b2f0aa2174433489d5046e1e320edcb951a1e076a1f5cb1f0432343c54b84a9094a2a8c1f544eb89ce187c27589290d9125160aa8b5889d718d41de893709d524be2738209125e14e2047c7e50eba023a497c4e71306251449789850c6a36924c2c29709ce260c5228945894e17e46cf492f8412139c32a85389233174c0f786688cb70afc14f408f816a023c4a343518a4a052c2a8420989ce32ac1a88b1f0cb608242d08d3e8413196c293820909ce32ac1a88b1f1a1e24642548aa319ae293c0174919952e32aa32dc35109ce24bc32d849d1231196e655852711ce11ec54b81030cb623f2497c4e719560d4458f8d0f125e12744ca896f020e2b12422c8b1108a1934417492f99562a5c48cc62f0d820a5c25386e68b1f163c457491595f6016232dc54701390e5e294839687d7106c33442978cb61564273844508860e6c1cc8c190d961b441f585270c5e244c6558a3d06a60a5c4cd88fd187e220443e885f10962c9c40f8acf106d0d464898ba30caa0974275800d122a0d4247cc24f15be0c640f8830091c718e466846258c4a24c241ac25719951e5622d87fe8cb71e541f5c65b0d960fac32a8ba309d600ba403c7ab131d13ae2758635077a20d4240852d13a51e56273853884bf0024005825f15911d26030843a8cc72da403682cd100e0b34467809d0d0d196e32d86551a56139c47c86c08cb7139c32d465d965a174c32bcb2d0a86175a301c383194d05e631981788bdf18c43a4415792762cc40ab801d070d13b60bd82c5128a29b226bc5ab18e5071e0ad81c7013912ae52e87a288ef18cc2eb40c1890211e406d80c0871f056c025838f09da0d24655438f8096139c025815b094212ac23b8ce1071d045e32b8116871f056c2d18527071e12ac0ad804b0942) (ReplayFast.packedGroup 6 0x253641c843916fe35124a1c51f121a2a942a843f985820fe433d449983ae1262495c619066a1ad2480c5191665236e29483991193110c26d8573888e15cc22148399896320a3e8c5510a9e05544c446c780de12cc21c445b8a3e27ac511845a8d4f24ac017435986b227a222dc45b0d4d1ab63e8869c8d532c744cd46a1993a15d4350899a8d4f094464e844687c30f841f184368d43042c22140b1816211fa313c17b0b520652301c88d091622622e2c6290c4e00ba282cbad089512f64c383bd09ca11e406d86310a4e2acc3c98a7111d215020cac527032912de15f8b2a894f1b5426e86c6885f2b545008822869f2e141d7432b87be039c25f432188be201218ec13b0002250c13380cf160d07fe01e887483eb22044398a3f08421ab4619408f98ae28ea025c5b1151a0b2c41b82a71aae212c5fc823f0cf232dc3fd81f511062204345804b10be29a40478b6c80971fec4408837196e220c402823f0cf2097412d804b001a21d4301836510e6153c2a985d9026e30cc46d89f683eb2fe4221844709be2782025c25b04ba0034025849d16fd07c635982130d6d07962d385ab015106b620a84870f4d04ae01784e1181903064e18605096e0c8435440738ba62404335836f082e0f02022c34f0d86102c362403f943e011401f405f805a0d5a01fca1f025607d403986cb00be093c18e80c1191a00fc23881ad06ae079422241ad863a01cc0f88a1f018200fc1278559058225345c3827f035a259a0f8c1f50db2017c127867b03e207fc28f8c1683e3093c33d81f50db2017c0228527182d03060f88073000e07d436c824f063a259400e8019097a0302022c12b00e607c40fa86cb0db2093c18e806713fe010c1a989d90bf60d5c180802d008a2df20ffc073063a019c4ff815514c610e20f8c0730012001c41c412b80e6001c127831d131a01046bb896480e707d4365805f049e0c7403989ad03e204ac1408c8d060211c450785c5146a0d5c0f28a4e825707d421781f1071e01cc4d686cb049e0c7416582c102560cac00d80190a0a19ea095c24f063a07fc2fd815914f60c0454b8aeb001604ac081801b06ae175c01683c0885f01cc2f889ac83e301cc4d6891f11d1049e21b843907c2232208ccb750cf501ce0fa86cb00be093c18e86a1094e272403981cf14c501ce4ea812703e20034039842f0a4619ea039c00d00e6007c140896507be19fc08c41f5863a1aa435381f5007a129e253804a8d4f0c743548549049e001c550842f803203944b241f5863a1a9c35483e30a92093c4e481f514c6007c4ea80e5024e259202fc24f063a0b34217827f05020e3c034805f15d607c400f8ab10d4e0f8c3544ab1849e0c74166828100d210bc1c7805f15d609fc09381f10d962bc457a802911d20034296801f00561b5c1da85cf0c7a2ac420785fa95eb093c061847106ae283a575c24f063a2baa578c6d9049e0c74166827f17f603f40da801295d7319c53d4549863a253a078c54901e112d62ed8a7e83632fec07e8bff0362004a1f8c9a70c2e0fc42b1423d8be214845de41fb83f608f21e1c4b513850ba623683c30d35077e1748a6b03be070a25ac90b09692b5e2588bcc959f1a1434385b30dc52a1621d83df087119065428781036d1696040807d044200322b9c441021227a2255c359174e27a20c0c1810955116e126825113c2327422d4117859a1694036864081fb0b341268a05165603f408b450d989a15ca282c67906362b7c46485c506010456282850d01c204524bec97d0cf92b0e55380e70a5a2b0a562caa701ce14b42aa8ac387be0d9c6d4801e957f0e0c21e8aa70aa92af6511853d143a00341c185ef16fd2ae621b843903221d2418b84e908850f1e1e38b82956b006425f4aaf8a4e28723d1c7e312be2b623c3c5a7135e1e1a255c7a3007e12aa3c3c5a712ce169c3c38aab8a4e32a254bc30105f6040c3a84a699b6e217a52ec7df003d28fe4408a13891621ca4bbcdb715e9246e016823a91cf13742824749832226cc015831687ef0b1c59a8b890106235c12b840706a60fda39ec73d10bd02ee1f68c1105f902763458a3f0d3e0f0c0658c5a80e30274261844500ee1d2467984830872013405d897700e11d2652e87e8813b1a2c04e804d0872120c473456b887210ec1ef838900120d94578808b08b7042422141b9900a116c43b409d99b22b643fa875f110201c6526883704d20c2c42f4043956a1b2c36c809d17da259c3a4891b00e212e425385270cf606e41ac84f30212111c1cc83890876010c65341b9888611141cc80470712329a038c91b013a2fb455a86cb0d0e0b1436c87490022259c509843708722cb455c8a6914820d941cd8389003600740388bef008613cc014823d037215ac33d4a41888e110c0848a4094d306ac534838916ea2aba534c01b003a01c4003815c9237027455a87491236147c1c2838314d210e45b78151028e351a534ca630d422aaa3a4c09d0d0e0b145f68749123606445348439148a0c5a534ca6302a22dba52ec76b0175246e04e8ab5086e298c3508dba8e9302745f68967152e1a1a1b6c47106ad08d60848316826329a442f40bb95ee212a04ecab50db21b2c2d8867f0b5604c4592809d01062cd446b8191080e1f7c56b80ff09e628141a981b10545027604e8a63086e10e40358061003e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f7c0c88383008e003438e8133188218942eb40458da603cc02280df98160d340954045821e1b4c21f85e9008a1374070408f811e238c06f40f18966253206fcc8513720944129800d087e037c03788d081bf36fc00982cd087e01a434380a301be03c2097c805103e0abc425410f8da603cc1a48347025503ce3698a9c811f148450e808f087e17c42f486c7017f1b8c34085470fbd023e2f88065113617a42ec80bf049a29a44418881011e284c43a40bf8be201942f485d90a42302405f83a30d0d02fe44d82a7058229a44418881011e02fc079848b10e903ce6d880f2817f32f4444408f962a271a032c43f07020194047810f14aa261c48f408f80ca148451b80650bd20e0405f85f50bb2043c097808f151d04be01e88b7117a231443688a510b2183447287f70f8a2442047c521011e04ba087c065017e17d4290815f077e043c1cc8da7167611da0afc521025f19ec29e8a3080cb113c05f803d070204bc4328065163104be0de843f1afe00f405f85e90702019467e827108ba3402032c5f5037a315c0af80bf0be617c42908a2f00ca04bc0a38175026a171c61040658bea02fc0de808f18ae10fc0068065087106f61c08211037a1144227c5f1070200f42f4815f0dc625420dec03d070202fc0de847d037a17a405f803d0dad06f61088381089e06f4452444f889a06f4446421187022a3a0afc03d0be217a41c080bf087e057c248844f042232e467584990bb218342c0837d0d3a29cc3f1895f0d6613e443b44919afe2b1a0afc03d0bd20e0405f815f118222f4435884114aa01542d887f882bf10fc0af8d7f02b621fa0afc0bf0bea10fc0af8c57011e30845b887fe82bf00f42f885e9070202fc2fa85d902b6223446188c510da22dc4528d011086204c306849100ae0c2c0af8bd50e061fc4261833110b20a9c08787d9052a00323ffccbf15722e946a7449999462b2c43740f390c2222c44880f3109a2224651824918d10e062f485f51a4a10fc2f98381077a134c23d841d159909c613887fe870317d46928d6e811f0efc1c1808e817f02fc1c0838e817f02fc269838117822a3c1c0c43f016e17d462b847f077e171c48283011986066a05fc43f016e02fc24c80e708f502fe21f80b712e224142fa85f1188e02fc0068aa701ca211a05fcc47077a120406d80bf003e0e04006457d89ba15f229fc083058e004c29f80fd199d266626d8b348883004c22089ca932701b468c498981060642492cb2d124925de2438988924b1f3c50b85ce8acf12fc1ea83e30b9e371c2b3457f8482144c154857f167123862bf816b0e861da43d987f3033e03d441683f118391a8659f831f1216238225ec6cb133901f603e8c7e88830b345b481170a06283212cc2c7166a235c1cd84410216096433c8dcc88831f64220425991ae0e6c59a810b1b9a24e412b82590d41110664e844114cd06f65fc815b037a12f432a802e8ff3010c50d42ab8556212a0dec0810ff106762d582c5106a00440ce81bd03ee057244bc6790c0309443004817807a220a401c67b025224ea3c6c3991581030636c80c08e8b088c0c546d7889a346a2f7c5b10dad0ea658188808497092c40b42718152200a11ec513075106b634087450d09043634681ac807f188406485210be209c42d185ef02b600fc0fe86cb0db2159c2f8852116e208f408685ce8acf110c223810915a613cc20185ce807f17bc29080c9007e10443658567137228dc221844704a629922f7c2710b4617c40648aad13721b2c3c6843713f21f7c01f85ee8f1b168c29083830322011c00682570266022c2ea85d100522d4a138c5f10c421fec5b78897124a1a1c4dc82710252076c4828b490f19249629085f10a9e2dbc6b18d05007e2eea44bc5210be2153c1c18a548daf149463c42ab855620da310c0430b621fec52a4601849a094c64e850c8b67220456588730c4221da049c093019316cc36b8777112e1b5c2d98b090192282c2d3899910e61a1430089f8912f1b5c2d98b090192264c4e18d948b6716cc43980c981922e5c5b180c90dae272a064c42b0dae032458483da901711344054887912e108444447ef912a1084443460183220a4c3f7867b14c22dd22d9c5b30dae272c06445b38dae282c2d389990c0229ba1d0c443088e29040848317087503ce5b988908193266443c8a0b0b4e21ec50585b3124a1a5c1d08837103e212c0b582a912ee217c07989c301910e8641b8a0b0aee16cc3b687b70dfe1da43d48513103e212c0b58c43027e0aa40d183a11721270e36b89c30fdd0f6e393880481c30f6c00d80e1184d1436286856e93ff05ac4fa45f7981e302c524802e83fb17dc0fe40f181e210fa4a7c399072d24b600585251a2d08ee0fb823a8a93147c51044118a9217c4192894f0822039c2f7490393be19ba271c4e109c51ef6166840e8d4b14842f48b1a83fb14842f8894f0d4a039c00f81fd158a1ef22fbc5f70d4a24b41ef823c89c7138c01747e1950211c409989028f1b14842a7855119be1e344ed84050ba109762908ba313722cc412e87e080bf00ac02f49f7849e0c024f0c5d1080a17524eac631156d27261ef843a8ec70d043b149c392121b5c25c8a94928300ac016835484cb1eac3c886771282099421949ad86020bec0818356931b18dc5774989898a28224c3c4a902b5) (q (ReplayFast.packedGroup 6 0x126401985b702b6188c24888550492027c46388b3117622742ed823c813f00cc00489cb0db20ea2019c8e31106149c0048bfb0b56004c12c88e313961b6424c885f0aee0b3443e8879103e212c44088730bb60dec05187ab0f221dac04f8535104619c401940a391021fa43fa869b15aa120c0af84c3132a2e5433d8ad1008d027e439837b0f561e443b5853b0a6a064c3388291006701dc4ca809f02be27ba004c0090066028c36c8c2301c2035c41b81e510bd035e36c83c2814700244718033014616ac060c3a91105028e47187ff11c600cc00485b704b2149c009857710fa220407080c10d0a025c040884b10f2207c41b85db027e0aa41e38d2f19220c145d18399144e1cec2ba84d30a022cec66080a305fe035c00340c18182038647188828183002401985b70a4e220434582591a5e2e8c1cc8443088e130c26984df0d4e02546488b3b1242175c2ec8657075610ec0fa887480671fec44088e300121fec343830910fa2fb401980e105b6030419f40e18752030646d80998a4e34ba019c2a710fa217c5268a69093233fc01980b50bb630b2019c7e90fca1d7c4318b6d110500264718bf900121fec34083090066147c46488db073610440608099090613fc625844501022a1c0178351029605fc2ec81d1145229a43058883101a220204cc7fb0d0e147c46d88c907360a9c21c8099009a01ac03084df10720d440a585d903a220dc39e8880818300245fc83090066147c46d880302ad02664f2844480671fec47187ff0066134c330849d02b500ce12e80330bb2148469c400997f2004c00486d90cfe025c03b80830b4614c44dc823f106e238c441884b0aee2c54593881f02d60aa4147880f0eda130c3db85c70885025e4e684448013168c5fc801311c61a145848097132a11142238cb509b62dc44d9839d001603040048113013210ec070890f1a661ffa070c5d90c0a00ca004cb090b46238c04d850f01ca002462587ff01c234ca060c41d07ba007448740978d0a025c06084c30fb1030641b88e317f2168c58480770d0a202c06082a710960904441880f917e1fd43b5828f1aca21ea405c8e30fff217c67688828fe3123c38447d99792110a35fc2270d7d10464ef841c83fb10440fe47a78a4e28d22bec6d50af91d8e26f88ec8e930f7c5ba4235887210dc3a48191046a110a149c2930cf5106600d841907be0eba38ec2c7058227e2381cdcb03711bb6120813f0afe238236dc48f15311b5e4c5876c8da71b5431684e30d810a6e4f38773053614a42ba4617822202822d2c4af087101f62238443010201f41ac410187320e6c2d240078c2e0404003461798c20404061455d934e185c2ae46cf8db62b5a362c2ad048203d2356c61712a9098e28987a90fca1dd44c782630d39198e2938d288cb70b3c2204643849a20d433d85290019189612689128be72b4400645ef886e1b1c1d783d90745179e46d8aaa8b8f0e442b145858b5a25222a3c773032114fe3638521157914f6291800c864b2cfc4d5832480e303246e58bcb055601c227cc66302b513be20e802b07fa336a25bca3d050912465ff8b3502ee2eb223ec80917b6237206fc6cf01be302c27186c488a314a42958d4c889f15945c543fb821232421fbc43916fe01821d1c41d07f6136c221439f84b214fa1c0c03d0e390d361308914869300f46e4427196d6350a12bca3d17c5094e00585ee84a31a4c495422b84ae2742108c5790cb506f612a87628173093425b40678c5e27c2006c067001902ce059800c80eb02e4006405d80ba0032030c0610019011e023800c80830104006403180620032004c00900e9030e00480c2800f001c061408b800e022a043c08709e213bc4cd87d911de28da043c087037a0934618829e837b0d344cd408781ba3014222808714f200320afca3f10e9037612684b701060d2c5778444809712cc21c80dd1765011605f804b008a16c46e04133920a26e2025c045009626e205fc0450b62023c032843f0be617a42908bed13f2355c1c18191017e1fe425984390e920c5c26f8442817f19ec321871c808b17c444085e9087e03840af80bf011e17d40788045000e12cc21c83f70886327c06e83fb0a0d011607085210bd201940228a350be204cc44d808f0bb2130c1be81750fe61f9435641758d66361468140bf8bd217c421f8045017e057e07085f1008a023c2f4852102be28d467f415f811e20dc43985e90b16004c09980e10be20194022889b087e1764290815f08aa21d42458c330fd61f8c3e2895f037a02a443e8175146a20720bac60d02e906f64078113140905d6144864b045621ec0cb80a9138e1acc07b89bc82bf057c0468dbe82bf202c3718b088267011444140e1808a220c2f880450bb217a4032808f006603844408a6910fa0cc443d88750c1a25dc43b843f096617d42068a7d1299038644d8883162a21ec41b881f1096090415489fe8067162c43e80331106220444d8b1510ea28fc4e34033913600cc440888310f621d43068873103e212c51f8c3302d61e9c3f4839f169d00ce44088371136220c43d860d10ea21cc40f884b025628fc6198585067209040b582a91412179c3d387e90a3614640d087910ed61bb4219803317bd011602280e114a904ae43a842110e5043e577844281e7257401740e180ca10fc2f985210cf6) (ReplayFast.packedGroup 6 0x35441058b8c82bb1a3c185869f09062f3c34b826115f60ae443e815f100a176c0ae887883cb070c3ba41cb80ae21fa0e0c2910fca1a3c1858bcf0bb2072c36a873504861dd4288861f0ba207040f2880105c50796121830b0d1e1cd40e586d50fca2f3c2ec861f0d3e00f40f2869702be120c270850e85231f94347830b0d3e120c0e586d5007a1cd4121887508ca0b9426e89750662239c28484a7082e03ec4b541fb88ca0b7408d8d50839700f43f2868f06161a5c0e5889304561a7a0f2c5d30382280c17141cb8fca0c2c16d895710ed070e0f58737004503b65bf8b6b1371015e01887e50d1e0c2c34b8883102e1a7c471822b10ed00c6018875d0fca21f45e785db0bb221e42908057054e2a34054405784c2251c09b85510b6233b2018c03100ae161443c405780621b743ae8923103e2d843dd403190ee03b40188057026e1a9202bc0ed006216b4185875d138a290a018c8790fca0c2c16d895710ea1f94347830b0d3e120c02b875d04862d1c3f28bcf0bb21a3c185869f09061efc1b083cd15360b6c4ab8735048604ec299870d0df21d4c3988799014a11ec26181cb10962e9401880af00420cdc0e1811c83970ccc0df811d0076072a076c7e501da0e3443e41cb971a05be01080ae81db1f94347830b0d3e120c5e785d900ae1d7412180ed113e01542d885210aa204dc5a340ed839603b434b86af00aa16c450d40ed8fca1a3c18586af0d3e125416d895709062f3c2ec80570e6a225445588ad148e178438987bf0e561d2c0fd830b05b6214c6b48a6b06661fd4076811d0ed60a440b6816f0385072e34b86af03ca286a05ac1cb19e2356202bc53502b61abc3ae87e506161a5c121826105b616cc439833f071a21f42d386dd0d120a9c13487bb00ae207c05a8804867f056c2ac87e505b621e4593851f179e176419f45358fca1a5c0af8a148a1f276c21b4497809a09b409b85211ab102d624b887d0bb602d2011c5330045140e247897c8a0309345ff87a1165512660a7824d05061146564800c889f10e421d8ac3071102c607380e301620efc686441180c210ea14ec00b0a5e0a721f9c7a315f10f7644d838f09310f1e5268d788787207c425887b162a27ca1d7c4b5100e1fa21d5c439086e01ac474890684b301b40c940ff84b226245028b350fbe03fa1b8c095032100ce2218447021200ca19fcd5f03950c260308438853b17442ea840507810a4e55d82fa851f003414042718ade0e6c22286c9020e23f211fc4390e9210ea11ec51f146908ae43a84871101086e32189d8840f1dcc6b6827083f710dc3318ba50a8d07d612a8ac9146a2e9462389d3037a11fc28e802f19ca28e20e8c443088e137c5bb41cb8b462c3a0e3c5270cf628f430083bf0732071c4ac419b973a02ea0c9c15702aa066c21d8281070628f20abc28302ae0a1a0c6c6490ca2078c10387068307016c0008d7c82ff1a4430984cd12c105761538b6908722dfc466822b00c1055e33c8abf14790386531832301c1044e292853c81c312ec531860502aa03841428679147a03ce1c1855481c3298c0aa84bb0c0a10d42aa86070a79028e36086c3068e2bba03cc4e301e500ae004802b00f2028c27f84af09661114221811f178610ea051c02b001210dc21c80a306ca0e2400d8bfd1a9a06444bd8b650caa10dc051836508720024015838900362ff46a6819112f62d9447181db142e2cb4441897b086e0d9407082d10d0e15946978d5c81c336441528939043e174a051c009005610e421b8b2d00f21b64221844701ae136c26f801b003200bc18b860907122dd4005815d01460a4c34340a3802219fc0518177036e190410d85d2814703842db40798012028c221844709be01e404f83170b4901e6051844309be136c01786810d0a00ac00482c50b6e01e425784b301ae10ec5ba80e18c662e7a06bcbd717fa353a03cc009086e10e461b807881472f1c00480a3168a2f0c00d83d9075d028e340802b001227e43ef856507322ff40ed867a8057002401586810d0a17bc3bb82cb095e16dc04f80978aca025a04fc443088e137c019c31716ee0e2421d402b8d8e0024008802b0886111c26d84df09fe32840178439062e0b0412689af006616dc0c1829d08a21afc2ba403382ee304c10c81b7029e051400f837f0ee500ae36c88e30182179c00480110cfe00cc650843b086e312c0158763013e190c2db409f849a356c424817702e633d2015c70f095e310462588e30cfe00441f9802b0052113c04b85b7073a053c005818d036e18f40fd87810ba5025e1cc8ca8806700245e18365095e0f6451e803309b6113c33d40338d8e111464a8506801300244e582cd00662da4467806d0a0613fc2578cbb1a2500ce0048bfb0aee272c16688e3006614c45fc87bd17e6004c50f809f1106148404b80a3029a05542a58a87003e0ed41b88391162604c43fa87b510f6158c6b2884a814700244e586d900662fe43de8bf302b6004c50f88e3013e29a44418881008a028c166852104fe155451e8d0511b20d946b5844309b618f2051c305065a05545ac81f31a0a174c305815f17a9027e16680830e8e2ffc4a086a8806700240198aaf00660e3c0048bfb0aee272c36c887d11c6188c1d4889b118e22cc45d81cb113a144c24587ac806700245fd857713961b6443e88e310be))) (q (ReplayFast.packedGroup 6 0xe7e6ab801301fe0e7a1ffc3950b21078655681e087f7256448243f5855e245a1f4cb6b0ee62d521e6ca4503210f1e166825887670ecc1c1871c87671c744938546871b01b453186a3067d0d7600e8ab4867f0b2461e430b80da0b240a98156860f19bc1ff891b083509c61c28270823f1114640811e83ef00644c281f71279064e03682bf03250b9e1a5893085cb05cc42442e380de044c40c801e856b273c2e2861b005d056600581588523148c2928dc284e317f42ab413d827a0c444d0426d863611c2117c0d3093502c6058874d077e14b45d48c57039e34cc10086468417025421d41fd98be281a058c0bd01621ec4482835307d902c6482810b02121b345d480bd05fa0fb41db8d970162007a0fdc383026507ae0eb872083cb11bc23582dd09121c220f1c57f0ed1078659085b103f9077e544888883970f1c42f409d8f2e1fa43fa846908ce2b5404e41c38b26167c41341c1886e10641c4418d93aa130201cc007088d009e39a824911ca2b5419988230dde03d41fa8729004e00e43a981de8307136c41e416f8c0219ea0afc5250a4610420aec35d15f9054662087ca828f1e241d841438aa60d9449d41418b561954293862f15de09c208ec0e1087a0e141c18423096d01e636a86d30c5a18ac03c411b8226154a078cc7d00d620e2066c06d17ea053c63e40af87320742053c913147a029629383990aea110c1fd844681232b74117405b801a10e2027c54f0aa20e140a3815101e2007a01bc1e3031a08bc3aa87850e220ec405384c708d5008e1b5865306ca2862010c9a90bfe363a001c15d11061f943478003031e008c3ee80208007072c3f2868f06161a7c3ae826115f60154001804e8047072c3f2868f0616015c34f84830e6a1d74121818f0042033454982e5054e0ae46c08331100a2e2443940218fca2f3c347830b0d3e0f3401181eb0e6a090c37c81c30e621dd402d8337006e0084000896e80b71f94347830b0d3e008c39a811d136e046c2328020807736442b8402180461f945e781eb0d1e0c2c34f83cd0e1a1d4c37c87310e6a090c3cc803b015e008407781c0809f2a4c347824300461f94185869f179e0f340e1877503d613d43ae8269085a00dc24d400380461f945e781eb0d1e0c2c34f83cd00061d743cf82b7152613ea01bc0230fca2f3c0f5868f06161a7c1e6815f0fe1008e3ae8243061609b400187e50d1e2f3c34f83cd01a2013c29884fb0eba090c185826d0fca1a3c34f84310eba090c185826d0d1e1cd43f28bcf03c20b9c0528037009e1764011804d148609840e582ad05721dd457d8511109621cc2d785510a9e051c1c18b6b1a1a01ec4024037809e1d74121830b04da1f94347869f01a2120c5e7804d1486000c02b8735085a00dc04881e107660b9c0778465015e1cbc391805b05722e02048c5310569014e3b98d0c809f1d74121830b04da1f94347869f01a2290c027842d006e014c048805a80a71f94347830b0d3e2f3c1e6815d0e6a090c38f87250e561be41b081e1076622cc173833708ca02ba027c75d04860c2c13687e50d1e1a7c0688bcf079a290c02b877500a60ae402788af0a2e050a029c68f04861dd43f28bcf0eba0c2c136869f01a20f340118a430006057402b873504c2014c45788b309f634d40f083b315f6189c17388ab006a146c28c86f30dee1cc4392875303f61e7402d40538fca1a3c185869f01a22f3c1e6873504860d8418386f90e1a1cc4392875303061e64245816e804721f4001c7350eba1f94347830b04862f3c34f85e1079a014c2158141091e000c521826d0df21c3439287530122060a001c1410e6a1f94185815d0c7e1a3c2f0869f179e0f34247870d0ea6082c232873904861dd4011800311050506029842b0fca1a3c185815d0d3e2f3c1e685e10eba09840a081e5031e0adc58c8a9309ea126a0f2c14105221f945e785db0d1e0c2c34f85e10e6a0b8a0a0c7e500ae2f3c2ec85db0d1e0c2c34f848300a610ac3ae8243113222bc24b8b8080a71f9402b833f02ba18fc44683e90e961cac34787dd118a0794185869f179e1cd43ae824300060504136842d00a605bc3ba81fb05c90cfe0f287e502ba18fc5e785db0d1e1784185869f0e6a0a4419f889100060b8e0a080cd1aa2082c08d87610e9d05063f28bcf0bb61a3c185869f079a178439a82430df21c340e187310e721d4c3ba8141041600ec171433f85221f945e785db0d1e0c2c34f83cd0bc21cd43ae82430fba0fa4386872b0e961ce4105816f04d20adc0a0800105c7046c6ba416f8fca1a3c3ee830b0d3e2f3c39a8243085a014c3ba80af01de05ba148c7e50d1e0c2c0ae869f09062f3c1e685d90bc21cd43ae824304c2290c13682a70572034457d86f90e1a1c2439887250ea6060c21680530eea05bc19881fb113a33e43df8b6b14da1f0c45d41fb866a0cdc4b9892e82df04744db816f12e507963f2868f0616015c0ae863f0d3e2f3c1e685e10e6a1d7412184610f3a123c30188910df21c3438487250ea6000c0af8a4304da0ae40c1415f8fca1a3c185869f091e2f3c1e68735048607ec0f2415d8fca1a3c1858697007a1a7c0ae815e83832e3408e415d8fca1a3c18581c10d3e1d7401e81cb02ba2a4c1218bcf079a251c0f5842b0e1a1d4c37c872504d21cd422f818284171a3c185824305ca) (q (ReplayFast.packedGroup 6 0x2ec420842e1840e0d4c16c4291849e2b241038ba3143a287c2f98d0d020e0a4416c82e1039e0bac4b242e193ee174c3d2831a85b323ec3a842918b9a27dc18d83d507a610f2101cba3016200f410383570ea2080c23f83bf1a5e0c2429382070469080e62b82031a5e1f842938aa71b162bca133c0e7065d0676167819c840f1e9c10340638a5e018a132c25515922e8c3b9425d85da3432129ca7f10ed091e0c68880840f28d45d1852d040d06ae0d5843884572bfc2ea85d1135a1014149411d887a04741c2854d11d508962f485210ba2173c6158cae804f14bc5f240019322092401380010e51044e08985451b2501ee292851f052201ec15f846481e7148c07941fb848e1bc20fcc339173507d61d6834503aa2bba0f1c40b0e8213ca0e5c1610fad0706185845a835b018400682d883570eac03041a784821bba0d1c98100b5062e289855d08f905965d68b348237138c373406384b6018a025c01b0095030e24680c281ff1a1c4fc843b04f6046a061c68d0f2e1fa417440738522326a02bc5b717b9015601784f3088a0c5c106843908760cac2384037806e01944398057103e01543688685054e25e443c887b0c3e1b0c19885f703c6212a02ac057009e220c02a885f00260194439826100e62e8c425825501fe1252039c04f10f6220c02a885f0d16207c01b863f00ca21cc13080c310f2099c1888072818716b412e407385521bb202bc037009e1c0a01bc87b009e21dc34b887d00ae220c01e887504561a340398879071e12d428985db0af21eb409f87eb0fc61f143998415021a23dc1bc83750c22183c01b4073809e015c441807300ca21cc13080c3073e27e2039c84b02ca015c441804f018601ca0b2c2a705522a3440f40c380ca21cc05fc385070600f405f85210cf60e541c0407380ca21cc4258241007a21d4346869710ee08ac1308437087614843f3835d009a0f8c48781dd19920df202bc69700ca21cc02786af07521b8c34085b100aa217c2908348809f1a5c4718883009e015c1d48d570315015e027887b031a161436e868310f22c2c40f8597001e030c36e8685054e04fc2898b090b0a238c441868b04c20f14039887510be015c12187bb0e861ecc3ad81a30d5a20b43b7871902ca02ac4db40c381861b74341881f1616003c34282a70b0a21e409f85130c7e238c44182610bca01cc42f8057066a0cdc3a187b3034e1ab460e40c38dba1a0c40f8685054e161443c826113f61ebc4b687bb00e6217a027c8e3110621ec0c6868b1096013c40f82a9018618fc2c2887904ce0c4437640c39096013c40f82a910f605ac12088e31106063434582610d2e0ea458a80a913ea217c19881ab017e14840d6813316fe0e0c2598c4b0aaa073c6d685d10e82030a0d6c1d714fa12b414e404f831a238c44186971246013c1d4407384aa2b240d686dd161228d40e084af0966312c5ba8aa3039e10ec5ce830306020d0c0fc8c6300e506b624e870f176e07d46b9404f8b6202fc290804e835707ec387418d90e601960328224816b075456d406580ca294c36e89cb18e102862e889bf0cd501fe088807f01410196638806514a610c4584406594a6089436e81ad14a6089436e863f106e019434b842b11c60f74441894b0cda056c2cb887b10f221d42898421091602d434f87e906f609920c4c6dd035901960c481ab14a6161400481cb055616c4032887509161a5c21588e307ba220c290804505c2154442f8cf3149a29a409b87b90fca2db4419418994a610ac0e58a8d04a616c428f88db119206242b6818d185e25ea0e5ca530b0a00240d581cb05a2103a0e5ca5311c6220c0d585850012072c170c58511c614840228d2f07fe07420d5c1ab0b5a0896529842b00120f6a0d5c83714a625244718d571106062e0548beb10bd062628f85a314a22c440d5814280cb10ac03241818312062c3a282251465021e29c8aef010e0b9c31c83ae810f0b0412684d70e8e0b840438180875f0b9c14dc39b0536112a1c7c87d10f20ebc43d41f1898a257c39986b703e22fdc23480ef137901960ad851f00c902d628983111096207c12082a9027e1dd44704065871e019405a434f869e0f6427740939102125c40280930e4d125e064800883d705cc0f541678c2a059c4fa449593f22b242a3408b8886111c084808a8833150c33d410b8216266a0f1c24103c6245a011c51f09da267c469802316d50d2633d89050706168c20c8065069112266a6844488cb0f245aa43cd843a25a20c3c125030d022e0458b7704ad0646471803d0bb2064431a8637005e2bbc1e68443086e27e45b88b8b06ba2b4450e81d883231764471803d03221224232446791c6182c01e819106ba1504233848987be0f544fc843b0b9e2b44296800c88cf238c305803d08cb1f9c5ba89248813102411f852d0a5e0182204c409124a0f3447d440991c600f43f38437003a0f542a085cf1ad618d45778ae6852f0f543ef84be830b14842d1862f19560a5c5888a29155231042e787930bae2ed4622834503090e56620839d0812173a15bc39514ed066615b819881ab026c06a8d0c8333165409f819884cf04fc12082a904ce1e2c3ae85e511c110c636e8008885b184c46f4191886e10e40c889250f9e35c220dc33912fd0ffe1b583fe883314842d1813316fe0e0c2b380e50875) (ReplayFast.packedGroup 6 0x11204ac06f007a001c6748275065a2b2459481f3053a0032027c157012900160048007059a001402781170d0e01b41e386850d96004c0da8095850e33a4227404f800a013c1234005800a0f1c439808b889a024a002c00710be220c3498009010e024c04584f910ea131404a884b15b21fd43f987f70f6a1dc43e280a7019221f40578bfb0aee02c40df8427085210843f7888709d61834108877f0726079c20980ab000a051c04f40b1889a077a057c645071a2da2053c2cd00122b3a04ac0090361022e0438bfb005616da043c0870116168c5fd8095012d027e0f2848508d5022e049808b1609025e2ce80928117021c021865b014e149c312867b074215a430040878012027c2d585a30026022c07e80970436021a04bc78700123454045c09f0b4616ac3c3800710be220434780090116220c37189cb025e025c0578af90906071c2d18007065102be425800710be1fa43f1876b12be10ba04bc883000e217c347809310ea121c26283f28117027c2d5801311020194004808b022e21ca045c09f011619fc4ce408b813e16ac2d180970115027e4b3852702dd02562d1851f01c219ec08e8a3d04ee0e0c4864093801221da02fc00900862b3a027c6cb139500c60158009106e00dc44086cb161236fc3428681076616da015c0c911020194439802b0d0a1b440048094805700ac00482c11096015404a402b8012001c015883b184a0154368884b0d0a0b1c3ca402b819200dc44040098126019443980090dba1a14153804e8013001c42f80930d1e238c441800900be00ac6ab8bf9109629a452682ab16da00c441b405f990a00aa004c02b000e217c049868f11c6220c004805f14d204bc1e180a90a3e02bc654883680bf024c02f8837006e168c28f88db1a51017e12683f9135d013e049894b0dba013c02f884b0eee20da02fc6dd0d0a25242bb89230b0a252c003885f01261a3c4718883051209241998b6d00be1f9424184af19e6110404f839110f6001c42f824910f2201440f851302d61b5c1fa4095800e217c0dc844116310156144804591c600f40038055008a010c04a823506ba02c42b5854101ca10d425f89f907aa2b442f9852d03b102c62d880bf01fd02560218bf90811017e21c843706e208d2022c00700be148402280bf0cf61f7c21d855502522af412f81da80bf01542db8bdd0d0e10242b582d104e617ca02ac8e313821b4430f8c0f044a1b0c577821f0432197427b87df154500ce5438cb4800f00cc00380928083168c2938a2915520f3462085d6800f01940038872807304ac33b403394aa001e0038055040e2e8c04a8039006602cc05840338fbe006400d852d07060d9c1b280331ad6111c2218d7f00d631f40878081081613ca01cc0951746001c02a8039003e2a14020805f016324142e48d2e80bf2e8c04a8039003e2a1402080070c162b24296837f076a093c21b83fb056e243c6b58c4917ae298c6258391073200bc43a888101021a3422284c3131a220c0f186b31b961fd42cb87b510f2269443d404180822b2429683b5142100e604a8ba300aa073c01c84370872035c33c890506ce34ca01cc055012a00e418f81cf003a081c02f83ed0cf2241469988f315860dac25f84470886074410584ff0d09017e02a809500720c7c18c81cf003a2e8c003820705de2b244dc805f013201d425f88fb031100e60e782fb05fe19e44828d3311e60dac01c4095800e01542df83e10b861704206867b143a34bc17f80b1003e23a4551843f1102025407383fb08760e645ce8409006e20fa073c3650056110c239835c812b10dc21c8365173a00ac2238443012a263467140b180322894093400780aa081c5198007039e0754058887501ce19e448281510bb20f8400f87df07060d94223844300660424035843914c62eb41b98881124a372c12986a710f61fa443c85970a26339a0a8c5cf11b20ed452e40e780aa28cc1038ac90cf6149c07383090469039e02a815105fa001c0e780e7003e0f7c21d800700aa28cc0e7815105fa039c00f83df0cf6149c56485f300c227e20a8c00700aa28cc56481cf0166010400f89c900aa28cc5648041087102c60ea81cf0162260c62b802f0806147468482f91591001e02a8a33000e017c33c8d1f1209017e56489d30605001e02a8a3300be001c06bcac900820c0a003c0070cf224142eb8367086d001e02f8055144a035c00f8203040223a4551843f05f60bfc33c800702a2111a101ca33136a174418d89090cf214b402080ba80bf10e402f80d787c60f542e9405f80aa10e4512801f00be34bc4a982f70f9e10ea02fc055003e35dc51982070cf214b42938521153e10e425f88e30311015602a82f5174619ec56489b9008208fa02acba30522080c1038055159214b4179835305b2175c1b3836b077610dc3ef843b0886111c06b892909e613fc6884055920a34bc02f85cd0602015435089090d460f4c21b4055920a34bc02f85cd06020a441018055095a0d1c5778c410885017e697813300be0ac435e8489047d0ac602f82e10145017e1708d2f120a081c02f80550562298c174802f020e31dc6a288e917320bac2e942e9843e11c448585d280ab081c02f8d2f0a4e04cc482829104060624174835300a90ba6482820700c20c24686835d020e099c1b641899102013c41f81890612)))) (q (q (ReplayFast.packedGroup 6 0xabc040877a855f14b46318ae112a60eec2e542ad850a12c40dc429587b20572142c285049a1aac20c8436850b0a145b48295054310dc3558a1706ca0e8214ac5dd00de31aa142cb69037108660d1801e836f2b440d1410f919e2cb41c483651a82043a0b9cac90be60a12083c24d028a05cc14a82a1036e041c10c835485570c8c19f42a98a160292152cb3d03cd0a8e0cd81e6851f12ac22141058cf214bc296828e809307ac0f381050091078e05b829d15c6078a14ec18d0a5a173a14dc52b145507660018c28823709dc0c481d903d6079c082811a8533075431b85d0850f248414341a188361acc0d086b4852f2eb446d8a82804b009426842938c2a10b213bc5270c6209da148c5cf05ee062400f4287975a2b9a13cc07d0202111208dc02f03a6046a13bc19b0b9d09d628f89ce84e7007c05b81e484bf066c0da81e684b706240f34247966a10e43b18b7f088630dc632839c8477136c21c843716fe26cc4938d4e838f1714427861b005e105c11d8668837f0afc59b41a78a3e168415a41a5834e06b400f400f801e0abc0d2414d817a06fc0f240db8b5e071a002cb6b000a0e2a01bc8cf070628f44678b6907be081c69080db029a00da11fc8d71a0e2cd211ac52514ad071e0a989bb0226155a0aac38515be152c0aa8306832301b433d8113087503160e38191005d013e295852900c100b616e87088037089c02285d9106e013c11a834b182600a4016824d03fe18dc6a5867b0a5a1dcc1f482a5043a29ec2e9820100360f5406286ab04f2343211ac5f707721374043404f906e2bbc1268ba50cf614b40274233974a04ba116c5990b3e20aa113c22705ce18e435c829a844f20dc12686b9045a1b2461c8997005d082626e8183123a1284017413389ba110c0998b7f06d60824625422397fe088c05c40ff906e142c06b8afb057203fc402421b833a079a048c09104650546296815084230af424c420b848a0c7203dc52300f5082600c8cb0840f118425f420388c213ca100c4610781031623080c483d711fc43a41e788f221d20f2c47b10e9078e4e9887483c335ec43a41df894a21d20e8c4a910e902de05b8874817b02f443a41c789d221d20dfc4d910e906d626a88748363134c43a41ad894621d20d3c49f10e9067624e887483370ef443a419189ca21d20c6c3bf10e906261db8874830b1a5c0158a9a82f31a5c01586ea82ef14a400583990a1905be15681a682cf0ce40b3415d8746107a045c8450115056e2d7888482af0f2c0ae4147857e14020a0c01d11f104be5d68cf480f728f403d412b84b607aa094c529192d049e12a8292823b149c0bc411b8a4e11da084c2c30211045e28f83ce821b3174045410b86ca3312084c083021103f6628810b01f904260bd8c75054619e45b58399192e24cc2254103890221d207fc083166a235c5d6817714b603f410f82270cf22dac1b585d681fb020c16182a081cf1a4c35b4037950e00da002c0050359035e0028cee819300142c740bf800a0f5a058c0050f0502be00289fc8157001416b40a7800a1b7a052c00510fd027e00286e4812f001416a4093800a0b4a047c0050dc1022e00288c2810f00143734071800a16ea032c0050b69017e00285bc80bb00142dc405b800a232a02bc43706e6316202ac00d00b62d9c21d403d95a200f415e824d15921dcc2f98d0d053e0a0408186ba809f1dcc2224045800a21fc2be850a80870014637887e808309546c1819a80730dcc5ec403780ba3432018c00511fe046c655402b805621d43468880805700f4440868b1105008e0ea834104110026002888310f621f4425887f11020ea4345896318de233468e830b171d001e00286df069d00160028009000e217c011802b1631008e01180370c42091a015c023006e00ac2ac815b0012063444086cb03c1008e0158559004600c40208057008200c401c8042808300dc12340398d961912018c00710be00dc015855902b621d434a8031000a29340498883098a2b643fa80b1007100ae01b809314b201040158037133a1b2c1234043806e025a020c03701260b3c2ce40378046002401b887b008216ac0a087f8808300dc43d802310fa001441b80311096001c42f881f055200ac01e804311021f3443c8b270a4e061431784f100820d62021c02b006e12f443d4037800a20dc018884b0012001c42f855900aa00dc4408043163100c6045803110f600fe29389131a520e640528299088d00c6011887d007e00c42ac8583009e011401e88750046024c0218d5711020644233810c809f024c018803f0b3a01161628083166a2774342403f80620b1402f887280630014004800710be2c642ac8005006100ae003885f0012001458c40238056292c003885f000a002458c80c911020194439802b0b4e001401f819d00461a0a01fc883000e03240388880805703244408005006e20da002c02b000a025a015c005010e00ac0648043007e2b442db8b870ad61a1c139800c8057013c003885f11021a3c04386850eee0a9c16580450056220c53483c2809f021c004804f0dc6023c02f802a811f021c165802a809f021c02782c10089013e36880870012013c0038687011e16dc0a78145012a10ec21c8b2d07be150466a409584ee1142047c03d000e023c290854b19be0a5c21b404f810e001c027809513c6) (q (ReplayFast.packedGroup 6 0x34e015848703e1031609f8139172223c41af86e8808300d40f9842b09ea20dc43d857b008207ec016887c816b00ac0d585db04c50106022804f09ea00d40f9842b03f6010402d883f016a00b458188c0805b00ac289867d0faa1f941b087a90bb605e4131898f0d3a06cc09d80d3005a08ba05acb03117501060fd804103e60314441802b0af619f43e9895f0faa04340ce88370006217c0a680b703ca07ac26181b5031a1adc017890501690436015857b0cfa1f4c4af87db0f6e144c2ae87d50f521f9405f8767014220dc42f86db08fa03ac26786c518c632cc4258023025d031601a887a817f00ac2f2869d03d214da050c02b0af619f43e9895f0fb61edc3ea808b061e140a045c02b0fca03e42bd85130aba202423e8b0d0fd901860ce81b1036e043a020c88303f620dc01a8b03006a08a43ea8c5f0fa61d9c4af87db0f6e1bfc0f9887b103e00ac027880901a218fc3f2836100061ea409f89fb172217641b9885f00c2062c47a80eb0d8a1d5c631884b0462009c0cf812f02c20d04020843a806b022c67b808b006a011445680a1017e19f2050c04f116218bc41b87d500060824433408b806a20dc0ff808b0b1a1f543f281fb000612d443b862f0412217a045c035008a21f201ac035110500ee0158bc4806b142c0b880350076022c67b81790123121c43b408b8076017e0278d22807721e4015803b031e00d431f80c903f6025c41b867d0faa1f942f086db00061f4c3b3895f0fb61f142ed869d11ea0c143ab80910c96182c14980eb0d8a133c35b833110be212c5198183024e0754097403b83f600d431f80c9106e017c045802b006a18fc02f80c903f6025c41b867d0faa1f942f086db0fa61d9c4af817f104e149c38281830ae600ec429876502ce03d438840978056177c2468a06811700ac33e87d50fca178436d87d30ece257c3ed87c502fe176c0bc848d11ea1c143ab85270116024432581830ae60a4c01d86c51035022e01587850cfa1f543d487d312be1f6c37f8771027e193410285150ce219cc28b81bd0e2100ee2938763192200ea01ac035014227b201ac87d009e022c01a8171011e16a40dc807d04f20e6c0628629012d028601a8170811721e443e804f03e600d441b8171011e022c08e85d90a4e18742e885cf18560854050408b809e00d40b88b1903e620dc086882f1a1621bc33e87d50f521d74105808b16a219cc1b9826b02c60802105c04f02e22c6443781f30bb20806293861d12420a440e880bc82e307cc0b7c1b1033a0a9208ec1c3005610ac33e8a070faa1ea43f283610d3a047418984590935058e0268aa303a210f208ec02b07ca1cb44124035806a0474456808519ed04760b1804f03f600d43ea87e510fa16a4042808f04a61764293861d0cca30ac2e740858b52236c30e8363023a0a6c5b28bad0109058e2c9867c806b21e4441883703e6058c0fd81c30ab210ac40f802b140e123c33e87d5091a1f941b0870d0eb21cfc38288f50fa61d9c4af87db0dfe1dc43ae813f0c9a05c410286710a2e1b144d888df006a1334146896082c720dc0f9842b03f6070c2ac802b0bca178c33e87d50fca1b6c38687590e7e1f4c3b3895f0fb61bfc3ae881f02e205bc0b141fb809e22020b1c02b0bca19f43ea87e50db6178c386875904621c2439f88f50fa61d9c4af87db0dfe1d7409f8171033e268436281630d32237c16e84cd07dd05c609f82050462067c0b88ae9041505f6015842102f906f60cc83b1006a133c237418b8056062a068c02b0c32083a030c02b018e1b6c1898aa3036225f403081bc80b300ac189897d01a2016205bc0b7154601820f9cb8f0149079e0d884448057013c01541e183c219ea0f1c30b151d061e111818717fd078602f8896817b031405e41bd8906079205ec2a303ca02f401741bb83ce07945b88d2c836f2dc40f341ab90ae210445a82411601047e0c1811e82fb24043e0877482cb14843178067022e17441e6895b06d60e5a0a5c14b044603120a5cbff01060584264844a826b0954628834102c9043e0d88442809f013c05240ed8c160a72027c04f171d03860f081e481bf100464c409f848a07ea04bc2370ccd01ae2c3867c809f0294027850a80cb06240f5806183c602f4631404f80ca037c3678065096217743b1843700d6235c4cc808306ca00bc5b5806102fa360c10f804f01e232d40a58134809f019403584b1086e235c1b28b6b0ec6266401785dd00c205f46c18b3501fa26cc02f804f11f901ae258806501da027c03285dd0ec630dc03580e1096210dc14a850709862eb405280c9013e220c34880ff0cfa25843e9860b12be19740ba821d122604a45b5406b8bba2e742588437052a141c0de8bac80cb1b3c03284b1013e10e421b806b173223a404b8a61064e07cc04c8b7f0a4217544f08201083a06c428382b303c902665968b750ba9025e2588ba30355019636780a50962043c2ee843700ca2c5c29085f116fe0e14071801f03e617544f0820080cb10dc0268011013e025c06b80c919ba1f543ae82a1060a038c5eb8bfd0712314c530809900ca06ec41b834d04de090469e8764821f027c070c4b10bba06c45ce81e4813f027c21184b9036d027e1428a63097203842fc809f021e0ab204fc28514c60c9407084b9097612c404f82ad00da0aac00988cf0712) (ReplayFast.packedGroup 6 0x2c41b800310be005c025c133001e00ee04380a2804b002c01284dd12ea02241dc8232804b003c00580870bed002e052888300160aa427a883703f600ec08880d7001e21ec4258b1510e616040ec80fb004900ee00580d703f620dc154800f014e21ec43e884b162a160409c8097098606741e8821a8017220c0fd80ff106e002c154804b00a2026c43d800f0faa1f943e9895f0fb61edc37f87c501520a2440f8873198e039401d809280a3012c005805111aa0da2028c04b00160aa43ea800300a221a409a89a280a31f4c4af860d01de130c59a8cc680970144005c0ff002e0aa400780a70ec603f400583eb009620e400e815d022903f6154876301fe005c00780a707d6012c33e88390fa600744af815d01fa045608a84c3162a04e2088c00f10f9002e00b8b3511ae101c041823f196a26cc005811081fb003c59a88d70986101c0ba825501f904460078071166103de0ce80f719920fda085c1b1034a096c13940b1866e02c204bc2410cfa01643ea87d30fca257c3b3811d009e06ac04b40fb8cfa05fc3ea87d30fca257c3b380e5009e06ac46f40f78362003c0ce811f0871039e08e81850246237c3e488f4812f05fc04b88dc805304740728167052600a2049c1b1166900ee3be803a804b06cc2c0860d027203dc46a87d50fca04743e9895f0fb61edc3e28167027e009419c86fb012605ac0c14025804a039608e8167027e23d2012c0f70efa1e6c012833c8077160430681b30272133c19e803b02d2157c1d2856281371f1c46a8828812716043068ba1005101de0a6825f005d01460078b7a808f117c408402991ea1c1c015864e801f029407f800e80431f945af870b0315003e02281cb001e0aa4010804700520f6a026c343127d00a626f80290b42147c0888081052e112464481430026049404d891917c203940738508808f072c2d082750a3e171401789e904421e3453a82170396168428f80470bfa0e1c59840478396008e2d0866902161522010c5a10a3e236c01084df088a03ec6178cfb0b42147c5ab804d0cbd00864f585a104ea08842e288db0a3e076c0238c7d0872111427e81f6801f02944418b8f106e21ec15480230ec6014431f80210b0e07ec049867d0fa6257c0cb85870cfa1f4c3b3895f0fb61bfc00980eb1096207c09e816b03f230745ef800f00ee185c40240218552072c01083208207115c081402380460aa40e5816307b617a46318137004e31f441c81511a89058e5c780f1026f148463182f68067161c54840218b5e00840af84af09660e0c01941038b121ff2030c45f017d008e05281fb106e008c24182a903960df40b8857703aa1ee409b852100c20136259893c804720dc02688bb00d6008c438404d83f6013442f806180061f5433e858706d1008e0018022809b0df402882a9039610e40268061149a29a413481630eb6257c3b78a2d08c626dc42f40618476091a028c2a900a2072c28f85a100c206c408183db03ce067410681e482071d8c0d34061919204040f340519106014415481cb0bd202dc29081b103ca040c24181ad034a063414881cf120a182c1158303060a0cc45ea81fa80a3220c0528061039a0aa403081fb0362072c0ee885f00061f5433e83690342162440d8051104107762d781dc8177114c05d41dd8bd214846af8bbe80c30184154402180420fdc2d7823482b7074400f40338b5e26a40ad82350065057e0af87df1b7907562c388688397005c05240e78cb2141a058c4cf01cd028e60780a31252263405841a180061da40ec855b180d00ae01581a0809f00ac20d4037809e00da0e2c04f040d00c602780308013013c0044007809e001a000c02b000106f60278dce813b00ac04e41b7805607f20dac02b140d06ce0158962835700ac362419f809e24920bac02b02e90666027824a831f013c1d4418380560fc20b8c02b12f905b60278a3e82cf00ac27340b1809e02c20b1c02b03b905860158af8827f00ac3ee413b809e0bc209cc02b12c104be0278d36824f013c674412380561c0207ac02b01e9047601585e0821b00ac4c840ef80561aca069c02b0d69029e02780a681a300ac23640c580561ada047c04f011d0306027885a810f013c04340bf809e205205dc04f111d02d602788b8813f013c453406b809e231a029c04f0659010602788b0806b00ac34d402d809e21ba011c7d500d5005e43c804f006a010400b81ff004622e4450848702f2011445a4023809e22042bd80350082008c00b883703e610ac029802d1145014e015883703fe15ec33e87d50fca1b6c28987a9017e000c3e987670fb61edc243811d096a358434f87090e1a0c143a98053016a215c33a82dd027605b43bf828b0246084c0e2405384aa07d430588fb03962f42011c045002f013c01a80c1008200d4591804103e6220c41b804f1102008c2158016804715ec33e87d50fca061443b401790ee00ac027857b0cfa1f543f285130f5202fc40480170f121c343a987090e461f4c3b3895f0fb61edc0c586c50e0a000c068855d0ee21d7426589610d6e217c425860b066203bc0e28cb304aa014c062810d103e02dc01182fd07da099c05e40538056013c001885f109609543ba80d3013e02dc1ad80bb00a5047601585e30926281a086c02b084e121c1d8846a818b19d40cc80c50bd501960ef85ed00c9))) (q (q (ReplayFast.packedGroup 6 0xac69880dd000500260008009003a34c2004c00300020a9c0158043049a003400483c91a76049c0718b43070e0e9a006c003000200ac02182a70012054c1e48d3b027603cc0378011001a0b940294009800600040158043001e00240c7888280572e3c001806d06160aa45b48c7d095e113c19f40178102040454385c5158100266458c870012250435f400f801e29a44418001055234c402181fb171e000c066806d16d2233c51e8c7d06ca110c11c833f0986137c27f84fd00562a2a007c001002e003c15d8003044602e43b18354801f005c007800309220f6a00bc017003b000c00082bb044602e452f8b34802f003c547400980060af40bd8c87021204a400881070ee500060fd800b002e002400081ff003a00bc02b87d50fca00d42ec8227009100be001801d002e00240178003009600040ff8009002e016c01f843f0bea01bc019404b8006002400080170bb2045c01f40019106002400b8001003a015c028804b10f90146004801700020144547401d802e00242d0801c806b05b401a401d8006147c4a7828e800f023c48183068003000402c8009002e016c116867d0faa1f940da8483003a001c129405b8382000a000c00300b2005c00485d9022e08b433e87d30ece257c3ea801d08b6023412c82bf14d2220c4258131145a133c000885e80b3000c00e8017001216840138121003e01bc22d8c7d006d00ce63e8252805f1fa437e867d038208b200ec003002e0074017843e803b000c0048017003a00cc1c18396805f01bc01740578006147c33e8577045a0f6c03e815302850146001894f021d012e37a885e80930594001403f8c5e0122019c003128a0b8c0ad843c805f074421c4017805e0024317804b019219f43ea87e502c2120c01f852710f22bb400b819f086d00be025803f019219f43ea87e500660584241848b005e001e0018b690872001c21b404b971e000c004861d007e012c0e180510d8e2a8c02440518cfa1f543f280090096187412985d90091012e00180450c3a149c2d48085139e065414d878d011e199c51e800d035e06a414140498006149c6aa86250ba22f9c1e68128807f002401f80c90cfa1f543f28161009606f424180030a4e355433d8be7031a0122025c03f0012149c02581e10005012e01f80c90cfa1f4c4af800904ee012c00181ff0a4e35544418be701da04c2025c0030a4e322c6438cd713ad00fe00480030c3a149c01f8ad117ce04a43c6818d0b520f3449a402f912200bc430401d8a4e00740ef811a805f1bd444540278006147c6d14009804e018401780090096009c05d800309ba01b44ba88cf16d2110c63e8365095e28f45438389019a07bc0388350804f114c439804b004e14fc0014027805e016c33e805110f61f543d4802710f10146017887c809f2da4001404b8372017c004804b151e000c01b81fe80970024017804b04521f543f2803303fd012e001802f001207fc1f5867d0faa1f940f1803381220582017c045001100b601b8a8e804332b4001401782da06d2004c1fb0012220c43d8003004229a400b885f10960924693871b103d008643d80030c7e008400b85310e3600b442f8873103e05b4210858902e206d433e830d061e1f543e986fd09f6257c06181970162094405682df02fa1c52016c003002e064c1904021804200260258a69001100860018017004222ec438802d10ba29a41248d270e3620c2010c87b0042012c53480170a4217a401780330fe900be0d884f5026228b4086860b0c320a742e885cf0df606240cd80eb005e074c0e481a501c2007a010ca8f00060084441804f0b0e21ea027c04b14d2023c00b867d0fa6257c069860b0449012e00b802d8a4200b2010c19d16d20082020c5870b3e20a2018c07b005900860d88021033a06ea016ca370005005e00b8b8e80571764631866a804306740108438802f005c0fd40298006053c0a28c4b0431009e0bc85db0906015a00bc85f002e220c43d80a110f1005e0b78016804306c43b18cd303c9005e00b8021016a00b40358041013e0304097857b0cfa1f543e9895f0ece034c385845d0001008642f8003002e21ec43c8883158e212c2bd8b690492120c010830f02e1008633e87d50fca03e43e9876712be1f6c3db8021031603d44284017802e027c007802508ba02fa00bc0170372009600181871325005e00185610cfa1f6c3db82bd049a009442f8017060a36241408003028a0252012c003158e21ec0a58878802f19f40b887d50fb61f4c243848f0f6e257c45088a90116227a007c003057a0934564867b174a17cc08287730422343406c805280170984001c0a5106e07ec007887d0b32003c43e800b01fe005c28f867d0faa1f94001885f00960094425802902da025c01a88830bb2019c14c862f0062009c06f89288053009442580ff001e19f43ea87e510fa012c43980e50006217c3e9876712be1f6c3e2805100b2002c0ff8883009e06ac014829301ce237c015887707ce166c2ec8455050e2012025c0ff001e19f43ea800310be21f400b8089004a212c04b804b1105009607f867d0faa000c012885e811303fc00b800b001e19f43ea800310be21f43f287d30ece257c0ff823d1106212c02781ab01ce03dc43b40518486217c120884b004b1e9c005c0a5171e07ec43d800f10fa009406b88d50faa) (ReplayFast.packedGroup 5 0x6c0188b8e8037006c5c7402396f6176c572401b800e000400e8023009e10e421d8c7d095e00fc01785fb0131001e003800f80a60002003ca8f001e001c00080510046006c0128439087634c42c5807103a2120c02d81b50bb2012a007c007010e00040518b031105001e003800100f2003a001c0db000501860b98002806f0414001401b806e000a005c00b0035015602a800280bf1c6c001405b8226000a02cc1a30005015e2f9800280a72abc00140518616000a027c0cd00050136363800280971f44001404993ee000a01fc1ef000500f60a08002806b095c001403386ee000a017cadf000500b6057800280570c6c001402780de000a011c06d0005008613f8002803b093c001401784fa000a00ac27b0005004e0a9800280230af4001400f80060004127800f03222a3a007c007000201e40084007800e000400e800f006202ea007c05f000f000400e8007001e114c0188890801f27b4003c0030002093c00e8021002600542bb8041001e000c00e8001049e008400a80410a3e15dc0138007135217f40348adf0a9a057c547401580060004127801d0042004c00a85a1005a003e007802b125a000c2d0851f049e00844e78177052e005c2b98dc30c52085c06a89a9004500ae001851f0b42368c0368c7c801f000c2d0851f049e0afc0df89430bfa003c0e34015800600ac000824f003a0084016802f006234c400a88728063000c03688cf01e20e146da402f80060004127801d00420afc03d81bf0bfa051c0c38bff009a359c09689e0805b00ac00e802d000500ae0018001049e0074010802b1a6219f43e9895f005e00c4069860b0a420bdc085403180020cc4001824f016e0fb4085402f803a023c54780030002093c010806d119e2da40aa81d1135100ae01880028043000c164815300e6008200cc8210b12222200ac67d00161f543f28c330f3a07b4210848b0f1e1f4c4af87710dfa000416d884b10f6006404e81f9032e005426788df0ef20c5200ecb8f00060074008800100da013c001824f18960c640f78bd3039e05244d6822b00aa0dbc212401d802200ac009802f00060afc03f8bff0106088c00e402f80060afc000824f028e2cac0418223009a2eb42248b71127224da00ecd910a09006600581ed00020b6c439887b10961c5c21081f9032e027406780cb099e10cc068815711bd004654780110056000c03680010872233c1ef81c515be0e2400c815880232a3c001806d0006000412784390876077c08c400f868618ea006c003049e0ddc05b81a503d601dc0c4826c8013000c0a2812a800300341ed80030002003402182bb007a0022006c0090002)) (q (ReplayFast.packedGroup 4 0x16000801d13720012001c0130b5e000c13889a9004e00ba002c1fb0002014c006800503fe0024003800b0576008c0b681b68017002400280070576002c43c8001003a19ec288801480170004003801d0cf60044005852d0a5e25d40558034801b0114002c005000e117c0cc4005971e0004004801d000a0134551801b0302007c2418439086e0034297806303ae1ac400b89ac8037000400e8ba515920152002c001003600240028091003f002400380ab0576000400e81b702e21764182803715fe26b42fd802c800b023c000801b003a2e941328ac9000a343405980751546318c02e8665088a0ff4101401b803a019405b802b08e2012405e81cf02b5003602c801f039e0262004cb8f001a000400e867b000e0024296804300ae2e4c0da4015836a19f424187d5007210da006c475001a0004003801d001619ec2968057002231f44ba820d00790046022803a801b21f4006800700020024021400d801a21ec00080330002002433e87d312be1f6c3db87d5000e0074441880510f2212c0cb85e5002211f4063848f02e20c1422e887718fa00a40108001003a00540304011899e0cec0624009803a00440048a3504ca14b401b829f00ae0972006c87d0002001c00e800d0066019405b802b003e0bf401381d101d1001e0fd8001000e) (ReplayFast.packedGroup 1 0xa5001e00040018005000e0da42c080468007000400180050032001c08183688007017c0044001800a0fac00480050002000c02040098ac2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2441140 : (runProg 6 (evenMask 217) (s2441140,get4 s2441140 0) p2441140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h53 h58 h59 h64 h96 h100 h105 h107 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u36 := (R (R (R Z4090 u32 32) u96 96) u100 100)
  have u117 := (R (R (R Z4097 u32 32) u53 53) u96 96)
  have good : Claims4 f s2441140 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4017,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1103 70),(R u71 Z1997 71),Z2793⟩,⟨⟨(R u107 Z507 107),(R (R Z4100 u32 32) u96 96),(R u107 Z507 107),(R u107 Z507 107)⟩,(R Z1318 u122 122),(R (R Z2328 u105 105) u125 125),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨(R u71 Z723 71),(R Z1479 u125 125),Z2471,Z3339⟩,⟨Z939,Z1725,Z2652,Z3613⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4037,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1152 71),(R u57 Z2070 57),(R u117 Z2835 117)⟩,⟨⟨(R Z578 u108 108),Z4141,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1372 u123 123),Z2358,Z3198⟩,⟨(R u1 Z811 1),Z1517,(R u121 (R u117 Z2519 117) 121),Z3413⟩,⟨Z974,(R u36 Z1803 36),Z2674,Z3762⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4059,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1220 57),(R u107 Z2214 107),Z2860⟩,⟨⟨(R Z627 u69 69),Z4164,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1405,Z2381,(R (R Z3258 u123 123) u125 125)⟩,⟨(R Z868 u2 2),Z1571,Z2571,Z3508⟩,⟨Z1004,(R Z1900 u69 69),(R u117 Z2729 117),Z3827⟩⟩,⟨⟨⟨Z451,Z4079,Z451,Z451⟩,Z1269,Z2276,Z2902⟩,⟨(R u70 Z674 70),Z1440,Z2416,(R Z3313 u96 96)⟩,⟨Z898,(R u1 Z1650 1),(R Z2618 u59 59),Z3568⟩,⟨(R u6 Z1067 6),(R u70 Z1950 70),Z2768,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4023,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1122 7),(R u71 Z2003 71),Z2805⟩,⟨⟨(R u107 Z519 107),Z4117,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1322,Z2333,(R (R Z3104 u108 108) u122 122)⟩,⟨(R u71 Z730 71),Z1487,(R Z2484 u108 108),Z3375⟩,⟨(R Z948 u67 67),(R (R Z1742 u66 66) u100 100),Z2656,Z3670⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4042,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1158,(R u57 Z2083 57),Z2839⟩,⟨⟨Z590,Z4146,Z590,Z590⟩,Z1377,Z2362,(R (R Z3207 u122 122) u125 125)⟩,⟨(R u65 Z826 65),(R Z1529 u96 96),(R u121 Z2528 121),Z3425⟩,⟨Z978,(R u36 Z1812 36),Z2680,Z3776⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4063,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u57 Z1229 57),(R (R (R u107 Z2221 107) u108 108) u123 123),(R Z2880 u64 64)⟩,⟨(R u6 Z638 6),Z1415,Z2390,(R (R Z3263 u123 123) u125 125)⟩,⟨Z876,Z1576,Z2580,Z3515⟩,⟨(R u117 Z1034 117),(R u6 Z1923 6),(R u117 Z2739 117),Z3833⟩⟩,⟨⟨⟨Z459,Z4084,Z459,Z459⟩,(R Z1292 u58 58),Z2299,Z2908⟩,⟨Z682,Z1454,(R u107 Z2421 107),Z3317⟩,⟨Z905,(R u65 Z1676 65),Z2630,Z3574⟩,⟨(R u6 Z1074 6),(R u7 Z1965 7),(R u117 Z2780 117),Z3876⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z4028,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R u7 Z1129 7),(R u36 Z2023 36),Z2813⟩,⟨⟨(R u44 Z543 44),Z4122,(R u44 Z543 44),(R u44 Z543 44)⟩,(R Z1348 u59 59),Z2341,(R u57 Z3117 57)⟩,⟨Z772,Z1499,Z2488,Z3382⟩,⟨Z952,Z1746,Z2660,Z3710⟩⟩,⟨⟨⟨Z368,Z4047,Z368,Z368⟩,(R (R Z1187 u8 8) u32 32),(R u44 Z2130 44),(R u117 Z2844 117)⟩,⟨⟨Z610,Z4151,Z610,Z610⟩,Z1384,Z2367,Z3231⟩,⟨(R u65 Z834 65),Z1534,Z2541,Z3446⟩,⟨Z987,(R (R Z1875 u5 5) u53 53),Z2688,Z3784⟩⟩,⟨⟨⟨Z427,Z4069,Z427,Z427⟩,(R u121 Z1251 121),(R u44 Z2236 44),(R Z2885 u64 64)⟩,⟨(R u6 Z651 6),(R Z1422 u96 96),(R Z2404 u43 43),Z3295⟩,⟨Z884,(R Z1582 u96 96),(R Z2589 u122 122),Z3522⟩,⟨Z1041,(R u70 Z1935 70),(R (R u117 Z2748 117) u125 125),Z3854⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4089,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1297,Z2304,(R u57 Z2926 57)⟩,⟨(R u7 Z701 7),Z1462,(R u107 Z2427 107),Z3321⟩,⟨(R Z924 u3 3),(R Z1687 u105 105),(R Z2642 u123 123),Z3591⟩,⟨(R u70 Z1089 70),(R u7 Z1976 7),(R u117 Z2784 117),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4032,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1144 71),Z2051,Z2824⟩,⟨⟨Z565,Z4137,Z565,Z565⟩,Z1362,Z2348,Z3178⟩,⟨(R (R Z790 u72 72) u96 96),Z1512,(R u57 Z2502 57),Z3388⟩,⟨Z964,(R u107 Z1786 107),(R u36 Z2664 36),Z3746⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4052,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1202,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2849⟩,⟨⟨Z618,Z4156,Z618,Z618⟩,Z1391,Z2372,Z3245⟩,⟨Z847,Z1552,(R Z2565 u58 58),Z3495⟩,⟨Z1000,Z1889,(R Z2697 u100 100),Z3816⟩⟩,⟨⟨⟨Z440,Z4074,Z440,Z440⟩,(R u121 Z1258 121),(R u44 (R u36 Z2240 36) 44),Z2893⟩,⟨(R u70 Z667 70),(R Z1427 u96 96),Z2412,Z3302⟩,⟨(R Z894 u66 66),Z1586,Z2594,Z3550⟩,⟨(R Z1051 u69 69),(R u70 Z1944 70),Z2753,Z3861⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u43 43),(R (R Z4095 u32 32) u96 96),(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,Z1307,(R (R Z2323 u105 105) u125 125),(R u121 Z2943 121)⟩,⟨(R u71 Z714 71),Z1471,(R u44 Z2440 44),Z3327⟩,⟨Z931,(R u36 Z1705 36),Z2648,Z3599⟩,⟨(R u70 Z1097 70),(R u71 Z1988 71),(R u117 Z2788 117),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4018,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1105,(R u71 Z1999 71),Z2794⟩,⟨⟨(R u107 Z510 107),(R (R Z4101 u32 32) u96 96),(R u107 Z510 107),(R u107 Z510 107)⟩,(R Z1319 u122 122),Z2329,(R (R Z3100 u122 122) u123 123)⟩,⟨(R u71 Z726 71),(R Z1480 u125 125),Z2477,Z3341⟩,⟨Z942,Z1727,(R u36 Z2653 36),Z3620⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4039,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1153 71),(R u57 Z2072 57),(R u117 Z2836 117)⟩,⟨⟨(R Z579 u108 108),Z4143,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1373 u123 123),Z2359,Z3200⟩,⟨Z814,Z1525,(R u121 Z2522 121),Z3415⟩,⟨Z975,(R u44 (R u36 Z1804 36) 44),Z2675,Z3763⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4060,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u57 Z1223 57),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z2863⟩,⟨⟨(R Z628 u69 69),Z4165,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1409,Z2382,(R (R Z3259 u123 123) u125 125)⟩,⟨Z872,Z1572,Z2573,Z3509⟩,⟨(R (R Z1027 u5 5) u53 53),(R u6 Z1915 6),(R u117 Z2730 117),Z3828⟩⟩,⟨⟨⟨Z453,Z4081,Z453,Z453⟩,Z1274,Z2280,Z2904⟩,⟨(R u70 Z676 70),Z1450,Z2418,(R Z3314 u96 96)⟩,⟨Z900,(R u1 Z1656 1),(R Z2619 u59 59),Z3569⟩,⟨(R u6 Z1069 6),(R u70 Z1951 70),Z2770,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4024,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1124 7),(R u71 Z2004 71),Z2806⟩,⟨⟨(R Z521 u67 67),Z4119,(R Z521 u67 67),(R Z521 u67 67)⟩,(R Z1344 u59 59),Z2335,(R u57 Z3106 57)⟩,⟨(R u71 Z732 71),Z1488,Z2485,Z3376⟩,⟨(R Z949 u67 67),(R (R Z1743 u66 66) u100 100),(R u36 Z2657 36),Z3675⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4044,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1170,Z2117,Z2840⟩,⟨⟨Z596,Z4147,Z596,Z596⟩,Z1378,Z2363,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u65 Z828 65),(R Z1530 u96 96),(R u121 Z2529 121),Z3441⟩,⟨Z979,Z1852,Z2682,Z3778⟩⟩,⟨⟨⟨(R Z417 u105 105),(R (R Z4064 u32 32) u96 96),(R Z417 u105 105),(R Z417 u105 105)⟩,(R u57 Z1234 57),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R Z2881 u64 64)⟩,⟨(R u6 Z641 6),Z1416,Z2392,Z3291⟩,⟨Z878,Z1578,Z2583,Z3517⟩,⟨Z1035,(R u6 Z1924 6),(R u117 Z2742 117),Z3835⟩⟩,⟨⟨⟨Z460,Z4086,Z460,Z460⟩,(R Z1293 u58 58),Z2300,Z2909⟩,⟨Z686,Z1456,Z2422,Z3318⟩,⟨Z907,(R u65 Z1679 65),Z2636,Z3575⟩,⟨(R u6 Z1076 6),(R u7 Z1967 7),(R u117 Z2781 117),Z3877⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z4029,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R u7 Z1130 7),Z2025,Z2814⟩,⟨⟨Z554,Z4132,Z554,Z554⟩,Z1351,Z2343,(R u57 Z3118 57)⟩,⟨Z778,Z1500,(R u57 Z2490 57),Z3384⟩,⟨Z953,(R u36 Z1752 36),(R u36 Z2661 36),Z3733⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4048,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1189 u8 8) u32 32),(R Z2142 u58 58),(R u117 Z2845 117)⟩,⟨⟨Z612,Z4152,Z612,Z612⟩,Z1385,Z2368,(R (R Z3232 u59 59) u64 64)⟩,⟨(R u65 Z835 65),Z1547,Z2548,Z3477⟩,⟨Z992,Z1879,Z2691,Z3786⟩⟩,⟨⟨⟨Z431,Z4070,Z431,Z431⟩,(R u121 Z1252 121),(R u44 (R u36 Z2237 36) 44),Z2887⟩,⟨(R u6 Z653 6),(R Z1423 u96 96),(R u107 Z2409 107),Z3296⟩,⟨Z886,(R Z1583 u96 96),(R Z2591 u122 122),Z3524⟩,⟨(R u117 Z1043 117),(R u70 Z1938 70),(R (R u117 Z2750 117) u125 125),Z3858⟩⟩,⟨⟨⟨(R Z469 u66 66),(R (R Z4091 u32 32) u96 96),(R Z469 u66 66),(R Z469 u66 66)⟩,Z1298,Z2306,(R u57 Z2927 57)⟩,⟨(R u7 Z703 7),Z1465,Z2432,Z3323⟩,⟨Z926,Z1693,(R Z2644 u123 123),Z3593⟩,⟨(R u70 Z1091 70),(R u7 Z1977 7),(R u117 Z2785 117),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4033,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1146 71),(R (R Z2059 u72 72) u100 100),(R Z2829 u53 53)⟩,⟨⟨(R Z575 u108 108),Z4138,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1365,Z2351,(R (R Z3179 u58 58) u64 64)⟩,⟨(R u1 Z798 1),Z1513,(R u57 Z2503 57),Z3390⟩,⟨Z966,(R u107 Z1789 107),Z2665,Z3752⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4055,(R u1 Z386 1),(R u1 Z386 1)⟩,(R (R Z1210 u72 72) u96 96),(R (R (R Z2167 u105 105) u108 108) u122 122),Z2850⟩,⟨⟨Z619,Z4157,Z619,Z619⟩,Z1395,Z2374,Z3246⟩,⟨Z854,Z1553,(R Z2567 u58 58),Z3500⟩,⟨Z1001,(R u117 Z1890 117),(R Z2698 u100 100),Z3823⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4075,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u121 Z1260 121),(R u44 (R u36 Z2241 36) 44),Z2896⟩,⟨(R u70 Z668 70),Z1428,(R u107 Z2413 107),Z3304⟩,⟨(R Z895 u66 66),Z1640,Z2601,Z3563⟩,⟨Z1057,(R u70 Z1946 70),Z2764,Z3862⟩⟩,⟨⟨⟨Z503,(R (R Z4096 u32 32) u96 96),Z503,Z503⟩,Z1309,(R (R Z2325 u105 105) u125 125),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨(R u71 Z717 71),(R Z1476 u125 125),(R Z2459 u64 64),Z3328⟩,⟨Z933,(R u36 Z1707 36),Z2649,Z3602⟩,⟨(R u70 Z1099 70),(R u71 Z1991 71),Z2790,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z4019 u32 32) u96 96),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1118 7),(R u71 Z2000 71),Z2796⟩,⟨⟨(R u107 Z513 107),Z4115,(R u107 Z513 107),(R u107 Z513 107)⟩,(R Z1320 u122 122),Z2331,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨(R u71 Z727 71),Z1481,(R Z2482 u108 108),Z3372⟩,⟨(R Z945 u67 67),Z1736,Z2654,Z3661⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4040,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1155 71),(R u57 Z2074 57),Z2837⟩,⟨⟨Z580,Z4144,Z580,Z580⟩,(R Z1374 u123 123),Z2360,(R (R Z3205 u122 122) u125 125)⟩,⟨(R u65 Z821 65),Z1526,(R u121 Z2523 121),Z3417⟩,⟨Z976,(R u36 Z1806 36),Z2677,Z3765⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4061,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1225 57),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z2871⟩,⟨⟨(R Z630 u69 69),Z4166,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1410,Z2385,(R (R Z3260 u123 123) u125 125)⟩,⟨Z873,Z1573,Z2577,Z3510⟩,⟨(R (R Z1028 u5 5) u53 53),(R u6 Z1918 6),(R u117 Z2733 117),Z3829⟩⟩,⟨⟨⟨Z454,Z4082,Z454,Z454⟩,Z1277,Z2283,Z2906⟩,⟨(R u70 Z677 70),Z1451,(R u107 Z2419 107),(R Z3315 u96 96)⟩,⟨Z902,(R u65 Z1670 65),Z2623,Z3570⟩,⟨(R u6 Z1071 6),Z1952,Z2771,Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4025,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1126 7),(R u36 Z2017 36),Z2811⟩,⟨⟨Z527,Z4120,Z527,Z527⟩,(R Z1345 u59 59),Z2337,(R u57 Z3111 57)⟩,⟨Z739,Z1490,(R Z2486 u108 108),Z3378⟩,⟨(R Z950 u67 67),(R Z1744 u66 66),Z2658,Z3684⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4045,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1176,Z2124,Z2841⟩,⟨⟨Z599,Z4149,Z599,Z599⟩,Z1379,Z2365,(R Z3210 u122 122)⟩,⟨(R u65 Z830 65),(R Z1531 u96 96),(R u121 (R u117 Z2531 117) 121),Z3443⟩,⟨Z981,Z1857,Z2684,Z3780⟩⟩,⟨⟨⟨Z421,Z4066,Z421,Z421⟩,(R u121 Z1246 121),(R u44 (R u36 Z2234 36) 44),(R Z2883 u64 64)⟩,⟨(R u6 Z642 6),Z1417,Z2396,Z3292⟩,⟨Z880,Z1579,Z2586,Z3519⟩,⟨(R u117 Z1037 117),(R u6 Z1925 6),(R u117 Z2745 117),Z3837⟩⟩,⟨⟨⟨Z463,Z4087,Z463,Z463⟩,(R Z1294 u58 58),Z2301,Z2910⟩,⟨(R u7 Z697 7),Z1457,Z2424,Z3319⟩,⟨Z913,(R u65 Z1682 65),Z2639,Z3577⟩,⟨(R u6 Z1077 6),(R u7 Z1968 7),(R u117 Z2782 117),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4030,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1139 71),(R u36 Z2028 36),Z2815⟩,⟨⟨Z556,Z4133,Z556,Z556⟩,Z1356,Z2345,(R u57 Z3124 57)⟩,⟨(R (R Z786 u72 72) u96 96),(R Z1502 u32 32),(R u57 Z2496 57),Z3385⟩,⟨Z955,(R u107 Z1783 107),Z2662,Z3735⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4049,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1190,Z2161,(R u117 Z2846 117)⟩,⟨⟨Z613,Z4154,Z613,Z613⟩,Z1389,Z2369,(R (R Z3233 u59 59) u64 64)⟩,⟨Z840,Z1549,(R Z2562 u58 58),Z3479⟩,⟨Z993,(R u117 Z1884 117),(R Z2694 u100 100),Z3787⟩⟩,⟨⟨⟨Z433,Z4071,Z433,Z433⟩,(R u121 Z1255 121),(R u44 (R u36 Z2238 36) 44),Z2890⟩,⟨(R u70 Z661 70),(R Z1424 u96 96),Z2410,Z3298⟩,⟨Z889,(R Z1584 u96 96),(R Z2592 u122 122),Z3545⟩,⟨(R u117 Z1045 117),(R u70 Z1940 70),(R (R u117 Z2751 117) u125 125),Z3859⟩⟩,⟨⟨⟨(R Z472 u66 66),(R (R Z4093 u32 32) u96 96),(R Z472 u66 66),(R Z472 u66 66)⟩,Z1301,Z2311,(R u57 Z2928 57)⟩,⟨(R u7 Z704 7),Z1466,Z2435,Z3324⟩,⟨Z928,(R u36 Z1696 36),(R Z2646 u123 123),Z3596⟩,⟨(R u70 Z1093 70),(R u7 Z1978 7),(R u117 Z2786 117),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4034,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1148 71),(R (R Z2060 u72 72) u100 100),(R u117 Z2833 117)⟩,⟨⟨(R Z576 u108 108),Z4139,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1370 u123 123),Z2356,(R (R Z3180 u58 58) u64 64)⟩,⟨(R u1 Z802 1),Z1514,(R Z2511 u53 53),Z3408⟩,⟨Z969,(R (R Z1795 u67 67) u100 100),(R u36 Z2666 36),Z3756⟩⟩,⟨⟨⟨Z391,Z4056,Z391,Z391⟩,(R (R Z1213 u72 72) u96 96),(R (R Z2168 u105 105) u122 122),Z2857⟩,⟨⟨Z622,Z4162,Z622,Z622⟩,Z1403,Z2377,Z3247⟩,⟨Z856,(R Z1555 u32 32),Z2568,Z3501⟩,⟨Z1002,(R u117 Z1892 117),(R Z2699 u100 100),Z3824⟩⟩,⟨⟨⟨Z448,Z4076,Z448,Z448⟩,(R u121 Z1261 121),(R u44 Z2242 44),Z2897⟩,⟨(R u70 Z670 70),Z1431,(R u107 Z2414 107),Z3307⟩,⟨(R Z896 u66 66),(R u1 Z1647 1),(R Z2615 u59 59),Z3564⟩,⟨(R u6 Z1063 6),(R u70 Z1947 70),Z2765,Z3864⟩⟩,⟨⟨⟨(R u107 Z504 107),(R (R Z4098 u32 32) u96 96),(R u107 Z504 107),(R u107 Z504 107)⟩,Z1312,(R Z2326 u125 125),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨(R u71 Z720 71),(R Z1477 u125 125),Z2463,Z3333⟩,⟨Z935,Z1710,(R u36 Z2650 36),Z3608⟩,⟨(R u70 Z1100 70),(R u71 Z1993 71),Z2791,Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4021,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1120 7),(R u71 Z2002 71),Z2797⟩,⟨⟨(R u107 Z516 107),Z4116,(R u107 Z516 107),(R u107 Z516 107)⟩,(R Z1321 u122 122),Z2332,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨(R u71 Z729 71),Z1486,(R Z2483 u108 108),Z3373⟩,⟨(R Z947 u67 67),(R (R Z1741 u66 66) u100 100),(R u36 Z2655 36),Z3663⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4041,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1156 71),(R u57 Z2081 57),Z2838⟩,⟨⟨Z584,Z4145,Z584,Z584⟩,Z1375,Z2361,(R (R Z3206 u122 122) u125 125)⟩,⟨(R u65 Z824 65),(R Z1528 u96 96),(R u121 (R u117 Z2525 117) 121),Z3424⟩,⟨Z977,(R u44 (R u36 Z1810 36) 44),Z2678,Z3775⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4062,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u57 Z1226 57),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z2875⟩,⟨⟨Z633,Z4167,Z633,Z633⟩,Z1411,Z2386,(R Z3261 u125 125)⟩,⟨Z875,Z1575,Z2579,Z3512⟩,⟨Z1032,(R u6 Z1920 6),(R u117 Z2736 117),Z3830⟩⟩,⟨⟨⟨Z457,Z4083,Z457,Z457⟩,(R Z1291 u58 58),Z2297,Z2907⟩,⟨(R u70 Z679 70),Z1453,(R u107 Z2420 107),(R Z3316 u96 96)⟩,⟨Z903,(R u65 Z1673 65),Z2626,Z3572⟩,⟨(R u6 Z1073 6),Z1958,(R Z2776 u53 53),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z4026,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u7 Z1127 7),Z2019,Z2812⟩,⟨⟨(R u44 Z542 44),Z4121,(R u44 Z542 44),(R u44 Z542 44)⟩,(R Z1346 u59 59),Z2339,(R u57 Z3112 57)⟩,⟨Z769,Z1491,(R Z2487 u108 108),Z3380⟩,⟨Z951,(R (R Z1745 u66 66) u100 100),(R u36 Z2659 36),Z3708⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4046,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R (R Z1184 u8 8) u32 32),Z2126,(R u117 Z2843 117)⟩,⟨⟨(R Z602 u5 5),Z4150,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1383,Z2366,Z3211⟩,⟨(R u65 Z832 65),(R Z1533 u96 96),(R u121 (R u117 Z2532 117) 121),Z3445⟩,⟨Z982,Z1863,Z2686,Z3783⟩⟩,⟨⟨⟨Z424,Z4068,Z424,Z424⟩,(R u121 Z1249 121),(R u44 Z2235 44),(R Z2884 u64 64)⟩,⟨(R u6 Z650 6),Z1421,Z2398,Z3293⟩,⟨Z882,(R Z1581 u96 96),(R Z2588 u122 122),Z3521⟩,⟨(R u117 Z1039 117),Z1926,(R (R u117 Z2747 117) u125 125),Z3839⟩⟩,⟨⟨⟨Z466,Z4088,Z466,Z466⟩,(R Z1295 u58 58),Z2302,Z2911⟩,⟨(R u7 Z700 7),Z1460,(R u107 Z2425 107),Z3320⟩,⟨Z916,(R u65 Z1685 65),(R Z2641 u123 123),Z3589⟩,⟨(R u70 Z1086 70),(R u7 Z1974 7),(R u117 Z2783 117),Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4031,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1142 71),Z2045,Z2823⟩,⟨⟨Z559,Z4134,Z559,Z559⟩,Z1360,Z2346,Z3158⟩,⟨(R (R Z789 u72 72) u96 96),(R Z1505 u32 32),(R u57 Z2497 57),Z3386⟩,⟨Z962,Z1784,(R u36 Z2663 36),Z3737⟩⟩,⟨⟨⟨(R u1 Z377 1),(R (R Z4050 u32 32) u96 96),(R u1 Z377 1),(R u1 Z377 1)⟩,Z1196,(R (R (R Z2164 u105 105) u108 108) u122 122),(R u117 Z2847 117)⟩,⟨⟨Z616,Z4155,Z616,Z616⟩,Z1390,Z2371,(R (R Z3234 u59 59) u64 64)⟩,⟨Z845,Z1550,(R Z2563 u58 58),Z3491⟩,⟨Z998,(R u117 Z1886 117),(R Z2696 u100 100),Z3789⟩⟩,⟨⟨⟨Z437,Z4073,Z437,Z437⟩,(R u121 Z1257 121),(R u44 Z2239 44),Z2891⟩,⟨(R u70 Z664 70),(R Z1426 u96 96),Z2411,Z3301⟩,⟨(R Z892 u66 66),(R Z1585 u96 96),(R Z2593 u122 122),Z3546⟩,⟨(R u117 Z1048 117),(R u70 Z1941 70),(R (R u117 Z2752 117) u125 125),Z3860⟩⟩,⟨⟨⟨Z474,(R (R Z4094 u32 32) u96 96),Z474,Z474⟩,Z1303,Z2317,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨(R u7 Z706 7),Z1468,(R u44 Z2436 44),Z3325⟩,⟨Z929,Z1701,Z2647,Z3598⟩,⟨(R u70 Z1095 70),Z1979,(R u117 Z2787 117),Z3884⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z4035 u32 32) u96 96),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1150 71),(R (R Z2063 u72 72) u100 100),(R u117 Z2834 117)⟩,⟨⟨(R Z577 u108 108),Z4140,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1371 u123 123),Z2357,(R (R Z3181 u58 58) u64 64)⟩,⟨(R u1 Z804 1),Z1516,(R u121 Z2516 121),Z3412⟩,⟨Z973,(R u36 Z1800 36),(R u36 Z2667 36),Z3757⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4057,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1216,(R (R Z2169 u108 108) u122 122),Z2859⟩,⟨⟨Z625,Z4163,Z625,Z625⟩,Z1404,Z2379,Z3257⟩,⟨Z860,(R Z1558 u32 32),Z2570,Z3505⟩,⟨Z1003,(R u117 Z1895 117),(R u117 Z2727 117),Z3826⟩⟩,⟨⟨⟨Z450,(R (R Z4077 u32 32) u96 96),Z450,Z450⟩,Z1263,(R u44 (R u36 Z2243 36) 44),Z2899⟩,⟨(R u70 Z673 70),Z1434,(R u107 Z2415 107),(R Z3312 u96 96)⟩,⟨(R Z897 u66 66),(R u1 Z1649 1),(R Z2616 u59 59),Z3566⟩,⟨(R u6 Z1065 6),(R u70 Z1949 70),Z2767,Z3866⟩⟩,⟨⟨⟨Z506,(R (R Z4099 u32 32) u96 96),Z506,Z506⟩,(R Z1317 u122 122),(R (R Z2327 u105 105) u125 125),Z3096⟩,⟨(R u71 Z721 71),(R Z1478 u125 125),Z2464,Z3335⟩,⟨Z937,Z1724,Z2651,Z3610⟩,⟨(R u70 Z1102 70),(R u71 Z1994 71),Z2792,Z4016⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2441140 ok2441140)
