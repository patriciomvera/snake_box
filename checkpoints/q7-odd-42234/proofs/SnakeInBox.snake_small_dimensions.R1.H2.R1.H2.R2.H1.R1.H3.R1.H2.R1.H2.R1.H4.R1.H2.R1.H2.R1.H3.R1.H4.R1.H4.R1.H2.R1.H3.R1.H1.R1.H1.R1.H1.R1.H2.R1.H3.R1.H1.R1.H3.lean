import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2472829 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 208915598770236) (lf 548869) (lf 548869)) (node (lf 127005338443943) (lf 14362386518) (lf 127005338443943) (lf 127005338443943)) (lf 6644342851) (lf 123709890928797)) (node (node (lf 1433745) (lf 3178773) (lf 1433745) (lf 1433745)) (node (lf 15906218149) (lf 12885426193) (lf 15906218149) (lf 15906218149)) (lf 12101424440460528091144) (lf 106993846205060452603936802)) (node (node (lf 118209782210711) (lf 3457347) (lf 118209782210711) (lf 118209782210711)) (node (lf 11363464594523139899412) (lf 126455917625396) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 15906611405) (lf 61030076801067)) (node (node (lf 8191210140627843104918) (lf 3441003) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570810909) (lf 128657222615126) (lf 68723570810909) (lf 68723570810909)) (lf 121510599237781) (lf 132507192090799))) (node (node (node (lf 73733) (lf 7382745150) (lf 73733) (lf 73733)) (node (lf 2751766537) (lf 16912523388) (lf 2751766537) (lf 2751766537)) (lf 55531042086981) (lf 12913153249393488019486)) (node (node (lf 1450129) (lf 3277089) (lf 1450129) (lf 1450129)) (node (lf 16040468655) (lf 15704342545) (lf 16040468655) (lf 16040468655)) (lf 119310502109321) (lf 127558718357668)) (node (node (lf 102815008792731) (lf 3244363) (lf 102815008792731) (lf 102815008792731)) (node (lf 12282282134) (lf 136351656640566) (lf 12282282134) (lf 12282282134)) (lf 14966972619) (lf 59930565189709)) (node (node (lf 2617548835) (lf 3539313) (lf 2617548835) (lf 2617548835)) (node (lf 9298023808194401697948) (lf 138553498501216) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 122610110881943) (lf 1657386792661942320))) (node (node (node (lf 1630343) (lf 3162371) (lf 1630343) (lf 1630343)) (node (lf 58827831894059) (lf 13422362631) (lf 58827831894059) (lf 58827831894059)) (lf 8412670172895966150788) (lf 1585320401457348640)) (node (node (lf 15944596496403) (lf 3457325) (lf 15944596496403) (lf 15944596496403)) (node (lf 91882494649641645491191824) (lf 1785880) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 129206509478091) (lf 127558852591782)) (node (node (lf 4093878293) (lf 3359063) (lf 4093878293) (lf 4093878293)) (node (lf 3557105689) (lf 117660629778496) (lf 3557105689) (lf 3557105689)) (lf 101553901350691461298487312) (lf 139104127639781)) (node (node (lf 55528894275619) (lf 3219847) (lf 55528894275619) (lf 55528894275619)) (lf 106115691372719) (lf 136904298930389) (lf 141303419314385))) (node (node (node (lf 1679505) (lf 3178761) (lf 1679505) (lf 1679505)) (node (lf 7315234859) (lf 16107044871) (lf 7315234859) (lf 7315234859)) (lf 118211393167559) (lf 123709622460577)) (node (node (lf 810733704834072708) (lf 3211577) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3557187619) (lf 123156577386536) (lf 3557187619) (lf 3557187619)) (lf 5436448837) (lf 136904835899561)) (node (node (lf 2214846487) (lf 3514795) (lf 2214846487) (lf 2214846487)) (node (lf 11584825526706189451290) (lf 131954818023496) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 5704933443) (lf 62129856929895)) (node (node (lf 8412490009117514285188) (lf 1089560) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691323553) (lf 53332555767837) (lf 140754200363224)))) (node (node (node (node (lf 9518817198302440767492) (lf 17249050861) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005875298467) (lf 15033475168) (lf 127005875298467) (lf 127005875298467)) (lf 13356277955) (lf 139103053717661)) (node (node (lf 1695879) (lf 3227927) (lf 1695879) (lf 1695879)) (node (lf 3288719403) (lf 14227767313) (lf 3288719403) (lf 3288719403)) (lf 1477224663142137864) (lf 59930162274341)) (node (node (lf 963870386419851398) (lf 3342661) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12148048020) (lf 138550545711156) (lf 12148048020) (lf 12148048020)) (lf 5436465223) (lf 13355929156955920744490)) (node (node (lf 53328528777241) (lf 3309933) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115557187741) (lf 15034171488) (lf 106115557187741) (lf 106115557187741)) (lf 120960776315028) (lf 131407411994799))) (node (node (node (lf 1122437) (lf 141304224751809) (lf 1122437) (lf 1122437)) (node (lf 128104447402149) (lf 196615) (lf 128104447402149) (lf 128104447402149)) (lf 117111478853827) (lf 123710025162959)) (node (node (lf 1812111379) (lf 3227941) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 16643981329) (lf 12819226791) (lf 12819226791)) (lf 8560262142083443769540) (lf 1612349146651181126)) (node (node (lf 102815008776339) (lf 3178833) (lf 102815008776339) (lf 102815008776339)) (node (lf 3691421737) (lf 116560715481146) (lf 3691421737) (lf 3691421737)) (lf 16040845519) (lf 68727060930661)) (node (node (lf 2886000675) (lf 3473779) (lf 2886000675) (lf 2886000675)) (node (lf 35738356244535) (lf 136354743648356) (lf 35738356244535) (lf 35738356244535)) (lf 999917878962077846) (lf 132507192107185))) (node (node (node (lf 756683911430455428) (lf 3227907) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 102815948431523) (lf 14362001415) (lf 102815948431523) (lf 102815948431523)) (lf 56629748359235) (lf 141302345490653)) (node (node (lf 46731190509587) (lf 3195187) (lf 46731190509587) (lf 46731190509587)) (node (lf 132504104607919) (lf 15704342552) (lf 132504104607919) (lf 132504104607919)) (lf 120410416439491) (lf 128108608659657)) (node (node (lf 10805813403) (lf 3490135) (lf 10805813403) (lf 10805813403)) (node (lf 8120705065) (lf 126456722931776) (lf 8120705065) (lf 8120705065)) (lf 132505178595529) (lf 139104396091621)) (node (node (lf 55528894341157) (lf 3441021) (lf 55528894341157) (lf 55528894341157)) (lf 864796144299327662) (lf 1117015867454570708) (lf 9445818464107210014896))) (node (node (node (lf 1679517) (lf 3244301) (lf 1679517) (lf 1679517)) (node (lf 4094009381) (lf 16912449543) (lf 4094009381) (lf 4094009381)) (lf 127007486173379) (lf 9445746397716005126304)) (node (node (lf 1237015) (lf 3506491) (lf 1237015) (lf 1237015)) (node (lf 3959840803) (lf 131952670539816) (lf 3959840803) (lf 3959840803)) (lf 7315497029) (lf 132506789159081)) (node (node (lf 6375596059) (lf 3391845) (lf 6375596059) (lf 6375596059)) (node (lf 35738222026805) (lf 14631469140) (lf 35738222026805) (lf 35738222026805)) (lf 12470386349580669698066) (lf 62129856897071)) (node (node (lf 1368103) (lf 12080685108) (lf 1368103) (lf 1368103)) (lf 141300197728433) (lf 68725718556701) (lf 140754200363224)))) (node (node (node (node (lf 1204359) (lf 16980484285) (lf 1204359) (lf 1204359)) (node (lf 8486322021408760414342) (lf 15436128358) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1613893) (lf 1826911)) (node (node (lf 927837191354318982) (lf 3424537) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228243499) (lf 1785873) (lf 4228243499) (lf 4228243499)) (lf 119311039013063) (lf 13134568224772871192612)) (node (node (lf 2214797335) (lf 3375433) (lf 2214797335) (lf 2214797335)) (node (lf 4228309031) (lf 116560447045686) (lf 4228309031) (lf 4228309031)) (lf 6375989319) (lf 131407546245291)) (node (node (lf 87046200935750735069642768) (lf 3285391) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115557138605) (lf 16107913328) (lf 106115557138605) (lf 106115557138605)) (lf 1761367) (lf 1080995317645164718))) (node (node (node (lf 1105927) (lf 141303956250849) (lf 1105927) (lf 1105927)) (node (lf 1044931881915957412) (lf 12080021511) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 125908377182403) (lf 1008928926708973774)) (node (node (lf 5570224147) (lf 3408169) (lf 5570224147) (lf 5570224147)) (node (lf 1450033) (lf 11274616856) (lf 1450033) (lf 1450033)) (lf 8560262142083443769480) (lf 13208364209366475784230)) (node (node (lf 1286173) (lf 3227987) (lf 1286173) (lf 1286173)) (node (lf 4362526745) (lf 125356808634426) (lf 4362526745) (lf 4362526745)) (lf 62127843434569) (lf 68727060930605)) (node (node (lf 87650737709102135901454371) (lf 3375481) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 4362592287) (lf 136354877866086) (lf 4362592287) (lf 4362592287)) (lf 122060220711062) (lf 141303419363505))) (node (node (node (lf 630801) (lf 3326211) (lf 630801) (lf 630801)) (node (lf 837765199746654370) (lf 15033171975) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630687883331) (lf 141302345490641)) (node (node (lf 46732801187861) (lf 3424565) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607913) (lf 98967321215016) (lf 132504104607913) (lf 132504104607913)) (lf 981897982156300482) (lf 132506789404841)) (node (node (lf 12684894365) (lf 3277151) (lf 12684894365) (lf 12684894365)) (node (lf 1531963) (lf 138551351017536) (lf 1531963) (lf 1531963)) (lf 132506252353741) (lf 139104396091565)) (node (node (lf 125905424130211) (lf 3383707) (lf 125905424130211) (lf 125905424130211)) (lf 860289795624386718) (lf 14967087323) (lf 9445818463007429755056))) (node (node (node (lf 385041) (lf 3162383) (lf 385041) (lf 385041)) (node (lf 11879686315) (lf 11274616849) (lf 11879686315) (lf 11879686315)) (lf 8486430125394151096454) (lf 7181475939)) (node (node (lf 47832446984211) (lf 3162431) (lf 47832446984211) (lf 47832446984211)) (node (lf 4094074931) (lf 102266661453876) (lf 4094074931) (lf 4094074931)) (lf 13758980293) (lf 8855486620552901755048)) (node (node (lf 10805829783) (lf 3359079) (lf 10805829783) (lf 10805829783)) (node (lf 33539064504365) (lf 128657088397396) (lf 33539064504365) (lf 33539064504365)) (lf 46734814781461) (lf 61030076833839)) (node (node (lf 56628003266595) (lf 12483338298) (lf 56628003266595) (lf 56628003266595)) (lf 1153027620231151792) (lf 123709890977997) (lf 2072763)))) (node (node (node (node (lf 1597587) (lf 901214) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 16107217008) (lf 26940786663461) (lf 26940786663461)) (lf 55531042021443) (lf 6510338127)) (node (node (lf 401425) (lf 3277083) (lf 401425) (lf 401425)) (node (lf 7449600047) (lf 15301640209) (lf 7449600047) (lf 7449600047)) (lf 119310502125705) (lf 128108474179749)) (node (node (lf 1269787) (lf 3490121) (lf 1269787) (lf 1269787)) (node (lf 11437260579116744491030) (lf 125356540198966) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14027448519) (lf 62129722712165)) (node (node (lf 864779649745649808) (lf 3441009) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 139101174472861) (lf 126458870415456) (lf 139101174472861) (lf 139101174472861)) (lf 1540282755446358038) (lf 1657386792662171728))) (node (node (node (lf 581639) (lf 1157563659344281824) (lf 581639) (lf 581639)) (node (lf 1044931881915941000) (lf 12482723847) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 125908377247941) (lf 1004422578034032798)) (node (node (lf 10403094675) (lf 3162411) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446957) (lf 12885426200) (lf 62126769446957) (lf 62126769446957)) (lf 1486246156383649867) (lf 131407143297191)) (node (node (lf 6241361947) (lf 3424597) (lf 6241361947) (lf 6241361947)) (node (lf 8120623129) (lf 136351925076026) (lf 8120623129) (lf 8120623129)) (lf 62128917192781) (lf 132507057873125)) (node (node (lf 93469629776035) (lf 3473785) (lf 93469629776035) (lf 93469629776035)) (node (lf 4228309039) (lf 138554169589866) (lf 4228309039) (lf 4228309039)) (lf 123709622509769) (lf 132507057856689))) (node (node (node (lf 630829) (lf 3482023) (lf 630829) (lf 630829)) (node (lf 1053944579064422562) (lf 15435874311) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 98531217821735768159698950) (lf 141302345474265)) (node (node (lf 99516339626131) (lf 3424567) (lf 99516339626131) (lf 99516339626131)) (node (lf 8855301943827497287824) (lf 109962437656616) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 5436448843) (lf 136905372803301)) (node (node (lf 14832607389) (lf 3408225) (lf 14832607389) (lf 14832607389)) (node (lf 34638576050203) (lf 123158724870216) (lf 34638576050203) (lf 34638576050203)) (lf 8855446076609906966672) (lf 9298240007368016167084)) (node (node (lf 125905692598437) (lf 1187845) (lf 125905692598437) (lf 125905692598437)) (lf 11806208975238779502624) (lf 999920078253801626) (lf 203416228479026))) (node (node (node (lf 647175) (lf 3293455) (lf 647175) (lf 647175)) (node (lf 11879686309) (lf 12214255633) (lf 11879686309) (lf 11879686309)) (lf 1646665) (lf 6913024067)) (node (node (lf 84023517546408279781031942) (lf 3473729) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 29140480991253) (lf 117659824472116) (lf 29140480991253) (lf 29140480991253)) (lf 14832771277) (lf 1925227)) (node (node (lf 12819095707) (lf 3506535) (lf 12819095707) (lf 12819095707)) (node (lf 68723839311925) (lf 14631485526) (lf 68723839311925) (lf 68723839311925)) (lf 1531270608053633044) (lf 7449927727)) (node (node (lf 88859811120685952352403462) (lf 13422862408) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1153027620096835744) (lf 139103053766869) (lf 138554170359994))))) (node (node (node (node (node (lf 286739) (lf 208915598639164) (lf 286739) (lf 286739)) (node (lf 127005875314855) (lf 1785861) (lf 127005875314855) (lf 127005875314855)) (lf 5033746499) (lf 139103322218701)) (node (node (lf 1695889) (lf 3195157) (lf 1695889) (lf 1695889)) (node (lf 15906349229) (lf 12886089792) (lf 15906349229) (lf 15906349229)) (lf 12101424440460528091144) (lf 1876069)) (node (node (lf 819742003734659206) (lf 3178821) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 103915996881045) (lf 128654940913716) (lf 103915996881045) (lf 103915996881045)) (lf 8707854109071898132676) (lf 13355938164705535475786)) (node (node (lf 1318945) (lf 3457387) (lf 1318945) (lf 1318945)) (node (lf 95507501207548606221221916) (lf 131955757547606) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 119311307415701) (lf 132507192058063))) (node (node (node (lf 172037) (lf 7382745150) (lf 172037) (lf 172037)) (node (lf 10920688686960707141640) (lf 1187847) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 97926090784102505085681668) (lf 123710025195735)) (node (node (lf 1712273) (lf 3424547) (lf 1712273) (lf 1712273)) (node (lf 11745452199) (lf 15704662122) (lf 11745452199) (lf 11745452199)) (lf 128106595131529) (lf 129757741613220)) (node (node (lf 120407194837147) (lf 3293515) (lf 120407194837147) (lf 120407194837147)) (node (lf 104465886920854) (lf 138550679928886) (lf 104465886920854) (lf 104465886920854)) (lf 16040714443) (lf 59930565189677)) (node (node (lf 2885984291) (lf 3359091) (lf 2885984291) (lf 2885984291)) (node (lf 9298023808194401632412) (lf 126459138850916) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 119311441649815) (lf 1657386792527724592))) (node (node (node (lf 40134926082057) (lf 3187075) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827831861283) (lf 13422878792) (lf 58827831861283) (lf 58827831861283)) (lf 8412670172896167501956) (lf 12986944728738600452128)) (node (node (lf 29138736029715) (lf 3178801) (lf 29138736029715) (lf 29138736029715)) (node (lf 91882494649641645356941328) (lf 15033171992) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 120410282221763) (lf 130857387475110)) (node (node (lf 6241361941) (lf 3408215) (lf 6241361941) (lf 6241361941)) (node (lf 8120606761) (lf 14631305280) (lf 8120606761) (lf 8120606761)) (lf 114912858317001) (lf 130307900350669)) (node (node (lf 29140078370853) (lf 3375485) (lf 29140078370853) (lf 29140078370853)) (lf 106115691372703) (lf 136903762026697) (lf 141303419314353))) (node (node (node (lf 1417349) (lf 3211529) (lf 1417349) (lf 1417349)) (node (lf 3288703013) (lf 16107233392) (lf 3288703013) (lf 3288703013)) (lf 127007486189767) (lf 9445746397716005191888)) (node (node (lf 954848892909928580) (lf 3359035) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3557187603) (lf 125355600674856) (lf 3557187603) (lf 3557187603)) (lf 6241787981) (lf 128108474212521)) (node (node (lf 4228128799) (lf 3195235) (lf 4228128799) (lf 4228128799)) (node (lf 11584834533905444192282) (lf 136352864600136) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 5704933395) (lf 7584211051)) (node (node (lf 8412526037914533249156) (lf 11274616837) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 141300197744817) (lf 68725987057741) (lf 17181909224)))) (node (node (node (node (lf 1204357) (lf 17249050845) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 15301640197) (lf 127005875364007) (lf 127005875364007)) (lf 13624713411) (lf 8265136760400524181660)) (node (node (lf 1433759) (lf 3277079) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 14228267092) (lf 4228259887) (lf 4228259887)) (lf 114912455614661) (lf 1603340847750594628)) (node (node (lf 18143619768341) (lf 3211591) (lf 18143619768341) (lf 18143619768341)) (node (lf 103366241058964) (lf 102266795671606) (lf 103366241058964) (lf 103366241058964)) (lf 6376005711) (lf 13355938164155175485482)) (node (node (lf 53330676293661) (lf 3342701) (lf 53330676293661) (lf 53330676293661)) (node (lf 139101174472891) (lf 15302606948) (lf 139101174472891) (lf 139101174472891)) (lf 118761551593620) (lf 1080995317913796814))) (node (node (node (lf 1220741) (lf 141304224686305) (lf 1220741) (lf 1220741)) (node (lf 128104984289447) (lf 1105944) (lf 128104984289447) (lf 128104984289447)) (lf 125907571876035) (lf 123710025162911)) (node (node (lf 3422724115) (lf 3309861) (lf 3422724115) (lf 3422724115)) (node (lf 16040452263) (lf 16644186232) (lf 16040452263) (lf 16040452263)) (lf 7969930299079227113608) (lf 1612349146651181094)) (node (node (lf 120407194820755) (lf 3211601) (lf 120407194820755) (lf 120407194820755)) (node (lf 3691421721) (lf 117660227125306) (lf 3691421721) (lf 3691421721)) (lf 8781650092566125297862) (lf 62129722662989)) (node (node (lf 3422871587) (lf 3506547) (lf 3422871587) (lf 3422871587)) (node (lf 4362592315) (lf 138553766936676) (lf 4362592315) (lf 4362592315)) (lf 122060287959190) (lf 141303419363561))) (node (node (node (lf 900799099506311300) (lf 3260675) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 129204227498147) (lf 14362402902) (lf 129204227498147) (lf 129204227498147)) (lf 47834058006599) (lf 123710025179345)) (node (node (lf 46732801122323) (lf 3309875) (lf 46732801122323) (lf 46732801122323)) (node (lf 106114751766697) (lf 16107044888) (lf 106114751766697) (lf 106114751766697)) (lf 129206509461699) (lf 128108608659625)) (node (node (lf 10537361557) (lf 3539287) (lf 10537361557) (lf 10537361557)) (node (lf 8120705049) (lf 128655746220096) (lf 8120705049) (lf 8120705049)) (lf 132506252353743) (lf 132507057823949)) (node (node (lf 88253503491431971867082756) (lf 3473789) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 864796144299327646) (lf 1117012018962530504) (lf 8892402629997261095088))) (node (node (node (lf 1679533) (lf 3260685) (lf 1679533) (lf 1679533)) (node (lf 7315234853) (lf 16912539772) (lf 7315234853) (lf 7315234853)) (lf 127008023044291) (lf 9445746397715736690848)) (node (node (lf 47830433718291) (lf 3522875) (lf 47830433718291) (lf 47830433718291)) (node (lf 3959840787) (lf 136350717116456) (lf 3959840787) (lf 3959840787)) (lf 7315628109) (lf 136904835670185)) (node (node (lf 4228112407) (lf 3424613) (lf 4228112407) (lf 4228112407)) (node (lf 35738222026797) (lf 123159530176596) (lf 35738222026797) (lf 35738222026797)) (lf 1744981) (lf 7584211023)) (node (node (lf 56627600613411) (lf 12214255621) (lf 56627600613411) (lf 56627600613411)) (lf 141300197728417) (lf 12839366271999003951132) (lf 140754200363224)))) (node (node (node (node (lf 1335431) (lf 141304224522429) (lf 1335431) (lf 1335431)) (node (lf 8486322024707362447494) (lf 15704342533) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 46734143692867) (lf 53332690001999)) (node (node (lf 1187857) (lf 3162395) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 1786001) (lf 7449468971) (lf 7449468971)) (lf 128107132035271) (lf 1603340847750348836)) (node (node (lf 1677910025) (lf 3408201) (lf 1677910025) (lf 1677910025)) (node (lf 34638307680295) (lf 117659958689846) (lf 34638307680295) (lf 34638307680295)) (lf 7449731143) (lf 15906726091)) (node (node (lf 106113677910173) (lf 3309935) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557138589) (lf 16644784248) (lf 106115557138589) (lf 106115557138589)) (lf 52232641470535) (lf 1076488969238724782))) (node (node (node (lf 73735) (lf 141303956250817) (lf 73735) (lf 73735)) (node (lf 8560081976655523119240) (lf 12080701492) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 117111747322053) (lf 1008928926708973726)) (node (node (lf 5570256915) (lf 3424553) (lf 5570256915) (lf 5570256915)) (node (lf 62125695688745) (lf 12080021528) (lf 62125695688745) (lf 62125695688745)) (lf 8560262142083443753096) (lf 131407277777095)) (node (node (lf 2214830107) (lf 3277139) (lf 2214830107) (lf 2214830107)) (node (lf 8120705079) (lf 126456320278586) (lf 8120705079) (lf 8120705079)) (lf 62128917192783) (lf 68726792429645)) (node (node (lf 11208532131) (lf 3408249) (lf 11208532131) (lf 11208532131)) (node (lf 4228341815) (lf 138553901154406) (lf 4228341815) (lf 4228341815)) (lf 123709622509781) (lf 132507191877809))) (node (node (node (lf 237573) (lf 3350935) (lf 237573) (lf 237573)) (node (lf 1053937981860438178) (lf 15033491552) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630687948871) (lf 123710025113761)) (node (node (lf 83417800140907063963435012) (lf 3473717) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7084346957107568115856) (lf 100066832859176) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1053955576194228418) (lf 136904835915977)) (node (node (lf 14832378013) (lf 3318163) (lf 14832378013) (lf 14832378013)) (node (lf 34638710399019) (lf 116561655005256) (lf 34638710399019) (lf 34638710399019)) (lf 132506252353737) (lf 139104127590605)) (node (node (lf 99517413499043) (lf 57349) (lf 99517413499043) (lf 99517413499043)) (lf 1581121) (lf 14832853195) (lf 811091))) (node (node (node (lf 647185) (lf 3211535) (lf 647185) (lf 647185)) (node (lf 11611234469) (lf 11275477032) (lf 11611234469) (lf 11611234469)) (lf 8486466154191170060422) (lf 6778806339)) (node (node (lf 47832447049751) (lf 3277119) (lf 47832447049751) (lf 47832447049751)) (node (lf 3557187621) (lf 105565196386356) (lf 3557187621) (lf 3557187621)) (lf 14832738507) (lf 9150634525732254580904)) (node (node (lf 12819112095) (lf 3408231) (lf 12819112095) (lf 12819112095)) (node (lf 68723570860085) (lf 131955623329876) (lf 68723570860085) (lf 68723570860085)) (lf 51132995510293) (lf 7449960527)) (node (node (lf 56628540137507) (lf 12885426181) (lf 56628540137507) (lf 56628540137507)) (lf 1153027620231151776) (lf 139103322218715) (lf 1925339)))) (node (node (node (node (lf 1597603) (lf 901182) (lf 1597603) (lf 1597603)) (node (lf 3288670247) (lf 16643981317) (lf 3288670247) (lf 3288670247)) (lf 46734412161093) (lf 6510338079)) (node (node (lf 663569) (lf 3522845) (lf 663569) (lf 663569)) (node (lf 11879702699) (lf 15302008932) (lf 11879702699) (lf 11879702699)) (lf 119311039013061) (lf 130307497435301)) (node (node (lf 32437539397651) (lf 3539273) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015642742935) (lf 126456051843126) (lf 105015642742935) (lf 105015642742935)) (lf 14966989007) (lf 68727060930667)) (node (node (lf 1008894837821505680) (lf 3457393) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 139100905971885) (lf 128657893703776) (lf 139100905971885) (lf 139100905971885)) (lf 1540278906820018198) (lf 1657386792662171696))) (node (node (node (lf 1122439) (lf 1157563659344281792) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 12483354682) (lf 1400875) (lf 1400875)) (lf 7822338331541218279556) (lf 1843297)) (node (node (lf 10403111059) (lf 3195179) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446953) (lf 13422362648) (lf 62126769446953) (lf 62126769446953)) (lf 1486246156383641666) (lf 130857454854342)) (node (node (lf 2214830101) (lf 3473749) (lf 2214830101) (lf 2214830101)) (node (lf 4362510377) (lf 138550948364346) (lf 4362510377) (lf 4362510377)) (lf 62128917192777) (lf 139104396091627)) (node (node (lf 1351717) (lf 3506553) (lf 1351717) (lf 1351717)) (node (lf 4228309023) (lf 136355548954736) (lf 4228309023) (lf 4228309023)) (lf 136904298930391) (lf 141303419347153))) (node (node (node (lf 9887797121271134814212) (lf 3514795) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1417261) (lf 15436144742) (lf 1417261) (lf 1417261)) (lf 113812943986883) (lf 123709890961569)) (node (node (lf 117108525670547) (lf 3473719) (lf 117108525670547) (lf 117108525670547)) (node (lf 8855301943827363070096) (lf 116559507521576) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 5167996997) (lf 132506789388489)) (node (node (lf 8117414157133615939732) (lf 3440993) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11584834534455804051498) (lf 125357748158536) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 8855446076609906933904) (lf 9298240007368015970476)) (node (node (lf 125906229469349) (lf 1089553) (lf 125906229469349) (lf 125906229469349)) (lf 106115691421873) (lf 1810525) (lf 2039929))) (node (node (node (lf 385055) (lf 3326223) (lf 385055) (lf 385055)) (node (lf 12685025453) (lf 12215001142) (lf 12685025453) (lf 12685025453)) (lf 44535120453701) (lf 6913024035)) (node (node (lf 100615985488019) (lf 3522881) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094074917) (lf 14631206964) (lf 4094074917) (lf 4094074917)) (lf 15906513101) (lf 61030211084387)) (node (node (lf 12819095703) (lf 3539303) (lf 12819095703) (lf 12819095703)) (node (lf 68723839311917) (lf 123159664394326) (lf 68723839311917) (lf 68723839311917)) (lf 12544200348022960848916) (lf 110620845065368920025317422)) (node (node (lf 100616656707747) (lf 14227767301) (lf 100616656707747) (lf 100616656707747)) (lf 1597507) (lf 121510733455517) (lf 2072701))))) (node (node (node (node (node (lf 548883) (lf 1711436585126035516) (lf 548883) (lf 548883)) (node (lf 100617059360931) (lf 1785989) (lf 100617059360931) (lf 100617059360931)) (lf 5570617411) (lf 139103322218653)) (node (node (lf 1302663) (lf 3227925) (lf 1302663) (lf 1302663)) (node (lf 8707709976289488486564) (lf 13422362641) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1477220814650114056) (lf 59930162520133)) (node (node (lf 963857191810515078) (lf 3195205) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12617949348) (lf 131953475846196) (lf 12617949348) (lf 12617949348)) (lf 1695823) (lf 13355938164705535475754)) (node (node (lf 53328528793625) (lf 3539307) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557187765) (lf 136353804124246) (lf 106115557187765) (lf 106115557187765)) (lf 121510330671253) (lf 132507192058031))) (node (node (node (lf 303109) (lf 141304224751857) (lf 303109) (lf 303109)) (node (lf 97318121824421) (lf 1105937) (lf 97318121824421) (lf 97318121824421)) (lf 97926681079912863791333380) (lf 123710025195727)) (node (node (lf 1204243) (lf 3178789) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 16107044881) (lf 12819226795) (lf 12819226795)) (lf 128107668971721) (lf 1062977070777794724)) (node (node (lf 102814874558611) (lf 3342667) (lf 102814874558611) (lf 102814874558611)) (node (lf 104465886920854) (lf 105565599039546) (lf 104465886920854) (lf 104465886920854)) (lf 14966972615) (lf 68726792478797)) (node (node (lf 3422855203) (lf 3391859) (lf 3422855203) (lf 3422855203)) (node (lf 9298010295745849426076) (lf 128658162139236) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 122609976533143) (lf 141303419363565))) (node (node (node (lf 79790579942186610048679940) (lf 3195139) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10994520702001000833058) (lf 14227767303) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1630279) (lf 1585320401457250336)) (node (node (lf 46730922074131) (lf 3211569) (lf 46730922074131) (lf 46730922074131)) (node (lf 106114751783081) (lf 15301640216) (lf 106114751783081) (lf 106114751783081)) (lf 129206375243971) (lf 132506789404901)) (node (node (lf 6241624093) (lf 3424599) (lf 6241624093) (lf 6241624093)) (node (lf 8120606745) (lf 123158187999296) (lf 8120606745) (lf 8120606745)) (lf 123709085573325) (lf 130307900350637)) (node (node (lf 55528357437477) (lf 3391869) (lf 55528357437477) (lf 55528357437477)) (lf 105015911309487) (lf 136904298930377) (lf 132506789224625))) (node (node (node (lf 1679493) (lf 3178765) (lf 1679493) (lf 1679493)) (node (lf 4094042157) (lf 16643981319) (lf 4094042157) (lf 4094042157)) (lf 127008023060679) (lf 8302034753247350751392)) (node (node (lf 7822230220957683957892) (lf 3391803) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959873587) (lf 126455112319016) (lf 3959873587) (lf 3959873587)) (lf 7315529805) (lf 136905372803273)) (node (node (lf 6375612447) (lf 3309923) (lf 6375612447) (lf 6375612447)) (node (lf 855787295844155546) (lf 138551887888456) (lf 855787295844155546) (lf 855787295844155546)) (lf 5839151171) (lf 7584211047)) (node (node (lf 8412526040113556504708) (lf 11275378728) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 141300197744801) (lf 68725987057693) (lf 17181909208)))) (node (node (node (node (lf 1335429) (lf 17249050813) (lf 1335429) (lf 1335429)) (node (lf 6715398561535624495238) (lf 15301910628) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 13624729795) (lf 9298167940976811278492)) (node (node (lf 1695903) (lf 3375385) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 14362001425) (lf 7449485359) (lf 7449485359)) (lf 119310502125765) (lf 1603340847750594596)) (node (node (lf 1677910037) (lf 3227975) (lf 1677910037) (lf 1677910037)) (node (lf 103366241058964) (lf 105565330604086) (lf 103366241058964) (lf 103366241058964)) (lf 7449747535) (lf 16040960235)) (node (node (lf 53330676293657) (lf 3162479) (lf 53330676293657) (lf 53330676293657)) (node (lf 103916399665325) (lf 15436824678) (lf 103916399665325) (lf 103916399665325)) (lf 120960574849172) (lf 1080995317913796782))) (node (node (node (lf 1351813) (lf 141304224686273) (lf 1351813) (lf 1351813)) (node (lf 128104984289445) (lf 11274616839) (lf 128104984289445) (lf 128104984289445)) (lf 117111747289283) (lf 122610245099727)) (node (node (lf 5570207763) (lf 3227943) (lf 5570207763) (lf 5570207763)) (node (lf 16040583343) (lf 16912449553) (lf 16040583343) (lf 16040583343)) (lf 8560226109437932765320) (lf 1612345298024710182)) (node (node (lf 837756402579759250) (lf 3244369) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8120623157) (lf 14631256122) (lf 8120623157) (lf 8120623157)) (lf 1712209) (lf 62129722662957)) (node (node (lf 3422904355) (lf 3539315) (lf 3422904355) (lf 3422904355)) (node (lf 4362592311) (lf 128658296356966) (lf 4362592311) (lf 4362592311)) (lf 118761685827734) (lf 132507192074449))) (node (node (node (lf 237585) (lf 3285391) (lf 237585) (lf 237585)) (node (lf 102816082649251) (lf 1785863) (lf 102816082649251) (lf 102816082649251)) (lf 56630151028807) (lf 141302345490649)) (node (node (lf 46731190542357) (lf 3375413) (lf 46731190542357) (lf 46731190542357)) (node (lf 132503030833321) (lf 16643981336) (lf 132503030833321) (lf 132503030833321)) (lf 129207314800843) (lf 136905372803303)) (node (node (lf 12684861595) (lf 3195229) (lf 12684861595) (lf 12684861595)) (node (lf 8120508441) (lf 131954281152576) (lf 8120508441) (lf 8120508441)) (lf 123709085556937) (lf 132507057823917)) (node (node (lf 88255274378863047984037892) (lf 3506557) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 864796144299262110) (lf 1117015867454570696) (lf 9445818464107209818288))) (node (node (node (lf 918828892453732484) (lf 3293453) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7315365933) (lf 196625) (lf 7315365933) (lf 7315365933)) (lf 127008023109831) (lf 9445746396616225063072)) (node (node (lf 47830836387863) (lf 3178813) (lf 47830836387863) (lf 47830836387863)) (node (lf 92484965266054652776169490) (lf 138549740404776) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 100344827939109294114947140) (lf 9150666052579048063176)) (node (node (lf 6375858207) (lf 3457381) (lf 6375858207) (lf 6375858207)) (node (lf 35738222026781) (lf 125358553464916) (lf 35738222026781) (lf 35738222026781)) (lf 51132995625029) (lf 7584210991)) (node (node (lf 56628003282983) (lf 12214902838) (lf 56628003282983) (lf 56628003282983)) (lf 141300197630113) (lf 12839492374438441746460) (lf 2072811)))) (node (node (node (node (lf 1597575) (lf 1153060608667254972) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 15704563818) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 55530236715075) (lf 6510338135)) (node (node (lf 139273) (lf 3195163) (lf 139273) (lf 139273)) (node (lf 4228243495) (lf 15033171985) (lf 4228243495) (lf 4228243495)) (lf 114912455614601) (lf 130307766132933)) (node (node (lf 2214797333) (lf 3424585) (lf 2214797333) (lf 2214797333)) (node (lf 34638307680279) (lf 14631223350) (lf 34638307680279) (lf 34638307680279)) (lf 7449862223) (lf 1071986469458493610)) (node (node (lf 123708011454623) (lf 3375473) (lf 123708011454623) (lf 123708011454623)) (node (lf 139101174472885) (lf 16913219708) (lf 139101174472885) (lf 139101174472885)) (lf 52232641372183) (lf 1974385))) (node (node (node (lf 188423) (lf 141303956119745) (lf 188423) (lf 188423)) (node (lf 1044928033423917192) (lf 12214255623) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 125907840344261) (lf 1008928926708908190)) (node (node (lf 82814444134824463330082835) (lf 3457321) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 62126769446959) (lf 12214255640) (lf 62126769446959) (lf 62126769446959)) (lf 1663051) (lf 131407277777063)) (node (node (lf 1946378261) (lf 3375445) (lf 1946378261) (lf 1946378261)) (node (lf 3691323417) (lf 128655343566906) (lf 3691323417) (lf 3691323417)) (lf 53331750395977) (lf 68726792429613)) (node (node (lf 11476967587) (lf 3424633) (lf 11476967587) (lf 11476967587)) (node (lf 4228341807) (lf 131957099724906) (lf 4228341807) (lf 4228341807)) (lf 119311441764553) (lf 141303419347177))) (node (node (node (lf 368669) (lf 3416479) (lf 368669) (lf 368669)) (node (lf 1053944579064430763) (lf 15301640199) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 98530627489893313900199942) (lf 141302345490593)) (node (node (lf 83418980732527781374738436) (lf 3522869) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8855234388183685070992) (lf 102265856147496) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1053962173398221003) (lf 136904835915945)) (node (node (lf 12684861589) (lf 3342687) (lf 12684861589) (lf 12684861589)) (node (lf 33539064487979) (lf 117661166649416) (lf 33539064487979) (lf 33539064487979)) (lf 8265082710607389065360) (lf 139104127590573)) (node (node (lf 125906229436579) (lf 1105925) (lf 125906229436579) (lf 125906229436579)) (lf 35738356260913) (lf 14967070923) (lf 811059))) (node (node (node (lf 253959) (lf 3244303) (lf 253959) (lf 253959)) (node (lf 12684992683) (lf 12080021521) (lf 12684992683) (lf 12684992683)) (lf 8486466157489772093574) (lf 6778806307)) (node (node (lf 84022336846697872777953286) (lf 3309887) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557187605) (lf 109963242962996) (lf 3557187605) (lf 3557187605)) (lf 15906480331) (lf 9150666052579047833768)) (node (node (lf 14966595743) (lf 3424615) (lf 14966595743) (lf 14966595743)) (node (lf 68723570860077) (lf 136353669906516) (lf 68723570860077) (lf 68723570860077)) (lf 1531274456545771588) (lf 7449960495)) (node (node (lf 56628540203047) (lf 12885991488) (lf 56628540203047) (lf 56628540203047)) (lf 9445602264933595480224) (lf 123709890977949) (lf 1925307)))) (node (node (node (node (lf 873787397950718084) (lf 770110) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2751782921) (lf 16644087928) (lf 2751782921) (lf 2751782921)) (lf 55530505183301) (lf 6376054863)) (node (node (lf 1187977) (lf 3178785) (lf 1187977) (lf 1187977)) (node (lf 11879702695) (lf 15435874321) (lf 11879702695) (lf 11879702695)) (lf 128107132035269) (lf 129757943210180)) (node (node (lf 1270031589472165906) (lf 3162443) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 12752183462) (lf 128655075131446) (lf 12752183462) (lf 12752183462)) (lf 16040730831) (lf 62129722712141)) (node (node (lf 1008911880453062800) (lf 3482023) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 139100905971869) (lf 131956428636256) (lf 139100905971869) (lf 139100905971869)) (lf 1540282755446259734) (lf 13577312605488510795824))) (node (node (node (lf 1237127) (lf 1157563659344150720) (lf 1237127) (lf 1237127)) (node (lf 32438613270563) (lf 12885426183) (lf 32438613270563) (lf 32438613270563)) (lf 8412634141899923931268) (lf 53332690051153)) (node (node (lf 84672462880915) (lf 3244331) (lf 84672462880915) (lf 84672462880915)) (node (lf 91880723694654925561987088) (lf 14227767320) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 113813212455107) (lf 130857454854310)) (node (node (lf 4093911069) (lf 3490133) (lf 4093911069) (lf 4093911069)) (node (lf 4362510361) (lf 109964048269376) (lf 4362510361) (lf 4362510361)) (lf 101553310987325458780586000) (lf 132507057873101)) (node (node (lf 29139809902627) (lf 3539321) (lf 29139809902627) (lf 29139809902627)) (node (lf 96111964126363120197550110) (lf 138554572243056) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 136903762043081) (lf 141303419347121))) (node (node (node (lf 1286289) (lf 3547567) (lf 1286289) (lf 1286289)) (node (lf 3020251173) (lf 15704342535) (lf 3020251173) (lf 3020251173)) (lf 118210990497987) (lf 123709890896033)) (node (node (lf 117110136283283) (lf 3522871) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691421747) (lf 117659019165736) (lf 3691421747) (lf 3691421747)) (lf 6241755211) (lf 132506789388457)) (node (node (lf 1302559) (lf 3473761) (lf 1302559) (lf 1302559)) (node (lf 11584834534455804051482) (lf 126457259802696) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 8855446076609772716176) (lf 9298226494919463764140)) (node (node (lf 125906229502117) (lf 1187973) (lf 125906229502117) (lf 125906229502117)) (lf 106115691421857) (lf 53332555767885) (lf 3080313))) (node (node (node (lf 9961593105864873607174) (lf 3424531) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906250925) (lf 12482723857) (lf 15906250925) (lf 15906250925)) (lf 44535120437257) (lf 7181459523)) (node (node (lf 118208171532435) (lf 3547567) (lf 118208171532435) (lf 118208171532435)) (node (lf 3557072917) (lf 123157382692916) (lf 3557072917) (lf 3557072917)) (lf 14832738501) (lf 61030211084331)) (node (node (lf 14966579351) (lf 3359083) (lf 14966579351) (lf 14966579351)) (node (lf 68723839311901) (lf 125358687682646) (lf 68723839311901) (lf 68723839311901)) (lf 1531274456545656852) (lf 132507192090855)) (node (node (lf 127004935774371) (lf 14228168788) (lf 127004935774371) (lf 127004935774371)) (lf 4765294659) (lf 123709890928845) (lf 68726792364093))))) (node (node (node (node (node (lf 548899) (lf 1711436585126035516) (lf 548899) (lf 548899)) (node (lf 127005338427555) (lf 15033171973) (lf 127005338427555) (lf 127005338427555)) (lf 97322144410151951708749891) (lf 139103053717709)) (node (node (lf 1433735) (lf 3277077) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 13422960712) (lf 1433647) (lf 1433647)) (lf 1477224663142154248) (lf 59930162520101)) (node (node (lf 963870385950048390) (lf 3227973) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12617949332) (lf 136351522422836) (lf 12617949332) (lf 12617949332)) (lf 5436465227) (lf 13355938164705535279146)) (node (node (lf 53330676293663) (lf 3178861) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557187757) (lf 138552827412566) (lf 106115557187757) (lf 106115557187757)) (lf 120960776315076) (lf 131407411994831))) (node (node (node (lf 565253) (lf 141304224751841) (lf 565253) (lf 565253)) (node (lf 92919941079177) (lf 1187975) (lf 92919941079177) (lf 92919941079177)) (lf 112713432342723) (lf 123710025195679)) (node (node (lf 1543675923) (lf 3195173) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 16107315312) (lf 16040452267) (lf 16040452267)) (lf 119311039013001) (lf 1892455)) (node (node (lf 120407060603027) (lf 3457357) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362526773) (lf 109963645616186) (lf 4362526773) (lf 4362526773)) (lf 16040714439) (lf 68726792478765)) (node (node (lf 6644080675) (lf 3424627) (lf 6644080675) (lf 6644080675)) (node (lf 1564735) (lf 131956697071716) (lf 1564735) (lf 1564735)) (lf 122060287959238) (lf 132507192107217))) (node (node (node (lf 79791760533807327459983364) (lf 3219847) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10994736874783114616866) (lf 14228185172) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 47833655337027) (lf 1585320401323032608)) (node (node (lf 29139004465171) (lf 3309873) (lf 29139004465171) (lf 29139004465171)) (node (lf 132503030849705) (lf 15435874328) (lf 132503030849705) (lf 132503030849705)) (lf 129207314784459) (lf 136904835916005)) (node (node (lf 85837127663781805736280084) (lf 3473751) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4362412057) (lf 125357211287616) (lf 4362412057) (lf 4362412057)) (lf 132505178595533) (lf 139104127639757)) (node (node (lf 55528894308389) (lf 3416479) (lf 55528894308389) (lf 55528894308389)) (lf 105015911309471) (lf 1008925627905638600) (lf 9445818464107210014928))) (node (node (node (lf 1417373) (lf 3195149) (lf 1417373) (lf 1417373)) (node (lf 7315267629) (lf 16644104312) (lf 7315267629) (lf 7315267629)) (lf 118211393151171) (lf 9445746397716005191840)) (node (node (lf 954862087519248516) (lf 3440955) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 3691405331) (lf 128654135607336) (lf 3691405331) (lf 3691405331)) (lf 6241755205) (lf 136905372803241)) (node (node (lf 4228112411) (lf 3375461) (lf 4228112411) (lf 4228112411)) (node (lf 1548349) (lf 117661971955796) (lf 1548349) (lf 1548349)) (lf 5839151123) (lf 62129856897103)) (node (node (lf 8412526040113757855876) (lf 12080021509) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115557105825) (lf 68725718556749) (lf 16712007896)))) (node (node (node (node (lf 1597573) (lf 16980484317) (lf 1597573) (lf 1597573)) (node (lf 8486285992611741450374) (lf 15435874309) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 111063963566275) (lf 9298167940976408625308)) (node (node (lf 1695919) (lf 3408153) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 14362484822) (lf 3154468903) (lf 3154468903)) (lf 128106595147973) (lf 1603336999258325028)) (node (node (lf 18143619768329) (lf 3342663) (lf 18143619768329) (lf 18143619768329)) (node (lf 1499191) (lf 109963377180726) (lf 1499191) (lf 1499191)) (lf 6375989323) (lf 131407546245323)) (node (node (lf 87045020344130017658339344) (lf 3211631) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 103916399665309) (lf 15705260138) (lf 103916399665309) (lf 103916399665309)) (lf 990910679573102740) (lf 1080995317913600174))) (node (node (node (lf 1613957) (lf 141304224555201) (lf 1613957) (lf 1613957)) (node (lf 792726454291169416) (lf 11275395112) (lf 792726454291169416) (lf 792726454291169416)) (lf 125907840311491) (lf 122610245099679)) (node (node (lf 1812127763) (lf 3309863) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959783715651750) (lf 16912621692) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8560262138234951729288) (lf 1612349146650951718)) (node (node (lf 981871590655615122) (lf 3342673) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4362526761) (lf 123157785346106) (lf 4362526761) (lf 4362526761)) (lf 53331750412361) (lf 68727060930637)) (node (node (lf 6644129827) (lf 3252619) (lf 6644129827) (lf 6644129827)) (node (lf 4362592303) (lf 131956831289446) (lf 4362592303) (lf 4362592303)) (lf 999917878962077846) (lf 132507192074417))) (node (node (node (lf 368657) (lf 3293443) (lf 368657) (lf 368657)) (node (lf 129204361715875) (lf 1785991) (lf 129204361715875) (lf 129204361715875)) (lf 56630687899719) (lf 123710025179297)) (node (node (lf 46732801155093) (lf 3391797) (lf 46732801155093) (lf 46732801155093)) (node (lf 132504104607917) (lf 16912449560) (lf 132504104607917) (lf 132504104607917)) (lf 129207314768067) (lf 132506789404873)) (node (node (lf 10805813397) (lf 3277149) (lf 10805813397) (lf 10805813397)) (node (lf 11511308769138040963096) (lf 136352327729216) (lf 11511308769138040963096) (lf 11511308769138040963096)) (lf 132505178579145) (lf 139104396091597)) (node (node (lf 99517145063587) (lf 3539325) (lf 99517145063587) (lf 99517145063587)) (lf 864796144030826654) (lf 1117015867454554312) (lf 9445818464106941382832))) (node (node (node (lf 253969) (lf 3326221) (lf 253969) (lf 253969)) (node (lf 90673421238059478307651620) (lf 1187864) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 7896134315035445444742) (lf 6913040483)) (node (node (lf 47832447000599) (lf 3277117) (lf 47832447000599) (lf 47832447000599)) (node (lf 1482805) (lf 100067638165556) (lf 1482805) (lf 1482805)) (lf 14027432139) (lf 9150666052579048063144)) (node (node (lf 10805829787) (lf 3506533) (lf 10805829787) (lf 10805829787)) (node (lf 68723839311931) (lf 126458065109076) (lf 68723839311931) (lf 68723839311931)) (lf 51132995624981) (lf 7449960551)) (node (node (lf 56628540153895) (lf 12482723845) (lf 56628540153895) (lf 56628540153895)) (lf 869299194305052832) (lf 123709890978005) (lf 2072795)))) (node (node (node (node (lf 1335443) (lf 7449862207) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 16107044869) (lf 1384489) (lf 1384489)) (lf 46734412128323) (lf 53332690001951)) (node (node (lf 270353) (lf 3244315) (lf 270353) (lf 270353)) (node (lf 7449468967) (lf 15033573472) (lf 7449468967) (lf 7449468967)) (lf 128107668906183) (lf 130307766132901)) (node (node (lf 10330320810210796666888) (lf 3457353) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 34638307581975) (lf 123157516910646) (lf 34638307581975) (lf 34638307581975)) (lf 14027448523) (lf 1941613)) (node (node (lf 123708011454621) (lf 3408241) (lf 123708011454621) (lf 123708011454621)) (node (lf 139101174472877) (lf 125359358771296) (lf 139101174472877) (lf 139101174472877)) (lf 1540282755446358086) (lf 62129856946257))) (node (node (node (lf 319495) (lf 141303419248833) (lf 319495) (lf 319495)) (node (lf 1044931881915957384) (lf 12214919222) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 125908377215173) (lf 1008928926440472734)) (node (node (lf 10134659219) (lf 3522857) (lf 10134659219) (lf 10134659219)) (node (lf 62125695672361) (lf 12482723864) (lf 62125695672361) (lf 62125695672361)) (lf 1486230763086635074) (lf 128108608413863)) (node (node (lf 4093878299) (lf 3391829) (lf 4093878299) (lf 4093878299)) (node (lf 8120623145) (lf 131953878499386) (lf 8120623145) (lf 8120623145)) (lf 62127843418185) (lf 110016382146554406048989228)) (node (node (lf 11476983971) (lf 3449251) (lf 11476983971) (lf 11476983971)) (node (lf 4228341791) (lf 136355146301546) (lf 4228341791) (lf 4228341791)) (lf 136903762043093) (lf 132507057856721))) (node (node (node (lf 630813) (lf 3449251) (lf 630813) (lf 630813)) (node (lf 1053944578930204834) (lf 15301927012) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 98531217785703672605851654) (lf 123709890961617)) (node (node (lf 83418980840616371454885892) (lf 3359031) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8855301943827497320592) (lf 105564391079976) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1679437) (lf 128108608430249)) (node (node (lf 14832345237) (lf 3375457) (lf 14832345237) (lf 14832345237)) (node (lf 34638576115755) (lf 14631370824) (lf 34638576115755) (lf 34638576115755)) (lf 8855378520966094717072) (lf 9298240007368016167116)) (node (node (lf 99517413531813) (lf 1089543) (lf 99517413531813) (lf 99517413531813)) (lf 35738356260897) (lf 14967070875) (lf 679987))) (node (node (node (lf 385031) (lf 3260687) (lf 385031) (lf 385031)) (node (lf 15906218155) (lf 12080783412) (lf 15906218155) (lf 15906218155)) (lf 8486466157489704943750) (lf 7181492323)) (node (node (lf 84023517438318590189256710) (lf 3350935) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 33538661834773) (lf 116560312827956) (lf 33538661834773) (lf 33538661834773)) (lf 14027432133) (lf 9150666052578913616040)) (node (node (lf 10671579287) (lf 3457383) (lf 10671579287) (lf 10671579287)) (node (lf 68723570860061) (lf 138552693194836) (lf 68723570860061) (lf 68723570860061)) (lf 1531274456545771540) (lf 7449927759)) (node (node (lf 88858040197222780681601030) (lf 13422362629) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1153027620231053472) (lf 121510733455565) (lf 1794235)))) (node (node (node (node (lf 1089541) (lf 7382745150) (lf 1089541) (lf 1089541)) (node (lf 3288670245) (lf 16912449541) (lf 3288670245) (lf 3288670245)) (lf 55531042054213) (lf 6376054815)) (node (node (lf 1319057) (lf 3211553) (lf 1319057) (lf 1319057)) (node (lf 12819243183) (lf 15436226662) (lf 12819243183) (lf 12819243183)) (lf 128107668906181) (lf 129757943210148)) (node (node (lf 87421711769747) (lf 3195211) (lf 87421711769747) (lf 87421711769747)) (node (lf 12752183446) (lf 131953610063926) (lf 12752183446) (lf 12752183446)) (lf 13893198023) (lf 68726792478821)) (node (node (lf 1335331) (lf 3506545) (lf 1335331) (lf 1335331)) (node (lf 9298023808194401697964) (lf 136354475212896) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 122610110881991) (lf 13577312605488510795824))) (node (node (node (lf 1368199) (lf 1157563658807279808) (lf 1368199) (lf 1368199)) (node (lf 58827831877675) (lf 12886007872) (lf 58827831877675) (lf 58827831877675)) (lf 8412670170696942895236) (lf 1585320401457348688)) (node (node (lf 1220629) (lf 3309867) (lf 1220629) (lf 1220629)) (node (lf 91882494582086001678942224) (lf 14362001432) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 120410416455883) (lf 1071984270166769830)) (node (node (lf 6241394717) (lf 3539285) (lf 6241394717) (lf 6241394717)) (node (lf 8120705077) (lf 116561118134336) (lf 8120705077) (lf 8120705077)) (lf 101553901283135817486237712) (lf 132507057873069)) (node (node (lf 55528088969251) (lf 3187075) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115691405495) (lf 138555109113976) (lf 106115691405495) (lf 106115691405495)) (lf 123709622493385) (lf 132507057660081))) (node (node (node (lf 1417361) (lf 3383707) (lf 1417361) (lf 1417361)) (node (lf 4094009387) (lf 15704580202) (lf 4094009387) (lf 4094009387)) (lf 127007083520195) (lf 141302345441489)) (node (node (lf 117110136348821) (lf 3178809) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959857203) (lf 14631108648) (lf 3959857203) (lf 3959857203)) (lf 7315497035) (lf 136904835899593)) (node (node (lf 2214846491) (lf 3490145) (lf 2214846491) (lf 2214846491)) (node (lf 11584834534455803985946) (lf 128656283091016) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 5839167571) (lf 1957999)) (node (node (lf 6641602578041397330052) (lf 196613) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 141300197744829) (lf 68725987057749) (lf 141303956185305))) (node (node (node (lf 1302673) (lf 3522835) (lf 1302673) (lf 1302673)) (node (lf 12684992677) (lf 12483436602) (lf 12684992677) (lf 12684992677)) (lf 1477224663142154308) (lf 7181459491)) (node (node (lf 118209782145171) (lf 3391811) (lf 118209782145171) (lf 118209782145171)) (node (lf 33538661720085) (lf 125356405981236) (lf 33538661720085) (lf 33538661720085)) (lf 15906480325) (lf 59930565173291)) (node (node (lf 14966841503) (lf 3391851) (lf 14966841503) (lf 14966841503)) (node (lf 68723570810925) (lf 126458199326806) (lf 68723570810925) (lf 68723570810925)) (lf 121510599237829) (lf 132507192090831)) (node (node (lf 100617059377319) (lf 14362001413) (lf 100617059377319) (lf 100617059377319)) (lf 5033730115) (lf 139103322218709) (lf 208915598770268))))))
set_option maxRecDepth 524288 in
private def p2472829 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x35165fe87dc9a871f4415087c69a8315e449b8d3f90aa34f64d987dc9a770fac1824d3999621f7248bc99d122d34de48b885913721f7269ac62908c216ba699c7830d7534c663683249a5f1c5c34e4d2d8ebe2062695c3b3194d34a6509871f1415349e62589b29a4b0eb440d4d23886e162a618cc310d5134860f483209a3f34443564d1d90be25c43564d1b8c2a34661d6881c9a2f26dc4a24d1597e6165a689c9d11281344660f89669a1f1b3436c8c6691e701f41de8877132223ca686c52d0cd1342e0ed86dd0d3d342633b8c49889e1aa2088c11114360d146244d0788ce10bc6524c498222286c62489eb01d2279c18f8321074e0d344f18203141e1f744d9885512d2206c67287650ede282c50b8a1303b61b7439c869e9987142c6614cf1804e00846784c8d804e008c6464d0586ce0c12681c3850609340616883ee9893044419c8a1a90f72554429c07d10a621ea426c877109a16564a88620822303a408880ef13d631243f28cf7140e17144fb85c113f60c7c1d380270042326c49b88551226165267fc37306b9333e29d864498930c7c19083a7199e0e9c1a389e30406283c6558c49140d33f630a8cec99f325c44e889108b2b20742ca848499ef32ac18f4c79863e31b61d3881c98cf283c6728a0a822327fc074811118ce1f942de89f70b76281c01380210fc631b44f3834113c6323c67b4c6d8fc633e44f987e50b7a27dc2db89fb0b76281c0138023004231b42be893710aa244c244853b142e1b9c36689e318f20cd44f54cf98fca16f44fb85bb140e009c0108331068e27ac4f18c750fc633de50786e70dc2285c505853b19ca32fc2444c6798ce16ec2db85bd140e27ec4fb8cf913e60cc467b89eb19f70e9c18f4cf9804e008c414883319f133de63385bb140e16dc4fd87df06620cf41a389eb13ce278c1908c7519ee283a67cca1f142e177c29d8cc9999215f267bc0270046311c50b8825143e177c2be89371272215442b89591392206c32388030ffe1d7c29683670e2e1f2c67ac2250609319e013802319ea27cc41a88291066281c50f8a1719ee27ec2ef857d126e21544ac8c670c8133de67a89f3004e008460a85ad0c221f9c2228cf713ee14ec2428645127a245267bc6d30dd6278c19a834113d631e44f34cf593b22754198834713d6278c18f832103fe16b42d5852502fe0242679c40908e133c629d848899df1d2c03648b790ba22da676c765103133ae3bb8818916726dc4594ce998a23072673c6191041339601380251871338e21b869c99c31d3c3e84cdf8e961f4265dc74f197530c6618897899bb2f2449c4cdb8eca336633786a899af19bc3564cd58cde1d943554cd3877e0c7a668c2030d79333e4f98835194e281a666c4650d75332e1548090999324e4323893d90ae256a42dc93d1006216c4e64cc78d9a1f82662c4450d51330e2868818919f271c4674cc18c4616aa65fc913197b271c4b44cbb8ea201b265cc6e50fc132de23285ae996b1dbc3584cb38866161a658c8571369224e4df8892995f1bac3f34cad903a145440d489593822252655c3a7194d32a63948c1a994f185440e4ca5897a103a651c5970a262062650c76b1031327e1ca83f2993b0b441fb4c9b804e008c64b4c99887201b264bc55f0af132561b78802916b216445a4c93885a161a648c75500d9323e36a87e2991b177c2be4c8b8eee322630c8818990f06d41294c858c222062641c9b31903271c4e24c7f8b7631f641a87e098f716dc3f34c7993aa007c190831f0552083c00b81b3060a0c241c983df01c631de2db87e498eb080c1904c738b6e31c636387e698df16f43f04c6d8bbe31ae50187ef143d31a642a897298cf18442d54c658c5e16c2631c5ab18c3184440e4c5f85a20fe246ac85d11a93176168823698b716ec6104c59872e01b262bc85b1279315641487e498a71a3c628c579189f25b44ce893a989b244c625c9c7126d31264188a17188f1d9440d4c45870a310e0ed830498831aa461fcc1f136130f64da89b7133130ee22686a8987319bc34748ad935e22b261bc8290fc5238e42f88e2986b11946134c33886e12ca423c07d108e21ca618c4851233216c48c4c2f8b861f82616c4530b2e14543544847908e225408e4c2b90661f8a614c4650d8124364d7890c984f16d42d64c25872a0fe2611c6cd184320c43f04c1f93a225c260ec41f0d1d306e337868c983310e42c1830b0726305e1c8806c982b16dc2d54c1387fe136c25b8425182324744df8902981f1a8434f84ff0e9a01b2606c6a10d3e13fc21d4c038a4e300a605c6710e321c12604c1fd0daa1b02603c6710e3e1c0a602c9c312fb27444be4c03855a0242600c6710e152ffe3b08b9897fb25a44e389b281e703cc07881f497f726744bb41f583e607d45e7cbcf00112fe605f857697ef10643454bf590b225b25f9c94110be24d25f2c00903922f925f8c87317df016c5f6c84710cd2fae3b086aa908321040044be981a22f9e0048be580b621044df886491af274446b4bdf97be21c25f1c85f13621f725f0c91d17bf26fc4944bdd92e21aa25edc3b310352f663948bd786f220025eac4650b4d2f4e20f8b5897a313242074bcf80fa21144e08872979b21cc03e4bcb8ffe2f2642b89c8978f080c3604bc5839e0c225e1c33f16192f06196833315e5) (ReplayFast.packedGroup 6 0xaec3cd484392d2210c5ee8219154619c4051809f1aa62a5c2e285c114de2a1c54580cf0abe107c60e8a7712ce25ac4b6885f10ae21644a089a3139224ec3ec85750bb6376455387631bd618443348827060e375c5574deb8b32208c07480ef1b770e9c6dd4dd98146028404f88310f9e19a43af8611104616641d3831501d236ee18f8a7a9aa72a8c4b486830146028430a8e05154e354c6f487ce9aa7028c050806100be209440c875d0ebe1f2a4b4c219154619c44b48a970c2a381455386e51b762a1c3468d111bf525a64b487df0b22086455186710146027c041807f0b8a17045438a8b0abe107c60e896d10b224ec2ba85db1bb125a655187df043219c4051809f155e1c7c346896712d225ac42f885510ae25c44cb89c91aa637ac5538a970ec620643ff86110bb619a26a9c6e51aa62a1a6a2c55f0ae9210e10c8aa30ce235142e28a9710861b9455387190d1a25a442a89971bd535ee050809d18b1210e6a285c5152e2a8c30a88431c0a2a9a421cd450b8a2a5c30a85c31516157c10c8aa30ce2028c04e8d7b1c1e24d449d885f10b225044b6859710861a42707c5c31516171454b86150146028470485df155e2094706cd2d0f9d35165438aa30432351454585c1152e19c434180a30142018402f86151c0a2a9c6dd868d12ce217c4b88dfb10321d7c3e587cf104a1d72702c763103137ae6f58aa69b772a8c05180a10106020438b8d7b0fbe36ea6bdc71f1af620945574d458ce2157c20f8ce898a3351460e4bdd817e08646288dcb1c0a2f745554e098abe15da5eecaa30ce208645ee8a97155e018402f86830eba028c050868d12ce25a44b5885f10aa215c4b8899713921ffc2ef8a8b0b8616dc5438a8f1c121f7c6d68aa71c1737a43e54e099546354c6d68aa69c0f06143224d5380c2017c341875d154619c405180a11aa61f34366875f18922a7a6c7c0a1013a0ce46c74e05954619c4701cd450d1937ee3668dfb153d380610486c29bff08243604bdd8b762f745474ccf831a333a6eac6710d1931466ea8aa291f7362420f8c5090bb217447d4dfd92ce1a326fdc44f1bf31dbc3544df78ec634fa6fac9c910ae25ac3464de98ebe34fe30a881897bb17142e08a871516157c20f8c510d2108665518bdd10aa25cc69f8aab043219c40dd8de914de2a0c6f9c34714e537c61a38a6e9bdf06ec1844ded9792370210ccaa317ba215469f8aab132e08643f18835152e37ac4198aa69bd71c643b18799103214ec30a8a870b7a2a3a10ccaa3037619c45ee885512e634fc5558de914e6071c53b86830142027c030805f0fbe0fe41fb8395155e1d7410c86cd154e1d8c6cec3a71035086669f8aab0fbe2f7442a899712e62a8c05180a10106020410c8d9d154d086654f871f14e619c43b086ab04321e6a6f4c0a1013a08bc11c81e90dce1b545538beb153d2f265e4896a9bcf14ec3cc4de58a761e8a69fcd3f17b9378e20e868a9bc3105422384849bbf15944204ddd94e6376e1a68a6e9bb319a43f786389baf0d9c6e04dd58e3e374e6e58aae9ba32a5c6e7c5df0ffd373641588149b971fbc5494dc983de1ab26d4c71f1b6d2f765378bdd14e636a41a68aaa9b7b19c439084210d1536a64b48aa30ce236a46de4dc78d9a371641287e29b7b1a2c38b871f0e322abc6de8aa69b8702fc1844d7b8146028438b87191af5370638f88009b7f288c4ec8093018a03345f34dbd814602840418081104a1f446ddc7cd0d9a1e4a6d4cbdd14e61a240e38a77138a36a26dcc2e50fb136de68288009b5306ec549830506ce20043f78aae97bb06ec050809d17ba2a7c6d48aab0daa08e26dac75f0d7536ce3388db18e321a2a6d4cbdd153e06ec050809d1b5229ec101822e9b5f0e9c1924845938221126d6c53b0ec61e626d5c0ef14dd2fc65f8807c9b530ce45374da78142027411c4da581de166a6ccc75d0f952f7655186711b322a9c38c876112d206ec050809d0d162f7455587dd1362217c4b886ab1b4707a41174bdd9b462a1c20f8a8b0b6e17045478a97089e14ec3cc899513a22f726d1c0a1013a1bac11c4da18e161c1426f84b69b3f1dbc6924d9d8f261f3264bc0cf192d36660dd8aa30ce2028404e8d99155608bc0f48d9d0d562f8e5f189709b3b1dbc5514d9b8ede1aaa6ccc0a1013a1b9c11c4d9790ca016a6cac32d14f5364e3b18aa69b23028404f832d07de0efc53d4d8f846e080c53d4d8d8abe362e06785769b13107c3454d87883e35143454d8598a21a2a421c445082212b2420c8431081360e1d3836707e936063118a929aff113c2cb4d7d87f22a0a6bdc7d1154d35e64e68c570aed35de1bc88029aeb1a2c5e5cbcb12d535ce38d8d718ffe35be69f89c49adb107c3458c4f0ae924764df891c8743102c2788440873f0e84033839e9ad706cc1844cdf8aa2337a62cc203046d0e661cc8c589ad313ec27b869c9acf1e1410386bc9a6711b46994d658a0201b4302875c9ac7048c2ec4d6189fa10ea6afc46b1abe1aec2d887850f0604040484d5f803611ac35d86c10f0a08326aecb970b762df26adcd5b16b216ec5aa4d5b8b7a17145bd4d5989fa11026abc7850f9d355604f80a3151e2a5c2dd866a9aa7017c03080a30eba1f426a8c17102f60fd26a7c395060d353623186ba9a9718a43314d498bfa161a6a3c2d107e1)) (q (ReplayFast.packedGroup 6 0x2a1c2278941153625ac55389371d8725b4758ceb10d5125b63b08e8a926f157c0408a2712e625dc4e3899d126e251c2bb859b017e033c07480ef14ee29ec19087e306121b840ea820e92d72a7c2af844f12822a6c05180a10db21f443e787170e721d7c551867712d6271c4b986a892d724dc4e2897f134a15d42bb88050e0a1f6420d8413035a097c6df494181460284337841f0aea24d449b893b13a2271c4ce8971122625b435484851d2e1d7c0218aa714e61b9c3e743179aaa25a454f85910146027451380830bb619644188aa7062e2a1c4a08a9b0cde1ca475a87ff088a272425589b7082225ac34549418dbe12cc258842b08ed0c5e4b48a9f154e1d946aa855f1526176c227831713a2270c7464317928225c42cd86af103603a40f48317074e0c9453d496995261fcc4b44c338b8630ca760c729083e35b63ff8cdd0ae924e64db893892d3355454985db154625a436386d50d9a1b4c54d8a73154e2a1c33887191d8217e4545855f1ad93b0638c8671155e2a4c2ed87ff1392272c4db899d12d6266c345868d083e2a2c2f78a971d7b087c6f2496992d2355454987e11d8220c475e8a969d832a8c6aa8a931d862a2c2f78ec1152d3b0e55189691d862abc553871b00c201742ed856b0c1e1ffc41a89cb150626743b1899b10360eb453d8d7b10ae29ca761cd55152617cc54b87e1104a3b066fb8aa69d2308dc5394df59bea1ffa4b4cd5512d2355454987e30cb22a5c7488ebd90662a0c30a8ebb903a0eac74f4ea3936e25aa748c06100be372c3ad8d5501020174041878f0d763a8c307857f1d213a8e6aa8591144e020c2e2846f08123a4634e8e909c1b18547064e9190862a6a4b4c6c712d22a6a6aaca930fde3552448c9b7112135566aa8e9115562a3c02e80610b6e16ec3074cc79066331a6aaca931d222aac6aa8a6f14f63a8c75d8ebd1d7f20cc3f24ebd94f60cc45414ebb90363abe5538e7b8ec63a2a6aaca8f1d222aac5498d811cf618ec2f785bb1aaa16ac41a8e1f14de2a0c02f805d067a29dc18387f7074539ee5578a8f1d222aac5498d8100ba01842ed8a970c1e16dc60a85a701fe39ec7574eb78db21f9a757c5b7010201fc51380831d6e1f943f3883f0dce1b94238801b041e3aba75cc7f707993ade040807f13ba289c235801d04123abe3fb83cd063939ee2db87e510662a9c3f38a6f088a3abc5538445153e3ad454d8c330dc239ea75ac72919b63ace72287fe9cf72a9c73d86f09d6319dc7454eaf9c5a1b1c36a8a87153629cc29d872900861ffc24389c91d5b26dc48a4e919b963a443ee4e9d8b6a2f52748caaf1d222a9c54985db1366271c4e2880306ce1ffc38b80a30142027c7088a8307de0e9c40d875f0f963a7454f86d11bb93a76050809f07de0e9c74e4eab8fee2a4a754cc951d3d3a9e3f987929d4b028c05087170f9a1f443be86c515461c7c54d4ea387663a7a750c6770ede389a74fc7f714fd3a7640d876f1d153a6e06e830691bb23f446e4e99803211ac08185b09d2f19bc3948d889d232a4c2ed8dcb155e3a443ee4e95808629ca749c41f0af93a464d98e8f938e2714746ce5b1d171fcc5514e7f9cfe2a7a744c5970d523a1e5fd89469d0b028c04e8a27010612c4259842908ed1cee05180a10ebe1dbc3e6873b15453a0e050809f074e0fda740c0a301421c5c38f87cb0efa2a8a73fc7650d5139f63af881a9cf7020403f8a2701062a7c23887650032006c08187e70dc2206c1078e79874e0c7273bc6c70d7930ce36f8c329ceb1d945534c33814602746194e73933a266a738c44f1cdf14ec23f4d278fba349c2ba4e6d8db21f42735c1db0d961a82734c3ab1035399e2278cd89ccb1c646ea4e638db61f42730c3170d5d21d643a807c988331043ee4e5f8d8a1a7272ec6dd14e5363e1a68d8f14e5257e4b0895e9cb71c6c3ff4e5989562a1a72bcc050e09395664188069ca710c434e86b3081d3946074859c90bf250442f89c31005393e1b988029c9b03a405e485590aa27143ff4e4b9a26255a724c6cf0db62a7c3378a9a9c2717bc5494d819b02384a723c7170f99383605180a11c19391660f89c29c8733b454f4e4180fe289c05b81029c7327444ca4d819b022aac3ee8e41154e38e455786110bb6028c050808300fe26cc42a89c510321ffc3af87171c8a1f32720c6111c861924050809f103a39041d38a7f07ee0eac5414e43810601fc7214d819b02020c03f85b70fca39163248e438ba218d2720ce050fea2a8a71fc6411c7b200c71dcc8112b138e66c0808300fe17e42ff86349c6f1d8433b86a8927b24f47124e3581ba0c2a1ebc3d70c8138ce0e38c1a9b03018402e8d810ba2182a718c0a30142209436687ce9c5f1c5c345493d927a1f72716c0a3013a38ae23286d30b7a12c2714c5bd0fcd389e0f786aa9c4b14ec31f4d819b02384a711c1ef0fb21aac634cc69134923664db88d89c4326dc4ba4e1f80ba277407f80e2984b028404f8c249c3b250c4e389a49c3724dc42a89590c8138662af844f083e385e2cb8bf30ae93856051809d0106289c03089dd08ee11042564e13810601fc2e886389c230d2c537493d927a26d2707c3671005345668a8e089bd703bc0c685991282217c4ab86409bb306343204dd79a2626c26a9c69d15352f76077859890b3217c4a0859890af) (ReplayFast.packedGroup 6 0x1047674e99802a3a624bac5c312e93b663b08d08996b19dc65a4c138d923b6207bc03501ed0b0604c82c0857f026415f42c381320b0a0c7c097031d064604b819081ab008c06a40d78046035a15ec0990579072e01281ca839b00940e640f9806a03e207ac03501e907de01b81f683f300dc0fc44558072115222cc03908b1115e01c8456884b009c212453d804e304a211c0270845011e04d853c804300840234045804201122a0c09b0a8114fe04d853e81a7008c0694f4d8dbe38a27a3c0a11e8d3d2e4148c249d23028c7484cf3808233ca6b0c02f1ac135ee36a8d7a9ab300bc6ac455b8146156a23bc04108ed11be020846e88e701042394475808211d2238c04108e110fe017843e8abb028c2ae4555814615522acc0a30ab1155e051855681c300ac07040e38056038a072c02b01c90b5605082d485a7028416942d981420b6216dc0a105b5066604f8198809300ec024419d813e0672025c03b0095066e04f819a980701046014103807a040a082c03d0209042601e8108820f00f40834213807e084a106c03f041910ee017843a81cf00ac07342d781420b5a0f3c02d03cd084601f8210842b00fc10a420f807e083a220c02f088110f6017843c888700bc22141e5805a07920f0c02d03c1078e01681e283bf00b40ef4eff813e3bfa6ddc4f11b750e8601783a09e931b843f34f4784e20b5a7a2c7430d3d3d0e23686c29e83172c3314f3f832e0fe279ec5290a361f3a79dc7c90a3a1f4279cc7f316d13cde23085a6930726744c14f35844e12b2799c1d904713c9e21a86a091a326dc468497f938e25fa439c14907e5219e794877300fa21cc4e088671e4e1c9c392805a9e6310ac2074f2f886a1a92796c5510cd13cae39e873f00d921c6438807c84ef09dc1294ef5889e3bd2794c5e50702200a793c8010ffe0e041bf85e300b53c961dd8f238c362072426c84d00f921b602d895310d93c863e9868a9e3f1c6c4004f1d8cc21f4278dc7c909f61f3a78cc2b10471266e4cd899d12b93c5e0ba83f6922b26dc48a84869ddb3bb43cc4f15832e0fd2789c66f16d92116422800897db0af402d8bed1189241e4d78906920b27044824945936e25142cc4f118dd61f8a787c75f1e1b111435d4f0b837607a411849c5938e27144004f0989ea1d6a637c6eb18dd3c1e3b7881897bf2f7c03e4f058e362dc2781c5b91e0318442d34eff82de05240cd4ef59dea1aa277ec6e10fc53bee1b388009c731ca477749719c7225c277cc6eb1c511fa637587e89def119c2d34ef58fa6166a779c8370aa61f3a778c7f716d13bbe3cd8eed90023bae64089969dd310d434e4cef83d203a419147598e9a33ba3abc75700d61d62773c2bd00fa21c44614ee58d1a1a4c33984229dc7080c18e4ee185ca0ecc1ae4edf97b6206c76ec3ab16193b6e10483249db3118c36043cb82f605fc60a43c98796022c1e44ed7889e1f746eb859c9dab27244ad85e5100604f43204ed387763b4630f881c9d9f11bc28c85270f953b361b287f5054e094a304c6090c0e01b2302c6030c0a01b2765c3df06393b260bf83cc9d8f14ec3b0871b0f313b16184830502aa038a761cb3506de2d2a606cc0d1d6300bc3504e9189f61552747c6e70fc526964d287d89d1b074434f4c31808630c265fccbf0909332e01f8cca9cb3107c5ab4e1d8b7a32e2706ca4f01210b7616f82dd1615382e2db85889bf719bc3388bac9b7336e470e8bdc98d3113c3ec8c690d5121c64df88709b77102c2694d7d9726170c5ab49b58d523444345498d8fb238742cb4865953e372c557810f15562a6c6aa8a930bb6219454b85ef1516157c3ee8d271366107c4e38a87138a1ffc3948aa70d9e3a02432cdcb155e043c5558a9b1aaa024c4ec85db0c2a1f744d989b5138e26dc4e2895b10061ffc31f86411a7e329c09e826d0e521c7c3998cc30532016c3bd8865137e2632627c07d01ea21dc4c8888a989b15d4627868e821f2a4c3f7810e92ef107c23f8c4d0ae925a6396868c862f042c704410f821e2a9c54983170bde2a5c6aa8969153e176c4bb85c314de2a1c6be86d915361fcc4214d7d889e1854706883315060634320895b136e25142ce8ca71a3203a46dd4977821e2a9c2ed8a931aaa25a418b85ef152e25dc36c8a9f0146028470587391546354e3b78d3e92ef16444ba8a87155e2a7c05180a10102017c0418061153619bc3f98aa30eba1e4c38f87cb1d6637ea4bac6e51d0925b638f87fe92d71c5c3ff410f952625a454f896d021d24de0f486ac821f2abc54985db021e3a3c4b9410f92d22a7c6aa810f150e113c7588a92821f176c6aa8969153e2abc18b810f18662a6c3378729126e25042088d74926f25a454f866f0d5225cc4e389c5126d2506051809d088a113c72c49378bb62abc7468a92821f2abc54983170bde2a5c6aa8969153e028404f85db0afe170c5378a870a76113c08787d3126e25b4354897312e2271c4e889c512ae200c3238367031a35f249bc0a1013a1f7c49b89c9136e24544ba84870d5a010c0f48e90926f1ffc38b87291aa5043e4b48a9f062e170c5438d55089e2a4c2f78a970a7629bc2ed810f089e3b0a087c97112ee27444ce89571222251c243859b021e191a18bcaaf1aaa25a454f8a931b02028c04f805d00c2176c545860f0abe0c5c33585c514de))) (q (q (ReplayFast.packedGroup 6 0x2eca818c1b704a13e0e1db8f829bfb228c6fe502f868a2ac2816d02b041216c4316900ca0570824236900ca053107c2ba87d318393f864388bcd1b2e3f84210857c882f158420b8574a04f32c44735025998618fa811c41f0d2540862de8f8aa03f1d945a4501d974e1d8c5d2501b96961d8c5a6501983d22ffa80bc79b0f320acc29c50158ac219f446050138abe1662808c55f1181403e0ba83f4a01b0054008803e89bf1c1426f870aa01740245df4fbb8d421a740d98fbaa0130d0c5765007912a22ec1238361200b02a408e50038e8a1a8a800c04309113ffe362869e9ffb1fcc5dc4ffb8ce21c843824ff9838e1a4a7fbcfef0fde3fca7facbbd0eca2eca7f9caed1fe30d045674847826a0a4c4234fef9fc62bea7f6c6df0db22bd47128b049fd71d7c6424fe98cf62f3a7f3c77d0d753f963b18bda9fc73dfc56f4fe18bc217745f745718fa615c43474fdf8086106c29a84889fbb1d945ed4fdb880210927ecc5610ac621027ebc6d915953f565a386c716913f4e7be8b949fa3010c43a84870912243422cc3fd08b13f3e2db87e09f9b2a7452c8bf09f97063c3234fc983da07ac5e74fc79e0e2e627e2c7dd17253f0e29a863e9f8306ec34f4fbf9d3a30d4666852902fa18d27dec6a10d3a3eee14081de9f731d8c5c84fb79ad215527dacbb50a762d7a7d9c6c70db23ea429d8bae9e1f3c3c40c4fb1882206ec3504faf841a006c0d98c0c9f5b33b45c64fab889e3a227d4c6c70dbe2d727d3c3ab194d3e9608e80d5110a225a7d1c52708dd3e865ee8b1e9f3f1b1c35d4f9d8862103a7cdc5190aa93e6615987a09f2f0edc1da8bf09f2b1b343f14f9381d20c7a7c8c8191c0a1dbc58286cd16013e3e158818307ed3e3629d84869f171b4c3f04f898136025c3224e0d95263832004c425001224227c3c2df11f93e167b6881c9f070ed46274f81831e21444504f7f86822b027bec7ed171d3dee2ee8f79884215d27bbc89d031d3dd61d5881c9ee73dcc1a4833f15a13dce56b834315e53dc640e83ab16853dbe7b7833706862bba7b7cad1065a2b4a7b6cb891ed718545bc4f698a36149425845398a7214cc5f84f678936127c3e54f65990637027b1c0df1ec30e4c1834f5f81de16727aecf5d15a60d3455a4f5d86720cdc5584f5b963a1c7c58c4f5982ea066a7abc75900da10e43514f55854e0aac0dc4f53840e1b0a7a8c6cf0d753d3e2928521081d3d1e020803d0b593b765658ac71d8e2aea758cab714862ad26cdc52508ed2ffe33b8d9a949f299c5274a6b87560ecc5864a67903a290c76e4a639486297e58f8e051639296e3b0870294af37ec529c71f0d15293e5928d191615292e338868a943328645da871f174d291e0168eb094870ecc40e4a3f8a76010c2434a3b8c6214a431a808b02fa1e4435985ac946f022c31b4633805a00ac18446318c6602343184a338112021431b4a2f82fa0412515c4330955289e21484aa944b2ffc5cd4a2194422b4c1988ab094430d1c1978ab494331c6c3948ba4942b2b040778b149423162c0ab8586940303fc18f49d7802e275a4fece4f0ffe1ca457f49dd80d204b24edc041007e1b0a4ebc0dd13ab0c2418389d184fe07824e3c43d0b0d27062e189bf8da61f9a4dbc5c3135f1b7c3f349ad838a306a00eca19003926ae50089ac935327f44d549a793ea26a24d2c9ed134d268e51089a4933b28244d14991943a26724b2ca151321258e4fc896492c327a44b1495393c225824a6ca1112a52526506894c926727944a4493193e224ca493ca051261248e4ee892691ef276c491403b805200ea018c9d70061007e00f88f681230a6c7a3404980520122025c0290095008604a8020808b0254022402180660082022c0330089005600a80908027004c04840118022024200eca63003926b6525801c9357291c00e49a9947e00724d3ca3700392696535801c9347294c00e499d94ce00724c8ca5f00392596521801c92c728cc00e4961945600724a9ca5b0039253652b801c929328bc00e493394760072498ca4f0039249e513801c9247289400e4087810e0072042c08500390106020801c807f00fc00e403b80760072018c031003923de4ea801c8113022400e403d807a007202dc8f700b5002647b800880fb254c03e484f92a6213a48fc953124521ae4c8886a90a32644428484b9322212a43ec9af10f921264d78848915326bc4544889935e2222442c9af11091a064e0868085db270417649019382253247fc9c1123d22ee4e088ba914f270445348839382220a478c9bf11e122e64df88b8918326dc46041b1936e06c205ac9b7016923f64e389a490f3271c43c48e5938e2392451c9d11145051e47e814690df23f443748eb91fa23aa465c961129113b64ce84ec880f2674203426f933a09ba3ecc9ad0fb123264d587d89183269c3ec48a393461f6244dc9a90fb11a064b1868090ff25943404569926615a243ec9310ad113b649384ec880f2404203487991fe101a176c8c905d921de46582ec84df230413741b1914606c20a3c89b028d02d643e80b490df21fc05a407d90f201f2435c87700f9016e437805a90d321a402d485190d6016a004c8510011213e42780089097212c00448499092002260cc02f183137d63948df4936b19bc4da4d5f802a357a079c03501e507d601b81f49d9f) (ReplayFast.packedGroup 6 0x410e39a89aca053185463b8af89fdb070c7efcb0706b32b44137c34d1565087640e83b5076e200c3ff863f204a0dd42728bf0815f2bec8538b0715a22acc57e85df14ea28c44f390a91392272c4e689cf1d4624e4756895f204a02bc653881b103a2be482186110c3642e457f9029179a21c47ef892900ae03340c485770afa191c3e99037083e06fc29f87290d1902be2ef90251ce624e41a38af314ea28c44f383a7076e0ed45e680af216e3fb4320837515fe060c08a81c50e6a0fdc2bb82b1206e051e11e826e815f28c41db8a75076a21d44448bcd112224e475183350bbe279c3088615102e2be485a90b306ee03340c48577028e1f4c3eb903706b202bc08b8221043a06c2854cafd214e2c1c85890af1039429e57e8ad106920d348538afd0bbe29d451889e71036207430d87dd136626ec640895f10061ffc1ba83772159429e6b783b5076e177c53a8a3113ce200c3ff837506ee34e44ad90a8a0871f8c36c86c720993f7e57e861b0bbe2b448538a751462279c85c8bcd20862fbc57f8f4d1fbe2bd285cc7790eda2c047ca8b04a15729dc008801500262582853cafd0c32186c53a8a3113ce42ac85350af95fa186430d85df0ffe200c1bb837514ea28c44f390af17de2f34855881a9fdb3fb43f150b78bbe19040c4863f146229d48128bcd13ce14e45f78b051f862bd437287e2a16b177c8148aff1e9a1f8c57a86d9160a14ec15b87a0a053071439a902915ea16f42d3846518362c02859ca3114ea2f342ef89e717de42bc8218aff0fc61b6480b8b04a0872f345f788711fc210840629043207a06fc34850b1876a0edc2ef8a751462279c40187ff06ea0ddc8578bef179a186440c8773214942be399872f15fe424458250ada15242ae3ba90a4a15340944389093113a13947e550a7979a2fbc39290a58fe62c0a851c10b0c8142862ef8b68a13f3e2481286411eef21c409d8f76a137104424449938a5e112c243461382da184c5e641c38386416a46fc5eb10a2253a0e1c8df0386264c56d909b103942760098932a137185456e902f18ee2baa4c9d09906860d044c9881ca107004c4c849938c2a2b3484087e48387237c7fb83b7076a070c56d902f15d61f8c3f285b70b862ac456e8ad90c2a264c2f28f2903123f5e4e6895f0c81264e5168a711fae01f44c9886b11322f3430a89e305be0dcc84d89c91396270c4e688d11a2e39cc471895f10323f0c5f79083213a0c040e4826315c6379436c8ae8a13b0b7c086811501861674322811d089e14ec1b0823f0ef53f0e2f18fc2a137278c53883731c9e20042f1908317dd3f5e30a8fd71031420e398873515d21b645714fd78ed61ddc57486cd15c914363f98ae681eb16742cb80b101e9070e46f8ff720a242641a083ab14520ed41db83a705be0dcc3fd83510fca1f8c2e1908114da2ae44ef8abb0c2a3f5c4e489cd11a2345c4af850d0bc61794849889f0386220c835c301212a03527ebc61513be29b41d583b5076e0b7c1b98e4f1e5220042f18fd717de41ac4688d17103221b44c48bef179a1854433876b21061cda7ebc7350e623f5c562509986822af284bcbc91001425605385670b31424e5f78f811799424636c87e2a11f0d0c566508d8e523b9283bc86b20ee221c00180d4a1170b3c3e850898ede2ec2843c1c30601227e44f8bcd031e42162978644a107071c39a830117de21445e688870a260354053859ca10316dc55f4f818c32409466185e31f02191283fc6ff048d41f63f98b1ca0f71fcc5645079886e1a9283bc86b179a221c80380d5015a02a4460870106c141d62448a84a0e710dc2c350718862161a837c899023941b63f98bb68ad3000c0038568a0d7256c44f8bcd1986063c322506182c6190246fcff711be418482d506985be27244e188d11182238c1ae835b035e1c04123805503860474833c0cb060141963f98b9aa0c3177c72789c3103a186430d881b06e60b7c471835b05260d744e488d112723234829906114e228b44358bcd1132047406883010aee068c81b50619272414c40e86190c36206c14988d105be0d045368a2920c1418e0688300a0c321ac5e68899023a417e068905d860215dc0de9036a0a7158c065857691bf3fdc82988df20b72b8482cc3411585415e5fd889aa0ab18742cc4ca38c3a328a7c7c61d19d5237e1d583b507660edc1b985df1c9e27244e189cd1272224446888e312be3e3c07cca2d13c629c43ed82df204a21c45e6887511be2254444834f019e362c180857d1c12158c81b8add01f2068c0e0836115c604747a6818915b2191c23e81169f1f0eac1a08ab90682177c72789cd12be272c73989c911a224e475183b5076e0e9c16f8373191a40945368a29179a3e3c56281c70602032c82a4f8f8fc61b7c36c86c715762b2c563853b0eca3e3a82ad03d0ae223027c7c7a11f1e191a829d05115c22bac2ef8d6f1c9d41461a183411599143632088190c7e060c28683f307ee21c413d889d074a04c40c750258c324092820c87120822f327fbcfef1fee413e3f78b08a09b2c143b28b00a0972c0c3b18b04a093107c24250478d9e3332822c66f1839410e06680c52083365c20b8844a07f12dc47f8bcca07b19d43398844a07718548095039973a1d8c5cd50378ac2158c42240af815e03e281acf9f08d63032819cbbd188e)) (q (ReplayFast.packedGroup 6 0x17947cb510192b63b547e18d96a1ff0dd486fc731100127a657a89e910390c5e68b8939062e404a4f4c3a707662bbc40c8a7713d21d7c3b28b010da61af435d82090416117c23190df007d428e49c8d1712be38248519012a1fb38ec3ff50fb80a63f7a87cc375100143de1378b06a1eb1b6c67144599d5a1162879c053214f429c58450ef8cf607ac35550c1881613c421e50a78fde2bea84fc6c919c541fe7eb8e4ea0f7113c2ce50698c7e059432350678fde3db2831c44720f5416e21b90298b6a161a7fbd0c103213fc60d7907e914322844004fdb8bce17a48468f969f03071c833903c91ab0dcc46a89cf1032393c400876b0bce17a43988f9691431c6c832405380a6416a445c71b1736070e3f98b8881f3394418f4053a05202bc7f8837300a6070c56d85df1c9e27244e189cd1272224446888e312be222c1db83b3076a0eac07c41c380a640a405781c311171434574883315ae0cf4558450d95be206c3b1850c8c870af43d141c380a640a405783ab15ae20cc57483b315a60ed41db8a2d13ca29cc5388ff10386184430c8615102e2b7c4388add118616dc2d38c150fce222c07f85db0bee17ec727806d01c2272c12d858b1ce60af424787a10a762b620e1cff715bd014e7f89029015e014c0e183730682207430d86192132177c727881b145229b411ec2df1386238c1ad829306ba272446889c500fa21ac5e688bf113241a42b19037023a06f483142218d3e1a8c36f843a83870eac867883304420d043218abd14da28a456582df06e6393c4e488d1138a270c47189390c320ed41db8f9110ea22547c080cb01a204741b081c3047a40dc42488c1080215d20e1c2df1c9e0dcc1db80d10c320ed443588a1139223444e289cd12be0eac0e14f81938a4172110c341145243bc4e6895f139223441d583b5076e08841b8909f0c87177c55e4221a1de27344af864310320b7c1b989c911a22714756893921e62af47c0805701a20c0411081bd038e429c7ed90251f213f6e49c8905206e23047ed857aa14f429c2bb90371f213e0616f837311a227141d583b5076e3e040c78640a1e7179487946439512177c32150f38bc6177c7cb876b16e543be1b98e4f1e5220042f185df13f62a245228b730e6232847cb405380a643b61a0833b1571433e1a08ab8a0f715942cb479f8fe62d2a029d0291fe202bc0298f7f10660d043cf8acb0c32186c1e9837305be29b4514907b1c9e27244e188d111c60d741ad881b0eda1d8c03e886b117e2264867811d00aa04d412381bd0601433e00180a906e2091a83dc615210228a453686190c36176c2f185e50b1202fc40d837305be1db43b28bcd0fce41ec40089c9139a23444af89c506e2424a83dc7310e5243b45f7479f8c2a420440b8acb14521e7c72789cb1ce6433c38d907aa1d31fcc5c050cf8c2a18443cc853b21022afc55d85a713823d342228ac71d6a2b12846c2b70e621e6a4e2c023004a0c023cfc9df0c7a17942f18a6d102e18647c88f970f3e2712469c0990f411e7e15b873111a639cc3cf506b8b4e222e60a8e0b016e433a029c0531efd190e04d80970c85014e81480af1fe20d04029413b8fe62a82029ca29103a0ed41db881910660f4c5658e050ed61d940299081111627244e189cd11a2238c4af8a6d076a0edc1b98f91117641ac2f2864100aa0b7c09d813306020d840de8246a0d7063c32089c58bb6178c2c489df017e0dc45f7488ba1021f9c1b98e4f1e5220042f187310e52277c7e686c71589014e1e98a4310662b2c40e8e0510321dac3b290ef1a2e2344751875f076a0edc02987df14da2b1c435888b0d76111407a4053a1d215ac1b987e7138a3e44835890500a6015c2f28f29139a257c7128fa916b6071c84649c5953a1b1c54c8f890e5227144ac506b86e60b7c7c888830ad643cc0e3906aa1e743cc3f98ba4a1e71f9c36390f18fe62eb2877c8190ed620741da83b706e6256c4e48f2910021e5c7c4818f0c8943b650586c7141d43a61da83b70ad60dcc16f84790b8627045078a9d1f2221c44d789051746071c39490e91392270c75188d111c63b94346830100b2015c33a9006a1d71fcc5da50e986e6393c79488010bc61cd46cb50db922e3e327f8cff1216f42dc5764ff1a05202bc86d8ff0a1cf157c2cb50e58a76438e3b28798a1c31b4c66650dfa01a437607d831ea1b720a43f7833b1685436629d87a0a1af16f45ea50d3a1a63dfa86ac18517e1434e3f78ff0a10f1d8c7fe437185be0dc484350d18b8641ca867c5b71c16161c85d80e10812176403487f3219b147c26950cb8e721a72864c8451f21431e1a1902ea18b2edc3388ba8827f14ec712813f0c891c7629b871d0f31116624384592001430e0218484831f063c860c86b114142fe10586c2840b081418e50bd9c0a3df285dc14b0172038285cc34521693e3601c80331f1a290285bc7ef15bd42d656087ef159d42ce5d087ef171142c63648ccca15b3e4485684e317dd42be8178aeaa15b205c7c8879909d62fba854c4871509423e3f78a68a05340a41a0834515d540a68478ab09fef2ba4702850c9f9726e45fd86ae8a731fbc5df41c38a723f2a057c1c3015e2bea7f6c375100209841ad4f998eda3e627c8c3b7076a2f32057c1c31fee02bc57b8fed15fa40a43f18f912149429e6618513090d) (ReplayFast.packedGroup 6 0x139c0f481a1074e241442284230ac645d64608313063a29e28b7c03922dd45ce3b288190a2245b401c881b12e205b4337872911a61e6443888531252243c8b9868b17ea272c3ff84e30c7a011a8b9c51107fa138422a8615008d45b63b28819089e11143b2861122da234c54689991d4632c474b8a890fba2aa48b8c5b70b4d45b6308844f0eca1ca48b887990f3645b4296853b19ca281c4ff8bf51372272c40d87dd0ffe20041ea8a1b0bb627cc2dd8f80a2e300e43b2866f0e5226644cb8ea31902306c3458ce50ffe200440d8269083a05144b8916f97de45a28b6c0390eca19bc39487990f3614dc23d868b17ea272c40d87ff100225c48b4814504ca2fba4b8c7650e520a541458cd512e21e6a8b5c177020545a6288916782da2f328b2c2030469458e4199090993316242c581591931305e7b18c1697d719dc5f551618d2e1a64281515f886640a2864c013002a00f2223c4470896432289fc77d0d79352e2a58d4aa2631fcc6dd85d8a1a716b42928cf2a15f17043f250778822161a83ac8310fc9417e1a089e0a0bb10e472f4a058be62a4c5025007890a29027fcc09b012a41d2502ca050c093f6e2a8866c9fab0b3c1fa4f83a23a2ab24e2cd2d0f99235616787cc90ff446c5bb450d8bfe17bc5ca41a7815e434c0638ae9034e14321b8c1a304ba091a0d3cae9145a278c538837305be0eac56b90af228217042dd85c515622b6c56e8ad9019e069c40b861d06e2272449c88d11b1a0c048ae873104c63bba0d3c55f019e0ed41db837305be23541808ca110ea01f41b889c91272345c89f88c10af2165c0d3841f0802113c43f48b3a262272a11ec1a7039906be3f98ade818f434c0579051018e07e40d788b30b8216ec11e834113bd08f61b9847d068228a455e8abf138a187c11e48b3867622ca0d7c1f9018e0dcc16f863b102e3f542e085bb08fa0d0455e8a2913be27141b88f911392272c4e1893911a239cc4718fdb211a06bc82e872f200d271630e9148835f205c3cc8cc3076e0ed4429895510ea0b7c1b988d1138a205c7ed8f91127218842af88c11f0613840d7857b202a19fc06588489f070b7c1b989c51fb642347c141af80b206ba7eac3ab11670d044594f81906a198a459d14115711a0605b80e0837b239c34040c7818e17042dd81f9103a11f41a08a2913be2af40de8abe88fb0d0453641f986822b2a063c81d1eea458482f8f7522be459406388190ed60b7c1b989c911a2271475183b5076e2f348b181c70e523e0434640c790321dac3b289cb1ce60d041da83b3076e3dd41b98fd50e5228a4063809b01321e8a063c9c91386238c4e58e731d46071c34686730cea3fe446882df060227144598bcd10ea241481e88ad018e07e483b8059056e108c3d1847d044545961b988010e52458e7ba8ced1fab1f943f388351fa945868a08a80a2bf450451e505f903a0eac8a08b4c847b417c11e881aa0bf393c87f85e90bce2fbc8978bcca00f03447cb4f839f220b7c82f8f96835f225416f805709c215ec0659007023a06bc1b049458e521e62340c35b0dfa206a0dec8d50abe0ecc40c8e050eca1dac0de8371019627247c1894486e3393c87f915c837b3e441b982df06e20c040de81c722ba393c4e48939118215ec2008680a2bb17a42f38f96a2b723ac4e75159976e455e3f98b92a2ab023408250d3a1a642da8a9c57922a3315c464514f988e2e328a6c48f081210f28a3d1471799452e2f78588a2930d0455f5147a07a228a8a2c7ef1629450e7ba8b50a28320d43f2513fa02a345c2af9013118203ac33f88489ccb071c732513d8d8e1f8a89dca43163144e640c8e050eca2eb289bc62b0c52403289ac353103544ce5fa889aa26339cc3cc48d38136234a897c3b5221d32463a98c90a25b107c6d9512b883611fa893c7ed15453606893809f014636043365129932e1e62893c09f014619aa892c7ef16f1448e01c80350b3544863f78a4ca23f1d8c40d511d8fde2a4288dc7ef16d144462df9110a23319dc47e5117808e445602d892ea2272ef43f78b90a10f421c40d51118bfe41ca881c7ef168543ee3f98b9497ab16fc2f7907288b316e45ea40af815e014c56890fb08b220cc8818af2a0d716dc835510d9eea2bca881c347156543ce35487d30b2d429636687e688b343ec879805315fa2b440578b0508b2184430a8afb15f2440c57a910d10361d8c852510f8eda206a886c53b0c2a2be430c861b0c2229d451889e7076a205c4388ab30086442c4e489cb1d5a39cc80084870f32104422287170e52169c57f87df0d39442e87f91071b2e44262f1872f0ffd441e2f2910586ee200a881c5bd0b4e16ac232846108ba2c043b2881b074e0ecc577810101fe42ac102896088b3116440e49e993d22c0a86ac53b1c4a3f0c32285e521a927a63f98afa88b3206402983b5076e2b4457e90f321f62c144f4853b14ea28c43b2876b10a6243c8818ab30086441422c89c8a20b43fc1da8a3114ea0edc3b5887113ce44147569100a2071dac29d8a751462279c88189cb139a39cc4af813f1f863e5c39882b70f45440e1da83b7146229d43b58875111221c43b28b010ebe0ecc4f390ff22023ab468b910501ea11147cf89fd0bc6440a882d0ff0eca2c043b5875f0a7629d451889e70086400424384451f3e2bfc4fe841d2207)))) (q (q (q (ReplayFast.packedGroup 6 0x20cc92083f3032601b2920c833247f0b3c1f848f186e60dfc1de88f11b2d14be7e1863f0c8214bc09e8bf0a47b29ec0098011002a269291dce9d186a05f408149858ce21c8c11f870906be23ac4c252398bde464a91bc553106e19b291ac027004a1a4a919c9df14da21b2918c6bd0d76117c10480409317016c4c58736a45f05ec081495394de004c00a801112a548b60bd8104a4571d845815229893e358260bc2b917e1002e0058c168737002c1cd5137801644da864c00b219132460058c908e8b002c3a25173801645ca64cc00b193140ae005902aa01b002c806502d801640b27abc00b1ead021e00580869467002c51940858016021201ec00b007902260058088807f002c01f4f4780163d1a020c00b0081276e00589da8c13002c304475980161d62302c00b0c093cae0058f2a9d8b002c7624d658016359265dc00b19750e660058398981f002c607406d801601b2913cbe31db1489627f843ca44709ec16b5221829a04b290fc259050948761398250a353002c8d4521b872a053c183521982a6066a8b3c50b22cd46a63af876513b6253247cd1a911f1485e30a863e97cb108420c8be4a3cb1f54055881910361aa435583fd03560a548f252158efa1afa908c5530d9e12b24d6cc1b135a4842909c1c5242306fc5f3520f877e3b8a906c5c51f15481e2e291e0a40b040418f52038dce1faa8f6c835215d477e021900123f612128dcc73506f620028d6c177020945b63d38668a0bf1b446684e97904e34862e287e0943b113c20f90c2941b1d943d04a09997a30724fcd2070d5527d6080832493e3087c00e49ed853a0fda4f2c3f307de1f0c41c49e182e20fda4b0c1e9063a18ce1d3802f8ede206a016c0e91a4100ae2a587c680532184022400f81d233ea006c3b117e1002e007800d001600b44d4802924062642014c00f001a002c319896112a60d0419e89e5134e00a48ef894d003a0034005800f005600bc10f8a0c805b0034005800f005a272465887dd143a18cc4b089ed1c4200bc4f08a0c805b00bc50689ed001e00340059205143a18cc4b0802d12e627864a98341067a27944d3802923be253400e876522d924ce2ef8d44805b0034005800f0c66258401689f5067a2782016c9f9001a002c0079205143a18cc4b0802f141a27b41df89f1005a268c1b98dc112ca1fcc493402d801a002c007863312c220a43f1802d126527e6006800b001e18cc4b089f91267417c49949f993da481450e802f141a003c006800b1dc600b44a689f9003a46b410f8c37134527e68dc89f5001e003400586330fc625844188825141247b44d1402d805e2834007800b001a00a44a6866f197a1b9c375801d13f23a5c20f89a30d161c643f68964805327b4014802d22cb1b548b2520b8abe166a8f9c16302ca2072523c29f05ad018e154820e805f0034005800f240a28743198961005e00b48f98a470dc224cc063893100c61a8a8f9d20523e62872904c2ab041d019615d83791ddd018e03180650fea1fc43ad520783d20c92902c00f00160034901c63312c20d144a95201832a19928ffc295103547f68c184b70e150b9e173856311f947ee2848540a3f3191c285853ea3ef107c6c487d30af147d60779012a3e700bc01686d90d4147c63fb8930805700ac4d151ef8bbe393a8f6c5df1aed46668cc89a2a3d722a40e651e98a221aa2225c61d0896165a2f6c851129e17b28f3c6d50fcd47964229168a3c716ec2d5518583de46128f0c8331971477e37391b8a3bb1d8c60551db841a1b0a8ecc77310e1475e6618046a3ab139c3ff50df86fe437a6ebcdd70b3547067228bfe8057249c017802b2381474e4168d46a3a3179c3ff49ed93da003c006800b0c66258419589e0a0c30ffc25b46178c2e41828e7c85111de0e0a8e6c8a31361388e3b086771c45472e15082d4a3930edc7914ce78ed6339a8e3c4e109c635128e2c14502823822644c76b1911328630e8ca0a38707fc1e08322a38317e42c651bd990246f43ff51bf8efa411a8decc4b11fa1a142ba51bb8312191a8dcc029005a46de1688238a36b16ec8a051b39fb222940e551b18d821e1410651af8ce619d442051ad80c600a401691ab846a08e414e82d6a35339cc6f251a78cd21f7c33251a5831a386c6c651a38d5a03b47e451a18e5200728cfc42108322f9a8cec8a313852fce2af8bdd17e6362a8cdc6771d1146663f78926a32f185452751958e6a0dec40351938b6616226eac1c91ba91d163a2874300d9464603480670eb9463e2cd918d9d0e1ab28c5ccf9090d46262288453179d0e6e1cd839d00d9461e2048476a30b25cc3555183851e06a4122518183b61a7a8bfc6710ec61a2c8bec85722f732f44cb517989c6237a88bc8010ffe0df41bd84e3222d45de0ba8198a2eb0c8418e80b7078e0412211c4db084544ce899868aa2e7076c3a28743060a0c240aa806c933b2a5c009801113392f960e08be4a2db335473cc81b03d239e275ac37f0e6a20024b8c67505c223f210fc7290cde1d9440d897122da1aa44da8eb512e6388401384e7197a32044cc8c1b1002234c3cd814504d221b41ea88c7043e0af28b6c765103625c41d388190cde1ca401c916d0a2245cc4cc89971d4638846408c1b0d16339466a87ff10020ff40f484e7028a09a48b79177121611542c99174a2ef) (ReplayFast.packedGroup 6 0x49b454f4e179b7e157c051809d0fba2aac08785c51d5212cc2588411088a385a200c10d00fe02040418e0d1b7e157c5378dcb155e1f747608aab153620d454184011d161ffc4e489390aea36342088a770d42076c6f94401821e1f7c3638ea91c8504366df855f14de16446e58aaf0ad6024c4ec89b3137226c46258c8117f6344c2bb857510061ffc066841109d209b438b872900b62a6c484869d080211e4086844f153e1b1c55585cb088d0436086859a88032a6c54384250d9210041fe8e7e9fd71ca46b84dbf8146027c040807f01062a3c6aa8dbf155616ec93e4d2f882234ba6dfca6f251a2a6c69e8c81189632f41a58a831aaa372c55780a30142027c9488a871b7e1c5c3948aa7106e19a47f587cca5233554547808100fe020c2dc927fa4fe38326dfc41f1b1247dc40087ff0d2619cc33a85e704d236fa946d28d1aaa2a3c051809f010201fc0419291151e15ac9494e8b8e363a2a949ca6f068a0d341a5833914ee29cc5418a7b03b60f7c5008ec4a52349d4334528f86de2002946ca6f068a0d3453b8c4314e54a2e040807f01064a263f98e0c8a17142c28a8798a50f1d8c73452858eda2f325e3c6cb178d4a0e33b8faaa503020403f80831c1949fe051809f0cca188c2238a8ea4fb49d4332527b8e32380a93cc309016e3b120c2c1850c812ff63ee8bfd0d1d49de38f868ca4eb188c7065115a22a14fa6bac7291ae935b638d8d6c9c63157c7d54d998146028402f80611c623662937c5df1cb549b6413821f155d45ee76385df132e41566408e5aa07b14ec20f879922f61a2a72ec5df1b57107c6ba4d8f85ca415a223ce5d153e363c22386cb1bb9111e2238dab14f639744328ea9088e3c3e007881c952711bc35d456588221a72223c5651516111c72e87dd0abe020403f8083136626c46258c811a26166481d8ea91c1a2a5c2ed88650be615d45578859882234bc3ff4565888e159454380a3014221642ed8a930bde17e481e8a97155e2a9c30a87dd13662064640875f0ffe3abe38b87ca90b3111c72e8a9f1d5249b4787859c888f15945438e5d153e111c3628aa710b23abc545903d0b0d3abe72e8a9f088e1b1455386cb14e615945438a230126020403f89d90106157c3ee89b3137226c46258c811ce6344c2cc859b20aa40ec30f8ea91c1a2a5c2ed85f31a4e2abc20d847b10061ffc13691c517de3e645e6485988223abc9378a8b1a4e1f742ed89b11d522162937ceaf088e397454f86c5154e1594543903d1d521664936c8cb13761f7281ec5db152617bc54b861512793abe040807f0106157c5458e0d1d5e185475485ef152d3abe72e8a9f088e01fc04080831c1a1b14742caa71a63381474544478aca397454f808100fe020c4328ea90fba20644d88d130b3a166480987d30ace3834545844714e61b4475744479cba1f744328ea9103a26cc65e8587150e2a6c511809313b2104434781bf088e3a7a2b2ce5d153e288c051809d13b211e47428a9b10ca3aa46c786d70d9e1f745398aa7136626c465e8d131a6216742cc8819088a1f4c2b385650ed612ac22b841112161a3c0df88449a6339747428d8f0fba26cc65e8a6f01d22a7c4328ea91536028c04e80ef01da03ac53d8d31207a12aa698c6b71a6140f63678aa71c0a2a8c20888191446024c4ec876d0ed62f3481e868b0e5247fe3f68aae9d53028c04f86110c2a199454b4e859cba2a7c3648d8f9cba2a7c6c78a6e9cbb028c04e91ff0fba26e44d88bfb1a263aa472e8a871d0a2a2c2af8597088a12c436d8ced154d39766898a230146028404989d9089e35fc2ce90f30fa6159c2b2875f0eca1dbc3bb881d0d5a2a9c551816b0e723f2472e87ca9d532a6c9378ea90bb6372c54b926d155d3a1635385911d0a1b6c21b8aa712821d9487951ff8fba26c460f8615152e01fc04080831c1a027c30880a30cca17bc545855f0be62abc2ed861d0c3e288c04989d90fba349c4d98411189632044a085770ffe200c0a084e904da2fbc5e6877923fe1aba937ca9b1d522a5c30a8a9b1d5249ba939c84902d621d2754cea91b0149be54d87dd1362344c4d98c4b152e49bc83b87dd1376257c4d98cbd196219bc5118093010201fc4ec80830d161a3c1358e0d0fde2abc69f821f1daa1ccc7c78ca70ef2016c5f7892f179a05ac8f98ed724e314fc322526f810201fc0418a8b0abe165c4a084110aea177c55787ef1c1949b630a8a23012627643ee89b3137632c4640895f1daa1ffc69f8f8f194e1cd439987790c2e2fc2754c7dd24da2a0c6e58aaf24de26cc64085db1d522a4a937d26d15061644051809f00fe020c33286111d7618e28c3c4b1230e12ca936c82f106e49ae557821f154d22be03e88af03ed321e1df8067060e052c0a7836507de1fd414d8c87060949a61b78b0aa4cf0b443e452658e321c0a931cb0b1d422cd2930c32100c60c7a92fc1571ac2497600c80e2a21f0c241828155221d496e1c6838f00d9496618483050d3e1a840aa84ff221f0a0c036428b8516443a92bc7ff10061cbc1bb8d96a347307c68990f30b2e16743bb87d30aca159c8d150f3983e344c8795255855a0f44046878ea4a716dc2c352518a020564036524f8bb21fdc0b78149025949363c186290a55492e120870aa493154c2df8662a48f1b44922c2010d79378e3998de2a487)) (q (ReplayFast.packedGroup 6 0x2fc24e3cc811b962abc4b6928b154525d60868dcb155e2a5c2ef808100fe020c4ba89b3190225b485649758716390a421c3670e7735bc401438b8e760e2c545810f0d0601740308843138e16243f280e10e762a1c68f8a8310662a9c0868a970a7625d44148aaf1d020184341810f07162a2c42189c70fce29bc36a8a731c262a3c92984112002244c7568cbd13323af43494e13821a2a5c050809f00fe164430a81051c2632ac1f74e1387be0e1418f8e1314fd210e1c58a8b0b6e2a3c040807f01064a24421497587162a2c68f8a83153e25d463b8a8f021a2a5c050809f19560fda4e3c019138d38b600c80e092eb347c5418829106649aa39dc38b1516347c54185c30e762a7c4ba8aa7043e31545574975906638744ba473b87162704545438b9a3e043454b8a2301261cec54f838b155e3a042ef87ff13922734751893912be39d45438e2d151e18546538d3f1c121904812861705320c5c7bb4e75883e37ce790857487171cec54f8d1f150620a47ca873b153e347c5418829191e020c040807f1e9642ac050809f07f20e2c0d38a7e8e77347c5418df3155e20a4741873b103538561a08a6e9be71cec68f8a83043e2a9c4198d938142027c6ce83f68e7719bc68f8a83021a2a5c05180a10ebe1d9439d8aa7155e20cc3e687cf0e2e1b9472e8a869a3f043454b80a301423aec94c875f1c22347c5478d991af62a7c3b2866f0e762a9c55786e70f96369c38b81bb0d1a1f9c5fa85b71396373c5454d1f94de37cc6c98a871c224a643af8ebb0146028404e8d7b153e1d94337844f154e1b9c6d387cb046e06ec38b81e91a3e1a326cccdf314dd364e2c88e112532364c4e08e749b27043454b8a6f031a185475d92991c222a2c6c9875f021a2a5c05180a11af61bac54f87650e762a9c55787cb0bbe1c5c87e86409b272a2c0868a9714de06342c88ebb253238443af86831c2a1b4c8ff8aa31b32364a70ac07f153e1d9455386e51c2a006400d929d820a49828ffc55f021a2a5c30a86d30d7611142cb8d1712b619042ef91fe9c9318542af85df1c92165a73aca9f12ea39d294dc4211a4d38467088aaaa10b1864842529990360eac94bceab14fd4a5633786aa9d031ca455386cd1d014a4e38f86711b821a341b381bb06094a46182927f863a49f60d981e0a24f1d8c893473b8eca2a9c412873a9d77372c75d50ada5122a8a75dcebb14f60eb41e9928b1546447c553881b021a028c050875f0ede1f2c3e68a9f0d9a20f275dc68300be0184945875c9d17028404e8239036608da742c40d08e134c63b687a0821b04345558e111a61384e5218a7a821b3aac53f8d310756027c70980a3021a2a2c2e08c610cc939ee05180a10e2e1c7c3e586c5153534c66988a83106a2aac709810d1516020403f80831cf62a3c2d9927e9cf734c45418837154e020403f80831c1a3a1473d881a9d0b01fc04080831a622a0c7428e0d0c3e187441a8aab106e1f7474f89b91ce626cc6408dcb155e2a9c511809313b20ed487f887124ae42b40a28e8b10013a16541808100fe020c7068d31106e3a126c0c017025934c6709810d1516372c55780a30142027c6c086690b8218445558d31154e3aec54187dd1366320440c881d0ebe0e9c3e683f50e2e3bea75dc0a3013e384c33492810c223aea698c0a3013e384c33492810c2234c2709c10d1c262a2a8f2c81d02d616628aec75f1b39392642a89429b7f0df4697c5e91005305e2f3841b0ae90ad615a8c1685731cc415c879a90ef157c6934865883e349a086c10d1b0236fc2af8a6f0b22372c557856b1446028c050809f012627646978aa710ca19a4308881d10321d7c14c87cd0f9e1c5c8f28aab0b96390c3678e490dd21b6c4d989b1153e29cc54d8cbd190223f46898ca31c06410c71987ff251a2f742cc81bf22ba01f40758876a3cb36fc5378a23012627642e286d90dce1b345438a9b14e62a7c50e8ea9889e468c48848658ad604346c08dbf0b22043c2e58d2f154e157c6e58aaf10ca390e3ee8aaa90cb176c51180a30142024c4ec89b31372312c6408bfb0aee15d43ff88650e2e2a7c3e887cd1c921d7c8f288fc9a5f29bc93e8aab1c8629bc6df855f1b962abc93e8aab0fba26c4689928d194626cc6408c4b0ad604346c085910b9611e431d80a3013e34bc30886690bb621943ff8803153e1cbc13691c50eca3aa2697c0a1013e4a42432c6a70bb621943ff85750d9234ba93ecdbf021a028c050809f021e19a4308927d15064a4663683f6a4fb18442c8927d1eea29fa93ec08300fe1fdc31c410d94de04345558835150649f41988a7aa4fb372c5578a6f021a2aac41a8a8310622a9c050809d068e0cf45398a771af62a7c10f8a9b03b61b8411c410d94de0d2c541810d0fb90ee63b683b9103504364d88d13137239cc4d98c810fb6372c557810d0bce17a46df855f14de16442b5863b1446024c4ec8837154e111c65185cb08f249f43b6928d179a21c45f789290e62475c40082650f454a36076861f0b3149f64dc8e73136632046e58aaf0c76206430f8ea924db1cc440082650f353aa64dc8e731446024c4ec805b17de24bc5e691d705161e82651cd13194539fe0ea830a821b29bc0868aa7106220dc5558e4386962a0a70bc3af08031de440d410d821a10045438e170fba2aac36f86d31536) (ReplayFast.packedGroup 6 0x2a0c7a58aaf00ba24d4689806104322a6c02f8a8718662a2c7a68a8f0abe29bc5ee8a7b1e1e404a0b2c4451bd21aea09fcd9d0639027e2c88d5500be2a1c10c905b1535017602e871700be2a1c10c8a9b0d3a027c21b8a8a8147364c6d38aa71bee2a8a04fc2191536043454b805d0bbe1c5c2b28d448127005c0ea8ec480c3043430a8a9680bf018455581651b260284051821915361b643e5875f00be4a64541406180be04346e58aaf0fb601740b28d9301460284040807f010620f43e68ea525121e4a02fc09f08f2086454d805f00c2024c09f843b113e364c6d386950eb62a8c4148fcf088e2a3a44fc09304322a6c05180a102ca1b6441987d082cb020403f808312822a9a09fc89f0126020403f8083027e20cc4148915154d04fe10c8a9b0126027c040808302ca265409f913d0f2104fe205801b0102017c09f8714932b043454b809302ca2a9c29d82191536027c20484110102020c3c78f9f153e26542448efd1d2a29ba4cacaa3021a2a5c5538ead1332372c7638aae82cb086454d80a3014239b2049c16514ee26545538093105a3092049c995154e2aac0868a971446024c040807f13b2020c557805d0fba26cc640928b15461c943938d7b1036206430c8e0d0fee29fc6cad1071f2d35ee02e875f0ede39ec54f4d319006190413691f30a5d2656040807f010625066e58915955e365402e41659ba6043454b8aab00ba288c04989d90fba26cc4dc8cb1190239cc7948915154e14ec3978731191205946cb861b10e20a2c69849159af6017438b82191536028c050808100fe020c36e87cb0ebe383475389151281027e10c8a9b013e1a7444fcd9300be01846d38dcb0eb5111e553810d1bee2a5a09fc7f504a1027e2238aab013e2a3c10c8a9b0d8e2a7c36c8aa70dc229cc227810d152e14ec511809313b218543b290f312ae2654488813f0c8a1e843cc848708fe0acc15d82b709d2010c5f7889f02c62082223c10d013e2a3c23c87db0b9a111a6f8cd391331369e10c8a9b0e2e1d046d3409f84322a6c04f8aa70db21b746ee8aaa9b6f005c0704d9384322a6c38b87491b4d027e2c88d55013e2aac929821915361b1c3708a731b6e364c19a8a6e9b272a7c53982191536020453d8a6f068e374454181d5041e498470f8765060e3b2c6c94dd19d8a49e400b92609b6f29cc040807f01063854855409f9a72027a6d3c05d155d027e04f808100fe020c6e58aaf1b2b1c6c8564165821a2a5c644895b1446024c4ec8ed50c8a20645f791f32509027e4cc810d152e14ec02e8799224e2aba02ec09f151e0174545810d152e177c53787ff0c2a043e4e490a31399027e6ca809f021a2a5c02e8a8b0bbe086454d8a230126369c5558df114e63d34543810f1392272c4e68ead1ce6257c8b18aa70a76379471286470f320adc146850b02ca2f346db804314dd36de0868a9701262764244841b17de06245374da79ade043a6cccbef22cd365604f8a831c222a0c403cdf11b31027e040807f010642ac04f8a83067a29ba04fc05d1516043454b85df0ffe201c041808100fe42ac02e8a8b013e29ec1958a6e813f020c040807f2156027c6bdce1514e5248e66980e92075027e10c8a9b22c62a9c4e488d11272043454b85df0142027c3708d7b1b4e2a7c0dd876510360e9c53783ef019e362c1b387d70601201e041808100fe42ac5558d6f067e2a0c0868a9700ba2a2c2ef8e4f100e29fc1b38d90922b086454d80a1013a1b2c62c410f80ba2a2c0868dd080bb043454b8219153636dc5558c33150e2454041808100fe37c485586e1021e365454f805d1c162a3c227858d0862185474589231d5603a42ce8e9f1285017648a8db7155637c402e80e1016e3aae00b810d152e020448a8db71556086454d86e11b2a028404e8f49046e16dc10a8cf7151d3a7e6408e41252d37c610c8a9b0dc2028404e8e9e9b6f020403f80831b6e42ac1a28a6e9b6f086454d891503b61f744d98c811b6d365648a8eab14fe36545558d7b14f637c45214e9f83b608e2720c3731001365648a821915361b2c050809d010201fc0418239046e076c1018d95215537c6087810d152e184430a8a8f1c16390460a4915922a043454b8aab1446028404f809313b23aac53f92810fe62a8c3ee89b3190220043ff928f220e47241b383750bc62a0c5f783ef074e206c65687751799250653d8bdb1d3d245610c8a9b14e6250448a8a9f0d8e37c422286bb0ebe16dc547810d1a7e2a5a6f8ca731d6e37c45534eb794e6250448a8a9f04322a6c36385b7151e043454b8c33150e29bc021808100fe020c29d84871d5a26643cc875f1f3e1af423780190036041467b820c922b16dc547810d152e086454d8c33150e29bc021844f1be22a9c29d89151e4137c610c8a9b0db237c46158a829283086454d8a7318e22a7c4a08eb7154d25060868a9704322a6c6198a8714de010c087853b1e423ab48008487082225049298a8e9e43043454b853b1332438a72ec66f1cb93af62be80bf06193aee6b788009be7312c65e8df29d0707ec18e4e818e521ffa73ac01703663b12721c41f0bbe35d2709c367060d271e338927a92eb1de41c5c81b052a4a5210cc38b155634f403f8081010638343f98dcb155e2a8c38f867112ea2a2c4e385db197a0e2c5558e030d16086483b4d1f84d2))) (q (q (ReplayFast.packedGroup 6 0x4c164548868a6071d643e5530185763bba97fc46b08da004402052fd82a2066297dc0150022004c4d552f9841640ac2d852f7897a14ac27b840ea5eb055c07151fb890a47ec24452f3846e08d413c82d6a5e34bc40ab922b01c54bc697580e325df01b421c8586a5d701a40a792eaa5db0e8c034815102b24bae2ab8664a5d33b14071806703c14b9e35e820b013d4b9613c82d48a33146423752e385a63b3a970cc8319294b7e184830713aa458496952dd83ba443c35152db8abe263296cc29d05a947663ba91d8a257471c89552838ede4a0a6ebc55f1bae1f721ebc3d7194d4b5e1a28ac4a5ab1f0c3da8284a5a70e4c1c8806c9c3b20cc70e52d18dd64b3e2e187e6a59b4b3455c833315694b361a5833916194b2e564834b169545de33691770cc54b260fd803ea58f09d412a52c59bca3bac94752c386c60d7c17482eb06ee0dd45f352c196fe2df43b2821f170e20a43f292c10b822dea960c63b20ce206295fc6d3186d4af60e886a0a577180479552b9839e0c127d1c6bd1f461b0295bc81b17b60e9c18e8b12849f093c00952b5841207ec37a52b38f82199a958c76f16fd0e1e1c4838700d94abe364809ea4870c247b7405d80ba490a928c05d24a1443e02e910ea4b3017492c400b80ba002a1cdc05d073544de02e9136a19301748644c9180ba32423a2c05d0e8945ce02e91729933017464c502b80ba40aa816c05d20593d5e02e8f5680270174009401180ba004200ac05d0029182602e86088eb301743ac4f2b80ba3caa6afc05d1abd359602e8d649977017465d439980ba0e6260cc05d1831303e02e8c0e80930174024404b80ba012a601c05d180501b602e806ca55b09b48e752ab8d9e1e0c23186bea55301742fd85f700d949de3389276a54f09fc0f2508380ba005484152a58a4a14a470052a38e3e2a1a950c05d0c121d6a94fc05d03b6460435084ff221d4a661d68b4ca52f2c5c0f78b98a4b7017492d528b82b20e8a942c8ad10e9424e3ee89b11a2640ec4dd895f136632046258cb10c2a157c2ef8d3f0ffe349c2bb86411daa207440184e902160a641369092a503177c4b6527b80ba1b4c02484aca2db1e948b6509d80ba005484e4aa780ba0c843608aa70d7949ae2d59265816e040a926c2ab0419491e2c4858d0b7e10f2915c05d0bfa1804036521d802e0c8405b89d4a42701740098011002a24c28ffc95b0c2a34fc2ef8f251f1e1de431f8ed510061ffc5e691c704da2fba8d6c05d086e41cc34e86a114221404140806ca32f20cc9015189889e3b648bfce870b39134628f840d09a121be36a86bc81932fbc42280c9023621ba614c6d7185145ae07f8324a2d307447aa516780320412893c6670cd216e42ab4dcb82ee372a871c46d0a964932856c14f0331428e36286bca1431b2435e50778ede2c0a82ec33915dd39b60bf8e6ca07f20dc9335035856208da818c6e90fa1403616783f89fe305fc334460580ba1f243e382cf0aa218141cc88149f9b03f40424fc98e2e14b43e3431987660b9418c4f778abe3b027a5c0af15e13c8610f8b049d9709c41694eb780ba194c0cb8f2b0f993aae18b86409d4f39a45784ea583fa08d274fc0fd025602f274ac5bb0b4d3a2e20f89b48a67082c35e42898bbe25b44e589831816301c73989c91d461c7c3388d751b7a1e643cd84190a660a2481f4e858a4a01fa0d6c1ad048d39ee2278e6f8ede26d2736c6252155387e105831c94a719c45294e1b883e385622789b49c232bc41728aee9bf3157c6eed19d0ffd376e59881c715a93756033860e9ba72cdc3948b309b9702ec0964dab95e62bbc6d3c3311565364e20f8e6e9b23017400890c89af719bc3454d5596022d2419e8ac69a9b2c149158b00999742845c44be98ac207045f44c338a2e13bc2ac4c25a0ae38da5f2c18d1c36362a557c1ff06392aae02e8013002a00444d14aa782f6300a551c2ab00c12a7e08085aa95370cf455f406180ba018254bc33b15c923c61bc88f0818f085c0634a8f8e3245fa545c3d3232d014e177805294df1b1c5374a578df2295a3c6c7231ba91e2e3c5808f0f1923c61c088f0950f19bc6d54a83804a484a53fc02517c929ee01c9188834f0bbc0d34a77806e3f22539c7612505063e04b818e94df42c481a4a23941e3f324ecc67124c9269e3a5905c932b19dc6fc49418f0a491a491c09b22cd108e01c916887ff0ffc211491584c23fc244fc2a32061201e28f8e84888f06d490e4219817645aa086c4af0a3212ca051c05d0026004400a894c814301740098011002a269a04fcd4d0101020e05d91ac8103017400880150026276a03fc05d19950186009900c80bf2ddc81d8b8680bb29bc02e8083010201fc030833d2155017602f8a8704322a6c541809f15561b7c3f1805d10522aba02eca83013e2aac041808100fe01848558a6f065629ec10c8a9b00be2a1c7a68a8f18662a2c36f810d152e177c02e89351272344c4e48e4f124629fa04fc05f150e086454d810d152e376c53986e3088e2a2c04f80a101462a3a223ca83088e374a2b2c1bb08221a92223c10d152e177c041808100fe018485587dd136632047278a7f1c1e3642050c05f150e08646718a9a813b10dc2c6406180c22aac6ee805f150e086454d80a1013a076c371823880c3086454d805f150e1b7c7a68a8f100e) (ReplayFast.packedGroup 6 0xa9403f906b0d3206e2a12cb1f06562b2a8c4c0ef2311502e2cf846ea7ab2d945dc8bb3170e489c5de513182fe05e4898506b8fe6022c8358a73002e36ec9ea849f282a502aa11c83f0fc950861d393bca817502c2ec53d594e636ec045801b002e4f5421e541b9432506c5d5541f96622e9c58c8fe51749507650c869310022cc41b98afea0d71fdc835541b97721c645de53df805e2e92835ca7327be1a6483587f31b75506640e881b274a1d949d353df803611041d092a527bd505e41b87cca82b0e9c630540f9eea2d1a835d06b254b05fc0bc85d8a0d7004c03f82a5037129ce3fb8a7320d6127c247843708661fcc046808f07a20f341d392a4a8174fe42c452a5811a005c2c493f9254a5004a05862d0c4a503c9fe540b8b1250043f785a7281e502c37291ed28274c54057941196622ccc10f8b36a817502c377540f802e07eca06c1050641502e37493fd106e4922a00d3f101be074c03652a59c024a9429185d8a7f3052c096506b811a1fdc04783d1079a29cc1d393f90d3210e49f893fb20d618b431287f32802502636c86e12811500695a86dd27f941ae3f9808d011e0f449fd83cd002e41aca0092b50dc247b4a04c0af1656501e5999405965e33f459b540396022be457e8cfd16094ad602592b4a803023c04683cd074e1b749fe854b106e19a492783e127ff148c3e65315815e2cea835c08d011e0f449fd83cd00964ffc83592b58dea4ad40dc9315045d4ffe046808f07a24fec1d386dd27fe176428f85a70b664ff29ffc3a7217648e49fec0af166600bc59a53fb811e023400b87f3041206e4952825500ce04b42ec851f0a4638029fcc08d0fee006c00b83a7087a01a4278812d27a14fd65d593f517794fde16f8cfea7eb36cc5dc53d796022be45818ed915e929ce3fb808f011a006c1d3841127ae1a6453984bf0a3e133428b8521044210ec24f86c90dc61b6c1e693f10b4e1fbc9f9d38107cb198c1f28664a7db19dc35553eb969a2c1419e8acaa7cb2dcc2af8b82a7c32dc433b8b6ea7b32efc576833716454a5e94b8ae094e74f5c34c87f7011e023400d83d127ca4f8436c822127d6184431686250fe61fbc36f86e10db24e7c9ec8305015e2c9c5958b33166a4fbc53953e18fee4f5c046808f07a24f941e68699074e10449f093ed0c5a18943f993e30dc610d49f887ef27034e0405793eea7e34b4c18253ef9656157c59453e3803610ec95a93e2a7db4f949f5c08d0036005c3f985d90f1604b4034843b091e127429553e98036005c2ec812d00d210ec9f3c49f091e169a9f2c699011e006c3f986c9041210ec9f1c1b900d609529f0c7f727ae006c36d843b011a4f7e00b93d4a7bb2ee47838bb2a7b71f745db53d981264d929c5d38b16d94f5e3fb808d0742005c00d844127ab01a409693d3874e4f4663085d8a79f37ec7518e210d1e4f2a9e6cdfb278d4f2e5d28b7d17462d6c9e4c44f13294f1e3478a57278b2c0c0e38ae6a7872ee40178bb2a7832edc0178bb0a77f4eec40d53bd9bf6206c9dd8bfd211342245db53bb974a1dbc5d153b98fba2ec29dbc7dd17514ed6169883d0f994ece9d793b1a7462ef29d7d139275b28645d78bb5174e2e0c9cd8e6ea7572e1c30a8ba0a7534e9c10f938da71a2df29d3cb990c2a2dfa9d2cb830c2a2e729d1cb87174233f45d953a19706466e5d78bb527361dbc8cd539f975e4e767838bb49dbb3b74564539b975e113c5b05399974a3c1c5d14dfb9bf62e9433b8ba2a6ff4dfc5dd5381a7024e5e5de8b87177237dc5d05381a7024e5c40d8ca714494dfe5db8b7526fe2e7a9cbcb7317762e742ef8d26a72b2e1430a8b9ea7272fd44dc87dd223e2eda9c8c21f17314e3e5dc89c717554e3630a8b96a717177c5cb5389976a2e9c5dd93878ce22ff29c2cbbd1c0a2ee29c1cb7d170636cc5c0538196f62d9c5c18b8126ff177c6b6537d961e2c7c58e8b1b1d8e2c5a9bdc5df1ae54de635b81b8a6ef177c5a25375960e2f04577537389ee10ea9b8c26511bd4dbe2f792490b7e154c41b914b26db42b433249f193e225229b5c7f317722ef43b187f71676206c5ed83a71dc62c8a9b4c7190ce244ca9b3c44f0abe11fc48c88c8a6cb01a403583a4a6c7076c186536183da1dc43554fdb906e3f6a612c67718494d7e3948e02a6bb0f041fb535b85a21b4411b4be9983a414c2be8be90ae94d6621384ad09de103a752c1cf1d494d5e27e92d2a6ab1b7494f53538b7e45f29a8c2eb11454d3e0678aeea69b03f42d8534b83a230329a4c1d706194d1e36586bca68b27249405343874212b28bec6c923593996732871922f94d06008820b22d54cfe18d86c2a67b0dcc720915ba2b60d7299dc3731e3d4ce62da8f36a66f012c11753358b16284407053338c9a4cca98cd3190e054cce3248586a66311ac020532f95461b02996c6cb0d814cae36187830f0a004a994c10107860c92987c46d07860f04987532788d61b0a992c2030da24c82991c0ff0b554c865538ee2a63f0a7c3e6531d829e066a98dcf9d0d3249e298cc411096a103a984c2091bfe1b0c29493191db605f46c893091eaa075437b53198a5205fc1568012a62f03fc2d8531585960952989c3c300fe0f04988cd9106414c3e00992fea61b0c6c98486c2a6171e243c38d90a6131e0c3c28d90a60f1f3c3e3827d05a5)) (q (ReplayFast.packedGroup 6 0x2c1c16f871b267952764d9881b11ca35349fb949b96661d9459b549981fe00f42e784090b4d525e2eb869928825034539949107820e9c36d86dd29264ff42a588370cd20f840cb941724c2148ca4acdcb0bb1524e6c88cf30b6152469f884f106124fe42ec548fa8820e9c97f94578b620c6ca2b548d9672069c5834bc1973a2e645cd8b1717822b82a45d2d30615522606e80db073e0a1403654879676069c58454859656069c57c5483977a52066768bb2a8ff3dd459f547d8e362e02a3dc33d159d51e65b18b9f176245ec5dd540da82a5032a3bc0d9017950ee22790c2a81b51041e6808f1b7629cc15483c90bae17643f7943b08625032a3acb350e362cdaa39d3ef16562f7455b547196822cf45a48ed9169951060468dbb254950ee1e485d714e60f3404782a91b761764a20943a86d30b7c1b4835ca8770f340478dbb0bb24fe414f82a9055a1a64043812d081210ac0a6830b28760f341549449079150ee36183a70b4e012c117943b0db251be2dd9459a62a51440d38b29166a2c9c5998b3722f62cbaa28cb0516022bd457e8b0322f62bda9bacacf068a2c22898cb4b005e2d222ebc7f70bad1eb641e87cd0dd9175e3f785d7226229cca2c87ad28a24dd29d9c6d527655146a0a94509bb7376c5785451878244c4a2891ed28ce51b424f86f7218217649e88c750dd951b6898945b1b76145c1f254678b66518aa28c3c122620e9ca289467283151ae7518e210d164f2aa33d463093e16dc3765451878244c41d3946728d61b4c86085d927f2514403086b70d6a14ac27b855ca8d751a4a3585d928b6127c37b820318ea364405d80890812515aa35cdbb0816430404486d713ae02baa34cb3516562cbc6fb8b36a8b7516c2ec5467878244c41d394631d3a4bfc2db86f70406515e73e86c2a0ef41dc58047ada2621eb49bad45707a14cde5d48bb7177e2d8c5c28bb11cf71c7c73d530d8ede208a3d6c3a718c2175ca2c930d23da0f0441b9131074e104492490c100961eb437982d110364ef43af81bb0f9a08bc2a580608f5b20dc3d68669249e0f840088783282d1eb63d6854b01014c36a2c85d7226229cc98683d1011e0ab4154829f26ea476c3e6883328ce160c99b5467a2620f44047863705520ab4a33858928d2123c2148c27016e021aa34c08f19e649942d654678da21624361840900820374a26530da8b2175c53983a718c24c32a32c62d002a00447a3530da2624c3437286e70d9a20cc86080630fca17642c19450a61b44c41d3930d28ca162424f85cca8cb4fe42ec8dbb0816430404480dd287d4c361e08411261a518c24f85830de6012c1688dfb074e4f043ee89b3137223945fd93bd037608bc0f48061063616c4184844508ce010435680bd16662ecc580811927ed518e2d585a728c33644a2fc0ff08ce0102986d2ff261a16c2a2ec48f28a5516e9fc8588a8b344c41e69457a82a4dd2a27c6cf28b144c60469130a6eb175c53983a7011e022c15682a9053e36ec2ec93f90b12127c9ba944f28ae17042d986ed28b3514c36154579b7617649fc8589093e515c70587df1dfe0fe40a6812d003211bc3619418a8af127c20886ed0dee20e43618409087a3bfc9b5945526ca0fe2a2ac30706120d9c0dd93b7943251144e48ea319621a4c9db544f893e4fe41e49451289d514e204846ea8a3382ca24544f8dda1b0c204944100814dd62eb808b27f2162424f829f05520ab40479375266e1704a0b883709ee198421e8019081204b4361814d18be1bca99bc49f074e10448ed87cd0fbe0f7c183944d0da24ef40dd9336a89b02bc59c944b95aa0d0c57853758bae022c9fc8589053e0aa4156808f14e60f2498885b326ea5036a208086a7a72ee43b78bb2a6eb0064a065311a3b61f343ef883c93bb27749ba51db893a13dc2aa45d78fee175a0f1c1e305093e0636a91da9787004400e4bc183de2faa4eec9dd16420c9c5a749dd97822f0a2ebcf81286e50a41d08a7327a605e42eb9439093e277429585d70b4e05e41e893f926221e2c35a9449a7a20c824eec015002227742205311879a0f441d386cf0dd2018c988852b0f56198c96f943ea7a70e849e95447889e4b6aa1fc6cf287d50c641687cca7f302e49fc542185ca157c711537f96ea2efc5c2855f26fd4f4605d81049f030aa4156808b28520e9c3f786c3284250c49e88c61286e50a41d085d92872127c2d3881d277e3e04a21d397274a087c9d353d187920aa43f7943707420e9c9e8849f18c2510a6d8cbab177236c45de544594322002a21c5d928461994927944181760c829e8c08b07420e9c9e85431a842022c1d083a70dca4f42a10d42905520ab4361829f082250c437686ef094650840dd822ea87b087c5dd5431a8520aa415686c3053e022ca1b83a7286250f4a0b8c6107421764a1c943f8dd24ff2a1ec3a128761ba49e8d43927a150ee7b993c0a87310fc221801913b950de24e84f7088550c6a1883c928520aa415686c3286710441d393c1286637ec18293bf286b06ec5fe5433853e0ab496983df09ee1f32a18c2a9055a0a7c1d083a7078250c403493d11b960c82a18c7ef074211042218019093e12743e6883d18c250be9278664a85b49e4190542b80d201ac1d15429891e102421f4a738fee29caa13cb4706f22bfa835c1d3050929ce53991310026) (ReplayFast.packedGroup 6 0x176c1d384110aba018c37286eb0da61eb494e942280c7157415283e509fa4534a19857f0b4e17e495485850bde176c1d38411087a006c0319423287e096436a87e513aa0f8c1ef81e280c71b9c36680631d7e0f341e4943b82f60c823d6c0af166a2cc459d871f2875157615283e509fa4534a19857f0b4e16142f783a70aba10a43d6941928d21b5c057929d079a0f24046817b02f21e3c70080bd13b51eb6a19855d093a0f9427e85f90bde4aa42c286e90f5a4ef6a26929da5a60c1a3d6c3a7107a4a722aec3e509fa4534a19857f0b4e10442fc85ef054a4aa42c285db074e430421e801b103a09643d6855d0f8a50d436893c1277a4e9c3ee81bb13660a146408367005e200c5dc543593aa51323d6c259074e20742ed94350f5a4e949c993830c2a2e845cb8feb173d1eb61d382cf1cfa1eb429580810da21b0c1e1820ca86b0e9c1e683c9107a023494e86ed0dee1e3c10186c2a53b39f43e6827904f60b34185944c854b0f9427e914d286615fc2d385f9255217bc2ed83a70822023c04582ad05520a9414f91db286a006400d84290d861eb494e943f1066235294ec3c928461b9c94e47ad874e1bb43d693bd11aa06eca4b543587ca50cc2f7808f23b613f48a6857f0b4e4aa42fc85db082210f4a1a86e50da60e9ca0c5435854a0aa415694bb079252dc1d3940d0d9e23549e093bf07be50d496a54bb853e0aa415683c1107a1f34a5b940ca973023c1e854b78d8637eaa06d4b31a7a506ca0654b397522efc6ba8bbaa8671fbca195431859e50c2a32cb6d10ee2ea2a20c96f17ea315c4dc87dd16ea35145c25433874e3184a19543fa72e506ca1d543388220f9427e83a1285250dc6ac8443093e176c2d3943328821b9437586d30f1650fc2958bab17724e5c5de8aed002a2a3c0b98b51106a19aaa20c5a70bb650f400d83a72882506c3ff943b13921b5c7519383103a206c30a875f0a561b0c00a820d02e60f0c41d866b274a2e6c6d98b96a8830e9c36786e91cfa006c295801502f60e9c9e0944107863d72a20d261079150ce1f284fd088650a420885db055a0aa43618dfb28661b94375943f17562ee45de8db115da259c5478c1f16a20f04a56543fa8360e9ca1dcdfb287550ce1f284fd0886127ca1485a70822176ca19943d96ee2e1c43b8bbea8670f94156942905521b0c6fd84110bb60e9ca19941b28771ffc4e48ea30d164efaa19c3e509fa0ab4a1482a90d860a7c1528443082250dc1d386e90f9a50ec41b9433287d50ee9e085db277a20f40dd85f500da0a1470789c91d4644c440d83492776295c573540d997a32043ff8db087cb1fcc1f24a7397522efca1e8bb093572c6419c8ac487cb1fdc1f2494d92ca00bc4a645d7935226ac4b28963294e25321f2c7ef281a51042eb869914e60f942188437087250ec363946507a2023c0438dbb08e238d4a5994b523da18daa5ace0b0b6e02dc2d654b38d8e516c8b894938b825022a32c6c7078252bc8f694090b6e5194a31543b874e3184a1d546d96722edc5df8bbb26762c1aa1dc5d70d3250341f2843914e610c4a20943b28da0f440438e35086e023c2ab8dbb053e0a941d385d90232049ca52806d0d960a14a49949d07ba0f7c33493b0a8db0e9c6308699087252bc1d3946d278240cc3ee89b31962206c6408d4d1cda2eb43b28bb4a8db1a6421c94af078210c4a2083a70d964fcc04494b128da160ca5281190bb202f4291851f267d52c60578b35223e2cdaa1dc5d707ca1a641d386dd0d8a50ec63094b09c6b4b4c71a54b1a8820f440478dbb074e516c2c18309289150ee1d38c61287552be0058304a92f0f7c142543b8bae1b1436e83e5086e5034a208699074e1044a4b9491284130c65db8b6317622bac5c28acd0cee1dbc2278c30a8434f043ee89b3137232c46408917103641dca0a802f1cda2ecaa0acb5f15ce2eb45c0943b159139b60178b3305be0dcc0de8e4087cb175c34c8e6d07ca1b6436386e10dbe5054a10547da7ca157ca3e54ad97722c8c5d98ea115d952ae40185df16e23c7c5b95421a8820f440478cf31b7617649fc830927aa388e711942115f1388e16e81a7166a4fbc5858b3315aa388c59b5421960a2bc45778b0315ee2b44a108b00a9533dbca46547996ea2edca3c8bbe87cb175ca068e6d282a0f92a53c55f2505523e38d8dac87cb51041e8808f1b761a641d385d902324fe418494a7291e0f94a49d4930dc633cc9ea54938dea123c9ea548f8dba51267b793c0a4c72ccc9318ad4a7ab08642d84e6da81a0f04a2085d70d3229cc9ea86d90d8e1b8436f94a32892523c6e88e6d2811523e3169312a8931b1c370820f0db21e2c36f85d928921764a49945f0b7649846e585a300d215742954e6d8c4a39b40d39212a7e71e3c04053d5a82a50341e094410bae1a641d39491291e529ca5493f30bb204641f2c3e50dc64f04a4e93d487cb0e9c20886f52702127c24e83e4a7e70e9c2088dbb0a2e528c24f86e327e552a6a5386db0dba4ff441b8f4109ee152c00a843aa94f1b1436486cb2946176408c94a5a90e4cf440d87dd1366239482593f729432cd43b18b36a91f175c34c9441281a29cca4883c1074e523ca4b93e7294204642ec94a389e2102c21d54a1a93a40caa4fcc4717795276a4e87dd2679517e2d5945f0b4d4cf659c8bb71776))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47fca84849f0dd210cc2c4944d2a0f0c7ca56d40101ba00f28ffc411088210fc1d080690d9e1ba49f385d91b960c7ca8687dd136626e46588cbd189632045fd94ad23fe00945059387142547fea838a571532295458c8ba316da2df48ff8b96aa0f2a8452e8b1d17022dc45d691ff17351eae031950729fe5494a99849f091e127436786e90cca198ca8b87ab0f8654a4108c441074201ac2ec924f0a5605bc00b80110422095c1575533a9fe1044860843d087e176403484f7285604646e5952b2a5a160ca9786d12a2e1f744d989b9197a32044728bfb2796547c59d8bb3177254c63b78edeaa5f0c1ca19552d8bb219940b7945aaa5716cc6605525aa12127c24e86cf0dd21994a8b95252a534dbc7b9552796620eac5a3536f8b12037492793db26dd549622083a100d21764a91c16f0331544657290511601542686095110879541ea8395092a431b3c374950b9eba5432a84d5072a121044860843d087e01a403584f709fa50ac2ec81192a161b44a8687dd136626e465e8c8111ca2fec9e5951f17422d445458b86aa3f37ec3458f5b29f2295c3fe95159dc22cd2a85d0c10bb21044a2686f32a2a160c18581bb03c206cc00b812d011a513ca858e7caa2b5134a2d808b276a0c1473e81bb2a1729aca898b39270e2cc2a83c0632a16537c03484f12a0d542e031950b0d9e5452a8ecb3b07562d42a8ad5170fba5454a8dcb3b17662ee45a895198ede39a2a8ac9b917f626cc65e841125960c7452b81e92a29545e59c8b4f07564f02a8acbff1745544e59a83ab169554460349504aa17018c860843d0de601a403584f709fa17646e583250d6a082c9da550980c64f9c860843d087e01a427e942b0bb2372c2d585832a12542c36892cd2a19543e19e8b08aa1b2ce459083b32781542e183944caa134f9c21e80692182541e27e95058bb2372c18f5503838e2c22a80c011025953fe2f78d58a9fb005c0f053db811a36ea813cea31962295c9ed436996622ea45a38aff06d2409c3ee54fb97522db45be938b10ed53e62ae880312da3b0aa7bcb5128f62c22031c7f700c553d640d94f1a9e21d943b18baca9e72ebc5b08b831a122ed2a78cbaf0ede2ed2a77c6250a5553668b894d90b5953b636c86e508794ac65ba8bb717762e149588bbea70751049c18b6d16e636cc5b85383a8824e0ca328877176e36cc5dd53fda7fa169aa59cba9176e19c4a5954eb8d162fd465e89cb132e1e6c5de896d176953a6a0d944127061a2ca3254e79d461a3ca72cb19065a2bfaa71cae729c32d7c8008ac8a9bf1b74374843ca9bb2edc5dd8b851bee2e7aa6dcb810c2a2e6aa6cc62d1b21535e5db8b6317622eec5c28bbf1cb6391476c54d582f63642a69cb1d0e362c7a032c71b0ec20192031c7f300c5534605794cf961652de578832b156d48a62bf9228a8eb34fc59543e59672393c583406387ca1744031546f8bea01b29fec17f0c5a01fc00a82ad0d854956a2b94750ffd42ae5bb855f170d353631181e3a962183a031c0630d320f942ed83a7082242ac00c801b0816102421584310fde078c6a686c70dc24ff492a9487206652146a289351272307c4e493d728ae39b459a52b18abe35b292ad46f0b4d15ee2bd8803278515ee4e48939245e15ec2af881b25622e02917d4b716e135363f786990bb60e9c20893fd24aa1bd4a6785b11a9a48baa67d3c11ade4e04a6194579c9e2c1472d8b029a9b1e2c3f785db074e169c2d8817b29320c6c32b804b1a9a14ac117829f210549562ed84110d9653242d8817b28ae4954a5c807f0d85515e20885db28ae5326a4694c5a70252140d3887715ed515e1d39456a89352642d853fda962531290fc0e30615078e85583e500321fbc031843108121a6427e83a708221b7436286d927fa17d40f194c52891078e1d393fd0bea01b400d80190bb65314a6486570cb2078c90f54cd96ea2ce45db8b8517622c1c2af8d450cee0b7c8a841e383c60e9c2d8817b079a39f446a54cb95d62b341a08b06a993006c2d3921f874e4f046b793812986200c1b3943f059e0f0490f54c581c60c22a61cb7710ee2e1aa5bc02f16dd4ff630793fd2963055ca5b50ab80c60f9427e85db215617bc2bf85f9298652c421b8699298a531e37086c7015e2cd459d8b2f16662cdc59394bf1cb55316a579422a96317e42f78585086e1a642ed83a729625312a5cc08d297153161848d4d298152c636585ef0b0a1a641d383092961530e1f290ab0b0a018c2f78699074e1b74362830927f953065db8bbf173e2d8c5d88bbb28da52fe7758ec6a97b2cac0778ab6a7af4f5c58254bb97722d945c38bb31db22ef29b1d2d326c542ae031869907ca13f46b092290442123c24e86c90dc61b6c3f790aaa93702bc9c0cb2927de349a855c4fd21560f242d393f11c4542ae27e90ab02ae183c9c093f101cd4e0641d866b02e642b2855c5a70f1613f41d38411270217d4a5d83c1078642aa819cb29034e2bda6a6d0330fba26cc40d8c811a9a393ca4d50ab8ba60c242959213034e42aaa5dc83b0cd605cc0cc53818c1e4e04a5bc1590615018e3f98062a92f26444a489a31fd60072a1fc37306de2bcaa19cf73263f28845a7455d966232545a342a58b4e127c27e84430afe169a031c3e50ba2018a0f1c2ad263d018e1f294330bf215fc2c285ef09fa) (ReplayFast.packedGroup 6 0x2c6c99595099632087c58f52c9863e0c7405b92c8a93b2d24a938b51276f087c5a6536b887a4edc9b553bda70a4ef4a4e87dca76f184437693b72a0351a47718a62a76f184403488390c5e18b49f98ee3276e4ef2a4ec9b32a7620729dbcf59259a0b141fb536b887a01a420886ed218220e46d895090bb2372ca4e858326d617329c4ce4115f94dae0348dcb00d61bb42d886b70d6611b49b5945526ca4e249db80170256004412b82af058a27729dbc12d2662022c12a81b8a71306ec11693b727120fc4a1f8ec31672271c598549d8bb21624a2d85ab01720234045945d010a1e3c0fe86c29b6310fc36b849f088201a4a1483a1082236c4aa886d70f1637ec24f9429074250dca0d841123fe19942d3852b0bb250bc41d819507d6540408c8dcb0172470c18382dd2a1a52745d58b8716ee54f62af9132a93b1f74a9e949c9b6336c4aa8c611292f44e49cf5391863e0c7411481fb007e02dc184523b8c2254a2849cb9727222e726d8c5a70bb250649cb937f28d2372c1d983b707560c7c4f58a79146a2c4c5889093162d34ee9bf940d0fba26cc65e8db10d164e2a072c7ab00c6039437b849d091e127c37784111a7648eca7f914b292e1b0c9ed952d0c22188c9a08325016e28baa4bc6ef0dee1044aaa849d093e54b48ff86651b7620ec0cb808f01c2005c05b831f041948ee69d80e50dee123c24f86ef2aae4f9c2d6862f0c5a17446c88589016e551c7a98f5503ce019c0704d3b8dee0394219849d093e1bbc91d94ff2296037c06e806d1a761ad49ed952d0c4a1e3c153808703a606e29edc5231b7534ee24e848f093e276caa881d30baa47fc3328d3b107548ee07286f7091e127c37793db0ba2162406e923b25be1ad418e523ba47654ca9edc0e50dee123c24f86ef08224f9c9ed85db0b0a4aa4a4b86b513aa553e0e981b904ea0c2aa4bc9d72966525c96f81d324854f6e2c480df01ba54cc96f86b5064a372c08293db0bb14b7e70089da81cb11040348d5901ca1d7c96f8c852ab14b7e072875f0742356437b954f190a127424f91ff0bb250bc41d801701724b7aaa7c6ef01ca1ad43af84411ab2321403483a10dee10442ec93e71b964dfc1928f5c81cb11040348d590dee123c37786c32a9e0394aac86270c4a020410594a8aab30e842ec8dcb063e52a2072c44100d61bbc37b848f0d8649f4034849f01ca005caab85ad01fe5234aa39242aaaf02bca3440e593b6039410492432919553e220806b0dde1bdc24786c324fa0e846ac849d093e1044aa783092aa202e42ec95558c22189c31293f304164d02aa8c9db1ea650bc31386250025553e37b848f093e1044aa79555002e02dcaa3831f2aa15556220806901c5553e37786f7091e275400b954eaaa718bc9f355519eba4dfaaa7c6c31ad6276a3d5c7f30f55553659283ad1615552e31391fea46f065491b506b81be0374969806d20d60212aa4c37306c1551e2d680b71e8d55165a08d3f168938469fc830a85bb0b74708554396664e9ca1acf751691409e5c08b9b2a26329a519d435063d1eae3f787aa938b0ecc58847ab80c61eac5199027093e127436786e92a1618444e2953f976e3c1c5d849c5a9fe189c3118611138a10cca9f8837246e065c0368d2d11a954fe7b989d7020a0c7a4e2c6270c4a1844220806b2a7e20dc4e282c9219154fe7b9927fa4fe3742813c7ab1466018c208843d00d6409ca9f5541a6562082a9fc611268154f64d9953b997a32fa813c6230c4a189c81386f30c220c7c6c882c703fe28bc00b82571a5a0abaa27c20b0649409e81390c9802243240308324a04f1e14105944e94671eac0318a33093e1b3c37490272a15541e1d98b1ca04f17443088411204e10cc2c4944d2a0e4d16a8b87dd136632f440e88192a26549c3b78a571765409e3088411289a54ec5d48bb7177e2e7c5ba9027268954ee6fd881927762ff40dd8dd0aa6b18b431785ad01fe50d68648205007928ce3088411087a135c51986d1286a54a6a8687dd2a4326cc65e9539197e2072a1ac31f0c22537c2d09434a9bf4cdc6fd87dd136626e46588cbd122e3fe440e881927762ff4345802504d64f4c52b8a5d166a2e045d68b9b1f1e3b547cb54358c5a18bc23885ad01fe2abc8644a33882218443798a3326834d049decb3914862c829a0c7dd1366207465e8cbf26572cec1d98b22997f54941d99528946710fc51985cd0c5a18bc2d09341064a3b6c01f4a338ba2162465f944d01ba28bc76d8a32997f18b431793411e8e082476d85a526551eae3d58cbf09fa35642c294ff29be4ef29ecd44d286a074ca454cbf8f56018c2088cbf106e47fc860843d087e54242ec806909ee372ca9593d90da20b44a8694170fba39f44d989b9197a2fec9e5953914ae54941d98b34a7b34f64a908bf513721f745758b21066a2b32a90cf5d1752294c5db51ff893e12743314cbfa3fe54848ff8411218210f42ec80691b9632fc368950d0fba26cc65e8c8111ca54e408c8eff2a6954e659d8bb317722c8ca9bc76f17b554d6168951526ca0fbaa8ad5251a020d9ca8a8ee116615456a9292932a2932fe20895350b9a16c42228f5d17522edc5b18aeb177e2b3438f8043197e292aa94d52916615496a928b18aa6b16aca99cf5d16722e145cf8d2b164154a65298b34aa4b2c747ad8a4aa3ff)) (q (ReplayFast.packedGroup 6 0x1fcc07280630d32084c0a4827108725174a57948d29225374a43856b082218ec3ee89b31372320473989171ff24dc44f1905113cd537659b81a716094dc638d8f1f1cb61d8c3cd8799028a138c9b85491966a069c58140bb817600f2a2ec0e50d321fcc10981490dea5374a2e93fb2aba0c247b9948ca8bb1bd46dd945d27e6082c361875f27a24ed664285d8933f24644cf5309937239cc48b94e326121d8c40d87990e365472984cb6115d2400456542718dea104413893b528d20c7ca4883090c6e1494984955ca8d340cca4394c9015e177c59753b5887601a4a5186f5063e372c2ec86110c4a51749f992b7841651a2138c411107609c48edd37f0fba26ccac18c4b177a2e0c5b98933173909c621d84f700d2528c37a82711b9617643128e1f27e509c6a2793f30c4a3d020a4c2130fe6039434c8411093e127421b86c90dc610d43c5827127e240cca43948d290a21dc2ef94f1103218440a480af165d052624e848f093e018c8ed91ff0bb21994295956d02920fac1f68011017601b419182a30509476e24e849f1b76023c29091ff0cca065c1f583ed00da0a1412c8017036e041419142719076564caa8866284271fcc0728063082202340458dbb05b209c436d86c50dba11c463295750426476c9da950d0fba26e448b8bfb24c6505495b9581a74e507295bcbff0ede4a5c40c8615256d4ed641b819529121f141fb51db8116039413886dd0d8a1fcc0468dbb0d3255d43c995810bb2189c8ed93b5107a1f3413d830529a156060458213025602140dc92c7060a3dcca865575811a36ec16c94dd80c60c7aa52c0af166a2cbc5998d531655528659d8b2f0bbe2ca2a44c8372aa54de62e58664a63f2ccc1d58b4884e31fcc0468dbb05b20394031931f086e09c4365847124030c7c6328d63aa1a27d6a7895750fba26e45fd8bdb166a2c9c5999581166d0b660be937884e31fcc0468dbb00c6039498f843708721a6437a82d913ea480431785d91ac604ac0bb806d010a16c4a9586b7107209c413a81b8a4031a649008f5d29b94f8e58b92df8c2a2c4a900c08d086e10e42ab9201183252a24fac6f5295e27d4994862f02021adc2d849f58dea0234045878f1b76517496f812b0bb218443138819015e528216cc0e500c61fcc98f84370dea02346dd84390aae022c3c7869910760b64aa989f52b0a18bc2ec8d63023204ac0bb806d010a16c42d586b70b06553c057954d294927d604693e308de1adc4fa53e38116380496f8259025603eca4480bca63f02346dd841127c64c7c36586e308e210ec27b95952b0e5644a78937f283255d41d99474ab3334fc5975587811a11c431392010bb205dcac355959076554cac295918c5e16c49bcc1770bb14c7e9f1808d1b76022c34c8411263e1bd421d806b09ee09549bc95912b2a1844317937f0fba26c46898a6328e556562ec8839011601ac16a816f07ed564637a8627240217640958177010a06e435b95878b62172a9bcc08b00d6095441d95532b0a18bc2ec812b02ee02149bc85b0ab0b293c9d29583a04e1d8caa255538c4e56442ec531fa7c602346dd808b0d32127c24e86c9086a084c98f92011072561c13886112a97539c40c42718bb2358c095816f00da02141fa827103714c7e208883b263e552caa99582a7c7022c34c95850dc64f8aac2c08b0d3256549f18699093e127421a920127e25612acbc0af2895565604586992b2a4f8e9f190dd0109565641d8411093e123c364954b2b2618bc2d35593ab064dfaaa2d5451cd251d6a3a8b2eab2305bc334558f86e62f6c577558d807a00fc191558b965e1854595501fa03e2d32ac4c0a11eea484aac3c6e3086a4b4cac2c0af28965232900c6272401560e3ee89b31896560ca0c834907562b52ac1cb3f16a22d144998b40ab033b64595557f86b6059c08e557d8f42099c3cc557b957a2b6c1a38b3eaaf30d841ae8291048d55de1bc8b24aaeb2c3c58f8b1b163a489c5895573a1e626c2439c14d10e508ae11583eeaae32ccc7638b36aadf2c3c6bf8b1aaadb04b40348149087655ae24f849d0cc955a65cd8beb1731559e7c48a94aacb2dec2ef8b66aac73bfc1fa40e58fde0392ab0d3050395349e6a081431a4d47368e687dcaabf0b945904f5381023d4c4ed5473a8e62c2aaaec0b70079297e40e8a5f07662cd47028b3681cb1fcc072555b8bbe2e62aacc32d068a2ad2aaacb3117b62c62a73d41d0eca2c7c5218b36a83b2ccc5218b1a93e3004455580a3002627c21b4d52706d14dae09580849b631ca47204d3ba83634ea251c4a321911eae5e48e40894707fc9e8832481cb1eac031841101ca128c2ed84fd087a1b5c6fd940c894736c49b5941d093e1b5c2c492c92aa21b5c6fd8433093a128c24f941b082254b48ff8665096a36ec41d819707d60fb4047806d28aa0384a78950d002e085411781bb29ce260438195079036541c59a545583ae0c12a0ec63b0ad6506c208843d09ee55542c19559283a4e4e59c8ba9176e2eec5908a4b07664e4aa0ec4d728361f744d989b9197a320448b8ff927ea51543ff8801283a0514012826911bd548e41d95230cd1556677186ecaaab1bb4860952d0c22189c312862327e65174a9dc20128d334b4361536b9b624dac24f848f0dae1624a3485a7184e18bca9a9264a8d35064a3483b32592) (ReplayFast.packedGroup 6 0x2bc3ee8b3b13663204abb452f8c2e14ba39dcb3b170e2d447d38ba08b5f052427e80e50b5e1cec6b085850bde1bd45d88bbb0eca2ce47348b4f26c61fcca60473b97622eec3b28b390d321b8ca468e6927e22d3a2d7c1492452176c072869900c610446a68d610dea17ec2c292a90bde085c12d88391ce256441e982cb0b5e0d9c39d8b3b14d22ab45d98bbd17422d943b2893d0a76186430d87dd137239cc3d0912f1dcd16be4f2819b1eb202346a884710b5d564618487dd13663204abb8b3b17662ef45a894c38eca39a2738c8390fba530c4d989b90596320448b8e711c1e0fc2a61c7dd136626e464089171ce2383c18595769a9b48a427e85db0d32104424784370dc6530c6a685a70c22188c0578b33298b33b459b4d4d9a9a4f9aa61d4c3298a4e0497093f12b0d4b8697087dcab0f2cfc43b8b40aaef200ca1f8af11aee2c92738cbb3170e2ef45d08e7116c94b7ea1f957715e14a5e40187ff1d861c6c59b8c95169905263f781488baf3dd480f8818842739a4579414981ca1fcc0a486c50dba084ca8545958fba26e45fd92632b0216543b78bff17b6206496f92968b2b2b9c19b8b1c85372ce45db8aeb17622dd45908b8505ca3a8433b855f20ad084e07281490d8a1b7436d82130fe61a6403185950bae5174a2680e50fe6084c2ca80630d32052436d86c50dba175c21c93f10536545aabac34715990a6e3f980e502921b6c36286dd0b2a018c34c82130bae51743ee84390d324fc436e86c513722feca88829b26232b945a48347158d0a6e21c869927e21dbc4ca8bff103211140f486110b4e16c498b8583007a553c0dc8255054e023c14d9310aae72e645979519168954465a5942195ce0d1c56445d78bae18443118dd127d302bc59a8f071665175e21d806929464fa42ec8dcb0b620c94238808f041d165607281490d8a1b7436d87f30d32175c21c859528424fc40578b39166a2c9c5978b3316561f7422786150ede55caa10d0272a8a1dbcaa1459588221a6436d86c50dba10e42ca94cb08221b6c36286dd0d3210e42ca863b0fba26e448b8bfb1ff2529ca108951aa221dbc33b899517fe206401c82950a2205b443589510c42312456c905115e9529e57383431605165631d93f10b2a545a4fcc76f187e31222cac7dd1372245c5fd8ff9282a27e44ca8bff0ede00bc01c82952772113440c816d10d6113c2ca53b9964e0eac59e49f995ca0d245a445d781ca052436286db0fe6018c20894a3087601a42eb90ad0c224e549d385d90fba372c4d989b918962fec4fc8954a15b42b49dc87dd176e2d8c5ba94a7170942b64d98c4b103225543b78bb316fe2dbc4998b9892ab2ee45c08b9b12662dc22ebc0e502921b6c21d84f729461b1436e82130fe61a64031841112aa3d5441b8f410c2218942eb82c91a5b34b4a0b45d7802600442eb4f559ee6545a60cc611033f206440e819f2a2527e63b7867713f1255618493f90bb218944aa90c90592505c5518f552aba0c8a4aac6112a2e1f744dc8819122e505440e819f8ede4c7a0a4c2130fe603940a4819f215a2554a2e8c1929521b2ca608e359c6a1f72ab8c5ab289f14942384e35a9e226e4739953910364df41d98b35164e55c45974c19a89e1a6421c8e350206297c3088c190b55517631185b328b636ec28f85a6a89f1a64a2786cb29e24b3459c8bdb1641513ea548a4f0c220c242c1926a92ab42b40cf86990822528c21d8069289e1b2ca2e85910c76188c2ec811927f2372c18485b1088a11c428289550fba2ce45df8b2107664cf24aac9b313723204472891717f63fe4a78953914be206c0b6862112aa55d459b8b1f2b1e3b82abad575132a1c6cac2cb331c822c02abaca5d166a44bc429544f887601a4a27945da7f65172a91cf1f163d5176a5185d91b96173c2d5544fa946188c2ec93f9061252a295ac76324871c6c3cd50ad833e490c95a90ad0d3252a421c93f0a487067c95a819f29461a64a278a5f0c22490aa27cb39176e2eec7f28b20a7f7184452f52438bb24fe492150ad833e1a6485692b58d96358a856d0ad276a4ad4ac253b596722edc5dd9287169d4ad61388411276a4ad4a5453b58a5a4c243ee52b59076198c942c583061142b621d84f72b0a20ec7a082718c22293a0cfc6c92a1a1b8c7ae414984261fcc072869900c6052413893b528ba067c500958d040a4ad20cfc6f5042e0c3c208883b063e03fc01e819f272253c485694c10fba20644dc891717f63fe440d9513263e05b45ff8995006e0a540fb8511250942b691c86230b6642b433353b58d32018c9da80ff007a4fec6dd93f31eaa3d4c2d285a328b64fa29dad44f205a0c928e0d5230bb109c6364955127cd052610987f301ca1a64031814904e21b2ca2e8439276a52bc18e81e923821f744dc8bfb29764f5cab683732ae947065db8bb1238251b2abac7dd136626e46408bfb29764f5c400834515961c6c564556d966a2ffc59953b5a9e2104441d9517063e128caa28625276a4f442ec53b5a9e212d428b866903321f7409889b3137225fc48b8bfb1ff252ec40c881b2a264c7c33b8bff132a1c0c14a84230e4a1c6c3938a1717dd128e6dd84a327695176a51843b00d253c440c93718c225412138c14904261fcc072869900c609c421c945d295e5214a4894dd0ec64dc40579598a6e3))) (q (q (ReplayFast.packedGroup 6 0x1ac27e906b26ca39c43ef936307e20fcc16a808b033539c62c487f327e642ec73853f3863e0c74104955ca6c71fcc732c0af292253745988ad515e22c943b18e64a0d71b4c860843d00d213f403586cd0daa10449b185830fbe0c244eb906b24fa0c743f993fb0bb2493c09683f701160b529b1c58901ba1fcca4993630c5e18b47a3861127e6081c18e94a4a96b36b45d254a58fe6297aa49c5890fe6506c06e942325920c7c8c48a5f0c224e942ec945b249e046404582d507de0d9c40089c913863a8c4719525197e206c770876316694b2616c8104a3132ef4995911f1771298e1d08081042208840318a630dca1b9ca7690c100d213f48c492c90b6e50be3f994a4a5933afc2c492c926c618b423894b501c14b2696493cf815e2cbc5928b0b1a362caa964c0e12176005c05b85d9064a083c51bc08f146d462637294ed00d61b9c208918910661f942c185b7060e0c241b381bb24fa0c743f992c9275f2bb49d4cb2327230cd456752c9a79e27246fd92c10d1e37044b7891928294b069dd9554a31313f40358069218250ac8c48583060d46262c480dd23124d8c317862d08e216b4a9a8102a3131fcc182927d063a41d6aa29027149e1dbc9d34a6387420204108822100c6104453190c1087a13f483a91890b6e1fcc91451898de216243f992c9231248a69d893ad27524eba83ad0c1087a01a427e86f1082241ac83a85830fbe0c2411683f71eb23bfc2ec50758de216243f99391285e4ec49d692c114be4e9c30a821f172d41aea15883f060e160c3f24a638742088404086eb2826298c108843301021bac11092d313ae41ac2c292a9061a074c4f8c087011202144f8506b94c6084421992d3093e0e84031858901be01b4182827304f20fbc835819a9ab32ecc5de8b5116461d946924bc1843e2cc2531c3a10102127ca1143a181020844110806329fe17041d086d30d9a430421e84f70fe654b430886250c4e4fcc8f68e1f149d276e0d38afe8743020410885c120ea020410885c1044253fc20883a1218210f427b952d2b2618448a087f3103a549ca8e931f043e4eb21d0c211010217048a08081042217048a5822129fe12743f994f113b63214a9642118442020421f86e50dd61b4c10894130102088421f849f228208440408221087e1b4c37586e5088201a41d08d5900c61fcca4987f32a9d08460408221087e1b4c37586e50882018c108841109ae01ac93f87f3283637eca9c94f1245251143ff94a1271605141ba868b12ce307c5ed8a6310362f044f58a79146a18647cb542996320ecc9df522993923a8c710952517b6498a108c081044210fc36986eb0dca127ca14943700c6084424f914084231104914806b05b61fcc3c593fb1ab20844332522980d60c748a08521a4fa3542110c7ef01021b6434c82210872148491485852aea531aacbcb3b17662ef47ee8b22ab2b069c5828b011fba2bbaac8c7650d5d531e2f786d90bb61b7c3f994c6aaeb522c2f79422a6db53c42ea9155964a349458545d5a9e23b7a290c22101021b7c36380630a4245543f9936d0b1255d4ac885d5231342ec8c485d8ab27188ca965591a6da162436386d9281220d485d95510bb2198c28b8dbaaaeb1b7c36391ed28120c7c50085d5020242ec2ec862d14654556290822101021b8436386d90fe64db48aa9493aa720194a2ec1a715a22bcc1978aeea6db1b1c2db9492a2ab020436c86c70dc2088429086df0fe6018c2c490bb22aa4db42ea85d90c225174a95d13917795176057806595aa2ccc59b8af1164a019459a45d5900e17548b8536daa560404a2e51558db21b1c3c586df281211cc2c484390dbe1b6485d89db14ce1764a778627063e02dc51949db9b761754046851726d9148611084390d324fc411080810dbe1b1c36c869900c6455429087f3250a1b7c363858901be276ca17d363231318bc316926508e216b24edc6d90dbe10e453386c713b64622533c557011a146ca2d49db8b12037436386d90dbe50bc3088a6713b5556e5a58b1d065e2b9a290c0810d321b6436386df0442201c3f98dbb011a148428b9171250a162406f81990cca4626a789544a2ab0c7c184858301ba1fcc3f2883f22aa0b64a2e8104a2ab1fcc2ea88071b76169c8aa422181021b7c37086c70db21a6403182211ac2528c034806b0fe646249b2955b2b225164aba86c70dc21b6471155918dc21b6418e831f25b2372c1f783f10bb220d47ac555b8dbe1b8436386d92ab6388ca2c95758b76188c9b1555b8db21b1c370954f863e372c2ec8611103a5244783931ea31301a436f94a31ac21b8436386d90d320c246e89188a76b0ecc9be5363a92a16aa8c4c0e3017239c69fd85d89aa350ac18249db964e2ccc59b8b2b156e2c2c8c48b34927b0aec71c45af81ca2dba13ad565170d05265de85df17390396aad8bb281031fbc0a484fd01ca1a642d786c50d921b2c6b085850bde020459c8275291602ba13ac7f32769020607285af02921b246b085ef0b0a1b2c91484fd0d32018c6a886cb1ee617bc95486c50bb624f4185827b04ea17442d585a70d6e1acc23682af2a9e276c07e8080927b1cec3ee89b319021fcc94b45af829213f407286990b5e1b6c36e8d610b0a17bc49e8b3915d602bca459575169d24f62f7893d1aa3522cacb4d4d888a265249ec5db0612) (ReplayFast.packedGroup 6 0x1f744d98cbd19024fd4400836704560c144ee452f88221fbc37686f7283648849fc943924724b2418f93930a5e1d7c361822b04520c244ee452f8fba26cc65e93f5197e206a115c6f70dda08ac361436988161fcc3fb85d90032493c20484110d3210c421783690a5e023416c855718ca4de2297c6cb0fde1a6420892211c2252343ee852f10763434984452fa90e5234a6e94910fba1d8c38d89b91ce61e6c15883ee86d31fbc2ec924f06d20b6490043698dea18ec08c92211c2214bc2c885b102060da441d91270a0a188459c933d177d1886a7887dd1372245c5fd8ff9292e206ca89931f02da2ffc3108037052a21ea297c52f1076172c333452f8dea358c1b4c22b06390a6ea4984a30fde1fcc3fb8063082214bc14d86db084e10a49f386cf0dd251349a091da8537102c00d87f30fee176400c840905360da43688cff05b231947aa51dba3b62ce49ca92b6a3b71f7439d89b3197a409c96a881d14a64e327aac31f2a6533fe096806703c23844a26436988221fbc2ec8119249e1bcc1b482d918ca0c7c99b89f90fba54847aa89b3274e32f464088e5197e545401782dd166a33fc58143698822046491093f91a020c1ca8b87dd136632f41b4859514ae53da2cacb4b15920cf4581429b88161fbc00d87f30fee176420480190d3210c436286dd215a384404582d9041e31941928595053538469108e10a15b102400d8411015e2ce4a508f6f2892526a297d4930032102c251924f2566127c25194930032102c92792b30fde14bc3f987f70812018c91d82d918ca4a6436890ad0b964acc00d858323b627541cf52d5aa4e294ca8e50ad88225224856852d09ee4b4ca6587dd136626e465e891729c64d8c5718b5b20022b1294cc2d90bb204643f784111eaa522427b9298a5674acc33252998de61764091806d059a20dc1fb523b8bb204643f787f7249e104491093f9287242b491c92c91eaa1b448edc31f2a5d3d56a8b89f9063e1f744d989b9197a32044728bfb2a3e4f2a297d4930816128c3f987f70bb20064927840900c61a6436286dd0a5e16c416c8f548a5f018ca4980190036102c25187f30fee1a64218842f0d8a1b743f785d90232493c7aa808b02460b6412c820f00da0c94a9c829b23b614bc1b387dd136626e464088e517f620049318a6b06be3b7c77086fd163914be14292d50a5d476e85692d31edd3d5691093f9215a0c2c7aa50ad906e0fd4297c7c50cd1128e3f787f72926018c20887f30a5e42b425191db085254d469d862f002a48ec3088e1f277948ee3f9923b155e1bba8edc61108121bb437b95010c5a18bca9d8014894742b43f986110816006420886250c46189c00a84a327d24ef2251c7f30dde53c42518a5ea15b1fcc308840908221a64218842f2a52525c36590ad23b618b4317929900294ade7ba8b4ea5334adc94c50ad8c2242b2a94c42f0d321fcc308840b003218943118627002a194c36590ad04e24fa61059345a5920c92856d3f12b65194e3f994968a5f1fcc3fb86112926104432990ad0a5e1b3c9a284110fe6194c36786e9289a10a4213801b00c64b4c9a0862f2b6e27540a78f58a68337ec9df8d2d83764fc2297d0ad29261fdc3f9865300c61fcc3088409003210442978d2d0c5a18bcadc4d2d8c224d04630ca2f063d14be20887f30c221bcc297862d0c5e34b400a452f88221844630933729be27e43ee852f1366320440184eb100142b6a4987f70fe6194c308801900c610443128627002a42b424e86cf0dd24d1431386230c4a20dc16487cd15460414192950aa15b524c3fb87f30ca6018c3128627002a1fcc3088409082256ec3798d2d955e54a2329c61100c6104434c842b086210bc36286dd0ca6067c9f893e88ca71844329819e92a31f74a8b4653a15a189c00a8611059225443298d2c92a3189c311863b0c2256d496994cb0fba26e44d8891717f6344c7fc881d12a2568aaddc6110c4a56e600a8785217e4d02adbc9e52b6b20dc31283f50592005299ecb4f07564cf2ad9d4dd1c0a5242ad8c7192b5f19c43b1903cab5b2bdc0e38adaab47568c5af55ab853a0a12acdcbb71c0a2eea94cc81d2b36381494c55a996e6052443b8b82ab4f2c841d68b4eab4b07fc1574e7b96ee2d9c5a98e7b16dd568e5b88bad170256862af8d7eab3f071c575559d8a3614a43e6559b9696346458e5599960a2e0c5b98149163e2fcc565559396fa2e9c67e8b96aaeb2eb4a818b80aa9f2b943b78ae68a5f37ec3ee89b3137226ec65e891717f6257c7fc93cb10321a2c5fe8a5705321cd43fe802514ba2e045af852f173554d631686251a754e1e5db8bbf1bda2ea2856c6110c5a18948565363a70e292c38f9362aa072ed467e8b9a9caf1c6c72b8f1ea6c7540c5764d3b9a764d8aa7fc76317794a6694c8b1ea9f720dc7a054c796920eb458d414982922dcaa52c97f0e09524e3fb82109d532a8452e8b5f175a284c5648ae71d5250529fdcb470e3e2d2a4fccbbf17662e1c5dc8b650fba19dc4fc53f38bbe2dc269dd37f1a761f7433889b3189625526f6cded14ad4efe9b1868f17fa51045ba8bbf0bbe2e7a9b1d4fb175541ae4ba8bf09ce31d849804a63a8f24ec485687dd274a26cc6258c811e3e2552108c7ef04210e86a9393be84230884040806304220e8453186d30d9a1b54860843d00d2)) (q (ReplayFast.packedGroup 6 0x13f4221829b0bb610443f993e71bf653a4040822b09fa018c22186e90fe637ec14d93e70fee1044110860f289a4efc0dd94b08443104403180810fe608ac2ed84fd08820a6c22193e70dd2006c00c85f501c62754a1e9441279a51945be41e3969e0de458340638fde078c370822b09fa02044f287f7044210ac204801b00321a6414d80630822367c3f984a30c1e0e7c2bd8d0d1a774b4c90f4d0d8dc2388a2bdc8350fca0c7432d89ed041d128e2fa94b11a750e7e2ed8d0d00da0e7c90f8367063a07a418480bf0af653c4a8e931f2a264a5c72293ec873f0e7c711831d0946083a686d539252e53c44e48e211a1a39a49314d9f9d2a183c0ab8159061a1fcc69d41e38fde078a12ccb3516662c946cf8b0a83c71fdc110842b0812006c00c869901020a6c11584fd0bb6018c20887f303c61bd412c94d7287a53c49c08e692b0e1f749f889b31902515a12cc5b10b4e48a412c9479293238d212cc4fd0bea196c32c806d05960fda0f1c7f301021fdc110842b0d320a6c11580630dba10442ed900b1f02006c27e81e30bea01b412c836725a645fc4e48cb10fba533212cc2cf106e0fd4142865d04b20a9c46a500b89fa006420485a72452176c0f1923b06ce4b4c856900b161142b64018d6f2995078e27e81e3215948ee2fa865b0cb23f567ea806ca4532544914951aa4732ee4a8e802e92a327246588950a453176cabb8e0f2962487a900cadd16fe2e0458981ef27d945fe401943c9eab3d54a1e5075967239a45a74f81a87a545c7aad38125c2561a73dcb6b0a762d4a708c65d07e91eb69f686af089e2d7a2fcc54b29dd0206040822b0bde17e414d84fd08221eb4708914d22e21fcc3fb8211085248a23d6c081045617bc2fc85850afe0a6c27e85db08221b6437394ed229a006c8b887f30fee3afc4ea9545033e205c3d64081845615fc14d84fd010238448a685a6810308ac2f785f90bb6104470887f30fee0204214933713f21f744d989b919022fec3ff93cb0e661c7ca6d94de9c2310c4a494d638d8e1b4c22149e58db21b94221487b96b652d45cb45d58baa2e923c5cd09089e45fa2ead3c51899155e597852f9eea2d12251c2a32b550da65838bbf16720dcc9c342d9a8364e146b8959a85371744115c0632926006400d840b081208ac3f987ef094617643fb829b0a5e155c1b482d90dd61b4c9f3878b28262774630808b10f50b66a1c808d01160b643c78c650baa1b54a4b89dda8864e322eac9e50de10da6204840b00321a6421586c70dc210bc69d878b1c220da404582d918ca0c7c9d8887b0baa4e949d38b35164e21ce597917b1651155e3fb85d9249e469c74a849d09ee155ca1b808d011e1a6436386e11c22083c9a28e228a5f0a6c205801b0fee00649278409082210c42149171085a14bc4ee887298c34fe4910830690e71bc4439808d01160b643c789e5863e3e02439c5d9025a4fe4910945b0fbe21cc6b1452f8b82299c332429b8816006c3fb85d90032493c20484110db21b9437386cd18c250e422194370116048c16c806b041e31940f083251cf60a6ca15921f279d0a6e36c86e50d9a20cc7aa8309243e02fc1b38dfb2a722794a14852f1bda2e045cd861505353d569b283f29cf720c4aa94c618d9a1b9c205801b0fee176400c924f081245c42168c611cf63d5404582d9041e0c9483a4f558d9a1b9c2ec93f924420c1ca174e7b906621cc1f983f704f601b2630c5c12565128e3fb84a329261fcc115806318c13066a0d8c19177934ee36386e128b1318663086111a7639ec36995509cf739ec7aa4f599bf651aa7aac6f11c3e297a69dc6110d8e525a630c6111a7639946308f5510f639ee36a949690f739ec00d801910f63d643699127841e0c727acc411272e506c221955700d201ac0f0921f06ce20044e48ea3127225547028a4b174d3d56316862f002939ee00d86e10d8e083c18e887a98c334ec3088409003600642088431085239ec9d98e650de231847c04e7b8c5e16dca6c4e658a521e3a6b1c3071cc934ee312862700293436a388b4a99ff2c5c2ef8b1098332ee45b28b77175656bc5d04a63a7e62e6a4eec6d5245121ee204801b1f02525a251c7ef0456018ca49801900361fcc25187f710f61b3460c487b8dce1b9436c883310f6110c03581e11d8a27724f2cb351bda2cc24eec06926ca3d641f9487b8fca16dc2c18a2f13aa0c7ca6844a38fde524c3f9806304561fdc00d80190d9a188c37386e50db218442088621088601ac0f08a2f1d8a0c7ca9c82dd0945188641890ae8a5f39ec5b844a39bf6128c9e3896712de307c4518919282a39ec2af8add16fe3a8458944a396b62db45be944717450a6e2af8579126a344c451881d20260c54ab7422ba926018c20884a30fe61fbc14d822b0a5e10ac21493e71a7514be20587ef04561fcc3fb8019249e1024208852f0dda1bdc31085b105b23b8c08146218dda1bdca0d9501272a4e943ee89b32b0632f464089e51df64fd2297c22b08161fbc00d87f30fee176400c924f0812104434c8431085e14bc2d8949905b23844a5486cb1c6a51e2297d37f2b52560c1b494690d9627941b38a6286d34b4c708830b0246038a115c0190816493cab5840b0bb21fbc3f987f70032493c204841106d214bc046808b05b21e3c18f86f70dda1b0c114941b2726) (ReplayFast.packedGroup 6 0xeee0e3927686b316d42d342298fde1fdc3f9900b04522ec45db8b3906b20eec3718aeb2a1a069c58392dd137a1eb45ea92a920524e54a4b47ad977e2edc5dd871b16ea373c8eb87ad173d26f63b78991939238844a8ce7927d91eb62dc86231982169c04980ff08ba01021ddc7ef04521fcc1ac87f720161bd49708e2303b61a8ca8683050612354488792dd0726494427a85d91b964fe41e1831e86b31fdc11487f320161b74a8594cb06b24b741dd8f6325524d040368f5703aa49844c88dcb09863e742ec85a525910eee3f987ef04521fdc59c86dd0db6542c5d88bb7177e2aa45328a1b16ea0eec5cf85df0ede19dc40c881b239218641d383b50f5a25cc640897f09be200a1ddc22920161fcc3fb8b390dba1b6c3ca950b29960d6496e8bb1106e4e0c1dd93c1170a0edc7c78c30877721dc31180930cd249840cb80ff00da2644261924e86b32ec43f98bb7065b1dbc3fb907484531fbc3fb87f320164de41ac86e30452076c96e86a306120c143ad92510e2e055427a832d0fee1fcca7a9497074e4dc2196c32d0b0e27d42d98e34865b0eec3ee8e612a7108a63ee937906b21b8c80587ef0fee1fcc196921f12a253c44d989b9190239cc5fd94f5074e0c740f48229270a1a8c38b8799137a55a499e853b17fe2d724dec5ef0b0e16cc4fc8e4127ad25463ee87ef0fe653c44d989b919022feca7a9497074e05b41da87ad17662eb4580933b175d0d6680587ef0fee4de43f9835912a23d7496e86f5137a2f54954883920524d04a7a83a7063e0c7408292d913c126f69bc87f30fee1fbc7ae86f508f226f43ee526395d20d3456549bda9e226e45fd94f5292e0e9c0b6831f063a03a40f4956d076a4e144de8bb3175a1c6c93149bd937239cc46983b502da2fec4d98c81137a2fac35586af14ba284c5dc8b710fa61f5433c867b084643fc931872f01914e165d78bff17694de680589510dba1b6c7c0937926d14e0e41b85510f8a152c969931307e14de63f987dd26f21dbc9bfd37f15cd4e06989831ea6ff0d3456452dd80d64b729bcc7f71eba206440d8611074e0c7c18e93791ec61d646e586a303ba0754954806d041e4d042ec84c3010d4de640d87f30fee26e45fd83a7063a07a4ab683b5103205b43d6936995ca0d3456347ad863a07a430887f317fe1abc3d68aa114ba2d7c222844d1702169c426863b0b9d40268048b0892a31fbc3fb900b12a23dcc0ed86a31aa335448874f739ee62b5c1a68ab8a6c72ccc3b78b349ee70d241a58ab092a31fbc3fb87f31ee61b74196921f26c61c5ca7889511cd22bcc7208b50a6c71b7480586a304520c749a2c3a729e94d0606e858ca67b2ed45cd8fb50f314cde1098af0a6372cdc5ed8b1ea61329ac12c53018bd2179c6cb45a98c4616e42d452e196c62edc5d88bbb0eca2ce45548a6528da53044e4863b1c42088476c9497103644bc22683b71099475e5c2847917762edc38d8bb10cee1d945548a651436525c40d912f1bee3e3c9ca861f17aa214c5ba892f0abe4b544b9899721de08843cc8a7b23ae0bac2f38ddca5ab32044bf84df1e3d4ac61b79300a2e7076c8b986a2a5332a34524884ca4c726cc64090ff137239cc46988010ffe1e64285837709c618f48eb8929125621c44e98bee8d2f1a5c3a1910ea49719e4354523b8a1614444cc8e2113293986a7889b3137232044bf8e73292e53d45ed8b1d146a27ac53c8b1f1636534c33b8f1f0a16137a1ddca3914fa2cec5938b33166e2c2c59487650fba26cc4dc89b1190239cc5fd8d131b9e1e6440d8819077214c41dd8e61109948a62d884970b5539862278e611de9487e5788345156d0cb619687dd29e226cc64095392b1e2f6ca918b1c865b2bc41968b0a86b3512c0d383589a1b037c68650ad90a624bc85651db81d2375a8bfc37305be0d6a137c34304dd42b6242848709c21502618c63b16c62ec45db876f170a34244bc891912e625fc227867715d62aa45328acd1862010c24384e10a8224a448e887120c2492a26fc37506ee0d4c26f8f9699df0e9c677508391fe3e42805c69500c53e0686383589eab2b541a68ab69c8b2bac58383291641388e308959a9bab39cc7634d9f8cee1d8472d88191bba27244e585610ac638847398bff0a16206c1dd81f49ae72d9469dcb530bbe2d62698cb65089e2e1a686d2a90b19199633183eb0cc9279633484a50ccd2776008908290ef17c4a37457b8bde161a251c81d10320a64ab38a5d14262ee45af8b711736177c6988dce893f17342c344438ef221c216ccbfb17fd0a962648014853701ac6ea422b91aa01b2110cbb1132a2eda108c22b09fa0a6c03182110d8e1b4c36686d51ac6453421e85850bde45c400d87f30fee2754aab42118fde018c14d822b09fa176c20887f30fee174c108840905b20a942218585255217bc11086d127b2476a221c41108861b3c9c142d9803213f42ed84110d321b14365843105b2532495894b11a763d5216cc4090b621b1436585db05b2102498d439faa3a206a16cd48d290e53746b99490844350343ea87d329660b649d2938d26d23fac5dc40638fde018a040cb6f10ee2dfa031c29b010208ac27e8063088608849f389e5093e10443fb87f30bb60e7ca4b914113b90e7ea0d8dfb29e2206ca8e9527293a544ca7583d51bd9088604080630456)))) (q (q (q (ReplayFast.packedGroup 6 0x8ec38b87b50f721edc8c888010ffe0d9c2ed82850eba13d42ec87f71b9616349fc81792aa60c7cab18258850b26cc640871710020a1426f87f71b51137e3fb8b0306e62cd2142c7f709bd08ee4d98cbd00c632043fb823b050a368c38f8da9ab0a26cc65e871f246a32046e0897f0ede23d4017870506a629f2142d2a91366320465e8d0d00da4a4c4d98c81166a0cb414282d125950cb639a90f8850b16349a086110dd20cb40e7830312ca130c281924f0f820fe4965423b8dd226cc65e80630fee25fc6408cb1059a137c6d1871f24ee37040dd8367050a08ec3829077102e39b26d1cb03068a2b2226fc25b136632040eb8da9065909669848259251e44c2196c9b917f626cc6408aa114ba284c5d68b35201225d419693d70c32186c8838bf0865b2d7c5d689b917f617bc02585870b662e042278da319ad0bfe3f982291bf60bb437482ff14162a6452a8ba327762d6c5d28bab16da1f744d989b9190225fc5fd8bff132a342401782950a2211240b68423109a22ec47f85df1b9e200c393872509be47f217fc2290fe637ec17686e90fee1f744d989b905fe32f45fd8a1f14d22ab45d98bb916ca2ddc59d832d17fe26540178c51083e36f439193c485ff37ec10b8795136626e49e38cbd1902245c17f8dfb136632f49e389f513722fec6408c4b05de39846ed93d70c32186c88392811b9e32345508a5d175a1cd48354e6185de26cc6408cbd278e37ec10b863b1d7a49dc6e0896d04d2398275ec63b136632f49e38dfb16be31446c481bb04d63af217fc2ff279e177c5af8b031b123ad49e053d797322e6c5038a9511e94f3e38f92351b122a1447a8b5ca78b0a540d0851122de4f147c84ebd85de37ec10b89b31d7a39849e3cb6f16e22a244fd88f49cc326cc65e8e61246a36245428b5d11ea2d7a730c5e9136632f44fa89b917f6239438f87fd1542284c5d68b5f166a365c4348e6112ea307445c88a906e2072c174835a9d7b3204625896d1c1e2d7c5b8841f1d794f1681b8d26a7831c7c3998aa114262d7c5b8841f0bd20d145f78863125601148fd42ff997a312c640896d10062d7c5b88b03183a107c17f857ca0df1f5c2b191b30342068c94a88170ef20d8c1ad886b026e41ba9bcceb51b2d376e4d98c81164e2ca459794a11666397440187331366312c5938b29165e27bc51c8a7d1666107c9bc857d02824ab2618c83718bd27860b4884c8f572ccc64a8b48891f20dc0ca8c5e86b32c9c64a8b3c865b2ecc5b28b77083e35ea176c7ef065a1ed4176822917522ec43798bbf0fee2ce43f9953f0c221eac4849395015e30c42478358865b1fbc10882ed04522ea45d886f3177e1fcca9f86110f560cb43fb8b39186227840574c318c222edc6ed93952052176c4b68c8118610cb65db832d17611eae5ba822917522efc5db871f15d62ec43fb8b3927822c1c3d58e32a783286c5328aa917622edc9df859316414efe38f866f1d4225cc65e8c8105ce295c4fa896d083217a44d6400d875e0032703c05b17de24bc70353bd8eee114c3544e07979a14fc70353b383d20c729c3d0430e6a4e1a9cbc3c7078a27729c9c73313ea4e1e5e48dcea70b32f4472904310da2fbc45f8bcd02d20d7c0d6835ca6f326cc4dc8c8120122fec8dc897506f94dc61d383f0a13b004484e536f99d63e5c40e5369925214fa99dc3771f2d475664090090019108639e821123a902065b784210bce0202970c53f0c8d4ace230845d26262804519437d8c32186c5e68bef0bca0df440141ed83da1de494a51d789d61a2a8eac73d098e47162f88502a013320465e873323aa35ea7fdc039006e1ab2730c66f136632f44fa89b917f625d46728c811896205c0b692950d5200dc2888e2310990bb63f982ec89d332046258b6d14aa2a645058e230bce519427487fe9a5f0e046974e358bc61ccc3ff4e2f80b62fbc4978bcd0a7e47cc322457b8b7e15ea031c4111c5e018a006cdbf00190bb6176937e9bb716fc2f78ddb2565388e30f8bcd17de30062f491c5100527d621087330d150bb6176936891df21444778d97103220743b991d91f2e0ec41c149e38fde2eca1aac50f20c10bb61aa82290de61dbc71182ed10321fbc53889e315da1f7447ac9b3137232f46408bfb24ee295c4b68dc1132a25d4017826909ce05148b742ed8fde0cdc78382ed14f2164c55642ed9a7a0bbc6fd84790fba32f467289b917f62ffc17689948b2727d41deccbd19024a4a176c02f02da14444bf81eb03de07b401b876f084621d41de88bb121a39a420282ed11f90ef60b6851112fe07bc0f6803700fa21d447a890d077a101460088fc85db0bb402c82451ff510162888593080a1152600c2eb06ae29dc2018c0085db23fc45d82ec9c4708a44fcc9f915c5376e9b7858693f30d3456249038aa616e433143558fde0d52176c2ed000a12dc381870b0e46460a1aad00904521bcc1aa8903294d278641b89098bde4922481c9f90ad637ec23c876f13c234f465e8c8112fe4f1c93b8ce512da370460384e704d205141ff89031212247402d807320c130c63b78973132a2064222861106b10d56a53835513f32b941a18b0086ab3dbc6fd876f0fee0d544fac97312c22ffa1aaccbd190225fc3d6871f278e49dc4b68dc10e0a56b46ed83550ada44624f0cae306862bfa3d6d2d715fd) (ReplayFast.packedGroup 6 0xce4591416f954a285c5308bbd175e2e74565866f0c32186c3ee89b3137226ec640900917f6257c730897510e224a46cb853f0bca46ea040c221045205bc5d38ba30eca20640b78229044229cc3d6816f0452088437786ed010220ec27485bf11ea15ec8a59401085203744a444e9974e29cc5d58b7d0fba26cc640861d0fee2cc489790ff09d120ee2dc862317462e9c3b2881b074e06ae0d585a708ba280474189f083571fdcaaa416f845208840b78a73035614465d787f3227106ae3ee8bb3175e1ca45078a59153a26cc4dc8c811ce61ffc40082b9028a1e6c3cc881b04ca0a2c2718d9882df08840b781ab05cf33b45de41ab844208a453986ed107606aa0fac345159d06ae110822914e61f7411093d702de2ef43b28aad14d2287c33782290dda1bbc10b89b313722fec66d8cd5088a144478193cf0abe187c22881f5103623f414a81ab115d07d617381f4907720ec3ee4e238fe6511247ac4330af520ee33793c482df08843298221045229cc0b787dc85731fcca78416f8442087c50b8aa511ea43aa040c221045229cc040816f174e2e8c5a3876505722062249c34b15890ae63b28b971756295454c8a0b0fba26cc4dc8c811ce60ae440d83af22120df20b7c16f175e2ecc5a48b9909261f7439489b3190246e43ff8819191220742f185e50eda0ec4511449397322ecc5078a59153a1f7439489b31372320473991b90ffe18f42f187990eda0df20b7c16f043e2d3410f834b15950f565d78ba317662dbc0728fea82df1fdc2634081844220ec1148a730dda02040b7861107aa388c249849d99da2e9a249c49316a20cfc5844493843e2d3419f8b0487ab16fc2f7914b0b0e037c24e917682df17bc8ff857a810318ec110822914e61bb423c816f0c22188c2498baf17462ecc5a4808107a9124e2498ba717562d1c5be876527b1124e33793d7279e1f744d989b917f63fec9de8cbd19ca32043378819103a407c3b28779154a2ef473091d482df08841148a7302de124c711cb01067e2d22249c16f044220ec1148a730dda1eb49eb87f709261f720b7c221045229cc0b789e593ca2d221eac72916de283c52c8a9d0fba2dfc4d989b91362157c6258c811ce6328c8dc8801222e1e643d1876d07aa388c40e49e586962b1a0b7c22104521fdc0b785a9974e2d1ca618b30892719bc4d989b9197a312c6408bfb19ca3fec263821f201225d45528b37169a175c1968e69192a1ddc2ed8e2309264f3a263cbbd16a2530c59d416f84424f5c33787f7107608a453986ed0dde16a49e787dd1366312c9f489e527e605bca15854d060a47040dd84c72836380a0b7d3f327ae4fa40b7806ca7e7053c0a8830682df019c0eb81991d8a02340b780190bb21fcc26953e98bb621dc70481d71b8516a6110883b045229cc37684930b521f72249c5b90cc6124c2d345a993722fec4d98c81044208a437786ed0bb621dc0eb9279060a16a4707844519b62ef29f3cab71572325456753d996da157c3ee89b3137226c47398ca30572206440d83af09d14f5e5b9821f16ed4f3e5c1821f170d4f1e1e08aaea78b26cc65e80630af54f0603681d727e14e0e6cb93519fb24d44420500f82fe403a984c2df11453ade16487811d6d47f6035830727e2038c05b81d324c1460e2af8b10a2631d441cb8814933b00544ce510d802e038a882c1d7045d08863f78220a1f339b45ae50839512107c7fc506f917623fc8c18da085f30be46a04e479d062804ac64da9965e0b7c57e48ef96aa18545ac42ed8136025c323422184421fcca9f87f3044208a49cc82210fe64f7411482ed0dd208843f987f71bf636a454e8a59141e2d745d68b330e3e1f744d98cbd1902378c7308dc11c820ddc4774da984520bb411087f30fee37ec67587dd136626e465e8c8120122fec6728e611ff6067c40c881d05a21d7c3b7936307662a846d484431f2e2c745818b9b06ee20dc40093831c8d3af67838b809cdb3c1c5af4e618e6a380c13488009bb744345784dbd81360254546844f090d36a616f83731366320446788e52012393c196881d1f223e5c45d814302720c040e095789b2b378c3e98c1697d30be42bc4443865a3652210c5e922090da6168883725a60fc211dc5510841088611482ed0dd208ec5328aa917622ea45b18bbf0cde1fcc5db871f0ede110c58387f716720da4720841d082a27244e58e2113060884381881b0a22420c25b44df8f1a2f2475a444397621dbc5df87f716720ef44b98bff10362f6c0f483a7063a2c821c5c41f0cde4e4c2ef8e5d0e6a0a144e489c31d4624e471088e3183a15d48d985610342068c94a88170a2a4b0c0b4906e85ff107c33786190c364e4c2ef8e5d05fe1cd44e48ea312722fa217fc66f1d6a34bc6cb88710ef20bfc4b9838a85ff107c65e8c4b17d10a1630c861b220e36546cb8443103508ee11482ed0dd2085c3f98dfb04762a6452a8ba327762d6c5d287dd136626e44bf8bfb17fe265401782950a22108c224816d10ea23fc4568da103520c440fb423b8fe608a46fd82ed0dd2085c11d8a69155a2ecc5dc8b6527a61f744d989b9197a25fc5fd8bff132a00bc14a8511084611240b68875117623fc4568da1035207dc1d991830e460974346423b85fe1fcc11482ed04761f7212cc38d28a908ee6fd86110dd226cc65e8c8100c6)) (q (ReplayFast.packedGroup 6 0x6ec60e896f17ea257c4e58285094511ce20f871f0ede295c745896712de2fd401c844d0892307c4be891913962ffc60387051b9e06a45708a07165e11cc5614e6f96522dc45b68adb286e02bc1de89731d422ffc73c8b108bab13642ea8a09a8721ede47788188bab37ec2ea8b7d27764e3471845d5883e17545c08b9b1a1a185470c45d58e3e1dbc7ac8e15139209d43ff44d996d62d9ca1b8d3e85ef020417b85ef0b82198c2c387b704210bde17b80810db21b9426c8b3317462eb45b78b5d17662d2420f836f1bd9136604086d905ee1b9c37284d91a5a18ec6fd8c4d0baa2e1c5dc8a1f155a2d945d5855f089e4f4c20f89b50d521c8439189730bdb312c2f68d448bab33e41d08c4d1bf6107c2ea8ae71696544c40d8e6f1ba250540dd8a09122539be19d90768bab39bc5a08b2b0baa39a2737c41f14ae259c60f93c8989b2cfc59485f9a86e39a226cc0810db21b9c37284d91d2a11142fc8c4d15da2d441978b22989b313467ccb3d164e50e47344c4d8742556c20f871f1cdd17e659f8b11065e2b6a26ccc4d19f10bde04082f709b234b45bf44d985ee02048f6863b0db213648c787e5063a16ec6ad8d5d03d22e1c5c08b670baa107c2fc9294a31f0bdc04086d923da1b9c3728cf91a5b16ec3f24cf996aa2e1c5c08b6716fa175420f92010bf3344452b44d985ee020436c91ed0c7637ec37386e50f2a1f942dd8d5b1aba2cac56e8b87170227fc5248b670baa4f3455f841f0e3e141452b89b51eb2259c4b784491302307c48c8c0721de11ce800935109b224a42a042f781021b648f68dfb0dce1b942c88d2d05ee4f345998ba3175a2dbc5ae8bb30a96107c38f855f14ae44cc6c2896f05be02fc62b8b01060e35141ee85db234d0bde2c880810dce1b643728d2d279a0bdc5dc8b7716ca2eac5768acf27a6342467c8a1c85ef0e9c40d854b0b220204372875f05ee17c425f91a7249e17e400c84729a5b37ec6968b3317462eb45b78b5d1766503420f871f0abe44cc6c282df017e0c745808d6b13a934b66fd8c4d1a5a2ddc5b2855f2233113c65f4d2d9bf634b456c8b5f16a62c9c5ad855f22320b7c18f831d15ea49e493e83912481446638f88a32232259c4b992771c662ffc0dd8af51f2707a4a164d2d9bf6113c6968c4912e625e465e88cb231e157c7c9859aa31f2dc45b6927703763744ad64d2d889e37eca1b855f197f3e4c9d9918e989b37ec8fe8c4d1b1e4cac624897317f632f465f89c50abe107c696889a938b271459445ed8bda15e29e6cdfb279a2dfc5aa8b8717022d9c5be85d50e3e107c3458967183e48041e083c325f54f361d38591262650348fecdfb189a206a6c7cad916be2d4c5938b0f0abe363c7504d2d96320b945984c4da86e50e49b1876f0abe113c57393d9163917563b78b8085ef0204a5c91ed0a961b646fd86e70dca50dc2af93bb2872107c2ea85db0cd2065c1ee83e100da505c8fe8717279a44cc6c28bf5139641dc17b88008bab107c9518c4d1a5a1752a1cc76f16bd50de3b78b70a81b37ec5998bad281a2ecaa17c27904fe0fd2005c00b28a917b60a185eca81b2e8c5b78b7f16ba2c6c38f841f05ca54f29f4c0f319ad4f6617290571b9137e62ef8df8a2b70b941b7928f0752456a808d01117094f160ee86a2a7472ccc59b8b350ec22cdc56a885716494e3e29184d2a707076c184537584fe0534036522796222bbc6c58ab4a3af139c8eb51d595fe19bc58051c18a4e148c2078088a3772ccc59b8b271656489c59a44258cf21092309c6790cf6211453d86130b2d468672d8bac9ae705246b982750b5e3b646864a5b8cee296a8bbca7d239d452e2ae87ff1006374c394836f1699445e008801323422522875cbaf174616bc7404e2fa7ca38bc58f506985960fba820d38f1779407e5bb8b871b1a2c22781c2432081398633785df1006272475189f51386238c49c841f183a39742ba857d0e6a1f5c2b0835d06b604d40d193829c5f0b9447e4e07953a36f45424a7f94fe2d6a6ccc58d13aa0c240e992a89a1b298c5dc4a7f97462db4ad08b7c91eb53e4a50938b14c61c7c9478b3f25022d12457c1970cd11bbea1f88008a7f019c686435996ca35cc1ac45118c8213a65a28c95165d08a63b4879720d22f32110c66f183629fc345416f84fe09ec11740818fde020209fc5df1fd502061108229010204fc5d38ba30eca05bc0d5d38d103105be114822114e61f74114813f04422e9c5d1876501021bb437789b31902206440d8611074e05bc2da81aa82df2eac5cb8b6d1b9e1fcc50c413f84520884376847914e6020409f816f2746087c274865287ab4eac676416f954a285c5308bbd175e2e749d28b830cde1f744d989b9137632c4640900917f6257c76a8e61277a25d4717413f844202041148a730dda1bbc09f816f07aa38147fe821f0a210f56274821f26e905be23c816f0ca504fe09f853f07aa52042da87290fba3fac4d985db190216242c3880101be10cc1b3883ba8aa01b21eac53f19da0f5229fc479154a285c5308bbd175e2e743378acb0fba26cc4dc89bb196232048048bfb12be3b54730897519d6381a09fc47902de04fc274cbb317321ca430c861b0fba3fac4d989b90c7a178c2f28c811ce61e8c3cc8801051a0994511413f8eca087c56787dd13722fec66a81e9027e) (ReplayFast.packedGroup 6 0x498407f82851b1f46d42dd945f25da4bc4183428585ee1fcca78808109461b7c3da828516be34ec512c9bd1cb50a1617b808109461b7c37087f3019253c43da809324c203fc01e8dd103ba402c142871b137a20043ff83670bb6528418380e3029617644038d73144a45ec8c24285966a284c52e8aa115ce34345cd8ac91cd23ed40218b4b11661cc43978d73088a121c4898c81050a20626b9c5a7081e1f7c26484c3262601b496993f307e525ee8c586a88f6b2cdc5da8a1714c22a945b98991173903263f9808109461b7c17b80c916ee2e1c5b28bb92976157c22789791196166c07486331646369456740c98fe6020425186e10dbe402c17b80c90f6a25ec5aa8b5f0cee363a4bdd4f111ba53c44bd863b213235cc8778ae71c5e2c7284cc71b29a62b9c717c335159125ee59b8bb50cee38ba3dac97b29e255d433b871b0f6e51d43da90ef22f62d9a064d4f1233603244fb8a41150a2c9c5aa8b5f0cee206c4a5cf8f074e4b5418e8973203103266ae919b29e2032431d894b165635ce5c08819103644bc91d83b72531252e227894b166a4fbc84c494b889e35cc074894b21df19dc76c8973190225fc78f91350e09252e5098a5d15422dc42af8ca10b36250c4a38c4b1902245c89590ff10024cec40d40c9a9e21c5c398871b0e5e1a8c59a8a1314ba2a845738b7117020754a3e844f19424984074859b128e252c5fd90ef1892206c3ea867901923e428cdd4f117062ed49f2939b213319dc743cd9d197d35ce04992609abb53c44bd95750c6603a43db94f11aba51d2319c633063d357638d94f11aba396c45989c90a76345c7108ef516f5357633b94f104ea35cc69f878b12e6281c5288a950c3a4b54017497b97064f949d2919a91bb2cac9f78ad516162adc22781ef1b4a3a1c35744a385ee020484c8d5d177a2eac5bb876509461bac5b287f328363a2c2228e951831128e6ae8bab0cde0bdc5de90990eca2cec04086f115da1fcc2de92292836169c074844519b225cc4bd8cbd11ba1a340dd8dd109462c8a6aed0990102164417b8bc124022e9c5b68765275a1bac5ad87f3174a39a48bd8b47172e35748a053ad85ee020437887f30b7a48a4a1485a71cd204049598b46a75355744ea5201a1320bdc0408bc124021bac3f9941b270a46d410f8b4d2a322ed29c2c21f27ae2d8472e8b9ca4030bdc3f99201043e2ed450b8a61154a2dcc57493bf163d480617b87f3231d426684c920116ee2e1c5d582f7177a2ab450f863b01021d942f68b650b8a1fcc5dc91412a3a447a2f6c55f083e399c70a89730e5a1cac2f65201a1320bdc04087f31bf62f049008a0b14aa2e9c54c8ba516fa4eec7348b47106a4e1437593cb12e6328496a881aa70b1bc42e287e4a4031fcc17b808124021bac10f93d716c2107c9d6520185ee1fcc84c80810de24e1490093878b8a45029c2c2f7231d22ce45987fea4832b6c9588b3ea403087c900509985ee42641eac3d5177928965708b45144a4ac28c2cb7115b62cfc3b092b09c5f2ba458f8e2f230948065748b1f065e2d326e1c1bb1b85426617b8bc10fe642625e0cbc1166d42668fe918f213147f65d38ba5172e37dc5be518f843e164c5da5099843e409e9d28a43163d0bde3f982f69a1f4b4c67447fd8cde1b9c73c841f0abe3e3c81387fd15a20b7c8a88c968ffb157c20f866f143a244c4888cbd18963e1c60f8d131a1e378c3458d45146229d473381ed1afe17a43fe88172709409e5598ab105be071c4518967183939e656d909915ed33a620f8307060a02fc0dd8ce8946706cc01f47b595c22dec5b58b17089e157c9ec44a383de0c62239d31314650bde04086e705ee20cc988808105ee20cca8d82f70f6a0844040883110661f7c36c86e708e6161c2ed84a319f7409c3b79544894745c422294f9139238844ca951085ef020436c8dfb0dce1b9417b84a319f62ccc5728ba317322eb45ae8bb318ee4e9c057941d0e3e31dc5bf8a9d14b2283c56383bd0086244c4a189591bc2264c7e18ca7074e3e44221831f11fe272c07484b71306166438485670486211267dc4a305ee02043728e7917722d949e98c7727562e1caa0878b01d233ec4114ec398923aa61de89729cf3020437286d90dce0bdc2518e7918ee28247618b3517022e6c30a8ceb170218542278ae7154229745098ac91d52468c20e89c30886329a761c0810dca0bdc2518c7714121dbc04086d90dce0bdc2518e7918ee3b0ca3a4f59a95e17dc2ec92c9025a05e418f4ec38ede02bc1de859312e6399c9004e79974a1f942db938d1e0d128e17b80810db21b942518ba317322eb45b78b5d17661c7c20f8cf9a5022f24525447381021b643728c4d1bf61b9c3ca88f513923a8c7108d0f1ff6254467c8473166a2a847618b9b2a2639824a8cba52a4e00ba251c2f701021b646fd86e70dca128c59d8bb927a62542737ce31170d254657693a917562d945bb80af1ba206ec60e8967183e2542251c0810db20bdc3738e6f0946282c52a8a99174a2cc45cb93bb285226464c88dcf0e4a373c39382851e0d128e04086d90dce0bdc3728e6f09462b644fb8a41150a2d7c5ac8b270e3e373c9df80af13922c3c7518dd1037649da251c0810db21b9c17b86e51cde37ec3ca8473166a284c52e8aa115ce2e6c057938727262b2419a8b1d1ba2))) (q (q (ReplayFast.packedGroup 6 0x19bc89482df2016407a894caf91f4e2bca23bc29b25160c1c182815701c6183c00b8019016e13f427c81e106420c7c11382a9095a0f3404684769b3f367c59442ff85fe43be5929099867a2ada17fcf5905fe51ec5a842ffaaee272449c8c8d21320cf45148abb14da0bfc7ba5099967a2ae40678e92a03f2e1c9d58b51234a2b3a805d577139223042af8a9b16813ece5948b3b16622c9c9518fa98fe62cd27accabd167e0cf457b4f05a7222bb2761cab70c2a4692743cb231bab2b3c1988b5095172a2c6ea8f751c6f18541988abe9bab34ac5a04a8b96262a2c5864d9f96ce3e9c59f4d7380161f8a4bbc44f0a7625da005c7ef0015299e07f926092632d1c57f8877867a2b122bdd1510ae90e865b88b8120762e6a005c08110ee002c599857b20161b844d183a100a62c021d0c57b0102002c43b900b13462e6417b87f329e234fc5bf83a124a515ee17b800b176621dc5d78b3301022e8c394857b173224c458081a71c821bac4e58b5d1ce614ec15c87988af717bc2e089a30af6430410884ff14ce54b2498c00b17660bdc5d78ba30e52020449886eb0fe62d745d694f10a760ef4894493180162ecc5d182f7175e1ca4040887716661bc457287f30b862eb4a788757256208445a485870b1601242ed85f701ba22cc2968df709562dfc22e94011e8d21de0058bb316de2ccc17b808110ee2c043f98bad12622ebc1b98f1f13923a8c89681a70dd62d72498cdd5174521de17b800b17662ccc5d780810fe62eb4a78871b1262367c3708ae525622d248da8b7f194221dc5ed8b1a90ef3ea43708ae5158e010c5b791b516fe157c805871b25ba024c43b92611ae62f0c07493d1016e1764183836725a63c7c77784d709de272415b82b3234e224468b8183251a045c0668a229b3f02040058b3305ee2ebc5d987f3175a53c438d8b6f153a29645078ba31bf6367c3758b5d077a107c4cb8ded1aea1c743cc814506ea14c47cb881a9b3f02040058b3305ee2ebc5d987f3175a53c4498871b0de22b949589387169124c65d9871b16de2e642d78dcf116627247d9853b1d462e8c5ae927717b61bac0dd8dd1163523765cc8b7f2832003c81d412d86520d0455a40659e0a4902005c081025a402c00588dd00ca16dc6cf8c1480cb020409686e100160bdca43800b11ba020409686e10dbe0bdc49885bb0fe6450403294dd29e252440d3871b15a24ac457949318fe6516246ec081025a402c00588dd1346502246ec081025a1b8400582f7290e002c040812d0dc21b7c17b89311c6e3a1c0d38b270eca2372743d59515e124c617b800b010204b436f86e10fe653c471b8e87206652142af8931034e2c9c59a867718d13a1e5788af515f22c0c38d90ee9c6f07e45824dd58dc2069a498c2df164e1d94227893083f307e45744da5933e121a498c7d51d0d04b6040812d126230542db800b05ee1fcc3ab82111b3f162c05b933492630204096800b05ee24c437594130af715ec6acc21114131fcc3ab4931810204b417b8931177a2eac5b28b870cde113c66d897319fa32f45d08063134524c6040812d00160bdc5e087f30eae506c10889a32b2655d4a018e411392388410f8b8316c253c4684412d9ab218ec0408a090dd6002c17b87f31bf6506c0968e950b7611148a08d9f17562ddc5b289311d15367e5e086ef13923a8c4a8821f0d162dcc20f8b60825b04b45e08d8fa83653c46c78ba5174e2d6c8778b7c9b1f4f3c10f93d716c24e6c7454d5985ee020450486eb129b1fcc4a681491832087c9c54a0985ee002ca6e94871782087c4ed494da83630643ff938513962e9c5ad8b971baa2e92498c765177914fe3b28ba68947543c5a8412d943e2ab45de8bab16ee2d945c387650bd9032680f8ace80170204064800b2016268c29f86e10dbe128c17b87f314124d042c387df25ba01b449885d91ab204b41d1808d060a156c8b0493189ea1a8c0ea84c3126226941d9894c9ab3493c2ec812d011605e416a83f69413002c064900b07434b74954400b81020e8437580c905ee1fcc3ab82111346002c6fd95932aea4ec4a788a091d864f3a1d0c0c901020bdc37885c309461fcc3ab82111346161c2c580dd2a7217dc1d092d3255237ec2e983050376074c4f8840f088a11746c794f10d5225cc65e8ca92aa90e861d094f11ab2087c98d4d8fa74a4e7a251c0c90102128c80586e10a7e4b74954806d24a64d046c783a3060a0754930803d09864b226c7d2dd25524d04929853f00da35cc0ea86a309ea3d626b9d26117860412251c08101920bdc3f987570422268c25185c325a2161c2c587e513ae17dc41f940124c22f0c08292b322e12f0e04583c3224d128e3f987570422268c37884a300164ec24d1c5ef0b82161a251c4a3001716dc92987e50bee4aa4005883e8947463cac9428580262f0a064c7f3050a54e43f98285177219dc17b8bbd0eca020425186e115da1b7c5b280c920163744567809303ba010c93080ff1346363c5d0853b12f611146b984c6850b03243f9808109461b8436f82f7050a21cea788873236a3a54222931b2ab61c6c71b8e2113323b7c9d14873a9e24c6c43989f7150a2d4c5938b5f1a762c3c38d82e51b3d21cea78931b2a0e21cca788da522f638be5ed8b169b4b2f6c58842858102032425186e10dbe0bdc6e8809303ba) (ReplayFast.packedGroup 6 0x2af45a98b7127c22b6c73d871b1d8e26644cb8ead12fe4c64800499183b60c14439c3e904711eae3f188331e9a012c439918f03b608e411a82c5042917e63f9951b0fe6398400582ff0b2a17e45928ab7253e0d1c56a45f980160bfc15c8f4d009616543f985f90bbe26445a4931f158e1eac1b7818d068e273c572885d1515264600582ff0b2a1fcc2fc8d55253e54443b78e6913e62a0451e89909aab4a7ca98955a8bf32ca45b785f9167d2a2e1ec81db1e31165615c82ff00161f8c7a6804b0b2a0f4c41987f329e22a2c59d8bb314d22ab45d08b09177a2d9498a8bb90a76031ca9c8d5527da07a411b83e306393556a788e211332525c8e4912f0f4255f430c8ee695170ae417f800b0fc616544198f4d0fe653c41e98a8b28a235545038a51165e2e646d48b9d17360dcc38d86771e3e395c0638eef1392090c120823f057a230481b88c49aab355496e8b329aab177ca28925506e60b7c4e489cb127223447398edd019e0c047d8857c9517002c17f859505721f8c4198f4d16522dbc5b58af716a60dcc3f98b7316e252fca554595a3661fcca7b8d550b2a2a2c56145958bbe55dc4e489cb1386273449c898312be3234812819f0b2a186c33b876f266e43bc40d8e6926120ed45408a3d0ac22f3447f90370486368296ecb37166a45ec5935299968a493e19e8ac2a3672ca48a8cb6f167e1fcc2fc453d805e2dc215cc00b057235cc29e494b957a2c4419a8ada8a7b493c9d8800b05fe493c94c894b04ea2cac3f38b7f17061d945bd8a49151a27fc34185c70fe611e45c0871b0cee396c4e589cd1306257c38187052832409429e82431f2240dc6b6494ba49e45443f994f1236634fc5cd8b2f173219dc54a8a51140e252ca0c5151a49e454294ccb6f16e61d945b38d3f16d5377e2b38ddea31f075492c5151a80e454494c8765231d3aae30a8eaaa533466c5ce524f801630ac15c524189fa1a72914c2df0abe393c4e494191a7e3e3c49c88c1140e294454a8f9120a619e433d8844a40316bc5638cdd9c9e33746c651b39a7e2e728d2c7f32955466e30a94e71a7d45468a88b98a31f34fc71751519a562c6a721c0af10663bf215cd15105fe002c15c8e430fc61f9c6cf85c50cb21764a5187f325ba3c2434e4c25961a2ae419a8ad685730ae455b8b2515370cf457842b98016454454d918f05722d245a68b3f15e6157c16f87e70b8a2cf42278c250f3d0ae615c918f9c86454254dcb4115362be26d3cd5b1b4d462e0dd830ca2a3226caa150938b8e1f9a4d0c8b713413b0e0ea8c0c9cc355cc5cd4d8f968234ac5864d2196522cbca508b2b164a3b0c5784a8b968a0cf457e44c795862ae47d38abe85ff0bfc0058d73098d16a641a8d20898f16a45d982ff0016313426345578abe19bc2ab45a98b520bfc2dd8a8a9ae720d43f145a985fe16a441a8d728b53363c5d18e610b51363e7309411212639848a88d8f175e2d245bf8b5d0e520dbc20f8f77251e17a42f389c913863a8c47190230d161f54650931f225e3dd41ad861f04ba288a6c7d1511cc21fcc6c742b9857239a28c2c21f27c9454617f85c5151544d65a68acb06622c7a849ce6120af0e2c5b7501f82e206627e4c34115b93ece067837305be157c45189351386233464b8e410d131a241804f1d85a208dc11c81b3254e07941fc82811e39155e82b85569cc30bfc721c00b1899356e193832b1571313641887e291bb0cc458842ff85fe2374498d0931741237649882ff17662dbc5d185af21d6272468b800b175e23743f385bd16ba254672187d31d81237646e9580929b1fcc60c493192620bfc00587e70b7a2532498c2ff126214fc69f8b7c92634f3c30a865287174f5c5b642ff87160bfc498859117422d14597836f16d62e5c00587e70fe6356c5cd841f1bd924c617f893117310bfe1c582ff12a2355217fc38b05fe002c17789511666283c52c8bb316de2e8c2d78b49263e1eac4e489cb1d4624e44c18ca716fe1f9c3f985bd1b3e37ec5d68b5d158e176438f841f068e12d438486910aea08fc12191b292a30e2c00589310fce16f43f9923911ea272449c8951189a177c6468fb31cc22c9c9518b349cc30dbc1d58e69005e39827d9cb3d25462d2a6cfc0b9060e0c24a15937499f709fc03649318716226e3f98cfa8aaf157c337889b17ea107c73393670d161d7c7e4438b801630aa05cc0b90296038a17fc29b1ae620cc94585db07160bfc5d08a51152a2e5c5b58b2f168a155c274866f06de0eac73485151392270c3bc893911c611dc5fc8da888ef0d7446081690abe21321c5c00b2a8635543f38b4905364a2c2de8ac7203e0cc458d42ff80161f9c23b85db0b7a3ecc23b85bd1ae620cc2ed8d9f12620bfc7ac80af15ea2c244f38a3114ea2bcc10b838b1ee9367e6b9883305364a2c23b85bd203e367c895cb4716320cc45624d9f9ae620cc14d928b08ee16f480f8d9f0fe654e26cfcd7310660a6c94584770b7a407c5358d9f0bb644ac1b78c951cd227243b78939191a1fcc730d43914ba2a847304bf98fae2fe4183512b967a4a8c3cf501f860e055c0718019262e03fc500847106420aa404683cc9b3f35cc41987f3189911de6b9883308ee2a2e00587e688ef176c6cf800b0b8e2a2c5958b25156e18548d28a4f08ee376a545c5c70bb6367c54584771262)) (q (ReplayFast.packedGroup 6 0x1844263900b0abe36e47ba8b0c8a7344a457e449da51e4ddc3ff438b967e0ae43088f7485bb46cc308827516ea2ec459c82dd0c4e18944ee808107161274337867717522edc29c883705921ce43c087c8893b020416f8b85176240444c089c90fde189c31289dd0c222efc24e853999da2eea24ec3730abe3e1c4a195a116c625cc5328aa9143620dc16485531de61f443af87810e2e208c5db88050e0a179c2f4823f277a3e5a1c5c27523662ce430892b685bb09d45d891770a7209d68d9827505ba0e2c59986771f510e2e31286270c220e2c3f7849d16de2dfc0518bb306e6226c5d781a713c63c7c87849e39392345c809941d01d2470a44dc0a3106a0b24563832b1636458c1e08dfb0caa0fda24ec66f13c6226c24e88351dfa069a24ec66f0939226e8b1804b05de2b141a0889b15c5278e41a85c5131a21e63f481a687171844a1a86110cee1fcca89881c85bb46cc13a86250c220b74599943513c620d45b78b7f0abe2ccc16f88c918ae0e2c4c68ac716ba325c1a0841f15ca3bf45d1438b96660dcc16f88a313862a745078a59175e390440c88031a5e437c40e84eb0ed63e5a16ed1b304ea1894313861107162cac9f7921310f22ca490993ef16560bbc53f8b27089e4b6c16e83c1197d29fe4c694c490f32ca43f78b25050e29f44f78a39167629fc593844f2b424b6c7c7894305c20b8c6258c17103a3c1c1d88853179a249442284b9082621e253fd4c510bf17142abc83119710e2e3f782df236609d431286270c220bbc42f838b0aae2e1c2af88c9119656849c38b64931b1b9453f455785de189c312861110be0e2c2ab8e791a86069c37086eb131a2df273cc8350c22069c3f5864f0b8a012c4c692fb058a0fdc03f8236931b0b7c2af898d19da4e6a6a1c2df230a228c4e18e4f1a5e390475a85e70e52298450b8aa526dd155e177885f07160b7c2ab8e790abe232446595a11a861b643728b5a9a8729fc6a14e79a2c62df26a1c55f131a113c3f990f894ff17142a991970092461a2abc5570dce1b9453f8fc9157d29fe16f855f131a3ecc2278aba8aaf1a0c1778557157e481c02588771f91155e41a82df0abe155c45189c31c9e34bc75a85e7240e2a144fb8a4126dd0e2e41a8a7f07163bf48194a7f94fe458c5b64a7fa40e1a0c0258e7911371b9c43bcf1d232d217ea3f900b0abe0b7c17791431192228c46589c32b421bbcac4871710be175c41886e50aa6350a42fcf7516790b9e43b8b4684eb46cc13a87ef05ce2dfc5b78b3324022eca173c6770fde3ea4337889b10be184498c889b0cde19dc42f92f10c22419417385df19ba48a43b28aca90bf0bbc42f86e514fd217e3f7861105de217c36c8a7f9e2e02ba42fcbab271629fc1b9885e9e2f20cc1688f3d0c6e05fc78b51558f9e3a4674887c884eb46cc308827514b22e645b78a0f16fe2ccc2af82df1f0e230446489591392315c8aa87ef01ca08745d94275a366184413a92ed25324c666768b82a5334bb494c9404a62b38cc5745299a62a4bb430887ef07aa4a646768b9ca62b4bb4978c61119da2dca976c7ef0c224bb459593ef16522cbca508ab71b162fcc49a8b0b1a26329c0079012a5db0bbc92f52eb94862c4a96ecac325430cac58b52998abe398292fc8331d1e02ba4d4c011002a26a292bc7610c65258e00880150026258a8a8c33d156926a600989a89a431d845b8427584ea34843f78b3a9a4346cc13a86110fde450a13ac2ef0ff6348413a9150a4a313ec2ac500b9eea2d0213ac2df0ff60bbc928855f04ea402a928ce61253146ce15c8bb122ee1fbc15c8bbf0fe646ca2b2c0cf192e159418051b385722dd459c82df170a157c45189c3176229945548a1b176e0dcc4008d2f005e3e3c39387251f2d46763f9946ca2ef19dc836453996ea14e459c4ce18a9e33828aac0d10bc215da29ccb9f170a157c73085388c271f4c30948678eea219a898c6c72811445e87f925692ef157c4bb4a67802e299a882c63b00a53e2623593fc990f0e3c643421d9f1208724d6d2351359405e46990169e3b20dc78e4ee5a46a3b92877c9ef22ed41860ab92ea818f0bbc0634eb7802a445a32ac6551d6d40f633b93608c0b20dc302502d841640b2815c2cb22091d463a894309f630b7caa44fa18a024a8278cc20b2055369e1e98da689b720b4898435589b60d52784c52528153b9e26d90609dbf161492f4edd850649420f8cbef1b2e2f340f888409cc30b7c2ef919d1c9d07c63b481f10d55395e054957885731fbc15c4a8b967a2bd419e8aba944b0cac58e47aba7ca2e0c56593a51f4118ce38c903c8bf31f4479d855485ff107c59342b980160ae417f85bb0fcd165676f915485ff0ae417f800b0fce3d343f1804b0b2a463c2fc88330fe61eac5d98bb92a7226443198dd114ce168c01e81dd1cae1ed634e8f09081d1eae15c82ff00161f8c2fc88330fe63d34a7887ab0b5e2e645d78bad16ba1c6c29d88b28f570bfc15c8f4d00161f8c2fc88330fe616548c7804b0f6a1eac5ce8b9b1322374453381dd137a289478f85db06ce0c1c05c80e30bb201a4a51875b0d391ed615c82ff00161f8c2fc88330b2a463c3f38f4d009653c43d589911ba2498453381dd0b4600f43da8a8b0bbe28947da88b30e2e1a7472bd4a3085e4b4c0368307029635560ab85d89517) (q (ReplayFast.packedGroup 6 0x4f464d4840d22a14f3e36a820310de1b046018ee29ac708ec6b18210a5d34ba44ea53cd8fc619343f353bf8e2e1a74a0d46338ce218ca9dbc4690d754ece6b38012a75b1c5c7ff53a38a4a14a435d4d6389fe358a9d0c2a1053a1af2153c2a3054e1af29cdc5e917e148a69148b72a72311b474a53858b8a1f9a960d27725814dde5b0876316bd4dd620f86711b094dbe8a8807f18061af29b3c2ad0f1d4d8601f80410d81364e5cd8bb51b262e9299dc46324f52f462348bd0a66f08041628230a65f20a46475319973634fc5c052f196aa2d645b08df716bd4bb66c58af8a5b70054009913a9a1f2db46878b96a583408c5af52b78fa635d2951c6c10d760aac3c752998daa0804360524ba65e3d4a914c76316e146ce3f38499046d364e6c98b5ea2a31b0455186ba8cab1b542378c090ca926a6291851f0d751ff635e85270d811956237803f0d8113666d39150857350e45ae42759b223eca11dc0090476188c3fb82b8847700243ed823b0fee09d426c87fd106a1fbc42f89a90caa46ca909ce6d159d480633b87049c630ef44cb498d8986140a11dc0090fb6263441887f704ea0ae426c87fd0c22189431391630caa2cac5998b29164e484c598866f04764d8c71848778dce012c43b51c79fe62c2289cc01b1f79263600487db0fee09d415c84d90c4a189c3fe898d227219543f791b396622ccc59b821f167544e600487db04ea1ff415c8611009603944a587f322722e0c7028b80a273157c89c93a08ffb1ff45785187860e01b40a7c14f07f1460e0258238a017383c34e84f500d93af68c18b1293c7278c5bf4e6d958e2b2c10f8ac49cbb1ca454345398a722d22707c6a105021a722d7c85916350e2ea0d8e0f174d002600487f70572184487c87f307163874a4b438b8fe61fdc15c861121f20e2c3f7912923663af49d791871cba16bc7838d0c9cbb50749608e5d201639b4951833515cd3af687c838b001220cc3fb82b90c5e18b43f28e710b423af28d9d0f922c60e2a790cb0116123c8457f51a1819e0c02738c2c9078239c28cdd43716dd461e5b78f0716e146165098a5d15422fc28bbca0b14aa2a645f851438a021d6a89dc041007a16c2894c8331d1d446616381ff046d14462ef93e7031a1442822cbb3208a2eaa87cc7f709b143ae3e887c705420b4a874c71f160543760808d90a0db4544577504f90062004686871f2715413616382369cbb2c6458b8b0f1eb63972805cabb15924a8c5624559896212bc27b85589faf43ac5d948dd967e237455e40e58dc203927e4cb97173a2d648968b9a87171fdc1c54fb3864201fc18f4f1d80c24bca78dc3c5155d3c5e15082369d7b01841904e79807a00fc19040098fb61fdc0044e7187ee0fc40a8819a9cdf19bc674453f8a7e34fa687cb4716322eac9c68d0f1589383e5d18b4715c62eac7388ba49b7353c44104d8f878e437268ac55f1a2935763a58ee89a8701a4033875a9a1f157c2ef8dea997f019c0ee8c0e997311449254a3f889e28fa53fc6d9219527b62f081890c8126a62e286df0fd5195615c86270c4a26343088655283a1fbc4d449e3a79e2df24d4ca4310b3542459146558572189c312898d0c22507415c86270c4a263432a8858931b20d48a09313063a193c4f690c88cab0ae431288350c4e18444c692fb1d7a08ee16487810caa0fe4969823b1e35263615c862510be1fbc3138611131a19bc89d498d8abe290c5918b19247a2c3c16495a1083e250c6878e31197a01a42a8875f2a4a226e795941690b320d44d482c910b24504989864f07ed21663088a4316211ff615c86110ffa2164826881890b3458c26c47fd85722c0426c86250c222bfc3fe8b05043e413a3fed1d515fe2bdc57c8b01106a1fbc4c68b0915ea38c43b787fd0fc5194e2e289ae8bab1b8494f4539a76e2d1a26cc2b90c221fcc0cf400980122e145cf8bb11aa641b224ec5df1896320442c893284e31b8c94f40e583b6463c11c8235053a0852004c2dd0572184400482710fa61f543f7849d17322dbc5bf80e5176613646258c81237a24cc6e78ba308221c5c34e86d90fe646845d744d9928640ec787941c893b0b740048271093a19dc87487f32a05127616e800904e2458c3f98dfa84e30ae430882711602194c3f78bb316de2dfc2af883322c61f8c5d186e516ba33a420f83671bda43c2138c27107170ae4308865284e320cc3f782b90c2209c48b187e30dca1fcc2ea8b6527a639ba138c7f309b10026aa182710cee3ea413882dd093a1fbc15c866f0c2220fc1c5900b281e14e4004919b168914e63f186df0fe635749d840098cee41940048b2306622b3a004c67b0cf219bc3e9836f0bbe200c4e489cd1272345c4af893319363824ad09123202618fc05391c70011127633782b90c2228dc7648539281e1b6424e831d231e4a7c107449d9eea363c5a24271857218441389435166509c615c82dd093a2bc41388b2b16522cbc9f787ef1676528451b8ec9063e03a481d873b128509c613882b8893b0b7424e838a900b083c00b8a2e893b127415c86110bad1cee6258c8111fa383c5fc44c7831a3f5a24ec2b90fde28dc76486110a72131c18f817d1b22146c294873b063e03a418e900b0abe12742cc8943190244641ac449d8abe03a4372859924f2250c0d98c81041e12741128eae898f) (ReplayFast.packedGroup 6 0x2e2c5ca871f171d48c65b2841f1755394e5c58b69171e4dd45ab438f81c6055c40a410982121b348c741098d9a042400c8f9510624d341c787e71ca63e7c918846b0b8d394e7ca883102121e94729438f82120e3c23593db21490e3e366946b263e0e3a9edcf9510621b3408493db269a171aa27d4ab16d14f6e215845f1cd60e3a9a6c1090d9a32fc4d3843100da1a74981c0df2363163476e83069b1f3db440c4d57957e2dec6ec8b4082131b3408487e28b3f4e846ab438fa36251aa154cacf15da06761a38b5082532cac5948e491675042641881290d9a4d842ea8cbf18560424045819d023e167c0bd80fb041a1af43af877d04a60e3caa2419d8212022c046882502521b349b085d5197e1d64036869d086a13c42378fe70d8208346c7944f0ff1042609486cd26c2175465f8c2b033a0aa4084875900da1a7421a94531d9e478e04782d285531af43fe878500210676a35878328810426366936102521ae406c8069104a17543668cbf185631c4183925b029a4a2c05e819d013e04241548e1e833b11bc784808f1352176416987f90e723b3a094c6cd26c234cc094819d22a2004455184652742478c3ac80d9214a168c183814d01790e3e1c78364a3c71f2c3e488311f6d06763668d330baa32fc615808b01fa0b4c9a6819d0b3e42c47db930282531b349b086bd0d821d7c3c292ff01fa06742cf87591b3a04a22cfc11f28ed067631591e282531b3434e84651a66175465f8c2b1f6e43ac41290a501fa16dc2cf843b00d206740c081291b3d4d3607e86b9041a538c9a64e538efa1b3434e93db0f0a1e0c8c08409002a1b0410687e71ca6357c08094e382fe0c7a729ce530856171aa27c0fb02560c7c05e92a501b213f4036531f9d1e1e948c04e798fee2d0a070c0e118f520eea71926490432bbc55a833d1619204e57e8b45064e2c5a303c5db24a50eb640d810396860eb458a40e198ee0384405925281c31b5463b86eb0dc2434c08180e10c0e182440994548c0f16dc63b88290dd61b5486980ff0202181c2d388271c16037c410839b1075208627f842d04221fc473c86351d06023c7644607881233cc020808f1d061fc41e640e18dd61b5486986e1020603fc4109171229a01a430380e11c15208636a8c771052513c308881f8fe21fb4a78881f1e0e544c410481fa63e207a869c5b721a63052081c5b70206538e046817d19e645c2081d2650206162400c86070879513e37388251f9d4cd62c59335016e006460a944f0b59537e37387e6a9b3077403654d7803653460d98fa2a99b080c61454cb8e9243d2a64c449089a2f3aa62c3fd08a9530e36a93209b87370c2bc54c1891a10ec23785832325313e20684579352134a002c853121e157c8098597189e001422b42cb846e08d416581e4a97f33445e383c3180552ee22f842b09593ba60368c911dd152d63378e02a9672e545c68b8b2963087c5c84beb97762ec45f58bb6a05740ac03654afa956529c2bb54ab8abe2de2834d2d320d201b2a54c201058a08da2a1c4630a8612b2a53cccb17294d26969934900d952760e781fb04691e3622f9358870332f43c68c810ce225b46e091d707012f9e364869c815702ac0a08be6a93710dc508549981be1f9c18483070d3205642c7449ba9261a7404782a109361f1aa49c69d1e761f4424dc49b1f6d522611d8b2ca90b20ac924548181021a54929823aa8ff18b42cf92a2a8fb1b2c94f544ba8962dd2a3dd28f256227245738ae315b23a8c896406580ca2dcaa3cc33115993fde0ee869e850b0054142415f8d964602099c15f02663fdaa3ac32b15e1259600a801100262592a38c0470f31474639791d0a87f50fc578406580ca2ddaa37c209063951b65bb8b731cf622ca9f0cb1727c22d12a35c6c50d754c0659b8b31167652847f552db80224b6a88bd0ff2602445aa34c33d157935c6a0d8d70a8cb19c48e6545b823a0d82139c27304a54d1e1019346a41700e401a920b14915166a238b34a89351245a5545183fa1ff26a0c41f1a81512e5b1841f17512f4e5b58bd3172d456e5978ba1162e2e6c5a28b970e3e456a9bdcb29165e2cec59a937b166d512659e912d168d511e593912d16614d0e60781d900d9229e45381ca986730cc9a1544386d62fbaa20c6c722a1142601a8c4e82c3177c2af89b3136226ec6588c4b1a26257c76a8e0921ce404c891863f0c8214240b0543d87e20fdc1c392d3050605441d2416182c2042c0c754398bbe55daa01c6d7280539ee73d8b72a86f2d9c5b98b531db22dba7e4cfc916d550d65b58e0916f550c613c87ca858f0b1cad25429975633645d952bd8dc64af282ed55920ba2acaa13cbb9177a296c5d9541d83b208c2608c6c91c1d30160ea86a289cf1c0c602944487ff0ffc6088ee689c3139c270863ea82b2ee43388baaa827117c207500383ba400aa08c69f11be06ec0a18300a81f21c48854f3385963ccaa06c2cd03ae08e2a05c9a91b761a746a1900a8d2b1a541085389a7122cbaa04cbd10029501e35b840ea397472c1f743818702237aa02cbb717521c7c5df540384021afa9fec40d0d754f9e10192f295630cec558438ba84e0e2a78ec7611dd93c5e78e8aa31e2d4f861988ac2985f1b7c61752458f1249129ecc46f22a14f5e6068fbd03be01ac21d53238b764c8a990c2032641))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x4246e385210d9a30ac28a8359071a1fcca7c89c9127231348528103007e16f4025847709d22adc5938b31031a3a4c05f85110b2a206c1d3831f1dc60c746b589e08a23205c7098803139e21741ec82b106620d1c5858c5915a913a66e383590d9a30ac0848c4d0a2a42942908103007e186430d838d0b7a012c23b8c9507560dbc4e489c3139a24e4471895f05da131c5148ac51576107c2ba857d1cd21f5c2b1835d108e0d6a263c1091b8e14843668515192a273c42e89cd12be272449c8ea306de0eac6158359189a4294081803f0b7a012c23b818d068e0cc432383d90a5a0ac4263950316322c3c11c841f037615d473487d30ebe3abc34844c798b22b645718e931cd202fc3af89d504121af223bcb3f16ee2ca446e8abd192a0eac1b7818d139e0d1c42e8adb07b2080c81a438d9b8e313408186cd1856042428a90a50a420d6401f86150d9a30ac5a08abf06620d1c589932115b900fe3088b45174213a459789c913860dbc49c88e317120e34a1a80bf1cd21d7c9f083091b3e0c1c13f928b264217644ea8017007d0e3649c83ab16d62a5452885bd29da1f4c3eb8e69195a0d6c149847686b3040c2908dc7214a145462681090fee3db42de87f5263e2e543ff89c91d4624e45b48b5717162e3c749841f0ce202fc6f78690820704246e385210d9a14546268c2b02062dac59f8b77157a06343208959190232548ca87f51651040e3668c4d1856040c5a283591eea2cba1accc4d29cd040e3668c2b189a14546e389d105de040c625893912b2272476a863f0ffe200c272826d06b2144451e89f3043a43ba1acc1091b8e25b2081c6cd1856313428a8dc70a421c244e8810306b21fdca5780bf060e0d9c71e8d5686b32d047ba8b2a82071b346158109189a14548528dc70a4227442de810306b21fdc5ab841f17150d661c6841f167a2aec2638358871b2d1c56284c70ab9040e2be80bf103a0e9c0818a4f1dc60c745008d6b25d1040e1d387f7060e0c24081838d1dc637ac0f049d196a23dd459d87f7172925b63fb87f5263d1c262c881091b8e14843668515189a30ac38489d113ae2d1458b8b6b1eea2cbc6f5896d139224e468b9435202602fc0748c7513a925b66268109172e14544b649d78d9a30ac0848c4d0a2a371c290870913a20bbc5198a81147a27cc55c8b47161a2cfc4eb864113da0c5c4e487ff1006087439992ac94671b346158109189a14546e385210e1216445198ebd1a1e2ad2519c6cd1856042462685151b8e4294290870913a216442e38a330c8206347ba8ab71bd62a4c771820318ea3c6c1e392ab1b2137ae1048cf7954e0c72549c9e119ed28ce29081090a2a275e4ac8c811006329c1b383a7060a3b8c18e831f036627824e8c591159e2e845a88b2316ee0634320895b1272345c704805f21ce02fc074844506120c1c63a8dff13a11c261878d192a122d0a290c6cd189a30ac29093e10a421b3485285b718561c2430a8b4116260cc484047098d9a30ac85285b70a421c24a758a4e8e1337ac5a045218e121b346158fa7214a1b34626810918561484519875f0f061e14549801b13ae0052603cb512a4a2c8a4ebc9d70b6e27542c087f722b61652549c9c10b6e275c9b08fa304125482519c9d70b6e270454986bd0d7628cc784846f060a023418487f7244216042ec4a938b6e006c35d86bd081211a4549863713ae36642c087f718c21762549c9d70b6e022c106915b0b023662290d0a50b6e27043668521145f4ff44d48a928a4342943668c4d18561d7ca864515989a04243668c2b0bb614543f385210b6e28bc4eb8c07205a1fdc8ad803f0ebe16dcaa2403f8d7a1aec104840d007d456e96492a5063d40b651786cd18563e9e5608e79968637561a38ade980f14540848521145e275c36687e70b6e04147d983210f0608249db803e945f1454384c6cd2641148662685151b8e529c3fb86cd0fce042461593210a421c242d0862f205a0c82290c6cd189a176c28a8dc7294e1fdc6158d9f264204242ec87f3135228bc190820925d2006422b806b0a4128be08486cd13c24ecc104817b063927864ea80b725d11c2651b8ec9063a0c7c10493a9003228ba28acc4d02121b3461587e71b8e39e42db94a71f4e1fdca508dd514864e2ca5387f7294216442ed86111b3e17643f984b51a1a23d4338871f1396260c603870929de14541208a51152a27848ad4dd5989a371c36687e71cf216dc7d38c2b1ba93e9e67f8b229cf331343668c2b27c239e4a898b0c9cf31b346158c4d27c23e9ca948d1b1cf154a63fb8b78aa4b4eac68c4fa78d9a30ac62693e10d9a30aca928331157e3e9c55b5525968234ac59255238ebe54863fb8594aa3f346c5a155178fee2e3aa8ac6152a11544e5898b150c2a3dd43fb8b0aaa1b16dc3fb9544aa17006c7d155098fee293aa83c825102a32ec06f8306aa071b34a80cc2b184b2884612504f8fe6413aa77c5df11b953b65b58bd30ae925b64b687f5173553ae3fb8b4329d3346c58a519596da25b45b84d0f9a1e37ae68c8b129a1f0634320895712b232044ad89391a1e37ac51a89eb14f22c445918ca31ef646540068ca6a9cf1fdc5c454e396f6157c5b54c4d8d9a3132a55c0bf1ca551de50a859aa7b71d7c2ca53758e2e2002934cb0d24d22c8a535ca6b2a994d367ad8b22a63f) (ReplayFast.packedGroup 6 0x3c5a4c2c4372579093e0088207049e1e24157496d8b4e18a44b2424980d6092492d836492cb16b423b85a692c748ac97749538d3e1a740ee843900d9252606f86010b1124fe3b18ac8924f0a040f04901a746454247cd235141523de99886bb23824a8a474c6bd0ffa1e3a3f4cb1f06722b2a3a3c5b10b5611942e74087811213fc27a84fb0a0239ac9a080870e9e1d1c1ca8305039e0214a09840f009611a499887e9295200444748c37093d23a641781951fe20fca3f4c395060a06ec36a87ef0fd121be3b18bba8fd32e4c388cb8b171e123e4e38b90810f022427f8501268239ac38b808706ce1fa40fe81cf037223743ab871110de123a46ec6d105a208c23f4c08706ce022427f8e6b09ea0214a0987e90606012c43988dd0da246da46ec7170eae123e3f9848e90e71b5443987e291af4c4c771448f97261f744d98c8110022e52043c08909fe39ac28084f5060e0c1406e81bb039e0214a09840f091e161c222846926621b4436a822d0eae17343f988d7002206541f783c3010d235e9e3808797261f744d88b9116f22e5446e8b8b0fa64d7a042c085010d123e18281cf060e037404484ff1cd6140427a9413081e161c0258469266252a4008848f0eae235c2e093210fea1fcc7b68b7911d22c5c5218b2e91d32c546958b2c91af022427f8e6b09ea504c2808587060e037418281cf081e4cc402594a908d2004424788d691bb344ca3b48d78eae1fd499087f30e1a2e4c35e81e90fba26c446b88dd16f1123e01f848f0b9902267b193c0810f0224043801091bb285458a831916591fa6183929d1dba13fc2c644ef8efa01ac39e87cb09de1fd438a889f227d1c2610186d1227d1a463c287830021190e33486670aa6172a2aed1370b6114de2318f5089c7500c00844e18b7e41ca239c1b304190ff68818b50879f211481b83fd0af10cce9a382e504062f1ca1d8c0285af1b84990429990320a6440e42858d9a1b540d3427584762c52079cd2116e5028e27f85868143107c55d40618b6e11943698e9d00b33da42ac401d831a191a00ac7250ffd004e270857480231a444ee801d213a00441a480a080231a444ee801d213a0cdc00a8011002611cc4d2404184fa0b5a00ec01d008209d41e740418d22277400e80a121920ccc91e401d8d22277400e923d0672254a00ec01d133a005400980112b1a0e9c2ae403ba04a00c60c78640803b007497d927525b5007600a8013002200748cc401f85a21ba4779401d803e11e431d8013002a0044020803b00c21fec02c80a30dae1afc493875f1032184430f861d003a1e3c16888370aa6484448487d109fe110200ec015002600444a4869113ba1f744dc8e73008223dc01880610fd2007475b8feb0f321e6c271804705162f7a051c03b13e20b44374823680b3007c94486e30d2227743ee89b91ce6004c00a801112ca1c2415882d1256a007200fc63b00260054008804100c2258c051892701e626cc4dc8e730fde2aac142861f0c3a4cb46408c4b197a004c00a8011007601849ad83d3042e364400a80130022007c63a89a4803f1a444ee8eb7100200540098011129200747f5814511ee00c41dc8bcd10e22404461801f0bd6016429b8642803f1a444ee8eb7100200540098011129200747f581450abe305c00f47e98da2485200fc015002600444a488f7003e00c400e8eb70772200468f9022850b00440098015008220643af8f5281e71a443ee89dc814738344b180a30d22277400a8013002200ec03080810fba26e44d88bfb1a2603cc62e828481e73e3c22788f7003e00c43b28ced1dea32e440d861f01e60e9cac689a48e13005400980110076018411b469184ea48f40098011002a1a4400e91a9002a004c0088bdb23e2249a348c275247a004400980150d221c2497d89530fd20cd484e47e98dce1a443f480a104ea48f468d899d108f20c42e087ea8fd3018400a8013002200ec3f4909d04ea48f419a89528fd31b9c62e47698b864782384c5b71e8d1a4600980150022010434886cd24951a4611d8e0c8b3f1534515455d802a004c008881d194e184489d92fa8a6b3ab468b899320c62f3a290d4df2845147627e8e0a8a2316e465b40f381e203cc35786ad0ed23fa2274c4f709fa19a2081d15502064c1a263c59f27421e1474844778b4a05f48a8436b863a0c7c10489e0856b0eac67391c9225e0ad44388d9706d61cb447c83d8873f2da420f8b95294e4adc760438d88ca38ac870851d25450db67cf8359a49a1b02172cbc708d6080c36587fd268e45ac9b08edb22d2437215fce550fb9099e41a85c50fd1098e34a89a28207155403582d2807f31343668c2b1b8e040c1ac803f1eda2e545608b43098e2cb201fc38d0fe61b3461585151b8e14840848359189a4294081803f0b7a012c23b879509d22eac918941517720e7c5a88acf031a2ceca8e8b6514d2287c55686190c361dd48ec8bcd11860b94664857d0a6a24ec49f8bf510ba0aa410b826307b20db4a214263857e099c131869085cb22545a88acf031a2ceca8e8a69143e2ab406280cd023a14442bd82e516464c84154451191fe1f5c2b0903704860d8c474895f0c8e14d45f784b706d62612274cdc706b20e343f986cd185614542908109189a4294081803f0b7a012c23b94f913923a8c2748b47167a2d2c20f8a5289d3)) (q (ReplayFast.packedGroup 6 0x14ac2ed875f286a206c30a8b1307662caa762c23b23ce1b543f1803f0fde01ac0eb830525a609ec41f82390b8a012a74cc3f907e205cc90c4e7d96aa2df45bd8b812b622e0a73bcb1d16322c4458f8b172b622c3a6c9cead223e364a706ce0d27fa115a72cc46b0d753836291878f271e022c9e84bdd8c8a392c5ee4dc58b762de26d3cb571aff45ec5c74d578dc24d2a690cab719cf0d0456a45398a722d4249ecb05287e2b4449e8afe956332dc55c8ab1156532de65b8341067a2b5a65bcaf3068e2b42533c1a7156d247e582891f15fd267656088c9867a2d0a1c7c0e11a420e3c11d85d5104b2d0c560833d15f520866ad8af28f7308ec5b4463984762e2226dce650f1e023474c438f9a421b8401e84db1f3e2f1c84e804b1d5e0e3a26dc4db0dc211b473b8465009600f44ce460b9c5e2cba26dc46501c21b842358c0d03b6080c61b838f871e440a1cbc32b16290e3e6d3882084ab244c29d8ce71fa1053e5a88b3f28722d1201ecdc50dce1b340a7803d1d89079e1a08b00807b1fbc41287e5007a16dc2e08f6d1b8a1fc43f68e0d029e182c37286e703ce2b6455d834115e9079e3668dfb04aa079c31c8b2a84ab2be483b8faa83cf1b3437286e704aa232c6bf914922d5053e8d49195104a1f943f78dc50dce38340f38395029e2054182839709b649f490e838e8c734d8c7d545a186762bea12ac2df1191079e4129198807b446c3f78dc50dce00f48648dc5232a15ac3f786e71c1a20941ca814f102a0c1c18287e5072e136c0f0801725e900f68ca856b0fde37143738e0d0c72136c01e81e7072a353c18293f329fa038a0f3c03d0c7237143668e0d0fda37ec3f89195104a182c3f786e50dce355c0f4831d196e0f7490c88151716449c38b8e59226500f63f7856b232a18e426d8dc50dce38343dc839503ce0e643f887ed104a3fa412a86cd0fca182c37285c714ce355c0f4831d064206e499483a70b42168c01e80111cfa4bda6abcec51bf6449c47e89730d562ffc83b8ac910230d0457347b9904a37148ca87b90c721f942b586e50d9a1b9c40a881102ae171c53380e2902346544128dc50f7220542ed87ed0fe2182c3f786e50dce1b347068d4f1bf644ea3dcc8111aad18e68ca8dc5104a18e465d88110f723cfa31cc825232a1f941cb85bb0fde371436686e7102a0e642a891b31fd2469c40283c31fe218e2402c31f100a0c728d9c3e707ba0654a0b831f063a04141558017041d0e5e32d8396a357180c1cc513b9716449c72c857aa24f449c89d51958fde2d0c3f78dc50dce3fbe56f834715813b165808ae506822b1a305d1a91b8a1b343f78fef171a3834373944f0c162bec6e88a6725d206cc18e87ed074e00bc5c7460b8fde2b046e286e706822b7a26dc06b00ce182c26d438f9a9e053c1c78ec49fdf20948d587e5232a1fbc6e286e71fdd3dfe7bf8afaa35746cc2db91aaa36720943f887ef1b8a1b343f287ed0b823db40cf51ab904a1f9253bc0ed14ed46a63f78dc50dce456a8ccc7e5232b0e5418385812a0d461e2db8ebea2d72b6456e8d7f15c945a66e48adea193432458a515b95be2b0419a8b14a2ab02bc596513b95aa0b7c568513996860eac596513795ce2b649e48adc817b02f4042512795f60b7c1a08ab6a1df03ec01e50c995f60ca456f50a587664c3224dd49309361a7a84ec5bd0da6119486b852912c9247e57a912d15ed091612288bf123e0d52738c08b1ce1357636d8d5c8ebb14041408f2b0eb21d72848c31f193e05c426550358f960fa43e3502f95ce1c7c571502d88621a8a7fbd02f15a10e5e502839720193fc640a83db2b393fa6164935c9ed3228c4b38935183a3d4e17e85788143028455e4f47863a48b41904dcd8bfe37321acc3590d753d0e1ca8f17905e2052784c61515f13ba6647804b0b8e20d4757c1db02be08e413e8eae9d871f9c3f185bb107d3ade20893be9d5f076c8d5405980b2169a748c01b1d850e3e181838e9cab10bc036414f872a32ec3dc814f060d38f611d8b949c1b2094848449b893637be13c82d29b8f4bd400c80b72ae2551a6c8c0d901091d563aa8ff68917122c9b94d6b81720c1a4e2c3a706d627126abc7b907f134864148efc85ab0fcc1fc829f05a9347e36f8ee88a4b14940be80109a1f1f9c3f286e5107d32e63fe86c11f46514c89c47818efe1e040084cb782e605c41924cad8dae31763f187e70b8a20fa601c7871e852fce046808f07992f963fb8f6c97bf00fc3758c751dc6080c93c817b03ae0f3452382ad23661afa2f6c6d50dc2170411d863b0dce1fec3f694f114062a445b48b9116ae2e342f68b8a97872d845b28b5b043e2d72555cb91073e2e2a549c3a71dc5294e5a08af3161a2fcc55c4a3395f62d0c5c48be51581007629d801c942b17044b1858920e2036e06d80848e27186ca07453d8d3a1c5c8c781db140249840ee87e70fc6041404285bb0b6e168c11d840f10121c4c27a87b509aa458c047820f063a0e9c5c4823b171a4f0c29e8dcf137a5442500d261011605ec893439b8b6e024c363823b0fbe299c6e88bc324c202140ee86990b46103c265839b063a27c696c83f689974fcc0cd439b877e4c4c1e084cb097a4b943fc839b230d27763bc83b5103522be41b88ae93af1fcc268871493a346ec59c49a587ba4bf24ced2f30116) (ReplayFast.packedGroup 6 0xdee11d87e70d2a161c95487ef0fca0dec36c883f0722077418247ab87fe1bc21bdc23b04c6062c41886f086f3170c687418b816e17041ff80f98dce3082007c3ff0dce0fa405b876f001e211c5cc400f87d21dbc1ff86e7016e44a45a4800f18f62dfa007c3e9016e4b4415c83e90ede1fbc30a93d327761c7c3ba8773001e03e483b84df06f22f5c40e8ded139a0ec420e847b12be288c0c5864481f3185456383bd031a256432086451f86329c2f2847b0762288c1bd8dec801f185438f80f916020ef468d8943163616740078ca681f30f4c5eb881d13920e9ca638d1701f103ee1f482b9089e1de43bb876f0fde4eec9e983ff0dce37ec0258ac90f5644a45a58d1b23722c7488c88f50d5a07a47a38321063a03ec75c48f58c2a388476a8a131542297430a8ca711ea440443883b122522d2a47acea31a2e378c2ce816b23091eae30a89c91a2e38842ce8f5f0d5a329c0748b1d03d236ba2adc5b729bd0ffe1f480b70fde1d5c3d586eb04221fbc4d1893128360ffc2ad89e324a6176c3ff89c913963884739941b29e22f0c99e8de7175e0fae78383eb13291eae3f780b707d223d44988c7b0f550ffe3f7893128360ffa47ac0b710e717043f347ab93c6156e30a949687ff2eac3f7952b27561fbc5de8bb327a62ee42b58611247645c42228cdb136a25cc710897f1332509c3cc853b07fd0fae308844522e10fa605b87ef0daa479c2db85c30b82012c1f5803f0fc63a94a0d8757107e52a41f183e9047206ec0eb92a90ab60d9c1c283030b1a10448c491fd212e1a4a2adce9b03ae021418384dba552037c2c1806d17a2156c4c643e987d233d447443e398b20f8c77143eb816e479c2e1804b0b6e1b541f582cb0406136a32ac32b163d136e05b91e707d644a426d460b977a4eac70244db8b8216dc30592dd0b6e136c1958ac9210237dc565460ba0962be469f8afc89b72c745898df7163d0b2ea8582ca87d702dc8f385c3009616dc36a84db2a160faca9186bc87d71b541f544db840604aa0f2c237046a542c16681e489b34f8c40c40e3a13a333205bc0e3225208ec05b94c302550fae8b28c5904f20792095c12b1b550b16a348b3e825713646ad8b0c81cf171461140e384761fbc0738cad01c6039c3f7941b016e08ec3fb82c509b6182c09583eb1595182e59f8b29245239a226dcb47203a39a459843eb927e2adc7348ab882570fac20f812a87d70cf459e42c595e6412c753412b82560cf45a0412b819e157c6c2867101fb530c51240e381ce038c05b823b0daa1fdc09585bb0c4633049c8932301fa0f240088201054e4e849ed82ae82571fbca0d823b0fee20fc9f594f7204223d44e489cb1d4639cc7e48a8b0a761e64825893f067a406a073c0e304761b5409583ed07d60b140738239266e012c008862f21ad039e00b80b704761b540f2806701ce3be402594a91d3e00421f6c835191d0fae11d86d50fee4c8430542c581c602dc11d86d50c5a11b486b9391262e136a095c2c507d620d41f683e301c602dc11d86d50fee530c30591e71df251fc26d92a30022168c095818089b71fbc73b8c19283608ec3fb846d13521aec9ea875f0bb2176c92a881b28da27241d98ea328b22cda1f5cc8f0475038e3fb80e30476136c1f586550daa1eac6b985948f5702dc11d86d501c6136c1f58655209635cc26c901a8cab08ec36a93cf19a20234045878e89b7006c36a93311cb24a64360820309b50fae071823b0daa1fdc1f5845f0b8e479a1f5c6c10406182a071c23b0daa1fdc042945103fa302435e878f05424d9c04580e307d611940828edb0c150fae11d86d528a207f435e878f05420faa071c23b010a07f436a80e318520fae025823681c708ec36a808503fa1af43af94510fee195408282671db6165205bc23b0daa00fc8f380b70f56038c9d1947f2546171c24c845f1d4a0212071c0b701c61fbc11d803f0daa1f8c3d5883f0fee21cc2ec92f5178a006c990929d09fa23dc30540e3847600fc36a8e0d07d601a40718bc490e702dc05c8873178b2f140424873816e1eac11d86d5007e1fdc00d932118c20234305933125451eae11d91e70daa1f8c01f87f70fde19342e28659106a012c752808507d6367c2ec43eb8986383205bc23b23ce1b543f1803f0fee1fbc00c80b70c9a171432c88350b76367c2ec89a908de4a8a05bc23b10e60c1c05b8c7507d606ec01f87f70fde364c3d58b35166e2cc459d94a10ce237d26c9c23b007e2c7c58e8b171cee1d8c77c8d3f16251eae11d8873060e02dc63a80bf23ce1fbc01f941b0fee364c77c8e4d1272345c3d583b317b6447c9148d0d1c122e02726c9c914be2f6c9d592291b9e40e26c9c7ef2836171c60c8d9313921ffc5ed81490ec6298a6c9c7ef18321fdc7518fc912720ecca0f8a5f17b6184491485b10bbe15f4222841f1b262d82439c7ef047600fc36a87e3107e0faca0d87f706ce0c0c1f483df1dc6182c77c804b183208dc40081e91392270c75188d911c639dc4398b351652511c59b48739dc20c6408c8e4c8c17297c9d284a70c2a40e430544a796262e047f28b2a87d73b1411d91e70daa1f8c3f7803f0eae506c3fb830524f20c241b38c75017e02e40aa83a300da20d4439933707be0fac0258499094e3be42508a5f0c224eac0c088010022272425f89390a06))) (q (q (ReplayFast.packedGroup 6 0x35648d44dc9866a2c2a6acc0d716522cb43fd87950bb600b46e485b724a631c46ac87e69b932cbc5968b2b1a7e1d8c7d44d218366077a06bc56b01ae18ec8cc94a081af00b459780d714af1b4c9c240d781ae00b4597856b164e295c41a91b527de44f45988d2116761fb41ca8b3519d319c46744d21965e295c41a802d01ae44f4626856b236a4fbc59b8dd3165a1fcc5988b27166a5164662c67117ea33a44e58efa94af00b45978a570b7633146388b309a232cb43f9911f166933160168b2f14ae16ec8f38ad5164a2c9c6268b37083e29de547922c94af00b459780d7189a15ac52b91e70daa3ba44c68b2c94af02c459243af939646e41d740d7805a2bc406b86d51a41035e59780d71ae62c92446c8352419035e84c8af0805b00b4a4440b195aa0d1c55b402d805a02c42e080d70fcd058e36c8c20816300b40b186d901621f9a2abd25119c5058e59b8b33165e058c2db8e7682c7486401640d784c62cb2058c5c1165e16dc595861516663c1c916402d978252240588b2f0b8220c490180b1165e2b5406b8b33166252240168b0b198a2cac5e0803d167619bc593844f1b9225cc65e8b2d134610443f98a571669035e5e080b1165e52242e08556816352245e08cc5005a02c45938b2b0c2a1da452740b1998a2cac30a802d16162ccc59889ef14fa113c67580b11a2e38842ce906327d102c65998bc1007a2cec5988cc5165619bc69f87790c2a33ac227802d161627bc53e8a3912b63b547e18a4f1e4a44a45e68ad517de37246889042805b33145958b31178200f459d8b33291215ac33789ef14fa28e401691ed22521da45978ad5156e2c9c30a8043089e34fc67591a30ef2259c44689111bc6410c6f080b11daa4404653886910e20e9c0b1888502ba03b418f81170682459c08280a501ad02c668b8e210b2e167466b80b114ed00b66628b2b178200f459d8b3329122cc44f78a7d14722c9491085c10b862cbc5938615089e34fc6758779248a345c710859d005a335a922c9c923721854880919510e148865e0803d0fca20c49108b2d042e2f0466287e5106200f43f382f71d9328dc7648804a47b2bc419d8ad4a45b2cd43f98b2c998b331459652218a422b5290ed12902553316a4485b716622f0401e8b3b16661fcc59a93630e3e33149298411136a11142d386111e0d331638f866f0bb61ffc40c89c90c223884662917097832ccc5e091a8a4332cb490ac7f306f547f64b78c571a8947c68eb929aa383080c19251bb88da169a8d9c72d038a408a8d4cb3b23331fbc5964e2b8fda2cea328c5bd195e01248108e2b0da6119402c86511d2941ae10490ee97e3402483543af875e2fc48cac3b11da10ebe3b683af103546266e987fea2d7186c8f98640830b186c0c251558d9652fc77151498e8a254a89dc5b5235944c60ca8668a24f021c8c0496d88ca16e44b64c1998323f32083d0ef020e02f223dc47b0ae9443e1a3801d15c107c67fd81f09e8f1d8c96a44e78df2139a5efd2d117bd0e6e8da839a8157008c055438b8ff60e2a6abc7db20a10afe2ef82be8f5719c492b412f8f560202092c01b1aad03762ff9484810b0374042411f824a0212083c11f010903fe07f8084814b02940424019803204ba00bc017025d041600b810481e7005c083406596de2ca407980649da72b7c5ab9001158120960e8822f04621b8c02540d98fe61d0439c871701b23f4486b8f471da63bf441a8824a2070e5c5604ed395823db4a53944f29061ffc7698b7319da2dba769cf6d13923b4c49c831725d93d1e3f98741172a1d043f990d722061ce438b94a70ffe272c7398f4d1e8d440e7e886e10e821ce463f8ec2a1af3f443708c7b1fa2435c872c5c11e91435e3f98b890e721fcc864cb91171a427667e8b789fe32bec0d38b2c9fa31fcc06c8afb0fe61ce40d38f3e9e8f2e445c68b8921ca2d5a79fc7f516593b4e4e6895f0c822e22762c83522a93ae63fa8a6a942b379c42b8b3c8c03180450a469783aa06e206cc7f50e8a03647b180d90e8a1d0439c94990d2e389e2e0853d907e1f8a06cc7410fe61d143a187390e2e175434b910f0fc61a6c75c92d3106a0c1c05f80d90a7a565ca5387ff1392388449c8b69162a15dc3e98adf171a2e443b28e269d7317547d34ea7868e2d0a687c3f91a1e0fca752ce411b9e2bda6c5c5df1b153a7e74f80af16153a7e057947514cd36a65978afd174236a45618b6b1c820dcc4e488d106820cac8d08c7115c22c5c0dd8333178e459424c85c69b5f49146d745598f0e156274dc7dd19da26cc30c8c81225e1c4a73bccfd165539367688870824f049c0424e0da31e37d66c8830694cf299c5594ded8abe328a6d7c0110f0e027a69ac5b91a6936ae3eb85768adb1f4c3ff856d0d15364e28083f307e2054c13e806c9ab718ec9d24d0f853e4b920b0c29902c133d6043815e99b71fcc5c84c6198c22cda666cb910fde0522499c6150bbe24cc625893912b2272440e82991f86200c30b88f08063185449a8c4b1272328c4ac8ed51da60a640184cad8fee2cda630c7f71721306623589649813006c235836c978b4dbc3fe93a317892f4698783c30d8224045e2c31b25f12dfe1c983ee951705fc9b74a258da6038a4c6c7f307fd0dee11d87e70d2a098c4db837b0fee4cd489848f78e3622ca47ac7f70015) (ReplayFast.packedGroup 6 0x4142db823b0ff1320e419803f00d60e4416793f107f2074c265926123da278263fcacf15da0d1c5a8941b069a50144198341161231fc1c8923e98ff30ec9a68aed159e0d34a02834116120c7c18e941b068e2d4441987e30fca00fc6118a9b24fa39c41c2927918fb16dc40282f7263d30ee782902f066a2cea611d1ed24fd2a6e54d902f16760cd49488f5a96772b2438f8ac495372bb4567833525224d3252bc83725a60fcc1f88197059e01b20dbc385190e0efc669831d002e0d9415181b704e6340a00bca5702ee005a52bc0bb02ee00624f7c5b32375156627e843c856733ac3bb91e882cb107c3e98bfd1b12071c0e481c11fb221846cb84eb09ca15f424480cf008904a6365808081af1f746418d2e81631ddc61d402d82024aca002c02d000a1b4c9c2816523322cec06b80b10566374c3ff89cd12be27240168005156e2ca459789bf0b7a3aac59540b1a3322cec0028a9b156e00b436981651652035c53e8a3901622cbc4df85bd16564fbc24e8615128625643208ca705324a348128c7c8163194c002c02d01622adc09485bb23ce2b5400286c718fe3562002cb2705662cdc59881651652107c01680b1025216ec8f38ad5000a035c8a08b25151e35d47158b3482532c9c1598b3702522cba058cb2705662cdc0b28b2901ae00b459580b1165e1854712895b1272345c6a290e7083e11145988de91f3d02c60b28b29164e2a6c9f78b0b05662cdc06b802d0ab220d44138b2516763b0459886c7264202c22acd1a902ca2ca459393ef05662cdc06b802d1d8244f45984005965a1fcc59a8165165200145988a9b161600b436387d305662cdc06b87ef1676502c6b68e05223e104430883a70d3a383c8a18d432a0904a606b853b23322cec59687f3166a1c6c3b188b2800b00b40028b2f14ae05945948b27083e1a0c3388b350fa60acc06b8575127227248c48e2a800b2a6c585802d000a530c56a4005856618ec3388b350ce619d43e98a9b02ca2ca406b802d0d4e27bc53e8a39042e308c59385591656185400285770252256c4ab8d17194640ec84a8ca7053249ca094c1651652035c3e9863b005a0acc54d8671166a085c6118b270ab228e453e86a7165632ac3428411242e14b493d84450fda04a2002c6150fa624d46258d13194625640024cab8c2a1f4c2ba89351896344c4ac9025000b40ec653816b053219040028c7d831a23ca2acc6d30b7a119487080490ab1308e1598b3702ca2ca406b841f0a7615d449d891720022ada54dca9b18460594594802d0da62c9c3638b31083e0acc59b80d70fa635d48d44c2382ca2ca40168a9b0da62c9c3638b31083e0acc59b80d70aea24ec5fa94591d8238aa54dc7e3184652f45958a9b0566059459480d7105220d459d8b2f2076250c640849d2311308e54d82b3005a308c02cc5bd2042119441a805923ce0122611cc2316622a6c59382b3166e059459480d7236a30dc59789511675308e54d8c23186e2cea611cc230baa52da611ca9b18fe2cbc1598b37005a3d34593853b02ca2ca455b83d3061e035c4f78a7d15aa010ca5b82ef1d220db422284871226245c640895d23a2200c3ff864703124ab254dc2b3061e29ac688451d893a2562159cab70566147459242b3805a00fc54d416582ca2bc455b82b3067a2c922abc5c118450ace0b2802d05661b1c5238b2f0aae31ec59594cf101b37a49a345578a3a2cdc01682b30d8e291c5978ab702ca035c56a80490aae2c9c40680430a7631ec5958cb9242e08244ad8fbd1d5a426a2abc6c70b8610dc25784b308c6155a523c5c118f920360b294ce8a3b00b4165c6cd18550ace0b2802d05661b548f389c10b6e012c1658203299d0ace55b816519ce2bc2125c69f12a607740ea860082cb00b44e08b27007e2cdc1598b2f0a762adc1258b0b01ae147456a86d523ce16dc59592170c2a256c68b81651ebd147655b824b1b91095690b881704a90ace016824b0b8245048f38c248497035c016803f166e092c20882b30b061f946388b310a3a0c144068b3b1aea19c4916451d84960acc2c187e7148e0a0428e4a4784960acc2c187e701be01b427f851d84222cb2159c02d1382012c55b824b007e035c183830904fe0acc2e085b70c1a147436a8c8f1dc631641f18a468a3b2c9c59b8b2f0a7609fc2088ad503c2400421c891725a625748878b2485670c24183827f1382479c63881e10036183428e843c849700b401f8b37061e29f451c8ab7049617042db8b2f16560acc306858d010a202c1018ad519560c7c8b3815d0c2a32846538299068e23ca405c31d064205ec8b3460d841229da159c581060e0c2413f92a91659092e55b802d13822c9c01f8b3701ae1a9c53e8a3923ce1f946388ad50b0e162c4058b3b1ba61ffc4e589cd190239cc4af860d010a082418e8321074e05ec082859103722cbc6f28185056609520dcc9a324561fe40e9824b0371183601687e50b0e1f9c4058a11156e479c56a8a3b0d6e103c2e984f30c1a47b46acc347164928ee3f287e7007e0c74190817b22ce11ac7c491710d86192451d4a77863a0c840bd810481af356406b8b290b8200b43f386c71662308c59b91e715aa47b459285db0b0e104453b4d119a222cda6acc02d1ab22cdc28a94cf005a356459b86cd18562c9428a9321247939de2e18f8a9ab3)) (q (ReplayFast.packedGroup 6 0x32847cb912f1c99064675189390d1615e4099c0c5235d015631d800529ba276c0d38af915a229d451889c91386273c7518d1711c62174897844b03ce4b7c49e83ab057646543b583d910e22f3465b8133250e227445d835d06be064402a81ac889729d451889e7228247b42e28af715662bd42af8f770bce46cc225928d2735141e36a8cd083cf069c57941e5807e080c0f241aba3da30ac75f91290d9a16dc0d581e715c210565728ae71aa62b720d5d3bb0355079e8f68c2b1d7e16dc3668dfb0ed20c4c0f38a5d1542284c5d68b5f17362b245c08615089e468c4b389c30d1a38cc40081bb1a0a2c0a0f3c9ad18561b3475f85b7106647b473891290ed21e5420a8ac7274e079c40e83a7063a201410781b31a06002c5c644159bf60c4c3db84150b262be405783bb000a259c1df8c1f20320c7220ac76f089e385469f8d09083a10545618973008625fc4bd87030a0e12dc5f085408f6f1dbc3db49ad86262c6458e8a19135a170475f49ad90663e544d6912915a526b658d8b1718fa2c6c3b489ad161d31f64b983eb1aa62c4a4d6cb170ce228d453c8cbd1902181c3458de30ffe2c4c9f184150bca26b42b3876f1f55308e4b983ea96b718448b84607997a320434587ff0822181a50ccc230dce28644238b170fce16dc5ad8b1294332864611ca2116192d6e58d8b3b9aa62c7250cc3e916290c4e3fd8313280a286459d8b5b184631f437292ce98471fec18994051d82308a1d8c3b11e452a7e3158a9e852f1ab414b86a896771fec63f940506270c4c9fd834b167531fe3fd931f01f703ec63f8ec114321fec11d855b00b932ae0578efa953708444d140fb9d563e2c2c884790ff62a6c38f8cab1ab24c6407d931e99573aac3fd818b263d2a6e7558a191d1e3b0450c8831277635b2189cf8b1d8237ec3fd8313280a101454d8cab19ce34445ad8d290b6e170463f8d59089e3e240028f5b269a0efc18f831d01d207a48c6859c9eb72cec655832b19cd34a63fd8313280a3afc50c4d118ff60c4ca028a9b0ed22862655ca9b0ff60c4ca028a1919561da45ad4cab94321fec1899405106634444a38bfb0fc628643fd8313280a2a6c7c5918718fe113c7608dfb0e2e1b9c356902f03d207bc9a68cab0639344659d8f8b14321fec18994051536461c63f844f080a34447af934c9a231fec18994051536101450c88331f161c5c74787e519560c7c2db80e920f631fa54dc7fb062650147608a9a9877099c43b44058ff60c4ca028ec115361fec1899405080a3d6c6ac44058ff60c4ca028a190c2a461c63f431396760c4c61d8d5916b61f744dc8bfb13663204202871f20de344440e951721c134467c583130ff630ec6ac8b5b0fba26e45fd840512ea26ec4af871f20de2a847608dfb1ff626cc64087db07a634a450c87170c364c7c68880810bca062488386470a5a43a43af87cb05a20172874cffb10360ce4479506f9f163b046fd80b0880b0c4c61d8d5916b62e943938a990fba26e45fd89b312fe32047c58ec11bf634a48cc80b127762ffc4ca8f07005e0a54224916f0846441c83743138fba11e461d8d5907a63e2c7608dfb1a5246644d989b9137632c46408bfb12be3fec64590e9174a2a643938f0717fe00bc4ca861b052a45bc4299107121e23cc202831311f943a661d8d591f16322c64084791a52466450c87950e3e1cd455090e923e62fc42f2813d100543a64ba8c8b21d2186c5f888710bca24a497050e99daa44543225031906e0b448184c3b9d5643a461d50318aa640c261dca1905a21fec59d88370fb63b0438b834507e2339c969855118753e2e7608f8a987730ec3e850e9874e28643fd88370fb63b0438b881b0ebe30ec9334efb8fee0012760c7fb21d2501476091bb1ab21fec8748efb280946ee3fd8a1921d250147c4803f19cd43a63fd90e923764d328f2c7cb0a9200428ddc3391675466639987251749462678c831ca21f18a43158010a20b1b4410186bea1d343a450c87fb20be0172874c75f21d114de3c185369d833b040024d6d9ada2062880c20325561b3c7718c7502f60044348829f2232500c24a87caa1d31fec40d83a71dc60172870c71f0e6629745508a1308862cd284cc62f0c5a00427d4c7c91e761e4a7c4cf8922093e2e5d1871f17593e2650c87fb1f1231fc98f855b016d3e2631d8d6d0ff64c7c1f48a1906a244a40cf4f5b9df61fec54d87fb143217048cb805c9e0b08ec01f87f7016e37260578004805720dc348802b1b913bee6268a189d831fdc98f4eab8ff60172715c8370c5218ac6e4c69100220b243e448dd839e23726accd59172d35b62c88615271a356638f8b9a9a231c7c39a8aa117e22eb2641c61f23c931fe5c0871f16f906de0db87f898fb2dc438f8b6c96b72d7c38f8b5a9877020498f4c238ad62a6e11d931e80bb31fc8178b3b068e4fec61d934d18fe2cec817834119ce0d34a02941b0e2e32ac54d806b072201746414a9b98fe40bc59d834d280a506c1a08c3b269a20cc3f18f9519ce1c5c655831d1d7e308c54d927d1ce20e1463e8dd099cf43a457f4cab87820f0c00883bf10663e546558ebe98ff30ec9a6941b0e2e2bb45678341068e0d345848b51280a00fc41987e518fe4c4c1e183bf1957320c655830506124fc46e883db0a8e16042c193ff0a0532ae0f0927d0642) (ReplayFast.packedGroup 6 0x1f9a307c6c7181116963af94f108d63e7a28ac1c3049e08ec363947f144a1fbca0587f7000a302428a86b3277e383c8a1875b0ffe176426b89cb1386273408c93d51ce6238c4af860f0c923a7c748936b25fe0a1c2d28b1d1b5a2c3a2d2c3b31e4a3b84812911f06ea0ddc8c2451584761b1c0e18c09049e51fc51287ef28161fdc00284111ac2176405c860f0b4a1454324cb1720722f6a2d2c00510060d9c18394568a2b093c11d8a250fee00144e489cb139a24e47568e731306257c28a85a48c1f2ba45658259866a2c7a0e1c24f047628943f787f70666070c07d83c9082227244e589cd12723ab4739898312be192428a8ae915962dcca6e83470afa09645a680bf0c1d03ee12781470b6e1fdc1e489cd12be272c4c18e7313923ab449c8ea3000a16ec00481c30ff616f407d87910d8e51fc00486c70fee1acca058e0f1a86450c12c85d91f7a372c76d92a51b01096600486c704b23b0a3c8c2ed0ff60c4c43d8f8d0b4a02840c28791245251b23c8c41f16be1d8c14440fb8fee00243fd8ae915962dcc5b094dd176a0d1c5a682590536450c35980fb174e1ade20f8a4a8d671b1c34e46498fee00143fd84110b4a2ba45658b7329ba0d1c2be8b4d017e0964307d357060d169617685a51b5a29044fb8b53157606143b185750afa1f4c2b180cd0e0a4094897823f1e0516965738fb529c114563fd87170e36506c5738fb516be2b24363804321361a721e4c5b70fee00142dd87fb0b7a200c3ff83670e2e1fcc94b945728360964183839b1dbe1a720a3c24f1722145472d8147171e256c1e445158b7a2d5c5c881c313962734739895f0792523c5c74147972216f45ab8adf038614ec56080431d5a122420885bb0ff616dc5558a4d15220c3c12787ff1cb61c5c5c783c90d3a25743638e73068e2e347cc8b430eca322c0a38ced015e206c30d88f2879702fc70943c9849e16f456081c305da2b7c5c88a03149a2d5c29d8e250c320f2480089131d5a32044cc8f990e263cfa1e4c1c3049e16ec2de8ac117222d5c00e8b430ff616dc5558adf0822051c1a08afa828f093c1cd869d0fea1c5c3ff80050386093c2db85bb0b7a27244e589cd12723ab44af82ed16d2323456080af079215842b18adf16ae472481283471722293429d8b43225e3b4c323839b10e22f34208841b03121a8434e8d97108a06ec38b82b706ea051a1e4c5bb0b6e093c00289c912722da405785770aea02fc20883071f4e0e6c1e541c38b762e7444585bb0792070c81c43c98b76070c1e443cb8d3a0e4c3a243c98b762e742db824f0ffe272c7398ae10f360ac442b8b4513923a8c3fd85bd1f922e242dd85b700121fdc3638da9231e2f4492c8259063e07748a1810101fe1a74265842f16fe183a12cc259078b023416dc1012701096600484cb04b20abe9898e1f002109663fb808f0c5a11b42d8927925ca096499f85230bb202e47b08dca84b31fdc1b58b7f0d8e502ca4a424f8b6e16ec3fd82af02920964531876305b6093c66587f7000a294454a80090b2244bc88f8e05074e0edc18f8e1f02020044282884c85b7332c3fb800517b633fa12cc5bb0b6e0962157c5b70b76332c00485150b7a32ac092cccb0fee001400485db0daa530c67f82af0fe60fa40928d331f6e0b6c3af8bda85b71fcc1f489410daa34cc008909921463964537936b044a17643e5874b08ad0abe3fd8ccb0fee001400494c319fe0ecc0a48259223e298a12cc7f3199502de3f980b6849f177c2dd85b7199600242de8d3b2986093c01f8b7304b24e2c39487f314c60ef44cb8dac84b3177c2db85bb199600242de803f16e639ec2ed87fb0fe61b1ca3f8a63281648a438d85d91dda02e4709424f9956332a126cd91017909263b189d8842b0e54687830484170c240ee8c99060d000e06a80031cad06e61538ecb0f95024669688351561005e00b8d2d104e20d42dd87e715621b547909213067a14e2020cbbd23ba2ee200bc5bb0fca16ec4a4804b002e3a542d686290c5619249998011232649943f380410de2082c70f86ef0d8501060ff8aaf053e08bc0eb81cf00da10b407f40178b761f9c41385bb1292012c12693330b16268c2c38c152456005c0208a9f01221bc44f7846b0d6e00441248085078a06e2048d45502de07fc0fd94668083268c2fe84d10b76252460a801724564504025926b011a022c1e582490de211c412c81d700360854117936d0f2201040488714849348ac413846b0d6e021412481b8849b209c2dd9141229a102403585fd09ee13fc8c98a9b010a24f430886290c56169423880111f661b5435986b705b6093c1268c6d055d093e1e4824f0ff124f62dd89492282305480f91a6913b1fd45c7485d843e2e323dbc06d2456198c27b85868ddf0ab4a6a45418e524a3a225c19500210f666408cbd251e512459f4207a86e2dc2096c12d15660cd457741ad997206b4047808b040e4f64a2084091f7906b67d78cb882672bfc5828729035a1bbc0998fdf228202ba099caff0e5229d451889e707b22c1c3ee80af136616cc2dc8cbd18962bdc57a8ab31b12445c09991f687b316dc2dd8ea515f906b64e48cb1035a1f7458385bb015d06b656890f7015e45045584055a9ba0014a4389db0e52069c4f38a3114ea2be40578055065a1bbc40089fd23da0ddc57b85e7222e)))) (q (q (q (ReplayFast.packedGroup 6 0x1b7c2e9842b0d3a1b7c40487e28ba71b7c3aa81d51a3e0e746fa45a59cea27822b3c3c30b4a459c2b345a58642498473a81b30b860c141ef87e48acf04149d445358eb2254a28ac7f31ed9136e3a1874525a637d221fc835015d0f662e28162879320d477e43bb81da03ac5e7431790520e541f883f9033705cc90d819a837f49ec99d845f2626387c18e831f20d600420a4c5c322f903f606788fa81f703f405a8149177902d607e80b52096509407e80b5176a53c43af81bf29ba4d1c0078b90816b02ac05a80fd01f62c7c565929f036f0cd457440b581fa03ec05a80ab037e001489a8d73204d02d607e8bb5016a003c49e40b5a03a02d491480fd29e219449bb841f15962ed433887fb283602ac3af8ae900861a2c4b789191e1a121207dc0b50ff653c405587e7036e506c18b83bb0b7a530c21f80fa877702aca78875f0d7603f4a78860d016a4f945c181b70ff6506c18b8bb5203a19c405587e70fc648a42228e49173a20d42e29377009611bc20f808f27ce275405f8d84862f03f45da901d0ce202ac91494f10ebe006c35d8e5908be141c9f2937713aa095605f88fa836f02ac05a87fb29e21d7c7cf925903ba06dc12a84090d3a350c92e8307037e0e8a12ac0ab0ff606dc76187e70fc620fc2e286590c9a53c43af8f9f231e502c237831704aa0c7a18bc1bf17e5095605d85d9127906dea78875f015614cc8c787e70fc602d407e8d73207206dc12a830707be0c7c07f90ef013e171a12ad55d063e0e9c5e88ca7170506dea78875f1f3e169422f85c6816b1fec07e94f101561d7c12a901b148e0c5c5c193a5077606dc68b83c9163e18347b180b51f3e49644a981dd088a1a6c8a1859d0b1a03a40428469270102d607e83bb29e20c5c05582552036291c0db8d1707922c7c30689c100961f8c1f18ae91d461f9c3fd8bb50eae506c80e89d510f6021405a839109b61fe21e4c0fd15962e0c9d294f101561d7c7868f5e836f02ac12a901b01fa291c18b93a5036e06fc52f41b781fa1fec05594f104aa406c5238317274a20741d39039077627049bb895b1f86272402587e3176a1dcc3ba8aa5142e2984187831f07c618340418e1f036e40749d4844322ce057447941b79ec653c4055875f1f3e502c92c89530a4a07748a185d9036d0eee07e80ab04aa406c5239039176a2a9450b8a6120960eec4e48867239231821ddc0fd015653c45658bb504aa406c523831717064e94825832b163e1d7c7518d17077611142ce80e91722334ca6e9347001d0eee07e8bb529e202ac3af86bf1f3e080c80e83bb15d10c5e0558c7a84ab0f4c3fd80ab1c4e02ac3f340fd8ec653c405580fd1736095418b83c915ce479c2e285bb1dd20ffc49e43c981561d8c07e8b9b1ae6406c1a3893e862f1d8c07e8b9b127e412c5c787f7067a406c18b83ff10210c5e41a8efd292109563b180fd173602ac43941bf8fee24f207ec763037e412c49f94f101fa1d8c49f81bf1022412a0dfc93f037e406c3b194f101561d7c18b825515ce2e3c1ff8e6b1f3e076c204912718190c5e05587e70c761d8c0a48bb90b7a170c5c092291a1a09644ad8959127232044aa8eb71b9d096630a92170c821e5c18b89c91b9d095610b80ab127e1f9c3b1814917722a845098a5d0ed61db49bb804304aa244c48b8ead1902266415b895d21aa18545c78b8118f6096215bc2b70e62379212cd3770c761d8c0a48bb9245234342e387f712a20f2428a941e84ab1d8c7da9377015653c43af8f0d090d06fe0a4863b07a620fc05587e282931fbc49e411b997a312c6e1868e815702ac3f78b8f01561fbc7dc40c1a12208541e184ca815753c4363893d203a0954a7f941b0daa222c3b18acb16c22ba40558b8301820eec5258b05083e2dcc2db85d304b1030612a876301562e0ca7886c7127a53fc3ab8211283625bc5fa8919139603043ff85db24a60522060c93d04aa1d8c0558b8329e21b54574888b16c22b2c02186c7203a1d5c54d86231d2a48a42229048815709543b1893d015632b205ac3bb24ee2c140dd8d02815709543b18acb11162d842c894f10daa2ba4021893d154a285c53087730eea1b1c80e94ff0ce2506c3ab835129ba02ac54d9039274a096c93b8de3037e071494989c9194e472452f8c791f2e14d4074856701820bac08d80b484b725bc5fa895f1396329c7e18442815716443b18aa514c219c491493e5083e3614525913312de2fd41748c571232272c60b8de110020cb40554255a9e21b1c49e901d28361d5c44586d5176a2ee43b6876b04aa2e6c54d922915921fdc0028b5f083e2b9c5508a1314ba010c0c88b810b76188c74a8445090a244c8a083d88323107c7bb855f0bce17a412d89c91d4606448d98d9684b7445c87f88711f2e3b4212acbb5127a1dac3b694f10d8e2ee436a8ae711162d7c5508a1314ba1d5c108941b0d4e18ec7da82550bb6298c9298b810b0e18543ef893f2842406c4e7880106ce096c4ae8e731bca329c158937084b7191486a818304b60b524e7c9cb139a39cc4af8de5056e435212acbb50eda2b9c5508a5d0ffe2734640895f127e38940c28254927b2e443b18b8e91171b4ca78487b8ce21a341dd81bb060a412a2e9c7ef0eae1e441ff87e70fca084441f85871b3217dca00808529e2161c3f385d3280e28ea3c8c5c11536) (ReplayFast.packedGroup 6 0x3ec4148837095370fc49b2943c9517299450d8bce94df1b749334a178dba46da11ec26b260a08f20ded3a3151506be1ad836102ce40120a7c1af142e29bc0a781af0b8206f46408b4d1c821ca45a38f49034d29be0d78621029d28ee4188e8e942f47b40a748a18b82058a0d7c1bd035e22845a28a13906641647478ae0914306bc6408e410e2e228436c8fc1035e228464083731006176c7208717029e06f446782df060202fc50986d918f626dc177858d0872285c558812b16820b5c30a8f071691285e36c88330bf20b440294a13835e22840de89db0fe6458c5a549dba2c62d0a450cc8106e6200c2ed8e4109d61c5c79481af0f2a053c0de895d119e0b7c18986f911422d1c5c58a0b1066262c1358301017e163410887e29143320472083130df20dcc40184eb1e5206bc0a781bd12ba3ad432a8a03168621b44288833117e221c45081bb038e285c56f48a18ad62394467837305be0c0400183411d1e2b7a32acc811c8207e63f98312835f32041b981af0d0636c466d9444835f32041b988031c8213ac38b814f0ad6257446782df035e281c5cb8b9d21be014c3709410835f06bc32a81f88fd703ec5ed4655829e0d44177865517222ebca6e86e118f64e943f9939c8cab0dcc640814f1e3e19548788b8c8cab014c3708c7b21921fcc67e8b8083f332041b98654835f32041b981f9035e19567118b8a835f0d4417786c7035e2b2ca6e93210ca906be0a78373119e320472087170d8e1a7c0dd8c7305be0c0401189b710061794275856b12ba239478f90df2216214445c888700060d0419581af29a64c8457341af8d8e1acc2188fa3035e1e7e3f98b14835f080c0d741f995860d041958ae129862c5a0a7cc8106e621740a781f90f3e1fac8f789db11422e724edd163172d1fae42e8c810d0607e41b987fb209d1e7e0fc814f10ba32041b987fb16d61e7c341904e8f3f32041b9823b16da44f441991a483f3053c42e823b106a07e43cf913d16d91e7e0fc814f19020bbc3418db116e630ec55e834115b507e60a7885d047632043cf8db1106a1f8c36686d503f11e7e0a7883510ba08ec467913d05de1e7c36686d513b51e7e41a913d06e60b7c3f58ac50b8a0cac8d0834100962c640dd916515c5053e42e81bd19021fec1778351029e08ec6408373189a2d3478f879e90bb06f45a18c811426217441a8ac10682323c56f485d837a320442e8b8b1686284c41a8a1995820d0477e8ade94271feca538e4e90bb2e340de8c8106e60b7c10f866f11fa513c5a18b691722217456f9197049e393a42ec8cf197a071c2b88300837b32045eb81bd0d060c4c19e85eb8fe62b02173cc811aee23941d593f702722f5c27580530c7617aa0dec3d305de2ac46408d7717ae2174173833d0f2a23941d593f7027213ac8bf82df1fda25741b9923314522af456289df1e9226246cb90810e6e090c0de86ff1bbe2302173c33d07a632048f78a1305ce2b0c4188efc94270f4c1778ab090bb32046bb88e507564fdc09c8bd709d645fc16f8fed12ba233c1b9885d004602a443688691b2e22fc4428893067a03542b7811d00f6245447e49fd80f6047242ec30106760cf401281a3159621b45ec885c92bb2574540833d14d925764ae8a8912aa2aa44fe8a12942f465c37382d10b86460a509cc81154a0dcc78f813b152127f641991ed1d1e014a4fbc32b14d927663f98a90938b1ca443d497b889e1dbc4bd495d952225545548a6d0ad608ec1a0832b14e2530c53c4955868a29b211ec6870479252e3f983e8927f012c79945858b0a15fc105493d8d8a0202445c6d1010121ee3ee8c3d0f451d6e34e8e0f0eb521ce33a82e91145217645581cc902309fc0aa806c90135484305c7f301f50e761ce81bf0da631721d6d5210759159e0f49174873b08ec1ce8b9089231ccc5e589f4873b0e3411d839c837f4e1c1c681bf0da608ec10a94b2873b2e2c42e8b94842b20a418b8395042a0c14265808b25c906fe1c68e29073a06fc11d84910ace0c742d2831e89233db43fa954a837f38a41ce838d037d1236989836a837f1f9c61b8e290c161d7c35d86bd088a12342488e75037e27543f980bf1eda529c3fa881d000a27141d98d151625182e28a8818873b03ec1c68c37073a1f8c024888b0fee001427d861117b64f8c306836b13aa278498983df01720c84231830524fa30cc14d85d889f703ec40c44db874e0daa1cec23b10e50e3636f864d09b63d341c6839d0b5221ca1cec64d1e9a0e3426d893c871b1b7c1c6864d231e3d341ce84db01f608ec3fb888d18e2001427d836d088a12349df93190c1620244088e491295204658b8ae1066a2b0a404cbdb162513ee36f925903ba21ec5f381bf09f61d6a1c6c64d1012136c024864d10220e3449ec88d111703ec6c748118c9a204441a84db1e9a21ce7b6949690231b7c3f1480984761fdc408800489b7193440486df231e136c7e8869f0d3a077443944db8dbe463c638888b06da117c24684db17cd222e36f925903ba35cc638887b17ce06fc24892510f0e3e7a43dc6df231e21ce21a842b25a637d4036480990121932433c7f51b912046057843f241920263fa80050dbe10fc3f14755834e2bea1c6c6df0719193636f839d18b9174e21a84b2873b1fc41ce8005015e1b7c74b439d8dbe1d5468f839d060a)) (q (ReplayFast.packedGroup 6 0x44f44198a8086870d0c10b847d0d0e214436486c11ea21d7c348878508e622045468aa91aba220a443d42f03bd220e4418a910fee29f440d8e69074e355c5408a5714e9220e69f8a94910304046328a9090a31b240738f9f152a37a40718a8c8d0f06ec55286c90132025436086bb03d21d7c11183499342234a1a1c47d0376085c23183430d0e0e3455487dd137222d41a4468786861b244ec8437213e383c7d0884b21a22aa21a4c099012a088c19b834903d229e43438a8086871194546845f0d9211f410b83431552039c0848a95029237a435e8fbb03661a6c245943103bd0d0e23e8d5d08be0d0c53a81dd03aa01b46c88349060e0e4c540447d90a211f453a48518612212c55489d910a2220401f8aa491031e5407d88d290a329b405f884b1552013c039805100e2013403789d9230a025404b8999132e22446408117066a0d1c074830514f22a0418f8367072a0f7c556913d1b8245da427cf650fb9212e1a68a6c8dff026404d89c485db2a54ab382ed0c2a093c5464687a6260c7232ac1c70132025411146018e72134486545eb8e1a1af2268c77d0fe61c5427884d11fcd15be54285c12105149e3fa8a7c89d704049854371903620640b68371149a2a445e643718c3a2de21b0c28b05790b9e9e99428847b200460d856d06ee0dd4439956083f319bc9af41d1a3f219020e6c1950cba1e04a0b41af80da48ac6594167904e1f8a0a1c69d0d3e10e40e881d90c0201b209cc7f3031502ee01f883f191d000e00180bb00f70d1419f8ab8800732040a780bb1c820dcc40184eb000609ac012823d12ba239416f8a65169e0eac8bf93f7034604e443688511b2e26244a7814311fa3f6403d821705cd050e13586870dfe1cda03dc003190239041358373100613ac4ae802510da22fc43488a910a2226447282df039a3704abc80b3023a01ec0b38370817708f40a788ab02860b7405d814f00a632047208717000606ec445869f0ca9050e640814f0ff602ec72080030e2e06ec5c98b9f035e47bc5ba814315d60b4411c804b20f2455ca02414385de085c05740bb829e07e456683410175035633b897a8177053c0fc8acd028602ec3fd82ef06a22bac1b0883701a907e60a180bb0ff60d441a1883705de556406a8ff68287050c001814f03f102ee001814f0176050c0fccb93035f24f4445959f1751050e0a78c811c820b7449e81f88177152c0468837000606ec0a78c8106e60d440a18e4110061c5c2ed8f3b0f8e0b3c3bf85290a46149c18988af035e1a94036842f086a3d0416e85d91b0202ec2d842dd868a2b020a1c54b106e000c0dd814f0ff60bbc1a88acd02860d041958aeb16420b4411c82310fa2012c1018a9b06362e4c69a82dc8287053c0a1800286c30cac590414383760d8457581c71752050c0d7c54b106e06bc79d86a5059e10e491588af00d90d8641b82d104723cf40258909172506be3a68759245622ba0a1c62517250356168931307ee2a6c0ca90310022012c88c40ad8a963cec3e78f3d1dba45b2001c8cf05be0dcc1808023047a25744728c811c82200c275814300061a0c05680d510a2262c44c88fd0dfe06ba06ac8cf05be0dcc6408e4101aa468439382618bd62b2206ac8cf05be0dcc18088e519023904130836101523fb40b38803028603541a28fa481ab233c16f8373060223946408e4104c20d840548fed1006050c0a78b7507660eac2b780d511062384828834e8adf22f46408e410e2e000c0a78727176e43d416f88e51fda0eac5a783b316420ed44678373060209841b080a90232059c05680bf12ba0d040258aeb142e1b7438481d10d3a44645d8843111fa19ec33c8a8b017a14148778010815b000c46782df06e60c0464088030286390445e823d029e2574472856f015a212c39382611fda0d840b3811d112e221406a834522b1212e056856f0d06050c2ed84eb0e2e02fc01188511316221c37c80d5068a0cac19e834116ea2c845a78aeb05a21b742c68589086210e421b804b22aa446411c8fa903b2074441b806d1726173409380ff0179000e46782df06e60c04640880302863904011814f0626000c2b780ad109603541a291568d633884358484b99020dcc4018e4109d6257447282df1102221c449885104c23fb41b083b70239000e46782df06e60c046408803028639042758023029e257447e8003068a030c5328ba9235e4de2001c2df11fa320472083130df2233c1b983011006050c27588bd004608f40a7895d11ca0bbc0018ba914aa262c1a194e504c23fb47fb870906c22e8c054867b0cf2212c4278899117e2452001cc8106e6200c0a18e4109d6008c4ae88e505be3ad44b8885110da226444388bf000627f4abc48bd847a053c455cbbb068a2b2a11ec23d06a20bbc3fd8c81029e1e548ce8b92847b32043ca8e410e52437c1b98f1f100623945b680c7047a04e47d88ad1034647ac45e423d804a3204720872906e6200c27590df1e3e257447282df10a221b411e8899115622fc47e81cd15a202cc0d1957e93fb320469783731006390447282df0ade032c47e811d02ce27f25b6cc8106e6200c72084eb21be3c7c4ae88e5119e0b7c18083450046050c428886d1132221c45f80030ade032c47e89fd122b0ed41db891528b527f68bf93f713fa24521b8c37122fd2b461b982df06ba) (ReplayFast.packedGroup 6 0xc54522826314990c562c8920a85db28b41a08a2881031a9c3ed8081149903c60268d13202603c46f6881d05320c548a342a18b2e2de2094ca3316d1026e7848afc81332e4401e8b92812f2d0c58a833115810256002807397b61362038c951161d01be7278373139223448d040518d421024606404f8bce3de2026c04f009a0144037807100e6025c538812915520a84511911d155a2a4411d85270b82025454286eb17aa11f41764095952204a455482a10476149c4d184110b820264546806f00e2013c039804d00a2288c04b8a71012a026c2278481122632f47a487e722ee19bc031452782522aa41508a9104760264546809714e22a5430a956712b63ab49688e0688fb04a46108aa8813302640948aa9012e29c4293847d0dff03842b7c5b70a4111f6150812908fa2aa2293c52702522aa40378071009e01cc02680510542288c04b8a71104e20c42dd8aad154a3d2410f91768a4f04a455482a118ee11f204cc129155201bc038804f00e6013402882a11446025c538911d155a02642dd83c9232e0bb68bb821f1549026688e8aad012e29c40948aa9013244a45524099952a04a4554806f00e2013c039804d00a20a84511809714e2026410f876515323d347a48a8505da266c86c42a1812e29c40948aa90ffa2a341508a75007e2a942b78a950c2a329c1d38ee31c0a29e455083b30a4d15be0948aa9012e29c41508a75007e2a9436a87e70ffa1bfc556809900e601c40378051009a026c02785c50b823ba48bb87290ade267c3d142a1812e29c40948aa90daa27dc53c91e70406323c44188350b8a20c40258c5905424bca441c09714e227dc53c87fd151a2a54440ca93194d1ff60948aa9012e29c43fe8a950b76479a3fec6ff155a025c538812915521b5431d87fd1502530c63d8a791512177c44082ed0b7a25645368a851902373c38b9129154a254454c9181065629d2440c1291552025c8f38a708ffb1bfc1e9863b02522aa404b8a7114da02ec19e8a748dff025c538812915521b5461b8a81298629e41988a6c85430a8428346bd936632044008d83103519563a483991b99120e2da949a8693152c79e86628277080c77186d7154d04a62418f830692025c538813b154a1bfc54c81db060a4b4c37f8a990fb6025c5388099013621ec548871b02523d14550413b82760d264aa8a748277025c538834914da0ce453c8655155a1f6c039807100de0144026804f1522222c94f91770fba26cc1de813a8cab0b446a78395105a474c1fc83c326390d261a48099013629b41a2834b14ea2a0432a86bd0ffa2a923a9c7531e85214638d8f1c8ffb37c43d046bd8caa025c53886bd155a1ff43ee8405906e0b444d98c81103620641d38c9d14ae0fc40ca83670f022004202884b8dba337a3fec837012e29c435e8aad05a219543ee89b31902206c1d38a5707e215441b393750f99195604b8a710caa2a943af801f150a0254039807100de0144026809b009e1f744dc89171ff2121c2088445220a288c703876f154245cc8bb841f151216cc6a480888d7b20dc1688343072a075c1fc8687940a065c65d8f428cab34dc3af809714e2025404d8765153a080c3618cd1088a1b5c854448395020d2c536434994f20ce45364097812e0d221a1c3950609025e7c18343012e120c552806f00e2013c039804d00a2288c548823b043e26dc54c44838caa2a3404b8aa500de01c40278073009a01441a18a23150a120c67e8a94890701bc038804f00e601340288a23089e025404d876511a626645488ead0476268c20884828cab19547568097154a01bc038804f00e6013402883431446025404d8765043e2a647a68a851032121c3088a91088a45c411d4655812e2a940378071009e01cc02680510686288c04c809b1332283204bc68715020d0c2d280970ffa381a04bc06f00e2013c039804d00a21a1c540809714ea244c48d8003116e29f41948a7922c60efc18e917703d219522d2c6e51855025e1a186871502169453c809722c61af204bc09701361b942d48e1d23c22a545368a8d0b86185411d944f17b91af60378071009e01cc02680510686288c8bb866f0b4a29e40f7868715022a143fe86bc8b4b1a1c54088330ff601bc038804f00e60134028834314461f8c8b186e522ee2a1433785a5077e1ff45468dbd0d7a113c48881e91a260c840748a910b3a184417b47fda30e11f22d2c06f00e2013c039804d00a20d0c511916322ee19bc41987e30dca2a1410b831d063e07a435e91870b491af65468dbd089e34744884687868e29b223ec23b152100661828307063a0c7c0d9820f1402557415183650fee052c00c44298852161a1a1c3430693212c5544343809e01cc0288071009a01bc4ec9185068645dc23e81bb0132026c1a486cd154a03ec38c879d13323a8c3434349809e0144037807100e601341a1917708fa06ec4ec9185069222c465e8687a4ee3e0a1a4c47d0376026404a822303d2013c028806f00e201cc026834322ee11f40dd89d9230a085c04a809b0d821af43fe84450ebe0d242438a85138229b41a08335068e29d453c848d15010d2604c809b12263ab465e899924ee1e84556803d15490d0e23e81bb13b2026404a809b06862a144258aa90d8e1a1c55280fb0692088c0f486c1088a3694469468790962aa40848a750676))) (q (q (ReplayFast.packedGroup 6 0x184e02680330c252136026803310990036019804d00190df6026803306f9233e0268033215922fe02680331e8d22f60268033258522de019804d23b10a260268033051122d602692ac9157013401991a2915300cc0268a82913300cc4914423809a108a44bc04d2215224e0268a7a912301348b748838066013486a4875806640da438c0331fb121b6019901690d701340198fe090d300cc0268f9090a701340198f969093013446f418f8066063a10ec033043921160198844908300cc42447fd806621023cbc033009a2f323c8c033009a21d23bdc04d006621c2335c033009a214a319c033009a21aa03ec033009a01f230bc04d10d9016e026805a8b2f01344344585809a2fba293c04d1b2d13665a28615168112a67258616890b39a456b44818d9e25b223ed22b23250c56aaf8b3885ef1ba425442ed8dae36ba040c7f1165900ee01982991daa00ea031d145164500d63f78b22806700d453284d9006600d4532806314b228a41a6813b145900e6807866a8067290401a8a65224229a40318a59006600e43ee89b31372245c2428411149a28a40408a31069a28b473587f314aa0ef452e4081806a0d14532407983ba161435140778c5227ba03ac5f9102a0b3c30440378d224b9a01ac06314b200d452089c1006e01d4689920b148901d60318a59006a29043698075147a16a4528806314b200d452086d30fc627045228037149200e403a8a3d12ae20cc4148a6114d2177c7248d3f0f2e485a03ac075146a0cc4514407580c6296401a8a410da64e141e9806314b200d45208075146228a41a38a2d01761fc45ef4075867a28a201aca2900ea1e5417b80371492018c52c80350c2a293452885c10f2231c43f78a08806b00dc524807508f200d401c859d128e245c03b8f8d14a101de17b806314b247b42e08a3d23ce0bb203ac04d006e292417b806314b229842ab8a51007a29a403c807700ea00d44e980390c2a167465389431a2e32044ad8fc31a7e28a40408a55007e3b545188eb506562fbc478898f1b821dea040c03d14d2018c52c8109010228c217bca2908f200dc0318a5900960bdc3638c71227a171c4188835147a0d1c19e8a2d1d5e28c217bca55006e292452280330072107c24289111a260c52176c347145900de0318a5905da323c514806314b20bb48108a41006e29540198039145a0bdc2db8a45083e0d042428a31122600fc65e8a61225a1ff217bc7e505db448401b806314b20bb45308a4d05ee252c51642f7906628f40318a59007e0cec51842ed8f2a29a40318a5905ee28f402c8a41149a1fcc01b8a550e521e541768a5114ba03ec6d686710c66265c3038a4480b31b4c02c42f78f2a0bb41e9883e85db20d42dd8a3d05da11f451642ed80c6479c52c4081829e120201bc06314b200dc01a8f4d18e216ec5288a4d0fee28e40408a31021229841768a350632436c46d42ed80c629640408a3102121b1c63d8a4d18e216ec3f981c3211d02060318a5914520cac51a83330a4d018e031866f0b2e2952031c88305da3fec2cb8a5512f2246417b808100c629246378a4100c6292417b8081006600e444848839ff6165c52a89791232018c52482f7010200cc01c888318de2904448cc7720922912441c2f714623fec2cb8a5512e632f4040806314921a9c5168883146a1f944488c770b7a06ec5228c1d1481220e19a8a288b2f165c4418a30912331dc6e848838102018c52482f714523bf45168347066a1f8c3f28a3d146a1b641cd459785ee020477e82ec8a4f0d0451642f785ee299226cca35067228a217bca2905ee0d3451642f794520bdc1a28a3085ef1f7401b803913722fec17b8a61069628f444585268103020453284d917c60bda26cc08114ca00dc01c84d914aa2f8c66b44d994c2136451888971122290444181dd0b2e224c21584351c1a01b2449c08114ca00e48658a5d0cee1dbc620459789b228c44488a410b2e35749694883912229042cb84d91462220c44948978102298449e8a4c912713641828a30912302045328037006600e43ee89b9122e2fec2428cb50822432c52e488b98861b740ed8393181d220e969874b1e5d165e51e80810b2e29923feca5d0fe6293234ac5b51a45165e1a58a288a4f335c52a44d9810229941a28a2886f71b8c8d642f7806e00e4ac840818102295401b803906f629844198a3d09b21dbc52e8cd7007a29a40318a490d4e25cc64087f514723dd464a8611149a093c17b87e689b339a4240437b8102295410f876514d220a43f88a3d1cd228e2040c37b0102136421f848089b328c4516833b1479120600287f7149911f61a38a2886f7018c52486a7149a08ec2db847d29021a54954900306f511f60318c7b149102060318a490d4e020411d8a4c81031b8463d4063949a018c3b7847c80c7018c532803700723f2c3ee406380c61a9c01b8033007208ec04085c1134617bc208848114c21d94357897912321fbc534821f14aa41cc8034481908e08ea040c037007202044a38bfb196a11f63f98a5c8103294430a803500721672031c6a7006e00d401c808114ca11f452a866f19ae25cc4bc8cbd11960c545228a4d00c6268c52886150b3911f60408a65006e00e436c86df14c211f45288f8d1222307c68986ad0fa6448a23ec08114ca1b64530803700721d9435789791196) (ReplayFast.packedGroup 6 0x2d0a14ec0d917163a045c840d986e20a745a18829106620d45ca8b911712082c5b494a701b2105c6228afb09763be45608b791eda363440c8c4b04b3256412c44bb81b21fd4105829d1686036420b8c4515f613cc560837110662e4441a8b8916ae20a45b48b95171e45ec5c68333072d105e06c8371053a2d0c41488350416529c5c4883317222e541c68b570a761fd45c780fb11ed03661b8829d1686036428e841708373d34370804b1321105e1b8829d168620d45c4869f0c3618641058b6901b214747a68b5710662e4429d80051052529c5ca8a0315be44bc389877b0f2e27244e589cd11fe24e4739895f0c8e105c15b852703122b0220bce730a761cbc20b841b09da36b425d469f84160dc414e8b43106a2e2406c851d1e9a2d5c0028829294e20cc5c88b951c4a2564640880314860d9c58a830503b6051c6388fac8a3b0dc414e8b43106a082c4198f6d09e606fc36f8c4303b64b4c40c8f4501f513ce1b8829d168620d47b68b791052082ca538b69171220cc5c88b9516ae432471286c70a3903660028371053a2d0c41488350416529c5b48b89172a2bec727885d1392270c4a1893901b22de47b6944f1b1a40ec69582991946320c829850881b32bec1058b6906e20a745a18835171220cc5c88829172a1a7c7a484f30b7a2e3406c8da68d3f0dc414e8ec5168513ce199910281b313cc1b8829d168620a45ca8005106a082ca538afb1c9e272446882df06e62da406c869f0376468456044f386e20a745a188330dc23fc2105c371053a2d0c4198a910dc213cc3fa800504161d52279c371053a2d0c41a8b89106620a44db8b9515221b1c8648b8d16ae2e3c53a839a84170dc414e8b43106a2e24419882915221b1c86487df0416037c5c686e1172200145008b15148a05fc3fc806b0e8610e408086a324a607542798ced1502184418e83c128c52a461b8829d168620cc41a8b8917221f9c2db8b79152237dc5c78f6322912a461b8829d168620d45c488330fce16dc8648b791eda2e4454a8a991522001254cc371053a2d0c41a8b89103234ac3af934716292a561b8829d168620d45c488330fce16dc5bc8b911fe22a466fb889c846b012c11a429d853a3fba326c8310c990a7654885d515f508d60ed86e1046a08e414e922306092a4619e8ac0947f1fb488f8b8e94331fc4734800486e33bf41b88fa693b71ff44fe439b971e2e245c880fb0e36379a1b8c37117220f4c4ed4371a27a2e3477e8adf0fb6280c3ca839b16ae0dc456091ed18ee2e245bc8f6d089e28fc4558910873730bc1c6437186e22a445c6437196d22d5c5c98efd0d4e28643f187e522c62e441b891b507362c5454a8a0100092a565c48b9322c62e443f887f51afe2e52500c3b3229d0dc68b18b910eca024c5b48ac10d4e2b7c501944f16f2113c19a8b15140249848b380e92aba166c1838d4f12860e149698b951896320400284d7180243fc897858506e1286657d8a1917252a4689e8b92951b1fc47f84a8b8f2222b40fb4075a99601d2544d4d10d3d2a163628600950745cc21c80889503227c38a86b5241129f66db858c94f70e6478b4655a08e3a7461a86cf0f0611da03ac749105a269c36283990caa01d253cd16701090c5e0b883ee845b18442ec8f6c818300f41a18829062e08b4060483b9076434a486c90d0f2116b61a38af282ff16ac190831f0b5a05fc7424a75933238841f54a7181fe4982536c0851402459a534c61122e24e9248ec91d0a4d2996042858894c3023c04593d894bb2afc5a08ccf16a9296652c8af294b70c0c2c64a5995de346c57c4a5591fe1e5a528c46b1f3917e687585f923c61552526c9b70096264477e4a4983b6479c9428e6a948b53649f8416f83f605ba520c445218528f606f93c500d928e669986910a66004251ac6db20f128ce21c850286232e1c2d98ba08003000410dc76524762062000ce05000234e44c0400193ee311c0b68791115a19ac49287970eca296c90080011392272c7108e7317fe1e6c18881a9043607da000c8010ffe051412f84dd0b0a000425b49f78cee1d9488f828b052227dc9214a3185020a0c1824a2d8fe621be07d886e945305144244a0d86261ffa437c86f176d28265df8dc117510a9618f831d1c3e040478c82092132169c07f82a528120c1c9fc85831aaa49724fec7270e4a149a4fbd4a5132d27be7b78e4493b346e46df852693a7547c5c4403b92b600ea4a3cb8d0cde2d5c2278ac11ebe251c5fd912922d1273e4db838c938b21043c849a1860608e24cfcf1316dd266eaca8004931f1b845e1498b84ce481c1ce49898ffa149a4bdc41f183a1a2c135890892db1dec29348478dce211a11ecae5043e2b8a078c38707e100ce01980f0809b013411e495d809a2a2a4abc04d13150596019804d02c925560269178877700cc02683ba84b70134019825a832301340198190929f00cc02689ce875f00cc02683ae929700cc0268e9a927b0134019924491e700cc02688f2926701340198bf0806300cc0184923809a24ca1e7c033079d1c4e019804d0e25246e019804d29910ad6026803305692456019804d233d0e06026838092130134ab048f1809a445a284c04d0a1107c602681f091bf01345f648db80664d42221c04d0066110a114c033009a08a2110c04d00660882469c04d239d)) (q (ReplayFast.packedGroup 6 0x79464087ff21fe441c2ed85e30b0a44bc2c3841109123ab44cc91c91bce1dac3cb41e5808614ec4898959132e121c6f382b71f3211142898b5b1105059e06c8b8b0e521e5431d8b8f073637dc33889970c0e2de2055c09716d204a441487ed171e1f942db8df716f1025e04b801d22b5025e31d856b012e02ac5ca8ac1294e03645c5801d15be04a40b38e1d05962d5c5c6841f06822bec6e881bb187225bc5fa8c57139615f41e5880282cf2e5400e80d917162e440a38aab043e1f9c5ab86d3171904a6560801d1cf103060a39422815702ac31d81291686030461b4129958200746ea40ab807a00745464097861e18ec3ed8b791eda025c5ab80ab217a0262055c0d91716107c2b5863b14062e54a538e1912462aac5c6803f15f5025e31d8f6d16f203645c58097171a02ac5ca821f1722354c65386e518562e3c3fa9138815718ec00e803d0156085454640ab807a207a04bc6d30c763db42b587e3012e03a40558c370fe22d0c076cf75000902ae7b6944f003a0364a5380ab107e00fc09440ab9066334c0df8054812f2b045bc863b1eda15aca2780d91716280c81d89431a2e312c640895b1ef627b404b8b95294e373c6c5821d1bb222d4401409796f21f6c04c8df71ef9007600e86d5264202ac04b401d971a1f6c00e80990eca02ac50c8b428157007401e87db013203b45b4800d042e03645c58a0307a620a462a8c370fe21fb464786eb000a2e3c0558dfb171a2d5c89687191c36259c65e8b7912fa265c2dd870318162e2426e8241047e14ec2f088df0f390076076800d294e059c5c683ed172a03645c5801d17221ca4076800d294e059c5c68b690bd2179c5018b4323ce093c2e28b7916ae012c65083af17ea408c0dd9165012d00760b38b8d0daa03b400694a7172a036401f8ac1003a093c2e2804b03ca21dc58a83311685007600e816781da0034a538b9501b22e2c10f8a3b172103b65608167171a03b47478c7717220ad45bc4167991e03b60768afb25a2012c1b88167007e1b5477183e318b20a7c9f3416786e203140768afb02ce00342ed80d917162e34337839f16f2113c0f8830903761634208868f12ce25bc60f8d131232335c23f81e90c7a394419041f1971a03140768afb25a2012c0b38371073e2de41be8b95089e03645c5863b140610043738833293a2d0c7b680851a7e33ac405877903e1100606290c9073f03645c58b8d01c2156ca588b9486e34b4400685db06e20e7c5bc83b1a4a620ec705439f86e22c5406292d1072f164431d80d917163db44e9894721910df63ed82b501310dc658a80ed15f6031436a8c7b16f200fc69f80fb0fea0a76695800481db03b45c694c3072d03b60768b79053a2e4415accfd01890a7641988c883e307a449e8e2119ad03b6062863b01c216dc5ca91e7171a07c45c888330a41031606c8b8b171217048578831104e0312006c00d16d203b414e90af17110a7615a86d5171a00345b480ed053a2e4463b909c856b03b43f1429d9d1e03b60768afb053a20cc4ce429d801a2da45c8829d172a209c070882917122de45a18d1b162a33f4a618b8c853b03b457d800d16d20ad45c686d515820a745c48a4711910a760068b69056a2e3436a829d139a257c5c8863b02ce31ec7b68e24856b2e440f8c0d9043e2e2a0b3c7db16ae35f465740ed801a2da406c8b8b01da03842ad85b7018b2e540628b9081db059c0068b6925a22d5c06c8b8b16f203b401e8847106600fc5ca8b8916863db45c68ac1031a346c2278f750c8238fc58a800512b60d9c71083070ace335a076c167001a2da406c8b8b172207c42e0882701d907c65bc816703e22e543f88829000a3db47b841f1972200345b492d116ae2e2429d80d917161ca487e921682cf00345b48c77191e1f947478b79171a17045c48cfd172100360068ac081db2e54062c21f003b479c5c6400d801a2e5400e8b89104e059c78887e50bda371200ec37115f600345ca87f1000a1f6c04c80d91716280c06291e7265e2d0c00e8b570b7a2f7ca748b78803b063420f853b003a33244ac80cd1be61cac15a40c5801a2e543ed809901b22e2c5c680c516f23be45ab87ab1ef90316062863b0b223db2062cb8d001a2e543f88005007a1f6c04c80d9171603145bc897716ae3c4441485d6818b2e34062895b001a2e543ed80991df238945ab40c58fb600345ca809901b22e2c1b88afb1d4603145bc8ef909762d5a062ce211a2e24e4751866f1406157c6a28e0920263dec6168419017e031406680ed061207c40dd8968801b0dc457d800d16ae32bc2de8b790b8a2e2406c8b8b1eda0df45c6803f1722043e394810f0ffd0df61b88afb001a2d5c65785bd0b8a3db42b5944f171203645c5866f043e1cec5c88959225237645a1400d86e22bec06c8b8b14060e7c5c891291d1e00fc5a18831171a2e243378a8727261cd41be895b12b2388464082b313b200341d8881b0ef21dea1beca870e6a19bc9c9818d083e06146ec908506fa15f406685271c2e1dea1bec93913920df40068400873f03645c584170ff615ac1cf80d9171616ec7bb8b78882f03645c594df23ce2e4472e8b8c86e3033c06c8b8b0fb6105c5ab8e9312762fd41b88b95013212ee8968f7c882f1bac20b8b95186e232220bc3711b1a3be45bc43719272272414e91291aee) (q (ReplayFast.packedGroup 6 0x2ecc02f863b07aa16dc4c686f10fcd06764c6801c832343ec9ee40e386762c2202fc0e300be06745ca405f80be06fca8e40e38322038c418913c832343ec02f81bf2a35038e00e805f01c64eac5a887f701d9017e00e80e3170e017c0a48ba103221fcc5de8df71771064602f81491856038c36c86c7276105261318a4680bf08ec3638d7300be0dc4071c0e322c6038c0a4810929ed052607186d918b62e840c888331f9e05220c8cbb303221fcc3fb92388323038c36c8c5b00322e820a4cb770476025a071c0e31c7a064419981490fee4cac0cec7db145a206a0a4c0e302922e8404b8b7683232ef45ca9087074e038c0a48aed159e067436387f726561fcca0581910536450c35984fd290e4b4c15241918d8e1f9c3f9947f0bb23bfc18f85a31b963e7c033814d239505262dd8c7101c603be11d801c81c72ef46398bb318f633b45ca8611065d017e02f85bd072e26dc5ca80c98dbe038c87c405f80be0f641cf93af00be0e7c8948c0680bf05241cf8b2307362e1c36f838d159e03bc0c885a91742017c4a18c4b194e4cac62287f7294e03220c8cacf164606441958b08829305241cd439f87360e7c5a88acf0dbe1f8c329883f0212543a1cfd16322aa27041c6439b935e170c71e4397a3c23d244e7437d8366083a158c40b0d3908563a59240841b01b49698157060d01ce106821500e63db400486c70562026c3f385d5071a171a1b8c0090d8e424a158c20d1eda1fdc00280090a2a08549d294db1fca4f8ca618f6d0fee001410a81a680e701cc10ac20d0a2a003c7b680090fee00fc0028e431e09083628a94db001e0ac410688331d1e0b2c8b18215274e06ac9c68ea91d4108361588515001e1fec3088f6d00e626dc3fb832f0fce463c5268f6312a60dc404285810b06383c80587b50bb2020c9fc808d01164e0423a820d11d10dc618383091dba1a6c2c6432f8d8e23d2039c51500e50ac600e809b0a2a536c0078cab22524e9438d87f7000a39047f293e3298626f49d34073a71a3db477d93a5043e4e9c7b683e929b619c407d87290ff602bc1be832f077a0ac44cb850b128a01cc88f8869074e23fc18e831f04124ea41b8839d1cf6157c73e437da74a087c9d38f6d07d2536c33880fb0e521fec057912f0fd60cbc1de93e3223e0ac44cb83a702da142c4a2831d063e19ac104892513aa4ea405f8371073a39ec47d88ee86e30fec9d2850b001e27048b388ef02e21c741f784b706ce139a197d3a529b603ec718879a801f003c00e419183b61b543f38eaf0d42128411a40e5819603444c4400f832213643fd883f06e24f8c007803f064e026a007c37127c613640078e371025003e197823b06e21fdc00284d925a2012c07287f329b6003c734432f86e24f8c26c832f04290dc61b887f329b50dc626c87f7000a0eac1b8837d0fee00140c887fb107e00fc029809a86fb0df4a61800886fb06443fd883f09b21fdc00283ab0fe64b4402594db06e21b9c62c87b10a0d0dc601793a6856f0bbc655425b995600720c8c1910fc50856570861515b906fe3fb801c832318440c88f6d0c2a06fc6ad82150e361ca45c0938d0d8e1fd400542159ab618547b684d90c222f94002800b0daa1b4c56e8b5505764b120dfcf6d0c221b3447a419197ca136430880051eda002c36693a5250e41920b3ca151bce2b62094ce9d08ca18bc480411b91121e4206cc4630a9212c2055d125170d02664868454803b007456f80991686168400c8b8901562e4406c862116d103660558b9100322e246268b8d1062217c5ab811b01b22e2c2b587e50b76513c73740998fb602ac04c8b91023600645c480d9171604a45b4821515f646d4626898b289e2e347378b56825300648f68b88815700645c48167015647b4094416781b22e2c39487191fa502ae56080ab003a1e547f881bf000a44bc0c88166837f1e54055801d037e0e7489c8a3e8323007400c8b8915be46d4753416796f2513c06c8b8b16d22d5c20f80ab000a007456f8a03194206445ca87ed171e394c54780bf1a9e2d0a08dc0ab000a00645c4801d15be03645c58a030252059c5ca825b23da46d45608b6913162de45ab811b17221ca4650912f0321046e06c8b8b00322e24094825b23da2da40b3898b16ae107c8da944f16f22b0400e8adf189a2e343378a1d0236244a12dc21515f5059e094801d15be0e547bf40ab8fea1fc400c8b8901b24c7c10a8afb01562d0c1c291ed236a0c1c4c5944f295502ae10a8afb01b22e2c5c787f1263e2e5400c8b89003a2b7c0b38b8d189a2e4407d8e3110ad006631d801d003200140578ac1003a2b7c0558ea683e3178c2f2896c815703645c587db015602645ca8b91007e2e3400e8adf0cde0064002809716d218ec5018769230e2d5c5bc8f6d089e33ac455825b1386410c6f1910710a6207200cc0ab1722025c5b4801d03e21da410a8afb007e461c1c28b79072e2c541df8018842b00747f141f1803a2b7c5a185a116861f6c0558099172a2e4401f8b8d113a059e06c8b8b0ede164c6928b14815703645c580ab172a087c5c6809716d227045ab81670fea2d5c00e80d9171602ac5ca8729012e2da431d8adf140600140f88b791eda34fc897876b1582253c10a42b5932e320410ac89723921dea0f8c53b01b22e2c394801d15be280c2db8ac10086) (ReplayFast.packedGroup 6 0x14064810f023a04d465c82091f764f5c2048f9f0ebe12141098e69219d04d6006856b04761b1c08780c90fee00143f98c5b01f6069c53385ad0909047600680970ad608ec08780c90fee0014363811d18b6517208ec6c70359043e3638d72819300342b5823b189a15ac3fb800d07921fcc11d80fb05ae165204bc56b001a171404b8163195e0e3205dc01d075a1fcc05a4097801a217c3fd856b001a171404b80bb137e3c8205dc00d0b8a06fc05d80c9021e479c736410f867a1fec8f3853881771fec2b5800d0b8a025c0df883504ce02ec064c1a7000902ee9068f20812f32bc1ce40598daa1b1c07d8a0d1dd61b1c189816680634cfc2d8400d80b200c4006856b012e08ec3fb803f000a02bc16b80b680b301640398819067602d202cc56b01de00c42b580592986003404b87f3028e03ec018856b00e3136c40d405984b600c42b594c301dd00c62b5800d012e1fdc002823b006200fc90e80ae806315ac0188059001a025c3f987f7000a08ec36385df0ff603ec03886b3277e25ac40d89cb076639cc5878b1f1b5a2c72038c00d012e1fcc07d87f7000a177c208807128ae272449c857d17b64d3c55a4071801a01c430c80730c2215ac0188059012e1fcc07d823b0d8e1feca0587f7000a1754748860f06da358423685d926d60044143931b17b627ac5878b1d29a60ad46d64071801a025c3f987f714bd016600e8031001a15ac2ef823b0fee001405d8059007e1fcc07d931b17b601c202cc0590fee001405d80c9006200342ef810f023a2c3c4a88b1e823b00342ef832b1596254455d410f8fee497c00240c9806200342ef8af512a202bc8948b0481772c642b580bb15fe0cac56240bb8fee08ec01f87f3283d016601880bb00b244aa05dcb0f167a0cc455d4059801a177c04b8059139a257c4e188e3139224e43fb8a6b000a254420f90250b2a47242ba857d0fae158c05d836f06ba0d6c09a8293023a22543cb40bb801a15ac04b823b161a2d3401f882080b315ac401823b0fee4b7c01f914a806315ac077856b006201643fd839d04b50166018803f04b500c60df800d0ad6001401881c3012d00c6006803123de272449c856b05de177c0398a431d7a489a018c0310ad6003400e823b0fee0014512807300b244a401f8a5880b34bac75885df14862c7c0878b18806300342b580312252016400e80c90476042452c40598ad60164064801c80b30bbc00685df00e60162018c7fb006220fc788405994a60cf48368d1b157d00c6375800d07a60e5c2de8073017600c402c8c452a9500c62b5823b00622e4205dc3d30ad61fec05d95990062016205dcc431cd610d4969405995662be4577849d128647d2018c5df00622ad4589849d04b234fa018c5df0062033c0688abf093a34fc792829912b21dac0c786408063177c1958abf0abe00c4704400d87aa2bf456192a100b2003405d856b071a1fec77e817f107d0f5602c800d0dbe02ec2b587fb073a3bf40ed8c43107e3c9c969417fa2aa049202cc56b01de007405d800d0ff6016405d87fb0ad605fc00640bb801a15ac05d83cb803a070e512823a81770074039800d0fee00142d2852e801b15ac1e58b9d003a1fdc00283d529c61fcc07d80bb001a38ba05dc3cb0176070c57e801d0ad608ec1ea94e30fe60f645708b9b0fa62e745618b59172e2f4c7e48d751c0a25bc1278611123229042d343d9991e106c1f443d5803a1fcc1e58b9d07aa2e5c3948b590ad6070c57e8b9b198a3f221eac56b003a1fdc00283cb04762e7463885c7001a1fcc32443cb83862bf42b582a9807e03ba0e1c0bb14262b0c092801d0fee001419582a9162d02ee5a280bb249e2bf205dc7fb0176049408486c70a7902ee2b580ef0ad62f4c5cb8b450ff600fc05d8b9d15c22a3c832801c824b15ac077400d8ad6070c5708333024a08ec00641c38ad61e5410b83cb028f31c40a387f303850f2e2b5863887370ddc42942a9a986069a0c8c05f01c71fbc00e405f959e038c02f8191007e128a071c05f032200fc5848acf01c60d0457640e3a252017e02f80e307360aa471e805980b220fc810439f816e00721cdc39b0553038c00e87f700be0aa41ce94868553017c2e28cae82ff1fdc05b839d00a9017e00e80e300be05fc58480b71fe505fe071823b02fe530c15480e3047600fc5de805f16ee48c45d58aed073e46d43f98b51151e2ee21cfc0e3047605fc01f8bbd00be2ddc9188b65175642ac30689d5017e15e449d8bf5225a3ff2154c0e3047600fc02f894c82ff2b3c591817f00be038c05b8b948323038c077417f866a2bb2071c17f01c618845d040e381c62e1c2db863b02fe3afc29082a881c7038c30a819081c70e7c0718aec873f05fc89494c31d0d0a96661877b26d1038e0bf86cd18562d4401f80e282ff0a941cf817f075f1b5463d417f8552017c152839f275e471c030c04900c2005c2db817f0202132c1d785a707960f0499f93130f0e39921e5c5b702020ebc2d38f631c3e51bc00880ff1e9e10b49f892d300da09e41f743afa61e4622030c88d00c10e7e1cd91ed05520e6c2e091e705490e6e9d587db10320dc6437833b8fe60072152c01d0fe6017c1528bc30eae170c3f382110fee161c2e8800a854b017c5d58bb31fea11e41528931002e268c6988411136a1fcca0d42a588f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x417443741ad8d9210dc0798e6b1822338c08f8fa1013a26140c580db20164d4c89d90bb045a31b20c5c6c9086e03cc08f86a108be06b4113932c82a303cc36484370d42117c0d682270d7d04b62fd8f84823f1b2467180f30eb2048421b8749134e261460881b91282054408f812d08be036c04e85fb0ff104b607986c9086e1a84671946b265a1e9c79a411f8fee04b4a0980db023e02f40bd836482a31a44957412d93521352090c1551dba0272079c6c9235a170c9a9913b086e1a84671818b0eb2044c0f281d5036a06cc07992ab289a1fdc09693b30c6204841b28151030107960c586c9086e3ef467193030eb106e615382528317044c0c541a787820fd20c5c6c9235a170c671818b192210dc60886090b1a037c4f7418b8d9210dc671818b034e4c0c8a441ada6a610dc3648ce32976504c28b9250834f1b2421b86a103aa30446718fa11a86163480594130109062e364843718221a846718d211f7a062c7d08d4314f9062e36485eb19c504b660986c926de05e485082ad074e1d7c360845f08ca26dc21b8ce326a646b438684990f1e269c3ac87a50f52313c11b812d031608b4411418b82b23a64a19412da31e02148d841138d9233dc21b8c110d921a8467182030412348402491b101be02143c6806c81f31b24232810101fe10ac9e8840e81c70e9c1e183c110361d7c957403b9962047401d40978226233a04ac66f19ae0a5c5454035962a00d407c8b1b012a1fec42c818b0f3e26b204ac18b01f22c6c04a8ad3156a27ac4db8b0f025a2c4c22781a715de025c58b93e319fa509445589112186104453f8b3a812f069c57780f90316038c591809702922c520d3c095034e2c7c36c9500834f03e40c5812d16262c6c67e801d162e17041318949049628c44b1412d831603e40d690d7034e26dc1d88079025906b607c8b1b035a1b6458f876501c62c8c04a8ad3031626dc58e94d314ea215c9be91b51619069e0718b23035a1b6458f80f9031602544db83b10bb62c6c4cd87f5163a4154611412da5522c52084c00d032103e60c589c1012a2b4c587812d01f22c7c08481a7162647b410541a7a3da2c5c04a8ad3156a27ac2db8c7318aa2c64591872903ca00741de907c8213025461240f9812a00f4591800d162203e44d6803f0aae219a07cc109012a04b45694095834e2c5c07c8b13012a2c7c89481b884172c5c69f81c38c16007204ac795034e03e400e860b0fee025207cc0f90daa06b663d818a834f03e40c8800d162217048f340f984ea069c58b81910b8203e43fd8f490b5d069e58d81ad2252069c58f8cfd162506b60d68b130373545400e41ad835a176c13a83b125a209d20d6c63b163606b48948b1f034e4f8c67641a784ea16dc0d38c7a835b4514591863b04ea06b42b78072835b2ad4586818d228a2c8c58a8e3f0fee49a20d3c6e70dc231542d7418b96220034031417f92b6272476a863f0ffe200c10e84e51169059e0ed9383017e15e43e98f930d55058e2a58551106e0da49698c5f02e6065c03f902a82af3cac3c087c711aa125c03684c10a55053e300877d0371050e81885ca80fb01f446341358db610dc2df8553024a12cc0ec8048824b16fc9159072823b26ec4af916a819315442a5931314ad03163a88a04816f0fbc3de83f2816b076483c40158bc6005200ccb49001a2cfc04b8b3d016a16dc0398b41089e0064002814f128616747878a4e8033025c5a287f7003102d600e80b5012e0ada05ac0970ff6148204bc7fb00e2170404b80b50a723d2405b40bb8b823d243268c2e816b188403840978676025c03885c10ff602d407c818b296502d605a809706262f5c4e48e211d4601c417780bb10be0e2c10f9314817702ec7198ae707d644da05dcba507d64f2a05aca97012e062c00e409780e2025c05a86e121ae050a05ac0711142025c05a863b1cd200143fb80c4816f069c00287f70415025e03888a1034e00143fb820b00e300343dc405590822482006c00d0ad602dc41a811d001a015405b8835019215ac04b8ba7003a08ec3fb87f3191e001405a8ba51fca01c458c4097803a02dc06487f3016a15ac3fb800500aa003441a823b191e35cc6b180c9012e1fec189875701763a8c96081bb060a4b4c092848d097e15148e2412597b64c6c58e912d161d02ee2b587f7000a015400688350476323c04b91b501922724a228bdb06ce01c458e8b0f1d7a33a205bc0c900aa025c3fd856b001a049405b85bb003a08ec3fb8cc10c46479c00285a727221fcc23580b5017604d44e4944517b60d9c93480ff060e418488641358626015404b856b1d464b040dd927881770c4c5a3947b174d02de06480b71706059c5a040b7803a032405b8b4d0fee00143f983ab026902de2af80550176049404b856b02ae0e9c18e801d04761fdc05b81630412549c3f993b916962754394867104a9059e00e8163824a032404b856b0fee02dc00287f3062602d4a3d4157803a1fcc09ac0c9016a206a05dc0c90175049602a81350ff615ac064800d024a1b1c63893cd0cb2007436387f70fe6367ca0585d8826b15ac08ec7e30d8e03ba064c56b001a3134077409182ae19b202ac01d00aa0034418856b02390156064800d0ff604d400e87f70122015209ac0c90ad60e7a08ecf950475032600e80970ad6003411d87f70d8e) (ReplayFast.packedGroup 6 0x1340dc41ad852a23ca0c1c37f0e620afa09ec767045101d613688ed1252261c1c18057028204f439b857d083e0742026c04d00ea3df2040c0a7108901d6026801d172601d45c581ad01021f744dd895f0ce22de437c8b89072a0d0c0dd87111c0620b438b88151eda176c6538641074e060c64f4075809a02040d68b891ed62de410e89b11a2637dc6a9881917222e343af86c500ea1aeca27844505410206040804c833722dc5ed4081810200745c9824b05da06b4416839523a6066c62f4081809a2e441258fe501010bee0ea8697060a340c96342ed866e2b7a12cd0ef2701092e1258258851b0c7c1f781010995092e58a828d0406092a12ccb8d051a07a412c821c851b2c5418e9313074e0c8440d875f051a2e3c0178b8d08da4cfa16ec32d12650b5e29887670f310ad64dc8bfb05690a8e39c877d21462a1415187f5088e3ffa15ec1010b610ade2d98962856b1d94650844f18920a9e357867b151500a67c7844f0ef600a446740b58dc602d212ac42914c906b60d68254852f20dc7968a7a85270b44425428d8fda0132143c5530db61f1a140d03d0cee0acc750802f1e0e05b4479404d809a2e5213ac83704ea0e6430185510e9e19a41f387cc84eb20dc13a828119761efc78a42818aa220dc3028a7b0f8a384213ac837018a20544578cba84b330fc5ff41f98e0a1c1c33e84dd0a1e247425b41ad803a2e4c0fc81ac81c7038c6ae8a56845b1ccc2c241f9809a2e541a18b95045a2e2c3f68b8f105e0e5400e8b930376096440a850d140a09e40eb81d3138e2e440fc8b15019227843a887d106421ad49304259845a06ec5c587ed171e00745c9848f050208b4407882f04b207e465d892724fa2c540cb80c91fd229dc88788ae83f300740fc8b9284b30e5461881d70d0d08b64178395068607740ed8a05045a3d0c0cb87491a1d08b60368a050ea507968878f3682434c4c1f784cb02e24e02026c01d172608b40dc81e5009a2da40908b430c7600745c98a0315821f7419c89b3162a320404484d704b21ffc4008367145209a4182837503b62cb45c594b5241e2e3212cc259172206e40268b6902422d0c394871b17162a0c5c74259837207940268b6902422d0c00e8b93106e2b0419c834d162a2b7c06482d126aa02245c587dd136609d41de87cd0e7a2e3a0b3c0890bfa032441b8fdb0cc6059c1ee8e830417324c532416781120b441f8931301465672026c01d1726082c2b581b9003a2e4c12a804d17162b041a68adf03b645541828b8d11160d9c5c887dd0eca26cc4dc8c4b19022fec78f8167171e10448b94253a25e1dec478404d84aa094c59681e5037200745c98ac1069a09645c880c915be0b440f2883704a62cb40dc82ef003a2e4c50187dd136626c465e8c4b190209d400f87cf0f9a2d5c36887171b2a01345c642758ebe101212ccadf0d060bbc00e8b9314061e543948feb0fba179c2f489b3136232f464090ff009a15b45c688731dc624241e1871120460bb45ab4255803a03cc5c94253837200745c9824b04a62e2c62280f381e62d0a129c1b903ca092c1a882ef003a2e4c5018ac106960ce45a18b15070a0efc9078b8d04a62e4441b8d4684a719bc3ee89b3197a27d464087291fd632a440085e904d2234a125c01d045a2e4a0f2c01d17260794116cadf069a2b0210ec01d1f8907960dc821d1716076c00e8b9303ca1feca5388430609087600e81e517261f744d98c810ff6529c3ff872917221ccc39a8b89003a07945b48b930fba26cc6409281171e26ec4af89b917f6312c65e87fb294e06e4501880306ce0874342841f15820ce458a8709171a25d4159811d054a24cc09e8646843b15d42be80bf231615c20f2c01d17260794105cb1503f30ce456041e583f22d5c0dc8217003a2e245c98a0304162e443ee89b3137232047398ac1069607945a18b2d0112441c87f84d70c2e231c10e8b8b253e1b2c5418b8d1d8e2e3a10ec53b0e5225146f2828d0579082e0dc801d17264d545c587dd13660ef45c7821d1e7d07e60dc801d17262b041a5833916862c541388089171601ac0fc8b910dd20b442a7820b0376073c1168b8d0cde380c10e8717165a1f2c1c283bf1d9a3bfc680422d810e440210ec1b9003a2e245c98a030fba26cc4dc8c81077a2fec883832d171e47243848b8d042719bc1598932841700745c981b915820d2c5a18339162a02240fc8b910a9e0b44374843304e22e2c184830504620d9c0fd80850fba213c4d98b8f19021cf426288030bb6140a0fcc01d172606e4560834b1686022426b827117162e2423c856b140607e459687dd0e523fac4d985e5197a320487f88010b2e0d9c483830503763b920fccac103cb06e400e8b9306960ce45a18b15188a340c1df8ee3171606ec0fc8b8c837300745c981ad85ba2bea0c5c68d02a70bec4004151800634f2096c2950d5d048600e80f31725047e371913a8227068454540f386962b02069c5791a4e034a04ec6c919c644ec9a980f3130a047c3a2815101b6027408983a70259044e0a881130d92338c079811f0e8a048439c8741235a170c9a9913b1072054a0a8c6c919c6047c39c843728261c3c0a84153930a036c04e8153025a0fcc75c411f81e6261421b8e6b0d924d4c89d8c1119c6047c7d0809d2176062c06d955d201608b40d691c11032)) (q (ReplayFast.packedGroup 6 0x47b412d40178176003c23c8009003216dc6638017037e00141d780ae817700643638c7b001202ec414805f0032043c0df8005018200d4a61843e818301cc0df8a43000902ee89e8018805b01cc40e4019801206fc002801d04760064894802d114202ba016c019001220cc01680bb0fc100b6004801d003208ec89481bf000a02ec01685ef015d02ee004801d0476006489481bf000a1704057402d803a08ec3f7800f08f216242c38211244a1fcc8c88e2c803300743f9801d047600b406080190175030611d800f08f200240a4812f148d02ee00e87ef00be01cca4b402da92e00743f7805f0c7608ec0df861100e6002c63d40198b6e00240df800518aa1f9475f89311e9210fa007c00f003204245a94019801e006407780090da64afc016803f26420e72016c009257e017c00686d3270a2dac1e58b67037e001444080ae8033003c1e58009037e00d4077801900be0034016826701ce262c819402d801e00345b381bf000a34ac5b54019a57e0022007c009001e00643b485c30176194496880c123da26dc02480e1005a067418e831f01da0404959917114d204e49cf419da5a2002402485c30fca4c4c1ef933908c2146c1838c271456289ca5640ed8012170c62a805f043e0c7c08092b322e218441399398805b030407092d1001201242e18c550ed247b44db86511262283c5d78ba315ca03b41d3831d063e04049599171005a37ec09cc7f30c6a023c28d837d14564fc2016c1bf000a0edc00485c318aa017c3948607005a265c5fa89cb1c6a43fc88384430ed621b2076c0090ed2194463d81bf003a002c3f986111b7100b600492d10092170c3f2868d0d1606ec20893f1060a40a427c83df095600b418f40e180121da432885c318aa26dc90992d1006a038419a8ae481c306fc00280350766311c01a80090ed219442e18c55136e484c96881b681834b4400487690ca2170c1508009072e3c840608009037e10fc00240c1837e21e400240bb9382170c0048769017600241cb89e2817731540044019801e2d542db8009230e315400c8bc3003a16dc90a40718c220cbc00e4019801e2d54004801918f6461c63986d515b2018455d8065866a00d202cc6190e25006600c800f16aa002457a8059105220cc63d81bf000a014c142898e80b3003c63b8b548033003c5aa91b50011003e004800f003247b45ac4019938200243b485c3001226bc3f28c55106a24c2007c5910c76003c00c801d0012170c4d781bf000a4b444e087e5015e1f9c005823d146e201453b81b307be0c1200cc2a100320024165863b0b2209cc978401980be0024007830f00322f0c13981aa803300248b18b6119fa2d72007c0590069002600c8009001d006600c80c080b306fc14e400980b2002402f8065071e0672004c019006a01c4004800d15ee0c9c59f407180ca02ec02c80e1107e31da00cc109001201c400c8b6f29862ac2038c05900e21a9c13180ee80e3006407780bb00e206fc00294c300a501c605d800901362bcc0df80ec80330164a6182a1003101960df8005001202ec057803d00be00340048f5900ca530c01e805f0ab6093a032c03d01de016400cc0bb001206fc02f852125a216dc0398ddb037e00147ba801880b302ec12d800984e6019402c800905d9016609c806500b200f42ad807100bd04e61398059037e003c0cf400980ca002411a400f83ce02ec00783431ed5019602c827300120a8402f8065027202ec0df8073033d0196150805f001a09cc02c80bb037e019441f8c7701760a8441f8059037e017c127801d0fc63b240054009803a016405d80090fde0de2127c0bb00e603060df8a4e80b30a8416281e7017606fc002805f001a0d4402c8b67168201cc01f8abf170629744ac8c810a820d1c5be8a4915b901661a8803f06da1b5405d837100be00340f380c1107e1f9463b824f16e61fcc02c4371807e202400e436d807e02ec29e435186a200fc328435180be003416280bb16ce39dc01f883e86871fbc02f42c5807e00742c887f3017606fc07d9544857701cc833805e847b2754536926083cf02ec5a2823d15c20d1c0f3423d817608f4131810916d5098e05d86fe847b02ec0df80050542017c039852e83cf02ec5614139807a017c09c81e70db231ea0f3c03d00be0034abd9311007a079c61182732a21079e0df800500be02ec65e8c8103ce549c1d593b90cde33945a28de31916110a0f3c05f04e60c4c6fd860727bd02ee0c8800d037e00143ed80bb167e079c57b80ef007e39a479c886e83cf064400680bb058904e6006957a8177188405d81e7027200720f3d0e50177007405d85c104c61f9a05dc0bb06862d3205dc0bb0b821f9c3788017037e001411e81e7184a18344ea808503860e9c18f808322ce05f400e85ef134643042ec41c38386206a11ec1bf000a1f6c11e8e69145a2b7a11ec1bf000a06441b787db068e0aec56283711c7102ee0c887fb0176270429c8343047a0d1c909434395960d1c57442738fe600720dac1b504e50cee150941a85db0ffc00e42bf8bf60072150c7ef0039028e28080a284db13c42c6424b8fee0072060c0c100bd07de0028b3881e70c8473a9260809b2ffc0fb81a9000e368200ec01d1726013407940d38b2e245444280d28453015425b421d8406300c46b41b98d561abc33c8454809b) (ReplayFast.packedGroup 6 0x6ac0c681390e4a02ec0cf8c8b137a177c401839b005d036e23180710356063438b8413054204e409a87270e4a092c0fb80db000a128c36e8d3f015e04245ed81871ec6122e5228439081630142c6848b14e1128e0d5869d0872128c0578f6312a5128e05d819f01ca04c42c2802f191621a206dc1f7035602744d386c5093e128c16880e51d1a036c25d81091d9e34ac5e3818689771b147468d3312823edc00887cb020e1d7c255cbdb030d128e7ff81f70946075405744a38d8a127c4d381f7015e021494e432f8d220cbc97f449f88621a72209c28d01c2063409a846300e21c5c24f87fb028e104c05d84a3005d104e04e815f0825128e0ce83ab00790d1e1a3819c89430d1c0d944139ffe269c3628412893f039c19e819c80f3127c0d98079033a0d1c070449f88c601c414681350e2e342c03c8497833a1236070833d01cd104e0ee85f8853704d4146c2a1027101e603c824b058903362a785d280f301e424680e680f303341508139026a118c03887171a1606cc146807908160832146c5db027203843eb87d5035606340cf80ed0536092c10681f71aba085439d82eb05d204bc362895912e602ec00281850d5240f448d40cd854204e409a80e10fae118c03881ab031a067c24680e7051a0d9c1c2839125a60e4c0fb8d5d05d60ba4097848f01da177c40189c9127215dc2ba80cd0826276a247c43914b63d5a246c2df00790a361508139026a118c038818d060e0c140ea828d0e2e342c0cf824b03ee0bac174848d148a122caae8085270203cc2a387830d8a1f1a245cd5d085e497420490710422269c20785a324c10a362318071060a075418382a1027204d40c6819f0e2e0a340fb82eb05d2122c246c1311b2227f41fd87fc89170c140ea8d0b060e0bbc1e981ab033e291424580ed24ba177c5fc955d12720c7c079817f07861b145e282ec89170754042895308121f048b0428d860e0efc6698c872aba2914217925d1aba1a7410887c30519122608d82ba890f22dc40d448582361e14299447f81de169a23ac34101c1118e3418455854208f2223cb8317021c6c5c34443831a055c38c8070826b063438d8156824b04d4092874d146910fe16893c708960fda214c2ef068a0dfc0018ace883716e48878f3700210d86150853885870d84161414f8d8a053a0b0c61502c1000638d8000803b4dac00e4127824e007220bc4c90039102e2fb801c8247048c00e440989860072202c62f00391006313801c87ff189400e43ef8c4600721f6c5f500390fae2f9801c87d317c400e43e58bde00721f1c4cd00390f7e316801c87b312fc00e425f899e00720f8c71b0ec214ec3cc899712fe27dc40c861b191626647568cf12402214412f81f11165006e00d846b06b10f563fd8d70829f1ce40a743cb80362a221e4c08f098d0eee9bd81f6876338d4221439b86ea0e6a094c1291f7d01be16f806e875f1024a6043ad8e3e33e21cfd30103ed0e768208138835f16fc0d740e58dba4d0a011c02301c9044608883ba804f009c48a4025804a24221cbd10f28cd036636780d8871f3b746c9438d8b7e167a1c5c6cb297d0e0e65d875c86ff487c0fb4379a59606321b8c409091505ce0b989a486db3fdc0d943518d22417a03dc07b06a10dae2ec801c86a32bcc1a58ab2868716c408dd099003903d63ee844f1362344c87980f50eee1de408d432f8f961f1c1648146864f0ce45634005800a42220a1c00502850c5600289ee85db00149ca42cb800a2822162c00506290aee0028746855300144ae429d800a4312142c00520e9099e002864284c700144e8425b800a2faa127c005289508f60029404847700149cb4235800a404210fc0052b4d078e00281e28423001424f41e7800a53ea0e1c00514e506fe00283e4836f0014a4641b3800a2baa0d5c005173d067e0028a1a833b00145a74191800a17220c6c005176d061e0028b2082af00145dd4149800a20e20a3c005107904e60028bbe825f00145b1410f800a1732084c005170903ee00285ca81df00142e740ed800a2dd2073c005160d03860028acc8183001437a40bb800a2ec2039c0050dd901c60028ba880cb001437b4061800a1bca02fc3c1063d00fe7ba803d849607da01ac55f0bbe200c71f89c9138606340c389391a2e328c2bb8599212a346414c8508805b021453285590b15005e00292cd164251e45a7400f8a96198c4578156801b1534256400b89ee3d9c2aa40098aea15dc0668914800b00743f9800f09f6003c0068009002e06fc0028611005a16dc63d8071003a002c8f380610fe61fac01a402d801200348f682ba803309cca4b400f801a06fc002800f076600248c391ed007a00b402f400f803a00f402f800922c600343f981aa801b042400b82a9001a446c02f400d803a08ec006800f08f239ec5b98b6b0012005c0df800500321fcc1ec80fb16e22f6c38d80351b5a22cc0a38997077a4e2a00cc00d002e003c23c81bf000a01cc2e38a43103a479c63884db006900360c8800d157a006456d80650032005c004883501de00fc89e836b074e070a00cc191001a1fec0048d730daa0f248949056802f0a8402f8017001a2bdc00c80bb29862af41958034817702ec00b805f001a06fc81940bb80320b2c0044017802e006400480bb0daa530c9978a47006a030402f40bb8012))) (q (q (ReplayFast.packedGroup 6 0x4c4c1924275847a014c41b87170aa61b6c14387d105921e4c38b817387da0ca20acc0530e2e05cc8d5823d02b2077c070827507220864073427582b20c520efc6dd2062066c0258f3300d905ce03c81df02e609d4172c3c5147109d60b98053106e01e438b82e504ea0b44195d031009644647d442e587820f6c7d442aba40a004213ac71700a601e42b580db045505ce22a856b01aa014c03c87170d8a1b740d980e1049605cc9898341045720dc07380c91ba20c740ae837c82e720dc2a588af0cd205cc1f3831f282e372c291836a83bf15ac06a8053106e1c5c0ef854b055608ac0f38669047a05cc1f3839919c209d48ff85230a050aae38b805303be0234155810902b2031405d800506520b948d5823c865320dc79d82cf062b0fa403642e58abe1b6c0978c4912e60fa41c392d303ee3e1c07340c580a6152c41b87170f0603143e386c504790aae0c6829d0cee04dc05d41df8ad60354029818d0e2e050c14e86770176077c0ac86c51ffe085467d41df8d8a20dc015819504cd050e08481df0abe050a0efc05301da077c1ca92d307260e4411e85fd091d077e076824b03ee1c5c029810901ce077c2ff922b047a08cc13f8ffe83bf039c076824b03ee1c5c029807901aa042441b9249055629ec11e82330d8a397c7ff83cb28a609fc5e381de85574c4c41b855126ca19a413a82ab0563065434842aba62620dc13a83990f2615440ae831c8467001405d8053047a04e40928003025e25cc62441438ad6035403c80530e2e050c073839501924b4c11e83e9045720dc33481e707ce398a0a1c03d02120d9c06a80530e2e0b7c9848935119a050c11e80e1045615920a1c56b106e0e642a886030cc6050c06dc21901c1035622a82a100a604e411986db0d8a02ec36e82ab03660fbc06d812f00a601e41e080e10086063430888370e2e042406a878b0a5a03a40ae83228557014c149c40107fe0042119c053031a1c5c11980bb0ede01e438b8053106e0a4c0c68139046602ec33b840100220b243e88553019204bc073824b03ee000c4b98c4907de0422149c54b0a521f1a119c401005506c641b81b12626152c4578669148a0f840738f3b04571b7410cc341036506c641b81b106d6086400884d3032a0fd433487c50561086641b854b0a4622bc11541b1906e06c40ca81231fa906c641b80110a9622bc91f806c833720dc149415d85920aac3e641378d8a00aa03cc24b00f103962a583ff0cd103762a98e6281b704d40298837062606340cf87170ebe0014362802b0f921f1c0ae82cf0aa222dc036813113f901e61508139047a0a6c06d82c503ee061c029818d0e2e01e407286c5005603740ae819f0fb223ac0d883b306c60d6c09b819b13f906c637e8bda81cb07dc10c818680f30a8411e80db00a60a6c0fb807901da061c38b855f02120fbc0d880e5043300145ed40e5906e1b1472f84810056065427480e5003610ea0d8c05300f203b42af810907de1f4c1508139047a036c14d82c503ee06340cf871702620fb445789fd0aa621c40d886c51cbe00aca5181f382460daa0d8c18d0486061c1d980bb000a07cc0d8836b023208641b185b111ce111435841b1896a528c38586a3130206ec0d8417586560382095c40d2199036e095845503ee063438b817505363ffc0c3819d0752036a0bac19d03b628820afc3ef0b55037637d8bda80f3037438b845500f20a6c0ce8d0b1441037603c812a81b700bc05d407985361c5c22a8079030e014c07080db07ca16341958a3d01cd036e0708837066a0a4c0d9407988aa01e40c380530e2e10e406d80e101ba4b4c19580e681bb061c2c1843901ba3ffca4580e7065205d40d940dd8afe160c21c869901ba0b3c036819702b61a640af81230055037641b8f3b0f921f446dd864b0cc20fd4156801102f20daa06dc45500a601e438b80db01ba061c0af8175033306cc19a80e082eb20dc36e82d114de012c7d482ab0465057e21c88370d32057c1688a6f01ca3ea41568f1482bf1a6421c8431106e057c3e48fa9055a0fc20afc2cf00da383418a40dd886220dc3628fff0056065406e900d245503760158195011620dc333866d201e38ac3d982d10a3211cc35f40db80a611540c3871708724b4c1c381f7031a0f942c488111ffe02ec85286110cca152c85d8dbb06d501e602987170b7e01e411e844301ba20ac2ff8dcd0aa6161c336858902aa10cc0ba8a7b033101e60298125026a444409c405388c601c438b841300a6039c03c81d501b501e6231841300a6039c38b807100f2077406dcfff053501e614d846300f2063406d80ed082612fc38b807102be1b1434e841105420cbc17682e4865f1b1434e8d331b76121424d82db08ca0dc46b0832f080a00741b542db86b20b6c8a8449b8d8a34cc34e814721d6126c1b8896485cb04242af8d4505ca24d225fc1ab0bbe0a32029c0530079121600d84851abd0b9645186fb1031014e029815f8536118c038841302be036c0768079031a12fc17281090abe01c438b86cb03561a7420882a10272177c2bd86fb1a7d0b961d382e5030e0ecc01e44bf897e0bb440e44bf85a201c438b86cb1a66206c3af87cb21623eda246c4bf0339057e0ce871708c601c4209815f091912fe19e80e08977087c40d44a39cd20672209c03d000a12ac15080db01da) (ReplayFast.packedGroup 6 0x316222cd25d14e111562188126831f409431f8641054a015c0c7444394be10341ed94f4883b02740878a51097a104e9898078881b2d745878fdd164d100e55e834515ed0fd61a9911e87d702fc9a443db8a7601f2019c55f1e4a00ca193cfdd064d0976ac5947282531b5c09442458ec6271c6d98249223e3814605946503460a4412e835704890f3e57b855f15f10f363be90a28027177400943cb88a2224c42082410ee224846d041c58ce21c8c0e2410b9f8e2e6a040c2991a26312c2af8c832076439c47e8f7b0f2e23cc17582e9010214241e782a5021619120e2c1c50d190f1e64d89fe878b2be4580907718922bd21d7c4090a050ea60b9929f18490e662dc8465072906b60b681ac872b0fbc2d34387870e0e543c4910e872b0e1c2758510870f119485f910f08b10df620c89c486c719cc0114359997a312c47e8be918390206689855f20c6404c6a0887301010cbe0b6884c86532c3c58f8b1d225a2c420d2c157031a0bb47024025834a0092192c20b00d90a5e0e7829685a70c7c557810100223a0c10580850b06168c65242ab95760d2c59e429f83f629da14dc40901090a5e0fd8e83064208bc0bd829f07990a3e0028e6701750a1601f818d025e01c4076824f23fa1ada04cc03f031a02ec0028f070cee4fb44ca82b30e06480430d828f08060262048c06d060e03ec048427f832e0f8444d41cd87d20c5496982cf0e7e07341fc4275845e08c4374804a84cb4ae4042423da7e61d6211dc273000908ce39a81c90d1908ae71a8bc91bc508665ed803c82eb1a2c349867504d200920b9c17320ba05d40734153997a32040a9869283bf11b408d85a683b332f462581b59ea6408a02ac0551dcd062e65e8c81031506c63fa8af0834f099446f82c31bc610744628675114e1a4a0bcc53b02f21f7443d876d1fd626cc2f285e31902237c1328800830309cc0c641798fba30f46f3407d8c36186440b87a12afa0a2c03e82c282e741740c34125854216ba083c3e509c1035664084290ffe2c2204fc109068a2afa01fc03f0535022e420892c80f3387c155405383b650b201fc03f018a05ca01fc0c5054208f43628125007e32fc0ec81b321da039a01fc71700a601e406282a1047a1b140928159011a027c04581b501aa397c6dd803f020e37fc091c40106d6048c72a801c820f02346dd86b902f20f1c083836482f310041b581231b9605e419241778802099a06ac6c502b2022c046905f05a61f243e585530cbe2a7c06a41598d22417c29980110a9637bc3e5412585424eb411e410782ee0c9204fc2a1047a1c5c7ff82a1047a01e401f80c500a61c5c3628e5f013e34cc0a181010c562a7c2d88159075d027e72f827f013e02346dd8107085e01b40a6840106d5041e13f8e5f013e049436281811aba20440368deb020d060604694d7087643bc0acd42b04760c7a04fc6c50d22417ca358533013e514c23492e2824b1b1409289a7093e3ffc13f881100da11f4a6b8fa314c2041c10182d300221a442a587ca807f03140ce81590c2200fa0acc159030206c40d38139021203b42ed80c5033a014c18a81df192a00f20efc0c5031a157c4e1824b03ee0a1437d800526121b1465f80e6836306c4029418180a606040d8c3eb0479069e1f58052830301e40ac80c500a61c5c18a818102022a7c2d886590cae16e40b986c508d61f446b082790d4906060a18173800a092c142415987ca014a0a1c6c51471035672f945328d5031606280ed00a60f9406280ed01aa014c03c871701c205640a183c126260f741f0854b1b9a505c11e8523146606c20a1c2a100a605640ca8837018a03b406a92490e2e08f409b81430b66169c33190710a9611c20a1c14300a605640ca883702e6004416483f082e704240a1818d0e2e014c11e8159032a04dc05d8677018a03b441b824b03ee01e4047823301ce0c146a3830706fa075453c83228287063438b8053047a05640ca8139026e02ec33b8197018a03b406a8837049607dc924812f07ce050c33194170b661d7c0848c4912e6000c07392d30722123a0a1c18d0e2e014c11e8159032a04dc05d8677106e031407680d52492152c330814320e211c42d34159818a03b406a8053106e492403c818d0e2e19a433382970192152c2d9823d262605640a1867701761b1472f8fff0796514c5e3888682b320dc334854b2626154407083f5059206c2062c0d500a620dc03c856b02b203140b986690aa2152c98983f5059e0b24036801104ce0404091818082e7056438b8053106e031440a823d00f2065c0ca80e1026e05cc1e0931307c23ea42a594170dba148c10c80e7060a458452241738ad620dc0b98d47045505ce070819703be0862062c05307d60564029883700f21c5c11e8173018a1b140159313032a0cbc1fa4173827208f40ac8053106e01e438b8275025e05cc194832f0fa23ea432e81a686530ca4197c2cf06290ca636e81b301c215ac41b834101ce0fe418281d5060e196c6e34173831a02ec33b8109065205cc197875f0f5e31244b98359077e07dc00183e907da29140734359906e0fc2197c83711aa0c561f48314865320dc2a8854b0cba4c4c1fa82cf062b0fb4036417381760424227855f031a19dc2ed88370fa21f1c16882c90ebe31244b989791896232c6a2859b082203a4352837d02e6)) (q (ReplayFast.packedGroup 6 0x3464d98cbd12fe010613982a117561e545dc93f500820924702911f0522143c1aa816d14a9033e88785a6819726cc0018c60815f169c2d586630cce11ac2a88197087a1a042c740a9906e1b3c0228553211648aa02cc2a116121ca440089e7241e2bc489780a900b232241d8881c81530a849078af1225e2c241ba83d3042e051439489e712aa1e8c09d81a715e9029e1258f4a8133051434691d704d22122022c6cf0b7e48dc024869101b23bcc013c2c9002100861508021004e070c150802702e601c409c802102ae1ca407680e7008a27247518939014e02a43e9855f0d16026408440a981da01c409d812f049e06d2053c24b036d0266a66824e808b0a8409c8db10079009e1508021014e415c1508021014e009c0228bab27162e5c57f8ba717461f740c180d7136632048e882a1174e26ec4af8bab136632043ff8a0b0b0a04f448589b917f639cc29f811d188e32248bb8295051643640dc40458042029c013804505420262053c4030542008401380a717562bfc19f80a9168d029e1508021004e0114053807b015305cc863920f02a20e7a053c2a10042009c0fa804585422c2457e813f1609009e201807b05420084022802701330d149094045808a4b5c013404f84e60c4a022c045004e00840b990c7241e013c10e8350809f1f744d9804f0006374c17f8152809f0a843ee89b316ca48c45de90ab03b235041ac89710e561cb41b14045804e05cc09d90c6804f0a8401083d31e422c244f38aff160a1ca40138af50fba107c7f589b31362179c2f48cbd189632044728d13123e36248fb9023100219d4339826902ea161429388d3042e22a445c912f026602a4053824715f2404c6eb84231179009e0108b0515fe05cc3ee89b313620e6465e8c8112fe0f3c1508d1313ce2c241228b03070e2be46f68c8304a606c2010c0af008a03b401081ab01ce01c402780bb0cde0264097824f004e3da42b1856101c20a843378c8b0272177c0678e93126a24ec6258c1f17ea25644ba8c1d030a07041544099809e011405d802107a605cc18781ab01da039c03880cb0b2211e413982a10272177c50689c9139638844c1809881970a8433781390356177c17681090abe3e3c730881d053223cc2548c82809f05cc022804f02e60114073813b01b502be0228496806b0a840d5813905da00d4084404f81ce034406d40458542032c3d6802100f60f4c0b9804f015e431c0a080d1068a1f7406b89b3137232f4625891718ce2b0c2ef80c5008a46f20a0c2a10042013c0b9807b07a607d4057c2a11612279c57e8af50bbe107c3ee8865075a26cc4dc89bb023a1f4c5818c4b190237cc5fd895f02d615f44018735204a05044698933015e1c2458040d185a21b44231404f8542013c065caf716ee3bc40a88b28809f1eb4010804f068a42d40108173009e431c09d83451586177c0628ac713be1f7433789b31372047406b82f9239a32f46258c8117f607042b88eb512ea322c43540c58bbe0bd4178885b1b55013e150807b07a62c2457e85df0fba26cc027885480eb05843ee404f85422c242ef89bb12be40944d98c81100626e45fd8c4b15fe1cd438f8313023a279c3ca816115f246fc580897512661dec883807480470b4400f883708e609d40ff81e515450086011822901ce0084070833d033a09cc06240278fae0bcc17a8c52804308a401180bb01da039c038817302ca00842af81090b722a7c1ca815f08ba118407080ff00220cf410283c103390086150866f01ce04e4451896704660a8409c80ed0cde228c49a804f119a270c4b388fd12e622c40b9830f08f2039c3ca802122a6009c0f186891001009e33780e1068206cc3749031003e0b4438b875f0d1a3c2c94a4021854219bc09c819f01a2033c06582fd0b0a1a3c43188c511c215cc01380211aee0d3c0f681eb0582088a0b2c0bb05420bc417a82f305c60b843eb866f01da04e46298165004e1cd484b822082cb0a843eb82f502ca04e20b5c5e70921059669785e91af1027e4ca8bff005e0a5444940578c3e20740b58ed68047100c01192d70899008e3ca863b0452113404f805700461f7433789b3137232f448b8c6705f232046978c4b197a25c41a2804582ca2aea011ca0f16ba107c3ee804513661f4c33a8673197a312c6408d411b2a3ad40114057854218ec3ca8a1f16ca48c45d9866f008b1f7462889b31372071c0e08cbd18960d6448b816510e2015c430892923f60d14022409f889a08a404f85b90aa601ec7c0883720620b4400f875f103620641d3861107e20e3c332409fa172035c3ee89b3137226c465e8c8117f6344c6338eb5068a027c563855f1f1e320c49942f98fba26cc6408eb5197a035c4fa852710e24734171802705f22ff2226c22904e61132012cbfd1af609ac012444d85422bfc5808b090fba26e45fd89751366402464091d513ce0c4c83b8a0d296a200440d8819188217a4134889086a342e4189834515922aec3388d86845305cc0d4807b092d06a60d480e701b620dc168847306a106a60d4804b1f020b443688c58835304ec7c040fd842a0832019cb81163a185401940c59bf6067c03880e7025e03b412780c5031a038405d8005149603f40678e8b12ce25bc2b18561089a307c4be8c5717fe1c143818e93035213741144473832a0f0c1fb44638096) (ReplayFast.packedGroup 6 0x5cc992805f86da016e23a80e6804f008c0b99325218e029a011c17300b6017c07380e106820cf40d9819d05a220dc011802703361b7419588370eb208140cb9313015a0fe2011c05b00be039c0118109051a01c403a812f04e60a3c4b9824b00060dfa03ac02101ce038419e819d106e0d040d982d1003e16fc374807507ca0d2203ac83702e60b4423982e280bf016c0b9805f16023e0403d82d1106e025c013819b0dba368c03a802f074e0fdc1f88205032e04f4818893e812f016c03d88371f02008c02f8af915662c040108aff23aa1f744dc891717f625d49de80970c220f9492482730789025e31d87951e0e2c0c0548af5089e015c04b8ed680bf016c0118345158e0d14863807b157e20dc168817300be009c0cd8da30ede01d416089731a1200bc55d83a7040a40c203ac3bf01e1017e1a28021158a15ac69e834513be42d431d82c107021fd4564405b8046016c05d810905ea06aa02dc0230f2a01ec02f89e715fa2c047848af900b62bfc7c08ab305a21b7403a804b15ea08dc22787dd00ae3b5c0f4881d137226c40758bfb1a261ab414c861280eb008c02f8b010f2a016c57f8af915fa01d47c086dd086e432c057407595f22bf4853807b07a601d4201405ba14e279c3ee89b3137226ec6588bfb12be016a02fc02300f605cc187834503162afc5618ac70c2a026c02f8aba8137026c057cd531b45026e23c8615068a42d41e987950e7243d420185df05321fd40c7837e80df0bf4597405f80ae03d2011c05f0046039c24680e702e620dc070834103660b4423980b301360082011c05f02e601ec41b8f8105a201bc85380af0dba009c0cd802320ee012c88c8f331f5201b43ee8717032e1af2037c05f00f620dc0b98f8105a211cc03780b38dba066c011804b22323ccc887801100da152c1f688ae8047154c2dc903106aa008c34d82f680df017c03d81731f020084067835080bf017c05d80b302e6039c070834103660cf40ce82d104ee1b740d5828d04960dfc06180ed0bbe01bc0dd8275047207fc025811b06aa16c408080ff0022105c19f40c3851a4724645837305be03842c8856b04e6047c0c6803f009619dc0178801142e0e9c1da89c90376391c3c888d111820c041fd80c310f902ce02f80bb004201c407380e1067a06741a081b30ad606ac0cf828d0b2205cc18780b5025e00f43378c8b05be000c1b9897312ea47243cb863311760b844e489c311a223044718569012a2a2c48d8bff018602cc18081c92af102d61aa85b50b4e4f1c08d405f82e606b47c0807b05a209dc36e80c5160202d402f804b01de446408d85a70b560404a30405f82e601ec7c0824b05a209dc36e835500be040413980ff08560cfc20b9313002239c40ff941d0d3a095c3d282c684ef07ec412405f80be0d0a05ac07b1f020b4436e80b5009608dc3ee81e913722fec5ff89e8818b06b4125834515862b1c13b8403068a42d42ef80c513be0dfc8f789c91396322c4ee91c91272260c3c8879720a623fc13083598ede19dc80a8da1048621021aac45d08c24c4c72342779f0201ec0b9827706a30b0469e418f8006256483f91f3031d06b603d83d302e60c3c0c589e715fe429c8ea8afd16021f744d989b9197a32045fd80db19160d3c0d689e8869f320488391c90425062e1a28ac5216a2b1c33787dd1366013c0c5405f80f6017c0b9433f88ba3cc2100c2012099009e41b86dd05a211cc013423b833a07dc11d8e68866f050409f80ab036234240a84323906e039498983f6804f1ce40134035806a03b2188cb7102c22e0217fc10105750bf659491a902c22caa17cc853005d0bd66a9818085e7562c5998b2b15aa206440e829919d64d8c39c90f5164e015c19b88f285e326e45fd8281850248b2173c141036a3c1c0a840b5a0b6120c3ac80b5081601b213bc3bf0dba391c78d8e830fea127c13b87590712340477f8364835b00bc78381ad17fd0b8e55182e2819f033c1df82a108ce391a057c0af00410b8e168931304ea0c8c1f88473020a4a9a057c09b106e00842d983e507de0e6405742e19d6a38d479485848597290c40e8a93030d0a8666993c721b9035615080d485830a8421442958542111a148c2a129050a2e15082ca85070a84188427d854234c2124c2a105cd091e150875a80bb0a8402e424585423fd2119c2a1242508b6150949e84530a849184223854242aa110c2a113c50816150943c83eb0a84a1441ed85420e7a0f5c2a107750796150839c83c70a8482241d985424efa0e3c2a120ad070e150893083830a847eb41b9854235420dac2a1275506c615093d2834f0a840e1418385424fd20b2c2a12655057e150942a82a70a848c8415185422ee20a4c2a10291051e150814682830a845d9413f85422d9209ec2a1074904e615083a282670a845d5411d8e6a08b2054d031257602a204dc3e5106e16cc06b83ef0cce198c92481970a9633cc2388e2d0b1d016e33782b320122bf465e8c8101b6026c57c8ed50426016c8f98057125e49c2026c2a117660acc3c888ad0cd624945dc93d30099036e39a880104d21a32067c5b3278e033a06bc5b3072902a62df801f246e1e02013c8370f021f1c3e4854b004d01163eb82eb1906224c3358797124a211425c8406807316fc3678553008a02a4915828304fa1f3c34881950071)))) (q (q (q (ReplayFast.packedGroup 6 0x45820adc00307ca065c1c980df02b6163473f845481cb14d400140dd800620dc034819707da295c0729312801b000c445804904e61b6c06488370eb2291406e828707d210d4164800d0a06147c3c941b7800603247b183e50eb2291421c8c05021b140c14d858c819b1b6c0c88049019a000c02486db25a62914706842b096604340db869c840b000c7b18759148a10e420590f50421075e1ba852712ae0e6c24341d380060724522806b063a0c7c08092790996076c4f841cd80060fbc06a8093039a01a41c983ed060e310c05c8d9101820dac1398247082e36ea0e6c00301260fbc52283e904e653d41d3831f039a03fa079c00311160fbc06480f31ba2024c53881dd062a22bc52281cd9b96072e204836a835326e473981a88393000c033839327e6310c16a41bf8006222c36d918f009229c4215845d067e357434e84ad082e4b4c0dbc7bf024106b60018f63231e29145389261081641c420485a31f39066e4dc8e73033606840d4d3b529e9068654180028337000c0ed830927e22a0c205934505a5063e001888b1ec61d64245418b80062ccc1e9958b19da2cdc44582f282e70214a45409f8eca49b2022c8730cde2fec9de82eb190647c44ee809f06fa01120aec27305cd04f630881e6825b000c2df8254823b16fc0b3411180060fbc481903114620c5207ac003106e0c4c1688163039a44c407340f1804242d409981410cde31ac31d80d5027e08a40f1826b04e606c41248151252a112439081a111b6229449491df039503ae00180c9106e11cc073c71706261e043e640d58b722a7c9598394812b0504099866f10fe16449e382d10236025406a85a70e2e03bc3468d7b1b121ba40dd94c5126e08c204ac21702660504337830f088a0d543568095027e06840f140d58236169c2d880ef02021ba43c091e481a304745d340cf87c614aa063c837000616cc4a48a9f018e4c4c1e086291a96518c3db85fd03a64fc2063c003019216cc4a4831d14ae01ac05187b702ba443a020c0412225031600181d7039e48ac19240b38816457a04bc273009901f603e805f997a319c6408273062637ec506805f10022e8c5cb8ba506ee0dd415985e305f101f6599828115a9016e02d802300f7000c65e8c671902022426b8273062637ec02f880117462e941bb837505660be202fc003190232f41de8bad1736036c1a7405b80062cc41de922c80472d244f98b47164a2d143ee89b3137232045fd832d069d008617780038042000c24b402180f6000e02d802100460344001405b84e6017c011802102ae000c0b9805b0366483c0fb828d01ce44bc08480710e52328404d877b11860dcc1e9818d10de137c1618eee80bf000c0b98021018e05cc00180cf00bd000e01080bb00be008c0ab80e7051a038404b8109018a03b42af807d025e00f47c7876505be000c634894312e619e433d8ef5225e044203ec02101c2039c02f8097018a03b4011815700fa1a0c23c803d017604242af8f8f0eca067c14682df000633744a185e71906206c12988691392241449c8235084a325a04bc24b004202ec01181570eca016c0d98097025e017c31d80e7051a07dc0018997103644bc1db81570eca20642c8828d109a02b416b409782e602cc02f407d8042008c0d3405f812e05cc03e802103560354084880d00bd0356010809700fa05cc063c33300bd025e010817300fa025c176805b0366483c16581f6812f0084146802302ae01c4394807d035605cc0738097025e14ec02d81b3241e08740fb886f06e63bb204bc1730042533402f407d804202ec0d5802302ae069c3b28059004206ac146802302ae1d9407383d3012e03540fb812f0006031c29d8ced132e01f440d40d5804206ac14680d501da177c01181570eca05cc073819f012e07dc0db81bf05be000c4e489cb12b2206c0708939130606148978c8b074e21a482987911c8e23fc19f835904be063204bc1730042016c04b81b281ab008c01081570eca06ac06a802100b10356011802102ae1d940d580e7051a0f4c12581f7036e000c063811f132e04bc40c83db10350346139886f0496008c01081b703ee2f6c8aa8186818b0084084824b0046055c05d8765034e039c14681b703ee085c053800317b604bc4b9844f1892026c8978ca1054d02b61398134815336741c740599a7e0422010c0a900460084853911302e6431c8aa80d10fb900860b980ad018a3e0457c80a900b2008457b838b178e470422291da80b302a48aa856b0152008c5828aff0fba26cc4dc8feb197a32047398058815b05cc7c080a9015a0ccc067c021018701dc20940ad818602b2065cc8d13f5030e05480c302e6031457e8af911023e02062c1730152431c907835081873e0401180a902e6483c10e833306fe368c19d87dd136632f4640800301aa23e4a229389160a178c644839b223d02be644879722121612054c0a9015b42e485340a981522c041a28ac680af1f7402b89dd056902a605780ad015102ce2dc8355072902be0548001068a0982056c00113d102a60118b0501961f72053c5bf06f5026e30f83b71039025e1df82a11c8e0f7c20b8467067e3e7423f407582ca08b40a04027a83226e45fd8e7310324e9c0b693a511de0f6c5bd82b5089e04b2011c023092e01ec011c027004606a40b9405b84de016a013c0270046) (ReplayFast.packedGroup 6 0x2ccca5a8b30809f016c7ae805b002a000c06380f3009e035403083ef01ba032441b87dd136632043ff88010bb60d9c33481d705920b3c1f0811500da0c741ec8231041d075e3e7915d07e10446633899f0131035e58883391579016e001805b111600541f780d70222012c07a8003002a012c0b1888b05a220dc3ee89b319021ffc40085db06ce19a46a38195074e52e41e8881b00fe0ab413a827f037637ec8cd93bb18a20ae2088c8370221035e1f788370b660f9406b89031a9633cc2c341bf80064f1c08a910f018e037402f85db07d20fac749405f80060374168832300be0f641b580b91b9601f618383dd063d017e9e0800280b7005400180c711160b44075883701aa1f744d98cbd190220041b382731a8e37ec1d3881b245e4eec6c482b8802b00547ae8003002a017a01dcab706722c2a00ac1bf00b60f4c3ca807d0d0608143ee89b31902033c17e82730622005401d834d082900ee4d98c4b02b6320488391c90076185430c956503ad00ee01d88190bbe466a153c32d042501f60df87dd136626e45fd83d300f906fe001805b11160a9c5cc8b97165e281c5bd87dd136626e46408bfb065a026c1098421037e2daa153c0031116016c1e981bf054e1f7413989b319020c4c15e8dcf19162dba153c2fd0fb906fe0018089081606fc087829f041506fe001808908160b4437484330b1a161c0df8303134209d424c81fb010a0996204840e837f000c044840b086616341328409278e103c22d938126260c5c008405b837e016c7ae41d78ffe075c40141bf8006016c02fc2a711161f744d989b917f6017c090cb1706722b0a02fcc81220e47240908339163627ac02f8b18824347246409107158e277c562805f99160b7202dc00300b60a9c067805f031e09cc04981bf14e203bc3ee89b3137232045fd82bf2626045418e82c903d204841b3880314c6177c5ff8b6e857f0f7c77b405f8fba26cc4dc8bfb00bd033e570834d1585016e001888b054e033c3ee89b917f626cc9e3811505a20f4c08d805b01de169c2d584671c8e03fc18d81cf04e9045686e93808217000c2da80890a9e10cc17b40cf80060d54374888b278e02d408d85b1020200442828549019e0c4c08a875f0a46042c4e18a0d1002176c1b381d19ad60daa085c591183e07445cc8b97021625d4197881a83a335bc15e41158006033c16887cb0a56054c27a841726924434aae408b8fae0bac1748dab1ef615d408a84190116074215ec313220e283440085df14c6178c1ba91c913f60562067c77f019d0a9e0018b3307a60a9c4458ad505e21f72153c3d30fba26cc65e8c8104e6092214bc003040631d4993804b052e03fa05ec003054e1b1414389a700da037c15f858d086202f41048e7f1ace4b1c34b426188ca101415e4259836a20720acc52710a6121a093c0030d9e1954130860d00924b4c01b85370f1a0962091c0030d8a3a4472f94a30d8a0a1c18a8fff1cbe048c0ac40bd824e02f422b836b274611dc0be93d8856b51f400141f9828a26cc4bf81f880f3000c0a481c9148a102c105858d083a0212015c2c107860fca00dc2b30d8a0fbc00d802b056a0dac0938758806300c403c40fd80061b1414380fd00061b1434e94a31d220b94160830701720dac9d18637058705f49c042c180061b1434e92d31ad210bc81a878304b21a4215ac6c50d3a0a1c41b8137080206540f984e900d90ace00186c5253d039600189a725a61b14143806d01be39fc67a80e5057e16342c48431024e043c05e8d330b460b6a153c6c5050e2a1444f83cc851f085c1478bdb10362a4c153428f80420c4c80e922926ee3654147406580ca37ac158c9e1055f0c8418f85b107863c62153c329283d0a86044800282f30c4c5d28bb516be05e45cd4079800603240f3840107fe0aba015c8370036115c2a884f50cd20654015403180060fbc41b80c90cd20654348803100f2295c1ec90e280634c3c0184249862623e45068801028a2cd4598867123ae0922128c003010e235c9e380890f0e01ac2608715053e094214dc77d0da20b4481f84ef0f963e6c7f342959ba600843ff8801028a2cdc5938b2916624744147c41f02e907e63b18e05223e0d4c0fc41ed941a51140f6938b199a298c1fa91dc850f32fc00141f3862a10040f942818d9e1a440158ef302a60b24167806d002213fc2a14177906e06540bb4279803e0ac46184039800600e4043903081c7038c001426f800609bc0c886cf1bd64c8402480d913c24e0213bc6cf1bd63f9c29b803708be0962137c6cf1bd61194a668d3305b509ae5618ab51a562afa130c0030d9e37ac04e9321060a14dc0f082790241097e9aa800284af000c59883bd166909260108b3101b6234a123c271000506b606081ac80a7000c04983ef01aa076c9c193c700a64fc493c80b90aba0fa4403836a831f06dc0c78204846f10e40358743035e05ca11ac2730006019ca7a83a716fe4b6418e4231811a0ffc6c0836a840f53c4a798207292e53d487f842110a637b410ec2950a1505ce00189530d46076c0604001a92e4e9c9d2800112962e6a048c0030872102c2c6858719c6301425283af010901a6001806900ce065c1c9809082b70f1c4fd400d81ba0032072c15b01ca1d6410e8003087210c434c8172843b000c1f286a30b1a28f404285510812)) (q (ReplayFast.packedGroup 6 0x962030c40b042100ce00382b3008a11e4027819100661df403040338012048402a80d70bbe26ac3ca8313141a27244e189cd1272345c4af815b04ba00cc13586710672022c6fc8b1280c31b44030806308be3f9a031c00305a21b4427792d3004a3d4489f8495044e1f2c1868d911e55018600182d10da213bc96982b326b60804a0680d9113e0044036819318be018422f89d708821eec2594061895e12c43dd84d080b70934001404f8006009404380890006153c219840b021901160048f5d0006001c36882b305a2011441b84810096058c10082390f9e1f44887877d0d22054c1c19130808b001c01286d1008a012c9ad8201001603bc0ef801118321222005c05b0006021c16882b30da20224027800b00221ae47e6842d04c9016e001808705a20acc368808900161ae41a1400b8006013c72c87cb010a00b427c800b0b19013e3c185470f95011600386550006119401282d10da2013c29b804502f63f340b88b7f185241a492e9359044e0c22027c04f0575015603183392169013e23283df080a011634884e2804b000c0fe88dc8013001c00493251ee500260018007004a20dc0648029008a0024362828701c601a40368759042a1f1c0f3878305861a42026c00304ee0a0404683c32702295c877842708be4842014c003018e00a4209808d0f0611b431481431c020ac2012c007004a4c940228009019a000c362828701fa1d643a5823d072608347068307016e02e41e181bd27a20daa022c003000e3d8c00489a7148900260039325001e4c940044025804a001a014c6d1299a0b442314025a64a0b9436280238012003e85b834d2169002600187dd136627e41de827326fd001e004801700123dcc0048023001200a400389e50fba26cc4dc8bfb04be312c0ad8c81001e0d2c5928b4716822cfc196809b0049003e625815b19022adc55f8ab9158a2af4196800e804b3004109400f98024654109400784be00240078029004227942c882170c761f744d989b9197a312c64088e517f6319c02282ab000e0d2c2498e17156e2af4337841f1b2a3dd41d5836f1b7e02c4012884d02d20d72003c0210fba26e45fd89b311ca32046258cbd164a2d1c59f866f183a365419684210162084c4bd8853000e068c40e81691179011613985b906f235341ca40298012003c4f28003008a4d5410b83e5009a0aac3ee89b9122e18ec3ca804f0696385c55b8abf013600a2027c0030fba26cc5a383bd04e60de2026c0030b7e09544a481fb039e06bc1668274808b000c2d98a9f129203141828139059a09d40fd81ff072d003e0048f73001e0024011c3fd069642d200ac0452399003e001800926aa09cc011837906962b1ca8c8ab68013003c8d490b5069a0ce485b8063002a0134027805b0006088c055887f05a220dc23980c9216a04fc0a0888b026619bc63580dd00ba05440d8833700aa4a0c63489730e46184417582e91896079c2ed800880bb1e0479587cc80b7000c445813f009e21fc1148003009e21fc445813323521e540df8273126a24ec0a88c1f17ea245c0788a4a809f000c04485fd02ce031c168883708e60c8c327804f238600441ec836b27f201f2027c1050106459caae826d06d50136001800f216a0ce41a690b7028242cc3ee89b917f626cc4bf888b026619bc4ba91a92392025a00ac003001e050485a834d216e222c099833900c60b448d48c6b002a20dc2399031003e1c5c3af878102a2013443f804f0156088c02ac66f00b6187430f805512e6336494a81e904ea06ec6fe8c1b05d60ba44b3897d0795015665e8bf700a9016e3378e8908a6114402a894312e6166494a8cef1045015665e897f11fa1a2c38182eb05d20152027d3c70835013608e8002802b000c0078141216a0d3485b888b026619bc19c8063235231ac1e9879521661f744d989b9136226ec65e897f17f6257c4ba8c8b239219ac026890f009e21fc04a8014809f003c85a833900c60d3485b815d06aa042a00ac0ab036a0204653400f80b63d74001805b009e005406480dd001e1f744d98cbd1902017406980610eb22914a0b83e90ebe32140f340618006032441b806101d6075a02ec1b713f206dc633856b0c7609cc02e8dfb141a0264400400f80b60054027800d00be034c00789f881a7000c06e883705920b3c149831500da099c0bb83e700220f640e8400f8042017c3ee89b3197a319c4d88c81189620dc31d80eb08e61ffc40085db028a0d9c08883f10ada179c1d383c12626206c149800f1bf6095caa780db11fa21cc1a682eb01a5017e00183e50b7e04b42c385890866500202dc00311160b4400a883700be016c2a986e903ae1f72054cac706722c6a03fc00325a60da461894b9055a112a02dc003002a222c02f805b05a2013c41b804b0fba058c4d989b9197a32045fd880106ce30c46a3819529720f4403f82ad04ea09fc0dd8dfb0d1a4f2a02fc00305a220dc38b90310096058c07a840101cd016e00a804f0006222c16880eb019220dc02d805f0fba26cc64087ff1002176c1b381e7040a351a02fc837003e40c43af80a9003e1d7c41b820f1a8e4c4c1ff805e841f0b44191883707ba2064308805f087d075e4d98c8110020d9c0eb420587fe4c4a02dc00311160b44075863b0ad602243ee84d7136632f46408c670ffe2004514837504d2) (ReplayFast.packedGroup 6 0x40b406f804b010a05bc09c40078002005c003800904063b8c63a813b17e61bbc0bd829722ce11bc361400986c20d2c1194001800e002400c92631eaa00043ee800f1366312c0ad827326fe26cc64090ff0e363c7c0fc8e5a8003000c0048f5d004e005400080190126104c23686290b6249e407f81dd082e0c541b580b91b96053418340278032009c00480391eaa001c931800f0fba26cc4dc8c4b190239cc0ad90ff0842474413994f5292e214c650821c80732b6c1a68abc8067000c52281970469009e00a80091eba0064000800703990006003800924c63d74007801500320f4c0a480cf0002009c3ee89b300de312c64080cb220e43fc8e4912f015d009e20981d308da0e9c5e886c9103a03bc78040018fba000c0038009003200547ae80930292009c067800f07a626cc0378c4b04e6032c00040278006072452281d314e2341c98940238006104c314839900c9006600180090092003c7ae8f63002a291403580190bfa008c15b87dd136626e4640897f1ce62fec013802d800618347b18a450872163404284091f3a11a498993811c3e020c292836a804f01ac15b80070872135c060823704c653c4a7a949729e60edc1da90ff03b23aec285837706a646149008a228047000c2fe85bf013a416c2a6838d025a41c46cd81d50cca0c1200cc003002a00247b18a450872001c00c80610006005404e8007001200640678f63148a003c0c580910e8a0004a788d3f13fd00660018f5d1ec6291421c80b304e606b403c84130412023c17d4015804600261e98007042e002431d80150032009c02a80d700761fa415a89ab0fba00b43948feb136626e423c8ebb0bd2179c65e8e7306ea23e489788df0b0a1e6c43d892b0ed6011a016c0210fd2035c02a89ab0fba1ca47f589b31d7617a42f38cbd02ea107c04080a0804f000c00c8015001218ec003856b28fa01544d5803b0fd21ca43ee89b31fd63aec65e837706ea48d442484d7011100660018015000e51f400c813b0fba26cc65e802710fe08a41398182804f000c00a8007003204eca3e87dd136632f47718c4b042e320414a83a7103609cc5069445245217a414740198006005477183c311ae31d4a3e8009000e01dc128829f22ce0cecaae830706120d9c0dd8ebb03c9005610b83d3000e005400c80270152035c3ee89b313723204739954b007610844ee87e9064e1d9404f91d113d6206c2c288df11321e82013c00700e9006600a8009042e001c0548027014e0684a7880190fba098c4dc8bfb29e62f6c2068057094d006600181db0612037c2d9896300d6022200ac003042e001c1878015005a00640a091a9222602ac02b8271027d0066001802d0032005462192d304e2135c00387dd136626e44d88c4b190239cc5fd827302b6081c131402d8032005402980088033000c00a8c4325a60e4c1b3830f001218ec10b8007014e10e401c81730e2e3aec0a091a9027e0a0c02b9112802b00240038bc10032071c3ee89b3137226c465e8d1318ce00b4110855f00660504099866f002900ce3ee89b917f626cc6408c4b1362300465e8c67190237b404d8253175e0a9c5d3402d838e1f744dc8bfb136632f41878217278e04540468505083600b40a08133027e091414881e3045a277494a816d022500b60e385050fba26cc65e8c67190209cc1ea94f5288a179c1cd40198006001c0048f63011201ac2fe81af00e6012ca4e820b0b661f744dc8bfb0032000c0038089001217f47b1806b035e01cc025949d04161f744d98cbd18ce26e45fd8c810b6615ac31d82731bf60cec9e583d50132511200cc141048a09f40fa400980120ad400c802d000e09cc52f93e32b160ce4135402d8032085c1e9802d00aa04844d587dd136632f46408273000e38d419d824914be23e4883832d239218640ac8178805b0064004800700aa04a43ee89b304e632044bf81ec8033000c004800728fa3b8c63a83a7078603a409d87dd103a26c4689881b0ebe0064306810f22ce4e94016911f04e60e8200cd30f267d002600380190242552c30a800916260ce455f4009800e006402a8027048e1f7400480070032048402a8027048e1f744dc8e73042e0f4c0d0819b08862cda013c125067208ca00cc007042e0f4c187801900661f74013827329e100e621c80a302e500ce001803318864b4c9c181db0032001c0a493c7022a02349fc803901de074c93c83a718c500e608a840b07b2046c1b540338042000c00c800700960c3c10b83d31782070c03987dd293a26cc6588cbd18ce00cc1108027021e1854122817f02c2176c0e3820b011100ce001804b00e652743ee89b313722fec9e38115023600cc077945e806725fc65e807b008100660018271000e070c01982210c2a0062019c00703861f744d98cbd18ce2f048e489b917f6320423c830f042e16449e381150a0a02d40e381c113ba19ac3cb890f006604cc889824503ea19bc66a94c502262ff2019d1c9220e373c12980d0801309cc0d481ea800f002400b80091eba000c0228009000e1b441688033106e00e402581630f9e1f44348807f010e14040ca80fb1fb500e6001883704f240c400f803925a61404031c1770d2100ce00382b3004a0114004803300c60484087807d01ae177c6b78a0d0ffe1c5c14d408186722c3a03ec0030542102c105406382ca))) (q (q (ReplayFast.packedGroup 6 0x43b28135031a02d401e4003801600040088187035602ec3b28059000a000404f81a7086e02ec08f80b30b6a40a434a81b3000628442ed81ef0e2e1d14759825a8023002c00280010292069c05d876503920224008801305da2062009c0051b3a074a008c001001606ac05d876501660162005c0050002055a002c24b0002027c002803f031a004c008821f001603b400d81090abe06740fb82c506de4a3c73489c913862304471870106b5001600282a3003d0046000809f0142006c084800b01da005c097801f000a1b141438011062a157c009819d0132092c091818d007e07dc3ac836f07564a3c7ba8e69026227244e186110c3e18743af893911c628bc60b815906d608fc08c835e802f004c00b801f000a1b141438d5d00da0044009800b056a026401b853703e604ac6dd80492421006e00d8013002d006e0058005003e1b1400d806f0022004c15a8143020218ac6af8123003a016c3ac401b802212040024011813e0004009819d001609cc01f80ed0356177c3ff89cd12be007c00286c5028e00c400d83c900421d7c25d811b0021008604f8001000a007c3628013028e002c0ce8273007e03b40d585df0ffe27344af803100360f246998fb7214651ac3e78103044a0142008c09f0002001400f86c50016004c0ce8273007e03b40d585df0ffe27344af80311a66051c00d83c905fe004200dc09f0002001400f86c50016004c0ce8273007e03b40d585df0ffe27344af80311a66119482391510ebe098425d40138002004c0c38005003e0acc0cc40138036004c41b8005003e1b1400580e3011601bc0348759026e0654015401b8016001400f86c5002612040378029050e0c54139801a80270004050809f001603b40d585df07a6001400f86c50f2a009408482ed0abe1274010894312b224e414c8c8321ce485c009847b0549009600081ab0002027c002801f05661b142c8800b01da06cc242824b04e60b940fb818d007e061c1d98dcf103627243af87730eea236485890a31e4a01bc0f48791014a0c64444833501ed007e012801f002d0096000801f033a038401284a08063027c00080ed0356177c08482ed07ae00d200fc001006200e402180e1003e012c05888370016001436882d1012601843e7831500c5007e00080e10062061c00f83350365007e01c800504e6010c0058279003e40c400486911aca05da021c0010072038402181b3006202ba021c0050902012c1f788370da20b4404980610fa21f3c18a8691032a45b201cc09f0002002c0218001013e028400580ed0356177c018818707a6038401c810905da47d468b8020807300040188005030e1194367824b03ee36d45ed40318002002c0028039106e0374014808b02124c9430680d3009211cc02e804d050a176c0184039813e000400580390087093c0d5807101da0eb40c04039801609bc002400b8072010c002800b0d8a0ea2021c0050016027412580bc80730014005809d01c9005603a800100e21634923841100d6292c0f08bf5002a272c1b3828a8017092c00080e1007206cc1a38001007206cc07080af0072002c00280290c1a011c03a808b000a0f9402183c126260a4c3c18469082e14aa021c00500520c7c040808322ce05f40e540398002002c0708039033a009419881868073001436882d1264a019441b903f0fa2154403f400b8002038400581b3068e002c01c80010162038201cc001001606cc0d581f701c2001401c81090c1a011c09380bf025e09cc000809f014201c4021818d053a0154115888f1226264c65383a707620c7c4e480e91d46045c0e2818910a500e60028413011a1e0c2368e01008e4fe403a83df057e105c2c0836a8017002c00b8025a64a0012005c0050da20094027804b04024d6c005810f00f9003e0078039012d0016125800103ee0014006c0a70339001600080b7017609cc0c68677000a00fc0fb80b503560034a9b8186801b0004042810901da157c05180bb01ba00340458089025e0fa409e8faa816f00041398005014607dc0c784aa810b092c000823b0496000404280a3017607dc139818d007e001405a81ab01e612aa05ac0010142027c33b80ed0bbe373c40d89cb13061c14645824306ae21a443a8ddc810b000407080a3031e00040518085016306cc057c335030d02a605580a91e0d02ae04f80a10bce17a42c240a98c3e18743cb40a784e600040028e688147092c051800103ee061c1d980bb04e600bc0c640a38002027c05d807104e60634002805512e6258494a40a18002067a04fc0010519026615a86c50efa053c86583710d75025e043804108b101ce2d98073056d000e51e8002812b310c001409382c6000a048c2fb00050086010817e811703240014089948a000a043c3070005021644580028103295c001407b9b22000a03bcb7f000501d6042800280e72524001406f9d22000a032c08700050186a06800280af4fcc0014055877a000a023c9d50005011696980028083024c001403ba4f2000a01ccc870005009e7b180028033311400140158616000a007c385000500261c88002800f07740014001849600047b980030002002400381db2706310ca3e815f02aa279409c925d04f6003c025843b045e1f748b981e913720b641bc400f800609c400340098006000400b800703b64e0c1388c430372) (ReplayFast.packedGroup 4 0x284001809f000a0024009829d00e221bc0068109001e04bc0d28ca100aa0f944cb860d0e3a447c1d3886907363b8c47f84e7002a0fec25b400f8002002c004800d0212017c6fb81aa801b09cc0018001000a002c004809f00e221bc061841303560f7c74e812f0a76251402a8996801309cc000818c8007000401e8001001a0004002809f0016028405d8003025e1d941398135031a07c400481b3001e061c40c8ea112e63884640899929ea0ee4846871d0f32396c78f8899015628a2007c00104e6000c09780bb001e0424008803c801f0014000809f0016069c0018009017604bc139818d03e206ac0d6800f0399002600280010016027c05d8003025e09cc0c681f10356069c00c81f70022042400480179fca061a008c0050002027c00580a1026a063410d86771db200bc45f897280130254004807300a5000e00280010016027c00180bb0eca069c08380ed002204240098273031a005c0c3801b03ee00640d98ea112e6388464089990ffe0ee484680a880373f74005401784960004002809f0142002c0d38003002609cc0c680bb048e086c33b8011021218ec23c876503ee44bca7a8033013619ac45f84d7125e265ca384013800a027c00080ac8023000406a8187001600043b28218800700040d580bb000609cc0058005013e)) (q (ReplayFast.packedGroup 3 0x4005809f00260ad40d9886f001e4ac40ce400f800a09cc0018027011201ac2058439005a01cc2098079011e0824048400d84e6001400081f710de0a7400680ed0022003c2514011800a09cc000800b013e0284004801310de04242af8ca10136447c12989c9139623044c183570e09003e139800100260014001809f0016002405083d301da0a74038886f08260f7c23685a7001e04bc077824f225a05ac6ba896717ea32f42f4897d1396265c3828023065a490c120821711bd003e1398003000200140058009013e0384038886f073206ac144926f0bbe38ec0c2400d8002001413981f710de128c13980010016) (q (ReplayFast.packedGroup 2 0x328489781ab0082447c009800300020fa41d383b7063e387c15480830526072c052401380060ad4044804507da015c043807b0296004c1e093130526105c1b54013800a019c18e92d900ed001e001841307be11b415785a7008200ec07c80ff000e03bc20b831506d6372c0a5814d010d003e00282730006) (ReplayFast.packedGroup 1 0x200f400580010012005c1258273000200140fb886f0946001413980010012002c0fb800d001e03b443780070212004433e867f1a7e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472829 : (runProg 6 (evenMask 217) (s2472829,get4 s2472829 0) p2472829).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  intro h28 h44 h45 h52 h58 h59 h63 h64 h76 h122 h125 h191
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2472829 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z931,Z3920,Z931,Z931⟩,(R u1 Z1650 1),Z2368⟩,⟨⟨(R u71 Z302 71),Z3412,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1102 70),Z3989,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1821 u44 44),Z2511⟩,⟨⟨Z519,Z3627,Z519,Z519⟩,⟨(R Z1294 u58 58),Z4057,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1951 70),Z2713⟩,⟨⟨Z735,Z3805,Z735,Z735⟩,⟨Z1500,Z4127,Z1500,Z1500⟩,Z2156,Z2836⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u28 Z965 28),Z3936,(R u28 Z965 28),(R u28 Z965 28)⟩,Z1710,(R Z2404 u45 45)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3472,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1146 71),Z4005,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1840,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z609,Z3665,Z609,Z609⟩,⟨(R (R (R Z1372 u89 89) u92 92) u123 123),Z4074,(R (R (R Z1372 u89 89) u92 92) u123 123),(R (R (R Z1372 u89 89) u92 92) u123 123)⟩,(R u71 Z1999 71),Z2759⟩,⟨⟨(R u1 Z795 1),Z3832,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1530,Z4145,Z1530,Z1530⟩,Z2203,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3317,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1019,Z3955,Z1019,Z1019⟩,Z1744,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z422,Z3531,Z422,Z422⟩,⟨Z1187,(R (R Z4023 u45 45) u76 76),Z1187,Z1187⟩,Z1881,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u6 Z650 6),Z3716,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u28 Z1389 28),Z4092,(R u28 Z1389 28),(R u28 Z1389 28)⟩,Z2035,Z2784⟩,⟨⟨Z854,Z3868,Z854,Z854⟩,Z1565,Z2261,Z2902⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3351,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1067 6),Z3971,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1777,Z2479⟩,⟨⟨(R Z468 u76 76),Z3582,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R u57 Z1225 57),Z4040,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1918 6),Z2688⟩,⟨⟨(R u7 Z691 7),Z3763,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1453 u61 61),Z4109,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u57 Z2072 57),Z2807⟩,⟨⟨Z894,(R Z3904 u76 76),Z894,Z894⟩,Z1621,Z2342,(R (R Z3099 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u125 Z3186 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z939,Z3924,Z939,Z939⟩,(R u65 Z1670 65),Z2374⟩,⟨⟨(R u71 Z310 71),Z3425,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1113 7),Z3993,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R (R Z1825 u44 44) u52 52),Z2560⟩,⟨⟨(R Z525 u76 76),Z3641,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨(R (R (R Z1319 u89 89) u92 92) u122 122),Z4061,(R (R (R Z1319 u89 89) u92 92) u122 122),(R (R (R Z1319 u89 89) u92 92) u122 122)⟩,(R u7 Z1965 7),(R Z2725 u61 61)⟩,⟨⟨Z752,Z3816,Z752,Z752⟩,⟨Z1510,(R Z4132 u45 45),Z1510,Z1510⟩,(R (R Z2166 u105 105) u122 122),Z2845⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3303,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z981,(R Z3943 u76 76),Z981,Z981⟩,Z1721,Z2413⟩,⟨⟨(R u1 Z373 1),Z3491,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1153 71),Z4009,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1846,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z618,Z3689,Z618,Z618⟩,⟨(R u28 Z1377 28),Z4079,(R u28 Z1377 28),(R u28 Z1377 28)⟩,(R u71 Z2004 71),Z2764⟩,⟨⟨(R u1 Z804 1),Z3839,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1535,Z4150,Z1535,Z1535⟩,(R Z2218 u105 105),Z2889⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3321,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1035,Z3959,Z1035,Z1035⟩,Z1749,Z2464⟩,⟨⟨Z428,Z3555,Z428,Z428⟩,⟨Z1198,(R Z4027 u76 76),Z1198,Z1198⟩,Z1889,Z2676⟩,⟨⟨(R u70 Z661 70),Z3722,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u28 Z1393 28),Z4096,(R u28 Z1393 28),(R u28 Z1393 28)⟩,Z2043,Z2790⟩,⟨⟨Z863,Z3876,Z863,Z863⟩,(R Z1582 u127 127),(R Z2272 u76 76),Z2907⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3375,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1074 6),Z3975,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1784,Z2485⟩,⟨⟨Z474,Z3595,Z474,Z474⟩,⟨(R u57 Z1234 57),Z4044,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1924 6),Z2692⟩,⟨⟨(R u7 Z701 7),Z3776,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1482,(R Z4114 u45 45),Z1482,Z1482⟩,(R Z2086 u45 45),Z2813⟩,⟨⟨Z898,Z3908,Z898,Z898⟩,Z1628,Z2348,(R (R Z3103 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u125 Z3193 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z948,Z3928,Z948,Z948⟩,Z1693,Z2382⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3434,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1124 7),(R Z3997 u45 45),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1830,(R Z2566 u58 58)⟩,⟨⟨(R u28 Z533 28),Z3652,(R u28 Z533 28),(R u28 Z533 28)⟩,⟨(R u28 Z1327 28),Z4066,(R u28 Z1327 28),(R u28 Z1327 28)⟩,(R u7 Z1976 7),Z2730⟩,⟨⟨Z761,Z3823,Z761,Z761⟩,⟨Z1518,(R Z4136 u45 45),Z1518,Z1518⟩,Z2170,(R Z2857 u127 127)⟩⟩,⟨⟨⟨Z88,Z3307,Z88,Z88⟩,⟨(R Z999 u92 92),Z3947,(R Z999 u92 92),(R Z999 u92 92)⟩,Z1727,(R Z2429 u127 127)⟩,⟨⟨(R u1 Z383 1),Z3509,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1163,(R Z4015 u76 76),Z1163,Z1163⟩,Z1850,(R Z2620 u59 59)⟩,⟨⟨Z633,Z3701,Z633,Z633⟩,⟨(R u28 Z1381 28),Z4083,(R u28 Z1381 28),(R u28 Z1381 28)⟩,Z2017,Z2768⟩,⟨⟨Z814,Z3858,Z814,Z814⟩,⟨(R u63 Z1544 63),Z4155,(R u63 Z1544 63),(R u63 Z1544 63)⟩,(R (R Z2222 u105 105) u123 123),Z2894⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3327,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1051 u69 69),Z3963,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1760,Z2469⟩,⟨⟨Z440,Z3566,Z440,Z440⟩,⟨Z1207,Z4032,Z1207,Z1207⟩,(R Z1900 u69 69),Z2680⟩,⟨⟨(R u70 Z673 70),Z3754,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1428,Z4100,Z1428,Z1428⟩,Z2051,Z2794⟩,⟨⟨Z875,Z3881,Z875,Z875⟩,(R Z1586 u127 127),(R u125 Z2305 125),Z2911⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3382,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1086 70),Z3981,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1795,(R u57 Z2493 57)⟩,⟨⟨Z490,Z3606,Z490,Z490⟩,⟨(R u28 Z1270 28),Z4049,(R u28 Z1270 28),(R u28 Z1270 28)⟩,(R u70 Z1938 70),Z2696⟩,⟨⟨(R u71 Z717 71),Z3784,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1486,Z4118,Z1486,Z1486⟩,Z2126,Z2819⟩,⟨⟨Z911,Z3912,Z911,Z911⟩,(R Z1635 u92 92),Z2357,(R u125 (R u121 Z3138 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z952,Z3932,Z952,Z952⟩,Z1701,(R u63 Z2390 63)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3446,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1130 7),Z4001,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1834,Z2583⟩,⟨⟨Z580,Z3658,Z580,Z580⟩,⟨(R Z1348 u59 59),Z4070,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z1991 71),Z2754⟩,⟨⟨(R Z786 u76 76),Z3828,(R Z786 u76 76),(R Z786 u76 76)⟩,⟨Z1523,Z4141,Z1523,Z1523⟩,(R (R Z2193 u44 44) u59 59),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3311 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1003 u92 92),Z3951,(R Z1003 u92 92),(R Z1003 u92 92)⟩,Z1736,(R Z2434 u127 127)⟩,⟨⟨(R u65 Z399 65),Z3517,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1178,(R Z4019 u76 76),Z1178,Z1178⟩,(R (R Z1876 u5 5) u45 45),Z2639⟩,⟨⟨(R u6 Z642 6),Z3710,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u28 Z1385 28),Z4087,(R u28 Z1385 28),(R u28 Z1385 28)⟩,Z2025,Z2780⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3862,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨(R u63 Z1552 63),Z4160,(R u63 Z1552 63),(R u63 Z1552 63)⟩,Z2254,Z2898⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3335,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1056 u69 69),Z3967,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1772,Z2473⟩,⟨⟨Z453,Z3575,Z453,Z453⟩,⟨Z1214,Z4036,Z1214,Z1214⟩,(R u6 Z1909 6),Z2684⟩,⟨⟨(R u70 Z679 70),Z3759,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1442,Z4105,Z1442,Z1442⟩,Z2061,Z2801⟩,⟨⟨Z884,Z3900,Z884,Z884⟩,(R Z1611 u64 64),(R Z2324 u105 105),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3388,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u70 Z1095 70),Z3985,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1799,(R u57 Z2502 57)⟩,⟨⟨Z500,Z3617,Z500,Z500⟩,⟨Z1277,Z4053,Z1277,Z1277⟩,(R u70 Z1946 70),Z2700⟩,⟨⟨(R u71 Z726 71),Z3791,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1494,(R Z4123 u45 45),Z1494,Z1494⟩,(R (R Z2141 u44 44) u58 58),(R u63 Z2824 63)⟩,⟨⟨Z924,Z3916,Z924,Z924⟩,(R Z1639 u92 92),Z2361,(R (R u125 Z3155 125) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z933,(R Z3921 u45 45),Z933,Z933⟩,(R u1 Z1653 1),Z2369⟩,⟨⟨(R u71 Z303 71),Z3413,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1103 70),Z3990,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1822 u52 52),Z2541⟩,⟨⟨(R Z521 u76 76),Z3632,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨Z1312,Z4058,Z1312,Z1312⟩,Z1952,(R Z2721 u61 61)⟩,⟨⟨Z739,Z3806,Z739,Z739⟩,⟨Z1502,Z4128,Z1502,Z1502⟩,Z2158,Z2838⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z974 u52 52),Z3940,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1715,Z2409⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3481,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1148 71),Z4006,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1841,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z610,Z3668,Z610,Z610⟩,⟨(R (R Z1373 u92 92) u123 123),Z4075,(R (R Z1373 u92 92) u123 123),(R (R Z1373 u92 92) u123 123)⟩,(R u71 Z2000 71),Z2760⟩,⟨⟨(R u1 Z798 1),Z3833,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1531,Z4147,Z1531,Z1531⟩,Z2205,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨Z161,Z3318,Z161,Z161⟩,⟨Z1022,Z3956,Z1022,Z1022⟩,Z1745,(R Z2459 u64 64)⟩,⟨⟨Z424,Z3545,Z424,Z424⟩,⟨Z1189,(R Z4024 u76 76),Z1189,Z1189⟩,Z1883,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u6 Z651 6),Z3718,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u28 Z1390 28),(R Z4093 u45 45),(R u28 Z1390 28),(R u28 Z1390 28)⟩,Z2038,Z2785⟩,⟨⟨Z856,Z3873,Z856,Z856⟩,Z1566,Z2263,Z2903⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3352,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1069 6),Z3972,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1778,Z2482⟩,⟨⟨(R Z469 u76 76),Z3589,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R u57 Z1226 57),Z4041,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1920 6),Z2689⟩,⟨⟨(R u7 Z694 7),Z3767,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1454 u61 61),Z4110,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u57 Z2074 57),(R u63 Z2808 63)⟩,⟨⟨Z895,Z3905,Z895,Z895⟩,Z1622,Z2343,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u125 Z3187 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z942,Z3925,Z942,Z942⟩,(R u65 Z1673 65),Z2377⟩,⟨⟨(R u71 Z311 71),Z3427,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1118 7),Z3994,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1826,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z528,Z3644,Z528,Z528⟩,⟨(R (R Z1320 u89 89) u122 122),Z4063,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u7 Z1967 7),(R Z2726 u61 61)⟩,⟨⟨Z755,Z3817,Z755,Z755⟩,⟨Z1511,(R Z4133 u45 45),Z1511,Z1511⟩,(R (R Z2167 u105 105) u122 122),(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3304,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z984,(R Z3944 u76 76),Z984,Z984⟩,Z1722,Z2415⟩,⟨⟨(R u1 Z376 1),Z3495,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1155 71),Z4010,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1847,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z619,Z3690,Z619,Z619⟩,⟨(R u28 Z1378 28),Z4080,(R u28 Z1378 28),(R u28 Z1378 28)⟩,Z2005,Z2765⟩,⟨⟨(R u1 Z806 1),Z3840,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R u63 Z1538 63),Z4151,(R u63 Z1538 63),(R u63 Z1538 63)⟩,(R (R Z2219 u105 105) u123 123),Z2890⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3323,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1037,Z3960,Z1037,Z1037⟩,Z1751,Z2466⟩,⟨⟨Z431,Z3560,Z431,Z431⟩,⟨Z1200,(R Z4028 u76 76),Z1200,Z1200⟩,Z1890,Z2677⟩,⟨⟨(R u70 Z664 70),Z3724,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u28 Z1394 28),Z4097,(R u28 Z1394 28),(R u28 Z1394 28)⟩,Z2045,Z2791⟩,⟨⟨Z866,Z3877,Z866,Z866⟩,(R Z1583 u127 127),(R Z2273 u76 76),Z2908⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3376,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1076 6),Z3976,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1786,Z2486⟩,⟨⟨Z478,Z3596,Z478,Z478⟩,⟨(R u57 Z1235 57),Z4045,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1925 6),Z2693⟩,⟨⟨(R u7 Z703 7),Z3778,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1483,Z4115,Z1483,Z1483⟩,Z2117,(R u63 Z2814 63)⟩,⟨⟨Z902,Z3909,Z902,Z902⟩,Z1629,(R Z2351 u45 45),(R (R Z3104 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3200,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z949,Z3929,Z949,Z949⟩,Z1695,Z2387⟩,⟨⟨Z315,Z3441,Z315,Z315⟩,⟨(R u7 Z1126 7),(R Z3998 u45 45),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1831,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u28 Z535 28),Z3653,(R u28 Z535 28),(R u28 Z535 28)⟩,⟨Z1333,Z4067,Z1333,Z1333⟩,(R u7 Z1977 7),(R u125 Z2734 125)⟩,⟨⟨Z768,Z3824,Z768,Z768⟩,⟨Z1519,(R Z4137 u45 45),Z1519,Z1519⟩,Z2181,(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3308,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1000,Z3948,Z1000,Z1000⟩,Z1730,(R Z2431 u127 127)⟩,⟨⟨(R u1 Z386 1),Z3510,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1170,(R Z4016 u76 76),Z1170,Z1170⟩,Z1851,Z2626⟩,⟨⟨(R u6 Z635 6),Z3703,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u28 Z1382 28),Z4084,(R u28 Z1382 28),(R u28 Z1382 28)⟩,Z2019,Z2770⟩,⟨⟨(R u65 Z821 65),Z3859,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R u63 Z1547 63),Z4156,(R u63 Z1547 63),(R u63 Z1547 63)⟩,Z2250,Z2895⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3328,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z1053 u69 69),Z3964,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1763,Z2470⟩,⟨⟨Z442,Z3568,Z442,Z442⟩,⟨Z1210,Z4033,Z1210,Z1210⟩,(R Z1901 u69 69),Z2681⟩,⟨⟨(R u70 Z674 70),Z3756,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1430,Z4102,Z1430,Z1430⟩,Z2054,Z2796⟩,⟨⟨Z876,Z3895,Z876,Z876⟩,Z1587,(R u125 Z2310 125),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3384,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1089 70),Z3982,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1796,(R u57 Z2496 57)⟩,⟨⟨Z493,Z3610,Z493,Z493⟩,⟨(R u28 Z1271 28),Z4050,(R u28 Z1271 28),(R u28 Z1271 28)⟩,(R u70 Z1940 70),Z2697⟩,⟨⟨(R u71 Z720 71),Z3786,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1488,Z4119,Z1488,Z1488⟩,Z2135,(R u63 Z2820 63)⟩,⟨⟨Z913,Z3913,Z913,Z913⟩,(R Z1636 u92 92),Z2358,(R u125 (R u121 Z3148 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z956 28),Z3933,(R u28 Z956 28),(R u28 Z956 28)⟩,Z1704,(R u63 Z2392 63)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3458,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1139 71),Z4002,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1836,Z2586⟩,⟨⟨Z586,Z3660,Z586,Z586⟩,⟨Z1365,Z4071,Z1365,Z1365⟩,(R u71 Z1993 71),Z2755⟩,⟨⟨(R Z787 u76 76),Z3829,(R Z787 u76 76),(R Z787 u76 76)⟩,⟨Z1525,Z4142,Z1525,Z1525⟩,(R (R Z2194 u44 44) u59 59),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3312 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1004,Z3952,Z1004,Z1004⟩,Z1741,Z2435⟩,⟨⟨(R u65 Z405 65),Z3519,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1181,(R Z4020 u76 76),Z1181,Z1181⟩,(R (R Z1878 u5 5) u45 45),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u6 Z644 6),Z3712,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u28 Z1386 28),Z4088,(R u28 Z1386 28),(R u28 Z1386 28)⟩,Z2028,Z2781⟩,⟨⟨Z845,Z3863,Z845,Z845⟩,⟨(R u63 Z1553 63),Z4162,(R u63 Z1553 63),(R u63 Z1553 63)⟩,Z2255,Z2899⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3337,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1057,Z3968,Z1057,Z1057⟩,Z1773,Z2474⟩,⟨⟨Z454,Z3577,Z454,Z454⟩,⟨Z1215,Z4037,Z1215,Z1215⟩,(R u6 Z1912 6),Z2685⟩,⟨⟨Z682,Z3760,Z682,Z682⟩,⟨(R Z1450 u61 61),Z4106,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2062,Z2803⟩,⟨⟨Z886,Z3901,Z886,Z886⟩,Z1615,Z2329,Z3052⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3390,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1097 70),Z3986,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1800,(R u57 Z2503 57)⟩,⟨⟨Z512,Z3619,Z512,Z512⟩,⟨(R u28 Z1280 28),(R Z4054 u45 45),(R u28 Z1280 28),(R u28 Z1280 28)⟩,(R u70 Z1947 70),Z2701⟩,⟨⟨(R u71 Z729 71),Z3792,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1496,Z4124,Z1496,Z1496⟩,(R Z2142 u58 58),Z2829⟩,⟨⟨Z926,Z3917,Z926,Z926⟩,Z1640,Z2362,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3183 u58 58) u61 61),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z935,(R Z3922 u45 45),Z935,Z935⟩,(R u1 Z1655 1),Z2371⟩,⟨⟨(R u71 Z308 71),Z3415,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1105,Z3991,Z1105,Z1105⟩,(R (R Z1823 u44 44) u52 52),Z2547⟩,⟨⟨(R Z522 u76 76),Z3633,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨(R (R (R Z1317 u89 89) u92 92) u122 122),Z4059,(R (R (R Z1317 u89 89) u92 92) u122 122),(R (R (R Z1317 u89 89) u92 92) u122 122)⟩,Z1958,(R Z2722 u61 61)⟩,⟨⟨Z746,Z3809,Z746,Z746⟩,⟨Z1508,Z4129,Z1508,Z1508⟩,Z2161,Z2839⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3301,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z978,Z3941,Z978,Z978⟩,Z1716,Z2410⟩,⟨⟨Z368,Z3488,Z368,Z368⟩,⟨(R u71 Z1150 71),Z4007,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1842,(R Z2593 u122 122)⟩,⟨⟨Z612,Z3670,Z612,Z612⟩,⟨(R (R Z1374 u89 89) u123 123),Z4077,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u71 Z2002 71),Z2761⟩,⟨⟨(R u1 Z800 1),Z3835,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1532,Z4148,Z1532,Z1532⟩,Z2214,Z2887⟩⟩,⟨⟨⟨Z162,Z3319,Z162,Z162⟩,⟨(R Z1025 u5 5),Z3957,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1746,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z425,Z3546,Z425,Z425⟩,⟨Z1194,(R Z4025 u76 76),Z1194,Z1194⟩,Z1884,Z2674⟩,⟨⟨(R u6 Z653 6),Z3719,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u28 Z1391 28),Z4094,(R u28 Z1391 28),(R u28 Z1391 28)⟩,Z2039,Z2786⟩,⟨⟨Z858,Z3874,Z858,Z858⟩,Z1571,Z2266,Z2904⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3372,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1071 6),Z3973,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1780,Z2483⟩,⟨⟨Z472,Z3591,Z472,Z472⟩,⟨(R u57 Z1229 57),Z4042,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1921 6),Z2690⟩,⟨⟨(R u7 Z695 7),Z3773,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1475 u89 89),Z4111,(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R u57 Z2078 57),(R u63 Z2811 63)⟩,⟨⟨Z896,Z3906,Z896,Z896⟩,Z1623,Z2345,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u125 Z3188 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z945,Z3926,Z945,Z945⟩,(R u65 Z1679 65),Z2379⟩,⟨⟨(R u71 Z312 71),Z3432,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1120 7),Z3995,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1827,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u28 Z530 28),Z3645,(R u28 Z530 28),(R u28 Z530 28)⟩,⟨(R (R Z1321 u92 92) u122 122),Z4064,(R (R Z1321 u92 92) u122 122),(R (R Z1321 u92 92) u122 122)⟩,(R u7 Z1968 7),(R u125 Z2728 125)⟩,⟨⟨Z758,Z3818,Z758,Z758⟩,⟨Z1512,(R Z4134 u45 45),Z1512,Z1512⟩,(R (R Z2168 u105 105) u122 122),(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3305,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z990,Z3945,Z990,Z990⟩,Z1724,Z2419⟩,⟨⟨(R u1 Z377 1),Z3501,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1156 71),Z4011,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1848,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R Z627 u69 69),Z3691,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u28 Z1379 28),(R Z4081 u45 45),(R u28 Z1379 28),(R u28 Z1379 28)⟩,Z2011,Z2766⟩,⟨⟨(R u1 Z809 1),Z3841,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨(R u63 Z1541 63),Z4153,(R u63 Z1541 63),(R u63 Z1541 63)⟩,(R (R Z2220 u105 105) u123 123),Z2891⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3324,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1041,(R Z3961 u45 45),Z1041,Z1041⟩,Z1752,Z2467⟩,⟨⟨Z434,Z3563,Z434,Z434⟩,⟨Z1202,(R Z4029 u76 76),Z1202,Z1202⟩,Z1892,Z2678⟩,⟨⟨(R u70 Z667 70),Z3743,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u28 Z1395 28),Z4098,(R u28 Z1395 28),(R u28 Z1395 28)⟩,Z2048,Z2792⟩,⟨⟨Z868,Z3878,Z868,Z868⟩,(R Z1584 u127 127),(R Z2274 u76 76),Z2909⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3378,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1077 6),(R Z3979 u76 76),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1789,Z2487⟩,⟨⟨Z481,Z3598,Z481,Z481⟩,⟨Z1237,Z4046,Z1237,Z1237⟩,Z1926,Z2694⟩,⟨⟨(R u7 Z706 7),Z3780,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1484,Z4116,Z1484,Z1484⟩,Z2122,(R u63 Z2815 63)⟩,⟨⟨Z905,Z3910,Z905,Z905⟩,Z1633,(R Z2353 u45 45),(R u125 (R u121 Z3136 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3210 u122 122),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z950,Z3930,Z950,Z950⟩,Z1696,(R u63 Z2388 63)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3443,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1127 7),Z3999,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1832,Z2579⟩,⟨⟨(R u28 Z539 28),Z3654,(R u28 Z539 28),(R u28 Z539 28)⟩,⟨Z1334,(R Z4068 u45 45),Z1334,Z1334⟩,(R u7 Z1978 7),(R Z2749 u113 113)⟩,⟨⟨Z775,Z3826,Z775,Z775⟩,⟨Z1520,(R Z4138 u45 45),Z1520,Z1520⟩,Z2188,Z2859⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3309,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1001 u92 92),Z3949,(R Z1001 u92 92),(R Z1001 u92 92)⟩,Z1731,(R Z2432 u127 127)⟩,⟨⟨Z391,Z3512,Z391,Z391⟩,⟨Z1172,(R Z4017 u76 76),Z1172,Z1172⟩,Z1852,Z2627⟩,⟨⟨(R u6 Z638 6),Z3707,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u28 Z1383 28),Z4085,(R u28 Z1383 28),(R u28 Z1383 28)⟩,Z2022,Z2771⟩,⟨⟨(R u65 Z824 65),Z3860,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R u63 Z1549 63),Z4158,(R u63 Z1549 63),(R u63 Z1549 63)⟩,Z2251,Z2896⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3331,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1054 u69 69),Z3965,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1768,Z2471⟩,⟨⟨Z443,Z3570,Z443,Z443⟩,⟨Z1212,Z4034,Z1212,Z1212⟩,(R Z1902 u69 69),Z2682⟩,⟨⟨(R u70 Z676 70),Z3757,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1433,Z4103,Z1433,Z1433⟩,Z2059,Z2797⟩,⟨⟨Z880,Z3896,Z880,Z880⟩,Z1589,(R u125 Z2316 125),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3385,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u70 Z1091 70),Z3983,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1797,(R u57 Z2497 57)⟩,⟨⟨Z495,Z3611,Z495,Z495⟩,⟨(R u28 Z1272 28),Z4051,(R u28 Z1272 28),(R u28 Z1272 28)⟩,(R u70 Z1941 70),Z2698⟩,⟨⟨(R u71 Z721 71),Z3787,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1490,Z4120,Z1490,Z1490⟩,(R (R Z2138 u44 44) u58 58),(R u63 Z2821 63)⟩,⟨⟨Z916,Z3914,Z916,Z916⟩,Z1637,Z2359,(R u125 (R u121 Z3149 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u28 Z959 28),Z3934,(R u28 Z959 28),(R u28 Z959 28)⟩,Z1705,(R u63 Z2399 63)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3469,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1142 71),Z4003,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1837,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3661,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R (R (R Z1370 u89 89) u92 92) u123 123),Z4072,(R (R (R Z1370 u89 89) u92 92) u123 123),(R (R (R Z1370 u89 89) u92 92) u123 123)⟩,(R u71 Z1994 71),Z2756⟩,⟨⟨(R Z791 u76 76),Z3830,(R Z791 u76 76),(R Z791 u76 76)⟩,⟨Z1526,Z4143,Z1526,Z1526⟩,(R (R Z2195 u44 44) u59 59),(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3313 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1009,Z3953,Z1009,Z1009⟩,Z1742,Z2437⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3521,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1184,(R Z4021 u76 76),Z1184,Z1184⟩,Z1879,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u6 Z647 6),Z3713,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u28 Z1387 28),Z4090,(R u28 Z1387 28),(R u28 Z1387 28)⟩,Z2033,Z2782⟩,⟨⟨Z847,Z3864,Z847,Z847⟩,⟨Z1555,Z4163,Z1555,Z1555⟩,Z2257,Z2900⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3339,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1063 6),Z3969,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1774,Z2476⟩,⟨⟨Z457,Z3579,Z457,Z457⟩,⟨(R u57 Z1220 57),Z4038,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1914 6),Z2686⟩,⟨⟨Z686,Z3761,Z686,Z686⟩,⟨(R Z1451 u61 61),Z4107,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2063,Z2804⟩,⟨⟨Z889,Z3902,Z889,Z889⟩,Z1616,Z2340,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3405,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1099 70),Z3987,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1812,(R u57 Z2505 57)⟩,⟨⟨Z513,Z3620,Z513,Z513⟩,⟨(R u28 Z1283 28),Z4055,(R u28 Z1283 28),(R u28 Z1283 28)⟩,(R u70 Z1949 70),Z2704⟩,⟨⟨(R u71 Z730 71),Z3801,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1497,Z4125,Z1497,Z1497⟩,(R (R Z2143 u44 44) u58 58),Z2833⟩,⟨⟨Z928,Z3918,Z928,Z928⟩,(R u1 Z1644 1),Z2366,Z3178⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3184 u58 58) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z937,Z3923,Z937,Z937⟩,Z1661,Z2372⟩,⟨⟨(R u71 Z309 71),Z3417,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1110,Z3992,Z1110,Z1110⟩,(R (R Z1824 u44 44) u52 52),Z2548⟩,⟨⟨(R Z524 u76 76),Z3635,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨(R (R (R Z1318 u89 89) u92 92) u122 122),Z4060,(R (R (R Z1318 u89 89) u92 92) u122 122),(R (R (R Z1318 u89 89) u92 92) u122 122)⟩,(R u7 Z1962 7),(R Z2724 u61 61)⟩,⟨⟨Z749,Z3810,Z749,Z749⟩,⟨Z1509,Z4130,Z1509,Z1509⟩,(R (R Z2164 u105 105) u122 122),Z2844⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3302,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z980,Z3942,Z980,Z980⟩,Z1720,Z2412⟩,⟨⟨(R u1 Z370 1),Z3489,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1152 71),Z4008,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1843,Z2594⟩,⟨⟨Z613,Z3675,Z613,Z613⟩,⟨(R u28 Z1376 28),Z4078,(R u28 Z1376 28),(R u28 Z1376 28)⟩,(R u71 Z2003 71),Z2762⟩,⟨⟨(R u1 Z802 1),Z3837,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1534,Z4149,Z1534,Z1534⟩,(R (R Z2217 u105 105) u123 123),Z2888⟩⟩,⟨⟨⟨Z163,Z3320,Z163,Z163⟩,⟨(R Z1027 u5 5),Z3958,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1748,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z427,Z3550,Z427,Z427⟩,⟨Z1196,(R Z4026 u76 76),Z1196,Z1196⟩,Z1886,Z2675⟩,⟨⟨Z656,Z3721,Z656,Z656⟩,⟨(R u28 Z1392 28),Z4095,(R u28 Z1392 28),(R u28 Z1392 28)⟩,Z2040,Z2787⟩,⟨⟨Z860,Z3875,Z860,Z860⟩,Z1572,(R Z2271 u76 76),Z2906⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3373,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1073 6),Z3974,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1783,Z2484⟩,⟨⟨(R Z473 u76 76),Z3593,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨(R u57 Z1232 57),Z4043,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1923 6),Z2691⟩,⟨⟨(R u7 Z700 7),Z3775,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1481,Z4113,Z1481,Z1481⟩,(R u57 Z2080 57),Z2812⟩,⟨⟨Z897,Z3907,Z897,Z897⟩,Z1627,Z2346,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u125 Z3192 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z947,Z3927,Z947,Z947⟩,(R (R Z1687 u105 105) u113 113),Z2381⟩,⟨⟨(R u71 Z313 71),Z3433,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1122 7),Z3996,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1828,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z532,Z3651,Z532,Z532⟩,⟨Z1322,Z4065,Z1322,Z1322⟩,(R u7 Z1973 7),Z2729⟩,⟨⟨Z760,Z3820,Z760,Z760⟩,⟨Z1513,(R Z4135 u45 45),Z1513,Z1513⟩,(R Z2169 u122 122),(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3306,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z998 u92 92),Z3946,(R Z998 u92 92),(R Z998 u92 92)⟩,Z1725,Z2421⟩,⟨⟨(R u1 Z379 1),Z3505,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1158,Z4012,Z1158,Z1158⟩,Z1849,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z628 u69 69),Z3696,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u28 Z1380 28),Z4082,(R u28 Z1380 28),(R u28 Z1380 28)⟩,Z2016,Z2767⟩,⟨⟨(R u1 Z811 1),Z3854,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R u63 Z1543 63),Z4154,(R u63 Z1543 63),(R u63 Z1543 63)⟩,(R Z2221 u123 123),Z2892⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3325,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1043,(R Z3962 u45 45),Z1043,Z1043⟩,Z1754,Z2468⟩,⟨⟨Z437,Z3564,Z437,Z437⟩,⟨Z1204,(R Z4030 u76 76),Z1204,Z1204⟩,Z1895,Z2679⟩,⟨⟨(R u70 Z670 70),Z3746,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u28 Z1400 28),Z4099,(R u28 Z1400 28),(R u28 Z1400 28)⟩,Z2049,Z2793⟩,⟨⟨Z873,Z3879,Z873,Z873⟩,(R Z1585 u127 127),(R Z2275 u76 76),Z2910⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3380,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1079,(R Z3980 u76 76),Z1079,Z1079⟩,Z1794,(R u57 Z2490 57)⟩,⟨⟨Z484,Z3602,Z484,Z484⟩,⟨Z1269,Z4048,Z1269,Z1269⟩,(R u70 Z1935 70),Z2695⟩,⟨⟨(R u71 Z714 71),Z3782,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1485,Z4117,Z1485,Z1485⟩,Z2124,(R u63 Z2817 63)⟩,⟨⟨Z907,Z3911,Z907,Z907⟩,(R Z1634 u92 92),Z2356,(R u125 (R u121 Z3137 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u63 Z3231 63),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z951,Z3931,Z951,Z951⟩,Z1698,Z2389⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3445,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1129 7),Z4000,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1833,Z2580⟩,⟨⟨(R Z549 u44 44),Z3656,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1339,Z4069,Z1339,Z1339⟩,(R u71 Z1988 71),Z2753⟩,⟨⟨Z781,Z3827,Z781,Z781⟩,⟨Z1522,Z4140,Z1522,Z1522⟩,(R (R Z2191 u44 44) u59 59),Z2862⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3310,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1002 u92 92),Z3950,(R Z1002 u92 92),(R Z1002 u92 92)⟩,Z1733,(R Z2433 u127 127)⟩,⟨⟨(R u65 Z396 65),Z3515,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1176,(R Z4018 u76 76),Z1176,Z1176⟩,(R (R Z1874 u5 5) u45 45),Z2630⟩,⟨⟨(R u6 Z641 6),Z3708,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u28 Z1384 28),Z4086,(R u28 Z1384 28),(R u28 Z1384 28)⟩,Z2023,Z2776⟩,⟨⟨(R u65 Z830 65),Z3861,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R u63 Z1550 63),Z4159,(R u63 Z1550 63),(R u63 Z1550 63)⟩,Z2252,Z2897⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3333,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1055 u69 69),Z3966,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1769,Z2472⟩,⟨⟨Z446,Z3572,Z446,Z446⟩,⟨Z1213,Z4035,Z1213,Z1213⟩,Z1905,Z2683⟩,⟨⟨(R u70 Z677 70),Z3758,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1439,(R Z4104 u45 45),Z1439,Z1439⟩,Z2060,Z2800⟩,⟨⟨Z882,Z3897,Z882,Z882⟩,Z1590,(R u125 Z2318 125),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3386,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u70 Z1093 70),Z3984,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1798,(R u57 Z2499 57)⟩,⟨⟨Z496,Z3613,Z496,Z496⟩,⟨Z1275,Z4052,Z1275,Z1275⟩,(R u70 Z1944 70),Z2699⟩,⟨⟨(R u71 Z723 71),Z3789,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1491,Z4121,Z1491,Z1491⟩,(R (R Z2140 u44 44) u58 58),(R u63 Z2823 63)⟩,⟨⟨Z919,Z3915,Z919,Z919⟩,(R Z1638 u92 92),Z2360,(R u125 (R u121 Z3150 121) 125)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z35,Z35⟩,⟨(R u28 Z962 28),Z3935,(R u28 Z962 28),(R u28 Z962 28)⟩,Z1707,(R u63 Z2401 63)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3470,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1144 71),Z4004,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1839,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z607,Z3663,Z607,Z607⟩,⟨(R (R (R Z1371 u89 89) u92 92) u123 123),Z4073,(R (R (R Z1371 u89 89) u92 92) u123 123),(R (R (R Z1371 u89 89) u92 92) u123 123)⟩,(R u71 Z1997 71),Z2758⟩,⟨⟨Z792,Z3831,Z792,Z792⟩,⟨Z1529,Z4144,Z1529,Z1529⟩,Z2201,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3314 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1013,Z3954,Z1013,Z1013⟩,Z1743,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z421,Z3524,Z421,Z421⟩,⟨Z1186,(R Z4022 u76 76),Z1186,Z1186⟩,Z1880,(R Z2643 u113 113)⟩,⟨⟨(R u6 Z648 6),Z3715,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u28 Z1388 28),Z4091,(R u28 Z1388 28),(R u28 Z1388 28)⟩,Z2034,Z2783⟩,⟨⟨Z849,Z3866,Z849,Z849⟩,⟨Z1561,Z4165,Z1561,Z1561⟩,Z2260,Z2901⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3341,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1065 6),Z3970,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1775,Z2478⟩,⟨⟨Z466,Z3581,Z466,Z466⟩,⟨(R u57 Z1223 57),(R Z4039 u45 45),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1915 6),Z2687⟩,⟨⟨(R u7 Z688 7),Z3762,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1452 u61 61),Z4108,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u57 Z2067 57),Z2806⟩,⟨⟨Z892,(R Z3903 u76 76),Z892,Z892⟩,Z1617,Z2341,Z3095⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3410,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1100 70),Z3988,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1820 u44 44) u52 52),(R u57 Z2506 57)⟩,⟨⟨Z516,Z3623,Z516,Z516⟩,⟨Z1286,Z4056,Z1286,Z1286⟩,(R u70 Z1950 70),Z2707⟩,⟨⟨(R u71 Z732 71),Z3803,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1499,Z4126,Z1499,Z1499⟩,Z2154,Z2835⟩,⟨⟨Z929,Z3919,Z929,Z929⟩,(R u1 Z1647 1),Z2367,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472829 ok2472829)
